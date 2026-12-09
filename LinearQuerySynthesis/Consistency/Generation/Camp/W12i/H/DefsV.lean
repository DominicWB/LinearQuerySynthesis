import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Sum
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.StmtH

set_option autoImplicit false

/-!
# The definitions of the two-width template compiler

* the layout `Lay`, the parameters `Fx`, the compile state `CS`, the pure invariant `Good`, `Fit`, the frame
 `Fr`, `Win`, `tp` and the code `codeRE`/`codeXT`/`codeXP` are reused unchanged (imported). The width `F.Z`
 of the parameters is the **index width `Zs`** (registers, arrays, wire identifiers, word positions, natural
 number templates); the **wide width `Zb ≥ Zs`** is a separate parameter, used only for the integer constants
 `.cst z` whose template is not below `2^Zs` (`reLtV`, `reBg`).
* `RelV`: `Rel` without the register `b + 4 = 2^W`; the register `b + 4`
 holds `0` instead (`callB` still copies it into the instruction frame, so its value must be small; the
 assembly sets it with one `mvi` before the template code).
* `HypV`: `Hyp` with `B2V` in place of `B2R`, without `W < Z`, with `Zs ≤ Zb`.
* `RESpecV`, `XTSpecV`, `XPSpecV`: the node specifications with the two-width template bound, without the
 counted gate compile (B2V is a twin against `pure`: the gate compile is in the traffic), and with the wide
 constants charged `Kx · sz · bg · cB Zb` (`F1bV` traffic). Entry and program nodes count the
 let-compile `xletsCompC` (`lcC`), as `stepV` does.
-/


namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

namespace HV

/-! ## Relations and hypotheses -/

/--
 **The machine holds the compile state** (`Rel`, field `rpW: s.reg (b + 4) = 2^W` replaced by
`r4: s.reg (b + 4) = 0`; the field order is kept).
-/
structure RelV (Y : Lay) (F : Fx) (Zb : ℕ) (cs : CS) (s : St) : Prop where
  ectx : ECtx F.Z s F.v F.kr F.B F.tab F.e
  env : EnvAt s Y.g Y.T F.E
  rk : s.reg Y.b = cs.k
  rW : s.reg (Y.b + 1) = F.W
  rz0 : s.reg (Y.b + 2) = F.z0
  rz1 : s.reg (Y.b + 3) = F.z1
  r4 : s.reg (Y.b + 4) = 0
  rt : s.reg (Y.b + 5) = cs.t
  rnv : s.reg (Y.b + 6) = cs.nv
  rsh : s.reg (Y.b + 7) = F.sh
  rows : Rows s F.W cs.nv cs.R
  vm : ∀ i, s.arr 2 i = (cs.vm i : ℤ) - i
  h4 : s.reg 4 = F.Z
  h5 : s.reg 5 = Zb

/--
 **The hypotheses shared by every node** (`Hyp`): the F1a programs, the two-width instruction
layer `B2V` (in place of `B2R`), the numbers of the layout; no `W < Z`; the wide width `Zb ≥ F.Z`.
-/
structure HypV (Y : Lay) (F : Fx) (Zb KN KZ KB : ℕ) : Prop where
  pn : F1aNE Y.PN KN
  pz : F1aZE Y.PZ KZ
  pb : D12.B2VH Y.PB KB
  W1 : 1 ≤ F.W
  Zb : F.Z ≤ Zb
  fr : Y.BB + Y.AA < 2 ^ F.Z
  sh : F.sh < 2 ^ F.Z
  tabOK : F.E.TabOK
  ga : Y.g + 2 + 2 * Y.T ≤ Y.a
  g3 : 3 ≤ Y.g
  b8 : 8 ≤ Y.b

theorem HypV.Z1 {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ} (H : HypV Y F Zb KN KZ KB) : 1 ≤ F.Z := by
  by_contra h
  have h0 : F.Z = 0 := by omega
  have hf := H.fr
  have hb := H.b8
  rw [h0, pow_zero] at hf
  simp only [Lay.BB] at hf
  omega

/-! ## The counted let-compile -/

/--
 **The counted let-compile** of an entry list from a compile state (`compC` without the gate
compile; the counted part of `stepV` after the template evaluation).
-/
def lcC (cs : CS) (xs : List XE) : Cnt (List XIns × (ℕ → ℕ)) := GenX.xletsCompC xs cs.vm cs.t cs.nv

/-! ## The node specifications -/

/--
 **The specification of an expression node** (`RESpec` at two widths): from a state holding `cs`,
the code compiles the word expression `wex F x ctx`, leaves the register of its value in `SR d`, appends the
tape of its gates, keeps the frame, at the counted cost of the template evaluation plus the wide constants
`Kx · szRE x · reBg · cB Zb` plus the traffic at the index width `F.Z`.
-/
def RESpecV (Y : Lay) (F : Fx) (Zb Kx : ℕ) (x : RT.RE) (L d : ℕ) (P : Prog) : Prop :=
  L + d + szRE x ≤ Y.D →
  ∀ (ctx bctx : List ℕ) (cs : CS) (s : St), ctx.length = L → Bnd ctx bctx → D12.reLtV F.E F.Z Zb ctx x →
    (wex F x ctx).VarsLt cs.t → Good F cs → Fit F (cs.nextE F (wex F x ctx)) → RelV Y F Zb cs s →
    CtxAt s Y.CB ctx →
    RelV Y F Zb (cs.nextE F (wex F x ctx)) (P.run s).val ∧ Good F (cs.nextE F (wex F x ctx)) ∧
    (P.run s).val.reg (Y.SR d) = cs.res (wex F x ctx) ∧
    (P.run s).val.out = s.out ++ tp F (cs.wc F (cs.ins (wex F x ctx))).val.1 ∧ Fr Y L d s (P.run s).val ∧
    Win F.W cs.nv (cs.nextE F (wex F x ctx)).nv s (P.run s).val ∧
    (P.run s).cost ≤ (x.evalC F.E F.sh ctx).cost + Kx * szRE x * D12.reBg F.E F.Z ctx x * cB Zb +
      Kx * (szRE x * (x.ob F.E bctx + 1) + (cs.wc F (cs.ins (wex F x ctx))).val.1.length +
        (cs.ins (wex F x ctx)).length * (F.W + 1)) * (F.v + cB F.Z)

/--
 **The specification of an entry node** (`XTSpec` at two widths; the counted let-compile in place
of the counted compile).
-/
def XTSpecV (Y : Lay) (F : Fx) (Zb Kx : ℕ) (x : RT.XT) (L d : ℕ) (P : Prog) : Prop :=
  L + d + szXT x ≤ Y.D →
  ∀ (ctx bctx : List ℕ) (cs : CS) (s : St), ctx.length = L → Bnd ctx bctx → D12.xtLtV F.E F.Z Zb ctx x →
    XLetsOK [xent F x ctx] cs.t → Good F cs → Fit F (cs.next F [xent F x ctx]) → RelV Y F Zb cs s →
    CtxAt s Y.CB ctx →
    RelV Y F Zb (cs.next F [xent F x ctx]) (P.run s).val ∧ Good F (cs.next F [xent F x ctx]) ∧
    (P.run s).val.out = s.out ++ tp F (cs.cc F [xent F x ctx]).val.1.1 ∧ Fr Y L d s (P.run s).val ∧
    Win F.W cs.nv (cs.next F [xent F x ctx]).nv s (P.run s).val ∧
    (P.run s).cost ≤ (x.evalC F.E F.sh ctx).cost + (lcC cs [xent F x ctx]).cost +
      Kx * szXT x * D12.xtBg F.E F.Z ctx x * cB Zb +
      Kx * (szXT x * (x.ob F.E bctx + 1) + (cs.cc F [xent F x ctx]).val.1.1.length +
        (cs.cc F [xent F x ctx]).val.2.1.length * (F.W + 1)) * (F.v + cB F.Z)

/--
 **The specification of a program node** (`XPSpec` at two widths; the counted let-compile in
place of the counted compile).
-/
def XPSpecV (Y : Lay) (F : Fx) (Zb Kx : ℕ) (q : RT.XP) (L d : ℕ) (P : Prog) : Prop :=
  L + d + szXP q ≤ Y.D →
  ∀ (ctx bctx : List ℕ) (cs : CS) (s : St), ctx.length = L → Bnd ctx bctx → D12.xpLtV F.E F.Z Zb ctx q →
    XLetsOK (ent F q ctx) cs.t → Good F cs → Fit F (cs.next F (ent F q ctx)) → RelV Y F Zb cs s →
    CtxAt s Y.CB ctx →
    RelV Y F Zb (cs.next F (ent F q ctx)) (P.run s).val ∧ Good F (cs.next F (ent F q ctx)) ∧
    (P.run s).val.out = s.out ++ tp F (cs.cc F (ent F q ctx)).val.1.1 ∧ Fr Y L d s (P.run s).val ∧
    Win F.W cs.nv (cs.next F (ent F q ctx)).nv s (P.run s).val ∧
    (P.run s).cost ≤ (q.evalC F.E F.sh ctx).cost + (lcC cs (ent F q ctx)).cost +
      Kx * szXP q * D12.xpBg F.E F.Z ctx q * cB Zb +
      Kx * (szXP q * (q.ob F.E bctx + 1) + (cs.cc F (ent F q ctx)).val.1.1.length +
        (cs.cc F (ent F q ctx)).val.2.1.length * (F.W + 1)) * (F.v + cB F.Z)

/-! ## The let-compile over appended entries and the gate compile it feeds -/

/-- The compile is the let-compile followed by the gate compile of its instructions. -/
theorem cc_eq_lc (F : Fx) (cs : CS) (xs : List XE) :
    (cs.cc F xs).val.2 = (lcC cs xs).val ∧
    (cs.cc F xs).val.1 = (cs.wc F (lcC cs xs).val.1).val ∧
    (cs.cc F xs).cost = (lcC cs xs).cost + (cs.wc F (lcC cs xs).val.1).cost := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [CS.cc, compC, lcC, CS.wc, cost_bind, cost_pure]
  omega

/-- **The let-compile over appended entries** (cost additive; the second part from the compile state after
the first). -/
theorem lc_append (F : Fx) (cs : CS) (xs ys : List XE) :
    (lcC cs (xs ++ ys)).cost = (lcC cs xs).cost + (lcC (cs.next F xs) ys).cost := by
  obtain ⟨-, l2⟩ := xletsCompC_append xs ys cs.vm cs.t cs.nv
  exact l2

end HV

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis
