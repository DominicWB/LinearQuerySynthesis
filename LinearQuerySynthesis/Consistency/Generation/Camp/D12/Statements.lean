import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

/-!
# Two-width template compiler interfaces for `O(S v²)` generation (Theorem A.2)

Separates the small wire-identifier width `Zs` (for indices, wire numbers, and word positions) from the
large constant width `Zb` (for wide integer constants `.cst z`) so per-gate compilation pays `O(v²)`
instead of `O(W²)` per gate:

* `CstV`: machine twin for a single constant instruction using divide-and-conquer bit extraction (avoiding
  `2^W`), with cost `K ((W + 1)(v + cB Zs) + (size |c| + 1)²)`;
* `B2V`: instruction-layer compiler at the small width `Zs` matching the value of `xcompInsC`;
* `reLtV` / `xtLtV` / `xpLtV`: two-width bounds keeping all template values below `2^Zs` except wide
  integer constants (`.cst z`), which stay below `2^Zb`;
* `reBg` / `xtBg` / `xpBg`: counts of wide-constant evaluations along a template run;
* `stepV`: value-preserving template step (`stepV_val`, `stepV_cost`);
* `F1bV`: two-width template compiler interface with cost
  `K (szXP q (ob + 1) + gates + (instrs + 1)(W + 1))(v + cB Zs) + K szXP q bg cB Zb`;
* `EVC2`: two-width counted template evaluation (`ob · cB Zs + szXP q · bg · cB Zb`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i

/-!  ## Per-kind conditions (verbatim copies of `B2.Reads`, `B2.RowsW`) -/

/-- the per-kind read condition. -/
def Reads (Z : ℕ) : XK → ℕ → ℕ → ℕ → Prop
  | .cst, _, _, _ => True
  | .add, i, j, m => i < m ∧ j < m
  | .sub, i, j, m => i < m ∧ j < m
  | .mul, i, j, m => i < m ∧ j < m
  | .sar, i, j, m => i < m ∧ j < 2 ^ Z
  | .div, i, j, m => i < m ∧ j < m
  | .sqrt, i, _, m => i < m

/--  the rows-read-have-width-`W` condition (verbatim copy of `IBC.B2.RowsW`). -/
def RowsW (W : ℕ) (R : ℕ → List ℕ) : XK → ℕ → ℕ → Prop
  | .cst, _, _ => True
  | .add, i, j => (R i).length = W ∧ (R j).length = W
  | .sub, i, j => (R i).length = W ∧ (R j).length = W
  | .mul, i, j => (R i).length = W ∧ (R j).length = W
  | .sar, i, _ => (R i).length = W
  | .div, i, j => (R i).length = W ∧ (R j).length = W
  | .sqrt, i, _ => (R i).length = W

/-- The extra charge of a constant instruction: `(size |c| + 1)²` for `cst`, nothing for the other kinds. -/
def cstW : XK → ℤ → ℕ
  | .cst, c => (c.natAbs.size + 1) ^ 2
  | _, _ => 0

/-!  ## One constant instruction, divide-and-conquer bit extraction -/

/--
 **The constant twin**. Appendix H.5, “Evaluation and generation”: the public constants are part of the work counted in
`S`; their bits are written by fixed loops. One program family `P b a` writes the `W` constant gates of the
instruction `cst c` (the value of the package's `xcompInsC`: `natG W (c mod 2^W)`, wires `k, …, k + W - 1`),
stores the result word at row `m`, advances the gate counter by `W`, and keeps the frame, at index width `Zs`,
within `K ((W + 1)(v + cB Zs) + (size |c| + 1)²)`. No register holds `2^W` and no hypothesis bounds `W` or `c`
against `Zs` beyond the word rows: the bits of `|c|` are found by squaring `P₀ = 2`, `P_{i+1} = P_i²` past `|c|`
and splitting chunks `x ↦ (x mod P_i, x div P_i)` in place (time `O((size |c|)²)`), a negative `c` through
`P_k + c` with sign bits `1` above. Twin against `pure` of the value: the package's counted compile
(`emodI c 2^W`, `natGC`) is not charged.
-/
def CstV (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 2 ≤ a → ∀ (Zs v W z0 z1 k m : ℕ) (c : ℤ) (R : ℕ → List ℕ),
    b + a < 2 ^ Zs → (m + 2) * (W + 1) < 2 ^ Zs → k + W < 2 ^ Zs →
    Twin Zs b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = W ∧ s.reg (b + 5) = m ∧ s.reg (b + 8) = c)
      (P b a) (pure (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.ins .cst 0 0 c)).val) Prod.fst (m * W) Prod.snd
      (K * ((W + 1) * (v + cB Zs) + (c.natAbs.size + 1) ^ 2))


/-!  ## The instruction layer at the small width -/

/--
**The instruction layer at one small width**. `B2R`
with `Z` the index width `Zs`, without the register `b + 4 = 2^W`, without `W < Z` and `|c| < 2^Z`, and against
the value of `xcompInsC` (`pure`), its counted compile moved into the traffic
`K (gates + W + 1)(v + cB Zs) + K cstW κ c`. The six non-constant kinds are the twins at `Z:= Zs` (`xcompInsC_cost_sharp` bounds their counted compile); the constant kind is `CstV`.
-/
def B2V (P : XK → ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ κ b a, 2 ≤ a →
    ∀ (Zs v W z0 z1 k m i j : ℕ) (c : ℤ) (R : ℕ → List ℕ), Reads Zs κ i j m →
      b + a < 2 ^ Zs → (m + 2) * (W + 1) < 2 ^ Zs →
      z0 < 2 ^ Zs → z1 < 2 ^ Zs → (∀ l < m, ∀ x ∈ R l, x < 2 ^ Zs) →
      k + (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length < 2 ^ Zs →
      (RowsW W R κ i j → (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.2.length = W) ∧
      Twin Zs b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = W ∧ s.reg (b + 2) = z0 ∧
          s.reg (b + 3) = z1 ∧ s.reg (b + 5) = m ∧ s.reg (b + 6) = i ∧
          s.reg (b + 7) = j ∧ s.reg (b + 8) = c ∧ Rows s W m R)
        (P κ b a) (pure (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val) Prod.fst (m * W) Prod.snd
        (K * ((GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length + W + 1) * (v + cB Zs) +
          K * cstW κ c)


/-! ## Two-width bounds and the count of wide constants -/

/-- **Two-width bound of an expression template**: every natural-number template below `2^Zs`, every integer
constant `.cst z` below `2^Zb` (`RT.RE.Lt` with the constants at the wide width). -/
def reLtV (E : Env) (Zs Zb : ℕ) : List ℕ → RT.RE → Prop
  | ctx, .var a => a.Lt E ctx Zs
  | ctx, .cst z => z.Lt E ctx Zb
  | ctx, .add x y => reLtV E Zs Zb ctx x ∧ reLtV E Zs Zb ctx y
  | ctx, .sub x y => reLtV E Zs Zb ctx x ∧ reLtV E Zs Zb ctx y
  | ctx, .mul x y => reLtV E Zs Zb ctx x ∧ reLtV E Zs Zb ctx y
  | ctx, .sar x c => reLtV E Zs Zb ctx x ∧ c.Lt E ctx Zs
  | ctx, .sumE m t => m.Lt E ctx Zs ∧ ∀ r < m.eval E ctx, reLtV E Zs Zb (ctx ++ [r]) t
  | ctx, .sumF m t => m.Lt E ctx Zs ∧ ∀ r < m.eval E ctx, reLtV E Zs Zb (ctx ++ [r]) t
  | ctx, .ite _ x y a b => x.Lt E ctx Zs ∧ y.Lt E ctx Zs ∧ reLtV E Zs Zb ctx a ∧ reLtV E Zs Zb ctx b
  | ctx, .letN a t => a.Lt E ctx Zs ∧ reLtV E Zs Zb (ctx ++ [a.eval E ctx]) t

/-- Two-width bound of an entry template (`RT.XT.Lt` with `reLtV`). -/
def xtLtV (E : Env) (Zs Zb : ℕ) : List ℕ → RT.XT → Prop
  | ctx, .e t => reLtV E Zs Zb ctx t
  | ctx, .div a c => a.Lt E ctx Zs ∧ c.Lt E ctx Zs
  | ctx, .sqrt a => a.Lt E ctx Zs
  | ctx, .ite _ x y a b => x.Lt E ctx Zs ∧ y.Lt E ctx Zs ∧ xtLtV E Zs Zb ctx a ∧ xtLtV E Zs Zb ctx b

/-- **Two-width bound of a program template** (`RT.XP.Lt` with `xtLtV`). -/
def xpLtV (E : Env) (Zs Zb : ℕ) : List ℕ → RT.XP → Prop
  | _, .nil => True
  | ctx, .one t => xtLtV E Zs Zb ctx t
  | ctx, .app p q => xpLtV E Zs Zb ctx p ∧ xpLtV E Zs Zb ctx q
  | ctx, .ofFn m t => m.Lt E ctx Zs ∧ ∀ u < m.eval E ctx, xtLtV E Zs Zb (ctx ++ [u]) t
  | ctx, .loop m q => m.Lt E ctx Zs ∧ ∀ u < m.eval E ctx, xpLtV E Zs Zb (ctx ++ [u]) q
  | ctx, .letN a q => a.Lt E ctx Zs ∧ xpLtV E Zs Zb (ctx ++ [a.eval E ctx]) q

open Classical in
/-- **The wide constants of an expression template**: the constant evaluations `.cst z`, along the actual
evaluation (loops over their actual counts, the branch taken), whose template is not below `2^Zs`. -/
noncomputable def reBg (E : Env) (Zs : ℕ) : List ℕ → RT.RE → ℕ
  | _, .var _ => 0
  | ctx, .cst z => if z.Lt E ctx Zs then 0 else 1
  | ctx, .add x y => reBg E Zs ctx x + reBg E Zs ctx y
  | ctx, .sub x y => reBg E Zs ctx x + reBg E Zs ctx y
  | ctx, .mul x y => reBg E Zs ctx x + reBg E Zs ctx y
  | ctx, .sar x _ => reBg E Zs ctx x
  | ctx, .sumE m t => ((List.range (m.eval E ctx)).map fun r => reBg E Zs (ctx ++ [r]) t).sum
  | ctx, .sumF m t => ((List.range (m.eval E ctx)).map fun r => reBg E Zs (ctx ++ [r]) t).sum
  | ctx, .ite c x y a b => if c.test (x.eval E ctx) (y.eval E ctx) then reBg E Zs ctx a else reBg E Zs ctx b
  | ctx, .letN a t => reBg E Zs (ctx ++ [a.eval E ctx]) t

/-- The wide constants of an entry template. -/
noncomputable def xtBg (E : Env) (Zs : ℕ) : List ℕ → RT.XT → ℕ
  | ctx, .e t => reBg E Zs ctx t
  | _, .div _ _ => 0
  | _, .sqrt _ => 0
  | ctx, .ite c x y a b => if c.test (x.eval E ctx) (y.eval E ctx) then xtBg E Zs ctx a else xtBg E Zs ctx b

/-- **The wide constants of a program template.** -/
noncomputable def xpBg (E : Env) (Zs : ℕ) : List ℕ → RT.XP → ℕ
  | _, .nil => 0
  | ctx, .one t => xtBg E Zs ctx t
  | ctx, .app p q => xpBg E Zs ctx p + xpBg E Zs ctx q
  | ctx, .ofFn m t => ((List.range (m.eval E ctx)).map fun u => xtBg E Zs (ctx ++ [u]) t).sum
  | ctx, .loop m q => ((List.range (m.eval E ctx)).map fun u => xpBg E Zs (ctx ++ [u]) q).sum
  | ctx, .letN a q => xpBg E Zs (ctx ++ [a.eval E ctx]) q

/-! ## The compile step with the gate compile uncounted -/

/-- **One compile step, gate compile uncounted**: `stepC` (`LinearQuerySynthesis/Consistency/Generation/Camp/D1/Interfaces.lean`) with the counted template
evaluation and let-compile, and the value of the gate compile (its machine cost is the traffic of `F1bV`). -/
def stepV (E : Env) (sh : ℕ) (q : RT.XP) (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    Cnt ((List Gt × (ℕ → List ℕ)) × (List XIns × (ℕ → ℕ))) := do
  let xs ← q.evalC E sh []
  let r ← GenX.xletsCompC xs vm t nv
  pure ((GenX.xcompWC W z0 z1 (2 ^ W) k R nv r.1).val, r)

/-- `stepV` has the value of `stepC`. -/
theorem stepV_val (E : Env) (sh : ℕ) (q : RT.XP) (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    (stepV E sh q W z0 z1 k R vm t nv).val = (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val :=
  rfl

/-- The counted cost of `stepV`: the template evaluation and the let-compile. -/
theorem stepV_cost (E : Env) (sh : ℕ) (q : RT.XP) (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    (stepV E sh q W z0 z1 k R vm t nv).cost =
      (q.evalC E sh []).cost + (GenX.xletsCompC (q.evalC E sh []).val vm t nv).cost := by
  simp [stepV]

/-! ## Section definitions (`F1bV`) -/

/--
**F1b at two widths**. `F1bStmtZ` with:
* the index width `Zs` (registers, arrays, wire identifiers, word positions, variables, natural-number templates;
 `Zi`) in the frame, the emission context and the traffic, and the wide width `Zb ≥ Zs` only for the
 integer constants (`xpLtV`); the wide constant evaluations, `xpBg E Zs [] q` of them, are charged
 `K szXP q cB Zb` each (`F1a_ZE_sz` is per call in its width);
* no register `b + 4 = 2^W`, no hypothesis `W < Z`;
* `Sim` against `stepV`: gate-compilation cost is accounted for in the machine traffic bound rather than inside the counted template cost.
-/
def F1bV : Prop :=
  ∃ (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (K : ℕ),
    ∀ (g T : ℕ) (q : RT.XP) (b a : ℕ), 64 ≤ b → g + 2 + 2 * T ≤ a → 3 ≤ g →
    ∀ (Zs Zb v sh W z0 z1 k t nv : ℕ) (E : Env) (R : ℕ → List ℕ) (vm : ℕ → ℕ),
      1 ≤ W → Zs ≤ Zb → b + a + 8 * (szXP q + 1) < 2 ^ Zs → sh < 2 ^ Zs → xpLtV E Zs Zb [] q →
      E.TabOK → XLetsOK ((q.eval E []).map (XE.shift sh)) t → (∀ u < t, vm u < nv) →
      t + (q.eval E []).length < 2 ^ Zs →
      z0 < k → z1 < k → (∀ l < nv, ∀ x ∈ R l, x < k) →
      k + ((stepV E sh q W z0 z1 k R vm t nv).val.1.1.length +
        (nv + (stepV E sh q W z0 z1 k R vm t nv).val.2.1.length + 2) * (W + 1)) < 2 ^ Zs →
      ∀ (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ),
        Sim (fun s => ECtx Zs s v kr B tab e ∧ EnvAt s g T E ∧ s.reg b = k ∧ s.reg (b + 1) = W ∧
            s.reg (b + 2) = z0 ∧ s.reg (b + 3) = z1 ∧ s.reg (b + 5) = t ∧
            s.reg (b + 6) = nv ∧ s.reg (b + 7) = sh ∧ Rows s W nv R ∧
            ∀ i, s.arr 2 i = (vm i : ℤ) - i)
          (P g T q b a) (stepV E sh q W z0 z1 k R vm t nv)
          (fun r s s' => s'.out = s.out ++ tapeOf e v kr B tab r.1.1 ∧
            s'.reg b = k + r.1.1.length ∧ s'.reg (b + 5) = t + (q.eval E []).length ∧
            s'.reg (b + 6) = nv + r.2.1.length ∧ Rows s' W (nv + r.2.1.length) r.1.2 ∧
            (∀ i, s'.arr 2 i = (r.2.2 i : ℤ) - i) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
            (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) ∧
            (∀ x, (x < nv * W ∨ (nv + r.2.1.length) * W ≤ x) → s'.arr 1 x = s.arr 1 x) ∧
            s'.reg (b + 1) = W ∧ s'.reg (b + 2) = z0 ∧ s'.reg (b + 3) = z1 ∧ s'.reg (b + 7) = sh)
          (fun _ => K * (szXP q * (RT.XP.ob E [] q + 1) +
            (stepV E sh q W z0 z1 k R vm t nv).val.1.1.length +
            ((stepV E sh q W z0 z1 k R vm t nv).val.2.1.length + 1) * (W + 1)) * (v + cB Zs) +
            K * szXP q * xpBg E Zs [] q * cB Zb)


/-!  ## The counted template evaluation at two widths -/

/--
 **The counted evaluation at two widths**: the package's `RT.XP.cost_le`
(`Refined/GenTmpl.lean`, `ob · cB Z` at one width) with the constants at the wide width: the wide constant
evaluations cost `szXP q · cB Zb` each, everything else `ob · cB Zs`.
-/
def EVC2 : Prop :=
  ∀ (E : Env) (Zs Zb sh : ℕ) (q : RT.XP) (ctx bctx : List ℕ),
    E.TabOK → 1 ≤ Zs → Zs ≤ Zb → sh < 2 ^ Zs → Bnd ctx bctx → xpLtV E Zs Zb ctx q →
    (q.evalC E sh ctx).cost ≤ RT.XP.ob E bctx q * cB Zs + szXP q * xpBg E Zs ctx q * cB Zb



end D12

end IBC

end LinearQuerySynthesis

