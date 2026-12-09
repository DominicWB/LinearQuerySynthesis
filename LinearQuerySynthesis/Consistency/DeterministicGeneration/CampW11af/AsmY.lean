import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.WordY
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1bVHolds
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.NodesY
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Pure

set_option autoImplicit false

/-!
# Boolean-block template step assembly helpers (`BlocksOK`, `BlocksHold`)

Defines the step-layout invariants and block-leaf interface (`BlocksOK`, `BlocksHold`) for compiling a
template `q` with Boolean blocks in the layout `⟨g, T, b, a + 2, szYP q, …⟩` (with cache arrays `a, a + 1`,
clearing via `LeafC.clr`, and template compilation via `codeYP`). The width-hinted step interface `F1bVYwH`
(with `s.reg 4 = Zs ∧ s.reg 5 = Zb`) is defined in `CampW11ah/StmtYwH.lean` and instantiated via
`GY.Block.step_of_three` in `Consistency/OptionRA1Endpoint.lean`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GY

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

/-- **The step program** of a template (layout `⟨g, T, b, a + 6, szYP q, PN, PZ, PB⟩`; the empty template, the
only one of size `≤ 2`, compiles to nothing). -/
def progY (lc : LeafC) (PN : ℕ → ℕ → ℕ → NE → ℕ → ℕ → ℕ → Prog) (PZ : ℕ → ℕ → ℕ → ZE → ℕ → ℕ → ℕ → Prog)
    (PB : XK → ℕ → ℕ → Prog) (g T : ℕ) (q : YP) (b a : ℕ) : Prog :=
  if szYP q ≤ 2 then .skip else
  .seq (mvi (b + 4) 0) (.seq (mvi (b + 7) 0)
    (.seq (lc.clr ⟨g, T, b, a + 6, szYP q, PN, PZ, PB⟩) (codeYP lc ⟨g, T, b, a + 6, szYP q, PN, PZ, PB⟩ q 0 0)))

theorem one_le_szAT : ∀ x : AT, 1 ≤ szAT x := by intro x; cases x <;> simp [szAT]
theorem one_le_szG1 : ∀ x : G1, 1 ≤ szG1 x := by intro x; cases x <;> simp [szG1]
theorem one_le_szGC : ∀ x : GC, 1 ≤ szGC x := by intro x; cases x <;> simp [szGC]

theorem two_le_szYT : ∀ x : YT, 2 ≤ szYT x := by
  intro x
  cases x with
  | wd t => have := one_le_szXT t; simp only [szYT]; omega
  | bc1 a g => have := one_le_szAT a; have := one_le_szG1 g; simp only [szYT]; omega
  | bcE a g => have := one_le_szAT a; have := one_le_szGC g; simp only [szYT]; omega
  | bcH a g h => have := one_le_szAT a; have := one_le_szGC g; simp only [szYT]; omega
  | raw a k => have := one_le_szAT a; have := one_le_szNE k; simp only [szYT]; omega
  | ite c x y a b => have := one_le_szNE x; simp only [szYT]; omega

/-- **The only template of size `≤ 2` is the empty one.** -/
theorem eq_nil_of_szYP_le {q : YP} (h : szYP q ≤ 2) : q = .nil := by
  cases q with
  | nil => rfl
  | one t => have := two_le_szYT t; simp only [szYP] at h; omega
  | app p r => have := one_le_szYP p; have := one_le_szYP r; simp only [szYP] at h; omega
  | ofFn m t => have := two_le_szYT t; have := one_le_szNE m; simp only [szYP] at h; omega
  | loop m r => have := one_le_szYP r; have := one_le_szNE m; simp only [szYP] at h; omega
  | letN a r => have := one_le_szYP r; have := one_le_szNE a; simp only [szYP] at h; omega

/-- `stepVY`'s gate compile is `ycompC` from the empty cache. -/
theorem stepVY_fst (E : Env) (q : YP) (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    (stepVY E q W z0 z1 k R vm t nv).1 =
      ((ycompC W z0 z1 k R nv none (YC.yletsComp (q.eval E []) vm t nv).1).1,
        (ycompC W z0 z1 k R nv none (YC.yletsComp (q.eval E []) vm t nv).1).2.1) :=
  ycomp_eq W z0 z1 _ k R nv none

/-- The share of the set-up (two register writes and the cache) in the traffic's extra instruction slot. -/
theorem le_succ_shareY {K Ki A G I W P B c X : ℕ} (hc : c ≤ P) (hK : Ki + 16 ≤ K)
    (h : X ≤ B + K * (A + G + I * (W + 1)) * P) :
    8 * c + (8 * c + (Ki * c + X)) ≤ K * (A + G + (I + 1) * (W + 1)) * P + B := by
  have e : K * (A + G + (I + 1) * (W + 1)) * P = K * (A + G + I * (W + 1)) * P + K * (W + 1) * P := by ring
  have h1 : (Ki + 16) * c ≤ K * (W + 1) * P := by
    calc (Ki + 16) * c ≤ K * P := Nat.mul_le_mul hK hc
      _ ≤ K * (W + 1) * P := Nat.mul_le_mul_right P (Nat.le_mul_of_pos_right K (by omega))
  have e2 : (Ki + 16) * c = 8 * c + 8 * c + Ki * c := by ring
  omega


/-- A larger traffic constant keeps an entry specification. -/
theorem YTSpecY.mono {Y : Lay} {F : Fx} {Zb Kx Kx' : ℕ} {CR : CRep} {x : YT} {L d : ℕ} {P : Prog}
    (hK : Kx ≤ Kx') (h : YTSpecY Y F Zb Kx CR x L d P) : YTSpecY Y F Zb Kx' CR x L d P := by
  intro hD ctx bctx y s hl hB hlt hbc hok hg hfit hrel hctx
  obtain ⟨r, g, o, f, w, k⟩ := h hD ctx bctx y s hl hB hlt hbc hok hg hfit hrel hctx
  refine ⟨r, g, o, f, w, le_trans k ?_⟩
  gcongr

/--  **The four Boolean-block leaves meet the entry specification** at `Y`, `F`. -/
def BlockAt (bc : Lay → YT → ℕ → ℕ → Prog) (CR : CRep) (Y : Lay) (F : Fx) (Zb Kx : ℕ) : Prop :=
  (∀ (a : AT) (g : G1) (L d : ℕ), YTSpecY Y F Zb Kx CR (.bc1 a g) L d (bc Y (.bc1 a g) L d)) ∧
    (∀ (a : AT) (g : GC) (L d : ℕ), YTSpecY Y F Zb Kx CR (.bcE a g) L d (bc Y (.bcE a g) L d)) ∧
    (∀ (a : AT) (g : GC) (h : NE) (L d : ℕ), YTSpecY Y F Zb Kx CR (.bcH a g h) L d (bc Y (.bcH a g h) L d)) ∧
    (∀ (a : AT) (k : NE) (L d : ℕ), YTSpecY Y F Zb Kx CR (.raw a k) L d (bc Y (.raw a k) L d))


end GY

end D11G

end IBC

end LinearQuerySynthesis
