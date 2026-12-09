import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Fold
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Pure

/-! # The added hypothesis `∀ u < t, vm u < nv` is kept by a step -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC Refined.GenS RandomSubcubic

namespace F1bW1i

/-- The result register of a compiled word expression is a variable's register or a new one. -/
theorem wcomp_reg_lt {env : ℕ → ℕ} {t : ℕ} :
    ∀ (e : WExp) (n : ℕ), e.VarsLt t → (∀ u < t, env u < n) → (e.comp env n).2 < n + (e.comp env n).1.length
  | .var u, n, h, henv => by simpa [WExp.comp] using henv u h
  | .cst _, n, _, _ => by simp [WExp.comp]
  | .add a b, n, _, _ => by simp only [WExp.comp, List.length_append, List.length_singleton]; omega
  | .sub a b, n, _, _ => by simp only [WExp.comp, List.length_append, List.length_singleton]; omega
  | .mul a b, n, _, _ => by simp only [WExp.comp, List.length_append, List.length_singleton]; omega
  | .sar a _, n, _, _ => by simp only [WExp.comp, List.length_append, List.length_singleton]; omega

theorem xcomp_reg_lt {env : ℕ → ℕ} {t : ℕ} (x : XE) (n : ℕ) (hx : x.VarsLt t) (henv : ∀ u < t, env u < n) :
    (x.comp env n).2 < n + (x.comp env n).1.length := by
  cases x with
  | e w => simpa [XE.comp] using wcomp_reg_lt w n hx henv
  | div a b => simp [XE.comp]
  | sqrt a => simp [XE.comp]


/-- **After a step, the next step's added hypothesis holds**: the variables below `t + |q.eval E []|` are
in registers below `nv + |instructions|`. -/
theorem stepC_vm_lt (E : Env) (sh : ℕ) (q : RT.XP) (W z0 z1 pW k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ)
    (t nv : ℕ) (hok : XLetsOK ((q.eval E []).map (XE.shift sh)) t) (hvm : ∀ u < t, vm u < nv) :
    ∀ u < t + (q.eval E []).length, (stepC E sh q W z0 z1 pW k R vm t nv).val.2.2 u <
      nv + (stepC E sh q W z0 z1 pW k R vm t nv).val.2.1.length := by
  intro u hu
  have h := _root_.LinearQuerySynthesis.IBC.W1k.xletsComp_reg_lt ((q.eval E []).map (XE.shift sh)) vm t nv hok hvm u (by simpa using hu)
  simpa [stepC, RT.XP.evalC_val, GenX.xletsCompC_val] using h

end F1bW1i

end IBC

end LinearQuerySynthesis

