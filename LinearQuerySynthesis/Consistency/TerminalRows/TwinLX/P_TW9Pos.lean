import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Kit
set_option autoImplicit false

/-! Supporting definitions and lemmas (`V`, `natAbs_lt'`). -/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC

abbrev V (i : ℕ) : Atom := .var i


section Tables

variable {Wd K n G : ℕ} (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ)


end Tables

section Body

variable {Wd K n G : ℕ} (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ) (dflt N aD aP aW : ℕ)
  {m : Mem}


attribute [local simp] LProg.run LProg.work LProg.Fits Atom.ev Op.app List.cons_append
  List.nil_append List.getD_cons_succ List.getD_cons_zero Int.natAbs_mul Int.natAbs_natCast


theorem natAbs_lt' {x : ℤ} {B : ℕ} (h0 : 0 ≤ x) (h1 : x < (B : ℤ)) : x.natAbs < B := by omega

/-- Close the bit bounds: split the conjunction, then each conjunct by `omega` (absolute values
through `natAbs_lt'`). -/
macro "fits_close" : tactic => `(tactic| (repeat' apply And.intro) <;>
  first | assumption | exact natAbs_lt' (by omega) (by push_cast; omega) | omega)


end Body

section Loop

variable {Wd K n G : ℕ} (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → ℕ) (dflt N aD aP aW : ℕ)


end Loop


end TW9

end TwinLX

end LinearQuerySynthesis

