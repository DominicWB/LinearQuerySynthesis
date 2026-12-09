import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Defs
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue2
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lib

set_option autoImplicit false

/-! Supporting definitions and lemmas (`twin_machine`, `natAbs_lt_of_le`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC

/--  **The uniform cost lemma (the machine).** -/
theorem twin_machine {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) {Z : ℕ} {xs : List ℤ} {m : Mem} {s : St}
    (hk : xs.length = k) (hp : pre xs m) (hB : B xs ≤ Z) (hlit : T.lmax ≤ Z)
    (hd : 3 + k + T.depth < 2 ^ Z) (hE : EnvB Z xs) (hM : MemB Z m) (h1 : m.buf.length + W xs < 2 ^ Z)
    (h2 : m.heap.length + W xs < 2 ^ Z) (hI : Inv xs m s) :
    Inv xs (T.run xs m) ((LP.comp k T).run s).val ∧ (T.run xs m).buf = m.buf ++ out xs m ∧
      MemB Z (T.run xs m) ∧ ((LP.comp k T).run s).val.out = s.out ∧
      ((LP.comp k T).run s).cost ≤ W xs * Kc Z := by
  have hF := h.fits Z xs m hk hp hB hE hM h1 h2
  have hL : T.Lit Z := lit_of_lmax T (lt_of_le_of_lt hlit Nat.lt_two_pow_self)
  have hS := comp_spec Z T k xs m s hk h.ws hL hd hE hM hI hF.1
  have hw := h.work xs m hk hp
  refine ⟨hS.1, h.run xs m hk hp, hF.2, hS.2.2.1, hS.2.2.2.trans (Nat.mul_le_mul_right _ hw)⟩




/-! ## Bounds -/


theorem natAbs_lt_of_le {x : ℤ} {y Z : ℕ} (h0 : 0 ≤ x) (h : x ≤ y) (hy : y < 2 ^ Z) : x.natAbs < 2 ^ Z := by
  omega


end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
