import LinearQuerySynthesis.RandomSubcubic.GateRows
import LinearQuerySynthesis.RandomSubcubic.Screen
import LinearQuerySynthesis.Enum

/-! Public coding shared by the classical row updater and the quantum word
interpreter. Within each adjacent pair there are nine choices including idle.
The code carries the word itself; it is not an index into the proposal list. -/
namespace LinearQuerySynthesis.RandomSubcubic.GateFields
open Elem WordNumerics

/-- H, T and T† on either site, CNOT in either direction, and identity. -/
def localGate (m a : ℕ) : Option (EG (Fin m)) :=
  if h : a/9+1 < m then
    let l : Fin m := ⟨a/9, by omega⟩
    let r : Fin m := ⟨a/9+1,h⟩
    match a%9 with
    | 0 => some (.H l)
    | 1 => some (.H r)
    | 2 => some (.T l)
    | 3 => some (.T r)
    | 4 => some (.Tdg l)
    | 5 => some (.Tdg r)
    | 6 => some (.CNOT l r)
    | 7 => some (.CNOT r l)
    | _ => none
  else none

def radix (m : ℕ) := max 1 (9*(m-1))

/-- Use low-order digits for early instructions. -/
def code (m K : ℕ) (xs : List ℕ) := natBits K (Screen.wordRank (radix m) xs)

def decode {K : ℕ} (m g : ℕ) (w : Fin K → ZMod 2) : List (EG (Fin m)) :=
  (Screen.wordDigits (radix m) g (bitsNatFast w)).filterMap (localGate m)

theorem decode_code (m K : ℕ) (xs : List ℕ)
    (digits : ∀ x ∈ xs, x < radix m) (fits : (radix m)^xs.length ≤ 2^K) :
    decode m xs.length (code m K xs) = xs.filterMap (localGate m) := by
  have h := Screen.rank_wordDigits (radix m) (by unfold radix; omega) xs digits
  rw [decode, code, ← bitsNat_eq_fast, bitsNat_natBits (h.1.trans_le fits), h.2]

/-- The same code is read numerically by the classical circuit and as an
elementary word by the interpreter. -/
theorem classical_quantum {d m t K k : ℕ}
    (e : Fin d ≃ St (Fin m) ⊕ Fin t) (g : ℕ) (w : Fin K → ZMod 2)
    (X : ArrayPair d k) :
    value (run ((decode m g w).map (GateRows.row e)) X) =
      UndoBasis.eval (GateRows.physical e) (decode m g w) * value X :=
  GateRows.word_action e _ X

/-- The public padded word length `g` is independent of the number of candidates
and of the seed; because idle slots are filtered out by `decode`, the decoded
non-idle instruction count `(decode m g w).length` is seed-dependent and at most `g`. -/
theorem decode_length {K : ℕ} (m g : ℕ) (w : Fin K → ZMod 2) :
    (decode m g w).length ≤ g := by
  unfold decode
  exact (List.length_filterMap_le ..).trans_eq (Screen.wordDigits_length ..)

end LinearQuerySynthesis.RandomSubcubic.GateFields
