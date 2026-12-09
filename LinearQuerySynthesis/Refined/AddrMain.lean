/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrBit
import LinearQuerySynthesis.Refined.AddrReloc

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# A Boolean circuit for the refined oracle bit on raw addresses

* **`AddrP.oracleCirc n p Uin`**: one straight-line Boolean circuit (constant, `NOT`, `AND`, `XOR`
  gates) on the `PrmB.width n p` bits of an address, with the dyadic input matrix `Uin` hard-wired:
  the compiled program `AddrP.prog` at the word length `Wh`, relocated to read the address bits.
* `oracleCirc_eval`: on every address its output is the parity of the value selected by the
  program.
* **`oracleCirc_bit`**: for every admissible input and every address whose tag is not a lookup
  site, is a site `(0, c)` with `c ≥ 2`, or is a permutation site `(l, 6)`, `(l, 7)` of a level
  `l ≥ 1`, the output is `PrmB.oracleBit n p Uin a`.
* `oracleCirc_gates`: at most `2 + 32 Wh² · size` gates.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrP

open SLC XC Exec Bin ChainC

section Circuit

variable (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/-- The compiled word circuit of the program. -/
noncomputable def wordCirc : List Gt :=
  xwcirc (PrmB.Wh n p) (nIn n p) (xletsProg (nIn n p) (prog n p (Mtop n p Uin)))

/-- The output wire of the word circuit: the low bit of the word of the selected parity. -/
noncomputable def wordOut : ℕ :=
  (xwout (PrmB.Wh n p) (nIn n p) (xletsProg (nIn n p) (prog n p (Mtop n p Uin)))
    (xletsReg (nIn n p) (prog n p (Mtop n p Uin)) (outPos n p))).headD 0

/-- **The Boolean circuit of the refined oracle bit** on the bits of an address, for the input
matrix `Uin` (hard-wired). -/
noncomputable def oracleCirc : BCirc (PrmB.width n p) where
  gates := (wordCirc n p Uin).map (Gt.reloc (relocW (PrmB.Wh n p) (nIn n p * PrmB.Wh n p) (nIn n p)))
  out := relocW (PrmB.Wh n p) (nIn n p * PrmB.Wh n p) (nIn n p) (wordOut n p Uin)

end Circuit

section Correct

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

theorem bit_of_holds {w : ℕ → ZMod 2} {ws : List ℕ} {W : ℕ} {v : ℤ} (h : Holds w ws W v)
    (hW : 1 ≤ W) : w (ws.headD 0) = (v : ZMod 2) := by
  obtain ⟨hlen, hnum⟩ := h
  cases ws with
  | nil => simp at hlen; omega
  | cons o rest =>
    simp only [List.headD_cons]
    have h1 : numW w (o :: rest) = (w o).val + 2 * numW w rest := rfl
    have hv2 : (w o).val < 2 := ZMod.val_lt (w o)
    have h2 : ((w o).val : ℤ) = v % 2 := by
      have e1 : ((numW w (o :: rest) : ℕ) : ℤ) % 2 = ((w o).val : ℤ) := by
        rw [h1]; push_cast; omega
      have hd : (2 : ℤ) ∣ 2 ^ W := dvd_pow_self 2 (by omega)
      rw [← e1, hnum, Int.emod_emod_of_dvd _ hd]
    rw [← ZMod.natCast_zmod_val (w o), ← Int.cast_natCast, h2]
    exact_mod_cast ZMod.intCast_mod v 2

theorem inp_eq (a : Fin (PrmB.width n p) → ZMod 2) :
    (fun t => if h : t < PrmB.width n p then a ⟨t, h⟩ else 0) =
      (fun t => if t < nIn n p then ((inp n p a t : ℤ) : ZMod 2) else 0) := by
  funext t
  by_cases h : t < nIn n p
  · rw [dite_eq_left h, ite_eq_left h, inp, dite_eq_left h, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [dite_eq_right h, ite_eq_right h]

/-- **The output of the circuit** is the parity of the value selected by the program. -/
theorem oracleCirc_eval (hA : Adm n p Uin) (a : Fin (PrmB.width n p) → ZMod 2) :
    (oracleCirc n p Uin).eval a = ((G n p Uin a (outPos n p) : ℤ) : ZMod 2) := by
  obtain ⟨c1, c2, -⟩ := prog_circuit a hA
  have hW1 : 1 ≤ PrmB.Wh n p := by have := Wh_ge n p; omega
  have hne : 0 < (wordCirc n p Uin).length := by simp [wordCirc, xwcirc]
  have h0 : (wordCirc n p Uin)[0] = Gt.const 0 := rfl
  have hx : ∀ i < nIn n p, inp n p a i = 0 ∨ inp n p a i = 1 := fun i hi => by
    rw [← G_inp (Uin := Uin) a hi]; exact G_bit01 a hi
  have hout : outPos n p < nIn n p + (prog n p (Mtop n p Uin)).length := by
    unfold prog outPos
    simp only [List.length_append, List.length_map, decP_length, valP_length, adP_length,
      permP_length, finP_length]
    unfold oR oP oA oV
    omega
  unfold BCirc.eval oracleCirc
  simp only []
  rw [inp_eq a]
  show run (fun t => if t < nIn n p then ((inp n p a t : ℤ) : ZMod 2) else 0) (nIn n p)
    ((wordCirc n p Uin).map (Gt.reloc (relocW (PrmB.Wh n p) (nIn n p * PrmB.Wh n p) (nIn n p))))
    (relocW (PrmB.Wh n p) (nIn n p * PrmB.Wh n p) (nIn n p) (wordOut n p Uin)) = _
  rw [run_relocate (gs := wordCirc n p Uin) hW1 c1 hne h0 (inp n p a) hx]
  exact bit_of_holds (c2 _ hout) hW1

/-- **The circuit computes the refined oracle bit** at every address whose tag is not a lookup
site, is a site `(0, c)` with `c ≥ 2`, or is a permutation site `(l, 6)`, `(l, 7)` of a level
`1 ≤ l ≤ J`; the tag of the address is `τ = ⌊v / (2^n c_R)⌋` for its number `v`. -/
theorem oracleCirc_bit (hA : Adm n p Uin) (a : Fin (PrmB.width n p) → ZMod 2)
    (hcase : (Prm.J n + 1) * 8 ≤ τv n p a ∨ (τv n p a < 8 ∧ 2 ≤ τv n p a % 8) ∨
      (8 ≤ τv n p a ∧ τv n p a < (Prm.J n + 1) * 8 ∧ (τv n p a % 8 = 6 ∨ τv n p a % 8 = 7))) :
    (oracleCirc n p Uin).eval a = PrmB.oracleBit n p Uin a := by
  rw [oracleCirc_eval hA a]
  rcases hcase with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact (bit_idle a hA h).symm
  · exact (bit_zero a hA (c := ⟨τv n p a % 8, Nat.mod_lt _ (by norm_num)⟩) h2 (by
      show τv n p a = 8 * 0 + τv n p a % 8
      omega)).symm
  · obtain ⟨i, hi⟩ : ∃ i, τv n p a / 8 = i + 1 := ⟨τv n p a / 8 - 1, by omega⟩
    exact (bit_perm a hA (i := i) (by omega) (c := ⟨τv n p a % 8, Nat.mod_lt _ (by norm_num)⟩)
      (by rcases h3 with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext h)
      (by show τv n p a = 8 * (i + 1) + τv n p a % 8; omega)).symm

/-- The number of gates of the circuit. -/
theorem oracleCirc_gates (hA : Adm n p Uin) :
    (oracleCirc n p Uin).gates.length ≤
      2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (prog n p (Mtop n p Uin)) := by
  obtain ⟨a⟩ : Nonempty (Fin (PrmB.width n p) → ZMod 2) := ⟨fun _ => 0⟩
  have := (prog_circuit a hA).2.2
  simp only [oracleCirc, List.length_map]
  exact this

end Correct

end AddrP

end Refined

end LinearQuerySynthesis
