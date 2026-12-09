import LinearQuerySynthesis.Consistency.UniformQGen.TW17.Bnd
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Eus

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`kC`, `c5C`, `mul64`, `J8_pos`, `pow_N_le`, `core5_main`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP
open Elem Elem.GenQ

/-- The constant of the work of the grid at `Y = 400 N`: `250000 · 400^4`. -/
def kC : ℕ := 250000 * 400 ^ 4

/-- The constant of the twin of row T-core5, from the constants of the two TwinNum twins. -/
def c5C (Cp jp Cw jw : ℕ) : ℕ := 2 * (Cp + jp + Cw + jw) + 10 ^ 6 + kC + 2 ^ 21

theorem mul64 (A : ℕ) : 64 * 2 ^ A = 2 ^ (A + 6) := by
  rw [pow_add]
  norm_num
  ring

theorem J8_pos : 1 ≤ Prm.J 8 := by
  unfold Prm.J
  exact (Nat.find_pos _).2 (by simp)

theorem pow_N_le {N a j : ℕ} (hN : 1 ≤ N) (h : a ≤ j) : N ^ a ≤ N ^ j := Nat.pow_le_pow_right hN h

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in
/-- **The twin at one level**, under the guard `i + 1 ≤ J n`. -/
theorem core5_main (Tp Tw : LProg) (Cp jp Cw jw : ℕ)
    (hTp : ∀ n p : ℕ, IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
      (fun _ => Cp * (n + p + 1) ^ jp) (fun _ => Cp * (n + p + 1)))
    (hTw : ∀ (n p i : ℕ) (hi : i ≤ Prm.J n), IsTwin Tw 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
      (fun _ _ => [(Enum.card (WRE n p i) : ℤ)]) (fun _ => Cw * (n + p + 1) ^ jw) (fun _ => Cw * (n + p + 1)))
    (n p i : ℕ) (hJ : i + 1 ≤ Prm.J n) :
    IsTwin (TW17.topP Tp Tw TN.eusP) 3 (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c5E n p i)))
      (fun _ => c5C Cp jp Cw jw * (n + p + 1) ^ (jp + jw + 4)) (fun _ => c5C Cp jp Cw jw * (n + p + 1)) := by
  set N := n + p + 1 with hN
  set C := c5C Cp jp Cw jw with hC
  have hN1 : 1 ≤ N := by omega
  set L := Prm.L n p with hLdef
  have hL : L ≤ 191 * N := TW17.L_le n p
  have hE : estar L ≤ 383 * N := by have := TW17.estar_le L; omega
  have hnR : fieldDeg n ≤ N := by have := TW17.fieldDeg_le n; omega
  have hJn : Prm.J n ≤ 180 * n := Prm.J_le n
  -- the values of the TwinNum twins
  set Zp := (Cp + jp + 181) * N with hZp
  set Zw := (Cw + jw + 181) * N with hZw
  have hZp1 : 1 ≤ Zp := by rw [hZp]; nlinarith
  have hZw1 : 1 ≤ Zw := by rw [hZw]; nlinarith
  have hprm : ∀ x ∈ prmV n p, x.natAbs < 2 ^ Zp := by
    have h := (IBC.LP.TW17S.twin_vals (hTp n p) rfl).2 Zp (by rw [hZp]; nlinarith) ?_ ?_
    · exact h
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      have hZ : N ≤ Zp := by rw [hZp]; nlinarith
      rcases hy with rfl | rfl <;> simp only [Int.natAbs_natCast] <;>
        exact lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    · exact lt_of_lt_of_le (IBC.LP.TW17S.mul_pow_lt Cp jp N)
        (Nat.pow_le_pow_right (by norm_num) (by rw [hZp]; nlinarith))
  have hK1 : Prm.K₁ n p < 2 ^ Zp := by
    have := hprm (Prm.K₁ n p : ℤ) (by simp [prmV])
    simpa using this
  have hWPE : Enum.card (WPE n p) < 2 ^ Zp := by
    have := hprm (Enum.card (WPE n p) : ℤ) (by simp [prmV])
    simpa using this
  have hWRE : Enum.card (WRE n p (i + 1)) < 2 ^ Zw :=
    IBC.LP.TW17S.npi_lt (hTw n p (i + 1) hJ) (by omega)
  have hO' : rOff n p (i + 1) < 2 ^ (Zw + Zp) := IBC.LP.TW17S.add_lt_two_pow hWRE hWPE hZw1 hZp1
  have hCN : Zw + Zp ≤ C * N := by
    rw [hZw, hZp, hC, c5C, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hO : rOff n p (i + 1) < 2 ^ (C * N) := lt_of_lt_of_le hO' (Nat.pow_le_pow_right (by norm_num) hCN)
  have hCN1 : 180 * N ≤ C * N := Nat.mul_le_mul_right _ (by rw [hC, c5C]; omega)
  have hi1 : i + 1 < 2 ^ (C * N) := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  -- the bound of the grid's values
  have hQ : 11 * estar L + fieldDeg n * (L + 1) * (2 * L) + 9 * (2 * L) + 17 ≤ 10 ^ 5 * N ^ 3 := by
    have h1 : fieldDeg n * (L + 1) * (2 * L) ≤ N * (192 * N) * (382 * N) :=
      Nat.mul_le_mul (Nat.mul_le_mul hnR (by omega)) (by omega)
    have h3 : N ≤ N ^ 3 := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
    have h0 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN1
    have e : N * (192 * N) * (382 * N) = 73344 * N ^ 3 := by ring
    omega
  have hQ' : 11 * estar L + fieldDeg n * (L + 1) * (2 * L) + 9 * (2 * L) + 17 < 2 ^ (10 ^ 5 + N * 3) :=
    lt_of_le_of_lt hQ (IBC.LP.TW17S.mul_pow_lt _ _ _)
  have hOK : rOff n p (i + 1) + Prm.K₁ n p < 2 ^ (Zw + Zp + Zp) :=
    IBC.LP.TW17S.add_lt_two_pow hO' hK1 (by omega) hZp1
  have hVC0 : TW17.VC (estar L) (Prm.K₁ n p) (rOff n p (i + 1)) (fieldDeg n) L (2 * L) + 1 <
      2 ^ (Zw + Zp + Zp + (10 ^ 5 + N * 3)) := by
    have := IBC.LP.TW17S.add_lt_two_pow hOK hQ' (by omega) (by omega)
    unfold TW17.VC
    omega
  have hA : Zw + Zp + Zp + (10 ^ 5 + N * 3) + 6 ≤ C * N := by
    have k0 : 10 ^ 5 + 6 ≤ (10 ^ 5 + 6) * N := Nat.le_mul_of_pos_right _ (by omega)
    have k1 : Cw + jw + 2 * Cp + 2 * jp + 546 + (10 ^ 5 + 6) ≤ C := by rw [hC, c5C]; omega
    calc Zw + Zp + Zp + (10 ^ 5 + N * 3) + 6 = (Cw + jw + 2 * Cp + 2 * jp + 546) * N + (10 ^ 5 + 6) := by
          rw [hZw, hZp]; ring
      _ ≤ (Cw + jw + 2 * Cp + 2 * jp + 546) * N + (10 ^ 5 + 6) * N := Nat.add_le_add_left k0 _
      _ = (Cw + jw + 2 * Cp + 2 * jp + 546 + (10 ^ 5 + 6)) * N := by ring
      _ ≤ C * N := Nat.mul_le_mul_right _ k1
  have hVC : 64 * (TW17.VC (estar L) (Prm.K₁ n p) (rOff n p (i + 1)) (fieldDeg n) L (2 * L) + 1) ≤
      2 ^ (C * N) := by
    calc 64 * (TW17.VC (estar L) (Prm.K₁ n p) (rOff n p (i + 1)) (fieldDeg n) L (2 * L) + 1)
        ≤ 64 * 2 ^ (Zw + Zp + Zp + (10 ^ 5 + N * 3)) := Nat.mul_le_mul_left _ hVC0.le
      _ = 2 ^ (Zw + Zp + Zp + (10 ^ 5 + N * 3) + 6) := mul64 _
      _ ≤ 2 ^ (C * N) := Nat.pow_le_pow_right (by norm_num) hA
  have hCp : Cp * N ≤ C * N := Nat.mul_le_mul_right _ (by rw [hC, c5C]; omega)
  have hCw : Cw * N ≤ C * N := Nat.mul_le_mul_right _ (by rw [hC, c5C]; omega)
  have hCe : 2 ^ 20 * N ≤ C * N := Nat.mul_le_mul_right _ (by rw [hC, c5C]; omega)
  have h9 : 900 ≤ C * N := le_trans (by rw [hC, c5C]; omega) (Nat.le_mul_of_pos_right C hN1)
  have ht := TW17.top_twin n p i (C * N) Tp Tw TN.eusP (Cp * N ^ jp) (Cw * N ^ jw) (2 ^ 20 * N ^ 2) (Cp * N)
    (Cw * N) (2 ^ 20 * N) (hTp n p) (hTw n p (i + 1) hJ) (TN.eusP_twin n p) hCp hCw hCe h9 hi1 hO hVC
  refine IBC.LP.TW17.twin_monoP ht (fun xs _ _ h => ⟨trivial, by rw [h.1]; exact ⟨rfl, rfl, rfl, trivial⟩⟩)
    (fun _ _ _ _ => by rw [TW17.topOut, TW17.c5E_eq]) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  -- the work
  set P := N ^ (jp + jw + 4) with hP
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hN1
  have hpp : N ^ jp ≤ P := pow_N_le hN1 (by omega)
  have hpw : N ^ jw ≤ P := pow_N_le hN1 (by omega)
  have hp2 : N ^ 2 ≤ P := pow_N_le hN1 (by omega)
  have hp4 : N ^ 4 ≤ P := pow_N_le hN1 (by omega)
  have hp1 : N ≤ P := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ P := pow_N_le hN1 (by omega)
  have hWc : TW17.Wcore L (fieldDeg n) (2 * L) (estar L) ≤ kC * N ^ 4 := by
    have h1 := TW17.Wcore_mono (Y := 400 * N) (by omega) (by omega) (by omega) (by omega)
      (L := L) (nR := fieldDeg n) (M := 2 * L) (E := estar L)
    have h2 := TW17.Wcore_le (400 * N) (by omega)
    calc _ ≤ _ := h1
      _ ≤ 250000 * (400 * N) ^ 4 := h2
      _ = kC * N ^ 4 := by unfold kC; ring
  show TW17.Wtop n p (Cp * N ^ jp) (Cw * N ^ jw) (2 ^ 20 * N ^ 2) ≤ C * P
  unfold TW17.Wtop
  rw [← hLdef]
  have b1 : Cp * N ^ jp ≤ Cp * P := Nat.mul_le_mul_left _ hpp
  have b2 : Cw * N ^ jw ≤ Cw * P := Nat.mul_le_mul_left _ hpw
  have b3 : 2 ^ 20 * N ^ 2 ≤ 2 ^ 20 * P := Nat.mul_le_mul_left _ hp2
  have b4 : kC * N ^ 4 ≤ kC * P := Nat.mul_le_mul_left _ hp4
  have b5 : 7 * L ≤ 1337 * P := by omega
  have k1 : Cp + Cw + 2 ^ 20 + 1337 + kC + 400 ≤ C := by
    rw [hC]
    unfold c5C
    have : 2 ^ 20 + 1337 + 400 ≤ 10 ^ 6 + 2 ^ 21 := by norm_num
    linarith
  have b6 : (Cp + Cw + 2 ^ 20 + 1337 + kC + 400) * P ≤ C * P := Nat.mul_le_mul_right P k1
  have e : (Cp + Cw + 2 ^ 20 + 1337 + kC + 400) * P =
      Cp * P + Cw * P + 2 ^ 20 * P + 1337 * P + kC * P + 400 * P := by ring
  omega

-- the interface statement's binder `m` is unused (memory-free precondition): linter off for it only
set_option linter.unusedVariables false in
/-- **Stronger form of row T-core5**: work `C (n + p + 1)^j` (no term per written gate). -/
theorem core5_twin_poly : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ),
    IsTwin T 3 (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c5E n p i)))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨Tp, Cp, jp, hTp⟩ := prmV_twin
  obtain ⟨Tw, Cw, jw, hTw⟩ := cardWRE_twin
  have main := core5_main Tp Tw Cp jp Cw jw hTp hTw
  have hws := (main 8 0 0 J8_pos).ws
  refine ⟨TW17.topP Tp Tw TN.eusP, c5C Cp jp Cw jw, jp + jw + 4, fun n p i => ?_⟩
  by_cases hJ : i + 1 ≤ Prm.J n
  · exact main n p i hJ
  · exact ⟨hws, fun _ _ _ h => absurd h.2 hJ, fun _ _ _ h => absurd h.2 hJ, fun _ _ _ _ h => absurd h.2 hJ⟩

set_option linter.unusedVariables false in
/--  **Row T-core5 at 135 per written gate**. -/
theorem core5_twin_s : ∃ (T : LProg) (C j : ℕ), ∀ (n p i : ℕ), IsTwin T 3 (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n)) (fun _ _ => encC (ECirc.map num (c5E n p i))) (fun _ => 135 * (ECirc.map num (c5E n p i)).length + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨T, C, j, h⟩ := core5_twin_poly
  exact ⟨T, C, j, fun n p i => (h n p i).mono (fun _ _ _ hx => hx) (fun _ _ _ _ => rfl) (fun _ => by omega)
    (fun _ => le_rfl)⟩

set_option linter.unusedVariables false in
theorem core5_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ),
    IsTwin T 3 (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c5E n p i)))
      (fun _ => 64 * 3 * (ECirc.map num (c5E n p i)).length + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨T, C, j, h⟩ := core5_twin_s
  exact ⟨T, C, j, fun n p i => (h n p i).mono (fun _ _ _ hx => hx) (fun _ _ _ _ => rfl) (fun _ => by omega)
    (fun _ => le_rfl)⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis

