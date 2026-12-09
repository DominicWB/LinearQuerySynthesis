/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GateCount
import LinearQuerySynthesis.SelCirc.Size

set_option autoImplicit false

/-!
# The gate list of the refined oracle circuit: well formed, and the bits to write it

* `AddrM.oracleCircR_WF`: every gate of `AddrM.oracleCircR n p U_in` reads only the address bits
  and the wires of earlier gates;
* `GateX.width_le`: the address has at most `4 U⁴` bits;
* **`GateX.oracleCircR_write_le`**: writing the gate list, each gate as its kind and the binary
  digits of the wire numbers it reads (`SelC.writeCost`), takes at most
  `(2^51 (n+p+1)² N³ + 2^218 (n+p+1)^13 N²) (6n + 26 size(n+p+1) + 440)` bits;
* **`GateX.oracleCircR_write_fixed`**: for each `p` at most `C N³ (n+1)³` bits.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrM

open SLC XC Exec Bin AddrP

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-- **The source wires of a stage lie below the end of the first stage.** -/
theorem srcW_lt (hA : Adm n p Uin) {W nIn₂ : ℕ} {srcV : ℕ → ℕ}
    (hsrcV : ∀ k < nIn₂, srcV k < nIn n p + (prog n p (Mtop n p Uin)).length) :
    ∀ t < nIn₂ * W, srcW n p Uin srcV W t < base2 n p Uin := by
  obtain ⟨a⟩ : Nonempty (Fin (PrmB.width n p) → ZMod 2) := ⟨fun _ => 0⟩
  intro t ht
  have hW : 0 < W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · rw [h, Nat.mul_zero] at ht; omega
    · exact h
  have hk : t / W < nIn₂ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
  have hb : min (t % W) (PrmB.Wh n p - 1) < PrmB.Wh n p := by
    have := Wh_pos (n := n) (p := p); omega
  exact (c1_bit a hA (hsrcV _ hk) hb).2

theorem oracleCirc_WF (hA : Adm n p Uin) : WF (PrmB.width n p) (oracleCirc n p Uin).gates := by
  obtain ⟨a⟩ : Nonempty (Fin (PrmB.width n p) → ZMod 2) := ⟨fun _ => 0⟩
  obtain ⟨c1, -, -⟩ := prog_circuit a hA
  exact relocate_WF (gs := wordCirc n p Uin) c1 (fun _ => rfl)

theorem oracleCirc_out_lt (hA : Adm n p Uin) : (oracleCirc n p Uin).out < base2 n p Uin := by
  obtain ⟨a⟩ : Nonempty (Fin (PrmB.width n p) → ZMod 2) := ⟨fun _ => 0⟩
  have hlt : outPos n p < nIn n p + (prog n p (Mtop n p Uin)).length := by
    rw [prog_len]; omega
  have hb := (c1_bit a hA hlt (b := 0) Wh_pos).2
  unfold oracleCirc wordOut
  simp only []
  have e : (ws1 n p Uin (outPos n p)).getD 0 0 =
      (xwout (PrmB.Wh n p) (nIn n p) (xletsProg (nIn n p) (prog n p (Mtop n p Uin)))
        (xletsReg (nIn n p) (prog n p (Mtop n p Uin)) (outPos n p))).headD 0 := by
    unfold ws1
    cases xwout (PrmB.Wh n p) (nIn n p) (xletsProg (nIn n p) (prog n p (Mtop n p Uin)))
        (xletsReg (nIn n p) (prog n p (Mtop n p Uin)) (outPos n p)) <;> rfl
  rw [← e]
  exact hb

/-- The renumbered output wire of an appended stage lies below the end of that stage. -/
theorem relocS_out_lt {src : ℕ → ℕ} {k base b o L : ℕ} (hsrc : ∀ t < k, src t < base)
    (hb : base ≤ b) (ho : o < k + L) : relocS src k base o < b + L := by
  by_cases h : o < k
  · rw [relocS_lt h]; have := hsrc o h; omega
  · obtain ⟨j, rfl⟩ : ∃ j, o = k + j := ⟨o - k, by omega⟩
    rw [relocS_ge]; omega

theorem oracleCircT_WF (hA : Adm n p Uin) : WF (PrmB.width n p) (oracleCircT n p Uin).gates := by
  obtain ⟨a⟩ : Nonempty (Fin (PrmB.width n p) → ZMod 2) := ⟨fun _ => 0⟩
  obtain ⟨t1, t2, t3, -⟩ := AddrT.stage_circuit a hA
  have hWT' : 1 ≤ AddrT.WT n p := by have := (AddrT.WT_big n p).2; omega
  have hout2 : AddrT.outT n p < AddrT.nT n p + (AddrT.progT n p).length := AddrT.outT_lt n p
  have hmem : outT2 n p < AddrT.nT n p * AddrT.WT n p + (AddrT.circT n p).length := by
    obtain ⟨hlen, -⟩ := t2 _ hout2
    have hne : AddrT.outW n p (AddrT.outT n p) ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    exact t3 _ hout2 (outT2 n p) (by
      unfold outT2
      cases h : AddrT.outW n p (AddrT.outT n p) with
      | nil => exact absurd h hne
      | cons x xs => simp)
  have hWT : 1 ≤ AddrT.WT n p := by have := (AddrT.WT_big n p).2; omega
  have hsrc := srcW_lt hA (W := AddrT.WT n p) (srcV := AddrT.src1 n p)
    (fun k hk => src1_lt (Uin := Uin) hk)
  have hc1 := oracleCirc_out_lt hA
  unfold oracleCircT
  refine WF_append (oracleCirc_WF hA) (WF_append (compose_WF t1 _ _ hsrc) ?_)
  intro j hj
  simp only [List.length_singleton] at hj
  obtain rfl : j = 0 := by omega
  simp only [List.getElem_singleton, Gt.Reads, List.length_map]
  refine ⟨by unfold base2 at hc1; omega, ?_⟩
  unfold relT
  have := relocS_out_lt hsrc (le_refl (base2 n p Uin)) hmem
  unfold base2 at this
  omega

theorem oracleCircC_WF (hA : Adm n p Uin) : WF (PrmB.width n p) (oracleCircC n p Uin).gates := by
  obtain ⟨a⟩ : Nonempty (Fin (PrmB.width n p) → ZMod 2) := ⟨fun _ => 0⟩
  obtain ⟨t1, t2, t3, -⟩ := AddrC.stage_circuitC a hA
  have hWC : 1 ≤ AddrC.WC n p := by have := AddrC.WC_ge n p; omega
  have hout2 : AddrC.outC n p < AddrC.nC n p + (AddrC.progC n p).length := by
    rw [AddrC.progC_length]; omega
  have hmem : outC2 n p < AddrC.nC n p * AddrC.WC n p + (AddrC.circC n p).length := by
    obtain ⟨hlen, -⟩ := t2 _ hout2
    have hne : AddrC.outWC n p (AddrC.outC n p) ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    exact t3 _ hout2 (outC2 n p) (by
      unfold outC2
      cases h : AddrC.outWC n p (AddrC.outC n p) with
      | nil => exact absurd h hne
      | cons x xs => simp)
  have hsrc2 := srcW_lt hA (W := AddrC.WC n p) (srcV := AddrC.srcC n p)
    (fun k hk => AddrC.srcC_lt (Uin := Uin) hk)
  have hsrc : ∀ t < AddrC.nC n p * AddrC.WC n p,
      srcW n p Uin (AddrC.srcC n p) (AddrC.WC n p) t < base3 n p Uin := by
    intro t ht; have := hsrc2 t ht; unfold base3; omega
  have hlen := circT_len (n := n) (p := p) (Uin := Uin)
  have hTout : (oracleCircT n p Uin).out < base3 n p Uin := by
    show base2 n p Uin + (AddrT.circT n p).length < _
    unfold base3; omega
  unfold oracleCircC
  refine WF_append (oracleCircT_WF hA) ?_
  rw [hlen]
  refine WF_append (compose_WF t1 _ _ hsrc) ?_
  intro j hj
  simp only [List.length_singleton] at hj
  obtain rfl : j = 0 := by omega
  simp only [List.getElem_singleton, Gt.Reads, List.length_map]
  refine ⟨by omega, ?_⟩
  unfold relC
  have := relocS_out_lt hsrc (le_refl (base3 n p Uin)) hmem
  omega

/-- **The gate list of the refined oracle circuit is well formed**: every gate reads only the
address bits and the wires of earlier gates. -/
theorem oracleCircR_WF (hA : Adm n p Uin) : WF (PrmB.width n p) (oracleCircR n p Uin).gates := by
  obtain ⟨a⟩ : Nonempty (Fin (PrmB.width n p) → ZMod 2) := ⟨fun _ => 0⟩
  obtain ⟨t1, t2, t3, -⟩ := AddrR.stage_circuitR a hA
  have hWR : 1 ≤ AddrR.WR n p := by have := AddrR.WR_ge n p; omega
  have hout2 : AddrR.outR n p < AddrR.nIn n p + (AddrR.progR n p).length := by
    rw [AddrR.progR_length]; omega
  have hmem : outR2 n p < AddrR.nIn n p * AddrR.WR n p + (AddrR.circR n p).length := by
    obtain ⟨hlen, -⟩ := t2 _ hout2
    have hne : AddrR.outWR n p (AddrR.outR n p) ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    exact t3 _ hout2 (outR2 n p) (by
      unfold outR2
      cases h : AddrR.outWR n p (AddrR.outR n p) with
      | nil => exact absurd h hne
      | cons x xs => simp)
  have hsrc2 := srcW_lt hA (W := AddrR.WR n p) (srcV := AddrR.srcR n p)
    (fun k hk => srcR_lt (Uin := Uin) hk)
  have hsrc : ∀ t < AddrR.nIn n p * AddrR.WR n p,
      srcW n p Uin (AddrR.srcR n p) (AddrR.WR n p) t < base4 n p Uin := by
    intro t ht; have := hsrc2 t ht; unfold base4 base3; omega
  have hlen := circC_len (n := n) (p := p) (Uin := Uin)
  have hCout : (oracleCircC n p Uin).out < base4 n p Uin := by
    show base3 n p Uin + (AddrC.circC n p).length < _
    unfold base4; omega
  unfold oracleCircR
  refine WF_append (oracleCircC_WF hA) ?_
  rw [hlen]
  refine WF_append (compose_WF t1 _ _ hsrc) ?_
  intro j hj
  simp only [List.length_singleton] at hj
  obtain rfl : j = 0 := by omega
  simp only [List.getElem_singleton, Gt.Reads, List.length_map]
  refine ⟨by omega, ?_⟩
  unfold relR
  have := relocS_out_lt hsrc (le_refl (base4 n p Uin)) hmem
  omega

end AddrM

namespace GateX

open Bin AddrP

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-- **The address has at most `4 U⁴` bits.** -/
theorem width_le (n p : ℕ) : PrmB.width n p ≤ 4 * U n p ^ 4 := by
  have h1 := AN_le' n p
  have hK₁ := (env n p).2.2.2.2.2.1
  have hK₂ := (env n p).2.2.2.2.2.2.2.1
  have hKh := (env n p).2.2.2.2.2.2.2.2.1
  have hbF := (env n p).2.2.2.2.2.2.2.2.2.1
  have hU := U_big n p
  have h4 : 16384 * U n p ≤ U n p ^ 4 := by
    have := U4_ge n p
    have : 16384 * U n p ≤ U n p * U n p := Nat.mul_le_mul_right _ hU
    have : U n p * U n p ≤ 16384 * (U n p * U n p) := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  show AddrP.KM n p + AddrP.AN n p ≤ _
  unfold AddrP.KM Prm.KW
  omega

/-- `size x ≤ k` for `x < 2^k`. -/
theorem size_le_of_lt {x k : ℕ} (h : x < 2 ^ k) : x.size ≤ k := Nat.size_le.2 h

/-- **The bits to write the gate list of the refined oracle circuit.** -/
theorem oracleCircR_write_le (hA : Adm n p Uin) :
    SelC.writeCost (AddrM.oracleCircR n p Uin).gates ≤
      gateB n p * (6 * n + 26 * (n + p + 1).size + 440) := by
  have hW := SelC.writeCost_le (AddrM.oracleCircR_WF hA)
  have hG : _ ≤ gateB n p := oracleCircR_gates_le hA
  set G := (AddrM.oracleCircR n p Uin).gates.length with hGd
  set X := n + p + 1 with hX
  have hX1 : 1 ≤ X := by omega
  -- the identifiers
  have hwid := width_le n p
  have hU4 : U n p ^ 4 = 2 ^ 56 * X ^ 4 := by
    rw [hX]; unfold U; rw [mul_pow]; norm_num
  have hXX : X ^ 4 * 1 ≤ X ^ 13 * (2 ^ n) ^ 3 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hX1 (by norm_num)) (Nat.one_le_pow _ _ (by positivity))
  have h2 : (n + p + 1) ^ 2 * (2 ^ n) ^ 3 ≤ X ^ 13 * (2 ^ n) ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hX1 (by norm_num))
  have h3 : (n + p + 1) ^ 13 * (2 ^ n) ^ 2 ≤ X ^ 13 * (2 ^ n) ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by norm_num))
  have hsum : PrmB.width n p + G ≤ 2 ^ 219 * (X ^ 13 * (2 ^ n) ^ 3) := by
    have e1 : (2 : ℕ) ^ 219 = 2 ^ 58 + 2 ^ 51 + 2 ^ 218 + (2 ^ 218 - 2 ^ 58 - 2 ^ 51) := by
      norm_num
    have : PrmB.width n p ≤ 2 ^ 58 * (X ^ 13 * (2 ^ n) ^ 3) := by
      rw [hU4] at hwid
      calc PrmB.width n p ≤ 4 * (2 ^ 56 * X ^ 4) := hwid
        _ = 2 ^ 58 * (X ^ 4 * 1) := by ring
        _ ≤ 2 ^ 58 * (X ^ 13 * (2 ^ n) ^ 3) := Nat.mul_le_mul_left _ hXX
    have hG' : G ≤ 2 ^ 51 * (X ^ 13 * (2 ^ n) ^ 3) + 2 ^ 218 * (X ^ 13 * (2 ^ n) ^ 3) :=
      hG.trans (by unfold gateB; exact Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ h3))
    generalize X ^ 13 * (2 ^ n) ^ 3 = T at *
    rw [e1]
    nlinarith
  have hpow : X ^ 13 * (2 ^ n) ^ 3 < 2 ^ (13 * X.size + 3 * n) := by
    have hXs : X < 2 ^ X.size := Nat.lt_size_self X
    have h13 : X ^ 13 < 2 ^ (13 * X.size) := by
      calc X ^ 13 < (2 ^ X.size) ^ 13 := Nat.pow_lt_pow_left hXs (by norm_num)
        _ = 2 ^ (13 * X.size) := by rw [← pow_mul, mul_comm]
    have e : (2 ^ n) ^ 3 = 2 ^ (3 * n) := by rw [← pow_mul, mul_comm]
    rw [e, pow_add]
    exact Nat.mul_lt_mul_of_pos_right h13 (by positivity)
  have hsize : (PrmB.width n p + G).size ≤ 219 + (13 * X.size + 3 * n) := by
    apply size_le_of_lt
    calc PrmB.width n p + G ≤ 2 ^ 219 * (X ^ 13 * (2 ^ n) ^ 3) := hsum
      _ < 2 ^ 219 * 2 ^ (13 * X.size + 3 * n) := Nat.mul_lt_mul_of_pos_left hpow (by positivity)
      _ = 2 ^ (219 + (13 * X.size + 3 * n)) := by rw [← pow_add]
  calc SelC.writeCost (AddrM.oracleCircR n p Uin).gates
      ≤ G * (2 * (PrmB.width n p + G).size + 2) := hW
    _ ≤ gateB n p * (6 * n + 26 * (n + p + 1).size + 440) := by
        have hXs : (n + p + 1).size = X.size := rfl
        exact Nat.mul_le_mul hG (by omega)

/-- **Fixed accuracy: the gate list has `O(N³ n³)` bits.** For each `p` there is a constant `C`
such that for every `n` and every admissible input the gate list of `AddrM.oracleCircR n p U_in`
is written with at most `C N³ (n + 1)³` bits. -/
theorem oracleCircR_write_fixed (p : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      Adm n p Uin → SelC.writeCost (AddrM.oracleCircR n p Uin).gates ≤
        C * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by
  obtain ⟨C, hC⟩ := gateB_fixed p
  refine ⟨C * (26 * p + 498), fun n Uin hA => ?_⟩
  have hE := oracleCircR_write_le hA
  have hB := hC n
  have hs : (n + p + 1).size ≤ n + p + 1 := size_le_of_lt (Nat.lt_two_pow_self (n := n + p + 1))
  have hf : 6 * n + 26 * (n + p + 1).size + 440 ≤ (26 * p + 498) * (n + 1) := by
    have : (26 * p + 498) * (n + 1) = 26 * (p * n) + 498 * n + 26 * p + 498 := by ring
    omega
  calc SelC.writeCost (AddrM.oracleCircR n p Uin).gates
      ≤ gateB n p * (6 * n + 26 * (n + p + 1).size + 440) := hE
    _ ≤ (C * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) * ((26 * p + 498) * (n + 1)) := Nat.mul_le_mul hB hf
    _ = C * (26 * p + 498) * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by ring

end GateX

end Refined

end LinearQuerySynthesis
