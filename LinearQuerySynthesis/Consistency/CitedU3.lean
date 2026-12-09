import LinearQuerySynthesis.Consistency.CitedU3Range
import LinearQuerySynthesis.Consistency.CitedSlc
import LinearQuerySynthesis.Elem.WordPerm
import LinearQuerySynthesis.Elem.Addr
import LinearQuerySynthesis.Refined.GFBits
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_C_rec
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_C_entry

/-! # Theorem F.1: the angle circuit (`FlagAngleProof.exists_angle_circ`) -/


open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Gates

namespace FlagAngleProof

open Exec FlagRotProof

namespace FAC

open SLC

/-! ### Two's complement inputs as sign-extended words -/

/-- The unsigned value of the bits of `u`. -/
def uval {n : ℕ} (u : Fin n → Bool) : ℕ :=
  ∑ k ∈ Finset.range n, (if h : k < n then (if u ⟨k, h⟩ then 1 else 0) else 0) * 2 ^ k

theorem uval_lt {n : ℕ} (u : Fin n → Bool) : uval u < 2 ^ n :=
  Refined.GFB.sum_bits_lt _ (fun k => by split_ifs <;> simp) n

theorem uval_testBit {n : ℕ} (u : Fin n → Bool) {j : ℕ} (hj : j < n) :
    (uval u).testBit j = u ⟨j, hj⟩ := by
  have h := Refined.GFB.testBit_sum n
    (fun k => if h : k < n then (if u ⟨k, h⟩ then 1 else 0) else 0)
    (fun k => by split_ifs <;> simp) j
  apply Bool.eq_iff_iff.2
  unfold uval
  rw [h]
  cases hu : u ⟨j, hj⟩ <;> simp [hj, hu]

theorem twos_emod {n : ℕ} (u : Fin (n + 1) → Bool) : twos u % 2 ^ (n + 1) = (uval u : ℤ) := by
  have hsum : (∑ i : Fin (n + 1), if u i then (2 : ℤ) ^ (i : ℕ) else 0) = (uval u : ℤ) := by
    unfold uval
    rw [← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hu : u i <;> simp [hu, Fin.is_le]
  rw [twos_eq, hsum]
  have hlt : (uval u : ℤ) < 2 ^ (n + 1) := by exact_mod_cast uval_lt u
  have h0 : (0 : ℤ) ≤ uval u := Int.natCast_nonneg _
  split_ifs
  · rw [show (uval u : ℤ) - 2 ^ (n + 1) = uval u + (-1) * 2 ^ (n + 1) by ring,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 hlt]
  · rw [sub_zero, Int.emod_eq_of_lt h0 hlt]

/-- **The bits of a sign-extended two's complement word.** -/
theorem inBits_twos {q W : ℕ} (hqW : q + 1 ≤ W) (v : Fin (q + 1) → Bool) {j : ℕ} (hj : j < W) :
    (((twos v % 2 ^ W).toNat / 2 ^ j % 2 : ℕ) : ZMod 2) =
      if v ⟨min j q, by omega⟩ then 1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, W = n + 1 := ⟨W - 1, by omega⟩
  have hs := Col.twos_sext v n (by omega)
  rw [← hs, twos_emod, Int.toNat_natCast]
  have hb := uval_testBit (fun i : Fin (n + 1) => v ⟨min (i : ℕ) q, by omega⟩) hj
  rw [Nat.testBit_eq_decide_div_mod_eq] at hb
  rcases Nat.mod_two_eq_zero_or_one (uval (fun i : Fin (n + 1) => v ⟨min (i : ℕ) q, by omega⟩) /
    2 ^ j) with h | h
  · rw [h] at hb ⊢
    simp only [zero_ne_one, decide_false] at hb
    rw [← hb]; simp
  · rw [h] at hb ⊢
    simp only [decide_true] at hb
    rw [← hb]; simp

/-- The fan-out map: wire `t < 2W` reads the qubit of component `[W ≤ t]`, bit
`min (t mod W) (P + 1)` (sign extension). -/
def srcA (P W : ℕ) : Fin (2 * W) → Option (CWord (P + 2)) := fun t =>
  some (decide (W ≤ (t : ℕ)), ⟨min ((t : ℕ) % W) (P + 1), by omega⟩)

/-- The integer inputs of the let-program: the two components. -/
def xin {P : ℕ} (x : CWord (P + 2) → Bool) : ℕ → ℤ := fun i =>
  if i = 0 then (cwInt x).1 else (cwInt x).2

theorem xin_bd {P : ℕ} (x : CWord (P + 2) → Bool) (i : ℕ) : |xin x i| ≤ 2 ^ (P + 1) := by
  have key : ∀ v : Fin (P + 1 + 1) → Bool, |twos v| ≤ 2 ^ (P + 1) := fun v => by
    obtain ⟨h1, h2⟩ := Col.CEntry.twos_bounds v
    exact abs_le.2 ⟨h1, h2.le⟩
  unfold xin cwInt
  split_ifs
  · exact key _
  · exact key _

/-- **The input wires of the let-circuit are the sign-extended input qubits.** -/
theorem slcIn_eq {P W : ℕ} (hPW : P + 2 ≤ W) (x : CWord (P + 2) → Bool) {t : ℕ}
    (ht : t < 2 * W) : Gates.slcIn (srcA P W) x t = inBits W 2 (xin x) t := by
  have hW : 0 < W := by omega
  have hm : t % W < W := Nat.mod_lt _ hW
  have hL : Gates.slcIn (srcA P W) x t =
      if x (decide (W ≤ t), ⟨min (t % W) (P + 1), by omega⟩) then 1 else 0 := by
    unfold Gates.slcIn
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    rfl
  rw [hL, inBits, ite_eq_left ht]
  by_cases htW : W ≤ t
  · rw [Nat.div_eq_of_lt_le (by omega) (by omega : t < (1 + 1) * W),
      show xin x 1 = twos (fun i => x (true, i)) from rfl,
      inBits_twos (q := P + 1) (by omega) (fun i => x (true, i)) hm]
    simp only [decide_eq_true htW]
  · rw [Nat.div_eq_of_lt (show t < W by omega), show xin x 0 = twos (fun i => x (false, i)) from rfl,
      inBits_twos (q := P + 1) (by omega) (fun i => x (false, i)) hm]
    simp only [decide_eq_false htW]

/-! ### Reading the output words -/

/-- **A bit of a word holding a small natural number.** -/
theorem holds_bit {w : ℕ → ZMod 2} {ws : List ℕ} {W v j : ℕ} (h : Holds w ws W (v : ℤ))
    (hv : v < 2 ^ W) (hj : j < W) : decide (w (ws.getD j 0) = 1) = v.testBit j := by
  have hn : numW w ws = v := by
    have h2 := h.2
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hv)] at h2
    exact_mod_cast h2
  have hb := Elem.numW_testBit w ws j (by rw [h.1]; exact hj)
  rw [hn] at hb
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  rw [← hb]
  generalize w (ws.getD j 0) = z
  constructor
  · intro hz; rw [hz]; rfl
  · intro hz; exact ZMod.val_injective _ (by rw [hz]; rfl)

/-! ### The circuit -/

/-- The word size. -/
def Wd (P m : ℕ) : ℕ := 6 * (P + m) + (precA m + 3) * (m + 6 + 1) + 101

theorem Wd_spec (P m : ℕ) : 6 * (P + m) + (precA m + 3) * (m + 6 + 1) + 99 < Wd P m - 1 := by
  unfold Wd; omega

theorem prog_length (P m W : ℕ) : 2 + (prog P m W).length = o3 P m + 7 := by
  simp only [prog, blk3, List.length_append, SqC.Sq_length, AngC.Ang_length, blk1, blk2, outB,
    List.length_cons, List.length_nil]
  fomega

/-- The output wires: the low `m` bits of the two angle words and bit `0` of the order word. -/
noncomputable def outW (P m : ℕ) : (Fin m ⊕ Fin m) ⊕ Unit → ℕ
  | Sum.inl (Sum.inl j) => (wout (Wd P m) 2 (letsProg 2 (prog P m (Wd P m)))
      (letsReg 2 (prog P m (Wd P m)) (o3 P m + 3))).getD j 0
  | Sum.inl (Sum.inr j) => (wout (Wd P m) 2 (letsProg 2 (prog P m (Wd P m)))
      (letsReg 2 (prog P m (Wd P m)) (o3 P m + 6))).getD j 0
  | Sum.inr _ => (wout (Wd P m) 2 (letsProg 2 (prog P m (Wd P m)))
      (letsReg 2 (prog P m (Wd P m)) 4)).getD 0 0

theorem alNum_lt (m : ℕ) (X Y : ℤ) : alNum m X Y < 2 ^ m := by
  unfold alNum
  split_ifs
  · positivity
  · exact angOut_lt m _

/-- **The angle circuit with natural-number counts.** -/
theorem angle_circ_nat (P m : ℕ) :
    ∃ (w : ℕ) (A : Circ (CWord (P + 2) ⊕ (((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Fin w))),
      A.WF ∧ A.nonClifford ≤ 4000000000 * (P + m + 1) ^ 6 ∧
      w ≤ 4000000000 * (P + m + 1) ^ 6 ∧
      ∀ x : CWord (P + 2) → Bool, A.eval * ket (Sum.elim x (zeros _)) =
        ket (Sum.elim x (Sum.elim (Sum.elim
          (Sum.elim (binCode m (alNum m (cwInt x).1 (cwInt x).2))
            (binCode m (thNum P m (cwInt x).1 (cwInt x).2)))
          fun _ => decide (|(cwInt x).1| < |(cwInt x).2|)) (zeros (Fin w)))) := by
  set W := Wd P m with hWdef
  have hW : 6 * (P + m) + (precA m + 3) * (m + 6 + 1) + 99 < W - 1 := Wd_spec P m
  have hPW : P + 2 ≤ W := by omega
  have hW1 : 1 ≤ W := by omega
  have hmW : m < W := by omega
  have hok := prog_ok P m W
  have hin : ∀ x : CWord (P + 2) → Bool, ∀ i < 2, InRange W (xin x i) := fun x i _ => by
    obtain ⟨h1, h2⟩ := abs_le.1 (xin_bd x i)
    exact inR' h1 h2 (by omega)
  have hlets : ∀ x : CWord (P + 2) → Bool, LetsIn W (prog P m W) (xin x) 2 := fun x =>
    letsIn_of (xin x) (xin_bd x 0) (xin_bd x 1) hW
  have hspec := fun x => letCirc_spec hW1 hok (xin x) (hin x) (hlets x)
  obtain ⟨hwf, -, hlen⟩ := hspec (fun _ => false)
  have hbel := Elem.letCirc_below hW1 hok (xin fun _ => false) (hin _) (hlets _)
  have hlenP := prog_length P m W
  set gs := wcirc W 2 (letsProg 2 (prog P m W)) with hgs
  have hwl : ∀ u < 2 + (prog P m W).length,
      (wout W 2 (letsProg 2 (prog P m W)) (letsReg 2 (prog P m W) u)).length = W :=
    fun u hu => ((hspec fun _ => false).2.1 u hu).1
  have hmem : ∀ u < 2 + (prog P m W).length, ∀ j < W,
      (wout W 2 (letsProg 2 (prog P m W)) (letsReg 2 (prog P m W) u)).getD j 0 <
        2 * W + gs.length := by
    intro u hu j hj
    have hjl : j < (wout W 2 (letsProg 2 (prog P m W)) (letsReg 2 (prog P m W) u)).length := by
      rw [hwl u hu]; exact hj
    rw [List.getD_eq_getElem _ _ hjl]
    exact hbel u hu _ (List.getElem_mem _)
  have hout : ∀ o, outW P m o < 2 * W + gs.length := by
    rintro ((j | j) | u)
    · exact hmem _ (by omega) j (by omega)
    · exact hmem _ (by omega) j (by omega)
    · exact hmem _ (by omega) 0 (by omega)
  obtain ⟨C, hC1, hC2, hC3⟩ := Gates.exists_circ_of_slc hwf (srcA P W) (outW P m) hout
  -- the counts
  have hS : letsSize (prog P m W) ≤ 3000 * (P + m + 1) ^ 2 := letsSize_prog P m W
  have hWb : W ≤ 300 * (P + m + 1) ^ 2 := by
    rw [hWdef]
    unfold Wd precA
    have h1 : (2 * m + 24 + 3) * (m + 6 + 1) ≤ 27 * (P + m + 1) * (7 * (P + m + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : P + m + 1 ≤ (P + m + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have e : 27 * (P + m + 1) * (7 * (P + m + 1)) = 189 * (P + m + 1) ^ 2 := by ring
    omega
  have hW2 : W ^ 2 ≤ 90000 * (P + m + 1) ^ 4 := by
    calc W ^ 2 ≤ (300 * (P + m + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hWb 2
      _ = 90000 * (P + m + 1) ^ 4 := by ring
  have hprod : 6 * W ^ 2 * letsSize (prog P m W) ≤ 1620000000 * (P + m + 1) ^ 6 := by
    calc 6 * W ^ 2 * letsSize (prog P m W) ≤
          6 * (90000 * (P + m + 1) ^ 4) * (3000 * (P + m + 1) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hW2) hS
      _ = 1620000000 * (P + m + 1) ^ 6 := by ring
  have hL6 : 1 ≤ (P + m + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hL26 : (P + m + 1) ^ 2 ≤ (P + m + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨2 * W + gs.length, C, hC1, by omega, by omega, fun x => ?_⟩
  -- the action
  have hz : zeros (((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Fin (2 * W + gs.length)) =
      Sum.elim (zeros _) (zeros _) := by
    funext i; rcases i with i | i <;> rfl
  rw [hz, hC3 x (zeros _)]
  congr 3
  funext o
  simp only [zeros, Bool.false_xor]
  have S : PIn P m W (letsEval (prog P m W) (xin x) 2) (cwInt x).1 (cwInt x).2 :=
    pin_of (xin x) (xin_bd x 0) (xin_bd x 1) hW
  have hH := (hspec x).2.1
  have hrun : ∀ u < 2 + (prog P m W).length, ∀ j < W,
      run (Gates.slcIn (srcA P W) x) (2 * W) gs
          ((wout W 2 (letsProg 2 (prog P m W)) (letsReg 2 (prog P m W) u)).getD j 0) =
        run (inBits W 2 (xin x)) (2 * W) gs
          ((wout W 2 (letsProg 2 (prog P m W)) (letsReg 2 (prog P m W) u)).getD j 0) :=
    fun u hu j hj => Elem.run_congr hwf (fun i hi => slcIn_eq hPW x hi) _ (hmem u hu j hj)
  have hmm : (2 : ℕ) ^ m ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hmW.le
  rcases o with (j | j) | u
  · show decide (run (Gates.slcIn (srcA P W) x) (2 * W) gs
        ((wout W 2 (letsProg 2 (prog P m W)) (letsReg 2 (prog P m W) (o3 P m + 3))).getD j 0) =
          1) = _
    rw [hrun _ (by omega) j (by omega)]
    have h := hH (o3 P m + 3) (by omega)
    rw [S.al_val] at h
    exact holds_bit h ((alNum_lt m _ _).trans_le hmm) (by omega)
  · show decide (run (Gates.slcIn (srcA P W) x) (2 * W) gs
        ((wout W 2 (letsProg 2 (prog P m W)) (letsReg 2 (prog P m W) (o3 P m + 6))).getD j 0) =
          1) = _
    rw [hrun _ (by omega) j (by omega)]
    have h := hH (o3 P m + 6) (by omega)
    rw [S.th_val] at h
    exact holds_bit h ((angOut_lt m _).trans_le hmm) (by omega)
  · show decide (run (Gates.slcIn (srcA P W) x) (2 * W) gs
        ((wout W 2 (letsProg 2 (prog P m W)) (letsReg 2 (prog P m W) 4)).getD 0 0) = 1) = _
    rw [hrun _ (by omega) 0 (by omega)]
    have h := hH 4 (by omega)
    have h4 : letsEval (prog P m W) (xin x) 2 4 =
        ((if |(cwInt x).1| < |(cwInt x).2| then 1 else 0 : ℕ) : ℤ) := by
      rw [S.ord_val]; split_ifs <;> simp
    rw [h4] at h
    have hv : (if |(cwInt x).1| < |(cwInt x).2| then 1 else 0 : ℕ) < 2 ^ W := by
      have : 2 ≤ 2 ^ W := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW1
      split_ifs <;> omega
    rw [holds_bit h hv (by omega)]
    split_ifs with hc <;> simp [hc]

end FAC

/-- **The angle circuit, explicit.** For every `P` and `m` a clean reversible circuit writes the
words of `alNum`, `thNum` and the order bit, with non-Clifford count and scratch polynomial in
`P + m + 1`.

Construction: one let-program at word size `W = O(P + m²)` on the two sign-extended input words:
`|X|`, `|Y|`, the order bit (`geZ`), maximum and minimum (multiplexed by the order bit), the angle
block `AngC.Ang` on `(max, min)`, the square root block `SqC.Sq` on `(X² + Y²) 4^t`, the clip, the
square root block on `4^Q - s²`, the angle block on `(c, s)`, and the two output words
(`angOut` as one multiplication, one addition, one shift and a `geZ`-multiplexed cap); values by
`SqC.SIn.sqrt_val` and `AngC.AIn.floor_val`, ranges by `SqC.MO_sq` and `AngC.AIn.allIn`, size by
`SqC.letsSize_Sq` and `AngC.letsSize_Ang`; then `Gates.exists_circ_of_slc`. -/
theorem exists_angle_circ :
    ∃ (c : ℝ) (e : ℕ), ∀ (P m : ℕ), ∃ (w : ℕ)
        (A : Circ (CWord (P + 2) ⊕ (((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Fin w))),
      A.WF ∧ (A.nonClifford : ℝ) ≤ c * ((P : ℝ) + m + 1) ^ e ∧
      (w : ℝ) ≤ c * ((P : ℝ) + m + 1) ^ e ∧
      ∀ x : CWord (P + 2) → Bool, A.eval * ket (Sum.elim x (zeros _)) =
        ket (Sum.elim x (Sum.elim (Sum.elim
          (Sum.elim (binCode m (alNum m (cwInt x).1 (cwInt x).2))
            (binCode m (thNum P m (cwInt x).1 (cwInt x).2)))
          fun _ => decide (|(cwInt x).1| < |(cwInt x).2|)) (zeros (Fin w)))) := by
  refine ⟨4000000000, 6, fun P m => ?_⟩
  obtain ⟨w, A, h1, h2, h3, h4⟩ := FAC.angle_circ_nat P m
  refine ⟨w, A, h1, ?_, ?_, h4⟩
  · exact_mod_cast h2
  · exact_mod_cast h3

end FlagAngleProof

end Sec6

end LinearQuerySynthesis
