/-
Proved here: the input words `lfIn V'` are the numerators of the selection copy at scale
`2^{lfC d}` (`lfIn_ynum`), the range side conditions (`lfMv_one_le`, `lfInRange_of_abs`, the two test
slots `lfV_test1`, `lfV_test2`), the word-count condition (`lfW_count`), the generic assembly
(`lf_circuit`), the acceptance bits (`lfAcc_all`), and the target.
-/
import LinearQuerySynthesis.Consistency.LargeFractionP1
import LinearQuerySynthesis.Consistency.LargeFractionP2Fix
import LinearQuerySynthesis.Consistency.LargeFractionP3
import LinearQuerySynthesis.Consistency.LargeFractionP4Ent
import LinearQuerySynthesis.Consistency.LargeFractionP5a
import LinearQuerySynthesis.Consistency.LargeFractionKill

/-! # Appendix H.2: the Boolean gate count of the larger-fraction scan (`lf_scan_gates`) -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Refined

namespace LFC

open SLC XC Exec Exec.OnePass Exec.LargeFraction

/-! ### Ranges -/

section Range

/-- `Mv ≥ 1` (its summand `2^{b+8}`). -/
theorem lfMv_one_le (s c b B : ℕ) : 1 ≤ Mv s c b B := by
  have e1 : (1 : ℤ) ≤ 2 ^ (b + 8) := one_le_pow₀ (by norm_num)
  have n1 : 0 ≤ Yb c := by unfold Yb; positivity
  have n2 : 0 ≤ Gb c := by unfold Gb; positivity
  have n3 : (0 : ℤ) ≤ 128 * 2 ^ b := by positivity
  have n4 : 0 ≤ Rb s b := by unfold Rb; positivity
  have n5 : 0 ≤ Vb s c b := by unfold Vb Rb Yb; positivity
  have n6 : 0 ≤ Lb s c b := by unfold Lb Vb Rb Yb; positivity
  have n7 : 0 ≤ Qb s c b := by unfold Qb Vb Rb Yb; positivity
  have n8 : 0 ≤ Zb s c b := by unfold Zb Gb Vb Rb Yb; positivity
  have n9 : 0 ≤ Tq s c b := by unfold Tq Zb Gb Vb Rb Yb; positivity
  have n10 : 0 ≤ Pb s c b := by unfold Pb Vb Rb Yb; positivity
  have n11 : 0 ≤ X1b s c b := by unfold X1b K1 Lb Vb Rb Yb; positivity
  have n12 : 0 ≤ X2b s c b := by unfold X2b Tq Zb Qb Lb Vb K1 Gb Rb Yb; positivity
  have n13 : 0 ≤ 15 * Db s c b := by unfold Db Lb Vb K1 Rb Yb; positivity
  have n14 : 0 ≤ numb s c b B := by unfold numb Db Pb Lb Vb K1 Rb Yb; positivity
  have n15 : (0 : ℤ) ≤ 15 * (B : ℤ) := by positivity
  have n16 : 0 ≤ 120 * K1 c b := by unfold K1; positivity
  have n17 : 0 ≤ 135 * K1 c b := by unfold K1; positivity
  have n18 : (0 : ℤ) ≤ 32 * ((s : ℤ) + 1) := by positivity
  unfold Mv
  linarith

theorem lfMv_le_LTb (s : ℕ) {M : ℤ} (hM1 : 1 ≤ M) : M ≤ LTb s M := by
  unfold LTb
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have h1 : M ≤ M * M := le_mul_of_one_le_left (by linarith) hM1
  have h2 : M * M ≤ (2 * (s : ℤ) + 400) * (M * M) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

/-- A value at most `M ≥ 1` in absolute value is in range when `(2s+400) M² < 2^{W-1}`. -/
theorem lfInRange_of_abs (s : ℕ) {W : ℕ} {M v : ℤ} (hM1 : 1 ≤ M) (hv : |v| ≤ M)
    (hW : LTb s M < 2 ^ (W - 1)) : InRange W v := by
  have h := lfMv_le_LTb s hM1
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  unfold InRange
  exact ⟨by linarith, by linarith⟩

end Range

/-! ### The two test slots of a step -/

section Slots

variable {ρ : Type*} {m s c b B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}

theorem stepV_test1 (u : ℕ) : stepV m s c b B X rows x u (oT s + 1) = x1U m s c b X rows x u := by
  unfold stepV
  rw [ite_eq_right (by unfold oT; omega), ite_eq_right (by unfold oT; omega),
    ite_eq_right (by unfold oT; omega), ite_eq_right (by unfold oT; omega),
    ite_eq_right (by unfold oT; omega), ite_eq_right (by unfold oT; omega),
    ite_eq_right (by unfold oT; omega), ite_eq_right (by unfold oT; omega),
    ite_eq_right (by unfold oT; omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem stepV_test2 (u : ℕ) : stepV m s c b B X rows x u (oT s + 2) = x2U m s c b X rows x u := by
  unfold stepV
  rw [ite_eq_right (by unfold oT; omega), ite_eq_right (by unfold oT; omega),
    ite_eq_right (by unfold oT; omega), ite_eq_right (by unfold oT; omega),
    ite_eq_right (by unfold oT; omega), ite_eq_right (by unfold oT; omega),
    ite_eq_right (by unfold oT; omega), ite_eq_right (by unfold oT; omega),
    ite_eq_right (by unfold oT; omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]

theorem lfV_test1 {u : ℕ} (hu : u < m) :
    lfV m s c b B X rows x (x1I m s u) = x1U m s c b X rows x u := by
  have hq : oT s + 1 < SS s := by unfold oT SS; omega
  rw [show x1I m s u = stB m s u + (oT s + 1) by unfold x1I; omega, lfV_step hu hq, stepV_test1]

theorem lfV_test2 {u : ℕ} (hu : u < m) :
    lfV m s c b B X rows x (x2I m s u) = x2U m s c b X rows x u := by
  have hq : oT s + 2 < SS s := by unfold oT SS; omega
  rw [show x2I m s u = stB m s u + (oT s + 2) by unfold x2I; omega, lfV_step hu hq, stepV_test2]

theorem x1I_lt_cnt {u : ℕ} (hu : u < m) : x1I m s u < oC m s + 3 * m := by
  have h := CholC.lt_block hu (show oT s + 1 < SS s by unfold oT SS; omega)
  unfold x1I stB oC; omega

theorem x2I_lt_cnt {u : ℕ} (hu : u < m) : x2I m s u < oC m s + 3 * m := by
  have h := CholC.lt_block hu (show oT s + 2 < SS s by unfold oT SS; omega)
  unfold x2I stB oC; omega

theorem lfProg_length_eq (m s c b W B : ℕ) :
    (lfProg m s c b W B).length = 2 * (s * s) + (2 * (s * s) + (m * SS s + 3 * m)) := by
  simp only [lfProg, List.length_append, List.length_ofFn]

end Slots

/-! ### The generic assembly -/

section Assembly

variable {ρ : Type*} {m s c b W B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}

/-- **The acceptance bits of the program are the tests of the scan** (`lfTruth`, `lfAcc_truth`). -/
theorem lfAcc_all
    (hY : ∀ (u : ℕ) (hu : u < rows.length), u < m →
      SelC.YNum s c (qrow X (rows.get ⟨u, hu⟩)) (YrT s x u) (YiT m s x u))
    (hD : ∀ u < m, 0 < dU m s c b X rows x u) (u : ℕ) (hu : u < rows.length) (hum : u < m) :
    accT m s c b X rows x u = if lfAccept (stAt s b X rows u).R (stAt s b X rows (u + 1)).G
      (qrow X (rows.get ⟨u, hu⟩)) then 1 else 0 :=
  lfAcc_truth hu (hY u hu hum)
    (lfTruth hY (u := u) (by omega) (by omega) (fun v hv => hD v (by omega))).1
    (lfTruth hY (u := u + 1) (by omega) (by omega) (fun v hv => hD v (by omega))).2

/-- **The circuit of the program** (any `m ≤ 16 s` rows, any word length and offset that pass the
range conditions): well formed, at most `2 + 32 W² · size` gates, and the output word of the
selection bit of row `u` holds `selT u`. -/
theorem lf_circuit (hm : m ≤ rows.length) (hm16 : m ≤ 16 * s)
    (hY : ∀ (u : ℕ) (hu : u < rows.length), u < m →
      SelC.YNum s c (qrow X (rows.get ⟨u, hu⟩)) (YrT s x u) (YiT m s x u))
    (H : LFBounds m s c b X rows x)
    (hBP : Rb s b * 2 ^ (b + 2 * c) + 7 * Pb s c b ≤ 15 * B * 2 ^ (b + 2 * c))
    (hWM : LTb s (Mv s c b B) < 2 ^ (W - 1)) (hWc : 4 * (m + s) < 2 ^ (W - 1)) :
    WF (nIn m s * W) (lfCirc m s c b W B) ∧
      (lfCirc m s c b W B).length ≤ 2 + 32 * W ^ 2 * xletsSize (lfProg m s c b W B) ∧
      ∀ u < m, Holds (run (inBits W (nIn m s) x) (nIn m s * W) (lfCirc m s c b W B))
        (lfOut m s c b W B (selI m s u)) W (selT m s c b X rows x u) := by
  have hD : ∀ u < m, 0 < dU m s c b X rows x u := fun u hu =>
    lt_of_lt_of_le (by positivity) (H.hD u hu)
  have hM1 := lfMv_one_le s c b B
  have hle : ∀ v < oC m s + 3 * m, InRange W (lfV m s c b B X rows x v) := fun v hv =>
    lfInRange_of_abs s hM1 (lfV_le H hm16 hv) hWM
  have hx1 : ∀ u < m, InRange W (x1U m s c b X rows x u) := fun u hu => by
    rw [← lfV_test1 (B := B) hu]; exact hle _ (x1I_lt_cnt hu)
  have hx2 : ∀ u < m, InRange W (x2U m s c b X rows x u) := fun u hu => by
    rw [← lfV_test2 (B := B) hu]; exact hle _ (x2I_lt_cnt hu)
  have hfix := lfProg_fix (W := W) (B := B) hm hY hx1 hx2 hD hWc
  have hok := lfProg_ok (m := m) (s := s) (c := c) (b := b) (W := W) (B := B)
  have hall := lfProg_allIn (W := W) H hm16 hBP hWM
  have hin : ∀ u < nIn m s, InRange W (lfV m s c b B X rows x u) := fun u hu =>
    hle u (by unfold oC oS oG0 oR0; omega)
  have hx : ∀ u < nIn m s, x u = lfV m s c b B X rows x u := fun u hu => by
    unfold lfV; rw [ite_eq_left hu]
  have hW1 : 1 ≤ W := by
    have h1 : (1 : ℤ) < 2 ^ (W - 1) := lt_of_le_of_lt (hM1.trans (lfMv_le_LTb s hM1)) hWM
    by_contra h
    have h0 : W - 1 = 0 := by omega
    rw [h0] at h1
    norm_num at h1
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW1 hok hx hin hfix hall
  refine ⟨c1, c3, fun u hu => ?_⟩
  have hlt : selI m s u < nIn m s + (lfProg m s c b W B).length := by
    rw [lfProg_length_eq]; unfold selI oC oS oG0 oR0; omega
  have h := c2 _ hlt
  rw [lfV_selI hu] at h
  exact h

end Assembly

/-! ### The H.2 instance -/

section Instance

variable {k s : ℕ}

theorem lfRows_take_len (h16 : 16 * s ≤ k + s) : ((allRows k s).take (16 * s)).length = 16 * s := by
  rw [List.length_take, SelC.allRows_length]; omega

theorem lfRows_take_get {u : ℕ} (hu : u < ((allRows k s).take (16 * s)).length) (hus : u < k + s) :
    ((allRows k s).take (16 * s)).get ⟨u, hu⟩ = ChildC.toIx u hus := by
  rw [List.get_eq_getElem, List.getElem_take]
  exact SelC.allRows_getElem _

/-- The input word `u s + j` (`u < 16 s`, `j < s`) is the real numerator of the copy's entry. -/
theorem lfIn_re_num (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {u j : ℕ} (hu : u < 16 * s)
    (hj : j < s) (hus : u < k + s) :
    lfIn V' (u * s + j) = numQ (lfC (k + s)) (lfCopy V' (ChildC.toIx u hus) ⟨j, hj⟩).re := by
  have hv : u * s + j < 16 * s * s := CholC.lt_block hu hj
  obtain ⟨h1, h2⟩ := CholC.div_mod_block (j := u) hj
  have hs : 0 < s := by omega
  unfold lfIn
  simp only [hv, ↓reduceIte, h1, h2, hus, hs, and_self, ↓reduceDIte]

/-- The input word `16 s² + u s + j` is the imaginary numerator of the copy's entry. -/
theorem lfIn_im_num (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {u j : ℕ} (hu : u < 16 * s)
    (hj : j < s) (hus : u < k + s) :
    lfIn V' (16 * s * s + (u * s + j)) =
      numQ (lfC (k + s)) (lfCopy V' (ChildC.toIx u hus) ⟨j, hj⟩).im := by
  have hv : ¬ 16 * s * s + (u * s + j) < 16 * s * s := by omega
  obtain ⟨h1, h2⟩ := CholC.div_mod_block (j := u) hj
  have hs : 0 < s := by omega
  unfold lfIn
  simp only [hv, ↓reduceIte, Nat.add_sub_cancel_left, h1, h2, hus, hs, and_self, ↓reduceDIte]

/-- The entries of the copy `(255/256) rnd_{⌈log₂ d⌉+11}` have denominators dividing `2^{lfC d}`. -/
theorem lfCopy_den_dvd (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (i : Fin k ⊕ Fin s)
    (j : Fin s) : DenC (2 ^ lfC (k + s)) (lfCopy V' i j) := by
  have e : lfCopy V' i j = QC.ofQ (255 / 256) * rndC (lfSelBits (k + s)) (V' i (Sum.inr j)) := rfl
  have h256 : (255 / 256 : ℚ).den ∣ 256 := by
    have h := den_intDiv_dvd 255 256
    push_cast at h
    exact h
  rw [e]
  refine DenC.mono (DenC.mul (DenC.ofQ h256) (DenC.rnd _ _)) ?_
  exact Dvd.intro 1 (by unfold lfC; ring)

/-- **The input words are the numerators of the scanned rows of the copy** (`hY` of the units). -/
theorem lfIn_ynum (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (h16 : 16 * s ≤ k + s)
    (u : ℕ) (hu : u < ((allRows k s).take (16 * s)).length) (hum : u < 16 * s) :
    SelC.YNum s (lfC (k + s)) (qrow (lfCopy V') (((allRows k s).take (16 * s)).get ⟨u, hu⟩))
      (YrT s (lfIn V') u) (YiT (16 * s) s (lfIn V') u) := by
  intro j
  have hus : u < k + s := by omega
  rw [lfRows_take_get hu hus]
  have hd := lfCopy_den_dvd V' (ChildC.toIx u hus) j
  have hp : (2 : ℚ) ^ lfC (k + s) ≠ 0 := by positivity
  have er : YrT s (lfIn V') u j = numQ (lfC (k + s)) (lfCopy V' (ChildC.toIx u hus) j).re := by
    unfold YrT yrI; exact lfIn_re_num V' hum j.2 hus
  have ei : YiT (16 * s) s (lfIn V') u j =
      numQ (lfC (k + s)) (lfCopy V' (ChildC.toIx u hus) j).im := by
    unfold YiT yiI; exact lfIn_im_num V' hum j.2 hus
  rw [er, ei]
  apply QC.ext
  · show (lfCopy V' (ChildC.toIx u hus) j).re = ((numQ _ _ : ℤ) : ℚ) / 2 ^ _
    rw [numQ_eq hd.1, mul_div_cancel_right₀ _ hp]
  · show (lfCopy V' (ChildC.toIx u hus) j).im = ((numQ _ _ : ℤ) : ℚ) / 2 ^ _
    rw [numQ_eq hd.2, mul_div_cancel_right₀ _ hp]

/-- The counts fit the word: `4 (16 s + s) < 2^{lfW d - 1}`. -/
theorem lfW_count : 4 * (16 * s + s) < 2 ^ (lfW (k + s) - 1) := by
  have hdN : k + s ≤ 2 ^ Nat.clog 2 (k + s) := Nat.le_pow_clog one_lt_two _
  have h1 : 2 ^ Nat.clog 2 (k + s) ≤ 2 ^ (40 * Nat.clog 2 (k + s) + 472) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 : ∀ n : ℕ, 2 ^ (n + 7) = 2 ^ n * 128 := fun n => by ring
  have h2 : 2 ^ (lfW (k + s) - 1) = 2 ^ (40 * Nat.clog 2 (k + s) + 472) * 128 := by
    rw [show lfW (k + s) - 1 = 40 * Nat.clog 2 (k + s) + 472 + 7 by unfold lfW; omega, h7]
  have h3 : 1 ≤ 2 ^ (40 * Nat.clog 2 (k + s) + 472) := Nat.one_le_two_pow
  omega

/--
 **The gate count of the larger-fraction scan.** The final paragraph of Appendix H.2 (`subsec:fraction`):
"The second matrix--vector product and the update of `G_j` change only the constant in the bit cost
`O(d s² (1 + log d)²)`." The Boolean circuit `lfScanCirc k s` (words of `lfW d = 40⌈log₂ d⌉ + 480`
bits) has at most `2^32 d s² (1 + ⌈log₂ d⌉)²` gates, is well formed, and on the numerators of the
selection copy (`lfIn V'`) its output word of row `u < 16 s` is `1` iff the row is among the rows
`lfRows V'` chosen by the scan `lfScan` (`Exec.lfRows_spec` gives `‖Y_I‖ < 0.497`).
Hypotheses: those of `Exec.lfRows_spec` (`‖U‖ ≤ 1`, whole-matrix closeness `‖V' - U‖ ≤ ε ≤ 1/1024`, `m₀ = 16 s ≤ d`); the manuscript's column hypothesis (Appendix H.2, before Eq. (H.12): `‖Y' - Y‖ ≤ 1/1024`) is `lf_scan_gates_cols`;
no dyadic hypothesis on `V'` is needed (the input is the copy, which is dyadic by construction).
-/
theorem lf_scan_gates (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    (h16 : 16 * s ≤ k + s) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε) (he : ε ≤ 1 / 1024) :
    WF (nIn (16 * s) s * lfW (k + s)) (lfScanCirc k s) ∧
      (lfScanCirc k s).length ≤ 2 ^ 32 * (k + s) * s ^ 2 * (1 + Nat.clog 2 (k + s)) ^ 2 ∧
      ∀ (u : ℕ) (hu : u < 16 * s),
        Holds (run (inBits (lfW (k + s)) (nIn (16 * s) s) (lfIn V')) (nIn (16 * s) s * lfW (k + s))
            (lfScanCirc k s))
          (lfScanOut k s (selI (16 * s) s u)) (lfW (k + s))
          (if ChildC.toIx u (by omega) ∈ lfRows V' then 1 else 0) := by
  have hlen := lfRows_take_len (k := k) h16
  have hY : ∀ (u : ℕ) (hu : u < ((allRows k s).take (16 * s)).length), u < 16 * s →
      SelC.YNum s (lfC (k + s)) (qrow (lfCopy V') (((allRows k s).take (16 * s)).get ⟨u, hu⟩))
        (YrT s (lfIn V') u) (YiT (16 * s) s (lfIn V') u) :=
    fun u hu hum => lfIn_ynum V' h16 u hu hum
  have H := lfBounds_copy V' hs1 h16 hU hUe he (x := lfIn V') (fun _ _ => rfl)
  obtain ⟨c1, c2, c3⟩ := lf_circuit (W := lfW (k + s)) (B := offB k s) (by rw [hlen]) le_rfl hY H
    (offB_ok hs1 h16) (lfW_ok hs1 h16) lfW_count
  have hD : ∀ u < 16 * s, 0 < dU (16 * s) s (lfC (k + s)) (onePassMeshBits (k + s) s)
      (lfCopy V') ((allRows k s).take (16 * s)) (lfIn V') u := fun u hu =>
    lt_of_lt_of_le (by positivity) (H.hD u hu)
  refine ⟨c1, lf_gate_arith hs1 (by omega) c2 (lfScanProg_size hs1 h16 _ _ _ _), fun u hu => ?_⟩
  have h := c3 u hu
  rw [lfSel_eq V' h16 (fun v hv => lfAcc_all hY hD v hv (by omega)) u hu] at h
  exact h

end Instance

end LFC

end Refined

end LinearQuerySynthesis
