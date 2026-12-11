/-
The classical cost of the fixed-point QR of Proposition G.1 (`prop:householder`) in the package's cost model `Exec.Cnt`.
The proposition bounds classical compilation and evaluation by `N³ poly(n+p)`. Its proof states after Eq. (G.17):
"This calculation uses `O(N³)` scalar arithmetic operations ... each operation takes
`poly(t + log N)` bit operations". The proof concludes that the QR stage takes `N³ poly(n+p)` bit
operations.

* `qrRunC`: the counted run, the counted steps at the pivots `0, …, N - 1`; `qrRunC_val`: it
  computes `qrRun`.
* `qrStepC_cost_le`: one step costs at most `stepB t N = (10N² + 14N + 20) qK + 3 sqB(qW)` when the
  numbers of the step are bounded (entries `≤ 6`, stored vector `≤ 4`, `|s₀| ≤ 2`,
  `1/16 ≤ v_*† v_* ≤ 16`, all on the grid `2^{-t}`).
* `step_facts`: these bounds hold at every pivot of the run under the hypotheses of
  `qrRun_spec`, `qrRun_words` (`HouseQRRun`, `Householder.pre_bd` at `HouseQRLocal.lean:351`).
* **`qrRun_classical_cost`**: under exactly the hypotheses of `qrRun_words`, the counted run
  computes `qrRun t M` at cost at most `2^30 N³ (t + size N + 1)³`.
* **`householder_qr_classical_cost`** (Proposition G.1, classical clause for the QR stage): with
  `N = 2^n`, the working precision `t = hhT n p = p + 3n + 16` of `householder_synthesis`, the input
  bound of `householder_synthesis` and the input supplied on the grid `2^{-t}` (the fixed-point
  input format of Eq. (A.2) with `b_in = t`), the QR costs at most `2^43 N³ (n + p + 1)³`.
-/
import LinearQuerySynthesis.Consistency.HouseQRCost

/-!
# Proposition G.1: the classical cost of the fixed-point QR

Classical bit-cost analysis for the fixed-point Householder QR (`qrRunC`, `qrRun_classical_cost`,
`householder_qr_classical_cost`), building on `HouseQRRun` and `HouseQRCost`. The axiom audit of
its main declarations is in `checks/ConsistencyEndpoints.lean`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

section StepCost

variable {t N : ℕ}

/-- **The column update** costs at most `5N + 2` operations. -/
theorem colCost_le (hN : 1 ≤ N) {st : QRState N} {j : Fin N}
    (hM : ∀ i b, Bd (2 ^ t) 6 (st.M i b)) (hv : ∀ i, Bd (2 ^ t) 4 (stepV t st j i))
    (hvv : 1 / 16 ≤ stepVV t st j) (b : Fin N) : colCost t st j b ≤ (5 * N + 2) * qK t N := by
  have hM' := qMm_ge (N := N) hN
  have hMm : (qMm N : ℝ) = 4096 * N := by unfold qMm; push_cast; ring
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
  have hvC : ∀ i, Bd (2 ^ t) 4 (vC t st j i) := by rw [vC_eq]; exact hv
  -- `β̂`
  have hvvpos : (0 : ℚ) < stepVV t st j := lt_of_lt_of_le (by norm_num) hvv
  have hβ0 : |((2 / stepVV t st j : ℚ) : ℝ)| ≤ 32 := by
    have h1 : (2 / stepVV t st j : ℚ) ≤ 32 := by
      rw [div_le_iff₀ hvvpos]
      linarith
    have h0 : (0 : ℚ) ≤ 2 / stepVV t st j := by positivity
    rw [abs_of_nonneg (by exact_mod_cast h0)]
    exact_mod_cast h1
  have hβ1 := rndQ_bd (e := t) hβ0
  have hβ : Bd (2 ^ t) 33 (QC.ofQ (betaC t st j).val) := by
    rw [betaC_val]
    unfold stepBeta
    exact bd_ofQ hβ1.1 (by linarith [hβ1.2])
  have hβsz : szC (QC.ofQ (betaC t st j).val) ≤ qZ t N :=
    szC_qZ (e := t) (by omega) hβ (by linarith)
  -- the dot product
  have hd : Bd (2 ^ t * 2 ^ t) (N * (4 * 6)) (dC t st j b).val := by
    rw [dC_val]
    exact bd_dot (fun i => (hv i).star) (fun i => hM i b)
  have hd' : Bd (2 ^ (2 * t)) (N * (4 * 6)) (dC t st j b).val := by
    rw [← two_pow_mul_two_pow]
    exact hd
  have hdsz : szC (dC t st j b).val ≤ qZ t N := szC_qZ (by omega) hd' (by rw [hMm]; linarith)
  have c1 : (dC t st j b).cost ≤ 2 * N * qK t N := by
    have h := dotC_cost (Dm := 2 ^ (3 * t)) (Mm := qMm N) (b := t) (Du := 2 ^ t) (Dv := 2 ^ t)
      (Mu := 4) (Mv := 6) (u := fun i => star (vC t st j i)) (v := fun i => st.M i b)
      (by rw [two_pow_mul_two_pow]; exact pow_dvd_pow 2 (by omega))
      (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 2 (by omega)) (by positivity) (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by rw [hMm]; linarith)
      (fun i => (hvC i).star) (fun i => hM i b)
    exact h.trans (Nat.mul_le_mul_left _ (cU_mono (by unfold qZ; omega)))
  have c2 : cMul (QC.ofQ (betaC t st j).val) (dC t st j b).val ≤ qK t N :=
    cMul_qK (by omega) (by omega)
  -- `β̂ v_*† b` and `c_b`
  have e3 : (2 : ℕ) ^ t * (2 ^ t * 2 ^ t) = 2 ^ (3 * t) := by ring
  have hp : Bd (2 ^ (3 * t)) (33 * (N * (4 * 6))) (pC t st j b) := by
    have h := hβ.mul hd
    rw [e3] at h
    exact h
  have c3 : cRnd t (pC t st j b) ≤ qK t N := by
    apply cRnd_qK
    have : szC (pC t st j b) ≤ qZ t N := szC_qZ le_rfl hp (by rw [hMm]; linarith)
    omega
  have hc : Bd (2 ^ t) (792 * N + 2) (cC t st j b) :=
    (hp.rnd t).mono dvd_rfl (by linarith)
  have hcsz : szC (cC t st j b) ≤ qZ t N := szC_qZ (by omega) hc (by rw [hMm]; linarith)
  -- the entries
  have c4 : ∑ i, (cMul (cC t st j b) (vC t st j i) + cRnd t (cC t st j b * vC t st j i) +
      cAdd (st.M i b) (rndC t (cC t st j b * vC t st j i))) ≤ N * (3 * qK t N) := by
    have h := finset_sum_le (fun i => cMul (cC t st j b) (vC t st j i) +
      cRnd t (cC t st j b * vC t st j i) + cAdd (st.M i b) (rndC t (cC t st j b * vC t st j i)))
      (3 * qK t N) fun i => by
        have hvs : szC (vC t st j i) ≤ qZ t N := szC_qZ (by omega) (hvC i) (by linarith)
        have hw : Bd (2 ^ t * 2 ^ t) ((792 * N + 2) * 4) (cC t st j b * vC t st j i) :=
          hc.mul (hvC i)
        have hw' : Bd (2 ^ (2 * t)) ((792 * N + 2) * 4) (cC t st j b * vC t st j i) := by
          rw [← two_pow_mul_two_pow]
          exact hw
        have hwsz : szC (cC t st j b * vC t st j i) ≤ qZ t N :=
          szC_qZ (by omega) hw' (by rw [hMm]; linarith)
        have hr := hw.rnd t
        have hrsz : szC (rndC t (cC t st j b * vC t st j i)) ≤ qZ t N :=
          szC_qZ (by omega) hr (by rw [hMm]; linarith)
        have hMsz : szC (st.M i b) ≤ qZ t N := szC_qZ (by omega) (hM i b) (by linarith)
        have a1 : cMul (cC t st j b) (vC t st j i) ≤ qK t N := cMul_qK (by omega) (by omega)
        have a2 : cRnd t (cC t st j b * vC t st j i) ≤ qK t N := cRnd_qK (by omega)
        have a3 : cAdd (st.M i b) (rndC t (cC t st j b * vC t st j i)) ≤ qK t N :=
          cAdd_qK (by omega) (by omega)
        omega
    simpa using h
  unfold colCost
  have e : (5 * N + 2) * qK t N = 2 * N * qK t N + qK t N + qK t N + N * (3 * qK t N) := by ring
  rw [e]
  omega

/-- **The step up to the zero test** costs at most `11N + 16` operations and three square
roots. -/
theorem preCost_le (hN : 1 ≤ N) {st : QRState N} {j : Fin N}
    (hM : ∀ i b, Bd (2 ^ t) 6 (st.M i b)) (hv : ∀ i, Bd (2 ^ t) 4 (stepV t st j i))
    (hs : Bd (2 ^ t) 2 (stepS0 t st j)) :
    preCost t st j ≤ (11 * N + 16) * qK t N + 3 * sqB (qW t N) := by
  have hM' := qMm_ge (N := N) hN
  have hMm : (qMm N : ℝ) = 4096 * N := by unfold qMm; push_cast; ring
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hZ := qZ_ge t N
  have hx : ∀ i, Bd (2 ^ t) 6 (stepX st j i) := by
    intro i
    unfold stepX
    split_ifs
    · exact hM i j
    · exact ⟨DenC.zero _, by rw [QC.toC_zero, norm_zero]; norm_num⟩
  have hvC : ∀ i, Bd (2 ^ t) 4 (vC t st j i) := by rw [vC_eq]; exact hv
  have c1 := hhNuC_cost_le (t := t) hN hx
  have c2 := hhPhaseC_cost_le (t := t) hN (hM j j)
  have sph : szC (hhPhaseC t (st.M j j)).val ≤ 5 * qZ t N + 12 := by
    rw [hhPhaseC_val]
    exact szC_hhPhase_le hN (hM j j)
  have snu : szC (QC.ofQ (hhNuC t (stepX st j)).val) ≤ 2 * qZ t N + 5 := by
    rw [hhNuC_val, szC_ofQ_hh]
    have := szQ_hhNu_le hN hx
    omega
  have c3 : cMul (hhPhaseC t (st.M j j)).val (QC.ofQ (hhNuC t (stepX st j)).val) ≤ qK t N :=
    cMul_qK sph (by omega)
  have c4 : cRnd t ((hhPhaseC t (st.M j j)).val * QC.ofQ (hhNuC t (stepX st j)).val) ≤ qK t N := by
    apply cRnd_qK
    have := szC_mul_le_hh (hhPhaseC t (st.M j j)).val (QC.ofQ (hhNuC t (stepX st j)).val)
    omega
  have c5 : cAdd (stepX st j j) (s0C t st j) ≤ qK t N := by
    rw [s0C_eq]
    have h1 : szC (stepX st j j) ≤ qZ t N := szC_qZ (by omega) (hx j) (by linarith)
    have h2 : szC (stepS0 t st j) ≤ qZ t N := szC_qZ (by omega) hs (by linarith)
    exact cAdd_qK (by omega) (by omega)
  have c6 : ∑ i, (normSqC (vC t st j i)).cost ≤ N * (3 * qK t N) := by
    have h := finset_sum_le (fun i => (normSqC (vC t st j i)).cost) (3 * qK t N)
      fun i => normSqC_cost_le hN (hvC i) (by norm_num)
    simpa using h
  have hel : ∀ y ∈ (List.finRange N).map (fun i => (normSqC (vC t st j i)).val),
      y.den ∣ 2 ^ (2 * t) ∧ |(y : ℝ)| ≤ 16 := by
    intro y hy
    obtain ⟨i, rfl⟩ := mem_map_finRange hy
    have h := normSq_bd (hvC i)
    show (QC.normSq (vC t st j i)).den ∣ 2 ^ (2 * t) ∧ |((QC.normSq (vC t st j i) : ℚ) : ℝ)| ≤ 16
    exact ⟨h.1, by have := h.2.1; norm_num at this; linarith⟩
  have hlen : ((List.finRange N).map (fun i => (normSqC (vC t st j i)).val)).length = N := by simp
  have c7 : (vvC t st j).cost ≤ N * qK t N := by
    have h := sumC_cost (Mm := qMm N) (b := t) (pow_dvd_pow 2 (by omega : 2 * t ≤ 3 * t))
      (by positivity : 0 < 2 ^ (3 * t)) (by norm_num : (0 : ℝ) ≤ 16)
      (((List.finRange N).map fun i => (normSqC (vC t st j i)).val).map QC.ofQ) 0 0
      Bd.zero_acc
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact bd_ofQ (hel z hz).1 (hel z hz).2)
      (by rw [List.length_map, hlen, hMm]; push_cast; linarith)
    rw [List.length_map, hlen] at h
    exact h.trans (Nat.mul_le_mul_left _ (cU_mono (by unfold qZ; omega)))
  have c8 : cQ (vvC t st j).val 0 ≤ qK t N := by
    have hs' := list_sum_bd hel
    rw [hlen] at hs'
    have h1 : szQ (vvC t st j).val ≤ qZ t N := by
      unfold vvC
      rw [sumQC_val]
      exact szQ_qZ (by omega) hs'.1 hs'.2 (by rw [hMm]; linarith)
    exact cQ_qK (by omega) (by rw [szQ_zero]; omega)
  have hcN_le : 900 * cN N N ≤ qK t N := nine_hundred_cN_le_qK t N
  have c9 : 2 * N * cIdx N + N * cN N N ≤ 2 * N * qK t N := by
    have hi : cIdx N ≤ cN N N := cIdx_le_cN N
    calc 2 * N * cIdx N + N * cN N N
        ≤ 2 * N * cN N N + N * cN N N := Nat.add_le_add_right (Nat.mul_le_mul_left (2 * N) hi) _
      _ = N * (3 * cN N N) := by ring
      _ ≤ N * qK t N := Nat.mul_le_mul_left N (by omega)
      _ ≤ 2 * N * qK t N := Nat.mul_le_mul_right _ (by omega)
  unfold preCost
  have e : (11 * N + 16) * qK t N + 3 * sqB (qW t N) =
      (5 * N * qK t N + sqB (qW t N)) + (12 * qK t N + 2 * sqB (qW t N)) + qK t N + qK t N +
        qK t N + N * (3 * qK t N) + N * qK t N + qK t N + 2 * N * qK t N := by ring
  rw [e]
  omega

/-- The cost bound of one step. -/
def stepB (t N : ℕ) : ℕ := (10 * N ^ 2 + 14 * N + 20) * qK t N + 3 * sqB (qW t N)

/-- **One counted step plus two outer-loop index charges** costs at most `stepB t N`. -/
theorem qrStepC_cost_plus_two_cN_le (hN : 1 ≤ N) {st : QRState N} {j : Fin N}
    (hM : ∀ i b, Bd (2 ^ t) 6 (st.M i b)) (hv : ∀ i, Bd (2 ^ t) 4 (stepV t st j i))
    (hs : Bd (2 ^ t) 2 (stepS0 t st j)) (hvv1 : 1 / 16 ≤ stepVV t st j)
    (hvv2 : stepVV t st j ≤ 16) : (qrStepC t st j).cost + 2 * cN N N ≤ stepB t N := by
  have hpre := preCost_le hN hM hv hs
  have hcol := colCost_le hN hM hv hvv1
  have hZ := qZ_ge t N
  have hM' := qMm_ge (N := N) hN
  have hcN_le : 900 * cN N N ≤ qK t N := nine_hundred_cN_le_qK t N
  have hci : cIdx N ≤ cN N N := cIdx_le_cN N
  have hdec := qrStepC_cost_le_decomp hN t st j
  split_ifs at hdec with h0
  · have hidx0 : 5 * N * cN N N + 2 * cN N N ≤ N * qK t N := by
      have h1 : 5 * N + 2 ≤ 7 * N := by omega
      calc 5 * N * cN N N + 2 * cN N N = (5 * N + 2) * cN N N := by ring
        _ ≤ (7 * N) * cN N N := Nat.mul_le_mul_right _ h1
        _ = N * (7 * cN N N) := by ring
        _ ≤ N * qK t N := Nat.mul_le_mul_left N (by omega)
    have hNN : 12 * N + 16 ≤ 10 * N ^ 2 + 14 * N + 20 := by omega
    have hmul := Nat.mul_le_mul_right (qK t N) hNN
    have e0 : (12 * N + 16) * qK t N = (11 * N + 16) * qK t N + N * qK t N := by ring
    unfold stepB
    omega
  · have hvv0 : (0 : ℚ) ≤ stepVV t st j := le_trans (by norm_num) hvv1
    have svv : szQ (vvC t st j).val ≤ qZ t N := by
      rw [vvC_val]
      refine szQ_qZ (e := 2 * t) (by omega) ?_ (R := 16) ?_ (by linarith)
      · unfold stepVV
        rw [Fin.sum_univ_def]
        refine (list_sum_bd (R := 16) fun y hy => ?_).1
        obtain ⟨i, rfl⟩ := mem_map_finRange hy
        exact ⟨(normSq_bd (hv i)).1, by have := (normSq_bd (hv i)).2.1; norm_num at this; linarith⟩
      · rw [abs_of_nonneg (by exact_mod_cast hvv0)]
        exact_mod_cast hvv2
    have a1 : cQ 2 (vvC t st j).val ≤ qK t N := cQ_qK (by rw [szQ_two]; omega) (by omega)
    have a2 : (betaC t st j).cost ≤ qK t N := by
      show cRnd t (QC.ofQ (2 / (vvC t st j).val)) ≤ qK t N
      apply cRnd_qK
      rw [szC_ofQ_hh]
      have := szQ_div_le 2 (vvC t st j).val
      rw [szQ_two] at this
      omega
    have a3 : cAdd 0 (s0C t st j) ≤ qK t N := by
      rw [s0C_eq]
      have h1 : szC (stepS0 t st j) ≤ qZ t N := szC_qZ (by omega) hs (by linarith)
      have h2 : szC (0 : QC) = 2 := rfl
      exact cAdd_qK (by omega) (by omega)
    have aConj : (∑ i : Fin N, cQ 0 (vC t st j i).im) ≤ N * qK t N := by
      have h := finset_sum_le (fun i : Fin N => cQ 0 (vC t st j i).im) (qK t N) fun i => by
        rw [vC_eq]
        have hvi : szC (stepV t st j i) ≤ qZ t N := szC_qZ (by omega) (hv i) (by linarith)
        have him : szQ (stepV t st j i).im ≤ qZ t N := by unfold szC at hvi; omega
        exact cQ_qK (by rw [szQ_zero]; omega) (by omega)
      simpa using h
    have a4 : ∑ b ∈ Finset.univ.filter (fun b => j < b), colCost t st j b ≤
        (N - 1) * ((5 * N + 2) * qK t N) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun b _ => hcol b).trans ?_
      rw [smul_eq_mul]
      have hsub : Finset.univ.filter (fun b : Fin N => j < b) ⊆ Finset.univ.erase j := by
        intro b hb
        rw [Finset.mem_filter] at hb
        exact Finset.mem_erase.2 ⟨ne_of_gt hb.2, Finset.mem_univ b⟩
      have hcard : (Finset.univ.filter (fun b : Fin N => j < b)).card ≤ N - 1 :=
        (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])
      exact Nat.mul_le_mul_right _ hcard
    have a4c : N * qK t N + (N - 1) * ((5 * N + 2) * qK t N) ≤ N * ((5 * N + 2) * qK t N) := by
      have hN1 : N = N - 1 + 1 := by omega
      have h1 : N * ((5 * N + 2) * qK t N) =
          (N - 1) * ((5 * N + 2) * qK t N) + (5 * N + 2) * qK t N := by
        calc N * ((5 * N + 2) * qK t N)
            = (N - 1 + 1) * ((5 * N + 2) * qK t N) := congrArg (· * _) hN1
          _ = (N - 1) * ((5 * N + 2) * qK t N) + (5 * N + 2) * qK t N := by rw [Nat.add_mul, one_mul]
      have h2 : N * qK t N ≤ (5 * N + 2) * qK t N := Nat.mul_le_mul_right _ (by omega)
      omega
    have a5 : (5 * N ^ 2 + N) * cIdx N + (6 * N ^ 2 + 11 * N) * cN N N + 2 * cN N N ≤
        (5 * N ^ 2 + N) * qK t N := by
      have h1 : (5 * N ^ 2 + N) * cIdx N ≤ (5 * N ^ 2 + N) * cN N N :=
        Nat.mul_le_mul_left _ hci
      have hNsq : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
      have h2 : 11 * N ^ 2 + 12 * N + 2 ≤ 25 * N ^ 2 := by omega
      have h3 : (5 * N ^ 2 + N) * cN N N + (6 * N ^ 2 + 11 * N) * cN N N + 2 * cN N N =
          (11 * N ^ 2 + 12 * N + 2) * cN N N := by ring
      have h4 : 25 * N ^ 2 * cN N N ≤ N ^ 2 * qK t N := by
        calc 25 * N ^ 2 * cN N N = N ^ 2 * (25 * cN N N) := by ring
          _ ≤ N ^ 2 * qK t N := Nat.mul_le_mul_left _ (by omega)
      have h5 : N ^ 2 * qK t N ≤ (5 * N ^ 2 + N) * qK t N :=
        Nat.mul_le_mul_right _ (by omega)
      have h6 : (11 * N ^ 2 + 12 * N + 2) * cN N N ≤ 25 * N ^ 2 * cN N N :=
        Nat.mul_le_mul_right _ h2
      omega
    unfold stepB
    have e : (10 * N ^ 2 + 14 * N + 20) * qK t N = (11 * N + 16) * qK t N + qK t N + qK t N +
        qK t N + N * ((5 * N + 2) * qK t N) + (5 * N ^ 2 + N) * qK t N + qK t N := by ring
    rw [e]
    omega

/-- **One counted step** costs at most `stepB t N` when its numbers are bounded. -/
theorem qrStepC_cost_le (hN : 1 ≤ N) {st : QRState N} {j : Fin N}
    (hM : ∀ i b, Bd (2 ^ t) 6 (st.M i b)) (hv : ∀ i, Bd (2 ^ t) 4 (stepV t st j i))
    (hs : Bd (2 ^ t) 2 (stepS0 t st j)) (hvv1 : 1 / 16 ≤ stepVV t st j)
    (hvv2 : stepVV t st j ≤ 16) : (qrStepC t st j).cost ≤ stepB t N :=
  le_trans (Nat.le_add_right _ _) (qrStepC_cost_plus_two_cN_le hN hM hv hs hvv1 hvv2)

end StepCost

section Run

variable {N : ℕ}

/-- Counted pivot loop running `rem` elimination steps starting at pivot index `k` (`k + rem = N`),
explicitly charging `cN (rem + 1) 1 + cN k 1` for decrementing the remaining-step counter and
advancing the pivot index without constructing an intermediate `List.finRange N`. -/
def qrRunLoopC (t : ℕ) : (rem k : ℕ) → k + rem = N → QRState N → Cnt (QRState N)
  | 0, _, _, s => ⟨s, 0⟩
  | rem + 1, k, hk, s =>
    let st1 := qrStepC t s ⟨k, by omega⟩
    let rest := qrRunLoopC t rem (k + 1) (by omega) st1.val
    ⟨rest.val, cN (rem + 1) 1 + cN k 1 + st1.cost + rest.cost⟩

/-- **The counted fixed-point Householder QR**: runs the counted elimination steps for pivots
`0, …, N - 1` via `qrRunLoopC` without constructing an intermediate `List.finRange N`. -/
def qrRunC (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) : Cnt (QRState N) :=
  qrRunLoopC t N 0 (Nat.zero_add N) ⟨M, 0⟩

theorem qrRunLoopC_val (t : ℕ) :
    ∀ (rem k : ℕ) (hk : k + rem = N) (s : QRState N),
      (qrRunLoopC t rem k hk s).val = ((List.finRange N).drop k).foldl (qrStep t) s
  | 0, k, hk, s => by
      have hdrop : (List.finRange N).drop k = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [hdrop]; rfl
  | rem + 1, k, hk, s => by
      have hlt : k < N := by omega
      have hdrop : (List.finRange N).drop k = ⟨k, hlt⟩ :: (List.finRange N).drop (k + 1) := by
        have hk' : k < (List.finRange N).length := by simp [hlt]
        rw [List.drop_eq_getElem_cons hk']; simp
      rw [hdrop, List.foldl_cons]
      unfold qrRunLoopC
      dsimp only
      rw [qrRunLoopC_val t rem (k + 1) (by omega), qrStepC_val]

/-- **The counted run computes `qrRun`.** -/
theorem qrRunC_val (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) : (qrRunC t M).val = qrRun t M := by
  simpa [qrRunC, qrRun] using qrRunLoopC_val t N 0 (Nat.zero_add N) ⟨M, 0⟩

theorem qrRunLoopC_cost (t B : ℕ) (hN : 1 ≤ N) :
    ∀ (rem k : ℕ) (hk : k + rem = N) (s : QRState N),
      (∀ j (hj : j < rem),
        (qrStepC t ((((List.finRange N).drop k).take j).foldl (qrStep t) s)
          ⟨k + j, by omega⟩).cost + 2 * cN N N ≤ B) →
      (qrRunLoopC t rem k hk s).cost ≤ rem * B
  | 0, _, _, _, _ => by simp [qrRunLoopC]
  | rem + 1, k, hk, s, h => by
      have h0 : (qrStepC t s ⟨k, by omega⟩).cost + 2 * cN N N ≤ B := by
        simpa using h 0 (Nat.zero_lt_succ rem)
      have hlt : k < N := by omega
      have hdrop : (List.finRange N).drop k = ⟨k, hlt⟩ :: (List.finRange N).drop (k + 1) := by
        have hk' : k < (List.finRange N).length := by simp [hlt]
        rw [List.drop_eq_getElem_cons hk']; simp
      have ih := qrRunLoopC_cost t B hN rem (k + 1) (by omega) (qrStepC t s ⟨k, by omega⟩).val fun j hj => by
        have h1 := h (j + 1) (by omega)
        rw [hdrop, List.take_succ_cons, List.foldl_cons, ← qrStepC_val] at h1
        have hidx : (⟨k + (j + 1), by omega⟩ : Fin N) = ⟨k + 1 + j, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rwa [hidx] at h1
      have hc1 : cN (rem + 1) 1 ≤ cN N N := cN_mono (by omega) hN
      have hc2 : cN k 1 ≤ cN N N := cN_mono (by omega) hN
      unfold qrRunLoopC
      dsimp only
      rw [Nat.add_one_mul]
      omega

/-- **The numbers of every step of the run are bounded** (from `HouseQRRun`). -/
theorem step_facts {t : ℕ} {M : Matrix (Fin N) (Fin N) QC} (h : QRHyp t M) (j : Fin N) :
    (∀ i b, Bd (2 ^ t) 6 ((qrPre t M j).M i b)) ∧
      (∀ i, Bd (2 ^ t) 4 (stepV t (qrPre t M j) j i)) ∧
      Bd (2 ^ t) 2 (stepS0 t (qrPre t M j) j) ∧
      1 / 16 ≤ stepVV t (qrPre t M j) j ∧ stepVV t (qrPre t M j) j ≤ 16 := by
  obtain ⟨-, hv, hs⟩ := pivot_facts h j
  have e : ((stepVV t (qrPre t M j) j : ℚ) : ℝ) = ∑ i, ‖QC.toC ((qrRun t M).V i j)‖ ^ 2 := by
    rw [stepVV, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv i, QC.normSq_eq]
  refine ⟨fun i b => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := pre_bd h j.2.le i b
    exact ⟨a2.denC, a1⟩
  · rw [hv i]
    obtain ⟨a1, -, a3, -⟩ := h.words i j
    exact ⟨a3.denC, a1⟩
  · rw [hs]
    obtain ⟨-, a2, -, a4⟩ := h.words j j
    exact ⟨a4.neg.denC, by rw [QC.toC_neg, norm_neg]; exact a2⟩
  · have h1 := (h.spec j).1
    rw [← e] at h1
    exact (Rat.cast_le (K := ℝ)).1 (by push_cast; exact h1)
  · have h1 := (h.spec j).2
    rw [← e] at h1
    exact (Rat.cast_le (K := ℝ)).1 (by push_cast; exact h1)

theorem qrRunC_cost_le_stepB {t : ℕ} {M : Matrix (Fin N) (Fin N) QC} (h : QRHyp t M) :
    (qrRunC t M).cost ≤ N * stepB t N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [qrRunC, qrRunLoopC]
  · refine qrRunLoopC_cost t (stepB t N) hN N 0 (Nat.zero_add N) ⟨M, 0⟩ fun j hj => ?_
    simp only [List.drop_zero, zero_add]
    have e1 : ((List.finRange N).take j).foldl (qrStep t) ⟨M, 0⟩ = qrPre t M j := rfl
    rw [e1]
    obtain ⟨h1, h2, h3, h4, h5⟩ := step_facts h ⟨j, hj⟩
    exact qrStepC_cost_plus_two_cN_le hN h1 h2 h3 h4 h5

end Run

section Final

/-- **The step bound is `O(N² (t + log N)³)`.** -/
theorem stepB_le (t N : ℕ) (hN : 1 ≤ N) :
    stepB t N ≤ 2 ^ 30 * N ^ 2 * (t + Nat.size N + 1) ^ 3 := by
  set Y := t + Nat.size N + 1 with hYdef
  have hY : 1 ≤ Y := by omega
  have h4096 : (4096 : ℕ).size = 13 := by
    rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, size_two_pow]
  have hZ : qZ t N ≤ 2 * Nat.size N + 12 * t + 30 := by
    have h1 := Zof_two_pow_le (qMm N) (3 * t)
    have h2 := size_mul_le 4096 N
    unfold qZ
    unfold qMm at h1 ⊢
    omega
  have hK : qK t N ≤ 15397776 * Y ^ 2 := by
    unfold qK cU
    have h1 : 6 * (5 * qZ t N + 12) + t + 8 ≤ 981 * Y := by omega
    calc 16 * (6 * (5 * qZ t N + 12) + t + 8) ^ 2 ≤ 16 * (981 * Y) ^ 2 := by gcongr
      _ = 15397776 * Y ^ 2 := by ring
  have hW : qW t N ≤ 62 * Y := by unfold qW; omega
  have hS : sqB (qW t N) ≤ 81931500 * Y ^ 3 := by
    unfold sqB uN
    have h1 : 5 * qW t N + 5 ≤ 315 * Y := by omega
    have h2 : 2 * (2 * qW t N + 3) + 1 ≤ 255 * Y := by omega
    calc (5 * qW t N + 5) * (4 * (2 * (2 * qW t N + 3) + 1) ^ 2)
        ≤ (315 * Y) * (4 * (255 * Y) ^ 2) := by gcongr
      _ = 81931500 * Y ^ 3 := by ring
  have hA : 10 * N ^ 2 + 14 * N + 20 ≤ 44 * N ^ 2 := by nlinarith
  have hY2 : Y ^ 2 ≤ Y ^ 3 := Nat.pow_le_pow_right hY (by norm_num)
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
  have hK' : qK t N ≤ 15397776 * Y ^ 3 := hK.trans (Nat.mul_le_mul_left _ hY2)
  have hS' : sqB (qW t N) ≤ 81931500 * (N ^ 2 * Y ^ 3) :=
    hS.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hN2))
  calc stepB t N = (10 * N ^ 2 + 14 * N + 20) * qK t N + 3 * sqB (qW t N) := rfl
    _ ≤ (44 * N ^ 2) * (15397776 * Y ^ 3) + 3 * (81931500 * (N ^ 2 * Y ^ 3)) := by
        gcongr
    _ = 923296644 * N ^ 2 * Y ^ 3 := by ring
    _ ≤ 2 ^ 30 * N ^ 2 * Y ^ 3 := by gcongr; norm_num

/--
 **The classical cost of the fixed-point Householder QR** (proof of Proposition G.1, after Eq. (G.17)): under
exactly the hypotheses of the interface statement `qrRun_words` (the input within `δ ≤ 1/4` of a
unitary, `c_QR N² 2^{-t} ≤ 1/4`, the input on the grid `2^{-t}`), the counted run computes
`qrRun t M`, using `O(N³)` high-level scalar QR operations (including `O(N)` rounded square roots
via `sqrtGC`) whose bit-level implementation in the model `Exec.Cnt` (including all loop-index
counters) costs at most `2^30 N³ (t + size N + 1)³` bit operations.
-/
theorem qrRun_classical_cost {N t : ℕ} (M : Matrix (Fin N) (Fin N) QC)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ}
    (hδ : ‖cm M - U‖ ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (ht : 2 ^ 10 * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4)
    (hgrid : ∀ i j, ∃ a b : ℤ, (M i j).re = a / 2 ^ t ∧ (M i j).im = b / 2 ^ t) :
    (qrRunC t M).val = qrRun t M ∧
      (qrRunC t M).cost ≤ 2 ^ 30 * N ^ 3 * (t + Nat.size N + 1) ^ 3 := by
  refine ⟨qrRunC_val t M, ?_⟩
  have h : QRHyp t M := ⟨⟨U, δ, hU, hδ, hδ4⟩, ht, hgrid⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have := qrRunC_cost_le_stepB h
    simpa using this
  · calc (qrRunC t M).cost ≤ N * stepB t N := qrRunC_cost_le_stepB h
      _ ≤ N * (2 ^ 30 * N ^ 2 * (t + Nat.size N + 1) ^ 3) :=
          Nat.mul_le_mul_left _ (stepB_le t N hN)
      _ = 2 ^ 30 * N ^ 3 * (t + Nat.size N + 1) ^ 3 := by ring

/-- **Proposition G.1 (`prop:householder`), classical-cost clause for the QR stage** (see the cost analysis following Eq. (G.17)
and the final paragraph of the proof): with `N = 2^n`, the working precision `t = hhT n p = p + 3n + 16` (`O(n + p)`
bits) of `householder_synthesis`, the input bound of `householder_synthesis` (entrywise error at
most `ε/(64 N²)`, `ε = 2^{-p}`), and the input supplied on the grid `2^{-t}` (the fixed-point input
format of Eq. (A.2) with `b_in = t`, which `qrRun_words` assumes), the counted QR computes
`qrRun t Uin`, the QR that `householder_synthesis` uses (`hhVecs`, `hhPhases`), at cost at most
`2^43 N³ (n + p + 1)³ = N³ poly(n + p)`. -/
theorem householder_qr_classical_cost (n p : ℕ) (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU : U ∈ unitaryGroup (Fin (2 ^ n)) ℂ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (hin : ∀ i j, ‖QC.toC (Uin i j) - U i j‖ ≤ (1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2)
    (hgrid : ∀ i j, ∃ a b : ℤ, (Uin i j).re = a / 2 ^ hhT n p ∧ (Uin i j).im = b / 2 ^ hhT n p) :
    (qrRunC (hhT n p) Uin).val = qrRun (hhT n p) Uin ∧
      (qrRunC (hhT n p) Uin).cost ≤ 2 ^ 43 * (2 ^ n) ^ 3 * (n + p + 1) ^ 3 := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2n1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hp1 : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  have hh0 : (0 : ℝ) ≤ (1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2 := by positivity
  have hδ : ‖cm Uin - U‖ ≤ (2 : ℝ) ^ n * ((1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) := by
    have h := frobenius_entry_bound (X := cm Uin - U) hh0 (fun i j => by
      rw [Matrix.sub_apply, cm_apply]
      exact hin i j)
    refine h.trans (le_of_eq ?_)
    rw [Fintype.card_fin]
    push_cast
    ring
  have hδ4 : (2 : ℝ) ^ n * ((1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) ≤ 1 / 4 := by
    have e : (2 : ℝ) ^ n * ((1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) =
        (1 / 64) * (1 / 2 : ℝ) ^ p / 2 ^ n := by
      field_simp
    rw [e, div_le_iff₀ h2n]
    nlinarith
  have ht : 2 ^ 10 * ((2 ^ n : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ hhT n p ≤ 1 / 4 := by
    unfold hhT
    push_cast
    rw [_root_.one_div_pow, ← pow_mul, mul_one_div, div_le_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ 10 * 2 ^ (n * 2) * 4 = 2 ^ (n * 2 + 12) := by ring
    have h2 : (2 : ℝ) ^ (n * 2 + 12) ≤ 2 ^ (p + 3 * n + 16) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨hv, hc⟩ := qrRun_classical_cost Uin hU hδ hδ4 ht hgrid
  refine ⟨hv, hc.trans ?_⟩
  rw [size_two_pow]
  unfold hhT
  have h1 : p + 3 * n + 16 + (n + 1) + 1 ≤ 18 * (n + p + 1) := by omega
  calc 2 ^ 30 * (2 ^ n) ^ 3 * (p + 3 * n + 16 + (n + 1) + 1) ^ 3
      ≤ 2 ^ 30 * (2 ^ n) ^ 3 * (18 * (n + p + 1)) ^ 3 := by gcongr
    _ = 2 ^ 30 * 5832 * (2 ^ n) ^ 3 * (n + p + 1) ^ 3 := by ring
    _ ≤ 2 ^ 43 * (2 ^ n) ^ 3 * (n + p + 1) ^ 3 := by gcongr; norm_num

end Final

end Householder

end LinearQuerySynthesis
