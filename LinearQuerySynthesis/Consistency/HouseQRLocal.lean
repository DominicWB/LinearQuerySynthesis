/-
* `qrPre t M k`: the state before the pivot `k` (`qrPre_succ`, `qrPre_N`).
* A step at pivot `j` changes only the entries `(i, b)` with `i, b ≥ j`, and only the stored column
  `j` (`qrStep_M_of_lt`, `qrStep_V_ne_loc`); hence the frozen entries (`qrPre_M_frozen`,
  `qrPre_V_frozen`, `qrPre_V_zero`).
* The run commutes with a permutation of the columns that fixes the columns before the pivot
  (`qrStep_perm`, `qrPre_perm`), and such a permutation keeps the hypotheses (`QRHyp.perm`).
* **`pre_bd`**: under `QRHyp` (`qrRun_spec` and `qrRun_words`), every entry of every intermediate
  state lies on the grid `2^{-t}` and has modulus at
  most `6`; `pivot_facts`: the stored vector and `s₀` of the step at pivot `j` are the final stored
  column `j` and minus the final diagonal entry `j`, and `v_*† v_* ≠ 0`.

The intermediate bound is derived from the two interface statements only (they bound the final state):
the active entries of a later column `b` before the pivot `j` are, after swapping the columns `j`
and `b` of the input, the active pivot column of the swapped run, which the final stored vector of
that run bounds. The swap keeps the hypotheses (the operator norm is invariant under column
permutations).
-/
import LinearQuerySynthesis.Consistency.HouseDefs
import LinearQuerySynthesis.Consistency.HouseQRRun

/-! # Proposition G.1: the structure of the fixed-point QR run used by its classical cost -/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

section Local

variable {N : ℕ}

theorem qrState_ext {a b : QRState N} (h1 : a.M = b.M) (h2 : a.V = b.V) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

/-! ### The named pieces of one step -/

/-- The active pivot column `x` of the step at pivot `j`. -/
def stepX (st : QRState N) (j : Fin N) : Fin N → QC := fun i => if j ≤ i then st.M i j else 0

/-- The rounded target entry `s₀` of the step at pivot `j`. -/
def stepS0 (t : ℕ) (st : QRState N) (j : Fin N) : QC :=
  rndC t (hhPhase t (st.M j j) * QC.ofQ (hhNu t (stepX st j)))

/-- The stored vector `v_* = x + s₀ e_j` (Eq. (G.9)). -/
def stepV (t : ℕ) (st : QRState N) (j : Fin N) : Fin N → QC :=
  fun i => if i = j then stepX st j i + stepS0 t st j else stepX st j i

/-- `v_*† v_*`, exactly. -/
def stepVV (t : ℕ) (st : QRState N) (j : Fin N) : ℚ := ∑ i, QC.normSq (stepV t st j i)

/-- `β̂ = round(2 / v_*† v_*)`. -/
def stepBeta (t : ℕ) (st : QRState N) (j : Fin N) : ℚ := rndQ t (2 / stepVV t st j)

/-- `c_b = round(β̂ v_*† b)` for the column `b`. -/
def stepC (t : ℕ) (st : QRState N) (j b : Fin N) : QC :=
  rndC t (QC.ofQ (stepBeta t st j) * ∑ i, star (stepV t st j i) * st.M i b)

/-- The step in terms of the named pieces (definitional unfolding). -/
theorem qrStep_eq_loc (t : ℕ) (st : QRState N) (j : Fin N) :
    qrStep t st j = if stepVV t st j = 0 then st else
      { M := fun i b =>
          if b < j then st.M i b
          else if b = j then (if i = j then -stepS0 t st j else if j < i then 0 else st.M i b)
          else st.M i b - rndC t (stepC t st j b * stepV t st j i)
        V := fun i b => if b = j then stepV t st j i else st.V i b } := rfl

theorem rndC_zero_hh (t : ℕ) : rndC t 0 = 0 := by
  ext <;> simp [rndC, rndQ]

theorem stepV_of_lt (t : ℕ) (st : QRState N) {i j : Fin N} (h : i < j) : stepV t st j i = 0 := by
  simp [stepV, stepX, h.ne, not_le.2 h]

/-! ### Which entries a step changes -/

theorem qrStep_M_of_lt (t : ℕ) (st : QRState N) (j : Fin N) {i b : Fin N} (h : i < j ∨ b < j) :
    (qrStep t st j).M i b = st.M i b := by
  rw [qrStep_eq_loc]
  split_ifs with h0
  · rfl
  · show (if b < j then st.M i b
          else if b = j then (if i = j then -stepS0 t st j else if j < i then 0 else st.M i b)
          else st.M i b - rndC t (stepC t st j b * stepV t st j i)) = st.M i b
    rcases h with h | h
    · rw [stepV_of_lt t st h, mul_zero, rndC_zero_hh, sub_zero]
      have h1 : i ≠ j := h.ne
      have h2 : ¬ j < i := lt_asymm h
      simp only [h1, h2, ↓reduceIte, ite_self]
    · rw [ite_eq_left h]

theorem qrStep_V_ne_loc (t : ℕ) (st : QRState N) (j : Fin N) {i b : Fin N} (h : b ≠ j) :
    (qrStep t st j).V i b = st.V i b := by
  rw [qrStep_eq_loc]
  split_ifs with h0
  · rfl
  · show (if b = j then stepV t st j i else st.V i b) = st.V i b
    rw [ite_eq_right h]

theorem qrStep_V_self (t : ℕ) (st : QRState N) (j : Fin N) (h0 : stepVV t st j ≠ 0) (i : Fin N) :
    (qrStep t st j).V i j = stepV t st j i := by
  rw [qrStep_eq_loc, ite_eq_right h0]
  simp

theorem qrStep_M_self (t : ℕ) (st : QRState N) (j : Fin N) (h0 : stepVV t st j ≠ 0) :
    (qrStep t st j).M j j = -stepS0 t st j := by
  rw [qrStep_eq_loc, ite_eq_right h0]
  simp

theorem qrStep_of_zero (t : ℕ) (st : QRState N) (j : Fin N) (h0 : stepVV t st j = 0) :
    qrStep t st j = st := by
  rw [qrStep_eq_loc, ite_eq_left h0]

/-! ### The state before each pivot -/

/-- **The state before the pivot `k`**: the steps at the pivots `0, …, k - 1`. -/
def qrPre (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) (k : ℕ) : QRState N :=
  ((List.finRange N).take k).foldl (qrStep t) ⟨M, 0⟩

theorem qrPre_zero (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) : qrPre t M 0 = ⟨M, 0⟩ := rfl

theorem qrPre_succ (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) {k : ℕ} (hk : k < N) :
    qrPre t M (k + 1) = qrStep t (qrPre t M k) ⟨k, hk⟩ := by
  have hk' : k < (List.finRange N).length := by simpa using hk
  rw [qrPre, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hk']
  simp [qrPre]

theorem qrPre_N (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) : qrPre t M N = qrRun t M := by
  rw [qrPre, qrRun, List.take_of_length_le (by simp)]

theorem qrPre_M_frozen (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) {k k' : ℕ} (hkk : k ≤ k')
    (hk' : k' ≤ N) {i b : Fin N} (h : (i : ℕ) < k ∨ (b : ℕ) < k) :
    (qrPre t M k').M i b = (qrPre t M k).M i b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkk
  clear hkk
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : k + m < N := by omega
    rw [← Nat.add_assoc, qrPre_succ t M hm, qrStep_M_of_lt]
    · exact ih (by omega)
    · rcases h with h | h
      · exact Or.inl (show (i : ℕ) < k + m by omega)
      · exact Or.inr (show (b : ℕ) < k + m by omega)

theorem qrPre_V_frozen (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) {k k' : ℕ} (hkk : k ≤ k')
    (hk' : k' ≤ N) {i b : Fin N} (h : (b : ℕ) < k) :
    (qrPre t M k').V i b = (qrPre t M k).V i b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkk
  clear hkk
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : k + m < N := by omega
    rw [← Nat.add_assoc, qrPre_succ t M hm, qrStep_V_ne_loc]
    · exact ih (by omega)
    · intro e
      have := congrArg Fin.val e
      simp only at this
      omega

theorem qrPre_V_zero (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) {k : ℕ} (hk : k ≤ N) (i b : Fin N)
    (hb : k ≤ (b : ℕ)) : (qrPre t M k).V i b = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qrPre_succ t M (by omega), qrStep_V_ne_loc]
    · exact ih (by omega) (by omega)
    · intro e
      have := congrArg Fin.val e
      simp only at this
      omega

/-! ### Column permutations -/

theorem qrStep_perm (t : ℕ) (A V : Matrix (Fin N) (Fin N) QC) (j : Fin N)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ b, b ≤ j → σ b = b) :
    qrStep t ⟨A.submatrix id σ, V⟩ j =
      ⟨(qrStep t ⟨A, V⟩ j).M.submatrix id σ, (qrStep t ⟨A, V⟩ j).V⟩ := by
  have hj : σ j = j := hσ j le_rfl
  have hX : stepX ⟨A.submatrix id σ, V⟩ j = stepX ⟨A, V⟩ j := by
    funext i
    simp [stepX, hj]
  have hS : stepS0 t ⟨A.submatrix id σ, V⟩ j = stepS0 t ⟨A, V⟩ j := by
    unfold stepS0
    rw [hX]
    simp [hj]
  have hV : stepV t ⟨A.submatrix id σ, V⟩ j = stepV t ⟨A, V⟩ j := by
    funext i
    unfold stepV
    rw [hX, hS]
  have hVV : stepVV t ⟨A.submatrix id σ, V⟩ j = stepVV t ⟨A, V⟩ j := by
    unfold stepVV
    rw [hV]
  have hC : ∀ b, stepC t ⟨A.submatrix id σ, V⟩ j b = stepC t ⟨A, V⟩ j (σ b) := by
    intro b
    unfold stepC stepBeta
    rw [hVV, hV]
    rfl
  have heq : ∀ b, σ b = j ↔ b = j := by
    intro b
    constructor
    · intro h
      exact σ.injective (h.trans hj.symm)
    · intro h
      rw [h, hj]
  have hlt : ∀ b, σ b < j ↔ b < j := by
    intro b
    constructor
    · intro h
      have h1 := hσ (σ b) h.le
      have hb : σ b = b := σ.injective h1
      rwa [hb] at h
    · intro h
      rwa [hσ b h.le]
  rw [qrStep_eq_loc, qrStep_eq_loc, hVV]
  split_ifs with h0
  · rfl
  · refine qrState_ext ?_ ?_
    · funext i b
      simp only [hS, hV, hC]
      simp only [Matrix.submatrix, Matrix.of_apply, id, hlt, heq]
    · funext i b
      simp only [hV]

theorem qrPre_perm (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) (σ : Equiv.Perm (Fin N)) {k : ℕ}
    (hk : k ≤ N) (hσ : ∀ b : Fin N, (b : ℕ) < k → σ b = b) :
    qrPre t (M.submatrix id σ) k = ⟨(qrPre t M k).M.submatrix id σ, (qrPre t M k).V⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qrPre_succ t _ (by omega), qrPre_succ t M (by omega),
      ih (by omega) (fun b hb => hσ b (by omega))]
    exact qrStep_perm t _ _ ⟨k, by omega⟩ σ (fun b hb => hσ b (by
      have : (b : ℕ) ≤ k := hb
      omega))

theorem perm_unitary (σ : Equiv.Perm (Fin N)) :
    (1 : Matrix (Fin N) (Fin N) ℂ).submatrix id σ ∈ unitaryGroup (Fin N) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix, conjTranspose_one,
    submatrix_mul_equiv (1 : Matrix (Fin N) (Fin N) ℂ) 1 id σ id, Matrix.mul_one, submatrix_id_id]

theorem submatrix_eq_mul_perm (A : Matrix (Fin N) (Fin N) ℂ) (σ : Equiv.Perm (Fin N)) :
    A.submatrix id σ = A * (1 : Matrix (Fin N) (Fin N) ℂ).submatrix id σ := by
  have h := mul_submatrix_one (Equiv.refl (Fin N)) σ A
  simpa using h.symm

/-!  ### The hypotheses of the interface statements and the final bounds -/


theorem OnGrid.zero (t : ℕ) : OnGrid t 0 := ⟨0, 0, by simp, by simp⟩

theorem OnGrid.denC {t : ℕ} {a : QC} (ha : OnGrid t a) : DenC (2 ^ t) a := by
  obtain ⟨x, y, h1, h2⟩ := ha
  have e : ((2 : ℚ) ^ t) = ((2 ^ t : ℕ) : ℚ) := by push_cast; rfl
  refine ⟨?_, ?_⟩
  · rw [h1, e]; exact den_intDiv_dvd x (2 ^ t)
  · rw [h2, e]; exact den_intDiv_dvd y (2 ^ t)

/--
 **The hypotheses of the interface statements `qrRun_spec` and `qrRun_words`**: the input within
`δ ≤ 1/4` of a unitary, `c_QR N² u ≤ 1/4`, and on the grid.
-/
def QRHyp (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) : Prop :=
  (∃ (U : Matrix (Fin N) (Fin N) ℂ) (δ : ℝ), U ∈ unitaryGroup (Fin N) ℂ ∧ ‖cm M - U‖ ≤ δ ∧
      δ ≤ 1 / 4) ∧
    2 ^ 10 * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4 ∧
    ∀ i j, ∃ a b : ℤ, (M i j).re = a / 2 ^ t ∧ (M i j).im = b / 2 ^ t

theorem QRHyp.perm {t : ℕ} {M : Matrix (Fin N) (Fin N) QC} (h : QRHyp t M)
    (σ : Equiv.Perm (Fin N)) : QRHyp t (M.submatrix id σ) := by
  obtain ⟨⟨U, δ, hU, hδ, hδ4⟩, ht, hg⟩ := h
  have hP := perm_unitary σ
  refine ⟨⟨U.submatrix id σ, δ, ?_, ?_, hδ4⟩, ht, fun i j => hg i (σ j)⟩
  · rw [submatrix_eq_mul_perm]
    exact Submonoid.mul_mem _ hU hP
  · rw [cm_submatrix]
    show ‖(cm M - U).submatrix id σ‖ ≤ δ
    rw [submatrix_eq_mul_perm, norm_mul_unitary hP]
    exact hδ

/-- Entry-bound and grid-membership conclusions (`qrRun_words`) extracted from `QRHyp`. -/
theorem QRHyp.words {t : ℕ} {M : Matrix (Fin N) (Fin N) QC} (h : QRHyp t M) (i j : Fin N) :
    ‖QC.toC ((qrRun t M).V i j)‖ ≤ 4 ∧ ‖QC.toC ((qrRun t M).M i j)‖ ≤ 2 ∧
      OnGrid t ((qrRun t M).V i j) ∧ OnGrid t ((qrRun t M).M i j) := by
  obtain ⟨⟨U, δ, hU, hδ, hδ4⟩, ht, hg⟩ := h
  exact qrRun_words M hU hδ hδ4 ht hg i j

/-- Pivot-vector norm bounds (`qrRun_spec`) extracted from `QRHyp`. -/
theorem QRHyp.spec {t : ℕ} {M : Matrix (Fin N) (Fin N) QC} (h : QRHyp t M) (j : Fin N) :
    1 / 16 ≤ ∑ i, ‖QC.toC ((qrRun t M).V i j)‖ ^ 2 ∧
      ∑ i, ‖QC.toC ((qrRun t M).V i j)‖ ^ 2 ≤ 16 := by
  obtain ⟨⟨U, δ, hU, hδ, hδ4⟩, ht, hg⟩ := h
  exact (qrRun_spec M hU hδ hδ4 ht).2.1 j

/-! ### Every intermediate entry is bounded -/

/-- **The step at pivot `j`**: `v_*† v_* ≠ 0`, the stored vector is the final stored column `j`,
and `s₀` is minus the final diagonal entry `j`. -/
theorem pivot_facts {t : ℕ} {M : Matrix (Fin N) (Fin N) QC} (h : QRHyp t M) (j : Fin N) :
    stepVV t (qrPre t M j) j ≠ 0 ∧ (∀ i, stepV t (qrPre t M j) j i = (qrRun t M).V i j) ∧
      stepS0 t (qrPre t M j) j = -(qrRun t M).M j j := by
  have hj : (j : ℕ) < N := j.2
  have hV : ∀ i, (qrRun t M).V i j = (qrStep t (qrPre t M j) j).V i j := by
    intro i
    rw [← qrPre_N, qrPre_V_frozen t M (k := j + 1) (by omega) le_rfl (by omega),
      qrPre_succ t M hj, Fin.eta]
  have h0 : stepVV t (qrPre t M j) j ≠ 0 := by
    intro h0
    have hz : ∀ i, (qrRun t M).V i j = 0 := by
      intro i
      rw [hV i, qrStep_of_zero t _ j h0, qrPre_V_zero t M hj.le i j le_rfl]
    have h1 := (h.spec j).1
    simp only [hz, QC.toC_zero, norm_zero] at h1
    norm_num at h1
  refine ⟨h0, fun i => by rw [hV i, qrStep_V_self t _ j h0], ?_⟩
  rw [← qrPre_N, qrPre_M_frozen t M (k := j + 1) (by omega) le_rfl (Or.inl (by omega)),
    qrPre_succ t M hj, Fin.eta, qrStep_M_self t _ j h0, neg_neg]

/-- The active pivot column before the pivot `j`: on the grid, modulus at most `6`. -/
theorem pivot_col_bd {t : ℕ} {M : Matrix (Fin N) (Fin N) QC} (h : QRHyp t M) (j i : Fin N)
    (hji : j ≤ i) :
    ‖QC.toC ((qrPre t M j).M i j)‖ ≤ 6 ∧ OnGrid t ((qrPre t M j).M i j) := by
  obtain ⟨_, hv, hs⟩ := pivot_facts h j
  have hx : stepX (qrPre t M j) j i = (qrPre t M j).M i j := by simp [stepX, hji]
  by_cases hij : i = j
  · subst hij
    have e : (qrPre t M i).M i i = (qrRun t M).V i i + (qrRun t M).M i i := by
      have h1 := hv i
      simp only [stepV, hx, hs, ↓reduceIte] at h1
      rw [← h1]
      ring
    rw [e]
    obtain ⟨a1, a2, a3, a4⟩ := h.words i i
    refine ⟨?_, a3.add a4⟩
    rw [QC.toC_add]
    exact (norm_add_le _ _).trans (by linarith)
  · have e : (qrPre t M j).M i j = (qrRun t M).V i j := by
      rw [← hv i]
      simp [stepV, hij, hx]
    rw [e]
    obtain ⟨a1, -, a3, -⟩ := h.words i j
    exact ⟨a1.trans (by norm_num), a3⟩

/--
 **Every entry of every intermediate state** is on the grid `2^{-t}` and has modulus at most
`6`, under the hypotheses of the interface statements.
-/
theorem pre_bd {t : ℕ} {M : Matrix (Fin N) (Fin N) QC} (h : QRHyp t M) {k : ℕ} (hk : k ≤ N)
    (i b : Fin N) : ‖QC.toC ((qrPre t M k).M i b)‖ ≤ 6 ∧ OnGrid t ((qrPre t M k).M i b) := by
  by_cases hfr : (i : ℕ) < k ∨ (b : ℕ) < k
  · rw [← qrPre_M_frozen t M hk le_rfl hfr, qrPre_N]
    obtain ⟨-, a2, -, a4⟩ := h.words i b
    exact ⟨a2.trans (by norm_num), a4⟩
  · rw [not_or, not_lt, not_lt] at hfr
    have hkN : k < N := lt_of_le_of_lt hfr.1 i.2
    have hji : (⟨k, hkN⟩ : Fin N) ≤ i := hfr.1
    have hjb : (⟨k, hkN⟩ : Fin N) ≤ b := hfr.2
    rcases eq_or_lt_of_le hjb with hb | hb
    · rw [← hb]
      exact pivot_col_bd h ⟨k, hkN⟩ i hji
    · have hσ : ∀ c : Fin N, (c : ℕ) < k → Equiv.swap (⟨k, hkN⟩ : Fin N) b c = c := by
        intro c hc
        apply Equiv.swap_apply_of_ne_of_ne
        · intro e
          rw [e] at hc
          simp at hc
        · intro e
          rw [e] at hc
          omega
      have hpre := qrPre_perm t M (Equiv.swap (⟨k, hkN⟩ : Fin N) b) hkN.le hσ
      have hb' := pivot_col_bd (h.perm (Equiv.swap (⟨k, hkN⟩ : Fin N) b)) ⟨k, hkN⟩ i hji
      have e : (qrPre t (M.submatrix id (Equiv.swap (⟨k, hkN⟩ : Fin N) b)) (⟨k, hkN⟩ : Fin N)).M i
          ⟨k, hkN⟩ = (qrPre t M k).M i b := by
        show (qrPre t (M.submatrix id (Equiv.swap (⟨k, hkN⟩ : Fin N) b)) k).M i ⟨k, hkN⟩ = _
        rw [hpre]
        simp
      rwa [e] at hb'

end Local

end Householder

end LinearQuerySynthesis
