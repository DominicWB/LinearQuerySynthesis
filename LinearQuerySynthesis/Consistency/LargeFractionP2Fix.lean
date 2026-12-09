/- The pair slots 6 and 7 use `⌊(X + 15 B D)/(15 D)⌋ = ⌊X/(15 D)⌋ + B` (`off_div15`). -/
import LinearQuerySynthesis.Consistency.LargeFractionP2Ok
import LinearQuerySynthesis.Consistency.LargeFractionP1

/-! # Appendix H.2: the values `lfV` are the fixed point of the scan program -/

set_option autoImplicit false

open scoped Matrix

namespace LinearQuerySynthesis

namespace Refined

namespace LFC

open SLC XC Exec Exec.OnePass Exec.LargeFraction

namespace P2

/-! ### The numerators read by a step -/

section Truth

variable {ρ : Type*} {m s c b B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}

theorem stAt_zero : stAt s b X rows 0 = lfInit := rfl

theorem stAt_succ {u : ℕ} (hu : u < rows.length) :
    stAt s b X rows (u + 1) = lfStep b X (stAt s b X rows u) (rows.get ⟨u, hu⟩) := by
  have e : rows.take (u + 1) = rows.take u ++ [rows.get ⟨u, hu⟩] :=
    List.take_succ_eq_append_getElem hu
  unfold stAt
  rw [e, lfScan_append]

theorem numQ_div (b : ℕ) (f : ℤ) : numQ b ((f : ℚ) / 2 ^ b) = f := by
  unfold numQ
  rw [div_mul_cancel₀ _ (by positivity)]
  exact Int.floor_intCast f

/-- The values `RrT`, `RiT` are the numerators of `15 R` whenever `15 R` has numerators. -/
theorem RT_of_rnum {u : ℕ} {f g : ℕ → ℕ → ℤ}
    (h : SelC.RNum s b (QC.ofQ 15 • (stAt s b X rows u).R) f g) {a j : ℕ} (ha : a < s)
    (hj : j < s) : RrT s b X rows u a j = f a j ∧ RiT s b X rows u a j = g a j := by
  have e := h ⟨a, ha⟩ ⟨j, hj⟩
  rw [Matrix.smul_apply, smul_eq_mul, QC.ofQ_mul] at e
  have e1 := congrArg QC.re e
  have e2 := congrArg QC.im e
  simp only at e1 e2
  rw [RrT, RiT, dite_eq_left (show a < s ∧ j < s from ⟨ha, hj⟩),
    dite_eq_left (show a < s ∧ j < s from ⟨ha, hj⟩), e1, e2]
  exact ⟨numQ_div _ _, numQ_div _ _⟩

/-- The values `GrT`, `GiT` are the numerators of `G` whenever `G` has numerators. -/
theorem GT_of_rnum {u : ℕ} {f g : ℕ → ℕ → ℤ}
    (h : SelC.RNum s (2 * c) (stAt s b X rows u).G f g) {a j : ℕ} (ha : a < s) (hj : j < s) :
    GrT s c b X rows u a j = f a j ∧ GiT s c b X rows u a j = g a j := by
  have e := h ⟨a, ha⟩ ⟨j, hj⟩
  rw [GrT, GiT, dite_eq_left (show a < s ∧ j < s from ⟨ha, hj⟩),
    dite_eq_left (show a < s ∧ j < s from ⟨ha, hj⟩), e]
  exact ⟨numQ_div _ _, numQ_div _ _⟩

theorem RT_zero {a j : ℕ} (ha : a < s) (hj : j < s) :
    RrT s b X rows 0 a j = (if a = j then 128 * 2 ^ b else 0) ∧ RiT s b X rows 0 a j = 0 := by
  have h := (lfInit_num (ρ := ρ) (s := s) (b := b) (c := 0)).1
  have h0 : stAt s b X rows 0 = lfInit := stAt_zero
  rw [← h0] at h
  exact RT_of_rnum h ha hj

theorem GT_zero {a j : ℕ} (ha : a < s) (hj : j < s) :
    GrT s c b X rows 0 a j = (if a = j then 2 ^ (2 * c) else 0) ∧ GiT s c b X rows 0 a j = 0 := by
  have h := (lfInit_num (ρ := ρ) (s := s) (b := b) (c := c)).2
  have h0 : stAt s b X rows 0 = lfInit := stAt_zero
  rw [← h0] at h
  exact GT_of_rnum h ha hj

/-- **One step in numerators**: after row `u`, the numerators of `15 R` are `nRe15`, `nIm15` of
those before it (with the program's acceptance bit `accT`), and those of `G` are `G_u - x x†`. From
the P1 interfaces `lfTruth`, `lfAcc_truth`, `lfStep_num`, `lfStep_G_num`. -/
theorem RT_succ (hm : m ≤ rows.length)
    (hY : ∀ (u : ℕ) (hu : u < rows.length), u < m →
      SelC.YNum s c (qrow X (rows.get ⟨u, hu⟩)) (YrT s x u) (YiT m s x u))
    (hD : ∀ u < m, 0 < dU m s c b X rows x u) {u : ℕ} (hu : u < m) {a j : ℕ} (ha : a < s)
    (hj : j < s) :
    (RrT s b X rows (u + 1) a j = nRe15 s b c (RrT s b X rows u) (RiT s b X rows u) (YrT s x u)
        (YiT m s x u) (accT m s c b X rows x u) a j ∧
      RiT s b X rows (u + 1) a j = nIm15 s b c (RrT s b X rows u) (RiT s b X rows u) (YrT s x u)
        (YiT m s x u) (accT m s c b X rows x u) a j) ∧
    (GrT s c b X rows (u + 1) a j = GrT s c b X rows u a j -
        (YrT s x u a * YrT s x u j + YiT m s x u a * YiT m s x u j) ∧
      GiT s c b X rows (u + 1) a j = GiT s c b X rows u a j -
        (YrT s x u a * YiT m s x u j - YiT m s x u a * YrT s x u j)) := by
  have hul : u < rows.length := lt_of_lt_of_le hu hm
  obtain ⟨hRu, hGu⟩ := lfTruth (m := m) hY hu.le hul.le (fun v hv => hD v (by omega))
  have hGu1 := (lfTruth (m := m) hY (Nat.succ_le_of_lt hu) (Nat.succ_le_of_lt hul)
    (fun v hv => hD v (by omega))).2
  have hYu := hY u hul hu
  have hacc := lfAcc_truth (m := m) (x := x) hul hYu hRu hGu1
  rw [stAt_succ hul, lfStep_G] at hacc
  have hN := lfStep_num hRu hYu hacc (hD u hu)
  have hGN := lfStep_G_num (b := b) hGu hYu
  rw [← stAt_succ hul] at hN hGN
  exact ⟨RT_of_rnum hN ha hj, GT_of_rnum hGN ha hj⟩

end Truth

/-! ### The lookups of the numerators read by step `u` -/

section Read

variable {ρ : Type*} {m s c b B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}
  {u : ℕ}

theorem lfV_rr (hu : u < m) {a j : ℕ} (ha : a < s) (hj : j < s) :
    lfV m s c b B X rows x (rrI m s u a j) = RrT s b X rows u a j := by
  unfold rrI
  split_ifs with h0
  · subst h0; rw [lfV_r0r ha hj, (RT_zero ha hj).1]
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [Nat.add_sub_cancel, lfV_pair (by omega) ha hj (by norm_num)]
    rfl

theorem lfV_ri (hu : u < m) {a j : ℕ} (ha : a < s) (hj : j < s) :
    lfV m s c b B X rows x (riI m s u a j) = RiT s b X rows u a j := by
  unfold riI
  split_ifs with h0
  · subst h0; rw [lfV_r0i ha hj, (RT_zero ha hj).2]
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [Nat.add_sub_cancel, lfV_pair (by omega) ha hj (by norm_num)]
    rfl

theorem lfV_grU (hu : u < m) {a j : ℕ} (ha : a < s) (hj : j < s) :
    lfV m s c b B X rows x (grI m s u a j) = GrT s c b X rows u a j := by
  unfold grI
  split_ifs with h0
  · subst h0; rw [lfV_g0r ha hj, (GT_zero ha hj).1]
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [Nat.add_sub_cancel, lfV_gr (by omega) ha hj]

theorem lfV_giU (hu : u < m) {a j : ℕ} (ha : a < s) (hj : j < s) :
    lfV m s c b B X rows x (giI m s u a j) = GiT s c b X rows u a j := by
  unfold giI
  split_ifs with h0
  · subst h0; rw [lfV_g0i ha hj, (GT_zero ha hj).2]
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [Nat.add_sub_cancel, lfV_gi (by omega) ha hj]

end Read

/-! ### The fixed point -/

theorem off_div15 (X D Bz : ℤ) (hD : 15 * D ≠ 0) :
    (X + 15 * Bz * D) / (15 * D) = X / (15 * D) + Bz := by
  rw [show X + 15 * Bz * D = X + Bz * (15 * D) by ring, Int.add_mul_ediv_right _ _ hD]

section Fix

variable {ρ : Type*} {m s c b W B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}
  {u : ℕ}

theorem pair_fix (hm : m ≤ rows.length)
    (hY : ∀ (u : ℕ) (hu : u < rows.length), u < m →
      SelC.YNum s c (qrow X (rows.get ⟨u, hu⟩)) (YrT s x u) (YiT m s x u))
    (hD : ∀ u < m, 0 < dU m s c b X rows x u) (hu : u < m) {a j t : ℕ} (ha : a < s)
    (hj : j < s) (_ht : t < 8) :
    pairV m s c b B X rows x u a j t =
      (pairE m s B u a j t).eval (lfV m s c b B X rows x) := by
  have hmin : min a j < s := lt_of_le_of_lt (min_le_left _ _) ha
  have hmax : max a j < s := max_lt ha hj
  have hD0 : 15 * dU m s c b X rows x u ≠ 0 := by have := hD u hu; omega
  obtain ⟨⟨hR, hI⟩, -⟩ := RT_succ hm hY hD hu ha hj
  unfold pairV pairE
  split_ifs with g0 g1 g2 g3 g4 g5 g6 g7 g8 g9
  · simp only [XE.eval, WExp.eval]
    rw [lfV_v hu hmin, lfV_v hu hmax, lfV_w hu hmin, lfV_w hu hmax]
    rfl
  · simp only [XE.eval, WExp.eval]
    rw [lfV_v hu hmin, lfV_v hu hmax, lfV_w hu hmin, lfV_w hu hmax]
    rfl
  · simp only [XE.eval, WExp.eval]
    rw [lfV_rr hu hmin hmax, lfV_d hu, lfV_sg hu, lfV_pair hu ha hj (by norm_num)]
    rfl
  · simp only [XE.eval]
    rw [lfV_f hu, lfV_pair hu ha hj (by norm_num)]
    rfl
  · simp only [XE.eval, WExp.eval]
    rw [lfV_ri hu hmin hmax, lfV_d hu, lfV_sg hu, lfV_pair hu ha hj (by norm_num)]
    rfl
  · simp only [XE.eval]
    rw [lfV_f hu, lfV_pair hu ha hj (by norm_num)]
    rfl
  · -- the real part on the diagonal
    have haj : a = j := by assumption
    subst haj
    simp only [XE.eval, WExp.eval]
    rw [lfV_pair hu ha ha (by norm_num), hR, nRe15, ite_eq_right (lt_irrefl a),
      ite_eq_right (lt_irrefl a)]
    simp only [pairV, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte, min_self, max_self]
    rw [off_div15 _ _ _ hD0]
    simp only [DN, dU, sgU, lU, pU]
    ring
  · -- the real part off the diagonal
    have hne : a ≠ j := by assumption
    simp only [XE.eval, WExp.eval]
    rw [lfV_pair hu ha hj (by norm_num), hR, nRe15]
    simp only [pairV, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte]
    rw [off_div15 _ _ _ hD0]
    by_cases hlt : a < j
    · rw [ite_eq_left hlt, min_eq_left hlt.le, max_eq_right hlt.le]
      simp only [DN, dU, sgU, lU, pU]
      ring
    · have hgt : j < a := by omega
      rw [ite_eq_right hlt, ite_eq_left hgt, min_eq_right hgt.le, max_eq_left hgt.le]
      simp only [DN, dU, sgU, lU, pU]
      ring
  · -- the imaginary part, `a < j`
    have hlt : a < j := by assumption
    simp only [XE.eval, WExp.eval]
    rw [lfV_pair hu ha hj (by norm_num), hI, nIm15, ite_eq_left hlt]
    simp only [pairV, show (5 : ℕ) ≠ 0 by norm_num, show (5 : ℕ) ≠ 1 by norm_num,
      show (5 : ℕ) ≠ 2 by norm_num, show (5 : ℕ) ≠ 3 by norm_num, show (5 : ℕ) ≠ 4 by norm_num,
      ↓reduceIte, min_eq_left hlt.le, max_eq_right hlt.le]
    rw [off_div15 _ _ _ hD0]
    simp only [DN, dU, sgU, lU, qiU]
    ring
  · -- the imaginary part, `j < a`
    have hlt : j < a := by assumption
    simp only [XE.eval, WExp.eval]
    rw [lfV_pair hu ha hj (by norm_num), hI, nIm15, ite_eq_right (by omega), ite_eq_left hlt]
    simp only [pairV, show (5 : ℕ) ≠ 0 by norm_num, show (5 : ℕ) ≠ 1 by norm_num,
      show (5 : ℕ) ≠ 2 by norm_num, show (5 : ℕ) ≠ 3 by norm_num, show (5 : ℕ) ≠ 4 by norm_num,
      ↓reduceIte, min_eq_right hlt.le, max_eq_left hlt.le]
    rw [off_div15 _ _ _ hD0]
    simp only [DN, dU, sgU, lU, qiU]
    ring
  · -- the imaginary part on the diagonal
    rw [hI, nIm15, ite_eq_right (by assumption), ite_eq_right (by assumption)]
    rfl

theorem slot_fix (hm : m ≤ rows.length)
    (hY : ∀ (u : ℕ) (hu : u < rows.length), u < m →
      SelC.YNum s c (qrow X (rows.get ⟨u, hu⟩)) (YrT s x u) (YiT m s x u))
    (hx1 : ∀ u < m, InRange W (x1U m s c b X rows x u))
    (hx2 : ∀ u < m, InRange W (x2U m s c b X rows x u))
    (hD : ∀ u < m, 0 < dU m s c b X rows x u) (hu : u < m) {q : ℕ} (hq : q < SS s) :
    stepV m s c b B X rows x u q = (slotE m s c b W B u q).eval (lfV m s c b B X rows x) := by
  have := oT_eq s; have := oP_eq s; have := SS_eq s
  unfold stepV slotE
  by_cases h1 : q < s
  · rw [ite_eq_left h1, ite_eq_left h1]
    simp only [XE.eval]
    rw [ChildC.eval_sumE]
    unfold vN SelC.vrN
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [WExp.eval]
    rw [lfV_rr hu h1 hj', lfV_yr hu hj', lfV_ri hu h1 hj', lfV_yi hu hj']
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : q < 2 * s
  · rw [ite_eq_left h2, ite_eq_left h2]
    simp only [XE.eval]
    rw [ChildC.eval_sumE]
    unfold wN SelC.viN
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [WExp.eval]
    rw [lfV_rr hu (by omega) hj', lfV_yr hu hj', lfV_ri hu (by omega) hj', lfV_yi hu hj']
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : q < 3 * s
  · rw [ite_eq_left h3, ite_eq_left h3]
    simp only [XE.eval]
    rw [ChildC.eval_sumE]
    unfold prU SelC.prN
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [WExp.eval]
    rw [lfV_rr hu hj' (by omega), lfV_yr hu hj', lfV_ri hu hj' (by omega), lfV_yi hu hj']
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : q < 4 * s
  · rw [ite_eq_left h4, ite_eq_left h4]
    simp only [XE.eval]
    rw [ChildC.eval_sumE]
    unfold piU SelC.piN
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [WExp.eval]
    rw [lfV_rr hu hj' (by omega), lfV_yr hu hj', lfV_ri hu hj' (by omega), lfV_yi hu hj']
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : q = 4 * s
  · rw [ite_eq_left h5, ite_eq_left h5]
    simp only [XE.eval]
    rw [ChildC.eval_sumE]
    unfold lU SelC.lN
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    simp only [WExp.eval]
    rw [lfV_pr hu ha', lfV_yr hu ha', lfV_pi hu ha', lfV_yi hu ha']
    rfl
  rw [ite_eq_right h5, ite_eq_right h5]
  by_cases h6 : q = 4 * s + 1
  · rw [ite_eq_left h6, ite_eq_left h6]
    simp only [XE.eval]
    rw [ChildC.eval_sumE]
    unfold qU SelC.qN
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    simp only [WExp.eval]
    rw [lfV_pr hu ha', lfV_v hu ha', lfV_pi hu ha', lfV_w hu ha']
    rfl
  rw [ite_eq_right h6, ite_eq_right h6]
  by_cases h7 : q < 4 * s + 2 + 2 * (s * s)
  · rw [ite_eq_left h7, ite_eq_left h7]
    obtain ⟨ha, hj, -⟩ := slot_g (s := s) (q := q) (by omega) h7
    obtain ⟨-, hG1, hG2⟩ := RT_succ hm hY hD hu ha hj
    unfold gEnt
    by_cases ht0 : (q - (4 * s + 2)) % 2 = 0
    · rw [ite_eq_left ht0, ite_eq_left ht0]
      simp only [XE.eval, WExp.eval]
      rw [lfV_grU hu ha hj, lfV_yr hu ha, lfV_yr hu hj, lfV_yi hu ha, lfV_yi hu hj]
      exact hG1
    · rw [ite_eq_right ht0, ite_eq_right ht0]
      simp only [XE.eval, WExp.eval]
      rw [lfV_giU hu ha hj, lfV_yr hu ha, lfV_yi hu hj, lfV_yi hu ha, lfV_yr hu hj]
      exact hG2
  rw [ite_eq_right h7, ite_eq_right h7]
  by_cases h8 : q < 5 * s + 2 + 2 * (s * s)
  · rw [ite_eq_left h8, ite_eq_left h8]
    have ha : q - (4 * s + 2 + 2 * (s * s)) < s := by omega
    simp only [XE.eval]
    rw [ChildC.eval_sumE]
    unfold zrU
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [WExp.eval]
    rw [lfV_gr hu ha hj', lfV_v hu hj', lfV_gi hu ha hj', lfV_w hu hj']
  rw [ite_eq_right h8, ite_eq_right h8]
  by_cases h9 : q < oT s
  · rw [ite_eq_left h9, ite_eq_left h9]
    have ha : q - (5 * s + 2 + 2 * (s * s)) < s := by omega
    simp only [XE.eval]
    rw [ChildC.eval_sumE]
    unfold ziU
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [WExp.eval]
    rw [lfV_gr hu ha hj', lfV_w hu hj', lfV_gi hu ha hj', lfV_v hu hj']
  rw [ite_eq_right h9, ite_eq_right h9]
  by_cases h10 : q = oT s
  · rw [ite_eq_left h10, ite_eq_left h10]
    simp only [XE.eval]
    rw [ChildC.eval_sumE]
    unfold tU
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    simp only [WExp.eval]
    rw [lfV_pr hu ha', lfV_zr hu ha', lfV_pi hu ha', lfV_zi hu ha']
  rw [ite_eq_right h10, ite_eq_right h10]
  by_cases h11 : q = oT s + 1
  · rw [ite_eq_left h11, ite_eq_left h11]
    unfold x1U
    simp only [XE.eval, WExp.eval]
    rw [lfV_l hu]
  rw [ite_eq_right h11, ite_eq_right h11]
  by_cases h12 : q = oT s + 2
  · rw [ite_eq_left h12, ite_eq_left h12]
    unfold x2U
    simp only [XE.eval, WExp.eval]
    rw [lfV_l hu, lfV_q hu, lfV_t hu]
  rw [ite_eq_right h12, ite_eq_right h12]
  by_cases h13 : q = oT s + 3
  · rw [ite_eq_left h13, ite_eq_left h13]
    simp only [XE.eval, WExp.eval]
    rw [lfV_x1 hu, lfV_x2 hu, SelC.sign_div (hx1 u hu).1 (hx1 u hu).2,
      SelC.sign_div (hx2 u hu).1 (hx2 u hu).2]
    unfold accT
    by_cases e1 : 0 ≤ x1U m s c b X rows x u <;> by_cases e2 : 0 ≤ x2U m s c b X rows x u <;>
      simp [e1, e2]
  rw [ite_eq_right h13, ite_eq_right h13]
  by_cases h14 : q = oT s + 4
  · rw [ite_eq_left h14, ite_eq_left h14]
    unfold sgU
    simp only [XE.eval, WExp.eval]
    rw [lfV_acc hu]
  rw [ite_eq_right h14, ite_eq_right h14]
  by_cases h15 : q = oT s + 5
  · rw [ite_eq_left h15, ite_eq_left h15]
    unfold dU
    simp only [XE.eval, WExp.eval]
    rw [lfV_sg hu, lfV_l hu]
  rw [ite_eq_right h15, ite_eq_right h15]
  by_cases h16 : q = oT s + 6
  · rw [ite_eq_left h16, ite_eq_left h16]
    simp only [XE.eval, WExp.eval]
    rw [lfV_d hu]
  rw [ite_eq_right h16, ite_eq_right h16]
  obtain ⟨ha, hj, -⟩ := slot_pair hq (by omega)
  exact pair_fix hm hY hD hu ha hj (Nat.mod_lt _ (by norm_num))

theorem accT_01 (u : ℕ) : 0 ≤ accT m s c b X rows x u ∧ accT m s c b X rows x u ≤ 1 := by
  unfold accT; split_ifs <;> norm_num

theorem CT_bounds (u : ℕ) : 0 ≤ CT m s c b X rows x u ∧ CT m s c b X rows x u ≤ u := by
  unfold CT
  constructor
  · exact Finset.sum_nonneg fun v _ => (accT_01 v).1
  · calc ∑ v ∈ Finset.range u, accT m s c b X rows x v ≤ ∑ _v ∈ Finset.range u, (1 : ℤ) :=
          Finset.sum_le_sum fun v _ => (accT_01 v).2
      _ = u := by simp

theorem cnt_fix (hu : u < m) {t : ℕ} (ht : t < 3) (hW : 4 * (m + s) < 2 ^ (W - 1)) :
    cntV m s c b X rows x u t = (cntE m s W u t).eval (lfV m s c b B X rows x) := by
  have hPW : 4 * ((m : ℤ) + s) < (2 : ℤ) ^ (W - 1) := by exact_mod_cast hW
  unfold cntV cntE
  by_cases h0 : t = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hu0 : u = 0
    · subst hu0
      rw [ite_eq_left rfl]
      simp [CT, XE.eval, WExp.eval]
    · rw [ite_eq_right hu0]
      obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
      simp only [XE.eval, WExp.eval, Nat.add_sub_cancel]
      rw [lfV_cI (by omega), lfV_acc (by omega), CT, CT, Finset.sum_range_succ]
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : t = 1
  · subst h1
    rw [ite_eq_left rfl, ite_eq_left rfl]
    simp only [XE.eval, WExp.eval]
    have hb := CT_bounds (m := m) (s := s) (c := c) (b := b) (X := X) (rows := rows) (x := x) u
    rw [lfV_cI hu, SelC.sign_div (by omega) (by omega), ltT]
    split_ifs <;> first | rfl | omega
  rw [ite_eq_right h1, ite_eq_right h1]
  simp only [XE.eval, WExp.eval]
  rw [lfV_acc hu, lfV_ltI hu]
  rfl

end Fix

end P2

open P2 in
/--
**The values `lfV` are the fixed point of the program**. `hx1`, `hx2`: the two test integers fit the word (the sign is read by
`sar (W-1)`); `hW`: the counts fit the word; `hD`: the denominators are positive.
-/
theorem lfProg_fix {ρ : Type*} {m s c b W B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ}
    {x : ℕ → ℤ} (hm : m ≤ rows.length)
    (hY : ∀ (u : ℕ) (hu : u < rows.length), u < m →
      SelC.YNum s c (qrow X (rows.get ⟨u, hu⟩)) (YrT s x u) (YiT m s x u))
    (hx1 : ∀ u < m, InRange W (x1U m s c b X rows x u))
    (hx2 : ∀ u < m, InRange W (x2U m s c b X rows x u))
    (hD : ∀ u < m, 0 < dU m s c b X rows x u) (hW : 4 * (m + s) < 2 ^ (W - 1)) :
    XIsFix (lfProg m s c b W B) (lfV m s c b B X rows x) (nIn m s) := by
  unfold lfProg
  refine xIsFix_append.2 ⟨xIsFix_ofFn.2 fun p => ?_, xIsFix_append.2 ⟨?_,
    xIsFix_append.2 ⟨?_, ?_⟩⟩⟩
  · rw [lfV_r0 p.2]
    unfold r0V r0Ent
    split_ifs <;> rfl
  · rw [List.length_ofFn]
    refine xIsFix_ofFn.2 fun p => ?_
    rw [lfV_g0 p.2]
    unfold g0V g0Ent
    split_ifs <;> rfl
  · simp only [List.length_ofFn]
    refine xIsFix_ofFn.2 fun p => ?_
    have hp := p.2
    have hSS : 0 < SS s := by unfold SS; omega
    have hu : (p : ℕ) / SS s < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hp (Nat.mul_comm _ _))
    have hq : (p : ℕ) % SS s < SS s := Nat.mod_lt _ hSS
    have e1 : nIn m s + 2 * (s * s) + 2 * (s * s) + (p : ℕ) =
        stB m s ((p : ℕ) / SS s) + (p : ℕ) % SS s := by
      have := Nat.div_add_mod (p : ℕ) (SS s)
      unfold stB oS oG0 oR0
      rw [Nat.mul_comm ((p : ℕ) / SS s)]
      omega
    rw [e1, lfV_step hu hq]
    exact slot_fix hm hY hx1 hx2 hD hu hq
  · simp only [List.length_ofFn]
    refine xIsFix_ofFn.2 fun p => ?_
    have hp := p.2
    have hu : (p : ℕ) / 3 < m := by omega
    have e1 : nIn m s + 2 * (s * s) + 2 * (s * s) + m * SS s + (p : ℕ) =
        oC m s + ((p : ℕ) / 3 * 3 + (p : ℕ) % 3) := by
      have := Nat.div_add_mod (p : ℕ) 3
      unfold oC oS oG0 oR0; omega
    rw [e1, lfV_cnt hu (Nat.mod_lt _ (by norm_num))]
    exact cnt_fix hu (Nat.mod_lt _ (by norm_num)) hW

end LFC

end Refined

end LinearQuerySynthesis
