/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.LargeFractionP2Ok` (`oT_eq`, `oP_eq`, `SS_eq`, `stB_succ`, `nIn_le_stB`, `rrI_lt`, ...). -/
import LinearQuerySynthesis.Consistency.LargeFractionKill

/-! ## Appendix H.2: every entry of the scan program is well formed -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace LFC

open SLC XC Exec Exec.OnePass Exec.LargeFraction

namespace P2

/-! ### Offsets -/

theorem oT_eq (s : ℕ) : oT s = 6 * s + 2 + 2 * (s * s) := rfl
theorem oP_eq (s : ℕ) : oP s = 6 * s + 9 + 2 * (s * s) := rfl
theorem SS_eq (s : ℕ) : SS s = 6 * s + 9 + 10 * (s * s) := rfl

section OK

variable {m s c b W B : ℕ}

theorem stB_succ (u : ℕ) : stB m s (u + 1) = stB m s u + SS s := by unfold stB; ring

theorem nIn_le_stB (u : ℕ) : nIn m s + 4 * (s * s) ≤ stB m s u := by unfold stB oS oG0 oR0; omega

theorem rrI_lt {u a j : ℕ} (ha : a < s) (hj : j < s) : rrI m s u a j < stB m s u := by
  have h := CholC.lt_block ha hj
  unfold rrI
  split_ifs with hu
  · subst hu; simp only [stB, zero_mul, add_zero]; unfold r0rI oS oG0; omega
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [stB_succ, Nat.add_sub_cancel]; unfold pairI oP SS; omega

theorem riI_lt {u a j : ℕ} (ha : a < s) (hj : j < s) : riI m s u a j < stB m s u := by
  have h := CholC.lt_block ha hj
  unfold riI
  split_ifs with hu
  · subst hu; simp only [stB, zero_mul, add_zero]; unfold r0iI oS oG0; omega
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [stB_succ, Nat.add_sub_cancel]; unfold pairI oP SS; omega

theorem grI_lt {u a j : ℕ} (ha : a < s) (hj : j < s) : grI m s u a j < stB m s u := by
  have h := CholC.lt_block ha hj
  unfold grI
  split_ifs with hu
  · subst hu; simp only [stB, zero_mul, add_zero]; unfold g0rI oS; omega
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [stB_succ, Nat.add_sub_cancel]; unfold gI SS; omega

theorem giI_lt {u a j : ℕ} (ha : a < s) (hj : j < s) : giI m s u a j < stB m s u := by
  have h := CholC.lt_block ha hj
  unfold giI
  split_ifs with hu
  · subst hu; simp only [stB, zero_mul, add_zero]; unfold g0iI oS; omega
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [stB_succ, Nat.add_sub_cancel]; unfold gI SS; omega

theorem yrI_lt {u j : ℕ} (hu : u < m) (hj : j < s) : yrI s u j < stB m s u := by
  have h := CholC.lt_block hu hj
  have := nIn_le_stB (m := m) (s := s) u
  unfold yrI nIn at *; omega

theorem yiI_lt {u j : ℕ} (hu : u < m) (hj : j < s) : yiI m s u j < stB m s u := by
  have h := CholC.lt_block hu hj
  have := nIn_le_stB (m := m) (s := s) u
  unfold yiI nIn at *; omega

theorem gI_lt {u a j t : ℕ} (ha : a < s) (hj : j < s) (ht : t < 2) :
    gI m s u a j t < stB m s u + (4 * s + 2 + 2 * (s * s)) := by
  have h := CholC.lt_block ha hj
  unfold gI; omega

/-- The pair slot of `(a, j)` at `t` is position `oP s + 8 (a s + j) + t` of the step. -/
theorem slot_pair {q : ℕ} (hq : q < SS s) (h6 : oP s ≤ q) :
    (q - oP s) / 8 / s < s ∧ (q - oP s) / 8 % s < s ∧
      q = oP s + (8 * ((q - oP s) / 8 / s * s + (q - oP s) / 8 % s) + (q - oP s) % 8) := by
  have := oP_eq s; have := SS_eq s
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; omega
    · exact h
  have hpp : (q - oP s) / 8 < s * s := by omega
  refine ⟨Nat.div_lt_of_lt_mul hpp, Nat.mod_lt _ hs, ?_⟩
  have e1 := Nat.div_add_mod ((q - oP s) / 8) s
  have e2 := Nat.div_add_mod (q - oP s) 8
  have e3 : (q - oP s) / 8 / s * s = s * ((q - oP s) / 8 / s) := Nat.mul_comm _ _
  omega

/-- The `G_{u+1}` slot of `(a, j)` at `t` is position `4s + 2 + 2 (a s + j) + t` of the step. -/
theorem slot_g {q : ℕ} (h0 : 4 * s + 2 ≤ q) (h1 : q < 4 * s + 2 + 2 * (s * s)) :
    (q - (4 * s + 2)) / 2 / s < s ∧ (q - (4 * s + 2)) / 2 % s < s ∧ (q - (4 * s + 2)) % 2 < 2 := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; omega
    · exact h
  have hpp : (q - (4 * s + 2)) / 2 < s * s := by omega
  exact ⟨Nat.div_lt_of_lt_mul hpp, Nat.mod_lt _ hs, Nat.mod_lt _ (by norm_num)⟩

theorem pair_varsLt {u a j t : ℕ} (ha : a < s) (hj : j < s) (ht : t < 8) :
    (pairE m s B u a j t).VarsLt (stB m s u + (oP s + (8 * (a * s + j) + t))) := by
  have := oT_eq s; have := oP_eq s
  have hR : ∀ {x y : ℕ}, x < s → y < s →
      rrI m s u x y < stB m s u + (oP s + (8 * (a * s + j) + t)) :=
    fun hx hy => lt_of_lt_of_le (rrI_lt hx hy) (Nat.le_add_right _ _)
  have hI : ∀ {x y : ℕ}, x < s → y < s →
      riI m s u x y < stB m s u + (oP s + (8 * (a * s + j) + t)) :=
    fun hx hy => lt_of_lt_of_le (riI_lt hx hy) (Nat.le_add_right _ _)
  have hP : ∀ {t' : ℕ}, t' < t → pairI m s u a j t' < stB m s u + (oP s + (8 * (a * s + j) + t)) :=
    fun h => by unfold pairI; omega
  have hv : ∀ {x : ℕ}, x < s → vI m s u x < stB m s u + (oP s + (8 * (a * s + j) + t)) :=
    fun h => by unfold vI; omega
  have hw : ∀ {x : ℕ}, x < s → wI m s u x < stB m s u + (oP s + (8 * (a * s + j) + t)) :=
    fun h => by unfold wI; omega
  have hD : dI m s u < stB m s u + (oP s + (8 * (a * s + j) + t)) := by unfold dI; omega
  have hsg : sgI m s u < stB m s u + (oP s + (8 * (a * s + j) + t)) := by unfold sgI; omega
  have hf : fI m s u < stB m s u + (oP s + (8 * (a * s + j) + t)) := by unfold fI; omega
  have hmin : min a j < s := lt_of_le_of_lt (min_le_left _ _) ha
  have hmax : max a j < s := max_lt ha hj
  unfold pairE
  split_ifs with g0 g1 g2 g3 g4 g5 g6 g7 g8 g9
  · exact ⟨⟨hv hmin, hv hmax⟩, ⟨hw hmin, hw hmax⟩⟩
  · exact ⟨⟨hw hmin, hv hmax⟩, ⟨hv hmin, hw hmax⟩⟩
  · exact ⟨⟨⟨hR hmin hmax, hD⟩, ⟨hsg, hP (by omega)⟩⟩, ⟨trivial, hD⟩⟩
  · exact ⟨hP (by omega), hf⟩
  · exact ⟨⟨⟨hI hmin hmax, hD⟩, ⟨hsg, hP (by omega)⟩⟩, ⟨trivial, hD⟩⟩
  · exact ⟨hP (by omega), hf⟩
  · exact ⟨trivial, hP (by omega), trivial⟩
  · exact ⟨trivial, hP (by omega), trivial⟩
  · exact ⟨trivial, hP (by omega), trivial⟩
  · exact ⟨trivial, trivial, hP (by omega)⟩
  · trivial

theorem gEnt_varsLt {u a j t T : ℕ} (hu : u < m) (ha : a < s) (hj : j < s) (hT : stB m s u ≤ T) :
    (gEnt m s u a j t).VarsLt T := by
  have h1 := grI_lt (m := m) (u := u) ha hj
  have h2 := giI_lt (m := m) (u := u) ha hj
  have h3 := yrI_lt (s := s) hu ha
  have h4 := yrI_lt (s := s) hu hj
  have h5 := yiI_lt (s := s) hu ha
  have h6 := yiI_lt (s := s) hu hj
  have hT' : ∀ {v : ℕ}, v < stB m s u → v < T := fun h => lt_of_lt_of_le h hT
  unfold gEnt
  split_ifs
  · exact ⟨hT' h1, ⟨hT' h3, hT' h4⟩, ⟨hT' h5, hT' h6⟩⟩
  · exact ⟨hT' h2, ⟨hT' h3, hT' h6⟩, ⟨hT' h5, hT' h4⟩⟩

theorem slot_varsLt {u q : ℕ} (hu : u < m) (hq : q < SS s) :
    (slotE m s c b W B u q).VarsLt (stB m s u + q) := by
  have := oT_eq s; have := oP_eq s; have := SS_eq s
  have hR : ∀ {a j : ℕ}, a < s → j < s → rrI m s u a j < stB m s u + q := fun ha hj =>
    lt_of_lt_of_le (rrI_lt ha hj) (Nat.le_add_right _ _)
  have hI : ∀ {a j : ℕ}, a < s → j < s → riI m s u a j < stB m s u + q := fun ha hj =>
    lt_of_lt_of_le (riI_lt ha hj) (Nat.le_add_right _ _)
  have hYr : ∀ {j : ℕ}, j < s → yrI s u j < stB m s u + q := fun hj =>
    lt_of_lt_of_le (yrI_lt hu hj) (Nat.le_add_right _ _)
  have hYi : ∀ {j : ℕ}, j < s → yiI m s u j < stB m s u + q := fun hj =>
    lt_of_lt_of_le (yiI_lt hu hj) (Nat.le_add_right _ _)
  unfold slotE
  by_cases h1 : q < s
  · rw [ite_eq_left h1]
    exact ChildC.varsLt_sumE s fun j hj => ⟨⟨hR h1 hj, hYr hj⟩, ⟨hI h1 hj, hYi hj⟩⟩
  rw [ite_eq_right h1]
  by_cases h2 : q < 2 * s
  · rw [ite_eq_left h2]
    exact ChildC.varsLt_sumE s fun j hj => ⟨⟨hI (by omega) hj, hYr hj⟩, ⟨hR (by omega) hj, hYi hj⟩⟩
  rw [ite_eq_right h2]
  by_cases h3 : q < 3 * s
  · rw [ite_eq_left h3]
    exact ChildC.varsLt_sumE s fun j hj => ⟨⟨hYr hj, hR hj (by omega)⟩, ⟨hYi hj, hI hj (by omega)⟩⟩
  rw [ite_eq_right h3]
  by_cases h4 : q < 4 * s
  · rw [ite_eq_left h4]
    exact ChildC.varsLt_sumE s fun j hj => ⟨⟨hYr hj, hI hj (by omega)⟩, ⟨hYi hj, hR hj (by omega)⟩⟩
  rw [ite_eq_right h4]
  by_cases h5 : q = 4 * s
  · rw [ite_eq_left h5]
    exact ChildC.varsLt_sumE s fun a ha =>
      ⟨⟨show prI m s u a < _ by unfold prI; omega, hYr ha⟩,
        ⟨show piI m s u a < _ by unfold piI; omega, hYi ha⟩⟩
  rw [ite_eq_right h5]
  by_cases h6 : q = 4 * s + 1
  · rw [ite_eq_left h6]
    exact ChildC.varsLt_sumE s fun a ha =>
      ⟨⟨show prI m s u a < _ by unfold prI; omega, show vI m s u a < _ by unfold vI; omega⟩,
        ⟨show piI m s u a < _ by unfold piI; omega, show wI m s u a < _ by unfold wI; omega⟩⟩
  rw [ite_eq_right h6]
  by_cases h7 : q < 4 * s + 2 + 2 * (s * s)
  · rw [ite_eq_left h7]
    obtain ⟨ha, hj, -⟩ := slot_g (s := s) (q := q) (by omega) h7
    exact gEnt_varsLt hu ha hj (Nat.le_add_right _ _)
  rw [ite_eq_right h7]
  by_cases h8 : q < 5 * s + 2 + 2 * (s * s)
  · rw [ite_eq_left h8]
    have ha : q - (4 * s + 2 + 2 * (s * s)) < s := by omega
    exact ChildC.varsLt_sumE s fun j hj =>
      ⟨⟨lt_of_lt_of_le (gI_lt ha hj (by norm_num)) (by omega), show vI m s u j < _ by unfold vI; omega⟩,
        ⟨lt_of_lt_of_le (gI_lt ha hj (by norm_num)) (by omega), show wI m s u j < _ by unfold wI; omega⟩⟩
  rw [ite_eq_right h8]
  by_cases h9 : q < oT s
  · rw [ite_eq_left h9]
    have ha : q - (5 * s + 2 + 2 * (s * s)) < s := by omega
    exact ChildC.varsLt_sumE s fun j hj =>
      ⟨⟨lt_of_lt_of_le (gI_lt ha hj (by norm_num)) (by omega), show wI m s u j < _ by unfold wI; omega⟩,
        ⟨lt_of_lt_of_le (gI_lt ha hj (by norm_num)) (by omega), show vI m s u j < _ by unfold vI; omega⟩⟩
  rw [ite_eq_right h9]
  by_cases h10 : q = oT s
  · rw [ite_eq_left h10]
    exact ChildC.varsLt_sumE s fun a ha =>
      ⟨⟨show prI m s u a < _ by unfold prI; omega, show zrI m s u a < _ by unfold zrI; omega⟩,
        ⟨show piI m s u a < _ by unfold piI; omega, show ziI m s u a < _ by unfold ziI; omega⟩⟩
  rw [ite_eq_right h10]
  by_cases h11 : q = oT s + 1
  · rw [ite_eq_left h11]
    exact ⟨⟨trivial, trivial, show lI m s u < _ by unfold lI; omega⟩, trivial⟩
  rw [ite_eq_right h11]
  by_cases h12 : q = oT s + 2
  · rw [ite_eq_left h12]
    have hl : lI m s u < stB m s u + q := by unfold lI; omega
    exact ⟨⟨⟨trivial, trivial, hl⟩, trivial, trivial, hl⟩,
      ⟨trivial, show qI m s u < _ by unfold qI; omega⟩, ⟨trivial, show tI m s u < _ by unfold tI; omega⟩⟩
  rw [ite_eq_right h12]
  by_cases h13 : q = oT s + 3
  · rw [ite_eq_left h13]
    exact ⟨⟨trivial, show x1I m s u < _ by unfold x1I; omega⟩,
      ⟨trivial, show x2I m s u < _ by unfold x2I; omega⟩⟩
  rw [ite_eq_right h13]
  by_cases h14 : q = oT s + 4
  · rw [ite_eq_left h14]
    exact ⟨trivial, trivial, show accI m s u < _ by unfold accI; omega⟩
  rw [ite_eq_right h14]
  by_cases h15 : q = oT s + 5
  · rw [ite_eq_left h15]
    exact ⟨trivial, show sgI m s u < _ by unfold sgI; omega, show lI m s u < _ by unfold lI; omega⟩
  rw [ite_eq_right h15]
  by_cases h16 : q = oT s + 6
  · rw [ite_eq_left h16]
    exact ⟨trivial, show dI m s u < _ by unfold dI; omega⟩
  rw [ite_eq_right h16]
  obtain ⟨ha, hj, hqe⟩ := slot_pair hq (by omega)
  have := pair_varsLt (m := m) (B := B) (u := u) ha hj (Nat.mod_lt (q - oP s) (by norm_num))
  rwa [← hqe] at this

end OK

end P2

open P2 in
/-- **Entry `j` of the program reads only variables below `nIn + j`**. -/
theorem lfProg_ok {m s c b W B : ℕ} : XLetsOK (lfProg m s c b W B) (nIn m s) := by
  unfold lfProg
  refine xLetsOK_append.2 ⟨xLetsOK_ofFn_of_lt fun p => ?_, xLetsOK_append.2
    ⟨xLetsOK_ofFn_of_lt fun p => ?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩⟩
  · unfold r0Ent; split_ifs <;> trivial
  · unfold g0Ent; split_ifs <;> trivial
  · simp only [List.length_ofFn]
    rw [xLetsOK_ofFn]
    intro p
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
    rw [e1]
    exact slot_varsLt hu hq
  · simp only [List.length_ofFn]
    rw [xLetsOK_ofFn]
    intro p
    have hp := p.2
    have hu : (p : ℕ) / 3 < m := by omega
    have e1 : nIn m s + 2 * (s * s) + 2 * (s * s) + m * SS s + (p : ℕ) = oC m s + (p : ℕ) := by
      unfold oC oS oG0 oR0; omega
    rw [e1]
    have hacc : ∀ {v : ℕ}, v < m → accI m s v < oC m s := fun {v} hv => by
      have h2 := CholC.lt_block hv (show oT s + 3 < SS s by unfold oT SS; omega)
      unfold accI stB oC; omega
    unfold cntEnt cntE
    split_ifs with h0 h1 h2
    · trivial
    · exact ⟨show cI m s ((p : ℕ) / 3 - 1) < _ by unfold cI; omega,
        lt_of_lt_of_le (hacc (by omega)) (Nat.le_add_right _ _)⟩
    · exact ⟨trivial, ⟨show cI m s ((p : ℕ) / 3) < _ by unfold cI; omega, trivial⟩⟩
    · exact ⟨lt_of_lt_of_le (hacc hu) (Nat.le_add_right _ _),
        show ltI m s ((p : ℕ) / 3) < _ by unfold ltI; omega⟩

/-! ### The layout lookups of the value function -/

namespace P2

section Lookup

variable {ρ : Type*} {m s c b B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}

theorem lfV_in {v : ℕ} (hv : v < nIn m s) : lfV m s c b B X rows x v = x v := by
  unfold lfV; rw [ite_eq_left hv]

theorem lfV_yr {u j : ℕ} (hu : u < m) (hj : j < s) :
    lfV m s c b B X rows x (yrI s u j) = YrT s x u j :=
  lfV_in (by have := CholC.lt_block hu hj; unfold yrI nIn; omega)

theorem lfV_yi {u j : ℕ} (hu : u < m) (hj : j < s) :
    lfV m s c b B X rows x (yiI m s u j) = YiT m s x u j :=
  lfV_in (by have := CholC.lt_block hu hj; unfold yiI nIn; omega)

theorem lfV_r0 {p : ℕ} (hp : p < 2 * (s * s)) :
    lfV m s c b B X rows x (nIn m s + p) = r0V s b p := by
  unfold lfV
  rw [ite_eq_right (by omega), ite_eq_left (by unfold oG0 oR0; omega),
    show nIn m s + p - oR0 m s = p by unfold oR0; omega]

theorem lfV_g0 {p : ℕ} (hp : p < 2 * (s * s)) :
    lfV m s c b B X rows x (nIn m s + 2 * (s * s) + p) = g0V s c p := by
  unfold lfV
  rw [ite_eq_right (by omega), ite_eq_right (by unfold oG0 oR0; omega),
    ite_eq_left (by unfold oS oG0 oR0; omega),
    show nIn m s + 2 * (s * s) + p - oG0 m s = p by unfold oG0 oR0; omega]

theorem lfV_r0r {a j : ℕ} (ha : a < s) (hj : j < s) :
    lfV m s c b B X rows x (r0rI m s a j) = if a = j then 128 * 2 ^ b else 0 := by
  have h1 := CholC.lt_block ha hj
  rw [show r0rI m s a j = nIn m s + (a * s + j) by unfold r0rI oR0; rfl, lfV_r0 (by omega), r0V,
    ite_eq_left h1, (CholC.div_mod_block hj).1, (CholC.div_mod_block hj).2]

theorem lfV_r0i {a j : ℕ} (ha : a < s) (hj : j < s) :
    lfV m s c b B X rows x (r0iI m s a j) = 0 := by
  have h1 := CholC.lt_block ha hj
  rw [show r0iI m s a j = nIn m s + (s * s + (a * s + j)) by unfold r0iI oR0; ring,
    lfV_r0 (by omega), r0V, ite_eq_right (by omega)]

theorem lfV_g0r {a j : ℕ} (ha : a < s) (hj : j < s) :
    lfV m s c b B X rows x (g0rI m s a j) = if a = j then 2 ^ (2 * c) else 0 := by
  have h1 := CholC.lt_block ha hj
  rw [show g0rI m s a j = nIn m s + 2 * (s * s) + (a * s + j) by unfold g0rI oG0 oR0; ring,
    lfV_g0 (by omega), g0V, ite_eq_left h1, (CholC.div_mod_block hj).1, (CholC.div_mod_block hj).2]

theorem lfV_g0i {a j : ℕ} (ha : a < s) (hj : j < s) :
    lfV m s c b B X rows x (g0iI m s a j) = 0 := by
  have h1 := CholC.lt_block ha hj
  rw [show g0iI m s a j = nIn m s + 2 * (s * s) + (s * s + (a * s + j)) by unfold g0iI oG0 oR0; ring,
    lfV_g0 (by omega), g0V, ite_eq_right (by omega)]

/-! #### The slots of a step -/

variable {u : ℕ}

theorem lfV_v (hu : u < m) {a : ℕ} (ha : a < s) :
    lfV m s c b B X rows x (vI m s u a) = vN m s b X rows x u a := by
  have := SS_eq s
  rw [vI, lfV_step hu (by omega), stepV, ite_eq_left ha]

theorem lfV_w (hu : u < m) {a : ℕ} (ha : a < s) :
    lfV m s c b B X rows x (wI m s u a) = wN m s b X rows x u a := by
  have := SS_eq s
  rw [wI, Nat.add_assoc, lfV_step hu (by omega), stepV, ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem lfV_pr (hu : u < m) {a : ℕ} (ha : a < s) :
    lfV m s c b B X rows x (prI m s u a) = prU m s b X rows x u a := by
  have := SS_eq s
  rw [prI, Nat.add_assoc, lfV_step hu (by omega), stepV, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem lfV_pi (hu : u < m) {a : ℕ} (ha : a < s) :
    lfV m s c b B X rows x (piI m s u a) = piU m s b X rows x u a := by
  have := SS_eq s
  rw [piI, Nat.add_assoc, lfV_step hu (by omega), stepV, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem lfV_l (hu : u < m) : lfV m s c b B X rows x (lI m s u) = lU m s b X rows x u := by
  have := SS_eq s
  rw [lI, lfV_step hu (by omega), stepV, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem lfV_q (hu : u < m) : lfV m s c b B X rows x (qI m s u) = qU m s b X rows x u := by
  have := SS_eq s
  rw [qI, Nat.add_assoc, lfV_step hu (by omega), stepV, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

theorem lfV_g (hu : u < m) {a j t : ℕ} (ha : a < s) (hj : j < s) (ht : t < 2) :
    lfV m s c b B X rows x (gI m s u a j t) =
      if t = 0 then GrT s c b X rows (u + 1) a j else GiT s c b X rows (u + 1) a j := by
  have := SS_eq s
  have h1 := CholC.lt_block ha hj
  rw [show gI m s u a j t = stB m s u + (4 * s + 2 + ((a * s + j) * 2 + t)) by unfold gI; ring,
    lfV_step hu (by omega), stepV, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
    (CholC.div_mod_block ht).1, (CholC.div_mod_block ht).2, (CholC.div_mod_block hj).1,
    (CholC.div_mod_block hj).2]

theorem lfV_gr (hu : u < m) {a j : ℕ} (ha : a < s) (hj : j < s) :
    lfV m s c b B X rows x (gI m s u a j 0) = GrT s c b X rows (u + 1) a j := by
  rw [lfV_g hu ha hj (by norm_num), ite_eq_left rfl]

theorem lfV_gi (hu : u < m) {a j : ℕ} (ha : a < s) (hj : j < s) :
    lfV m s c b B X rows x (gI m s u a j 1) = GiT s c b X rows (u + 1) a j := by
  rw [lfV_g hu ha hj (by norm_num), ite_eq_right (by norm_num)]

theorem lfV_zr (hu : u < m) {a : ℕ} (ha : a < s) :
    lfV m s c b B X rows x (zrI m s u a) = zrU m s c b X rows x u a := by
  have := SS_eq s
  rw [zrI, show stB m s u + 4 * s + 2 + 2 * (s * s) + a = stB m s u + (4 * s + 2 + 2 * (s * s) + a) by
      ring, lfV_step hu (by omega), stepV, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem lfV_zi (hu : u < m) {a : ℕ} (ha : a < s) :
    lfV m s c b B X rows x (ziI m s u a) = ziU m s c b X rows x u a := by
  have := SS_eq s; have := oT_eq s
  rw [ziI, show stB m s u + 5 * s + 2 + 2 * (s * s) + a = stB m s u + (5 * s + 2 + 2 * (s * s) + a) by
      ring, lfV_step hu (by omega), stepV, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The scalar slot `oT s + i` (`i < 7`) of a step. -/
theorem lfV_sc (hu : u < m) {i : ℕ} (hi : i < 7) :
    lfV m s c b B X rows x (stB m s u + oT s + i) = stepV m s c b B X rows x u (oT s + i) := by
  have := SS_eq s; have := oT_eq s
  rw [Nat.add_assoc, lfV_step hu (by omega)]

theorem lfV_t (hu : u < m) : lfV m s c b B X rows x (tI m s u) = tU m s c b X rows x u := by
  have := SS_eq s; have := oT_eq s
  rw [tI, lfV_step hu (by omega), stepV, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

theorem lfV_x1 (hu : u < m) : lfV m s c b B X rows x (x1I m s u) = x1U m s c b X rows x u := by
  have := SS_eq s; have := oT_eq s
  rw [x1I, lfV_sc hu (by norm_num), stepV, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem lfV_x2 (hu : u < m) : lfV m s c b B X rows x (x2I m s u) = x2U m s c b X rows x u := by
  have := SS_eq s; have := oT_eq s
  rw [x2I, lfV_sc hu (by norm_num), stepV, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem lfV_acc (hu : u < m) : lfV m s c b B X rows x (accI m s u) = accT m s c b X rows x u := by
  have := SS_eq s; have := oT_eq s
  rw [accI, lfV_sc hu (by norm_num), stepV, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

theorem lfV_sg (hu : u < m) : lfV m s c b B X rows x (sgI m s u) = sgU m s c b X rows x u := by
  have := SS_eq s; have := oT_eq s
  rw [sgI, lfV_sc hu (by norm_num), stepV, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem lfV_d (hu : u < m) : lfV m s c b B X rows x (dI m s u) = dU m s c b X rows x u := by
  have := SS_eq s; have := oT_eq s
  rw [dI, lfV_sc hu (by norm_num), stepV, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem lfV_f (hu : u < m) : lfV m s c b B X rows x (fI m s u) = 15 * dU m s c b X rows x u := by
  have := SS_eq s; have := oT_eq s
  rw [fI, lfV_sc hu (by norm_num), stepV, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

theorem pair_dec {a j t : ℕ} (hj : j < s) (ht : t < 8) :
    (oP s + (8 * (a * s + j) + t) - oP s) / 8 / s = a ∧
      (oP s + (8 * (a * s + j) + t) - oP s) / 8 % s = j ∧
      (oP s + (8 * (a * s + j) + t) - oP s) % 8 = t := by
  rw [Nat.add_sub_cancel_left, show 8 * (a * s + j) + t = (a * s + j) * 8 + t by ring,
    (CholC.div_mod_block ht).1, (CholC.div_mod_block ht).2, (CholC.div_mod_block hj).1,
    (CholC.div_mod_block hj).2]
  exact ⟨rfl, rfl, rfl⟩

theorem lfV_pair (hu : u < m) {a j t : ℕ} (ha : a < s) (hj : j < s) (ht : t < 8) :
    lfV m s c b B X rows x (pairI m s u a j t) = pairV m s c b B X rows x u a j t := by
  have := SS_eq s; have := oT_eq s; have := oP_eq s
  have h1 := CholC.lt_block ha hj
  obtain ⟨d1, d2, d3⟩ := pair_dec (a := a) hj ht
  rw [pairI, Nat.add_assoc, lfV_step hu (by omega), stepV]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), d1, d2, d3]

theorem lfV_cI (hu : u < m) : lfV m s c b B X rows x (cI m s u) = CT m s c b X rows x u := by
  rw [show cI m s u = oC m s + (u * 3 + 0) by unfold cI; ring, lfV_cnt hu (by norm_num)]; rfl

theorem lfV_ltI (hu : u < m) : lfV m s c b B X rows x (ltI m s u) = ltT m s c b X rows x u := by
  rw [show ltI m s u = oC m s + (u * 3 + 1) by unfold ltI; ring, lfV_cnt hu (by norm_num)]; rfl

end Lookup

end P2

end LFC

end Refined

end LinearQuerySynthesis
