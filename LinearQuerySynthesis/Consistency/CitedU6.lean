import LinearQuerySynthesis.Consistency.CitedDefs
import LinearQuerySynthesis.Consistency.CitedSources
import LinearQuerySynthesis.Consistency.GateBoundRz

/-! # Theorem F.1: rotation words of length O((1 + log(1/eta))^4) from the published statements -/


open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Cited

open Matrix Elem

/-! ### The instruction set -/

/-- `iH`. -/
noncomputable def gH : Matrix (ZMod 2) (ZMod 2) ℂ := Complex.I • matH

/-- `e^{-iπ/8} T`. -/
noncomputable def gT : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Complex.exp (((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I) • matT

/-- **The instruction set** `G = {iH, -iH, e^{-iπ/8} T, e^{iπ/8} T†}` (`gH_conjTranspose`,
`gT_conjTranspose`). -/
noncomputable def suSet : Set (Matrix (ZMod 2) (ZMod 2) ℂ) := {gH, gHᴴ, gT, gTᴴ}

theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

theorem prod_zmod_two' (f : ZMod 2 → ℂ) : ∏ a, f a = f 0 * f 1 := Fin.prod_univ_two f

theorem star_exp_pi8 :
    star (Complex.exp (((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast; ring

theorem gH_conjTranspose : gHᴴ = (-Complex.I) • matH := by
  rw [gH, conjTranspose_smul, matH_conjTranspose, Complex.star_def, Complex.conj_I]

theorem gT_conjTranspose :
    gTᴴ = Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) • matTdg := by
  rw [gT, conjTranspose_smul, star_exp_pi8, matTdg_eq]

theorem smul_mem_unitaryGroup' {s : ℂ} (hs : ‖s‖ = 1) {M : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hM : M ∈ unitaryGroup (ZMod 2) ℂ) : s • M ∈ unitaryGroup (ZMod 2) ℂ := by
  have hss : s * star s = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; norm_num
  rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, hss, one_smul]
  exact mem_unitaryGroup_iff.1 hM

theorem conjTranspose_mem_su {M : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hM : M ∈ specialUnitaryGroup (ZMod 2) ℂ) : Mᴴ ∈ specialUnitaryGroup (ZMod 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff] at hM ⊢
  refine ⟨?_, ?_⟩
  · rw [← star_eq_conjTranspose]; exact Unitary.star_mem hM.1
  · rw [det_conjTranspose, hM.2, star_one]

theorem det_smul_two (s : ℂ) (M : Matrix (ZMod 2) (ZMod 2) ℂ) : (s • M).det = s ^ 2 * M.det := by
  rw [Matrix.det_smul, ZMod.card]

theorem det_matH : matH.det = -1 := by
  rw [show matH.det = matH 0 0 * matH 1 1 - matH 0 1 * matH 1 0 from Matrix.det_fin_two matH]
  simp only [matH, Matrix.of_apply, mul_zero, mul_one, LinearQuerySynthesis.sgn,
    ite_true, zmod2_one_ne_zero, ite_false]
  linear_combination (-2 : ℂ) * sqrt_two_inv_sq

theorem det_matT : matT.det = ω := by
  rw [matT, det_diagonal, prod_zmod_two', tph, tph, show (0 : ZMod 2).val = 0 from rfl,
    show (1 : ZMod 2).val = 1 from rfl, pow_zero, pow_one, one_mul]

theorem gH_mem_su : gH ∈ specialUnitaryGroup (ZMod 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨smul_mem_unitaryGroup' Complex.norm_I matH_mem_unitaryGroup, ?_⟩
  rw [gH, det_smul_two, det_matH, Complex.I_sq]; ring

theorem gT_mem_su : gT ∈ specialUnitaryGroup (ZMod 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨smul_mem_unitaryGroup' (Complex.norm_exp_ofReal_mul_I _) matT_mem_unitaryGroup, ?_⟩
  rw [gT, det_smul_two, det_matT, ω, ← Complex.exp_nat_mul, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  push_cast; ring

theorem suSet_finite : suSet.Finite := by
  simp [suSet]

theorem suSet_su : ∀ g ∈ suSet, g ∈ specialUnitaryGroup (ZMod 2) ℂ := by
  intro g hg
  simp only [suSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact gH_mem_su
  · exact conjTranspose_mem_su gH_mem_su
  · exact gT_mem_su
  · exact conjTranspose_mem_su gT_mem_su

theorem suSet_adj : ∀ g ∈ suSet, gᴴ ∈ suSet := by
  intro g hg
  simp only [suSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
  rcases hg with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (conjTranspose_conjTranspose _)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl (conjTranspose_conjTranspose _)))

/-! ### Words of `H, T, T†` and products of letters of `G` -/

/-- The unit scalar of a letter: `H ↦ i`, `T ↦ e^{-iπ/8}`, `T† ↦ e^{iπ/8}`. -/
noncomputable def ogPh : OG → ℂ
  | .H => Complex.I
  | .T => Complex.exp (((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I)
  | .Tdg => Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I)

theorem norm_ogPh (o : OG) : ‖ogPh o‖ = 1 := by
  cases o
  · exact Complex.norm_I
  · exact Complex.norm_exp_ofReal_mul_I _
  · exact Complex.norm_exp_ofReal_mul_I _

theorem ogPh_smul_mem (o : OG) : ogPh o • o.mat ∈ suSet := by
  simp only [suSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases o
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr gT_conjTranspose.symm))

theorem suSet_letter : ∀ g ∈ suSet, ∃ (o : OG) (s : ℂ), ‖s‖ = 1 ∧ g = s • o.mat := by
  intro g hg
  simp only [suSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨OG.H, Complex.I, Complex.norm_I, rfl⟩
  · exact ⟨OG.H, -Complex.I, by rw [norm_neg, Complex.norm_I], gH_conjTranspose⟩
  · exact ⟨OG.T, _, Complex.norm_exp_ofReal_mul_I _, rfl⟩
  · exact ⟨OG.Tdg, _, Complex.norm_exp_ofReal_mul_I _, gT_conjTranspose⟩

/-- **A word of `H, T, T†` is a unit scalar times a product of letters of `G`.** -/
theorem suSet_lift : ∀ l : List OG, ∃ L : List (Matrix (ZMod 2) (ZMod 2) ℂ),
    (∀ g ∈ L, g ∈ suSet) ∧ ∃ s : ℂ, ‖s‖ = 1 ∧ L.prod = s • owEval l
  | [] => ⟨[], by simp, 1, norm_one, by simp [owEval]⟩
  | o :: l => by
    obtain ⟨L, hL, s, hs, hp⟩ := suSet_lift l
    refine ⟨L ++ [ogPh o • o.mat], ?_, s * ogPh o, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact hL g hg
      · rw [List.mem_singleton.1 hg]; exact ogPh_smul_mem o
    · rw [norm_mul, hs, norm_ogPh, one_mul]
    · rw [List.prod_append, List.prod_singleton, hp, owEval, smul_mul_smul_comm]

/-- **A product of letters of `G` is a unit scalar times a word of `H, T, T†` of the same
length.** -/
theorem suSet_drop : ∀ L : List (Matrix (ZMod 2) (ZMod 2) ℂ), (∀ g ∈ L, g ∈ suSet) →
    ∃ (V : List OG) (s : ℂ), ‖s‖ = 1 ∧ V.length = L.length ∧ L.prod = s • owEval V
  | [], _ => ⟨[], 1, norm_one, rfl, by simp [owEval]⟩
  | g :: L, hL => by
    obtain ⟨o, t, ht, rfl⟩ := suSet_letter g (hL g List.mem_cons_self)
    obtain ⟨V, s, hs, hlen, hp⟩ := suSet_drop L fun g hg => hL g (List.mem_cons_of_mem _ hg)
    refine ⟨V ++ [o], t * s, ?_, ?_, ?_⟩
    · rw [norm_mul, ht, hs, one_mul]
    · rw [List.length_append, List.length_singleton, List.length_cons, hlen]
    · rw [List.prod_cons, hp, smul_mul_smul_comm, owEval_append, owEval, owEval, Matrix.one_mul]

/-! ### Density in `SU(2)` without phase -/

/-- **`G` is dense in `SU(2)`** (the hypothesis of [sk, Definition 1]) from [boykin, Sec. 3]:
a word of `H, T` within `δ ≤ 1/4` of `U` up to phase is a phase times a product `W` of letters of
`G`; `su2_sign` gives `U` within `3δ` of `±W`, and `-W = (iH)(iH)W`. -/
theorem suSet_dense (hB : Boykin_Sec3) :
    ∀ U ∈ specialUnitaryGroup (ZMod 2) ℂ, ∀ ε : ℝ, 0 < ε →
      ∃ l : List (Matrix (ZMod 2) (ZMod 2) ℂ), (∀ g ∈ l, g ∈ suSet) ∧ ‖U - l.prod‖ < ε := by
  intro U hU ε hε
  set δ : ℝ := min (ε / 4) (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδε : 3 * δ < ε := by
    have : δ ≤ ε / 4 := min_le_left _ _
    linarith
  obtain ⟨w, θ, -, hw⟩ := hB U hU δ hδ
  obtain ⟨L, hL, s, hs, hp⟩ := suSet_lift w
  have hW : L.prod ∈ specialUnitaryGroup (ZMod 2) ℂ :=
    Submonoid.list_prod_mem _ fun g hg => suSet_su g (hL g hg)
  have hss : star s * s = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hs]; norm_num
  have hw' : owEval w = star s • L.prod := by
    rw [hp, smul_smul, hss, one_smul]
  have hn : ‖Complex.exp ((θ : ℂ) * Complex.I) * star s‖ = 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_star, hs, one_mul]
  obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff _).1 hn
  have h1 : ‖U - Complex.exp ((φ : ℂ) * Complex.I) • L.prod‖ ≤ δ := by
    rw [hφ, ← smul_smul, ← hw']
    exact hw
  obtain ⟨σ, hσ, h2⟩ := su2_sign hU hW h1 hδ4
  rcases hσ with rfl | rfl
  · refine ⟨L, hL, ?_⟩
    rw [one_smul] at h2
    linarith
  · refine ⟨gH :: gH :: L, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact Or.inl rfl
      rcases List.mem_cons.1 hg with rfl | hg
      · exact Or.inl rfl
      · exact hL g hg
    · have e : (gH :: gH :: L).prod = (-1 : ℂ) • L.prod := by
        rw [List.prod_cons, List.prod_cons, ← Matrix.mul_assoc, gH, smul_mul_smul_comm,
          matH_mul_matH, Complex.I_mul_I, smul_mul_assoc, Matrix.one_mul]
      rw [e]
      linarith

/-! ### The exponent -/

theorem rz_mem_su (β : ℝ) : rz β ∈ specialUnitaryGroup (ZMod 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨rz_mem_unitaryGroup β, ?_⟩
  rw [rz, det_diagonal, prod_zmod_two', ← Complex.exp_add]
  convert Complex.exp_zero using 2
  simp only [show (0 : ZMod 2) ≠ 1 by decide, ite_false, ite_true]
  push_cast; ring

/-- `log 5 / log(3/2) ≤ 4`, since `5 ≤ (3/2)⁴ = 5.0625`. -/
theorem log5_div_log_le_four : Real.log 5 / Real.log (3 / 2) ≤ 4 := by
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  have h : 4 * Real.log (3 / 2) = Real.log ((3 / 2) ^ 4) := by
    rw [Real.log_pow]; push_cast; ring
  rw [h]
  exact Real.log_le_log (by norm_num) (by norm_num)

theorem log5_div_log_nonneg : 0 ≤ Real.log 5 / Real.log (3 / 2) :=
  div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))

/--
**Rotation words of length `O((1 + log(1/η))⁴)` from the published statements** (the
word-length exponent of Eq. (`eq:synthesislength`), `oracle_synthesis_10-12-26.tex:1732`:
"`O((1+log(1/ξ))^{log 5/log(3/2)}) = O((1+log(1/ξ))^4)`"), in the form `Elem.RzSynthWith c 4`
consumed by `Elem.thm11_elementary_bit_ms_rz4`.

Derivation (the manuscript's step, to be stated there): the instruction set
`G = {iH, -iH, e^{-iπ/8} T, e^{iπ/8} T†}` lies in `SU(2)` and is closed under inverse; it is dense
in `SU(2)` without phase: a word of `H, T` (`Boykin_Sec3`) is a phase times the word of `G` of the
same length, two elements of `SU(2)` within `δ ≤ 1/4` up to a phase are within `3δ` up to a sign
(`Cited.su2_sign`, compiled), and `-1 = (iH)²`; `R_z(β) ∈ SU(2)`; a word of `G` is a phase times
the word of `H, T, T†` of the same length; `log(1/η) ≤ log₂(1/η) + 1` and
`log 5/log(3/2) ≤ 4` since `5 ≤ (3/2)⁴`; for `η ≥ ε₀` one word at accuracy `ε₀/2` serves.
-/
theorem rzSynthWith_four_of_published (hD : DawsonNielsen_Sec3) (hB : Boykin_Sec3) :
    ∃ c : ℝ, RzSynthWith c 4 := by
  obtain ⟨C, ε₀, hε₀, hDN⟩ := hD suSet suSet_finite suSet_su suSet_adj (suSet_dense hB)
  set a : ℝ := Real.log 5 / Real.log (3 / 2) with ha
  have ha0 : 0 ≤ a := log5_div_log_nonneg
  have ha4 : a ≤ 4 := log5_div_log_le_four
  set L0 : ℝ := max 0 (Real.log (2 / ε₀)) with hL0
  have hL00 : 0 ≤ L0 := le_max_left _ _
  refine ⟨max C 0 * (1 + L0) ^ 4, fun β η hη hη1 => ?_⟩
  set ε : ℝ := min η (ε₀ / 2) with hεdef
  have hε : 0 < ε := lt_min hη (by linarith)
  have hεε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hεη : ε ≤ η := min_le_left _ _
  obtain ⟨l, hl, hlen, herr⟩ := hDN (rz β) (rz_mem_su β) ε hε hεε₀
  obtain ⟨V, s, hs, hVlen, hprod⟩ := suSet_drop l hl
  obtain ⟨γ, hγ⟩ := (Complex.norm_eq_one_iff (star s)).1 (by rw [norm_star]; exact hs)
  refine ⟨V, γ, ?_, ?_⟩
  · -- the length
    have hη0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (one_le_one_div hη hη1)
    have hlog0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε (hεη.trans hη1))
    have hlogε : Real.log (1 / ε) ≤ Real.log (1 / η) + L0 := by
      rcases min_choice η (ε₀ / 2) with he | he
      · rw [hεdef, he]; linarith
      · rw [hεdef, he, one_div_div]
        have : Real.log (2 / ε₀) ≤ L0 := le_max_right _ _
        linarith
    have hlogb : Real.log (1 / η) ≤ Real.logb 2 (1 / η) := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
      nlinarith [Real.log_two_lt_d9]
    set Y : ℝ := Real.logb 2 (1 / η) + 1 with hY
    have hY1 : 1 ≤ Y := by linarith
    have hZ : Real.log (1 / ε) ≤ (1 + L0) * Y := by nlinarith
    have hZ1 : 1 ≤ (1 + L0) * Y := by nlinarith
    have hX : Real.log (1 / ε) ^ a ≤ (1 + L0) ^ 4 * Y ^ 4 := by
      calc Real.log (1 / ε) ^ a ≤ ((1 + L0) * Y) ^ a := Real.rpow_le_rpow hlog0 hZ ha0
        _ ≤ ((1 + L0) * Y) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 ha4
        _ = (1 + L0) ^ 4 * Y ^ 4 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
    rw [hVlen]
    calc (l.length : ℝ) ≤ C * Real.log (1 / ε) ^ a := hlen
      _ ≤ max C 0 * Real.log (1 / ε) ^ a :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlog0 _)
      _ ≤ max C 0 * ((1 + L0) ^ 4 * Y ^ 4) :=
          mul_le_mul_of_nonneg_left hX (le_max_right _ _)
      _ = max C 0 * (1 + L0) ^ 4 * Y ^ 4 := by ring
  · -- the error
    have hss : star s * s = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hs]; norm_num
    have hV : owEval V = star s • l.prod := by
      rw [hprod, smul_smul, hss, one_smul]
    have e : owEval V - Complex.exp ((γ : ℂ) * Complex.I) • rz β = -(star s • (rz β - l.prod)) := by
      rw [hV, hγ, smul_sub]; abel
    rw [e, norm_neg, norm_smul, norm_star, hs, one_mul]
    linarith

/-- The constant of `rzSynthWith_four_of_published` is nonnegative (the form taken by
`Elem.thm11_elementary_bit_ms_rz4`). -/
theorem rzSynthWith_four_of_published' (hD : DawsonNielsen_Sec3) (hB : Boykin_Sec3) :
    ∃ c : ℝ, 0 ≤ c ∧ RzSynthWith c 4 := by
  obtain ⟨c, h⟩ := rzSynthWith_four_of_published hD hB
  exact ⟨c, h.nonneg, h⟩

end Cited

end LinearQuerySynthesis
