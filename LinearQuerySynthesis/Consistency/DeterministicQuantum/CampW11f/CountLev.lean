import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11f.CountCol
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11f.FCnt
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11f.Cost
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11f.Poly

/-!
* the round sums: `∑_{j ≤ L} (t_j + 1) ≤ 3L + 1` (`sumD_tt`, as `sum_tt_le`) and
 `∑_{j ≤ L} t_j (6j + 7) ≤ 26 L` (`sumD_tt_lin`, from `∑_j (6j+7) ⌊L/2^j⌋ + (12k+26) ⌊L/2^k⌋ ≤ 26 L`);
* the register blocks `wvBD`, `cuBD` (groups of `m` words of width `e_{u+1}`, `∑_u e_{u+1} ≤ 2L`), the final
 block `finBD` (`bS ≤ s + L + 1`, `e_* ≤ L + 1`);
* **`LevD_cost_gen`**: at every word length, `ylcost W (LevD) ≤ 55 (s+1)²(L+1)(m+1)² + 15 (L+1)(m+1)³`
 under `∑_{u<L} eu u ≤ 2L` and `es ≤ L + 1` (implied by the binary-grid widths), given the product count.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

namespace DPar

open SLC YC YC.CostD

variable (D : DPar)

/-! ### The round sums -/

/--  `∑_{j<k} ⌊L/2^j⌋ + 2 ⌊L/2^k⌋ ≤ 2L` (`sum_div_pow_le`, new name). -/
theorem sumD_div_pow (L : ℕ) : ∀ k, (∑ j ∈ Finset.range k, L / 2 ^ j) + 2 * (L / 2 ^ k) ≤ 2 * L
  | 0 => by simp
  | k + 1 => by
    have ih := sumD_div_pow L k
    rw [Finset.sum_range_succ]
    have e : L / 2 ^ (k + 1) = L / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    omega

/-- `∑_{j<k} (6j+7) ⌊L/2^j⌋ + (12k+26) ⌊L/2^k⌋ ≤ 26 L`. -/
theorem sumD_div_pow_lin (L : ℕ) :
    ∀ k, (∑ j ∈ Finset.range k, (6 * j + 7) * (L / 2 ^ j)) + (12 * k + 26) * (L / 2 ^ k) ≤ 26 * L
  | 0 => by simp
  | k + 1 => by
    have ih := sumD_div_pow_lin L k
    rw [Finset.sum_range_succ]
    have e : L / 2 ^ (k + 1) = L / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have h2 : 2 * (L / 2 ^ (k + 1)) ≤ L / 2 ^ k := by rw [e]; exact Nat.mul_div_le _ _
    have h3 : (12 * (k + 1) + 26) * (L / 2 ^ (k + 1)) ≤ (6 * k + 19) * (L / 2 ^ k) := by
      calc (12 * (k + 1) + 26) * (L / 2 ^ (k + 1)) = (6 * k + 19) * (2 * (L / 2 ^ (k + 1))) := by ring
        _ ≤ (6 * k + 19) * (L / 2 ^ k) := Nat.mul_le_mul_left _ h2
    nlinarith

/--  **The rounds' `t + 1` sum to at most `3L + 1`** (`sum_tt_le`, new name). -/
theorem sumD_tt : ∑ j ∈ Finset.range (D.L + 1), (D.tt j + 1) ≤ 3 * D.L + 1 := by
  have h1 : ∑ j ∈ Finset.range (D.L + 1), (D.tt j + 1) ≤
      ∑ j ∈ Finset.range (D.L + 1), (D.L / 2 ^ j + 1) :=
    Finset.sum_le_sum fun j _ => Nat.add_le_add_right (Nat.min_le_right _ _) 1
  have h2 := sumD_div_pow D.L (D.L + 1)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    at h1 ⊢
  omega

/-- **`∑_{j ≤ L} t_j (6j + 7) ≤ 26 L`** (the subtractions of the lower multiplicity bits). -/
theorem sumD_tt_lin : ∑ j ∈ Finset.range (D.L + 1), D.tt j * (6 * j + 7) ≤ 26 * D.L := by
  have h1 : ∑ j ∈ Finset.range (D.L + 1), D.tt j * (6 * j + 7) ≤
      ∑ j ∈ Finset.range (D.L + 1), (6 * j + 7) * (D.L / 2 ^ j) :=
    Finset.sum_le_sum fun j _ => by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have h2 := sumD_div_pow_lin D.L (D.L + 1)
  omega

/-- The rounds `0, …, k - 1`. -/
theorem costD_rdsBD (W o : ℕ) : ∀ k, ylcost W (D.rdsBD o k) ≤
    13 * ((D.s + 1) ^ 2 * (D.m + 1) ^ 2) * ∑ j ∈ Finset.range k, (D.tt j + 1) +
      5 * D.m ^ 3 * ∑ j ∈ Finset.range k, (D.tt j + 1) +
        2 * D.m * D.s * ∑ j ∈ Finset.range k, D.tt j * (6 * j + 7)
  | 0 => by simp [rdsBD, ylcost, ylcostAux]
  | k + 1 => by
    rw [rdsBD, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 := costD_rdsBD W o k
    have h2 := D.costD_rdBD k fmulCnt W o (D.pdR o k) (D.oR0 o + D.oRd k)
    have h3 := ylcost_append_le W (D.rdsBD o k) (D.rdBD k o (D.pdR o k) (D.oR0 o + D.oRd k))
    nlinarith

/-- **All rounds**: `13 (s+1)²(m+1)²(3L+1) + 5 m³ (3L+1) + 2 m s · 26 L`. -/
theorem costD_rdsBD_all (W o : ℕ) : ylcost W (D.rdsBD o (D.L + 1)) ≤
    13 * ((D.s + 1) ^ 2 * (D.m + 1) ^ 2) * (3 * D.L + 1) + 5 * D.m ^ 3 * (3 * D.L + 1) +
      2 * D.m * D.s * (26 * D.L) := by
  refine (D.costD_rdsBD W o (D.L + 1)).trans ?_
  have s1 := D.sumD_tt
  have s2 := D.sumD_tt_lin
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ s1) (Nat.mul_le_mul_left _ s1))
    (Nat.mul_le_mul_left _ s2)

/-! ### The register blocks and the final block -/

theorem sumD_lin (e : ℕ → ℕ) (m c1 c2 : ℕ) : ∀ L,
    ∑ a ∈ Finset.range L, m * (c1 * e a + c2) = c1 * m * ∑ a ∈ Finset.range L, e a + c2 * m * L
  | 0 => by simp
  | L + 1 => by rw [Finset.sum_range_succ, Finset.sum_range_succ, sumD_lin e m c1 c2 L]; ring

theorem costD_wvBD (W pg : ℕ) (heu : ∑ u ∈ Finset.range D.L, D.eu u ≤ 2 * D.L) :
    ylcost W (D.wvBD pg) ≤ 14 * (D.L * D.m) := by
  refine (ylcost_ofFn_groups_le W D.L D.m _ (fun a => 6 * D.eu a + 2) fun w => ?_).trans ?_
  · rw [step_bcE]
    refine (len_negL _ _).trans ?_
    rw [List.length_range]
  · rw [sumD_lin]
    have := Nat.mul_le_mul_left (6 * D.m) heu
    nlinarith

theorem costD_d0BD (W : ℕ) : ylcost W D.d0BD ≤ 0 := by
  have := ylcost_ofFn_le W (fun _ : Fin D.s => bcE [] (pure [])) 0 fun _ => by rw [step_bcE]; rfl
  rw [Nat.mul_zero] at this
  exact this

theorem costD_cuBD (W pg o : ℕ) (heu : ∑ u ∈ Finset.range D.L, D.eu u ≤ 2 * D.L) :
    ylcost W (D.cuBD pg o) ≤ 11 * (D.s * D.L * D.m) + 8 * (D.L * D.m) := by
  refine (ylcost_ofFn_groups_le W D.L D.m _ (fun a => (5 * D.s + 3) * D.eu a + (D.s + 2)) fun w => ?_).trans ?_
  · rw [step_bc1]
    refine (len_addsL_norL _ _ _).trans ?_
    rw [List.length_map, List.length_range, List.length_range]
    have hK := List.length_filter_le (fun i => decide (D.bn ((w : ℕ) / D.m) ((w : ℕ) % D.m) i = 1))
      (List.range D.s)
    rw [List.length_range] at hK
    have h1 := Nat.mul_le_mul_right (1 + 5 * D.eu ((w : ℕ) / D.m)) hK
    have e : (5 * D.s + 3) * D.eu ((w : ℕ) / D.m) + (D.s + 2) =
        D.s * (1 + 5 * D.eu ((w : ℕ) / D.m)) + (3 * D.eu ((w : ℕ) / D.m) + 2) := by ring
    omega
  · rw [sumD_lin]
    have := Nat.mul_le_mul_left ((5 * D.s + 3) * D.m) heu
    nlinarith

/-- `bS ≤ s + L + 1`. -/
theorem bS_le : D.bS ≤ D.s + D.L + 1 := by
  show Nat.size (D.s * 2 ^ (D.L + 1) + D.L) ≤ D.s + D.L + 1
  rw [Nat.size_le]
  have h1 : D.s + 1 ≤ 2 ^ D.s := Nat.lt_two_pow_self
  have h2 : D.L < 2 ^ (D.L + 1) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc D.s * 2 ^ (D.L + 1) + D.L < D.s * 2 ^ (D.L + 1) + 2 ^ (D.L + 1) := by omega
    _ = (D.s + 1) * 2 ^ (D.L + 1) := by ring
    _ ≤ 2 ^ D.s * 2 ^ (D.L + 1) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (D.s + D.L + 1) := by rw [← pow_add]; ring_nf

theorem costD_finBD (W pg o : ℕ) (heu : ∑ u ∈ Finset.range D.L, D.eu u ≤ 2 * D.L)
    (hes : D.es ≤ D.L + 1) :
    ylcost W (D.finBD pg o) ≤ (1 + D.s * (5 * (D.s + D.L + 1))) + (7 * (D.s + D.L + 1) + 10) +
      ((1 + 5 * (D.L + 1)) + (3 * (D.L + 1) + 2)) + (11 * (D.s * D.L * D.m) + 8 * (D.L * D.m)) +
        (D.L * D.m + 3) + D.s * (3 * (D.L + 1) + 1) := by
  unfold finBD
  refine (ylcost_shape_le W _ _ _ _ _ _).trans ?_
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_)
    (D.costD_cuBD W pg o heu)) ?_) ?_
  · rw [step_bcE]
    refine (len_sumExtL _ _ _).trans ?_
    rw [List.length_map, List.length_range]
    have := Nat.mul_le_mul_left D.s (Nat.mul_le_mul_left 5 D.bS_le)
    omega
  · rw [step_bc1]
    refine (len_leConstL _ _ _).trans ?_
    rw [List.length_range]
    have := D.bS_le
    omega
  · rw [step_bc1]
    refine (len_addL_norL _ _ _).trans ?_
    rw [List.length_range]
    omega
  · rw [step_bc1]
    refine (len_andL _ _).trans ?_
    rw [List.length_range]
  · exact ylcost_ofFn_le W _ _ fun _ => by
      rw [step_bc1]
      refine (len_orL _ _).trans ?_
      rw [List.length_range]

/-! ### The decoder -/

/-- **STRONGER FORM of `LevD_cost`**: explicit constants `55` and `15`, and only `∑_{u<L} eu u ≤ 2L`,
`es ≤ L + 1` of the register widths (both implied by the binary grid's `heu`, `hes`). -/
theorem LevD_cost_gen (W pg o : ℕ) (heu : ∑ u ∈ Finset.range D.L, D.eu u ≤ 2 * D.L)
    (hes : D.es ≤ D.L + 1) :
    ylcost W (D.LevD pg o) ≤
      55 * ((D.s + 1) ^ 2 * (D.L + 1) * (D.m + 1) ^ 2) + 15 * ((D.L + 1) * (D.m + 1) ^ 3) := by
  have hfl : D.LevD pg o = [D.wvBD pg, D.d0BD, D.rdsBD o (D.L + 1), D.finBD pg o].flatten := by
    simp only [LevD, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hfl]
  refine (ylcost_flatten_le W _).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have e1 := D.costD_wvBD W pg heu
  have e2 := D.costD_d0BD W
  have e3 := D.costD_rdsBD_all W o
  have e4 := D.costD_finBD W pg o heu hes
  have p := CostD.polyD_lev D.s D.L D.m
  omega

/-- The binary-grid widths give the hypotheses of `LevD_cost_gen`. -/
theorem sum_eu_of (heu : ∀ u, D.eu u = Refined.eu D.L (u + 1)) :
    ∑ u ∈ Finset.range D.L, D.eu u ≤ 2 * D.L := by
  rcases Nat.eq_zero_or_pos D.L with h0 | hL
  · rw [h0]; simp
  · have h := GridQ.sum_fin_eu_lt D.L hL
    rw [Fin.sum_univ_eq_sum_range (fun u => Refined.eu D.L (u + 1)) D.L] at h
    simp only [heu]
    omega

theorem es_le_of (hes : D.es = estar D.L) : D.es ≤ D.L + 1 := hes ▸ LinearQuerySynthesis.Refined.estar_le D.L

end DPar

end DecC

end Refined

end LinearQuerySynthesis
