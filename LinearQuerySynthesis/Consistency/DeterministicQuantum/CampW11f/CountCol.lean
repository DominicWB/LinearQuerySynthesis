import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11f.Cost
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11f.Poly
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

/-! Supporting definitions and lemmas (`bR_le`, `ivBD_cost_sharp`, `costD_isrBD`, `costD_geBD`, `costD_candBD`, `costD_npBD`, ...). -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

namespace DPar

open SLC YC YC.CostD

variable (D : DPar)

theorem bR_le (t : ℕ) : bR t ≤ t + 1 := Nat.size_le.2 Nat.lt_two_pow_self

/-! ### The inverse chain -/

/-- **`ivBD_cost_sharp`: the inverse chain costs at most `5 m³ + 2 m²` gates** (under `hF : FMulCnt`; (`m` squaring
blocks of `m` bits at `≤ m + 1` gates, `m - 1` products of `≤ 4 m²` gates shared over their `m` bits, `m`
constants), given the product count. -/
theorem ivBD_cost_sharp (hF : FMulCnt) (W t c o : ℕ) :
    ylcost W (D.ivBD t c o) ≤ 5 * D.m ^ 3 + 2 * D.m ^ 2 := by
  unfold ivBD
  rw [ylcost, ofFn_eq_map_ext]
  have hn : 2 * (D.m * D.m) = 2 * D.m * D.m := by ring
  rw [show List.range (2 * (D.m * D.m)) = List.range (2 * D.m * D.m) by rw [hn]]
  refine (ylcostAux_groups_le W (2 * D.m) D.m none _
    (fun a b => if a % 2 = 1 then D.m + 1 else if a = 0 then 1 else if b = 0 then 4 * D.m ^ 2 else 0)
    fun a ha b hb => ?_).trans ?_
  · have hlt : a * D.m + b < 2 * (D.m * D.m) := hn ▸ lt_grp ha hb
    rw [ext_lt _ hlt]
    simp only [mul_add_div_eq hb, mul_add_mod_eq hb]
    by_cases ha1 : a % 2 = 1
    · have ha0 : a ≠ 0 := by rintro rfl; simp at ha1
      simp only [ha1, ha0, ite_true, ite_false]
      exact (step_le_none W _ _).trans ((step_bc1 W _ _).trans_le (len_fsqL _ _ _ _ _))
    · by_cases ha0 : a = 0
      · subst ha0
        simp only [ite_true, ha1, ite_false]
        refine (step_le_none W _ _).trans ?_
        rw [step_bc1]
        split_ifs <;> exact le_refl 1
      · simp only [ha1, ha0, ite_false]
        rcases Nat.eq_zero_or_pos b with rfl | hb0
        · simp only [ite_true]
          exact (step_le_none W _ _).trans ((step_bcH W _ _ _).trans_le (hF _ _ _ _ _))
        · have hne : a * D.m + b ≠ 0 := by omega
          have hlt' : a * D.m + b - 1 < 2 * (D.m * D.m) := by omega
          have hb1 : a * D.m + b - 1 = a * D.m + (b - 1) := by omega
          rw [ite_eq_right hne, ite_eq_right (by omega : b ≠ 0), hb1, ext_lt _ (hb1 ▸ hlt')]
          simp only [mul_add_div_eq (by omega : b - 1 < D.m), mul_add_mod_eq (by omega : b - 1 < D.m)]
          simp only [ha1, ha0, ite_false, key_bcH, step_bcH_same, le_refl]
  · calc ∑ a ∈ Finset.range (2 * D.m), ∑ b ∈ Finset.range D.m,
          (if a % 2 = 1 then D.m + 1 else if a = 0 then 1 else if b = 0 then 4 * D.m ^ 2 else 0)
        ≤ ∑ a ∈ Finset.range (D.m * 2), (if a % 2 = 1 then D.m * (D.m + 1) else 4 * D.m ^ 2 + D.m) := by
          rw [Nat.mul_comm 2 D.m]
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha1 : a % 2 = 1
          · simp [ha1]
          · by_cases ha0 : a = 0
            · simp [ha0]
            · simp only [ha1, ha0, ite_false]
              rw [Finset.sum_ite_eq']
              split_ifs <;> omega
      _ = ∑ k ∈ Finset.range D.m, ∑ e ∈ Finset.range 2,
            (if (k * 2 + e) % 2 = 1 then D.m * (D.m + 1) else 4 * D.m ^ 2 + D.m) :=
          sum_range_mul_eq _ _ _
      _ = ∑ _k ∈ Finset.range D.m, (4 * D.m ^ 2 + D.m + D.m * (D.m + 1)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_range_succ, Finset.sum_range_one,
            ite_eq_right (by omega : ¬ (k * 2 + 0) % 2 = 1), ite_eq_left (by omega : (k * 2 + 1) % 2 = 1)]
      _ = 5 * D.m ^ 3 + 2 * D.m ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-! ### A column block -/

section Col

variable (t : ℕ) (pM : ℕ → ℕ → ℕ → ℕ) (pr c o : ℕ)

theorem costD_isrBD (W : ℕ) : ylcost W (isrBD t pr) ≤ t * (2 * (t + 1) + 1) :=
  ylcost_ofFn_le W _ _ fun _ => by
    rw [step_bc1]
    refine (len_eqConstL _ _ _).trans ?_
    rw [List.length_range]
    have := bR_le t
    omega

theorem costD_geBD (W : ℕ) : ylcost W (geBD t o) ≤ t * (t + 1) :=
  ylcost_ofFn_le W _ _ fun x => by
    rw [step_bc1]
    refine (len_xorL _ _).trans ?_
    rw [List.length_range]
    have := x.2
    omega

theorem costD_candBD (W : ℕ) : ylcost W (D.candBD t pM c o) ≤ t * (3 * D.m + 2) :=
  ylcost_ofFn_le W _ _ fun _ => by
    rw [step_bc1]
    refine (len_bind_le (len_orL _ _) fun _ => le_refl 1).trans ?_
    rw [List.length_range]

theorem costD_npBD (W : ℕ) : ylcost W (npBD t o) ≤ (t + 1) * 2 :=
  ylcost_ofFn_le W _ _ fun x => by
    show step W none (if (x : ℕ) = 0 then _ else _) ≤ 2
    split_ifs
    · rw [step_bc1]; exact Nat.le_succ 1
    · rw [step_bc1]; exact le_refl 2

theorem costD_fsBD (W : ℕ) : ylcost W (fsBD t o) ≤ t * 1 :=
  ylcost_ofFn_le W _ _ fun _ => by rw [step_bc1]; exact le_refl 1

theorem costD_fdED (W : ℕ) : ylcost W [fdED t o] ≤ 1 := by
  rw [ylcost_singleton, fdED, step_bc1]; exact le_refl 1

theorem costD_prBD (W : ℕ) : ylcost W (D.prBD t pM o) ≤ (t + 1) * D.m * (2 * t + 1) :=
  ylcost_ofFn_le W _ _ fun _ => by
    rw [step_bc1]
    refine (len_selSum _ _ _).trans ?_
    rw [List.length_range]

theorem costD_rrBD (W : ℕ) : ylcost W (D.rrBD t pM o) ≤ (t + 1) * D.m * (2 * t + 1) :=
  ylcost_ofFn_le W _ _ fun _ => by
    rw [step_bc1]
    refine (len_selSum _ _ _).trans ?_
    rw [List.length_range]

/-- The normalised pivot row: one shared product per element. -/
theorem costD_nrBD (hF : FMulCnt) (W : ℕ) : ylcost W (D.nrBD t o) ≤ (t + 1) * (4 * D.m ^ 2) :=
  ylcostAux_shared_le W _ (t + 1) D.m rfl none _ _ (fun _ => ⟨_, _, _, rfl⟩)
    (fun i j hij => by
      rw [key_bcH, key_bcH, hij])
    (fun _ => by rw [step_bcH]; exact hF _ _ _ _ _)

theorem costD_srBD (W : ℕ) : ylcost W (D.srBD t pM o) ≤ t * ((t + 1) * D.m) * 3 :=
  ylcost_ofFn_le W _ _ fun _ => by rw [step_bc1]; exact le_refl 3

theorem div_nM (w : ℕ) : w / D.nM t = w / D.m / (t + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- The eliminated rows: one shared product per element. -/
theorem costD_elBD (hF : FMulCnt) (W : ℕ) : ylcost W (D.elBD t c o) ≤ t * (t + 1) * (4 * D.m ^ 2 + D.m) :=
  ylcostAux_shared_le W _ (t * (t + 1)) D.m (by simp only [nX, nM]; ring) none _ _ (fun _ => ⟨_, _, _, rfl⟩)
    (fun i j hij => by
      rw [key_bcH, key_bcH, div_nM, div_nM, hij])
    (fun _ => by rw [step_bcH]; exact len_faddMulL hF _ _ _ _ _ _)

theorem costD_nwBD (W : ℕ) : ylcost W (D.nwBD t pM o) ≤ t * ((t + 1) * D.m) * 6 :=
  ylcost_ofFn_le W _ _ fun _ => by rw [step_bc1]; exact le_refl 6

theorem costD_pcED (W : ℕ) : ylcost W [pcED t pr o] ≤ 5 * (t + 1) + 1 := by
  rw [ylcost_singleton, pcED, step_bcE]
  refine (len_incL _ _ _).trans ?_
  rw [List.length_range]
  have := bR_le t
  omega

/-- **A column block of `t` rows costs at most `9 (t+1)²(m+1)² + 5 m³` gates** (the inverse chain `5 m³`;
the elimination `t (t+1)` shared products and the normalised row `t + 1`: `4 (t+1)² m²`). -/
theorem costD_colBD (hF : FMulCnt) (W : ℕ) :
    ylcost W (D.colBD t pM pr c o) ≤ 9 * ((t + 1) ^ 2 * (D.m + 1) ^ 2) + 5 * D.m ^ 3 := by
  have hfl : D.colBD t pM pr c o = [isrBD t pr, geBD t o, D.candBD t pM c o, npBD t o, fsBD t o,
      [fdED t o], D.prBD t pM o, D.rrBD t pM o, D.ivBD t c o, D.nrBD t o, D.srBD t pM o, D.elBD t c o,
      D.nwBD t pM o, [pcED t pr o]].flatten := by
    simp only [colBD, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hfl]
  refine (ylcost_flatten_le W _).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have e1 := costD_isrBD t pr W
  have e2 := costD_geBD t o W
  have e3 := D.costD_candBD t pM c o W
  have e4 := costD_npBD t o W
  have e5 := costD_fsBD t o W
  have e6 := costD_fdED t o W
  have e7 := D.costD_prBD t pM o W
  have e8 := D.costD_rrBD t pM o W
  have e9 := D.ivBD_cost_sharp hF W t c o
  have e10 := D.costD_nrBD t o hF W
  have e11 := D.costD_srBD t pM o W
  have e12 := D.costD_elBD t c o hF W
  have e13 := D.costD_nwBD t pM o W
  have e14 := costD_pcED t pr o W
  have p := CostD.polyD_col t D.m
  omega

end Col

/-! ### A round -/

section Round

variable (j : ℕ)

theorem costD_sBD (W pw pd o : ℕ) :
    ylcost W (D.sBD j pw pd o) ≤ 2 * D.tt j * D.m * (D.s * (6 * j + 7) + (D.m + 1)) :=
  ylcost_ofFn_le W _ _ fun w => by
    show step W none (if _ then _ else _) ≤ _
    split_ifs
    · rw [step_bc1]
      refine (len_bind_le (len_subsL _ _ (j + 1) (fun y hy => ?_) _) fun _ => Nat.zero_le 0).trans ?_
      · obtain ⟨l, _, rfl⟩ := List.mem_map.1 hy
        rw [List.length_range']
      · rw [List.length_map, List.length_range, List.length_range, Nat.add_zero]
        have hK := List.length_filter_le (fun i => decide (D.bn ((w : ℕ) / D.m / 2) ((w : ℕ) % D.m) i = 1))
          (List.range D.s)
        rw [List.length_range] at hK
        have := Nat.mul_le_mul_right (1 + (j + 1) + 5 * (j + 1)) hK
        have e : D.s * (1 + (j + 1) + 5 * (j + 1)) = D.s * (6 * j + 7) := by ring
        omega
    · rw [step_bc1]
      have := len_fsqL D.m D.rt id ((w : ℕ) % D.m) (varsA D.m fun v =>
        o + (((w : ℕ) / D.m + 1) / 2 - 1) * D.m + v).length
      omega

theorem costD_colsBD (hF : FMulCnt) (W o : ℕ) : ∀ c, ylcost W (D.colsBD j o c) ≤
    c * (9 * ((D.tt j + 1) ^ 2 * (D.m + 1) ^ 2) + 5 * D.m ^ 3)
  | 0 => by simp [colsBD, ylcost, ylcostAux]
  | c + 1 => by
    rw [colsBD, Nat.succ_mul]
    have h1 := costD_colsBD hF W o c
    have h2 := D.costD_colBD (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c) hF W
    have h3 := ylcost_append_le W (D.colsBD j o c) (D.colBD (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c))
    omega

theorem costD_apBD (W o : ℕ) : ylcost W (D.apBD j o) ≤ (D.tt j + 2) * 1 :=
  ylcost_ofFn_le W _ _ fun k => by
    show step W none (if (k : ℕ) = 0 then _ else _) ≤ 1
    split_ifs
    · rw [step_bc1]; exact le_refl 1
    · rw [step_bc1]; exact le_refl 1

theorem costD_fnBD (W o : ℕ) : ylcost W (D.fnBD j o) ≤ (D.tt j + 1) * 2 :=
  ylcost_ofFn_le W _ _ fun _ => by rw [step_bc1]; exact le_refl 2

theorem costD_e2BD (W o : ℕ) :
    ylcost W (D.e2BD j o) ≤ D.s * ((D.tt j + 1) * D.m) * (D.tt j * D.m + 2) :=
  ylcost_ofFn_le W _ _ fun w => by
    rw [step_bc1]
    refine (len_linL _ _ _).trans ?_
    have h1 := List.length_filter_le (fun q => decide (D.cm ((w : ℕ) / D.nM (D.tt j)) (q / D.m) (q % D.m)
      ((w : ℕ) % D.m) = 1)) (List.range ((w : ℕ) / D.m % (D.tt j + 1) * D.m))
    rw [List.length_range] at h1
    have h2 : (w : ℕ) / D.m % (D.tt j + 1) ≤ D.tt j := Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega))
    have h3 := Nat.mul_le_mul_right D.m h2
    omega

theorem costD_zBD (W o : ℕ) : ylcost W (D.zBD j o) ≤ D.s * (D.tt j + 1) * (3 * D.m + 2) :=
  ylcost_ofFn_le W _ _ fun _ => by
    rw [step_bc1]
    refine (len_norL _ _).trans ?_
    rw [List.length_range]

theorem costD_hBD (W o : ℕ) : ylcost W (D.hBD j o) ≤ D.s * (2 * (D.tt j + 1) + 1) :=
  ylcost_ofFn_le W _ _ fun _ => by
    rw [step_bc1]
    refine (len_selSum _ _ _).trans ?_
    rw [List.length_range]

theorem costD_dBD (W pd o : ℕ) : ylcost W (D.dBD j pd o) ≤ 0 := by
  have := ylcost_ofFn_le W (fun i : Fin D.s => (YE.bc (bitsA (pd + i) j ++ [(D.oH j o + i, 0)]) []
    (List.range (j + 1)) : YE)) 0 fun _ => by rw [step_none_bc]; rfl
  rw [Nat.mul_zero] at this
  exact this

theorem costD_bcE0 (W : ℕ) : ylcost W [bcE [] (pure [])] ≤ 0 := by
  rw [ylcost_singleton, step_bcE]; exact le_refl 0

/-- **Round `j` costs at most `13 (s+1)²(t+1)(m+1)² + 5 (t+1) m³ + 2 m s t (6j+7)` gates**,
`t = min(s, ⌊L/2^j⌋)`. -/
theorem costD_rdBD (hF : FMulCnt) (W pw pd o : ℕ) :
    ylcost W (D.rdBD j pw pd o) ≤ 13 * ((D.s + 1) ^ 2 * (D.tt j + 1) * (D.m + 1) ^ 2) +
      5 * (D.tt j + 1) * D.m ^ 3 + 2 * D.m * D.s * (D.tt j * (6 * j + 7)) := by
  have hfl : D.rdBD j pw pd o = [D.sBD j pw pd o, [bcE [] (pure [])], D.colsBD j o (D.tt j + 1),
      D.apBD j o, D.fnBD j o, D.e2BD j o, D.zBD j o, D.hBD j o, D.dBD j pd o].flatten := by
    simp only [rdBD, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hfl]
  refine (ylcost_flatten_le W _).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have e1 := D.costD_sBD j W pw pd o
  have e2 := costD_bcE0 W
  have e3 := D.costD_colsBD j hF W o (D.tt j + 1)
  have e4 := D.costD_apBD j W o
  have e5 := D.costD_fnBD j W o
  have e6 := D.costD_e2BD j W o
  have e7 := D.costD_zBD j W o
  have e8 := D.costD_hBD j W o
  have e9 := D.costD_dBD j W pd o
  have p := CostD.polyD_rd (D.tt j) D.s D.m j (Nat.min_le_left _ _)
  omega

end Round

end DPar

end DecC

end Refined

end LinearQuerySynthesis
