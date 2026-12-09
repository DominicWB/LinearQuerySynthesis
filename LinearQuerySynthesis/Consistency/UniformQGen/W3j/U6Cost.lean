import LinearQuerySynthesis.Consistency.UniformQGen.W3j.U6
import LinearQuerySynthesis.Elem.CountE

/-!
For any family of component generators `G: A2Gen`:

* lengths and widths of the explicit chain: every piece of stage `i + 1` and every level is at
 most `Lo = |osE|` long (`stage_lens`, `len_le_Lo`), every level's wires at most `card CTop`
 (`card_WL_le_top`);
* the fits: the grid offsets of the cores (`fit_core`) and the offsets added per level fit in
 `wQ n p` bits;
* `euLC_cost_le`: the package's counted exponents `Gen.PrmC.euLC L` at width `Z`;
* **`stageC_cost_le`**, **`eoC_cost_le`**, **`genA2G_cost_le`**: the structural cost bound of the
 generator, under the clauses of Theorem A.2.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ Gen

/-! ### The quantities of the bound -/

section Q

variable (n p : ℕ)

/-- `V = card CTop + 3`: the numbers of an entry of a list on at most `card CTop` wires. -/
noncomputable def Vt : ℕ := Fintype.card (CTop n p) + 3

/-- `Lo = |osE|`: the length of the compiled circuit. -/
noncomputable def Lo : ℕ := (osE n p).length

/--  The additions for the grid registers of one core (`gridListsC`). -/
def Xg : ℕ := estar (Prm.L n p) + 1 + fieldDeg n * (3 * Prm.L n p)

/--  The entries of one core of a grid transform (`qftLB` bound). -/
def Qg : ℕ := 675 * (estar (Prm.L n p) ^ 2 + 6 * fieldDeg n * Prm.L n p) +
  618 * (estar (Prm.L n p) + 2 * fieldDeg n * Prm.L n p)

end Q

/-! ### Lengths of the explicit chain -/

theorem length_ecompile_ge {W A T : Type*} [DecidableEq W] [Fintype W] [DecidableEq A] [Fintype A]
    {K : ℕ} (conv : T → RCirc (CW W K A)) :
    ∀ l : List (EOp T K W), l.length ≤ (ecompile conv l).length
  | [] => le_rfl
  | .g e :: os => by
    have := length_ecompile_ge conv os
    simp only [ecompile, List.length_cons]; omega
  | .look t tgt :: os => by
    have := length_ecompile_ge conv os
    simp only [ecompile, List.length_append, List.length_cons]; omega

theorem len_le_append_left {α : Type*} (a b : List α) : a.length ≤ (a ++ b).length := by
  rw [List.length_append]; omega

theorem len_le_mid {α : Type*} (a b c : List α) : b.length ≤ (a ++ (b ++ c)).length := by
  rw [List.length_append, List.length_append]; omega

section Len

variable (n p : ℕ)

theorem length_le_ampE (i : ℕ) (u : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))) :
    u.length ≤ (ampE n p i u).length :=
  len_le_append_left u _

theorem length_le_chE (i : ℕ) (hi : i ≤ Prm.J n) (eo : List (EOp (TgE n) (KE n p) (WL n p i))) :
    eo.length ≤ (chE n p i hi eo).length :=
  calc eo.length = (eo.map (EOp.map (ιChL n p i))).length := (List.length_map _).symm
    _ ≤ (chE n p i hi eo).length := len_le_mid _ _ _

/-- **Every piece of stage `i + 1` is at most as long as the stage.** -/
theorem stage_lens (i : ℕ) (hi : i + 1 ≤ Prm.J n) :
    (unInE n p i (c5E n p i) (c2E n p i)).length ≤ (eoE n p (i + 1) hi).length ∧
    (ampE n p i (unInE n p i (c5E n p i) (c2E n p i))).length ≤ (eoE n p (i + 1) hi).length ∧
    (unOutE n p i (c5E n p i) (c2E n p i) (c6E n p i)).length ≤ (eoE n p (i + 1) hi).length ∧
    (ampE n p i (unOutE n p i (c5E n p i) (c2E n p i) (c6E n p i))).length ≤
      (eoE n p (i + 1) hi).length ∧
    (chE n p i (by omega) (eoE n p i (by omega))).length ≤ (eoE n p (i + 1) hi).length ∧
    (eoE n p i (by omega)).length ≤ (eoE n p (i + 1) hi).length ∧
    (permE n p i).length ≤ (eoE n p (i + 1) hi).length := by
  have h1 := length_le_ampE n p i (unInE n p i (c5E n p i) (c2E n p i))
  have h2 := length_le_ampE n p i (unOutE n p i (c5E n p i) (c2E n p i) (c6E n p i))
  have h3 := length_le_chE n p i (by omega) (eoE n p i (by omega))
  rw [eoE_succ n p i hi]
  simp only [List.length_append, EOps.adj, List.length_reverse, List.length_map]
  omega

theorem eoE_len_mono : ∀ (j i : ℕ) (hi : i ≤ Prm.J n) (hj : j ≤ Prm.J n), i ≤ j →
    (eoE n p i hi).length ≤ (eoE n p j hj).length
  | 0, i, hi, hj, h => by
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | j + 1, i, hi, hj, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact le_rfl
    · exact (eoE_len_mono j i hi (by omega) (by omega)).trans (stage_lens n p j hj).2.2.2.2.2.1

theorem len_top : (eoE n p (Prm.J n) le_rfl).length ≤ Lo n p ∧ (PcE n p).length ≤ Lo n p := by
  have h := length_ecompile_ge (convE n p) (topE n p)
  rw [← osE_eq] at h
  simp only [topE, List.length_append, EOps.ofCirc, List.length_map] at h
  exact ⟨by unfold Lo; omega, by unfold Lo; omega⟩

/-- **Every level is at most `|osE|` long.** -/
theorem len_le_Lo (i : ℕ) (hi : i ≤ Prm.J n) : (eoE n p i hi).length ≤ Lo n p :=
  (eoE_len_mono n p (Prm.J n) i hi le_rfl hi).trans (len_top n p).1

/-! ### Widths -/

theorem card_WL_le : ∀ (j i : ℕ), i ≤ j → Fintype.card (WL n p i) ≤ Fintype.card (WL n p j)
  | 0, i, h => by
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | j + 1, i, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact le_rfl
    · exact (card_WL_le j i (by omega)).trans (Fintype.card_le_of_embedding (ιChL n p j))

/-- **Every level has at most `card CTop` wires.** -/
theorem card_WL_le_top (i : ℕ) (hi : i ≤ Prm.J n) :
    Fintype.card (WL n p i) ≤ Fintype.card (CTop n p) :=
  (card_WL_le n p _ i hi).trans (Fintype.card_le_of_embedding Function.Embedding.inl)

/-- **A numbered list of a level, at most `|osE|` long, has at most `V · Lo` numbers.** -/
theorem wsz_le_VL (i : ℕ) (hi : i ≤ Prm.J n) (l : List (EOp (TgE n) (KE n p) (WL n p i)))
    (hl : l.length ≤ Lo n p) : wsz (l.map (EOp.num num)) ≤ Vt n p * Lo n p :=
  (wsz_num_le num l).trans
    (Nat.mul_le_mul (by have := card_WL_le_top n p i hi; unfold Vt; omega) hl)

theorem rOff_le (i : ℕ) : rOff n p i ≤ Fintype.card (WL n p i) := by
  rw [Enum.card_eq]
  show Enum.card (WRE n p i) + Enum.card (WPE n p) ≤
    Enum.card (WRE n p i) + (Enum.card (WPE n p) + Enum.card (QA (rCh n p) (Prm.L n p)))
  omega

theorem sE_le (i : ℕ) : Enum.card (EWXE n p) ≤ Fintype.card (WL n p (i + 1)) := by
  rw [Enum.card_eq]
  show Enum.card (EWXE n p) ≤ Enum.card (EWXE n p) + Enum.card (WRE n p i) +
    (Enum.card (WPE n p) + Enum.card (QA (rCh n p) (Prm.L n p)))
  omega

/-! ### The fits -/

/-- `2^44 m³ < 2 ^ wQ n p`. -/
theorem m3_lt (k : ℕ) (hk : k ≤ 2 ^ 44 * (n + p + 1) ^ 3) : k < 2 ^ wQ n p := by
  have hb := big_lt (n + p + 1) (by omega)
  have h : 2 ^ 44 * (n + p + 1) ^ 3 ≤ 2 ^ 66 * (n + p + 1) ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  unfold wQ
  omega

/--  **the fit for the cores of every stage**: `K₁ + e_* + nR (2L) < 2 ^ wQ n p`. -/
theorem fit_core : Prm.K₁ n p + estar (Prm.L n p) + fieldDeg n * (2 * Prm.L n p) < 2 ^ wQ n p := by
  obtain ⟨-, hL, -, -, -⟩ := params_le n p
  have hK := LinearQuerySynthesis.Elem.K₁_le_lin n p
  have hE := LinearQuerySynthesis.Refined.estar_le (Prm.L n p)
  have hf : fieldDeg n ≤ n + p + 1 := by unfold fieldDeg; omega
  have hfL : fieldDeg n * (2 * Prm.L n p) ≤ (n + p + 1) * (36 * (n + p + 1)) :=
    Nat.mul_le_mul hf (by omega)
  have e : (n + p + 1) * (36 * (n + p + 1)) = 36 * (n + p + 1) ^ 2 := by ring
  have h23 : (n + p + 1) ^ 2 ≤ (n + p + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h13 : n + p + 1 ≤ (n + p + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  apply m3_lt
  have e44 : (2 : ℕ) ^ 44 = 17592186044416 := by norm_num
  rw [e44]
  omega

/-- The cost of one addition of the offsets of a level. -/
theorem addOff_cost_le (i : ℕ) (hi : i + 1 ≤ Prm.J n) (hc : ClausesE n p) (cm : CostIface) :
    (addQ cm (numsE n p).sE (rOff n p i)).cost ≤ cm.arith (wQ n p) := by
  have hq := (sizes_le_of hc).1
  change Fintype.card (CTop n p) ≤ _ at hq
  have h1 := sE_le n p i
  have h2 := card_WL_le_top n p (i + 1) hi
  have h3 := rOff_le n p i
  have h4 := card_WL_le_top n p i (by omega)
  exact addQ_cost_le cm (m3_lt n p _ (by show Enum.card (EWXE n p) ≤ _; omega))
    (m3_lt n p _ (by omega))

end Len

/-! ### The exponents, counted at width `Z` -/

/-- **The package's counted exponents `Gen.PrmC.euLC L` at width `Z`**: at most
`L ((3Z + 5) cB Z + cB Z)` when `L + 1 < 2^Z`. -/
theorem euLC_cost_le (L Z : ℕ) (hZ : 2 ≤ Z) (hL : L + 1 < 2 ^ Z) :
    (Gen.PrmC.euLC L).cost ≤ L * ((3 * Z + 5) * Gen.cB Z + Gen.cB Z) := by
  refine Gen.PrmC.mapC_cost_le _ (by omega) 0 L (by omega) fun u _ hu => ?_
  simp only [cost_bind, Gen.addN_cost, Gen.addN_val, Gen.divN_cost, Gen.divN_val, Gen.subN_cost,
    Gen.subN_val]
  have hq : L / (u + 1) ≤ L := Nat.div_le_self _ _
  have hlt : ∀ x, x ≤ L + 1 → x < 2 ^ Z := fun x hx => by omega
  have c1 := Gen.cN_le_cB (hlt u (by omega)) (hlt 1 (by omega))
  have c2 := Gen.cN_le_cB (hlt L (by omega)) (hlt (u + 1) (by omega))
  have c3 := Gen.sizeC_cost_le (w := L / (u + 1)) hZ (hlt _ (by omega))
  have hs : (L / (u + 1)).size ≤ L :=
    (Nat.size_le_size hq).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  rw [Gen.sizeC_val]
  have c4 := Gen.cN_le_cB (hlt (L / (u + 1)).size (by omega)) (hlt 1 (by omega))
  have c5 := Gen.cN_le_cB (hlt ((L / (u + 1)).size - 1) (by omega)) (hlt 1 (by omega))
  have e : (3 * Z + 5) * Gen.cB Z = (3 * Z + 1) * Gen.cB Z + 4 * Gen.cB Z := by ring
  rw [e]
  omega

/-- The exponents of the chain, in the cost interface: at most `L (3b + 6)` operations at the
width `b = wQ n p`. -/
theorem euLC_cost_cm (cm : CostIface) (n p : ℕ) :
    (Gen.PrmC.euLC (Prm.L n p)).cost ≤ Prm.L n p * ((3 * wQ n p + 6) * cm.arith (wQ n p)) := by
  obtain ⟨-, hL, -, -, -⟩ := params_le n p
  have h := euLC_cost_le (Prm.L n p) (wQ n p) (by unfold wQ; omega)
    (m3_lt n p _ (by
      have h13 : n + p + 1 ≤ (n + p + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
      have e44 : (2 : ℕ) ^ 44 = 17592186044416 := by norm_num
      rw [e44]; omega))
  have hB := cm.cB_le (wQ n p)
  have e : (3 * wQ n p + 5) * Gen.cB (wQ n p) + Gen.cB (wQ n p) = (3 * wQ n p + 6) * Gen.cB (wQ n p) :=
    by ring
  rw [e] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB))

/-! ### The cost of a stage, of the levels, of the generator -/

section Cost

variable (G : A2Gen) (cm : CostIface)

/-- **The cost of stage `i + 1`** (without the addition of its offset). -/
theorem stageC_cost_le (n p i : ℕ) (hi : i + 1 ≤ Prm.J n) (hc : ClausesE n p) (rq : ℕ)
    (hrq : rq = rOff n p (i + 1)) :
    (stageC G cm n p i (numsE n p) (eusL (Prm.L n p)) rq
        ((eoE n p i (by omega)).map (EOp.num num))).cost ≤
      3 * (Xg n p * cm.arith (wQ n p)) +
        4 * (Qg n p * (cm.emit (wQ n p) + c0Grid * cm.arith (wQ n p))) +
        6 * (Vt n p * Lo n p * unitC cm (wQ n p) G.c₀) +
        6 * (G.aC * (n + p + 1) ^ G.aK * unitC cm (wQ n p) G.c₀) +
        2 * (Vt n p * Lo n p * unitC cm (wQ n p) 1) := by
  subst hrq
  have hfit := fit_core n p
  have k5 : (c5XOC cm (wQ n p) (numsE n p).eE (numsE n p).nR (eusL (Prm.L n p)) (numsE n p).k1
      (rOff n p (i + 1))).cost ≤
      Xg n p * cm.arith (wQ n p) + Qg n p * (cm.emit (wQ n p) + c0Grid * cm.arith (wQ n p)) :=
    c5XOC_cost_le cm (fieldDeg n) (Prm.K₁ n p) (rOff n p (i + 1)) hfit
  have k2 : (c2XOC cm (wQ n p) (numsE n p).eE (numsE n p).nR (eusL (Prm.L n p)) (numsE n p).k1
      (rOff n p (i + 1))).cost ≤
      Xg n p * cm.arith (wQ n p) + Qg n p * (cm.emit (wQ n p) + c0Grid * cm.arith (wQ n p)) :=
    c2XOC_cost_le cm (fieldDeg n) (Prm.K₁ n p) (rOff n p (i + 1)) hfit
  have k6 : (c6XOC cm (wQ n p) (numsE n p).eE (numsE n p).nR (eusL (Prm.L n p)) (numsE n p).k1
      (rOff n p (i + 1))).cost ≤
      Xg n p * cm.arith (wQ n p) + 2 * Qg n p * (cm.emit (wQ n p) + c0Grid * cm.arith (wQ n p)) :=
    c6XOC_cost_le cm (fieldDeg n) (Prm.K₁ n p) (rOff n p (i + 1)) hfit
  have e6 : 2 * Qg n p * (cm.emit (wQ n p) + c0Grid * cm.arith (wQ n p)) =
      2 * (Qg n p * (cm.emit (wQ n p) + c0Grid * cm.arith (wQ n p))) := Nat.mul_assoc _ _ _
  rw [e6] at k6
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := stage_lens n p i hi
  have hJ := len_le_Lo n p (i + 1) hi
  have kui := G.unInC_cost_le cm n p i (c5E n p i) (c2E n p i) hc
  rw [G.unInC_val] at kui
  have kuo := G.unOutC_cost_le cm n p i (c5E n p i) (c2E n p i) (c6E n p i) hc
  rw [G.unOutC_val] at kuo
  have kai := G.ampC_cost_le cm n p i (unInE n p i (c5E n p i) (c2E n p i)) hc
  rw [G.ampC_val] at kai
  have kao := G.ampC_cost_le cm n p i (unOutE n p i (c5E n p i) (c2E n p i) (c6E n p i)) hc
  rw [G.ampC_val] at kao
  have kch := G.chC_cost_le cm n p i (eoE n p i (by omega)) hc
  rw [G.chC_val cm n p i (by omega)] at kch
  have kpm := G.permC_cost_le cm n p i hc
  rw [G.permC_val] at kpm
  have wui := wsz_le_VL n p (i + 1) hi _ (l1.trans hJ)
  have wai := wsz_le_VL n p (i + 1) hi _ (l2.trans hJ)
  have wuo := wsz_le_VL n p (i + 1) hi _ (l3.trans hJ)
  have wao := wsz_le_VL n p (i + 1) hi _ (l4.trans hJ)
  have wch := wsz_le_VL n p (i + 1) hi _ (l5.trans hJ)
  have weo := wsz_le_VL n p i (by omega) _ (l6.trans hJ)
  have wpm := wsz_le_VL n p (i + 1) hi _ (l7.trans hJ)
  have mui := Nat.mul_le_mul_right (unitC cm (wQ n p) G.c₀) wui
  have mai := Nat.mul_le_mul_right (unitC cm (wQ n p) G.c₀) wai
  have muo := Nat.mul_le_mul_right (unitC cm (wQ n p) G.c₀) wuo
  have mao := Nat.mul_le_mul_right (unitC cm (wQ n p) G.c₀) wao
  have mch := Nat.mul_le_mul_right (unitC cm (wQ n p) G.c₀) wch
  have mpm := Nat.mul_le_mul_right (unitC cm (wQ n p) G.c₀) wpm
  have mao1 := Nat.mul_le_mul_right (unitC cm (wQ n p) 1) wao
  have meo1 := Nat.mul_le_mul_right (unitC cm (wQ n p) 1) weo
  simp only [stageC, cost_bind, cost_pure, adjNC_cost, shiftNC_cost, adjNC_val, shiftNC_val]
  rw [c5_val, c2_val, c6_val, G.unInC_val, G.unOutC_val, G.ampC_val,
    show (numsE n p).sE = Enum.card (EWXE n p) from rfl, ← shift_child]
  omega

/-- The bound of one level: its offset addition and its stage. -/
noncomputable def stB (n p : ℕ) : ℕ :=
  cm.arith (wQ n p) + (3 * (Xg n p * cm.arith (wQ n p)) +
    4 * (Qg n p * (cm.emit (wQ n p) + c0Grid * cm.arith (wQ n p))) +
    6 * (Vt n p * Lo n p * unitC cm (wQ n p) G.c₀) +
    6 * (G.aC * (n + p + 1) ^ G.aK * unitC cm (wQ n p) G.c₀) +
    2 * (Vt n p * Lo n p * unitC cm (wQ n p) 1))

/-- **The cost of the levels `0, …, i`**: at most `(i + 1)` level bounds. -/
theorem eoC_cost_le (n p : ℕ) (hc : ClausesE n p) :
    ∀ (i : ℕ), i ≤ Prm.J n →
      (eoC G cm n p (numsE n p) (eusL (Prm.L n p)) (cfE n p) i).cost ≤ (i + 1) * stB G cm n p
  | 0, _ => by
    simp only [eoC, cost_bind, cost_pure]
    have k := G.trmC_cost_le cm n p hc
    rw [G.trmC_val] at k
    have w : wsz ((e0E n p).map (EOp.num num)) ≤ Vt n p * Lo n p :=
      wsz_le_VL n p 0 (Nat.zero_le _) (e0E n p) (len_le_Lo n p 0 (Nat.zero_le _))
    have m := Nat.mul_le_mul_right (unitC cm (wQ n p) G.c₀) w
    unfold stB
    omega
  | i + 1, hi => by
    have ih := eoC_cost_le n p hc i (by omega)
    have hv := eoC_val G cm n p i (by omega)
    have ka := addOff_cost_le n p i hi hc cm
    have ks := stageC_cost_le G cm n p i hi hc ((numsE n p).sE + rOff n p i) (rOff_succ n p i).symm
    simp only [eoC, cost_bind, cost_pure, addQ_val]
    rw [hv]
    dsimp only
    have e : (i + 1 + 1) * stB G cm n p = (i + 1) * stB G cm n p + stB G cm n p := Nat.succ_mul _ _
    unfold stB at ih ka ks e ⊢
    omega

/-- **The structural cost of the generator** (for every `G`), under the clauses of Theorem A.2:
the numbers, the exponents, the coefficients of the terminal, `J + 1` levels, the coefficients and
the preparation of the reference and its adjoint, the compilation, the three-call circuit. -/
theorem genA2G_cost_le (n p : ℕ) (hc : ClausesE n p) :
    (genA2G G cm n p).cost ≤
      G.aC * (n + p + 1) ^ G.aK * unitC cm (wQ n p) G.c₀ +
      Prm.L n p * ((3 * wQ n p + 6) * cm.arith (wQ n p)) +
      (2 ^ 42 * (rCh n p + 1) ^ 3 +
        (Prm.d₀ n - 1) * (2 ^ 18 * (rCh n p + (Prm.d₀ n).size + 1) ^ 3)) +
      (Prm.J n + 1) * stB G cm n p +
      estar (Prm.L n p) * (2 ^ 27 * (rCh n p + estar (Prm.L n p) + 1) ^ 4) +
      estar (Prm.L n p) * (2742 * rCh n p + 4587) * (cm.emit (wQ n p) + c0Pref * cm.arith (wQ n p)) +
      3 * Lo n p * unitC cm (wQ n p) 1 +
      (Vt n p * Lo n p * unitC cm (wQ n p) G.c₀ +
        G.aC * (n + p + 1) ^ G.aK * unitC cm (wQ n p) G.c₀) +
      ((Fintype.card (XTop n p) + 3) * (amp3OpsP (dWE n p) (eRE n p) (osE n p)).length *
          unitC cm (wQ n p) G.c₀ + G.aC * (n + p + 1) ^ G.aK * unitC cm (wQ n p) G.c₀) := by
  have hes : (Gen.PrmC.euLC (numsE n p).eL).val = eusL (Prm.L n p) := Gen.PrmC.euLC_val _
  have knm := G.numsC_cost_le cm n p hc
  have keu : (Gen.PrmC.euLC (numsE n p).eL).cost ≤
      Prm.L n p * ((3 * wQ n p + 6) * cm.arith (wQ n p)) := euLC_cost_cm cm n p
  have kcf := G.cfC_cost_le n p
  have keo := eoC_cost_le G cm n p hc (Prm.J n) le_rfl
  have kab := G.abC_cost_le n p
  have kpr := prefC_cost_le cm (wQ n p) (abE (rCh n p) (estar (Prm.L n p)))
    (fun a : QA (rCh n p) (Prm.L n p) => rOff n p (Prm.J n) + num a)
  have kec := G.ecC_cost_le cm n p (topE n p) hc
  rw [G.ecC_val, ← osE_eq] at kec
  have k3 := G.amp3C_cost_le cm n p (osE n p) hc
  rw [G.amp3C_val] at k3
  have wec : wsz ((osE n p).map (EOp.num num)) ≤ Vt n p * Lo n p := (wsz_num_le num _).trans le_rfl
  have w3 := wsz_num_le (num : XTop n p → ℕ) (amp3OpsP (dWE n p) (eRE n p) (osE n p))
  have mec := Nat.mul_le_mul_right (unitC cm (wQ n p) G.c₀) wec
  have m3 := Nat.mul_le_mul_right (unitC cm (wQ n p) G.c₀) w3
  have hPc := (len_top n p).2
  have mpc : 3 * (PcE n p).length * unitC cm (wQ n p) 1 ≤ 3 * Lo n p * unitC cm (wQ n p) 1 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPc)
  simp only [genA2G, cost_bind, cost_pure, adjCC_cost]
  rw [G.numsC_val, hes, G.cfC_val, eoC_val G cm n p (Prm.J n) le_rfl]
  dsimp only
  rw [G.abC_val, pref_val, length_map', adjCC_val, ← topE_num, G.ecC_val, ← osE_eq]
  omega

end Cost

end GenA2

end RS

end Refined

end LinearQuerySynthesis

