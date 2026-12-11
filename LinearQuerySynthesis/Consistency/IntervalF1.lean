/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.IntervalF1` (`clampEst`, `treeNodes_nonempty`, `tableProposal_ge_of_aug`, `tableProposal_ge_of_aug_corollary`, `nodeAug_clampEst_bounds`, `interval_columns_computed`). -/
import LinearQuerySynthesis.PaperRoute.Section6

/-! ## Appendix F.2: the computed-mass implementation of the interval estimates -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Finset Gates

section Table

variable {m : ℕ}

/-- Replace a negative computed mass by zero before adding the uniform mass (Appendix F.2, after Eq. (F.33)). -/
noncomputable def clampEst (cmp : treeNodes m → ℝ) : treeNodes m → ℝ := fun I => max (cmp I) 0

/-- Every node of the tree is a nonempty set of leaves. -/
theorem treeNodes_nonempty (I : treeNodes m) : (I : Finset (Fin m → Bool)).Nonempty := by
  obtain ⟨q, _, hq⟩ := Finset.mem_image.1 I.2
  exact ⟨q.2, hq ▸ self_mem_prefixInterval _ _⟩

/-- **Eq. (F.29) from augmented bounds** (the general form of `tableProposal_ge`, which is its
corollary by `augmentedMass_estimate_bounds` and `augmentedMass_estimate_floor`): if every
augmented estimate is within relative error `ζ ≤ 1/[16 max(1,m)]` of the exact augmented mass and
at least `|I|/(16k')`, and the table is within `1/[1024 k' max(1,m)]` of the computed branch
probabilities, then `qᵢ ≥ (8/17) pᵢ + 1/(34k')`. See the probability and rounding bounds
discussed in Appendix F.2 after Eq. (F.33). -/
theorem tableProposal_ge_of_aug {u : ℕ} {p : (Fin m → Bool) → ℝ} {est : treeNodes m → ℝ}
    {tbl : IntNode m → Fin (2 ^ u + 1)} {ζ : ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (16 * max 1 (m : ℝ)) ≤ 1)
    (haug : ∀ I : treeNodes m,
      (1 - ζ) * augmentedMass (intervalMass p) (I : Finset (Fin m → Bool)) ≤ nodeAug est I ∧
        nodeAug est I ≤ (1 + ζ) * augmentedMass (intervalMass p) (I : Finset (Fin m → Bool)) ∧
        ((I : Finset (Fin m → Bool)).card : ℝ) / (16 * 2 ^ m) ≤ nodeAug est I)
    (htbl : ∀ n : IntNode m, |tableVal (tbl n) - nodeBranch est n.1 n.leaf| ≤
      1 / (1024 * 2 ^ m * max 1 (m : ℝ)))
    (x : Fin m → Bool) : 8 / 17 * p x + 1 / (34 * 2 ^ m) ≤ tableProposal tbl x := by
  have hm : (1 : ℝ) ≤ max 1 (m : ℝ) := le_max_left _ _
  have hζ16 : ζ ≤ 1 / 16 := by nlinarith
  have hk : (0 : ℝ) < 2 ^ m := by positivity
  -- the floor `1/(16k') ≤` augmented estimate of every node
  have hfl : ∀ I : treeNodes m, 1 / (16 * 2 ^ m) ≤ nodeAug est I := fun I => by
    have hc : (1 : ℝ) ≤ ((I : Finset (Fin m → Bool)).card : ℝ) := by
      exact_mod_cast card_pos.2 (treeNodes_nonempty I)
    have : (1 : ℝ) / (16 * 2 ^ m) ≤ ((I : Finset (Fin m → Bool)).card : ℝ) / (16 * 2 ^ m) := by
      gcongr
    linarith [(haug I).2.2]
  set ma : Fin m → ℝ := fun i => augmentedMass (intervalMass p) (prefixInterval (i + 1) x)
    with hma_def
  set mb : Fin m → ℝ := fun i =>
    augmentedMass (intervalMass p) (prefixInterval (i + 1) (flipBit i x)) with hmb_def
  set ea : Fin m → ℝ := fun i => nodeAug est (nodeAt (i + 1) x) with hea_def
  set eb : Fin m → ℝ := fun i => nodeAug est (nodeAt (i + 1) (flipBit i x)) with heb_def
  set πr : Fin m → ℝ := fun i =>
    if x i then 1 - tableVal (tbl (nodeOf i x)) else tableVal (tbl (nodeOf i x)) with hπr_def
  have hma : ∀ i, 0 < ma i := fun i => augmentedMass_intervalMass_pos hp0 _ x
  have hmb : ∀ i, 0 < mb i := fun i => augmentedMass_intervalMass_pos hp0 _ (flipBit i x)
  have hea : ∀ i, (1 - ζ) * ma i ≤ ea i := fun i => (haug (nodeAt (i + 1) x)).1
  have hea' : ∀ i, ea i ≤ (1 + ζ) * ma i := fun i => (haug (nodeAt (i + 1) x)).2.1
  have heb : ∀ i, (1 - ζ) * mb i ≤ eb i := fun i => (haug (nodeAt (i + 1) (flipBit i x))).1
  have heb' : ∀ i, eb i ≤ (1 + ζ) * mb i := fun i =>
    (haug (nodeAt (i + 1) (flipBit i x))).2.1
  have hfloor : ∀ i, 1 / (16 * 2 ^ m) ≤ ea i := fun i => hfl _
  have hfloorb : ∀ i, 1 / (16 * 2 ^ m) ≤ eb i := fun i => hfl _
  have hsum : ∀ i, ea i + eb i < 2 := fun i =>
    branch_estimate_sum_lt_two hζ0 hζ16 (hea' i) (heb' i) (by
      simp only [hma_def, hmb_def]
      rw [augmentedMass_intervalMass_split]
      exact augmentedMass_intervalMass_le hp0 hp1 _)
  have hr : ∀ i, |πr i - ea i / (ea i + eb i)| ≤ 1 / (1024 * 2 ^ m * max 1 (m : ℝ)) := by
    intro i
    have hb : ea i / (ea i + eb i) = nodeBranch est i x := rfl
    have hpos : 0 < ea i + eb i := by
      have : (0 : ℝ) < 1 / (16 * 2 ^ m) := by positivity
      linarith [hfloor i, hfloorb i]
    cases hx : x i with
    | false =>
      have h := htbl (nodeOf i x)
      rw [nodeBranch_leaf est i hx] at h
      simpa [hπr_def, hx, hb] using h
    | true =>
      have hy : flipBit i x i = false := by simp [hx]
      have h := htbl (nodeOf i (flipBit i x))
      rw [nodeBranch_leaf est i hy] at h
      have hn : nodeOf i (flipBit i x) = nodeOf i x := nodeOf_update_of_le le_rfl x _
      have hbr : nodeBranch est i (flipBit i x) = 1 - ea i / (ea i + eb i) := by
        simp only [nodeBranch, flipBit_flipBit, hea_def, heb_def]
        rw [eq_sub_iff_add_eq, add_comm (nodeAug est (nodeAt (↑i + 1) (flipBit i x))), ← add_div,
          add_comm, div_self (by simpa [hea_def, heb_def] using hpos.ne')]
      rw [hn, hbr] at h
      have e : πr i - ea i / (ea i + eb i) =
          -(tableVal (tbl (nodeOf i x)) - (1 - ea i / (ea i + eb i))) := by
        simp only [hπr_def, hx, ite_true]; ring
      rw [e, abs_neg]
      exact h
  have hround := path_product_rounded_ge hk hζ0 hζ ma mb ea eb πr hma hmb hea heb heb' hfloor
    hsum hr
  have hprod : ∏ i, ma i / (ma i + mb i) = 16 / 17 * p x + 1 / (17 * 2 ^ m) :=
    prod_branchProb_intervalMass hp0 hp1 x
  have hq : ∏ i, πr i = tableProposal tbl x := rfl
  rw [hprod, hq] at hround
  have e : 8 / 17 * p x + 1 / (34 * 2 ^ m) = 1 / 2 * (16 / 17 * p x + 1 / (17 * 2 ^ m)) := by
    field_simp; ring
  rw [e]
  exact hround

/-- **`tableProposal_ge` as a corollary of `tableProposal_ge_of_aug`**: the statement of the
package theorem `Sec6.tableProposal_ge` (relative error `ζ` in the node estimates themselves),
derived from the augmented form. -/
theorem tableProposal_ge_of_aug_corollary {u : ℕ} {p : (Fin m → Bool) → ℝ}
    {est : treeNodes m → ℝ} {tbl : IntNode m → Fin (2 ^ u + 1)} {ζ : ℝ} (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∑ y, p y = 1) (hζ0 : 0 ≤ ζ) (hζ : ζ * (16 * max 1 (m : ℝ)) ≤ 1)
    (hest : ∀ I : treeNodes m, |est I - intervalMass p I| ≤ ζ * intervalMass p I)
    (htbl : ∀ n : IntNode m, |tableVal (tbl n) - nodeBranch est n.1 n.leaf| ≤
      1 / (1024 * 2 ^ m * max 1 (m : ℝ)))
    (x : Fin m → Bool) : 8 / 17 * p x + 1 / (34 * 2 ^ m) ≤ tableProposal tbl x := by
  have hm : (1 : ℝ) ≤ max 1 (m : ℝ) := le_max_left _ _
  have hζ1 : ζ ≤ 1 := by nlinarith
  refine tableProposal_ge_of_aug hp0 hp1 hζ0 hζ (fun I => ?_) htbl x
  have hc : 0 ≤ ((I : Finset (Fin m → Bool)).card : ℝ) / (16 * 2 ^ m) := by positivity
  have hmass : 0 ≤ intervalMass p I := sum_nonneg fun y _ => hp0 y
  have h := abs_le.1 (hest I)
  have := mul_nonneg hζ0 hc
  simp only [augmentedMass, nodeAug]
  refine ⟨by nlinarith [h.1], by nlinarith [h.2], ?_⟩
  have : 0 ≤ est I := by nlinarith [h.1]
  linarith

end Table

section Computed

variable {k s b t : ℕ}

/-- The clamping and augmentation estimate on a node of the tree (`nodeAug_clampEst_bounds`): relative
tolerance `ζ/2` in the estimate, an additional absolute error
`ζ/(32k')` in the computed mass and the replacement of a negative computed mass by zero give an
augmented mass within relative error `ζ` of the exact augmented mass and at least `|I|/(16k')`. -/
theorem nodeAug_clampEst_bounds {ℓ : ℕ} {p : (Fin ℓ → Bool) → ℝ} {est cmp : treeNodes ℓ → ℝ}
    {ζ : ℝ} (hp0 : ∀ y, 0 ≤ p y) (hζ0 : 0 ≤ ζ) (I : treeNodes ℓ)
    (hest : |est I - intervalMass p I| ≤ ζ / 2 * intervalMass p I)
    (hcmp : |cmp I - est I| ≤ ζ / (32 * 2 ^ ℓ)) :
    (1 - ζ) * augmentedMass (intervalMass p) (I : Finset (Fin ℓ → Bool)) ≤
        nodeAug (clampEst cmp) I ∧
      nodeAug (clampEst cmp) I ≤
        (1 + ζ) * augmentedMass (intervalMass p) (I : Finset (Fin ℓ → Bool)) ∧
      ((I : Finset (Fin ℓ → Bool)).card : ℝ) / (16 * 2 ^ ℓ) ≤ nodeAug (clampEst cmp) I := by
  have hm : 0 ≤ intervalMass p I := sum_nonneg fun y _ => hp0 y
  have hk : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hcard : (1 : ℝ) ≤ ((I : Finset (Fin ℓ → Bool)).card : ℝ) := by
    exact_mod_cast card_pos.2 (treeNodes_nonempty I)
  have h1 := abs_le.1 hest
  have h2 := abs_le.1 hcmp
  -- the arithmetic error is at most `ζ/2` times the added mass
  have hadd : ζ / (32 * 2 ^ ℓ) ≤
      ζ / 2 * (((I : Finset (Fin ℓ → Bool)).card : ℝ) / (16 * 2 ^ ℓ)) := by
    have e : ζ / 2 * (((I : Finset (Fin ℓ → Bool)).card : ℝ) / (16 * 2 ^ ℓ)) =
        ζ / (32 * 2 ^ ℓ) * ((I : Finset (Fin ℓ → Bool)).card : ℝ) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ ζ / (32 * 2 ^ ℓ) := by positivity
    nlinarith
  have hc0 : 0 ≤ ((I : Finset (Fin ℓ → Bool)).card : ℝ) / (16 * 2 ^ ℓ) := by positivity
  have hmax0 : 0 ≤ max (cmp I) 0 := le_max_right _ _
  have hmaxle : max (cmp I) 0 ≤ intervalMass p I + ζ / 2 * intervalMass p I + ζ / (32 * 2 ^ ℓ) := by
    refine max_le (by linarith [h1.2, h2.2]) ?_
    have : 0 ≤ ζ / (32 * 2 ^ ℓ) := by positivity
    nlinarith
  have hmaxge : cmp I ≤ max (cmp I) 0 := le_max_left _ _
  simp only [augmentedMass, nodeAug, clampEst]
  refine ⟨?_, ?_, by linarith⟩
  · nlinarith [h1.1, h2.1]
  · nlinarith

/-- **Interval-mass precision: the table from computed masses.**  "Use relative tolerance `ζ/2` in the
random-projection estimate. Store the projected arrays and evaluate their squared norms accurately
enough that each computed mass has additional absolute error at most `ζ/(32k')`. Replace a negative
computed mass by zero before adding the uniform mass. … the combined relative error remains at most
`ζ`. The preceding probability and rounding bounds therefore still apply."

With the dyadic table built from the clamped computed masses `cmp`, every conclusion of the
deterministic conjunct of `interval_columns` (`interval_columns_det`) holds: the table error, Eq.
(F.29), the probability distribution, the tree preparation and the exact one-round preparation. -/
theorem interval_columns_computed (hk1 : 1 ≤ k) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (r : ℝ) (z : (Fin b → Bool) → Fin s → ℂ)
    (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ r) (hr : r < 1)
    (hz : ∀ l i, ‖z l i‖ = 1) (ζ : ℝ) (hζ0 : 0 < ζ) (G : Sketch (Nat.clog 2 k) t)
    (hest : ∀ (l : Fin b → Bool) (j : Fin k) (I : treeNodes (Nat.clog 2 k)),
      |intervalEst G V (diagonal (z l)) j I -
          intervalMass (leafProb (Nat.clog 2 k) V (diagonal (z l)) j) I| ≤
        ζ / 2 * intervalMass (leafProb (Nat.clog 2 k) V (diagonal (z l)) j) I)
    (cmp : (Fin b → Bool) × Fin k → treeNodes (Nat.clog 2 k) → ℝ)
    (hcmp : ∀ (g : (Fin b → Bool) × Fin k) (I : treeNodes (Nat.clog 2 k)),
      |cmp g I - intervalEst G V (diagonal (z g.1)) g.2 I| ≤ ζ / (32 * 2 ^ Nat.clog 2 k))
    (hζ : ζ * (16 * max 1 (Nat.clog 2 k : ℝ)) ≤ 1) :
    (∀ (g : (Fin b → Bool) × Fin k) (n : IntNode (Nat.clog 2 k)),
        |tableVal (dyadicTable (dyadicBits (Nat.clog 2 k)) (clampEst (cmp g)) n) -
            nodeBranch (clampEst (cmp g)) n.1 n.leaf| ≤
          1 / (1024 * 2 ^ Nat.clog 2 k * max 1 (Nat.clog 2 k : ℝ))) ∧
      (∀ g x, 8 / 17 * leafProb (Nat.clog 2 k) V (diagonal (z g.1)) g.2 x +
          1 / (34 * 2 ^ Nat.clog 2 k) ≤
        tableProposal (dyadicTable (dyadicBits (Nat.clog 2 k)) (clampEst (cmp g))) x) ∧
      (∀ g, ∑ x, tableProposal (dyadicTable (dyadicBits (Nat.clog 2 k)) (clampEst (cmp g))) x =
        1) ∧
      permMat flagFlipE *
          oaaRound
            (intervalPrep
              (fun g => treePrep (dyadicTable (dyadicBits (Nat.clog 2 k)) (clampEst (cmp g))))
              fun g x =>
                (padRowsMSB (Nat.clog 2 k) k * feedback V (diagonal (z g.1))) x g.2 /
                  (2 * ((Real.sqrt (tableProposal
                    (dyadicTable (dyadicBits (Nat.clog 2 k)) (clampEst (cmp g))) x) : ℝ) : ℂ)))
            intervalIn intervalSucc * intervalIn =
        intervalTarget V z := by
  have _ := hk1  -- not needed by this proof; kept in the statement
  have hk : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
  have hclamp0 : ∀ (g : (Fin b → Bool) × Fin k) I, 0 ≤ clampEst (cmp g) I := fun g I =>
    le_max_right _ _
  have htbl : ∀ (g : (Fin b → Bool) × Fin k) (n : IntNode (Nat.clog 2 k)),
      |tableVal (dyadicTable (dyadicBits (Nat.clog 2 k)) (clampEst (cmp g)) n) -
          nodeBranch (clampEst (cmp g)) n.1 n.leaf| ≤
        1 / (1024 * 2 ^ Nat.clog 2 k * max 1 (Nat.clog 2 k : ℝ)) := fun g n =>
    dyadicTable_error (hclamp0 g) n
  have hp1 : ∀ g : (Fin b → Bool) × Fin k,
      ∑ y, leafProb (Nat.clog 2 k) V (diagonal (z g.1)) g.2 y = 1 := by
    intro g
    have hZ : diagonal (z g.1) ∈ unitaryGroup (Fin s) ℂ := diagonal_mem_unitaryGroup fun i => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz g.1 i]; simp
    have hFu := feedback_mem_unitaryGroup hV hZ hD hr
    have hFu' : (feedback V (diagonal (z g.1)))ᴴ * feedback V (diagonal (z g.1)) = 1 := by
      simpa [star_eq_conjTranspose] using hFu.1
    have hF : (padRowsMSB (Nat.clog 2 k) k * feedback V (diagonal (z g.1)))ᴴ *
        (padRowsMSB (Nat.clog 2 k) k * feedback V (diagonal (z g.1))) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (padRowsMSB _ k)ᴴ,
        padRowsMSB_isometry hk, Matrix.one_mul, hFu']
    set M := padRowsMSB (Nat.clog 2 k) k * feedback V (diagonal (z g.1)) with hMdef
    have e := congrFun (congrFun hF g.2) g.2
    rw [Matrix.mul_apply] at e
    simp only [conjTranspose_apply, Matrix.one_apply_eq] at e
    have e' : ((∑ y, ‖M y g.2‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← e]; push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    show ∑ y, ‖M y g.2‖ ^ 2 = 1
    exact_mod_cast e'
  have hq : ∀ g x, 8 / 17 * leafProb (Nat.clog 2 k) V (diagonal (z g.1)) g.2 x +
      1 / (34 * 2 ^ Nat.clog 2 k) ≤
        tableProposal (dyadicTable (dyadicBits (Nat.clog 2 k)) (clampEst (cmp g))) x := by
    intro g x
    have hp0 : ∀ y, 0 ≤ leafProb (Nat.clog 2 k) V (diagonal (z g.1)) g.2 y := fun y => by
      unfold leafProb; positivity
    exact tableProposal_ge_of_aug hp0 (hp1 g) hζ0.le hζ
      (fun I => nodeAug_clampEst_bounds hp0 hζ0.le I (hest g.1 g.2 I) (hcmp g I)) (htbl g) x
  refine ⟨htbl, hq, fun g => sum_tableProposal _, ?_⟩
  exact interval_round_exact hV hD hr hz hk hq _ fun g =>
    ⟨treePrep_mem_unitaryGroup _, treePrep_mul_ket_zero _⟩

end Computed

end Sec6

end LinearQuerySynthesis
