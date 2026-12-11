import LinearQuerySynthesis.Consistency.IntervalF1

/-! # Appendix F.2: `interval_columns_computed_strong` without `1 <= k`, `0 < zeta` -/

/-! ## Section definitions (`zeta_nonneg_of_abs_le`, `interval_columns_computed_strong`, `interval_columns_computed_of_strong`) -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Finset Gates

/-- An absolute value bounded by `ζ / (32 · 2^ℓ)` forces `0 ≤ ζ`. -/
theorem zeta_nonneg_of_abs_le {x ζ : ℝ} {ℓ : ℕ} (h : |x| ≤ ζ / (32 * 2 ^ ℓ)) : 0 ≤ ζ := by
  have hc : (0 : ℝ) < 32 * 2 ^ ℓ := by positivity
  have h0 : 0 ≤ ζ / (32 * 2 ^ ℓ) := (abs_nonneg x).trans h
  by_contra hneg
  have : ζ / (32 * 2 ^ ℓ) < 0 := div_neg_of_neg_of_pos (lt_of_not_ge hneg) hc
  linarith

section Computed

variable {k s b t : ℕ}

/-- **The table from computed masses (Appendix F.2, after Eq. (F.33)), for every `k` and every `ζ`** (`interval_columns_computed`
without `1 ≤ k` and without `0 < ζ`). -/
theorem interval_columns_computed_strong  (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (r : ℝ) (z : (Fin b → Bool) → Fin s → ℂ)
    (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ r) (hr : r < 1)
    (hz : ∀ l i, ‖z l i‖ = 1) (ζ : ℝ)  (G : Sketch (Nat.clog 2 k) t)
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
    have hζg : 0 ≤ ζ := zeta_nonneg_of_abs_le
      (hcmp g ⟨prefixInterval 0 (fun _ => false), prefixInterval_mem_treeNodes 0 _⟩)
    have hp0 : ∀ y, 0 ≤ leafProb (Nat.clog 2 k) V (diagonal (z g.1)) g.2 y := fun y => by
      unfold leafProb; positivity
    exact tableProposal_ge_of_aug hp0 (hp1 g) hζg hζ
      (fun I => nodeAug_clampEst_bounds hp0 hζg I (hest g.1 g.2 I) (hcmp g I)) (htbl g) x
  refine ⟨htbl, hq, fun g => sum_tableProposal _, ?_⟩
  exact interval_round_exact hV hD hr hz hk hq _ fun g =>
    ⟨treePrep_mem_unitaryGroup _, treePrep_mul_ket_zero _⟩

theorem interval_columns_computed_of_strong (_hk1 : 1 ≤ k) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (r : ℝ) (z : (Fin b → Bool) → Fin s → ℂ)
    (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ r) (hr : r < 1)
    (hz : ∀ l i, ‖z l i‖ = 1) (ζ : ℝ) (_hζ0 : 0 < ζ) (G : Sketch (Nat.clog 2 k) t)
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
        intervalTarget V z :=
  interval_columns_computed_strong V r z hV hD hr hz ζ G hest cmp hcmp hζ

example : @interval_columns_computed_of_strong = @interval_columns_computed := rfl

end Computed

end Sec6

end LinearQuerySynthesis
