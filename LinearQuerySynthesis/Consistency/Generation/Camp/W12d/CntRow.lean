import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.RowE2

set_option autoImplicit false

/-!
# The flagged constants of the row-word block and the coefficient blocks

Counts along the actual evaluation (the branch taken), in the views of the relocations `relR` (`rEnv`) and
`relCo b` (`cEnv`):

* `preSP_u`: a word `u` before the gate blocks has at most `2` flagged constants, word `15` (the divisions
 `Σ_{j<L} [m = j+1] ⌈2^{t_D}/(j+1)⌉`) at most `L + 2`;
* in `gate1_cnt`/`gate2_cnt`: a gate-field word at most `1`, word `q + 2` at most `q + 2`; a square-root word at
 most `3`; an angle word at most `6`, word `6 + 3(b - 1)` at most `b + 6`;
* in `coefX_cnt70`/`coefX_cnt80`: a flag word at most `1`, word `q + 2` at most `q + 2`; a power or rounding word at
 most `4`;
* **`rowST_cnt`**, **`coefX_cnt70`**, **`coefX_cnt80`**: the totals for the row and coefficient blocks.

A static count (`ite` as the sum of its branches) would charge the multipliers of word `15` to every one of the
`n_Pre` words (`n_Pre · L` per level, too many for `p ≫ N² n`); the count follows the branch actually taken.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Gen Refined Refined.Bin Refined.WRowBT RelT

theorem ite_le' {c : Prop} [Decidable c] {a b B : ℕ} (ha : c → a ≤ B) (hb : ¬c → b ≤ B) :
    (if c then a else b) ≤ B := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ha h
  · rw [ite_eq_right h]; exact hb h

/-- `Σ_{u<k} g u ≤ k B + L` when `g u ≤ B` except at one `u = c`, where `g c ≤ B + L`. -/
theorem sum_range_ite_le (k B c L : ℕ) (g : ℕ → ℕ) (h : ∀ u < k, g u ≤ B + (if u = c then L else 0)) :
    ((List.range k).map g).sum ≤ k * B + L := by
  have h1 : ∀ k, ((List.range k).map fun u => if u = c then L else 0).sum ≤ L := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases hk : k = c
      · have h0 : ((List.range k).map fun u => if u = c then L else 0).sum = 0 := by
          rw [List.sum_eq_zero]
          intro x hx
          simp only [List.mem_map, List.mem_range] at hx
          obtain ⟨u, hu, rfl⟩ := hx
          rw [ite_eq_right (by omega)]
        rw [h0, ite_eq_left hk]; omega
      · rw [ite_eq_right hk]; omega
  have h2 := sum_map_le (g := g) (h := fun u => B + if u = c then L else 0) (List.range k)
    (fun u hu => h u (List.mem_range.1 hu))
  have h3 : ((List.range k).map fun u => B + if u = c then L else 0).sum =
      k * B + ((List.range k).map fun u => if u = c then L else 0).sum := by
    rw [List.sum_map_add]; simp
  have := h1 k
  omega

/-! ### The view of the row-word block -/

/-- The view of the relocation `relR` at level `i`. -/
def rEnv (E : Env) (i : ℕ) : Env :=
  { en := fun j => if j < 47 then E.tn (20 + j) i else 0, tn := fun _ a => E.tn 0 a,
    tz := fun t a => E.tz (1 + t) a }

theorem rEnv_view (E : Env) (i : ℕ) : relR.View E [i] (rEnv E i) :=
  { len := rfl
    pn := fun j c => by
      show (if j < 47 then NE.tab (20 + j) (.lv 0) else NE.lit 0).eval E ([i] ++ c) = _
      simp only [rEnv]
      split_ifs <;> rfl
    pz := fun _ _ => rfl
    tn := fun _ _ _ => rfl
    tz := fun _ _ _ => rfl }

/-- The flag in the view of `relR`. -/
abbrev fRR : ZE → Bool := fR ∘ ZE.rel relR

/-! ### The words before the gate blocks -/

set_option maxHeartbeats 2000000 in
theorem preSP_u (E' : Env) (u : ℕ) :
    xtC fRR E' [u] (.e (TE.toRE (RowT.preEST 1 (.lv 0)))) ≤ 2 + (if u = 15 then E'.en 3 else 0) := by
  by_cases hu : u = 15
  all_goals first | rw [ite_eq_left hu] | rw [ite_eq_right hu]
  all_goals simp (config := {decide := true}) only [RowT.preEST, RowT.aEST, RowT.aET, RowT.bEST, RowT.cET,
    RowT.dET, RowT.FgEST, RowT.FbET, RowT.selET, RowT.eqWT, RowT.dvT, SelT.divT, FPT.geZG, RowT.pFlT,
    RowT.pCcT, TE.toRE, xtC, reC, NE.eval, Cmp.test, List.getD_cons_zero, List.map_const',
    List.sum_replicate, smul_eq_mul, add_zero, zero_add, ↓reduceIte, List.length_range, mul_zero, mul_one,
    decide_eq_true_eq]
  all_goals repeat' refine ite_le' (fun _ => ?_) (fun _ => ?_)
  all_goals omega

/-! ### The gate blocks -/

/-- The unfolding used by the per-word counts. -/
macro "cnt_simp" : tactic => `(tactic| simp (config := {decide := true}) only [RowT.preEST, RowT.aEST,
  RowT.aET, RowT.bEST, RowT.cET, RowT.dET, RowT.FgEST, RowT.FbET, RowT.selET, RowT.eqWT, RowT.dvT, SelT.divT,
  FPT.geZG, RowT.pFlT, RowT.pCcT, HelpT.g1ET, HelpT.sqET, HelpT.prevT, HelpT.pwKT, HelpT.angET,
  HelpT.angStepT, HelpT.o3T, TE.toRE, xtC, reC, NE.eval, Cmp.test, List.getD_cons_zero,
  List.map_const', List.sum_replicate, smul_eq_mul, add_zero, zero_add, ↓reduceIte, List.length_range,
  mul_zero, mul_one, decide_eq_true_eq, ite_self])

set_option maxHeartbeats 4000000 in
theorem gate1_cnt (E' : Env) : xpC fRR E' [] (PE.toXP RowT.gate1P) ≤
    (E'.en 4 + 7) * 1 + (E'.en 4 + 1) + (E'.en 4 + (2 * E'.en 9 + 10) + 2) * 3 +
      ((8 + 3 * (E'.en 9 - 1)) * 6 + E'.en 9) := by
  simp only [RowT.gate1P, HelpT.gateT, HelpT.sqT, HelpT.angT, PE.toXP, xpC, List.nil_append]
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (sum_range_ite_le _ 1 (E'.en 4 + 2) (E'.en 4 + 1) _ fun u _ => ?_)
    (sum_range_le _ 3 _ fun u _ => ?_))
    (sum_range_ite_le _ 6 (6 + 3 * (E'.en 9 - 1)) (E'.en 9) _ fun u _ => ?_)) (le_of_eq (b := 0) ?_)) ?_
  · by_cases hu : u = E'.en 4 + 2
    all_goals first | rw [ite_eq_left hu] | rw [ite_eq_right hu]
    all_goals cnt_simp
    all_goals repeat' refine ite_le' (fun _ => ?_) (fun _ => ?_)
    all_goals omega
  · cnt_simp
  · by_cases hu : u = 6 + 3 * (E'.en 9 - 1)
    all_goals first | rw [ite_eq_left hu] | rw [ite_eq_right hu]
    all_goals cnt_simp
    all_goals repeat' refine ite_le' (fun _ => ?_) (fun _ => ?_)
    all_goals omega
  · cnt_simp
  · simp only [NE.eval]
    omega

set_option maxHeartbeats 4000000 in
theorem gate2_cnt (E' : Env) : xpC fRR E' [] (PE.toXP RowT.gate2P) ≤
    (E'.en 4 + 7) * 1 + (E'.en 4 + 1) + (E'.en 4 + (2 * E'.en 9 + 10) + 2) * 3 +
      ((8 + 3 * (E'.en 9 - 1)) * 6 + E'.en 9) := by
  simp only [RowT.gate2P, HelpT.gateT, HelpT.sqT, HelpT.angT, PE.toXP, xpC, List.nil_append]
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (sum_range_ite_le _ 1 (E'.en 4 + 2) (E'.en 4 + 1) _ fun u _ => ?_)
    (sum_range_le _ 3 _ fun u _ => ?_))
    (sum_range_ite_le _ 6 (6 + 3 * (E'.en 9 - 1)) (E'.en 9) _ fun u _ => ?_)) (le_of_eq (b := 0) ?_)) ?_
  · by_cases hu : u = E'.en 4 + 2
    all_goals first | rw [ite_eq_left hu] | rw [ite_eq_right hu]
    all_goals cnt_simp
    all_goals repeat' refine ite_le' (fun _ => ?_) (fun _ => ?_)
    all_goals omega
  · cnt_simp
  · by_cases hu : u = 6 + 3 * (E'.en 9 - 1)
    all_goals first | rw [ite_eq_left hu] | rw [ite_eq_right hu]
    all_goals cnt_simp
    all_goals repeat' refine ite_le' (fun _ => ?_) (fun _ => ?_)
    all_goals omega
  · cnt_simp
  · simp only [NE.eval]
    omega

/-- The gate-field block bound, in the view numbers. -/
def gateB (E' : Env) : ℕ :=
  (E'.en 4 + 7) * 1 + (E'.en 4 + 1) + (E'.en 4 + (2 * E'.en 9 + 10) + 2) * 3 +
    ((8 + 3 * (E'.en 9 - 1)) * 6 + E'.en 9)

set_option maxHeartbeats 2000000 in
/-- **The flagged constants of the row-word block** (`rowST` in the view `E'` of `relR`). -/
theorem rowST_cnt (E' : Env) :
    xpC fRR E' [] (PE.toXP RowT.rowST) ≤ (E'.en 20 * 2 + E'.en 3) + gateB E' + gateB E' := by
  have hz : xpNF fRR (PE.toXP RowT.parP) = true := by decide +kernel
  have h1 := gate1_cnt E'
  have h2 := gate2_cnt E'
  have h0 : xpC fRR E' [] (PE.toXP RowT.preSP) ≤ E'.en 20 * 2 + E'.en 3 := by
    simp only [RowT.preSP, PE.toXP, xpC, List.nil_append]
    refine le_trans (sum_range_ite_le _ 2 15 (E'.en 3) _ fun u _ => preSP_u E' u) ?_
    simp only [NE.eval]; exact le_rfl
  simp only [RowT.rowST, PE.toXP, xpC, xpC_zero _ _ _ hz, add_zero]
  unfold gateB
  omega

/-! ### The coefficient blocks -/

/-- The unfolding of the coefficient block. -/
macro "cf_simp" : tactic => `(tactic| simp (config := {decide := true}) only [CoefT.flT, CoefT.lpT, CoefT.rdT,
  CoefT.sgT, CoefT.parT, CoefT.geT, CoefT.bitT, CoefT.aReT, CoefT.aImT, CoefT.minT, CoefT.maxT, CoefT.pw,
  CoefT.zk, CoefT.vPosN, xtC, reC, NE.eval, Cmp.test, List.getD_cons_zero, List.map_const',
  List.sum_replicate, smul_eq_mul, add_zero, zero_add, ↓reduceIte, List.length_range, mul_zero, mul_one,
  decide_eq_true_eq, ite_self])

/-- The coefficient-block bound, in the view numbers (`q = en 1`, `β = en 3`). -/
def coefB (E' : Env) : ℕ := (E'.en 1 + 13) * 1 + (E'.en 1 + 1) + 7 * E'.en 3 * 4 + 6 * 4

set_option maxHeartbeats 4000000 in
/-- **The flagged constants of the coefficient block** relocated by `relCo 70`. -/
theorem coefX_cnt70 (E' : Env) : xpC (fR ∘ ZE.rel (relCo 70)) E' [] CoefT.coefX ≤ coefB E' := by
  have hz1 : xtNF (fR ∘ ZE.rel (relCo 70)) CoefT.sgT = true := by decide +kernel
  have hz2 : xtNF (fR ∘ ZE.rel (relCo 70)) CoefT.parT = true := by decide +kernel
  simp only [CoefT.coefX, xpC, List.nil_append]
  rw [List.map_congr_left (g := fun _ => 0) fun u _ => xtC_zero _ CoefT.sgT _ hz1, xtC_zero _ CoefT.parT _ hz2]
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (sum_range_ite_le _ 1 (E'.en 1 + 2) (E'.en 1 + 1) _ fun u _ => ?_)
    (sum_range_le _ 4 _ fun u _ => ?_))
    (sum_range_le _ 4 _ fun u _ => ?_)) (le_of_eq (b := 0) ?_)) (le_refl 0)) ?_
  · by_cases hu : u = E'.en 1 + 2
    all_goals first | rw [ite_eq_left hu] | rw [ite_eq_right hu]
    all_goals cf_simp
    all_goals repeat' refine ite_le' (fun _ => ?_) (fun _ => ?_)
    all_goals omega
  · cf_simp
    all_goals repeat' refine ite_le' (fun _ => ?_) (fun _ => ?_)
    all_goals (first | omega | (split_ifs <;> omega))
  · cf_simp
    all_goals repeat' refine ite_le' (fun _ => ?_) (fun _ => ?_)
    all_goals (first | omega | (split_ifs <;> omega))
  · simp
  · simp only [NE.eval, coefB]
    omega

set_option maxHeartbeats 4000000 in
/-- **The flagged constants of the coefficient block** relocated by `relCo 80`. -/
theorem coefX_cnt80 (E' : Env) : xpC (fR ∘ ZE.rel (relCo 80)) E' [] CoefT.coefX ≤ coefB E' := by
  have hz1 : xtNF (fR ∘ ZE.rel (relCo 80)) CoefT.sgT = true := by decide +kernel
  have hz2 : xtNF (fR ∘ ZE.rel (relCo 80)) CoefT.parT = true := by decide +kernel
  simp only [CoefT.coefX, xpC, List.nil_append]
  rw [List.map_congr_left (g := fun _ => 0) fun u _ => xtC_zero _ CoefT.sgT _ hz1, xtC_zero _ CoefT.parT _ hz2]
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (sum_range_ite_le _ 1 (E'.en 1 + 2) (E'.en 1 + 1) _ fun u _ => ?_)
    (sum_range_le _ 4 _ fun u _ => ?_))
    (sum_range_le _ 4 _ fun u _ => ?_)) (le_of_eq (b := 0) ?_)) (le_refl 0)) ?_
  · by_cases hu : u = E'.en 1 + 2
    all_goals first | rw [ite_eq_left hu] | rw [ite_eq_right hu]
    all_goals cf_simp
    all_goals repeat' refine ite_le' (fun _ => ?_) (fun _ => ?_)
    all_goals omega
  · cf_simp
    all_goals repeat' refine ite_le' (fun _ => ?_) (fun _ => ?_)
    all_goals (first | omega | (split_ifs <;> omega))
  · cf_simp
    all_goals repeat' refine ite_le' (fun _ => ?_) (fun _ => ?_)
    all_goals (first | omega | (split_ifs <;> omega))
  · simp
  · simp only [NE.eval, coefB]
    omega

end W12d

end D12

end IBC

end LinearQuerySynthesis

