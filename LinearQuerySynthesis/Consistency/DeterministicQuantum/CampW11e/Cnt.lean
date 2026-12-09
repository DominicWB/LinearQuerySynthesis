import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadField
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun

/-!
# F: the gate counts of the field gadgets

* `sum_len_cf`: the `2m - 1` coefficient lists of the schoolbook product hold `m²` entries in all
 (`#{(u, v): u, v < m}`), each list non-empty (`cf_ne_nil`);
* **`fmulL_length_le`**: at most `m² + (m-1)² + m max(1, 2m-2)` gates (`≤ 4m²`). The companion square
 and multiply-add gate bounds are proved in `CampW11f/Cost.lean` (`len_fsqL`: `≤ m + 1` gates for one
 output bit of a square; `len_faddMulL`: `≤ 4m² + m` under `FMulCnt`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace YC

namespace FG

open SLC

/-- The coefficient list of degree `d`: the indices `u < m` with `u ≤ d`, `d - u < m`. -/
abbrev cf (m d : ℕ) : List ℕ := (List.range m).filter fun u => decide (u ≤ d ∧ d - u < m)

/-- The reduction list of output bit `h`. -/
abbrev rl (m : ℕ) (rd : ℕ → ℕ → ℤ) (h : ℕ) : List ℕ :=
  (List.range (2 * m - 1)).filter fun d => decide (rd d h = 1)

theorem xorL_length_le {ws : List ℕ} {M : ℕ} (h : ws.length ≤ M) (k : ℕ) :
    ((xorL ws).run k).1.length ≤ max 1 (M - 1) := by
  rw [xorL_length]
  split_ifs <;> omega

/-! ## The counts -/

theorem sum_map_one {α : Type} (l : List α) : (l.map fun _ => (1 : ℕ)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Nat.add_comm]

theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n, Finset.sum_range_succ]
    simp

theorem list_sum_filter_range {M : Type} [AddCommMonoid M] (p : ℕ → Prop) [DecidablePred p]
    (f : ℕ → M) : ∀ n, (((List.range n).filter fun i => decide (p i)).map f).sum =
      ∑ i ∈ Finset.range n, if p i then f i else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
      list_sum_filter_range p f n, Finset.sum_range_succ]
    by_cases h : p n <;> simp [h]

/-- The coefficient list of every degree `d < 2m - 1` is not empty. -/
theorem cf_ne_nil {m d : ℕ} (hd : d < 2 * m - 1) : cf m d ≠ [] := by
  intro h
  have : min d (m - 1) ∈ cf m d := by
    simp only [cf, List.mem_filter, List.mem_range, decide_eq_true_eq]
    omega
  rw [h] at this
  exact List.not_mem_nil this

/-- **The coefficient lists hold `m²` entries in all** (`#{(u, v) : u, v < m}`). -/
theorem sum_len_cf (m : ℕ) : ((List.range (2 * m - 1)).map fun d => (cf m d).length).sum = m * m := by
  have e1 : ∀ d, (cf m d).length = ∑ u ∈ Finset.range m, if (u ≤ d ∧ d - u < m) then 1 else 0 := by
    intro d
    rw [← sum_map_one, list_sum_filter_range]
  rw [list_sum_range]
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ u ∈ Finset.range m,
      (∑ d ∈ Finset.range (2 * m - 1), if (u ≤ d ∧ d - u < m) then 1 else 0) = m := by
    intro u hu
    have hu' := Finset.mem_range.1 hu
    rw [← Finset.card_filter]
    have : (Finset.range (2 * m - 1)).filter (fun d => u ≤ d ∧ d - u < m) = Finset.Ico u (u + m) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [this, Nat.card_Ico]
    omega
  rw [Finset.sum_congr rfl e2, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **The gates of the schoolbook product**: `m²` products, `(m - 1)²` coefficient sums, at most
`max 1 (2m - 2)` per reduced bit; `(2m - 1)²` for `m ≥ 2` (the densest table attains it). -/
theorem fmulL_length_le (m : ℕ) (rd : ℕ → ℕ → ℤ) (a b : ℕ → ℕ) (k : ℕ) :
    ((fmulL m rd a b).run k).1.length ≤ m ^ 2 + (m - 1) ^ 2 + m * max 1 (2 * m - 2) := by
  set rP := ((List.range (m * m)).mapM fun j => andG (a (j / m)) (b (j % m))).run k with hrP
  set rC := ((List.range (2 * m - 1)).mapM fun d =>
    xorL ((cf m d).map fun u => rP.2.getD (u * m + (d - u)) 0)).run (k + rP.1.length) with hrC
  set rR := ((List.range m).mapM fun h =>
    xorL ((rl m rd h).map fun d => rC.2.getD d 0)).run (k + rP.1.length + rC.1.length) with hrR
  have e : (fmulL m rd a b).run k = (rP.1 ++ (rC.1 ++ rR.1), rR.2) := rfl
  rw [e, List.length_append, List.length_append]
  have hP : rP.1.length = m * m := by
    rw [hrP, mapM_length_eq _ (fun _ => 1) _ (fun _ _ _ => rfl), sum_map_one, List.length_range]
  have hC : rC.1.length + (2 * m - 1) = m * m := by
    rw [hrC, mapM_length_eq _ (fun d => (cf m d).length - 1) _ (fun d hd k' => by
      rw [xorL_length, ite_eq_right (fun h0 => cf_ne_nil (List.mem_range.1 hd)
        (List.map_eq_nil_iff.1 h0)), List.length_map])]
    calc ((List.range (2 * m - 1)).map fun d => (cf m d).length - 1).sum + (2 * m - 1)
        = ((List.range (2 * m - 1)).map fun d => (cf m d).length - 1).sum +
            ((List.range (2 * m - 1)).map fun _ => (1 : ℕ)).sum := by
          rw [sum_map_one, List.length_range]
      _ = ((List.range (2 * m - 1)).map fun d => (cf m d).length - 1 + 1).sum := by
          rw [List.sum_map_add]
      _ = ((List.range (2 * m - 1)).map fun d => (cf m d).length).sum := by
          congr 1
          refine List.map_congr_left fun d hd => ?_
          have := List.length_pos_iff.2 (cf_ne_nil (List.mem_range.1 hd))
          omega
      _ = m * m := sum_len_cf m
  have hR : rR.1.length ≤ m * max 1 (2 * m - 2) := by
    rw [hrR]
    refine le_trans (mapM_length_le _ (fun _ => max 1 (2 * m - 2)) _ (fun h _ k' => ?_) _) ?_
    · have := xorL_length_le (M := 2 * m - 1) (ws := (rl m rd h).map fun d => rC.2.getD d 0) (by
        rw [List.length_map]
        exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])) k'
      rwa [show 2 * m - 1 - 1 = 2 * m - 2 by omega] at this
    rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    rw [hP, show rC.1.length = 0 by omega, show rR.1.length = 0 by simpa using hR]
    simp
  · obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    have hC' : rC.1.length = M * M := by
      have : (M + 1) * (M + 1) = M * M + (2 * (M + 1) - 1) := by
        rw [show 2 * (M + 1) - 1 = 2 * M + 1 by omega]; ring
      omega
    rw [hP, hC', Nat.add_sub_cancel]
    nlinarith [hR]


end FG

end YC

end Refined

end LinearQuerySynthesis
