/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.DecoderGF

/-!
# Erasure labels from the binary-grid decoder (Appendix H.3)

The encoders erase the saved visit index with the uniform state over the distinct visited labels,
padded by dummy labels when a visit is repeated. From a decoded multiset `μ` of local eliminated
indices, `erasureLabels k d μ` lists the global labels `k + i` of the distinct indices `i ∈ μ` in
increasing order (`elim(i) = k + i` for `i : Fin s`), followed by the first `|μ| - |supp μ|` dummy
labels `d, d + 1, …`.

* `length_erasureLabels`: the list has exactly `|μ|` entries (a repeated visit is not erased twice;
  its places are taken by dummies), and `nodup_erasureLabels`: they are distinct when `k + s ≤ d`.
* `mem_erasureLabels`: the entries are the visited global labels and the first dummies.
* `erasureAt`: the labels at a frequency, with the sign convention of the two encoders (the input
  encoder decodes `-w`, the output encoder `w`), and the default `none` at invalid addresses
  (`erasureAt_eq_some_iff`).
-/

namespace LinearQuerySynthesis

namespace Refined

variable {s : ℕ}

/-- The erasure labels of a decoded multiset: the distinct visited labels `k + i` in increasing
order, then `|μ| - |supp μ|` dummy labels from `d` on. -/
def erasureLabels (k d : ℕ) (μ : Multiset (Fin s)) : List ℕ :=
  List.map (fun i : Fin s => k + i.val) (μ.toFinset.sort (· ≤ ·)) ++
    List.map (fun t => d + t) (List.range (Multiset.card μ - μ.toFinset.card))

theorem length_erasureLabels (k d : ℕ) (μ : Multiset (Fin s)) :
    (erasureLabels k d μ).length = Multiset.card μ := by
  have := Multiset.toFinset_card_le μ
  simp only [erasureLabels, List.length_append, List.length_map, Finset.length_sort,
    List.length_range]
  omega

theorem mem_erasureLabels (k d : ℕ) (μ : Multiset (Fin s)) (x : ℕ) :
    x ∈ erasureLabels k d μ ↔
      (∃ i ∈ μ, x = k + (i : ℕ)) ∨ (d ≤ x ∧ x < d + (Multiset.card μ - μ.toFinset.card)) := by
  simp only [erasureLabels, List.mem_append, List.mem_map, Finset.mem_sort, Multiset.mem_toFinset,
    List.mem_range]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨x - d, by omega, by omega⟩

theorem nodup_erasureLabels {k d : ℕ} (h : k + s ≤ d) (μ : Multiset (Fin s)) :
    (erasureLabels k d μ).Nodup := by
  unfold erasureLabels
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.sort_nodup _ _).map fun i j hij => Fin.ext (by simpa using hij)
  · exact (List.nodup_range).map fun a b hab => by simpa using hab
  · intro a ha b hb
    simp only [List.mem_map, Finset.mem_sort, Multiset.mem_toFinset, List.mem_range] at ha hb
    obtain ⟨i, -, rfl⟩ := ha
    obtain ⟨t, -, rfl⟩ := hb
    have := i.isLt
    omega

/-- The erasure labels at a frequency: decode `-w` for the input encoder (`neg = true`) and `w`
for the output encoder; `none` at an invalid address. -/
def erasureAt (n s L k d : ℕ) (neg : Bool) (w : BGrid L (fieldDeg n)) : Option (List ℕ) :=
  (gridDecode n s L (if neg then -w else w)).map (erasureLabels k d)

/-- **The sign conventions.** With conjugated phases the frequency is negated before decoding. -/
theorem gridDecode_neg_eq_some_iff {n L : ℕ} (hs : s < 2 ^ fieldDeg n) {w : BGrid L (fieldDeg n)}
    {μ : Multiset (Fin s)} :
    gridDecode n s L (-w) = some μ ↔ Multiset.card μ ≤ L ∧ -gridFreq n s L μ = w := by
  rw [gridDecode_eq_some_iff hs]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2, neg_neg]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [← h2, neg_neg]⟩

theorem erasureAt_eq_some_iff {n L k d : ℕ} (hs : s < 2 ^ fieldDeg n) (neg : Bool)
    {w : BGrid L (fieldDeg n)} {l : List ℕ} :
    erasureAt n s L k d neg w = some l ↔
      ∃ μ : Multiset (Fin s), Multiset.card μ ≤ L ∧
        (if neg then -gridFreq n s L μ else gridFreq n s L μ) = w ∧ l = erasureLabels k d μ := by
  unfold erasureAt
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    cases neg
    · obtain ⟨h1, h2⟩ := (gridDecode_eq_some_iff hs).1 (by simpa using hμ)
      exact ⟨μ, h1, by simpa using h2, rfl⟩
    · obtain ⟨h1, h2⟩ := (gridDecode_neg_eq_some_iff hs).1 (by simpa using hμ)
      exact ⟨μ, h1, by simpa using h2, rfl⟩
  · rintro ⟨μ, h1, h2, rfl⟩
    refine ⟨μ, ?_, rfl⟩
    cases neg
    · simpa using (gridDecode_eq_some_iff hs).2 ⟨h1, by simpa using h2⟩
    · simpa using (gridDecode_neg_eq_some_iff hs).2 ⟨h1, by simpa using h2⟩

end Refined

end LinearQuerySynthesis
