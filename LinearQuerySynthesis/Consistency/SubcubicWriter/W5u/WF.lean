import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.Kit

set_option autoImplicit false

/-!
# The word compiler reads only earlier wires (copy of `G0WF.lean`)

`comp_WF`: structural (no semantic hypothesis), so that the relocation twins get their wire bounds.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

open SLC

theorem wwf_cons {n : ℕ} {ins : WIns} {is : List WIns} (h : WWF n (ins :: is)) :
    ins.Reads n ∧ WWF (n + 1) is := by
  refine ⟨h 0 (by simp), fun j hj => ?_⟩
  have := h (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem addSum_lt' : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), ∀ i ∈ addSum k as bs c, i < k + (addW k as bs c).length
  | k, a :: as, b :: bs, c, i, hi => by
    simp only [addSum, List.mem_cons] at hi
    simp only [addW, List.length_append, fullAdd, List.length_cons, List.length_nil]
    rcases hi with hi | hi
    · omega
    · have := addSum_lt' (k + 5) as bs (k + 4) i hi; omega
  | _, [], _, _, i, hi => by simp [addSum] at hi
  | _, _ :: _, [], _, i, hi => by simp [addSum] at hi

theorem below_append {k : ℕ} {a b : List ℕ} (ha : Below k a) (hb : Below k b) : Below k (a ++ b) := by
  intro i hi; rcases List.mem_append.1 hi with h | h; exacts [ha i h, hb i h]

theorem below_replicate {k z j : ℕ} (hz : z < k) : Below k (List.replicate j z) := by
  intro i hi; rw [List.eq_of_mem_replicate hi]; exact hz

theorem mulStep_wf {W z0 k : ℕ} {as acc : List ℕ} {j b : ℕ} (has : as.length = W) (hacc : acc.length = W)
    (hj : j ≤ W) (hak : Below k as) (hacck : Below k acc) (hb : b < k) (hz : z0 < k) :
    WF k (mulStep W z0 as k acc j b).1 ∧
      Below (k + (mulStep W z0 as k acc j b).1.length) (mulStep W z0 as k acc j b).2 ∧
      (mulStep W z0 as k acc j b).2.length = W := by
  have hl : (List.replicate j z0 ++ List.range' k (W - j)).length = acc.length := by simp [hacc]; omega
  have hand : (andG b (as.take (W - j))).length = W - j := by simp [andG_length, has]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mulStep]
    refine WF_append (andG_WF (fun i hi => hak i (List.mem_of_mem_take hi)) hb) ?_
    rw [hand]
    exact addW_WF _ _ _ _ (hacck.mono (by omega))
      (below_append (below_replicate (by omega)) (below_range' k (W - j))) (by omega)
  · intro i hi
    simp only [mulStep] at hi ⊢
    have := addSum_lt' (k + (W - j)) acc (List.replicate j z0 ++ List.range' k (W - j)) z0 i hi
    rw [List.length_append, hand]; omega
  · simp only [mulStep]; rw [addSum_length _ _ _ _ hl.symm, hacc]

theorem mulAux_wf {W z0 : ℕ} {as : List ℕ} (has : as.length = W) : ∀ (bs : List ℕ) (k : ℕ) (acc : List ℕ) (j : ℕ),
    acc.length = W → j + bs.length ≤ W → Below k as → Below k bs → Below k acc → z0 < k →
    WF k (mulAux W z0 as k acc j bs).1 ∧
      Below (k + (mulAux W z0 as k acc j bs).1.length) (mulAux W z0 as k acc j bs).2 ∧
      (mulAux W z0 as k acc j bs).2.length = W
  | [], k, acc, j, hacc, _, _, _, hacck, _ => by
    simp only [mulAux, List.length_nil, Nat.add_zero]
    exact ⟨fun j hj => absurd hj (by simp), hacck, hacc⟩
  | b :: bs, k, acc, j, hacc, hj, hak, hbk, hacck, hz => by
    obtain ⟨w1, b1, l1⟩ := mulStep_wf (j := j) (b := b) has hacc (by simp at hj; omega) hak hacck
      (hbk b (by simp)) hz
    obtain ⟨w2, b2, l2⟩ := mulAux_wf has bs (k + (mulStep W z0 as k acc j b).1.length)
      (mulStep W z0 as k acc j b).2 (j + 1) l1
      (by simp at hj; omega) (hak.mono (Nat.le_add_right _ _))
      (fun i hi => lt_of_lt_of_le (hbk i (by simp [hi])) (Nat.le_add_right _ _)) b1
      (lt_of_lt_of_le hz (Nat.le_add_right _ _))
    simp only [mulAux]
    refine ⟨WF_append w1 w2, ?_, l2⟩
    rw [List.length_append, ← Nat.add_assoc]; exact b2

theorem compIns_wf {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} (hW : 1 ≤ W) (hz0 : z0 < k) (hz1 : z1 < k)
    (hR : ∀ i < n, Below k (R i)) (hRl : ∀ i, (R i).length = W) {ins : WIns} (hins : ins.Reads n) :
    WF k (compIns W z0 z1 k R ins).1 ∧
      Below (k + (compIns W z0 z1 k R ins).1.length) (compIns W z0 z1 k R ins).2 := by
  cases ins with
  | cst c =>
    refine ⟨natG_WF k W _, ?_⟩
    simp only [compIns, natG_length]; exact below_range' k W
  | add i j =>
    obtain ⟨hi, hj⟩ := hins
    exact ⟨addW_WF _ _ _ _ (hR i hi) (hR j hj) hz0, fun t ht => addSum_lt' _ _ _ _ t ht⟩
  | sub i j =>
    obtain ⟨hi, hj⟩ := hins
    exact ⟨subG_WF (hR i hi) (hR j hj) hz1, subOut_below (by rw [hRl, hRl])⟩
  | mul i j =>
    obtain ⟨hi, hj⟩ := hins
    obtain ⟨w, b, -⟩ := mulAux_wf (z0 := z0) (hRl i) (R j) k (List.replicate W z0) 0 (by simp)
      (by rw [hRl]; omega) (hR i hi) (hR j hj) (below_replicate hz0) hz0
    exact ⟨w, b⟩
  | sar i c =>
    have hi : i < n := hins
    refine ⟨fun j hj => absurd hj (by simp [compIns]), ?_⟩
    simp only [compIns, List.length_nil, Nat.add_zero]
    exact sarW_below (by intro h; have := hRl i; rw [h] at this; simp at this; omega) (hR i hi) c

theorem compIns_len {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hRl : ∀ i, (R i).length = W) (ins : WIns) :
    (compIns W z0 z1 k R ins).2.length = W :=
  (Refined.LX.lcompIns_len (z0 := z0) (z1 := z1) (k := k) hRl (.w ins)).2

/-- **The word compiler reads only earlier wires**, and its register words lie among the wires. -/
theorem comp_WF {W z0 z1 : ℕ} (hW : 1 ≤ W) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    WWF n prog → z0 < k → z1 < k → (∀ i < n, Below k (R i)) → (∀ i, (R i).length = W) →
    WF k (SLC.comp W z0 z1 k R n prog).1 ∧
      ∀ j < n + prog.length, Below (k + (SLC.comp W z0 z1 k R n prog).1.length) ((SLC.comp W z0 z1 k R n prog).2 j)
  | [], k, R, n, _, _, _, hR, _ => ⟨fun j hj => absurd hj (by simp [SLC.comp]),
      fun j hj => by simpa [SLC.comp] using hR j (by simpa using hj)⟩
  | ins :: is, k, R, n, hw, hz0, hz1, hR, hRl => by
    obtain ⟨hr, hw'⟩ := wwf_cons hw
    obtain ⟨w1, b1⟩ := compIns_wf hW hz0 hz1 hR hRl hr
    set c := compIns W z0 z1 k R ins
    have hR' : ∀ i < n + 1, Below (k + c.1.length) (Function.update R n c.2 i) := by
      intro i hi
      by_cases h : i = n
      · subst h; simpa using b1
      · rw [Function.update_of_ne h]; exact (hR i (by omega)).mono (by omega)
    have hRl' : ∀ i, (Function.update R n c.2 i).length = W := by
      intro i
      by_cases h : i = n
      · subst h; simpa using compIns_len hRl ins
      · rw [Function.update_of_ne h]; exact hRl i
    obtain ⟨w2, b2⟩ := comp_WF hW is (k + c.1.length) _ (n + 1) hw' (lt_of_lt_of_le hz0 (Nat.le_add_right _ _))
      (lt_of_lt_of_le hz1 (Nat.le_add_right _ _)) hR' hRl'
    simp only [SLC.comp]
    refine ⟨WF_append w1 w2, fun j hj => ?_⟩
    rw [List.length_append, ← Nat.add_assoc]
    exact b2 j (by simp at hj; omega)

/-- The gates of the canonical circuit after its two constants, and its register words. -/
theorem wcirc_drop_WF {W n : ℕ} (hW : 1 ≤ W) {prog : List WIns} (hwf : WWF n prog) :
    (∀ g ∈ (wcirc W n prog).drop 2, g.Reads (n * W + 2 + ((wcirc W n prog).drop 2).length)) ∧
      ∀ j < n + prog.length, ∀ t ∈ wout W n prog j, t < n * W + 2 + ((wcirc W n prog).drop 2).length := by
  have hin : ∀ i < n, Below (n * W + 2) (inWords W i) := by
    intro i hi t ht
    rw [inWords, List.mem_range'_1] at ht
    have : (i + 1) * W ≤ n * W := Nat.mul_le_mul_right _ hi
    nlinarith
  obtain ⟨w, b⟩ := comp_WF (z0 := n * W) (z1 := n * W + 1) hW prog (n * W + 2) (inWords W) n hwf (by omega)
    (by omega) hin (fun i => by simp [inWords])
  have hd : (wcirc W n prog).drop 2 = (SLC.comp W (n * W) (n * W + 1) (n * W + 2) (inWords W) n prog).1 := by
    simp [wcirc]
  rw [hd]
  refine ⟨fun g hg => ?_, fun j hj t ht => b j hj t ht⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have := w i hi
  cases h : (SLC.comp W (n * W) (n * W + 1) (n * W + 2) (inWords W) n prog).1[i] with
  | const _ => trivial
  | not a => rw [h] at this; simp only [Gt.Reads] at this ⊢; omega
  | and a b => rw [h] at this; simp only [Gt.Reads] at this ⊢; omega
  | xor a b => rw [h] at this; simp only [Gt.Reads] at this ⊢; omega

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
