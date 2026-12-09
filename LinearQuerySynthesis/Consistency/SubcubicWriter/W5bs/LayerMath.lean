import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.B3SubDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bq.PayMath
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0WF
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivKit

set_option autoImplicit false

/-!
# B3L: structural lemmas for `RecordTerminalBatch.layer`

* `layer_eq_flatMap`: unfolds `RecordTerminalBatch.layer` as `(List.range m).flatMap (fun k => one...)`.
* `flat_three_eq`: when `P 0, P 1, P 2` have length `W`, `flat W 3 P = P 0 ++ P 1 ++ P 2`.
* `data_length`: every field `RecordTerminalPort.data d a z b0 F A k j` has length `width a`.
* `heapAt_encFT_row`, `heapAt_encAT_row`: slices of `TabHeap` give `HeapAt` for each `F t` and `A t`.
* `payCode_reads`: every gate of `RecordTerminalPayload.code a Q B` reads only wires below
  `3 * width a + (code a Q B).length`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bs

open IBC IBC.LP SLC TwinRC RecordTerminalPayload RecordTerminalBatch RecordTerminalPort

theorem layer_eq_flatMap (a Q B base : ℕ) (P : ℕ → ℕ → List ℕ) :
    ∀ m : ℕ, layer a Q B base P m =
      (List.range m).flatMap fun k => one a Q B (base + k * cost a Q B) (P k)
  | 0 => rfl
  | m + 1 => by
    rw [layer, List.range_succ, List.flatMap_append, layer_eq_flatMap a Q B base P m]
    simp

theorem encGtL_flatMap {α : Type} (f : α → List Gt) :
    ∀ l : List α, encGtL (l.flatMap f) = l.flatMap fun x => encGtL (f x)
  | [] => rfl
  | x :: l => by
    simp only [List.flatMap_cons, encGtL, List.flatMap_append]
    congr 1
    exact encGtL_flatMap f l

theorem flat_three_eq (W : ℕ) (P : ℕ → List ℕ)
    (h0 : (P 0).length = W) (h1 : (P 1).length = W) (h2 : (P 2).length = W) :
    flat W 3 P = P 0 ++ P 1 ++ P 2 := by
  refine List.ext_getElem (by simp [flat, h0, h1, h2]; omega) fun i hi1 hi2 => ?_
  have hi : i < 3 * W := by simpa [flat] using hi1
  simp only [flat, List.getElem_ofFn]
  by_cases c0 : i < W
  · have hd : i / W = 0 := Nat.div_eq_of_lt c0
    have hm : i % W = i := Nat.mod_eq_of_lt c0
    rw [hd, hm, List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by simp [h0, h1]; omega),
      List.getElem_append_left (by omega)]
  · by_cases c1 : i < 2 * W
    · have hW : 0 < W := by omega
      have hd : i / W = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm : i % W = i - W := by
        have := Nat.div_add_mod i W
        rw [hd, mul_one] at this; omega
      rw [hd, hm, List.getD_eq_getElem _ _ (by omega),
        List.getElem_append_left (by simp [h0, h1]; omega),
        List.getElem_append_right (by omega)]
      simp [h0]
    · have hW : 0 < W := by omega
      have hd : i / W = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm : i % W = i - 2 * W := by
        have := Nat.div_add_mod i W
        rw [hd] at this; omega
      rw [hd, hm, List.getD_eq_getElem _ _ (by omega),
        List.getElem_append_right (by simp [h0, h1]; omega)]
      simp [h0, h1, show W + W = 2 * W by omega]

theorem data_length (d a z b0 : ℕ) (F A : ℕ → List ℕ) (k j : ℕ) :
    (data d a z b0 F A k j).length = width a := by
  unfold data
  split_ifs <;> simp [WiredScreen.resize_length]

theorem range'_eq_map (b0 W : ℕ) : List.range' b0 W = (List.range W).map fun l => b0 + l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem length_flatMap_range_const {f : ℕ → List ℕ} {w : ℕ} :
    ∀ n : ℕ, (∀ t < n, (f t).length = w) → ((List.range n).flatMap f).length = n * w
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      length_flatMap_range_const n (fun t ht => h t (by omega))]
    simp [h n (by omega)]; ring

theorem getD_flatMap_range_const {f : ℕ → List ℕ} {w : ℕ} :
    ∀ (n t j : ℕ), (∀ i < n, (f i).length = w) → t < n → j < w →
      ((List.range n).flatMap f).getD (t * w + j) 0 = (f t).getD j 0
  | 0, _, _, _, ht, _ => by omega
  | n + 1, t, j, h, ht, hj => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen := length_flatMap_range_const n (fun i hi => h i (by omega))
    by_cases htn : t < n
    · have hlt : t * w + j < ((List.range n).flatMap f).length := by
        rw [hlen]
        have : (t + 1) * w ≤ n * w := Nat.mul_le_mul_right w htn
        rw [Nat.add_mul, one_mul] at this; omega
      rw [List.getD_append _ _ _ _ hlt]
      exact getD_flatMap_range_const n t j (fun i hi => h i (by omega)) htn hj
    · have heq : t = n := by omega
      subst heq
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left]

theorem heapAt_slice_table {m : Mem} {base w n t : ℕ} {f : ℕ → List ℕ}
    (hH : HeapAt m base (encL ((List.range n).flatMap f)))
    (hlen : ∀ i < n, (f i).length = w) (ht : t < n) :
    HeapAt m (base + t * w) (encL (f t)) := by
  have htl := length_flatMap_range_const n hlen
  have hft : (f t).length = w := hlen t ht
  have h1 : base + n * w ≤ m.heap.length := by
    have := hH.1; simp only [encL, List.length_map, htl] at this; exact this
  have htw : (t + 1) * w ≤ n * w := Nat.mul_le_mul_right w ht
  rw [Nat.add_mul, one_mul] at htw
  refine ⟨by simp only [encL, List.length_map, hft]; omega, fun j hj => ?_⟩
  have hjw : j < w := by simpa [encL, hft] using hj
  have hjtot : t * w + j < (encL ((List.range n).flatMap f)).length := by
    simp only [encL, List.length_map, htl]; omega
  rw [Nat.add_assoc, hH.2 (t * w + j) hjtot]
  have g1 := getD_flatMap_range_const n t j hlen ht hjw
  simp only [encL, List.getD_eq_getElem?_getD, List.getElem?_map] at g1 ⊢
  rw [List.getElem?_eq_getElem (by rw [htl]; omega), List.getElem?_eq_getElem (by rw [hft]; omega)]
  simp only [Option.map_some, Option.getD_some]
  have g2 : ((List.range n).flatMap f)[t * w + j]'(by rw [htl]; omega) =
      (f t)[j]'(by rw [hft]; omega) := by
    rw [← List.getD_eq_getElem _ 0 (by rw [htl]; omega),
      ← List.getD_eq_getElem _ 0 (by rw [hft]; omega)]
    exact getD_flatMap_range_const n t j hlen ht hjw
  rw [g2]

theorem heapAt_encFT_row {m : Mem} {d aF wF aA wA t : ℕ} {F A : ℕ → List ℕ}
    (hT : TabHeap d F A aF wF aA wA m) (ht : t ≤ d) :
    HeapAt m (aF + t * wF) (encL (F t)) :=
  heapAt_slice_table hT.1 (fun i hi => hT.2.2.1 i (by omega)) (by omega)

theorem heapAt_encAT_row {m : Mem} {d aF wF aA wA t : ℕ} {F A : ℕ → List ℕ}
    (hT : TabHeap d F A aF wF aA wA m) (ht : t < d) :
    HeapAt m (aA + t * wA) (encL (A t)) :=
  heapAt_slice_table hT.2.1 hT.2.2.2 ht

theorem tabHeap_F_le {m : Mem} {d aF wF aA wA : ℕ} {F A : ℕ → List ℕ}
    (hT : TabHeap d F A aF wF aA wA m) : aF + (d + 1) * wF ≤ m.heap.length := by
  have h := hT.1.1
  rw [encFT, encL, List.length_map, length_flatMap_range_const (d + 1) (fun i hi => hT.2.2.1 i (by omega))] at h
  exact h

theorem tabHeap_A_le {m : Mem} {d aF wF aA wA : ℕ} {F A : ℕ → List ℕ}
    (hT : TabHeap d F A aF wF aA wA m) : aA + d * wA ≤ m.heap.length := by
  have h := hT.2.1.1
  rw [encAT, encL, List.length_map, length_flatMap_range_const d hT.2.2.2] at h
  exact h

theorem hmono_tabHeap (d : ℕ) (F A : ℕ → List ℕ) (aF wF aA wA : ℕ) :
    TW5.ZK.HMono (TabHeap d F A aF wF aA wA) := fun m m' h hp =>
  ⟨TW5.ZK.hmono_heapAt aF (encFT d F) m m' h.1 hp,
    TW5.ZK.hmono_heapAt aA (encAT d A) m m' h.2.1 hp, h.2.2.1, h.2.2.2⟩

theorem payCode_reads (a Q B : ℕ) :
    ∀ g ∈ RecordTerminalPayload.code a Q B,
      g.Reads (3 * width a + (RecordTerminalPayload.code a Q B).length) := by
  have hok : LetsOK [payload (width a) a Q B] 3 := W5bq.ok_payload a Q B
  have hwf : WWF 3 (letsProg 3 [payload (width a) a Q B]) := by
    have h1 := letsComp_spec [payload (width a) a Q B] id 3 3 (fun _ => 0) (fun _ => 0) hok
      (fun u hu => ⟨hu, rfl⟩)
    exact h1.1
  have hdrop := (GateTwin.wcirc_drop_WF (W5bq.width_pos a) hwf).1
  intro g hg
  have hsplit : RecordTerminalPayload.code a Q B =
      [.const 0, .const 1] ++ (RecordTerminalPayload.code a Q B).drop 2 := by
    simp [RecordTerminalPayload.code, wcirc]
  have hlen : (RecordTerminalPayload.code a Q B).length =
      2 + ((RecordTerminalPayload.code a Q B).drop 2).length := by
    conv_lhs => rw [hsplit]
    simp; omega
  rw [hsplit, List.mem_append] at hg
  rcases hg with hc | hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> trivial
  · rw [hlen, ← Nat.add_assoc]
    exact hdrop g hd

end W5bs

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
