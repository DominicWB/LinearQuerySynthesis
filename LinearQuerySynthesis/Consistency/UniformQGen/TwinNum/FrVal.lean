import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.PrmVal
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IDefs

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`subList_map_num`: the numbers of the elements with `p`, in the order of the enumeration, are the
indices `t` with `q t` when `p x ↔ q (num x)`. For the output port the tested encoder wires are the
index (`< K₁`), the degree flags and everything after the output index; for the input port, all but
the index.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

open Elem Elem.GenQ NatW PrepGW Bin IBC.LP

theorem finRange_val (m : ℕ) : (List.finRange m).map Fin.val = List.range m :=
  List.ext_getElem (by simp) (fun i h1 h2 => by simp)

theorem subList_map_num {X : Type*} [Enum X] (p : X → Prop) [DecidablePred p] (q : ℕ → Prop)
    [DecidablePred q] (h : ∀ x, p x ↔ q (num x)) :
    (Explicit.subList p).map num = (List.range (Enum.card X)).filter (fun t => decide (q t)) := by
  unfold Explicit.subList Enum.labels
  rw [List.filter_map, List.map_map, ← finRange_val, List.filter_map]
  have e1 : ((fun x => decide (p x)) ∘ ⇑Enum.equiv.symm) = (fun t => decide (q t)) ∘ (Fin.val) := by
    funext i
    simp only [Function.comp_apply, decide_eq_decide]
    rw [h]
    simp [num]
  have e2 : (num ∘ ⇑Enum.equiv.symm : Fin (Enum.card X) → ℕ) = Fin.val := by
    funext i
    simp [num]
  rw [e1, e2]

/-- A range cut into the pieces `[0, a)`, `[b, c)`, `[d, e)`. -/
theorem range_filter3 (a b c d e : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) :
    (List.range e).filter (fun t => decide (t < a ∨ (b ≤ t ∧ t < c) ∨ d ≤ t)) =
      List.range a ++ ((List.range (c - b)).map (fun u => b + u) ++
        (List.range (e - d)).map (fun u => d + u)) := by
  have he : e = a + ((b - a) + ((c - b) + ((d - c) + (e - d)))) := by omega
  conv_lhs => rw [he]
  simp only [List.range_add, List.filter_append, List.map_append, List.map_map]
  have f1 : (List.range a).filter (fun t => decide (t < a ∨ (b ≤ t ∧ t < c) ∨ d ≤ t)) = List.range a :=
    List.filter_eq_self.2 (fun t ht => by simp at ht; simp [ht])
  rw [f1]
  have f2 : ((List.range (b - a)).map (fun x => a + x)).filter
      (fun t => decide (t < a ∨ (b ≤ t ∧ t < c) ∨ d ≤ t)) = [] :=
    List.filter_eq_nil_iff.2 (fun t ht => by simp at ht; obtain ⟨x, hx, rfl⟩ := ht; simp; omega)
  have f3 : ((List.range (c - b)).map (fun x => a + (b - a + x))).filter
      (fun t => decide (t < a ∨ (b ≤ t ∧ t < c) ∨ d ≤ t)) = (List.range (c - b)).map (fun u => b + u) := by
    rw [List.filter_eq_self.2 (fun t ht => by simp at ht; obtain ⟨x, hx, rfl⟩ := ht; simp; omega)]
    exact List.map_congr_left (fun x _ => by omega)
  have f4 : ((List.range (d - c)).map (fun x => a + (b - a + (c - b + x)))).filter
      (fun t => decide (t < a ∨ (b ≤ t ∧ t < c) ∨ d ≤ t)) = [] :=
    List.filter_eq_nil_iff.2 (fun t ht => by simp at ht; obtain ⟨x, hx, rfl⟩ := ht; simp; omega)
  have f5 : ((List.range (e - d)).map (fun x => a + (b - a + (c - b + (d - c + x))))).filter
      (fun t => decide (t < a ∨ (b ≤ t ∧ t < c) ∨ d ≤ t)) = (List.range (e - d)).map (fun u => d + u) := by
    rw [List.filter_eq_self.2 (fun t ht => by simp at ht; obtain ⟨x, hx, rfl⟩ := ht; simp; omega)]
    exact List.map_congr_left (fun x _ => by omega)
  simp only [Function.comp_def] at f2 f3 f4 f5 ⊢
  rw [f2, f3, f4, f5]
  simp

variable (K₁ q Kh r β L nR mb : ℕ)

theorem frOut_iff (x : EWX K₁ q Kh r β L nR mb) : frOutX K₁ q Kh r β L nR mb x = false ↔
    (num x < K₁ ∨ (K₁ + (estar L + nR * eSF L) ≤ num x ∧ num x < K₁ + (estar L + nR * eSF L) + mb) ∨
      K₁ + (estar L + nR * eSF L) + mb + K₁ ≤ num x) := by
  rcases x with k | ((((g | (m | k)) | z) | w))
  · simp [frOutX]
  · have := num_lt g
    rw [card_GW] at this
    simp only [frOutX, num_inl, num_inr, Enum.card_fin, Bool.true_eq_false, false_iff]
    omega
  · have := num_lt m
    simp only [frOutX, num_inl, num_inr, Enum.card_fin, card_GW, num_fin, true_iff]
    omega
  · have := num_lt k
    simp only [frOutX, num_inl, num_inr, Enum.card_fin, Enum.card_sum, card_sigma, num_fin,
      Bool.true_eq_false, false_iff]
    omega
  · simp only [frOutX, num_inl, num_inr, Enum.card_fin, Enum.card_sum, card_sigma, true_iff]
    omega
  · simp only [frOutX, num_inr, Enum.card_fin, Enum.card_sum, card_sigma, true_iff]
    omega

theorem frIn_iff (x : EWX K₁ q Kh r β L nR mb) : frInX K₁ q Kh r β L nR mb x = false ↔ K₁ ≤ num x := by
  rcases x with k | y
  · have := num_lt k
    simp only [frInX, num_inl, num_fin, Bool.true_eq_false, false_iff, Enum.card_fin] at this ⊢
    omega
  · simp only [frInX, num_inr, Enum.card_fin, true_iff]
    omega

variable (n p : ℕ)

/-- **The tested wires of the output port.** -/
theorem frOutT_eq : frOutT n p = encL (List.range (Prm.K₁ n p) ++
    ((List.range (Prm.K₁ n p)).map (fun u => Prm.K₁ n p + gWN n p + u) ++
      (List.range (ewxN n p - (3 * Prm.K₁ n p + gWN n p))).map (fun u => 3 * Prm.K₁ n p + gWN n p + u))) := by
  unfold frOutT
  rw [subList_map_num _ (fun t => t < Prm.K₁ n p ∨ (Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n *
      eSF (Prm.L n p)) ≤ t ∧ t < Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p)) +
      Prm.K₁ n p) ∨ Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p)) + Prm.K₁ n p +
      Prm.K₁ n p ≤ t)
    (frOut_iff (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)), card_EWXE]
  have h1 : ewxN n p = 3 * Prm.K₁ n p + gWN n p + (ewxN n p - (3 * Prm.K₁ n p + gWN n p)) := by
    simp only [ewxN, ewxF, gWN]; omega
  rw [range_filter3 _ _ _ _ _ (by omega) (by omega) (by omega) (by rw [h1]; simp only [gWN]; omega)]
  have e1 : Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p)) + Prm.K₁ n p -
      (Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p))) = Prm.K₁ n p := by omega
  have e2 : Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p)) + Prm.K₁ n p + Prm.K₁ n p =
      3 * Prm.K₁ n p + gWN n p := by simp only [gWN]; omega
  have e3 : Prm.K₁ n p + (estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p)) = Prm.K₁ n p + gWN n p := rfl
  rw [e1, e2, e3]

/-- **The tested wires of the input port.** -/
theorem frInT_eq : frInT n p = encL ((List.range (ewxN n p - Prm.K₁ n p)).map (fun u => Prm.K₁ n p + u)) := by
  unfold frInT
  rw [subList_map_num _ (fun t => t < 0 ∨ (Prm.K₁ n p ≤ t ∧ t < Prm.K₁ n p) ∨ Prm.K₁ n p ≤ t)
    (fun x => by rw [frIn_iff]; omega), card_EWXE]
  have h1 : Prm.K₁ n p ≤ ewxN n p := by simp only [ewxN, ewxF]; omega
  rw [range_filter3 0 (Prm.K₁ n p) (Prm.K₁ n p) (Prm.K₁ n p) _ (by omega) le_rfl le_rfl h1]
  simp

end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis
