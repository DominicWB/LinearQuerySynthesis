import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.G1dSub

set_option autoImplicit false

/-! Supporting definitions and lemmas (`enum_inl_val`, `enum_inr_val`, `enum_fin_val`, `num_valSlot`, `reset_enum_val`, `finRange_flatMap_range'`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

/-! ## Enumeration of sums and products -/

theorem enum_inl_val {α β : Type} [Enum α] [Enum β] (a : α) :
    ((Enum.equiv (Sum.inl a : α ⊕ β) : Fin (Enum.card (α ⊕ β))) : ℕ) = (Enum.equiv a : ℕ) := rfl

theorem enum_inr_val {α β : Type} [Enum α] [Enum β] (b : β) :
    ((Enum.equiv (Sum.inr b : α ⊕ β) : Fin (Enum.card (α ⊕ β))) : ℕ) = Enum.card α + (Enum.equiv b : ℕ) := rfl

theorem enum_fin_val {n : ℕ} (a : Fin n) : ((Enum.equiv a : Fin (Enum.card (Fin n))) : ℕ) = a := rfl

/-- The wire of a value slot of the state (`RecordRoot.valSlot`). -/
theorem num_valSlot {d W e : ℕ} (i j : Fin d) (k : Fin 2) (l : ℕ) (h : l < e + 4) :
    num (valSlot (W := W) (e := e) i j k ⟨l, h⟩) =
      2 + (W + (W + (((l + (e + 4) * k) + (2 * (e + 4)) * j) + (d * (2 * (e + 4))) * i))) := rfl

/-- The index of a word of the reset (`WiredScreenReset.enum`). -/
theorem reset_enum_val {d : ℕ} (i j : Fin d) (k : Fin 2) :
    ((WiredScreenReset.enum d (i, j, k) : Fin _) : ℕ) = ((k : ℕ) + 2 * j) + (d * 2) * i := rfl

/-! ## Consecutive blocks -/

theorem finRange_flatMap_range' : ∀ (n c s : ℕ) (f : Fin n → List ℕ),
    (∀ i : Fin n, f i = List.range' (s + c * i) c) → (List.finRange n).flatMap f = List.range' s (n * c)
  | 0, _, _, _, _ => by simp
  | n + 1, c, s, f, hf => by
    have h0 : f 0 = List.range' s c := by rw [hf 0]; simp
    have ih := finRange_flatMap_range' n c (s + c) (fun i => f i.succ) (fun i => by
      rw [hf i.succ, Fin.val_succ]; congr 1; ring)
    calc (List.finRange (n + 1)).flatMap f = f 0 ++ (List.finRange n).flatMap (fun i => f i.succ) := by
          rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      _ = List.range' s c ++ List.range' (s + c) (n * c) := by rw [h0, ih]
      _ = List.range' s ((n + 1) * c) := by rw [List.range'_append_1, show c + n * c = (n + 1) * c by ring]

theorem range'_map_add (s c : ℕ) : (List.range' 0 c).map (fun t => s + t) = List.range' s c := by
  rw [List.map_add_range', Nat.add_zero]

/-- An array of pin words whose word `(i, j, k)` is block `k + 2 j + 2 d i` of width `c` from `s`. -/
theorem encAP_blocks {d : ℕ} (P : ArrayPins d) (s c : ℕ)
    (hP : ∀ i j k, P i j k = List.range' (s + c * ((k : ℕ) + 2 * (j : ℕ) + 2 * d * (i : ℕ))) c) :
    encAP P = encL (List.range' s (2 * d * d * c)) := by
  have hN : ((List.finRange d).flatMap fun i => (List.finRange d).flatMap fun j =>
      (List.finRange 2).flatMap fun k => P i j k) = List.range' s (2 * d * d * c) := by
    rw [show 2 * d * d * c = d * (2 * d * c) by ring]
    refine finRange_flatMap_range' d (2 * d * c) s _ (fun i => ?_)
    rw [show 2 * d * c = d * (2 * c) by ring]
    refine finRange_flatMap_range' d (2 * c) (s + d * (2 * c) * i) _ (fun j => ?_)
    refine finRange_flatMap_range' 2 c (s + d * (2 * c) * i + 2 * c * j) _ (fun k => ?_)
    rw [hP]; congr 1; ring
  rw [← hN]
  unfold encAP
  simp only [encL, List.map_flatMap]

/-! ## Statements of `G1dIface` and `G1dSub` -/

/-- Proves `regW_eq_pf` (explicit range formula for `H.regW`). -/
theorem regW_eq_pf {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    H.regW = (List.range H.W).map fun t => 2 + H.W + t := by
  show WiredScreen.wordPins H.W (idx (@reg H.d H.W H.e)) = _
  rw [WiredScreen.wordPins, List.range_eq_range']
  refine List.map_congr_left (fun t ht => ?_)
  have h : t < H.W := by simpa using (List.mem_range'_1.mp ht).2
  simp only [idx, dite_eq_left h, num]
  rw [enum_inr_val, enum_inr_val, enum_inl_val, enum_fin_val, Enum.card_bool, Enum.card_fin]
  have e : ((⟨t, h⟩ : Fin H.W) : ℕ) = t := rfl
  omega

/-- Proves `matrix_encAP_pf` (explicit range encoding of `RecordRoot.matrix`). -/
theorem matrix_encAP_pf (d W e : ℕ) :
    encAP (RecordRoot.matrix d W e) = encL (List.range' (2 + 2 * W) (2 * d * d * (e + 4))) := by
  refine encAP_blocks _ _ _ (fun i j k => ?_)
  show WiredScreen.wordPins (e + 4) (idx (valSlot (W := W) (e := e) i j k)) = _
  rw [WiredScreen.wordPins]
  conv_rhs => rw [← range'_map_add]
  refine List.map_congr_left (fun l hl => ?_)
  have h : l < e + 4 := by simpa using (List.mem_range'_1.mp hl).2
  simp only [idx, dite_eq_left h]
  rw [num_valSlot i j k l h]
  ring

/-- Proves `guardOut_eq_pf` (explicit range encoding of `WiredScreenGuard.out`). -/
theorem guardOut_eq_pf (base w e d : ℕ) (P : ArrayPins d) :
    encAP (WiredScreenGuard.out base w e P) =
      encL (List.range' (WiredScreenGuard.live base w e P + 1) (2 * d * d * (e + 4))) := by
  refine encAP_blocks _ _ _ (fun i j k => ?_)
  show WiredScreen.wordPins (e + 4) (fun t => WiredScreenGuard.live base w e P + 1 +
    (WiredScreenReset.enum d (i, j, k)).val * (e + 4) + t) = _
  rw [WiredScreen.wordPins]
  conv_rhs => rw [← range'_map_add]
  refine List.map_congr_left (fun l _ => ?_)
  rw [reset_enum_val]
  ring

/-- Matches `SubcubicFile.G6.lit_le` (`W5w/G6FrontA.lean:131`). -/
theorem lit_le_pf {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    6 * power H.C i + WiredScreen.gramE (H.C.testBits i) (power H.C i) ≤ frontLit H := le_rfl

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

