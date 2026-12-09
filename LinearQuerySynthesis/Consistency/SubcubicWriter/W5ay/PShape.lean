import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.TopDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.Pure
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ad.HLay

set_option autoImplicit false

/-! # Closed forms of the ports and of the chosen array of the level front -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PortW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

/-! ## Lists -/

theorem getD_app_right {α : Type} (l l' : List α) (j : ℕ) (x : α) :
    (l ++ l').getD (l.length + j) x = l'.getD j x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD]

theorem getD_app_left {α : Type} (l l' : List α) (j : ℕ) (x : α) (h : j < l.length) :
    (l ++ l').getD j x = l.getD j x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_app_right' {α : Type} (l l' : List α) (k j : ℕ) (x : α) (h : k = l.length + j) :
    (l ++ l').getD k x = l'.getD j x := by
  subst h; exact getD_app_right l l' j x

theorem getD_map_range (f : ℕ → ℕ) (n j : ℕ) (h : j < n) : ((List.range n).map f).getD j 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]

theorem getD_map_range' (f : ℕ → ℕ) (n j : ℕ) :
    ((List.range' 0 n).map f).getD j 0 = if j < n then f j else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range']; simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

/-! ## Enumerated slots -/

theorem num_symm {d W e : ℕ} (j : Fin (cap d W e)) : num (Enum.equiv.symm j : Slot d W e) = j := by
  simp [num]

/-- A slot list is the map of any function that agrees with it on the slot numbers. -/
theorem slots_eq_map {d W e : ℕ} (f : Slot d W e → ℕ) (G : ℕ → ℕ) (h : ∀ s, f s = G (num s)) :
    slots f = (List.range (cap d W e)).map G := by
  unfold slots
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, h, num_symm]

theorem num_z (d W e : ℕ) : num (z d W e) = 0 := rfl

theorem num_o (d W e : ℕ) : num (o d W e) = 1 := rfl

theorem num_tag {d W e : ℕ} (j : Fin W) : num (tag (d := d) (W := W) (e := e) j) = 2 + j := by
  simp only [num]
  rw [enum_inr_val, enum_inl_val, enum_fin_val, Enum.card_bool]

theorem num_reg {d W e : ℕ} (j : Fin W) : num (reg (d := d) (W := W) (e := e) j) = 2 + (W + j) := by
  simp only [num]
  rw [enum_inr_val, enum_inr_val, enum_inl_val, enum_fin_val, Enum.card_bool, Enum.card_fin]

/-- The reset words read at bit `l` (as the twin writes them). -/
def fcVals (d e b live : ℕ) : List ℕ :=
  (List.range (d * (d * 2))).flatMap fun q => (List.range (e + 4)).map fun l =>
    if l < b + 4 then live + 1 + q * (b + 4) + l else 0

/-- **The child state pins as the twin writes them.** -/
def fcList (d W e b live zp op : ℕ) (t r : List ℕ) : List ℕ :=
  [zp, op] ++ (List.range W).map (fun j => t.getD j 0) ++ (List.range W).map (fun j => r.getD j 0) ++
    fcVals d e b live

theorem fcVals_length (d e b live : ℕ) : (fcVals d e b live).length = d * (d * 2) * (e + 4) :=
  flatMap_range_length' _ (e + 4) _ (fun _ _ => by simp)

theorem fcList_length (d W e b live zp op : ℕ) (t r : List ℕ) :
    (fcList d W e b live zp op t r).length = cap d W e := by
  rw [length_formula]; simp only [fcList, List.length_append, fcVals_length, List.length_map,
    List.length_range, List.length_cons, List.length_nil]; ring

/-- **The child state pins** in closed form. -/
theorem fc_formula (d W e b live zp op : ℕ) (t r : List ℕ) :
    slots (plug (d := d) (W := W) (e := e) zp op t r (WiredScreenReset.out (live + 1) b)) =
      fcList d W e b live zp op t r := by
  rw [slots_eq_map _ (fun s => (fcList d W e b live zp op t r).getD s 0)]
  · apply List.ext_getElem (by simp [fcList_length])
    intro j h1 h2
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h2]
  intro s
  have hA : ([zp, op] ++ (List.range W).map (fun j => t.getD j 0)).length = 2 + W := by simp; omega
  have hB : ([zp, op] ++ (List.range W).map (fun j => t.getD j 0) ++
      (List.range W).map (fun j => r.getD j 0)).length = 2 + (W + W) := by simp; omega
  rcases s with bb | j | j | ⟨i, j, k, l⟩
  · cases bb <;> rfl
  · show t.getD j 0 = _
    have hj := j.isLt
    rw [num_tag, fcList, getD_app_left _ _ _ _ (by rw [hB]; omega), getD_app_left _ _ _ _ (by rw [hA]; omega),
      getD_app_right' [zp, op] _ (2 + j) j 0 (by simp), getD_map_range _ _ _ hj]
  · show r.getD j 0 = _
    have hj := j.isLt
    rw [num_reg, fcList, getD_app_left _ _ _ _ (by rw [hB]; omega),
      getD_app_right' _ _ (2 + (W + j)) j 0 (by rw [hA]; omega), getD_map_range _ _ _ hj]
  · show ((WiredScreenReset.out (d := d) (live + 1) b) i j k).getD l 0 = _
    have hl := l.isLt
    rw [num_valSlot i j k l hl, fcList]
    have hq : (i : ℕ) * (d * 2) + ((j : ℕ) * 2 + k) < d * (d * 2) := by
      rw [← enum_val]; exact (WiredArrayCap.enum d (i, j, k)).isLt
    rw [getD_app_right' _ _ _ ((((i : ℕ) * (d * 2) + ((j : ℕ) * 2 + k)) * (e + 4) + l)) 0 (by rw [hB]; ring),
      fcVals, flatMap_range_getD' _ (e + 4) 0 (d * (d * 2)) (fun _ _ => by simp) _ _ hq hl,
      getD_map_range _ _ _ hl]
    simp only [WiredScreenReset.out, WiredScreen.wordPins]
    rw [getD_map_range', reset_enum_val]
    split_ifs <;> first | rfl | ring

/-! ## The chosen array -/

/-- **The chosen words** are a window of the selector's pins, in `encAP` order. -/
theorem chosen_formula (d K W : ℕ) (pins : List ℕ) :
    encAP (WiredScreenCandidate.wordSlice K W (d := d) pins) =
      RowsTwin.encWords (d * (d * 2)) (fun q => (List.range W).map (fun t => pins.getD (1 + K + q * W + t) 0)) := by
  rw [encAP_words]
  unfold RowsTwin.encWords
  congr 1
  refine List.flatMap_congr (fun q hq => ?_)
  have hq' : q < WiredArrayCap.N d := List.mem_range.mp hq
  obtain ⟨⟨i, j, k⟩, hx⟩ : ∃ x, WiredArrayCap.enum d x = ⟨q, hq'⟩ :=
    ⟨(WiredArrayCap.enum d).symm ⟨q, hq'⟩, by simp⟩
  have hv : q = (i : ℕ) * (d * 2) + ((j : ℕ) * 2 + k) := by
    rw [← enum_val, hx]
  subst hv
  rw [apWord_at]
  simp only [WiredScreenCandidate.wordSlice, WiredScreen.wordPins, WiredScreenCandidate.componentIndex,
    ← List.range_eq_range']
  refine List.map_congr_left (fun t _ => ?_)
  congr 2
  ring

/-! ## The winner word -/

theorem winner_loop (K : ℕ) (l : List ℕ) :
    (List.range K).flatMap (fun r => if 1 + r < l.length then [l.getD (1 + r) 0] else []) =
      (l.drop 1).take K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.take_add_one]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem?_drop]
    split_ifs with h
    · rw [List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]; rfl
    · rw [List.getElem?_eq_none (by omega)]; rfl

/-! ## Wires of the front -/

section Wires

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-- The tag word of the state: wires `2, …, W + 1`. -/
theorem tagW_eq : H.tagW = (List.range H.W).map fun t => 2 + t := by
  show WiredScreen.wordPins H.W (idx (@tag H.d H.W H.e)) = _
  rw [WiredScreen.wordPins, List.range_eq_range']
  refine List.map_congr_left (fun t ht => ?_)
  have h : t < H.W := by simpa using (List.mem_range'_1.mp ht).2
  simp only [idx, dite_eq_left h]
  rw [num_tag]

/-- The child flag is the guard's live wire at the top of the Horner circuit. -/
theorem flag_eq : H.flag = WiredScreenGuard.live (top H) H.V
    (Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1)) (cpins H) := rfl

/-- The child's value words are the reset words after the flag. -/
theorem P_eq : H.P = WiredScreenReset.out (H.flag + 1)
    (Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1)) := rfl

theorem fullChild_eq : H.fullChild = fcList (dim H.C i) H.W (exponent C₀ n p i)
    (Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1)) H.flag 0 1 H.tagW H.refs := by
  show slots (plug (W := H.W) (e := exponent C₀ n p i) (num (z H.d H.W H.e)) (num (o H.d H.W H.e))
    H.tagW H.refs H.P) = _
  rw [P_eq, num_z, num_o, fc_formula]
  rfl

/-- The length of a guard: its live wire, the AND, the reset of `2 d d` words of `e + 4` bits. -/
theorem gs_length {d : ℕ} (base w e sel : ℕ) (P : ArrayPins d) :
    base + (WiredScreenGuard.gs base w e sel P).length = WiredScreenGuard.live base w e P + 1 + d * (d * 2) * (e + 4) := by
  simp only [WiredScreenGuard.gs, WiredScreenGuard.both, WiredScreenReset.gates, List.length_append,
    List.length_ofFn, List.length_singleton, WiredScreenGuard.live, WiredScreenReset.N]
  omega

/-- **The first wire after the remainder** is the first wire after the reset of the child. -/
theorem M_flag : H.M = H.flag + 1 +
    dim H.C i * (dim H.C i * 2) * (Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) + 4) := by
  have h1 := M_eq H
  have h2 : top H + (finG H).length = H.flag + 1 +
      dim H.C i * (dim H.C i * 2) * (Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) + 4) :=
    gs_length (top H) H.V (Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1)) H.pass (cpins H)
  omega

theorem end_eq : H.base + H.front.length = H.active + 1 := by
  simp only [ChildFrame.front, ChildFrame.active, ChildFrame.M₂, List.length_append, List.length_singleton]
  omega

theorem active_eq : H.active = WiredScreenGuard.live H.M₂ (H.e + 4) H.e (RecordRoot.matrix H.d H.W H.e) := rfl

theorem matrix_len (d W e : ℕ) (a b : Fin d) (c : Fin 2) : (RecordRoot.matrix d W e a b c).length = e + 4 := by
  simp [RecordRoot.matrix, RecordRoot.word, WiredScreen.wordPins]

theorem qG_eq : qG H = WiredPhaseQuot.gates H.base H.Q.d (WiredPhaseAddressIndex.divisor H.C i) H.regW := rfl

theorem grid_eq : grid H = WiredPhaseQuot.refs H.base H.Q.d (WiredPhaseAddressIndex.divisor H.C i)
    (H.C.K * (H.C.L + 1)) H.regW := rfl

theorem source_eq : H.F.layout.source = WiredRowsInput.pins (H.F.layout.w + 2) 0 (RecordRoot.matrix H.d H.W H.e) :=
  rfl

theorem phG_eq : phG H = ((HorW.phA H (after H)).numbered (grid H)).gates := rfl

theorem chosen_eq : H.chosen = WiredScreenCandidate.wordSlice (H.C.K₁ + H.C.K₂) H.F.layout.outW
    (H.F.layout.mux (nxt H) H.ds).pins := rfl

theorem winner_eq : H.winner = ((H.F.layout.mux (nxt H) H.ds).pins.drop 1).take (H.C.K₁ + H.C.K₂) := rfl

end Wires

/-! ## Sizes -/

theorem size_le_of_le_pow {x y k : ℕ} (h : x ≤ 2 ^ k * y) : x.size ≤ y.size + k := by
  rw [Nat.size_le]
  calc x ≤ 2 ^ k * y := h
    _ < 2 ^ k * 2 ^ y.size := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self y) (by positivity)
    _ = 2 ^ (y.size + k) := by rw [← pow_add, Nat.add_comm]

end PortW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
