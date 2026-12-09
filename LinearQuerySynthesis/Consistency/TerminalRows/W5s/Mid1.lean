import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Out
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Pure
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Leaf5
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Leaf4
set_option autoImplicit false

/-! Supporting definitions and lemmas (`flatMap_range_map`, `flat_eq`, `flat_of_len`, `range_add_two`, `idxPins_eq`, `idxPins_len`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC

/-! ## Lists -/

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (map_range_getD)

theorem flatMap_range_map (n W : ℕ) (h : ℕ → ℕ → ℕ) (hW : 0 < W) :
    (List.range n).flatMap (fun i => (List.range W).map (h i)) =
      (List.range (n * W)).map fun j => h (j / W) (j % W) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, show (n + 1) * W = n * W + W by ring, List.range_add,
      List.map_append, List.flatMap_singleton, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    have ht' : t < W := by simpa using ht
    simp only [Function.comp_apply]
    rw [show n * W + t = t + W * n by ring, Nat.add_mul_div_left _ _ hW, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt ht', Nat.mod_eq_of_lt ht', Nat.zero_add]

theorem flat_eq (W n : ℕ) (P : ℕ → List ℕ) :
    RecordTerminalBatch.flat W n P = (List.range n).flatMap fun i => (List.range W).map fun t => (P i).getD t 0 := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp [RecordTerminalBatch.flat]
  rw [flatMap_range_map n W (fun i t => (P i).getD t 0) hW]
  apply List.ext_getElem
  · simp [RecordTerminalBatch.flat]
  · intro j h1 h2; simp [RecordTerminalBatch.flat]

theorem flat_of_len (W n : ℕ) (P : ℕ → List ℕ) (h : ∀ i < n, (P i).length = W) :
    RecordTerminalBatch.flat W n P = (List.range n).flatMap P := by
  rw [flat_eq]
  apply List.flatMap_congr
  intro i hi
  rw [← h i (by simpa using hi), map_range_getD]

/-! ## The index pins -/

theorem range_add_two (n : ℕ) : List.range (n + 2) = 0 :: 1 :: (List.range n).map (· + 2) := by
  rw [List.range_succ_eq_map, List.range_succ_eq_map]; simp [List.map_map, Function.comp_def]

theorem idxPins_eq (d a : ℕ) (T N : List ℕ) (F : ℕ → List ℕ) :
    encL (RecordTerminalRead.Idx.P d a (RecordTerminalPort.index d a T N F)) =
      encL ((List.range (RecordTerminalRead.Idx.W d a)).map fun t => T.getD t 0) ++
        encL ((List.range (RecordTerminalRead.Idx.W d a)).map fun t => N.getD t 0) ++
        (List.range (d + 1)).flatMap fun i => encL (WiredScreen.resize (F i) (RecordTerminalRead.Idx.W d a)) := by
  have h0 : RecordTerminalPort.index d a T N F 0 = T := by simp [RecordTerminalPort.index]
  have h1 : RecordTerminalPort.index d a T N F 1 = N := by simp [RecordTerminalPort.index]
  have h2 : ∀ i, RecordTerminalPort.index d a T N F (i + 2) =
      WiredScreen.resize (F i) (RecordTerminalRead.Idx.W d a) := by
    intro i; simp [RecordTerminalPort.index]
  have hF : ∀ i, (List.range (RecordTerminalRead.Idx.W d a)).map
      (fun t => (WiredScreen.resize (F i) (RecordTerminalRead.Idx.W d a)).getD t 0) =
        WiredScreen.resize (F i) (RecordTerminalRead.Idx.W d a) := by
    intro i
    conv_rhs => rw [← map_range_getD (WiredScreen.resize (F i) (RecordTerminalRead.Idx.W d a))]
    rw [WiredScreen.resize_length]
  rw [RecordTerminalRead.Idx.P, flat_eq, RecordTerminalIndex.source, show d + 3 = (d + 1) + 2 by ring,
    range_add_two, List.flatMap_cons, List.flatMap_cons, List.flatMap_map, h0, h1, encL_append, encL_append,
    List.append_assoc]
  congr 2
  rw [encL, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  simp only [h2, hF]
  rfl

theorem idxPins_len (d a : ℕ) (T N : List ℕ) (F : ℕ → List ℕ) :
    (RecordTerminalRead.Idx.P d a (RecordTerminalPort.index d a T N F)).length =
      (d + 3) * RecordTerminalRead.Idx.W d a := by
  simp [RecordTerminalRead.Idx.P, RecordTerminalBatch.flat, RecordTerminalIndex.source]

/-! ## The payload pins of one job -/

theorem dataPins_eq (d a z base k : ℕ) (F A : ℕ → List ℕ) :
    encL (RecordTerminalBatch.flat (RecordTerminalPayload.width a) 3 (RecordTerminalPort.data d a z base F A k)) =
      encL (WiredScreen.resize (F k) (RecordTerminalPayload.width a)) ++
        (if k < d then encL (WiredScreen.resize (F (k + 1)) (RecordTerminalPayload.width a))
          else encL ((List.range (RecordTerminalPayload.width a)).map fun i => base + 1 * i)) ++
        (if k < d then encL (WiredScreen.resize (A k) (RecordTerminalPayload.width a))
          else encL ((List.range (RecordTerminalPayload.width a)).map fun i => z + 0 * i)) := by
  rw [flat_of_len]
  · simp only [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, List.range_succ, List.range_zero, List.nil_append,
      List.flatMap_append, List.flatMap_singleton, encL_append, RecordTerminalPort.data]
    simp only [one_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, List.append_assoc]
    congr 2
    · split_ifs <;> simp [List.range'_eq_map_range]
    · split_ifs <;> simp [encL]
  · intro j hj
    interval_cases j <;> simp only [RecordTerminalPort.data] <;> split_ifs <;> simp [WiredScreen.resize_length]

/-! ## The layer of payload jobs -/

theorem layer_eq (a Q B b : ℕ) (P : ℕ → ℕ → List ℕ) : ∀ n : ℕ,
    RecordTerminalBatch.layer a Q B b P n =
      (List.range n).flatMap fun k => RecordTerminalBatch.one a Q B (b + k * RecordTerminalBatch.cost a Q B) (P k)
  | 0 => rfl
  | n + 1 => by rw [RecordTerminalBatch.layer, layer_eq a Q B b P n, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

/-! ## Rows, tables and the selection -/

theorem rowG_length (fst : Bool) (d K₁ K₂ b0 cost L2 z o : ℕ) (O : List ℕ) (i : ℕ) :
    (rowG fst d K₁ K₂ b0 cost L2 z o O i).length = K₁ + min K₂ O.length := by
  cases fst <;> simp [rowG, RecordTerminalWriter.labelPins]

theorem muxOut_prog : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.muxOut_eq :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.muxOut_eq

theorem emit_len' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.emit_len :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.emit_len

theorem muxW_app : ∀ (k c : ℕ) (xs ys zs : List ℕ), xs.length = ys.length →
    muxW k c xs (ys ++ zs) = muxW k c xs ys ∧ muxOut k xs (ys ++ zs) = muxOut k xs ys
  | k, c, x :: xs, y :: ys, zs, h => by
    obtain ⟨h1, h2⟩ := muxW_app (k + 3) c xs ys zs (by simpa using h)
    simp [muxW, muxOut, h1, h2]
  | _, _, [], [], zs, _ => by cases zs <;> simp [muxW, muxOut]
  | _, _, [], _ :: _, _, h => by simp at h
  | _, _, _ :: _, [], _, h => by simp at h

/-- **A longer fallback is cut** by the first candidate: selection with a constant fallback of any
length at least the candidates' width is selection with the fallback of that width. -/
theorem select_trunc (m w N z : ℕ) (hwN : w ≤ N) : ∀ (cs : List SelectArray.Candidate), cs ≠ [] →
    (∀ c ∈ cs, c.bits.length = w) →
    SelectArray.select m (List.replicate N z) cs = SelectArray.select m (List.replicate w z) cs
  | [c], _, hc => by
    have hw := hc c (by simp)
    have hr : List.replicate N z = List.replicate w z ++ List.replicate (N - w) z := by
      rw [List.replicate_append_replicate]; congr 1; omega
    obtain ⟨h1, h2⟩ := muxW_app m c.flag c.bits (List.replicate w z) (List.replicate (N - w) z) (by simp [hw])
    simp only [SelectArray.select, SelectArray.extend, hr, h1, h2]
  | c :: c' :: cs, _, hc => by
    have ih := select_trunc m w N z hwN (c' :: cs) (by simp) (fun x hx => hc x (by simp [hx]))
    simp only [SelectArray.select] at ih ⊢
    rw [ih]
  | [], h, _ => absurd rfl h

/-! ## The ceiling logarithm as a count -/

theorem clog_count (d : ℕ) :
    ((List.range (d + 1)).flatMap fun k => if 2 ^ k < d + 1 then [(0 : ℤ)] else []).length =
      Nat.clog 2 (d + 1) := by
  have hc : Nat.clog 2 (d + 1) ≤ d + 1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have key : ∀ n, n ≤ d + 1 →
      ((List.range n).flatMap fun k => if 2 ^ k < d + 1 then [(0 : ℤ)] else []).length = min n (Nat.clog 2 (d + 1)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega), List.flatMap_singleton]
      by_cases h : 2 ^ n < d + 1
      · have : n < Nat.clog 2 (d + 1) := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 h
        simp only [h, ↓reduceIte, List.length_singleton]; omega
      · have : ¬ n < Nat.clog 2 (d + 1) := fun h' => h ((Nat.lt_clog_iff_pow_lt (by norm_num)).1 h')
        simp only [h, ↓reduceIte, List.length_nil]; omega
  rw [key (d + 1) le_rfl]; omega

theorem clog_le (d : ℕ) : Nat.clog 2 (d + 1) ≤ d + 1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
