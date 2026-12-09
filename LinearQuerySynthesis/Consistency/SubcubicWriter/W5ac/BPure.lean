import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BStmts
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BLib

set_option autoImplicit false

/-!
Lengths of the encodings, the code word of index `j` inside the heap-held code list, the candidate's
gates and lane in terms of the front, port and full words and the complete screen, the public row
table (`FrontOK.perm`: the identity on the tested rows), the candidate assumptions `CandOK`,
and the payload as an array of pin words (`encL_payload`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace BuildB

open IBC IBC.LP IBC.LP.BuildB SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

/-! ## Lengths -/

theorem length_flatMap_const {α β : Type} (f : α → List β) (c : ℕ) (hf : ∀ x, (f x).length = c) :
    ∀ l : List α, (l.flatMap f).length = l.length * c
  | [] => by simp
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_const f c hf l, List.length_cons]
    ring

theorem encGt_length (g : Gt) : (encGt g).length = 3 := by cases g <;> rfl

theorem encGtL_length (gs : List Gt) : (encGtL gs).length = 3 * gs.length := by
  rw [encGtL, length_flatMap_const encGt 3 encGt_length, Nat.mul_comm]

theorem encGtL_append (a b : List Gt) : encGtL (a ++ b) = encGtL a ++ encGtL b := by
  simp [encGtL, List.flatMap_append]

theorem encGs_length {m : ℕ} (gs : List (Elem.EG (Fin m))) : (RowsTwin.encGs gs).length = 3 * gs.length := by
  rw [RowsTwin.encGs, IBC.LP.encC, length_flatMap_const IBC.LP.encG 3 IBC.LP.length_encG, List.length_map,
    Nat.mul_comm]

theorem encBits_length {K : ℕ} (w : Fin K → ZMod 2) : (RowsTwin.encBits w).length = K := by
  simp [RowsTwin.encBits]

theorem encPort_length {a b : ℕ} (W : ℕ) (P : Port a b) : (encPort W P).length = a * (b * W) := by
  rw [encPort, encL, List.length_map,
    length_flatMap_const _ (b * W) (fun i => by
      rw [length_flatMap_const _ W (fun j => by simp)]; simp), List.length_finRange]

theorem encL_range_length (s : ℕ) : (encL (List.range s)).length = s := by simp [encL]

/-! ## The code word of index `j` -/

theorem flatMap_split {α β : Type} (f : α → List β) (l : List α) (d : α) (j : ℕ) (hj : j < l.length) :
    l.flatMap f = (l.take j).flatMap f ++ (f (l.getD j d) ++ (l.drop (j + 1)).flatMap f) := by
  conv_lhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
  rw [List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]

/-- **The `j`-th block** of a heap-held list of blocks of width `c`. -/
theorem heapAt_block {α : Type} {m : Mem} {a : ℕ} (f : α → List ℤ) (c : ℕ) (hf : ∀ x, (f x).length = c)
    {l : List α} (h : HeapAt m a (l.flatMap f)) (d : α) {j : ℕ} (hj : j < l.length) :
    HeapAt m (a + j * c) (f (l.getD j d)) := by
  rw [flatMap_split f l d j hj] at h
  have h2 := TW5.heapAt_take (TW5.heapAt_drop h)
  rwa [length_flatMap_const f c hf, List.length_take, Nat.min_eq_left hj.le] at h2

/-- The end of a heap-held list of blocks lies inside the heap. -/
theorem heapAt_end {α : Type} {m : Mem} {a : ℕ} (f : α → List ℤ) (c : ℕ) (hf : ∀ x, (f x).length = c)
    {l : List α} (h : HeapAt m a (l.flatMap f)) : a + l.length * c ≤ m.heap.length := by
  have := h.1; rwa [length_flatMap_const f c hf] at this

/-! ## The payload as an array of pin words -/

theorem flatMap_range_mul' {α : Type} (g : ℕ → List α) (b : ℕ) :
    ∀ a : ℕ, (List.range (a * b)).flatMap g =
      (List.range a).flatMap fun i => (List.range b).flatMap fun j => g (i * b + j)
  | 0 => by simp
  | a + 1 => by
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, flatMap_range_mul' g b a, List.range_succ,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]

theorem eq_map_getD' {α : Type} (l : List α) (d : α) :
    l = (List.range l.length).map fun t => l.getD t d := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem flatMap_single' {α β : Type} (g : α → β) : ∀ l : List α, l.flatMap (fun x => [g x]) = l.map g
  | [] => rfl
  | x :: l => by simp [flatMap_single' g l]

/-- Blocks of width `V` read cell by cell. -/
theorem flatMap_blocks {α : Type} (f : ℕ → List α) (V n : ℕ) (d : α) (hf : ∀ q < n, (f q).length = V) :
    (List.range n).flatMap f = (List.range (n * V)).map fun t => (f (t / V)).getD (t % V) d := by
  rw [← flatMap_single', flatMap_range_mul']
  refine List.flatMap_congr fun q hq => ?_
  have hq' := List.mem_range.1 hq
  conv_lhs => rw [eq_map_getD' (f q) d, hf q hq']
  rw [flatMap_single']
  refine List.map_congr_left fun l hl => ?_
  have hl' := List.mem_range.1 hl
  have hV : 0 < V := by omega
  rw [show (q * V + l) / V = q by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hV, Nat.div_eq_of_lt hl', Nat.zero_add],
    show (q * V + l) % V = l by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl']]

theorem finRange_flatMap_val {α : Type} (n : ℕ) (G : ℕ → List α) :
    (List.finRange n).flatMap (fun i => G i.val) = (List.range n).flatMap G := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

/-- An array of pin words extended to all indices. -/
def extP {d : ℕ} (P : ArrayPins d) (i j k : ℕ) : List ℕ :=
  if h : i < d ∧ j < d ∧ k < 2 then P ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨k, h.2.2⟩ else []

theorem extP_fin {d : ℕ} (P : ArrayPins d) (i j : Fin d) (k : Fin 2) : extP P i j k = P i j k := by
  simp [extP, i.isLt, j.isLt, k.isLt]

theorem idx_div {d i j : ℕ} (hj : j < d) : (i * d + j) / d = i := by
  have hd : 0 < d := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj, Nat.zero_add]

theorem idx_mod {d i j : ℕ} (hj : j < d) : (i * d + j) % d = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem encAP_range {d : ℕ} (P : ArrayPins d) :
    encAP P = (List.range (d * d * 2)).flatMap fun q => encL (extP P (q / 2 / d) (q / 2 % d) (q % 2)) := by
  have e3 : ∀ i j : Fin d, ((List.finRange 2).flatMap fun k => encL (P i j k)) =
      (List.range 2).flatMap fun k => encL (extP P i j k) := fun i j => by
    rw [← finRange_flatMap_val 2 (fun k => encL (extP P i j k))]; simp only [extP_fin]
  have e2 : ∀ i : Fin d, ((List.finRange d).flatMap fun j => (List.finRange 2).flatMap fun k => encL (P i j k)) =
      (List.range d).flatMap fun j => (List.range 2).flatMap fun k => encL (extP P i j k) := fun i => by
    simp only [e3]
    rw [← finRange_flatMap_val d (fun j => (List.range 2).flatMap fun k => encL (extP P i j k))]
  rw [encAP, flatMap_range_mul' _ 2 (d * d), flatMap_range_mul' _ d d]
  simp only [e2]
  refine (finRange_flatMap_val d (fun i => (List.range d).flatMap fun j => (List.range 2).flatMap fun k =>
    encL (extP P i j k))).trans ?_
  refine List.flatMap_congr fun i _ => List.flatMap_congr fun j hj => List.flatMap_congr fun k hk => ?_
  have hj' := List.mem_range.1 hj
  have hk' := List.mem_range.1 hk
  rw [show ((i * d + j) * 2 + k) / 2 = i * d + j by omega, show ((i * d + j) * 2 + k) % 2 = k by omega,
    idx_div hj', idx_mod hj']

/-- **The payload of an array of pin words of width `V`** is the array, word after word. -/
theorem encL_payload {d V : ℕ} (P : ArrayPins d) (hP : ∀ i j k, (P i j k).length = V) :
    encL (WiredScreenBank.payload d V P) = encAP P := by
  have hlen : ∀ q < d * d * 2, (encL (extP P (q / 2 / d) (q / 2 % d) (q % 2))).length = V := by
    intro q hq
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at hq
      · exact h
    have h1 : q / 2 < d * d := by
      have : q < d * d * 2 := hq
      generalize d * d = D at this ⊢; omega
    have h2 : q / 2 / d < d := (Nat.div_lt_iff_lt_mul hd).2 h1
    have h3 : q / 2 % d < d := Nat.mod_lt _ hd
    have h4 : q % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rw [encL, List.length_map, extP_fin P ⟨_, h2⟩ ⟨_, h3⟩ ⟨_, h4⟩, hP]
  rw [encAP_range, flatMap_blocks _ V _ 0 hlen, WiredScreenBank.payload, List.ofFn_eq_map, encL, List.map_map,
    show d * d * 2 * V = WiredChoice.matrixWidth d V by unfold WiredChoice.matrixWidth; ring,
    ← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp, WiredScreenBank.coords]
  rw [TW5.encL_getD, extP_fin P ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩]

/-! ## One candidate of a screen (any public screen) -/

section Public

variable {C : Config} (S : WiredScreenCandidate.Public C)

/--  **The gates of a candidate**: the front, then the complete screen after it. -/
theorem make_gs (b : ℕ) (u : Code C) : (S.make b u).gs = (S.layout b u).front ++
    (WiredScreen.complete S.K (b + (S.layout b u).front.length) S.z S.o S.padded (S.layout b u).P S.U S.e
      (S.work u) S.c).1 := rfl

/-- **The lane of a candidate**: the flag of the complete screen, the code bits, the full words resized
to `outW`. -/
theorem lane_enc (b : ℕ) (u : Code C) : encL (ScreenTwin.encLane ((S.make b u).lane u)) =
    [(((WiredScreen.complete S.K (b + (S.layout b u).front.length) S.z S.o S.padded (S.layout b u).P S.U
      S.e (S.work u) S.c).2 : ℕ) : ℤ)] ++
      (RowsTwin.encBits u ++ encAP fun x y a => WiredScreen.resize ((S.layout b u).full x y a) S.outW) := by
  rw [← encL_payload _ (fun _ _ _ => WiredScreen.resize_length _ _)]
  simp only [ScreenTwin.encLane, encL, List.map_cons, List.map_append, RowsTwin.encBits,
    List.map_ofFn, List.singleton_append]
  rfl

theorem layout_W (b : ℕ) (u : Code C) : (S.layout b u).W = S.work u := rfl

theorem rs_length (b : ℕ) (u : Code C) : (S.layout b u).rs.length = (S.bank.rows S.i u).length := rfl

end Public

/-! ## The public row table -/

theorem row_front {C : Config} (bank : Bank C) (hb : bank.perm = GateFactor.front C) (i : ℕ)
    (x : Fin (C.drop (i + 1))) : ((WiredRowsPort.row bank i x : Fin (dim C (i + 1))) : ℕ) = x := by
  unfold WiredRowsPort.row; rw [hb]; exact frontPerm_internal _ _ x

theorem rowTab_eq {C : Config} (L : WiredRowsCandidate.Layout C) (hb : L.bank.perm = GateFactor.front C) :
    (List.ofFn fun x : Fin L.s => ((WiredRowsPort.row L.bank L.level x : Fin L.d) : ℕ)) = List.range L.s := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range]
  exact List.map_congr_left fun x _ => row_front L.bank hb L.level x

/-! ## Source words, rows, kernel -/

theorem pins_length {d k : ℕ} (W z₀ : ℕ) (R : Fin d → Fin k → Fin 2 → List ℕ) (j : ℕ) :
    (WiredRowsInput.pins W z₀ R j).length = W := by
  unfold WiredRowsInput.pins WiredRowsInput.inject4
  split
  · dsimp only; split <;> simp [WiredScreen.resize_length]
  · simp

theorem reads_mono {g : Gt} {a b : ℕ} (h : g.Reads a) (hab : a ≤ b) : g.Reads b := by
  cases g with
  | const _ => trivial
  | not i => exact lt_of_lt_of_le h hab
  | and i j => exact ⟨lt_of_lt_of_le h.1 hab, lt_of_lt_of_le h.2 hab⟩
  | xor i j => exact ⟨lt_of_lt_of_le h.1 hab, lt_of_lt_of_le h.2 hab⟩

theorem kernel_reads (K : Kernel) (hc : Certified K) : ∀ g ∈ K.gs, g.Reads (K.p + K.gs.length) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact reads_mono (kernel_wf K hc j hj) (by omega)

end BuildB

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
