import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E8
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.IfaceBCore
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4Util
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinDefs
set_option autoImplicit false

/-!
* `rangeP`, `rangeT_twin`: the table `[s, s + 1, …, s + len - 1]` (`encL (List.range' s len)`), for
  `s + len ≤ M` (`M` bounds the values written).
* `relabP`, `relab_twin`: a numbered circuit on the heap, relabelled through a table `l` on the heap
  (`w ↦ l[w]`) and padded by `z` zeros per gate: `encCz z (ECirc.map (fun w => l.getD w 0) c)`, when
  every wire of `c` is below `|l|`.
* `labels_getD`: the table `labels.map ν` read at the enumeration index of `a` is `ν a`, so
  `ECirc.map ν c = ECirc.map (fun w => (labels.map ν).getD w 0) (ECirc.map idx c)`.
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW4L Elem

namespace TW4

/-! ### Ranges -/

/-- `[s, s + 1, …, s + len - 1]` over `[s, len, M]`. -/
def rangeP : LProg := .loop (.var 1) (.bind .add (.var 0) (.var 3) (.out (.var 4)))

export _root_.LinearQuerySynthesis.IBC.LP.TW12K (encL_range')

theorem rangeT_twin (s len M : ℕ) (h : s + len ≤ M) :
    IsTwin rangeP 3 (fun xs _ => xs = [(s : ℤ), (len : ℤ), (M : ℤ)])
      (fun _ _ => encL (List.range' s len)) (fun _ => 5 * len + 2) (fun _ => 0) := by
  have hb : IsTwin (.bind .add (.var 0) (.var 3) (.out (.var 4))) 4
      (fun ys _ => ∃ i, i < len ∧ ys = [(s : ℤ), (len : ℤ), (M : ℤ), (i : ℤ)])
      (fun ys _ => [ys.getD 0 0 + ys.getD 3 0]) (fun _ => 3) (fun _ => 0) :=
    TW5.bind .add (.var 0) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS])
      (TW5.out (.var 4) (by simp [Atom.WS]) (fun _ _ => True))
      (fun _ _ _ _ => trivial)
      (fun ys m hl _ => by
        simp only [Atom.ev, Op.app]
        rw [getD_snoc_len hl.symm])
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      (fun Z ys m _ hp _ hE _ _ _ => by
        obtain ⟨i, hi, rfl⟩ := hp
        have hM := hE (M : ℤ) (by simp)
        simp only [Atom.ev, Op.app, List.getD_cons_zero, List.getD_cons_succ]
        rw [show ((s : ℤ) + (i : ℤ)) = ((s + i : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        rw [Int.natAbs_natCast] at hM
        omega)
  refine TW5.loop (.var 1) (by simp [Atom.WS]) hb (fun _ _ _ _ => True)
    (fun _ i => [((s + i : ℕ) : ℤ)]) (fun _ _ _ _ => trivial) ?_ ?_ ?_ (fun _ _ _ _ _ _ => le_rfl) rfl
  · rintro xs m i m' - rfl hi -
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi
    refine ⟨⟨i, hi, rfl⟩, ?_, trivial⟩
    simp
  · rintro xs m - rfl
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact encL_range' s len
  · rintro xs m - rfl
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

/-! ### Relabelling a numbered circuit through a table -/

theorem flatMap_const (z : ℕ) (a : ℤ) :
    (List.range z).flatMap (fun _ => [a]) = List.replicate z a := by
  induction z with
  | zero => rfl
  | succ z ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; rfl

export _root_.LinearQuerySynthesis.TwinRC (length_encC)

theorem encC_getD : ∀ (c : List (EG ℕ)) (i j : ℕ), i < c.length → j < 3 →
    (encC c).getD (3 * i + j) 0 = (IBC.LP.encG (c.getD i (EG.H 0))).getD j 0
  | [], _, _, h, _ => absurd h (by simp)
  | g :: c, 0, j, _, hj => by
    simp only [encC, List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
    rw [List.getD_append _ _ _ _ (by rw [length_encG]; omega)]
  | g :: c, i + 1, j, h, hj => by
    simp only [encC, List.flatMap_cons, List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by rw [length_encG]; omega), length_encG,
      show 3 * (i + 1) + j - 3 = 3 * i + j by omega]
    exact encC_getD c i j (by simpa using h) hj

/-- The wires of a gate lie below `L`. -/
def egOK (L : ℕ) : EG ℕ → Prop
  | .H i => i < L
  | .T i => i < L
  | .Tdg i => i < L
  | .CNOT c t => c < L ∧ t < L

theorem egOK_map {α : Type*} {L : ℕ} (e : α → ℕ) (he : ∀ a, e a < L) (g : EG α) :
    egOK L (EG.map e g) := by
  cases g <;> simp only [EG.map, egOK] <;> simp [he]

/-- The relabelled gate, from the three numbers of the gate and two table reads. -/
theorem gate_out (l : List ℕ) (g : EG ℕ) :
    [(IBC.LP.encG g).getD 0 0, ((l.getD ((IBC.LP.encG g).getD 1 0).toNat 0 : ℕ) : ℤ),
        (if (IBC.LP.encG g).getD 0 0 = 3 then 1 else 0) * ((l.getD ((IBC.LP.encG g).getD 2 0).toNat 0 : ℕ) : ℤ)] =
      IBC.LP.encG (EG.map (fun w => l.getD w 0) g) := by
  cases g <;> simp [IBC.LP.encG, EG.map]


theorem encL_getD (l : List ℕ) {w : ℕ} (hw : w < l.length) :
    (encL l).getD w 0 = ((l.getD w 0 : ℕ) : ℤ) := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinLX.TW9.getD_encL, *]

/-- **The relabelling program** over `[aC, L, aT, z]`: for each of the `L` gates at `aC`, its tag,
the table entries of its wires (the second one only for a CNOT), `z` zeros. -/
def relabTail : LProg :=
  .seq (.out (.var 7)) (.seq (.out (.var 13)) (.seq (.out (.var 17)) (.loop (.var 3) (.out (.lit 0)))))

def relabBody : LProg :=
  .bind .mul (.var 4) (.lit 3) <| .bind .add (.var 0) (.var 5) <| .hget (.var 6) <|
  .bind .add (.var 6) (.lit 1) <| .hget (.var 8) <| .bind .add (.var 6) (.lit 2) <| .hget (.var 10) <|
  .bind .add (.var 2) (.var 9) <| .hget (.var 12) <| .bind .add (.var 2) (.var 11) <|
  .hget (.var 14) <| .bind .eq (.var 7) (.lit 3) <| .bind .mul (.var 16) (.var 15) <| relabTail

def relabP : LProg := .loop (.var 1) relabBody

noncomputable section

/-- The gate `i`, its three numbers. -/
abbrev gI (c : List (EG ℕ)) (i : ℕ) : EG ℕ := c.getD i (EG.H 0)

abbrev gN (c : List (EG ℕ)) (i j : ℕ) : ℤ := (IBC.LP.encG (gI c i)).getD j 0

/-- The 18 values bound for gate `i`. -/
def relS (c : List (EG ℕ)) (l : List ℕ) (z aC aT i : ℕ) : List Slot :=
  [.adr aC (encC c), .val c.length, .adr aT (encL l), .val z, .val i,
    .val (3 * i), .val ((aC + 3 * i : ℕ) : ℤ), .val (gN c i 0), .val ((aC + 3 * i + 1 : ℕ) : ℤ),
    .val (gN c i 1), .val ((aC + 3 * i + 2 : ℕ) : ℤ), .val (gN c i 2),
    .val ((aT + (gN c i 1).toNat : ℕ) : ℤ), .val ((l.getD (gN c i 1).toNat 0 : ℕ) : ℤ),
    .val ((aT + (gN c i 2).toNat : ℕ) : ℤ), .val ((l.getD (gN c i 2).toNat 0 : ℕ) : ℤ),
    .val (if gN c i 0 = 3 then 1 else 0),
    .val ((if gN c i 0 = 3 then 1 else 0) * ((l.getD (gN c i 2).toNat 0 : ℕ) : ℤ))]

theorem gN_nonneg (c : List (EG ℕ)) (i j : ℕ) : 0 ≤ gN c i j := by
  unfold gN
  cases gI c i <;> rcases j with _ | _ | _ | j <;> simp [IBC.LP.encG]

theorem gN_ok {c : List (EG ℕ)} {l : List ℕ} (hc : ∀ g ∈ c, egOK l.length g) {i : ℕ}
    (hi : i < c.length) : (gN c i 1).toNat < l.length ∧ (gN c i 2).toNat < l.length := by
  have hg : egOK l.length (gI c i) := hc _ (by
    rw [gI, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  unfold gN
  revert hg; cases gI c i <;> simp [IBC.LP.encG, egOK] <;> omega

theorem relab_tail (c : List (EG ℕ)) (l : List ℕ) (z aC aT i : ℕ) (Q : Prop) :
    IsTwin relabTail 18 (fun ys m => Q ∧ SlotsOK (relS c l z aC aT i) ys m)
      (fun _ _ => [gN c i 0, ((l.getD (gN c i 1).toNat 0 : ℕ) : ℤ),
        (if gN c i 0 = 3 then 1 else 0) * ((l.getD (gN c i 2).toNat 0 : ℕ) : ℤ)] ++
          List.replicate z 0)
      (fun _ => 8 + 4 * z) (fun _ => 5) := by
  have hkeep : ∀ (P : LProg) xs m, xs.length = 18 → (Q ∧ SlotsOK (relS c l z aC aT i) xs m) →
      (Q ∧ SlotsOK (relS c l z aC aT i) xs m) ∧
        (Q ∧ SlotsOK (relS c l z aC aT i) xs (P.run xs m)) :=
    fun P xs m _ h => ⟨h, h.1, slotsOK_run h.2 P xs⟩
  have hL : IsTwin (.loop (.var 3) (.out (.lit 0))) 18
      (fun ys m => Q ∧ SlotsOK (relS c l z aC aT i) ys m) (fun _ _ => List.replicate z 0)
      (fun _ => 2 + 4 * z) (fun _ => 0) := by
    refine TW5.loop (.var 3) (by simp [Atom.WS]) (TW5.out (.lit 0) trivial (fun _ _ => True))
      (fun _ _ _ _ => True) (fun _ _ => [0]) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ => ⟨trivial, rfl, trivial⟩) ?_ ?_ (fun _ _ _ _ _ _ => le_rfl) rfl
    · intro xs m _ h
      have e3 := slot_val h.2 (j := 3) rfl
      simp only [Atom.ev, e3, Int.toNat_natCast]
      exact (flatMap_const z 0).symm
    · intro xs m _ h
      have e3 := slot_val h.2 (j := 3) rfl
      simp only [Atom.ev, e3, Int.toNat_natCast, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
  have h1 := TW5.out (k := 18) (.var 17) (by simp [Atom.WS])
    (fun ys m => Q ∧ SlotsOK (relS c l z aC aT i) ys m)
  have h2 := TW5.out (k := 18) (.var 13) (by simp [Atom.WS])
    (fun ys m => Q ∧ SlotsOK (relS c l z aC aT i) ys m)
  have h3 := TW5.out (k := 18) (.var 7) (by simp [Atom.WS])
    (fun ys m => Q ∧ SlotsOK (relS c l z aC aT i) ys m)
  have t1 := TW5.seq h1 hL (hkeep _) (fun _ _ _ _ => rfl)
  have t2 := TW5.seq h2 t1 (hkeep _) (fun _ _ _ _ => rfl)
  have t3 := TW5.seq h3 t2 (hkeep _) (fun _ _ _ _ => rfl)
  refine TW5.weaken t3 (fun _ _ _ h => h) ?_ (fun _ _ _ _ => by omega)
    (fun _ _ _ _ => by simp [Atom.lmax])
  intro xs m _ h
  have e7 := slot_val h.2 (j := 7) rfl
  have e13 := slot_val h.2 (j := 13) rfl
  have e17 := slot_val h.2 (j := 17) rfl
  simp only [Atom.ev, e7, e13, e17, List.cons_append, List.nil_append]

/-- The output for gate `i`. -/
abbrev relOut (c : List (EG ℕ)) (l : List ℕ) (z i : ℕ) : List ℤ :=
  IBC.LP.encG (EG.map (fun w => l.getD w 0) (gI c i)) ++ List.replicate z 0

theorem encCz_map (z : ℕ) (f : ℕ → ℕ) (c : ECirc ℕ) :
    encCz z (ECirc.map f c) = (List.range c.length).flatMap fun i =>
      IBC.LP.encG (EG.map f (c.getD i (EG.H 0))) ++ List.replicate z 0 := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [encCz, ECirc.map, List.map_cons, List.flatMap_cons, List.getD_cons_zero,
      List.getD_cons_succ] at ih ⊢
    rw [ih]

theorem relab_gate (c : List (EG ℕ)) (l : List ℕ) (z aC aT i : ℕ)
    (hc : ∀ g ∈ c, egOK l.length g) (hi : i < c.length) :
    IsTwin relabBody 5 (fun ys m => i < c.length ∧ SlotsOK ((relS c l z aC aT i).take 5) ys m)
      (fun _ _ => relOut c l z i) (fun _ => 26 + 4 * z) (fun _ => 5) := by
  obtain ⟨hw1, hw2⟩ := gN_ok hc hi
  have hn0 := gN_nonneg c i 0
  have hn1 := gN_nonneg c i 1
  have hn2 := gN_nonneg c i 2
  have hlenC := length_encC c
  have hread : ∀ (m : Mem) (j : ℕ), j < 3 → HeapAt m aC (encC c) →
      m.heap.getD (aC + 3 * i + j) 0 = gN c i j ∧ aC + 3 * i + j < m.heap.length := by
    intro m j hj hA
    have hlt : 3 * i + j < (encC c).length := by rw [hlenC]; omega
    refine ⟨?_, ?_⟩
    · rw [show aC + 3 * i + j = aC + (3 * i + j) by ring, heapAt_get hA hlt]
      exact encC_getD c i j hi hj
    · have := heapAt_lt hA hlt; omega
  have htab : ∀ (m : Mem) (w : ℕ), w < l.length → HeapAt m aT (encL l) →
      m.heap.getD (aT + w) 0 = ((l.getD w 0 : ℕ) : ℤ) ∧ aT + w < m.heap.length := by
    intro m w hw hA
    have hlt : w < (encL l).length := by simpa [encL] using hw
    exact ⟨(heapAt_get hA hlt).trans (encL_getD l hw), heapAt_lt hA hlt⟩
  have hHV : ∀ (m : Mem) (Z : ℕ) (a : ℕ), MemB Z m → a < m.heap.length →
      (m.heap.getD a 0).natAbs < 2 ^ Z := fun m Z a hM ha => by
    rw [List.getD_eq_getElem _ _ ha]; exact hM.2.1 _ (List.getElem_mem ha)
  have ecast : ∀ (a : ℕ) (x : ℤ), 0 ≤ x → (a : ℤ) + x = ((a + x.toNat : ℕ) : ℤ) := by
    intro a x hx; push_cast; rw [Int.toNat_of_nonneg hx]
  have b18 := relab_tail c l z aC aT i (i < c.length)
  have b17 := twin_bind_slot (S := (relS c l z aC aT i).take 17)
    (s := .val ((if gN c i 0 = 3 then 1 else 0) * ((l.getD (gN c i 2).toNat 0 : ℕ) : ℤ))) .mul
    (a := .var 16) (b := .var 15) (by simp [Atom.WS]) (by simp [Atom.WS]) b18
    (fun ys m _ _ h => by
      have e16 := slot_val h (j := 16) rfl
      have e15 := slot_val h (j := 15) rfl
      simp only [Slot.ok, Atom.ev, Op.app, e16, e15])
    (fun Z ys m _ _ h _ hM => by
      have e16 := slot_val h (j := 16) rfl
      have e15 := slot_val h (j := 15) rfl
      obtain ⟨-, hA⟩ := slot_adr h (j := 2) rfl
      simp only [Atom.ev, Op.app, e16, e15]
      obtain ⟨t1, t2⟩ := htab m _ hw2 hA
      have hv := hHV m Z _ hM t2
      rw [t1] at hv
      split_ifs
      · simpa using hv
      · simp)
  have b16 := twin_bind_slot (S := (relS c l z aC aT i).take 16)
    (s := .val (if gN c i 0 = 3 then 1 else 0)) .eq
    (a := .var 7) (b := .lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) b17
    (fun ys m _ _ h => by
      have e7 := slot_val h (j := 7) rfl
      simp only [Slot.ok, Atom.ev, Op.app, e7])
    (fun Z ys m _ _ h hZ _ => by
      simp only [Atom.ev, Op.app]
      have : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      split_ifs <;> simp <;> omega)
  have b15 := twin_hget_slot (S := (relS c l z aC aT i).take 15)
    (s := .val ((l.getD (gN c i 2).toNat 0 : ℕ) : ℤ)) (a := .var 14) (by simp [Atom.WS]) b16
    (fun ys m _ _ h => by
      have e14 := slot_val h (j := 14) rfl
      obtain ⟨-, hA⟩ := slot_adr h (j := 2) rfl
      simp only [Slot.ok, Atom.ev, e14, Int.toNat_natCast]
      exact htab m _ hw2 hA)
  have b14 := twin_bind_slot (S := (relS c l z aC aT i).take 14)
    (s := .val ((aT + (gN c i 2).toNat : ℕ) : ℤ)) .add
    (a := .var 2) (b := .var 11) (by simp [Atom.WS]) (by simp [Atom.WS]) b15
    (fun ys m _ _ h => by
      have e11 := slot_val h (j := 11) rfl
      obtain ⟨e2, -⟩ := slot_adr h (j := 2) rfl
      simp only [Slot.ok, Atom.ev, Op.app, e11, e2]
      exact ecast _ _ hn2)
    (fun Z ys m _ _ h _ hM => by
      have e11 := slot_val h (j := 11) rfl
      obtain ⟨e2, hA⟩ := slot_adr h (j := 2) rfl
      simp only [Atom.ev, Op.app, e11, e2]
      rw [ecast _ _ hn2, Int.natAbs_natCast]
      exact lt_trans (htab m _ hw2 hA).2 hM.2.2.2)
  have b13 := twin_hget_slot (S := (relS c l z aC aT i).take 13)
    (s := .val ((l.getD (gN c i 1).toNat 0 : ℕ) : ℤ)) (a := .var 12) (by simp [Atom.WS]) b14
    (fun ys m _ _ h => by
      have e12 := slot_val h (j := 12) rfl
      obtain ⟨-, hA⟩ := slot_adr h (j := 2) rfl
      simp only [Slot.ok, Atom.ev, e12, Int.toNat_natCast]
      exact htab m _ hw1 hA)
  have b12 := twin_bind_slot (S := (relS c l z aC aT i).take 12)
    (s := .val ((aT + (gN c i 1).toNat : ℕ) : ℤ)) .add
    (a := .var 2) (b := .var 9) (by simp [Atom.WS]) (by simp [Atom.WS]) b13
    (fun ys m _ _ h => by
      have e9 := slot_val h (j := 9) rfl
      obtain ⟨e2, -⟩ := slot_adr h (j := 2) rfl
      simp only [Slot.ok, Atom.ev, Op.app, e9, e2]
      exact ecast _ _ hn1)
    (fun Z ys m _ _ h _ hM => by
      have e9 := slot_val h (j := 9) rfl
      obtain ⟨e2, hA⟩ := slot_adr h (j := 2) rfl
      simp only [Atom.ev, Op.app, e9, e2]
      rw [ecast _ _ hn1, Int.natAbs_natCast]
      exact lt_trans (htab m _ hw1 hA).2 hM.2.2.2)
  have b11 := twin_hget_slot (S := (relS c l z aC aT i).take 11) (s := .val (gN c i 2))
    (a := .var 10) (by simp [Atom.WS]) b12
    (fun ys m _ _ h => by
      have e10 := slot_val h (j := 10) rfl
      obtain ⟨-, hA⟩ := slot_adr h (j := 0) rfl
      simp only [Slot.ok, Atom.ev, e10, Int.toNat_natCast]
      exact hread m 2 (by omega) hA)
  have b10 := twin_bind_slot (S := (relS c l z aC aT i).take 10)
    (s := .val ((aC + 3 * i + 2 : ℕ) : ℤ)) .add
    (a := .var 6) (b := .lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) b11
    (fun ys m _ _ h => by
      have e6 := slot_val h (j := 6) rfl
      simp only [Slot.ok, Atom.ev, Op.app, e6]; push_cast; ring)
    (fun Z ys m _ _ h _ hM => by
      have e6 := slot_val h (j := 6) rfl
      obtain ⟨-, hA⟩ := slot_adr h (j := 0) rfl
      simp only [Atom.ev, Op.app, e6]
      rw [show ((aC + 3 * i : ℕ) : ℤ) + 2 = ((aC + 3 * i + 2 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
      exact lt_trans (hread m 2 (by omega) hA).2 hM.2.2.2)
  have b9 := twin_hget_slot (S := (relS c l z aC aT i).take 9) (s := .val (gN c i 1))
    (a := .var 8) (by simp [Atom.WS]) b10
    (fun ys m _ _ h => by
      have e8 := slot_val h (j := 8) rfl
      obtain ⟨-, hA⟩ := slot_adr h (j := 0) rfl
      simp only [Slot.ok, Atom.ev, e8, Int.toNat_natCast]
      exact hread m 1 (by omega) hA)
  have b8 := twin_bind_slot (S := (relS c l z aC aT i).take 8)
    (s := .val ((aC + 3 * i + 1 : ℕ) : ℤ)) .add
    (a := .var 6) (b := .lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) b9
    (fun ys m _ _ h => by
      have e6 := slot_val h (j := 6) rfl
      simp only [Slot.ok, Atom.ev, Op.app, e6]; push_cast; ring)
    (fun Z ys m _ _ h _ hM => by
      have e6 := slot_val h (j := 6) rfl
      obtain ⟨-, hA⟩ := slot_adr h (j := 0) rfl
      simp only [Atom.ev, Op.app, e6]
      rw [show ((aC + 3 * i : ℕ) : ℤ) + 1 = ((aC + 3 * i + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
      exact lt_trans (hread m 1 (by omega) hA).2 hM.2.2.2)
  have b7 := twin_hget_slot (S := (relS c l z aC aT i).take 7) (s := .val (gN c i 0))
    (a := .var 6) (by simp [Atom.WS]) b8
    (fun ys m _ _ h => by
      have e6 := slot_val h (j := 6) rfl
      obtain ⟨-, hA⟩ := slot_adr h (j := 0) rfl
      simp only [Slot.ok, Atom.ev, e6, Int.toNat_natCast]
      have := hread m 0 (by omega) hA
      simpa using this)
  have b6 := twin_bind_slot (S := (relS c l z aC aT i).take 6)
    (s := .val ((aC + 3 * i : ℕ) : ℤ)) .add
    (a := .var 0) (b := .var 5) (by simp [Atom.WS]) (by simp [Atom.WS]) b7
    (fun ys m _ _ h => by
      have e5 := slot_val h (j := 5) rfl
      obtain ⟨e0, -⟩ := slot_adr h (j := 0) rfl
      simp only [Slot.ok, Atom.ev, Op.app, e5, e0]; push_cast; ring)
    (fun Z ys m _ _ h _ hM => by
      have e5 := slot_val h (j := 5) rfl
      obtain ⟨e0, hA⟩ := slot_adr h (j := 0) rfl
      simp only [Atom.ev, Op.app, e5, e0]
      rw [show (aC : ℤ) + 3 * (i : ℤ) = ((aC + 3 * i + 0 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
      exact lt_trans (hread m 0 (by omega) hA).2 hM.2.2.2)
  have b5 := twin_bind_slot (S := (relS c l z aC aT i).take 5)
    (s := .val (3 * i)) .mul
    (a := .var 4) (b := .lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) b6
    (fun ys m _ _ h => by
      have e4 := slot_val h (j := 4) rfl
      simp only [Slot.ok, Atom.ev, Op.app, e4]; ring)
    (fun Z ys m _ _ h _ hM => by
      have e4 := slot_val h (j := 4) rfl
      obtain ⟨-, hA⟩ := slot_adr h (j := 0) rfl
      simp only [Atom.ev, Op.app, e4]
      rw [show (i : ℤ) * 3 = ((3 * i : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      have := (hread m 0 (by omega) hA).2
      have := hM.2.2.2
      omega)
  refine TW5.weaken b5 (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ _ _ _ => by omega)
    (fun _ _ _ _ => le_rfl)
  exact congrArg (fun x => x ++ List.replicate z 0) (gate_out l (gI c i))

/-- **Relabelling through a table, with padding.** -/
theorem relab_twin (c : List (EG ℕ)) (l : List ℕ) (z aC aT : ℕ) (hc : ∀ g ∈ c, egOK l.length g) :
    IsTwin relabP 4 (fun xs m => xs = [(aC : ℤ), (c.length : ℤ), (aT : ℤ), (z : ℤ)] ∧
        HeapAt m aC (encC c) ∧ HeapAt m aT (encL l))
      (fun _ _ => encCz z (ECirc.map (fun w => l.getD w 0) c))
      (fun _ => 28 * (c.length + 1) * (z + 1)) (fun _ => 5) := by
  have hws : relabBody.WS 5 := (relab_gate [EG.H 0] [0] 0 0 0 0 (by simp [egOK]) (by simp)).ws
  have hb : IsTwin relabBody 5
      (fun ys m => ∃ i, i < c.length ∧ SlotsOK ((relS c l z aC aT i).take 5) ys m)
      (fun ys _ => relOut c l z (ys.getD 4 0).toNat) (fun _ => 26 + 4 * z) (fun _ => 5) :=
    TW4L.IsTwin.exists fun i => TW5.weaken
      (TW4L.IsTwin.guard (Q := i < c.length) hws fun hi => relab_gate c l z aC aT i hc hi)
      (fun _ _ _ h => ⟨h.1, h⟩)
      (fun ys m _ h => by
        have e4 := slot_val h.2 (j := 4) rfl
        simp only [e4, Int.toNat_natCast])
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  refine TW5.loop (.var 1) (by simp [Atom.WS]) hb
    (fun _ _ _ m' => HeapAt m' aC (encC c) ∧ HeapAt m' aT (encL l))
    (fun _ i => relOut c l z i) (fun _ _ _ h => h.2) ?_ ?_ ?_ (fun _ _ _ _ _ _ => le_rfl) rfl
  · rintro xs m i m' - ⟨rfl, -, -⟩ hi ⟨hA, hT⟩
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi
    refine ⟨⟨i, hi, ?_⟩, ?_, heapAt_run hA _ _, heapAt_run hT _ _⟩
    · show SlotsOK [.adr aC (encC c), .val c.length, .adr aT (encL l), .val z, .val i] _ m'
      exact ⟨⟨rfl, hA⟩, rfl, ⟨rfl, hT⟩, rfl, rfl, trivial⟩
    · rfl
  · rintro xs m - ⟨rfl, -, -⟩
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact encCz_map z _ c
  · rintro xs m - ⟨rfl, -, -⟩
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

end

end TW4

end TwinLX

end LinearQuerySynthesis
