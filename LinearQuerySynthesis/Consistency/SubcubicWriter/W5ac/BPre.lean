import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BBound

set_option autoImplicit false

/-! Supporting definitions and lemmas (`DecH`, `FrontH`, `PortH`, `p5`, `p4`, `p3`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace BuildB

open IBC IBC.LP IBC.LP.BuildB IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

/-!  ## The target twins used -/

/--  The body of `decode_twin`. -/
def DecH (T : LProg) (C : ℕ) : Prop := ∀ (m g K : ℕ) (w : Fin K → ZMod 2) (a : ℕ),
    IsTwin T 4 (fun xs mm => xs = [(m : ℤ), (g : ℤ), (K : ℤ), (a : ℤ)] ∧ HeapAt mm a (RowsTwin.encBits w))
      (fun _ _ => RowsTwin.encGs (GateFields.decode m g w))
      (fun _ => C * (g + 1) * (K + 1)) (fun _ => (m + 1).size + C)

/--  The body of `front_twin`. -/
def FrontH (T : LProg) (C : ℕ) : Prop := ∀ (Cf : Config) (L : WiredRowsCandidate.Layout Cf)
    (m g w₀ : ℕ) (src : ℕ → List ℕ) (aU aP aR : ℕ), RowsTwin.CandOK L m g w₀ src →
    IsTwin T 18 (fun xs mm => xs = RowsTwin.candArgs L m g w₀ aU aP aR ∧ RowsTwin.CandHeap L src aU aP aR mm)
      (fun _ _ => encGtL L.front)
      (fun _ => C * RowsTwin.candWork L g)
      (fun _ => (RowsTwin.candNums L w₀ + C * RowsTwin.candWork L g).size + C)

/--  The body of `port_twin`. -/
def PortH (T : LProg) (C : ℕ) : Prop := ∀ (Cf : Config) (L : WiredRowsCandidate.Layout Cf)
    (m g w₀ : ℕ) (src : ℕ → List ℕ) (aU aP aR : ℕ), RowsTwin.CandOK L m g w₀ src →
    IsTwin T 18 (fun xs mm => xs = RowsTwin.candArgs L m g w₀ aU aP aR ∧ RowsTwin.CandHeap L src aU aP aR mm)
      (fun _ _ => encPort L.V L.P)
      (fun _ => C * RowsTwin.candWork L g)
      (fun _ => (RowsTwin.candNums L w₀ + C * RowsTwin.candWork L g).size + C)

/-! ## The prefix in pieces -/

def p5 (tail : LProg) : LProg :=
  .bind .div (.var 53) (.lit 3) <| .bind .add (.var 39) (.var 57) <| .bind .mul (.var 30) (.lit 3) <|
    .bind .add (.var 36) (.var 59) tail

def p4 (Tport tail : LProg) : LProg := matP 54 (shiftP (Tport.call 18 54 candA) 54 1) (p5 tail)

def p3 (Tfront Tport tail : LProg) : LProg := .count (Tfront.call 18 54 candA) (p4 Tport tail)

def p2 (Tfront Tport tail : LProg) : LProg :=
  .bind .div (.var 47) (.lit 3) <| .bind .add (.var 48) (.var 48) <| .bind .add (.var 19) (.var 16) <|
    .bind .add (.var 50) (.var 49) <| .bind .add (.var 51) (.lit 4) (p3 Tfront Tport tail)

def p1 (Tdec Tfront Tport tail : LProg) : LProg :=
  .count (Tdec.call 4 48 [.var 24, .var 23, .var 25, .var 45]) (p2 Tfront Tport tail)

def p0 (Tdec Tfront Tport tail : LProg) : LProg :=
  .bind .mul (.var 40) (.var 25) <| .bind .add (.var 37) (.var 44) <| .bind .add (.var 19) (.lit 2) <|
    p1 Tdec Tfront Tport tail

theorem preP_eq (Tdec Tfront Tport tail : LProg) :
    preP Tdec Tfront Tport tail = matP 41 (shiftP rowT 41 1) (p0 Tdec Tfront Tport tail) := rfl

/-- Reading the builder's lists. -/
macro "evalL" : tactic => `(tactic| simp only [L6, L5, L4, L3, L2, L1, X0, frontArgs, frontPub, encL,
  List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
  Atom.ev, argVals, Op.app])

noncomputable section

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b j : ℕ)

/-! ## Lengths and heap facts -/

theorem X0_length : (X0 H aK aU aS b j).length = 41 := by
  simp only [X0, List.length_append, List.length_cons, List.length_nil, frontArgs_length]

theorem L1_length (aR : ℕ) : (L1 H aK aU aS b j aR).length = 44 := by
  simp only [L1, X0, List.length_append, List.length_cons, List.length_nil, frontArgs_length]

theorem L2_length (aR : ℕ) : (L2 H aK aU aS b j aR).length = 47 := by
  simp only [L2, L1, X0, List.length_append, List.length_cons, List.length_nil, frontArgs_length]

theorem L3_length (aR : ℕ) : (L3 H aK aU aS b j aR).length = 48 := by
  simp only [L3, L2, L1, X0, List.length_append, List.length_cons, List.length_nil, frontArgs_length]

theorem L4_length (aR : ℕ) : (L4 H aK aU aS b j aR).length = 53 := by
  simp only [L4, L3, L2, L1, X0, List.length_append, List.length_cons, List.length_nil, frontArgs_length]

theorem L5_length (aR : ℕ) : (L5 H aK aU aS b j aR).length = 54 := by
  simp only [L5, L4, L3, L2, L1, X0, List.length_append, List.length_cons, List.length_nil, frontArgs_length]

theorem hm_Q0 : HM (Q0 H aK aU aS) :=
  HM.and (HM.and (hm_heapAt _ _) (hm_heapAt _ _)) (hm_heapAt _ _)

theorem hm_Q1 (aR : ℕ) : HM (Q1 H aK aU aS aR) := HM.and (hm_Q0 H aK aU aS) (hm_heapAt _ _)

theorem hm_Q2 (aR aA : ℕ) : HM (Q2 H aK aU aS b j aR aA) := HM.and (hm_Q1 H aK aU aS aR) (hm_heapAt _ _)

theorem q0_kern {m : Mem} (h : Q0 H aK aU aS m) : aK + H.F.K.gs.length * 3 ≤ m.heap.length := by
  have := h.1.1.1
  rw [List.length_append, encGtL_length] at this
  omega

theorem q0_codes {m : Mem} (h : Q0 H aK aU aS m) (hj : j < H.ds.length) :
    aU + j * KK H + KK H ≤ m.heap.length := by
  have h1 := heapAt_end RowsTwin.encBits (KK H) (fun x => encBits_length x) h.1.2
  have h2 : (j + 1) * KK H ≤ H.ds.length * KK H := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at h2
  omega

theorem q0_code {m : Mem} (h : Q0 H aK aU aS m) (hj : j < H.ds.length) :
    HeapAt m (aU + j * KK H) (RowsTwin.encBits (cu H j)) :=
  heapAt_block RowsTwin.encBits (KK H) (fun x => encBits_length x) h.1.2 0 hj

theorem candHeap {aR : ℕ} (hok : FrontOK H) (hj : j < H.ds.length) {m : Mem} (h : Q1 H aK aU aS aR m) :
    RowsTwin.CandHeap (LL H b j) H.F.layout.source (aU + j * KK H) aS aR m := by
  refine ⟨q0_code H aK aU aS j h.1 hj, h.1.2, ?_⟩
  rw [rowTab_eq (LL H b j) hok.perm]
  exact h.2

/-! ## Bounds on the numbers -/

theorem fw_le : frontWid H + 1 ≤ candW H := by
  obtain ⟨-, -, -, h4⟩ := candW_ge H
  have hY : 1 ≤ frontDim H ^ 2 := Nat.one_le_pow _ _ (by have := (dim_ge H).1; omega)
  calc frontWid H + 1 ≤ (frontWid H + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    _ ≤ frontDim H ^ 2 * (frontWid H + 1) ^ 4 := Nat.le_mul_of_pos_left _ hY
    _ ≤ _ := h4

theorem fd_le : frontDim H ≤ candW H := by
  obtain ⟨-, -, -, h4⟩ := candW_ge H
  calc frontDim H ≤ frontDim H ^ 2 := Nat.le_self_pow (by norm_num) _
    _ ≤ frontDim H ^ 2 * (frontWid H + 1) ^ 4 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    _ ≤ _ := h4

theorem candNums_le : RowsTwin.candNums (LL H b j) (H.F.layout.w + 2) + H.F.layout.outW ≤ b + 3 + 2 * candW H := by
  have w0 := wid_ge H
  have d0 := dim_le H
  have d1 := (dim_ge H).1
  have f1 := fw_le H
  have f2 := fd_le H
  have e : RowsTwin.candNums (LL H b j) (H.F.layout.w + 2) =
      b + 0 + 1 + H.e + H.C.testBits i + dim H.C i + (H.F.layout.w + 2) := rfl
  rw [e]
  omega

theorem natAbs_N {K₀ x Z : ℕ} (hx : x ≤ frontNum H + b + K₀ * candW H) (hZ : Btot H b K₀ ≤ Z) :
    ((x : ℤ)).natAbs < 2 ^ Z :=
  natAbs_lt_of_le_size hx (by unfold Btot at hZ; omega)

theorem natAbs_heap {x Z : ℕ} {m : Mem} {W : ℕ} (hx : x ≤ m.heap.length) (h : m.heap.length + W < 2 ^ Z) :
    ((x : ℤ)).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]; omega

theorem size_Btot {K₀ x c : ℕ} (hx : x ≤ frontNum H + b + K₀ * candW H) (hc : c ≤ K₀) :
    x.size + c ≤ Btot H b K₀ := by
  have := Nat.size_le_size hx
  unfold Btot; omega

/--  The front is short: the twin writes it with work `Ca · candWork` (read at a witness heap). -/
theorem fr_le {Tfront : LProg} {Ca : ℕ} (hfront : FrontH Tfront Ca) :
    3 * fr H b j ≤ Ca * RowsTwin.candWork (LL H b j) (stp H) := by
  have key : ∀ (u w r : List ℤ), u = RowsTwin.encBits (LL H b j).code →
      w = RowsTwin.encWords (WiredRows.cells (LL H b j).d (LL H b j).d) H.F.layout.source →
      r = encL (List.ofFn fun x : Fin (LL H b j).s =>
        ((WiredRowsPort.row (LL H b j).bank (LL H b j).level x : Fin (LL H b j).d) : ℕ)) →
      3 * fr H b j ≤ Ca * RowsTwin.candWork (LL H b j) (stp H) := by
    intro u w r eu ew er
    have h0 : HeapAt (⟨[], u ++ (w ++ r)⟩ : Mem) 0 (u ++ (w ++ r)) := by
      have := (topAt_append [] [] (u ++ (w ++ r))).1; simpa using this
    have hU : HeapAt (⟨[], u ++ (w ++ r)⟩ : Mem) 0 u := TW5.heapAt_take h0
    have hW : HeapAt (⟨[], u ++ (w ++ r)⟩ : Mem) u.length w := by
      simpa using TW5.heapAt_take (TW5.heapAt_drop h0)
    have hR : HeapAt (⟨[], u ++ (w ++ r)⟩ : Mem) (u.length + w.length) r := by
      have := TW5.heapAt_drop (TW5.heapAt_drop h0); simpa using this
    have hT := hfront _ (LL H b j) (GateBank.wires H.C i) (stp H) (H.F.layout.w + 2) H.F.layout.source 0
      u.length (u.length + w.length) (candOK H b j)
    have hl : (RowsTwin.candArgs (LL H b j) (GateBank.wires H.C i) (stp H) (H.F.layout.w + 2) 0 u.length
        (u.length + w.length)).length = 18 := rfl
    have hp : RowsTwin.candArgs (LL H b j) (GateBank.wires H.C i) (stp H) (H.F.layout.w + 2) 0 u.length
        (u.length + w.length) = RowsTwin.candArgs (LL H b j) (GateBank.wires H.C i) (stp H) (H.F.layout.w + 2) 0
        u.length (u.length + w.length) ∧
        RowsTwin.CandHeap (LL H b j) H.F.layout.source 0 u.length (u.length + w.length) ⟨[], u ++ (w ++ r)⟩ := by
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [← eu]; exact hU
      · rw [← ew]; exact hW
      · rw [← er]; exact hR
    have l1 := run_len_work Tfront (RowsTwin.candArgs (LL H b j) (GateBank.wires H.C i) (stp H)
      (H.F.layout.w + 2) 0 u.length (u.length + w.length)) ⟨[], u ++ (w ++ r)⟩
    have l2 := hT.work _ _ hl hp
    rw [hT.run _ _ hl hp] at l1
    simp only [List.nil_append, List.length_nil, encGtL_length] at l1
    simp only [fr]
    omega
  exact key _ _ _ rfl rfl rfl

end

end BuildB

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
