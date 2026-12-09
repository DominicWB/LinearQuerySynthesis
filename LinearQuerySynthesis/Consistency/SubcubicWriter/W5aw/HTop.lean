import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseRefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseGates
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aw.HResolved
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aw.HPre

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! Supporting definitions and lemmas (`hgAtoms`, `body80`, `base_val`, `offA_val`, `body_core`, `circ_from_phases`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull HorW

/-- The 30 compact parameters, read from the level-83 environment. -/
def hgAtoms : List Atom :=
  [.var 1, .var 3, .var 2, .var 25, .var 20, .var 16, .var 73, .var 75, .var 28, .var 27, .var 30, .var 77,
    .var 76, .var 32, .var 58, .var 61, .var 65, .var 36, .var 79, .var 82, .var 12, .var 13, .var 3,
    .var 14, .var 15, .var 39, .lit 0, .var 40, .var 41, .var 35]

/-- **The body at level `80`**: the selector's gates at `next`, its pins to the heap (`80`–`82`), the
Horner gates. -/
def body80 (TS TP TH : LProg) : LProg :=
  .seq (TS.call 40 80 (idArgs 39 ++ [.var 44]))
    (matP 80 (shiftP (TP.call 40 80 (idArgs 39 ++ [.var 44])) 80 1) (TH.call 30 83 hgAtoms))

section Vals

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ)

theorem base_val : (hlay H b grid).base = bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length +
    ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 := by
  rw [base_eq]; ring

theorem offA_val : (hlay H b grid).offA = bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length +
    ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 +
      H.d * H.d * H.F.K.W * 6 := by
  rw [lay_offA, base_val]; ring

end Vals

/-- The body at level `80`. -/
theorem body_core {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b aG : ℕ)
    (grid : List ℕ) (aB aC : ℕ) {TG Tm TS TP TH : LProg} {Cg Cm Cs Cp Ch : ℕ} (hg : PhGTwin TG Cg)
    (hm : MakeTwin Tm Cm H aK aU aS)
    (hs : IsTwin TS 40 (fun xs mm => xs = frontArgs H aK aU ++ [(aS : ℤ), (HorW.nxt H b grid : ℤ)] ∧
        BuildQ H aK aU aS (frontArgs H aK aU ++ [(aS : ℤ)]) mm)
      (fun _ _ => encGtL (H.F.layout.mux (HorW.nxt H b grid) H.ds).gs)
      (fun _ => Cs * frontWork H)
      (fun _ => (frontNum H + HorW.nxt H b grid + Cs * frontWork H).size + frontLit H + Cs))
    (hp : IsTwin TP 40 (fun xs mm => xs = frontArgs H aK aU ++ [(aS : ℤ), (HorW.nxt H b grid : ℤ)] ∧
        BuildQ H aK aU aS (frontArgs H aK aU ++ [(aS : ℤ)]) mm)
      (fun _ _ => encL (H.F.layout.mux (HorW.nxt H b grid) H.ds).pins)
      (fun _ => Cp * frontWork H)
      (fun _ => (frontNum H + HorW.nxt H b grid + Cp * frontWork H).size + frontLit H + Cp))
    (hh : ∀ aP : ℕ, IsTwin TH 30 (fun xs mm => xs = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid mm)
      (fun _ _ => encGtL ((hlay H b grid).gates (H.F.stage.hor b grid).padded))
      (fun _ => Ch * frontWork H) (fun _ => hgB H b grid Ch))
    (C : ℕ) (hC : Cg + Cm + Cs + Cp + Ch + 400 ≤ C) :
    IsTwin (body80 TS TP TH) 80
      (fun ys m => ys = horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((HorW.nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ)] ++ [(((hlay H b grid).e : ℕ) : ℤ)] ++ [((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ)] ++ [((H.F.K.cost : ℕ) : ℤ)] ++ [((H.F.K.gs.length * 3 : ℕ) : ℤ)] ++ [((aK + H.F.K.gs.length * 3 : ℕ) : ℤ)] ∧ ((HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length)) ∧ HeapAt m aC [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)]))
      (fun _ _ => encGtL ((H.F.stage.hor b grid).circ (WiredScreenNumber.Stage.next H.F.layout b grid) H.ds))
      (fun _ => Cs * frontWork H + (Cp * frontWork H + 7 * (encL (H.F.layout.mux (HorW.nxt H b grid) H.ds).pins).length +
        Ch * frontWork H + 10)) (fun _ => horB H b C) := by
  have hQ : HP (fun m => (HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length)) ∧ HeapAt m aC [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)]) :=
    ((hp_horHeap H aK aU aS aG grid).and (hp_heapAt _ _)).and (hp_heapAt _ _)
  have hL : (horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((HorW.nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ)] ++ [(((hlay H b grid).e : ℕ) : ℤ)] ++ [((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ)] ++ [((H.F.K.cost : ℕ) : ℤ)] ++ [((H.F.K.gs.length * 3 : ℕ) : ℤ)] ++ [((aK + H.F.K.gs.length * 3 : ℕ) : ℤ)]).length = 80 := by
    simp only [horArgs, List.length_append, List.length_cons, List.length_nil, frontArgs_length]
  have hnx : ∀ m, HorHeap H aK aU aS aG grid m → ∀ c, c + Cg ≤ C →
      (frontNum H + HorW.nxt H b grid + c * frontWork H).size + frontLit H + c ≤ horB H b C := by
    intro m hpm c hc
    have h1 := next_le H aK aU aS b aG grid hg hpm
    unfold horB
    have := Nat.size_le_size (show frontNum H + HorW.nxt H b grid + c * frontWork H ≤
      frontNum H + b + C * frontWork H by nlinarith)
    omega
  have hargs : argVals (horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((HorW.nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ)] ++ [(((hlay H b grid).e : ℕ) : ℤ)] ++ [((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ)] ++ [((H.F.K.cost : ℕ) : ℤ)] ++ [((H.F.K.gs.length * 3 : ℕ) : ℤ)] ++ [((aK + H.F.K.gs.length * 3 : ℕ) : ℤ)]) (idArgs 39 ++ [.var 44]) = frontArgs H aK aU ++ [(aS : ℤ), (HorW.nxt H b grid : ℤ)] := by
    simp only [horArgs, List.append_assoc, List.cons_append, List.nil_append]
    rw [argVals, List.map_append, ← argVals, argVals_fa39]
    fsimp_hb
  have hS := callE (k := 80) (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((HorW.nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ)] ++ [(((hlay H b grid).e : ℕ) : ℤ)] ++ [((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ)] ++ [((H.F.K.cost : ℕ) : ℤ)] ++ [((H.F.K.gs.length * 3 : ℕ) : ℤ)] ++ [((aK + H.F.K.gs.length * 3 : ℕ) : ℤ)]) (B := horB H b C)
    (P := fun m => (HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length)) ∧ HeapAt m aC [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)]) hs (by simp [idArgs_length])
    (ws_args39 80 _ (by norm_num) (by simp [Atom.WS]))
    (fun a ha => by rw [lmax_args39 _ (by simp [Atom.lmax]) a ha]; omega)
    (fun m hpm => hnx m hpm.1.1 Cs (by omega)) hargs (fun _ hpm => hpm.1.1.1)
  have hP := callE (k := 80) (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((HorW.nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ)] ++ [(((hlay H b grid).e : ℕ) : ℤ)] ++ [((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ)] ++ [((H.F.K.cost : ℕ) : ℤ)] ++ [((H.F.K.gs.length * 3 : ℕ) : ℤ)] ++ [((aK + H.F.K.gs.length * 3 : ℕ) : ℤ)]) (B := horB H b C)
    (P := fun m => (HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length)) ∧ HeapAt m aC [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)]) hp (by simp [idArgs_length])
    (ws_args39 80 _ (by norm_num) (by simp [Atom.WS]))
    (fun a ha => by rw [lmax_args39 _ (by simp [Atom.lmax]) a ha]; omega)
    (fun m hpm => hnx m hpm.1.1 Cp (by omega)) hargs (fun _ hpm => hpm.1.1.1)
  have hH : ∀ aP : ℕ, IsTwin (TH.call 30 83 hgAtoms) 83
      (fun ys m => ys = horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((HorW.nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ)] ++ [(((hlay H b grid).e : ℕ) : ℤ)] ++ [((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ)] ++ [((H.F.K.cost : ℕ) : ℤ)] ++ [((H.F.K.gs.length * 3 : ℕ) : ℤ)] ++ [((aK + H.F.K.gs.length * 3 : ℕ) : ℤ)] ++ [((encL (H.F.layout.mux (HorW.nxt H b grid) H.ds).pins).length : ℤ),
          ((aP + (encL (H.F.layout.mux (HorW.nxt H b grid) H.ds).pins).length : ℕ) : ℤ), (aP : ℤ)] ∧
        (((HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (HorW.nxt H b grid) H.ds H.ds.length)) ∧ HeapAt m aC [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)]) ∧
          HeapAt m aP (encL (H.F.layout.mux (HorW.nxt H b grid) H.ds).pins)))
      (fun _ _ => encGtL ((hlay H b grid).gates (H.F.stage.hor b grid).padded))
      (fun _ => Ch * frontWork H) (fun _ => horB H b C) := fun aP =>
    callE (hh aP) (by simp [hgAtoms]) (by simp [hgAtoms, Atom.WS]) (by simp [hgAtoms, Atom.lmax])
      (fun m hpm => by
        have e1 := offZ_le H aK aU aS b aG grid hm hg hpm.1.1.1
        unfold hgB horB
        have := Nat.size_le_size (show frontNum H + (hlay H b grid).offZ + Ch * frontWork H ≤
          frontNum H + b + C * frontWork H by nlinarith)
        omega)
      (by
        simp only [hgArgs, base_val H b grid, offA_val H b grid]
        simp only [hgAtoms]
        fsimp_hb)
      (fun _ hpm => ⟨hpm.1.1.1.1.2.1.1, hpm.2, hpm.1.1.1.2⟩)
  have hmat := matE (k := 80) hQ hL hP hH
  have hseq := seqE hQ hS hmat
  exact omono hseq (encGtL_append _ _).symm

/-- **Conditional Horner-stage circuit twin (`circ_from_phases`)**: derives the `circ_twin_stmt` specification
from `phaseGates_twin_stmt` and `phaseRefs_twin_stmt` (discharged unconditionally as `circ_twin'` below). -/
theorem circ_from_phases (hPhase : FrontTwin.phaseGates_twin_stmt) (hRefs : FrontTwin.phaseRefs_twin_stmt) : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 42 (fun xs mm => xs = horArgs H aK aU aS b aG grid ∧ HorHeap H aK aU aS aG grid mm)
      (fun _ _ => encGtL ((H.F.stage.hor b grid).circ
        (WiredScreenNumber.Stage.next H.F.layout b grid) H.ds))
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + b + C * frontWork H).size + frontLit H + C) := by
  obtain ⟨TG, Cg, hg⟩ := hPhase
  obtain ⟨Tm, Cm, hm⟩ := BuildB.make_from_components
  obtain ⟨TS, Cs, hs⟩ := selGates_twin
  obtain ⟨TP, Cp, hp⟩ := muxPins_twin'
  obtain ⟨TH, Ch, hh⟩ := hg_from_refs hRefs
  refine ⟨preP TG Tm (body80 TS TP TH), Cg + Cm + Cs + Cp + Ch + 500,
    fun C₀ n p i H aK aU aS b aG grid hOK => ?_⟩
  have hb := fun aB aC => body_core H aK aU aS b aG grid aB aC hg (hm C₀ n p i H aK aU aS hOK)
    (hs C₀ n p i H aK aU aS (HorW.nxt H b grid) hOK) (hp C₀ n p i H aK aU aS (HorW.nxt H b grid) hOK)
    (fun aP => hh C₀ n p i H b aK aP aG grid hOK) (Cg + Cm + Cs + Cp + Ch + 500) (by omega)
  have h := pre_core H aK aU aS b aG grid hg (hm C₀ n p i H aK aU aS hOK) (Cg + Cm + Cs + Cp + Ch + 500)
    (by omega) hb
  refine wmono h ?_ le_rfl
  have h1 := kmm_le H
  have h2 := cntX_le_work H
  have h3 := one_le_work H
  have h4 : (encL (H.F.layout.mux (HorW.nxt H b grid) H.ds).pins).length ≤ 4 * frontWork H := by
    simp only [encL, List.length_map, mux_pins_length]
    omega
  nlinarith

/-- The statement is the target one. -/
theorem circ_twin' : FrontTwin.circ_twin_stmt := circ_from_phases FrontTwin.PhT.phase_gates_checked FrontTwin.PhT.phase_refs_checked

example : FrontTwin.circ_twin_stmt := circ_twin'

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis


