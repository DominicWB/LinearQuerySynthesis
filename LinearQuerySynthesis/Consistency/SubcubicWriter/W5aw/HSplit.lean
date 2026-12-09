import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aw.HFacts

set_option autoImplicit false

/-!
`circ = (S.mux next ds).gs ++ (hlay H b grid).gates padded` and
`gates = aGs ++ (zGs ++ (tail padded).gs)` (`ComplexFeedbackArrays.Layout.gates`). The selector's gates
are `HorW.selGates_twin`. The Horner gates run over **30 compact parameters** `hgArgs` (the
numbers of the layout, the kernel's numbers and addresses, the address `aP` of the selector's output
pins, the phase circuit's parameters) and the heap `HgHeap` (the kernel emission at `aK`, the
selector's pins at `aP`, the grid word at `aG`). Bit bound `hgB`: `(frontNum + offZ + C·frontWork).size + C`.

The program `hgP` combines P1–P4 to emit `encGtL ((hlay H b grid).gates padded)` (proved as
`hg_from_refs` with witness `hgP T1 T2 T3 T4` in `W5aw/HResolved.lean`, and assembled in `HTop.lean`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

noncomputable section

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull HorW

section Defs

variable {C₀ n p i : ℕ}

/-- **The 30 parameters of the Horner gates**, in this order: `D = H.d`, `s`, `dim i`, `K₁ + K₂`,
`outW`, `mixBits i` (`ea`), `phaseBits s K (tol+1)` (`ez`), the layout's `e`, the kernel's `W`, `k^h`,
`|gs|`, `cost`, `p + |gs|`, the iterations `m`, the layout's `base`, `offA`, `offZ`, the kernel
emission's address `aK` and the address `aK + 3 |gs|` of its output table, the selector pins' address
`aP`, then the phase circuit's parameters `phArgs (phA H b) aG grid` (`K, L, s, P, t, b, 0, aG, |grid|`)
and the phase word width `(phA H b).W`. -/
def hgArgs (H : ChildFrame C₀ n p i (final C₀ n p)) (b aK aP aG : ℕ) (grid : List ℕ) : List ℤ :=
  [(H.d : ℤ), (H.C.drop (i + 1) : ℤ), (dim H.C i : ℤ), ((H.C.K₁ + H.C.K₂ : ℕ) : ℤ), (H.F.layout.outW : ℤ),
    (H.C.mixBits i : ℤ), (Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℤ),
    ((hlay H b grid).e : ℤ), (H.F.K.W : ℤ), ((H.F.K.k ^ H.F.K.h : ℕ) : ℤ), (H.F.K.gs.length : ℤ),
    (H.F.K.cost : ℤ), ((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ), (Exec.stepIters (H.C.tolerance i + 1) : ℤ),
    ((hlay H b grid).base : ℤ), ((hlay H b grid).offA : ℤ), ((hlay H b grid).offZ : ℤ), (aK : ℤ),
    ((aK + H.F.K.gs.length * 3 : ℕ) : ℤ), (aP : ℤ),
    (H.C.K : ℤ), (H.C.L : ℤ), (H.C.drop (i + 1) : ℤ), (H.C.prime : ℤ), ((H.C.tolerance i + 1 : ℕ) : ℤ),
    (b : ℤ), ((0 : ℕ) : ℤ), (aG : ℤ), (grid.length : ℤ), ((WiredScreenNumber.Stage.template H.F.layout 0).W : ℤ)]

/--
 **The heap of the Horner gates**: the kernel emission at `aK`, the selector's output pins (at
`next b grid`) at `aP`, the grid word at `aG`.
-/
def HgHeap (H : ChildFrame C₀ n p i (final C₀ n p)) (b aK aP aG : ℕ) (grid : List ℕ) (mm : Mem) : Prop :=
  HeapAt mm aK (encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K)) ∧
    HeapAt mm aP (encL (H.F.layout.mux (nxt H b grid) H.ds).pins) ∧ HeapAt mm aG (encL grid)

/-- **The bit bound of the Horner gates**. -/
def hgB (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ) (C : ℕ) : ℕ :=
  (frontNum H + (hlay H b grid).offZ + C * frontWork H).size + C

/-- **The five ports of the feedback plan**, read at the kernel's width, one after the other. -/
def portsEnc (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ) : List ℤ :=
  encPort H.F.K.W (hlay H b grid).ports.A ++ encPort H.F.K.W (hlay H b grid).ports.B ++
    encPort H.F.K.W (hlay H b grid).ports.C ++ encPort H.F.K.W (hlay H b grid).ports.D ++
    encPort H.F.K.W (hlay H b grid).ports.Z

theorem hgArgs_length (H : ChildFrame C₀ n p i (final C₀ n p)) (b aK aP aG : ℕ) (grid : List ℕ) :
    (hgArgs H b aK aP aG grid).length = 30 := rfl

theorem hp_hgHeap (H : ChildFrame C₀ n p i (final C₀ n p)) (b aK aP aG : ℕ) (grid : List ℕ) :
    HP (HgHeap H b aK aP aG grid) :=
  (hp_heapAt _ _).and ((hp_heapAt _ _).and (hp_heapAt _ _))

theorem hgB_mono (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ) {C C' : ℕ} (h : C ≤ C') :
    hgB H b grid C ≤ hgB H b grid C' := by
  unfold hgB
  have := Nat.size_le_size (show frontNum H + (hlay H b grid).offZ + C * frontWork H ≤
    frontNum H + (hlay H b grid).offZ + C' * frontWork H from
    Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  omega

end Defs

/-! ## The four payload components -/

abbrev aGs_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aK aP aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 30 (fun xs mm => xs = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid mm)
      (fun _ _ => encGtL (hlay H b grid).aGs)
      (fun _ => C * frontWork H) (fun _ => hgB H b grid C)

abbrev zGs_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aK aP aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 30 (fun xs mm => xs = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid mm)
      (fun _ _ => encGtL (hlay H b grid).zGs)
      (fun _ => C * frontWork H) (fun _ => hgB H b grid C)

abbrev portsE_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aK aP aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 30 (fun xs mm => xs = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid mm)
      (fun _ _ => portsEnc H b grid)
      (fun _ => C * frontWork H) (fun _ => hgB H b grid C)

abbrev tail_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aK aP aG aR : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 31 (fun xs mm => xs = hgArgs H b aK aP aG grid ++ [(aR : ℤ)] ∧
        (HgHeap H b aK aP aG grid mm ∧ HeapAt mm aR (portsEnc H b grid)))
      (fun _ _ => encGtL ((hlay H b grid).tail (H.F.stage.hor b grid).padded).gs)
      (fun _ => C * frontWork H) (fun _ => hgB H b grid C)

/-! ## The Horner gates from the four parts -/

theorem encGtL_append (l₁ l₂ : List Gt) : encGtL (l₁ ++ l₂) = encGtL l₁ ++ encGtL l₂ := by
  simp only [encGtL, List.flatMap_append]

/-- The five ports have at most `20 · frontWork` numbers. -/
theorem portsEnc_length_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ) :
    (portsEnc H b grid).length ≤ 20 * frontWork H := by
  have ht : dim H.C i + H.C.drop (i + 1) ≤ frontDim H := by have := dimi_le H; unfold frontDim; omega
  have hx := ddw_le H ht (kW_le H)
  have hX := X_le_work H
  simp only [portsEnc, List.length_append, encPort_length, lay_d, lay_s]
  have : (dim H.C i + dim H.C i) * (dim H.C i + dim H.C i) * H.F.K.W +
      (dim H.C i + dim H.C i) * (H.C.drop (i + 1) + H.C.drop (i + 1)) * H.F.K.W +
      (H.C.drop (i + 1) + H.C.drop (i + 1)) * (dim H.C i + dim H.C i) * H.F.K.W +
      (H.C.drop (i + 1) + H.C.drop (i + 1)) * (H.C.drop (i + 1) + H.C.drop (i + 1)) * H.F.K.W +
      (H.C.drop (i + 1) + H.C.drop (i + 1)) * (H.C.drop (i + 1) + H.C.drop (i + 1)) * H.F.K.W ≤
      20 * ((dim H.C i + H.C.drop (i + 1)) * (dim H.C i + H.C.drop (i + 1)) * H.F.K.W) := by
    nlinarith [Nat.zero_le (dim H.C i * dim H.C i * H.F.K.W), Nat.zero_le (dim H.C i * H.C.drop (i + 1) * H.F.K.W),
      Nat.zero_le (H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W)]
  omega

theorem gates_enc {C : Config} (L : ComplexFeedbackArrays.Layout C)
    (h : side L.d L.s + side L.d L.s ≤ L.kernel.k ^ L.kernel.h) :
    encGtL (L.gates h) = encGtL L.aGs ++ (encGtL L.zGs ++ encGtL (L.tail h).gs) := by
  simp only [ComplexFeedbackArrays.Layout.gates, encGtL_append]

/-- The program: `P1; P2; let ports := P3; P4 ports`. -/
def hgP (T1 T2 T3 T4 : LProg) : LProg :=
  .seq T1 (.seq T2 (matP 30 (shiftP T3 30 1) (T4.call 31 33 (idArgs 30 ++ [.var 32]))))


end

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
