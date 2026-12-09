import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ad.HLay

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
`(H.F.stage.hor b grid).afterPins (next b grid) ds V` is the value of `childPins_twin_concrete` at
the fields of the Horner layout (`afterPins_eq`, by definition). The program computes those fields
from the parameters: it counts the phase gates (`phaseGates_twin_stmt`, three numbers a gate) for
`next = b + |phase gates|`, writes the bases of the selector (`HBases`, using `make_twin_explicit`),
reads the last one `t`, and forms `offZ = t + 2 + 3 (1 + K + m) |ds| + 6 d d W + 6 s s W` (`offZ_eq`),
the exponent `e = max mixBits (phaseBits s K t)` (the doubling fold `clogP` for `clog 2 s`), the
kernel cost and the address of the kernel's output table, then calls `childPins_twin_concrete`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull

/-! ## Shapes of the target twins used -/

/-- Interface predicate for `phaseGates_twin_stmt`. -/
abbrev PhGTwin (TG : LProg) (Cg : ℕ) : Prop := ∀ (A : WiredPhase.Layout) (ws : List ℕ) (aW : ℕ),
    IsTwin TG 9 (fun xs mm => xs = phArgs A aW ws ∧ HeapAt mm aW (encL ws))
      (fun _ _ => encGtL (A.numbered ws).gates)
      (fun _ => Cg * phWork A)
      (fun _ => (A.base + A.z₀ + A.P + A.t + Cg * phWork A).size + Cg)

/-- Interface predicate for `childPins_twin_concrete`. -/
abbrev ChildTwin (TK : LProg) (Cc : ℕ) : Prop := ∀ (K : Kernel) (d s base z o e m grid V : ℕ)
    (R : Ports d s) (H : side d s + side d s ≤ K.k ^ K.h) (aK : ℕ),
    IsTwin TK 13 (fun xs mm => xs = [(K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.cost : ℤ),
          ((K.p + K.gs.length : ℕ) : ℤ), (d : ℤ), (s : ℤ), (base : ℤ), (e : ℤ), (m : ℤ), (grid : ℤ),
          (V : ℤ), (z : ℤ), (aK : ℤ)] ∧ HeapAt mm aK (encPort K.W (kOut K)))
      (fun _ _ => encAP (fun i j k => outWord K base z o e m grid V R H (decide (k ≠ 0)) i j))
      (fun _ => Cc * (d * d * (K.W + V + 1) + 1))
      (fun _ => ((K.k ^ K.h + 1) * (K.k ^ K.h + 1) * (K.W + 1) + base + (m + 1) * K.cost + K.p +
        K.gs.length + (m + 1) * (e + e) + grid + V + d + s).size + Cc)

/-! ## Bit-bound helpers -/

theorem wb {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b C : ℕ) {k : ℕ} (hk : k ≤ C)
    {P : Mem → Prop} {x : ℕ} (h : ∀ m, P m → x ≤ b + k * frontWork H) :
    ∀ Z m, P m → horB H b C ≤ Z → MemB Z m → ((x : ℤ)).natAbs < 2 ^ Z :=
  natB_hor H b C x (fun m hp => (h m hp).trans (by have := Nat.mul_le_mul_right (frontWork H) hk; omega))

theorem size_le_horB' {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b C x c : ℕ)
    (hx : x ≤ frontNum H + b + C * frontWork H) (hc : c ≤ C) : x.size + c ≤ horB H b C := by
  unfold horB
  have := Nat.size_le_size hx
  omega

section Facts

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem le_dimF {H : ChildFrame C₀ n p i (final C₀ n p)} : H.d ≤ frontDim H := by unfold frontDim; omega

theorem mm_le : WiredChoice.matrixWidth H.d H.F.layout.outW ≤ 2 * frontX H := by
  have := ddw_le H (d := H.d) (w := H.F.layout.outW) le_dimF (outW_le H)
  unfold WiredChoice.matrixWidth
  nlinarith

theorem kmmD_le : (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length ≤
    4 * frontWork H := by
  have h1 := kmm_le H
  have h2 : H.ds.length ≤ frontCnt H := by have := cnt_ds H; omega
  calc _ ≤ 4 * (frontCnt H * frontX H) * frontCnt H := Nat.mul_le_mul h1 h2
    _ = 4 * (frontCnt H * frontCnt H * frontX H) := by ring
    _ ≤ 4 * frontWork H := Nat.mul_le_mul_left _ (cntX_le H)

theorem ss_le : H.C.drop (i + 1) * H.C.drop (i + 1) ≤ frontX H := by
  have := ddw_le H (d := H.C.drop (i + 1)) (w := 1) (by unfold frontDim; omega) (by unfold frontWid; omega)
  simpa using this

theorem ssw_le : H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W ≤ frontX H :=
  ddw_le H (by unfold frontDim; omega) (kW_le H)

theorem tolK_le : H.C.tolerance i + 1 ≤ frontWork H ∧ H.C.K ≤ frontWork H := by
  have h1 : H.C.tolerance i + 1 ≤ frontWid H := by unfold frontWid; omega
  have h2 : H.C.K ≤ frontCnt H := by unfold frontCnt; omega
  have h3 := wid_le_X H
  have h4 := X_le_work H
  have h5 : frontCnt H ≤ frontWork H := by
    have := cntX_le_work H
    have := frontX_pos H
    nlinarith
  omega

theorem ph_le : Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) ≤ frontWork H := by
  have h1 : Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) ≤
      (WiredScreenNumber.Stage.template H.F.layout 0).W := by
    show _ ≤ (H.C.L + 2).size + 2 * H.C.K + 3 * Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) + 10
    omega
  have h2 : (WiredScreenNumber.Stage.template H.F.layout 0).W ≤ frontWid H := by unfold frontWid; omega
  have := wid_le_X H
  have := X_le_work H
  omega

theorem e_le (b : ℕ) (grid : List ℕ) : (hlay H b grid).e ≤ frontWork H := by
  rw [lay_e]
  have h1 : H.C.mixBits i ≤ frontWid H := by unfold frontWid; omega
  have := wid_le_X H
  have := X_le_work H
  have := ph_le H
  omega

theorem cost_le : H.F.K.cost ≤ frontWork H := by
  have h1 : H.F.K.cost ≤ frontKer H := by unfold frontKer; omega
  have := ker_le_X H
  have := X_le_work H
  omega

theorem kgs_addr (aK : ℕ) {m : Mem}
    (h : HeapAt m aK (encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K))) :
    aK + H.F.K.gs.length * 3 ≤ m.heap.length := by
  have := h.1
  simp only [List.length_append, encGtL_length] at this
  omega

end Facts

/-! ## The program -/

/-- The arguments of the phase circuit (level `43`). -/
def phAtoms : List Atom := [.var 12, .var 13, .var 3, .var 14, .var 15, .var 39, .lit 0, .var 40, .var 41]

/-- The arguments of the child words (level `80`). -/
def chAtoms : List Atom := [.var 28, .var 27, .var 77, .var 76, .var 2, .var 3, .var 65, .var 75, .var 32,
  .var 33, .var 22, .lit 0, .var 79]

/-- Levels `69`–`79` and the call of the child words. -/
def afterC (TK : LProg) : LProg := (.hget (.var 68) (.bind .add (.var 15) (.var 12) (.bind .add (.var 70) (.var 12) (.bind .add (.var 71) (.lit 11) (.bind .add (.var 72) (.var 69) (.bind .monus (.var 73) (.var 16) (.bind .add (.var 16) (.var 74) (.bind .add (.var 29) (.var 30) (.bind .add (.var 76) (.lit 1) (.bind .mul (.var 30) (.lit 3) (.bind .add (.var 36) (.var 78) (TK.call 13 80 chAtoms))))))))))))

/-- Levels `58`–`65`, then `clog 2 s` to the heap (`66`–`68`). -/
def afterB2 (TK : LProg) : LProg := (.bind .add (.var 57) (.lit 2) (.bind .mul (.var 50) (.var 28) (.bind .mul (.var 59) (.lit 6) (.bind .add (.var 58) (.var 60) (.bind .mul (.var 3) (.var 3) (.bind .mul (.var 62) (.var 28) (.bind .mul (.var 63) (.lit 6) (.bind .add (.var 61) (.var 64) (matP 66 (shiftP (clogP.call 1 66 [.var 3]) 66 1) (afterC TK))))))))))

/-- Levels `48`–`57`. -/
def afterB (TK : LProg) : LProg := (.bind .add (.var 47) (.var 26) (.hget (.var 48) (.bind .mul (.var 1) (.var 1) (.bind .mul (.var 50) (.var 20) (.bind .add (.var 51) (.var 51) (.bind .add (.var 25) (.var 52) (.bind .add (.var 53) (.lit 1) (.bind .mul (.var 54) (.var 26) (.bind .mul (.var 55) (.lit 3) (.bind .add (.var 49) (.var 56) (afterB2 TK)))))))))))

/-- **The program**: count the phase gates (`42`), `|phase|` (`43`), `next` (`44`), the bases to the
heap (`45`–`47`), then `afterB`. -/
def afterP (TG Tm TK : LProg) : LProg :=
  .count (TG.call 9 43 phAtoms)
    (.bind .div (.var 42) (.lit 3)
      (.bind .add (.var 39) (.var 43)
        (matP 45 (shiftP ((basesP Tm).call 40 45 (idArgs 39 ++ [.var 44])) 45 1) (afterB TK))))

/-! ## Pieces of the proof -/

section Pieces

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b aG : ℕ) (grid : List ℕ)

/-- The phase gates fit `b + Cg · frontWork`. -/
theorem ph_count {TG : LProg} {Cg : ℕ} (hg : PhGTwin TG Cg) {m : Mem} (hp : HorHeap H aK aU aS aG grid m) :
    ((phA H b).numbered grid).gates.length ≤ Cg * frontWork H := by
  have h := out_len_le (hg (phA H b) grid aG) (xs := phArgs (phA H b) aG grid) (m := m)
    (by simp [phArgs]) ⟨rfl, hp.2⟩
  rw [encGtL_length] at h
  have := Nat.mul_le_mul_left Cg (phWork_le H b)
  omega

theorem next_le {TG : LProg} {Cg : ℕ} (hg : PhGTwin TG Cg) {m : Mem} (hp : HorHeap H aK aU aS aG grid m) :
    nxt H b grid ≤ b + Cg * frontWork H := by
  rw [next_eq]; have := ph_count H aK aU aS b aG grid hg hp; omega

theorem t_le {TG Tm : LProg} {Cg Cm : ℕ} (hg : PhGTwin TG Cg) (hm : MakeTwin Tm Cm H aK aU aS) {m : Mem}
    (hp : HorHeap H aK aU aS aG grid m) :
    bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + Cm * candW H ≤ b + (Cg + Cm) * frontWork H := by
  have h1 := bseq_le_work hm hp.1 (nxt H b grid) H.ds.length le_rfl
  have h2 := next_le H aK aU aS b aG grid hg hp
  nlinarith

theorem offZ_le {TG Tm : LProg} {Cg Cm : ℕ} (hm : MakeTwin Tm Cm H aK aU aS) (hg : PhGTwin TG Cg) {m : Mem}
    (hp : HorHeap H aK aU aS aG grid m) : (hlay H b grid).offZ ≤ b + (Cg + Cm + 26) * frontWork H := by
  rw [offZ_eq]
  have h1 := t_le H aK aU aS b aG grid hg hm hp
  have h2 := kmmD_le H
  have h3 := ddw_le H (d := H.d) (w := H.F.K.W) le_dimF (kW_le H)
  have h4 := ssw_le H
  have h5 := X_le_work H
  have h6 := one_le_work H
  nlinarith

/-- Reading `t`, the last base (level `48` holds its address). -/
theorem rdT (aB : ℕ) {L : List ℤ} {Q : Mem → Prop}
    (he : (Atom.var 48).ev L = ((aB + H.ds.length : ℕ) : ℤ)) :
    ∀ m, (Q m ∧ HeapAt m aB (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length)) →
      ((Atom.var 48).ev L).toNat < m.heap.length ∧ m.heap.getD ((Atom.var 48).ev L).toNat 0 =
        ((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ) := by
  intro m hp
  rw [he, Int.toNat_natCast]
  have hc := heapAt_cell hp.2 (j := H.ds.length) (by rw [bst_length]; omega)
  exact ⟨hc.1, hc.2.trans (bst_getD _ _ _ _ _ le_rfl)⟩

/-- Reading `clog 2 s` (level `68` holds its address). -/
theorem rdC (aC : ℕ) {L : List ℤ} {Q : Mem → Prop} (he : (Atom.var 68).ev L = (aC : ℤ)) :
    ∀ m, (Q m ∧ HeapAt m aC [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ),
        ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)]) →
      ((Atom.var 68).ev L).toNat < m.heap.length ∧ m.heap.getD ((Atom.var 68).ev L).toNat 0 =
        ((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ) := by
  intro m hp
  rw [he, Int.toNat_natCast]
  have hc := heapAt_cell hp.2 (j := 0) (by simp)
  simp only [Nat.add_zero] at hc
  exact ⟨hc.1, hc.2.trans rfl⟩

/--  The call of the child words (level `80`). -/
theorem callC (aB aC : ℕ) {TG Tm TK : LProg} {Cg Cm Cc : ℕ} (hg : PhGTwin TG Cg)
    (hm : MakeTwin Tm Cm H aK aU aS) (hk : ChildTwin TK Cc) (C : ℕ) (hC : Cg + Cm + 2 * Cc + 400 ≤ C)
    {L : List ℤ}
    (hv : argVals L chAtoms = [(H.F.K.W : ℤ), ((H.F.K.k ^ H.F.K.h : ℕ) : ℤ), (H.F.K.cost : ℤ),
      ((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ), (dim H.C i : ℤ), (H.C.drop (i + 1) : ℤ),
      ((hlay H b grid).offZ : ℤ), ((hlay H b grid).e : ℤ), (Exec.stepIters (H.C.tolerance i + 1) : ℤ),
      (Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) : ℤ), (H.V : ℤ), ((0 : ℕ) : ℤ),
      ((aK + H.F.K.gs.length * 3 : ℕ) : ℤ)]) :
    IsTwin (TK.call 13 80 chAtoms) 80
      (fun ys m => ys = L ∧ (((HorHeap H aK aU aS aG grid m ∧
        HeapAt m aB (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length)) ∧
        HeapAt m aC [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)])))
      (fun _ _ => encAP ((H.F.stage.hor b grid).afterPins (nxt H b grid) H.ds H.V))
      (fun _ => Cc * (dim H.C i * dim H.C i * (H.F.K.W + H.V + 1) + 1)) (fun _ => horB H b C) := by
  have hK := hk H.F.K (dim H.C i) (H.C.drop (i + 1)) (hlay H b grid).offZ 0 1 (hlay H b grid).e
    (Exec.stepIters (H.C.tolerance i + 1)) (Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1))
    H.V (hlay H b grid).ports (H.F.stage.hor b grid).padded (aK + H.F.K.gs.length * 3)
  refine omono (callE hK rfl (by simp [chAtoms, Atom.WS]) (fun a ha => ?_) ?_ (by rw [hv]) ?_)
    (congrArg encAP (afterPins_eq H b grid).symm)
  · simp only [chAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Atom.lmax]
  · intro m hp
    have e1 := offZ_le H aK aU aS b aG grid hm hg hp.1.1
    have e2 := e_le H b grid
    have e3 := cost_le H
    have e4 : (H.F.K.k ^ H.F.K.h + 1) * (H.F.K.k ^ H.F.K.h + 1) * (H.F.K.W + 1) ≤ frontWork H := by
      have : (H.F.K.k ^ H.F.K.h + 1) * (H.F.K.k ^ H.F.K.h + 1) * (H.F.K.W + 1) ≤ frontKer H := by
        unfold frontKer; rw [sq]; omega
      have := ker_le_X H; have := X_le_work H; omega
    have e5 : Exec.stepIters (H.C.tolerance i + 1) + 1 ≤ frontCnt H := by unfold frontCnt; omega
    have e6 : Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) + H.V + dim H.C i +
        H.C.drop (i + 1) ≤ 2 * frontWork H := by
      have : Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) + H.V ≤ frontWid H := by
        unfold frontWid; omega
      have h7 : dim H.C i + H.C.drop (i + 1) ≤ frontDim H := by
        have := dimi_le H; unfold frontDim; omega
      have := wid_le_X H; have := dimF_le_X H; have := X_le_work H; omega
    have e7 : (Exec.stepIters (H.C.tolerance i + 1) + 1) * H.F.K.cost ≤ frontWork H := by
      have : H.F.K.cost ≤ frontX H := by
        have : H.F.K.cost ≤ frontKer H := by unfold frontKer; omega
        have := ker_le_X H; omega
      calc _ ≤ frontCnt H * frontX H := Nat.mul_le_mul e5 this
        _ ≤ frontWork H := cntX_le_work H
    have e8 : (Exec.stepIters (H.C.tolerance i + 1) + 1) * ((hlay H b grid).e + (hlay H b grid).e) ≤
        2 * frontWork H := by
      have : (hlay H b grid).e ≤ frontX H := by
        rw [lay_e]
        have h1 : H.C.mixBits i ≤ frontWid H := by unfold frontWid; omega
        have h2 : Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) ≤ frontWid H := by
          have : Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) ≤
              (WiredScreenNumber.Stage.template H.F.layout 0).W := by
            show _ ≤ (H.C.L + 2).size + 2 * H.C.K + 3 * Exec.phaseBits (H.C.drop (i + 1)) H.C.K
              (H.C.tolerance i + 1) + 10
            omega
          unfold frontWid; omega
        have := wid_le_X H; omega
      calc _ ≤ frontCnt H * (2 * frontX H) := Nat.mul_le_mul e5 (by omega)
        _ = 2 * (frontCnt H * frontX H) := by ring
        _ ≤ 2 * frontWork H := Nat.mul_le_mul_left _ (cntX_le_work H)
    have e9 : H.F.K.p + H.F.K.gs.length ≤ frontWork H := by
      have := cost_le H; simp only [ComplexWireChain.Kernel.cost] at this; omega
    refine size_le_horB H b C _ _ ?_ (by omega)
    have : (Cg + Cm + 26) * frontWork H + 8 * frontWork H ≤ C * frontWork H := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · intro m hp
    have h := TW5.heapAt_drop hp.1.1.1.2.1.1
    rwa [encGtL_length, mul_comm] at h

end Pieces

theorem phArgs_eq {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aG : ℕ) (grid : List ℕ) :
    phArgs (phA H b) aG grid = [(H.C.K : ℤ), (H.C.L : ℤ), (H.C.drop (i + 1) : ℤ), (H.C.prime : ℤ),
      ((H.C.tolerance i + 1 : ℕ) : ℤ), (b : ℤ), ((0 : ℕ) : ℤ), (aG : ℤ), (grid.length : ℤ)] := rfl

/-! ## The core, in three parts -/

/-- Levels `69`–`80`: `clog 2 s`, the exponent, the kernel numbers, the child words. -/
theorem after_partC {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b aG : ℕ)
    (grid : List ℕ) (aB aC : ℕ) {TG Tm TK : LProg} {Cg Cm Cc : ℕ} (hg : PhGTwin TG Cg)
    (hm : MakeTwin Tm Cm H aK aU aS) (hk : ChildTwin TK Cc) (C : ℕ) (hC : Cg + Cm + 2 * Cc + 400 ≤ C) :
    IsTwin (afterC TK) 69
      (fun ys m => ys = horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ∧ ((HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length)) ∧ HeapAt m aC [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)]))
      (fun _ _ => encAP ((H.F.stage.hor b grid).afterPins (nxt H b grid) H.ds H.V))
      (fun _ => (12 + Cc * (dim H.C i * dim H.C i * (H.F.K.W + H.V + 1) + 1))) (fun _ => horB H b C) := by
  have rd69 := rdC H aC (Q := fun m => HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length)) (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)]) (by fsimp_hb)
  have hcall := callC H aK aU aS b aG grid aB aC hg hm hk C hC (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ)] ++ [(((hlay H b grid).e : ℕ) : ℤ)] ++ [((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ)] ++ [((H.F.K.cost : ℕ) : ℤ)] ++ [((H.F.K.gs.length * 3 : ℕ) : ℤ)] ++ [((aK + H.F.K.gs.length * 3 : ℕ) : ℤ)]) (by simp only [chAtoms]; fsimp_hb)
  have h : IsTwin (afterC TK) 69
      (fun ys m => ys = horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ∧ ((HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length)) ∧ HeapAt m aC [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)]))
      (fun _ _ => encAP ((H.F.stage.hor b grid).afterPins (nxt H b grid) H.ds H.V)) _ (fun _ => horB H b C) :=
    hgetE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)]) (a := .var 68) (x := ((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)) (by simp [Atom.WS])
        rd69
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)]) (o := .add) (a := .var 15) (b := .var 12) (x := ((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 2 ≤ C) (fun m hp => by have := tolK_le H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)]) (o := .add) (a := .var 70) (b := .var 12) (x := ((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 3 ≤ C) (fun m hp => by have := tolK_le H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)]) (o := .add) (a := .var 71) (b := .lit 11) (x := ((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 14 ≤ C) (fun m hp => by have := tolK_le H; have := one_le_work H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)]) (o := .add) (a := .var 72) (b := .var 69) (x := ((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp only [Exec.phaseBits]; fsimp_hb)
        (wb H b C (by omega : 1 ≤ C) (fun m hp => by have := ph_le H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)]) (o := .monus) (a := .var 73) (b := .var 16) (x := ((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 1 ≤ C) (fun m hp => by have := ph_le H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ)]) (o := .add) (a := .var 16) (b := .var 74) (x := (((hlay H b grid).e : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by rw [lay_e]; fsimp_hb)
        (wb H b C (by omega : 1 ≤ C) (fun m hp => by have := e_le H b grid; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ)] ++ [(((hlay H b grid).e : ℕ) : ℤ)]) (o := .add) (a := .var 29) (b := .var 30) (x := ((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 1 ≤ C) (fun m hp => by have := cost_le H; simp only [ComplexWireChain.Kernel.cost] at this; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ)] ++ [(((hlay H b grid).e : ℕ) : ℤ)] ++ [((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ)]) (o := .add) (a := .var 76) (b := .lit 1) (x := ((H.F.K.cost : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp only [ComplexWireChain.Kernel.cost]; fsimp_hb)
        (wb H b C (by omega : 1 ≤ C) (fun m hp => by have := cost_le H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ)] ++ [(((hlay H b grid).e : ℕ) : ℤ)] ++ [((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ)] ++ [((H.F.K.cost : ℕ) : ℤ)]) (o := .mul) (a := .var 30) (b := .lit 3) (x := ((H.F.K.gs.length * 3 : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 3 ≤ C) (fun m hp => by have := cost_le H; simp only [ComplexWireChain.Kernel.cost] at this; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)] ++ [(([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℤ), ((aC + ([((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ), ((2 ^ Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] : List ℤ).length : ℕ) : ℤ), (aC : ℤ)] ++ [((Nat.clog 2 (H.C.drop (i + 1)) : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K : ℕ) : ℤ)] ++ [((H.C.tolerance i + 1 + H.C.K + H.C.K + 11 : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) : ℕ) : ℤ)] ++ [((Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1) - H.C.mixBits i : ℕ) : ℤ)] ++ [(((hlay H b grid).e : ℕ) : ℤ)] ++ [((H.F.K.p + H.F.K.gs.length : ℕ) : ℤ)] ++ [((H.F.K.cost : ℕ) : ℤ)] ++ [((H.F.K.gs.length * 3 : ℕ) : ℤ)]) (o := .add) (a := .var 36) (b := .var 78) (x := ((aK + H.F.K.gs.length * 3 : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (bdaLe (fun m hp => kgs_addr H aK hp.1.1.1.2.1.1))
      (hcall)))))))))))
  exact wmono h (by omega) le_rfl

/-- Levels `58`–`68`: the offsets, `clog 2 s` to the heap, then `after_partC`. -/
theorem after_partB2 {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b aG : ℕ)
    (grid : List ℕ) (aB : ℕ) {TG Tm TK : LProg} {Cg Cm Cc : ℕ} (hg : PhGTwin TG Cg)
    (hm : MakeTwin Tm Cm H aK aU aS) (hk : ChildTwin TK Cc) (C : ℕ) (hC : Cg + Cm + 2 * Cc + 400 ≤ C) :
    IsTwin (afterB2 TK) 58
      (fun ys m => ys = horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ∧ (HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length)))
      (fun _ _ => encAP ((H.F.stage.hor b grid).afterPins (nxt H b grid) H.ds H.V))
      (fun _ => (8 + (59 * H.C.drop (i + 1) + 64 + 7 * 2 + (12 + Cc * (dim H.C i * dim H.C i * (H.F.K.W + H.V + 1) + 1)) + 10))) (fun _ => horB H b C) := by
  have hHH : HP (HorHeap H aK aU aS aG grid) := hp_horHeap H aK aU aS aG grid
  have hF1 := one_le_work H
  have hPB : HP (fun m => HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length)) := hHH.and (hp_heapAt _ _)
  have ht : ∀ m, HorHeap H aK aU aS aG grid m →
      bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length ≤ b + (Cg + Cm) * frontWork H :=
    fun m hp => by have := t_le H aK aU aS b aG grid hg hm hp; omega
  have hB4 : 4 ≤ horB H b C := (by omega : 4 ≤ C).trans (horB_ge H b C)
  have hcB : (4 * H.C.drop (i + 1) + 2).size ≤ horB H b C := by
    have h1 : H.C.drop (i + 1) ≤ frontWork H := by
      have := dimF_le_X H; have := X_le_work H; unfold frontDim at *; omega
    have h2 : 6 * frontWork H ≤ C * frontWork H := Nat.mul_le_mul_right _ (by omega)
    have h3 : 4 * H.C.drop (i + 1) + 2 ≤ b + C * frontWork H := by omega
    exact (Nat.le_add_right _ 0).trans (size_le_horB H b C (4 * H.C.drop (i + 1) + 2) 0 h3 (Nat.zero_le _))
  have hTC := callE (k := 66) (P := fun m => HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length))
    (B := horB H b C) (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)] ++ [(((hlay H b grid).offZ : ℕ) : ℤ)])
    (clog_twin (H.C.drop (i + 1)) (horB H b C) hcB (by omega))
    (args := [.var 3]) rfl (by simp [Atom.WS]) (by simp [Atom.lmax]) (fun _ _ => le_rfl) (by fsimp_hb)
    (fun _ _ => trivial)
  have h : IsTwin (afterB2 TK) 58
      (fun ys m => ys = horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ∧ (HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length)))
      (fun _ _ => encAP ((H.F.stage.hor b grid).afterPins (nxt H b grid) H.ds H.V)) _ (fun _ => horB H b C) :=
    bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)]) (o := .add) (a := .var 57) (b := .lit 2) (x := ((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : Cg + Cm + 14 ≤ C) (fun m hp => by have := ht m hp.1; have := kmmD_le H; nlinarith))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)]) (o := .mul) (a := .var 50) (b := .var 28) (x := ((H.d * H.d * H.F.K.W : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 1 ≤ C) (fun m hp => by have := ddw_le H (d := H.d) (w := H.F.K.W) le_dimF (kW_le H); have := X_le_work H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)]) (o := .mul) (a := .var 59) (b := .lit 6) (x := ((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 6 ≤ C) (fun m hp => by have := ddw_le H (d := H.d) (w := H.F.K.W) le_dimF (kW_le H); have := X_le_work H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)]) (o := .add) (a := .var 58) (b := .var 60) (x := ((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : Cg + Cm + 20 ≤ C) (fun m hp => by have := ht m hp.1; have := kmmD_le H; have := ddw_le H (d := H.d) (w := H.F.K.W) le_dimF (kW_le H); have := X_le_work H; nlinarith))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)]) (o := .mul) (a := .var 3) (b := .var 3) (x := ((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 1 ≤ C) (fun m hp => by have := ss_le H; have := X_le_work H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)]) (o := .mul) (a := .var 62) (b := .var 28) (x := ((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 1 ≤ C) (fun m hp => by have := ssw_le H; have := X_le_work H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)]) (o := .mul) (a := .var 63) (b := .lit 6) (x := ((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 6 ≤ C) (fun m hp => by have := ssw_le H; have := X_le_work H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 + 2 + H.d * H.d * H.F.K.W * 6 : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W : ℕ) : ℤ)] ++ [((H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W * 6 : ℕ) : ℤ)]) (o := .add) (a := .var 61) (b := .var 64) (x := (((hlay H b grid).offZ : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by rw [offZ_eq]; fsimp_hb)
        (wb H b C (by omega : Cg + Cm + 26 ≤ C) (fun m hp => by have := offZ_le H aK aU aS b aG grid hm hg hp.1; omega))
      (matE (k := 66) hPB (by simp only [horArgs, List.length_append, List.length_cons, List.length_nil, frontArgs_length]) hTC (fun aC =>
        after_partC H aK aU aS b aG grid aB aC hg hm hk C hC)))))))))
  exact wmono h (by simp only [List.length_cons, List.length_nil]; omega) le_rfl

/-- Levels `48`–`57`: `t` and the selector's length, then `after_partB2`. -/
theorem after_partB {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b aG : ℕ)
    (grid : List ℕ) (aB : ℕ) {TG Tm TK : LProg} {Cg Cm Cc : ℕ} (hg : PhGTwin TG Cg)
    (hm : MakeTwin Tm Cm H aK aU aS) (hk : ChildTwin TK Cc) (C : ℕ) (hC : Cg + Cm + 2 * Cc + 400 ≤ C) :
    IsTwin (afterB TK) 48
      (fun ys m => ys = horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ∧ (HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length)))
      (fun _ _ => encAP ((H.F.stage.hor b grid).afterPins (nxt H b grid) H.ds H.V))
      (fun _ => 11 + (8 + (59 * H.C.drop (i + 1) + 64 + 7 * 2 + (12 + Cc * (dim H.C i * dim H.C i * (H.F.K.W + H.V + 1) + 1)) + 10))) (fun _ => horB H b C) := by
  have hF1 := one_le_work H
  have ht : ∀ m, HorHeap H aK aU aS aG grid m →
      bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length ≤ b + (Cg + Cm) * frontWork H :=
    fun m hp => by have := t_le H aK aU aS b aG grid hg hm hp; omega
  have rd49 := rdT H b grid aB (Q := HorHeap H aK aU aS aG grid) (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)]) (by fsimp_hb)
  have h : IsTwin (afterB TK) 48
      (fun ys m => ys = horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ∧ (HorHeap H aK aU aS aG grid m ∧ HeapAt m aB (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length)))
      (fun _ _ => encAP ((H.F.stage.hor b grid).afterPins (nxt H b grid) H.ds H.V)) _ (fun _ => horB H b C) :=
    bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)]) (o := .add) (a := .var 47) (b := .var 26) (x := ((aB + H.ds.length : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (bda (fun m hp => by have h := hp.2.1; rw [bst_length] at h; omega))
      (hgetE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)]) (a := .var 48) (x := ((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)) (by simp [Atom.WS])
        rd49
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)]) (o := .mul) (a := .var 1) (b := .var 1) (x := ((H.d * H.d : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 1 ≤ C) (fun m hp => by have := dd_le H; have := X_le_work H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)]) (o := .mul) (a := .var 50) (b := .var 20) (x := ((H.d * H.d * H.F.layout.outW : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 1 ≤ C) (fun m hp => by have := ddw_le H (d := H.d) (w := H.F.layout.outW) le_dimF (outW_le H); have := X_le_work H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)]) (o := .add) (a := .var 51) (b := .var 51) (x := ((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp only [WiredChoice.matrixWidth]; fsimp_hb)
        (wb H b C (by omega : 2 ≤ C) (fun m hp => by have := mm_le H; have := X_le_work H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)]) (o := .add) (a := .var 25) (b := .var 52) (x := (((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 4 ≤ C) (fun m hp => by have := kmm_le H; have := cntX_le_work H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)]) (o := .add) (a := .var 53) (b := .lit 1) (x := (((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 4 ≤ C) (fun m hp => by have := kmm_le H; have := cntX_le_work H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)]) (o := .mul) (a := .var 54) (b := .var 26) (x := ((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 4 ≤ C) (fun m hp => by have := kmmD_le H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)]) (o := .mul) (a := .var 55) (b := .lit 3) (x := ((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : 12 ≤ C) (fun m hp => by have := kmmD_le H; omega))
      (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ++ [((bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℤ), ((aB + (bst H.F.layout.make (nxt H b grid) H.ds H.ds.length).length : ℕ) : ℤ), (aB : ℤ)] ++ [((aB + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [(((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length : ℕ) : ℤ)] ++ [((((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ)]) (o := .add) (a := .var 49) (b := .var 56) (x := ((bseq H.F.layout.make (nxt H b grid) H.ds H.ds.length + ((H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * H.ds.length * 3 : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (wb H b C (by omega : Cg + Cm + 12 ≤ C) (fun m hp => by have := ht m hp.1; have := kmmD_le H; nlinarith))
      (after_partB2 H aK aU aS b aG grid aB hg hm hk C hC))))))))))
  exact wmono h (by omega) le_rfl

theorem after_core {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b aG : ℕ)
    (grid : List ℕ) {TG Tm TK : LProg} {Cg Cm Cc : ℕ} (hg : PhGTwin TG Cg)
    (hm : MakeTwin Tm Cm H aK aU aS) (hk : ChildTwin TK Cc) (C : ℕ) (hC : Cg + Cm + 2 * Cc + 400 ≤ C) :
    IsTwin (afterP TG Tm TK) 42
      (fun ys m => ys = horArgs H aK aU aS b aG grid ∧ HorHeap H aK aU aS aG grid m)
      (fun _ _ => encAP ((H.F.stage.hor b grid).afterPins (nxt H b grid) H.ds H.V))
      (fun _ => C * frontWork H) (fun _ => horB H b C) := by
  have hHH : HP (HorHeap H aK aU aS aG grid) := hp_horHeap H aK aU aS aG grid
  have hF1 := one_le_work H
  have hB4 : 4 ≤ horB H b C := (by omega : 4 ≤ C).trans (horB_ge H b C)
  -- the phase gates, counted
  have hPh : ∀ q : ℤ, IsTwin (TG.call 9 43 phAtoms) 43
      (fun ys m => ys = horArgs H aK aU aS b aG grid ++ [q] ∧ HorHeap H aK aU aS aG grid m)
      (fun _ _ => encGtL ((phA H b).numbered grid).gates) (fun _ => Cg * phWork (phA H b))
      (fun _ => horB H b C) := fun q =>
    callE (hg (phA H b) grid aG) rfl (by simp [phAtoms, Atom.WS]) (by simp [phAtoms, Atom.lmax])
      (fun _ _ => by
        have h1 : H.C.prime + (H.C.tolerance i + 1) ≤ frontNum H := pub_two_le H 14 15 (by norm_num) (by norm_num)
        have h2 := phWork_le H b
        have hCg : Cg ≤ C := by omega
        have h3 : Cg * phWork (phA H b) ≤ C * frontWork H := Nat.mul_le_mul hCg h2
        have h4 : b + 0 + H.C.prime + (H.C.tolerance i + 1) + Cg * phWork (phA H b) ≤
            frontNum H + b + C * frontWork H := by omega
        exact size_le_horB' H b C _ Cg h4 hCg)
      (by rw [phArgs_eq]; simp only [phAtoms]; fsimp_hb) (fun _ hp => hp.2)
  -- the bases at `next`
  have hTB : IsTwin ((basesP Tm).call 40 45 (idArgs 39 ++ [.var 44])) 45
      (fun ys m => ys = horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)] ++ [((nxt H b grid : ℕ) : ℤ)] ∧ HorHeap H aK aU aS aG grid m)
      (fun _ _ => bst H.F.layout.make (nxt H b grid) H.ds H.ds.length)
      (fun _ => basesW Cm H.ds.length (candW H)) (fun _ => horB H b C) :=
    callE (bases_core H aK aU aS (nxt H b grid) hm (Cm + 100) (by omega)) (by simp [idArgs_length])
      (ws_args39 45 _ (by norm_num) (by simp [Atom.WS]))
      (fun a ha => by rw [lmax_args39 _ (by simp [Atom.lmax]) a ha]; omega)
      (fun m hp => by
        have h1 := next_le H aK aU aS b aG grid hg hp
        unfold horB
        have : Cm + 100 ≤ C := by omega
        have := Nat.size_le_size (show frontNum H + nxt H b grid + (Cm + 100) * frontWork H ≤
          frontNum H + b + C * frontWork H by nlinarith)
        omega)
      (by
        simp only [horArgs, List.append_assoc, List.cons_append, List.nil_append]
        rw [argVals, List.map_append, ← argVals, argVals_fa39]
        fsimp_hb)
      (fun _ hp => hp.1)
  have h : IsTwin (afterP TG Tm TK) 42
      (fun ys m => ys = horArgs H aK aU aS b aG grid ∧ HorHeap H aK aU aS aG grid m)
      (fun _ _ => encAP ((H.F.stage.hor b grid).afterPins (nxt H b grid) H.ds H.V)) _
      (fun _ => horB H b C) :=
    countE hHH hPh
    (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)]) (o := .div) (a := .var 42) (b := .lit 3)
        (x := ((((phA H b).numbered grid).gates.length : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by fsimp0_hb; rw [encGtL_length]; push_cast; omega)
        (wb H b C (by omega : Cg ≤ C) (fun m hp => by
          have := ph_count H aK aU aS b aG grid hg hp; omega))
    (bindE (L := horArgs H aK aU aS b aG grid ++ [((encGtL ((phA H b).numbered grid).gates).length : ℤ)] ++ [((((phA H b).numbered grid).gates.length : ℕ) : ℤ)]) (o := .add) (a := .var 39) (b := .var 43)
        (x := ((nxt H b grid : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by rw [next_eq]; fsimp_hb)
        (wb H b C (by omega : Cg ≤ C) (fun m hp => next_le H aK aU aS b aG grid hg hp))
    (matE (k := 45) hHH (by simp only [horArgs, List.length_append, List.length_cons, List.length_nil, frontArgs_length]) hTB
      (fun aB => after_partB H aK aU aS b aG grid aB hg hm hk C hC))))
  refine wmono h ?_ le_rfl
  have w1 := basesW_le H Cm
  have w2 := Nat.mul_le_mul_left Cg (phWork_le H b)
  have w3 : dim H.C i * dim H.C i * (H.F.K.W + H.V + 1) ≤ frontWork H := by
    have : dim H.C i * dim H.C i * (H.F.K.W + H.V + 1) ≤ frontX H := by
      have h1 : dim H.C i ≤ frontDim H := (dimi_le H).trans le_dimF
      have h2 : H.F.K.W + H.V ≤ frontWid H := by unfold frontWid; omega
      have h3 : dim H.C i * dim H.C i ≤ frontDim H ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
      have h4 : H.F.K.W + H.V + 1 ≤ (frontWid H + 1) ^ 4 :=
        (by omega : H.F.K.W + H.V + 1 ≤ frontWid H + 1).trans (Nat.le_self_pow (by norm_num) _)
      have := Nat.mul_le_mul h3 h4
      unfold frontX; omega
    exact this.trans (X_le_work H)
  have w4 := Nat.mul_le_mul_left Cc w3
  have w5 : H.C.drop (i + 1) ≤ frontWork H := by
    have := dimF_le_X H; have := X_le_work H; unfold frontDim at *; omega
  have w6 := ds_sq_le H
  simp only [bst_length]
  nlinarith



end HorW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

