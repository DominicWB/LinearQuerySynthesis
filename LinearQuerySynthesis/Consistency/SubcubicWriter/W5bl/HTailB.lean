import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.PowersMain
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bl.HTailA

set_option autoImplicit false

/-! Supporting definitions and lemmas (`kgs_at`, `part_rest`, `part_mid`, `route_call`, `part_routes`, `tail_core`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

noncomputable section

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull HorW

namespace Tail

/-! ## The four pieces of the program -/

section Pieces

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ) (aK aP aG aR : ℕ)

/-- The kernel's gate list and output table. -/
theorem kgs_at {m : Mem} (h : HeapAt m aK (encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K))) :
    HeapAt m aK (encGtL (hlay H b grid).kernel.gs) ∧
      HeapAt m (aK + H.F.K.gs.length * 3) (encPort (hlay H b grid).kernel.W (kOut (hlay H b grid).kernel)) := by
  rw [lay_kernel]
  refine ⟨TW5.heapAt_take h, ?_⟩
  have := TW5.heapAt_drop h
  rwa [encGtL_length, mul_comm] at this

/-- Level `51`: the output port to the heap, `offZ + cost`, `m + 1`, the powers. -/
theorem part_rest {TO Tw : LProg} {CO Cw : ℕ} (hO : POTwin TO CO) (hw : PwTwin Tw Cw) (C : ℕ)
    (hC : CO + Cw + 100 ≤ C) (hc : Certified H.F.K) (a1 a2 : ℕ) :
    IsTwin (restP TO Tw) 51 (fun ys m => ys = L4 H b grid aK aP aG aR a1 a2 ∧
        ((P0 H b grid aK aR m ∧ HeapAt m a1 (gE H b grid)) ∧ HeapAt m a2 (pE H b grid)))
      (fun _ _ => wOut H b grid) (fun _ => (CO + Cw + 19) * frontWork H) (fun _ => hgB H b grid C) := by
  have hF := one_le_work H
  have hCB := C_le_hgB H b grid C
  have hrd : ∀ g ∈ (hlay H b grid).kernel.gs,
      g.Reads ((hlay H b grid).kernel.p + (hlay H b grid).kernel.gs.length) :=
    kernel_reads _ hc
  have hP2 : HP (fun m => (P0 H b grid aK aR m ∧ HeapAt m a1 (gE H b grid)) ∧
      HeapAt m a2 (pE H b grid)) :=
    ((hp0 H b grid aK aR).and (hp_heapAt _ _)).and (hp_heapAt _ _)
  have hcost := cost_le' H b grid
  -- the output port of the first product
  have hO1 := hO (hlay H b grid).kernel _ _ (hlay H b grid).offZ (pad H b grid) (pad H b grid)
    (aK + H.F.K.gs.length * 3)
  have hOc : IsTwin (TO.call 7 51 poAtoms) 51
      (fun ys m => ys = L4 H b grid aK aP aG aR a1 a2 ∧
        ((P0 H b grid aK aR m ∧ HeapAt m a1 (gE H b grid)) ∧ HeapAt m a2 (pE H b grid)))
      (fun _ _ => oE H b grid) (fun _ => CO * frontWork H) (fun _ => hgB H b grid C) := by
    refine wmono (callE hO1 rfl (by simp [poAtoms, Atom.WS]) (by simp [poAtoms, Atom.lmax]) ?_ rfl ?_)
      ?_ le_rfl
    · intro m _
      refine size_le_hgB H b grid C _ _ ?_ (by omega)
      have := Nat.mul_le_mul_right (frontWork H) (show 1 ≤ C by omega)
      omega
    · intro m hp
      exact (kgs_at H b grid aK hp.1.1.1).2
    · exact Nat.mul_le_mul_left _ (side_le H b grid)
  -- `offZ + cost`, `m + 1`, the powers
  have hbody : ∀ a3 : ℕ, IsTwin (.bind .add (.var 16) (.var 11) (.bind .add (.var 13) (.lit 1)
      (Tw.call 11 56 pwAtoms))) 54
      (fun ys m => ys = L4 H b grid aK aP aG aR a1 a2 ++ [((oE H b grid).length : ℤ),
          ((a3 + (oE H b grid).length : ℕ) : ℤ), (a3 : ℤ)] ∧
        (((P0 H b grid aK aR m ∧ HeapAt m a1 (gE H b grid)) ∧ HeapAt m a2 (pE H b grid)) ∧
          HeapAt m a3 (oE H b grid)))
      (fun _ _ => wOut H b grid) (fun _ => 1 + (1 + Cw * frontWork H)) (fun _ => hgB H b grid C) := by
    intro a3
    have hW1 := hw (hlay H b grid).kernel (side (hlay H b grid).d (hlay H b grid).s)
      ((hlay H b grid).offZ + (hlay H b grid).kernel.cost) (hlay H b grid).z (hlay H b grid).o
      ((hlay H b grid).m + 1) (pad H b grid)
      (portOf (hlay H b grid).kernel (hlay H b grid).offZ (pad H b grid) (pad H b grid)) a3 aK
      (aK + H.F.K.gs.length * 3) hrd
    have hmc := mcost_le H b grid
    refine bindE (x := (((hlay H b grid).offZ + (hlay H b grid).kernel.cost : ℕ) : ℤ))
      (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
      (bnd H b grid C 1 _ (by omega) (by omega)) ?_
    refine bindA (x := (((hlay H b grid).m + 1 : ℕ) : ℤ))
      (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
      (bnd H b grid C 1 _ (by omega) (by have := m_le H b grid; omega)) ?_
    refine wmono (callE hW1 rfl (by simp [pwAtoms, Atom.WS]) ?_ ?_ rfl ?_) ?_ le_rfl
    · intro a ha
      simp only [pwAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Atom.lmax]
      omega
    · intro m _
      refine size_le_hgB H b grid C _ _ ?_ (by omega)
      have := Nat.mul_le_mul_right (frontWork H) (show 2 ≤ C by omega)
      omega
    · intro m hp
      have hk := kgs_at H b grid aK hp.1.1.1.1
      exact ⟨hp.2, hk.1, hk.2⟩
    · rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hmc.2
  refine wmono (matE hP2 rfl hOc hbody) ?_ le_rfl
  have := oE_le H b grid
  have e2 : (CO + Cw + 19) * frontWork H = CO * frontWork H + Cw * frontWork H + 19 * frontWork H := by ring
  omega

/-- Level `48`: `d + s`, `side`, `side + side`, then the first product and `part_rest`. -/
theorem part_mid {Tg TO Tw : LProg} {Cg CO Cw : ℕ} (hg : GtTwin Tg Cg) (hO : POTwin TO CO)
    (hw : PwTwin Tw Cw) (C : ℕ) (hC : Cg + CO + Cw + 100 ≤ C) (hc : Certified H.F.K) (a1 a2 : ℕ) :
    IsTwin (midP Tg TO Tw) 48 (fun ys m => ys = L3 H b grid aK aP aG aR a1 a2 ∧
        ((P0 H b grid aK aR m ∧ HeapAt m a1 (gE H b grid)) ∧ HeapAt m a2 (pE H b grid)))
      (fun _ _ => gOut H b grid ++ wOut H b grid)
      (fun _ => 1 + (1 + (1 + (Cg * frontWork H + (CO + Cw + 19) * frontWork H))))
      (fun _ => hgB H b grid C) := by
  have hF := one_le_work H
  have hCB := C_le_hgB H b grid C
  have hrd : ∀ g ∈ (hlay H b grid).kernel.gs,
      g.Reads ((hlay H b grid).kernel.p + (hlay H b grid).kernel.gs.length) :=
    kernel_reads _ hc
  have hP2 : HP (fun m => (P0 H b grid aK aR m ∧ HeapAt m a1 (gE H b grid)) ∧
      HeapAt m a2 (pE H b grid)) :=
    ((hp0 H b grid aK aR).and (hp_heapAt _ _)).and (hp_heapAt _ _)
  have hcost := cost_le' H b grid
  have hv := vals_le H
  have hG1 := hg (hlay H b grid).kernel _ _ _ (hlay H b grid).offZ (hlay H b grid).z
    (route (hlay H b grid).ports (hlay H b grid).kernel.W (hlay H b grid).e (hlay H b grid).z
      (hlay H b grid).o gSite)
    (route (hlay H b grid).ports (hlay H b grid).kernel.W (hlay H b grid).e (hlay H b grid).z
      (hlay H b grid).o pSite) a1 a2 aK hrd
  have hgc : IsTwin (Tg.call 11 51 gtAtoms) 51
      (fun ys m => ys = L4 H b grid aK aP aG aR a1 a2 ∧
        ((P0 H b grid aK aR m ∧ HeapAt m a1 (gE H b grid)) ∧ HeapAt m a2 (pE H b grid)))
      (fun _ _ => gOut H b grid) (fun _ => Cg * frontWork H) (fun _ => hgB H b grid C) := by
    refine wmono (callE hG1 rfl (by simp [gtAtoms, Atom.WS]) (by simp [gtAtoms, Atom.lmax]) ?_ rfl ?_)
      ?_ le_rfl
    · intro m _
      refine size_le_hgB H b grid C _ _ ?_ (by omega)
      have := Nat.mul_le_mul_right (frontWork H) (show 1 ≤ C by omega)
      omega
    · intro m hp
      exact ⟨hp.1.2, hp.2, (kgs_at H b grid aK hp.1.1.1).1⟩
    · exact Nat.mul_le_mul_left _ ((ker_le H b grid).trans (X_le_work H))
  refine bindE (x := ((dim H.C i + H.C.drop (i + 1) : ℕ) : ℤ))
    (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bnd H b grid C 1 _ (by omega) (by omega)) ?_
  refine bindA (x := ((side (dim H.C i) (H.C.drop (i + 1)) : ℕ) : ℤ))
    (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bnd H b grid C 2 _ (by omega) (by omega)) ?_
  refine bindA (x := ((side (dim H.C i) (H.C.drop (i + 1)) + side (dim H.C i) (H.C.drop (i + 1)) : ℕ) : ℤ))
    (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bnd H b grid C 4 _ (by omega) (by omega)) ?_
  exact seqE hP2 hgc (part_rest H b grid aK aP aG aR hO hw C (by omega) hc a1 a2)

/-- One routing call (levels `k ≥ 42`): the five port addresses are at levels `30`, `38`–`41`. -/
theorem route_call {T : LProg} {CR : ℕ} (f : ∀ {d s : ℕ}, Idx d s → Idx d s → Entry d s)
    (hR : RtTwin T CR f) (C : ℕ) (hC : CR + 17 ≤ C) {k : ℕ} (hk : 42 ≤ k) {L : List ℤ} {Q : Mem → Prop}
    (hQ : ∀ m, Q m → P0 H b grid aK aR m)
    (hv : argVals L rtAtoms = [((hlay H b grid).d : ℤ), ((hlay H b grid).s : ℤ), ((hlay H b grid).kernel.W : ℤ),
      ((hlay H b grid).e : ℤ), ((hlay H b grid).z : ℤ), ((hlay H b grid).o : ℤ), (aR : ℤ),
      ((aR + nA H : ℕ) : ℤ), ((aR + nA H + nB H : ℕ) : ℤ), ((aR + nA H + nB H + nB H : ℕ) : ℤ),
      ((aR + nA H + nB H + nB H + nD H : ℕ) : ℤ)]) :
    IsTwin (T.call 11 k rtAtoms) k (fun ys m => ys = L ∧ Q m)
      (fun _ _ => encPort (hlay H b grid).kernel.W (route (hlay H b grid).ports (hlay H b grid).kernel.W
        (hlay H b grid).e (hlay H b grid).z (hlay H b grid).o f))
      (fun _ => CR * frontWork H) (fun _ => hgB H b grid C) := by
  have hCB := C_le_hgB H b grid C
  have hR1 := hR (hlay H b grid).d (hlay H b grid).s (hlay H b grid).kernel.W (hlay H b grid).e
    (hlay H b grid).z (hlay H b grid).o (hlay H b grid).ports aR (aR + nA H) (aR + nA H + nB H)
    (aR + nA H + nB H + nB H) (aR + nA H + nB H + nB H + nD H)
  refine wmono (callE hR1 rfl ?_ ?_ ?_ hv ?_) ?_ le_rfl
  · intro a ha
    simp only [rtAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Atom.WS] <;> omega
  · intro a ha
    simp only [rtAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Atom.lmax]
    omega
  · intro m _
    have := rt_bnd H b grid
    have := Nat.mul_le_mul_right (frontWork H) (show 17 ≤ C by omega)
    exact size_le_hgB H b grid C _ _ (by omega) (by omega)
  · intro m hq
    exact portsAt_of H b grid (hQ m hq).2
  · exact Nat.mul_le_mul_left _ (tw_lay H b grid)

/-- Levels `42`–`47`: the two routed factors to the heap, then `part_mid`. -/
theorem part_routes {TG TP Tg TO Tw : LProg} {CG CP Cg CO Cw : ℕ} (hG : RtTwin TG CG gSite)
    (hP : RtTwin TP CP pSite) (hg : GtTwin Tg Cg) (hO : POTwin TO CO) (hw : PwTwin Tw Cw) (C : ℕ)
    (hC : CG + CP + Cg + CO + Cw + 100 ≤ C) (hc : Certified H.F.K) :
    IsTwin (routesP TG TP Tg TO Tw) 42
      (fun ys m => ys = L1 H b grid aK aP aG aR ∧ P0 H b grid aK aR m)
      (fun _ _ => gOut H b grid ++ wOut H b grid)
      (fun _ => (CG + CP + Cg + CO + Cw + 60) * frontWork H) (fun _ => hgB H b grid C) := by
  have hF := one_le_work H
  have hP0 := hp0 H b grid aK aR
  have h1 : IsTwin (TG.call 11 42 rtAtoms) 42
      (fun ys m => ys = L1 H b grid aK aP aG aR ∧ P0 H b grid aK aR m)
      (fun _ _ => gE H b grid) (fun _ => CG * frontWork H) (fun _ => hgB H b grid C) :=
    route_call H b grid aK aR gSite hG C (by omega) le_rfl (L := L1 H b grid aK aP aG aR) (fun _ h => h) rfl
  have h2 : ∀ a1 : ℕ, IsTwin (matP 45 (shiftP (TP.call 11 45 rtAtoms) 45 1) (midP Tg TO Tw)) 45
      (fun ys m => ys = L2 H b grid aK aP aG aR a1 ∧
        (P0 H b grid aK aR m ∧ HeapAt m a1 (gE H b grid)))
      (fun _ _ => gOut H b grid ++ wOut H b grid)
      (fun _ => CP * frontWork H + 7 * (pE H b grid).length +
        (1 + (1 + (1 + (Cg * frontWork H + (CO + Cw + 19) * frontWork H)))) + 10)
      (fun _ => hgB H b grid C) := fun a1 =>
    matE (hP0.and (hp_heapAt _ _)) rfl
      (route_call H b grid aK aR pSite hP C (by omega) (by omega) (L := L2 H b grid aK aP aG aR a1)
        (fun _ h => h.1) rfl)
      (fun a2 => part_mid H b grid aK aP aG aR hg hO hw C (by omega) hc a1 a2)
  refine wmono (matE hP0 rfl h1 h2) ?_ le_rfl
  have := gE_le H b grid
  have := pE_le H b grid
  have e1 : (CO + Cw + 19) * frontWork H = CO * frontWork H + Cw * frontWork H + 19 * frontWork H := by ring
  have e2 : (CG + CP + Cg + CO + Cw + 60) * frontWork H = CG * frontWork H + CP * frontWork H +
      Cg * frontWork H + CO * frontWork H + Cw * frontWork H + 60 * frontWork H := by ring
  omega

/-- Levels `31`–`41` and the rest: **the core of `tail_twin`**. -/
theorem tail_core {TG TP Tg TO Tw : LProg} {CG CP Cg CO Cw : ℕ} (hG : RtTwin TG CG gSite)
    (hP : RtTwin TP CP pSite) (hg : GtTwin Tg Cg) (hO : POTwin TO CO) (hw : PwTwin Tw Cw) (C : ℕ)
    (hC : CG + CP + Cg + CO + Cw + 100 ≤ C) (hc : Certified H.F.K) :
    IsTwin (tailP TG TP Tg TO Tw) 31
      (fun ys m => ys = hgArgs H b aK aP aG grid ++ [(aR : ℤ)] ∧ P0 H b grid aK aR m)
      (fun _ _ => gOut H b grid ++ wOut H b grid)
      (fun _ => 11 + (CG + CP + Cg + CO + Cw + 60) * frontWork H) (fun _ => hgB H b grid C) := by
  have hF := one_le_work H
  have hv := vals_le H
  have hadr : ∀ m, P0 H b grid aK aR m → aR + nA H + nB H + nB H + nD H ≤ m.heap.length := by
    intro m hp
    have := hp.2.1
    rw [portsEnc_len] at this
    omega
  have hR := part_routes H b grid aK aP aG aR hG hP hg hO hw C hC hc
  refine wmono ?_ (show 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
    (CG + CP + Cg + CO + Cw + 60) * frontWork H)))))))))) ≤ 11 + (CG + CP + Cg + CO + Cw + 60) * frontWork H
    by omega) le_rfl
  refine bindE (x := ((dd H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bnd H b grid C 2 _ (by omega) (by omega)) ?_
  refine bindA (x := ((ss H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bnd H b grid C 2 _ (by omega) (by omega)) ?_
  refine bindA (x := ((dd H * H.F.K.W : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bnd H b grid C 2 _ (by omega) (by omega)) ?_
  refine bindA (x := ((ss H * H.F.K.W : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bnd H b grid C 2 _ (by omega) (by omega)) ?_
  refine bindA (x := ((nA H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bnd H b grid C 4 _ (by omega) (by omega)) ?_
  refine bindA (x := ((nB H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bnd H b grid C 4 _ (by omega) (by omega)) ?_
  refine bindA (x := ((nD H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bnd H b grid C 4 _ (by omega) (by omega)) ?_
  refine bindA (x := ((aR + nA H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bdaLe (fun m hp => by have := hadr m hp; omega)) ?_
  refine bindA (x := ((aR + nA H + nB H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bdaLe (fun m hp => by have := hadr m hp; omega)) ?_
  refine bindA (x := ((aR + nA H + nB H + nB H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bdaLe (fun m hp => by have := hadr m hp; omega)) ?_
  refine bindA (x := ((aR + nA H + nB H + nB H + nD H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) rfl
    (bdaLe (fun m hp => hadr m hp)) ?_
  exact hR

end Pieces

/-! ## P4 -/

/-- **P4, stronger form**: only the kernel's certificate and only the kernel emission and the ports on
the heap are assumed (the target `tail_twin` also assumes the selector pins and the grid word on the
heap, and the front permutation). -/
theorem tail_twin_cert : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aK aP aG aR : ℕ) (grid : List ℕ), Certified H.F.K →
    IsTwin T 31 (fun xs mm => xs = hgArgs H b aK aP aG grid ++ [(aR : ℤ)] ∧
        (HeapAt mm aK (encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K)) ∧ HeapAt mm aR (portsEnc H b grid)))
      (fun _ _ => encGtL ((hlay H b grid).tail (H.F.stage.hor b grid).padded).gs)
      (fun _ => C * frontWork H) (fun _ => hgB H b grid C) := by
  obtain ⟨TG, CG, hG⟩ := routeG_twin_concrete
  obtain ⟨TP, CP, hP⟩ := routeP_twin_concrete
  obtain ⟨Tg, Cg, hg⟩ := ScreenTwin.gate_twin'
  obtain ⟨TO, CO, hO⟩ := ScreenTwin.portOf_twin'
  obtain ⟨Tw, Cw, hw⟩ := ScreenTwin.powers_twin'
  refine ⟨tailP TG TP Tg TO Tw, CG + CP + Cg + CO + Cw + 100,
    fun C₀ n p i H b aK aP aG aR grid hc => ?_⟩
  have h := tail_core H b grid aK aP aG aR hG hP hg hO hw _ le_rfl hc
  have hF := one_le_work H
  refine omono (wmono h ?_ le_rfl) (tail_gs H b grid).symm
  have e1 : (CG + CP + Cg + CO + Cw + 100) * frontWork H = (CG + CP + Cg + CO + Cw + 60) * frontWork H +
      40 * frontWork H := by ring
  omega

/--  **P4, `tail_twin`**, from `tail_twin_cert`. -/
theorem tail_twin' : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aK aP aG aR : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 31 (fun xs mm => xs = hgArgs H b aK aP aG grid ++ [(aR : ℤ)] ∧
        (HgHeap H b aK aP aG grid mm ∧ HeapAt mm aR (portsEnc H b grid)))
      (fun _ _ => encGtL ((hlay H b grid).tail (H.F.stage.hor b grid).padded).gs)
      (fun _ => C * frontWork H) (fun _ => hgB H b grid C) := by
  obtain ⟨T, C, h⟩ := tail_twin_cert
  exact ⟨T, C, fun C₀ n p i H b aK aP aG aR grid hOK =>
    (h C₀ n p i H b aK aP aG aR grid hOK.cert).mono (fun _ _ _ hp => ⟨hp.1, hp.2.1.1, hp.2.2⟩)
      (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)⟩

end Tail

/--  The interface statement, checked against `HSplit.lean`. -/
example : tail_twin_stmt := Tail.tail_twin'

end

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

