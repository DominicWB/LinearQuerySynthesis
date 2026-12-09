import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bk.PFacts

set_option autoImplicit false

/-! Supporting definitions and lemmas (`sub_range'`, `heapAt_of_eq`, `tabs_heapAt`, `gatherE`, `partG`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull HorW

/-- A sub-list of the table `0, …, D - 1`. -/
theorem sub_range' {D j k : ℕ} (h : j + k ≤ D) :
    ((encL (List.range' 0 D)).drop j).take k = encL (List.range' j k) := by
  apply List.ext_getElem
  · simp [encL]; omega
  · intro q h1 h2
    simp [encL]

theorem heapAt_of_eq {m : Mem} {a : ℕ} {l l' : List ℕ} (e : l = l') (h : HeapAt m a (encL l')) :
    HeapAt m a (encL l) := e ▸ h

/-- Evaluate the parameters of a call on the environments of `PDefs`. -/
macro "evs_bk" : tactic => `(tactic| (simp only [argVals, List.map_cons, List.map_nil, Atom.ev, e49, e47, e44, e41,
  e38, e35, e32, mt, hgArgs, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
  Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;> first | done | rfl))

section Parts

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aK aP aG : ℕ) (grid : List ℕ)

/-- The four tables sit in the table `0, …, D - 1` at `aT`. -/
theorem tabs_heapAt {m : Mem} {aT : ℕ} (hT : HeapAt m aT (oT H)) :
    HeapAt m (aT + H.C.drop (i + 1)) (encL (List.range' (H.C.drop (i + 1)) (dim H.C i))) ∧
      HeapAt m aT (encL (List.range' 0 (H.C.drop (i + 1)))) ∧
      HeapAt m aT (encL (List.range' 0 (dim H.C i))) ∧
      HeapAt m (aT + dim H.C i) (encL (List.range' (dim H.C i) (H.C.drop (i + 1)))) := by
  have hd := d_eq H
  have hl := oT_length H
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := heapAt_sub hT (H.C.drop (i + 1)) (dim H.C i) (by omega)
    rwa [oT, sub_range' (by omega)] at this
  · have := heapAt_sub hT 0 (H.C.drop (i + 1)) (by omega)
    rwa [oT, sub_range' (by omega), Nat.add_zero] at this
  · have := heapAt_sub hT 0 (dim H.C i) (by omega)
    rwa [oT, sub_range' (by omega), Nat.add_zero] at this
  · have := heapAt_sub hT (dim H.C i) (H.C.drop (i + 1)) (by omega)
    rwa [oT, sub_range' (by omega)] at this

/--  One call of `gather_twin_concrete` on the selected array's port at `aQ` (level `49`). -/
theorem gatherE {TQ : LProg} {Cq : ℕ} (hq : GaT TQ Cq) (C : ℕ) (hC : Cq + 6 ≤ C) {L : List ℤ}
    {P : Mem → Prop} {a c : ℕ} (rr : Fin a → Fin H.d) (cc : Fin c → Fin H.d) (ha : a ≤ H.d) (hc : c ≤ H.d)
    (xa xc xR xC : Atom) (aQ aR aC : ℕ)
    (hws : ∀ x ∈ [Atom.var 0, xa, xc, .var 8, .var 37, xR, xC], x.WS 49)
    (hlit : ∀ x ∈ [Atom.var 0, xa, xc, .var 8, .var 37, xR, xC], x.lmax = 0)
    (hv : argVals L [.var 0, xa, xc, .var 8, .var 37, xR, xC] =
      [(H.d : ℤ), (a : ℤ), (c : ℤ), (H.F.K.W : ℤ), (aQ : ℤ), (aR : ℤ), (aC : ℤ)])
    (hP : ∀ m, P m → HeapAt m aQ (oQ H b grid) ∧ HeapAt m aR (encL (List.ofFn fun j => (rr j : ℕ))) ∧
      HeapAt m aC (encL (List.ofFn fun j => (cc j : ℕ)))) :
    IsTwin (TQ.call 7 49 [.var 0, xa, xc, .var 8, .var 37, xR, xC]) 49 (fun ys m => ys = L ∧ P m)
      (fun _ _ => encPort H.F.K.W (gather (hlay H b grid).aPort rr cc)) (fun _ => Cq * frontWork H)
      (fun _ => hgB H b grid C) :=
  wmono (callE (hq H.d a c H.F.K.W (hlay H b grid).aPort rr cc aQ aR aC) rfl hws
    (fun x hx => by rw [hlit x hx]; exact Nat.zero_le _)
    (fun _ _ => le_hgB H b grid 6 (by have := gatB_le_bigW H ha hc; have := bigW_le H; omega) (by omega)
      (by omega))
    hv hP) (Nat.mul_le_mul_left _ ((gat_le_bigW H ha hc).trans (bigW_le H))) le_rfl

/-- **Levels `49`**: the four gathers `A, B, C, D` and the phase port `Z`. -/
theorem partG {TQ TG : LProg} {Cq Cg : ℕ} (hOK : FrontOK H) (hq : GaT TQ Cq) (hg : GPolyT TG Cg) (C : ℕ)
    (hC : Cq + Cg + 20 ≤ C) (aA aQ aR aZ aT : ℕ) :
    IsTwin (portsG TQ TG) 49 (fun ys m => ys = e49 H b aK aP aG grid aA aQ aR aZ aT ∧
        Q47' H b aK aP aG grid aA aQ aR aZ aT m)
      (fun _ _ => portsEnc H b grid) (fun _ => (4 * Cq + Cg) * frontWork H) (fun _ => hgB H b grid C) := by
  obtain ⟨t1, t2, t3, t4⟩ := tables H b grid hOK
  have hs := s_le_d H
  have hdi := dimi_le H
  have hP := hp47 H b aK aP aG grid aA aQ aR aZ aT
  have gA := gatherE H b grid hq C (by omega) (L := e49 H b aK aP aG grid aA aQ aR aZ aT)
    (P := Q47' H b aK aP aG grid aA aQ aR aZ aT) ((hlay H b grid).rr ∘ Sum.inl) ((hlay H b grid).cc ∘ Sum.inl)
    hdi hdi (.var 2) (.var 2) (.var 47) (.var 46) aQ (aT + H.C.drop (i + 1)) aT
    (by simp [Atom.WS]) (by simp [Atom.lmax]) (by evs_bk)
    (fun m hm => ⟨hm.1.1.1.2, heapAt_of_eq t1 (tabs_heapAt H hm.2).1, heapAt_of_eq t3 (tabs_heapAt H hm.2).2.2.1⟩)
  have gB := gatherE H b grid hq C (by omega) (L := e49 H b aK aP aG grid aA aQ aR aZ aT)
    (P := Q47' H b aK aP aG grid aA aQ aR aZ aT) ((hlay H b grid).rr ∘ Sum.inl) ((hlay H b grid).cc ∘ Sum.inr)
    hdi hs (.var 2) (.var 1) (.var 47) (.var 48) aQ (aT + H.C.drop (i + 1)) (aT + dim H.C i)
    (by simp [Atom.WS]) (by simp [Atom.lmax]) (by evs_bk)
    (fun m hm => ⟨hm.1.1.1.2, heapAt_of_eq t1 (tabs_heapAt H hm.2).1, heapAt_of_eq t4 (tabs_heapAt H hm.2).2.2.2⟩)
  have gC := gatherE H b grid hq C (by omega) (L := e49 H b aK aP aG grid aA aQ aR aZ aT)
    (P := Q47' H b aK aP aG grid aA aQ aR aZ aT) ((hlay H b grid).rr ∘ Sum.inr) ((hlay H b grid).cc ∘ Sum.inl)
    hs hdi (.var 1) (.var 2) (.var 46) (.var 46) aQ aT aT
    (by simp [Atom.WS]) (by simp [Atom.lmax]) (by evs_bk)
    (fun m hm => ⟨hm.1.1.1.2, heapAt_of_eq t2 (tabs_heapAt H hm.2).2.1, heapAt_of_eq t3 (tabs_heapAt H hm.2).2.2.1⟩)
  have gD := gatherE H b grid hq C (by omega) (L := e49 H b aK aP aG grid aA aQ aR aZ aT)
    (P := Q47' H b aK aP aG grid aA aQ aR aZ aT) ((hlay H b grid).rr ∘ Sum.inr) ((hlay H b grid).cc ∘ Sum.inr)
    hs hs (.var 1) (.var 1) (.var 46) (.var 48) aQ aT (aT + dim H.C i)
    (by simp [Atom.WS]) (by simp [Atom.lmax]) (by evs_bk)
    (fun m hm => ⟨hm.1.1.1.2, heapAt_of_eq t2 (tabs_heapAt H hm.2).2.1, heapAt_of_eq t4 (tabs_heapAt H hm.2).2.2.2⟩)
  have gZ : IsTwin (TG.call 7 49 [.var 1, .var 8, .var 8, .var 15, .lit 0, .lit 1, .var 43]) 49
      (fun ys m => ys = e49 H b aK aP aG grid aA aQ aR aZ aT ∧ Q47' H b aK aP aG grid aA aQ aR aZ aT m)
      (fun _ _ => encPort H.F.K.W (hlay H b grid).zPort) (fun _ => Cg * frontWork H)
      (fun _ => hgB H b grid C) := by
    refine wmono (callE (hg (H.C.drop (i + 1)) H.F.K.W H.F.K.W (hlay H b grid).offA 0 1 (hlay H b grid).zPins aZ
      (fun x y c => aligned_length _ _ _ _ _ x y c)) rfl (by simp [Atom.WS]) ?_ ?_ (by evs_bk)
      (fun m hm => hm.1.2)) ?_ le_rfl
    · intro x hx
      have := one_le_hgB H b grid (C := C) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Atom.lmax, this]
    · intro _ _
      refine le_hgB H b grid 10 ?_ (by omega) (by omega)
      have h1 := gpB_le_bigW H hs
      have h2 := bigW_le H
      have h3 := offA_le_offZ H b grid
      omega
    · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ((sq_le_bigW H hs).trans (bigW_le H))
  have h := seqE hP gA (seqE hP gB (seqE hP gC (seqE hP gD gZ)))
  refine wmono (omono h ?_) (le_of_eq (by ring)) le_rfl
  simp only [portsEnc, List.append_assoc]
  rfl

end Parts

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
