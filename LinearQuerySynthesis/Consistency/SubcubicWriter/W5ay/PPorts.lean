import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PChosen

set_option autoImplicit false
set_option maxHeartbeats 5000000

/-! Supporting definitions and lemmas (`CircT`, `LiveT`, `RemT`, `RpT`, `readSingletonAt`, `midP`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PortW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain IBC.LP.HorE Exec Gen

/-! ## Shapes of the twins called -/

/-- Interface predicate for the Horner circuit twin `circ_twin'`. -/
abbrev CircT (T : LProg) (C : ℕ) : Prop := ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 42 (fun xs mm => xs = horArgs H aK aU aS b aG grid ∧ HorHeap H aK aU aS aG grid mm)
      (fun _ _ => encGtL ((H.F.stage.hor b grid).circ
        (WiredScreenNumber.Stage.next H.F.layout b grid) H.ds))
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + b + C * frontWork H).size + frontLit H + C)

/-- Interface predicate for `guardLive_twin_pf`. -/
abbrev LiveT (T : LProg) (C : ℕ) : Prop := ∀ (base w e d : ℕ) (P : ArrayPins d),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (w : ℤ), (e : ℤ), (d : ℤ)])
      (fun _ _ => [(WiredScreenGuard.live base w e P : ℤ)])
      (fun _ => C * (d * d + 1) * (w + e + 6) ^ 3)
      (fun _ => (base + C * (d * d + 1) * (w + e + 6) ^ 3).size + C)

/-- Interface predicate for `rem_twin_pf`. -/
abbrev RemT (T : LProg) (C : ℕ) : Prop := ∀ (base d m : ℕ) (r : List ℕ) (a : ℕ),
    IsTwin T 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (r.length : ℤ)] ∧
        HeapAt mm a (encL r))
      (fun _ _ => encGtL (remG base d m r))
      (fun _ => C * (r.length + (d + 1) ^ 2))
      (fun _ => (base + 4 * m + r.length + C * (d + 1) ^ 2).size + C)

/-- Interface predicate for `remPins_twin_pf`. -/
abbrev RpT (T : LProg) (C : ℕ) : Prop := ∀ (base d m : ℕ) (r : List ℕ),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (r.length : ℤ)])
      (fun _ _ => encL (remPins base d m r))
      (fun _ => C * (d + 1) ^ 3)
      (fun _ => (base + 4 * m + r.length + C * (d + 1) ^ 3).size + C)

/-! ## The computing part (levels 68 to 92) -/

private theorem readSingletonAt {m : Mem} {a index : ℕ} {z : ℤ}
    (h : HeapAt m a [z]) (hi : index = a) :
    index < m.heap.length ∧ m.heap.getD index 0 = z := by
  subst index
  simpa using (heapAt_cell h (j := 0) (by simp))

/-- The program from level 68 to the output part at level 92. -/
def midP (TC TL TRm TRp outB : LProg) : LProg :=
  .count (TC.call 42 69 (idArgs 38 ++ [.var 61, .var 44, .var 49, .var 47]))
  (.bind .div (.var 68) (.lit 3)
  (.bind .add (.var 64) (.var 69)
  (matP 71 (shiftP (TL.call 4 71 [.var 70, .var 22, .var 33, .var 2]) 71 1)
  (.hget (.var 73)
  (.bind .add (.var 74) (.lit 1)
  (.bind .add (.var 33) (.lit 4)
  (.bind .mul (.var 2) (.var 2)
  (.bind .mul (.var 77) (.lit 2)
  (.bind .mul (.var 78) (.var 76)
  (.bind .add (.var 75) (.var 79)
  (.count (TRm.call 5 82 [.var 80, .var 5, .var 9, .var 41, .var 4])
  (.bind .div (.var 81) (.lit 3)
  (.bind .add (.var 80) (.var 82)
  (matP 84 (shiftP (TL.call 4 84 [.var 83, .var 53, .var 6, .var 1]) 84 1)
  (.hget (.var 86)
  (.bind .add (.var 87) (.lit 1)
  (matP 89 (shiftP (TRp.call 4 89 [.var 80, .var 5, .var 9, .var 4]) 89 1) outB)))))))))))))))))

section Mid

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ)

/-- The child's word width `b` (the guard's `e`). -/
noncomputable abbrev bw : ℕ := Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1)

/-- The parameters at level 92. -/
noncomputable def L92 (aR aG aX aS aM af aa aRf : ℕ) : List ℤ :=
  Lpre H aK aU aR aG aX aS aM ++ [((encGtL (circG H)).length : ℤ)] ++ [((circG H).length : ℤ)] ++
    [((top H : ℕ) : ℤ)] ++
    [(([((H.flag : ℕ) : ℤ)]).length : ℤ), ((af + ([((H.flag : ℕ) : ℤ)]).length : ℕ) : ℤ), (af : ℤ)] ++
    [((H.flag : ℕ) : ℤ)] ++ [((H.flag + 1 : ℕ) : ℤ)] ++ [((bw H + 4 : ℕ) : ℤ)] ++
    [((dim H.C i * dim H.C i : ℕ) : ℤ)] ++ [((dim H.C i * dim H.C i * 2 : ℕ) : ℤ)] ++
    [((dim H.C i * dim H.C i * 2 * (bw H + 4) : ℕ) : ℤ)] ++ [((H.M : ℕ) : ℤ)] ++
    [((encGtL H.tailG).length : ℤ)] ++ [((H.tailG.length : ℕ) : ℤ)] ++ [((H.M₂ : ℕ) : ℤ)] ++
    [(([((H.active : ℕ) : ℤ)]).length : ℤ), ((aa + ([((H.active : ℕ) : ℤ)]).length : ℕ) : ℤ), (aa : ℤ)] ++
    [((H.active : ℕ) : ℤ)] ++ [((H.base + H.front.length : ℕ) : ℤ)] ++
    [((encL H.refs).length : ℤ), ((aRf + (encL H.refs).length : ℕ) : ℤ), (aRf : ℤ)]

/-- The heap at level 92. -/
def Q92 (aR aG aX aS aM af aa aRf : ℕ) (m : Mem) : Prop :=
  ((Qpre H aK aU aR aG aX aS aM m ∧ HeapAt m af [((H.flag : ℕ) : ℤ)]) ∧ HeapAt m aa [((H.active : ℕ) : ℤ)]) ∧
    HeapAt m aRf (encL H.refs)

theorem hpQ92 (aR aG aX aS aM af aa aRf : ℕ) : HP (Q92 H aK aU aR aG aX aS aM af aa aRf) :=
  (((hpQ H aK aU aR aG aX aS aM).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)

theorem L92_length (aR aG aX aS aM af aa aRf : ℕ) : (L92 H aK aU aR aG aX aS aM af aa aRf).length = 92 := by
  simp only [L92, List.length_append, Lpre_length, List.length_cons, List.length_nil]

end Mid

/-- The constant the ports need. -/
def cP (Ca Cq Cr Ci Cg Cm Cc Cl Crm Crp cl : ℕ) : ℕ :=
  4096 * (Ca + Cq + Cr + Ci + Cg + Cm + Cc + Cl + Crm + Crp + cl + 1)

/-- The work of the computing part, per unit of `frontWork`. -/
def wMid (Cc Cl Crm Crp : ℕ) : ℕ := 4096 * (Cc + Cl + Crm + Crp + 1)

theorem mid_twin {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) (hOK : FrontOK H)
    {Ca Cq Cr Ci Cg Cm Cc Cl Crm Crp cl : ℕ} {TQ TG TC TL TRm TRp : LProg}
    (hQ : QuotT TQ Cq) (hG : PhT TG Cg) (hCc : CircT TC Cc) (hL1 : LiveT TL Cl) (hRm : RemT TRm Crm)
    (hRp : RpT TRp Crp)
    (hl : ∀ (base w e d : ℕ) (P : ArrayPins d),
      WiredScreenGuard.live base w e P ≤ base + cl * ((d * d + 1) * (w + e + 6) ^ 3))
    (C : ℕ) (hC : cP Ca Cq Cr Ci Cg Cm Cc Cl Crm Crp cl ≤ C) {outB : LProg} {out : List ℤ} {WB : ℕ}
    (aR aG aX aS aM : ℕ)
    (hb : ∀ af aa aRf : ℕ, IsTwin outB 92
      (fun ys m => ys = L92 H aK aU aR aG aX aS aM af aa aRf ∧ Q92 H aK aU aR aG aX aS aM af aa aRf m)
      (fun _ _ => out) (fun _ => WB) (fun _ => bB H C)) :
    IsTwin (midP TC TL TRm TRp outB) 68
      (fun ys m => ys = Lpre H aK aU aR aG aX aS aM ∧ Qpre H aK aU aR aG aX aS aM m)
      (fun _ _ => out) (fun _ => wMid Cc Cl Crm Crp * frontWork H + WB) (fun _ => bB H C) := by
  obtain ⟨d1, di1, W1, D1, e1, ex1, base1, card1, div1, prime1, tol1, w1, outW1, V1, K12_1, b1⟩ := pubs H
  obtain ⟨mW, mq, mr, mKL, mL, mmat, min, mpins, ml1, ml2, mrem, mrp, mres, mvals, mch, mdd, mdi⟩ := meas H
  change (dim H.C i * dim H.C i + 1) * (H.V + bw H + 6) ^ 3 ≤ 512 * frontWork H at ml1
  change dim H.C i * dim H.C i * 2 * (bw H + 4) ≤ 10 * frontWork H at mres
  change bw H ≤ frontNum H at b1
  have hdSquare : (AssembledBit.D H.C + 1) ^ 2 ≤ frontWork H :=
    (Nat.pow_le_pow_right (by omega : 1 ≤ AssembledBit.D H.C + 1) (by decide : 2 ≤ 3)).trans mrp
  have f1 := fW1 H
  have hbase := base_eq H
  have hrw := regW_len H
  have hB1 : 1 ≤ bB H C := le_trans (by unfold cP at hC; omega) (bB_ge H C)
  have hCf : cP Ca Cq Cr Ci Cg Cm Cc Cl Crm Crp cl * frontWork H ≤ C * frontWork H := Nat.mul_le_mul_right _ hC
  have hCe : cP Ca Cq Cr Ci Cg Cm Cc Cl Crm Crp cl * frontWork H =
      4096 * (Ca * frontWork H) + 4096 * (Cq * frontWork H) + 4096 * (Cr * frontWork H) +
      4096 * (Ci * frontWork H) + 4096 * (Cg * frontWork H) + 4096 * (Cm * frontWork H) +
      4096 * (Cc * frontWork H) + 4096 * (Cl * frontWork H) + 4096 * (Crm * frontWork H) +
      4096 * (Crp * frontWork H) + 4096 * (cl * frontWork H) + 4096 * frontWork H := by unfold cP; ring
  have hWe : wMid Cc Cl Crm Crp * frontWork H = 4096 * (Cc * frontWork H) + 4096 * (Cl * frontWork H) +
      4096 * (Crm * frontWork H) + 4096 * (Crp * frontWork H) + 4096 * frontWork H := by unfold wMid; ring
  have hdi : dim H.C i ≤ H.d := HorW.dimi_le H
  -- lengths of the called twins' outputs
  have lq : 3 * (qG H).length ≤ 2 * (Cq * frontWork H) := by
    have h := olen_heap (hQ H.base H.Q.d (WiredPhaseAddressIndex.divisor H.C i) H.regW 0) rfl
    rw [HorW.encGtL_length] at h
    have := mulc (c := Cq) mq
    rw [qG_eq]
    omega
  have lp : 3 * (phG H).length ≤ Cg * frontWork H := by
    have h := olen_heap (hG (HorW.phA H (after H)) (grid H) 0) rfl
    rw [HorW.encGtL_length] at h
    have := Nat.mul_le_mul_left Cg (HorW.phWork_le H (after H))
    show 3 * ((HorW.phA H (after H)).numbered (grid H)).gates.length ≤ _
    omega
  have lc : 3 * (circG H).length ≤ Cc * frontWork H := by
    obtain ⟨m₀, bK, bU, bS, bG, hm₀⟩ := horHeap_ex H (grid H)
    have h := HorW.out_len_le (hCc C₀ n p i H bK bU bS (after H) bG (grid H) hOK) (m := m₀)
      (xs := horArgs H bK bU bS (after H) bG (grid H)) (by simp only [horArgs, List.length_append, frontArgs_length, List.length_cons, List.length_nil]) ⟨rfl, hm₀⟩
    rw [HorW.encGtL_length] at h
    exact h
  have ltl : 3 * H.tailG.length ≤ 2 * (Crm * frontWork H) := by
    have h := olen_heap (hRm H.M (AssembledBit.D H.C) (card H.C i) H.regW 0) rfl
    rw [HorW.encGtL_length] at h
    have := mulc (c := Crm) mrem
    show 3 * (remG _ _ _ _).length ≤ _
    omega
  have lrf : (encL H.refs).length ≤ Crp * frontWork H := by
    have h := olen_free (hRp H.M (AssembledBit.D H.C) (card H.C i) H.regW) rfl
    exact h.trans (Nat.mul_le_mul_left _ mrp)
  -- values
  have hafter : after H ≤ frontNum H + Cq * frontWork H := by show H.base + (qG H).length ≤ _; omega
  have hnxt : nxt H ≤ frontNum H + Cq * frontWork H + Cg * frontWork H := by rw [nxt_eq]; omega
  have htop : top H ≤ frontNum H + Cq * frontWork H + Cg * frontWork H + Cc * frontWork H := by
    rw [top_eq]; omega
  have hflag : H.flag ≤ frontNum H + Cq * frontWork H + Cg * frontWork H + Cc * frontWork H +
      512 * (cl * frontWork H) := by
    rw [flag_eq]
    change WiredScreenGuard.live (top H) H.V (bw H) (cpins H) ≤ _
    have h1 := hl (top H) H.V (bw H) (dim H.C i) (cpins H)
    have h2 := mulc (c := cl) ml1
    exact le_trans h1 (by omega)
  have hres : dim H.C i * (dim H.C i * 2) * (bw H + 4) = dim H.C i * dim H.C i * 2 * (bw H + 4) := by ring
  have hM : H.M ≤ frontNum H + Cq * frontWork H + Cg * frontWork H + Cc * frontWork H +
      512 * (cl * frontWork H) + 11 * frontWork H := by
    rw [M_flag, hres]; omega
  have hM2 : H.M₂ ≤ frontNum H + Cq * frontWork H + Cg * frontWork H + Cc * frontWork H +
      512 * (cl * frontWork H) + 11 * frontWork H + Crm * frontWork H := by
    rw [M₂_eq]; omega
  have hact : H.active ≤ frontNum H + Cq * frontWork H + Cg * frontWork H + Cc * frontWork H +
      2560 * (cl * frontWork H) + 11 * frontWork H + Crm * frontWork H := by
    rw [active_eq]
    have h1 := hl H.M₂ (H.e + 4) H.e H.d (RecordRoot.matrix H.d H.W H.e)
    have h2 := mulc (c := cl) ml2
    omega
  have hend : H.base + H.front.length ≤ frontNum H + Cq * frontWork H + Cg * frontWork H +
      Cc * frontWork H + 2560 * (cl * frontWork H) + 12 * frontWork H + Crm * frontWork H := by
    rw [end_eq]; omega
  have hP := hpQ H aK aU aR aG aX aS aM
  let wRefs := Crp * (AssembledBit.D H.C + 1) ^ 3 + 7 * (encL H.refs).length + WB + 10
  let wActive := Cl * (H.d * H.d + 1) * (H.e + 4 + H.e + 6) ^ 3 + 7 * 1 + (2 + (1 + wRefs)) + 10
  let wRem := 4 + Crm * (H.regW.length + (AssembledBit.D H.C + 1) ^ 2) + (1 + (1 + wActive))
  let wFlag := Cl * (dim H.C i * dim H.C i + 1) * (H.V + bw H + 6) ^ 3 + 7 * 1 +
    (2 + (1 + (1 + (1 + (1 + (1 + (1 + wRem))))))) + 10
  have h : IsTwin (midP TC TL TRm TRp outB) 68
      (fun ys m => ys = Lpre H aK aU aR aG aX aS aM ∧ Qpre H aK aU aR aG aX aS aM m)
      (fun _ _ => out) (fun _ => 4 + Cc * frontWork H + (1 + (1 + wFlag))) (fun _ => bB H C) := by
    -- the Horner circuit, counted
    refine countE (WP := (Cc * frontWork H)) (WB := (1 + (1 + wFlag))) hP (fun q => callE (PG := fun mm => HorHeap H aK aU aS aG (grid H) mm)
        (omono (hCc C₀ n p i H aK aU aS (after H) aG (grid H) hOK) (rfl : _ = encGtL (circG H)))
        (by simp [idArgs_length]) (ws_id 38 69 _ (by omega) (by simp [Atom.WS]))
        (lmaxB _ (lmax_id 38 _ (by simp [Atom.lmax])) hB1)
        (fun _ _ => szBL H (k := 1) (M := Cq * frontWork H + Cc * frontWork H) (by omega) (by omega)
          (by unfold cP at hC; omega))
        (by
          simp only [Lpre, horArgs, List.append_assoc, List.cons_append, List.nil_append,
            argVals_fa]
          psimp)
        (fun _ hp => ⟨⟨rfl, hp.1.1.1.1.1, hp.1.2⟩, hp.1.1.1.2⟩)) ?_
    refine bindE (WB := (1 + wFlag)) (x := ((circG H).length : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [Lpre]; psimp) (nb H (C := C) (M := Cc * frontWork H) (by omega) (fun _ _ => by omega)) ?_
    refine bindE (WB := wFlag) (x := ((top H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by rw [top_eq]; simp only [Lpre]; psimp)
      (nb H (x := top H) (C := C) (M := Cq * frontWork H + Cg * frontWork H + Cc * frontWork H) (by omega) (fun _ _ => by simpa only [← Nat.add_assoc] using htop)) ?_
    -- the child flag
    refine matE (WT := (Cl * (dim H.C i * dim H.C i + 1) * (H.V + bw H + 6) ^ 3)) (WB := (2 + (1 + (1 + (1 + (1 + (1 + (1 + wRem)))))))) (o := [((H.flag : ℕ) : ℤ)]) hP (by simp only [List.length_append, Lpre_length, List.length_cons,
        List.length_nil])
      (callE (PG := fun _ => True) (omono (freeE (hL1 (top H) H.V (bw H) (dim H.C i) (cpins H))) (by rw [flag_eq]; rfl))
        rfl (by simp [Atom.WS]) (lmaxB _ (by simp [Atom.lmax]) hB1)
        (fun _ _ => szB H (k := 1) (M := Cq * frontWork H + Cg * frontWork H + Cc * frontWork H +
            512 * (Cl * frontWork H)) (by
          have := mulc (c := Cl) ml1
          rw [Nat.mul_assoc] at *
          omega) (by omega) (by unfold cP at hC; omega))
        (by simp only [Lpre]; psimp) (fun _ _ => trivial)) (fun af => ?_)
    refine hgetE (WB := (1 + (1 + (1 + (1 + (1 + (1 + wRem))))))) (x := ((H.flag : ℕ) : ℤ)) (by simp [Atom.WS]) (fun m hm => ?_) ?_
    · refine readSingletonAt hm.2 ?_
      simp only [Lpre]
      psimp
    refine bindE (WB := (1 + (1 + (1 + (1 + (1 + wRem)))))) (x := ((H.flag + 1 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [Lpre]; psimp)
      (nb H (C := C) (M := Cq * frontWork H + Cg * frontWork H + Cc * frontWork H + 512 * (cl * frontWork H) +
        frontWork H) (by omega) (fun _ _ => by omega)) ?_
    refine bindE (WB := (1 + (1 + (1 + (1 + wRem))))) (x := ((bw H + 4 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [Lpre]; psimp) (nb H (C := C) (M := 4 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
    refine bindE (WB := (1 + (1 + (1 + wRem)))) (x := ((dim H.C i * dim H.C i : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [Lpre]; psimp) (nb H (C := C) (M := 2 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
    refine bindE (WB := (1 + (1 + wRem))) (x := ((dim H.C i * dim H.C i * 2 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [Lpre]; psimp) (nb H (C := C) (M := 2 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
    refine bindE (WB := (1 + wRem)) (x := ((dim H.C i * dim H.C i * 2 * (bw H + 4) : ℕ) : ℤ)) (by simp [Atom.WS])
      (by simp [Atom.WS]) (by simp only [Lpre]; psimp)
      (nb H (C := C) (M := 10 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
    refine bindE (WB := wRem) (x := ((H.M : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by rw [M_flag, hres]; simp only [Lpre]; psimp)
      (nb H (x := H.M) (C := C) (M := Cq * frontWork H + Cg * frontWork H + Cc * frontWork H + 512 * (cl * frontWork H) +
        11 * frontWork H) (by omega) (fun _ _ => by simpa only [← Nat.add_assoc] using hM)) ?_
    -- the register remainder, counted
    refine countE (WP := (Crm * (H.regW.length + (AssembledBit.D H.C + 1) ^ 2))) (WB := (1 + (1 + wActive))) ((hP.and (hp_heapAt _ _))) (fun q => callE (PG := fun mm => HeapAt mm aR (encL H.regW))
        (omono (hRm H.M (AssembledBit.D H.C) (card H.C i) H.regW aR) (rfl : _ = encGtL H.tailG))
        rfl (by simp [Atom.WS]) (lmaxB _ (by simp [Atom.lmax]) hB1)
        (fun _ _ => szB H (k := 3) (M := Cq * frontWork H + Cg * frontWork H + Cc * frontWork H +
            512 * (cl * frontWork H) + 11 * frontWork H + Crm * frontWork H) (by
          have := mulc (c := Crm) (show (AssembledBit.D H.C + 1) ^ 2 ≤ 1 * frontWork H by omega)
          omega) (by omega) (by unfold cP at hC; omega))
        (by simp only [Lpre]; psimp) (fun _ hp => hp.1.1.1.1.1.2)) ?_
    refine bindE (WB := (1 + wActive)) (x := ((H.tailG.length : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [Lpre]; psimp) (nb H (C := C) (M := Crm * frontWork H) (by omega) (fun _ _ => by omega)) ?_
    refine bindE (WB := wActive) (x := ((H.M₂ : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by rw [M₂_eq]; simp only [Lpre]; psimp)
      (nb H (x := H.M₂) (C := C) (M := Cq * frontWork H + Cg * frontWork H + Cc * frontWork H + 512 * (cl * frontWork H) +
        11 * frontWork H + Crm * frontWork H) (by omega) (fun _ _ => by simpa only [← Nat.add_assoc] using hM2)) ?_
    -- the active bit
    refine matE (WT := (Cl * (H.d * H.d + 1) * (H.e + 4 + H.e + 6) ^ 3)) (WB := (2 + (1 + wRefs))) (o := [((H.active : ℕ) : ℤ)]) (hP.and (hp_heapAt _ _))
      (by simp only [List.length_append, Lpre_length, List.length_cons, List.length_nil])
      (callE (PG := fun _ => True) (omono (freeE (hL1 H.M₂ (H.e + 4) H.e H.d (RecordRoot.matrix H.d H.W H.e))) (by rw [active_eq]))
        rfl (by simp [Atom.WS]) (lmaxB _ (by simp [Atom.lmax]) hB1)
        (fun _ _ => szB H (k := 1) (M := Cq * frontWork H + Cg * frontWork H + Cc * frontWork H +
            512 * (cl * frontWork H) + 11 * frontWork H + Crm * frontWork H + 2048 * (Cl * frontWork H)) (by
          have := mulc (c := Cl) ml2
          rw [Nat.mul_assoc] at *
          omega) (by omega) (by unfold cP at hC; omega))
        (by simp only [Lpre]; psimp) (fun _ _ => trivial)) (fun aa => ?_)
    refine hgetE (WB := (1 + wRefs)) (x := ((H.active : ℕ) : ℤ)) (by simp [Atom.WS]) (fun m hm => ?_) ?_
    · refine readSingletonAt hm.2 ?_
      simp only [Lpre]
      psimp
    refine bindE (WB := wRefs) (x := ((H.base + H.front.length : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by rw [end_eq]; simp only [Lpre]; psimp)
      (nb H (x := H.base + H.front.length) (C := C) (M := Cq * frontWork H + Cg * frontWork H + Cc * frontWork H + 2560 * (cl * frontWork H) +
        12 * frontWork H + Crm * frontWork H) (by omega) (fun _ _ => by simpa only [← Nat.add_assoc] using hend)) ?_
    -- the remainder's output words
    refine matE (WT := (Crp * (AssembledBit.D H.C + 1) ^ 3)) (WB := WB) (o := encL H.refs) ((hP.and (hp_heapAt _ _)).and (hp_heapAt _ _))
      (by simp only [List.length_append, Lpre_length, List.length_cons, List.length_nil])
      (callE (omono (freeE (hRp H.M (AssembledBit.D H.C) (card H.C i) H.regW)) (rfl : _ = encL H.refs))
        rfl (by simp [Atom.WS]) (lmaxB _ (by simp [Atom.lmax]) hB1)
        (fun _ _ => szB H (k := 3) (M := Cq * frontWork H + Cg * frontWork H + Cc * frontWork H +
            512 * (cl * frontWork H) + 11 * frontWork H + Crp * frontWork H) (by
          have := Nat.mul_le_mul_left Crp mrp
          omega) (by omega) (by unfold cP at hC; omega))
        (by simp only [Lpre]; psimp) (fun _ _ => trivial)) (fun aRf => ?_)
    exact hb af aa aRf
  refine wmono h ?_ le_rfl
  have a1 : Cl * (dim H.C i * dim H.C i + 1) * (H.V + bw H + 6) ^ 3 ≤ 512 * (Cl * frontWork H) := by
    rw [Nat.mul_assoc]; exact mulc ml1
  have a2 : Crm * (H.regW.length + (AssembledBit.D H.C + 1) ^ 2) ≤ 2 * (Crm * frontWork H) := mulc mrem
  have a3 : Cl * (H.d * H.d + 1) * (H.e + 4 + H.e + 6) ^ 3 ≤ 2048 * (Cl * frontWork H) := by
    rw [Nat.mul_assoc]; exact mulc ml2
  have a4 : Crp * (AssembledBit.D H.C + 1) ^ 3 ≤ Crp * frontWork H := Nat.mul_le_mul_left _ mrp
  dsimp only [wFlag, wRem, wActive, wRefs]
  omega

end PortW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
