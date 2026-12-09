import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PBound

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! # The common prefix of `ports_twin_stmt` and `chosen_twin_pf` -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PortW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain IBC.LP.HorE Exec Gen

/-! ## Shapes of the twins called (the interface or proved statements) -/

/--  `affine_twin`. -/
abbrev AffT (T : LProg) (C : ℕ) : Prop := ∀ (a s m : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i))
      (fun _ => C * (m + 1)) (fun _ => (a + s * m).size + C)

/-- Interface predicate for `quot_twin_pf`. -/
abbrev QuotT (T : LProg) (C : ℕ) : Prop := ∀ (base d m : ℕ) (ws : List ℕ) (a : ℕ),
    IsTwin T 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)] ∧
        HeapAt mm a (encL ws))
      (fun _ _ => encGtL (WiredPhaseQuot.gates base d m ws))
      (fun _ => C * (ws.length + (d + 1) ^ 2))
      (fun _ => (base + 4 * m + ws.length + C * (d + 1) ^ 2).size + C)

/-- Interface predicate for `quotRefs_twin_pf`. -/
abbrev RefsT (T : LProg) (C : ℕ) : Prop := ∀ (base d m B : ℕ) (ws : List ℕ),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (B : ℤ)])
      (fun _ _ => encL (WiredPhaseQuot.refs base d m B ws))
      (fun _ => C * (d + 1) ^ 3)
      (fun _ => (base + 4 * m + B + C * (d + 1) ^ 3).size + C)

/-- Interface predicate for `inputPins_twin_concrete`. -/
abbrev InT (T : LProg) (C : ℕ) : Prop := ∀ (d w W z₀ : ℕ) (R : ComplexFeedbackInput.ArrayPins d)
    (a : ℕ), (∀ i j c, (R i j c).length = w) →
    IsTwin T 5 (fun xs m => xs = [(d : ℤ), (w : ℤ), (W : ℤ), (z₀ : ℤ), (a : ℤ)] ∧ HeapAt m a (encAP R))
      (fun _ _ => RowsTwin.encWords (WiredRows.cells d d) (WiredRowsInput.pins W z₀ R))
      (fun _ => C * (d * d + 1) * (W + 1)) (fun _ => (d + w + W + z₀ + 1).size + C)

/-- Interface predicate for `phaseGates_twin_stmt`. -/
abbrev PhT (T : LProg) (C : ℕ) : Prop := ∀ (A : WiredPhase.Layout) (ws : List ℕ) (aW : ℕ),
    IsTwin T 9 (fun xs mm => xs = phArgs A aW ws ∧ HeapAt mm aW (encL ws))
      (fun _ _ => encGtL (A.numbered ws).gates)
      (fun _ => C * phWork A)
      (fun _ => (A.base + A.z₀ + A.P + A.t + C * phWork A).size + C)

/-- Interface predicate for `muxPins_twin'`. -/
abbrev MuxT (T : LProg) (C : ℕ) : Prop := ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b : ℕ), FrontOK H →
    IsTwin T 40 (fun xs mm => xs = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ∧
        BuildQ H aK aU aS (frontArgs H aK aU ++ [(aS : ℤ)]) mm)
      (fun _ _ => encL (H.F.layout.mux b H.ds).pins)
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + b + C * frontWork H).size + frontLit H + C)

/-! ## Helpers -/

/-- A twin without a memory condition, in the exact-parameter form. -/
theorem freeE {T : LProg} {k : ℕ} {L o : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs _ => xs = L) (fun _ _ => o) (fun _ => W) (fun _ => B)) :
    IsTwin T k (fun xs _ => xs = L ∧ True) (fun _ _ => o) (fun _ => W) (fun _ => B) :=
  TW5.weaken h (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

theorem affine_range' (a m : ℕ) : encL ((List.range m).map fun i => a + 1 * i) = encL (List.range' a m) := by
  rw [List.range'_eq_map_range]; simp

theorem mulc {c a b k : ℕ} (h : a ≤ k * b) : c * a ≤ k * (c * b) :=
  calc c * a ≤ c * (k * b) := Nat.mul_le_mul_left _ h
    _ = k * (c * b) := by ring

theorem heapAt_zero (l : List ℤ) : HeapAt ⟨[], l⟩ 0 l := ⟨by simp, fun j _ => by simp⟩

/-- The output of a twin reading one heap list is at most its work. -/
theorem olen_heap {T : LProg} {k : ℕ} {L l o : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs mm => xs = L ∧ HeapAt mm 0 l) (fun _ _ => o) (fun _ => W) (fun _ => B))
    (hk : L.length = k) : o.length ≤ W :=
  HorW.out_len_le h (m := ⟨[], l⟩) hk ⟨rfl, heapAt_zero l⟩

theorem olen_free {T : LProg} {k : ℕ} {L o : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs _ => xs = L) (fun _ _ => o) (fun _ => W) (fun _ => B))
    (hk : L.length = k) : o.length ≤ W :=
  HorW.out_len_le h (m := ⟨[], []⟩) hk rfl

theorem lmaxB {B : ℕ} (as : List Atom) (h : ∀ a ∈ as, a.lmax ≤ 1) (hB : 1 ≤ B) : ∀ a ∈ as, a.lmax ≤ B :=
  fun a ha => (h a ha).trans hB

theorem ws_id (k d : ℕ) (extra : List Atom) (hk : k ≤ d) (he : ∀ a ∈ extra, a.WS d) :
    ∀ a ∈ idArgs k ++ extra, a.WS d := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · have := idArgs_ws (k := k) (e := d - k) a h
    rwa [show k + (d - k) = d by omega] at this
  · exact he a h

theorem lmax_id (k : ℕ) (extra : List Atom) (he : ∀ a ∈ extra, a.lmax ≤ 1) :
    ∀ a ∈ idArgs k ++ extra, a.lmax ≤ 1 := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · simp only [idArgs, List.mem_map] at h
    obtain ⟨_, _, rfl⟩ := h
    simp [Atom.lmax]
  · exact he a h

theorem argVals_fa {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) (rest : List ℤ)
    (ex : List Atom) :
    argVals (frontArgs H aK aU ++ rest) (idArgs 38 ++ ex) = frontArgs H aK aU ++ argVals (frontArgs H aK aU ++ rest) ex := by
  have h := argVals_idArgs (ys := rest) (frontArgs_length H aK aU)
  unfold argVals at h ⊢
  rw [List.map_append, h]

theorem hpF {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) : HP (FrontHeap H aK aU) :=
  fun m m' t h e => ⟨hp_heapAt _ _ m m' t h.1 e, hp_heapAt _ _ m m' t h.2 e⟩

theorem encL_len (l : List ℕ) : (encL l).length = l.length := by simp [encL]

theorem phArgs_eq' {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aG : ℕ) (grid : List ℕ) :
    phArgs (HorW.phA H b) aG grid = [(H.C.K : ℤ), (H.C.L : ℤ), (H.C.drop (i + 1) : ℤ), (H.C.prime : ℤ),
      ((H.C.tolerance i + 1 : ℕ) : ℤ), (b : ℤ), ((0 : ℕ) : ℤ), (aG : ℤ), (grid.length : ℤ)] := rfl

theorem phA_fields {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) :
    (HorW.phA H b).base = b ∧ (HorW.phA H b).z₀ = 0 ∧ (HorW.phA H b).P = H.C.prime ∧
      (HorW.phA H b).t = H.C.tolerance i + 1 := ⟨rfl, rfl, rfl, rfl⟩

theorem heapAt_of {L pre l post : List ℤ} (h : L = pre ++ l ++ post) : HeapAt ⟨[], L⟩ pre.length l := by
  subst h
  refine ⟨by simp, fun j hj => ?_⟩
  show (pre ++ l ++ post).getD (pre.length + j) 0 = l.getD j 0
  rw [getD_app_left _ _ _ _ (by simp; omega), getD_app_right]

/-- A heap holding the Horner assembly's lists (for bounds that do not depend on the memory). -/
theorem horHeap_ex {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (grid : List ℕ) :
    ∃ (m : Mem) (aK aU aS aG : ℕ), HorHeap H aK aU aS aG grid m := by
  refine ⟨⟨[], (encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K)) ++ H.ds.flatMap RowsTwin.encBits ++
    RowsTwin.encWords (WiredRows.cells H.d H.d) H.F.layout.source ++ encL grid⟩, ([] : List ℤ).length,
    (encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K)).length,
    ((encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K)) ++ H.ds.flatMap RowsTwin.encBits).length,
    ((encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K)) ++ H.ds.flatMap RowsTwin.encBits ++
      RowsTwin.encWords (WiredRows.cells H.d H.d) H.F.layout.source).length,
    ⟨rfl, ⟨heapAt_of (post := H.ds.flatMap RowsTwin.encBits ++
      RowsTwin.encWords (WiredRows.cells H.d H.d) H.F.layout.source ++ encL grid) (by simp [List.append_assoc]),
      heapAt_of (post := RowsTwin.encWords (WiredRows.cells H.d H.d) H.F.layout.source ++ encL grid)
        (by simp [List.append_assoc])⟩, heapAt_of (post := encL grid) rfl⟩,
      heapAt_of (post := []) (by simp)⟩

/-- Parameter lookups on the front's levels. -/
macro "psimp" : tactic => `(tactic| (simp (disch := omega) only [Atom.ev, Op.app, argVals, List.map_cons,
  List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append, HorW.fa_getD,
  HorW.frontArgs_getD, HorW.fa_getD36, HorW.fa_getD37, frontPub, List.getD_cons_zero, List.getD_cons_succ,
  List.cons.injEq, and_true, true_and, Nat.reduceSub, Nat.cast_ofNat, List.append_cancel_left_eq,
  HorW.encGtL_length, encL_len, regW_len, Int.toNat_natCast] <;> (try push_cast) <;>
  first | done | (with_reducible rfl) | ring1 | omega))

/-! ## The prefix -/

/-- The source words of the level on the heap. -/
noncomputable abbrev srcE {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) : List ℤ :=
  RowsTwin.encWords (WiredRows.cells H.d H.d) H.F.layout.source

/-- The selector's pins on the heap. -/
noncomputable abbrev pinsE {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) : List ℤ :=
  encL (H.F.layout.mux (nxt H) H.ds).pins

/-- **The prefix program** (body at level 68). -/
def preP (TA TQ TR TI TG TM body : LProg) : LProg :=
  .bind .add (.var 4) (.lit 2)
  (matP 39 (shiftP (TA.call 3 39 [.var 38, .lit 1, .var 4]) 39 1)
  (.count (TQ.call 5 43 [.var 8, .var 11, .var 10, .var 41, .var 4])
  (.bind .div (.var 42) (.lit 3)
  (.bind .add (.var 8) (.var 43)
  (.bind .add (.var 13) (.lit 1)
  (.bind .mul (.var 12) (.var 45)
  (matP 47 (shiftP (TR.call 4 47 [.var 8, .var 11, .var 10, .var 46]) 47 1)
  (.bind .add (.var 38) (.var 4)
  (.bind .mul (.var 1) (.var 1)
  (.bind .mul (.var 51) (.lit 2)
  (.bind .add (.var 6) (.lit 4)
  (.bind .mul (.var 52) (.var 53)
  (matP 55 (shiftP (TA.call 3 55 [.var 50, .lit 1, .var 54]) 55 1)
  (.bind .add (.var 19) (.lit 2)
  (matP 59 (shiftP (TI.call 5 59 [.var 1, .var 53, .var 58, .lit 0, .var 57]) 59 1)
  (.count (TG.call 9 63 [.var 12, .var 13, .var 3, .var 14, .var 15, .var 44, .lit 0, .var 49, .var 47])
  (.bind .div (.var 62) (.lit 3)
  (.bind .add (.var 44) (.var 63)
  (matP 65 (shiftP (TM.call 40 65 (idArgs 38 ++ [.var 61, .var 64])) 65 1) body)))))))))))))))))))

section Pre

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ)

/-- The parameters at level 68. -/
noncomputable def Lpre (aR aG aX aS aM : ℕ) : List ℤ :=
  frontArgs H aK aU ++ [((2 + H.W : ℕ) : ℤ)] ++
    [((encL H.regW).length : ℤ), ((aR + (encL H.regW).length : ℕ) : ℤ), (aR : ℤ)] ++
    [((encGtL (qG H)).length : ℤ)] ++ [((qG H).length : ℤ)] ++ [((after H : ℕ) : ℤ)] ++
    [((H.C.L + 1 : ℕ) : ℤ)] ++ [((H.C.K * (H.C.L + 1) : ℕ) : ℤ)] ++
    [((encL (grid H)).length : ℤ), ((aG + (encL (grid H)).length : ℕ) : ℤ), (aG : ℤ)] ++
    [((2 + H.W + H.W : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * 2 : ℕ) : ℤ)] ++
    [((H.e + 4 : ℕ) : ℤ)] ++ [((H.d * H.d * 2 * (H.e + 4) : ℕ) : ℤ)] ++
    [((encAP (RecordRoot.matrix H.d H.W H.e)).length : ℤ),
      ((aX + (encAP (RecordRoot.matrix H.d H.W H.e)).length : ℕ) : ℤ), (aX : ℤ)] ++
    [((H.F.layout.w + 2 : ℕ) : ℤ)] ++
    [((srcE H).length : ℤ), ((aS + (srcE H).length : ℕ) : ℤ), (aS : ℤ)] ++
    [((encGtL (phG H)).length : ℤ)] ++ [((phG H).length : ℤ)] ++ [((nxt H : ℕ) : ℤ)] ++
    [((pinsE H).length : ℤ), ((aM + (pinsE H).length : ℕ) : ℤ), (aM : ℤ)]

/-- The heap at level 68. -/
def Qpre (aR aG aX aS aM : ℕ) (m : Mem) : Prop :=
  ((((FrontHeap H aK aU m ∧ HeapAt m aR (encL H.regW)) ∧ HeapAt m aG (encL (grid H))) ∧
    HeapAt m aX (encAP (RecordRoot.matrix H.d H.W H.e))) ∧ HeapAt m aS (srcE H)) ∧ HeapAt m aM (pinsE H)

theorem hpQ (aR aG aX aS aM : ℕ) : HP (Qpre H aK aU aR aG aX aS aM) :=
  (((((hpF H aK aU).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and
    (hp_heapAt _ _)

theorem Lpre_length (aR aG aX aS aM : ℕ) : (Lpre H aK aU aR aG aX aS aM).length = 68 := by
  simp only [Lpre, List.length_append, List.length_cons, List.length_nil, frontArgs_length]

end Pre

/-- The constant the prefix needs. -/
def cPre (Ca Cq Cr Ci Cg Cm : ℕ) : ℕ := 64 * (Ca + Cq + Cr + Ci + Cg + Cm + 1)

/-- The work of the prefix, per unit of `frontWork`. -/
def wPre (Ca Cq Cr Ci Cg Cm : ℕ) : ℕ := 512 * (Ca + Cq + Cr + Ci + Cg + Cm + 1)

/-- **The prefix**: a body at level 68 extends to a twin at the front's parameters. -/
theorem pre_twin {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) (hOK : FrontOK H)
    {TA TQ TR TI TG TM : LProg} {Ca Cq Cr Ci Cg Cm : ℕ} (hA : AffT TA Ca) (hQ : QuotT TQ Cq)
    (hR : RefsT TR Cr) (hI : InT TI Ci) (hG : PhT TG Cg) (hM : MuxT TM Cm) (C : ℕ)
    (hC : cPre Ca Cq Cr Ci Cg Cm ≤ C) {body : LProg} {out : List ℤ} {WB : ℕ}
    (hb : ∀ aR aG aX aS aM : ℕ, IsTwin body 68
      (fun ys m => ys = Lpre H aK aU aR aG aX aS aM ∧ Qpre H aK aU aR aG aX aS aM m)
      (fun _ _ => out) (fun _ => WB) (fun _ => bB H C)) :
    IsTwin (preP TA TQ TR TI TG TM body) 38 (fun ys m => ys = frontArgs H aK aU ∧ FrontHeap H aK aU m)
      (fun _ _ => out) (fun _ => wPre Ca Cq Cr Ci Cg Cm * frontWork H + WB) (fun _ => bB H C) := by
  -- facts
  obtain ⟨d1, di1, W1, D1, e1, ex1, base1, card1, div1, prime1, tol1, w1, outW1, V1, K12_1, b1⟩ := pubs H
  obtain ⟨mW, mq, mr, mKL, mL, mmat, min, -, -, -, -, -, -, -, -, -, -⟩ := meas H
  have f1 := fW1 H
  have hbase := base_eq H
  have hrw := regW_len H
  have hb' : H.d * H.d * 2 * (H.e + 4) + 2 + 2 * H.W = H.base := by rw [hbase]; ring
  have hdd1 : H.d * H.d ≤ H.d * H.d * 2 := by omega
  have hdd2 : H.d * H.d * 2 ≤ H.d * H.d * 2 * (H.e + 4) := Nat.le_mul_of_pos_right _ (by omega)
  have hB1 : 1 ≤ bB H C := le_trans (by unfold cPre at hC; omega) (bB_ge H C)
  have hCf : cPre Ca Cq Cr Ci Cg Cm * frontWork H ≤ C * frontWork H := Nat.mul_le_mul_right _ hC
  have hCe : cPre Ca Cq Cr Ci Cg Cm * frontWork H =
      64 * (Ca * frontWork H) + 64 * (Cq * frontWork H) + 64 * (Cr * frontWork H) + 64 * (Ci * frontWork H) + 64 * (Cg * frontWork H) + 64 * (Cm * frontWork H) +
        64 * frontWork H := by unfold cPre; ring
  have hWe : wPre Ca Cq Cr Ci Cg Cm * frontWork H =
      512 * (Ca * frontWork H) + 512 * (Cq * frontWork H) + 512 * (Cr * frontWork H) + 512 * (Ci * frontWork H) +
        512 * (Cg * frontWork H) + 512 * (Cm * frontWork H) + 512 * frontWork H := by unfold wPre; ring
  -- output lengths of the called twins
  have lq : 3 * (qG H).length ≤ 2 * (Cq * frontWork H) := by
    have h := olen_heap (hQ H.base H.Q.d (WiredPhaseAddressIndex.divisor H.C i) H.regW 0) rfl
    rw [HorW.encGtL_length] at h
    have := mulc (c := Cq) mq
    rw [qG_eq]
    omega
  have lg : (encL (grid H)).length ≤ Cr * frontWork H := by
    have h := olen_free (hR H.base H.Q.d (WiredPhaseAddressIndex.divisor H.C i) (H.C.K * (H.C.L + 1)) H.regW) rfl
    exact h.trans (Nat.mul_le_mul_left _ mr)
  have lx : (encAP (RecordRoot.matrix H.d H.W H.e)).length = H.d * H.d * 2 * (H.e + 4) := by
    rw [matrix_encAP_pf, encL_len, List.length_range']; ring
  have ls : (srcE H).length ≤ 8 * (Ci * frontWork H) := by
    have h := olen_heap (hI H.d (H.e + 4) (H.F.layout.w + 2) 0 (RecordRoot.matrix H.d H.W H.e) 0
      (matrix_len _ _ _)) rfl
    rw [← source_eq] at h
    have := Nat.mul_le_mul_left Ci min
    calc (srcE H).length ≤ Ci * (H.d * H.d + 1) * (H.F.layout.w + 2 + 1) := h
      _ = Ci * ((H.d * H.d + 1) * (H.F.layout.w + 2 + 1)) := by ring
      _ ≤ Ci * (8 * frontWork H) := this
      _ = 8 * (Ci * frontWork H) := by ring
  have lp : 3 * (phG H).length ≤ Cg * frontWork H := by
    have h := olen_heap (hG (HorW.phA H (after H)) (grid H) 0) rfl
    rw [HorW.encGtL_length] at h
    have := Nat.mul_le_mul_left Cg (HorW.phWork_le H (after H))
    show 3 * ((HorW.phA H (after H)).numbered (grid H)).gates.length ≤ _
    omega
  have lM : (pinsE H).length ≤ Cm * frontWork H := by
    obtain ⟨m₀, bK, bU, bS, bG, hm₀⟩ := horHeap_ex H (grid H)
    exact HorW.out_len_le (hM C₀ n p i H bK bU bS (nxt H) hOK) (m := m₀)
      (xs := frontArgs H bK bU ++ [(bS : ℤ), ((nxt H : ℕ) : ℤ)])
      (by simp only [List.length_append, frontArgs_length, List.length_cons, List.length_nil]) ⟨rfl, hm₀.1⟩
  have hafter : after H ≤ frontNum H + Cq * frontWork H := by
    show H.base + (qG H).length ≤ _; omega
  have hnxt : nxt H ≤ frontNum H + Cq * frontWork H + Cg * frontWork H := by
    rw [nxt_eq]; omega
  have hlr : (encL H.regW).length = H.W := by rw [encL_len, hrw]
  have a1 : Ca * (H.W + 1) ≤ 2 * (Ca * frontWork H) := mulc (by omega)
  have a2 : Cq * (H.regW.length + (H.Q.d + 1) ^ 2) ≤ 2 * (Cq * frontWork H) := mulc mq
  have a3 : Cr * (H.Q.d + 1) ^ 3 ≤ Cr * frontWork H := Nat.mul_le_mul_left _ mr
  have a4 : Ca * (H.d * H.d * 2 * (H.e + 4) + 1) ≤ 11 * (Ca * frontWork H) := mulc mmat
  have a5 : Ci * (H.d * H.d + 1) * (H.F.layout.w + 2 + 1) ≤ 8 * (Ci * frontWork H) := by
    rw [Nat.mul_assoc]; exact mulc min
  have a6 : Cg * phWork (HorW.phA H (after H)) ≤ Cg * frontWork H := Nat.mul_le_mul_left _ (HorW.phWork_le H _)
  have a7 : Cm * frontWork H ≤ Cm * frontWork H := le_rfl
  let wMux := Cm * frontWork H + 7 * (pinsE H).length + WB + 10
  let wPhase := 4 + Cg * phWork (HorW.phA H (after H)) + (1 + (1 + wMux))
  let wSource := Ci * (H.d * H.d + 1) * (H.F.layout.w + 2 + 1) + 7 * (srcE H).length + wPhase + 10
  let wMatrix := Ca * (H.d * H.d * 2 * (H.e + 4) + 1) +
    7 * (encAP (RecordRoot.matrix H.d H.W H.e)).length + (1 + wSource) + 10
  let wGrid := Cr * (H.Q.d + 1) ^ 3 + 7 * (encL (grid H)).length +
    (1 + (1 + (1 + (1 + (1 + wMatrix))))) + 10
  let wQuot := 4 + Cq * (H.regW.length + (H.Q.d + 1) ^ 2) + (1 + (1 + (1 + (1 + wGrid))))
  let wReg := Ca * (H.W + 1) + 7 * (encL H.regW).length + wQuot + 10
  -- the chain
  have h : ∃ Wc : ℕ, IsTwin (preP TA TQ TR TI TG TM body) 38
      (fun ys m => ys = frontArgs H aK aU ∧ FrontHeap H aK aU m) (fun _ _ => out) (fun _ => Wc)
      (fun _ => bB H C) ∧ Wc ≤ wPre Ca Cq Cr Ci Cg Cm * frontWork H + WB := by
    refine ⟨1 + wReg, ?_, ?_⟩
    · refine bindE (x := ((2 + H.W : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by simp only [Atom.ev, Op.app, frontArgs, frontPub, encL, List.map_cons, List.cons_append,
              List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring)
        (nb H (M := 2 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
      -- regW
      refine matE (o := encL H.regW) (hpF H aK aU) (by simp only [List.length_append, List.length_cons, List.length_nil, frontArgs_length])
        (callE (omono (freeE (hA (2 + H.W) 1 H.W)) (by rw [regW_eq_pf]; simp))
          rfl (by simp [Atom.WS]) (lmaxB _ (by simp [Atom.lmax]) hB1)
          (fun _ _ => szB H (k := 0) (M := 0) (by simp; omega) (by omega) (by unfold cPre at hC; omega))
          (by psimp) (fun _ _ => trivial)) (fun aR => ?_)
      -- quotient count
      refine countE ((hpF H aK aU).and (hp_heapAt _ _)) (fun q => callE (PG := fun mm => HeapAt mm aR (encL H.regW))
          (omono (hQ H.base H.Q.d (WiredPhaseAddressIndex.divisor H.C i) H.regW aR) (rfl : _ = encGtL (qG H)))
          rfl (by simp [Atom.WS]) (lmaxB _ (by simp [Atom.lmax]) hB1)
          (fun _ _ => szB H (k := 3) (M := Cq * frontWork H) (by
            have hs : (H.Q.d + 1) ^ 2 ≤ frontWork H :=
              (Nat.pow_le_pow_right (by omega : 0 < H.Q.d + 1) (by decide : 2 ≤ 3)).trans mr
            have := Nat.mul_le_mul_left Cq hs
            omega) (by omega) (by unfold cPre at hC; omega))
          (by psimp) (fun _ hp => hp.2)) ?_
      refine bindE (x := ((qG H).length : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by psimp)
        (nb H (M := Cq * frontWork H) (by omega) (fun _ _ => by omega)) ?_
      refine bindE (x := ((after H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by show _ = ((H.base + (qG H).length : ℕ) : ℤ); psimp)
        (nb H (M := Cq * frontWork H) (by omega) (fun _ _ => hafter)) ?_
      refine bindE (x := ((H.C.L + 1 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by psimp)
        (nb H (M := 2 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
      refine bindE (x := ((H.C.K * (H.C.L + 1) : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by psimp)
        (nb H (M := 2 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
      -- grid
      refine matE (o := encL (grid H)) (((hpF H aK aU).and (hp_heapAt _ _))) (by simp only [List.length_append, List.length_cons, List.length_nil, frontArgs_length])
        (callE (omono (freeE (hR H.base H.Q.d (WiredPhaseAddressIndex.divisor H.C i) (H.C.K * (H.C.L + 1)) H.regW))
            (rfl : _ = encL (grid H)))
          rfl (by simp [Atom.WS]) (lmaxB _ (by simp [Atom.lmax]) hB1)
          (fun _ _ => szB H (k := 3) (M := Cr * frontWork H + 2 * frontWork H) (by
            have := Nat.mul_le_mul_left Cr mr
            omega) (by omega) (by unfold cPre at hC; omega))
          (by psimp) (fun _ _ => trivial)) (fun aG => ?_)
      -- the state matrix
      refine bindE (x := ((2 + H.W + H.W : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by psimp)
        (nb H (M := 0) (by omega) (fun _ _ => by omega)) ?_
      refine bindE (x := ((H.d * H.d : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by psimp)
        (nb H (M := 0) (by omega) (fun _ _ => by omega)) ?_
      refine bindE (x := ((H.d * H.d * 2 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by psimp)
        (nb H (M := 0) (by omega) (fun _ _ => by omega)) ?_
      refine bindE (x := ((H.e + 4 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by psimp)
        (nb H (M := 4 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
      refine bindE (x := ((H.d * H.d * 2 * (H.e + 4) : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by psimp) (nb H (M := 0) (by omega) (fun _ _ => by omega)) ?_
      refine matE (o := encAP (RecordRoot.matrix H.d H.W H.e))
        (((((hpF H aK aU).and (hp_heapAt _ _))).and (hp_heapAt _ _))) (by simp only [List.length_append, List.length_cons, List.length_nil, frontArgs_length])
        (callE (omono (freeE (hA (2 + H.W + H.W) 1 (H.d * H.d * 2 * (H.e + 4)))) (by
            rw [matrix_encAP_pf, show 2 * H.d * H.d * (H.e + 4) = H.d * H.d * 2 * (H.e + 4) by ring,
              show 2 + 2 * H.W = 2 + H.W + H.W by ring, ← affine_range']))
          rfl (by simp [Atom.WS]) (lmaxB _ (by simp [Atom.lmax]) hB1)
          (fun _ _ => szB H (k := 0) (M := 0) (by simp; omega) (by omega) (by unfold cPre at hC; omega))
          (by psimp) (fun _ _ => trivial)) (fun aX => ?_)
      -- the source words
      refine bindE (x := ((H.F.layout.w + 2 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by psimp)
        (nb H (M := 2 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
      refine matE (o := srcE H)
        ((((((hpF H aK aU).and (hp_heapAt _ _))).and (hp_heapAt _ _))).and (hp_heapAt _ _))
        (by simp only [List.length_append, List.length_cons, List.length_nil, frontArgs_length])
        (callE (PG := fun mm => HeapAt mm aX (encAP (RecordRoot.matrix H.d H.W H.e)))
          (omono (hI H.d (H.e + 4) (H.F.layout.w + 2) 0 (RecordRoot.matrix H.d H.W H.e) aX (matrix_len _ _ _))
            (by simp only [srcE, source_eq]))
          rfl (by simp [Atom.WS]) (lmaxB _ (by simp [Atom.lmax]) hB1)
          (fun _ _ => szB H (k := 2) (M := 7 * frontWork H) (by omega) (by omega) (by unfold cPre at hC; omega))
          (by psimp) (fun _ hp => hp.2)) (fun aS => ?_)
      -- the phase count
      refine countE (((((((hpF H aK aU).and (hp_heapAt _ _))).and (hp_heapAt _ _))).and (hp_heapAt _ _)).and
          (hp_heapAt _ _))
        (fun q => callE (PG := fun mm => HeapAt mm aG (encL (grid H)))
          (omono (hG (HorW.phA H (after H)) (grid H) aG) (rfl : _ = encGtL (phG H)))
          rfl (by simp [Atom.WS]) (lmaxB _ (by simp [Atom.lmax]) hB1)
          (fun _ _ => by
            obtain ⟨e1', e2', e3', e4'⟩ := phA_fields H (after H)
            rw [e1', e2', e3', e4']
            have := Nat.mul_le_mul_left Cg (HorW.phWork_le H (after H))
            exact szB H (k := 2) (M := Cq * frontWork H + Cg * frontWork H) (by omega) (by omega) (by unfold cPre at hC; omega))
          (by rw [phArgs_eq']; psimp) (fun _ hp => hp.1.1.2)) ?_
      refine bindE (x := ((phG H).length : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS]) (by psimp)
        (nb H (M := Cg * frontWork H) (by omega) (fun _ _ => by omega)) ?_
      refine bindE (x := ((nxt H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by rw [nxt_eq]; psimp)
        (nb H (M := Cq * frontWork H + Cg * frontWork H) (by omega) (fun _ _ => by omega)) ?_
      -- the selector's pins
      refine matE (o := pinsE H)
        ((((((((hpF H aK aU).and (hp_heapAt _ _))).and (hp_heapAt _ _))).and (hp_heapAt _ _)).and (hp_heapAt _ _)))
        (by simp only [List.length_append, List.length_cons, List.length_nil, frontArgs_length])
        (callE (PG := fun mm => BuildQ H aK aU aS (frontArgs H aK aU ++ [(aS : ℤ)]) mm)
          (hM C₀ n p i H aK aU aS (nxt H) hOK)
          (by simp [idArgs_length]) (ws_id 38 65 _ (by omega) (by simp [Atom.WS]))
          (lmaxB _ (lmax_id 38 _ (by simp [Atom.lmax])) hB1)
          (fun _ _ => szBL H (k := 1) (M := Cq * frontWork H + Cg * frontWork H + Cm * frontWork H) (by omega) (by omega)
            (by unfold cPre at hC; omega))
          (by
            simp only [List.append_assoc, List.cons_append, List.nil_append, argVals_fa]
            psimp)
          (fun _ hp => ⟨rfl, hp.1.1.1.1, hp.2⟩)) (fun aM => ?_)
      exact hb aR aG aX aS aM
    · dsimp only [wReg, wQuot, wGrid, wMatrix, wSource, wPhase, wMux]
      have hr : wPre Ca Cq Cr Ci Cg Cm * frontWork H =
          512 * (Ca * frontWork H + Cq * frontWork H + Cr * frontWork H +
          Ci * frontWork H + Cg * frontWork H + Cm * frontWork H + frontWork H) := by
        unfold wPre
        ring
      rw [hr]
      omega
  obtain ⟨Wc, h1, h2⟩ := h
  exact wmono h1 h2 le_rfl

end PortW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
