import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5p.FRComp
set_option autoImplicit false

/-!
* `wcQ_inst`, `wcR_inst`: `GateTwin.wcircLets_twin` at the division and remainder let-programs;
  `co_inst`: `GateTwin.compLetsOut_twin` at the identity numbering (`k = W + 2`, the
  source table `0, …, W + 1`), which writes the register words `wout`; `aff_inst`: the table.
* `gates_out`, `pins_out`: `FieldRead.gates`, `FieldRead.pins` as the twins assemble them.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FR

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC GateTwin

attribute [local semireducible] FieldRead.quotG FieldRead.quotPins FieldRead.gates FieldRead.pins

theorem encGt_length' : type_of% @_root_.LinearQuerySynthesis.TwinRC.length_encGt :=
  @_root_.LinearQuerySynthesis.TwinRC.length_encGt

theorem length_encGtL' : type_of% @_root_.LinearQuerySynthesis.TwinRC.length_encGtL :=
  @_root_.LinearQuerySynthesis.TwinRC.length_encGtL

theorem length_encL' : type_of% @_root_.LinearQuerySynthesis.TwinLX.TW9.length_encL :=
  @_root_.LinearQuerySynthesis.TwinLX.TW9.length_encL

theorem encGtL_append' : type_of% @_root_.LinearQuerySynthesis.IBC.LP.W5aeK.encGtL_append :=
  @_root_.LinearQuerySynthesis.IBC.LP.W5aeK.encGtL_append

theorem srcTab_one (W : ℕ) : srcTab 1 (inWords W) W (W + 1) = (List.range (W + 2)).map (fun i => 0 + 1 * i) := by
  have e : (List.range (W + 2)).map (fun i => 0 + 1 * i) = List.range (W + 2) := by simp
  rw [e, List.range_succ, List.range_succ, List.range_eq_range']
  simp [srcTab, inWords]

theorem wout_one (W : ℕ) (es : List WExp) (u : ℕ) :
    [u].flatMap (fun u => (SLC.comp W W (W + 1) (W + 2) (inWords W) 1 (letsProg 1 es)).2 (letsReg 1 es u)) =
      wout W 1 (letsProg 1 es) (letsReg 1 es u) := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, wout, Nat.one_mul]

section Inst

variable {T : LProg} {C : ℕ}

theorem wcQ_inst
    (h : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin T 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => C))
    (W d X aE : ℕ) (hW : 1 ≤ W) :
    IsTwin T 4 (fun xs m => xs = [(W : ℤ), 1, (aE : ℤ), 32] ∧ HeapAt m aE (encQ d X))
      (fun _ _ => encGtL (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d X 0])))
      (fun _ => C * 34 * (W + 1) ^ 2) (fun _ => C) := by
  have h1 := h W 1 [SignedDivision.divExpr d X 0] aE
  rw [encQ_eq] at h1
  exact TW5.weaken h1 (fun xs m _ hp => ⟨by rw [hp.1]; simp [encQ_length], hp.2, letsOK_div d X, hW⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by rw [encQ_length]) (fun _ _ _ _ => le_rfl)

theorem wcR_inst
    (h : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin T 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => C))
    (W d M aE : ℕ) (hW : 1 ≤ W) :
    IsTwin T 4 (fun xs m => xs = [(W : ℤ), 1, (aE : ℤ), 104] ∧ HeapAt m aE (encR d M))
      (fun _ _ => encGtL (wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))))
      (fun _ => C * 106 * (W + 1) ^ 2) (fun _ => C) := by
  have h1 := h W 1 (AddressKernel.program d M M 1) aE
  rw [encR_eq] at h1
  exact TW5.weaken h1 (fun xs m _ hp => ⟨by rw [hp.1]; simp [encR_length], hp.2, letsOK_ak d M, hW⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by rw [encR_length]) (fun _ _ _ _ => le_rfl)

theorem co_inst
    (h : ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ) (es : List WExp) (us : List ℕ) (aE aR aU : ℕ),
      IsTwin T 10 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (srcTab n R z0 z1)) ∧
          HeapAt m aU (encL us) ∧ LetsOK es n ∧ 1 ≤ W ∧ (∀ i < n, (R i).length = W) ∧
          ∀ u ∈ us, u < n + es.length)
        (fun _ _ => encL (us.flatMap fun u => (SLC.comp W z0 z1 k R n (letsProg n es)).2 (letsReg n es u)))
        (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) * (W + 1) ^ 3)
        (fun _ => (k + C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) *
          (W + 1) ^ 3).size + C))
    (W : ℕ) (es : List WExp) (E : List ℤ) (hE : TwinLX.encLEs (es.map Refined.LX.LE.e) = E) (u aE aR aU : ℕ)
    (hW : 1 ≤ W) (hok : LetsOK es 1) (hu : u < 1 + es.length) :
    IsTwin T 10 (fun xs m => xs = [(W : ℤ), 1, ((W + 2 : ℕ) : ℤ), (W : ℤ), ((W + 1 : ℕ) : ℤ), (aE : ℤ),
          (E.length : ℤ), (aR : ℤ), (aU : ℤ), 1] ∧
        (HeapAt m aE E ∧ HeapAt m aR (encL ((List.range (W + 2)).map fun i => 0 + 1 * i)) ∧
          HeapAt m aU (encL [u])))
      (fun _ _ => encL (wout W 1 (letsProg 1 es) (letsReg 1 es u)))
      (fun _ => C * (E.length + 3) * (W + 1) ^ 3)
      (fun _ => (W + 2 + C * (E.length + 3) * (W + 1) ^ 3).size + C) := by
  have h1 := h W 1 (W + 2) W (W + 1) (inWords W) es [u] aE aR aU
  rw [hE, srcTab_one, wout_one] at h1
  refine TW5.weaken h1 (fun xs m _ hp => ⟨by rw [hp.1]; simp, hp.2.1, hp.2.2.1, hp.2.2.2, hok, hW,
    fun i hi => by simp [inWords], by simpa using hu⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => ?_)
  · simp only [List.length_singleton]; apply le_of_eq; ring
  · simp only [List.length_singleton]; apply le_of_eq; ring_nf

theorem aff_inst
    (h : ∀ (a s m : ℕ), IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i))
      (fun _ => C * (m + 1)) (fun _ => (a + s * m).size + C))
    (n : ℕ) :
    IsTwin T 3 (fun xs _ => xs = [(0 : ℤ), (1 : ℤ), (n : ℤ)] ∧ True)
      (fun _ _ => encL ((List.range n).map fun i => 0 + 1 * i))
      (fun _ => C * (n + 1)) (fun _ => (0 + 1 * n).size + C) :=
  TW5.weaken (h 0 1 n) (fun _ _ _ hp => by rw [hp.1]; simp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

end Inst

theorem encQP_tw (d X : ℕ) :
    IsTwin encQP 2 (fun xs _ => xs = [(d : ℤ), (X : ℤ)] ∧ True) (fun _ _ => encQ d X)
      (fun _ => 9 * d + 100) (fun _ => BQ d X) := encQP_pt d X (fun _ => True)

theorem encRP_tw (d M : ℕ) :
    IsTwin encRP 2 (fun xs _ => xs = [(d : ℤ), (M : ℤ)] ∧ True) (fun _ _ => encR d M)
      (fun _ => 19 * d + 300) (fun _ => BR d M) := encRP_pt d M (fun _ => True) (fun _ _ _ _ => trivial)

theorem rzP_tw (a len V flag pb N : ℕ) (l : List ℕ) (hl : l.length = len) :
    IsTwin rzP 6 (fun xs m => xs = [(a : ℤ), (len : ℤ), (V : ℤ), (flag : ℤ), (pb : ℤ), (N : ℤ)] ∧
        HeapAt m a (encL l))
      (fun _ _ => encL (WiredScreen.resize (l.map (rzG flag pb N)) V)) (fun _ => 15 * V + 2)
      (fun _ => (pb + N).size + 1) := rz_pt a len V flag pb N l hl

/-! ## The values -/

theorem resize_self (l : List ℕ) (V : ℕ) (h : l.length = V) : WiredScreen.resize l V = l.take V := by
  simp [WiredScreen.resize, h]

theorem rzG_zero : rzG 0 0 0 = id := by simp [rzG]

theorem rzG_one (pb N : ℕ) : rzG 1 pb N = WiredProduct.port pb N := by simp [rzG]

/-- **The gates of one field read, as the twin writes them.** -/
theorem gates_out (base U D M : ℕ) (reg : List ℕ) (d W : ℕ) (hd : d = FieldRead.bits U D M)
    (hW : W = SignedDivision.width d) :
    encGtL (WiredProduct.link base (WiredScreen.resize (reg.map (rzG 0 0 0)) W)
        (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0]))) ++
      encGtL (WiredProduct.link (base + (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length + 1))
        (WiredScreen.resize ((wout W 1 (letsProg 1 [SignedDivision.divExpr d D 0])
            (letsReg 1 [SignedDivision.divExpr d D 0] 1)).map
          (rzG 1 base (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length))) W)
        (wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1)))) =
      encGtL (FieldRead.gates base U D M reg) := by
  subst hd; subst hW
  have e1 : FieldRead.quotG base U D M reg = WiredProduct.link base
      (WiredScreen.resize reg (SignedDivision.width (FieldRead.bits U D M)))
      (wcirc (SignedDivision.width (FieldRead.bits U D M)) 1
        (letsProg 1 [SignedDivision.divExpr (FieldRead.bits U D M) D 0])) := rfl
  have e3 : (FieldRead.quotG base U D M reg).length = SignedDivision.width (FieldRead.bits U D M) +
      (wcirc (SignedDivision.width (FieldRead.bits U D M)) 1
        (letsProg 1 [SignedDivision.divExpr (FieldRead.bits U D M) D 0])).length + 1 := by
    rw [e1, WiredProduct.length, WiredScreen.resize_length]
  have e2 : FieldRead.quotPins base U D M reg = WiredScreen.resize
      ((wout (SignedDivision.width (FieldRead.bits U D M)) 1
          (letsProg 1 [SignedDivision.divExpr (FieldRead.bits U D M) D 0])
          (letsReg 1 [SignedDivision.divExpr (FieldRead.bits U D M) D 0] 1)).map
        (WiredProduct.port base (SignedDivision.width (FieldRead.bits U D M) +
          (wcirc (SignedDivision.width (FieldRead.bits U D M)) 1
            (letsProg 1 [SignedDivision.divExpr (FieldRead.bits U D M) D 0])).length)))
      (SignedDivision.width (FieldRead.bits U D M)) := by
    rw [resize_self _ _ (by rw [List.length_map]; exact wout_length _ _ _ _), FieldRead.quotPins,
      WiredPhaseQuot.refs, WiredPhaseQuot.pins, WiredScreen.resize_length]
    rfl
  rw [FieldRead.gates, RecordRoot.remG, e3, e2, e1, encGtL_append', rzG_zero, List.map_id, rzG_one,
    RecordRoot.remBody, AddressKernel.gates]

/-- **The output pins of one field read, as the twin writes them.** -/
theorem pins_out (base U D M B : ℕ) (reg : List ℕ) (d W : ℕ) (hd : d = FieldRead.bits U D M)
    (hW : W = SignedDivision.width d) :
    encL (WiredScreen.resize ((wout W 1 (letsProg 1 (AddressKernel.program d M M 1))
          (letsReg 1 (AddressKernel.program d M M 1) 3)).map
        (rzG 1 (base + (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length + 1))
          (W + (wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))).length))) B) =
      encL (FieldRead.pins base U D M B reg) := by
  subst hd; subst hW
  have hq : (FieldRead.quotPins base U D M reg).length = SignedDivision.width (FieldRead.bits U D M) := by
    rw [FieldRead.quotPins, WiredPhaseQuot.refs, List.length_take, List.length_map]
    simp [WiredPhaseQuot.out, wout_length]
  rw [FieldRead.pins, RecordRoot.remPins, hq, FieldRead.quotG, WiredPhaseQuot.gates, WiredProduct.length,
    WiredPhaseQuot.pins, WiredScreen.resize_length, rzG_one]
  rfl

end FR

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
