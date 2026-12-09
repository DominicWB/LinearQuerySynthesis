import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.PhaseApMain
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.AdjPins
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Point

set_option autoImplicit false

/-! # `phaseG_twin_of` — the phase-residue gates `G.phaseG` -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5at

open IBC IBC.LP SLC TwinRC HornerTwin ColumnWords RecordColumn RecordColumn.Arrays

/-! ## Pure facts on `encR` and `inPins` -/

theorem encR_length {P : Shape} {d : ℕ} (G : Plan P d)
    (hr : ∀ j < G.L, ∀ (c : Fin P.k) q, q < 2 → (G.r j c q).length = G.w) :
    (encR G).length = 2 * G.L * P.k * G.w := by
  unfold encR
  simp only [encL_flatMap]
  have l2 : ∀ j < G.L, ∀ c : Fin P.k, ((List.range 2).flatMap fun q => encL (G.r j c q)).length = 2 * G.w := by
    intro j hj c
    rw [length_flatMap_const (n := G.w) _ _ (fun q hq => by simp [encL, hr j hj c q (List.mem_range.1 hq)])]
    simp
  have l1 : ∀ j < G.L, ((List.finRange P.k).flatMap fun c =>
      (List.range 2).flatMap fun q => encL (G.r j c q)).length = P.k * (2 * G.w) := by
    intro j hj
    rw [length_flatMap_const (n := 2 * G.w) _ _ (fun c _ => l2 j hj c)]
    simp
  rw [length_flatMap_const (n := P.k * (2 * G.w)) _ _ (fun j hj => l1 j (List.mem_range.1 hj))]
  simp; ring

theorem heapAt_encR_of_j {P : Shape} {d : ℕ} (G : Plan P d) {m : Mem} {aR0 : ℕ}
    (hr : ∀ j < G.L, ∀ (c : Fin P.k) q, q < 2 → (G.r j c q).length = G.w)
    (h : HeapAt m aR0 (encR G)) {j q : ℕ} (hj : j < G.D) (hpos : j / P.k ≠ 0) (hq : q < 2) :
    HeapAt m (aR0 + ((j - P.k) * 2 + q) * G.w)
      (encL (G.r (j / P.k - 1) ⟨j % P.k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk => by
        simp [Plan.D, RecordColumnMass.dim, hk] at hj)⟩ q)) := by
  have hk : 0 < P.k := Nat.pos_of_ne_zero fun hk => by simp [Plan.D, RecordColumnMass.dim, hk] at hj
  have hpos1 : 1 ≤ j / P.k := Nat.pos_of_ne_zero hpos
  have hdiv : j / P.k - 1 < G.L := by
    have : j / P.k < G.L + 1 := (Nat.div_lt_iff_lt_mul hk).2 (by simpa [Plan.D, RecordColumnMass.dim] using hj)
    omega
  have h1 := heapAt_encR G hr h hdiv ⟨j % P.k, Nat.mod_lt _ hk⟩ hq
  have hjk : P.k ≤ j := by
    by_contra hlt
    exact hpos (Nat.div_eq_of_lt (by omega))
  have e : (j / P.k - 1) * P.k + j % P.k = j - P.k := by
    have hdm : P.k * (j / P.k) + j % P.k = j := Nat.div_add_mod j P.k
    have hsub : (j / P.k - 1) * P.k + P.k = P.k * (j / P.k) := by
      rw [mul_comm (j / P.k - 1) P.k, ← Nat.mul_add_one, Nat.sub_add_cancel hpos1]
    omega
  simpa [e] using h1

theorem flatMap_range_single' {α : Type} (n : ℕ) (x : α) :
    (List.range n).flatMap (fun _ => [x]) = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.replicate_succ']

theorem inPins_length_eq {P : Shape} {d : ℕ} (G : Plan P d) (u : ℕ) :
    (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r u).length = pwN G :=
  WiredScreen.resize_length _ _

theorem ncode_reads {P : Shape} {d : ℕ} (G : Plan P d) :
    ∀ g ∈ ncodeN G, g.Reads (pwN G + (ncodeN G).length) := by
  simpa [ncodeN] using wcirc_reads (pwN G) 1 _ (letsProg_wwf _ _ negE_ok)

theorem pcode_reads {P : Shape} {d : ℕ} (G : Plan P d) :
    ∀ g ∈ pcodeN G, g.Reads (2 * pwN G + (pcodeN G).length) :=
  phase_reads G.w G.prec G.bB

/-! ## The program `agBody` (after `phPre`, depth 84 → 98, then two loops over `G.D`) -/

/-- `agSS1` (after `matP 84` of `seedR_twin`): `87 = pw + 1`, `88 = pw + 2`. -/
def agSS1 : List Stp :=
  [.bd .add (.var 55) (.lit 1), .bd .add (.var 55) (.lit 2)]

/-- Steps for the `j / k ≠ 0` branch of `inPinP` at depth `d` (`98 = j`, `1 = k`, `49 = G.w`, `86 = aR0`):
    `d+1 = j-k`, `d+2 = (j-k)*2`, `d+3 = idx = (j-k)*2 + q`, `d+4 = idx * G.w`, `d+5 = aR0 + idx * G.w`. -/
def inPinPosStp (d q : ℕ) : List Stp :=
  [.bd .sub (.var 98) (.var 1), .bd .mul (.var (d + 1)) (.lit 2),
   .bd .add (.var (d + 2)) (.lit (q : ℤ)), .bd .mul (.var (d + 3)) (.var 49),
   .bd .add (.var 86) (.var (d + 4))]

/-- Emit `encL (inPins (2 * j + q))` at depth `d ≥ 99`. -/
def inPinP (TR : LProg) (d q : ℕ) : LProg :=
  .bind .div (.var 98) (.var 1)
    (.ite (.var d)
      (chain (inPinPosStp d q) (TR.call 3 (d + 6) [.var (d + 5), .var 49, .var 55]))
      (.loop (.var 55) (outsP [.var 18])))

/-- Negation loop body (counter `98 = j`, depth 99 → 101): `99 = j * nsize`, `100 = nb = base₁ + j * nsize`. -/
def agNStp : List Stp :=
  [.bd .mul (.var 98) (.var 71), .bd .add (.var 62) (.var 99)]

def agNegJob (TR TK : LProg) : LProg :=
  chain agNStp (matP 101 (shiftP (inPinP TR 101 1) 101 1)
    (TK.call 5 104 [.var 100, .var 103, .var 55, .var 68, .var 69]))

/-- Angle loop body (counter `98 = j`, depth 99 → 103):
    `99 = j * nsize`, `100 = nb`, `101 = j * psize`, `102 = pb`. -/
def agPStp : List Stp :=
  [.bd .mul (.var 98) (.var 71), .bd .add (.var 62) (.var 99),
   .bd .mul (.var 98) (.var 83), .bd .add (.var 73) (.var 101)]

/-- Relocate one cell `i` (`103 = i`, depth 104 → 109) of `nout` (`97 = aNout`, `70 = ntop`, `100 = nb`). -/
def agRelStp : List Stp :=
  [.bd .add (.var 97) (.var 103), .hg (.var 104), .bd .monus (.var 105) (.var 70),
   .bd .sub (.var 105) (.var 106), .bd .add (.var 100) (.var 107)]

def agPhJob (TR TK : LProg) : LProg :=
  chain agPStp (matP 103 (shiftP (.seq (inPinP TR 103 0)
      (.loop (.var 55) (chain agRelStp (outsP [.var 108])))) 103 1)
    (TK.call 5 106 [.var 102, .var 105, .var 81, .var 79, .var 80]))

/-- The full body of `phaseG_twin_of` after `phPre` (depth 84). -/
def agBody (TS TR TA TO TK : LProg) : LProg :=
  matP 84 (shiftP (TS.call 33 84 (idArgs 33)) 84 1)
    (chain agSS1
      (matP 89 (shiftP (TA.call 3 89 [.lit 0, .lit 1, .var 88]) 89 1)
        (matP 92 (shiftP (outsP [.lit 1]) 92 1)
          (matP 95 (shiftP (TO.call 10 95 [.var 55, .lit 1, .var 88, .var 55, .var 87,
              .var 65, .var 63, .var 91, .var 94, .var 92]) 95 1)
            (.seq (.loop (.var 57) (agNegJob TR TK)) (.loop (.var 57) (agPhJob TR TK)))))))

theorem inPinP_ws {TR : LProg} (hR : TR.WS 3) {d : ℕ} (hd : 99 ≤ d) (q : ℕ) : (inPinP TR d q).WS d := by
  refine ⟨by simp [Atom.WS]; omega, by simp [Atom.WS]; omega, by simp [Atom.WS], ?_, ?_⟩
  · refine chain_ws (d + 1) (inPinPosStp d q) _ ?_ ?_
    · simp only [inPinPosStp, cWS, Stp.WS, Atom.WS, and_true]
      refine ⟨⟨by omega, by omega⟩, by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · refine callWS hR rfl ?_
      simp only [inPinPosStp, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl | rfl) <;> simp [Atom.WS] <;> omega
  · exact ⟨by simp [Atom.WS]; omega, by simp [outsP, LProg.WS, Atom.WS]; omega⟩

theorem agNegJob_ws {TR TK : LProg} (hR : TR.WS 3) (hK : TK.WS 5) : (agNegJob TR TK).WS 99 :=
  chain_ws 99 agNStp _ (by simp [agNStp, cWS, Stp.WS, Atom.WS])
    (matP_ws (inPinP_ws hR (by omega) 1) (callWS hK rfl (by simp [agNStp, Atom.WS])))

theorem agPhJob_ws {TR TK : LProg} (hR : TR.WS 3) (hK : TK.WS 5) : (agPhJob TR TK).WS 99 :=
  chain_ws 99 agPStp _ (by simp [agPStp, cWS, Stp.WS, Atom.WS])
    (matP_ws ⟨inPinP_ws hR (by omega) 0,
      ⟨by simp [agPStp, Atom.WS], chain_ws 104 agRelStp _ (by simp [agRelStp, cWS, Stp.WS, Atom.WS])
        (by simp [agRelStp, outsP, LProg.WS, Atom.WS])⟩⟩
      (callWS hK rfl (by simp [agPStp, Atom.WS])))

theorem agBody_ws {TS TR TA TO TK : LProg} (hS : TS.WS 33) (hR : TR.WS 3) (hA : TA.WS 3)
    (hO : TO.WS 10) (hK : TK.WS 5) : (agBody TS TR TA TO TK).WS 84 := by
  unfold agBody
  refine matP_ws (callWS hS (by simp [idArgs]) (by simp [idArgs, Atom.WS]; omega)) ?_
  refine chain_ws 87 agSS1 _ (by simp [agSS1, cWS, Stp.WS, Atom.WS]) ?_
  refine matP_ws (callWS hA rfl (by simp [agSS1, Atom.WS])) ?_
  refine matP_ws (by simp [agSS1, outsP, LProg.WS, Atom.WS]) ?_
  refine matP_ws (callWS hO rfl (by simp [agSS1, Atom.WS])) ?_
  exact ⟨⟨by simp [agSS1, Atom.WS], agNegJob_ws hR hK⟩, ⟨by simp [agSS1, Atom.WS], agPhJob_ws hR hK⟩⟩

/-! ## Pinned twin for `agBody` -/

def BIGg {P : Shape} {d : ℕ} (G : Plan P d) : ℕ :=
  BIGp G + (G.D + 1) * psizeN G + 2 * pwN G + 12

theorem getD_append_lt' {α : Type} {l₁ l₂ : List α} {i : ℕ} {d : α} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

theorem getD_append_ge' {α : Type} {l₁ l₂ : List α} {i : ℕ} {d : α} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hi, ← List.getD_eq_getElem?_getD]

set_option maxHeartbeats 1200000 in
theorem agBody_PT {TS TR TA TO TK : LProg} {cS jS cR CA CO CK : ℕ}
    (hS : ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
      IsTwin TS 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
          PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
        (fun _ _ => encR G) (fun _ => planWork G wa wz cS jS) (fun _ => planFit G wa wz cS jS))
    (hR : ∀ (ws : List ℕ) (V a : ℕ), IsTwin TR 3
      (fun xs m => xs = [(a : ℤ), (ws.length : ℤ), (V : ℤ)] ∧ HeapAt m a (encL ws))
      (fun _ _ => encL (WiredScreen.resize ws V)) (fun _ => cR * (V + 1)) (fun _ => cR))
    (hA : ∀ (a s m : ℕ), IsTwin TA 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i))
      (fun _ => CA * (m + 1)) (fun _ => (a + s * m).size + CA))
    (hO : ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ) (es : List WExp) (us : List ℕ) (aE aR aU : ℕ),
      IsTwin TO 10 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (GateTwin.srcTab n R z0 z1)) ∧
          HeapAt m aU (encL us) ∧ LetsOK es n ∧ 1 ≤ W ∧ (∀ i < n, (R i).length = W) ∧
          ∀ u ∈ us, u < n + es.length)
        (fun _ _ => encL (us.flatMap fun u => (SLC.comp W z0 z1 k R n (letsProg n es)).2 (letsReg n es u)))
        (fun _ => CO * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) * (W + 1) ^ 3)
        (fun _ => (k + CO * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) *
          (W + 1) ^ 3).size + CO))
    (hK : ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ), (∀ g ∈ gs, g.Reads top) →
      IsTwin TK 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
          HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link b pins gs))
        (fun _ => CK * (pins.length + gs.length + 1)) (fun _ => (b + top).size + CK))
    (hRL : RowRLen)
    {P : Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) (BF : ℕ)
    (hB_S : planFit G wa wz cS jS ≤ BF)
    (hB_R : cR ≤ BF)
    (hB_A : (pwN G + 2).size + CA ≤ BF)
    (hB_O : (pwN G + 2 + CO * 15 * (pwN G + 1) ^ 3).size + CO ≤ BF)
    (hB_K : (BIGg G).size + CK ≤ BF)
    (hB_c : 16 ≤ BF)
    (hF aF h1 a1 h2 a2 h3 a3 h4 a4 : ℕ) :
    ∃ Wk, PT (agBody TS TR TA TO TK) 84
        (X84 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4)
        (P84 G wa wz aA aZ aR aT aL aRR aDR aCR aF a1 a2 a3 a4) (encGtL G.phaseG) Wk BF ∧
      Wk ≤ 200 + planWork G wa wz cS jS + 7 * (encR G).length + CA * (pwN G + 3) + 14 * pwN G +
        CO * 15 * (pwN G + 1) ^ 3 +
        G.D * (60 + (cR + 4) * (pwN G + 1) + 7 * pwN G + CK * (pwN G + (ncodeN G).length + 1)) +
        G.D * (60 + (cR + 4) * (pwN G + 1) + 20 * pwN G + 14 * pwN G + CK * (2 * pwN G + (pcodeN G).length + 1)) := by
  set pw := pwN G with hpw
  set nc := (ncodeN G).length with hnc
  set ntop := pw + nc with hntop
  set nsize := nsizeN G with hnsize
  set pc := (pcodeN G).length with hpc
  set ptop := 2 * pw + pc with hptop
  set psize := psizeN G with hpsize
  set mid := ColumnWords.mid G.L P.k G.w G.prec G.bB G.base₁ with hmid
  set nout := wout pw 1 (letsProg 1 negE) (letsReg 1 negE 1) with hnout
  set src1 := (List.range (pw + 2)).map fun i => 0 + 1 * i with hsrc1
  set X84' := X84 G wa wz aA aZ aR aT aL aRR aDR aCR hF aF h1 a1 h2 a2 h3 a3 h4 a4 with hX84'
  set P84' := P84 G wa wz aA aZ aR aT aL aRR aDR aCR aF a1 a2 a3 a4 with hP84'
  have hP84 : HMP P84' := P84_hmp G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hX84L : X84'.length = 84 := X84_length G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hnoutL : nout.length = pw := wout_length _ _ _ _
  have hpw1 : 1 ≤ pw := by rw [hpw, pwN, plan_Wp]; omega
  have hw1 : 1 ≤ G.w := by rw [plan_w]; omega
  have hmidE : mid = G.base + G.floorsG.length + G.D * nsize := by
    simp only [hmid, ColumnWords.mid, negOp_size, Plan.base₁, Plan.D, nsizeN, ncodeN, pwN, hnsize]
  have hbigE : BIGg G = G.base + G.floorsG.length + (G.D * nsize + nsize) + 2 * pw + pc + 1 +
      (G.D * psize + psize) + 2 * pw + 12 := by
    simp only [BIGg, BIGp]; ring
  have hns : nsize = pw + nc + 1 := rfl
  have hps : psize = 2 * pw + pc + 1 := rfl
  have hbig : ∀ (v Z : ℕ), v ≤ BIGg G → BF ≤ Z → ((v : ℕ) : ℤ).natAbs < 2 ^ Z :=
    fun v Z hv hZ => natAbs_lt_of_size (by positivity) (by exact_mod_cast hv) (by omega)
  have hrG : ∀ j < G.L, ∀ (c : Fin P.k) q, q < 2 → (G.r j c q).length = G.w :=
    fun j hj c q hq => hRL G hj c hq
  -- Named lookups in X84'
  have hX84_1 : X84'.getD 1 0 = (P.k : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs]
  have hX84_18 : X84'.getD 18 0 = (G.zp : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs]
  have hX84_49 : X84'.getD 49 0 = (G.w : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs]
  have hX84_55 : X84'.getD 55 0 = (pw : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs, hpw]
  have hX84_57 : X84'.getD 57 0 = (G.D : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs]
  have hX84_62 : X84'.getD 62 0 = (G.base₁ : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs]
  have hX84_63 : X84'.getD 63 0 = ((TwinLX.encLEs (negE.map Refined.LX.LE.e)).length : ℤ) := by
    simp [hX84', X84, X80, X74, X69, X63, X58, planArgs]
  have hX84_65 : X84'.getD 65 0 = (a1 : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs]
  have hX84_68 : X84'.getD 68 0 = (a2 : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs]
  have hX84_69 : X84'.getD 69 0 = (nc : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs, hnc]
  have hX84_70 : X84'.getD 70 0 = (ntop : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs, hntop, hpw, hnc]
  have hX84_71 : X84'.getD 71 0 = (nsize : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs, hnsize]
  have hX84_73 : X84'.getD 73 0 = (mid : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs, hmid]
  have hX84_79 : X84'.getD 79 0 = (a4 : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs]
  have hX84_80 : X84'.getD 80 0 = (pc : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs, hpc]
  have hX84_81 : X84'.getD 81 0 = ((2 * pw : ℕ) : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs, hpw]
  have hX84_83 : X84'.getD 83 0 = (psize : ℤ) := by simp [hX84', X84, X80, X74, X69, X63, X58, planArgs, hpsize]
  set P98 : ℕ → ℕ → ℕ → ℕ → Mem → Prop := fun aR0 aS1 aU1 aNout m =>
    (((P84' m ∧ HeapAt m aR0 (encR G)) ∧ HeapAt m aS1 (encL src1)) ∧ HeapAt m aU1 (encL [1])) ∧
      HeapAt m aNout (encL nout) with hP98
  have hP98H : ∀ aR0 aS1 aU1 aNout, HMP (P98 aR0 aS1 aU1 aNout) := fun aR0 aS1 aU1 aNout =>
    hmp_and (hmp_and (hmp_and (hmp_and hP84 (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _)
  set X98 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℤ := fun hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout =>
    X84' ++ [((encR G).length : ℤ), (hR0 : ℤ), (aR0 : ℤ)] ++
      [((pw + 1 : ℕ) : ℤ), ((pw + 2 : ℕ) : ℤ)] ++
      [((encL src1).length : ℤ), (hS1 : ℤ), (aS1 : ℤ)] ++
      [((encL [1]).length : ℤ), (hU1 : ℤ), (aU1 : ℤ)] ++
      [((encL nout).length : ℤ), (hNout : ℤ), (aNout : ℤ)] with hX98
  have hX98L : ∀ hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout,
      (X98 hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout).length = 98 := by
    intro hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout; simp [hX98, hX84L]
  -- Helper: `inPinP` twin for any extension of `X98 ++ [j]` to length `d_env` (`99 ≤ d_env`)
  have hinPin : ∀ (hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout j q d_env : ℕ) (ext : List ℤ),
      j < G.D → q < 2 → (X98 hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout ++ [(j : ℤ)] ++ ext).length = d_env →
      PT (inPinP TR d_env q) d_env (X98 hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout ++ [(j : ℤ)] ++ ext)
        (P98 aR0 aS1 aU1 aNout)
        (encL (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j + q)))
        (1 + (1 + (5 + (cR + 4) * (pw + 1)))) BF := by
    intro hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout j q d_env ext hj hq hdlen
    set Xb := X98 hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout ++ [(j : ℤ)] ++ ext with hXb
    have hd99 : 99 ≤ d_env := by
      rw [← hdlen, List.length_append, List.length_append, hX98L, List.length_singleton]; omega
    have hXb_lt : ∀ i < 84, Xb.getD i 0 = X84'.getD i 0 := fun i hi => by
      have : Xb = X84' ++ ([((encR G).length : ℤ), (hR0 : ℤ), (aR0 : ℤ)] ++
        [((pw + 1 : ℕ) : ℤ), ((pw + 2 : ℕ) : ℤ)] ++
        [((encL src1).length : ℤ), (hS1 : ℤ), (aS1 : ℤ)] ++
        [((encL [1]).length : ℤ), (hU1 : ℤ), (aU1 : ℤ)] ++
        [((encL nout).length : ℤ), (hNout : ℤ), (aNout : ℤ)] ++ [(j : ℤ)] ++ ext) := by
        simp [hXb, hX98, List.append_assoc]
      rw [this, getD_append_lt' (by omega)]
    have hXb_86 : Xb.getD 86 0 = (aR0 : ℤ) := by
      have : Xb = X84' ++ ([((encR G).length : ℤ), (hR0 : ℤ), (aR0 : ℤ)] ++
        [((pw + 1 : ℕ) : ℤ), ((pw + 2 : ℕ) : ℤ)] ++
        [((encL src1).length : ℤ), (hS1 : ℤ), (aS1 : ℤ)] ++
        [((encL [1]).length : ℤ), (hU1 : ℤ), (aU1 : ℤ)] ++
        [((encL nout).length : ℤ), (hNout : ℤ), (aNout : ℤ)] ++ [(j : ℤ)] ++ ext) := by
        simp [hXb, hX98, List.append_assoc]
      rw [this, getD_append_ge' (by omega), hX84L]; rfl
    have hXb_98 : Xb.getD 98 0 = (j : ℤ) := by
      rw [hXb, List.append_assoc, getD_append_ge' (by rw [hX98L]), hX98L]; rfl
    have hjk_eq : Xb.getD 98 0 / Xb.getD 1 0 = ((j / P.k : ℕ) : ℤ) := by
      rw [hXb_98, hXb_lt 1 (by omega), hX84_1]; exact (Int.natCast_ediv j P.k).symm
    have hpin := inPins_eq G.L P.k G.w G.prec G.bB G.zp G.r (j := j) (q := q)
      (by simpa [Plan.D] using hj) hq hw1
    -- Bind `d_env = j / k`
    set Xd := Xb ++ [((j / P.k : ℕ) : ℤ)] with hXd
    have hXd_lt : ∀ i < d_env, Xd.getD i 0 = Xb.getD i 0 := fun i hi => by
      rw [hXd, getD_append_lt' (by omega)]
    have hXd_d : Xd.getD d_env 0 = ((j / P.k : ℕ) : ℤ) := by
      rw [hXd, getD_append_ge' (by omega), hdlen, Nat.sub_self]; rfl
    have hite : PT (.ite (.var d_env)
        (chain (inPinPosStp d_env q) (TR.call 3 (d_env + 6) [.var (d_env + 5), .var 49, .var 55]))
        (.loop (.var 55) (outsP [.var 18]))) (d_env + 1) Xd (P98 aR0 aS1 aU1 aNout)
        (encL (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j + q)))
        (1 + (5 + (cR + 4) * (pw + 1))) BF := by
      by_cases hdiv0 : j / P.k = 0
      · have hbr0 : PT (.loop (.var 55) (outsP [.var 18])) (d_env + 1) Xd (P98 aR0 aS1 aU1 aNout)
            (encL (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j + q)))
            (2 + pw * (2 + 2)) BF := by
          refine (PT.loop (hP98H aR0 aS1 aU1 aNout) pw (.var 55) (by simp [Atom.WS]; omega) rfl
            (by rw [hXd, List.length_append, hdlen, List.length_singleton])
            (by rw [Atom.ev, hXd_lt 55 (by omega), hXb_lt 55 (by omega), hX84_55]; exact Int.toNat_natCast _)
            (by simp [outsP, LProg.WS, Atom.WS]; omega) _ 2 BF fun i _ =>
            PT.outs [.var 18] (by simp [Atom.WS]; omega) BF (by simp [Atom.lmax]) [(G.zp : ℤ)]
              (by
                simp only [List.map_cons, List.map_nil, Atom.ev]
                rw [getD_append_lt' (by rw [hXd, List.length_append, hdlen, List.length_singleton]; omega),
                  hXd_lt 18 (by omega), hXb_lt 18 (by omega), hX84_18])).mono (fun _ h => h) ?_ le_rfl le_rfl
          rw [hpin, ite_eq_left hdiv0]
          simp [encL, flatMap_range_single', pw, pwN]
        have hwsT : (chain (inPinPosStp d_env q) (TR.call 3 (d_env + 6) [.var (d_env + 5), .var 49, .var 55])).WS (d_env + 1) := by
          refine chain_ws (d_env + 1) (inPinPosStp d_env q) _ ?_ ?_
          · simp only [inPinPosStp, cWS, Stp.WS, Atom.WS, and_true]
            refine ⟨⟨by omega, by omega⟩, by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
          · refine callWS (hR [] 0 0).ws rfl ?_
            simp only [inPinPosStp, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false]
            rintro a (rfl | rfl | rfl) <;> simp [Atom.WS] <;> omega
        exact TW5.ite (.var d_env) (by simp [Atom.WS])
          (TW5.vac (out := fun _ _ => []) (W := fun _ => 0) (B := fun _ => BF) hwsT) hbr0
          (fun _ _ _ h hne => False.elim (by rw [h.1, Atom.ev, hXd_d, hdiv0] at hne; exact hne rfl))
          (fun _ _ _ h _ => ⟨h, rfl, by
            have h4 : 4 * (pw + 1) ≤ (cR + 4) * (pw + 1) := Nat.mul_le_mul_right _ (by omega)
            omega, le_rfl⟩)
      · have hkpos : 0 < P.k := Nat.pos_of_ne_zero fun hk => by simp [Plan.D, RecordColumnMass.dim, hk] at hj
        have hpos1 : 1 ≤ j / P.k := Nat.pos_of_ne_zero hdiv0
        have hjk : P.k ≤ j := by by_contra hlt; exact hdiv0 (Nat.div_eq_of_lt (by omega))
        have hdiv_lt : j / P.k - 1 < G.L := by
          have : j / P.k < G.L + 1 := (Nat.div_lt_iff_lt_mul hkpos).2 (by simpa [Plan.D, RecordColumnMass.dim] using hj)
          omega
        set idx := (j - P.k) * 2 + q with hidx
        set addr := aR0 + idx * G.w with haddr
        set word := G.r (j / P.k - 1) ⟨j % P.k, Nat.mod_lt _ hkpos⟩ q with hword
        have hword_len : word.length = G.w := hrG _ hdiv_lt _ q hq
        set Xpos := Xd ++ [((j - P.k : ℕ) : ℤ), (((j - P.k) * 2 : ℕ) : ℤ), (idx : ℤ),
          ((idx * G.w : ℕ) : ℤ), (addr : ℤ)] with hXpos
        have hXpos_lt : ∀ i < d_env, Xpos.getD i 0 = Xb.getD i 0 := fun i hi => by
          rw [hXpos, getD_append_lt' (by simp [hXd, hdlen]; omega), hXd_lt i hi]
        have hXpos_5 : Xpos.getD (d_env + 5) 0 = (addr : ℤ) := by
          rw [hXpos, getD_append_ge' (by simp [hXd, hdlen]), show Xd.length = d_env + 1 by simp [hXd, hdlen]]
          rw [show d_env + 5 - (d_env + 1) = 4 by omega]; rfl
        have hcall : PT (TR.call 3 (d_env + 6) [.var (d_env + 5), .var 49, .var 55])
            (d_env + 1 + (inPinPosStp d_env q).length) Xpos (P98 aR0 aS1 aU1 aNout)
            (encL (WiredScreen.resize word pw)) (cR * (pw + 1)) BF :=
          PT.call (hR word pw addr) [.var (d_env + 5), .var 49, .var 55] rfl
            (by
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro a (rfl | rfl | rfl) <;> simp only [Atom.WS] <;> omega)
            (fun m hm => ⟨by
              simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
              rw [hXpos_5, hXpos_lt 49 (by omega), hXb_lt 49 (by omega), hX84_49,
                hXpos_lt 55 (by omega), hXb_lt 55 (by omega), hX84_55, hword_len],
              by rw [haddr, hidx, hword]; exact heapAt_encR_of_j G hrG hm.1.1.1.2 hj hdiv0 hq⟩)
            _ (fun _ _ => rfl) _ BF le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
        have hstep : ∀ m, cEnv m (inPinPosStp d_env q) Xd = Xpos := fun m => by
          have hXdL : Xd.length = d_env + 1 := by simp [hXd, hdlen]
          simp only [cEnv, inPinPosStp, Stp.val, Atom.ev, Op.app]
          have h98 : Xd.getD 98 0 = (j : ℤ) := by rw [hXd_lt 98 (by omega), hXb_98]
          have h1 : Xd.getD 1 0 = (P.k : ℤ) := by rw [hXd_lt 1 (by omega), hXb_lt 1 (by omega), hX84_1]
          have hsub : (j : ℤ) - (P.k : ℤ) = ((j - P.k : ℕ) : ℤ) := by omega
          rw [h98, h1, hsub]
          have g1 : (Xd ++ [((j - P.k : ℕ) : ℤ)]).getD (d_env + 1) 0 = ((j - P.k : ℕ) : ℤ) := by
            rw [getD_append_ge' (by omega), hXdL, Nat.sub_self]; rfl
          rw [g1]
          have g2 : (Xd ++ [((j - P.k : ℕ) : ℤ)] ++ [((j - P.k : ℕ) : ℤ) * 2]).getD (d_env + 2) 0 =
              (((j - P.k) * 2 : ℕ) : ℤ) := by
            rw [List.append_assoc, getD_append_ge' (by omega), hXdL, show d_env + 2 - (d_env + 1) = 1 by omega]
            simp
          rw [g2]
          have g3 : (Xd ++ [((j - P.k : ℕ) : ℤ)] ++ [((j - P.k : ℕ) : ℤ) * 2] ++
              [(((j - P.k) * 2 : ℕ) : ℤ) + (q : ℤ)]).getD (d_env + 3) 0 = (idx : ℤ) := by
            rw [List.append_assoc, List.append_assoc, getD_append_ge' (by omega), hXdL,
              show d_env + 3 - (d_env + 1) = 2 by omega]
            simp [hidx]
          have g49 : (Xd ++ [((j - P.k : ℕ) : ℤ)] ++ [((j - P.k : ℕ) : ℤ) * 2] ++
              [(((j - P.k) * 2 : ℕ) : ℤ) + (q : ℤ)]).getD 49 0 = (G.w : ℤ) := by
            rw [List.append_assoc, List.append_assoc, getD_append_lt' (by omega), hXd_lt 49 (by omega),
              hXb_lt 49 (by omega), hX84_49]
          rw [g3, g49]
          have g86 : (Xd ++ [((j - P.k : ℕ) : ℤ)] ++ [((j - P.k : ℕ) : ℤ) * 2] ++
              [(((j - P.k) * 2 : ℕ) : ℤ) + (q : ℤ)] ++ [(idx : ℤ) * (G.w : ℤ)]).getD 86 0 = (aR0 : ℤ) := by
            rw [List.append_assoc, List.append_assoc, List.append_assoc, getD_append_lt' (by omega),
              hXd_lt 86 (by omega), hXb_86]
          have g4 : (Xd ++ [((j - P.k : ℕ) : ℤ)] ++ [((j - P.k : ℕ) : ℤ) * 2] ++
              [(((j - P.k) * 2 : ℕ) : ℤ) + (q : ℤ)] ++ [(idx : ℤ) * (G.w : ℤ)]).getD (d_env + 4) 0 =
              ((idx * G.w : ℕ) : ℤ) := by
            rw [List.append_assoc, List.append_assoc, List.append_assoc, getD_append_ge' (by omega), hXdL,
              show d_env + 4 - (d_env + 1) = 3 by omega]
            simp
          rw [g86, g4, hXpos]
          simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq,
            List.cons.injEq, true_and, and_true]
          exact ⟨by push_cast; ring, by rw [hidx]; push_cast; ring, by push_cast; ring, by rw [haddr]; push_cast; ring⟩
        have hbr1 : PT (chain (inPinPosStp d_env q) (TR.call 3 (d_env + 6) [.var (d_env + 5), .var 49, .var 55]))
            (d_env + 1) Xd (P98 aR0 aS1 aU1 aNout)
            (encL (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j + q)))
            (5 + cR * (pw + 1)) BF := by
          refine (PT.chain hcall (by
              simp only [inPinPosStp, cWS, Stp.WS, Atom.WS, and_true]
              refine ⟨⟨by omega, by omega⟩, by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
            (fun m _ => hstep m) (fun Z m hm hZ _ hM' => ?_)).mono (fun _ h => h) ?_
            (by simp [cCost, inPinPosStp, Stp.cost]) le_rfl
          · refine cOK_of_env (inPinPosStp d_env q) Xd (by simp [inPinPosStp]) ?_
            rw [hstep m, hXpos, List.drop_left]
            have hidx_lt : idx < 2 * G.L * P.k := by
              have hD_eq : G.D = G.L * P.k + P.k := by rw [plan_D]; ring
              have e2 : 2 * G.L * P.k = 2 * (G.L * P.k) := by ring
              rw [e2, hidx]; omega
            have hlenR := encR_length G hrG
            have hmR : aR0 + 2 * G.L * P.k * G.w ≤ m.heap.length := by have := hm.1.1.1.2.1; omega
            have hm_lt := hM'.2.2.2
            have hid_w : idx * G.w < 2 * G.L * P.k * G.w := Nat.mul_lt_mul_of_pos_right hidx_lt hw1
            have h2_le : 2 * G.L * P.k ≤ 2 * G.L * P.k * G.w := Nat.le_mul_of_pos_right _ hw1
            have hns1 : 1 ≤ nsize := by rw [hns]; omega
            have hD_le : G.D ≤ G.D * nsize := Nat.le_mul_of_pos_right G.D hns1
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact hbig _ Z (by rw [hbigE]; omega) hZ
            · rw [Int.natAbs_natCast]; omega
            · rw [Int.natAbs_natCast]; omega
            · rw [Int.natAbs_natCast]; omega
            · rw [Int.natAbs_natCast, haddr]; omega
          · rw [hpin, ite_eq_right hdiv0]; rfl
        exact TW5.ite (.var d_env) (by simp [Atom.WS]) hbr1
          (TW5.vac (out := fun _ _ => []) (W := fun _ => 0) (B := fun _ => BF)
            ⟨by simp [Atom.WS]; omega, by simp [outsP, LProg.WS, Atom.WS]; omega⟩)
          (fun _ _ _ h _ => ⟨h, rfl,
            Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right (pw + 1) (by omega : cR ≤ cR + 4)) 5) 1,
            le_rfl⟩)
          (fun _ _ _ h heq => False.elim (by rw [h.1, Atom.ev, hXd_d] at heq; exact hdiv0 (by omega)))
    -- Wrap with `.bind .div (.var 98) (.var 1)`
    refine (PT.chain (ss := [.bd .div (.var 98) (.var 1)]) hite
      (by simp [cWS, Stp.WS, Atom.WS]; omega)
      (fun _ _ => by simp only [cEnv, Stp.val, Atom.ev, Op.app, hXd]; rw [hjk_eq])
      (fun Z _ _ hZ _ _ => by
        simp only [cOK, Stp.OK, Atom.ev, Op.app, and_true]; rw [hjk_eq]
        have : j / P.k ≤ j := Nat.div_le_self j P.k
        have hns1 : 1 ≤ nsize := by rw [hns]; omega
        have hD_le : G.D ≤ G.D * nsize := Nat.le_mul_of_pos_right G.D hns1
        exact hbig _ Z (by rw [hbigE]; omega) hZ)).mono (fun _ h => h) rfl (by simp [cCost, Stp.cost]) le_rfl
  -- Loop 1: `G.D` negation jobs
  have hloop1 : ∀ hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout,
      PT (.loop (.var 57) (agNegJob TR TK)) 98 (X98 hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout) (P98 aR0 aS1 aU1 aNout)
        ((List.range G.D).flatMap fun j => encGtL (WiredProduct.link (G.base₁ + j * nsize)
          (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j + 1)) (ncodeN G)))
        (2 + G.D * ((2 + ((1 + (1 + (5 + (cR + 4) * (pw + 1)))) + 7 * pw + CK * (pw + nc + 1) + 10)) + 2)) BF := by
    intro hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout
    set X := X98 hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout
    set Pm := P98 aR0 aS1 aU1 aNout
    have hPmH := hP98H aR0 aS1 aU1 aNout
    have hX_lt : ∀ i < 84, X.getD i 0 = X84'.getD i 0 := fun i hi => by
      have : X = X84' ++ ([((encR G).length : ℤ), (hR0 : ℤ), (aR0 : ℤ)] ++
        [((pw + 1 : ℕ) : ℤ), ((pw + 2 : ℕ) : ℤ)] ++
        [((encL src1).length : ℤ), (hS1 : ℤ), (aS1 : ℤ)] ++
        [((encL [1]).length : ℤ), (hU1 : ℤ), (aU1 : ℤ)] ++
        [((encL nout).length : ℤ), (hNout : ℤ), (aNout : ℤ)]) := by simp [X, hX98, List.append_assoc]
      rw [this, getD_append_lt' (by omega)]
    refine PT.loop hPmH G.D (.var 57) (by simp [Atom.WS]) rfl (hX98L ..)
      (by rw [Atom.ev, hX_lt 57 (by omega), hX84_57]; exact Int.toNat_natCast _)
      (agNegJob_ws (hR [] 0 0).ws (hK 0 0 [] [] 0 0 (by simp)).ws)
      _ _ BF fun j hj => ?_
    set nb := G.base₁ + j * nsize with hnb
    set X101 := X ++ [(j : ℤ)] ++ [((j * nsize : ℕ) : ℤ), (nb : ℤ)] with hX101
    have hX101L : X101.length = 101 := by simp [hX101, X, hX98L]
    have hnb_top : nb + ntop ≤ BIGg G := by
      have h1 : j * nsize + nsize ≤ G.D * nsize + nsize :=
        Nat.add_le_add_right (Nat.mul_le_mul_right nsize hj.le) nsize
      have hnt : ntop ≤ nsize := by rw [hntop, hns]; omega
      rw [hnb, hbigE]; unfold Plan.base₁; omega
    have hin1 := hinPin hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout j 1 101 [((j * nsize : ℕ) : ℤ), (nb : ℤ)]
      hj (by decide) hX101L
    have hmat := PT.letB hPmH hin1 fun hIn1 aIn1 =>
      PT.call (hK nb ntop (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j + 1)) (ncodeN G) aIn1 a2
          (ncode_reads G))
        [.var 100, .var 103, .var 55, .var 68, .var 69] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by
          have g100 : (X101 ++ [((encL (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j + 1))).length : ℤ),
              (hIn1 : ℤ), (aIn1 : ℤ)]).getD 100 0 = (nb : ℤ) := by
            rw [getD_append_lt' (by omega), hX101, List.append_assoc, getD_append_ge' (by rw [hX98L]; omega),
              hX98L]; rfl
          have g103 : (X101 ++ [((encL (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j + 1))).length : ℤ),
              (hIn1 : ℤ), (aIn1 : ℤ)]).getD 103 0 = (aIn1 : ℤ) := by
            rw [getD_append_ge' (by omega), hX101L]; rfl
          have glt : ∀ i < 84, (X101 ++ [((encL (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j + 1))).length : ℤ),
              (hIn1 : ℤ), (aIn1 : ℤ)]).getD i 0 = X84'.getD i 0 := fun i hi => by
            rw [getD_append_lt' (by omega), hX101, List.append_assoc, getD_append_lt' (by rw [hX98L]; omega),
              hX_lt i hi]
          simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
          rw [g100, g103, glt 55 (by omega), glt 68 (by omega), glt 69 (by omega),
            hX84_55, hX84_68, hX84_69, inPins_length_eq, hpw, hnc],
          hm.2, hm.1.1.1.1.1.1.1.2⟩)
        _ (fun _ _ => rfl) (CK * (pw + nc + 1)) BF
        (by rw [inPins_length_eq])
        (by simp [TW5.argsLmax, Atom.lmax]; have := size_mono hnb_top; omega)
    have hmat' : PT (matP 101 (shiftP (inPinP TR 101 1) 101 1)
        (TK.call 5 104 [.var 100, .var 103, .var 55, .var 68, .var 69])) (99 + agNStp.length) X101 Pm
        (encGtL (WiredProduct.link nb (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j + 1)) (ncodeN G)))
        ((1 + (1 + (5 + (cR + 4) * (pw + 1)))) + 7 * pw + CK * (pw + nc + 1) + 10) BF := by
      refine hmat.mono (fun _ h => h) rfl ?_ le_rfl
      have : (encL (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j + 1))).length = pw := by
        simp [encL, inPins_length_eq, hpw]
      rw [this]
    have hNstep : ∀ m, cEnv m agNStp (X ++ [(j : ℤ)]) = X101 := fun m => by
      have hXL : (X ++ [(j : ℤ)]).length = 99 := by simp [X, hX98L]
      have g98 : (X ++ [(j : ℤ)]).getD 98 0 = (j : ℤ) := by
        rw [getD_append_ge' (by rw [hX98L]), hX98L]; rfl
      have g71 : (X ++ [(j : ℤ)]).getD 71 0 = (nsize : ℤ) := by
        rw [getD_append_lt' (by rw [hX98L]; omega), hX_lt 71 (by omega), hX84_71]
      have g62 : (X ++ [(j : ℤ)] ++ [(j : ℤ) * (nsize : ℤ)]).getD 62 0 = (G.base₁ : ℤ) := by
        rw [List.append_assoc, getD_append_lt' (by rw [hX98L]; omega), hX_lt 62 (by omega), hX84_62]
      have g99 : (X ++ [(j : ℤ)] ++ [(j : ℤ) * (nsize : ℤ)]).getD 99 0 = ((j * nsize : ℕ) : ℤ) := by
        rw [getD_append_ge' (by omega), hXL, Nat.sub_self]; simp
      simp only [cEnv, agNStp, Stp.val, Atom.ev, Op.app]
      rw [g98, g71, g62, g99, hX101]
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq,
        List.cons.injEq, true_and, and_true]
      exact ⟨by push_cast; ring, by rw [hnb]; push_cast; ring⟩
    refine (PT.chain hmat' (by simp [agNStp, cWS, Stp.WS, Atom.WS]) (fun m _ => hNstep m)
      (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, agNStp, Stp.cost]) le_rfl
    refine cOK_of_env agNStp _ (by simp [agNStp]) ?_
    rw [hNstep m, hX101, List.drop_left]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hbig _ Z (by omega) hZ
    · exact hbig _ Z (by omega) hZ
  -- Loop 2: `G.D` angle jobs
  have hloop2 : ∀ hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout,
      PT (.loop (.var 57) (agPhJob TR TK)) 98 (X98 hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout) (P98 aR0 aS1 aU1 aNout)
        ((List.range G.D).flatMap fun j => encGtL (WiredProduct.link (mid + j * psize)
          (ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j) ++
            nout.map (WiredProduct.port (G.base₁ + j * nsize) ntop)) (pcodeN G)))
        (2 + G.D * ((4 + (((1 + (1 + (5 + (cR + 4) * (pw + 1)))) + (2 + pw * ((6 + 2) + 2))) +
          7 * (2 * pw) + CK * (2 * pw + pc + 1) + 10)) + 2)) BF := by
    intro hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout
    set X := X98 hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout
    set Pm := P98 aR0 aS1 aU1 aNout
    have hPmH := hP98H aR0 aS1 aU1 aNout
    have hX_lt : ∀ i < 84, X.getD i 0 = X84'.getD i 0 := fun i hi => by
      have : X = X84' ++ ([((encR G).length : ℤ), (hR0 : ℤ), (aR0 : ℤ)] ++
        [((pw + 1 : ℕ) : ℤ), ((pw + 2 : ℕ) : ℤ)] ++
        [((encL src1).length : ℤ), (hS1 : ℤ), (aS1 : ℤ)] ++
        [((encL [1]).length : ℤ), (hU1 : ℤ), (aU1 : ℤ)] ++
        [((encL nout).length : ℤ), (hNout : ℤ), (aNout : ℤ)]) := by simp [X, hX98, List.append_assoc]
      rw [this, getD_append_lt' (by omega)]
    have hX_97 : X.getD 97 0 = (aNout : ℤ) := by
      have : X = X84' ++ ([((encR G).length : ℤ), (hR0 : ℤ), (aR0 : ℤ)] ++
        [((pw + 1 : ℕ) : ℤ), ((pw + 2 : ℕ) : ℤ)] ++
        [((encL src1).length : ℤ), (hS1 : ℤ), (aS1 : ℤ)] ++
        [((encL [1]).length : ℤ), (hU1 : ℤ), (aU1 : ℤ)] ++
        [((encL nout).length : ℤ), (hNout : ℤ), (aNout : ℤ)]) := by simp [X, hX98, List.append_assoc]
      rw [this, getD_append_ge' (by omega), hX84L]; rfl
    refine PT.loop hPmH G.D (.var 57) (by simp [Atom.WS]) rfl (hX98L ..)
      (by rw [Atom.ev, hX_lt 57 (by omega), hX84_57]; exact Int.toNat_natCast _)
      (agPhJob_ws (hR [] 0 0).ws (hK 0 0 [] [] 0 0 (by simp)).ws)
      _ _ BF fun j hj => ?_
    set nb := G.base₁ + j * nsize with hnb
    set pb := mid + j * psize with hpb
    set X103 := X ++ [(j : ℤ)] ++ [((j * nsize : ℕ) : ℤ), (nb : ℤ), ((j * psize : ℕ) : ℤ), (pb : ℤ)] with hX103
    have hX103L : X103.length = 103 := by simp [hX103, X, hX98L]
    have hnb_top : nb + ntop ≤ BIGg G := by
      have h1 : j * nsize + nsize ≤ G.D * nsize + nsize :=
        Nat.add_le_add_right (Nat.mul_le_mul_right nsize hj.le) nsize
      have hnt : ntop ≤ nsize := by rw [hntop, hns]; omega
      rw [hnb, hbigE]; unfold Plan.base₁; omega
    have hpb_top : pb + ptop ≤ BIGg G := by
      have h1 : j * psize + psize ≤ G.D * psize + psize :=
        Nat.add_le_add_right (Nat.mul_le_mul_right psize hj.le) psize
      have hpt : ptop ≤ psize := by rw [hptop, hps]; omega
      rw [hpb, hmidE, hbigE]; omega
    have hin0 := hinPin hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout j 0 103
      [((j * nsize : ℕ) : ℤ), (nb : ℤ), ((j * psize : ℕ) : ℤ), (pb : ℤ)] hj (by decide) hX103L
    -- Relocate `nout` by `WiredProduct.port nb ntop`
    have hrel : PT (.loop (.var 55) (chain agRelStp (outsP [.var 108]))) 103 X103 Pm
        (encL (nout.map (WiredProduct.port nb ntop))) (2 + pw * ((6 + 2) + 2)) BF := by
      refine (PT.loop hPmH pw (.var 55) (by simp [Atom.WS]) rfl hX103L
        (by rw [Atom.ev, hX103, List.append_assoc, getD_append_lt' (by rw [hX98L]; omega), hX_lt 55 (by omega), hX84_55]; simp)
        (chain_ws 104 agRelStp _ (by simp [agRelStp, cWS, Stp.WS, Atom.WS]) (by simp [agRelStp, outsP, LProg.WS, Atom.WS]))
        (fun i => [((nb + min (nout.getD i 0) ntop : ℕ) : ℤ)]) (6 + 2) BF fun i hi => ?_).mono
        (fun _ h => h) ?_ le_rfl le_rfl
      · set cell := nout.getD i 0 with hcell
        have hread : ∀ m', Pm m' → m'.heap.getD (aNout + i) 0 = (cell : ℤ) := fun m' hm' => by
          rw [hm'.2.2 i (by simp [encL, hnoutL, hi]), TW5.encL_getD]
        set X109 := X103 ++ [(i : ℤ)] ++ [((aNout + i : ℕ) : ℤ), (cell : ℤ), ((cell - ntop : ℕ) : ℤ),
          ((min cell ntop : ℕ) : ℤ), ((nb + min cell ntop : ℕ) : ℤ)]
        have hout : PT (outsP [.var 108]) (104 + agRelStp.length) X109 Pm
            [((nb + min cell ntop : ℕ) : ℤ)] (2 * 1) BF :=
          PT.outs [.var 108] (by simp [agRelStp, Atom.WS]) BF (by simp [Atom.lmax]) _
            (by
              simp only [Atom.ev, List.map_cons, List.map_nil, X109,
                getD_append_ge' (by simp [hX103L] : (X103 ++ [(i : ℤ)]).length ≤ 108),
                show (X103 ++ [(i : ℤ)]).length = 104 by simp [hX103L]]
              rfl)
        have hrel_step : ∀ m', Pm m' → cEnv m' agRelStp (X103 ++ [(i : ℤ)]) = X109 := fun m' hm' => by
          have h104 : (X103 ++ [(i : ℤ)]).length = 104 := by simp [hX103L]
          have g97 : (X103 ++ [(i : ℤ)]).getD 97 0 = (aNout : ℤ) := by
            rw [getD_append_lt' (by omega), hX103, List.append_assoc, getD_append_lt' (by rw [hX98L]; omega), hX_97]
          have g103 : (X103 ++ [(i : ℤ)]).getD 103 0 = (i : ℤ) := by
            rw [getD_append_ge' (by omega), hX103L]; rfl
          have g104 : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)]).getD 104 0 = (aNout : ℤ) + (i : ℤ) := by
            rw [getD_append_ge' (by omega), h104]; rfl
          have g70 : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)] ++ [(cell : ℤ)]).getD 70 0 = (ntop : ℤ) := by
            rw [List.append_assoc, List.append_assoc, getD_append_lt' (by omega), hX103, List.append_assoc,
              getD_append_lt' (by rw [hX98L]; omega), hX_lt 70 (by omega), hX84_70]
          have g105 : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)] ++ [(cell : ℤ)]).getD 105 0 = (cell : ℤ) := by
            rw [List.append_assoc, getD_append_ge' (by omega), h104]; rfl
          have g105b : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)] ++ [(cell : ℤ)] ++
              [((cell - ntop : ℕ) : ℤ)]).getD 105 0 = (cell : ℤ) := by
            rw [List.append_assoc, List.append_assoc, getD_append_ge' (by omega), h104]; rfl
          have g106 : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)] ++ [(cell : ℤ)] ++
              [((cell - ntop : ℕ) : ℤ)]).getD 106 0 = ((cell - ntop : ℕ) : ℤ) := by
            rw [List.append_assoc, List.append_assoc, getD_append_ge' (by omega), h104]; rfl
          have g100 : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)] ++ [(cell : ℤ)] ++
              [((cell - ntop : ℕ) : ℤ)] ++ [((min cell ntop : ℕ) : ℤ)]).getD 100 0 = (nb : ℤ) := by
            rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
              getD_append_lt' (by omega), hX103, List.append_assoc, getD_append_ge' (by rw [hX98L]; omega),
              hX98L]; rfl
          have g107 : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)] ++ [(cell : ℤ)] ++
              [((cell - ntop : ℕ) : ℤ)] ++ [((min cell ntop : ℕ) : ℤ)]).getD 107 0 = ((min cell ntop : ℕ) : ℤ) := by
            rw [List.append_assoc, List.append_assoc, List.append_assoc, getD_append_ge' (by omega), h104]; rfl
          simp only [cEnv, agRelStp, Stp.val, Atom.ev, Op.app, g97, g103, g104]
          rw [show ((aNout : ℤ) + (i : ℤ)).toNat = aNout + i by omega, hread m' hm', g105, g70, monus_cast,
            g105b, g106, sub_monus_cast, g100, g107]
          simp only [X109, List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq,
            List.cons.injEq, true_and, and_true]
          exact ⟨by push_cast; ring, by push_cast; ring⟩
        refine (PT.chain hout (by simp [agRelStp, cWS, Stp.WS, Atom.WS]) hrel_step
          (fun Z m' hm' hZ _ hM' => ?_)).mono (fun _ h => h) rfl (by simp [cCost, agRelStp, Stp.cost]) le_rfl
        have hlt : aNout + i < m'.heap.length := TW5.heapAt_lt hm'.2 (by simp [encL, hnoutL, hi])
        have hcz : ((cell : ℕ) : ℤ).natAbs < 2 ^ Z := by rw [← hread m' hm']; exact getD_lt_of hM'.2.1 _
        have h104 : (X103 ++ [(i : ℤ)]).length = 104 := by simp [hX103L]
        have g97 : (X103 ++ [(i : ℤ)]).getD 97 0 = (aNout : ℤ) := by
          rw [getD_append_lt' (by omega), hX103, List.append_assoc, getD_append_lt' (by rw [hX98L]; omega), hX_97]
        have g103 : (X103 ++ [(i : ℤ)]).getD 103 0 = (i : ℤ) := by
          rw [getD_append_ge' (by omega), hX103L]; rfl
        have g104 : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)]).getD 104 0 = (aNout : ℤ) + (i : ℤ) := by
          rw [getD_append_ge' (by omega), h104]; rfl
        have g70 : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)] ++ [(cell : ℤ)]).getD 70 0 = (ntop : ℤ) := by
          rw [List.append_assoc, List.append_assoc, getD_append_lt' (by omega), hX103, List.append_assoc,
            getD_append_lt' (by rw [hX98L]; omega), hX_lt 70 (by omega), hX84_70]
        have g105 : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)] ++ [(cell : ℤ)]).getD 105 0 = (cell : ℤ) := by
          rw [List.append_assoc, getD_append_ge' (by omega), h104]; rfl
        have g105b : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)] ++ [(cell : ℤ)] ++
            [((cell - ntop : ℕ) : ℤ)]).getD 105 0 = (cell : ℤ) := by
          rw [List.append_assoc, List.append_assoc, getD_append_ge' (by omega), h104]; rfl
        have g106 : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)] ++ [(cell : ℤ)] ++
            [((cell - ntop : ℕ) : ℤ)]).getD 106 0 = ((cell - ntop : ℕ) : ℤ) := by
          rw [List.append_assoc, List.append_assoc, getD_append_ge' (by omega), h104]; rfl
        have g100 : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)] ++ [(cell : ℤ)] ++
            [((cell - ntop : ℕ) : ℤ)] ++ [((min cell ntop : ℕ) : ℤ)]).getD 100 0 = (nb : ℤ) := by
          rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
            getD_append_lt' (by omega), hX103, List.append_assoc, getD_append_ge' (by rw [hX98L]; omega),
            hX98L]; rfl
        have g107 : (X103 ++ [(i : ℤ)] ++ [(aNout : ℤ) + (i : ℤ)] ++ [(cell : ℤ)] ++
            [((cell - ntop : ℕ) : ℤ)] ++ [((min cell ntop : ℕ) : ℤ)]).getD 107 0 = ((min cell ntop : ℕ) : ℤ) := by
          rw [List.append_assoc, List.append_assoc, List.append_assoc, getD_append_ge' (by omega), h104]; rfl
        simp only [cOK, agRelStp, Stp.OK, Stp.val, Atom.ev, Op.app, g97, g103, g104, and_true]
        rw [show ((aNout : ℤ) + (i : ℤ)).toNat = aNout + i by omega, hread m' hm', g105, g70, monus_cast,
          g105b, g106, sub_monus_cast, g100, g107]
        have hm_lt := hM'.2.2.2
        refine ⟨?_, hlt, ?_, hbig _ Z (by have := min_le_right cell ntop; omega) hZ, ?_⟩
        · have : ((aNout : ℤ) + (i : ℤ)) = ((aNout + i : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.natAbs_natCast]; omega
        · rw [Int.natAbs_natCast]; rw [Int.natAbs_natCast] at hcz; omega
        · have : ((nb : ℤ) + ((min cell ntop : ℕ) : ℤ)) = ((nb + min cell ntop : ℕ) : ℤ) := by push_cast; ring
          rw [this]; exact hbig _ Z (by have := min_le_right cell ntop; omega) hZ
      · have := flatMap_range_map nout (fun x => nb + min x ntop)
        rw [hnoutL] at this; exact this
    have hpins := PT.seq hPmH hin0 hrel
    rw [max_self] at hpins
    set w2 := ColumnWords.inPins G.L P.k G.w G.prec G.bB G.zp G.r (2 * j) ++
      nout.map (WiredProduct.port nb ntop) with hw2
    have hw2_len : w2.length = 2 * pw := by
      simp [hw2, inPins_length_eq, hnoutL]; omega
    have hpins' : PT (.seq (inPinP TR 103 0) (.loop (.var 55) (chain agRelStp (outsP [.var 108]))))
        103 X103 Pm (encL w2) ((1 + (1 + (5 + (cR + 4) * (pw + 1)))) + (2 + pw * ((6 + 2) + 2))) BF := by
      refine hpins.mono (fun _ h => h) ?_ le_rfl le_rfl
      rw [hw2, encL_append]; rfl
    have hmat := PT.letB hPmH hpins' fun hIn2 aIn2 =>
      PT.call (hK pb ptop w2 (pcodeN G) aIn2 a4 (pcode_reads G))
        [.var 102, .var 105, .var 81, .var 79, .var 80] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by
          have g102 : (X103 ++ [((encL w2).length : ℤ), (hIn2 : ℤ), (aIn2 : ℤ)]).getD 102 0 = (pb : ℤ) := by
            rw [getD_append_lt' (by omega), hX103, List.append_assoc, getD_append_ge' (by rw [hX98L]; omega),
              hX98L]; rfl
          have g105 : (X103 ++ [((encL w2).length : ℤ), (hIn2 : ℤ), (aIn2 : ℤ)]).getD 105 0 = (aIn2 : ℤ) := by
            rw [getD_append_ge' (by omega), hX103L]; rfl
          have glt : ∀ i < 84, (X103 ++ [((encL w2).length : ℤ), (hIn2 : ℤ), (aIn2 : ℤ)]).getD i 0 =
              X84'.getD i 0 := fun i hi => by
            rw [getD_append_lt' (by omega), hX103, List.append_assoc, getD_append_lt' (by rw [hX98L]; omega),
              hX_lt i hi]
          simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
          rw [g102, g105, glt 81 (by omega), glt 79 (by omega), glt 80 (by omega),
            hX84_81, hX84_79, hX84_80, hw2_len, hpc],
          hm.2, hm.1.1.1.1.1.2⟩)
        _ (fun _ _ => rfl) (CK * (2 * pw + pc + 1)) BF
        (by rw [hw2_len])
        (by simp [TW5.argsLmax, Atom.lmax]; have := size_mono hpb_top; omega)
    have hmat' : PT (matP 103 (shiftP (.seq (inPinP TR 103 0)
        (.loop (.var 55) (chain agRelStp (outsP [.var 108])))) 103 1)
        (TK.call 5 106 [.var 102, .var 105, .var 81, .var 79, .var 80])) (99 + agPStp.length) X103 Pm
        (encGtL (WiredProduct.link pb w2 (pcodeN G)))
        (((1 + (1 + (5 + (cR + 4) * (pw + 1)))) + (2 + pw * ((6 + 2) + 2))) + 7 * (2 * pw) +
          CK * (2 * pw + pc + 1) + 10) BF := by
      refine hmat.mono (fun _ h => h) rfl ?_ le_rfl
      have : (encL w2).length = 2 * pw := by simp [encL, hw2_len]
      rw [this]
    have hPstep : ∀ m, cEnv m agPStp (X ++ [(j : ℤ)]) = X103 := fun m => by
      have hXL : (X ++ [(j : ℤ)]).length = 99 := by simp [X, hX98L]
      have g98 : (X ++ [(j : ℤ)]).getD 98 0 = (j : ℤ) := by
        rw [getD_append_ge' (by rw [hX98L]), hX98L]; rfl
      have g71 : (X ++ [(j : ℤ)]).getD 71 0 = (nsize : ℤ) := by
        rw [getD_append_lt' (by rw [hX98L]; omega), hX_lt 71 (by omega), hX84_71]
      have g62 : (X ++ [(j : ℤ)] ++ [(j : ℤ) * (nsize : ℤ)]).getD 62 0 = (G.base₁ : ℤ) := by
        rw [List.append_assoc, getD_append_lt' (by rw [hX98L]; omega), hX_lt 62 (by omega), hX84_62]
      have g99 : (X ++ [(j : ℤ)] ++ [(j : ℤ) * (nsize : ℤ)]).getD 99 0 = ((j * nsize : ℕ) : ℤ) := by
        rw [getD_append_ge' (by omega), hXL, Nat.sub_self]; simp
      have g98b : (X ++ [(j : ℤ)] ++ [(j : ℤ) * (nsize : ℤ)] ++ [(G.base₁ : ℤ) + ((j * nsize : ℕ) : ℤ)]).getD 98 0 = (j : ℤ) := by
        rw [List.append_assoc, List.append_assoc, getD_append_ge' (by rw [hX98L]), hX98L]; rfl
      have g83 : (X ++ [(j : ℤ)] ++ [(j : ℤ) * (nsize : ℤ)] ++ [(G.base₁ : ℤ) + ((j * nsize : ℕ) : ℤ)]).getD 83 0 = (psize : ℤ) := by
        rw [List.append_assoc, List.append_assoc, getD_append_lt' (by rw [hX98L]; omega), hX_lt 83 (by omega), hX84_83]
      have g73 : (X ++ [(j : ℤ)] ++ [(j : ℤ) * (nsize : ℤ)] ++ [(G.base₁ : ℤ) + ((j * nsize : ℕ) : ℤ)] ++
          [(j : ℤ) * (psize : ℤ)]).getD 73 0 = (mid : ℤ) := by
        rw [List.append_assoc, List.append_assoc, List.append_assoc, getD_append_lt' (by rw [hX98L]; omega),
          hX_lt 73 (by omega), hX84_73]
      have g101 : (X ++ [(j : ℤ)] ++ [(j : ℤ) * (nsize : ℤ)] ++ [(G.base₁ : ℤ) + ((j * nsize : ℕ) : ℤ)] ++
          [(j : ℤ) * (psize : ℤ)]).getD 101 0 = ((j * psize : ℕ) : ℤ) := by
        rw [List.append_assoc, List.append_assoc, getD_append_ge' (by omega), hXL,
          show 101 - 99 = 2 by omega]; simp
      simp only [cEnv, agPStp, Stp.val, Atom.ev, Op.app]
      rw [g98, g71, g62, g99, g98b, g83, g73, g101, hX103]
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq,
        List.cons.injEq, true_and, and_true]
      exact ⟨by push_cast; ring, by rw [hnb]; push_cast; ring, by push_cast; ring, by rw [hpb]; push_cast; ring⟩
    refine (PT.chain hmat' (by simp [agPStp, cWS, Stp.WS, Atom.WS]) (fun m _ => hPstep m)
      (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, agPStp, Stp.cost]) le_rfl
    refine cOK_of_env agPStp _ (by simp [agPStp]) ?_
    rw [hPstep m, hX103, List.drop_left]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hbig _ Z (by omega) hZ
    · exact hbig _ Z (by omega) hZ
    · exact hbig _ Z (by omega) hZ
    · exact hbig _ Z (by omega) hZ
  -- Now compose the prefix of `agBody` (matP seedR, agSS1, matP src1, matP [1], matP nout, seq loop1 loop2)
  have hloops : ∀ hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout,
      PT (.seq (.loop (.var 57) (agNegJob TR TK)) (.loop (.var 57) (agPhJob TR TK))) 98
        (X98 hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout) (P98 aR0 aS1 aU1 aNout) (encGtL G.phaseG)
        ((2 + G.D * ((2 + ((1 + (1 + (5 + (cR + 4) * (pw + 1)))) + 7 * pw + CK * (pw + nc + 1) + 10)) + 2)) +
         (2 + G.D * ((4 + (((1 + (1 + (5 + (cR + 4) * (pw + 1)))) + (2 + pw * ((6 + 2) + 2))) +
           7 * (2 * pw) + CK * (2 * pw + pc + 1) + 10)) + 2))) BF := by
    intro hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout
    have h := PT.seq (hP98H aR0 aS1 aU1 aNout) (hloop1 hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout)
      (hloop2 hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout)
    rw [max_self] at h
    exact h.mono (fun _ h => h) (phaseG_eq G).symm le_rfl le_rfl
  -- Prepare `nout`, `[1]`, `src1`, `agSS1`, `seedR`
  have hseedR : PT (TS.call 33 84 (idArgs 33)) 84 X84' P84' (encR G) (planWork G wa wz cS jS) BF :=
    PT.call (hS P d G wa wz aA aZ aR aT aL aRR aDR aCR) (idArgs 33) (by simp [idArgs])
      (by simp [idArgs, Atom.WS]; omega)
      (fun m hm => ⟨by
        have : argVals X84' (idArgs 33) = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR := by
          apply List.ext_getElem
          · simp [argVals, idArgs, planArgs_length]
          · intro i h1 h2
            simp only [argVals, idArgs, List.getElem_map, List.getElem_range, Atom.ev]
            have hi : i < 33 := by simpa [argVals, idArgs] using h1
            have : X84' = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ++
                (X84'.drop 33) := by
              have hpre : (planArgs G wa wz aA aZ aR aT aL aRR aDR aCR).length = 33 := planArgs_length ..
              have htake : X84'.take 33 = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR := by
                simp only [hX84', X84, X80, X74, X69, X63, X58, List.append_assoc]
                rw [List.take_left' hpre]
              rw [← htake, List.take_append_drop]
            rw [this, getD_append_lt' (by rw [planArgs_length]; exact hi), List.getD_eq_getElem _ _ h2]
        exact this, hm.1.1.1.1.1⟩)
      _ (fun _ _ => rfl) _ BF le_rfl (by rw [argsLmax_idArgs]; omega)
  have htop := PT.letB hP84 hseedR fun hR0 aR0 => by
    set X87 := X84' ++ [((encR G).length : ℤ), (hR0 : ℤ), (aR0 : ℤ)]
    set X89 := X87 ++ [((pw + 1 : ℕ) : ℤ), ((pw + 2 : ℕ) : ℤ)]
    set P87 : Mem → Prop := fun m => P84' m ∧ HeapAt m aR0 (encR G)
    have hP87 : HMP P87 := hmp_and hP84 (hmp_heapAt _ _)
    have h87_lt : ∀ i < 84, X87.getD i 0 = X84'.getD i 0 := fun i hi => getD_append_lt' (by omega)
    have h89_eq : X89 = X84' ++ [((encR G).length : ℤ), (hR0 : ℤ), (aR0 : ℤ), ((pw + 1 : ℕ) : ℤ), ((pw + 2 : ℕ) : ℤ)] := by
      simp [X89, X87, List.append_assoc]
    have h89_lt : ∀ i < 84, X89.getD i 0 = X84'.getD i 0 := fun i hi => by
      rw [h89_eq, getD_append_lt' (by omega)]
    have h89_87 : X89.getD 87 0 = ((pw + 1 : ℕ) : ℤ) := by
      rw [show X89 = X87 ++ [((pw + 1 : ℕ) : ℤ), ((pw + 2 : ℕ) : ℤ)] from rfl,
        getD_append_ge' (by simp [X87, hX84L]), show X87.length = 87 by simp [X87, hX84L]]; rfl
    have h89_88 : X89.getD 88 0 = ((pw + 2 : ℕ) : ℤ) := by
      rw [show X89 = X87 ++ [((pw + 1 : ℕ) : ℤ), ((pw + 2 : ℕ) : ℤ)] from rfl,
        getD_append_ge' (by simp [X87, hX84L]), show X87.length = 87 by simp [X87, hX84L]]; rfl
    have hsrc : PT (TA.call 3 89 [.lit 0, .lit 1, .var 88]) 89 X89 P87 (encL src1) (CA * (pw + 2 + 1)) BF :=
      PT.call (hA 0 1 (pw + 2)) [.lit 0, .lit 1, .var 88] rfl (by simp [Atom.WS])
        (fun _ _ => by simp only [argVals, List.map_cons, List.map_nil, Atom.ev]; rw [h89_88]; rfl)
        _ (fun _ _ => rfl) _ BF le_rfl
        (by simp [TW5.argsLmax, Atom.lmax]; omega)
    have hlets := PT.letB hP87 hsrc fun hS1 aS1 =>
      PT.letB (hmp_and hP87 (hmp_heapAt _ _))
        (PT.outs [.lit 1] (by simp [Atom.WS]) BF (by simp [Atom.lmax]; omega) (encL [1])
          (by simp [Atom.ev, encL])) fun hU1 aU1 =>
      PT.letB (hmp_and (hmp_and hP87 (hmp_heapAt _ _)) (hmp_heapAt _ _))
        (PT.call (hO pw 1 (pw + 2) pw (pw + 1) (inWords pw) negE [1] a1 aS1 aU1)
          [.var 55, .lit 1, .var 88, .var 55, .var 87, .var 65, .var 63, .var 91, .var 94, .var 92] rfl
          (by simp [Atom.WS])
          (fun m hm => ⟨by
            set X95 := X89 ++ [((encL src1).length : ℤ), (hS1 : ℤ), (aS1 : ℤ)] ++
              [((encL [1]).length : ℤ), (hU1 : ℤ), (aU1 : ℤ)]
            have g89L : X89.length = 89 := by simp [X89, X87, hX84L]
            have h95_eq : X95 = X89 ++ [((encL src1).length : ℤ), (hS1 : ℤ), (aS1 : ℤ),
                ((encL [1]).length : ℤ), (hU1 : ℤ), (aU1 : ℤ)] := by
              simp [X95, List.append_assoc]
            have g95_lt : ∀ i < 89, X95.getD i 0 = X89.getD i 0 := fun i hi => by
              rw [h95_eq, getD_append_lt' (by omega)]
            have g91 : X95.getD 91 0 = (aS1 : ℤ) := by
              rw [h95_eq, getD_append_ge' (by omega), g89L]; rfl
            have g92 : X95.getD 92 0 = 1 := by
              rw [h95_eq, getD_append_ge' (by omega), g89L]; rfl
            have g94 : X95.getD 94 0 = (aU1 : ℤ) := by
              rw [h95_eq, getD_append_ge' (by omega), g89L]; rfl
            simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
            rw [g95_lt 55 (by omega), g95_lt 88 (by omega), g95_lt 87 (by omega),
              g95_lt 65 (by omega), g95_lt 63 (by omega), g91, g92, g94,
              h89_lt 55 (by omega), h89_lt 65 (by omega), h89_lt 63 (by omega), h89_87, h89_88,
              hX84_55, hX84_65, hX84_63]; rfl,
            hm.1.1.1.1.1.1.2, by rw [srcTab_one]; exact hm.1.2, hm.2, negE_ok, hpw1,
            fun i _ => by simp [inWords], fun v hv => by simp at hv; subst hv; decide⟩)
          (encL nout) (fun _ _ => by rw [hnout, wout_negE])
          (CO * 15 * (pw + 1) ^ 3) BF
          (by rw [negEnc_length]; simp only [List.length_singleton]; exact le_of_eq (by ring))
          (by
            rw [negEnc_length]
            have hlmax : TW5.argsLmax [.var 55, .lit 1, .var 88, .var 55, .var 87, .var 65, .var 63,
                .var 91, .var 94, .var 92] = 1 := rfl
            rw [hlmax]; simp only [List.length_singleton]
            have e : CO * (1 + 12 + 1 + 1) * (pw + 1) ^ 3 = CO * 15 * (pw + 1) ^ 3 := by ring
            rw [e]; omega))
        fun hNout aNout => by
          simpa [hX98, X89, X87, hP98, P87, List.append_assoc] using
            hloops hR0 aR0 hS1 aS1 hU1 aU1 hNout aNout
    refine PT.chain (ss := agSS1) hlets (by simp [agSS1, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_) (fun Z _ _ hZ _ _ => ?_)
    · simp only [cEnv, agSS1, Stp.val, Atom.ev, Op.app, h87_lt 55 (by omega), hX84_55]
      have g55 : (X87 ++ [(pw : ℤ) + 1]).getD 55 0 = (pw : ℤ) := by
        rw [getD_append_lt' (by simp [X87, hX84L]), h87_lt 55 (by omega), hX84_55]
      rw [g55]
      simp only [X89, List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq,
        List.cons.injEq, and_true]
      exact ⟨by push_cast; ring, by push_cast; ring⟩
    · simp only [cOK, agSS1, Stp.OK, Stp.val, Atom.ev, Op.app, h87_lt 55 (by omega), hX84_55, and_true]
      have g55 : (X87 ++ [(pw : ℤ) + 1]).getD 55 0 = (pw : ℤ) := by
        rw [getD_append_lt' (by simp [X87, hX84L]), h87_lt 55 (by omega), hX84_55]
      rw [g55]
      refine ⟨?_, ?_⟩
      · have : (pw : ℤ) + 1 = ((pw + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this]; exact hbig _ Z (by rw [hbigE]; omega) hZ
      · have : (pw : ℤ) + 2 = ((pw + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [this]; exact hbig _ Z (by rw [hbigE]; omega) hZ
  refine ⟨_, htop, ?_⟩
  simp only [cCost, agSS1, Stp.cost, encL, hsrc1, List.length_map, List.length_range, hnoutL,
    List.length_cons, List.length_nil]
  have e1 : G.D * (2 + (1 + (1 + (5 + (cR + 4) * (pw + 1))) + 7 * pw + CK * (pw + nc + 1) + 10) + 2) ≤
      G.D * (60 + (cR + 4) * (pw + 1) + 7 * pw + CK * (pw + nc + 1)) :=
    Nat.mul_le_mul_left G.D (by omega)
  have e2 : G.D * (4 + (1 + (1 + (5 + (cR + 4) * (pw + 1))) + (2 + pw * 10) + 7 * (2 * pw) +
      CK * (2 * pw + pc + 1) + 10) + 2) ≤
      G.D * (60 + (cR + 4) * (pw + 1) + 20 * pw + 14 * pw + CK * (2 * pw + pc + 1)) :=
    Nat.mul_le_mul_left G.D (by omega)
  have hca : CA * (pw + 2 + 1) = CA * (pw + 3) := by ring
  rw [hntop, hptop, hca]
  omega

/-! ## Top-level `phaseG_twin_of` -/

set_option maxHeartbeats 800000 in
theorem phaseG_twin_of (hFl : RowStage fun G => encGtL G.floorsG) (hSr : RowStage fun G => encR G)
    (hRL : RowRLen) (hRS : RowResize) (hAg : RowAngEnc) :
    ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
      (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
      IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
          PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
        (fun _ _ => encGtL G.phaseG)
        (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j) := by
  obtain ⟨TF, cF, jF, hF⟩ := hFl
  obtain ⟨TS, cS, jS, hS⟩ := hSr
  obtain ⟨TR, cR, hR⟩ := hRS
  obtain ⟨TAg, CAg, hAg'⟩ := hAg
  obtain ⟨TL, CL, hL⟩ := GateTwin.wcircLets_twin
  obtain ⟨TA, CA, hA⟩ := GateTwin.affine_twin
  obtain ⟨TO, CO, hO⟩ := GateTwin.compLetsOut_twin
  obtain ⟨TK, CK, hK⟩ := GateTwin.link_twin
  set c := 200000 + 20 * cF + 20 * cS + 2000 * cR + 500 * CAg + 200000000 * CL +
    200000000 * CL * (CAg + 1) + 2000000000 * CO + 5000 * CA +
    20000000 * CK * (CL + 1) * (CAg + 1) with hc
  set j := jF + jS + 12 with hj
  refine ⟨phPre TF TL TAg (agBody TS TR TA TO TK), c, j, fun P d G wa wz aA aZ aR aT aL aRR aDR aCR => ?_⟩
  have hws : (phPre TF TL TAg (agBody TS TR TA TO TK)).WS 33 :=
    phPre_ws (hF P d G wa wz aA aZ aR aT aL aRR aDR aCR).ws (hL 0 0 [] 0).ws (hAg' 0 0 0).ws
      (agBody_ws (hS P d G wa wz aA aZ aR aT aL aRR aDR aCR).ws (hR [] 0 0).ws (hA 0 0 0).ws
        (hO 0 0 0 0 0 (fun _ => []) [] [] 0 0 0).ws (hK 0 0 [] [] 0 0 (by simp)).ws)
  refine isTwin_of_exists_mem hws fun ⟨xs0, m0, _, hxs0, hm0⟩ => ?_
  set K := P.s + P.k + 1 with hK_def
  set S := planSmall G wa wz + 1 with hS_def
  set U := K ^ 2 * S ^ j with hU
  have hK1 : 1 ≤ K := by omega
  have hS1 : 1 ≤ S := by omega
  have hU1 : 1 ≤ U := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (pow_ne_zero 2 (by omega)) (pow_ne_zero j (by omega)))
  have hSj : ∀ r, r ≤ 12 → S ^ r ≤ S ^ j := fun r hr => pow_le_pow_of_ge hS1 (by omega)
  have hSU : ∀ r, r ≤ 12 → S ^ r ≤ U := fun r hr =>
    le_trans (hSj r hr) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow 2 K hK1))
  have hKSU : ∀ r, r ≤ 12 → K * S ^ r ≤ U := fun r hr =>
    Nat.mul_le_mul (by rw [sq]; nlinarith) (hSj r hr)
  have hSjF : S ^ jF ≤ S ^ j := pow_le_pow_of_ge hS1 (by omega)
  have hSjS : S ^ jS ≤ S ^ j := pow_le_pow_of_ge hS1 (by omega)
  have hfl_enc : (encGtL G.floorsG).length ≤ cF * U := by
    have h1 := floorsG_le G wa wz hF hm0
    unfold planWork at h1
    rw [← hK_def, ← hS_def] at h1
    have h2 : cF * K ^ 2 * S ^ jF ≤ cF * K ^ 2 * S ^ j := Nat.mul_le_mul_left _ hSjF
    have e : cF * K ^ 2 * S ^ j = cF * U := by rw [hU]; ring
    rw [e] at h2; omega
  have hfl_len : G.floorsG.length ≤ cF * U := by rw [encGtL_length] at hfl_enc; omega
  have hsr_len : (encR G).length ≤ cS * U := by
    have h1 := IsTwin.out_len_le (hS P d G wa wz aA aZ aR aT aL aRR aDR aCR) _ m0 (planArgs_length ..) ⟨rfl, hm0⟩
    dsimp only at h1
    unfold planWork at h1
    rw [← hK_def, ← hS_def] at h1
    have h2 : cS * K ^ 2 * S ^ jS ≤ cS * K ^ 2 * S ^ j := Nat.mul_le_mul_left _ hSjS
    have e : cS * K ^ 2 * S ^ j = cS * U := by rw [hU]; ring
    rw [e] at h2; omega
  have hpw : pwN G ≤ 480 * S ^ 2 := pwN_le_S2 G wa wz
  have hpw1 : pwN G + 1 ≤ 481 * S ^ 2 := by have : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1; omega
  have hD : G.D ≤ K * S := D_le_KS G wa wz
  have hang : (angN G).length ≤ 16 * CAg * S ^ 4 := angN_le G wa wz hAg'
  have hnc : (ncodeN G).length ≤ CL * 14 * (pwN G + 1) ^ 2 := by
    have h1 : 1 ≤ pwN G := by unfold pwN; rw [plan_Wp]; omega
    have h2 := ncode_le hL (pwN G) h1
    change 3 * (ncodeN G).length ≤ _ at h2; omega
  have hpc : (pcodeN G).length ≤ CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 := pcodeN_le G hL
  have hpw2 : (pwN G + 1) ^ 2 ≤ 232000 * S ^ 4 := by
    calc (pwN G + 1) ^ 2 ≤ (481 * S ^ 2) ^ 2 := Nat.pow_le_pow_left hpw1 2
      _ = 231361 * S ^ 4 := by ring
      _ ≤ 232000 * S ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
  have hpw3 : (pwN G + 1) ^ 3 ≤ 112000000 * S ^ 6 := by
    calc (pwN G + 1) ^ 3 ≤ (481 * S ^ 2) ^ 3 := Nat.pow_le_pow_left hpw1 3
      _ = 111284641 * S ^ 6 := by ring
      _ ≤ 112000000 * S ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
  have hCL_nc : CL * 14 * (pwN G + 1) ^ 2 ≤ 3300000 * CL * S ^ 4 := by
    calc CL * 14 * (pwN G + 1) ^ 2 ≤ CL * 14 * (232000 * S ^ 4) := Nat.mul_le_mul_left _ hpw2
      _ = 3248000 * CL * S ^ 4 := by ring
      _ ≤ 3300000 * CL * S ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  have hnc_S4 : (ncodeN G).length ≤ 3300000 * CL * S ^ 4 := le_trans hnc hCL_nc
  have hang3 : 2 + (angN G).length + 1 ≤ 20 * (CAg + 1) * S ^ 4 := by
    have : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S hS1
    have h16 : 16 * CAg * S ^ 4 ≤ 20 * CAg * S ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    have e : 20 * (CAg + 1) * S ^ 4 = 20 * CAg * S ^ 4 + 20 * S ^ 4 := by ring
    omega
  have hCL_pc : CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 ≤ 4700000 * CL * (CAg + 1) * S ^ 8 := by
    calc CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2
        ≤ CL * (20 * (CAg + 1) * S ^ 4) * (232000 * S ^ 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left CL hang3) hpw2
      _ = 4640000 * CL * (CAg + 1) * S ^ 8 := by ring
      _ ≤ 4700000 * CL * (CAg + 1) * S ^ 8 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
  have hpc_S8 : (pcodeN G).length ≤ 4700000 * CL * (CAg + 1) * S ^ 8 := le_trans hpc hCL_pc
  have hns_S4 : nsizeN G ≤ (481 + 3300000 * CL) * S ^ 4 := by
    unfold nsizeN
    have h1 : pwN G + 1 ≤ 481 * S ^ 4 := le_trans hpw1 (Nat.mul_le_mul_left _ (pow_le_pow_of_ge hS1 (by omega)))
    have e : (481 + 3300000 * CL) * S ^ 4 = 481 * S ^ 4 + 3300000 * CL * S ^ 4 := by ring
    omega
  have hps_S8 : psizeN G ≤ (961 + 4700000 * CL * (CAg + 1)) * S ^ 8 := by
    unfold psizeN
    have h1 : 2 * pwN G + 1 ≤ 961 * S ^ 8 := by
      have : S ^ 2 ≤ S ^ 8 := pow_le_pow_of_ge hS1 (by omega)
      have : 1 ≤ S ^ 8 := Nat.one_le_pow 8 S hS1
      omega
    have e : (961 + 4700000 * CL * (CAg + 1)) * S ^ 8 = 961 * S ^ 8 + 4700000 * CL * (CAg + 1) * S ^ 8 := by ring
    omega
  have hD1 : G.D + 1 ≤ 2 * K * S := by
    have : 1 ≤ K * S := Nat.mul_pos hK1 hS1
    rw [show 2 * K * S = 2 * (K * S) by ring]; omega
  have hDns : (G.D + 1) * nsizeN G ≤ (962 + 6600000 * CL) * U := by
    calc (G.D + 1) * nsizeN G
        ≤ (2 * K * S) * ((481 + 3300000 * CL) * S ^ 4) := Nat.mul_le_mul hD1 hns_S4
      _ = (962 + 6600000 * CL) * (K * S ^ 5) := by ring
      _ ≤ (962 + 6600000 * CL) * U := Nat.mul_le_mul_left _ (hKSU 5 (by omega))
  have hDps : (G.D + 1) * psizeN G ≤ (1922 + 9400000 * CL * (CAg + 1)) * U := by
    calc (G.D + 1) * psizeN G
        ≤ (2 * K * S) * ((961 + 4700000 * CL * (CAg + 1)) * S ^ 8) := Nat.mul_le_mul hD1 hps_S8
      _ = (1922 + 9400000 * CL * (CAg + 1)) * (K * S ^ 9) := by ring
      _ ≤ (1922 + 9400000 * CL * (CAg + 1)) * U := Nat.mul_le_mul_left _ (hKSU 9 (by omega))
  have hpwU : pwN G ≤ 480 * U := le_trans hpw (Nat.mul_le_mul_left _ (hSU 2 (by omega)))
  have hpcU : (pcodeN G).length ≤ 4700000 * CL * (CAg + 1) * U :=
    le_trans hpc_S8 (Nat.mul_le_mul_left _ (hSU 8 (by omega)))
  have hwork_eq : planWork G wa wz c j = c * U := by unfold planWork; rw [hU, hK_def, hS_def]; ring
  have hBIGg : BIGg G ≤ G.base + planWork G wa wz c j := by
    rw [hwork_eq]
    have hbg : BIGg G = G.base + G.floorsG.length + (G.D + 1) * nsizeN G + 2 * pwN G +
        (pcodeN G).length + 1 + (G.D + 1) * psizeN G + 2 * pwN G + 12 := by
      unfold BIGg BIGp; ring
    rw [hbg]
    have hsum : G.floorsG.length + (G.D + 1) * nsizeN G + 2 * pwN G + (pcodeN G).length + 1 +
        (G.D + 1) * psizeN G + 2 * pwN G + 12 ≤ c * U := by
      have h1 : (cF + 962 + 6600000 * CL + 960 + 4700000 * CL * (CAg + 1) + 1 +
          1922 + 9400000 * CL * (CAg + 1) + 960 + 12) * U ≤ c * U :=
        Nat.mul_le_mul_right U (by rw [hc]; simp only [mul_assoc]; omega)
      have e : (cF + 962 + 6600000 * CL + 960 + 4700000 * CL * (CAg + 1) + 1 +
          1922 + 9400000 * CL * (CAg + 1) + 960 + 12) * U =
          cF * U + (962 + 6600000 * CL) * U + 960 * U + 4700000 * CL * (CAg + 1) * U + U +
          (1922 + 9400000 * CL * (CAg + 1)) * U + 960 * U + 12 * U := by ring
      rw [e] at h1; omega
    omega
  have hBIGp : BIGp G ≤ BIGg G := by unfold BIGg; omega
  have hCO_U : CO * 15 * (pwN G + 1) ^ 3 ≤ 1680000000 * CO * U := by
    calc CO * 15 * (pwN G + 1) ^ 3 ≤ CO * 15 * (112000000 * S ^ 6) := Nat.mul_le_mul_left _ hpw3
      _ = 1680000000 * CO * S ^ 6 := by ring
      _ ≤ 1680000000 * CO * U := Nat.mul_le_mul_left _ (hSU 6 (by omega))
  have hBF_O_le : pwN G + 2 + CO * 15 * (pwN G + 1) ^ 3 ≤ G.base + planWork G wa wz c j := by
    rw [hwork_eq]
    have h1 : (480 + 2 + 1680000000 * CO) * U ≤ c * U :=
      Nat.mul_le_mul_right U (by rw [hc]; simp only [mul_assoc]; omega)
    have e : (480 + 2 + 1680000000 * CO) * U = 480 * U + 2 * U + 1680000000 * CO * U := by ring
    rw [e] at h1; omega
  set BF := planFit G wa wz c j with hBF
  have hBF_eq : BF = (G.base + planWork G wa wz c j).size + c * S := rfl
  have hcS : c ≤ c * S := Nat.le_mul_of_pos_right c hS1
  have hfitF : planFit G wa wz cF jF ≤ BF := by
    unfold planFit
    have hw : planWork G wa wz cF jF ≤ planWork G wa wz c j := by
      unfold planWork; rw [← hK_def, ← hS_def]
      calc cF * K ^ 2 * S ^ jF ≤ c * K ^ 2 * S ^ jF := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ ≤ c * K ^ 2 * S ^ j := Nat.mul_le_mul_left _ hSjF
    have hs := size_mono (show G.base + planWork G wa wz cF jF ≤ G.base + planWork G wa wz c j by omega)
    have hcs : cF * S ≤ c * S := Nat.mul_le_mul_right S (by omega)
    rw [hBF_eq, ← hS_def]; omega
  have hfitS : planFit G wa wz cS jS ≤ BF := by
    unfold planFit
    have hw : planWork G wa wz cS jS ≤ planWork G wa wz c j := by
      unfold planWork; rw [← hK_def, ← hS_def]
      calc cS * K ^ 2 * S ^ jS ≤ c * K ^ 2 * S ^ jS := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ ≤ c * K ^ 2 * S ^ j := Nat.mul_le_mul_left _ hSjS
    have hs := size_mono (show G.base + planWork G wa wz cS jS ≤ G.base + planWork G wa wz c j by omega)
    have hcs : cS * S ≤ c * S := Nat.mul_le_mul_right S (by omega)
    rw [hBF_eq, ← hS_def]; omega
  have hCK_le : CK ≤ c * S := by
    have hCK1 : CK ≤ CK * ((CL + 1) * (CAg + 1)) :=
      Nat.le_mul_of_pos_right CK (Nat.mul_pos (by omega) (by omega))
    have hCK_c : CK ≤ c := by rw [hc]; simp only [mul_assoc]; omega
    exact le_trans hCK_c hcS
  have hbody_all := fun hF' aF' h1 a1 h2 a2 h3 a3 h4 a4 =>
    agBody_PT hS hR hA hO hK hRL G wa wz aA aZ aR aT aL aRR aDR aCR BF
      hfitS
      (by rw [hBF_eq]; omega)
      (by
        rw [hBF_eq]
        have h1 := size_mono (show pwN G + 2 ≤ G.base + planWork G wa wz c j by omega)
        omega)
      (by
        rw [hBF_eq]
        have h1 := size_mono hBF_O_le
        omega)
      (by rw [hBF_eq]; have := size_mono hBIGg; omega)
      (by rw [hBF_eq]; omega)
      hF' aF' h1 a1 h2 a2 h3 a3 h4 a4
  set Wb := 200 + planWork G wa wz cS jS + 7 * (encR G).length + CA * (pwN G + 3) + 14 * pwN G +
    CO * 15 * (pwN G + 1) ^ 3 +
    G.D * (60 + (cR + 4) * (pwN G + 1) + 7 * pwN G + CK * (pwN G + (ncodeN G).length + 1)) +
    G.D * (60 + (cR + 4) * (pwN G + 1) + 20 * pwN G + 14 * pwN G + CK * (2 * pwN G + (pcodeN G).length + 1))
  have hpt := phPre_PT hF hL hAg' G wa wz aA aZ aR aT aL aRR aDR aCR BF
    hfitF
    (by rw [hBF_eq]; omega)
    (by
      rw [hBF_eq]
      have h1 : G.prec + G.bB + 1 ≤ 2 * S := by unfold S planSmall; omega
      have h2 : CAg * (G.prec + G.bB + 1) ≤ CAg * (2 * S) := Nat.mul_le_mul_left _ h1
      have h3 : CAg * (2 * S) = (2 * CAg) * S := by ring
      have h4 : (2 * CAg) * S ≤ c * S := Nat.mul_le_mul_right S (by omega)
      omega)
    (by rw [hBF_eq]; omega)
    (by rw [hBF_eq]; have := size_mono (le_trans hBIGp hBIGg); omega)
    (fun hF' aF' h1 a1 h2 a2 h3 a3 h4 a4 =>
      let ⟨Wk, hP, hW⟩ := hbody_all hF' aF' h1 a1 h2 a2 h3 a3 h4 a4
      hP.mono (fun _ h => h) rfl hW le_rfl)
  refine TW5.weaken hpt (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  -- Final work bound
  rw [hwork_eq]
  have w1 : planWork G wa wz cF jF ≤ cF * U := by
    unfold planWork; rw [← hK_def, ← hS_def, hU]
    have e : cF * K ^ 2 * S ^ jF = cF * (K ^ 2 * S ^ jF) := by ring
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSjF)
  have w1s : planWork G wa wz cS jS ≤ cS * U := by
    unfold planWork; rw [← hK_def, ← hS_def, hU]
    have e : cS * K ^ 2 * S ^ jS = cS * (K ^ 2 * S ^ jS) := by ring
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSjS)
  have w2 : 7 * (encGtL G.floorsG).length ≤ 7 * cF * U := by
    have e : 7 * cF * U = 7 * (cF * U) := by ring
    omega
  have w2s : 7 * (encR G).length ≤ 7 * cS * U := by
    have e : 7 * cS * U = 7 * (cS * U) := by ring
    omega
  have w3 : CL * 14 * (pwN G + 1) ^ 2 ≤ 3300000 * CL * U :=
    le_trans hCL_nc (Nat.mul_le_mul_left _ (hSU 4 (by omega)))
  have w4 : 7 * (encGtL (ncodeN G)).length ≤ 70000000 * CL * U := by
    rw [encGtL_length]
    have h1 : (ncodeN G).length ≤ 3300000 * CL * U := le_trans hnc_S4 (Nat.mul_le_mul_left _ (hSU 4 (by omega)))
    have e : 21 * (3300000 * CL * U) = 69300000 * CL * U := by ring
    have h2 : 69300000 * CL * U ≤ 70000000 * CL * U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    omega
  have w5 : CAg * (G.prec + G.bB + 1) ^ 4 ≤ 16 * CAg * U := by
    have hpb : G.prec + G.bB + 1 ≤ 2 * S := by unfold S planSmall; omega
    calc CAg * (G.prec + G.bB + 1) ^ 4 ≤ CAg * (2 * S) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpb 4)
      _ = 16 * CAg * S ^ 4 := by ring
      _ ≤ 16 * CAg * U := Nat.mul_le_mul_left _ (hSU 4 (by omega))
  have w6 : 7 * (angN G).length ≤ 112 * CAg * U := by
    have h1 : (angN G).length ≤ 16 * CAg * U := le_trans hang (Nat.mul_le_mul_left _ (hSU 4 (by omega)))
    have e : 7 * (16 * CAg * U) = 112 * CAg * U := by ring
    omega
  have w7 : CL * (2 + (angN G).length + 1) * (pwN G + 1) ^ 2 ≤ 4700000 * CL * (CAg + 1) * U :=
    le_trans hCL_pc (Nat.mul_le_mul_left _ (hSU 8 (by omega)))
  have w8 : 7 * (encGtL (pcodeN G)).length ≤ 100000000 * CL * (CAg + 1) * U := by
    rw [encGtL_length]
    have e : 21 * (4700000 * CL * (CAg + 1) * U) = 98700000 * CL * (CAg + 1) * U := by ring
    have h2 : 98700000 * CL * (CAg + 1) * U ≤ 100000000 * CL * (CAg + 1) * U :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
    omega
  have w9 : CA * (pwN G + 3) ≤ 483 * CA * U := by
    have h1 : pwN G + 3 ≤ 483 * U := by omega
    calc CA * (pwN G + 3) ≤ CA * (483 * U) := Nat.mul_le_mul_left _ h1
      _ = 483 * CA * U := by ring
  have wD_pw : G.D * (pwN G + 1) ≤ 481 * U := by
    calc G.D * (pwN G + 1) ≤ (K * S) * (481 * S ^ 2) := Nat.mul_le_mul hD hpw1
      _ = 481 * (K * S ^ 3) := by ring
      _ ≤ 481 * U := Nat.mul_le_mul_left _ (hKSU 3 (by omega))
  have wD_cR : G.D * ((cR + 4) * (pwN G + 1)) ≤ 481 * (cR + 4) * U := by
    calc G.D * ((cR + 4) * (pwN G + 1)) = (cR + 4) * (G.D * (pwN G + 1)) := by ring
      _ ≤ (cR + 4) * (481 * U) := Nat.mul_le_mul_left _ wD_pw
      _ = 481 * (cR + 4) * U := by ring
  have wD_CK1 : G.D * (CK * (pwN G + (ncodeN G).length + 1)) ≤ 3400000 * CK * (CL + 1) * (CAg + 1) * U := by
    have h1 : pwN G + (ncodeN G).length + 1 ≤ 3400000 * (CL + 1) * S ^ 4 := by
      have hpw4 : pwN G + 1 ≤ 481 * S ^ 4 := le_trans hpw1 (Nat.mul_le_mul_left _ (pow_le_pow_of_ge hS1 (by omega)))
      have e : 3400000 * (CL + 1) * S ^ 4 = 3400000 * CL * S ^ 4 + 3400000 * S ^ 4 := by ring
      have : 3300000 * CL * S ^ 4 ≤ 3400000 * CL * S ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
      omega
    have h2 : 3400000 * (CL + 1) ≤ 3400000 * (CL + 1) * (CAg + 1) := Nat.le_mul_of_pos_right _ (by omega)
    calc G.D * (CK * (pwN G + (ncodeN G).length + 1))
        ≤ (K * S) * (CK * (3400000 * (CL + 1) * S ^ 4)) := Nat.mul_le_mul hD (Nat.mul_le_mul_left CK h1)
      _ = 3400000 * (CL + 1) * CK * (K * S ^ 5) := by ring
      _ ≤ 3400000 * (CL + 1) * (CAg + 1) * CK * U :=
          Nat.mul_le_mul (Nat.mul_le_mul_right CK h2) (hKSU 5 (by omega))
      _ = 3400000 * CK * (CL + 1) * (CAg + 1) * U := by ring
  have wD_CK2 : G.D * (CK * (2 * pwN G + (pcodeN G).length + 1)) ≤ 4800000 * CK * (CL + 1) * (CAg + 1) * U := by
    have h1 : 2 * pwN G + (pcodeN G).length + 1 ≤ 4800000 * (CL + 1) * (CAg + 1) * S ^ 8 := by
      have hpw8 : 2 * pwN G + 1 ≤ 961 * S ^ 8 := by
        have : S ^ 2 ≤ S ^ 8 := pow_le_pow_of_ge hS1 (by omega)
        have : 1 ≤ S ^ 8 := Nat.one_le_pow 8 S hS1
        omega
      have hpc' : 4700000 * CL * (CAg + 1) * S ^ 8 ≤ 4700000 * (CL + 1) * (CAg + 1) * S ^ 8 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      have h1' : 961 * S ^ 8 ≤ 100000 * (CL + 1) * (CAg + 1) * S ^ 8 := by
        have hpos : 1 ≤ (CL + 1) * (CAg + 1) := Nat.mul_pos (by omega) (by omega)
        have h961 : 961 ≤ 100000 * ((CL + 1) * (CAg + 1)) := by omega
        have e : 100000 * (CL + 1) * (CAg + 1) = 100000 * ((CL + 1) * (CAg + 1)) := by ring
        rw [e]; exact Nat.mul_le_mul_right _ h961
      have e : 4800000 * (CL + 1) * (CAg + 1) * S ^ 8 =
          4700000 * (CL + 1) * (CAg + 1) * S ^ 8 + 100000 * (CL + 1) * (CAg + 1) * S ^ 8 := by ring
      omega
    calc G.D * (CK * (2 * pwN G + (pcodeN G).length + 1))
        ≤ (K * S) * (CK * (4800000 * (CL + 1) * (CAg + 1) * S ^ 8)) :=
          Nat.mul_le_mul hD (Nat.mul_le_mul_left CK h1)
      _ = 4800000 * CK * (CL + 1) * (CAg + 1) * (K * S ^ 9) := by ring
      _ ≤ 4800000 * CK * (CL + 1) * (CAg + 1) * U := Nat.mul_le_mul_left _ (hKSU 9 (by omega))
  have wD_1 : G.D * (60 + (cR + 4) * (pwN G + 1) + 7 * pwN G + CK * (pwN G + (ncodeN G).length + 1)) ≤
      (60 + 481 * (cR + 4) + 3367 + 3400000 * CK * (CL + 1) * (CAg + 1)) * U := by
    have hD_U : G.D ≤ U := le_trans hD (by simpa using hKSU 1 (by omega))
    have e : G.D * (60 + (cR + 4) * (pwN G + 1) + 7 * pwN G + CK * (pwN G + (ncodeN G).length + 1)) =
        60 * G.D + G.D * ((cR + 4) * (pwN G + 1)) + 7 * (G.D * pwN G) + G.D * (CK * (pwN G + (ncodeN G).length + 1)) := by
      ring
    rw [e]
    have hDp : G.D * pwN G ≤ 481 * U := le_trans (Nat.mul_le_mul_left G.D (by omega : pwN G ≤ pwN G + 1)) wD_pw
    have e2 : (60 + 481 * (cR + 4) + 3367 + 3400000 * CK * (CL + 1) * (CAg + 1)) * U =
        60 * U + 481 * (cR + 4) * U + 7 * (481 * U) + 3400000 * CK * (CL + 1) * (CAg + 1) * U := by ring
    rw [e2]; omega
  have wD_2 : G.D * (60 + (cR + 4) * (pwN G + 1) + 20 * pwN G + 14 * pwN G + CK * (2 * pwN G + (pcodeN G).length + 1)) ≤
      (60 + 481 * (cR + 4) + 16354 + 4800000 * CK * (CL + 1) * (CAg + 1)) * U := by
    have hD_U : G.D ≤ U := le_trans hD (by simpa using hKSU 1 (by omega))
    have e : G.D * (60 + (cR + 4) * (pwN G + 1) + 20 * pwN G + 14 * pwN G + CK * (2 * pwN G + (pcodeN G).length + 1)) =
        60 * G.D + G.D * ((cR + 4) * (pwN G + 1)) + 34 * (G.D * pwN G) + G.D * (CK * (2 * pwN G + (pcodeN G).length + 1)) := by
      ring
    rw [e]
    have hDp : G.D * pwN G ≤ 481 * U := le_trans (Nat.mul_le_mul_left G.D (by omega : pwN G ≤ pwN G + 1)) wD_pw
    have e2 : (60 + 481 * (cR + 4) + 16354 + 4800000 * CK * (CL + 1) * (CAg + 1)) * U =
        60 * U + 481 * (cR + 4) * U + 34 * (481 * U) + 4800000 * CK * (CL + 1) * (CAg + 1) * U := by ring
    rw [e2]; omega
  have htot : (400 + 8 * cF + 8 * cS + 128 * CAg + 73300000 * CL + 104700000 * CL * (CAg + 1) +
      483 * CA + 6720 + 1680000000 * CO +
      (60 + 481 * (cR + 4) + 3367 + 3400000 * CK * (CL + 1) * (CAg + 1)) +
      (60 + 481 * (cR + 4) + 16354 + 4800000 * CK * (CL + 1) * (CAg + 1))) * U ≤ c * U :=
    Nat.mul_le_mul_right U (by rw [hc]; simp only [mul_assoc]; omega)
  have etot : (400 + 8 * cF + 8 * cS + 128 * CAg + 73300000 * CL + 104700000 * CL * (CAg + 1) +
      483 * CA + 6720 + 1680000000 * CO +
      (60 + 481 * (cR + 4) + 3367 + 3400000 * CK * (CL + 1) * (CAg + 1)) +
      (60 + 481 * (cR + 4) + 16354 + 4800000 * CK * (CL + 1) * (CAg + 1))) * U =
      200 * U + 200 * U + (cF * U + 7 * cF * U) + (cS * U + 7 * cS * U) +
      (16 * CAg * U + 112 * CAg * U) + (3300000 * CL * U + 70000000 * CL * U) +
      (4700000 * CL * (CAg + 1) * U + 100000000 * CL * (CAg + 1) * U) +
      483 * CA * U + 6720 * U + 1680000000 * CO * U +
      (60 + 481 * (cR + 4) + 3367 + 3400000 * CK * (CL + 1) * (CAg + 1)) * U +
      (60 + 481 * (cR + 4) + 16354 + 4800000 * CK * (CL + 1) * (CAg + 1)) * U := by ring
  rw [etot] at htot
  dsimp only [Wb]
  omega

end W5at

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
