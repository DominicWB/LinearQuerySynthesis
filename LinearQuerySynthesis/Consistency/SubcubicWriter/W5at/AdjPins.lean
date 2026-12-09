import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.Neg

set_option autoImplicit false

/-!
# The pins of the conjugate transpose `ColumnAdjoint.adjPins`

`adjPinsP`: from `[d, base, W, aA]` with `encAP a` at `aA`, the program copies `negE`'s encoding, its
canonical circuit at width `W + 1` (for its length), the source table `0, …, W + 2` (`affine_twin`) and the output word of `negE` (`compLetsOut_twin`) to the heap; then for each entry
`(i, j)` it writes the real word of `(j, i)` widened (`resize_twin`) and the output word of the
negation of `(j, i)`, relocated to its job (`WiredProduct.port`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5at

open IBC IBC.LP SLC TwinRC HornerTwin ColumnWords

/-! ## Pure facts -/

theorem encAP_eq_range {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) :
    encAP P = (List.range d).flatMap fun i => if hi : i < d then (List.range d).flatMap fun j =>
      if hj : j < d then encL (P ⟨i, hi⟩ ⟨j, hj⟩ 0) ++ encL (P ⟨i, hi⟩ ⟨j, hj⟩ 1) else [] else [] := by
  unfold encAP
  rw [finRange_flatMap]
  apply List.flatMap_congr
  intro i _
  split
  · rw [finRange_flatMap]
    apply List.flatMap_congr
    intro j _
    split
    · simp [List.finRange_succ]
    · rfl
  · rfl

theorem adjPins_zero {d : ℕ} (base W : ℕ) (a : ComplexFeedbackInput.ArrayPins d) (i j : Fin d) :
    ColumnAdjoint.adjPins base W a i j 0 = WiredScreen.resize (a j i 0) (W + 1) := rfl

theorem adjPins_one {d : ℕ} (base W : ℕ) (a : ComplexFeedbackInput.ArrayPins d) (i j : Fin d) :
    ColumnAdjoint.adjPins base W a i j 1 =
      (wout (W + 1) 1 (letsProg 1 negE) (letsReg 1 negE 1)).map (WiredProduct.port
        (base + (j.val * d + i.val) * (W + 1 + (wcirc (W + 1) 1 (letsProg 1 negE)).length + 1))
        (W + 1 + (wcirc (W + 1) 1 (letsProg 1 negE)).length)) := by
  unfold ColumnAdjoint.adjPins
  rw [ite_eq_right (by decide), negOp_out, negOp_size]

/-- The output word of `negE`'s circuit is `compLetsOut_twin`'s value at the canonical layout. -/
theorem wout_negE (W : ℕ) : wout W 1 (letsProg 1 negE) (letsReg 1 negE 1) =
    [1].flatMap fun u => (SLC.comp W W (W + 1) (W + 2) (inWords W) 1 (letsProg 1 negE)).2 (letsReg 1 negE u) := by
  simp [wout]

/-! ## The program -/

def apSS1 : List Stp := [.bd .add (.var 2) (.lit 1), .bd .add (.var 4) (.lit 1), .bd .add (.var 4) (.lit 2)]

def apSS2 : List Stp := [.bd .div (.var 10) (.lit 3), .bd .add (.var 4) (.var 13), .bd .add (.var 14) (.lit 1)]

def apSS3 : List Stp := [.bd .mul (.var 26) (.var 0), .bd .add (.var 27) (.var 25), .bd .mul (.var 28) (.lit 2),
  .bd .mul (.var 29) (.var 2), .bd .add (.var 3) (.var 30), .bd .mul (.var 28) (.var 15), .bd .add (.var 1) (.var 32)]

def apSS4 : List Stp := [.bd .add (.var 24) (.var 34), .hg (.var 35), .bd .monus (.var 36) (.var 14),
  .bd .sub (.var 36) (.var 37), .bd .add (.var 33) (.var 38)]

/-- One entry `(i, j)`: the widened real word, then the relocated negation output. -/
def apBody (TR : LProg) : LProg :=
  chain apSS3 (.seq (TR.call 3 34 [.var 31, .var 2, .var 4]) (.loop (.var 4) (chain apSS4 (outsP [.var 39]))))

/-- **The adjoint pins' program.** -/
def adjPinsP (TR TL TA TO : LProg) : LProg :=
  chain apSS1 (matP 7 (shiftP (outsP negEncA) 7 1)
    (matP 10 (shiftP (TL.call 4 10 [.var 4, .lit 1, .var 9, .var 7]) 10 1)
      (chain apSS2 (matP 16 (shiftP (TA.call 3 16 [.lit 0, .lit 1, .var 6]) 16 1)
        (matP 19 (shiftP (outsP [.lit 1]) 19 1)
          (matP 22 (shiftP (TO.call 10 22 [.var 4, .lit 1, .var 6, .var 4, .var 5, .var 9, .var 7, .var 18,
              .var 21, .var 19]) 22 1)
            (.loop (.var 0) (.loop (.var 0) (apBody TR)))))))))

theorem apBody_ws {TR : LProg} (hR : TR.WS 3) : (apBody TR).WS 27 :=
  chain_ws 27 apSS3 _ (by simp [apSS3, cWS, Stp.WS, Atom.WS])
    ⟨callWS hR rfl (by simp [apSS3, Atom.WS]), by simp [apSS3, Atom.WS],
      chain_ws _ apSS4 _ (by simp [apSS3, apSS4, cWS, Stp.WS, Atom.WS])
        (by simp [apSS3, apSS4, outsP, LProg.WS, Atom.WS])⟩

theorem adjPinsP_ws {TR TL TA TO : LProg} (hR : TR.WS 3) (hL : TL.WS 4) (hA : TA.WS 3) (hO : TO.WS 10) :
    (adjPinsP TR TL TA TO).WS 4 :=
  chain_ws 4 apSS1 _ (by simp [apSS1, cWS, Stp.WS, Atom.WS])
    (matP_ws (by simp [apSS1, negEncA, outsP, LProg.WS, Atom.WS])
      (matP_ws (callWS hL rfl (by simp [apSS1, Atom.WS]))
        (chain_ws _ apSS2 _ (by simp [apSS1, apSS2, cWS, Stp.WS, Atom.WS])
          (matP_ws (callWS hA rfl (by simp [apSS1, apSS2, Atom.WS]))
            (matP_ws (by simp [outsP, LProg.WS, Atom.WS])
              (matP_ws (callWS hO rfl (by simp [apSS1, apSS2, Atom.WS]))
                ⟨by simp [Atom.WS], by simp [Atom.WS], by simpa [apSS1, apSS2] using apBody_ws hR⟩))))))

theorem srcTab_one (W : ℕ) : GateTwin.srcTab 1 (inWords W) W (W + 1) =
    (List.range (W + 2)).map fun i => 0 + 1 * i := by
  simpa using srcTab_inWords W 1

/-! ## The pinned twin -/

theorem adjPins_PT {TR TL TA TO : LProg} {cR CL CA CO : ℕ}
    (hR : ∀ (ws : List ℕ) (V a : ℕ), IsTwin TR 3
      (fun xs m => xs = [(a : ℤ), (ws.length : ℤ), (V : ℤ)] ∧ HeapAt m a (encL ws))
      (fun _ _ => encL (WiredScreen.resize ws V)) (fun _ => cR * (V + 1)) (fun _ => cR))
    (hL : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TL 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CL * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CL))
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
    (d base W aA : ℕ) (a : ComplexFeedbackInput.ArrayPins d) (ha : ∀ i j k, (a i j k).length = W)
    (BF : ℕ) (hB1 : cR ≤ BF) (hB2 : CL ≤ BF) (hB3 : 6 ≤ BF)
    (hB4 : (base + (d * d + 1) * (W + 1 + (wcirc (W + 1) 1 (letsProg 1 negE)).length + 1) +
      2 * d * d * (W + 1) + (W + 3) + CO * 15 * (W + 2) ^ 3).size + CO + CA ≤ BF) :
    ∃ Wk, PT (adjPinsP TR TL TA TO) 4 [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ)] (fun m => HeapAt m aA (encAP a))
        (encAP (ColumnAdjoint.adjPins base W a)) Wk BF ∧
      Wk ≤ 300 + CL * 14 * (W + 2) ^ 2 + 21 * (wcirc (W + 1) 1 (letsProg 1 negE)).length + CA * (W + 4) +
        7 * (W + 3) + CO * 15 * (W + 2) ^ 3 + 7 * (W + 1) +
        d * (4 + d * (30 + cR * (W + 2) + (W + 1) * 20)) := by
  set W1 := W + 1 with hW1
  set ncode := wcirc W1 1 (letsProg 1 negE) with hncode
  set nc := ncode.length with hnc
  set nsize := W1 + nc + 1 with hnsize
  set top := W1 + nc with htop
  set BIG := base + (d * d + 1) * nsize + 2 * d * d * W1 + (W + 3) + CO * 15 * (W + 2) ^ 3 with hBIG
  have hbigN : ∀ (v : ℕ) (Z : ℕ), v ≤ BIG → BF ≤ Z → ((v : ℤ)).natAbs < 2 ^ Z :=
    fun v Z hv hZ => natAbs_lt_of_size (by positivity) (by exact_mod_cast hv) (by omega)
  have hncL : ((encGtL ncode).length : ℤ) / 3 = (nc : ℤ) := by rw [encGtL_length]; push_cast; omega
  have hP0 : HMP (fun m => HeapAt m aA (encAP a)) := hmp_heapAt _ _
  have hBF2 : 2 ≤ BF := by omega
  have hnsB : nsize ≤ (d * d + 1) * nsize := Nat.le_mul_of_pos_left _ (by omega)
  set enc := TwinLX.encLEs (negE.map Refined.LX.LE.e) with henc
  have hencL : enc.length = 12 := negEnc_length
  set src := (List.range (W1 + 2)).map fun i => 0 + 1 * i with hsrcD
  set nref := wout W1 1 (letsProg 1 negE) (letsReg 1 negE 1) with hnref
  have hnrefL : nref.length = W1 := wout_length _ _ _ _
  set Pf : ℕ → ℕ → ℕ → ℕ → ℕ → Mem → Prop := fun a1 a2 a3 a4 a5 m =>
    ((((HeapAt m aA (encAP a) ∧ HeapAt m a1 enc) ∧ HeapAt m a2 (encGtL ncode)) ∧ HeapAt m a3 (encL src)) ∧
      HeapAt m a4 (encL [1])) ∧ HeapAt m a5 (encL nref) with hPf
  have hPfH : ∀ a1 a2 a3 a4 a5, HMP (Pf a1 a2 a3 a4 a5) := fun a1 a2 a3 a4 a5 =>
    hmp_and (hmp_and (hmp_and (hmp_and (hmp_and hP0 (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _))
      (hmp_heapAt _ _)) (hmp_heapAt _ _)
  set X25 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℤ := fun h1 a1 h2 a2 h3 a3 h4 a4 h5 a5 =>
    [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((W1 + 1 : ℕ) : ℤ), ((W1 + 2 : ℕ) : ℤ),
      (enc.length : ℤ), (h1 : ℤ), (a1 : ℤ), ((encGtL ncode).length : ℤ), (h2 : ℤ), (a2 : ℤ), (nc : ℤ),
      ((top : ℕ) : ℤ), ((nsize : ℕ) : ℤ), ((encL src).length : ℤ), (h3 : ℤ), (a3 : ℤ), ((encL [1]).length : ℤ),
      (h4 : ℤ), (a4 : ℤ), ((encL nref).length : ℤ), (h5 : ℤ), (a5 : ℤ)] with hX25
  -- one entry (i, j)
  have hentry : ∀ h1 a1 h2 a2 h3 a3 h4 a4 h5 a5 i j : ℕ, (hi : i < d) → (hj : j < d) →
      PT (apBody TR) (26 + 1) (X25 h1 a1 h2 a2 h3 a3 h4 a4 h5 a5 ++ [(i : ℤ)] ++ [(j : ℤ)])
        (Pf a1 a2 a3 a4 a5)
        (encL (ColumnAdjoint.adjPins base W a ⟨i, hi⟩ ⟨j, hj⟩ 0) ++
          encL (ColumnAdjoint.adjPins base W a ⟨i, hi⟩ ⟨j, hj⟩ 1))
        (7 + (cR * (W1 + 1) + (2 + W1 * ((6 + 2) + 2)))) BF := by
    intro h1 a1 h2 a2 h3 a3 h4 a4 h5 a5 i j hi hj
    set e := j * d + i with he
    have hed : e < d * d := by
      have : j * d + i < (j + 1) * d := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hj)
    set b := base + e * nsize with hb
    set X34 : List ℤ := X25 h1 a1 h2 a2 h3 a3 h4 a4 h5 a5 ++ [(i : ℤ)] ++ [(j : ℤ)] ++
      [((j * d : ℕ) : ℤ), ((e : ℕ) : ℤ), ((e * 2 : ℕ) : ℤ), ((e * 2 * W : ℕ) : ℤ), ((aA + e * 2 * W : ℕ) : ℤ),
        ((e * nsize : ℕ) : ℤ), ((b : ℕ) : ℤ)] with hX34
    have hword : ∀ m', HeapAt m' aA (encAP a) → HeapAt m' (aA + e * 2 * W) (encL (a ⟨j, hj⟩ ⟨i, hi⟩ 0)) := by
      intro m' h
      have := heapAt_encAP a ha h ⟨j, hj⟩ ⟨i, hi⟩ 0
      simpa [he] using this
    have hrs : PT (TR.call 3 34 [.var 31, .var 2, .var 4]) 34 X34 (Pf a1 a2 a3 a4 a5)
        (encL (ColumnAdjoint.adjPins base W a ⟨i, hi⟩ ⟨j, hj⟩ 0)) (cR * (W1 + 1)) BF :=
      PT.call (hR (a ⟨j, hj⟩ ⟨i, hi⟩ 0) W1 (aA + e * 2 * W)) _ rfl (by simp [Atom.WS])
        (fun m' hm' => ⟨by simp [argVals, Atom.ev, hX34, hX25, ha], hword m' hm'.1.1.1.1.1⟩) _
        (fun _ _ => by rw [adjPins_zero]) _ BF le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
    -- one cell of the negation output word
    have hcell : ∀ t, t < W1 → PT (chain apSS4 (outsP [.var 39])) (34 + 1) (X34 ++ [(t : ℤ)]) (Pf a1 a2 a3 a4 a5)
        [((b + min (nref.getD t 0) top : ℕ) : ℤ)] (6 + 2) BF := by
      intro t ht
      set cell := nref.getD t 0 with hcellD
      have hread : ∀ m', Pf a1 a2 a3 a4 a5 m' → m'.heap.getD (a5 + t) 0 = (cell : ℤ) := by
        intro m' hm'
        rw [hm'.2.2 t (by simp [encL, hnrefL, ht]), TW5.encL_getD]
      have hout : PT (outsP [.var 39]) (35 + apSS4.length)
          (X34 ++ [(t : ℤ)] ++ [((a5 + t : ℕ) : ℤ), (cell : ℤ), ((cell - top : ℕ) : ℤ), ((min cell top : ℕ) : ℤ),
            ((b + min cell top : ℕ) : ℤ)]) (Pf a1 a2 a3 a4 a5) [((b + min cell top : ℕ) : ℤ)] (2 * 1) BF :=
        PT.outs _ (by simp [apSS4, Atom.WS]) BF (by simp [Atom.lmax]) _
          (by simp [Atom.ev, hX34, hX25])
      refine (PT.chain hout (by simp [apSS4, cWS, Stp.WS, Atom.WS]) (fun m' hm' => ?_)
        (fun Z m' hm' hZ hE hM => ?_)).mono (fun _ h => h) rfl (by simp [cCost, apSS4, Stp.cost]) le_rfl
      · simp only [cEnv, apSS4, Stp.val, Atom.ev, Op.app, hX34, hX25, List.getD_cons_succ, List.getD_cons_zero,
          List.cons_append, List.nil_append]
        rw [show ((a5 : ℤ) + (t : ℤ)).toNat = a5 + t by omega, hread m' hm', monus_cast, sub_monus_cast]
        push_cast; rfl
      · have hH := hm'.2
        have hlt : a5 + t < m'.heap.length := TW5.heapAt_lt hH (by simp [encL, hnrefL, ht])
        have hcz : ((cell : ℕ) : ℤ).natAbs < 2 ^ Z := by
          rw [← hread m' hm']; exact getD_lt_of hM.2.1 _
        simp only [cOK, apSS4, Stp.OK, Stp.val, Atom.ev, Op.app, hX34, hX25, List.getD_cons_succ,
          List.getD_cons_zero, List.cons_append, List.nil_append, and_true]
        rw [show ((a5 : ℤ) + (t : ℤ)).toNat = a5 + t by omega, hread m' hm', monus_cast, sub_monus_cast]
        have hbt : b + top ≤ BIG := by
          have : e * nsize + nsize ≤ (d * d + 1) * nsize := by nlinarith
          omega
        refine ⟨?_, hlt, ?_, hbigN _ Z (by have := min_le_right cell top; omega) hZ, ?_⟩
        · have h' := hM.2.2.2
          have : ((a5 : ℤ) + (t : ℤ)) = ((a5 + t : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.natAbs_natCast]; omega
        · rw [Int.natAbs_natCast]; rw [Int.natAbs_natCast] at hcz; omega
        · have : ((b : ℤ) + ((min cell top : ℕ) : ℤ)) = ((b + min cell top : ℕ) : ℤ) := by push_cast; ring
          rw [this]; exact hbigN _ Z (by have := min_le_right cell top; omega) hZ
    have hcells : PT (.loop (.var 4) (chain apSS4 (outsP [.var 39]))) 34 X34 (Pf a1 a2 a3 a4 a5)
        (encL (ColumnAdjoint.adjPins base W a ⟨i, hi⟩ ⟨j, hj⟩ 1)) (2 + W1 * ((6 + 2) + 2)) BF := by
      refine (PT.loop (hPfH a1 a2 a3 a4 a5) W1 (.var 4) (by simp [Atom.WS]) rfl (by simp [hX34, hX25])
        (by simp [hX34, hX25, Atom.ev]) ?_ _ _ BF (fun t ht => hcell t ht)).mono (fun _ h => h) ?_ le_rfl le_rfl
      · exact chain_ws _ apSS4 _ (by simp [apSS4, cWS, Stp.WS, Atom.WS]) (by simp [apSS4, outsP, LProg.WS, Atom.WS])
      · have := flatMap_range_map nref (fun x => b + min x top)
        rw [hnrefL] at this
        rw [adjPins_one]; exact this
    have hseq := PT.seqB (hPfH a1 a2 a3 a4 a5) hrs hcells
    refine (PT.chain (X' := X34) hseq (by simp [apSS3, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
      (fun Z m' hm' hZ _ hM => ?_)).mono (fun _ h => h) rfl ?_ le_rfl
    · simp [cEnv, apSS3, Stp.val, Atom.ev, Op.app, hX34, hX25, he, hb]
    · have hH := hword m' hm'.1.1.1.1.1
      have hl1 : aA + e * 2 * W ≤ m'.heap.length := le_trans (Nat.le_add_right _ _) hH.1
      have hhl := hM.2.2.2
      have h2d : 2 * d * d ≤ 2 * d * d * W1 := Nat.le_mul_of_pos_right _ (by omega)
      have hmd : e * 2 + 1 ≤ 2 * d * d := by
        have : e * 2 + 1 ≤ (d * d) * 2 := by omega
        linarith
      have hmW : e * 2 * W ≤ 2 * d * d * W1 := by
        calc e * 2 * W ≤ (2 * d * d) * W1 := Nat.mul_le_mul (by omega) (by omega)
          _ = 2 * d * d * W1 := by ring
      have hjd : j * d ≤ e := by omega
      have hmn : e * nsize ≤ (d * d + 1) * nsize := Nat.mul_le_mul_right _ (by omega)
      simp only [cOK, apSS3, Stp.OK, Stp.val, Atom.ev, Op.app, hX25, List.getD_cons_succ,
        List.getD_cons_zero, List.cons_append, List.nil_append, and_true]
      refine ⟨hbigN (j * d) Z (by omega) hZ, hbigN e Z (by omega) hZ,
        hbigN (e * 2) Z (by omega) hZ, hbigN (e * 2 * W) Z (by omega) hZ, ?_,
        hbigN (e * nsize) Z (by omega) hZ, hbigN (base + e * nsize) Z (by omega) hZ⟩
      · have h' : ((aA : ℤ) + ((e * 2 * W : ℕ) : ℤ)) = ((aA + e * 2 * W : ℕ) : ℤ) := by push_cast; ring
        have : ((aA : ℤ) + ((e * 2 * W : ℕ) : ℤ)).natAbs < 2 ^ Z := by
          rw [h', Int.natAbs_natCast]; omega
        simpa [he] using this
    · simp [cCost, apSS3, Stp.cost]
  have hrow : ∀ h1 a1 h2 a2 h3 a3 h4 a4 h5 a5 i : ℕ, (hi : i < d) →
      PT (.loop (.var 0) (apBody TR)) 26 (X25 h1 a1 h2 a2 h3 a3 h4 a4 h5 a5 ++ [(i : ℤ)]) (Pf a1 a2 a3 a4 a5)
        ((List.range d).flatMap fun j => if hj : j < d then
          encL (ColumnAdjoint.adjPins base W a ⟨i, hi⟩ ⟨j, hj⟩ 0) ++
            encL (ColumnAdjoint.adjPins base W a ⟨i, hi⟩ ⟨j, hj⟩ 1) else [])
        (2 + d * ((7 + (cR * (W1 + 1) + (2 + W1 * ((6 + 2) + 2)))) + 2)) BF := by
    intro h1 a1 h2 a2 h3 a3 h4 a4 h5 a5 i hi
    exact PT.loop (hPfH a1 a2 a3 a4 a5) d (.var 0) (by simp [Atom.WS]) rfl (by simp [hX25])
      (by simp [hX25, Atom.ev]) (apBody_ws (hR [] 0 0).ws) _ _ BF
      (fun j hj => (hentry h1 a1 h2 a2 h3 a3 h4 a4 h5 a5 i j hi hj).mono (fun _ h => h)
        (by rw [dite_eq_left hj]) le_rfl le_rfl)
  have hall : ∀ h1 a1 h2 a2 h3 a3 h4 a4 h5 a5 : ℕ,
      PT (.loop (.var 0) (.loop (.var 0) (apBody TR))) 25 (X25 h1 a1 h2 a2 h3 a3 h4 a4 h5 a5) (Pf a1 a2 a3 a4 a5)
        (encAP (ColumnAdjoint.adjPins base W a))
        (2 + d * ((2 + d * ((7 + (cR * (W1 + 1) + (2 + W1 * ((6 + 2) + 2)))) + 2)) + 2)) BF := by
    intro h1 a1 h2 a2 h3 a3 h4 a4 h5 a5
    refine (PT.loop (hPfH a1 a2 a3 a4 a5) d (.var 0) (by simp [Atom.WS]) rfl (by simp [hX25])
      (by simp [hX25, Atom.ev])
      (show LProg.WS 26 (.loop (.var 0) (apBody TR)) from ⟨by simp [Atom.WS], apBody_ws (hR [] 0 0).ws⟩)
      (fun i => if hi : i < d then (List.range d).flatMap fun j => if hj : j < d then
          encL (ColumnAdjoint.adjPins base W a ⟨i, hi⟩ ⟨j, hj⟩ 0) ++
            encL (ColumnAdjoint.adjPins base W a ⟨i, hi⟩ ⟨j, hj⟩ 1) else [] else []) _ BF
      (fun i hi => (hrow h1 a1 h2 a2 h3 a3 h4 a4 h5 a5 i hi).mono (fun _ h => h) (by rw [dite_eq_left hi]) le_rfl
        le_rfl)).mono (fun _ h => h) (encAP_eq_range _).symm le_rfl le_rfl
  have hout : ∀ h1 a1 h2 a2 h3 a3 h4 a4 : ℕ,
      PT (TO.call 10 22 [.var 4, .lit 1, .var 6, .var 4, .var 5, .var 9, .var 7, .var 18, .var 21, .var 19]) 22
        [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((W1 + 1 : ℕ) : ℤ), ((W1 + 2 : ℕ) : ℤ),
          (enc.length : ℤ), (h1 : ℤ), (a1 : ℤ), ((encGtL ncode).length : ℤ), (h2 : ℤ), (a2 : ℤ), (nc : ℤ),
          ((top : ℕ) : ℤ), ((nsize : ℕ) : ℤ), ((encL src).length : ℤ), (h3 : ℤ), (a3 : ℤ),
          ((encL [1]).length : ℤ), (h4 : ℤ), (a4 : ℤ)]
        (fun m => (((HeapAt m aA (encAP a) ∧ HeapAt m a1 enc) ∧ HeapAt m a2 (encGtL ncode)) ∧
          HeapAt m a3 (encL src)) ∧ HeapAt m a4 (encL [1]))
        (encL nref) (CO * (1 + enc.length + [1].length + 1) * (W1 + 1) ^ 3) BF := by
    intro h1 a1 h2 a2 h3 a3 h4 a4
    refine PT.call (hO W1 1 (W1 + 2) W1 (W1 + 1) (inWords W1) negE [1] a1 a3 a4) _ rfl (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, encL, henc], hm.1.1.1.2, by rw [srcTab_one]; exact hm.1.2, hm.2,
        negE_ok, by omega, fun i hi => by simp [inWords], by simp [negE]⟩) _
      (fun _ _ => by rw [hnref, wout_negE]) _ BF le_rfl ?_
    have hle : W1 + 2 + CO * (1 + 12 + 1 + 1) * (W1 + 1) ^ 3 ≤ BIG := by
      have e : CO * (1 + 12 + 1 + 1) * (W1 + 1) ^ 3 = CO * 15 * (W + 2) ^ 3 := by
        show CO * (1 + 12 + 1 + 1) * (W + 1 + 1) ^ 3 = CO * 15 * (W + 2) ^ 3; ring
      omega
    have key := size_mono hle
    norm_num [TW5.argsLmax, Atom.lmax, negEnc_length] at key ⊢; omega
  have hlet5 := fun h1 a1 h2 a2 h3 a3 h4 a4 => PT.letB (hmp_and (hmp_and (hmp_and (hmp_and hP0
    (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hout h1 a1 h2 a2 h3 a3 h4 a4)
    (fun h5 a5 => hall h1 a1 h2 a2 h3 a3 h4 a4 h5 a5)
  have hus : ∀ h1 a1 h2 a2 h3 a3 : ℕ, PT (outsP [.lit 1]) 19
      [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((W1 + 1 : ℕ) : ℤ), ((W1 + 2 : ℕ) : ℤ),
        (enc.length : ℤ), (h1 : ℤ), (a1 : ℤ), ((encGtL ncode).length : ℤ), (h2 : ℤ), (a2 : ℤ), (nc : ℤ),
        ((top : ℕ) : ℤ), ((nsize : ℕ) : ℤ), ((encL src).length : ℤ), (h3 : ℤ), (a3 : ℤ)]
      (fun m => ((HeapAt m aA (encAP a) ∧ HeapAt m a1 enc) ∧ HeapAt m a2 (encGtL ncode)) ∧
        HeapAt m a3 (encL src)) (encL [1]) (2 * 1) BF := fun h1 a1 h2 a2 h3 a3 =>
    PT.outs _ (by simp [Atom.WS]) BF (by simp [Atom.lmax]; omega) _ (by simp [Atom.ev, encL])
  have hlet4 := fun h1 a1 h2 a2 h3 a3 => PT.letB (hmp_and (hmp_and (hmp_and hP0
    (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hmp_heapAt _ _)) (hus h1 a1 h2 a2 h3 a3)
    (fun h4 a4 => hlet5 h1 a1 h2 a2 h3 a3 h4 a4)
  have hsrc : ∀ h1 a1 h2 a2 : ℕ, PT (TA.call 3 16 [.lit 0, .lit 1, .var 6]) 16
      [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((W1 + 1 : ℕ) : ℤ), ((W1 + 2 : ℕ) : ℤ),
        (enc.length : ℤ), (h1 : ℤ), (a1 : ℤ), ((encGtL ncode).length : ℤ), (h2 : ℤ), (a2 : ℤ), (nc : ℤ),
        ((top : ℕ) : ℤ), ((nsize : ℕ) : ℤ)]
      (fun m => (HeapAt m aA (encAP a) ∧ HeapAt m a1 enc) ∧ HeapAt m a2 (encGtL ncode)) (encL src)
      (CA * (W1 + 2 + 1)) BF := by
    intro h1 a1 h2 a2
    refine PT.call (hA 0 1 (W1 + 2)) _ rfl (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev]) _
      (fun _ _ => rfl) _ BF le_rfl ?_
    have hle : W1 + 2 ≤ BIG := by omega
    have := size_mono hle
    simp [TW5.argsLmax, Atom.lmax]; omega
  have hlet3 := fun h1 a1 h2 a2 => PT.letB (hmp_and (hmp_and hP0 (hmp_heapAt _ _)) (hmp_heapAt _ _))
    (hsrc h1 a1 h2 a2) (fun h3 a3 => hlet4 h1 a1 h2 a2 h3 a3)
  have hss2 := fun h1 a1 h2 a2 : ℕ => PT.chain (k := 13) (ss := apSS2)
    (X := [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((W1 + 1 : ℕ) : ℤ), ((W1 + 2 : ℕ) : ℤ),
        (enc.length : ℤ), (h1 : ℤ), (a1 : ℤ), ((encGtL ncode).length : ℤ), (h2 : ℤ), (a2 : ℤ)])
    (hlet3 h1 a1 h2 a2) (by simp [apSS2, cWS, Stp.WS, Atom.WS])
    (fun _ _ => by simp [cEnv, apSS2, Stp.val, Atom.ev, Op.app, hncL, htop, hnsize])
    (fun Z m' _ hZ _ _ => by
      simp only [cOK, apSS2, Stp.OK, Stp.val, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero,
        List.cons_append, List.nil_append, and_true, hncL]
      exact ⟨hbigN nc Z (by omega) hZ, hbigN (W1 + nc) Z (by omega) hZ, hbigN (W1 + nc + 1) Z (by omega) hZ⟩)
  have hcode : ∀ h1 a1 : ℕ, PT (TL.call 4 10 [.var 4, .lit 1, .var 9, .var 7]) 10
      [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((W1 + 1 : ℕ) : ℤ), ((W1 + 2 : ℕ) : ℤ),
        (enc.length : ℤ), (h1 : ℤ), (a1 : ℤ)]
      (fun m' => HeapAt m' aA (encAP a) ∧ HeapAt m' a1 enc) (encGtL ncode)
      (CL * (1 + enc.length + 1) * (W1 + 1) ^ 2) BF := fun h1 a1 =>
    PT.call (hL W1 1 negE a1) _ rfl (by simp [Atom.WS])
      (fun m' hm' => ⟨by simp [argVals, Atom.ev, henc], hm'.2, negE_ok, by omega⟩) _ (fun _ _ => rfl) _ BF
      le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
  have hlet2 := fun h1 a1 => PT.letB (hmp_and hP0 (hmp_heapAt _ _)) (hcode h1 a1) (fun h2 a2 => hss2 h1 a1 h2 a2)
  have houts : PT (outsP negEncA) 7
      [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((W1 + 1 : ℕ) : ℤ), ((W1 + 2 : ℕ) : ℤ)]
      (fun m => HeapAt m aA (encAP a)) enc (2 * negEncA.length) BF :=
    PT.outs negEncA (by simp [negEncA, Atom.WS]) BF (by simp [negEncA, Atom.lmax]; omega) enc
      (negEnc_eq _)
  have hlet1 := PT.letB hP0 houts hlet2
  have htop' := PT.chain (k := 4) (X := [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ)])
    (X' := [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((W1 + 1 : ℕ) : ℤ), ((W1 + 2 : ℕ) : ℤ)])
    (ss := apSS1) hlet1
    (by simp [apSS1, cWS, Stp.WS, Atom.WS]) (fun _ _ => by simp [cEnv, apSS1, Stp.val, Atom.ev, Op.app, hW1])
    (fun Z m' _ hZ _ _ => by
      simp only [cOK, apSS1, Stp.OK, Stp.val, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero,
        List.cons_append, List.nil_append, and_true]
      exact ⟨hbigN (W + 1) Z (by omega) hZ, hbigN (W + 1 + 1) Z (by omega) hZ, hbigN (W + 1 + 2) Z (by omega) hZ⟩)
  refine ⟨_, htop', ?_⟩
  have h3 : (encGtL ncode).length = 3 * nc := encGtL_length _
  have hsrcL : src.length = W1 + 2 := by rw [hsrcD, List.length_map, List.length_range]
  simp only [cCost, apSS1, apSS2, Stp.cost, hencL, negEncA, List.length_cons, List.length_nil, h3, encL,
    List.length_map, hsrcL, hnrefL]
  have e1 : W1 + 1 = W + 2 := by omega
  rw [e1]
  have : d * ((2 + d * ((7 + (cR * (W + 2) + (2 + W1 * ((6 + 2) + 2)))) + 2)) + 2) ≤
      d * (4 + d * (30 + cR * (W + 2) + W1 * 20)) :=
    Nat.mul_le_mul_left _ (by
      have : d * ((7 + (cR * (W + 2) + (2 + W1 * ((6 + 2) + 2)))) + 2) ≤ d * (30 + cR * (W + 2) + W1 * 20) :=
        Nat.mul_le_mul_left _ (by omega)
      omega)
  have e2 : CL * (1 + 12 + 1) * (W + 2) ^ 2 = CL * 14 * (W + 2) ^ 2 := by ring
  have e3 : CO * (1 + 12 + 1 + 1) * (W + 2) ^ 3 = CO * 15 * (W + 2) ^ 3 := by ring
  have e4 : CA * (W1 + 2 + 1) = CA * (W + 4) := by rw [hW1]
  rw [e2, e3, e4]
  omega

end W5at

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5at

open IBC IBC.LP SLC TwinRC HornerTwin ColumnWords

/--  **B4: the pins of the conjugate transpose**. -/
theorem adjPins_twin_of (hRS : RowResize) : ∃ (T : LProg) (c j : ℕ), ∀ (d base W aA : ℕ)
    (a : ComplexFeedbackInput.ArrayPins d),
    IsTwin T 4 (fun xs m => xs = [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ)] ∧ HeapAt m aA (encAP a) ∧
        ∀ i j k, (a i j k).length = W)
      (fun _ _ => encAP (ColumnAdjoint.adjPins base W a))
      (fun _ => c * (d + 1) ^ 2 * (W + 1) ^ j)
      (fun _ => (base + c * (d + 1) ^ 2 * (W + 1) ^ j).size + c) := by
  obtain ⟨TR, cR, hR⟩ := hRS
  obtain ⟨TL, CL, hL⟩ := GateTwin.wcircLets_twin
  obtain ⟨TA, CA, hA⟩ := GateTwin.affine_twin
  obtain ⟨TO, CO, hO⟩ := GateTwin.compLetsOut_twin
  have hws : (adjPinsP TR TL TA TO).WS 4 :=
    adjPinsP_ws (hR [] 0 0).ws (hL 0 0 [] 0).ws (hA 0 0 0).ws (hO 0 0 0 0 0 (fun _ => []) [] [] 0 0 0).ws
  set c := 600 + 1300 * CL + 5 * CA + 121 * CO + 2 * cR with hc
  refine ⟨adjPinsP TR TL TA TO, c, 3, fun d base W aA a => ?_⟩
  refine TW5.weaken (twin_of_imp (Q := ∀ i j k, (a i j k).length = W)
    (pre := fun xs m => xs = [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ)] ∧ HeapAt m aA (encAP a)) hws ?_)
    (fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  intro ha
  set D := (d + 1) ^ 2 with hD
  set V := (W + 1) ^ 2 with hV
  set V3 := (W + 1) ^ 3 with hV3
  set nc := (wcirc (W + 1) 1 (letsProg 1 negE)).length with hnc
  have hV1 : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  have hVV3 : V ≤ V3 := by rw [hV, hV3]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hW1V : W + 1 ≤ V := by rw [hV]; nlinarith
  have hW2sq : (W + 2) ^ 2 ≤ 4 * V := by rw [hV]; nlinarith
  have hW2cu : (W + 2) ^ 3 ≤ 8 * V3 := by
    rw [hV3]
    calc (W + 2) ^ 3 ≤ (2 * (W + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (W + 1) ^ 3 := by ring
  have hddD : d * d + 1 ≤ D := by rw [hD]; nlinarith
  have hdD : d ≤ D := by rw [hD]; nlinarith
  have hnc0 := ncode_le hL (W + 1) (by omega)
  have hnc1 : nc ≤ 56 * CL * V := by
    have : CL * 14 * (W + 1 + 1) ^ 2 ≤ CL * 14 * (4 * V) := Nat.mul_le_mul_left _ (by simpa using hW2sq)
    have e : CL * 14 * (4 * V) = 56 * CL * V := by ring
    omega
  have hDV : 1 ≤ D * V3 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hcDV : c * D * V3 = c * (D * V3) := by ring
  have up : ∀ x : ℕ, x ≤ V3 → x ≤ D * V3 := fun x hx => le_trans hx (Nat.le_mul_of_pos_left _ (by omega))
  -- the fit width
  have hfit : base + (d * d + 1) * (W + 1 + nc + 1) + 2 * d * d * (W + 1) + (W + 3) + CO * 15 * (W + 2) ^ 3 ≤
      base + c * (D * V3) := by
    have h1 : (d * d + 1) * (W + 1 + nc + 1) ≤ D * ((2 + 56 * CL) * V3) :=
      Nat.mul_le_mul hddD (by nlinarith)
    have h2 : 2 * d * d * (W + 1) ≤ D * (2 * V3) := by
      have : d * d ≤ D := by omega
      calc 2 * d * d * (W + 1) = (d * d) * (2 * (W + 1)) := by ring
        _ ≤ D * (2 * V3) := Nat.mul_le_mul this (by omega)
    have h3 : W + 3 ≤ 3 * (D * V3) := by have := up (W + 1) (by omega); omega
    have h4 : CO * 15 * (W + 2) ^ 3 ≤ 120 * CO * (D * V3) := by
      calc CO * 15 * (W + 2) ^ 3 ≤ CO * 15 * (8 * V3) := Nat.mul_le_mul_left _ hW2cu
        _ = 120 * CO * V3 := by ring
        _ ≤ 120 * CO * (D * V3) := Nat.mul_le_mul_left _ (up V3 le_rfl)
    have e : D * ((2 + 56 * CL) * V3) + D * (2 * V3) = (4 + 56 * CL) * (D * V3) := by ring
    have h5 : (4 + 56 * CL) * (D * V3) + 3 * (D * V3) + 120 * CO * (D * V3) ≤ c * (D * V3) := by
      have e' : (4 + 56 * CL) * (D * V3) + 3 * (D * V3) + 120 * CO * (D * V3) = (7 + 56 * CL + 120 * CO) * (D * V3) := by
        ring
      rw [e']; exact Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Wk, hPT, hWk⟩ := adjPins_PT hR hL hA hO d base W aA a ha ((base + c * D * V3).size + c)
    (by omega) (by omega) (by omega)
    (by rw [← hnc]; have := size_mono (show _ ≤ base + c * D * V3 from hcDV ▸ hfit); omega)
  rw [← hnc] at hWk
  refine TW5.weaken hPT (fun xs m _ h => ⟨h.1, h.2⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => le_rfl)
  -- the work
  have t2 : CL * 14 * (W + 2) ^ 2 ≤ 56 * CL * (D * V3) := by
    calc CL * 14 * (W + 2) ^ 2 ≤ CL * 14 * (4 * V) := Nat.mul_le_mul_left _ hW2sq
      _ = 56 * CL * V := by ring
      _ ≤ 56 * CL * (D * V3) := Nat.mul_le_mul_left _ (up V hVV3)
  have t3 : 21 * nc ≤ 1176 * CL * (D * V3) := by
    calc 21 * nc ≤ 21 * (56 * CL * V) := Nat.mul_le_mul_left _ hnc1
      _ = 1176 * CL * V := by ring
      _ ≤ 1176 * CL * (D * V3) := Nat.mul_le_mul_left _ (up V hVV3)
  have t4 : CA * (W + 4) ≤ 4 * CA * (D * V3) := by
    calc CA * (W + 4) ≤ CA * (4 * (D * V3)) := Nat.mul_le_mul_left _ (by have := up (W + 1) (by omega); omega)
      _ = 4 * CA * (D * V3) := by ring
  have t5 : 7 * (W + 3) + 7 * (W + 1) ≤ 28 * (D * V3) := by have := up (W + 1) (by omega); omega
  have t6 : CO * 15 * (W + 2) ^ 3 ≤ 120 * CO * (D * V3) := by
    calc CO * 15 * (W + 2) ^ 3 ≤ CO * 15 * (8 * V3) := Nat.mul_le_mul_left _ hW2cu
      _ = 120 * CO * V3 := by ring
      _ ≤ 120 * CO * (D * V3) := Nat.mul_le_mul_left _ (up V3 le_rfl)
  have t7 : d * (4 + d * (30 + cR * (W + 2) + (W + 1) * 20)) ≤ (54 + 2 * cR) * (D * V3) := by
    have i1 : cR * (W + 2) ≤ 2 * cR * V3 := by
      calc cR * (W + 2) ≤ cR * (2 * V3) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * cR * V3 := by ring
    have inner : 30 + cR * (W + 2) + (W + 1) * 20 ≤ (50 + 2 * cR) * V3 := by
      have e3 : (50 + 2 * cR) * V3 = 50 * V3 + 2 * cR * V3 := by ring
      omega
    have e : d * (4 + d * (30 + cR * (W + 2) + (W + 1) * 20)) =
        4 * d + (d * d) * (30 + cR * (W + 2) + (W + 1) * 20) := by ring
    rw [e]
    have a1 : (d * d) * (30 + cR * (W + 2) + (W + 1) * 20) ≤ D * ((50 + 2 * cR) * V3) :=
      Nat.mul_le_mul (by omega) inner
    have a2 : 4 * d ≤ 4 * (D * V3) := by have := Nat.le_mul_of_pos_right d (show 0 < V3 by omega); nlinarith
    have e2 : D * ((50 + 2 * cR) * V3) = (50 + 2 * cR) * (D * V3) := by ring
    have e4 : (54 + 2 * cR) * (D * V3) = 4 * (D * V3) + (50 + 2 * cR) * (D * V3) := by ring
    omega
  have e : 300 * (D * V3) + 56 * CL * (D * V3) + 1176 * CL * (D * V3) + 4 * CA * (D * V3) + 28 * (D * V3) +
      120 * CO * (D * V3) + (54 + 2 * cR) * (D * V3) =
      (382 + 1232 * CL + 4 * CA + 120 * CO + 2 * cR) * (D * V3) := by ring
  have h5 : (382 + 1232 * CL + 4 * CA + 120 * CO + 2 * cR) * (D * V3) ≤ c * (D * V3) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [hcDV]
  omega

end W5at

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
