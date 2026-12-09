import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.Base

set_option autoImplicit false

/-!
# The negation layer `ColumnAdjoint.negL`

`negLP`: from `[d, base, W, aA]` with `encAP a` at `aA` (words of width `W`), the program computes
`W + 1` and `d²`, copies `negE`'s TwinLX encoding to the heap and the canonical circuit of `negE` at
width `W + 1` (`wcircLets_twin`), then for each entry `m < d²` resizes the imaginary word of entry
`(m / d, m % d)` (`resize_twin`) to the heap and links the circuit there (`link_twin`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5at

open IBC IBC.LP SLC TwinRC HornerTwin ColumnWords

/-! ## Pure facts -/

theorem jobIn_eq {d : ℕ} (W : ℕ) (a : ComplexFeedbackInput.ArrayPins d) {m : ℕ} (hm : m < d * d) :
    ColumnAdjoint.jobIn W a m = WiredScreen.resize
      (a ⟨m / d, Nat.div_lt_of_lt_mul hm⟩ ⟨m % d, Nat.mod_lt _ (ColumnAdjoint.pos_of_lt_sq hm)⟩ 1) (W + 1) := by
  unfold ColumnAdjoint.jobIn ColumnAdjoint.atJob
  rw [dite_eq_left hm]

theorem negL_eq {d : ℕ} (base W : ℕ) (a : ComplexFeedbackInput.ArrayPins d) :
    encGtL (ColumnAdjoint.negL base W a) = (List.range (d * d)).flatMap fun m =>
      encGtL (WiredProduct.link (base + m * (W + 1 + (wcirc (W + 1) 1 (letsProg 1 negE)).length + 1))
        (ColumnAdjoint.jobIn W a m) (wcirc (W + 1) 1 (letsProg 1 negE))) := by
  unfold ColumnAdjoint.negL
  rw [jobs_eq, encGtL_flatMap]
  apply List.flatMap_congr
  intro m hm
  have hm' : m < d * d := List.mem_range.1 hm
  rw [negOp_one _ _ _ (by rw [jobIn_eq W a hm']; exact WiredScreen.resize_length _ _), negOp_size]

/-! ## The program -/

def nlSS1 : List Stp := [.bd .add (.var 2) (.lit 1), .bd .mul (.var 0) (.var 0)]

def nlSS2 : List Stp := [.bd .div (.var 9) (.lit 3), .bd .add (.var 4) (.var 12), .bd .add (.var 13) (.lit 1)]

def nlSS3 : List Stp := [.bd .mul (.var 15) (.lit 2), .bd .add (.var 16) (.lit 1), .bd .mul (.var 17) (.var 2),
  .bd .add (.var 3) (.var 18), .bd .mul (.var 15) (.var 14), .bd .add (.var 1) (.var 20)]

def nlBody (TR TK : LProg) : LProg :=
  chain nlSS3 (matP 22 (shiftP (TR.call 3 22 [.var 19, .var 2, .var 4]) 22 1)
    (TK.call 5 25 [.var 21, .var 24, .var 4, .var 11, .var 12]))

/-- **The negation layer's program.** -/
def negLP (TR TL TK : LProg) : LProg :=
  chain nlSS1 (matP 6 (shiftP (outsP negEncA) 6 1)
    (matP 9 (shiftP (TL.call 4 9 [.var 4, .lit 1, .var 8, .var 6]) 9 1)
      (chain nlSS2 (.loop (.var 5) (nlBody TR TK)))))

theorem nlBody_ws {TR TK : LProg} (hR : TR.WS 3) (hK : TK.WS 5) : (nlBody TR TK).WS 16 :=
  chain_ws 16 nlSS3 _ (by simp [nlSS3, cWS, Stp.WS, Atom.WS])
    (matP_ws (callWS hR rfl (by simp [nlSS3, Atom.WS])) (callWS hK rfl (by simp [nlSS3, Atom.WS])))

theorem negLP_ws {TR TL TK : LProg} (hR : TR.WS 3) (hL : TL.WS 4) (hK : TK.WS 5) : (negLP TR TL TK).WS 4 :=
  chain_ws 4 nlSS1 _ (by simp [nlSS1, cWS, Stp.WS, Atom.WS])
    (matP_ws (by simp [nlSS1, negEncA, outsP, LProg.WS, Atom.WS])
      (matP_ws (callWS hL rfl (by simp [nlSS1, Atom.WS]))
        (chain_ws _ nlSS2 _ (by simp [nlSS1, nlSS2, cWS, Stp.WS, Atom.WS])
          ⟨by simp [nlSS1, nlSS2, Atom.WS], by simpa [nlSS1, nlSS2] using nlBody_ws hR hK⟩)))

/-! ## The pinned twin -/

theorem negL_PT {TR TL TK : LProg} {cR CL CK : ℕ}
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
    (hK : ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ), (∀ g ∈ gs, g.Reads top) →
      IsTwin TK 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
          HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link b pins gs))
        (fun _ => CK * (pins.length + gs.length + 1)) (fun _ => (b + top).size + CK))
    (d base W aA : ℕ) (a : ComplexFeedbackInput.ArrayPins d) (ha : ∀ i j k, (a i j k).length = W)
    (BF : ℕ) (hB1 : cR ≤ BF) (hB2 : CL ≤ BF) (hB3 : 6 ≤ BF)
    (hB4 : (base + (d * d + 1) * (W + 1 + (wcirc (W + 1) 1 (letsProg 1 negE)).length + 1) +
      2 * d * d * (W + 1)).size + CK ≤ BF) :
    ∃ Wk, PT (negLP TR TL TK) 4 [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ)] (fun m => HeapAt m aA (encAP a))
        (encGtL (ColumnAdjoint.negL base W a)) Wk BF ∧
      Wk ≤ 200 + CL * 14 * (W + 2) ^ 2 + 21 * (wcirc (W + 1) 1 (letsProg 1 negE)).length +
        d * d * (40 + cR * (W + 2) + 7 * (W + 1) +
          CK * (W + 1 + (wcirc (W + 1) 1 (letsProg 1 negE)).length + 1)) := by
  set W1 := W + 1 with hW1
  set ncode := wcirc W1 1 (letsProg 1 negE) with hncode
  set nc := ncode.length with hnc
  set nsize := W1 + nc + 1 with hnsize
  set BIG := base + (d * d + 1) * nsize + 2 * d * d * W1 with hBIG
  have hbigN : ∀ (v : ℕ) (Z : ℕ), v ≤ BIG → BF ≤ Z → ((v : ℤ)).natAbs < 2 ^ Z :=
    fun v Z hv hZ => natAbs_lt_of_size (by positivity) (by exact_mod_cast hv) (by omega)
  have hncL : ((encGtL ncode).length : ℤ) / 3 = (nc : ℤ) := by rw [encGtL_length]; push_cast; omega
  have hP0 : HMP (fun m => HeapAt m aA (encAP a)) := hmp_heapAt _ _
  have hBF2 : 2 ≤ BF := by omega
  set enc := TwinLX.encLEs (negE.map Refined.LX.LE.e) with henc
  have hencL : enc.length = 12 := negEnc_length
  set X4 : ℕ → ℕ → ℕ → ℕ → List ℤ := fun h1 a1 h2 a2 =>
    [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((d * d : ℕ) : ℤ), (enc.length : ℤ), (h1 : ℤ),
      (a1 : ℤ), ((encGtL ncode).length : ℤ), (h2 : ℤ), (a2 : ℤ), (nc : ℤ), ((W1 + nc : ℕ) : ℤ),
      ((nsize : ℕ) : ℤ)] with hX4
  -- the loop body
  have hbody : ∀ h1 a1 h2 a2 m : ℕ, m < d * d →
      PT (nlBody TR TK) (15 + 1) (X4 h1 a1 h2 a2 ++ [(m : ℤ)])
        (fun m' => (HeapAt m' aA (encAP a) ∧ HeapAt m' a1 enc) ∧ HeapAt m' a2 (encGtL ncode))
        (encGtL (WiredProduct.link (base + m * nsize) (ColumnAdjoint.jobIn W a m) ncode))
        (6 + (cR * (W1 + 1) + 7 * W1 + CK * (W1 + nc + 1) + 10)) BF := by
    intro h1 a1 h2 a2 m hm
    have hd : 0 < d := ColumnAdjoint.pos_of_lt_sq hm
    set r : Fin d := ⟨m / d, Nat.div_lt_of_lt_mul hm⟩ with hr
    set c : Fin d := ⟨m % d, Nat.mod_lt _ hd⟩ with hc
    have hrc : r.val * d + c.val = m := by simp only [hr, hc]; exact Nat.div_add_mod' m d
    set ws := a r c 1 with hws
    have hwsL : ws.length = W := ha _ _ _
    have hJ : ColumnAdjoint.jobIn W a m = WiredScreen.resize ws W1 := jobIn_eq W a hm
    set X22 : List ℤ := X4 h1 a1 h2 a2 ++ [(m : ℤ)] ++
      [((m * 2 : ℕ) : ℤ), ((m * 2 + 1 : ℕ) : ℤ), (((m * 2 + 1) * W : ℕ) : ℤ), ((aA + (m * 2 + 1) * W : ℕ) : ℤ),
        ((m * nsize : ℕ) : ℤ), ((base + m * nsize : ℕ) : ℤ)] with hX22
    have hword : ∀ m' : Mem, HeapAt m' aA (encAP a) → HeapAt m' (aA + (m * 2 + 1) * W) (encL ws) := by
      intro m' h
      have := heapAt_encAP a ha h r c 1
      rwa [hrc, show (m * 2 + (1 : Fin 2).val) = m * 2 + 1 from rfl] at this
    have hrs := PT.call (k := 22) (X := X22)
      (P := fun m' => (HeapAt m' aA (encAP a) ∧ HeapAt m' a1 enc) ∧ HeapAt m' a2 (encGtL ncode))
      (hR ws W1 (aA + (m * 2 + 1) * W)) [.var 19, .var 2, .var 4] rfl (by simp [Atom.WS])
      (fun m' hm' => ⟨by simp [argVals, Atom.ev, hX22, hX4, hwsL], hword m' hm'.1.1⟩)
      (encL (WiredScreen.resize ws W1)) (fun _ _ => rfl) (cR * (W1 + 1)) BF le_rfl
      (by simp [TW5.argsLmax, Atom.lmax]; omega)
    have hlink : ∀ h3 a3 : ℕ, PT (TK.call 5 25 [.var 21, .var 24, .var 4, .var 11, .var 12]) (22 + 3)
        (X22 ++ [((encL (WiredScreen.resize ws W1)).length : ℤ), (h3 : ℤ), (a3 : ℤ)])
        (fun m' => ((HeapAt m' aA (encAP a) ∧ HeapAt m' a1 enc) ∧ HeapAt m' a2 (encGtL ncode)) ∧
          HeapAt m' a3 (encL (WiredScreen.resize ws W1)))
        (encGtL (WiredProduct.link (base + m * nsize) (ColumnAdjoint.jobIn W a m) ncode))
        (CK * (W1 + nc + 1)) BF := by
      intro h3 a3
      have hrsL : (WiredScreen.resize ws W1).length = W1 := WiredScreen.resize_length _ _
      refine PT.call (hK (base + m * nsize) (W1 + nc) (WiredScreen.resize ws W1) ncode a3 a2
          (negOp_reads W1)) _ rfl (by simp [Atom.WS])
        (fun m' hm' => ⟨by simp [argVals, Atom.ev, hX22, hX4, hrsL, hnc], hm'.2, hm'.1.2⟩) _
        (fun _ _ => by rw [hJ]) _ BF (by rw [hrsL]) ?_
      have hle : base + m * nsize + (W1 + nc) ≤ BIG := by
        have : m * nsize + nsize ≤ (d * d + 1) * nsize := by nlinarith
        omega
      have := size_mono hle
      simp [TW5.argsLmax, Atom.lmax]; omega
    have hlet := PT.letB (hmp_and (hmp_and hP0 (hmp_heapAt _ _)) (hmp_heapAt _ _)) hrs hlink
    refine (PT.chain (X' := X22) hlet (by simp [nlSS3, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
      (fun Z m' hm' hZ hE hM => ?_)).mono (fun _ h => h) rfl ?_ le_rfl
    · simp [cEnv, nlSS3, Stp.val, Atom.ev, Op.app, hX22, hX4]
    · have hH := hword m' hm'.1.1
      have hl1 : aA + (m * 2 + 1) * W ≤ m'.heap.length := le_trans (Nat.le_add_right _ _) hH.1
      have hhl := hM.2.2.2
      have hmd : m * 2 + 1 ≤ 2 * d * d := by
        have : m * 2 + 1 ≤ (d * d) * 2 := by omega
        linarith
      have h2d : 2 * d * d ≤ 2 * d * d * W1 := Nat.le_mul_of_pos_right _ (by omega)
      have hmW : (m * 2 + 1) * W ≤ 2 * d * d * W1 := by
        calc (m * 2 + 1) * W ≤ (2 * d * d) * W1 := Nat.mul_le_mul hmd (by omega)
          _ = 2 * d * d * W1 := by ring
      have hmn : m * nsize ≤ (d * d + 1) * nsize := Nat.mul_le_mul_right _ (by omega)
      simp only [cOK, nlSS3, Stp.OK, Stp.val, Atom.ev, Op.app, hX4, List.getD_cons_succ,
        List.getD_cons_zero, List.cons_append, List.nil_append, and_true]
      refine ⟨hbigN (m * 2) Z (by omega) hZ, hbigN (m * 2 + 1) Z (by omega) hZ,
        hbigN ((m * 2 + 1) * W) Z (by omega) hZ, ?_,
        hbigN (m * nsize) Z (by omega) hZ, hbigN (base + m * nsize) Z (by omega) hZ⟩
      · have : ((aA : ℤ) + ((m * 2 + 1) * W : ℕ)).natAbs < 2 ^ Z := by
          have h' : ((aA : ℤ) + ((m * 2 + 1) * W : ℕ)) = ((aA + (m * 2 + 1) * W : ℕ) : ℤ) := by push_cast; ring
          rw [h', Int.natAbs_natCast]; omega
        simpa using this
    · simp [cCost, nlSS3, Stp.cost, encL, WiredScreen.resize_length]
  have hPm : ∀ a1 a2 : ℕ, HMP (fun m' => (HeapAt m' aA (encAP a) ∧ HeapAt m' a1 enc) ∧ HeapAt m' a2 (encGtL ncode)) :=
    fun a1 a2 => hmp_and (hmp_and hP0 (hmp_heapAt _ _)) (hmp_heapAt _ _)
  have hloop : ∀ h1 a1 h2 a2 : ℕ, PT (.loop (.var 5) (nlBody TR TK)) 15 (X4 h1 a1 h2 a2)
      (fun m' => (HeapAt m' aA (encAP a) ∧ HeapAt m' a1 enc) ∧ HeapAt m' a2 (encGtL ncode))
      ((List.range (d * d)).flatMap fun m =>
        encGtL (WiredProduct.link (base + m * nsize) (ColumnAdjoint.jobIn W a m) ncode))
      (2 + d * d * ((6 + (cR * (W1 + 1) + 7 * W1 + CK * (W1 + nc + 1) + 10)) + 2)) BF := fun h1 a1 h2 a2 =>
    PT.loop (hPm a1 a2) (d * d) (.var 5) (by simp [Atom.WS]) rfl (by simp [hX4])
      (by simp [hX4, Atom.ev]) (nlBody_ws (hR [] 0 0).ws (hK 0 0 [] [] 0 0 (by simp)).ws) _ _ BF
      (fun m hm => hbody h1 a1 h2 a2 m hm)
  have hss2 : ∀ h1 a1 h2 a2 : ℕ, PT (chain nlSS2 (.loop (.var 5) (nlBody TR TK))) 12
      [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((d * d : ℕ) : ℤ), (enc.length : ℤ), (h1 : ℤ),
        (a1 : ℤ), ((encGtL ncode).length : ℤ), (h2 : ℤ), (a2 : ℤ)]
      (fun m' => (HeapAt m' aA (encAP a) ∧ HeapAt m' a1 enc) ∧ HeapAt m' a2 (encGtL ncode))
      ((List.range (d * d)).flatMap fun m =>
        encGtL (WiredProduct.link (base + m * nsize) (ColumnAdjoint.jobIn W a m) ncode))
      (cCost nlSS2 + (2 + d * d * ((6 + (cR * (W1 + 1) + 7 * W1 + CK * (W1 + nc + 1) + 10)) + 2))) BF := by
    intro h1 a1 h2 a2
    refine PT.chain (X' := X4 h1 a1 h2 a2) (hloop h1 a1 h2 a2) (by simp [nlSS2, cWS, Stp.WS, Atom.WS])
      (fun _ _ => ?_) (fun Z m' _ hZ _ _ => ?_)
    · simp [cEnv, nlSS2, Stp.val, Atom.ev, Op.app, hX4, hncL, hnsize]
    · simp only [cOK, nlSS2, Stp.OK, Stp.val, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero,
        List.cons_append, List.nil_append, and_true, hncL]
      have hnsB : nsize ≤ (d * d + 1) * nsize := Nat.le_mul_of_pos_left _ (by omega)
      exact ⟨hbigN nc Z (by omega) hZ, hbigN (W1 + nc) Z (by omega) hZ, hbigN (W1 + nc + 1) Z (by omega) hZ⟩
  have hcode : ∀ h1 a1 : ℕ, PT (TL.call 4 9 [.var 4, .lit 1, .var 8, .var 6]) 9
      [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((d * d : ℕ) : ℤ), (enc.length : ℤ), (h1 : ℤ),
        (a1 : ℤ)]
      (fun m' => HeapAt m' aA (encAP a) ∧ HeapAt m' a1 enc) (encGtL ncode)
      (CL * (1 + enc.length + 1) * (W1 + 1) ^ 2) BF := fun h1 a1 =>
    PT.call (hL W1 1 negE a1) _ rfl (by simp [Atom.WS])
      (fun m' hm' => ⟨by simp [argVals, Atom.ev, henc], hm'.2, negE_ok, by omega⟩) _ (fun _ _ => rfl) _ BF
      le_rfl (by simp [TW5.argsLmax, Atom.lmax]; omega)
  have hlet2 : ∀ h1 a1 : ℕ, PT (matP 9 (shiftP (TL.call 4 9 [.var 4, .lit 1, .var 8, .var 6]) 9 1)
      (chain nlSS2 (.loop (.var 5) (nlBody TR TK)))) 9
      [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((d * d : ℕ) : ℤ), (enc.length : ℤ), (h1 : ℤ),
        (a1 : ℤ)]
      (fun m' => HeapAt m' aA (encAP a) ∧ HeapAt m' a1 enc)
      ((List.range (d * d)).flatMap fun m =>
        encGtL (WiredProduct.link (base + m * nsize) (ColumnAdjoint.jobIn W a m) ncode))
      (CL * (1 + enc.length + 1) * (W1 + 1) ^ 2 + 7 * (encGtL ncode).length +
        (cCost nlSS2 + (2 + d * d * ((6 + (cR * (W1 + 1) + 7 * W1 + CK * (W1 + nc + 1) + 10)) + 2))) + 10) BF :=
    fun h1 a1 => PT.letB (hmp_and hP0 (hmp_heapAt _ _)) (hcode h1 a1) (fun h2 a2 => hss2 h1 a1 h2 a2)
  have houts : PT (outsP negEncA) 6
      [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((d * d : ℕ) : ℤ)]
      (fun m => HeapAt m aA (encAP a)) enc (2 * negEncA.length) BF :=
    PT.outs negEncA (by simp [negEncA, Atom.WS]) BF (by simp [negEncA, Atom.lmax]; omega) enc
      (negEnc_eq _)
  have hlet1 := PT.letB hP0 houts hlet2
  have htop := PT.chain (k := 4) (X := [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ)])
    (X' := [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ), ((W1 : ℕ) : ℤ), ((d * d : ℕ) : ℤ)]) (ss := nlSS1) hlet1
    (by simp [nlSS1, cWS, Stp.WS, Atom.WS]) (fun _ _ => by simp [cEnv, nlSS1, Stp.val, Atom.ev, Op.app, hW1])
    (fun Z m' _ hZ _ _ => by
      simp only [cOK, nlSS1, Stp.OK, Stp.val, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero,
        List.cons_append, List.nil_append, and_true]
      have h2d : 2 * d * d ≤ 2 * d * d * W1 := Nat.le_mul_of_pos_right _ (by omega)
      have hW1n : W1 ≤ (d * d + 1) * nsize := by
        have : nsize ≤ (d * d + 1) * nsize := Nat.le_mul_of_pos_left _ (by omega)
        omega
      exact ⟨hbigN (W + 1) Z (by omega) hZ, hbigN (d * d) Z (by nlinarith) hZ⟩)
  refine ⟨_, htop.mono (fun _ h => h) ?_ le_rfl le_rfl, ?_⟩
  · rw [negL_eq]
  · have h3 : (encGtL ncode).length = 3 * nc := encGtL_length _
    simp only [cCost, nlSS1, nlSS2, Stp.cost, hencL, negEncA, List.length_cons, List.length_nil, h3]
    have e1 : W1 + 1 = W + 2 := by omega
    rw [e1]
    have : d * d * ((6 + (cR * (W + 2) + 7 * W1 + CK * (W1 + nc + 1) + 10)) + 2) ≤
        d * d * (40 + cR * (W + 2) + 7 * W1 + CK * nsize) :=
      Nat.mul_le_mul_left _ (by rw [hnsize]; omega)
    have e2 : CL * (1 + 12 + 1) * (W + 2) ^ 2 = CL * 14 * (W + 2) ^ 2 := by ring
    rw [e2]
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

/-- A twin whose precondition carries a proposition `Q` it may assume. -/
theorem twin_of_imp {Q : Prop} {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (ws : T.WS k) (h : Q → IsTwin T k pre out W B) :
    IsTwin T k (fun xs m => pre xs m ∧ Q) out W B :=
  ⟨ws, fun xs m hk hp => (h hp.2).run xs m hk hp.1, fun xs m hk hp => (h hp.2).work xs m hk hp.1,
    fun Z xs m hk hp => (h hp.2).fits Z xs m hk hp.1⟩

/--
 The canonical circuit of `negE` at width `W + 1` has at most `14 CL (W + 2)²` gates (the output of
`wcircLets_twin` is at most its work).
-/
theorem ncode_le {TL : LProg} {CL : ℕ}
    (hL : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TL 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CL * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CL)) (W : ℕ) (hW : 1 ≤ W) :
    3 * (wcirc W 1 (letsProg 1 negE)).length ≤ CL * 14 * (W + 1) ^ 2 := by
  have h := IsTwin.out_len_le (hL W 1 negE 0) _ ⟨[], TwinLX.encLEs (negE.map Refined.LX.LE.e)⟩ rfl
    ⟨rfl, ⟨by simp, fun j _ => by simp⟩, negE_ok, hW⟩
  rw [encGtL_length, negEnc_length] at h
  simpa using h

/--  **B4: the negation layer**. -/
theorem negL_twin_of (hRS : RowResize) : ∃ (T : LProg) (c j : ℕ), ∀ (d base W aA : ℕ)
    (a : ComplexFeedbackInput.ArrayPins d),
    IsTwin T 4 (fun xs m => xs = [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ)] ∧ HeapAt m aA (encAP a) ∧
        ∀ i j k, (a i j k).length = W)
      (fun _ _ => encGtL (ColumnAdjoint.negL base W a))
      (fun _ => c * (d + 1) ^ 2 * (W + 1) ^ j)
      (fun _ => (base + c * (d + 1) ^ 2 * (W + 1) ^ j).size + c) := by
  obtain ⟨TR, cR, hR⟩ := hRS
  obtain ⟨TL, CL, hL⟩ := GateTwin.wcircLets_twin
  obtain ⟨TK, CK, hK⟩ := GateTwin.link_twin
  have hws : (negLP TR TL TK).WS 4 := negLP_ws (hR [] 0 0).ws (hL 0 0 [] 0).ws (hK 0 0 [] [] 0 0 (by simp)).ws
  set c := 500 + 1300 * CL + 2 * cR + 3 * CK + 56 * CK * CL with hc
  refine ⟨negLP TR TL TK, c, 2, fun d base W aA a => ?_⟩
  refine TW5.weaken (twin_of_imp (Q := ∀ i j k, (a i j k).length = W)
    (pre := fun xs m => xs = [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ)] ∧ HeapAt m aA (encAP a)) hws ?_)
    (fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  intro ha
  set D := (d + 1) ^ 2 with hD
  set V := (W + 1) ^ 2 with hV
  set nc := (wcirc (W + 1) 1 (letsProg 1 negE)).length with hnc
  have hV1 : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hW1V : W + 1 ≤ V := by rw [hV]; nlinarith
  have hW2V : W + 2 ≤ 2 * V := by omega
  have hW2sq : (W + 2) ^ 2 ≤ 4 * V := by rw [hV]; nlinarith
  have hddD : d * d + 1 ≤ D := by rw [hD]; nlinarith
  have hnc0 := ncode_le hL (W + 1) (by omega)
  have hnc1 : nc ≤ 56 * CL * V := by
    have : CL * 14 * (W + 1 + 1) ^ 2 ≤ CL * 14 * (4 * V) := Nat.mul_le_mul_left _ (by simpa using hW2sq)
    have e : CL * 14 * (4 * V) = 56 * CL * V := by ring
    omega
  have hDV : 1 ≤ D * V := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hcDV : c * D * V = c * (D * V) := by ring
  -- the fit width
  have hfit : base + (d * d + 1) * (W + 1 + nc + 1) + 2 * d * d * (W + 1) ≤ base + c * (D * V) := by
    have h1 : (d * d + 1) * (W + 1 + nc + 1) ≤ D * ((2 + 56 * CL) * V) :=
      Nat.mul_le_mul hddD (by nlinarith)
    have h2 : 2 * d * d * (W + 1) ≤ D * (2 * V) := by
      have : d * d ≤ D := by omega
      calc 2 * d * d * (W + 1) = (d * d) * (2 * (W + 1)) := by ring
        _ ≤ D * (2 * V) := Nat.mul_le_mul this (by omega)
    have e : D * ((2 + 56 * CL) * V) + D * (2 * V) = (4 + 56 * CL) * (D * V) := by ring
    have h3 : (4 + 56 * CL) * (D * V) ≤ c * (D * V) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Wk, hPT, hWk⟩ := negL_PT hR hL hK d base W aA a ha ((base + c * D * V).size + c)
    (by omega) (by omega) (by omega)
    (by rw [← hnc]; have := size_mono (show _ ≤ base + c * D * V from hcDV ▸ hfit); omega)
  rw [← hnc] at hWk
  refine TW5.weaken hPT (fun xs m _ h => ⟨h.1, h.2⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => le_rfl)
  -- the work
  have t1 : 200 ≤ 200 * (D * V) := by omega
  have t2 : CL * 14 * (W + 2) ^ 2 ≤ 56 * CL * (D * V) := by
    calc CL * 14 * (W + 2) ^ 2 ≤ CL * 14 * (4 * V) := Nat.mul_le_mul_left _ hW2sq
      _ = 56 * CL * V := by ring
      _ ≤ 56 * CL * (D * V) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have t3 : 21 * nc ≤ 1176 * CL * (D * V) := by
    calc 21 * nc ≤ 21 * (56 * CL * V) := Nat.mul_le_mul_left _ hnc1
      _ = 1176 * CL * V := by ring
      _ ≤ 1176 * CL * (D * V) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have t4 : d * d * (40 + cR * (W + 2) + 7 * (W + 1) + CK * (W + 1 + nc + 1)) ≤
      (47 + 2 * cR + 2 * CK + 56 * CK * CL) * (D * V) := by
    have i1 : cR * (W + 2) ≤ cR * (2 * V) := Nat.mul_le_mul_left _ hW2V
    have i2 : CK * (W + 1 + nc + 1) ≤ CK * (2 * V + 56 * CL * V) := Nat.mul_le_mul_left _ (by omega)
    have inner : 40 + cR * (W + 2) + 7 * (W + 1) + CK * (W + 1 + nc + 1) ≤
        (47 + 2 * cR + 2 * CK + 56 * CK * CL) * V := by
      have e1 : cR * (2 * V) = 2 * cR * V := by ring
      have e2 : CK * (2 * V + 56 * CL * V) = 2 * CK * V + 56 * CK * CL * V := by ring
      have e3 : (47 + 2 * cR + 2 * CK + 56 * CK * CL) * V = 47 * V + 2 * cR * V + 2 * CK * V + 56 * CK * CL * V := by
        ring
      omega
    calc d * d * (40 + cR * (W + 2) + 7 * (W + 1) + CK * (W + 1 + nc + 1))
        ≤ D * ((47 + 2 * cR + 2 * CK + 56 * CK * CL) * V) := Nat.mul_le_mul (by omega) inner
      _ = (47 + 2 * cR + 2 * CK + 56 * CK * CL) * (D * V) := by ring
  have e : 200 * (D * V) + 56 * CL * (D * V) + 1176 * CL * (D * V) + (47 + 2 * cR + 2 * CK + 56 * CK * CL) * (D * V) =
      (247 + 1232 * CL + 2 * cR + 2 * CK + 56 * CK * CL) * (D * V) := by ring
  have h5 : (247 + 1232 * CL + 2 * cR + 2 * CK + 56 * CK * CL) * (D * V) ≤ c * (D * V) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [hcDV]
  omega

end W5at

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
