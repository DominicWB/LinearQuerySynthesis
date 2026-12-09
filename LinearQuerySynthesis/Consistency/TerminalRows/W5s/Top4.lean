import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Top3
set_option autoImplicit false

/-! Supporting definitions and lemmas (`hC`, `hC_hm`, `gates_reads`, `tailB`, `pieceB`, `tailC`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TermTwin RecordTerminalRead TW5

/-- The heap of the connector's precondition. -/
def hC (d aT aN aF aA : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) : Mem → Prop := fun m =>
  HeapAt m aT (encL Ts) ∧ HeapAt m aN (encL Ns) ∧ HeapAt m aF (encWords (d + 1) F) ∧ HeapAt m aA (encWords d A)

theorem hC_hm (d aT aN aF aA : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) : HM (hC d aT aN aF aA Ts Ns F A) :=
  fun _ _ ht h => ⟨heapAt_mono ht h.1, heapAt_mono ht h.2.1, heapAt_mono ht h.2.2.1, heapAt_mono ht h.2.2.2⟩

theorem gates_reads (d a Q : ℕ) :
    ∀ g ∈ RecordTerminalIndex.gates d a Q, g.Reads ((d + 3) * Idx.W d a + (RecordTerminalIndex.gates d a Q).length) :=
  wcirc_reads (by simp [RecordTerminalIndex.width]) (letsProg_wwf (es_ok _ d Q))

/-! ## Piece 2: the index block -/

def tailB (TI TL : LProg) : LProg :=
  matP 39 (shiftP (TI.call 8 39 [av 21, av 0, av 11, av 12, av 13, av 14, av 16, av 15]) 39 1)
    (TL.call 5 42 [av 27, av 41, av 39, av 33, av 34])

theorem pieceB : ∃ (T : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT aN wF aF wA aA : ℕ)
    (Ts Ns : List ℕ) (F A : ℕ → List ℕ), (∀ j ≤ d, (F j).length = wF) →
    IsTwin T 19 (Pin (cArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA)
        (hC d aT aN aF aA Ts Ns F A))
      (fun _ _ => encGtL (cG d a Q base Ts Ns F))
      (fun _ => C * ((d + 3) * (Idx.W d a + 1) ^ 2 + (RecordTerminalIndex.gates d a Q).length + 1))
      (fun _ => (nPre d a Q base).size + (2 * d + 3).size + (d + 1).size + C) := by
  obtain ⟨TE, TW, CP, hP⟩ := prefix_twin
  obtain ⟨TI, CI, hI⟩ := idxPins_twin
  obtain ⟨TL, CL, hL⟩ := GateTwin.link_twin
  refine ⟨prefP TE TW (tailB TI TL), 2 * (CP + CI + CL + 64),
    fun d a Q B K₁ K₂ base z o q₁ q₂ aT aN wF aF wA aA Ts Ns F A hF => ?_⟩
  set Wp := Idx.W d a with hWp
  set gates := RecordTerminalIndex.gates d a Q with hgates
  set pins := Idx.P d a (RecordTerminalPort.index d a Ts Ns F) with hpins
  have hpl : pins.length = (d + 3) * Wp := idxPins_len d a Ts Ns F
  have hF' : ∀ j < d + 1, (F j).length = wF := fun j hj => hF j (by omega)
  have hb : ∀ aE aG : ℕ, IsTwin (tailB TI TL) 39
      (Pin (rPre d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA aE aG).reverse
        (hPre d a Q (hC d aT aN aF aA Ts Ns F A) aE aG)) (fun _ _ => encGtL (cG d a Q base Ts Ns F))
      (fun _ => CI * (d + 3) * (Wp + 1) + 7 * ((d + 3) * Wp) + CL * ((d + 3) * Wp + gates.length + 1) + 10)
      (fun _ => (nPre d a Q base).size + (d + 1).size + CI + CL) := by
    intro aE aG
    let Rp := rPre d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA aE aG
    have hHp : HM (hPre d a Q (hC d aT aN aF aA Ts Ns F A) aE aG) :=
      fun m m' ht h => ⟨⟨hC_hm _ _ _ _ _ _ _ _ _ m m' ht h.1.1, heapAt_mono ht h.1.2⟩, heapAt_mono ht h.2⟩
    have hTI : IsTwin (TI.call 8 39 [av 21, av 0, av 11, av 12, av 13, av 14, av 16, av 15]) 39
        (Pin Rp.reverse (hPre d a Q (hC d aT aN aF aA Ts Ns F A) aE aG)) (fun _ _ => encL pins)
        (fun _ => CI * (d + 3) * (Wp + 1))
        (fun _ => max ((d + 1).size + CI) (TW5.argsLmax [av 21, av 0, av 11, av 12, av 13, av 14, av 16, av 15])) :=
      weakC (callP (pin_of (hI Wp d aT aN aF wF Ts Ns F hF')) [av 21, av 0, av 11, av 12, av 13, av 14, av 16, av 15]
        rfl (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev, Rp, rPre, cRev, hWp], hm.1.1.1, hm.1.1.2.1,
          hm.1.1.2.2.1⟩)) (fun _ _ _ hp => hp) (by rw [hpins, idxPins_eq, List.append_assoc]) le_rfl le_rfl
    have hTL : ∀ aP : ℕ, IsTwin (TL.call 5 42 [av 27, av 41, av 39, av 33, av 34]) 42
        (Pin ((aP : ℤ) :: ((aP + (encL pins).length : ℕ) : ℤ) :: ((encL pins).length : ℤ) :: Rp).reverse
          (fun m => hPre d a Q (hC d aT aN aF aA Ts Ns F A) aE aG m ∧ HeapAt m aP (encL pins)))
        (fun _ _ => encGtL (cG d a Q base Ts Ns F)) (fun _ => CL * (pins.length + gates.length + 1))
        (fun _ => max ((base + RecordTerminalPayload.width a + ((d + 3) * Wp + gates.length)).size + CL)
          (TW5.argsLmax [av 27, av 41, av 39, av 33, av 34])) := fun aP =>
      callP (pin_of (hL (base + RecordTerminalPayload.width a) ((d + 3) * Wp + gates.length) pins gates aP aG
        (gates_reads d a Q))) [av 27, av 41, av 39, av 33, av 34] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, Rp, rPre, cRev, encL, hgates], hm.2, hm.1.2⟩)
    refine weakC (rePin (E' := Rp.reverse) (by rfl) (letR (R := Rp) (hH := hHp) hTI hTL)) (fun _ _ _ hp => hp) rfl ?_ ?_
    · simp only [encL, List.length_map, hpl]; omega
    · have s1 : (base + RecordTerminalPayload.width a + ((d + 3) * Wp + gates.length)).size ≤ (nPre d a Q base).size :=
        size_mono (by simp [nPre, hWp, hgates])
      simp only [max_le_iff, TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
      omega
  refine weakC (hP d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA _ (hC_hm _ _ _ _ _ _ _ _ _)
    (tailB TI TL) _ _ _ hb) (fun _ _ _ hp => hp) rfl ?_ ?_
  · have h1 : CI * (d + 3) * (Wp + 1) ≤ CI * ((d + 3) * (Wp + 1) ^ 2) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith))
    have h2 : 7 * ((d + 3) * Wp) ≤ 7 * ((d + 3) * (Wp + 1) ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith))
    have h3 : CL * ((d + 3) * Wp + gates.length + 1) ≤ CL * ((d + 3) * (Wp + 1) ^ 2 + gates.length + 1) :=
      Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (d + 3) (show Wp ≤ (Wp + 1) ^ 2 by nlinarith); omega)
    have h4 : CP * ((d + 1) * (Wp + 1) ^ 2 + gates.length) ≤ CP * ((d + 3) * (Wp + 1) ^ 2 + gates.length + 1) :=
      Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right ((Wp + 1) ^ 2) (show d + 1 ≤ d + 3 by omega); omega)
    nlinarith
  · simp only [max_le_iff]; omega

/-! ## Piece 3: the enable gate -/

def tailC (TWd TPt : LProg) : LProg :=
  .bind .add (av 22) (al 1) <|
  matP 40 (shiftP (TWd.call 5 40 [av 21, av 22, av 30, av 28, av 39]) 40 1) <|
  .seq (outs [al 2, av 9]) (TPt.call 5 43 [av 27, av 36, av 42, av 40, al 1])

theorem pieceC : ∃ (T : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA : ℕ)
    (Hc : Mem → Prop), HM Hc →
    IsTwin T 19 (Pin (cArgs d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA) Hc)
      (fun _ _ => encGtL [Gt.and q₁ (Idx.enable d a Q (base + RecordTerminalPayload.width a))])
      (fun _ => C * ((d + 3) * (Idx.W d a + 1) ^ 3 + (RecordTerminalIndex.gates d a Q).length + 1))
      (fun _ => ((d + 3) * Idx.W d a + C * ((d + 3) * (Idx.W d a + 1) ^ 3)).size + (nPre d a Q base).size +
        (2 * d + 3).size + C) := by
  obtain ⟨TE, TW, CP, hP⟩ := prefix_twin
  obtain ⟨TWd, CWd, hWd⟩ := word_twin
  obtain ⟨TPt, CPt, hPt⟩ := portTake_twin
  refine ⟨prefP TE TW (tailC TWd TPt), 4 * (CP + CWd + CPt + 64) * 512,
    fun d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA Hc hH => ?_⟩
  set Wp := Idx.W d a with hWp
  set gates := RecordTerminalIndex.gates d a Q with hgates
  set es := RecordTerminalIndex.es Wp d Q with hes
  set Ex := TwinLX.encLEs (es.map Refined.LX.LE.e) with hEx
  have hExl : Ex.length = 4 + d * 20 + 180 := by
    rw [hEx, hes, encIdx_eq]; simp [blkV, idxTailT_len]; ring
  have hWp1 : 1 ≤ Wp := by simp [hWp, Idx.W, RecordTerminalIndex.width]
  set reg1 := wout Wp (d + 3) (letsProg (d + 3) es) (letsReg (d + 3) es (d + 3 + 1)) with hreg1
  have hr1l : reg1.length = Wp := wout_length _ _ _ _
  set b1 := base + RecordTerminalPayload.width a with hb1
  set L := (d + 3) * Wp + gates.length with hL
  have hb : ∀ aE aG : ℕ, IsTwin (tailC TWd TPt) 39
      (Pin (rPre d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG).reverse (hPre d a Q Hc aE aG))
      (fun _ _ => encGtL [Gt.and q₁ (Idx.enable d a Q b1)])
      (fun _ => CWd * (d + 3 + Ex.length + 2) * (Wp + 1) ^ 3 + 7 * Wp + 2 * 2 + CPt * 2 + 11 + 1)
      (fun _ => ((d + 3) * Wp + CWd * (d + 3 + Ex.length + 2) * (Wp + 1) ^ 3).size + CWd + (nPre d a Q base).size +
        CPt + (d + 4).size + 2) := by
    intro aE aG
    let Rp := rPre d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG
    let H := hPre d a Q Hc aE aG
    have hHp : HM H := fun m m' ht h => ⟨⟨hH m m' ht h.1.1, heapAt_mono ht h.1.2⟩, heapAt_mono ht h.2⟩
    let R1 : List ℤ := ((d + 3 + 1 : ℕ) : ℤ) :: Rp
    have hTW : IsTwin (TWd.call 5 40 [av 21, av 22, av 30, av 28, av 39]) 40 (Pin R1.reverse H) (fun _ _ => encL reg1)
        (fun _ => CWd * (d + 3 + Ex.length + 2) * (Wp + 1) ^ 3)
        (fun _ => max (((d + 3) * Wp + CWd * (d + 3 + Ex.length + 2) * (Wp + 1) ^ 3).size + CWd)
          (TW5.argsLmax [av 21, av 22, av 30, av 28, av 39])) :=
      callP (pin_of (hWd Wp (d + 3) (d + 3 + 1) aE es (es_ok Wp d Q) hWp1 (by simp [hes, RecordTerminalIndex.es])))
        [av 21, av 22, av 30, av 28, av 39] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, R1, Rp, rPre, cRev, hes, hWp], hm.1.2⟩)
    have hTP : ∀ aR : ℕ, IsTwin (.seq (outs [al 2, av 9]) (TPt.call 5 43 [av 27, av 36, av 42, av 40, al 1])) 43
        (Pin ((aR : ℤ) :: ((aR + (encL reg1).length : ℕ) : ℤ) :: ((encL reg1).length : ℤ) :: R1).reverse
          (fun m => H m ∧ HeapAt m aR (encL reg1)))
        (fun _ _ => encGtL [Gt.and q₁ (Idx.enable d a Q b1)]) (fun _ => 2 * 2 + CPt * 2)
        (fun _ => max 2 (max ((b1 + L).size + CPt) 1)) := by
      intro aR
      have hm1 := hHp.and aR (encL reg1)
      have h1 := outsP (k := 43) (E := ((aR : ℤ) :: ((aR + (encL reg1).length : ℕ) : ℤ) :: ((encL reg1).length : ℤ) :: R1).reverse)
        (H := fun m => H m ∧ HeapAt m aR (encL reg1)) [al 2, av 9] (by simp [Atom.WS])
      have h2 := callP (k := 43) (E := ((aR : ℤ) :: ((aR + (encL reg1).length : ℕ) : ℤ) :: ((encL reg1).length : ℤ) ::
        R1).reverse) (H := fun m => H m ∧ HeapAt m aR (encL reg1)) (pin_of (hPt b1 L 1 aR reg1))
        [av 27, av 36, av 42, av 40, al 1] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, R1, Rp, rPre, cRev, encL, hb1, hL, hgates, hWp], hm.2⟩)
      refine weakC (seqC (hm1.pin _) h1 h2) (fun _ _ _ hp => hp) ?_ (by simp) ?_
      · have he : (List.map (WiredProduct.port b1 L) reg1).take 1 = [Idx.enable d a Q b1] := by
          rw [enable_eq]; rfl
        simp only [List.map_cons, List.map_nil, Atom.ev, R1, Rp, rPre, cRev, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append,  List.getD_cons_succ,
          List.getD_cons_zero]
        simp only [encGtL, encGt, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [he]
        rfl
      · simp [TW5.argsLmax, Atom.lmax]
    refine weakC (rePin (E' := Rp.reverse) (by rfl) <| bindR (R := Rp) (H := H) .add (av 22) (al 1)
      (by simp [Atom.WS]) trivial (by rfl) (s := ((d + 3 + 1 : ℕ) : ℤ)) (by exact op_add (d + 3) 1)
      (fit_sz (y := d + 4) (c := 0) (by omega)) (letR (R := R1) (hH := hHp) hTW hTP)) (fun _ _ _ hp => hp) rfl ?_ ?_
    · simp only [encL, List.length_map, hr1l]; omega
    · have s1 : (b1 + L).size ≤ (nPre d a Q base).size := size_mono (by simp [nPre, hb1, hL, hWp, hgates])
      simp only [max_le_iff, TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
      omega
  refine weakC (hP d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA Hc hH (tailC TWd TPt) _ _ _ hb)
    (fun _ _ _ hp => hp) rfl ?_ ?_
  · rw [hExl]
    have hP3 : 1 ≤ (Wp + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hwp3 : Wp ≤ (Wp + 1) ^ 3 := le_trans (Nat.le_succ Wp) (Nat.le_self_pow (by norm_num) _)
    have e1 : CWd * (d + 3 + (4 + d * 20 + 180) + 2) * (Wp + 1) ^ 3 ≤ CWd * 189 * ((d + 3) * (Wp + 1) ^ 3) := by
      have : d + 3 + (4 + d * 20 + 180) + 2 ≤ 189 * (d + 3) := by omega
      calc CWd * (d + 3 + (4 + d * 20 + 180) + 2) * (Wp + 1) ^ 3 ≤ CWd * (189 * (d + 3)) * (Wp + 1) ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
        _ = CWd * 189 * ((d + 3) * (Wp + 1) ^ 3) := by ring
    have e2 : 7 * Wp ≤ 7 * ((d + 3) * (Wp + 1) ^ 3) := Nat.mul_le_mul_left _ (by nlinarith)
    have e3 : CP * ((d + 1) * (Wp + 1) ^ 2 + gates.length) ≤ CP * ((d + 3) * (Wp + 1) ^ 3 + gates.length + 1) :=
      Nat.mul_le_mul_left _ (by
        have : (d + 1) * (Wp + 1) ^ 2 ≤ (d + 3) * (Wp + 1) ^ 3 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
        omega)
    have e4 : 1 ≤ (d + 3) * (Wp + 1) ^ 3 := by nlinarith
    nlinarith
  · have s1 : ((d + 3) * Wp + CWd * (d + 3 + Ex.length + 2) * (Wp + 1) ^ 3).size ≤
        ((d + 3) * Wp + 4 * (CP + CWd + CPt + 64) * 512 * ((d + 3) * (Wp + 1) ^ 3)).size := by
      apply size_mono
      rw [hExl]
      have : CWd * (d + 3 + (4 + d * 20 + 180) + 2) * (Wp + 1) ^ 3 ≤ CWd * 189 * ((d + 3) * (Wp + 1) ^ 3) := by
        have : d + 3 + (4 + d * 20 + 180) + 2 ≤ 189 * (d + 3) := by omega
        calc CWd * (d + 3 + (4 + d * 20 + 180) + 2) * (Wp + 1) ^ 3 ≤ CWd * (189 * (d + 3)) * (Wp + 1) ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
          _ = CWd * 189 * ((d + 3) * (Wp + 1) ^ 3) := by ring
      have hc : CWd * 189 ≤ 4 * (CP + CWd + CPt + 64) * 512 := by nlinarith
      have := Nat.mul_le_mul_right ((d + 3) * (Wp + 1) ^ 3) hc
      omega
    have s2 : (d + 4).size ≤ (2 * d + 3).size + 1 := by
      have := size_mono (show d + 4 ≤ 2 * (2 * d + 3) by omega)
      have h2 : (2 * (2 * d + 3)).size ≤ (2 * d + 3).size + 1 := by
        rw [Nat.size_le]; have := Nat.lt_size_self (2 * d + 3); rw [pow_succ]; omega
      omega
    simp only [max_le_iff]; omega

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

