import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.PubA

set_option autoImplicit false

/-!
# The output words of the index circuit

`idw_twin`: `(Idx.refs d a Q base j).take h` (the first `h` ports of output word `j` of the index
circuit): `idword` at `h = Idx.h d`, `[enable]` at `j = 1`, `h = 1`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open IBC IBC.LP SLC TwinRC TW5 ConnTwin RecordTerminalRead WExp

/-- `[d, a, Q, base, h, j]`: the first `h` ports of output word `j` of the index circuit. -/
def idwP (TE TW TWd TT : LProg) : LProg :=
  .bind .add (av 1) (al 2) <| .bind .mul (av 6) (al 40) <| .bind .add (av 7) (al 2) <|
  .bind .add (av 0) (al 3) <| .bind .mul (av 9) (av 8) <|
  matP 11 (shiftP (TE.call 3 11 [av 8, av 0, av 2]) 11 1) <|
  matP 14 (shiftP (TW.call 4 14 [av 8, av 9, av 13, av 11]) 14 1) <|
  .bind .div (av 14) (al 3) <| .bind .add (av 10) (av 17) <| .bind .add (av 9) (av 5) <|
  matP 20 (shiftP (TWd.call 5 20 [av 8, av 9, av 13, av 11, av 19]) 20 1) <|
  TT.call 5 23 [av 3, av 18, av 22, av 8, av 4]

theorem work_idw (CE CW CWd CT d IW lE lG h : ℕ) (hlE : lE ≤ CE * (d + 1))
    (hlG : 3 * lG ≤ CW * (d + 3 + lE + 1) * (IW + 1) ^ 2) :
    CE * (d + 1) + 7 * lE + (CW * (d + 3 + lE + 1) * (IW + 1) ^ 2 + 7 * (3 * lG) +
      (CWd * (d + 3 + lE + 2) * (IW + 1) ^ 3 + 7 * IW + CT * (h + 1) + 10 + 1 + 1 + 1) + 10) + 10 +
        1 + 1 + 1 + 1 + 1 ≤
      (8 * CE + 8 * CW * (4 + CE) + CWd * (5 + CE) + 60) * ((d + 1) * (IW + 1) ^ 3) + CT * (h + 1) := by
  set X := (d + 1) * (IW + 1) ^ 3 with hX
  have hI1 : 1 ≤ (IW + 1) := by omega
  have hX1 : d + 1 ≤ X := Nat.le_mul_of_pos_right _ (by positivity)
  have hX0 : 1 ≤ X := le_trans (by omega) hX1
  have hIW : IW ≤ X := by
    have : IW ≤ (IW + 1) ^ 3 := by nlinarith
    exact le_trans this (Nat.le_mul_of_pos_left _ (by omega))
  have hA : d + 3 + lE + 1 ≤ (4 + CE) * (d + 1) := by nlinarith
  have hA2 : d + 3 + lE + 2 ≤ (5 + CE) * (d + 1) := by nlinarith
  have hB : CW * (d + 3 + lE + 1) * (IW + 1) ^ 2 ≤ CW * (4 + CE) * X := by
    have h := Nat.mul_le_mul_right ((IW + 1) ^ 2) (Nat.mul_le_mul_left CW hA)
    have h2 : (IW + 1) ^ 2 ≤ (IW + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    calc _ ≤ _ := h
      _ ≤ CW * ((4 + CE) * (d + 1)) * (IW + 1) ^ 3 := Nat.mul_le_mul_left _ h2
      _ = CW * (4 + CE) * X := by rw [hX]; ring
  have hC : CWd * (d + 3 + lE + 2) * (IW + 1) ^ 3 ≤ CWd * (5 + CE) * X := by
    have h := Nat.mul_le_mul_right ((IW + 1) ^ 3) (Nat.mul_le_mul_left CWd hA2)
    calc _ ≤ _ := h
      _ = CWd * (5 + CE) * X := by rw [hX]; ring
  have hE : CE * (d + 1) ≤ CE * X := Nat.mul_le_mul_left _ hX1
  have hG : 3 * lG ≤ CW * (4 + CE) * X := le_trans hlG hB
  have e : (8 * CE + 8 * CW * (4 + CE) + CWd * (5 + CE) + 60) * X =
      8 * (CE * X) + 8 * (CW * (4 + CE) * X) + CWd * (5 + CE) * X + 60 * X := by ring
  rw [e]
  have h7 : 7 * lE ≤ 7 * (CE * X) := Nat.mul_le_mul_left _ (le_trans hlE hE)
  omega

theorem lp_bound (CE CW CWd CT d IW lE lG : ℕ) (hlE : lE ≤ CE * (d + 1))
    (hlG : 3 * lG ≤ CW * (d + 3 + lE + 1) * (IW + 1) ^ 2) :
    (d + 3) * IW + lG ≤ (8 * CE + 8 * CW * (4 + CE) + CWd * (5 + CE) + CT + 60) * ((d + 1) * (IW + 1) ^ 3) := by
  set X := (d + 1) * (IW + 1) ^ 3 with hX
  have hI : IW ≤ (IW + 1) ^ 3 := by nlinarith
  have hdI : (d + 3) * IW ≤ 3 * X := by
    calc (d + 3) * IW ≤ (3 * (d + 1)) * (IW + 1) ^ 3 := Nat.mul_le_mul (by omega) hI
      _ = 3 * X := by rw [hX]; ring
  have hA : d + 3 + lE + 1 ≤ (4 + CE) * (d + 1) := by nlinarith
  have hB : CW * (d + 3 + lE + 1) * (IW + 1) ^ 2 ≤ CW * (4 + CE) * X := by
    have h := Nat.mul_le_mul_right ((IW + 1) ^ 2) (Nat.mul_le_mul_left CW hA)
    have h2 : (IW + 1) ^ 2 ≤ (IW + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    calc _ ≤ _ := h
      _ ≤ CW * ((4 + CE) * (d + 1)) * (IW + 1) ^ 3 := Nat.mul_le_mul_left _ h2
      _ = CW * (4 + CE) * X := by rw [hX]; ring
  have e : (8 * CE + 8 * CW * (4 + CE) + CWd * (5 + CE) + CT + 60) * X =
      8 * (CE * X) + 8 * (CW * (4 + CE) * X) + CWd * (5 + CE) * X + CT * X + 60 * X := by ring
  rw [e]
  omega

theorem wd_bound (CE CW CWd CT d IW lE : ℕ) (hlE : lE ≤ CE * (d + 1)) :
    (d + 3) * IW + CWd * (d + 3 + lE + 2) * (IW + 1) ^ 3 ≤
      (8 * CE + 8 * CW * (4 + CE) + CWd * (5 + CE) + CT + 60) * ((d + 1) * (IW + 1) ^ 3) := by
  set X := (d + 1) * (IW + 1) ^ 3 with hX
  have hI : IW ≤ (IW + 1) ^ 3 := le_trans (Nat.le_succ IW) (Nat.le_self_pow (by norm_num) _)
  have hdI : (d + 3) * IW ≤ 3 * X := by
    calc (d + 3) * IW ≤ (3 * (d + 1)) * (IW + 1) ^ 3 := Nat.mul_le_mul (by omega) hI
      _ = 3 * X := by rw [hX]; ring
  have hA2 : d + 3 + lE + 2 ≤ (5 + CE) * (d + 1) := by nlinarith
  have hC : CWd * (d + 3 + lE + 2) * (IW + 1) ^ 3 ≤ CWd * (5 + CE) * X := by
    have h := Nat.mul_le_mul_right ((IW + 1) ^ 3) (Nat.mul_le_mul_left CWd hA2)
    calc _ ≤ _ := h
      _ = CWd * (5 + CE) * X := by rw [hX]; ring
  have e : (8 * CE + 8 * CW * (4 + CE) + CWd * (5 + CE) + CT + 60) * X =
      8 * (CE * X) + 8 * (CW * (4 + CE) * X) + CWd * (5 + CE) * X + CT * X + 60 * X := by ring
  rw [e]
  omega

theorem idw_twin (K : IdxK) : ∃ (T : LProg) (C : ℕ), ∀ (d a Q base h j : ℕ), j < 3 →
    IsTwin T 6 (fun xs _ => xs = [(d : ℤ), (a : ℤ), (Q : ℤ), (base : ℤ), (h : ℤ), (j : ℤ)])
      (fun _ _ => encL ((Idx.refs d a Q base j).take h))
      (fun _ => C * ((d + 1) * (iw a + 1) ^ 3) + C * (h + 1))
      (fun _ => (base + C * ((d + 1) * (iw a + 1) ^ 3)).size + C) := by
  obtain ⟨TWd, CWd, hWd⟩ := word_twin
  obtain ⟨TT, CT, hT⟩ := portTake_twin
  refine ⟨idwP K.TE K.TW TWd TT, 8 * K.CE + 8 * K.CW * (4 + K.CE) + CWd * (5 + K.CE) + CT + 60,
    fun d a Q base h j hj => ?_⟩
  set IW := iw a with hIW
  set es := RecordTerminalIndex.es IW d Q with hes
  set vE := TwinLX.encLEs (es.map Refined.LX.LE.e) with hvE
  set gI := RecordTerminalIndex.gates d a Q with hgI
  set X := wout IW (d + 3) (letsProg (d + 3) es) (letsReg (d + 3) es (d + 3 + j)) with hXw
  set Lp := (d + 3) * IW + gI.length with hLp
  set CC := 8 * K.CE + 8 * K.CW * (4 + K.CE) + CWd * (5 + K.CE) + CT + 60 with hCC
  set cap := base + CC * ((d + 1) * (IW + 1) ^ 3) with hcap
  have hIW2 : 2 ≤ IW := by simp only [hIW, iw]; omega
  have hIWe : IW = (a + 2) * 40 + 2 := by simp only [hIW, iw]
  have hlE : vE.length ≤ K.CE * (d + 1) := lE_le K d a Q
  have hlG : 3 * gI.length ≤ K.CW * (d + 3 + vE.length + 1) * (IW + 1) ^ 2 := lG_le K d a Q
  have hXl : X.length = IW := wout_length _ _ _ _
  have hesl : es.length = 3 := rfl
  -- bounds used by the fits
  have hXc : (d + 1) * (IW + 1) ^ 3 ≤ CC * ((d + 1) * (IW + 1) ^ 3) := Nat.le_mul_of_pos_left _ (by omega)
  have hLpc' : Lp ≤ CC * ((d + 1) * (IW + 1) ^ 3) := by
    have := lp_bound K.CE K.CW CWd CT d IW vE.length gI.length hlE hlG
    rw [hLp, hCC]; exact this
  have hLpc : Lp ≤ cap := le_trans hLpc' (Nat.le_add_left _ _)
  let H0 : Mem → Prop := fun _ => True
  have hH0 : HM H0 := hm_true
  let E11 : List ℤ := [(d : ℤ), (a : ℤ), (Q : ℤ), (base : ℤ), (h : ℤ), (j : ℤ), ((a + 2 : ℕ) : ℤ),
    (((a + 2) * 40 : ℕ) : ℤ), ((IW : ℕ) : ℤ), ((d + 3 : ℕ) : ℤ), (((d + 3) * IW : ℕ) : ℤ)]
  -- the ports
  have hP : ∀ aE aG aX : ℕ, IsTwin (TT.call 5 23 [av 3, av 18, av 22, av 8, av 4]) 23
      (Pin (E11 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encGtL gI).length : ℤ), ((aG + (encGtL gI).length : ℕ) : ℤ), (aG : ℤ)] ++
        [((gI.length : ℕ) : ℤ), ((Lp : ℕ) : ℤ), ((d + 3 + j : ℕ) : ℤ)] ++
        [((encL X).length : ℤ), ((aX + (encL X).length : ℕ) : ℤ), (aX : ℤ)])
        (fun m => ((H0 m ∧ HeapAt m aE vE) ∧ HeapAt m aG (encGtL gI)) ∧ HeapAt m aX (encL X)))
      (fun _ _ => encL ((X.map (WiredProduct.port base Lp)).take h)) (fun _ => CT * (h + 1))
      (fun _ => (base + Lp).size + CT) := by
    intro aE aG aX
    refine weakC (callP (pin_of (hT base Lp h aX X)) [av 3, av 18, av 22, av 8, av 4] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, hXl, encL, E11], hm.2⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
    have h0 : TW5.argsLmax [av 3, av 18, av 22, av 8, av 4] = 0 := by simp [TW5.argsLmax, Atom.lmax]
    rw [h0]; simp
  -- the output word
  have hWo : ∀ aE aG : ℕ, IsTwin (matP 20 (shiftP (TWd.call 5 20 [av 8, av 9, av 13, av 11, av 19]) 20 1) <|
        TT.call 5 23 [av 3, av 18, av 22, av 8, av 4]) 20
      (Pin (E11 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encGtL gI).length : ℤ), ((aG + (encGtL gI).length : ℕ) : ℤ), (aG : ℤ)] ++
        [((gI.length : ℕ) : ℤ), ((Lp : ℕ) : ℤ), ((d + 3 + j : ℕ) : ℤ)])
        (fun m => (H0 m ∧ HeapAt m aE vE) ∧ HeapAt m aG (encGtL gI)))
      (fun _ _ => encL ((X.map (WiredProduct.port base Lp)).take h))
      (fun _ => CWd * (d + 3 + vE.length + 2) * (IW + 1) ^ 3 + 7 * (encL X).length + CT * (h + 1) + 10)
      (fun _ => max (max (((d + 3) * IW + CWd * (d + 3 + vE.length + 2) * (IW + 1) ^ 3).size + CWd)
        (TW5.argsLmax [av 8, av 9, av 13, av 11, av 19])) ((base + Lp).size + CT)) := fun aE aG =>
    letP ((hH0.and aE vE).and aG (encGtL gI))
      (callP (hWd IW (d + 3) (d + 3 + j) aE es (idx_ok IW d Q) (by omega) (by rw [hesl]; omega))
        [av 8, av 9, av 13, av 11, av 19] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, E11, hvE], hm.1.2⟩))
      (fun aX => hP aE aG aX)
  have hX1 : d + 1 ≤ (d + 1) * (IW + 1) ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
  have hX27 : 27 * (d + 1) ≤ (d + 1) * (IW + 1) ^ 3 := by
    have : 27 ≤ (IW + 1) ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ (IW + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    nlinarith
  have hIX : IW ≤ (d + 1) * (IW + 1) ^ 3 :=
    le_trans (show IW ≤ (IW + 1) ^ 3 by nlinarith) (Nat.le_mul_of_pos_left _ (by omega))
  have hdIX : (d + 3) * IW ≤ cap := le_trans (Nat.le_add_right _ _) hLpc
  have hgc : gI.length ≤ cap := le_trans (Nat.le_add_left _ _) hLpc
  have hcapX : (d + 1) * (IW + 1) ^ 3 ≤ cap := le_trans hXc (Nat.le_add_left _ _)
  have hB3 : ∀ aE aG : ℕ, IsTwin (.bind .div (av 14) (al 3) <| .bind .add (av 10) (av 17) <|
        .bind .add (av 9) (av 5) <|
        matP 20 (shiftP (TWd.call 5 20 [av 8, av 9, av 13, av 11, av 19]) 20 1) <|
        TT.call 5 23 [av 3, av 18, av 22, av 8, av 4]) 17
      (Pin (E11 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)] ++
        [((encGtL gI).length : ℤ), ((aG + (encGtL gI).length : ℕ) : ℤ), (aG : ℤ)])
        (fun m => (H0 m ∧ HeapAt m aE vE) ∧ HeapAt m aG (encGtL gI))) _ _ _ := fun aE aG =>
    bindP .div (av 14) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((gI.length : ℕ) : ℤ))
      (by show Op.app .div (((encGtL gI).length : ℕ) : ℤ) ((3 : ℕ) : ℤ) = _
          rw [op_div, encGtL_len, Nat.mul_div_cancel_left _ (by norm_num)])
      (fit_sz (y := cap) (c := 0) hgc)
    (bindP .add (av 10) (av 17) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((Lp : ℕ) : ℤ))
      (by exact op_add _ _) (fit_sz (y := cap) (c := 0) hLpc)
    (bindP .add (av 9) (av 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((d + 3 + j : ℕ) : ℤ))
      (by exact op_add _ _) (fit_sz (y := cap) (c := 0) (by omega)) (rePin rfl (hWo aE aG))))
  have hWl : ∀ aE : ℕ, IsTwin (matP 14 (shiftP (K.TW.call 4 14 [av 8, av 9, av 13, av 11]) 14 1) <|
        .bind .div (av 14) (al 3) <| .bind .add (av 10) (av 17) <| .bind .add (av 9) (av 5) <|
        matP 20 (shiftP (TWd.call 5 20 [av 8, av 9, av 13, av 11, av 19]) 20 1) <|
        TT.call 5 23 [av 3, av 18, av 22, av 8, av 4]) 14
      (Pin (E11 ++ [(vE.length : ℤ), ((aE + vE.length : ℕ) : ℤ), (aE : ℤ)]) (fun m => H0 m ∧ HeapAt m aE vE))
      _ _ _ := fun aE =>
    letP (hH0.and aE vE)
      (callP (K.hW IW (d + 3) es aE) [av 8, av 9, av 13, av 11] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, E11, hvE, hes], hm.2, idx_ok _ _ _, by omega⟩))
      (fun aG => hB3 aE aG)
  have hEl := letP hH0 (E := E11)
    (callP (pinEq (H := fun _ => True) (K.hE IW d Q)) [av 8, av 0, av 2] rfl (by simp [Atom.WS])
      (fun m _ => ⟨by simp [argVals, Atom.ev, E11], trivial⟩)) hWl
  refine weakC (bindP (E := [(d : ℤ), (a : ℤ), (Q : ℤ), (base : ℤ), (h : ℤ), (j : ℤ)]) (H := H0) .add (av 1) (al 2)
    (by simp [Atom.WS]) trivial (by rfl) (s := ((a + 2 : ℕ) : ℤ)) (by exact op_add a 2)
    (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .mul (av 6) (al 40) (by simp [Atom.WS]) trivial (by rfl) (s := (((a + 2) * 40 : ℕ) : ℤ))
      (by exact op_mul _ 40) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .add (av 7) (al 2) (by simp [Atom.WS]) trivial (by rfl) (s := ((IW : ℕ) : ℤ))
      (by exact op_add _ 2) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .add (av 0) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((d + 3 : ℕ) : ℤ))
      (by exact op_add d 3) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .mul (av 9) (av 8) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := (((d + 3) * IW : ℕ) : ℤ))
      (by exact op_mul _ _) (fit_sz (y := cap) (c := 0) hdIX) (rePin rfl hEl))))))
    (fun _ _ _ hp => ⟨hp, trivial⟩) ?_ ?_ ?_
  · -- value
    show encL ((X.map (WiredProduct.port base Lp)).take h) = encL ((Idx.refs d a Q base j).take h)
    rfl
  · -- work
    rw [encGtL_len, show (encL X).length = IW by simp [encL, hXl], ← hes, ← hvE,
      show (wcirc IW (d + 3) (letsProg (d + 3) es)).length = gI.length from rfl]
    clear_value X gI vE es Lp cap IW
    have w := work_idw K.CE K.CW CWd CT d IW vE.length gI.length h hlE hlG
    have h1 : (8 * K.CE + 8 * K.CW * (4 + K.CE) + CWd * (5 + K.CE) + 60) * ((d + 1) * (IW + 1) ^ 3) ≤
        CC * ((d + 1) * (IW + 1) ^ 3) := Nat.mul_le_mul_right _ (by rw [hCC]; omega)
    have h2 : CT * (h + 1) ≤ CC * (h + 1) := Nat.mul_le_mul_right _ (by rw [hCC]; omega)
    omega
  · -- width
    have s1 : (2 * d + 3).size ≤ cap.size := size_mono (by omega)
    have s3 : (base + Lp).size ≤ cap.size := size_mono (by rw [hcap]; omega)
    have s2 : ((d + 3) * IW + CWd * (d + 3 + vE.length + 2) * (IW + 1) ^ 3).size ≤ cap.size := by
      apply size_mono
      have := wd_bound K.CE K.CW CWd CT d IW vE.length hlE
      rw [hcap, hCC]; omega
    have h1 : TW5.argsLmax [av 8, av 0, av 2] = 0 := by simp [TW5.argsLmax, Atom.lmax]
    have h2 : TW5.argsLmax [av 8, av 9, av 13, av 11] = 0 := by simp [TW5.argsLmax, Atom.lmax]
    have h3 : TW5.argsLmax [av 8, av 9, av 13, av 11, av 19] = 0 := by simp [TW5.argsLmax, Atom.lmax]
    have hc : K.CE + K.CW + CWd + CT ≤ CC := by
      have : 8 * K.CW ≤ 8 * K.CW * (4 + K.CE) := Nat.le_mul_of_pos_right _ (by omega)
      have : CWd ≤ CWd * (5 + K.CE) := Nat.le_mul_of_pos_right _ (by omega)
      rw [hCC]; omega
    simp only [max_le_iff, h1, h2, h3]
    clear_value X gI vE es Lp cap IW CC
    omega

end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis

