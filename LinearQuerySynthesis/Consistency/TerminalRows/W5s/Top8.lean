import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Top7
set_option autoImplicit false

/-! Supporting definitions and lemmas (`hPre2_E`, `hPre2_P`, `hPre2_Ep`, `hPre2_hm`, `op_monus'`, `op_add'`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TermTwin RecordTerminalRead TW5

section Acc

variable {d a Q B K₁ : ℕ} {Hc : Mem → Prop} {aE aG aP aEp aCd : ℕ} {m : Mem}

theorem hPre2_E (h : hPre2 d a Q B K₁ Hc aE aG aP aEp aCd m) :
    HeapAt m aE (TwinLX.encLEs ((RecordTerminalIndex.es (Idx.W d a) d Q).map Refined.LX.LE.e)) := by
  unfold hPre2 hPre at h; exact h.1.1.1.1.2
theorem hPre2_P (h : hPre2 d a Q B K₁ Hc aE aG aP aEp aCd m) : HeapAt m aP (pwL d a K₁) := by
  unfold hPre2 at h; exact h.1.1.2
theorem hPre2_Ep (h : hPre2 d a Q B K₁ Hc aE aG aP aEp aCd m) : HeapAt m aEp (EpL a Q B) := by
  unfold hPre2 at h; exact h.1.2

theorem hPre2_hm (hH : HM Hc) : HM (hPre2 d a Q B K₁ Hc aE aG aP aEp aCd) := by
  intro m m' ht h
  unfold hPre2 hPre at h ⊢
  exact ⟨⟨⟨⟨⟨hH m m' ht h.1.1.1.1.1, heapAt_mono ht h.1.1.1.1.2⟩, heapAt_mono ht h.1.1.1.2⟩,
    heapAt_mono ht h.1.1.2⟩, heapAt_mono ht h.1.2⟩, heapAt_mono ht h.2⟩

end Acc

theorem op_monus' (x y y' : ℕ) (h : y' = y) : Op.app .monus (x : ℤ) (y' : ℤ) = ((x - y : ℕ) : ℤ) := by
  subst h; exact op_monus x y'

theorem op_add' (x y y' : ℕ) (h : y' = y) : Op.app .add (x : ℤ) (y' : ℤ) = ((x + y : ℕ) : ℤ) := by
  subst h; exact op_add x y'

theorem pw_getD {d a K₁ i : ℕ} (hi : i < eP d a K₁ + 1) :
    ((List.range (eP d a K₁ + 1)).map (2 ^ ·)).getD i 0 = 2 ^ i := pow_getD' hi

theorem portTake_v : ∃ (T : LProg) (C : ℕ), ∀ (b L h aX nX : ℕ) (X : List ℕ), X.length = nX →
    IsTwin T 5 (fun xs m => xs = [(b : ℤ), (L : ℤ), (aX : ℤ), (nX : ℤ), (h : ℤ)] ∧ HeapAt m aX (encL X))
      (fun _ _ => encL ((X.map (WiredProduct.port b L)).take h)) (fun _ => C * (h + 1))
      (fun _ => (b + L).size + C) := by
  obtain ⟨T, C, hT⟩ := portTake_twin
  exact ⟨T, C, fun b L h aX nX X hX => hX ▸ hT b L h aX X⟩

theorem rows_v : ∃ (T : LProg) (C : ℕ), ∀ (fst : Bool) (K₁ K₂ z o d b0 cost L2 aO aP nP nR nO : ℕ)
    (O : List ℕ), K₁ ≤ nP → O.length = nO →
    IsTwin T 13 (fun xs m => xs = [((if fst then 1 else 0 : ℕ) : ℤ), (K₁ : ℤ), (K₂ : ℤ), (z : ℤ), (o : ℤ),
        (d : ℤ), (b0 : ℤ), (cost : ℤ), (L2 : ℤ), (aO : ℤ), (nO : ℤ), (aP : ℤ), (nR : ℤ)] ∧
        HeapAt m aO (encL O) ∧ HeapAt m aP (encL ((List.range nP).map (2 ^ ·))))
      (fun _ _ => (List.range nR).flatMap fun i => encL (rowG fst d K₁ K₂ b0 cost L2 z o O i))
      (fun _ => C * (nR + 1) * (K₁ + K₂ + 1)) (fun _ => (rowCap d b0 cost L2 z o).size + C) := by
  obtain ⟨T, C, hT⟩ := rows_twin
  exact ⟨T, C, fun fst K₁ K₂ z o d b0 cost L2 aO aP nP nR nO O hK hO => hO ▸ hT fst K₁ K₂ z o d b0 cost L2 aO aP nP nR O hK⟩

/-- The work of the third prefix. -/
def wPre3 (d a K₁ K₂ : ℕ) : ℕ :=
  (d + 5) * (Idx.W d a + 1) ^ 3 + (RecordTerminalPayload.width a + 1) ^ 3 + (2 * d + 2) * (K₁ + K₂ + 1)

theorem prefix3_twin : ∃ (TWd TCl TPt TRw : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA : ℕ)
    (Hc : Mem → Prop), HM Hc → ∀ (aE aG aP aEp aCd : ℕ) (body : LProg) (out : List ℤ) (wB bB : ℕ),
    (∀ aR0 aR2 aH aI aJ aRo aRT aRF : ℕ, IsTwin body 93
      (Pin (rPre3 d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG aP aEp aCd
        aR0 aR2 aH aI aJ aRo aRT aRF).reverse
        (hPre3 d a Q B K₁ K₂ base z o Hc aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF))
      (fun _ _ => out) (fun _ => wB) (fun _ => bB)) →
    IsTwin (pre3P TWd TCl TPt TRw body) 63
      (Pin (rPre2 d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG aP aEp aCd).reverse
        (hPre2 d a Q B K₁ Hc aE aG aP aEp aCd))
      (fun _ _ => out) (fun _ => wB + C * wPre3 d a K₁ K₂)
      (fun _ => max bB (((d + 3) * Idx.W d a + C * wPre3 d a K₁ K₂).size +
        (3 * RecordTerminalPayload.width a + C * wPre3 d a K₁ K₂).size +
        (rowCap d (nPre d a Q base + 1) (RecordTerminalBatch.cost a Q B)
          (RecordTerminalPayload.width a * 3 + (RecordTerminalPayload.code a Q B).length) z o).size +
        (K₁ + K₂ + d + 5).size + C)) := by
  obtain ⟨TWd, CWd, hWd⟩ := word_twin
  obtain ⟨TCl, CCl, hCl⟩ := clog_twin
  obtain ⟨TPt, CPt, hPt⟩ := portTake_v
  obtain ⟨TRw, CRw, hRw⟩ := rows_v
  refine ⟨TWd, TCl, TPt, TRw, 512 * (CWd + CCl + CPt + CRw + 64),
    fun d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA Hc hH aE aG aP aEp aCd body out wB bB hb => ?_⟩
  have hH2 : HM (hPre2 d a Q B K₁ Hc aE aG aP aEp aCd) := hPre2_hm hH
  have hWp1 : 1 ≤ Idx.W d a := by simp [Idx.W, RecordTerminalIndex.width]
  have hW1 : 1 ≤ RecordTerminalPayload.width a := by simp [RecordTerminalPayload.width]
  have hEl : (TwinLX.encLEs ((RecordTerminalIndex.es (Idx.W d a) d Q).map Refined.LX.LE.e)).length = 4 + d * 20 + 180 := by
    rw [encIdx_eq]; simp [blkV, idxTailT_len]; ring
  have hEpl : (EpL a Q B).length = 196 := by rw [EpL, encPay_eq _ a Q B 0 0 0, List.length_map, payT_len]
  have hhI : hI d a < eP d a K₁ + 1 := by have := hI_le d a; simp [eP]; omega
  have hKP : K₁ ≤ eP d a K₁ + 1 := by simp [eP]; omega
  have hdP : d < eP d a K₁ + 1 := by simp [eP]; omega
  have hclog : (clogL d).length = Nat.clog 2 (d + 1) := clog_count d
  have hpwl : (pwL d a K₁).length = eP d a K₁ + 1 := by simp [pwL, encL]
  have hRol : (encL (RecordTerminalPayload.out a Q B)).length = RecordTerminalPayload.width a := by
    simp [encL, out_length]
  let R0 := rPre2 d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG aP aEp aCd
  let es := RecordTerminalIndex.es (Idx.W d a) d Q
  let b1 := base + RecordTerminalPayload.width a
  let L := (d + 3) * Idx.W d a + (RecordTerminalIndex.gates d a Q).length
  have hpwi : hI d a < ((List.range (eP d a K₁ + 1)).map (2 ^ ·)).length := by
    simp only [List.length_map, List.length_range]; exact hhI
  refine weakC (rePin (E' := R0.reverse) (by rfl) <|
    letR (R := R0) (hH := hH2)
      (weakC (callP (pin_of (hWd (Idx.W d a) (d + 3) (d + 3) aE es (es_ok _ d Q) hWp1 (by simp [es, RecordTerminalIndex.es])))
        [av 21, av 22, av 30, av 28, av 22] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hPre2_E hm⟩)) (fun _ _ _ hp => hp) (rfl : _ = encL (regW d a Q (d + 3))) le_rfl le_rfl)
    (fun aR0 =>
    bindR .add (av 22) (al 2) (by simp [Atom.WS]) trivial (by rfl) (s := ((d + 5 : ℕ) : ℤ))
      (by exact op_add (d + 3) 2) (fit_sz (y := K₁ + K₂ + d + 5) (c := 0) (by omega)) <|
    letR (hH := hH2.and aR0 _)
      (weakC (callP (pin_of (hWd (Idx.W d a) (d + 3) (d + 5) aE es (es_ok _ d Q) hWp1 (by simp [es, RecordTerminalIndex.es])))
        [av 21, av 22, av 30, av 28, av 66] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hPre2_E hm.1⟩)) (fun _ _ _ hp => hp) (rfl : _ = encL (regW d a Q (d + 5))) le_rfl le_rfl)
    (fun aR2 =>
    letR (hH := (hH2.and aR0 _).and aR2 _)
      (weakC (callP (pin_of (hCl d aP (eP d a K₁ + 1) hdP)) [av 0, av 44] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hPre2_P hm.1.1⟩)) (fun _ _ _ hp => hp) (rfl : _ = clogL d) le_rfl le_rfl)
    (fun aH =>
    letR (hH := ((hH2.and aR0 _).and aR2 _).and aH _)
      (weakC (callP (pin_of (hPt b1 L (clogL d).length aR0 (encL (regW d a Q (d + 3))).length (regW d a Q (d + 3))
          (by simp [encL])))
        [av 27, av 36, av 65, av 63, av 70] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hm.1.1.2⟩)) (fun _ _ _ hp => hp) (by rw [hclog]; rfl) le_rfl le_rfl)
    (fun aI =>
    letR (hH := (((hH2.and aR0 _).and aR2 _).and aH _).and aI _)
      (weakC (callP (pin_of (hPt b1 L (clogL d).length aR2 (encL (regW d a Q (d + 5))).length (regW d a Q (d + 5))
          (by simp [encL])))
        [av 27, av 36, av 69, av 67, av 70] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hm.1.1.2⟩)) (fun _ _ _ hp => hp) (by rw [hclog]; rfl) le_rfl le_rfl)
    (fun aJ =>
    letR (hH := ((((hH2.and aR0 _).and aR2 _).and aH _).and aI _).and aJ _)
      (callP (pin_of (hWd (RecordTerminalPayload.width a) 3 3 aEp [RecordTerminalPayload.payload
          (RecordTerminalPayload.width a) a Q B] (pay_ok _ a Q B) hW1 (by simp)))
        [av 26, al 3, av 51, av 49, al 3] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hPre2_Ep hm.1.1.1.1.1⟩))
    (fun aRo =>
    bindR .monus (av 5) (av 79) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((K₂ - RecordTerminalPayload.width a : ℕ) : ℤ)) (by exact op_monus' K₂ _ _ hRol)
      (fit_sz (y := K₁ + K₂ + d + 5) (c := 0) (by omega)) <|
    bindR .sub (av 5) (av 82) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((min K₂ (RecordTerminalPayload.width a) : ℕ) : ℤ)) (by exact op_min K₂ _)
      (fit_sz (y := K₁ + K₂ + d + 5) (c := 0) (by have := Nat.min_le_left K₂ (RecordTerminalPayload.width a); omega)) <|
    bindR .add (av 4) (av 83) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((wq a K₁ K₂ : ℕ) : ℤ)) (by exact op_add K₁ _)
      (fit_sz (y := K₁ + K₂ + d + 5) (c := 0) (by have := Nat.min_le_left K₂ (RecordTerminalPayload.width a); simp [wq]; omega)) <|
    bindR .add (av 44) (av 73) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((aP + hI d a : ℕ) : ℤ)) (by exact op_add' aP _ _ (IL_length d a Q base))
      (fit_addr (fun m hm => TW5.heapAt_encL_lt (hPre2_P hm.1.1.1.1.1.1) hpwi)) <|
    hgetR (av 85) (by simp [Atom.WS]) (by rfl) (s := ((2 ^ hI d a : ℕ) : ℤ))
      (by exact fun m hm => by have := hget_encL (hPre2_P hm.1.1.1.1.1.1) hpwi; rwa [pw_getD hhI] at this) <|
    letR (hH := (((((hH2.and aR0 _).and aR2 _).and aH _).and aI _).and aJ _).and aRo _)
      (callP (pin_of (hRw true K₁ K₂ z o d (nPre d a Q base + 1) (RecordTerminalBatch.cost a Q B)
          (RecordTerminalPayload.width a * 3 + (RecordTerminalPayload.code a Q B).length) aRo aP (eP d a K₁ + 1)
          (2 ^ hI d a) (encL (RecordTerminalPayload.out a Q B)).length (RecordTerminalPayload.out a Q B) hKP
          (by simp [encL])))
        [al 1, av 4, av 5, av 7, av 8, av 0, av 59, av 58, av 57, av 81, av 79, av 44, av 86] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hm.2, hPre2_P hm.1.1.1.1.1.1⟩))
    (fun aRT =>
    letR (hH := ((((((hH2.and aR0 _).and aR2 _).and aH _).and aI _).and aJ _).and aRo _).and aRT _)
      (callP (pin_of (hRw false K₁ K₂ z o d (nPre d a Q base + 1) (RecordTerminalBatch.cost a Q B)
          (RecordTerminalPayload.width a * 3 + (RecordTerminalPayload.code a Q B).length) aRo aP (eP d a K₁ + 1)
          (2 ^ hI d a) (encL (RecordTerminalPayload.out a Q B)).length (RecordTerminalPayload.out a Q B) hKP
          (by simp [encL])))
        [al 0, av 4, av 5, av 7, av 8, av 0, av 59, av 58, av 57, av 81, av 79, av 44, av 86] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hm.1.2, hPre2_P hm.1.1.1.1.1.1.1⟩))
    (fun aRF => rePin (by rfl) (hb aR0 aR2 aH aI aJ aRo aRT aRF))))))))))
    (fun _ _ _ hp => hp) rfl ?_ ?_
  · have hEl' : (TwinLX.encLEs (List.map Refined.LX.LE.e es)).length = 4 + d * 20 + 180 := hEl
    have hEp' : (TwinLX.encLEs (List.map Refined.LX.LE.e
        [RecordTerminalPayload.payload (RecordTerminalPayload.width a) a Q B])).length = 196 := hEpl
    have hr3 : (encL (regW d a Q (d + 3))).length = Idx.W d a := by simp [encL, regW_length]
    have hr5 : (encL (regW d a Q (d + 5))).length = Idx.W d a := by simp [encL, regW_length]
    have hro : (encL (wout (RecordTerminalPayload.width a) 3
        (letsProg 3 [RecordTerminalPayload.payload (RecordTerminalPayload.width a) a Q B])
        (letsReg 3 [RecordTerminalPayload.payload (RecordTerminalPayload.width a) a Q B] 3))).length =
        RecordTerminalPayload.width a := by simp [encL, wout_length]
    have hrt := rowsL_length true d a Q B K₁ K₂ base z o
    have hrf := rowsL_length false d a Q B K₁ K₂ base z o
    simp only [rowsL] at hrt hrf
    rw [hEl', hEp', hr3, hr5, hro, hrt, hrf, hclog, IL_length, JL_length]
    have hcl := clog_le d
    have hhl := hI_le d a
    have hph := pow_hI d a
    have hwq : wq a K₁ K₂ ≤ K₁ + K₂ := by have := Nat.min_le_left K₂ (RecordTerminalPayload.width a); simp only [wq]; omega
    set Y := wPre3 d a K₁ K₂ with hY
    have hY1 : (d + 5) * (Idx.W d a + 1) ^ 3 ≤ Y := by simp [hY, wPre3]; omega
    have hY2 : (RecordTerminalPayload.width a + 1) ^ 3 ≤ Y := by simp [hY, wPre3]; omega
    have hY3 : (2 * d + 2) * (K₁ + K₂ + 1) ≤ Y := by simp [hY, wPre3]
    have hP1 : 1 ≤ (Idx.W d a + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hP2 : 1 ≤ (RecordTerminalPayload.width a + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hWpY : Idx.W d a ≤ Y := le_trans (le_trans (Nat.le_succ _) (Nat.le_self_pow (by norm_num) _))
      (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hY1)
    have hWY : RecordTerminalPayload.width a ≤ Y :=
      le_trans (le_trans (Nat.le_succ _) (Nat.le_self_pow (by norm_num) _)) hY2
    have hdY : d + 5 ≤ Y := le_trans (Nat.le_mul_of_pos_right _ hP1) hY1
    have f1 : CWd * (d + 3 + (4 + d * 20 + 180) + 2) * (Idx.W d a + 1) ^ 3 ≤ CWd * 42 * Y := by
      calc CWd * (d + 3 + (4 + d * 20 + 180) + 2) * (Idx.W d a + 1) ^ 3
          ≤ CWd * (42 * (d + 5)) * (Idx.W d a + 1) ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = CWd * 42 * ((d + 5) * (Idx.W d a + 1) ^ 3) := by ring
        _ ≤ CWd * 42 * Y := Nat.mul_le_mul_left _ hY1
    have f5 : CWd * (3 + 196 + 2) * (RecordTerminalPayload.width a + 1) ^ 3 ≤ CWd * 201 * Y :=
      Nat.mul_le_mul_left _ hY2
    have f3 : CCl * (d + 1) ≤ CCl * Y := Nat.mul_le_mul_left _ (by omega)
    have f4 : CPt * (Nat.clog 2 (d + 1) + 1) ≤ CPt * Y := Nat.mul_le_mul_left _ (by omega)
    have f6 : CRw * (2 ^ hI d a + 1) * (K₁ + K₂ + 1) ≤ CRw * Y := by
      rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
      exact le_trans (Nat.mul_le_mul_right _ (show 2 ^ hI d a + 1 ≤ 2 * d + 2 by omega)) hY3
    have f7 : 2 ^ hI d a * wq a K₁ K₂ ≤ Y :=
      le_trans (Nat.mul_le_mul (show 2 ^ hI d a ≤ 2 * d + 2 by omega) (show wq a K₁ K₂ ≤ K₁ + K₂ + 1 by omega)) hY3
    have g1 : Nat.clog 2 (d + 1) ≤ Y := by omega
    have g2 : hI d a ≤ Y := by omega
    generalize CWd * (d + 3 + (4 + d * 20 + 180) + 2) * (Idx.W d a + 1) ^ 3 = A at f1 ⊢
    generalize CWd * (3 + 196 + 2) * (RecordTerminalPayload.width a + 1) ^ 3 = Bt at f5 ⊢
    generalize CRw * (2 ^ hI d a + 1) * (K₁ + K₂ + 1) = Ct at f6 ⊢
    generalize 2 ^ hI d a * wq a K₁ K₂ = Dt at f7 ⊢
    generalize CCl * (d + 1) = Et at f3 ⊢
    generalize CPt * (Nat.clog 2 (d + 1) + 1) = Ft at f4 ⊢
    have e1 : CWd * 42 * Y = 42 * (CWd * Y) := by ring
    have e2 : CWd * 201 * Y = 201 * (CWd * Y) := by ring
    have e3 : 512 * (CWd + CCl + CPt + CRw + 64) * Y =
        512 * (CWd * Y) + 512 * (CCl * Y) + 512 * (CPt * Y) + 512 * (CRw * Y) + 32768 * Y := by ring
    rw [e1] at f1
    rw [e2] at f5
    rw [e3]
    omega
  · have hEl' : (TwinLX.encLEs (List.map Refined.LX.LE.e es)).length = 4 + d * 20 + 180 := hEl
    have hEp' : (TwinLX.encLEs (List.map Refined.LX.LE.e
        [RecordTerminalPayload.payload (RecordTerminalPayload.width a) a Q B])).length = 196 := hEpl
    rw [hEl', hEp']
    set Y := wPre3 d a K₁ K₂ with hY
    have hY1 : (d + 5) * (Idx.W d a + 1) ^ 3 ≤ Y := by simp [hY, wPre3]; omega
    have hY2 : (RecordTerminalPayload.width a + 1) ^ 3 ≤ Y := by simp [hY, wPre3]; omega
    set C := 512 * (CWd + CCl + CPt + CRw + 64) with hC
    have f1 : CWd * (d + 3 + (4 + d * 20 + 180) + 2) * (Idx.W d a + 1) ^ 3 ≤ C * Y := by
      calc CWd * (d + 3 + (4 + d * 20 + 180) + 2) * (Idx.W d a + 1) ^ 3
          ≤ CWd * (42 * (d + 5)) * (Idx.W d a + 1) ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = (CWd * 42) * ((d + 5) * (Idx.W d a + 1) ^ 3) := by ring
        _ ≤ C * Y := Nat.mul_le_mul (by omega) hY1
    have f5 : CWd * (3 + 196 + 2) * (RecordTerminalPayload.width a + 1) ^ 3 ≤ C * Y :=
      Nat.mul_le_mul (by omega) hY2
    have s1 := size_mono (show (d + 3) * Idx.W d a + CWd * (d + 3 + (4 + d * 20 + 180) + 2) * (Idx.W d a + 1) ^ 3 ≤
      (d + 3) * Idx.W d a + C * Y by omega)
    have s2 := size_mono (show 3 * RecordTerminalPayload.width a + CWd * (3 + 196 + 2) *
      (RecordTerminalPayload.width a + 1) ^ 3 ≤ 3 * RecordTerminalPayload.width a + C * Y by omega)
    have s3 := size_mono (show d + 1 ≤ K₁ + K₂ + d + 5 by omega)
    have s4 := size_mono (show b1 + L ≤ rowCap d (nPre d a Q base + 1) (RecordTerminalBatch.cost a Q B)
      (RecordTerminalPayload.width a * 3 + (RecordTerminalPayload.code a Q B).length) z o by
        simp only [b1, L, rowCap, nPre]; omega)
    have hC64 : 64 ≤ C := by omega
    simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
      max_le_iff]
    constructorm* _ ∧ _
    all_goals first
      | exact le_max_left _ _
      | exact le_max_of_le_right (by omega)

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
