import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Top4
set_option autoImplicit false

/-! Supporting definitions and lemmas (`eP`, `pwL`, `EpL`, `rPre2`, `hPre2`, `pre2P`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TermTwin RecordTerminalRead TW5

/-- The exponent of the table of powers of two. -/
def eP (d a K₁ : ℕ) : ℕ := 5 * a + d + K₁ + 1

def pwL (d a K₁ : ℕ) : List ℤ := encL ((List.range (eP d a K₁ + 1)).map (2 ^ ·))

def EpL (a Q B : ℕ) : List ℤ :=
  TwinLX.encLEs ([RecordTerminalPayload.payload (RecordTerminalPayload.width a) a Q B].map Refined.LX.LE.e)

/-- The parameters after the second prefix, newest first. -/
def rPre2 (d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG aP aEp aCd : ℕ) : List ℤ :=
  let W := RecordTerminalPayload.width a
  let Lc := (RecordTerminalPayload.code a Q B).length
  let n := nPre d a Q base
  let cost := RecordTerminalBatch.cost a Q B
  [((n + 1 + (d + 1) * cost : ℕ) : ℤ), (((d + 1) * cost : ℕ) : ℤ), ((d + 1 : ℕ) : ℤ), ((n + 1 : ℕ) : ℤ),
    ((cost : ℕ) : ℤ), ((W * 3 + Lc : ℕ) : ℤ), ((W * 3 : ℕ) : ℤ), ((Lc : ℕ) : ℤ),
    (aCd : ℤ), ((aCd + (encGtL (RecordTerminalPayload.code a Q B)).length : ℕ) : ℤ),
    ((encGtL (RecordTerminalPayload.code a Q B)).length : ℤ),
    (aEp : ℤ), ((aEp + (EpL a Q B).length : ℕ) : ℤ), ((EpL a Q B).length : ℤ),
    ((2 ^ (5 * a) : ℕ) : ℤ), ((aP + 5 * a : ℕ) : ℤ), ((2 ^ a : ℕ) : ℤ), ((aP + a : ℕ) : ℤ),
    (aP : ℤ), ((aP + (pwL d a K₁).length : ℕ) : ℤ), ((pwL d a K₁).length : ℤ),
    ((eP d a K₁ : ℕ) : ℤ), ((5 * a + d + K₁ : ℕ) : ℤ), ((5 * a + d : ℕ) : ℤ)] ++
    rPre d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG

def hPre2 (d a Q B K₁ : ℕ) (Hc : Mem → Prop) (aE aG aP aEp aCd : ℕ) : Mem → Prop := fun m =>
  ((hPre d a Q Hc aE aG m ∧ HeapAt m aP (pwL d a K₁)) ∧ HeapAt m aEp (EpL a Q B)) ∧
    HeapAt m aCd (encGtL (RecordTerminalPayload.code a Q B))

def pre2P (TP TEp TW body : LProg) : LProg :=
  .bind .add (av 23) (av 0) <| .bind .add (av 39) (av 4) <| .bind .add (av 40) (al 1) <|
  matP 42 (shiftP (TP.call 1 42 [av 41]) 42 1) <|
  .bind .add (av 44) (av 1) <| .hget (av 45) <| .bind .add (av 44) (av 23) <| .hget (av 47) <|
  matP 49 (shiftP (TEp.call 6 49 [av 26, av 1, av 2, av 3, av 46, av 48]) 49 1) <|
  matP 52 (shiftP (TW.call 4 52 [av 26, al 3, av 51, av 49]) 52 1) <|
  .bind .div (av 52) (al 3) <| .bind .mul (av 26) (al 3) <| .bind .add (av 56) (av 55) <|
  .bind .add (av 57) (al 1) <| .bind .add (av 38) (al 1) <| .bind .add (av 0) (al 1) <|
  .bind .mul (av 60) (av 58) <| .bind .add (av 59) (av 61) body

theorem code_reads (a Q B : ℕ) :
    ∀ g ∈ RecordTerminalPayload.code a Q B,
      g.Reads (3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length) :=
  wcirc_reads (by simp [RecordTerminalPayload.width]) (letsProg_wwf (pay_ok _ a Q B))

/-- The bound of the numbers of the second prefix. -/
def nPre2 (d a Q B K₁ base : ℕ) : ℕ :=
  nPre d a Q base + 1 + (d + 1) * RecordTerminalBatch.cost a Q B + 5 * a + d + K₁ + 1

theorem prefix2_twin : ∃ (TP TEp TW : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA : ℕ)
    (Hc : Mem → Prop), HM Hc → ∀ (aE aG : ℕ) (body : LProg) (out : List ℤ) (wB bB : ℕ),
    (∀ aP aEp aCd : ℕ, IsTwin body 63
      (Pin (rPre2 d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG aP aEp aCd).reverse
        (hPre2 d a Q B K₁ Hc aE aG aP aEp aCd)) (fun _ _ => out) (fun _ => wB) (fun _ => bB)) →
    IsTwin (pre2P TP TEp TW body) 39
      (Pin (rPre d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG).reverse (hPre d a Q Hc aE aG))
      (fun _ _ => out) (fun _ => wB + C * (eP d a K₁ + (RecordTerminalPayload.width a + 1) ^ 2 + 1))
      (fun _ => max bB ((payCap (RecordTerminalPayload.width a) a Q B).size + (nPre2 d a Q B K₁ base).size + eP d a K₁ + C)) := by
  obtain ⟨TP, CP, hP⟩ := pow_twin
  obtain ⟨TEp, CEp, hEp⟩ := encPay_twin
  obtain ⟨TW, CW, hW⟩ := GateTwin.wcircLets_twin
  refine ⟨TP, TEp, TW, 64 * (CP + CEp + CW + 64) * 1024,
    fun d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA Hc hH aE aG body out wB bB hb => ?_⟩
  set W := RecordTerminalPayload.width a with hWd
  set code := RecordTerminalPayload.code a Q B with hcode
  set Lc := code.length with hLc
  set n := nPre d a Q base with hn
  set cost := RecordTerminalBatch.cost a Q B with hcost
  set e := eP d a K₁ with he
  set N2 := nPre2 d a Q B K₁ base with hN2
  have hcost' : cost = W * 3 + Lc + 1 := by rw [hcost, hLc, hcode, hWd, ← code_length]; ring
  have hN2e : N2 = n + 1 + (d + 1) * cost + 5 * a + d + K₁ + 1 := rfl
  have hee : e = 5 * a + d + K₁ + 1 := rfl
  have hWa : W = (5 * a + 3) * 200 + 4 := rfl
  have hnW : W ≤ n := by simp [hn, nPre]; omega
  have hW1 : 1 ≤ W := by omega
  have hpwl : (pwL d a K₁).length = e + 1 := by simp [pwL, encL, he]
  have hEpl : (EpL a Q B).length = 196 := by rw [EpL, encPay_eq W a Q B 0 0 0, List.length_map, payT_len]
  let H := hPre d a Q Hc aE aG
  have hHm : HM H := fun m m' ht h => ⟨⟨hH m m' ht h.1.1, heapAt_mono ht h.1.2⟩, heapAt_mono ht h.2⟩
  let R0 := rPre d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG
  let R3 : List ℤ := ((e : ℕ) : ℤ) :: ((5 * a + d + K₁ : ℕ) : ℤ) :: ((5 * a + d : ℕ) : ℤ) :: R0
  -- the powers of two
  have hTP : IsTwin (TP.call 1 42 [av 41]) 42 (Pin R3.reverse H) (fun _ _ => pwL d a K₁)
      (fun _ => CP * (e + 1)) (fun _ => max (e + CP) (TW5.argsLmax [av 41])) :=
    callP (pinEq (H := fun _ => True) (hP e)) [av 41] rfl (by simp [Atom.WS])
      (fun _ _ => ⟨by simp [argVals, Atom.ev, R3, R0, rPre, cRev, he], trivial⟩)
  have hrest : ∀ aP : ℕ, IsTwin (.bind .add (av 44) (av 1) <| .hget (av 45) <| .bind .add (av 44) (av 23) <|
      .hget (av 47) <|
      matP 49 (shiftP (TEp.call 6 49 [av 26, av 1, av 2, av 3, av 46, av 48]) 49 1) <|
      matP 52 (shiftP (TW.call 4 52 [av 26, al 3, av 51, av 49]) 52 1) <|
      .bind .div (av 52) (al 3) <| .bind .mul (av 26) (al 3) <| .bind .add (av 56) (av 55) <|
      .bind .add (av 57) (al 1) <| .bind .add (av 38) (al 1) <| .bind .add (av 0) (al 1) <|
      .bind .mul (av 60) (av 58) <| .bind .add (av 59) (av 61) body) 45
      (Pin ((aP : ℤ) :: ((aP + (pwL d a K₁).length : ℕ) : ℤ) :: ((pwL d a K₁).length : ℤ) :: R3).reverse
        (fun m => H m ∧ HeapAt m aP (pwL d a K₁)))
      (fun _ _ => out) (fun _ => wB + 8 + 8 + CEp + 7 * 196 + 10 + CW * (3 + 196 + 1) * (W + 1) ^ 2 + 7 * (3 * Lc) + 10)
      (fun _ => max (max ((payCap W a Q B).size + CEp) (TW5.argsLmax [av 26, av 1, av 2, av 3, av 46, av 48]))
        (max (max CW (TW5.argsLmax [av 26, al 3, av 51, av 49])) (max bB N2.size))) := by
    intro aP
    let HP : Mem → Prop := fun m => H m ∧ HeapAt m aP (pwL d a K₁)
    have hHP : HM HP := hHm.and aP _
    have ha : a < ((List.range (eP d a K₁ + 1)).map (2 ^ ·)).length := by simp [eP]; omega
    have h5a : 5 * a < ((List.range (eP d a K₁ + 1)).map (2 ^ ·)).length := by simp [eP]; omega
    let R5 : List ℤ := ((2 ^ (5 * a) : ℕ) : ℤ) :: ((aP + 5 * a : ℕ) : ℤ) :: ((2 ^ a : ℕ) : ℤ) :: ((aP + a : ℕ) : ℤ) ::
      (aP : ℤ) :: ((aP + (pwL d a K₁).length : ℕ) : ℤ) :: ((pwL d a K₁).length : ℤ) :: R3
    have hTE : IsTwin (TEp.call 6 49 [av 26, av 1, av 2, av 3, av 46, av 48]) 49 (Pin R5.reverse HP)
        (fun _ _ => EpL a Q B) (fun _ => CEp)
        (fun _ => max ((payCap W a Q B).size + CEp) (TW5.argsLmax [av 26, av 1, av 2, av 3, av 46, av 48])) :=
      callP (pinEq (H := fun _ => True) (hEp W a Q B)) [av 26, av 1, av 2, av 3, av 46, av 48] rfl (by simp [Atom.WS])
        (fun _ _ => ⟨by simp [argVals, Atom.ev, R5, R3, R0, rPre, cRev, hWd], trivial⟩)
    have hTW : ∀ aEp : ℕ, IsTwin (TW.call 4 52 [av 26, al 3, av 51, av 49]) 52
        (Pin ((aEp : ℤ) :: ((aEp + (EpL a Q B).length : ℕ) : ℤ) :: ((EpL a Q B).length : ℤ) :: R5).reverse
          (fun m => HP m ∧ HeapAt m aEp (EpL a Q B))) (fun _ _ => encGtL code)
        (fun _ => CW * (3 + (EpL a Q B).length + 1) * (W + 1) ^ 2) (fun _ => max CW (TW5.argsLmax [av 26, al 3, av 51, av 49])) :=
      fun aEp => callP (pin_of (hW W 3 [RecordTerminalPayload.payload W a Q B] aEp)) [av 26, al 3, av 51, av 49] rfl
        (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev, R5, R3, R0, rPre, cRev, EpL, hWd], hm.2,
          pay_ok W a Q B, hW1⟩)
    have hT2 : ∀ aEp aCd : ℕ, IsTwin (.bind .div (av 52) (al 3) <| .bind .mul (av 26) (al 3) <|
        .bind .add (av 56) (av 55) <| .bind .add (av 57) (al 1) <| .bind .add (av 38) (al 1) <|
        .bind .add (av 0) (al 1) <| .bind .mul (av 60) (av 58) <| .bind .add (av 59) (av 61) body) 55
        (Pin ((aCd : ℤ) :: ((aCd + (encGtL code).length : ℕ) : ℤ) :: ((encGtL code).length : ℤ) ::
          (aEp : ℤ) :: ((aEp + (EpL a Q B).length : ℕ) : ℤ) :: ((EpL a Q B).length : ℤ) :: R5).reverse
          (fun m => (HP m ∧ HeapAt m aEp (EpL a Q B)) ∧ HeapAt m aCd (encGtL code)))
        (fun _ _ => out) (fun _ => wB + 8) (fun _ => max bB N2.size) := by
      intro aEp aCd
      have hN : n + 1 + (d + 1) * cost ≤ N2 := by omega
      have hc : cost ≤ (d + 1) * cost := Nat.le_mul_of_pos_left _ (by omega)
      refine weakC (bindR .div (av 52) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((Lc : ℕ) : ℤ))
        (by rw [length_encGtL']; exact (op_div (3 * Lc) 3).trans (by rw [Nat.mul_div_cancel_left _ (by norm_num)]))
        (fit_sz (y := N2) (c := 0) (by omega))
        (bindR .mul (av 26) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((W * 3 : ℕ) : ℤ))
          (by exact op_mul W 3) (fit_sz (y := N2) (c := 0) (by omega))
        (bindR .add (av 56) (av 55) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((W * 3 + Lc : ℕ) : ℤ))
          (by exact op_add _ _) (fit_sz (y := N2) (c := 0) (by omega))
        (bindR .add (av 57) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((cost : ℕ) : ℤ))
          (by rw [hcost']; exact op_add _ 1) (fit_sz (y := N2) (c := 0) (by omega))
        (bindR .add (av 38) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((n + 1 : ℕ) : ℤ))
          (by exact op_add n 1) (fit_sz (y := N2) (c := 0) (by omega))
        (bindR .add (av 0) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((d + 1 : ℕ) : ℤ))
          (by exact op_add d 1) (fit_sz (y := N2) (c := 0) (by omega))
        (bindR .mul (av 60) (av 58) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := (((d + 1) * cost : ℕ) : ℤ))
          (by exact op_mul _ _) (fit_sz (y := N2) (c := 0) (by omega))
        (bindR .add (av 59) (av 61) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
          (s := ((n + 1 + (d + 1) * cost : ℕ) : ℤ)) (by exact op_add _ _) (fit_sz (y := N2) (c := 0) hN)
          (rePin (by rfl) (hb aP aEp aCd))))))))))
        (fun _ _ _ hp => hp) rfl (by omega) (by simp only [max_le_iff]; omega)
    have hL2 := fun aEp : ℕ => letR (R := ((aEp : ℤ) :: ((aEp + (EpL a Q B).length : ℕ) : ℤ) ::
      ((EpL a Q B).length : ℤ) :: R5)) (hH := hHP.and aEp _) (hTW aEp) (hT2 aEp)
    have hL1 := letR (R := R5) (hH := hHP) hTE hL2
    refine weakC (rePin (E' := (((aP : ℤ) :: ((aP + (pwL d a K₁).length : ℕ) : ℤ) :: ((pwL d a K₁).length : ℤ) ::
      R3)).reverse) (by rfl) <| bindR (H := HP) .add (av 44) (av 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((aP + a : ℕ) : ℤ)) (by exact op_add aP a) (fit_addr (fun m hm => TW5.heapAt_encL_lt hm.2 ha))
      (hgetR (av 45) (by simp [Atom.WS]) (by rfl) (s := ((2 ^ a : ℕ) : ℤ))
        (by exact fun m hm => by have := hget_encL hm.2 ha; rwa [pow_getD' (by omega)] at this)
      (bindR .add (av 44) (av 23) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
        (s := ((aP + 5 * a : ℕ) : ℤ)) (by exact op_add aP _) (fit_addr (fun m hm => TW5.heapAt_encL_lt hm.2 h5a))
      (hgetR (av 47) (by simp [Atom.WS]) (by rfl) (s := ((2 ^ (5 * a) : ℕ) : ℤ))
        (by exact fun m hm => by have := hget_encL hm.2 h5a; rwa [pow_getD' (by omega)] at this) hL1))))
      (fun _ _ _ hp => hp) rfl ?_ ?_
    · rw [hEpl, length_encGtL']; omega
    · simp only [max_le_iff, TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
      omega
  have hL := letR (R := R3) (hH := hHm) hTP hrest
  refine weakC (rePin (E' := R0.reverse) (by rfl) <| bindR (R := R0) (H := H) .add (av 23) (av 0)
    (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((5 * a + d : ℕ) : ℤ)) (by exact op_add _ d)
    (fit_sz (y := e) (c := 0) (by omega))
    (bindR .add (av 39) (av 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((5 * a + d + K₁ : ℕ) : ℤ))
      (by exact op_add _ K₁) (fit_sz (y := e) (c := 0) (by omega))
    (bindR .add (av 40) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((e : ℕ) : ℤ))
      (by exact op_add _ 1) (fit_sz (y := e) (c := 0) le_rfl) hL)))
    (fun _ _ _ hp => hp) rfl ?_ ?_
  · have hLc : Lc ≤ 2 + 6 * W ^ 2 * 1000 := by
      have := wcirc_len_le W 3 (letsProg 3 [RecordTerminalPayload.payload W a Q B])
      rw [letsProg_length (pay_ok W a Q B)] at this
      have hs : letsSize [RecordTerminalPayload.payload W a Q B] ≤ 1000 := by
        simp [letsSize, RecordTerminalPayload.payload, RecordTerminalPayload.remE, RecordTerminalPayload.sat,
          WExp.divE, WExp.geZ, WExp.size]
      have : 6 * W ^ 2 * letsSize [RecordTerminalPayload.payload W a Q B] ≤ 6 * W ^ 2 * 1000 :=
        Nat.mul_le_mul_left _ hs
      have h1 : Lc = (wcirc W 3 (letsProg 3 [RecordTerminalPayload.payload W a Q B])).length := rfl
      rw [h1]; omega
    have hW2 : W ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    simp only [hpwl] at *
    nlinarith
  · simp only [max_le_iff, TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    have : e.size ≤ e := size_le_self' e
    omega

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

