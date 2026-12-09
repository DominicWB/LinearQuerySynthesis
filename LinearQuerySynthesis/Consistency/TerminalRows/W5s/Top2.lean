import LinearQuerySynthesis.BitCostBound
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Top1
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Leaf1
set_option autoImplicit false

/-! Supporting definitions and lemmas (`cArgs`, `cRev`, `widthB`, `pieceAP`, `pieceA`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TermTwin RecordTerminalRead TW5

/-- The connector's parameters (the body of `TermTwin.connArgs`). -/
def cArgs (d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA : ℕ) : List ℤ :=
  [(d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), (K₁ : ℤ), (K₂ : ℤ), (base : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ),
    (q₂ : ℤ), (aT : ℤ), (nT : ℤ), (aN : ℤ), (nN : ℤ), (wF : ℤ), (aF : ℤ), (wA : ℤ), (aA : ℤ)]

/-- The same parameters, newest first. -/
def cRev (d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA : ℕ) : List ℤ :=
  [(aA : ℤ), (wA : ℤ), (aF : ℤ), (wF : ℤ), (nN : ℤ), (aN : ℤ), (nT : ℤ), (aT : ℤ), (q₂ : ℤ), (q₁ : ℤ),
    (o : ℤ), (z : ℤ), (base : ℤ), (K₂ : ℤ), (K₁ : ℤ), (B : ℤ), (Q : ℤ), (a : ℤ), (d : ℤ)]


export _root_.LinearQuerySynthesis.Exec (size_le_self')


/-- The binds of the payload width `(5a + 3) 200 + 4` from `a` (level 1), at level `k`. -/
def widthB (k : ℕ) (body : LProg) : LProg :=
  .bind .mul (al 5) (av 1) <| .bind .add (av k) (al 3) <| .bind .mul (av (k + 1)) (al 200) <|
    .bind .add (av (k + 2)) (al 4) body

/-! ## Piece 1: the constant `Q` -/

def pieceAP (TP TN : LProg) : LProg :=
  widthB 19 (matP 23 (shiftP (TP.call 1 23 [av 22]) 23 1) (TN.call 3 26 [av 22, av 2, av 25]))

theorem pieceA : ∃ (T : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA : ℕ)
    (Hc : Mem → Prop), HM Hc →
    IsTwin T 19 (Pin (cArgs d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA) Hc)
      (fun _ _ => encGtL (natG (RecordTerminalPayload.width a) Q)) (fun _ => C * (a + 1)) (fun _ => 2048 * (a + 1) + C) := by
  obtain ⟨TP, CP, hP⟩ := pow_twin
  obtain ⟨TN, CN, hN⟩ := natG_twin
  refine ⟨pieceAP TP TN, 8 * (CP + CN + 64) * 2048, fun d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA Hc hH => ?_⟩
  set W := RecordTerminalPayload.width a with hW
  have hW' : W = (5 * a + 3) * 200 + 4 := rfl
  let R0 := cRev d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA
  let R4 : List ℤ := ((W : ℕ) : ℤ) :: (((5 * a + 3) * 200 : ℕ) : ℤ) :: ((5 * a + 3 : ℕ) : ℤ) :: ((5 * a : ℕ) : ℤ) :: R0
  have hpow : IsTwin (TP.call 1 23 [av 22]) 23 (Pin R4.reverse Hc)
      (fun _ _ => encL ((List.range (W + 1)).map (2 ^ ·))) (fun _ => CP * (W + 1))
      (fun _ => max (W + CP) (TW5.argsLmax [av 22])) :=
    callP (pinEq (H := fun _ => True) (hP W)) [av 22] rfl (by simp [Atom.WS])
      (fun _ _ => ⟨by simp [argVals, Atom.ev, R4, R0, cRev], trivial⟩)
  have hnat : ∀ aP : ℕ, IsTwin (TN.call 3 26 [av 22, av 2, av 25]) 26
      (Pin ((aP : ℤ) :: ((aP + (encL ((List.range (W + 1)).map (2 ^ ·))).length : ℕ) : ℤ) ::
        ((encL ((List.range (W + 1)).map (2 ^ ·))).length : ℤ) :: R4).reverse
        (fun m => Hc m ∧ HeapAt m aP (encL ((List.range (W + 1)).map (2 ^ ·)))))
      (fun _ _ => encGtL (natG W Q)) (fun _ => CN * (W + 1)) (fun _ => max CN (TW5.argsLmax [av 22, av 2, av 25])) :=
    fun aP => callP (pin_of (hN W Q (W + 1) aP (by omega))) [av 22, av 2, av 25] rfl (by simp [Atom.WS])
      (fun m hm => ⟨by simp [argVals, Atom.ev, R4, R0, cRev], hm.2⟩)
  have hl := letR (R := R4) (hH := hH) hpow hnat
  refine weakC (rePin (E' := R0.reverse) (by rfl) <| bindR (R := R0) (H := Hc) .mul (al 5) (av 1) trivial (by simp [Atom.WS])
    (by rfl) (s := ((5 * a : ℕ) : ℤ)) (by exact op_mul 5 a) (fit_sz (y := W) (c := 0) (by omega))
    (bindR .add (av 19) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((5 * a + 3 : ℕ) : ℤ))
      (by exact op_add _ 3) (fit_sz (y := W) (c := 0) (by omega))
    (bindR .mul (av 20) (al 200) (by simp [Atom.WS]) trivial (by rfl) (s := (((5 * a + 3) * 200 : ℕ) : ℤ))
      (by exact op_mul _ 200) (fit_sz (y := W) (c := 0) (by omega))
    (bindR .add (av 21) (al 4) (by simp [Atom.WS]) trivial (by rfl) (s := ((W : ℕ) : ℤ))
      (by exact op_add _ 4) (fit_sz (y := W) (c := 0) le_rfl) hl))))
    (fun _ _ _ hp => hp) rfl ?_ ?_
  · simp only [encL, List.length_map, List.length_range]
    nlinarith
  · have hs : W.size ≤ W := size_le_self' W
    simp only [max_le_iff, TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    omega

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

