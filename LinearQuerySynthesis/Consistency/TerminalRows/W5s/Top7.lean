import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Top6
set_option autoImplicit false

/-! Supporting definitions and lemmas (`regW`, `clogL`, `hI`, `wq`, `rowsL`, `IL`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TermTwin RecordTerminalRead TW5

/-- The register word `u` of the index program. -/
def regW (d a Q u : ℕ) : List ℕ :=
  wout (Idx.W d a) (d + 3) (letsProg (d + 3) (RecordTerminalIndex.es (Idx.W d a) d Q))
    (letsReg (d + 3) (RecordTerminalIndex.es (Idx.W d a) d Q) u)

def clogL (d : ℕ) : List ℤ := (List.range (d + 1)).flatMap fun k => if 2 ^ k < d + 1 then [(0 : ℤ)] else []

def hI (d a : ℕ) : ℕ := min (Nat.clog 2 (d + 1)) (Idx.W d a)

def wq (a K₁ K₂ : ℕ) : ℕ := K₁ + min K₂ (RecordTerminalPayload.width a)

def rowsL (fst : Bool) (d a Q B K₁ K₂ base z o : ℕ) : List ℤ :=
  (List.range (2 ^ hI d a)).flatMap fun i =>
    encL (rowG fst d K₁ K₂ (nPre d a Q base + 1) (RecordTerminalBatch.cost a Q B)
      (RecordTerminalPayload.width a * 3 + (RecordTerminalPayload.code a Q B).length) z o
      (RecordTerminalPayload.out a Q B) i)

def IL (d a Q base : ℕ) : List ℤ :=
  encL (((regW d a Q (d + 3)).map (WiredProduct.port (base + RecordTerminalPayload.width a)
    ((d + 3) * Idx.W d a + (RecordTerminalIndex.gates d a Q).length))).take (Nat.clog 2 (d + 1)))

def JL (d a Q base : ℕ) : List ℤ :=
  encL (((regW d a Q (d + 5)).map (WiredProduct.port (base + RecordTerminalPayload.width a)
    ((d + 3) * Idx.W d a + (RecordTerminalIndex.gates d a Q).length))).take (Nat.clog 2 (d + 1)))


theorem regW_length (d a Q u : ℕ) : (regW d a Q u).length = Idx.W d a := wout_length _ _ _ _

theorem IL_length (d a Q base : ℕ) : (IL d a Q base).length = hI d a := by
  simp [IL, encL, regW_length, hI]

theorem JL_length (d a Q base : ℕ) : (JL d a Q base).length = hI d a := by
  simp [JL, encL, regW_length, hI]

/-- The parameters after the third prefix, newest first. -/
def rPre3 (d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG aP aEp aCd
    aR0 aR2 aH aI aJ aRo aRT aRF : ℕ) : List ℤ :=
  [(aRF : ℤ), ((aRF + (rowsL false d a Q B K₁ K₂ base z o).length : ℕ) : ℤ),
    ((rowsL false d a Q B K₁ K₂ base z o).length : ℤ),
    (aRT : ℤ), ((aRT + (rowsL true d a Q B K₁ K₂ base z o).length : ℕ) : ℤ),
    ((rowsL true d a Q B K₁ K₂ base z o).length : ℤ),
    ((2 ^ hI d a : ℕ) : ℤ), ((aP + hI d a : ℕ) : ℤ), ((wq a K₁ K₂ : ℕ) : ℤ),
    ((min K₂ (RecordTerminalPayload.width a) : ℕ) : ℤ), ((K₂ - RecordTerminalPayload.width a : ℕ) : ℤ),
    (aRo : ℤ), ((aRo + (encL (RecordTerminalPayload.out a Q B)).length : ℕ) : ℤ),
    ((encL (RecordTerminalPayload.out a Q B)).length : ℤ),
    (aJ : ℤ), ((aJ + (JL d a Q base).length : ℕ) : ℤ), ((JL d a Q base).length : ℤ),
    (aI : ℤ), ((aI + (IL d a Q base).length : ℕ) : ℤ), ((IL d a Q base).length : ℤ),
    (aH : ℤ), ((aH + (clogL d).length : ℕ) : ℤ), ((clogL d).length : ℤ),
    (aR2 : ℤ), ((aR2 + (encL (regW d a Q (d + 5))).length : ℕ) : ℤ), ((encL (regW d a Q (d + 5))).length : ℤ),
    ((d + 5 : ℕ) : ℤ),
    (aR0 : ℤ), ((aR0 + (encL (regW d a Q (d + 3))).length : ℕ) : ℤ), ((encL (regW d a Q (d + 3))).length : ℤ)] ++
    rPre2 d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA aE aG aP aEp aCd

def hPre3 (d a Q B K₁ K₂ base z o : ℕ) (Hc : Mem → Prop) (aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF : ℕ) :
    Mem → Prop := fun m =>
  (((((((hPre2 d a Q B K₁ Hc aE aG aP aEp aCd m ∧ HeapAt m aR0 (encL (regW d a Q (d + 3)))) ∧
    HeapAt m aR2 (encL (regW d a Q (d + 5)))) ∧ HeapAt m aH (clogL d)) ∧ HeapAt m aI (IL d a Q base)) ∧
    HeapAt m aJ (JL d a Q base)) ∧ HeapAt m aRo (encL (RecordTerminalPayload.out a Q B))) ∧
    HeapAt m aRT (rowsL true d a Q B K₁ K₂ base z o)) ∧ HeapAt m aRF (rowsL false d a Q B K₁ K₂ base z o)

def pre3P (TWd TCl TPt TRw body : LProg) : LProg :=
  matP 63 (shiftP (TWd.call 5 63 [av 21, av 22, av 30, av 28, av 22]) 63 1) <|
  .bind .add (av 22) (al 2) <|
  matP 67 (shiftP (TWd.call 5 67 [av 21, av 22, av 30, av 28, av 66]) 67 1) <|
  matP 70 (shiftP (TCl.call 2 70 [av 0, av 44]) 70 1) <|
  matP 73 (shiftP (TPt.call 5 73 [av 27, av 36, av 65, av 63, av 70]) 73 1) <|
  matP 76 (shiftP (TPt.call 5 76 [av 27, av 36, av 69, av 67, av 70]) 76 1) <|
  matP 79 (shiftP (TWd.call 5 79 [av 26, al 3, av 51, av 49, al 3]) 79 1) <|
  .bind .monus (av 5) (av 79) <| .bind .sub (av 5) (av 82) <| .bind .add (av 4) (av 83) <|
  .bind .add (av 44) (av 73) <| .hget (av 85) <|
  matP 87 (shiftP (TRw.call 13 87 [al 1, av 4, av 5, av 7, av 8, av 0, av 59, av 58, av 57, av 81, av 79, av 44,
    av 86]) 87 1) <|
  matP 90 (shiftP (TRw.call 13 90 [al 0, av 4, av 5, av 7, av 8, av 0, av 59, av 58, av 57, av 81, av 79, av 44,
    av 86]) 90 1) body

theorem hI_le (d a : ℕ) : hI d a ≤ d + 1 := le_trans (Nat.min_le_left _ _) (clog_le d)

theorem pow_hI (d a : ℕ) : 2 ^ hI d a ≤ 2 * d + 1 := by
  have h1 : 2 ^ hI d a ≤ 2 ^ Nat.clog 2 (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.min_le_left _ _)
  have h2 := (RecordTerminalTable.pad d).2
  omega

theorem rowsL_length (fst : Bool) (d a Q B K₁ K₂ base z o : ℕ) :
    (rowsL fst d a Q B K₁ K₂ base z o).length = 2 ^ hI d a * wq a K₁ K₂ := by
  simp only [rowsL, List.length_flatMap, encL, List.length_map, rowG_length, out_length, List.map_const',
    List.length_range, List.sum_replicate, smul_eq_mul, wq]

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
