import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptStage
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptRead
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptTab
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.PubWrap
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.EndPins

set_option autoImplicit false

/-!
# Top-level kept-block twins

Assembles `KeptStage`, `KeptRead`, `KeptTab`, `PubWrap`, and `EndPins` into:
* `kept_block_twin`: emits `encGtL (RecordColumnKept.block (final C₀ n p) (exponent C₀ n p) i q)`;
* `kept_prefix1_twin`: emits `encGtL (prefix1 (final C₀ n p) (exponent C₀ n p) i q)`;
* `kept0_twin_proved` and `kept1_twin_proved`: emit `encL (pins0...)` and `encL (pins1...)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open IBC IBC.LP SLC TwinRC TW5 ConnTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule BodyTwin ColumnKinds RecordColumnKept RecordTerminalRead W5akF W5akR W5akA W5akP

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

noncomputable section

/-! ## Pure size and list helpers -/

private theorem size_add_le' (x y : ℕ) : (x + y).size ≤ x.size + y.size + 1 := by
  rw [Nat.size_le]
  have hx := Nat.lt_size_self x
  have hy := Nat.lt_size_self y
  have h1 : 2 ^ x.size ≤ 2 ^ (x.size + y.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ y.size ≤ 2 ^ (x.size + y.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]; omega

private theorem size_two_mul_le (x : ℕ) : (2 * x).size ≤ x.size + 1 := by
  rw [Nat.size_le]
  have hx := Nat.lt_size_self x
  rw [pow_succ]; omega

private theorem size_pow_two_le (k : ℕ) : (2 ^ k).size ≤ k + 1 := by
  rw [Nat.size_le]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

private theorem payCap_size_bound (W a Q B : ℕ) : (payCap W a Q B).size ≤ W + 10 * a + Q.size + B.size + 2 := by
  unfold payCap
  rw [Nat.size_le]
  have hQ := Nat.lt_size_self Q
  have hB := Nat.lt_size_self B
  have e1 : 2 ^ Q.size ≤ 2 ^ (Q.size + B.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ B.size ≤ 2 ^ (Q.size + B.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : Q + B + 2 ≤ 2 ^ (Q.size + B.size + 1) := by rw [pow_succ]; omega
  have h2 : 2 ^ (5 * a) * (Q + B + 2) ≤ 2 ^ (5 * a + (Q.size + B.size + 1)) := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ h1
  have h3 : W + 5 * a < 2 ^ (W + 5 * a) := Nat.lt_two_pow_self
  have h4 : 2 ^ (5 * a + (Q.size + B.size + 1)) ≤ 2 ^ (W + 10 * a + Q.size + B.size + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ (W + 5 * a) ≤ 2 ^ (W + 10 * a + Q.size + B.size + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [show W + 10 * a + Q.size + B.size + 2 = (W + 10 * a + Q.size + B.size + 1) + 1 by omega, pow_succ]
  omega

private theorem getD_L {E l : List ℤ} {k j : ℕ} (hLen : E.length = k) (hj : j < k) :
    (E ++ l).getD j 0 = E.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

private theorem getD_R {E l : List ℤ} {k j : ℕ} (hLen : E.length = k) :
    (E ++ l).getD (k + j) 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), hLen, Nat.add_sub_cancel_left]

private theorem getD_ext {E l : List ℤ} {k j : ℕ} {v : ℤ}
    (hLen : E.length = k) (hj : j < k) (hv : E.getD j 0 = v) :
    (E ++ l).getD j 0 = v := by
  rw [getD_L hLen hj, hv]

private theorem heapAt_triple (a b c : List ℤ) :
    let m : Mem := ⟨[], a ++ b ++ c⟩
    HeapAt m 0 a ∧ HeapAt m a.length b ∧ HeapAt m (a.length + b.length) c := by
  refine ⟨⟨by simp, fun j hj => ?_⟩, ⟨by simp, fun j hj => ?_⟩, ⟨by simp [Nat.add_assoc], fun j hj => ?_⟩⟩
  · rw [Nat.zero_add, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
      ← List.getD_eq_getElem?_getD]
  · rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_append]; exact Nat.le_add_right _ _),
      List.length_append, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

private def keptM : ℕ := 3377025405027

/-! ## Programs -/

/-- Front prefix from level 27 (`partArgs`) to level 73 (scalar schedule and powers table). -/
def keptFrontP (TP TS body : LProg) : LProg :=
  stage1AP <|
  matP 34 (shiftP (TP.call 1 34 [av 33]) 34 1) <|
  stage1BP <|
  stage2AP <|
  stage2BP <|
  .count (shiftP (TS.call 3 61 [av 59, av 29, av 36]) 61 1) <|
  .count (shiftP (TS.call 3 62 [av 53, av 29, av 36]) 62 1) <|
  stage2CP body

/-- Middle prefix from level 73 to level 95 (register pins, field reads, and table heaps). -/
def keptMidP (Ta Tr3 Tp3 Ttg Ttr Ttp Ttj body : LProg) : LProg :=
  matP 73 (shiftP (Ta.call 3 73 [av 60, al 1, av 19]) 73 1) <|
  .count (shiftP (Tr3.call 9 76 [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 75]) 76 1) <|
  divAddP 76 26 <|
  matP 79 (shiftP (Tp3.call 10 79 [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 67, av 75]) 79 1) <|
  .count (shiftP (Ttg.call 6 82 [av 7, av 15, av 53, av 63, av 78, av 81]) 82 1) <|
  divSubAddP 82 78 <|
  matP 86 (shiftP (Ttr.call 4 86 [av 7, av 15, av 53, av 63]) 86 1) <|
  matP 89 (shiftP (Ttp.call 5 89 [av 53, av 63, av 78, av 84, av 88]) 89 1) <|
  matP 92 (shiftP (Ttj.call 5 92 [av 53, av 63, av 78, av 84, av 88]) 92 1) <|
  body

/-- Level-95 body for `prefix1 = inReads ++ tabGates ++ pub1.code`. -/
def bodyPrefix1P (Tr3 Ttg Tpw : LProg) : LProg :=
  .seq (Tr3.call 9 95 [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 75]) <|
  .seq (Ttg.call 6 95 [av 7, av 15, av 53, av 63, av 78, av 81]) <|
  Tpw.call 18 95 [av 53, av 63, av 7, av 42, av 5, av 6, av 85, al 0, al 1, al 1, al 0,
    av 91, av 94, av 36, av 62, av 70, av 72, av 68]

/-- Level-95 body for `block = inReads ++ tabGates ++ pub1.code ++ pub2.code`. -/
def bodyBlockP (Tr3 Ttg Tpw : LProg) : LProg :=
  .count (shiftP (Tpw.call 18 95 [av 53, av 63, av 7, av 42, av 5, av 6, av 85, al 0, al 1, al 1, al 0,
    av 91, av 94, av 36, av 62, av 70, av 72, av 68]) 95 1) <|
  divAddP 95 85 <|
  .seq (Tr3.call 9 98 [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 75]) <|
  .seq (Ttg.call 6 98 [av 7, av 15, av 53, av 63, av 78, av 81]) <|
  .seq (Tpw.call 18 98 [av 53, av 63, av 7, av 42, av 5, av 6, av 85, al 0, al 1, al 1, al 0,
    av 91, av 94, av 36, av 62, av 70, av 72, av 68]) <|
  Tpw.call 18 98 [av 53, av 63, av 7, av 42, av 5, av 6, av 97, al 0, al 1, al 0, al 1,
    av 91, av 94, av 36, av 62, av 70, av 72, av 68]

/-! ## Opaque environment contracts at levels 27, 73, and 95 -/

private structure Env27 (E : List ℤ) (L K₁ K₂ Q Bbits k k' W D ci ci' q : ℕ) : Prop where
  len : E.length = 27
  e3  : E.getD 3 0 = (L : ℤ)
  e5  : E.getD 5 0 = (K₁ : ℤ)
  e6  : E.getD 6 0 = (K₂ : ℤ)
  e7  : E.getD 7 0 = (Q : ℤ)
  e8  : E.getD 8 0 = (Bbits : ℤ)
  e15 : E.getD 15 0 = (k : ℤ)
  e16 : E.getD 16 0 = (k' : ℤ)
  e19 : E.getD 19 0 = (W : ℤ)
  e20 : E.getD 20 0 = (D : ℤ)
  e22 : E.getD 22 0 = (ci : ℤ)
  e23 : E.getD 23 0 = (ci' : ℤ)
  e26 : E.getD 26 0 = (q : ℤ)

private structure Env73 (E : List ℤ) (K₁ K₂ Q k W q aPow pK1 pB M0 D0 D1 D2 ddv aav WLv : ℕ) : Prop where
  len : E.length = 73
  e5  : E.getD 5 0 = (K₁ : ℤ)
  e6  : E.getD 6 0 = (K₂ : ℤ)
  e7  : E.getD 7 0 = (Q : ℤ)
  e15 : E.getD 15 0 = (k : ℤ)
  e19 : E.getD 19 0 = (W : ℤ)
  e26 : E.getD 26 0 = (q : ℤ)
  e36 : E.getD 36 0 = (aPow : ℤ)
  e38 : E.getD 38 0 = (pK1 : ℤ)
  e42 : E.getD 42 0 = (pB : ℤ)
  e43 : E.getD 43 0 = (M0 : ℤ)
  e44 : E.getD 44 0 = (D0 : ℤ)
  e49 : E.getD 49 0 = (D1 : ℤ)
  e51 : E.getD 51 0 = (D2 : ℤ)
  e53 : E.getD 53 0 = (ddv : ℤ)
  e60 : E.getD 60 0 = ((W + 2 : ℕ) : ℤ)
  e62 : E.getD 62 0 = ((ddv.size : ℕ) : ℤ)
  e63 : E.getD 63 0 = (aav : ℤ)
  e67 : E.getD 67 0 = (WLv : ℤ)
  e68 : E.getD 68 0 = ((K₁ + K₂ : ℕ) : ℤ)
  e70 : E.getD 70 0 = ((2 ^ aav : ℕ) : ℤ)
  e72 : E.getD 72 0 = ((2 ^ (5 * aav) : ℕ) : ℤ)

private structure Env95 (E : List ℤ) (K₁ K₂ Q k W q aPow pK1 pB M0 D0 D1 D2 ddv aav WLv
    aReg b1v aIn b2v aP aJ : ℕ) : Prop where
  len : E.length = 95
  e5  : E.getD 5 0 = (K₁ : ℤ)
  e6  : E.getD 6 0 = (K₂ : ℤ)
  e7  : E.getD 7 0 = (Q : ℤ)
  e15 : E.getD 15 0 = (k : ℤ)
  e19 : E.getD 19 0 = (W : ℤ)
  e26 : E.getD 26 0 = (q : ℤ)
  e36 : E.getD 36 0 = (aPow : ℤ)
  e38 : E.getD 38 0 = (pK1 : ℤ)
  e42 : E.getD 42 0 = (pB : ℤ)
  e43 : E.getD 43 0 = (M0 : ℤ)
  e44 : E.getD 44 0 = (D0 : ℤ)
  e49 : E.getD 49 0 = (D1 : ℤ)
  e51 : E.getD 51 0 = (D2 : ℤ)
  e53 : E.getD 53 0 = (ddv : ℤ)
  e62 : E.getD 62 0 = ((ddv.size : ℕ) : ℤ)
  e63 : E.getD 63 0 = (aav : ℤ)
  e68 : E.getD 68 0 = ((K₁ + K₂ : ℕ) : ℤ)
  e70 : E.getD 70 0 = ((2 ^ aav : ℕ) : ℤ)
  e72 : E.getD 72 0 = ((2 ^ (5 * aav) : ℕ) : ℤ)
  e75 : E.getD 75 0 = (aReg : ℤ)
  e78 : E.getD 78 0 = (b1v : ℤ)
  e81 : E.getD 81 0 = (aIn : ℤ)
  e85 : E.getD 85 0 = (b2v : ℤ)
  e91 : E.getD 91 0 = (aP : ℤ)
  e94 : E.getD 94 0 = (aJ : ℤ)

private def Heap95 (nPow Q k ddv aav : ℕ) (reg inP : List ℕ) (numP : ℕ → List ℕ) (fldP : ℕ → ℕ → List ℕ)
    (aPow aReg aIn aRaw aP aJ : ℕ) (m : Mem) : Prop :=
  HeapAt m aPow (encL ((List.range nPow).map (2 ^ ·))) ∧
  HeapAt m aReg (encL reg) ∧
  HeapAt m aIn (encL inP) ∧
  HeapAt m aRaw (TermTwin.encWords (4 * ddv + 6) (fun j => RecordColumnKept.regT Q k ddv (wa aav) j)) ∧
  HeapAt m aP (encL (Idx.P ddv aav numP)) ∧
  HeapAt m aJ (TermTwin.encWords (ddv + 1) (fun l => RecordTerminalBatch.flat (wa aav) 3 (fldP l)))

private theorem hm_heap95 (nPow Q k ddv aav : ℕ) (reg inP : List ℕ) (numP : ℕ → List ℕ) (fldP : ℕ → ℕ → List ℕ)
    (aPow aReg aIn aRaw aP aJ : ℕ) :
    HM (Heap95 nPow Q k ddv aav reg inP numP fldP aPow aReg aIn aRaw aP aJ) :=
  fun _ _ ht h => ⟨heapAt_mono ht h.1, heapAt_mono ht h.2.1, heapAt_mono ht h.2.2.1,
    heapAt_mono ht h.2.2.2.1, heapAt_mono ht h.2.2.2.2.1, heapAt_mono ht h.2.2.2.2.2⟩

/-! ## Modular Stage 1: Front prefix (levels 27 → 73) -/

private theorem keptFront_twin {TP TS body : LProg} {CP CS : ℕ}
    (hP : ∀ e : ℕ, IsTwin TP 1 (fun xs _ => xs = [(e : ℤ)])
      (fun _ _ => encL ((List.range (e + 1)).map (2 ^ ·))) (fun _ => CP * (e + 1)) (fun _ => e + CP))
    (hS : ∀ x S aP nP : ℕ, S ≤ nP →
      IsTwin TS 3 (fun xs m => xs = [(x : ℤ), (S : ℤ), (aP : ℤ)] ∧
          HeapAt m aP (encL ((List.range nP).map (2 ^ ·))))
        (fun _ _ => (List.range S).flatMap fun k => if 2 ^ k ≤ x then [0] else [])
        (fun _ => CS * (S + 1)) (fun _ => CS))
    {L K₁ K₂ Q Bbits k k' W D ci ci' q cap fit wB : ℕ} {E27 : List ℤ} {out : List ℤ}
    (hE27 : Env27 E27 L K₁ K₂ Q Bbits k k' W D ci ci' q)
    (hSA_lt : Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1 < 2 ^ (D + Bbits + L + 10))
    (h2SA_fit : (2 ^ (D + Bbits + L + 10)).size ≤ fit)
    (hW2_2SA : W + 2 ≤ 2 ^ (D + Bbits + L + 10))
    (hS2A : k' + L ≤ 2 ^ (D + Bbits + L + 10) ∧
      ci' / (k' + L) ≤ 2 ^ (D + Bbits + L + 10) ∧
      2 ^ K₂ * 2 ^ K₁ ≤ 2 ^ (D + Bbits + L + 10) ∧
      2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) ≤ 2 ^ (D + Bbits + L + 10) ∧
      2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q ≤ 2 ^ (D + Bbits + L + 10) ∧
      2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2 ≤ 2 ^ (D + Bbits + L + 10) ∧
      ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) ≤ 2 ^ (D + Bbits + L + 10) ∧
      ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) * Q ≤ 2 ^ (D + Bbits + L + 10) ∧
      ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) * Q * (2 ^ K₂ * 2 ^ K₁) ≤ 2 ^ (D + Bbits + L + 10))
    (hCapFit : cap.size ≤ fit)
    (hPowFit : 5 * (D + Bbits + L + 10 + K₂) + K₁ + 1 + CP ≤ fit)
    (hCSFit : CS ≤ fit)
    (hEPowCap : 5 * (D + Bbits + L + 10 + K₂) + K₁ + 1 ≤ cap)
    (hWLCap : wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂) ≤ cap)
    (hWDCap : K₁ + K₂ ≤ cap)
    (hb : ∀ (aPow : ℕ) (E73 : List ℤ),
      Env73 E73 K₁ K₂ Q k W q aPow (2 ^ K₁) (2 ^ Bbits) (k' + L) (ci' / (k' + L))
        (ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2))
        (ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) * Q * (2 ^ K₂ * 2 ^ K₁))
        ((L + 1) * k)
        ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂)
        (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂)) →
      IsTwin body 73
        (Pin E73 (fun m => HeapAt m aPow (encL ((List.range (5 * (D + Bbits + L + 10 + K₂) + K₁ + 1 + 1)).map (2 ^ ·)))))
        (fun _ _ => out) (fun _ => wB) (fun _ => fit)) :
    IsTwin (keptFrontP TP TS body) 27 (fun xs _ => xs = E27) (fun _ _ => out)
      (fun _ => CP * (5 * (D + Bbits + L + 10 + K₂) + K₁ + 1 + 1) +
        7 * (5 * (D + Bbits + L + 10 + K₂) + K₁ + 1 + 1) +
        2 * (4 + CS * (D + Bbits + L + 10 + 1)) + wB + 56)
      (fun _ => fit) := by
  let S_A := D + Bbits + L + 10
  let ePow := 5 * (S_A + K₂) + K₁ + 1
  let nPow := ePow + 1
  let pK1 : ℕ := 2 ^ K₁
  let pK2 : ℕ := 2 ^ K₂
  let pB : ℕ := 2 ^ Bbits
  let M0 := k' + L
  let D0 := ci' / M0
  let p21 := pK2 * pK1
  let p121 := pK1 * p21
  let cSv := p121 * Q
  let D1 := ci * (cSv * 2)
  let D2 := D1 * Q * p21
  let ddv := (L + 1) * k
  let bigAv := Q + pK1 + pB + 2 * ddv + M0 + 1
  let aav := bigAv.size + K₂
  have hdd_lt : ddv < 2 ^ S_A := by
    have h1 : ddv ≤ bigAv := calc
      ddv ≤ 2 * ddv := by omega
      _ ≤ Q + pK1 + pB + 2 * ddv := Nat.le_add_left _ _
      _ ≤ Q + pK1 + pB + 2 * ddv + M0 := Nat.le_add_right _ _
      _ ≤ Q + pK1 + pB + 2 * ddv + M0 + 1 := Nat.le_add_right _ _
    exact lt_of_le_of_lt h1 hSA_lt
  have hbigA_sz : bigAv.size ≤ S_A := Nat.size_le.mpr hSA_lt
  have h5aa_lt : 5 * aav < nPow := by dsimp [aav, nPow, ePow, S_A]; omega
  -- From level 37 to 73 given opaque aPow and E37
  have hFrom37 : ∀ (aPow : ℕ) (E37 : List ℤ),
      E37.length = 37 →
      E37.getD 3 0 = (L : ℤ) → E37.getD 5 0 = (K₁ : ℤ) → E37.getD 6 0 = (K₂ : ℤ) →
      E37.getD 7 0 = (Q : ℤ) → E37.getD 8 0 = (Bbits : ℤ) → E37.getD 15 0 = (k : ℤ) →
      E37.getD 16 0 = (k' : ℤ) → E37.getD 19 0 = (W : ℤ) → E37.getD 22 0 = (ci : ℤ) →
      E37.getD 23 0 = (ci' : ℤ) → E37.getD 26 0 = (q : ℤ) →
      E37.getD 29 0 = (S_A : ℤ) → E37.getD 36 0 = (aPow : ℤ) →
      IsTwin (stage1BP <| stage2AP <| stage2BP <|
          .count (shiftP (TS.call 3 61 [av 59, av 29, av 36]) 61 1) <|
          .count (shiftP (TS.call 3 62 [av 53, av 29, av 36]) 62 1) <|
          stage2CP body) 37
        (Pin E37 (fun m => HeapAt m aPow (encL ((List.range nPow).map (2 ^ ·)))))
        (fun _ _ => out) (fun _ => 2 * (4 + CS * (S_A + 1)) + wB + 39) (fun _ => fit) := by
    intro aPow E37 h37 g3 g5 g6 g7 g8 g15 g16 g19 g22 g23 g26 g29 g36
    let H2 : Mem → Prop := fun m => HeapAt m aPow (encL ((List.range nPow).map (2 ^ ·)))
    have hH2 : HM H2 := hm_heapAt _ _
    -- Level 37 -> 43 -> 52 -> 61 -> 62 -> 63 -> 73
    let E43 := E37 ++ [((aPow + K₁ : ℕ) : ℤ), (pK1 : ℤ), ((aPow + K₂ : ℕ) : ℤ), (pK2 : ℤ),
      ((aPow + Bbits : ℕ) : ℤ), (pB : ℤ)]
    have h43 : E43.length = 43 := by simp [E43, h37]
    let E52 := E43 ++ [(M0 : ℤ), (D0 : ℤ), (p21 : ℤ), (p121 : ℤ), (cSv : ℤ), ((cSv * 2 : ℕ) : ℤ),
      (D1 : ℤ), ((D1 * Q : ℕ) : ℤ), (D2 : ℤ)]
    have h52 : E52.length = 52 := by simp [E52, h43]
    let E61 := E52 ++ [((L + 1 : ℕ) : ℤ), (ddv : ℤ), ((Q + pK1 : ℕ) : ℤ), ((Q + pK1 + pB : ℕ) : ℤ),
      ((2 * ddv : ℕ) : ℤ), ((Q + pK1 + pB + 2 * ddv : ℕ) : ℤ), ((Q + pK1 + pB + 2 * ddv + M0 : ℕ) : ℤ),
      (bigAv : ℤ), ((W + 2 : ℕ) : ℤ)]
    have h61 : E61.length = 61 := by simp [E61, h52]
    let E62 := E61 ++ [((bigAv.size : ℕ) : ℤ)]
    have h62 : E62.length = 62 := by simp [E62, h61]
    let E63 := E62 ++ [((ddv.size : ℕ) : ℤ)]
    have h63 : E63.length = 63 := by simp [E63, h62]
    let E73 := E63 ++ [(aav : ℤ), ((5 * aav : ℕ) : ℤ), ((5 * aav + 3 : ℕ) : ℤ), (((5 * aav + 3) * 200 : ℕ) : ℤ),
      (((5 * aav + 3) * 200 + 4 : ℕ) : ℤ), ((K₁ + K₂ : ℕ) : ℤ), ((aPow + aav : ℕ) : ℤ), ((2 ^ aav : ℕ) : ℤ),
      ((aPow + 5 * aav : ℕ) : ℤ), ((2 ^ (5 * aav) : ℕ) : ℤ)]
    have h73 : E73.length = 73 := by simp [E73, h63]
    -- Lift key slots incrementally
    have f37 : ∀ j v, j < 37 → E37.getD j 0 = v → E61.getD j 0 = v := fun j v hj hv =>
      getD_ext h52 (by omega) (getD_ext h43 (by omega) (getD_ext h37 hj hv))
    have f61 : ∀ j v, j < 61 → E61.getD j 0 = v → E73.getD j 0 = v := fun j v hj hv =>
      getD_ext h63 (by omega) (getD_ext h62 (by omega) (getD_ext h61 hj hv))
    have e38_43 : E43.getD 38 0 = (pK1 : ℤ) := by change (E37 ++ _).getD (37 + 1) 0 = _; rw [getD_R h37]; rfl
    have e40_43 : E43.getD 40 0 = (pK2 : ℤ) := by change (E37 ++ _).getD (37 + 3) 0 = _; rw [getD_R h37]; rfl
    have e42_43 : E43.getD 42 0 = (pB : ℤ) := by change (E37 ++ _).getD (37 + 5) 0 = _; rw [getD_R h37]; rfl
    have e43_52 : E52.getD 43 0 = (M0 : ℤ) := by change (E43 ++ _).getD (43 + 0) 0 = _; rw [getD_R h43]; rfl
    have e44_52 : E52.getD 44 0 = (D0 : ℤ) := by change (E43 ++ _).getD (43 + 1) 0 = _; rw [getD_R h43]; rfl
    have e49_52 : E52.getD 49 0 = (D1 : ℤ) := by change (E43 ++ _).getD (43 + 6) 0 = _; rw [getD_R h43]; rfl
    have e51_52 : E52.getD 51 0 = (D2 : ℤ) := by change (E43 ++ _).getD (43 + 8) 0 = _; rw [getD_R h43]; rfl
    have e53_61 : E61.getD 53 0 = (ddv : ℤ) := by change (E52 ++ _).getD (52 + 1) 0 = _; rw [getD_R h52]; rfl
    have e59_61 : E61.getD 59 0 = (bigAv : ℤ) := by change (E52 ++ _).getD (52 + 7) 0 = _; rw [getD_R h52]; rfl
    have e60_61 : E61.getD 60 0 = ((W + 2 : ℕ) : ℤ) := by change (E52 ++ _).getD (52 + 8) 0 = _; rw [getD_R h52]; rfl
    have hEnv73 : Env73 E73 K₁ K₂ Q k W q aPow pK1 pB M0 D0 D1 D2 ddv aav (wa aav) :=
      { len := h73
        e5  := f61 5 _ (by omega) (f37 5 _ (by omega) g5)
        e6  := f61 6 _ (by omega) (f37 6 _ (by omega) g6)
        e7  := f61 7 _ (by omega) (f37 7 _ (by omega) g7)
        e15 := f61 15 _ (by omega) (f37 15 _ (by omega) g15)
        e19 := f61 19 _ (by omega) (f37 19 _ (by omega) g19)
        e26 := f61 26 _ (by omega) (f37 26 _ (by omega) g26)
        e36 := f61 36 _ (by omega) (f37 36 _ (by omega) g36)
        e38 := f61 38 _ (by omega) (getD_ext h52 (by omega) (getD_ext h43 (by omega) e38_43))
        e42 := f61 42 _ (by omega) (getD_ext h52 (by omega) (getD_ext h43 (by omega) e42_43))
        e43 := f61 43 _ (by omega) (getD_ext h52 (by omega) e43_52)
        e44 := f61 44 _ (by omega) (getD_ext h52 (by omega) e44_52)
        e49 := f61 49 _ (by omega) (getD_ext h52 (by omega) e49_52)
        e51 := f61 51 _ (by omega) (getD_ext h52 (by omega) e51_52)
        e53 := f61 53 _ (by omega) e53_61
        e60 := f61 60 _ (by omega) e60_61
        e62 := getD_ext h63 (by omega) (by change (E62 ++ _).getD (62 + 0) 0 = _; rw [getD_R h62]; rfl)
        e63 := by change (E63 ++ _).getD (63 + 0) 0 = _; rw [getD_R h63]; rfl
        e67 := by change (E63 ++ _).getD (63 + 4) 0 = _; rw [getD_R h63]; rfl
        e68 := by change (E63 ++ _).getD (63 + 5) 0 = _; rw [getD_R h63]; rfl
        e70 := by change (E63 ++ _).getD (63 + 7) 0 = _; rw [getD_R h63]; rfl
        e72 := by change (E63 ++ _).getD (63 + 9) 0 = _; rw [getD_R h63]; rfl }
    have hS2C := stage2C_twin (K₁ := K₁) (K₂ := K₂) (aPow := aPow) (nPow := nPow) (szA := bigAv.size)
      (cap := cap) (bB := fit) (E := E63) (H := H2) h63
      (getD_ext h62 (by omega) (getD_ext h61 (by omega) (f37 5 _ (by omega) g5)))
      (getD_ext h62 (by omega) (getD_ext h61 (by omega) (f37 6 _ (by omega) g6)))
      (getD_ext h62 (by omega) (getD_ext h61 (by omega) (f37 36 _ (by omega) g36)))
      (getD_ext h62 (by omega) (by change (E61 ++ _).getD (61 + 0) 0 = _; rw [getD_R h61]; rfl))
      (fun _ hm => hm) h5aa_lt hCapFit hWLCap hWDCap (hb aPow E73 hEnv73)
    have hcSize2 : IsTwin (TS.call 3 62 [av 53, av 29, av 36]) 62 (Pin E62 H2)
        (fun _ _ => (List.range S_A).flatMap fun k => if 2 ^ k ≤ ddv then [0] else [])
        (fun _ => CS * (S_A + 1)) (fun _ => fit) := by
      refine weakC (callP (pin_of (hS ddv S_A aPow nPow (by dsimp [nPow, ePow]; omega))) [av 53, av 29, av 36] rfl
        (by simp [Atom.WS]) (fun m hm => ⟨?_, hm⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
        rw [getD_ext h61 (by omega) e53_61, getD_ext h61 (by omega) (f37 29 _ (by omega) g29),
          getD_ext h61 (by omega) (f37 36 _ (by omega) g36)]
      · have hlm : TW5.argsLmax [av 53, av 29, av 36] = 0 := by decide
        rw [hlm]; exact max_le hCSFit (Nat.zero_le _)
    have hCnt2 := countShiftP hH2 h62 hcSize2 (rePin (by rw [size_len ddv S_A hdd_lt]) hS2C)
    have hcSize1 : IsTwin (TS.call 3 61 [av 59, av 29, av 36]) 61 (Pin E61 H2)
        (fun _ _ => (List.range S_A).flatMap fun k => if 2 ^ k ≤ bigAv then [0] else [])
        (fun _ => CS * (S_A + 1)) (fun _ => fit) := by
      refine weakC (callP (pin_of (hS bigAv S_A aPow nPow (by dsimp [nPow, ePow]; omega))) [av 59, av 29, av 36] rfl
        (by simp [Atom.WS]) (fun m hm => ⟨?_, hm⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
        rw [e59_61, f37 29 _ (by omega) g29, f37 36 _ (by omega) g36]
      · have hlm : TW5.argsLmax [av 59, av 29, av 36] = 0 := by decide
        rw [hlm]; exact max_le hCSFit (Nat.zero_le _)
    have hCnt1 := countShiftP hH2 h61 hcSize1 (rePin (by rw [size_len bigAv S_A hSA_lt]) hCnt2)
    have hS2B := stage2B_twin (L := L) (Q := Q) (k := k) (W := W) (pK1 := pK1) (pB := pB) (M0 := M0)
      (cap := 2 ^ S_A) (bB := fit) (E := E52) (H := H2) h52
      (getD_ext h43 (by omega) (getD_ext h37 (by omega) g3))
      (getD_ext h43 (by omega) (getD_ext h37 (by omega) g7))
      (getD_ext h43 (by omega) (getD_ext h37 (by omega) g15))
      (getD_ext h43 (by omega) (getD_ext h37 (by omega) g19))
      (getD_ext h43 (by omega) e38_43) (getD_ext h43 (by omega) e42_43) e43_52
      h2SA_fit (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by dsimp [S_A]; omega))) (le_of_lt hSA_lt) hW2_2SA
      (weakC hCnt1 (fun _ _ _ hp => hp) rfl le_rfl (by simp))
    have hS2A := stage2A_twin (L := L) (Q := Q) (k' := k') (ci := ci) (ci' := ci') (pK1 := pK1) (pK2 := pK2)
      (cap := 2 ^ S_A) (bB := fit) (E := E43) (H := H2) h43
      (getD_ext h37 (by omega) g3) (getD_ext h37 (by omega) g7) (getD_ext h37 (by omega) g16)
      (getD_ext h37 (by omega) g22) (getD_ext h37 (by omega) g23) e38_43 e40_43
      h2SA_fit hS2A.1 hS2A.2.1 hS2A.2.2.1 hS2A.2.2.2.1 hS2A.2.2.2.2.1
      hS2A.2.2.2.2.2.1 hS2A.2.2.2.2.2.2.1 hS2A.2.2.2.2.2.2.2.1 hS2A.2.2.2.2.2.2.2.2 hS2B
    have hS1B := stage1B_twin (K₁ := K₁) (K₂ := K₂) (Bbits := Bbits) (aPow := aPow) (nPow := nPow)
      (E := E37) (H := H2) h37 g5 g6 g8 g36 (fun _ hm => hm)
      (by dsimp [nPow, ePow]; omega) (by dsimp [nPow, ePow]; omega) (by dsimp [nPow, ePow, S_A]; omega) hS2A
    exact weakC hS1B (fun _ _ _ hp => hp) rfl (by omega) (by simp)
  -- Level 27 -> 34 -> 37
  let E34 := E27 ++ [((D + Bbits : ℕ) : ℤ), ((D + Bbits + L : ℕ) : ℤ), (S_A : ℤ), ((S_A + K₂ : ℕ) : ℤ),
    ((5 * (S_A + K₂) : ℕ) : ℤ), ((5 * (S_A + K₂) + K₁ : ℕ) : ℤ), (ePow : ℤ)]
  have h34 : E34.length = 34 := by simp [E34, hE27.len]
  have hPowCall : IsTwin (TP.call 1 34 [av 33]) 34 (Pin E34 (fun _ => True))
      (fun _ _ => encL ((List.range nPow).map (2 ^ ·))) (fun _ => CP * (ePow + 1)) (fun _ => fit) := by
    refine weakC (callP (pinEq (H := fun _ => True) (hP ePow)) [av 33] rfl (by simp [Atom.WS])
      (fun _ _ => ⟨?_, trivial⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
    · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
      change [(E27 ++ _).getD (27 + 6) 0] = _; rw [getD_R hE27.len]; rfl
    · have hlm : TW5.argsLmax [av 33] = 0 := by decide
      rw [hlm]; exact max_le hPowFit (Nat.zero_le _)
  have hMatPow := letP hm_true hPowCall (fun aPow => by
    let E37 := E34 ++ [((encL ((List.range nPow).map (2 ^ ·))).length : ℤ),
      ((aPow + (encL ((List.range nPow).map (2 ^ ·))).length : ℕ) : ℤ), (aPow : ℤ)]
    have h37 : E37.length = 37 := by simp [E37, h34]
    have f27 : ∀ j v, j < 27 → E27.getD j 0 = v → E37.getD j 0 = v := fun j v hj hv =>
      getD_ext h34 (by omega) (getD_ext hE27.len hj hv)
    have h37pf := hFrom37 aPow E37 h37
      (f27 3 _ (by omega) hE27.e3) (f27 5 _ (by omega) hE27.e5) (f27 6 _ (by omega) hE27.e6)
      (f27 7 _ (by omega) hE27.e7) (f27 8 _ (by omega) hE27.e8) (f27 15 _ (by omega) hE27.e15)
      (f27 16 _ (by omega) hE27.e16) (f27 19 _ (by omega) hE27.e19) (f27 22 _ (by omega) hE27.e22)
      (f27 23 _ (by omega) hE27.e23) (f27 26 _ (by omega) hE27.e26)
      (getD_ext h34 (by omega) (by change (E27 ++ _).getD (27 + 2) 0 = _; rw [getD_R hE27.len]; rfl))
      (by change (E34 ++ _).getD (34 + 2) 0 = _; rw [getD_R h34]; rfl)
    exact weakC h37pf (fun _ _ _ ⟨hx, hm⟩ => ⟨hx, hm.2⟩) rfl le_rfl le_rfl)
  have hTop := stage1A_twin (L := L) (K₁ := K₁) (K₂ := K₂) (Bbits := Bbits) (D := D)
    (cap := cap) (bB := fit) (E := E27) (H := fun _ => True) hE27.len
    hE27.e3 hE27.e5 hE27.e6 hE27.e8 hE27.e20 hCapFit hEPowCap
    (weakC hMatPow (fun _ _ _ hp => hp) rfl le_rfl (by simp))
  refine weakC hTop (fun _ _ _ hp => ⟨hp, trivial⟩) rfl ?_ (by simp)
  have hlenPow : (encL ((List.range nPow).map (2 ^ ·))).length = nPow := by simp [encL]
  rw [hlenPow]; dsimp [nPow, ePow, S_A]; omega

/-! ## Modular Stage 2: Middle prefix (levels 73 → 95) -/

private theorem keptMid_twin {Ta Tr3 Tp3 Ttg Ttr Ttp Ttj body : LProg}
    {Ca Cr3 Cp3 Ctg Ctr Ctp Ctj : ℕ}
    (ha : ∀ a s m : ℕ, IsTwin Ta 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i)) (fun _ => Ca * (m + 1)) (fun _ => (a + s * m).size + Ca))
    (hr3 : ∀ (base W D0 M0 D1 M1 D2 M2 aR : ℕ) (reg : List ℕ), reg.length = W →
      let g0 := frV base W D0 M0 reg
      let q1 := base + g0.length
      let g1 := frV q1 W D1 M1 reg
      let q2 := q1 + g1.length
      let g2 := frV q2 W D2 M2 reg
      IsTwin Tr3 9 (fun xs m => xs = [(base : ℤ), (W : ℤ), (D0 : ℤ), (M0 : ℤ), (D1 : ℤ), (M1 : ℤ),
          (D2 : ℤ), (M2 : ℤ), (aR : ℤ)] ∧ HeapAt m aR (encL reg))
        (fun _ _ => encGtL (g0 ++ (g1 ++ g2))) (fun _ => Cr3 * (W + 1) ^ 3)
        (fun _ => (base + 4 * (D0 + M0 + D1 + M1 + D2 + M2) + Cr3 * (W + 1) ^ 3).size + Cr3))
    (hp3 : ∀ (base W D0 M0 D1 M1 D2 M2 B aR : ℕ) (reg : List ℕ),
      reg.length = W → 0 < W → 0 < M0 → 0 < M1 → 0 < M2 → M0 ≤ 2 ^ W → M1 ≤ 2 ^ W → M2 ≤ 2 ^ W →
      let g0 := frV base W D0 M0 reg
      let q1 := base + g0.length
      let g1 := frV q1 W D1 M1 reg
      let q2 := q1 + g1.length
      IsTwin Tp3 10 (fun xs m => xs = [(base : ℤ), (W : ℤ), (D0 : ℤ), (M0 : ℤ), (D1 : ℤ), (M1 : ℤ),
          (D2 : ℤ), (M2 : ℤ), (B : ℤ), (aR : ℤ)] ∧ HeapAt m aR (encL reg))
        (fun _ _ => encL (fpV base W D0 M0 B reg ++ (fpV q1 W D1 M1 B reg ++ fpV q2 W D2 M2 B reg)))
        (fun _ => Cp3 * ((W + 1) ^ 3 + B))
        (fun _ => (base + 4 * (D0 + M0 + D1 + M1 + D2 + M2) + Cp3 * (W + 1) ^ 3).size + Cp3))
    (htg : ∀ (Q k d a b1 aIn : ℕ) (pins : List ℕ), pins.length = 3 * wa a →
      IsTwin Ttg 6 (fun xs m => xs = [(Q : ℤ), (k : ℤ), (d : ℤ), (a : ℤ), (b1 : ℤ), (aIn : ℤ)] ∧ HeapAt m aIn (encL pins))
        (fun _ _ => encGtL (WiredProduct.link b1 pins (gatesT Q k d (wa a))))
        (fun _ => Ctg * ((d + 1) * (wa a + 1) ^ 2))
        (fun _ => (b1 + Q + k + Ctg * ((d + 1) * (wa a + 1) ^ 2)).size + Ctg))
    (htr : ∀ (Q k d a : ℕ),
      IsTwin Ttr 4 (fun xs _ => xs = [(Q : ℤ), (k : ℤ), (d : ℤ), (a : ℤ)])
        (fun _ _ => TermTwin.encWords (4 * d + 6) (fun j => regT Q k d (wa a) j))
        (fun _ => Ctr * ((d + 1) * (wa a + 1) ^ 3))
        (fun _ => (Q + k + Ctr * ((d + 1) * (wa a + 1) ^ 3)).size + Ctr))
    (htp : ∀ (Q k d a b1 topTab aRaw : ℕ),
      IsTwin Ttp 5 (fun xs m => xs = [(d : ℤ), (a : ℤ), (b1 : ℤ), (topTab : ℤ), (aRaw : ℤ)] ∧
          HeapAt m aRaw (TermTwin.encWords (4 * d + 6) (fun j => regT Q k d (wa a) j)))
        (fun _ _ => encL (Idx.P d a (fun j => WiredScreen.resize ((regT Q k d (wa a) j).map (WiredProduct.port b1 topTab)) (iw a))))
        (fun _ => Ctp * ((d + 1) * (wa a + 1)))
        (fun _ => (b1 + topTab + (4 * d + 6) * wa a).size + Ctp))
    (htj : ∀ (Q k d a b1 topTab aRaw : ℕ),
      IsTwin Ttj 5 (fun xs m => xs = [(d : ℤ), (a : ℤ), (b1 : ℤ), (topTab : ℤ), (aRaw : ℤ)] ∧
          HeapAt m aRaw (TermTwin.encWords (4 * d + 6) (fun j => regT Q k d (wa a) j)))
        (fun _ _ => TermTwin.encWords (d + 1) (fun l => RecordTerminalBatch.flat (wa a) 3
          (fun j => (regT Q k d (wa a) (d + 3 + (3 * l + j))).map (WiredProduct.port b1 topTab))))
        (fun _ => Ctj * ((d + 1) * (wa a + 1)))
        (fun _ => (b1 + topTab + (4 * d + 6) * wa a).size + Ctj))
    {nPow K₁ K₂ Q k W q aPow pK1 pB M0 D0 D1 D2 ddv aav cap fit wB : ℕ}
    {E73 : List ℤ} {out : List ℤ} {reg inP : List ℕ} {vR vT : List Gt}
    {numP : ℕ → List ℕ} {fldP : ℕ → ℕ → List ℕ}
    (hE73 : Env73 E73 K₁ K₂ Q k W q aPow pK1 pB M0 D0 D1 D2 ddv aav (wa aav))
    (hreg_eq : reg = (List.range W).map fun t => (W + 2) + 1 * t)
    (hreg_len : reg.length = W)
    (hW_pos : 0 < W) (hM0_pos : 0 < M0) (hQ_pos : 0 < Q) (hpK1_pos : 0 < pK1)
    (hM0_W : M0 ≤ 2 ^ W) (hQ_W : Q ≤ 2 ^ W) (hpK1_W : pK1 ≤ 2 ^ W)
    (hvR_eq : vR = frV q W D0 M0 reg ++
      (frV (q + (frV q W D0 M0 reg).length) W D1 Q reg ++
       frV (q + (frV q W D0 M0 reg).length + (frV (q + (frV q W D0 M0 reg).length) W D1 Q reg).length) W D2 pK1 reg))
    (hinP_eq : inP = fpV q W D0 M0 (wa aav) reg ++
      (fpV (q + (frV q W D0 M0 reg).length) W D1 Q (wa aav) reg ++
       fpV (q + (frV q W D0 M0 reg).length + (frV (q + (frV q W D0 M0 reg).length) W D1 Q reg).length) W D2 pK1 (wa aav) reg))
    (hinP_len : inP.length = 3 * wa aav)
    (hvT_eq : vT = WiredProduct.link (q + vR.length) inP (gatesT Q k ddv (wa aav)))
    (hvT_pos : 1 ≤ vT.length)
    (hnumP_eq : numP = fun j => WiredScreen.resize ((regT Q k ddv (wa aav) j).map (WiredProduct.port (q + vR.length) (vT.length - 1))) (iw aav))
    (hfldP_eq : fldP = fun l j => (regT Q k ddv (wa aav) (ddv + 3 + (3 * l + j))).map (WiredProduct.port (q + vR.length) (vT.length - 1)))
    (hCapFit : cap.size ≤ fit)
    (hFit1 : 1 ≤ fit)
    (hFitReg : (W + 2 + 1 * W).size + Ca ≤ fit)
    (hFitR3 : (q + 4 * (D0 + M0 + D1 + Q + D2 + pK1) + Cr3 * (W + 1) ^ 3).size + Cr3 ≤ fit)
    (hFitP3 : (q + 4 * (D0 + M0 + D1 + Q + D2 + pK1) + Cp3 * (W + 1) ^ 3).size + Cp3 ≤ fit)
    (hFitTg : (q + vR.length + Q + k + Ctg * ((ddv + 1) * (wa aav + 1) ^ 2)).size + Ctg ≤ fit)
    (hFitTr : (Q + k + Ctr * ((ddv + 1) * (wa aav + 1) ^ 3)).size + Ctr ≤ fit)
    (hFitTp : (q + vR.length + (vT.length - 1) + (4 * ddv + 6) * wa aav).size + Ctp ≤ fit)
    (hFitTj : (q + vR.length + (vT.length - 1) + (4 * ddv + 6) * wa aav).size + Ctj ≤ fit)
    (hCapB1 : q + vR.length ≤ cap)
    (hCapB2 : q + vR.length + vT.length ≤ cap)
    (hb : ∀ (aReg aIn aRaw aP aJ : ℕ) (E95 : List ℤ),
      Env95 E95 K₁ K₂ Q k W q aPow pK1 pB M0 D0 D1 D2 ddv aav (wa aav)
        aReg (q + vR.length) aIn (q + vR.length + vT.length) aP aJ →
      IsTwin body 95 (Pin E95 (Heap95 nPow Q k ddv aav reg inP numP fldP aPow aReg aIn aRaw aP aJ))
        (fun _ _ => out) (fun _ => wB) (fun _ => fit)) :
    IsTwin (keptMidP Ta Tr3 Tp3 Ttg Ttr Ttp Ttj body) 73
      (Pin E73 (fun m => HeapAt m aPow (encL ((List.range nPow).map (2 ^ ·)))))
      (fun _ _ => out)
      (fun _ => Ca * (W + 1) + 7 * W + Cr3 * (W + 1) ^ 3 + Cp3 * ((W + 1) ^ 3 + wa aav) + 7 * (3 * wa aav) +
        Ctg * ((ddv + 1) * (wa aav + 1) ^ 2) + Ctr * ((ddv + 1) * (wa aav + 1) ^ 3) +
        7 * ((4 * ddv + 6) * wa aav) + Ctp * ((ddv + 1) * (wa aav + 1)) + 7 * ((ddv + 3) * iw aav) +
        Ctj * ((ddv + 1) * (wa aav + 1)) + 7 * ((ddv + 1) * (3 * wa aav)) + wB + 63)
      (fun _ => fit) := by
  let WLv := wa aav
  let b1v := q + vR.length
  let topT := vT.length - 1
  let b2v := b1v + vT.length
  have hlRaw_eq : (TermTwin.encWords (4 * ddv + 6) (fun j => regT Q k ddv WLv j)).length = (4 * ddv + 6) * WLv := by
    unfold TermTwin.encWords; simp only [encL, List.length_map]
    exact length_flatMap_range (4 * ddv + 6) (fun j _ => regT_len Q k ddv WLv j)
  have hlP_eq : (encL (Idx.P ddv aav numP)).length = (ddv + 3) * iw aav := by
    simp only [encL, List.length_map]; exact P_len ddv aav _
  have hlJ_eq : (TermTwin.encWords (ddv + 1) (fun l => RecordTerminalBatch.flat WLv 3 (fldP l))).length =
      (ddv + 1) * (3 * WLv) := by
    unfold TermTwin.encWords; simp only [encL, List.length_map]
    exact length_flatMap_range (ddv + 1) (fun _ _ => List.length_ofFn)
  let HPow : Mem → Prop := fun m => HeapAt m aPow (encL ((List.range nPow).map (2 ^ ·)))
  have hHPow : HM HPow := hm_heapAt _ _
  -- Step 1 (73 -> 76): regPins
  have hcReg : IsTwin (Ta.call 3 73 [av 60, al 1, av 19]) 73 (Pin E73 HPow)
      (fun _ _ => encL reg) (fun _ => Ca * (W + 1)) (fun _ => fit) := by
    refine weakC (callP (pinEq (H := fun _ => True) (ha (W + 2) 1 W)) [av 60, al 1, av 19] rfl
      (by simp [Atom.WS]) (fun _ _ => ⟨?_, trivial⟩)) (fun _ _ _ hp => hp) (by rw [hreg_eq]) le_rfl ?_
    · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, hE73.e60, hE73.e19]; rfl
    · have hlm : TW5.argsLmax [av 60, al 1, av 19] = 1 := by decide
      rw [hlm]; exact max_le hFitReg hFit1
  have hFrom76 : ∀ aReg : ℕ,
      let E76 := E73 ++ [((encL reg).length : ℤ), ((aReg + (encL reg).length : ℕ) : ℤ), (aReg : ℤ)]
      let H3 : Mem → Prop := fun m => HPow m ∧ HeapAt m aReg (encL reg)
      IsTwin (.count (shiftP (Tr3.call 9 76 [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 75]) 76 1) <|
          divAddP 76 26 <|
          matP 79 (shiftP (Tp3.call 10 79 [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 67, av 75]) 79 1) <|
          .count (shiftP (Ttg.call 6 82 [av 7, av 15, av 53, av 63, av 78, av 81]) 82 1) <|
          divSubAddP 82 78 <|
          matP 86 (shiftP (Ttr.call 4 86 [av 7, av 15, av 53, av 63]) 86 1) <|
          matP 89 (shiftP (Ttp.call 5 89 [av 53, av 63, av 78, av 84, av 88]) 89 1) <|
          matP 92 (shiftP (Ttj.call 5 92 [av 53, av 63, av 78, av 84, av 88]) 92 1) body)
        76 (Pin E76 H3) (fun _ _ => out)
        (fun _ => Cr3 * (W + 1) ^ 3 + Cp3 * ((W + 1) ^ 3 + WLv) + 7 * (3 * WLv) +
          Ctg * ((ddv + 1) * (WLv + 1) ^ 2) + Ctr * ((ddv + 1) * (WLv + 1) ^ 3) +
          7 * ((4 * ddv + 6) * WLv) + Ctp * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 3) * iw aav) +
          Ctj * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 1) * (3 * WLv)) + wB + 53)
        (fun _ => fit) := by
    intro aReg E76 H3
    have hH3 : HM H3 := hHPow.and aReg (encL reg)
    have h76 : E76.length = 76 := by simp [E76, hE73.len]
    have e75_76 : E76.getD 75 0 = (aReg : ℤ) := by change (E73 ++ _).getD (73 + 2) 0 = _; rw [getD_R hE73.len]; rfl
    have hcR3 : IsTwin (Tr3.call 9 76 [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 75]) 76
        (Pin E76 H3) (fun _ _ => encGtL vR) (fun _ => Cr3 * (W + 1) ^ 3) (fun _ => fit) := by
      refine weakC (callP (pin_of (hr3 q W D0 M0 D1 Q D2 pK1 aReg reg hreg_len))
        [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 75] rfl (by simp [Atom.WS])
        (fun m hm => ⟨?_, hm.2⟩)) (fun _ _ _ hp => hp) (by rw [hvR_eq]) le_rfl ?_
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
        rw [getD_ext hE73.len (by omega) hE73.e26, getD_ext hE73.len (by omega) hE73.e19,
          getD_ext hE73.len (by omega) hE73.e44, getD_ext hE73.len (by omega) hE73.e43,
          getD_ext hE73.len (by omega) hE73.e49, getD_ext hE73.len (by omega) hE73.e7,
          getD_ext hE73.len (by omega) hE73.e51, getD_ext hE73.len (by omega) hE73.e38, e75_76]
      · have hlm : TW5.argsLmax [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 75] = 0 := by decide
        rw [hlm]; exact max_le hFitR3 (Nat.zero_le _)
    -- Level 79
    let E79 := E76 ++ [((3 * vR.length : ℕ) : ℤ), (vR.length : ℤ), (b1v : ℤ)]
    have h79 : E79.length = 79 := by simp [E79, h76]
    have e78_79 : E79.getD 78 0 = (b1v : ℤ) := by change (E76 ++ _).getD (76 + 2) 0 = _; rw [getD_R h76]; rfl
    have f73_79 : ∀ j v, j < 73 → E73.getD j 0 = v → E79.getD j 0 = v := fun j v hj hv =>
      getD_ext h76 (by omega) (getD_ext hE73.len hj hv)
    have hcP3 : IsTwin (Tp3.call 10 79 [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 67, av 75]) 79
        (Pin E79 H3) (fun _ _ => encL inP) (fun _ => Cp3 * ((W + 1) ^ 3 + WLv)) (fun _ => fit) := by
      refine weakC (callP (pin_of (hp3 q W D0 M0 D1 Q D2 pK1 WLv aReg reg hreg_len hW_pos hM0_pos hQ_pos hpK1_pos hM0_W hQ_W hpK1_W))
        [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 67, av 75] rfl (by simp [Atom.WS])
        (fun m hm => ⟨?_, hm.2⟩)) (fun _ _ _ hp => hp) (by rw [hinP_eq]) le_rfl ?_
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
        rw [f73_79 26 _ (by omega) hE73.e26, f73_79 19 _ (by omega) hE73.e19,
          f73_79 44 _ (by omega) hE73.e44, f73_79 43 _ (by omega) hE73.e43,
          f73_79 49 _ (by omega) hE73.e49, f73_79 7 _ (by omega) hE73.e7,
          f73_79 51 _ (by omega) hE73.e51, f73_79 38 _ (by omega) hE73.e38,
          f73_79 67 _ (by omega) hE73.e67, getD_ext h76 (by omega) e75_76]
      · have hlm : TW5.argsLmax [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 67, av 75] = 0 := by decide
        rw [hlm]; exact max_le hFitP3 (Nat.zero_le _)
    have hMatIn := letP hH3 hcP3 (fun aIn => show IsTwin
        (.count (shiftP (Ttg.call 6 82 [av 7, av 15, av 53, av 63, av 78, av 81]) 82 1) <|
          divSubAddP 82 78 <|
          matP 86 (shiftP (Ttr.call 4 86 [av 7, av 15, av 53, av 63]) 86 1) <|
          matP 89 (shiftP (Ttp.call 5 89 [av 53, av 63, av 78, av 84, av 88]) 89 1) <|
          matP 92 (shiftP (Ttj.call 5 92 [av 53, av 63, av 78, av 84, av 88]) 92 1) body)
        82 (Pin (E79 ++ [((encL inP).length : ℤ), ((aIn + (encL inP).length : ℕ) : ℤ), (aIn : ℤ)])
          (fun m => H3 m ∧ HeapAt m aIn (encL inP)))
        (fun _ _ => out)
        (fun _ => 4 + Ctg * ((ddv + 1) * (WLv + 1) ^ 2) +
          (Ctr * ((ddv + 1) * (WLv + 1) ^ 3) + 7 * ((4 * ddv + 6) * WLv) +
          (Ctp * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 3) * iw aav) +
          (Ctj * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 1) * (3 * WLv)) + wB + 10) + 10) + 10 + 3))
        (fun _ => fit) by
      let E82 := E79 ++ [((encL inP).length : ℤ), ((aIn + (encL inP).length : ℕ) : ℤ), (aIn : ℤ)]
      let H4 : Mem → Prop := fun m => H3 m ∧ HeapAt m aIn (encL inP)
      have hH4 : HM H4 := hH3.and aIn (encL inP)
      have h82 : E82.length = 82 := by simp [E82, h79]
      have e81_82 : E82.getD 81 0 = (aIn : ℤ) := by change (E79 ++ _).getD (79 + 2) 0 = _; rw [getD_R h79]; rfl
      have hcTg : IsTwin (Ttg.call 6 82 [av 7, av 15, av 53, av 63, av 78, av 81]) 82
          (Pin E82 H4) (fun _ _ => encGtL vT) (fun _ => Ctg * ((ddv + 1) * (WLv + 1) ^ 2)) (fun _ => fit) := by
        refine weakC (callP (pin_of (htg Q k ddv aav b1v aIn inP hinP_len))
          [av 7, av 15, av 53, av 63, av 78, av 81] rfl (by simp [Atom.WS])
          (fun m hm => ⟨?_, hm.2⟩)) (fun _ _ _ hp => hp) (by rw [hvT_eq]) le_rfl ?_
        · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
          rw [getD_ext h79 (by omega) (f73_79 7 _ (by omega) hE73.e7),
            getD_ext h79 (by omega) (f73_79 15 _ (by omega) hE73.e15),
            getD_ext h79 (by omega) (f73_79 53 _ (by omega) hE73.e53),
            getD_ext h79 (by omega) (f73_79 63 _ (by omega) hE73.e63),
            getD_ext h79 (by omega) e78_79, e81_82]
        · have hlm : TW5.argsLmax [av 7, av 15, av 53, av 63, av 78, av 81] = 0 := by decide
          rw [hlm]; exact max_le hFitTg (Nat.zero_le _)
      let E86 := E82 ++ [((3 * vT.length : ℕ) : ℤ), (vT.length : ℤ), (topT : ℤ), (b2v : ℤ)]
      have h86 : E86.length = 86 := by simp [E86, h82]
      have e84_86 : E86.getD 84 0 = (topT : ℤ) := by change (E82 ++ _).getD (82 + 2) 0 = _; rw [getD_R h82]; rfl
      have e85_86 : E86.getD 85 0 = (b2v : ℤ) := by change (E82 ++ _).getD (82 + 3) 0 = _; rw [getD_R h82]; rfl
      have f79_86 : ∀ j v, j < 79 → E79.getD j 0 = v → E86.getD j 0 = v := fun j v hj hv =>
        getD_ext h82 (by omega) (getD_ext h79 hj hv)
      have hcTr : IsTwin (Ttr.call 4 86 [av 7, av 15, av 53, av 63]) 86 (Pin E86 H4)
          (fun _ _ => TermTwin.encWords (4 * ddv + 6) (fun j => regT Q k ddv WLv j))
          (fun _ => Ctr * ((ddv + 1) * (WLv + 1) ^ 3)) (fun _ => fit) := by
        refine weakC (callP (pinEq (H := fun _ => True) (htr Q k ddv aav)) [av 7, av 15, av 53, av 63] rfl
          (by simp [Atom.WS]) (fun _ _ => ⟨?_, trivial⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
        · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
          rw [f79_86 7 _ (by omega) (f73_79 7 _ (by omega) hE73.e7),
            f79_86 15 _ (by omega) (f73_79 15 _ (by omega) hE73.e15),
            f79_86 53 _ (by omega) (f73_79 53 _ (by omega) hE73.e53),
            f79_86 63 _ (by omega) (f73_79 63 _ (by omega) hE73.e63)]
        · have hlm : TW5.argsLmax [av 7, av 15, av 53, av 63] = 0 := by decide
          rw [hlm]; exact max_le hFitTr (Nat.zero_le _)
      have hMatRaw := letP hH4 hcTr (fun aRaw => show IsTwin
          (matP 89 (shiftP (Ttp.call 5 89 [av 53, av 63, av 78, av 84, av 88]) 89 1) <|
            matP 92 (shiftP (Ttj.call 5 92 [av 53, av 63, av 78, av 84, av 88]) 92 1) body)
          89 (Pin (E86 ++ [((TermTwin.encWords (4 * ddv + 6) (fun j => regT Q k ddv WLv j)).length : ℤ),
            ((aRaw + (TermTwin.encWords (4 * ddv + 6) (fun j => regT Q k ddv WLv j)).length : ℕ) : ℤ), (aRaw : ℤ)])
            (fun m => H4 m ∧ HeapAt m aRaw (TermTwin.encWords (4 * ddv + 6) (fun j => regT Q k ddv WLv j))))
          (fun _ _ => out)
          (fun _ => Ctp * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 3) * iw aav) +
            (Ctj * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 1) * (3 * WLv)) + wB + 10) + 10)
          (fun _ => fit) by
        let vRaw := TermTwin.encWords (4 * ddv + 6) (fun j => regT Q k ddv WLv j)
        let E89 := E86 ++ [(vRaw.length : ℤ), ((aRaw + vRaw.length : ℕ) : ℤ), (aRaw : ℤ)]
        let H5 : Mem → Prop := fun m => H4 m ∧ HeapAt m aRaw vRaw
        have hH5 : HM H5 := hH4.and aRaw vRaw
        have h89 : E89.length = 89 := by simp [E89, h86]
        have e88_89 : E89.getD 88 0 = (aRaw : ℤ) := by change (E86 ++ _).getD (86 + 2) 0 = _; rw [getD_R h86]; rfl
        have hcTp : IsTwin (Ttp.call 5 89 [av 53, av 63, av 78, av 84, av 88]) 89 (Pin E89 H5)
            (fun _ _ => encL (Idx.P ddv aav numP)) (fun _ => Ctp * ((ddv + 1) * (WLv + 1))) (fun _ => fit) := by
          refine weakC (callP (pin_of (htp Q k ddv aav b1v topT aRaw))
            [av 53, av 63, av 78, av 84, av 88] rfl (by simp [Atom.WS])
            (fun m hm => ⟨?_, hm.2⟩)) (fun _ _ _ hp => hp) (by rw [hnumP_eq]) le_rfl ?_
          · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
            rw [getD_ext h86 (by omega) (f79_86 53 _ (by omega) (f73_79 53 _ (by omega) hE73.e53)),
              getD_ext h86 (by omega) (f79_86 63 _ (by omega) (f73_79 63 _ (by omega) hE73.e63)),
              getD_ext h86 (by omega) (f79_86 78 _ (by omega) e78_79),
              getD_ext h86 (by omega) e84_86, e88_89]
          · have hlm : TW5.argsLmax [av 53, av 63, av 78, av 84, av 88] = 0 := by decide
            rw [hlm]; exact max_le hFitTp (Nat.zero_le _)
        have hMatP := letP hH5 hcTp (fun aP => show IsTwin
            (matP 92 (shiftP (Ttj.call 5 92 [av 53, av 63, av 78, av 84, av 88]) 92 1) body)
            92 (Pin (E89 ++ [((encL (Idx.P ddv aav numP)).length : ℤ),
              ((aP + (encL (Idx.P ddv aav numP)).length : ℕ) : ℤ), (aP : ℤ)])
              (fun m => H5 m ∧ HeapAt m aP (encL (Idx.P ddv aav numP))))
            (fun _ _ => out)
            (fun _ => Ctj * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 1) * (3 * WLv)) + wB + 10)
            (fun _ => fit) by
          let vP := encL (Idx.P ddv aav numP)
          let E92 := E89 ++ [(vP.length : ℤ), ((aP + vP.length : ℕ) : ℤ), (aP : ℤ)]
          let H6 : Mem → Prop := fun m => H5 m ∧ HeapAt m aP vP
          have hH6 : HM H6 := hH5.and aP vP
          have h92 : E92.length = 92 := by simp [E92, h89]
          have e91_92 : E92.getD 91 0 = (aP : ℤ) := by change (E89 ++ _).getD (89 + 2) 0 = _; rw [getD_R h89]; rfl
          have hcTj : IsTwin (Ttj.call 5 92 [av 53, av 63, av 78, av 84, av 88]) 92 (Pin E92 H6)
              (fun _ _ => TermTwin.encWords (ddv + 1) (fun l => RecordTerminalBatch.flat WLv 3 (fldP l)))
              (fun _ => Ctj * ((ddv + 1) * (WLv + 1))) (fun _ => fit) := by
            refine weakC (callP (pin_of (htj Q k ddv aav b1v topT aRaw))
              [av 53, av 63, av 78, av 84, av 88] rfl (by simp [Atom.WS])
              (fun m hm => ⟨?_, hm.1.2⟩)) (fun _ _ _ hp => hp) (by rw [hfldP_eq]) le_rfl ?_
            · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
              rw [getD_ext h89 (by omega) (getD_ext h86 (by omega) (f79_86 53 _ (by omega) (f73_79 53 _ (by omega) hE73.e53))),
                getD_ext h89 (by omega) (getD_ext h86 (by omega) (f79_86 63 _ (by omega) (f73_79 63 _ (by omega) hE73.e63))),
                getD_ext h89 (by omega) (getD_ext h86 (by omega) (f79_86 78 _ (by omega) e78_79)),
                getD_ext h89 (by omega) (getD_ext h86 (by omega) e84_86),
                getD_ext h89 (by omega) e88_89]
            · have hlm : TW5.argsLmax [av 53, av 63, av 78, av 84, av 88] = 0 := by decide
              rw [hlm]; exact max_le hFitTj (Nat.zero_le _)
          have hMatJ := letP hH6 hcTj (fun aJ => by
            let vJ := TermTwin.encWords (ddv + 1) (fun l => RecordTerminalBatch.flat WLv 3 (fldP l))
            let E95 := E92 ++ [(vJ.length : ℤ), ((aJ + vJ.length : ℕ) : ℤ), (aJ : ℤ)]
            have h95 : E95.length = 95 := by simp [E95, h92]
            have f86_95 : ∀ j v, j < 86 → E86.getD j 0 = v → E95.getD j 0 = v := fun j v hj hv =>
              getD_ext h92 (by omega) (getD_ext h89 (by omega) (getD_ext h86 hj hv))
            have f73_95 : ∀ j v, j < 73 → E73.getD j 0 = v → E95.getD j 0 = v := fun j v hj hv =>
              f86_95 j v (by omega) (f79_86 j v (by omega) (f73_79 j v hj hv))
            have hEnv95 : Env95 E95 K₁ K₂ Q k W q aPow pK1 pB M0 D0 D1 D2 ddv aav WLv aReg b1v aIn b2v aP aJ :=
              { len := h95
                e5  := f73_95 5 _ (by omega) hE73.e5
                e6  := f73_95 6 _ (by omega) hE73.e6
                e7  := f73_95 7 _ (by omega) hE73.e7
                e15 := f73_95 15 _ (by omega) hE73.e15
                e19 := f73_95 19 _ (by omega) hE73.e19
                e26 := f73_95 26 _ (by omega) hE73.e26
                e36 := f73_95 36 _ (by omega) hE73.e36
                e38 := f73_95 38 _ (by omega) hE73.e38
                e42 := f73_95 42 _ (by omega) hE73.e42
                e43 := f73_95 43 _ (by omega) hE73.e43
                e44 := f73_95 44 _ (by omega) hE73.e44
                e49 := f73_95 49 _ (by omega) hE73.e49
                e51 := f73_95 51 _ (by omega) hE73.e51
                e53 := f73_95 53 _ (by omega) hE73.e53
                e62 := f73_95 62 _ (by omega) hE73.e62
                e63 := f73_95 63 _ (by omega) hE73.e63
                e68 := f73_95 68 _ (by omega) hE73.e68
                e70 := f73_95 70 _ (by omega) hE73.e70
                e72 := f73_95 72 _ (by omega) hE73.e72
                e75 := f86_95 75 _ (by omega) (f79_86 75 _ (by omega) (getD_ext h76 (by omega) e75_76))
                e78 := f86_95 78 _ (by omega) (f79_86 78 _ (by omega) e78_79)
                e81 := f86_95 81 _ (by omega) (getD_ext h82 (by omega) e81_82)
                e85 := f86_95 85 _ (by omega) e85_86
                e91 := getD_ext h92 (by omega) e91_92
                e94 := by change (E92 ++ _).getD (92 + 2) 0 = _; rw [getD_R h92]; rfl }
            exact weakC (hb aReg aIn aRaw aP aJ E95 hEnv95)
              (fun _ _ _ ⟨hx, hm⟩ => ⟨hx, ⟨hm.1.1.1.1.1, hm.1.1.1.1.2, hm.1.1.1.2, hm.1.1.2, hm.1.2, hm.2⟩⟩)
              rfl le_rfl le_rfl)
          exact weakC hMatJ (fun _ _ _ hp => hp) rfl (by rw [hlJ_eq]) (by simp))
        exact weakC hMatP (fun _ _ _ hp => hp) rfl (by rw [hlP_eq]) (by simp))
      have hMatRaw' : IsTwin
          (matP 86 (shiftP (Ttr.call 4 86 [av 7, av 15, av 53, av 63]) 86 1) <|
            matP 89 (shiftP (Ttp.call 5 89 [av 53, av 63, av 78, av 84, av 88]) 89 1) <|
            matP 92 (shiftP (Ttj.call 5 92 [av 53, av 63, av 78, av 84, av 88]) 92 1) body)
          86 (Pin E86 H4) (fun _ _ => out)
          (fun _ => Ctr * ((ddv + 1) * (WLv + 1) ^ 3) + 7 * ((4 * ddv + 6) * WLv) +
            (Ctp * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 3) * iw aav) +
            (Ctj * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 1) * (3 * WLv)) + wB + 10) + 10) + 10)
          (fun _ => fit) :=
        weakC hMatRaw (fun _ _ _ hp => hp) rfl (by rw [hlRaw_eq]) (by simp)
      have hDivT : IsTwin (divSubAddP 82 78 <|
            matP 86 (shiftP (Ttr.call 4 86 [av 7, av 15, av 53, av 63]) 86 1) <|
            matP 89 (shiftP (Ttp.call 5 89 [av 53, av 63, av 78, av 84, av 88]) 89 1) <|
            matP 92 (shiftP (Ttj.call 5 92 [av 53, av 63, av 78, av 84, av 88]) 92 1) body)
          83 (Pin (E82 ++ [((encGtL vT).length : ℤ)]) H4) (fun _ _ => out)
          (fun _ => Ctr * ((ddv + 1) * (WLv + 1) ^ 3) + 7 * ((4 * ddv + 6) * WLv) +
            (Ctp * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 3) * iw aav) +
            (Ctj * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 1) * (3 * WLv)) + wB + 10) + 10) + 10 + 3)
          (fun _ => fit) := by
        rw [W5ak.encGtL_length vT]
        exact divSubAdd_twin (base := b1v) (len := vT.length) (cap := cap) h82 (by omega)
          (getD_ext h79 (by omega) e78_79) hvT_pos hCapFit hCapB2 hMatRaw'
      exact weakC (countShiftP hH4 h82 hcTg hDivT) (fun _ _ _ hp => hp) rfl le_rfl (by simp))
    have hMatIn' : IsTwin
        (matP 79 (shiftP (Tp3.call 10 79 [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 67, av 75]) 79 1) <|
          .count (shiftP (Ttg.call 6 82 [av 7, av 15, av 53, av 63, av 78, av 81]) 82 1) <|
          divSubAddP 82 78 <|
          matP 86 (shiftP (Ttr.call 4 86 [av 7, av 15, av 53, av 63]) 86 1) <|
          matP 89 (shiftP (Ttp.call 5 89 [av 53, av 63, av 78, av 84, av 88]) 89 1) <|
          matP 92 (shiftP (Ttj.call 5 92 [av 53, av 63, av 78, av 84, av 88]) 92 1) body)
        79 (Pin E79 H3) (fun _ _ => out)
        (fun _ => Cp3 * ((W + 1) ^ 3 + WLv) + 7 * (3 * WLv) +
          (4 + Ctg * ((ddv + 1) * (WLv + 1) ^ 2) +
          (Ctr * ((ddv + 1) * (WLv + 1) ^ 3) + 7 * ((4 * ddv + 6) * WLv) +
          (Ctp * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 3) * iw aav) +
          (Ctj * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 1) * (3 * WLv)) + wB + 10) + 10) + 10 + 3)) + 10)
        (fun _ => fit) :=
      weakC hMatIn (fun _ _ _ hp => hp) rfl (by simp [encL, hinP_len, WLv]) (by simp)
    have hDivR : IsTwin (divAddP 76 26 <|
          matP 79 (shiftP (Tp3.call 10 79 [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 67, av 75]) 79 1) <|
          .count (shiftP (Ttg.call 6 82 [av 7, av 15, av 53, av 63, av 78, av 81]) 82 1) <|
          divSubAddP 82 78 <|
          matP 86 (shiftP (Ttr.call 4 86 [av 7, av 15, av 53, av 63]) 86 1) <|
          matP 89 (shiftP (Ttp.call 5 89 [av 53, av 63, av 78, av 84, av 88]) 89 1) <|
          matP 92 (shiftP (Ttj.call 5 92 [av 53, av 63, av 78, av 84, av 88]) 92 1) body)
        77 (Pin (E76 ++ [((encGtL vR).length : ℤ)]) H3) (fun _ _ => out)
        (fun _ => Cp3 * ((W + 1) ^ 3 + WLv) + 7 * (3 * WLv) +
          (4 + Ctg * ((ddv + 1) * (WLv + 1) ^ 2) +
          (Ctr * ((ddv + 1) * (WLv + 1) ^ 3) + 7 * ((4 * ddv + 6) * WLv) +
          (Ctp * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 3) * iw aav) +
          (Ctj * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 1) * (3 * WLv)) + wB + 10) + 10) + 10 + 3)) + 10 + 2)
        (fun _ => fit) := by
      rw [W5ak.encGtL_length vR]
      exact divAdd_twin (base := q) (len := vR.length) (cap := cap) h76 (by omega)
        (getD_ext hE73.len (by omega) hE73.e26) hCapFit hCapB1 hMatIn'
    exact weakC (countShiftP hH3 h76 hcR3 hDivR) (fun _ _ _ hp => hp) rfl (by omega) (by simp)
  have hLetReg := letP hHPow hcReg hFrom76
  refine weakC hLetReg (fun _ _ _ hp => hp) rfl ?_ (by simp)
  have hlReg : (encL reg).length = W := by simp [encL, hreg_len]
  rw [hlReg]; dsimp [WLv]; omega

/-! ## Modular Stage 3: Level-95 bodies (`prefix1` and `block`) -/

private theorem keptBodies_twin {Tr3 Ttg Tpw : LProg} {Cr3 Ctg Cpw : ℕ}
    (hr3 : ∀ (base W D0 M0 D1 M1 D2 M2 aR : ℕ) (reg : List ℕ), reg.length = W →
      let g0 := frV base W D0 M0 reg
      let q1 := base + g0.length
      let g1 := frV q1 W D1 M1 reg
      let q2 := q1 + g1.length
      let g2 := frV q2 W D2 M2 reg
      IsTwin Tr3 9 (fun xs m => xs = [(base : ℤ), (W : ℤ), (D0 : ℤ), (M0 : ℤ), (D1 : ℤ), (M1 : ℤ),
          (D2 : ℤ), (M2 : ℤ), (aR : ℤ)] ∧ HeapAt m aR (encL reg))
        (fun _ _ => encGtL (g0 ++ (g1 ++ g2))) (fun _ => Cr3 * (W + 1) ^ 3)
        (fun _ => (base + 4 * (D0 + M0 + D1 + M1 + D2 + M2) + Cr3 * (W + 1) ^ 3).size + Cr3))
    (htg : ∀ (Q k d a b1 aIn : ℕ) (pins : List ℕ), pins.length = 3 * wa a →
      IsTwin Ttg 6 (fun xs m => xs = [(Q : ℤ), (k : ℤ), (d : ℤ), (a : ℤ), (b1 : ℤ), (aIn : ℤ)] ∧ HeapAt m aIn (encL pins))
        (fun _ _ => encGtL (WiredProduct.link b1 pins (gatesT Q k d (wa a))))
        (fun _ => Ctg * ((d + 1) * (wa a + 1) ^ 2))
        (fun _ => (b1 + Q + k + Ctg * ((d + 1) * (wa a + 1) ^ 2)).size + Ctg))
    (hpw : ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow nPow : ℕ) (w : ℕ → List ℕ) (p : ℕ → ℕ → List ℕ),
      1 ≤ d → K₁ ≤ nPow → Idx.h d < nPow → K₂ ≤ wa a → Idx.h d ≤ iw a →
      IsTwin Tpw 18 (Pin (pubWrapArgs d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow) (PubWrapHeap d a aP aJ aPow nPow w p))
        (fun _ _ => encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
        (fun _ => Cpw * ((d + 1) * (wa a + (K₁ + K₂) + 1) ^ 3))
        (fun _ => (2 * (base + z + o + q₁ + q₂) + Cpw * ((d + 1) * (wa a + (K₁ + K₂) + 1) ^ 3)).size +
          (payCap (wa a) a Q B).size + Cpw))
    {nPow K₁ K₂ Q k W q aPow pK1 pB M0 D0 D1 D2 ddv aav aReg aIn aRaw aP aJ cap fit : ℕ}
    {E95 : List ℤ} {reg inP : List ℕ} {vR vT : List Gt} {numP : ℕ → List ℕ} {fldP : ℕ → ℕ → List ℕ}
    (hE95 : Env95 E95 K₁ K₂ Q k W q aPow pK1 pB M0 D0 D1 D2 ddv aav (wa aav)
      aReg (q + vR.length) aIn (q + vR.length + vT.length) aP aJ)
    (hreg_len : reg.length = W) (hinP_len : inP.length = 3 * wa aav)
    (hvR_eq : vR = frV q W D0 M0 reg ++
      (frV (q + (frV q W D0 M0 reg).length) W D1 Q reg ++
       frV (q + (frV q W D0 M0 reg).length + (frV (q + (frV q W D0 M0 reg).length) W D1 Q reg).length) W D2 pK1 reg))
    (hvT_eq : vT = WiredProduct.link (q + vR.length) inP (gatesT Q k ddv (wa aav)))
    (hdd_pos : 1 ≤ ddv) (hK1_nP : K₁ ≤ nPow) (hih_nP : Idx.h ddv < nPow) (hK2_WL : K₂ ≤ wa aav) (hih_iw : Idx.h ddv ≤ iw aav)
    (hCapFit : cap.size ≤ fit) (hFit1 : 1 ≤ fit)
    (hFitR3 : (q + 4 * (D0 + M0 + D1 + Q + D2 + pK1) + Cr3 * (W + 1) ^ 3).size + Cr3 ≤ fit)
    (hFitTg : (q + vR.length + Q + k + Ctg * ((ddv + 1) * (wa aav + 1) ^ 2)).size + Ctg ≤ fit)
    (hFitPw1 : (2 * (q + vR.length + vT.length + 0 + 1 + 1 + 0) + Cpw * ((ddv + 1) * (wa aav + (K₁ + K₂) + 1) ^ 3)).size +
      (payCap (wa aav) aav Q pB).size + Cpw ≤ fit)
    (hFitPw2 : (2 * (q + vR.length + vT.length + (published ddv aav Q pB K₁ K₂ (q + vR.length + vT.length) 0 1 1 0 numP fldP).code.length + 0 + 1 + 0 + 1) +
      Cpw * ((ddv + 1) * (wa aav + (K₁ + K₂) + 1) ^ 3)).size + (payCap (wa aav) aav Q pB).size + Cpw ≤ fit)
    (hCapB3 : q + vR.length + vT.length + (published ddv aav Q pB K₁ K₂ (q + vR.length + vT.length) 0 1 1 0 numP fldP).code.length ≤ cap) :
    let b2v := q + vR.length + vT.length
    let p1 := (published ddv aav Q pB K₁ K₂ b2v 0 1 1 0 numP fldP).code
    let p2 := (published ddv aav Q pB K₁ K₂ (b2v + p1.length) 0 1 0 1 numP fldP).code
    let Y := (ddv + 1) * (wa aav + (K₁ + K₂) + 1) ^ 3
    let H95 := Heap95 nPow Q k ddv aav reg inP numP fldP aPow aReg aIn aRaw aP aJ
    IsTwin (bodyBlockP Tr3 Ttg Tpw) 95 (Pin E95 H95) (fun _ _ => encGtL (vR ++ (vT ++ (p1 ++ p2))))
      (fun _ => Cr3 * (W + 1) ^ 3 + Ctg * ((ddv + 1) * (wa aav + 1) ^ 2) + 3 * (Cpw * Y) + 6) (fun _ => fit) ∧
    IsTwin (bodyPrefix1P Tr3 Ttg Tpw) 95 (Pin E95 H95) (fun _ _ => encGtL (vR ++ (vT ++ p1)))
      (fun _ => Cr3 * (W + 1) ^ 3 + Ctg * ((ddv + 1) * (wa aav + 1) ^ 2) + Cpw * Y) (fun _ => fit) := by
  intro b2v p1 p2 Y H95
  have hH95 : HM H95 := hm_heap95 nPow Q k ddv aav reg inP numP fldP aPow aReg aIn aRaw aP aJ
  have hIdx_h : Idx.h ddv = ddv.size := clog_eq_size ddv
  have mk3 : ∀ (kLvl : ℕ) (extra : List ℤ), 95 + extra.length = kLvl →
      IsTwin (Tr3.call 9 kLvl [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 75]) kLvl
        (Pin (E95 ++ extra) H95) (fun _ _ => encGtL vR) (fun _ => Cr3 * (W + 1) ^ 3) (fun _ => fit) ∧
      IsTwin (Ttg.call 6 kLvl [av 7, av 15, av 53, av 63, av 78, av 81]) kLvl
        (Pin (E95 ++ extra) H95) (fun _ _ => encGtL vT) (fun _ => Ctg * ((ddv + 1) * (wa aav + 1) ^ 2)) (fun _ => fit) ∧
      IsTwin (Tpw.call 18 kLvl [av 53, av 63, av 7, av 42, av 5, av 6, av 85, al 0, al 1, al 1, al 0,
          av 91, av 94, av 36, av 62, av 70, av 72, av 68]) kLvl
        (Pin (E95 ++ extra) H95) (fun _ _ => encGtL p1) (fun _ => Cpw * Y) (fun _ => fit) := by
    intro kLvl extra hkLvl
    have h95 : 95 ≤ kLvl := by omega
    refine ⟨?_, ?_, ?_⟩
    · refine weakC (callP (pin_of (hr3 q W D0 M0 D1 Q D2 pK1 aReg reg hreg_len))
        [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 75] rfl (by simp [Atom.WS]; omega)
        (fun m hm => ⟨?_, hm.2.1⟩)) (fun _ _ _ hp => hp) (by rw [hvR_eq]) le_rfl ?_
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
        rw [getD_ext hE95.len (by omega) hE95.e26, getD_ext hE95.len (by omega) hE95.e19,
          getD_ext hE95.len (by omega) hE95.e44, getD_ext hE95.len (by omega) hE95.e43,
          getD_ext hE95.len (by omega) hE95.e49, getD_ext hE95.len (by omega) hE95.e7,
          getD_ext hE95.len (by omega) hE95.e51, getD_ext hE95.len (by omega) hE95.e38,
          getD_ext hE95.len (by omega) hE95.e75]
      · have hlm : TW5.argsLmax [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 75] = 0 := by decide
        rw [hlm]; exact max_le hFitR3 (Nat.zero_le _)
    · refine weakC (callP (pin_of (htg Q k ddv aav (q + vR.length) aIn inP hinP_len))
        [av 7, av 15, av 53, av 63, av 78, av 81] rfl (by simp [Atom.WS]; omega)
        (fun m hm => ⟨?_, hm.2.2.1⟩)) (fun _ _ _ hp => hp) (by rw [hvT_eq]) le_rfl ?_
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
        rw [getD_ext hE95.len (by omega) hE95.e7, getD_ext hE95.len (by omega) hE95.e15,
          getD_ext hE95.len (by omega) hE95.e53, getD_ext hE95.len (by omega) hE95.e63,
          getD_ext hE95.len (by omega) hE95.e78, getD_ext hE95.len (by omega) hE95.e81]
      · have hlm : TW5.argsLmax [av 7, av 15, av 53, av 63, av 78, av 81] = 0 := by decide
        rw [hlm]; exact max_le hFitTg (Nat.zero_le _)
    · have hinst := hpw ddv aav Q pB K₁ K₂ b2v 0 1 1 0 aP aJ aPow nPow numP fldP hdd_pos hK1_nP hih_nP hK2_WL hih_iw
      refine weakC (callP hinst [av 53, av 63, av 7, av 42, av 5, av 6, av 85, al 0, al 1, al 1, al 0,
          av 91, av 94, av 36, av 62, av 70, av 72, av 68] rfl (by simp [Atom.WS]; omega)
        (fun m hm => ⟨?_, hm.2.2.2.2.1, hm.2.2.2.2.2, hm.1⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, pubWrapArgs, hIdx_h]
        rw [getD_ext hE95.len (by omega) hE95.e53, getD_ext hE95.len (by omega) hE95.e63,
          getD_ext hE95.len (by omega) hE95.e7, getD_ext hE95.len (by omega) hE95.e42,
          getD_ext hE95.len (by omega) hE95.e5, getD_ext hE95.len (by omega) hE95.e6,
          getD_ext hE95.len (by omega) hE95.e85, getD_ext hE95.len (by omega) hE95.e91,
          getD_ext hE95.len (by omega) hE95.e94, getD_ext hE95.len (by omega) hE95.e36,
          getD_ext hE95.len (by omega) hE95.e62, getD_ext hE95.len (by omega) hE95.e70,
          getD_ext hE95.len (by omega) hE95.e72, getD_ext hE95.len (by omega) hE95.e68]; rfl
      · have hlm : TW5.argsLmax [av 53, av 63, av 7, av 42, av 5, av 6, av 85, al 0, al 1, al 1, al 0,
            av 91, av 94, av 36, av 62, av 70, av 72, av 68] = 1 := by decide
        rw [hlm]; exact max_le hFitPw1 hFit1
  obtain ⟨hr95, ht95, hp1_95⟩ := mk3 95 [] rfl
  refine ⟨?_, ?_⟩
  · -- 1. `bodyBlockP`
    let extra : List ℤ := [((3 * p1.length : ℕ) : ℤ), (p1.length : ℤ), ((b2v + p1.length : ℕ) : ℤ)]
    obtain ⟨hr98, ht98, hp1_98⟩ := mk3 98 extra rfl
    have hp2_98 : IsTwin (Tpw.call 18 98 [av 53, av 63, av 7, av 42, av 5, av 6, av 97, al 0, al 1, al 0, al 1,
        av 91, av 94, av 36, av 62, av 70, av 72, av 68]) 98 (Pin (E95 ++ extra) H95)
        (fun _ _ => encGtL p2) (fun _ => Cpw * Y) (fun _ => fit) := by
      have hinst := hpw ddv aav Q pB K₁ K₂ (b2v + p1.length) 0 1 0 1 aP aJ aPow nPow numP fldP
        hdd_pos hK1_nP hih_nP hK2_WL hih_iw
      refine weakC (callP hinst [av 53, av 63, av 7, av 42, av 5, av 6, av 97, al 0, al 1, al 0, al 1,
          av 91, av 94, av 36, av 62, av 70, av 72, av 68] rfl (by simp [Atom.WS])
        (fun m hm => ⟨?_, hm.2.2.2.2.1, hm.2.2.2.2.2, hm.1⟩)) (fun _ _ _ hp => hp) rfl le_rfl ?_
      · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, pubWrapArgs, hIdx_h]
        have e97 : (E95 ++ extra).getD 97 0 = ((b2v + p1.length : ℕ) : ℤ) := by
          change (E95 ++ extra).getD (95 + 2) 0 = _; rw [getD_R hE95.len]; rfl
        rw [getD_ext hE95.len (by omega) hE95.e53, getD_ext hE95.len (by omega) hE95.e63,
          getD_ext hE95.len (by omega) hE95.e7, getD_ext hE95.len (by omega) hE95.e42,
          getD_ext hE95.len (by omega) hE95.e5, getD_ext hE95.len (by omega) hE95.e6, e97,
          getD_ext hE95.len (by omega) hE95.e91, getD_ext hE95.len (by omega) hE95.e94,
          getD_ext hE95.len (by omega) hE95.e36, getD_ext hE95.len (by omega) hE95.e62,
          getD_ext hE95.len (by omega) hE95.e70, getD_ext hE95.len (by omega) hE95.e72,
          getD_ext hE95.len (by omega) hE95.e68]; rfl
      · have hlm : TW5.argsLmax [av 53, av 63, av 7, av 42, av 5, av 6, av 97, al 0, al 1, al 0, al 1,
            av 91, av 94, av 36, av 62, av 70, av 72, av 68] = 1 := by decide
        rw [hlm]; exact max_le hFitPw2 hFit1
    have hseq := seqC (hH95.pin (E95 ++ extra)) hr98 (seqC (hH95.pin (E95 ++ extra)) ht98
      (seqC (hH95.pin (E95 ++ extra)) hp1_98 hp2_98))
    have hseq' : IsTwin (.seq (Tr3.call 9 98 [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 75]) <|
        .seq (Ttg.call 6 98 [av 7, av 15, av 53, av 63, av 78, av 81]) <|
        .seq (Tpw.call 18 98 [av 53, av 63, av 7, av 42, av 5, av 6, av 85, al 0, al 1, al 1, al 0,
          av 91, av 94, av 36, av 62, av 70, av 72, av 68]) <|
        Tpw.call 18 98 [av 53, av 63, av 7, av 42, av 5, av 6, av 97, al 0, al 1, al 0, al 1,
          av 91, av 94, av 36, av 62, av 70, av 72, av 68])
        98 (Pin (E95 ++ extra) H95) (fun _ _ => encGtL (vR ++ (vT ++ (p1 ++ p2))))
        (fun _ => Cr3 * (W + 1) ^ 3 + Ctg * ((ddv + 1) * (wa aav + 1) ^ 2) + 2 * (Cpw * Y)) (fun _ => fit) :=
      weakC hseq (fun _ _ _ hp => hp) (by simp only [W5ak.encGtL_append]) (by omega) (by simp)
    have hdiv : IsTwin (divAddP 95 85 <|
        .seq (Tr3.call 9 98 [av 26, av 19, av 44, av 43, av 49, av 7, av 51, av 38, av 75]) <|
        .seq (Ttg.call 6 98 [av 7, av 15, av 53, av 63, av 78, av 81]) <|
        .seq (Tpw.call 18 98 [av 53, av 63, av 7, av 42, av 5, av 6, av 85, al 0, al 1, al 1, al 0,
          av 91, av 94, av 36, av 62, av 70, av 72, av 68]) <|
        Tpw.call 18 98 [av 53, av 63, av 7, av 42, av 5, av 6, av 97, al 0, al 1, al 0, al 1,
          av 91, av 94, av 36, av 62, av 70, av 72, av 68])
        96 (Pin (E95 ++ [((encGtL p1).length : ℤ)]) H95)
        (fun _ _ => encGtL (vR ++ (vT ++ (p1 ++ p2))))
        (fun _ => Cr3 * (W + 1) ^ 3 + Ctg * ((ddv + 1) * (wa aav + 1) ^ 2) + 2 * (Cpw * Y) + 2) (fun _ => fit) := by
      rw [W5ak.encGtL_length p1]
      exact divAdd_twin (base := b2v) (len := p1.length) (cap := cap) hE95.len (by omega)
        hE95.e85 hCapFit hCapB3 hseq'
    exact weakC (countShiftP hH95 hE95.len (rePin (by simp) hp1_95) hdiv)
      (fun _ _ _ hp => hp) rfl (by omega) (by simp)
  · -- 2. `bodyPrefix1P`
    have hseq := seqC (hH95.pin E95) (rePin (by simp) hr95)
      (seqC (hH95.pin E95) (rePin (by simp) ht95) (rePin (by simp) hp1_95))
    exact weakC hseq (fun _ _ _ hp => hp) (by simp only [W5ak.encGtL_append]) (by omega) (by simp)

/-! ## Opaque composition and `Config` bridge lemmas -/

private theorem kept_tabGates_eq (C : Config) (es : ℕ → ℕ) (i q : ℕ) :
    tabGates C es i q =
      WiredProduct.link (q + (inReads C es i q).length) (inPins C es i q)
        (gatesT C.Q (dim C i) (dd C i) (wa (aa C i))) := rfl

private theorem kept_block_eq (C : Config) (es : ℕ → ℕ) (i q : ℕ) :
    let vR := inReads C es i q
    let vT := tabGates C es i q
    let b2v := q + vR.length + vT.length
    let p1 := (published (dd C i) (aa C i) C.Q (2 ^ C.Bbits) C.K₁ C.K₂ b2v 0 1 1 0
      (numPins C es i q) (fldPins C es i q)).code
    let p2 := (published (dd C i) (aa C i) C.Q (2 ^ C.Bbits) C.K₁ C.K₂ (b2v + p1.length) 0 1 0 1
      (numPins C es i q) (fldPins C es i q)).code
    RecordColumnKept.block C es i q = vR ++ (vT ++ (p1 ++ p2)) := by
  unfold RecordColumnKept.block; rfl

private theorem kept_prefix1_eq (C : Config) (es : ℕ → ℕ) (i q : ℕ) :
    let vR := inReads C es i q
    let vT := tabGates C es i q
    let b2v := q + vR.length + vT.length
    let p1 := (published (dd C i) (aa C i) C.Q (2 ^ C.Bbits) C.K₁ C.K₂ b2v 0 1 1 0
      (numPins C es i q) (fldPins C es i q)).code
    prefix1 C es i q = vR ++ (vT ++ p1) := by
  unfold prefix1; rfl

private theorem kept_work_arith
    {CP CS Ca Cr3 Cp3 Ctg Ctr Ctp Ctj Csum CC X Y T W ePow S_A ddv WLv iwA wB : ℕ}
    (hC1 : CP ≤ Csum) (hC2 : CS ≤ Csum) (hC3 : Ca ≤ Csum) (hC4 : Cr3 ≤ Csum)
    (hC5 : Cp3 ≤ Csum) (hC6 : Ctg ≤ Csum) (hC7 : Ctr ≤ Csum) (hC8 : Ctp ≤ Csum)
    (hC9 : Ctj ≤ Csum) (hCs1 : 1 ≤ Csum)
    (hT_X : T + 1 ≤ X) (hW_T : W ≤ T) (hW3_X : (W + 1) ^ 3 ≤ X)
    (hSA_T : S_A ≤ 13 * (T + 1)) (heP_T : ePow ≤ 75 * (T + 1))
    (hWL_Y : WLv + 1 ≤ Y) (h2_Y : (ddv + 1) * (WLv + 1) ^ 2 ≤ Y)
    (h3_Y : (ddv + 1) * (WLv + 1) ^ 3 ≤ Y) (h1_Y : (ddv + 1) * (WLv + 1) ≤ Y)
    (hlR : (4 * ddv + 6) * WLv ≤ 10 * Y) (hlP : (ddv + 3) * iwA ≤ 4 * Y) (hlJ : (ddv + 1) * (3 * WLv) ≤ 3 * Y)
    (hMX : 400 * (Csum * Y) + 1200 * (Csum * X) ≤ CC * X)
    (hwB : wB ≤ 4 * (Csum * Y) + Csum * X + 6) :
    CP * (ePow + 1) + 7 * (ePow + 1) + 2 * (4 + CS * (S_A + 1)) +
    (Ca * (W + 1) + 7 * W + Cr3 * (W + 1) ^ 3 + Cp3 * ((W + 1) ^ 3 + WLv) + 7 * (3 * WLv) +
      Ctg * ((ddv + 1) * (WLv + 1) ^ 2) + Ctr * ((ddv + 1) * (WLv + 1) ^ 3) +
      7 * ((4 * ddv + 6) * WLv) + Ctp * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 3) * iwA) +
      Ctj * ((ddv + 1) * (WLv + 1)) + 7 * ((ddv + 1) * (3 * WLv)) + wB + 63) + 56 ≤ CC * X := by
  have hXpos : 1 ≤ X := by omega
  have hYpos : 1 ≤ Y := by omega
  have hXleC : X ≤ Csum * X := Nat.le_mul_of_pos_left X hCs1
  have hYleC : Y ≤ Csum * Y := Nat.le_mul_of_pos_left Y hCs1
  have h1 : CP * (ePow + 1) ≤ 76 * (Csum * X) := by
    have : ePow + 1 ≤ 76 * X := by have := Nat.mul_le_mul_left 76 hT_X; omega
    calc CP * (ePow + 1) ≤ Csum * (76 * X) := Nat.mul_le_mul hC1 this
      _ = 76 * (Csum * X) := by ring
  have h2 : ePow + 1 ≤ 76 * X := by have := Nat.mul_le_mul_left 76 hT_X; omega
  have h3 : CS * (S_A + 1) ≤ 14 * (Csum * X) := by
    have : S_A + 1 ≤ 14 * X := by have := Nat.mul_le_mul_left 14 hT_X; omega
    calc CS * (S_A + 1) ≤ Csum * (14 * X) := Nat.mul_le_mul hC2 this
      _ = 14 * (Csum * X) := by ring
  have h4 : Ca * (W + 1) ≤ Csum * X := Nat.mul_le_mul hC3 (by omega : W + 1 ≤ X)
  have h5 : Cr3 * (W + 1) ^ 3 ≤ Csum * X := Nat.mul_le_mul hC4 hW3_X
  have h6 : Cp3 * ((W + 1) ^ 3 + WLv) ≤ Csum * X + Csum * Y := by
    calc Cp3 * ((W + 1) ^ 3 + WLv) = Cp3 * (W + 1) ^ 3 + Cp3 * WLv := by ring
      _ ≤ Csum * X + Csum * Y := Nat.add_le_add (Nat.mul_le_mul hC5 hW3_X) (Nat.mul_le_mul hC5 (by omega))
  have h7 : Ctg * ((ddv + 1) * (WLv + 1) ^ 2) ≤ Csum * Y := Nat.mul_le_mul hC6 h2_Y
  have h8 : Ctr * ((ddv + 1) * (WLv + 1) ^ 3) ≤ Csum * Y := Nat.mul_le_mul hC7 h3_Y
  have h9 : Ctp * ((ddv + 1) * (WLv + 1)) ≤ Csum * Y := Nat.mul_le_mul hC8 h1_Y
  have h10 : Ctj * ((ddv + 1) * (WLv + 1)) ≤ Csum * Y := Nat.mul_le_mul hC9 h1_Y
  omega

private theorem keptCompose_twin {TP TS Ta Tr3 Tp3 Ttg Ttr Ttp Ttj Tpw : LProg}
    {CP CS Ca Cr3 Cp3 Ctg Ctr Ctp Ctj Cpw : ℕ}
    (hP : ∀ e : ℕ, IsTwin TP 1 (fun xs _ => xs = [(e : ℤ)])
      (fun _ _ => encL ((List.range (e + 1)).map (2 ^ ·))) (fun _ => CP * (e + 1)) (fun _ => e + CP))
    (hS : ∀ x S aP nP : ℕ, S ≤ nP →
      IsTwin TS 3 (fun xs m => xs = [(x : ℤ), (S : ℤ), (aP : ℤ)] ∧
          HeapAt m aP (encL ((List.range nP).map (2 ^ ·))))
        (fun _ _ => (List.range S).flatMap fun k => if 2 ^ k ≤ x then [0] else [])
        (fun _ => CS * (S + 1)) (fun _ => CS))
    (ha : ∀ a s m : ℕ, IsTwin Ta 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i)) (fun _ => Ca * (m + 1)) (fun _ => (a + s * m).size + Ca))
    (hr3 : ∀ (base W D0 M0 D1 M1 D2 M2 aR : ℕ) (reg : List ℕ), reg.length = W →
      let g0 := frV base W D0 M0 reg
      let q1 := base + g0.length
      let g1 := frV q1 W D1 M1 reg
      let q2 := q1 + g1.length
      let g2 := frV q2 W D2 M2 reg
      IsTwin Tr3 9 (fun xs m => xs = [(base : ℤ), (W : ℤ), (D0 : ℤ), (M0 : ℤ), (D1 : ℤ), (M1 : ℤ),
          (D2 : ℤ), (M2 : ℤ), (aR : ℤ)] ∧ HeapAt m aR (encL reg))
        (fun _ _ => encGtL (g0 ++ (g1 ++ g2))) (fun _ => Cr3 * (W + 1) ^ 3)
        (fun _ => (base + 4 * (D0 + M0 + D1 + M1 + D2 + M2) + Cr3 * (W + 1) ^ 3).size + Cr3))
    (hp3 : ∀ (base W D0 M0 D1 M1 D2 M2 B aR : ℕ) (reg : List ℕ),
      reg.length = W → 0 < W → 0 < M0 → 0 < M1 → 0 < M2 → M0 ≤ 2 ^ W → M1 ≤ 2 ^ W → M2 ≤ 2 ^ W →
      let g0 := frV base W D0 M0 reg
      let q1 := base + g0.length
      let g1 := frV q1 W D1 M1 reg
      let q2 := q1 + g1.length
      IsTwin Tp3 10 (fun xs m => xs = [(base : ℤ), (W : ℤ), (D0 : ℤ), (M0 : ℤ), (D1 : ℤ), (M1 : ℤ),
          (D2 : ℤ), (M2 : ℤ), (B : ℤ), (aR : ℤ)] ∧ HeapAt m aR (encL reg))
        (fun _ _ => encL (fpV base W D0 M0 B reg ++ (fpV q1 W D1 M1 B reg ++ fpV q2 W D2 M2 B reg)))
        (fun _ => Cp3 * ((W + 1) ^ 3 + B))
        (fun _ => (base + 4 * (D0 + M0 + D1 + M1 + D2 + M2) + Cp3 * (W + 1) ^ 3).size + Cp3))
    (htg : ∀ (Q k d a b1 aIn : ℕ) (pins : List ℕ), pins.length = 3 * wa a →
      IsTwin Ttg 6 (fun xs m => xs = [(Q : ℤ), (k : ℤ), (d : ℤ), (a : ℤ), (b1 : ℤ), (aIn : ℤ)] ∧ HeapAt m aIn (encL pins))
        (fun _ _ => encGtL (WiredProduct.link b1 pins (gatesT Q k d (wa a))))
        (fun _ => Ctg * ((d + 1) * (wa a + 1) ^ 2))
        (fun _ => (b1 + Q + k + Ctg * ((d + 1) * (wa a + 1) ^ 2)).size + Ctg))
    (htr : ∀ (Q k d a : ℕ),
      IsTwin Ttr 4 (fun xs _ => xs = [(Q : ℤ), (k : ℤ), (d : ℤ), (a : ℤ)])
        (fun _ _ => TermTwin.encWords (4 * d + 6) (fun j => regT Q k d (wa a) j))
        (fun _ => Ctr * ((d + 1) * (wa a + 1) ^ 3))
        (fun _ => (Q + k + Ctr * ((d + 1) * (wa a + 1) ^ 3)).size + Ctr))
    (htp : ∀ (Q k d a b1 topTab aRaw : ℕ),
      IsTwin Ttp 5 (fun xs m => xs = [(d : ℤ), (a : ℤ), (b1 : ℤ), (topTab : ℤ), (aRaw : ℤ)] ∧
          HeapAt m aRaw (TermTwin.encWords (4 * d + 6) (fun j => regT Q k d (wa a) j)))
        (fun _ _ => encL (Idx.P d a (fun j => WiredScreen.resize ((regT Q k d (wa a) j).map (WiredProduct.port b1 topTab)) (iw a))))
        (fun _ => Ctp * ((d + 1) * (wa a + 1)))
        (fun _ => (b1 + topTab + (4 * d + 6) * wa a).size + Ctp))
    (htj : ∀ (Q k d a b1 topTab aRaw : ℕ),
      IsTwin Ttj 5 (fun xs m => xs = [(d : ℤ), (a : ℤ), (b1 : ℤ), (topTab : ℤ), (aRaw : ℤ)] ∧
          HeapAt m aRaw (TermTwin.encWords (4 * d + 6) (fun j => regT Q k d (wa a) j)))
        (fun _ _ => TermTwin.encWords (d + 1) (fun l => RecordTerminalBatch.flat (wa a) 3
          (fun j => (regT Q k d (wa a) (d + 3 + (3 * l + j))).map (WiredProduct.port b1 topTab))))
        (fun _ => Ctj * ((d + 1) * (wa a + 1)))
        (fun _ => (b1 + topTab + (4 * d + 6) * wa a).size + Ctj))
    (hpw : ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow nPow : ℕ) (w : ℕ → List ℕ) (p : ℕ → ℕ → List ℕ),
      1 ≤ d → K₁ ≤ nPow → Idx.h d < nPow → K₂ ≤ wa a → Idx.h d ≤ iw a →
      IsTwin Tpw 18 (Pin (pubWrapArgs d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow) (PubWrapHeap d a aP aJ aPow nPow w p))
        (fun _ _ => encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
        (fun _ => Cpw * ((d + 1) * (wa a + (K₁ + K₂) + 1) ^ 3))
        (fun _ => (2 * (base + z + o + q₁ + q₂) + Cpw * ((d + 1) * (wa a + (K₁ + K₂) + 1) ^ 3)).size +
          (payCap (wa a) a Q B).size + Cpw))
    {L K₁ K₂ Q Bbits k k' W D ci ci' q cap fit : ℕ} {E27 : List ℤ}
    {reg inP : List ℕ} {vR vT : List Gt} {numP : ℕ → List ℕ} {fldP : ℕ → ℕ → List ℕ}
    (hE27 : Env27 E27 L K₁ K₂ Q Bbits k k' W D ci ci' q)
    (hSA_lt : Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1 < 2 ^ (D + Bbits + L + 10))
    (h2SA_fit : (2 ^ (D + Bbits + L + 10)).size ≤ fit)
    (hW2_2SA : W + 2 ≤ 2 ^ (D + Bbits + L + 10))
    (hS2A : k' + L ≤ 2 ^ (D + Bbits + L + 10) ∧
      ci' / (k' + L) ≤ 2 ^ (D + Bbits + L + 10) ∧
      2 ^ K₂ * 2 ^ K₁ ≤ 2 ^ (D + Bbits + L + 10) ∧
      2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) ≤ 2 ^ (D + Bbits + L + 10) ∧
      2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q ≤ 2 ^ (D + Bbits + L + 10) ∧
      2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2 ≤ 2 ^ (D + Bbits + L + 10) ∧
      ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) ≤ 2 ^ (D + Bbits + L + 10) ∧
      ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) * Q ≤ 2 ^ (D + Bbits + L + 10) ∧
      ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) * Q * (2 ^ K₂ * 2 ^ K₁) ≤ 2 ^ (D + Bbits + L + 10))
    (hCapFit : cap.size ≤ fit) (hFit1 : 1 ≤ fit)
    (hPowFit : 5 * (D + Bbits + L + 10 + K₂) + K₁ + 1 + CP ≤ fit) (hCSFit : CS ≤ fit)
    (hEPowCap : 5 * (D + Bbits + L + 10 + K₂) + K₁ + 1 ≤ cap)
    (hWLCap : wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂) ≤ cap)
    (hWDCap : K₁ + K₂ ≤ cap)
    (hreg_eq : reg = (List.range W).map fun t => (W + 2) + 1 * t) (hreg_len : reg.length = W)
    (hW_pos : 0 < W) (hM0_pos : 0 < k' + L) (hQ_pos : 0 < Q) (hpK1_pos : 0 < 2 ^ K₁)
    (hM0_W : k' + L ≤ 2 ^ W) (hQ_W : Q ≤ 2 ^ W) (hpK1_W : 2 ^ K₁ ≤ 2 ^ W)
    (hvR_eq : vR = frV q W (ci' / (k' + L)) (k' + L) reg ++
      (frV (q + (frV q W (ci' / (k' + L)) (k' + L) reg).length) W (ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2)) Q reg ++
       frV (q + (frV q W (ci' / (k' + L)) (k' + L) reg).length +
         (frV (q + (frV q W (ci' / (k' + L)) (k' + L) reg).length) W (ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2)) Q reg).length)
         W (ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) * Q * (2 ^ K₂ * 2 ^ K₁)) (2 ^ K₁) reg))
    (hinP_eq : inP = fpV q W (ci' / (k' + L)) (k' + L) (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂)) reg ++
      (fpV (q + (frV q W (ci' / (k' + L)) (k' + L) reg).length) W (ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2)) Q (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂)) reg ++
       fpV (q + (frV q W (ci' / (k' + L)) (k' + L) reg).length +
         (frV (q + (frV q W (ci' / (k' + L)) (k' + L) reg).length) W (ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2)) Q reg).length)
         W (ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) * Q * (2 ^ K₂ * 2 ^ K₁)) (2 ^ K₁) (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂)) reg))
    (hinP_len : inP.length = 3 * wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂))
    (hvT_eq : vT = WiredProduct.link (q + vR.length) inP (gatesT Q k ((L + 1) * k) (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂))))
    (hvT_pos : 1 ≤ vT.length)
    (hnumP_eq : numP = fun j => WiredScreen.resize ((regT Q k ((L + 1) * k) (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂)) j).map (WiredProduct.port (q + vR.length) (vT.length - 1))) (iw ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂)))
    (hfldP_eq : fldP = fun l j => (regT Q k ((L + 1) * k) (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂)) (((L + 1) * k) + 3 + (3 * l + j))).map (WiredProduct.port (q + vR.length) (vT.length - 1)))
    (hdd_pos : 1 ≤ (L + 1) * k)
    (hK1_nP : K₁ ≤ 5 * (D + Bbits + L + 10 + K₂) + K₁ + 1 + 1)
    (hih_nP : Idx.h ((L + 1) * k) < 5 * (D + Bbits + L + 10 + K₂) + K₁ + 1 + 1)
    (hK2_WL : K₂ ≤ wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂))
    (hih_iw : Idx.h ((L + 1) * k) ≤ iw ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂))
    (hFitReg : (W + 2 + 1 * W).size + Ca ≤ fit)
    (hFitR3 : (q + 4 * (ci' / (k' + L) + (k' + L) + ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) + Q + ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) * Q * (2 ^ K₂ * 2 ^ K₁) + 2 ^ K₁) + Cr3 * (W + 1) ^ 3).size + Cr3 ≤ fit)
    (hFitP3 : (q + 4 * (ci' / (k' + L) + (k' + L) + ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) + Q + ci * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q * 2) * Q * (2 ^ K₂ * 2 ^ K₁) + 2 ^ K₁) + Cp3 * (W + 1) ^ 3).size + Cp3 ≤ fit)
    (hFitTg : (q + vR.length + Q + k + Ctg * (((L + 1) * k + 1) * (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂) + 1) ^ 2)).size + Ctg ≤ fit)
    (hFitTr : (Q + k + Ctr * (((L + 1) * k + 1) * (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂) + 1) ^ 3)).size + Ctr ≤ fit)
    (hFitTp : (q + vR.length + (vT.length - 1) + (4 * ((L + 1) * k) + 6) * wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂)).size + Ctp ≤ fit)
    (hFitTj : (q + vR.length + (vT.length - 1) + (4 * ((L + 1) * k) + 6) * wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂)).size + Ctj ≤ fit)
    (hFitPw1 : (2 * (q + vR.length + vT.length + 0 + 1 + 1 + 0) + Cpw * (((L + 1) * k + 1) * (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂) + (K₁ + K₂) + 1) ^ 3)).size +
      (payCap (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂)) ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂) Q (2 ^ Bbits)).size + Cpw ≤ fit)
    (hFitPw2 : (2 * (q + vR.length + vT.length + (published ((L + 1) * k) ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂) Q (2 ^ Bbits) K₁ K₂ (q + vR.length + vT.length) 0 1 1 0 numP fldP).code.length + 0 + 1 + 0 + 1) +
      Cpw * (((L + 1) * k + 1) * (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂) + (K₁ + K₂) + 1) ^ 3)).size +
      (payCap (wa ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂)) ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂) Q (2 ^ Bbits)).size + Cpw ≤ fit)
    (hCapB1 : q + vR.length ≤ cap)
    (hCapB2 : q + vR.length + vT.length ≤ cap)
    (hCapB3 : q + vR.length + vT.length + (published ((L + 1) * k) ((Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ((L + 1) * k) + (k' + L) + 1).size + K₂) Q (2 ^ Bbits) K₁ K₂ (q + vR.length + vT.length) 0 1 1 0 numP fldP).code.length ≤ cap) :
    let ddv := (L + 1) * k
    let aav := (Q + 2 ^ K₁ + 2 ^ Bbits + 2 * ddv + (k' + L) + 1).size + K₂
    let ePow := 5 * (D + Bbits + L + 10 + K₂) + K₁ + 1
    let b2v := q + vR.length + vT.length
    let p1 := (published ddv aav Q (2 ^ Bbits) K₁ K₂ b2v 0 1 1 0 numP fldP).code
    let p2 := (published ddv aav Q (2 ^ Bbits) K₁ K₂ (b2v + p1.length) 0 1 0 1 numP fldP).code
    let Y := (ddv + 1) * (wa aav + (K₁ + K₂) + 1) ^ 3
    let wMid := fun wB => CP * (ePow + 1) + 7 * (ePow + 1) + 2 * (4 + CS * (D + Bbits + L + 10 + 1)) +
      (Ca * (W + 1) + 7 * W + Cr3 * (W + 1) ^ 3 + Cp3 * ((W + 1) ^ 3 + wa aav) + 7 * (3 * wa aav) +
        Ctg * ((ddv + 1) * (wa aav + 1) ^ 2) + Ctr * ((ddv + 1) * (wa aav + 1) ^ 3) +
        7 * ((4 * ddv + 6) * wa aav) + Ctp * ((ddv + 1) * (wa aav + 1)) + 7 * ((ddv + 3) * iw aav) +
        Ctj * ((ddv + 1) * (wa aav + 1)) + 7 * ((ddv + 1) * (3 * wa aav)) + wB + 63) + 56
    IsTwin (keptFrontP TP TS (keptMidP Ta Tr3 Tp3 Ttg Ttr Ttp Ttj (bodyBlockP Tr3 Ttg Tpw)))
      27 (fun xs _ => xs = E27) (fun _ _ => encGtL (vR ++ (vT ++ (p1 ++ p2))))
      (fun _ => wMid (Cr3 * (W + 1) ^ 3 + Ctg * ((ddv + 1) * (wa aav + 1) ^ 2) + 3 * (Cpw * Y) + 6)) (fun _ => fit) ∧
    IsTwin (keptFrontP TP TS (keptMidP Ta Tr3 Tp3 Ttg Ttr Ttp Ttj (bodyPrefix1P Tr3 Ttg Tpw)))
      27 (fun xs _ => xs = E27) (fun _ _ => encGtL (vR ++ (vT ++ p1)))
      (fun _ => wMid (Cr3 * (W + 1) ^ 3 + Ctg * ((ddv + 1) * (wa aav + 1) ^ 2) + Cpw * Y)) (fun _ => fit) := by
  refine ⟨?_, ?_⟩
  · exact keptFront_twin hP hS hE27 hSA_lt h2SA_fit hW2_2SA hS2A hCapFit hPowFit hCSFit hEPowCap hWLCap hWDCap
      (fun aPow E73 hE73 => keptMid_twin ha hr3 hp3 htg htr htp htj hE73 hreg_eq hreg_len
        hW_pos hM0_pos hQ_pos hpK1_pos hM0_W hQ_W hpK1_W hvR_eq hinP_eq hinP_len hvT_eq hvT_pos
        hnumP_eq hfldP_eq hCapFit hFit1 hFitReg hFitR3 hFitP3 hFitTg hFitTr hFitTp hFitTj hCapB1 hCapB2
        (fun aReg aIn aRaw aP aJ E95 hE95 => (keptBodies_twin hr3 htg hpw hE95 hreg_len hinP_len hvR_eq hvT_eq
          hdd_pos hK1_nP hih_nP hK2_WL hih_iw hCapFit hFit1 hFitR3 hFitTg hFitPw1 hFitPw2 hCapB3).1))
  · exact keptFront_twin hP hS hE27 hSA_lt h2SA_fit hW2_2SA hS2A hCapFit hPowFit hCSFit hEPowCap hWLCap hWDCap
      (fun aPow E73 hE73 => keptMid_twin ha hr3 hp3 htg htr htp htj hE73 hreg_eq hreg_len
        hW_pos hM0_pos hQ_pos hpK1_pos hM0_W hQ_W hpK1_W hvR_eq hinP_eq hinP_len hvT_eq hvT_pos
        hnumP_eq hfldP_eq hCapFit hFit1 hFitReg hFitR3 hFitP3 hFitTg hFitTr hFitTp hFitTj hCapB1 hCapB2
        (fun aReg aIn aRaw aP aJ E95 hE95 => (keptBodies_twin hr3 htg hpw hE95 hreg_len hinP_len hvR_eq hvT_eq
          hdd_pos hK1_nP hih_nP hK2_WL hih_iw hCapFit hFit1 hFitR3 hFitTg hFitPw1 hFitPw2 hCapB3).2))

/-! ## Unified assembly of `kept_block_twin` and `kept_prefix1_twin` -/

set_option maxHeartbeats 600000 in
private theorem kept_both_aux : ∃ (Tb Tp : LProg) (c : ℕ), ∀ (C₀ n p i q : ℕ),
    i < (final C₀ n p).J →
    IsTwin Tb 27 (fun xs _ => xs = partArgs C₀ n p i q)
      (fun _ _ => encGtL (RecordColumnKept.block (final C₀ n p) (exponent C₀ n p) i q))
      (fun _ => tailWork C₀ n p i c 4)
      (fun _ => (q + tailWork C₀ n p i c 4).size + c * (tailSmall C₀ n p i + 1)) ∧
    IsTwin Tp 27 (fun xs _ => xs = partArgs C₀ n p i q)
      (fun _ _ => encGtL (prefix1 (final C₀ n p) (exponent C₀ n p) i q))
      (fun _ => tailWork C₀ n p i c 4)
      (fun _ => (q + tailWork C₀ n p i c 4).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨TP, CP, hP⟩ := pow_twin
  obtain ⟨TS, CS, hS⟩ := size_twin
  obtain ⟨Ta, Ca, ha⟩ := GateTwin.affine_twin
  obtain ⟨Tr3, Cr3, hr3⟩ := reads3_twin
  obtain ⟨Tp3, Cp3, hp3⟩ := pins3_twin
  obtain ⟨Ttg, Ctg, htg⟩ := tabGates_twin
  obtain ⟨Ttr, Ctr, htr⟩ := tabRaw_twin
  obtain ⟨Ttp, Ctp, htp⟩ := tabPinsP_twin
  obtain ⟨Ttj, Ctj, htj⟩ := tabPinsJ_twin
  obtain ⟨K⟩ := idxK
  obtain ⟨P⟩ := payK
  obtain ⟨Tpw, Cpw, hpw⟩ := pubWrap_twin K P
  let M : ℕ := keptM
  let Csum := CP + CS + Ca + Cr3 + Cp3 + Ctg + Ctr + Ctp + Ctj + Cpw + 1
  let CC := 4000 * Csum * (M + 1)
  refine ⟨keptFrontP TP TS (keptMidP Ta Tr3 Tp3 Ttg Ttr Ttp Ttj (bodyBlockP Tr3 Ttg Tpw)),
    keptFrontP TP TS (keptMidP Ta Tr3 Tp3 Ttg Ttr Ttp Ttj (bodyPrefix1P Tr3 Ttg Tpw)),
    CC, fun C₀ n p i q hi => ?_⟩
  let C := final C₀ n p
  let es := exponent C₀ n p
  set L := C.L with hL_def
  set K₁ := C.K₁ with hK1_def
  set K₂ := C.K₂ with hK2_def
  set Q := C.Q with hQ_def
  set Bbits := C.Bbits with hBb_def
  set k := dim C i with hk_def
  set k' := dim C (i + 1) with hk'_def
  set W := AssembledBit.W C with hW_def
  set D := AssembledBit.D C with hD_def
  set ci := card C i with hci_def
  set ci' := card C (i + 1) with hci'_def
  set T := tailSmall C₀ n p i with hT_def
  set X := (k' + 1) ^ 2 * (T + 1) ^ 4 with hX_def
  have hTW : tailWork C₀ n p i CC 4 = CC * X := by
    unfold tailWork; rw [hX_def, hk'_def, hT_def]; ring
  set cap := q + CC * X with hcap_def
  set fit := cap.size + CC * (T + 1) with hfit_def
  have hSm : L ≤ T ∧ K₁ ≤ T ∧ K₂ ≤ T ∧ Q.size ≤ T ∧ Bbits ≤ T ∧ W ≤ T ∧ D ≤ T := by
    rw [hT_def]; unfold tailSmall; dsimp only [C]
    rw [← hL_def, ← hK1_def, ← hK2_def, ← hQ_def, ← hBb_def, ← hW_def, ← hD_def]; omega
  set S_A := D + Bbits + L + 10 with hSA_def
  set ePow := 5 * (S_A + K₂) + K₁ + 1 with hePow_def
  set nPow := ePow + 1 with hnPow_def
  have hSA_le : S_A ≤ 13 * (T + 1) := by omega
  have hePow_le : ePow ≤ 75 * (T + 1) := by omega
  set pK1 : ℕ := 2 ^ K₁ with hpK1_def
  set pK2 : ℕ := 2 ^ K₂ with hpK2_def
  set pB : ℕ := 2 ^ Bbits with hpB_def
  set M0 := k' + L with hM0_def
  set D0 := ci' / M0 with hD0_def
  set p21 := pK2 * pK1 with hp21_def
  set p121 := pK1 * p21 with hp121_def
  set cSv := p121 * Q with hcSv_def
  set D1 := ci * (cSv * 2) with hD1_def
  set D2 := D1 * Q * p21 with hD2_def
  set ddv := (L + 1) * k with hddv_def
  set bigAv := Q + pK1 + pB + 2 * ddv + M0 + 1 with hbigAv_def
  set aav := bigAv.size + K₂ with haav_def
  set WLv := wa aav with hWLv_def
  set wdv := K₁ + K₂ with hwdv_def
  have hD0_eq : FieldRead.Div.target C i = D0 := target_div C i
  have hD1_eq : FieldRead.Div.wct C i = D1 := wct_eq C i
  have hD2_eq : lDiv C i = D2 := lDiv_eq C i
  have hreg_eq : RecordRowKinds.regPins C es i = (List.range W).map fun t => (W + 2) + 1 * t :=
    kept_regPins_eq C es i
  have hreg_len : (RecordRowKinds.regPins C es i).length = W := cRegP_length C es i
  have hbigA_lt : bigAv < 2 ^ S_A := bigA_lt_pow C₀ n p i hi
  have hdd_le_bigA : ddv ≤ bigAv := by
    rw [hbigAv_def]
    calc ddv ≤ 2 * ddv := by omega
      _ ≤ Q + pK1 + pB + 2 * ddv := Nat.le_add_left _ _
      _ ≤ Q + pK1 + pB + 2 * ddv + M0 := Nat.le_add_right _ _
      _ ≤ Q + pK1 + pB + 2 * ddv + M0 + 1 := Nat.le_add_right _ _
  have hdd_pos' : 1 ≤ ddv := dd_pos C i
  have hIdx_h : Idx.h ddv = ddv.size := clog_eq_size ddv
  have hIdx_h_le : ddv.size ≤ bigAv.size := Nat.size_le_size hdd_le_bigA
  have hbigA_sz : bigAv.size ≤ S_A := Nat.size_le.mpr hbigA_lt
  have hih_nP : Idx.h ddv < nPow := by rw [hIdx_h]; omega
  have haa_b : aav ≤ 4 * T + 10 ∧ WLv ≤ 15000 * (T + 1) := by
    have h1 : aav ≤ 4 * T + 10 := by omega
    refine ⟨h1, ?_⟩; rw [hWLv_def]; unfold wa; omega
  have hK2_WL : K₂ ≤ WLv := by rw [hWLv_def]; unfold wa; omega
  have hih_iw : Idx.h ddv ≤ iw aav := by rw [hIdx_h]; unfold iw; omega
  -- Size / card bounds
  have hci'_le : ci' ≤ 2 ^ D := card_le hi
  obtain ⟨rD0, rM0, rD1, rQ, rD2, rpK1⟩ := reads_le C i
  obtain ⟨n1, n2, n3, n4⟩ := nums_le C i
  have h2D_2SA : 2 ^ D ≤ 2 ^ S_A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hS2A_le : M0 ≤ 2 ^ S_A ∧ D0 ≤ 2 ^ S_A ∧ p21 ≤ 2 ^ S_A ∧ p121 ≤ 2 ^ S_A ∧
      cSv ≤ 2 ^ S_A ∧ cSv * 2 ≤ 2 ^ S_A ∧ D1 ≤ 2 ^ S_A ∧ D1 * Q ≤ 2 ^ S_A ∧ D2 ≤ 2 ^ S_A := by
    have hD0' : D0 ≤ ci' := by rw [← hD0_eq]; exact rD0
    have hM0' : M0 ≤ ci' := rM0
    have hD1' : D1 ≤ ci' := by rw [← hD1_eq]; exact rD1
    have hQ' : Q ≤ ci' := rQ
    have hD2' : D2 ≤ ci' := by rw [← hD2_eq]; exact rD2
    have hpK1' : pK1 ≤ ci' := rpK1
    have hn4' : D1 * Q ≤ D2 := by rw [← hD2_eq]; exact n4
    have hM0' : M0 ≤ ci' := rM0
    have hn1' : p21 ≤ cSv := n1
    have hn2' : p121 ≤ cSv := n2
    have hn3' : cSv * 2 ≤ ci' := n3
    omega
  have hW2_2SA : W + 2 ≤ 2 ^ S_A := by
    have hD10 : 2 ^ (D + 10) = 1024 * 2 ^ D := by rw [pow_add]; ring
    have hDlt : D < 2 ^ D := Nat.lt_two_pow_self
    have hW11 : W = 11 * D + 1 := rfl
    have hpow : 2 ^ (D + 10) ≤ 2 ^ S_A := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- Constant and polynomial domination
  have hCsum_parts : CP ≤ Csum ∧ CS ≤ Csum ∧ Ca ≤ Csum ∧ Cr3 ≤ Csum ∧ Cp3 ≤ Csum ∧
      Ctg ≤ Csum ∧ Ctr ≤ Csum ∧ Ctp ≤ Csum ∧ Ctj ≤ Csum ∧ Cpw ≤ Csum ∧ 1 ≤ Csum := by
    dsimp [Csum]; omega
  have hCC_big : 50000 + 200 * Csum ≤ CC := by
    have hM1 : 1000 ≤ M + 1 := by dsimp [M, keptM]; norm_num
    have h1 : 4000 * Csum * 1000 ≤ CC := Nat.mul_le_mul_left (4000 * Csum) hM1
    have h2 : 50000 + 200 * Csum ≤ 4000 * Csum * 1000 := by
      have hCs1 : 1 ≤ Csum := hCsum_parts.2.2.2.2.2.2.2.2.2.2
      calc 50000 + 200 * Csum ≤ 50000 * Csum + 200 * Csum :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right 50000 hCs1) _
        _ = 50200 * Csum := by ring
        _ ≤ 4000000 * Csum := Nat.mul_le_mul_right Csum (by decide)
        _ = 4000 * Csum * 1000 := by ring
    exact h2.trans h1
  have h2SA_fit : (2 ^ S_A).size ≤ fit := by
    have h1 := size_pow_two_le S_A
    have h2 : 14 * (T + 1) ≤ CC * (T + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [hfit_def]; omega
  set Y := (ddv + 1) * (WLv + wdv + 1) ^ 3 with hY_def
  have hk_le : k ≤ k' := dim_le_succ C i
  have hdd_le_X : ddv + 1 ≤ (k' + 1) ^ 2 * (T + 1) := by
    have h1 : (L + 1) * k ≤ (T + 1) * k' := Nat.mul_le_mul (by omega) hk_le
    have h2 : (T + 1) * k' + 1 ≤ (T + 1) * (k' + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have h3 : k' + 1 ≤ (k' + 1) ^ 2 := Nat.le_self_pow (by norm_num) (k' + 1)
    have h4 : (T + 1) * (k' + 1) ≤ (T + 1) * (k' + 1) ^ 2 := Nat.mul_le_mul_left _ h3
    rw [hddv_def, Nat.mul_comm ((k' + 1) ^ 2)]; omega
  have hY_le_MX : Y ≤ M * X := by
    have hWwd : WLv + wdv + 1 ≤ 15003 * (T + 1) := by omega
    have hcub : (WLv + wdv + 1) ^ 3 ≤ 15003 ^ 3 * (T + 1) ^ 3 := by
      calc (WLv + wdv + 1) ^ 3 ≤ (15003 * (T + 1)) ^ 3 := Nat.pow_le_pow_left hWwd 3
        _ = 15003 ^ 3 * (T + 1) ^ 3 := by ring
    have hM_eq : 15003 ^ 3 = M := by norm_num [M, keptM]
    calc Y = (ddv + 1) * (WLv + wdv + 1) ^ 3 := rfl
      _ ≤ ((k' + 1) ^ 2 * (T + 1)) * (15003 ^ 3 * (T + 1) ^ 3) := Nat.mul_le_mul hdd_le_X hcub
      _ = M * X := by rw [hX_def, hM_eq]; ring
  have hXpos : 1 ≤ X := by rw [hX_def]; exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hYpos : 1 ≤ Y := by rw [hY_def]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hT_le_X : T + 1 ≤ X := by
    have h1 : 1 ≤ (k' + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by norm_num) (T + 1)
    rw [hX_def]; exact h2.trans (Nat.le_mul_of_pos_left _ h1)
  have hW3_le_X : (W + 1) ^ 3 ≤ X := by
    have h1 : (W + 1) ^ 3 ≤ (T + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (T + 1) ^ 3 ≤ (T + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 1 ≤ (k' + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [hX_def]; exact (h1.trans h2).trans (Nat.le_mul_of_pos_left _ h3)
  have hk_le_X : k ≤ X := by
    have h1 : k ≤ k' + 1 := by omega
    have h2 : k' + 1 ≤ (k' + 1) ^ 2 := Nat.le_self_pow (by norm_num) (k' + 1)
    have h3 : 1 ≤ (T + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    rw [hX_def]; exact (h1.trans h2).trans (Nat.le_mul_of_pos_right _ h3)
  have hWL_le_Y : WLv + 1 ≤ Y := by
    have h2 : WLv + 1 ≤ (WLv + wdv + 1) ^ 3 :=
      (by omega : WLv + 1 ≤ WLv + wdv + 1).trans (Nat.le_self_pow (by norm_num) (WLv + wdv + 1))
    rw [hY_def]; exact h2.trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ ddv + 1))
  have hddW2_le_Y : (ddv + 1) * (WLv + 1) ^ 2 ≤ Y := by
    have h1 : (WLv + 1) ^ 2 ≤ (WLv + wdv + 1) ^ 3 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.mul_le_mul_left _ h1
  have hddW3_le_Y : (ddv + 1) * (WLv + 1) ^ 3 ≤ Y := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have hddW1_le_Y : (ddv + 1) * (WLv + 1) ≤ Y :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) (WLv + 1))).trans hddW2_le_Y
  have hCC_M : CC * X = 4000 * Csum * (M * X + X) := by dsimp [CC]; ring
  have hMX_le_CC : 400 * (Csum * Y) + 1200 * (Csum * X) ≤ CC * X := by
    have h1 : 400 * (Csum * Y) ≤ 400 * (Csum * (M * X)) :=
      Nat.mul_le_mul_left 400 (Nat.mul_le_mul_left Csum hY_le_MX)
    have h2 : 4000 * Csum * (M * X + X) = 4000 * (Csum * (M * X)) + 4000 * (Csum * X) := by ring
    rw [hCC_M, h2]; omega
  have h50kX : 50000 * X ≤ CC * X := Nat.mul_le_mul_right X (by omega)
  have hXleC : X ≤ Csum * X := Nat.le_mul_of_pos_left X hCsum_parts.2.2.2.2.2.2.2.2.2.2
  have hYleC : Y ≤ Csum * Y := Nat.le_mul_of_pos_left Y hCsum_parts.2.2.2.2.2.2.2.2.2.2
  -- Concrete output objects and length bounds
  set vR := inReads C es i q with hvR_def
  set vT := tabGates C es i q with hvT_def
  set vP1 := (pub1 C es i q).code with hvP1_def
  have hM0_pos : 0 < M0 := by have := dim_pos C (i + 1); omega
  have hQ_pos : 0 < Q := NeZero.pos C.Q
  have hpK1_pos : 0 < pK1 := Nat.two_pow_pos K₁
  have hM0_W : M0 ≤ 2 ^ W := le_of_lt (lt_W C hi rM0)
  have hQ_W : Q ≤ 2 ^ W := le_of_lt (lt_W C hi rQ)
  have hpK1_W : pK1 ≤ 2 ^ W := le_of_lt (lt_W C hi rpK1)
  have hW_pos : 0 < W := W5akA.W_pos
  have hinPins_len : (inPins C es i q).length = 3 * WLv := List.length_ofFn
  have hvT_len_eq : vT.length = (inPins C es i q).length + (tab C i).length + 1 := by
    rw [hvT_def]; exact WiredProduct.length _ _ _
  have hvT_pos : 1 ≤ vT.length := by omega
  have hvR_eq : vR = frV q W D0 M0 (RecordRowKinds.regPins C es i) ++
      (frV (q + (frV q W D0 M0 (RecordRowKinds.regPins C es i)).length) W D1 Q (RecordRowKinds.regPins C es i) ++
       frV (q + (frV q W D0 M0 (RecordRowKinds.regPins C es i)).length +
         (frV (q + (frV q W D0 M0 (RecordRowKinds.regPins C es i)).length) W D1 Q (RecordRowKinds.regPins C es i)).length)
         W D2 pK1 (RecordRowKinds.regPins C es i)) := by
    rw [hvR_def, ← hD0_eq, ← hD1_eq, ← hD2_eq]; exact kept_inReads_eq C₀ n p i q hi
  have hinP_eq : inPins C es i q = fpV q W D0 M0 WLv (RecordRowKinds.regPins C es i) ++
      (fpV (q + (frV q W D0 M0 (RecordRowKinds.regPins C es i)).length) W D1 Q WLv (RecordRowKinds.regPins C es i) ++
       fpV (q + (frV q W D0 M0 (RecordRowKinds.regPins C es i)).length +
         (frV (q + (frV q W D0 M0 (RecordRowKinds.regPins C es i)).length) W D1 Q (RecordRowKinds.regPins C es i)).length)
         W D2 pK1 WLv (RecordRowKinds.regPins C es i)) := by
    rw [← hD0_eq, ← hD1_eq, ← hD2_eq]; exact kept_inPins_eq C₀ n p i q hi
  have hvR_len : 3 * vR.length ≤ Cr3 * (W + 1) ^ 3 := by
    have h := outLen (hr3 q W D0 M0 D1 Q D2 pK1 0 (RecordRowKinds.regPins C es i) hreg_len)
      (m := ⟨[], encL (RecordRowKinds.regPins C es i)⟩) rfl ⟨rfl, ⟨by simp, fun _ _ => by simp⟩⟩
    rw [← hvR_eq, W5ak.encGtL_length] at h; exact h
  have hvT_len : 3 * vT.length ≤ Ctg * ((ddv + 1) * (WLv + 1) ^ 2) := by
    have h := outLen (htg Q k ddv aav (q + vR.length) 0 (inPins C es i q) hinPins_len)
      (m := ⟨[], encL (inPins C es i q)⟩) rfl ⟨rfl, ⟨by simp, fun _ _ => by simp⟩⟩
    rw [W5ak.encGtL_length] at h; exact h
  have hvP1_len : 3 * vP1.length ≤ Cpw * Y := by
    let vP := encL (Idx.P ddv aav (numPins C es i q))
    let vJ := TermTwin.encWords (ddv + 1) (fun l => RecordTerminalBatch.flat WLv 3 (fldPins C es i q l))
    let vPw := encL ((List.range nPow).map (2 ^ ·))
    have htr := heapAt_triple vP vJ vPw
    have h := outLen (hpw ddv aav Q pB K₁ K₂ (q + vR.length + vT.length) 0 1 1 0 0 vP.length (vP.length + vJ.length) nPow
        (numPins C es i q) (fldPins C es i q) hdd_pos' (by omega) hih_nP hK2_WL hih_iw)
      (m := ⟨[], vP ++ vJ ++ vPw⟩) rfl ⟨rfl, htr.1, htr.2.1, htr.2.2⟩
    rw [W5ak.encGtL_length] at h; exact h
  have hCr3X : Cr3 * (W + 1) ^ 3 ≤ Csum * X := Nat.mul_le_mul hCsum_parts.2.2.2.1 hW3_le_X
  have hCtgY : Ctg * ((ddv + 1) * (WLv + 1) ^ 2) ≤ Csum * Y := Nat.mul_le_mul hCsum_parts.2.2.2.2.2.1 hddW2_le_Y
  have hCtrY : Ctr * ((ddv + 1) * (WLv + 1) ^ 3) ≤ Csum * Y := Nat.mul_le_mul hCsum_parts.2.2.2.2.2.2.1 hddW3_le_Y
  have hCtpY : Ctp * ((ddv + 1) * (WLv + 1)) ≤ Csum * Y := Nat.mul_le_mul hCsum_parts.2.2.2.2.2.2.2.1 hddW1_le_Y
  have hCtjY : Ctj * ((ddv + 1) * (WLv + 1)) ≤ Csum * Y := Nat.mul_le_mul hCsum_parts.2.2.2.2.2.2.2.2.1 hddW1_le_Y
  have hCpwY : Cpw * Y ≤ Csum * Y := Nat.mul_le_mul_right Y hCsum_parts.2.2.2.2.2.2.2.2.2.1
  have hlRaw_Y : (4 * ddv + 6) * WLv ≤ 10 * Y := by
    have h1 : 4 * ddv + 6 ≤ 10 * (ddv + 1) := by omega
    have h2 : WLv ≤ (WLv + wdv + 1) ^ 3 := (by omega : WLv ≤ WLv + wdv + 1).trans (Nat.le_self_pow (by norm_num) _)
    calc (4 * ddv + 6) * WLv ≤ (10 * (ddv + 1)) * (WLv + wdv + 1) ^ 3 := Nat.mul_le_mul h1 h2
      _ = 10 * Y := by rw [hY_def]; ring
  have hlP_Y : (ddv + 3) * iw aav ≤ 4 * Y := by
    have h1 : ddv + 3 ≤ 4 * (ddv + 1) := by omega
    have h2 : iw aav ≤ WLv := by rw [hWLv_def]; unfold iw wa; omega
    have h3 : WLv ≤ (WLv + wdv + 1) ^ 3 := (by omega : WLv ≤ WLv + wdv + 1).trans (Nat.le_self_pow (by norm_num) _)
    calc (ddv + 3) * iw aav ≤ (4 * (ddv + 1)) * (WLv + wdv + 1) ^ 3 := Nat.mul_le_mul h1 (h2.trans h3)
      _ = 4 * Y := by rw [hY_def]; ring
  have hlJ_Y : (ddv + 1) * (3 * WLv) ≤ 3 * Y := by
    have h3 : WLv ≤ (WLv + wdv + 1) ^ 3 := (by omega : WLv ≤ WLv + wdv + 1).trans (Nat.le_self_pow (by norm_num) _)
    calc (ddv + 1) * (3 * WLv) = 3 * ((ddv + 1) * WLv) := by ring
      _ ≤ 3 * Y := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ h3)
  -- Fit inequalities
  have hFit1 : 1 ≤ fit := by rw [hfit_def]; have := Nat.mul_pos (by omega : 0 < CC) (by omega : 0 < T + 1); omega
  have hFitReg : (W + 2 + 1 * W).size + Ca ≤ fit := by
    have hs1 : (W + 2 + 1 * W).size ≤ cap.size := Nat.size_le_size (by
      have := Nat.mul_le_mul_left 4 hT_le_X; rw [hcap_def]; omega)
    have hCa : Ca ≤ CC * (T + 1) := (hCsum_parts.2.2.1.trans (by omega : Csum ≤ CC)).trans (Nat.le_mul_of_pos_right _ (by omega))
    rw [hfit_def]; omega
  have hFitReads : ∀ cR : ℕ, cR ≤ Csum →
      (q + 4 * (D0 + M0 + D1 + Q + D2 + pK1) + cR * (W + 1) ^ 3).size + cR ≤ fit := by
    intro cR hcR
    have hD0' : D0 ≤ ci' := by rw [← hD0_eq]; exact rD0
    have hM0' : M0 ≤ ci' := rM0
    have hD1' : D1 ≤ ci' := by rw [← hD1_eq]; exact rD1
    have hQ' : Q ≤ ci' := rQ
    have hD2' : D2 ≤ ci' := by rw [← hD2_eq]; exact rD2
    have hpK1' : pK1 ≤ ci' := rpK1
    have h1 : 4 * (D0 + M0 + D1 + Q + D2 + pK1) < 2 ^ (D + 5) := by
      have : 2 ^ (D + 5) = 32 * 2 ^ D := by rw [pow_add]; ring
      have := Nat.two_pow_pos D; omega
    have hsz : (4 * (D0 + M0 + D1 + Q + D2 + pK1)).size ≤ D + 5 := Nat.size_le.mpr h1
    have hq_le : q + cR * (W + 1) ^ 3 ≤ cap := by
      have := Nat.mul_le_mul hcR hW3_le_X; rw [hcap_def]; omega
    have hadd := size_add_le' (q + cR * (W + 1) ^ 3) (4 * (D0 + M0 + D1 + Q + D2 + pK1))
    have hre : q + 4 * (D0 + M0 + D1 + Q + D2 + pK1) + cR * (W + 1) ^ 3 =
        (q + cR * (W + 1) ^ 3) + 4 * (D0 + M0 + D1 + Q + D2 + pK1) := by omega
    have hsm := Nat.size_le_size hq_le
    have ha1 : D + 5 + 1 ≤ 6 * (T + 1) := by omega
    have ha2 : cR ≤ Csum * (T + 1) := hcR.trans (Nat.le_mul_of_pos_right _ (by omega))
    have ha3 : (6 + Csum) * (T + 1) = 6 * (T + 1) + Csum * (T + 1) := by ring
    have ha4 : (6 + Csum) * (T + 1) ≤ CC * (T + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [hre, hfit_def]; omega
  have hFitTg : (q + vR.length + Q + k + Ctg * ((ddv + 1) * (WLv + 1) ^ 2)).size + Ctg ≤ fit := by
    have h1 : q + vR.length + k + Ctg * ((ddv + 1) * (WLv + 1) ^ 2) ≤ cap := by rw [hcap_def]; omega
    have hre : q + vR.length + Q + k + Ctg * ((ddv + 1) * (WLv + 1) ^ 2) =
        (q + vR.length + k + Ctg * ((ddv + 1) * (WLv + 1) ^ 2)) + Q := by omega
    have hadd := size_add_le' (q + vR.length + k + Ctg * ((ddv + 1) * (WLv + 1) ^ 2)) Q
    have hsm := Nat.size_le_size h1
    have ha1 : Q.size + 1 ≤ 2 * (T + 1) := by omega
    have ha2 : Ctg ≤ Csum * (T + 1) := hCsum_parts.2.2.2.2.2.1.trans (Nat.le_mul_of_pos_right _ (by omega))
    have ha3 : (2 + Csum) * (T + 1) = 2 * (T + 1) + Csum * (T + 1) := by ring
    have ha4 : (2 + Csum) * (T + 1) ≤ CC * (T + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [hre, hfit_def]; omega
  have hFitTr : (Q + k + Ctr * ((ddv + 1) * (WLv + 1) ^ 3)).size + Ctr ≤ fit := by
    have h1 : k + Ctr * ((ddv + 1) * (WLv + 1) ^ 3) ≤ cap := by rw [hcap_def]; omega
    have hre : Q + k + Ctr * ((ddv + 1) * (WLv + 1) ^ 3) = (k + Ctr * ((ddv + 1) * (WLv + 1) ^ 3)) + Q := by omega
    have hadd := size_add_le' (k + Ctr * ((ddv + 1) * (WLv + 1) ^ 3)) Q
    have hsm := Nat.size_le_size h1
    have ha1 : Q.size + 1 ≤ 2 * (T + 1) := by omega
    have ha2 : Ctr ≤ Csum * (T + 1) := hCsum_parts.2.2.2.2.2.2.1.trans (Nat.le_mul_of_pos_right _ (by omega))
    have ha3 : (2 + Csum) * (T + 1) = 2 * (T + 1) + Csum * (T + 1) := by ring
    have ha4 : (2 + Csum) * (T + 1) ≤ CC * (T + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [hre, hfit_def]; omega
  have hFitTpj : ∀ cP : ℕ, cP ≤ Csum → (q + vR.length + (vT.length - 1) + (4 * ddv + 6) * WLv).size + cP ≤ fit := by
    intro cP hcP
    have h1 : q + vR.length + (vT.length - 1) + (4 * ddv + 6) * WLv ≤ cap := by rw [hcap_def]; omega
    have hsm := Nat.size_le_size h1
    have hcc : cP ≤ CC * (T + 1) := (hcP.trans (by omega : Csum ≤ CC)).trans (Nat.le_mul_of_pos_right _ (by omega))
    rw [hfit_def]; omega
  have hFitPw : ∀ (base : ℕ) (z o q1 q2 : ℕ), base ≤ q + vR.length + vT.length + vP1.length → z + o + q1 + q2 ≤ 2 →
      (2 * (base + z + o + q1 + q2) + Cpw * Y).size + (payCap WLv aav Q pB).size + Cpw ≤ fit := by
    intro base z o q1 q2 hbase hzo
    have h1 : 2 * (base + z + o + q1 + q2) + Cpw * Y ≤ 2 * cap := by rw [hcap_def]; omega
    have hs1 := (Nat.size_le_size h1).trans (size_two_mul_le cap)
    have hpay : (payCap WLv aav Q pB).size ≤ 16000 * (T + 1) := by
      have hb := payCap_size_bound WLv aav Q pB
      have hpBsz : pB.size ≤ Bbits + 1 := size_pow_two_le Bbits
      omega
    have ha1 : Cpw ≤ Csum * (T + 1) := hCsum_parts.2.2.2.2.2.2.2.2.2.1.trans (Nat.le_mul_of_pos_right _ (by omega))
    have ha2 : (16001 + Csum) * (T + 1) = 16001 * (T + 1) + Csum * (T + 1) := by ring
    have ha3 : (16001 + Csum) * (T + 1) ≤ CC * (T + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [hfit_def]; omega
  have hPowFit : ePow + CP ≤ fit := by
    have ha1 : CP ≤ Csum * (T + 1) := hCsum_parts.1.trans (Nat.le_mul_of_pos_right _ (by omega))
    have ha2 : (75 + Csum) * (T + 1) = 75 * (T + 1) + Csum * (T + 1) := by ring
    have ha3 : (75 + Csum) * (T + 1) ≤ CC * (T + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [hfit_def]; omega
  have hCSFit : CS ≤ fit := by
    have h1 : CS ≤ CC := hCsum_parts.2.1.trans ((by omega : Csum ≤ 50000 + 200 * Csum).trans hCC_big)
    have h2 : CC ≤ CC * (T + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hfit_def]; exact h1.trans (h2.trans (Nat.le_add_left _ _))
  have hEPowCap : ePow ≤ cap := by have := Nat.mul_le_mul_left 75 hT_le_X; rw [hcap_def]; omega
  have hWLCap : WLv ≤ cap := by have := Nat.mul_le_mul_left 15000 hT_le_X; rw [hcap_def]; omega
  have hWDCap : K₁ + K₂ ≤ cap := by have := Nat.mul_le_mul_left 2 hT_le_X; rw [hcap_def]; omega
  have hE27 : Env27 (partArgs C₀ n p i q) L K₁ K₂ Q Bbits k k' W D ci ci' q :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Instantiate both targets via `keptCompose_twin` and `kept_work_arith`
  have hnum_eq : numPins C es i q = fun j =>
      WiredScreen.resize ((regT Q k ddv (wa aav) j).map (WiredProduct.port (q + vR.length) (vT.length - 1))) (iw aav) := by
    funext j; simp only [numPins, tabOut, hvT_len_eq, Nat.add_sub_cancel]; rfl
  have hfld_eq : fldPins C es i q = fun l j =>
      (regT Q k ddv (wa aav) (ddv + 3 + (3 * l + j))).map (WiredProduct.port (q + vR.length) (vT.length - 1)) := by
    funext l j; simp only [fldPins, tabOut, hvT_len_eq, Nat.add_sub_cancel]; rfl
  have hvT_eq : vT = WiredProduct.link (q + vR.length) (inPins C es i q) (gatesT Q k ddv (wa aav)) :=
    kept_tabGates_eq C es i q
  have hCapFit : cap.size ≤ fit := by rw [hfit_def]; omega
  have hCapB1 : q + vR.length ≤ cap := by rw [hcap_def]; omega
  have hCapB2 : q + vR.length + vT.length ≤ cap := by rw [hcap_def]; omega
  have hCapB3 : q + vR.length + vT.length + vP1.length ≤ cap := by rw [hcap_def]; omega
  obtain ⟨hBlk, hPfx⟩ := keptCompose_twin hP hS ha hr3 hp3 htg htr htp htj hpw hE27
    hbigA_lt h2SA_fit hW2_2SA hS2A_le hCapFit hFit1 hPowFit hCSFit hEPowCap hWLCap hWDCap
    hreg_eq hreg_len hW_pos hM0_pos hQ_pos hpK1_pos hM0_W hQ_W hpK1_W
    hvR_eq hinP_eq hinPins_len hvT_eq hvT_pos hnum_eq hfld_eq
    hdd_pos' (by omega) hih_nP hK2_WL hih_iw
    hFitReg (hFitReads Cr3 hCsum_parts.2.2.2.1) (hFitReads Cp3 hCsum_parts.2.2.2.2.1)
    hFitTg hFitTr (hFitTpj Ctp hCsum_parts.2.2.2.2.2.2.2.1) (hFitTpj Ctj hCsum_parts.2.2.2.2.2.2.2.2.1)
    (hFitPw (q + vR.length + vT.length) 0 1 1 0 (by omega) (by omega))
    (hFitPw (q + vR.length + vT.length + vP1.length) 0 1 0 1 (by omega) (by omega))
    hCapB1 hCapB2 hCapB3
  have hW1 := kept_work_arith hCsum_parts.1 hCsum_parts.2.1 hCsum_parts.2.2.1
    hCsum_parts.2.2.2.1 hCsum_parts.2.2.2.2.1 hCsum_parts.2.2.2.2.2.1 hCsum_parts.2.2.2.2.2.2.1
    hCsum_parts.2.2.2.2.2.2.2.1 hCsum_parts.2.2.2.2.2.2.2.2.1 hCsum_parts.2.2.2.2.2.2.2.2.2.2
    hT_le_X hSm.2.2.2.2.2.1 hW3_le_X hSA_le hePow_le hWL_le_Y hddW2_le_Y hddW3_le_Y hddW1_le_Y
    hlRaw_Y hlP_Y hlJ_Y hMX_le_CC (wB := Cr3 * (W + 1) ^ 3 + Ctg * ((ddv + 1) * (WLv + 1) ^ 2) + 3 * (Cpw * Y) + 6)
    (by omega)
  have hW2 := kept_work_arith hCsum_parts.1 hCsum_parts.2.1 hCsum_parts.2.2.1
    hCsum_parts.2.2.2.1 hCsum_parts.2.2.2.2.1 hCsum_parts.2.2.2.2.2.1 hCsum_parts.2.2.2.2.2.2.1
    hCsum_parts.2.2.2.2.2.2.2.1 hCsum_parts.2.2.2.2.2.2.2.2.1 hCsum_parts.2.2.2.2.2.2.2.2.2.2
    hT_le_X hSm.2.2.2.2.2.1 hW3_le_X hSA_le hePow_le hWL_le_Y hddW2_le_Y hddW3_le_Y hddW1_le_Y
    hlRaw_Y hlP_Y hlJ_Y hMX_le_CC (wB := Cr3 * (W + 1) ^ 3 + Ctg * ((ddv + 1) * (WLv + 1) ^ 2) + Cpw * Y)
    (by omega)
  refine ⟨?_, ?_⟩
  · refine weakC hBlk (fun _ _ _ hp => hp) (congrArg encGtL (kept_block_eq C es i q).symm) ?_ ?_
    · rw [hTW]; exact hW1
    · rw [hfit_def, hcap_def, hTW, hT_def]
  · refine weakC hPfx (fun _ _ _ hp => hp) (congrArg encGtL (kept_prefix1_eq C es i q).symm) ?_ ?_
    · rw [hTW]; exact hW2
    · rw [hfit_def, hcap_def, hTW, hT_def]

theorem kept_block_twin : KeptSpec (fun C es i q => encGtL (RecordColumnKept.block C es i q)) := by
  obtain ⟨Tb, _, c, h⟩ := kept_both_aux
  exact ⟨Tb, c, 4, fun C₀ n p i q hi => (h C₀ n p i q hi).1⟩

theorem kept_prefix1_twin : KeptSpec (fun C es i q => encGtL (prefix1 C es i q)) := by
  obtain ⟨_, Tp, c, h⟩ := kept_both_aux
  exact ⟨Tp, c, 4, fun C₀ n p i q hi => (h C₀ n p i q hi).2⟩

theorem kept0_twin_proved : KeptSpec (fun C es i q => encL (RecordColumnKept.pins0 C es i q)) :=
  kept0_from_prefix1 kept_prefix1_twin

theorem kept1_twin_proved : KeptSpec (fun C es i q => encL (RecordColumnKept.pins1 C es i q)) :=
  kept1_from_block kept_block_twin


end

end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis
