import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Table
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.PubC

set_option autoImplicit false

/-!
# The two selection trees of the published reader

`tree_twin`: `RecordTerminalTable.emit bM (RecordTerminalWriter.row fst a d Q B K₁ K₂ bL z o) I`, the
selection tree over the `2^|I|` record rows (label pins, then the payload ports of label `min i d`), from
the selector wires `I` and a table of powers of two on the heap (`rows_twin`, `table_twin`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open IBC IBC.LP SLC TwinRC TW5 ConnTwin RecordTerminalRead WExp

/-- `[fst, d, a, Q, B, K₁, K₂, bL, z, o, bM, aI, h, aPow, 2^a, 2^(5a)]`: one selection tree. -/
def treeP (TP TW TWd TR TB : LProg) : LProg :=
  .bind .mul (al 5) (av 2) <| .bind .add (av 16) (al 3) <| .bind .mul (av 17) (al 200) <|
  .bind .add (av 18) (al 4) <| .bind .mul (al 3) (av 19) <|
  matP 21 (shiftP (TP.call 6 21 [av 19, av 2, av 3, av 4, av 14, av 15]) 21 1) <|
  matP 24 (shiftP (TW.call 4 24 [av 19, al 3, av 23, av 21]) 24 1) <|
  .bind .div (av 24) (al 3) <| .bind .add (av 20) (av 27) <| .bind .add (av 28) (al 1) <|
  matP 30 (shiftP (TWd.call 5 30 [av 19, al 3, av 23, av 21, al 3]) 30 1) <|
  .bind .add (av 13) (av 12) <| .hget (av 33) <|
  matP 35 (shiftP (TR.call 13 35 [av 0, av 5, av 6, av 8, av 9, av 1, av 7, av 29, av 28, av 32, av 19, av 13,
    av 34]) 35 1) <|
  .bind .add (av 5) (av 6) <|
  TB.call 5 39 [av 10, av 38, av 37, av 11, av 12]

theorem cost_le (CP CW WA lP lC : ℕ) (hlP : lP ≤ CP) (hlC : 3 * lC ≤ CW * (3 + lP + 1) * (WA + 1) ^ 2) :
    3 * WA + lC + 1 ≤ (4 + CW * (4 + CP)) * (WA + 1) ^ 2 := by
  have hA : 3 + lP + 1 ≤ 4 + CP := by omega
  have h1 : 3 * WA + 1 ≤ 4 * (WA + 1) ^ 2 := by nlinarith
  have h2 : lC ≤ CW * (4 + CP) * (WA + 1) ^ 2 := by
    have : CW * (3 + lP + 1) * (WA + 1) ^ 2 ≤ CW * (4 + CP) * (WA + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA)
    omega
  nlinarith

theorem tab_bound (CC w h : ℕ) (hC : 4 ≤ CC) : 3 * w * 2 ^ h + 2 ^ h + h ≤ CC * (2 ^ h + 1) * (w + h + 1) := by
  have : h < 2 ^ h := Nat.lt_two_pow_self
  have h4 : 3 * w * 2 ^ h + 2 ^ h + h ≤ 4 * (2 ^ h + 1) * (w + h + 1) := by nlinarith
  exact le_trans h4 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC))

theorem rowcap_bound (CW CP CWd CR CB d WA cost : ℕ) (hc : cost ≤ (4 + CW * (4 + CP)) * (WA + 1) ^ 2) :
    d * cost + cost + 2 * d + 2 ≤
      (8 * CP + 8 * CW * (4 + CP) + CWd * (6 + CP) + 8 * CR + CB + 80) * ((d + 1) * (WA + 1) ^ 3) := by
  have h1 : (WA + 1) ^ 2 ≤ (WA + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : cost + 2 ≤ (6 + CW * (4 + CP)) * (WA + 1) ^ 3 := by
    have : 1 ≤ (WA + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have := Nat.mul_le_mul_left (4 + CW * (4 + CP)) h1
    nlinarith
  have h3 : 6 + CW * (4 + CP) ≤ 8 * CP + 8 * CW * (4 + CP) + CWd * (6 + CP) + 8 * CR + CB + 80 := by
    have : CW * (4 + CP) ≤ 8 * CW * (4 + CP) := Nat.mul_le_mul_right _ (by omega)
    omega
  calc d * cost + cost + 2 * d + 2 = (d + 1) * (cost + 2) := by ring
    _ ≤ (d + 1) * ((6 + CW * (4 + CP)) * (WA + 1) ^ 3) := Nat.mul_le_mul_left _ h2
    _ = (6 + CW * (4 + CP)) * ((d + 1) * (WA + 1) ^ 3) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h3

theorem tab_cap (bM bL z o A CC w h : ℕ) (hC : 4 ≤ CC) :
    bM + 3 * w * 2 ^ h + 2 ^ h + h ≤ bM + bL + z + o + A + CC * (2 ^ h + 1) * (w + h + 1) ∧
      w ≤ bM + bL + z + o + A + CC * (2 ^ h + 1) * (w + h + 1) := by
  have hY := tab_bound CC w h hC
  have hw1 : w ≤ 3 * w * 2 ^ h := by have : 1 ≤ 2 ^ h := Nat.one_le_two_pow; nlinarith
  generalize 2 ^ h = P2 at hY hw1 ⊢
  omega

theorem wa_cap (WA CC : ℕ) (hC : 3 ≤ CC) : 3 * WA ≤ CC * (WA + 1) ^ 3 := by
  have h1 : WA ≤ (WA + 1) ^ 3 := le_trans (Nat.le_succ WA) (Nat.le_self_pow (by norm_num) _)
  exact Nat.mul_le_mul hC h1

theorem len_flatMap_const (n w : ℕ) (f : ℕ → List ℤ) (h : ∀ i < n, (f i).length = w) :
    ((List.range n).flatMap f).length = n * w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun i hi => h i (by omega)),
      List.flatMap_singleton, h n (by omega)]
    ring

theorem work_tree (CP CW CWd CR CB WA lP lc K₁ K₂ w h P2 R : ℕ) (hw : w = K₁ + K₂) (hlP : lP ≤ CP)
    (hlc : 3 * lc ≤ CW * (3 + lP + 1) * (WA + 1) ^ 2) (hR : R = P2 * w) :
    CP + 7 * lP + (CW * (3 + lP + 1) * (WA + 1) ^ 2 + 7 * (3 * lc) + (CWd * (3 + lP + 2) * (WA + 1) ^ 3 + 7 * WA +
      (CR * (P2 + 1) * (K₁ + K₂ + 1) + 7 * R + (CB * P2 * (h + w + 1) + 1) + 10 + 2 + 1) + 10 + 1 + 1 + 1) + 10) +
      10 + 1 + 1 + 1 + 1 + 1 ≤
      (8 * CP + 8 * CW * (4 + CP) + CWd * (6 + CP) + 8 * CR + CB + 80) * (WA + 1) ^ 3 +
        (8 * CP + 8 * CW * (4 + CP) + CWd * (6 + CP) + 8 * CR + CB + 80) * (P2 + 1) * (w + h + 1) := by
  subst hw hR
  have hY1 : 1 ≤ (WA + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hY2 : (WA + 1) ^ 2 ≤ (WA + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hW : WA ≤ (WA + 1) ^ 3 := le_trans (Nat.le_succ WA) (Nat.le_self_pow (by norm_num) _)
  have hZ1 : 1 ≤ (P2 + 1) * (K₁ + K₂ + h + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have a1 : CW * (3 + lP + 1) * (WA + 1) ^ 2 ≤ CW * (4 + CP) * (WA + 1) ^ 3 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hY2
  have a2 : CWd * (3 + lP + 2) * (WA + 1) ^ 3 ≤ CWd * (5 + CP) * (WA + 1) ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have a3 : CR * (P2 + 1) * (K₁ + K₂ + 1) ≤ CR * ((P2 + 1) * (K₁ + K₂ + h + 1)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have a4 : P2 * (K₁ + K₂) ≤ (P2 + 1) * (K₁ + K₂ + h + 1) := Nat.mul_le_mul (by omega) (by omega)
  have a5 : CB * P2 * (h + (K₁ + K₂) + 1) ≤ CB * ((P2 + 1) * (K₁ + K₂ + h + 1)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have b1 : CP ≤ CP * (WA + 1) ^ 3 := Nat.le_mul_of_pos_right _ hY1
  have b3 : 3 * lc ≤ CW * (4 + CP) * (WA + 1) ^ 3 := le_trans hlc a1
  have b4 : CWd * (WA + 1) ^ 3 ≥ 0 := Nat.zero_le _
  have e1 : (8 * CP + 8 * CW * (4 + CP) + CWd * (6 + CP) + 8 * CR + CB + 80) * (WA + 1) ^ 3 =
      8 * (CP * (WA + 1) ^ 3) + 8 * (CW * (4 + CP) * (WA + 1) ^ 3) + CWd * (5 + CP) * (WA + 1) ^ 3 +
        CWd * (WA + 1) ^ 3 + 8 * (CR * (WA + 1) ^ 3) + CB * (WA + 1) ^ 3 + 80 * (WA + 1) ^ 3 := by ring
  have e2 : (8 * CP + 8 * CW * (4 + CP) + CWd * (6 + CP) + 8 * CR + CB + 80) * (P2 + 1) * (K₁ + K₂ + h + 1) =
      (8 * CP + 8 * CW * (4 + CP) + CWd * (6 + CP)) * ((P2 + 1) * (K₁ + K₂ + h + 1)) +
        8 * (CR * ((P2 + 1) * (K₁ + K₂ + h + 1))) + CB * ((P2 + 1) * (K₁ + K₂ + h + 1)) +
        80 * ((P2 + 1) * (K₁ + K₂ + h + 1)) := by ring
  rw [e1, e2]
  omega

theorem word_cap (CP CW CWd CR CB WA lP : ℕ) (hlP : lP ≤ CP) :
    3 * WA + CWd * (3 + lP + 2) * (WA + 1) ^ 3 ≤
      (8 * CP + 8 * CW * (4 + CP) + CWd * (6 + CP) + 8 * CR + CB + 80) * (WA + 1) ^ 3 := by
  have hW : WA ≤ (WA + 1) ^ 3 := le_trans (Nat.le_succ WA) (Nat.le_self_pow (by norm_num) _)
  have a2 : CWd * (3 + lP + 2) * (WA + 1) ^ 3 ≤ CWd * (6 + CP) * (WA + 1) ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have e : (8 * CP + 8 * CW * (4 + CP) + CWd * (6 + CP) + 8 * CR + CB + 80) * (WA + 1) ^ 3 =
      (8 * CP + 8 * CW * (4 + CP) + 8 * CR + CB) * (WA + 1) ^ 3 + CWd * (6 + CP) * (WA + 1) ^ 3 +
        80 * (WA + 1) ^ 3 := by ring
  rw [e]
  omega

theorem rows_eq (fst : Bool) (a d Q B K₁ K₂ bL z o : ℕ) :
    (fun i => rowG fst d K₁ K₂ bL (3 * wa a + lC a Q B + 1) (3 * wa a + lC a Q B) z o
      (RecordTerminalPayload.out a Q B) i) = RecordTerminalWriter.row fst a d Q B K₁ K₂ bL z o := by
  funext i; rw [row_eq]; rfl

set_option maxHeartbeats 1000000 in
theorem tree_twin (K : IdxK) (P : PayK) : ∃ (T : LProg) (C : ℕ), ∀ (fst : Bool) (d a Q B K₁ K₂ bL z o bM aI aPow nPow : ℕ)
    (I : List ℕ), K₁ ≤ nPow → I.length < nPow → K₂ ≤ wa a →
    IsTwin T 16 (fun xs m => xs = [((if fst then 1 else 0 : ℕ) : ℤ), (d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), (K₁ : ℤ),
          (K₂ : ℤ), (bL : ℤ), (z : ℤ), (o : ℤ), (bM : ℤ), (aI : ℤ), (I.length : ℤ), (aPow : ℤ),
          ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ)] ∧
        HeapAt m aI (encL I) ∧ HeapAt m aPow (encL ((List.range nPow).map (2 ^ ·))))
      (fun _ _ => encGtL (RecordTerminalTable.emit bM (RecordTerminalWriter.row fst a d Q B K₁ K₂ bL z o) I).code)
      (fun _ => C * (wa a + 1) ^ 3 + C * (2 ^ I.length + 1) * (K₁ + K₂ + I.length + 1))
      (fun _ => (bM + bL + z + o + C * ((d + 1) * (wa a + 1) ^ 3) + C * (2 ^ I.length + 1) * (K₁ + K₂ + I.length + 1)).size +
        (payCap (wa a) a Q B).size + C) := by
  obtain ⟨TWd, CWd, hWd⟩ := word_twin
  obtain ⟨TR, CR, hR⟩ := rows_twin
  obtain ⟨TB, CB, hB⟩ := GateTwin.table_twin
  refine ⟨treeP P.TP K.TW TWd TR TB, 8 * P.CP + 8 * K.CW * (4 + P.CP) + CWd * (6 + P.CP) + 8 * CR + CB + 80,
    fun fst d a Q B K₁ K₂ bL z o bM aI aPow nPow I hK₁ hI hK₂ => ?_⟩
  set WA := wa a with hWA
  set h := I.length with hh
  set es := payEs a Q B with hes
  set vP := TwinLX.encLEs (es.map Refined.LX.LE.e) with hvP
  set cd := RecordTerminalPayload.code a Q B with hcd
  set O := RecordTerminalPayload.out a Q B with hO
  set w := K₁ + K₂ with hw
  set L2 := 3 * WA + cd.length with hL2
  set cost := L2 + 1 with hcostd
  set rowF := fun i => rowG fst d K₁ K₂ bL cost L2 z o O i with hrowF
  set rowsV := (List.range (2 ^ h)).flatMap fun i => encL (rowF i) with hrowsV
  set CC := 8 * P.CP + 8 * K.CW * (4 + P.CP) + CWd * (6 + P.CP) + 8 * CR + CB + 80 with hCC
  set cap := bM + bL + z + o + CC * ((d + 1) * (WA + 1) ^ 3) + CC * (2 ^ h + 1) * (w + h + 1) with hcap
  have hWA4 : 4 ≤ WA := by simp only [hWA, wa]; omega
  have hWAe : WA = (5 * a + 3) * 200 + 4 := by simp only [hWA, wa]
  have hlP : vP.length ≤ P.CP := lP_le P a Q B
  have hlC : 3 * cd.length ≤ K.CW * (3 + vP.length + 1) * (WA + 1) ^ 2 := lC_le K a Q B
  have hOl : O.length = WA := wout_length _ _ _ _
  have hesl : es.length = 1 := rfl
  have hcost : cost ≤ (4 + K.CW * (4 + P.CP)) * (WA + 1) ^ 2 :=
    cost_le P.CP K.CW WA vP.length cd.length hlP hlC
  have hrow : ∀ i < 2 ^ h, (RecordTerminalWriter.row fst a d Q B K₁ K₂ bL z o i).length = w :=
    fun i _ => row_len d a Q B K₁ K₂ z o fst bL hK₂ i
  have hrE : GateTwin.encRows (RecordTerminalWriter.row fst a d Q B K₁ K₂ bL z o) h = rowsV := by
    rw [hrowsV, hrowF, hcostd, hL2, ← rows_eq]; rfl
  let H0 : Mem → Prop := fun m => HeapAt m aI (encL I) ∧ HeapAt m aPow (encL ((List.range nPow).map (2 ^ ·)))
  have hH0 : HM H0 := fun m m' ht hm => ⟨heapAt_mono ht hm.1, heapAt_mono ht hm.2⟩
  let E21 : List ℤ := [((if fst then 1 else 0 : ℕ) : ℤ), (d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), (K₁ : ℤ),
    (K₂ : ℤ), (bL : ℤ), (z : ℤ), (o : ℤ), (bM : ℤ), (aI : ℤ), (h : ℤ), (aPow : ℤ),
    ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ), ((5 * a : ℕ) : ℤ), ((5 * a + 3 : ℕ) : ℤ),
    (((5 * a + 3) * 200 : ℕ) : ℤ), ((WA : ℕ) : ℤ), ((3 * WA : ℕ) : ℤ)]
  have hC4 : 4 ≤ CC := by rw [hCC]; omega
  -- the table
  have hT : ∀ aE aG aO aR : ℕ, IsTwin (.bind .add (av 5) (av 6) <| TB.call 5 39 [av 10, av 38, av 37, av 11, av 12]) 38
      (Pin (E21 ++ [(vP.length : ℤ), ((aE + vP.length : ℕ) : ℤ), (aE : ℤ)] ++
          [((encGtL cd).length : ℤ), ((aG + (encGtL cd).length : ℕ) : ℤ), (aG : ℤ)] ++
          [((cd.length : ℕ) : ℤ)] ++ [((L2 : ℕ) : ℤ)] ++ [((cost : ℕ) : ℤ)] ++
          [((encL O).length : ℤ), ((aO + (encL O).length : ℕ) : ℤ), (aO : ℤ)] ++
          [((aPow + h : ℕ) : ℤ)] ++ [((2 ^ h : ℕ) : ℤ)] ++
          [(rowsV.length : ℤ), ((aR + rowsV.length : ℕ) : ℤ), (aR : ℤ)])
        (fun m => ((((H0 m ∧ HeapAt m aE vP) ∧ HeapAt m aG (encGtL cd)) ∧ HeapAt m aO (encL O)) ∧
          HeapAt m aR rowsV)))
      (fun _ _ => encGtL (RecordTerminalTable.emit bM (RecordTerminalWriter.row fst a d Q B K₁ K₂ bL z o) I).code)
      (fun _ => CB * 2 ^ h * (h + w + 1) + 1) (fun _ => cap.size + CB) := by
    intro aE aG aO aR
    have hc := callP (pin_of (hB bM w (RecordTerminalWriter.row fst a d Q B K₁ K₂ bL z o) I aR aI hrow))
      (E := E21 ++ [(vP.length : ℤ), ((aE + vP.length : ℕ) : ℤ), (aE : ℤ)] ++
          [((encGtL cd).length : ℤ), ((aG + (encGtL cd).length : ℕ) : ℤ), (aG : ℤ)] ++
          [((cd.length : ℕ) : ℤ)] ++ [((L2 : ℕ) : ℤ)] ++ [((cost : ℕ) : ℤ)] ++
          [((encL O).length : ℤ), ((aO + (encL O).length : ℕ) : ℤ), (aO : ℤ)] ++
          [((aPow + h : ℕ) : ℤ)] ++ [((2 ^ h : ℕ) : ℤ)] ++
          [(rowsV.length : ℤ), ((aR + rowsV.length : ℕ) : ℤ), (aR : ℤ)] ++ [((w : ℕ) : ℤ)])
      (H := fun m => ((((H0 m ∧ HeapAt m aE vP) ∧ HeapAt m aG (encGtL cd)) ∧ HeapAt m aO (encL O)) ∧
          HeapAt m aR rowsV)) (k := 39)
      [av 10, av 38, av 37, av 11, av 12] rfl (by simp [Atom.WS])
      (fun m hm => ⟨rfl, by rw [hrE]; exact hm.2, hm.1.1.1.1.1⟩)
    have hcw : bM + 3 * w * 2 ^ h + 2 ^ h + h ≤ cap :=
      (tab_cap bM bL z o (CC * ((d + 1) * (WA + 1) ^ 3)) CC w h hC4).1
    have hwc : w ≤ cap := (tab_cap bM bL z o (CC * ((d + 1) * (WA + 1) ^ 3)) CC w h hC4).2
    refine weakC (bindP .add (av 5) (av 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((w : ℕ) : ℤ)) (by exact op_add _ _) (fit_sz (y := cap) (c := 0) hwc) (rePin rfl hc))
      (fun _ _ _ hp => hp) rfl le_rfl ?_
    have h0 : TW5.argsLmax [av 10, av 38, av 37, av 11, av 12] = 0 := by simp [TW5.argsLmax, Atom.lmax]
    have s1 := size_mono hcw
    simp only [h0, max_le_iff, ← hh]
    clear_value cap rowsV rowF cd vP es O
    omega
  have hX1 : d + 1 ≤ (d + 1) * (WA + 1) ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
  have hWX : (WA + 1) ^ 3 ≤ (d + 1) * (WA + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  have hrc : rowCap d bL cost L2 z o ≤ cap := by
    have := rowcap_bound K.CW P.CP CWd CR CB d WA cost hcost
    simp only [rowCap, hcap, hCC] at this ⊢; omega
  have hcc : cost ≤ CC * ((d + 1) * (WA + 1) ^ 3) := by
    have := rowcap_bound K.CW P.CP CWd CR CB d WA cost hcost
    rw [hCC]; omega
  have hcap0 : CC * ((d + 1) * (WA + 1) ^ 3) ≤ cap := by rw [hcap]; omega
  have hpows : ∀ m, H0 m → aPow + h < m.heap.length := fun m hm =>
    TW5.heapAt_encL_lt hm.2 (by simp; omega)
  have hR3 : ∀ aE aG aO : ℕ, IsTwin (.bind .add (av 13) (av 12) <| .hget (av 33) <|
        matP 35 (shiftP (TR.call 13 35 [av 0, av 5, av 6, av 8, av 9, av 1, av 7, av 29, av 28, av 32, av 19, av 13,
          av 34]) 35 1) <|
        .bind .add (av 5) (av 6) <| TB.call 5 39 [av 10, av 38, av 37, av 11, av 12]) 33
      (Pin (E21 ++ [(vP.length : ℤ), ((aE + vP.length : ℕ) : ℤ), (aE : ℤ)] ++
          [((encGtL cd).length : ℤ), ((aG + (encGtL cd).length : ℕ) : ℤ), (aG : ℤ)] ++
          [((cd.length : ℕ) : ℤ)] ++ [((L2 : ℕ) : ℤ)] ++ [((cost : ℕ) : ℤ)] ++
          [((encL O).length : ℤ), ((aO + (encL O).length : ℕ) : ℤ), (aO : ℤ)])
        (fun m => ((H0 m ∧ HeapAt m aE vP) ∧ HeapAt m aG (encGtL cd)) ∧ HeapAt m aO (encL O)))
      (fun _ _ => encGtL (RecordTerminalTable.emit bM (RecordTerminalWriter.row fst a d Q B K₁ K₂ bL z o) I).code)
      (fun _ => CR * (2 ^ h + 1) * (K₁ + K₂ + 1) + 7 * rowsV.length + (CB * 2 ^ h * (h + w + 1) + 1) + 10 + 2 + 1)
      (fun _ => cap.size + CB + CR) := by
    intro aE aG aO
    have hkP : h < ((List.range nPow).map (2 ^ ·)).length := by simp; omega
    have hRw := fun aR => hT aE aG aO aR
    have hL := letP (((((hH0.and aE vP).and aG (encGtL cd)).and aO (encL O))))
      (E := E21 ++ [(vP.length : ℤ), ((aE + vP.length : ℕ) : ℤ), (aE : ℤ)] ++
          [((encGtL cd).length : ℤ), ((aG + (encGtL cd).length : ℕ) : ℤ), (aG : ℤ)] ++
          [((cd.length : ℕ) : ℤ)] ++ [((L2 : ℕ) : ℤ)] ++ [((cost : ℕ) : ℤ)] ++
          [((encL O).length : ℤ), ((aO + (encL O).length : ℕ) : ℤ), (aO : ℤ)] ++
          [((aPow + h : ℕ) : ℤ)] ++ [((2 ^ h : ℕ) : ℤ)])
      (weakC (callP (pin_of (hR fst K₁ K₂ z o d bL cost L2 aO aPow nPow (2 ^ h) O hK₁))
        [av 0, av 5, av 6, av 8, av 9, av 1, av 7, av 29, av 28, av 32, av 19, av 13, av 34] rfl
        (by simp [Atom.WS]) (fun m hm => ⟨by simp only [argVals, List.map]; rw [hOl]; rfl, hm.2, hm.1.1.1.2⟩))
        (fun _ _ _ hp => hp) (by rw [hrowsV, hrowF]) le_rfl le_rfl) hRw
    refine weakC (bindP .add (av 13) (av 12) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((aPow + h : ℕ) : ℤ)) (by exact op_add _ _) (fit_addr (fun m hm => hpows m hm.1.1.1))
      (hgetP (av 33) (by simp [Atom.WS]) (by rfl) (s := ((2 ^ h : ℕ) : ℤ))
        (fun m hm => by have := hget_encL hm.1.1.1.2 hkP; rwa [pow_getD' (by omega)] at this)
        hL)) (fun _ _ _ hp => hp) rfl le_rfl ?_
    have hr0 : (rowCap d bL cost L2 z o).size ≤ cap.size := size_mono hrc
    have h0 : TW5.argsLmax [av 0, av 5, av 6, av 8, av 9, av 1, av 7, av 29, av 28, av 32, av 19, av 13, av 34] = 0 := by
      simp [TW5.argsLmax, Atom.lmax]
    simp only [h0, max_le_iff]
    clear_value cap rowsV rowF cd vP es O
    omega
  have hcL : L2 ≤ cap := le_trans (by omega) (le_trans hcc hcap0)
  have hlc : cd.length ≤ cap := le_trans (by omega) hcL
  have hdv : Op.app .div (((encGtL cd).length : ℕ) : ℤ) ((3 : ℕ) : ℤ) = ((cd.length : ℕ) : ℤ) := by
    rw [op_div, encGtL_len, Nat.mul_div_cancel_left _ (by norm_num)]
  have hWAc : 3 * WA ≤ cap := le_trans (wa_cap WA CC (by omega)) (le_trans (Nat.mul_le_mul_left _ hWX) hcap0)
  refine weakC (bindP (E := [((if fst then 1 else 0 : ℕ) : ℤ), (d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), (K₁ : ℤ),
      (K₂ : ℤ), (bL : ℤ), (z : ℤ), (o : ℤ), (bM : ℤ), (aI : ℤ), (h : ℤ), (aPow : ℤ),
      ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ)]) (H := H0) .mul (al 5) (av 2)
    trivial (by simp [Atom.WS]) (by rfl) (s := ((5 * a : ℕ) : ℤ)) (by exact op_mul 5 a)
    (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .add (av 16) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((5 * a + 3 : ℕ) : ℤ))
      (by exact op_add _ 3) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .mul (av 17) (al 200) (by simp [Atom.WS]) trivial (by rfl) (s := (((5 * a + 3) * 200 : ℕ) : ℤ))
      (by exact op_mul _ 200) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .add (av 18) (al 4) (by simp [Atom.WS]) trivial (by rfl) (s := ((WA : ℕ) : ℤ))
      (by exact op_add _ 4) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .mul (al 3) (av 19) trivial (by simp [Atom.WS]) (by rfl) (s := ((3 * WA : ℕ) : ℤ))
      (by exact op_mul 3 _) (fit_sz (y := cap) (c := 0) hWAc)
    (rePin rfl (letP hH0 (E := E21)
      (callP (pinEq (H := fun _ => True) (P.hP WA a Q B)) [av 19, av 2, av 3, av 4, av 14, av 15] rfl
        (by simp [Atom.WS]) (fun m _ => ⟨by simp [argVals, Atom.ev, E21], trivial⟩))
      (fun aE => letP (hH0.and aE vP)
        (callP (K.hW WA 3 es aE) [av 19, al 3, av 23, av 21] rfl (by simp [Atom.WS])
          (fun m hm => ⟨by simp [argVals, Atom.ev, E21, hes]; rfl, hm.2, pay_ok _ _ _ _, by omega⟩))
        (fun aG => bindP .div (av 24) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((cd.length : ℕ) : ℤ))
            (by exact hdv) (fit_sz (y := cap) (c := 0) hlc)
          (bindP .add (av 20) (av 27) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((L2 : ℕ) : ℤ))
            (by exact op_add _ _) (fit_sz (y := cap) (c := 0) hcL)
          (bindP .add (av 28) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((cost : ℕ) : ℤ))
            (by exact op_add _ _) (fit_sz (y := cap) (c := 0) (le_trans hcc hcap0))
          (letP ((hH0.and aE vP).and aG (encGtL cd))
            (callP (hWd WA 3 3 aE es (pay_ok _ _ _ _) (by omega) (by rw [hesl]; omega))
              [av 19, al 3, av 23, av 21, al 3] rfl (by simp [Atom.WS])
              (fun m hm => ⟨by simp [argVals, Atom.ev, E21]; rfl, hm.1.2⟩))
            (fun aO => hR3 aE aG aO)))))))))))))
    (fun _ _ _ hp => hp) rfl ?_ ?_
  · -- work
    have hrl : rowsV.length = 2 ^ h * w := by
      rw [hrowsV]
      exact len_flatMap_const (2 ^ h) w _ (fun i _ => by
        simp only [encL, List.length_map, hrowF, rowG_length, hOl, Nat.min_eq_left hK₂, hw])
    rw [show (TwinLX.encLEs (List.map Refined.LX.LE.e [RecordTerminalPayload.payload WA a Q B])).length = vP.length
        from rfl, show (TwinLX.encLEs (List.map Refined.LX.LE.e es)).length = vP.length from rfl,
      show encGtL (wcirc WA 3 (letsProg 3 es)) = encGtL cd from rfl, encGtL_len,
      show (encL (wout WA 3 (letsProg 3 es) (letsReg 3 es 3))).length = WA by
        simp only [encL, List.length_map]; exact wout_length _ _ _ _]
    clear_value rowsV rowF cd vP es O cost L2 cap
    exact le_trans (work_tree P.CP K.CW CWd CR CB WA vP.length cd.length K₁ K₂ w h (2 ^ h) rowsV.length hw hlP hlC hrl)
      (le_of_eq (by rw [hCC]))
  · -- width
    have hwd : 3 * WA + CWd * (3 + vP.length + 2) * (WA + 1) ^ 3 ≤ cap :=
      le_trans (word_cap P.CP K.CW CWd CR CB WA vP.length hlP) (le_trans (Nat.mul_le_mul_left _ hWX) hcap0)
    have s2 : (3 * WA + CWd * (3 + (TwinLX.encLEs (List.map Refined.LX.LE.e es)).length + 2) *
        (WA + 1) ^ 3).size ≤ cap.size := size_mono hwd
    have h1 : TW5.argsLmax [av 19, av 2, av 3, av 4, av 14, av 15] = 0 := by simp [TW5.argsLmax, Atom.lmax]
    have h2 : TW5.argsLmax [av 19, al 3, av 23, av 21] ≤ 3 := by simp [TW5.argsLmax, Atom.lmax]
    have h3 : TW5.argsLmax [av 19, al 3, av 23, av 21, al 3] ≤ 3 := by simp [TW5.argsLmax, Atom.lmax]
    have hc : P.CP + K.CW + CWd + CR + CB + 3 ≤ CC := by
      have : 8 * K.CW ≤ 8 * K.CW * (4 + P.CP) := Nat.le_mul_of_pos_right _ (by omega)
      have : CWd ≤ CWd * (6 + P.CP) := Nat.le_mul_of_pos_right _ (by omega)
      rw [hCC]; omega
    simp only [max_le_iff, h1]
    clear_value rowsV rowF cd vP es O cost L2 cap CC
    omega

end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis

