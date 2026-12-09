import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.PubBody
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptStage
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Basic

set_option autoImplicit false

/-!
# Wrapper for the published record reader

`pubWrap_twin` wraps `pubBody_twin` so that callers supply only the 18 shared parameters
`[d, a, Q, B, K₁, K₂, base, z, o, q₁, q₂, aP, aJ, aPow, Idx.h d, 2^a, 2^(5*a), K₁ + K₂]`
and the three heap arrays (`Idx.P`, the flat job words, and the powers-of-two table).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open IBC IBC.LP SLC TwinRC TW5 ConnTwin RecordTerminalRead WExp

theorem take_one_eq {α : Type} [Inhabited α] (l : List α) (h : 1 ≤ l.length) :
    l.take 1 = [l.getD 0 default] := by
  cases l with
  | nil => simp at h
  | cons x xs => rfl

theorem refs_len (d a Q base j : ℕ) : (Idx.refs d a Q base j).length = iw a := by
  simp only [Idx.refs, List.length_map, RecordTerminalIndex.regs]
  exact RowTwin.FRR.wout_length _ _ _ _

theorem enable_take (d a Q base : ℕ) :
    (Idx.refs d a Q base 1).take 1 = [Idx.enable d a Q base] :=
  take_one_eq _ (by rw [refs_len]; unfold iw; omega)

theorem emit_out_ne (w : ℕ) (as : List ℕ) (b : ℕ) (row : ℕ → List ℕ) (hne : 1 ≤ as.length)
    (h : ∀ i < 2 ^ as.length, (row i).length = w) :
    (RecordTerminalTable.emit b row as).out =
      (List.range w).map fun t => b + 3 * w * (2 ^ as.length - 2) + 2 + 3 * t := by
  cases as with
  | nil => simp at hne
  | cons z zs => exact emit_out w z zs b row h

theorem cand_enc (f1 : ℕ) (b1 : List ℕ) (f2 : ℕ) (b2 : List ℕ) :
    ([(⟨f1, b1⟩ : SelectArray.Candidate), ⟨f2, b2⟩].flatMap GateTwin.encCand) =
      [(f1 : ℤ)] ++ (encL b1 ++ ([(f2 : ℤ)] ++ encL b2)) := by
  simp [GateTwin.encCand]

/-- The 18 input parameters of `pubWrapP`. -/
def pubWrapArgs (d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow : ℕ) : List ℤ :=
  [(d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), (K₁ : ℤ), (K₂ : ℤ), (base : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ), (q₂ : ℤ),
    (aP : ℤ), (aJ : ℤ), (aPow : ℤ), ((Idx.h d : ℕ) : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ),
    ((K₁ + K₂ : ℕ) : ℤ)]

/-- The 3 heap arrays required by `pubWrapP`. -/
def PubWrapHeap (d a aP aJ aPow nPow : ℕ) (w : ℕ → List ℕ) (p : ℕ → ℕ → List ℕ) (m : Mem) : Prop :=
  HeapAt m aP (encL (Idx.P d a w)) ∧
    HeapAt m aJ (TermTwin.encWords (d + 1) (fun k => RecordTerminalBatch.flat (wa a) 3 (p k))) ∧
    HeapAt m aPow (encL ((List.range nPow).map (2 ^ ·)))

theorem hm_pubWrapHeap (d a aP aJ aPow nPow : ℕ) (w : ℕ → List ℕ) (p : ℕ → ℕ → List ℕ) :
    HM (PubWrapHeap d a aP aJ aPow nPow w p) :=
  fun _ _ ht h => ⟨heapAt_mono ht h.1, heapAt_mono ht h.2.1, heapAt_mono ht h.2.2⟩

/-- Candidate-table writer at level 48. -/
def pubCandP (Ta : LProg) : LProg :=
  .seq (outs [av 30]) <|
  .seq (Ta.call 3 48 [av 45, al 3, av 17]) <|
  .seq (outs [av 10]) <|
  Ta.call 3 48 [av 47, al 3, av 17]

/-- Tail from level 48 (materializes `aC`, `aF`, then calls `pubBodyP`). -/
def pubWrapTailP (Ta TB : LProg) : LProg :=
  matP 48 (shiftP (pubCandP Ta) 48 1) <|
  matP 51 (shiftP (Ta.call 3 51 [av 7, al 0, av 17]) 51 1) <|
  TB.call 27 54 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9, av 10, av 11, av 12, av 13,
    av 14, av 15, av 16, av 17, av 21, av 24, av 27, av 31, av 34, av 40, av 41, av 50, av 53]

/-- Arithmetic from level 41 to 48 (computes `2^h - 2`, `3*wd*(2^h - 2)`, `oL`, `oR`). -/
def pubWrapArB (body : LProg) : LProg :=
  .bind .sub (av 36) (al 2) <|
  .bind .mul (av 37) (av 42) <|
  .bind .add (av 34) (av 43) <|
  .bind .add (av 44) (al 2) <|
  .bind .add (av 40) (av 43) <|
  .bind .add (av 46) (al 2) <|
  body

/-- Arithmetic from level 33 to 42 (computes `|lay|`, `bM`, `aPow + h`, `2^h`, `3*wd`, `2^h - 1`, `|tL|`, `bM + |tL|`, `bS`). -/
def pubWrapArA (body : LProg) : LProg :=
  .bind .div (av 32) (al 3) <|
  .bind .add (av 31) (av 33) <|
  .bind .add (av 13) (av 14) <|
  .hget (av 35) <|
  .bind .mul (al 3) (av 17) <|
  .bind .sub (av 36) (al 1) <|
  .bind .mul (av 37) (av 38) <|
  .bind .add (av 34) (av 39) <|
  .bind .add (av 40) (av 39) <|
  body

/-- Counts from level 28 to 33. -/
def pubWrapCntP (T1 T3 : LProg) (body : LProg) : LProg :=
  .count (shiftP (T1.call 5 28 [av 0, av 1, av 2, av 6, av 11]) 28 1) <|
  .bind .div (av 28) (al 3) <|
  .bind .add (av 6) (av 29) <|
  .bind .add (av 30) (al 1) <|
  .count (shiftP (T3.call 8 32 [av 0, av 1, av 2, av 3, av 15, av 16, av 31, av 12]) 32 1) <|
  body

/-- Wrapper program (18 parameters). -/
def pubWrapP (T1 T2 T3 Ta TB : LProg) : LProg :=
  matP 18 (shiftP (T2.call 6 18 [av 0, av 1, av 2, av 6, al 1, al 1]) 18 1) <|
  .hget (av 20) <|
  matP 22 (shiftP (T2.call 6 22 [av 0, av 1, av 2, av 6, av 14, al 0]) 22 1) <|
  matP 25 (shiftP (T2.call 6 25 [av 0, av 1, av 2, av 6, av 14, al 2]) 25 1) <|
  pubWrapCntP T1 T3 (pubWrapArA (pubWrapArB (pubWrapTailP Ta TB)))

/-- Helper for `pubWrapArB` on any opaque 42-element environment. -/
private theorem arB_twin {E : List ℤ} {H : Mem → Prop} {body : LProg} {out : List ℤ} {wB bB cap : ℕ}
    {bM bMR wd p2 : ℕ} (hLen : E.length = 42)
    (he34 : E.getD 34 0 = (bM : ℤ)) (he36 : E.getD 36 0 = (p2 : ℤ))
    (he37 : E.getD 37 0 = ((3 * wd : ℕ) : ℤ)) (he40 : E.getD 40 0 = (bMR : ℤ))
    (hp2 : 2 ≤ p2)
    (h1 : p2 - 2 ≤ cap) (h2 : 3 * wd * (p2 - 2) ≤ cap)
    (h3 : bM + 3 * wd * (p2 - 2) + 2 ≤ cap) (h4 : bMR + 3 * wd * (p2 - 2) + 2 ≤ cap)
    (hcap : cap.size ≤ bB)
    (hb : IsTwin body 48 (Pin (E ++ [((p2 - 2 : ℕ) : ℤ), ((3 * wd * (p2 - 2) : ℕ) : ℤ),
      ((bM + 3 * wd * (p2 - 2) : ℕ) : ℤ), ((bM + 3 * wd * (p2 - 2) + 2 : ℕ) : ℤ),
      ((bMR + 3 * wd * (p2 - 2) : ℕ) : ℤ), ((bMR + 3 * wd * (p2 - 2) + 2 : ℕ) : ℤ)]) H)
      (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (pubWrapArB body) 42 (Pin E H) (fun _ _ => out) (fun _ => wB + 6) (fun _ => bB) := by
  have gL : ∀ (l : List ℤ) (j : ℕ), j < E.length → (E ++ l).getD j 0 = E.getD j 0 := by
    intro l j hj; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  have gR : ∀ (l : List ℤ) (j : ℕ), (E ++ l).getD (42 + j) 0 = l.getD j 0 := by
    intro l j; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hLen, Nat.add_sub_cancel_left]
  apply weakC (pre := Pin E H) (v := out)
  · unfold pubWrapArB
    apply bindP (s := ((p2 - 2 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · exact hLen
    · show Op.app .sub (E.getD 36 0) 2 = _; rw [he36]; exact op_sub hp2
    · exact fit_sz (y := cap) (c := 0) h1
    apply bindP (s := ((3 * wd * (p2 - 2) : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul ((E ++ _).getD 37 0) ((E ++ _).getD (42 + 0) 0) = _
      rw [gL _ 37 (by omega), he37, gR _ 0]; exact op_mul _ _
    · exact fit_sz (y := cap) (c := 0) h2
    apply bindP (s := ((bM + 3 * wd * (p2 - 2) : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add (((E ++ _) ++ _).getD 34 0) (((E ++ _) ++ _).getD (42 + 1) 0) = _
      rw [List.append_assoc, gL _ 34 (by omega), he34, gR _ 1]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((bM + 3 * wd * (p2 - 2) + 2 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .add ((((E ++ _) ++ _) ++ _).getD (42 + 2) 0) 2 = _
      simp only [List.append_assoc]; rw [gR _ 2]; exact op_add _ 2
    · exact fit_sz (y := cap) (c := 0) h3
    apply bindP (s := ((bMR + 3 * wd * (p2 - 2) : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add (((((E ++ _) ++ _) ++ _) ++ _).getD 40 0) (((((E ++ _) ++ _) ++ _) ++ _).getD (42 + 1) 0) = _
      simp only [List.append_assoc]; rw [gL _ 40 (by omega), he40, gR _ 1]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((bMR + 3 * wd * (p2 - 2) + 2 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .add ((((((E ++ _) ++ _) ++ _) ++ _) ++ _).getD (42 + 4) 0) 2 = _
      simp only [List.append_assoc]; rw [gR _ 4]; exact op_add _ 2
    · exact fit_sz (y := cap) (c := 0) h4
    exact rePin (by simp [List.append_assoc]) hb
  · exact fun _ _ _ hp => hp
  · rfl
  · omega
  · simp only [max_le_iff]; omega

/-- Helper for `pubWrapArA` on any opaque 33-element environment. -/
private theorem arA_twin {E : List ℤ} {H : Mem → Prop} {body : LProg} {out : List ℤ} {wB bB cap : ℕ}
    {aPow h wd bL layL p2 : ℕ} (hLen : E.length = 33)
    (he13 : E.getD 13 0 = (aPow : ℤ)) (he14 : E.getD 14 0 = (h : ℤ))
    (he17 : E.getD 17 0 = (wd : ℤ)) (he31 : E.getD 31 0 = (bL : ℤ))
    (he32 : E.getD 32 0 = ((3 * layL : ℕ) : ℤ))
    (hPow : ∀ m, H m → aPow + h < m.heap.length ∧ m.heap.getD (aPow + h) 0 = (p2 : ℤ))
    (hp1 : 1 ≤ p2)
    (h1 : layL ≤ cap) (h2 : bL + layL ≤ cap) (h3 : 3 * wd ≤ cap) (h4 : p2 - 1 ≤ cap)
    (h5 : 3 * wd * (p2 - 1) ≤ cap) (h6 : bL + layL + 3 * wd * (p2 - 1) + 3 * wd * (p2 - 1) ≤ cap)
    (hcap : cap.size ≤ bB)
    (hb : IsTwin body 42 (Pin (E ++ [(layL : ℤ), ((bL + layL : ℕ) : ℤ), ((aPow + h : ℕ) : ℤ),
      (p2 : ℤ), ((3 * wd : ℕ) : ℤ), ((p2 - 1 : ℕ) : ℤ), ((3 * wd * (p2 - 1) : ℕ) : ℤ),
      ((bL + layL + 3 * wd * (p2 - 1) : ℕ) : ℤ),
      ((bL + layL + 3 * wd * (p2 - 1) + 3 * wd * (p2 - 1) : ℕ) : ℤ)]) H)
      (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (pubWrapArA body) 33 (Pin E H) (fun _ _ => out) (fun _ => wB + 10) (fun _ => bB) := by
  have gL : ∀ (l : List ℤ) (j : ℕ), j < E.length → (E ++ l).getD j 0 = E.getD j 0 := by
    intro l j hj; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  have gR : ∀ (l : List ℤ) (j : ℕ), (E ++ l).getD (33 + j) 0 = l.getD j 0 := by
    intro l j; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hLen, Nat.add_sub_cancel_left]
  apply weakC (pre := Pin E H) (v := out)
  · unfold pubWrapArA
    apply bindP (s := (layL : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · exact hLen
    · show Op.app .div (E.getD 32 0) 3 = _; rw [he32]; show ((3 * layL : ℕ) : ℤ) / 3 = _; push_cast; omega
    · exact fit_sz (y := cap) (c := 0) h1
    apply bindP (s := ((bL + layL : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add ((E ++ _).getD 31 0) ((E ++ _).getD (33 + 0) 0) = _
      rw [gL _ 31 (by omega), he31, gR _ 0]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) h2
    apply bindP (s := ((aPow + h : ℕ) : ℤ)) (bV := 0)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add (((E ++ _) ++ _).getD 13 0) (((E ++ _) ++ _).getD 14 0) = _
      simp only [List.append_assoc]; rw [gL _ 13 (by omega), he13, gL _ 14 (by omega), he14]; exact op_add _ _
    · exact fit_addr (fun m hm => (hPow m hm).1)
    apply hgetP (s := (p2 : ℤ))
    · simp [Atom.WS]
    · simp [hLen]
    · intro m hm
      have ev : (av 35).ev (((E ++ [(layL : ℤ)]) ++ [((bL + layL : ℕ) : ℤ)]) ++ [((aPow + h : ℕ) : ℤ)]) = ((aPow + h : ℕ) : ℤ) := by
        show ((((E ++ _) ++ _) ++ _).getD (33 + 2) 0) = _
        simp only [List.append_assoc]; rw [gR _ 2]; rfl
      rw [ev, Int.toNat_natCast]; exact hPow m hm
    apply bindP (s := ((3 * wd : ℕ) : ℤ)) (bV := cap.size)
    · trivial
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul 3 (((((E ++ _) ++ _) ++ _) ++ _).getD 17 0) = _
      simp only [List.append_assoc]; rw [gL _ 17 (by omega), he17]; exact op_mul _ _
    · exact fit_sz (y := cap) (c := 0) h3
    apply bindP (s := ((p2 - 1 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .sub ((((((E ++ _) ++ _) ++ _) ++ _) ++ _).getD (33 + 3) 0) 1 = _
      simp only [List.append_assoc]; rw [gR _ 3]; exact op_sub hp1
    · exact fit_sz (y := cap) (c := 0) h4
    apply bindP (s := ((3 * wd * (p2 - 1) : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul (((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (33 + 4) 0)
        (((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (33 + 5) 0) = _
      simp only [List.append_assoc]; rw [gR _ 4, gR _ 5]; exact op_mul _ _
    · exact fit_sz (y := cap) (c := 0) h5
    apply bindP (s := ((bL + layL + 3 * wd * (p2 - 1) : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add ((((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (33 + 1) 0)
        ((((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (33 + 6) 0) = _
      simp only [List.append_assoc]; rw [gR _ 1, gR _ 6]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((bL + layL + 3 * wd * (p2 - 1) + 3 * wd * (p2 - 1) : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add (((((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (33 + 7) 0)
        (((((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (33 + 6) 0) = _
      simp only [List.append_assoc]; rw [gR _ 7, gR _ 6]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) h6
    exact rePin (by simp [List.append_assoc]) hb
  · exact fun _ _ _ hp => hp
  · rfl
  · omega
  · simp only [max_le_iff]; omega

set_option maxRecDepth 2000 in
set_option maxHeartbeats 400000 in
theorem pubWrap_twin (K : IdxK) (P : PayK) : ∃ (T : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂
    aP aJ aPow nPow : ℕ) (w : ℕ → List ℕ) (p : ℕ → ℕ → List ℕ),
    1 ≤ d → K₁ ≤ nPow → Idx.h d < nPow → K₂ ≤ wa a → Idx.h d ≤ iw a →
    IsTwin T 18 (Pin (pubWrapArgs d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow)
        (PubWrapHeap d a aP aJ aPow nPow w p))
      (fun _ _ => encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
      (fun _ => C * ((d + 1) * (wa a + (K₁ + K₂) + 1) ^ 3))
      (fun _ => (2 * (base + z + o + q₁ + q₂) + C * ((d + 1) * (wa a + (K₁ + K₂) + 1) ^ 3)).size +
        (payCap (wa a) a Q B).size + C) := by
  obtain ⟨T1, C1, h1⟩ := gIdx_twin K
  obtain ⟨T2, C2, h2⟩ := idw_twin K
  obtain ⟨T3, C3, h3⟩ := layer_twin K P
  obtain ⟨Ta, Ca, ha⟩ := GateTwin.affine_twin
  obtain ⟨TB, CB, hB⟩ := pubBody_twin K P
  let CC := 200 * (C1 + C2 + C3 + Ca + CB + 1)
  refine ⟨pubWrapP T1 T2 T3 Ta TB, CC,
    fun d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow nPow w p hd hK₁ hhn hK₂ hhi => ?_⟩
  set h := Idx.h d with hh
  set wd := K₁ + K₂ with hwd
  set Y := (d + 1) * (wa a + wd + 1) ^ 3 with hY
  set cap := 2 * (base + z + o + q₁ + q₂) + CC * Y with hcap
  set fit := cap.size + (payCap (wa a) a Q B).size + CC with hfit
  have hhp : 1 ≤ h := h_pos d hd
  have h2h : 2 ≤ 2 ^ h := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hhp
  have hp2 : 2 ^ h ≤ 2 * (d + 1) := pow_h_le d hd
  obtain ⟨y1, y2, y3, _, _, _, y7, y8, y9, y10, y11⟩ := Y_bounds d a wd h hd hhi hp2
  simp only [← hY] at y1 y2 y3 y7 y8 y9 y10 y11
  have ccY : CC * Y = 200 * (C1 * Y + C2 * Y + C3 * Y + Ca * Y + CB * Y + Y) := by
    dsimp [CC]; ring
  have hCCge : C1 + C2 + C3 + Ca + CB + 10 ≤ CC := by dsimp [CC]; omega
  let gI := Idx.G d a Q base w
  let lay := RecordTerminalBatch.layer a Q B (bL d a Q base w) p (d + 1)
  let lT := tL d a Q B K₁ K₂ base z o w p
  let rT := tR d a Q B K₁ K₂ base z o w p
  let I0 := Idx.idword d a Q base 0
  let I2 := Idx.idword d a Q base 2
  have hI0l : I0.length = h := idword_len d a Q base 0 hhi
  have hI2l : I2.length = h := idword_len d a Q base 2 hhi
  have eG : 3 * gI.length ≤ C1 * (d + 1) * (iw a + 1) ^ 2 := by
    have := outLen (h1 d a Q base 0 w) (xs := [(d : ℤ), (a : ℤ), (Q : ℤ), (base : ℤ), (0 : ℤ)])
      (m := ⟨[], encL (Idx.P d a w)⟩) rfl ⟨rfl, ⟨by simp, fun j hj => by simp⟩⟩
    rwa [encGtL_len] at this
  have hC1Y : C1 * (d + 1) * (iw a + 1) ^ 2 ≤ C1 * Y := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ y1
  have gL : lG d a Q ≤ gI.length := by
    dsimp [gI, Idx.G, lG]; rw [WiredProduct.length]; omega
  let fJ := TermTwin.encWords (d + 1) (fun k => RecordTerminalBatch.flat (wa a) 3 (p k))
  have eL : 3 * lay.length ≤ C3 * ((d + 1) * (wa a + 1) ^ 2) := by
    have := outLen (h3 d a Q B (bL d a Q base w) 0 p) (m := ⟨[], fJ⟩) rfl
      ⟨rfl, ⟨by simp [fJ], fun j hj => by simp [fJ]⟩⟩
    rwa [encGtL_len] at this
  have hC3Y : C3 * ((d + 1) * (wa a + 1) ^ 2) ≤ C3 * Y := Nat.mul_le_mul_left _ y3
  have hr1 : ∀ i < 2 ^ I0.length, (RecordTerminalWriter.row true a d Q B K₁ K₂ (bL d a Q base w) z o i).length = wd :=
    fun i _ => row_len d a Q B K₁ K₂ z o true _ hK₂ i
  have hr2 : ∀ i < 2 ^ I2.length, (RecordTerminalWriter.row false a d Q B K₁ K₂ (bL d a Q base w) z o i).length = wd :=
    fun i _ => row_len d a Q B K₁ K₂ z o false _ hK₂ i
  have htl := emit_len wd I0 (bM d a Q B base w p) _ hr1
  have htr := emit_len wd I2 (bM d a Q B base w p + lT.code.length) _ hr2
  have tlLen : lT.code.length = 3 * wd * (2 ^ h - 1) := by
    have := htl.1; rw [hI0l] at this; exact this
  have trLen : rT.code.length = 3 * wd * (2 ^ h - 1) := by
    have := htr.1; rw [hI2l] at this; exact this
  have tlOut : lT.out = (List.range wd).map fun t => bM d a Q B base w p + 3 * wd * (2 ^ h - 2) + 2 + 3 * t := by
    have := emit_out_ne wd I0 (bM d a Q B base w p) _ (by rw [hI0l]; exact hhp) hr1
    rw [hI0l] at this; exact this
  have trOut : rT.out = (List.range wd).map fun t =>
      bM d a Q B base w p + lT.code.length + 3 * wd * (2 ^ h - 2) + 2 + 3 * t := by
    have := emit_out_ne wd I2 (bM d a Q B base w p + lT.code.length) _ (by rw [hI2l]; exact hhp) hr2
    rw [hI2l] at this; exact this
  have h3wd : 3 * wd * (2 ^ h - 1) ≤ 6 * Y := by
    have a1 : wd * (2 ^ h - 1) ≤ wd * 2 ^ h := Nat.mul_le_mul_left wd (Nat.sub_le _ _)
    have a2 : 3 * wd * (2 ^ h - 1) = 3 * (wd * (2 ^ h - 1)) := by ring
    omega
  have h3wd2 : 3 * wd * (2 ^ h - 2) ≤ 6 * Y := by
    have a1 : 3 * wd * (2 ^ h - 2) ≤ 3 * wd * (2 ^ h - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h2hY : 2 ^ h ≤ 2 * Y := by
    have hdy : d + 1 ≤ Y := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hnP_le : nP d a Q base w ≤ base + C1 * Y := by unfold nP; change base + gI.length ≤ _; omega
  have hbL_le : bL d a Q base w ≤ base + C1 * Y + 1 := by unfold bL; omega
  have hbM_le : bM d a Q B base w p ≤ base + C1 * Y + C3 * Y + 1 := by
    unfold bM; change bL d a Q base w + lay.length ≤ _; omega
  have hbMR_le : bM d a Q B base w p + lT.code.length ≤ base + C1 * Y + C3 * Y + 6 * Y + 1 := by omega
  have hbS_le : bS d a Q B K₁ K₂ base z o w p ≤ base + C1 * Y + C3 * Y + 12 * Y + 1 := by
    unfold bS; change bM d a Q B base w p + lT.code.length + rT.code.length ≤ _; omega
  let E18 := pubWrapArgs d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow
  let H0 := PubWrapHeap d a aP aJ aPow nPow w p
  have hH0 : HM H0 := hm_pubWrapHeap d a aP aJ aPow nPow w p
  let vEn : List ℤ := [(Idx.enable d a Q base : ℤ)]
  let cs : List SelectArray.Candidate := [⟨nP d a Q base w, lT.out⟩, ⟨q₂, rT.out⟩]
  let vC : List ℤ := cs.flatMap GateTwin.encCand
  let vF : List ℤ := encL (List.replicate wd z)
  have hvClen : vC.length = 2 * (wd + 1) := by
    have htl2 : lT.out.length = wd := htl.2
    have htr2 : rT.out.length = wd := htr.2
    dsimp only [vC, cs]
    rw [cand_enc]
    simp only [List.length_append, List.length_singleton, encL, List.length_map, htl2, htr2]
    omega
  have hvFlen : vF.length = wd := by simp [vF, encL]
  let oL := bM d a Q B base w p + 3 * wd * (2 ^ h - 2) + 2
  let oR := bM d a Q B base w p + lT.code.length + 3 * wd * (2 ^ h - 2) + 2
  -- Tail at level 48
  have hbP : ∀ (aEn aI0 aI2 : ℕ),
      let E48 : List ℤ := [(d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), (K₁ : ℤ), (K₂ : ℤ), (base : ℤ), (z : ℤ), (o : ℤ),
        (q₁ : ℤ), (q₂ : ℤ), (aP : ℤ), (aJ : ℤ), (aPow : ℤ), (h : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ),
        (wd : ℤ), (1 : ℤ), ((aEn + 1 : ℕ) : ℤ), (aEn : ℤ), ((Idx.enable d a Q base : ℕ) : ℤ),
        (h : ℤ), ((aI0 + h : ℕ) : ℤ), (aI0 : ℤ), (h : ℤ), ((aI2 + h : ℕ) : ℤ), (aI2 : ℤ),
        ((3 * gI.length : ℕ) : ℤ), (gI.length : ℤ), ((nP d a Q base w : ℕ) : ℤ), ((bL d a Q base w : ℕ) : ℤ),
        ((3 * lay.length : ℕ) : ℤ), (lay.length : ℤ), ((bM d a Q B base w p : ℕ) : ℤ),
        ((aPow + h : ℕ) : ℤ), ((2 ^ h : ℕ) : ℤ), ((3 * wd : ℕ) : ℤ), ((2 ^ h - 1 : ℕ) : ℤ),
        ((lT.code.length : ℕ) : ℤ), ((bM d a Q B base w p + lT.code.length : ℕ) : ℤ),
        ((bS d a Q B K₁ K₂ base z o w p : ℕ) : ℤ), ((2 ^ h - 2 : ℕ) : ℤ),
        ((3 * wd * (2 ^ h - 2) : ℕ) : ℤ), ((bM d a Q B base w p + 3 * wd * (2 ^ h - 2) : ℕ) : ℤ),
        (oL : ℤ), ((bM d a Q B base w p + lT.code.length + 3 * wd * (2 ^ h - 2) : ℕ) : ℤ), (oR : ℤ)]
      let H3 : Mem → Prop := fun m => ((H0 m ∧ HeapAt m aEn vEn) ∧ HeapAt m aI0 (encL I0)) ∧ HeapAt m aI2 (encL I2)
      IsTwin (pubWrapTailP Ta TB) 48 (Pin E48 H3)
        (fun _ _ => encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
        (fun _ => (3 * Ca + CB + 60) * Y) (fun _ => fit) := by
    intro aEn aI0 aI2 E48 H3
    have hH3 : HM H3 := ((hH0.and aEn vEn).and aI0 (encL I0)).and aI2 (encL I2)
    have hCand : IsTwin (pubCandP Ta) 48 (Pin E48 H3) (fun _ _ => vC)
        (fun _ => 4 + 2 * (Ca * (wd + 1))) (fun _ => fit) := by
      have c1 := outsP (E := E48) (H := H3) (k := 48) [av 30] (by simp [Atom.WS])
      have c2 : IsTwin (Ta.call 3 48 [av 45, al 3, av 17]) 48 (Pin E48 H3)
          (fun _ _ => encL lT.out) (fun _ => Ca * (wd + 1)) (fun _ => max ((oL + 3 * wd).size + Ca) 3) :=
        weakC (callP (pinEq (H := fun _ => True) (ha oL 3 wd)) [av 45, al 3, av 17] rfl (by simp [Atom.WS])
          (fun _ _ => ⟨rfl, trivial⟩))
          (fun _ _ _ hp => hp) (by rw [tlOut]) le_rfl
          (by have hlm : TW5.argsLmax [av 45, al 3, av 17] = 3 := by decide
              rw [hlm])
      have c3 := outsP (E := E48) (H := H3) (k := 48) [av 10] (by simp [Atom.WS])
      have c4 : IsTwin (Ta.call 3 48 [av 47, al 3, av 17]) 48 (Pin E48 H3)
          (fun _ _ => encL rT.out) (fun _ => Ca * (wd + 1)) (fun _ => max ((oR + 3 * wd).size + Ca) 3) :=
        weakC (callP (pinEq (H := fun _ => True) (ha oR 3 wd)) [av 47, al 3, av 17] rfl (by simp [Atom.WS])
          (fun _ _ => ⟨rfl, trivial⟩))
          (fun _ _ _ hp => hp) (by rw [trOut]) le_rfl
          (by have hlm : TW5.argsLmax [av 47, al 3, av 17] = 3 := by decide
              rw [hlm])
      have hseq := seqC (hH3.pin E48) c1 (seqC (hH3.pin E48) c2 (seqC (hH3.pin E48) c3 c4))
      refine weakC hseq (fun _ _ _ hp => hp) ?_ (by simp only [List.length_singleton]; omega) ?_
      · show [((nP d a Q base w : ℕ) : ℤ)] ++ (encL lT.out ++ ([(q₂ : ℤ)] ++ encL rT.out)) = vC
        rw [← cand_enc]
      · have s1 : (oL + 3 * wd).size ≤ cap.size := Nat.size_le_size (by dsimp [oL]; rw [hcap, ccY]; omega)
        have s2 : (oR + 3 * wd).size ≤ cap.size := Nat.size_le_size (by dsimp [oR]; rw [hcap, ccY]; omega)
        have hl1 : TW5.argsLmax [av 30] = 0 := by simp [TW5.argsLmax, Atom.lmax]
        have hl3 : TW5.argsLmax [av 10] = 0 := by simp [TW5.argsLmax, Atom.lmax]
        rw [hl1, hl3, hfit]; simp only [max_le_iff]; omega
    have hAfterC : ∀ aC : ℕ, IsTwin (matP 51 (shiftP (Ta.call 3 51 [av 7, al 0, av 17]) 51 1) <|
        TB.call 27 54 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9, av 10, av 11, av 12, av 13,
          av 14, av 15, av 16, av 17, av 21, av 24, av 27, av 31, av 34, av 40, av 41, av 50, av 53])
        51 (Pin (E48 ++ [(vC.length : ℤ), ((aC + vC.length : ℕ) : ℤ), (aC : ℤ)]) (fun m => H3 m ∧ HeapAt m aC vC))
        (fun _ _ => encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
        (fun _ => Ca * (wd + 1) + 7 * wd + CB * Y + 10) (fun _ => fit) := by
      intro aC
      let E51 := E48 ++ [(vC.length : ℤ), ((aC + vC.length : ℕ) : ℤ), (aC : ℤ)]
      let H4 := fun m => H3 m ∧ HeapAt m aC vC
      have hH4 : HM H4 := hH3.and aC vC
      have hFb : IsTwin (Ta.call 3 51 [av 7, al 0, av 17]) 51 (Pin E51 H4) (fun _ _ => vF)
          (fun _ => Ca * (wd + 1)) (fun _ => fit) := by
        refine weakC (callP (pinEq (H := fun _ => True) (ha z 0 wd)) [av 7, al 0, av 17] rfl (by simp [Atom.WS])
          (fun _ _ => ⟨rfl, trivial⟩))
          (fun _ _ _ hp => hp) (by simp [vF]) le_rfl ?_
        have sz : (z + 0 * wd).size ≤ cap.size := Nat.size_le_size (by rw [hcap]; omega)
        have hlm : TW5.argsLmax [av 7, al 0, av 17] = 0 := by decide
        rw [hlm, hfit]; simp only [max_le_iff]; omega
      have hBcall : ∀ aF : ℕ, IsTwin (TB.call 27 54 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9,
            av 10, av 11, av 12, av 13, av 14, av 15, av 16, av 17, av 21, av 24, av 27, av 31, av 34, av 40,
            av 41, av 50, av 53])
          54 (Pin (E51 ++ [(vF.length : ℤ), ((aF + vF.length : ℕ) : ℤ), (aF : ℤ)]) (fun m => H4 m ∧ HeapAt m aF vF))
          (fun _ _ => encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
          (fun _ => CB * Y) (fun _ => fit) := by
        intro aF
        have hbt := hB d a Q B K₁ K₂ base z o q₁ q₂ aP aJ aPow nPow aI0 aI2 aC aF w p hd hK₁ hhn hK₂ hhi
        refine weakC (callP hbt [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9,
            av 10, av 11, av 12, av 13, av 14, av 15, av 16, av 17, av 21, av 24, av 27, av 31, av 34, av 40,
            av 41, av 50, av 53] rfl (by simp [Atom.WS]) (fun m hm => ?_))
          (fun _ _ _ hp => hp) rfl le_rfl ?_
        · exact ⟨rfl, hm.1.1.1.1.1.1, hm.1.1.1.1.1.2.1, hm.1.1.1.1.1.2.2, hm.1.1.1.2, hm.1.1.2, hm.1.2, hm.2⟩
        · have sB : (2 * (base + z + o + q₁ + q₂) + CB * Y).size ≤ cap.size :=
            Nat.size_le_size (by rw [hcap, ccY]; omega)
          have hlm : TW5.argsLmax [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9,
            av 10, av 11, av 12, av 13, av 14, av 15, av 16, av 17, av 21, av 24, av 27, av 31, av 34, av 40,
            av 41, av 50, av 53] = 0 := by decide
          rw [hlm, hfit, ← hwd, ← hY]; simp only [max_le_iff]; omega
      have hlet := letP hH4 hFb hBcall
      exact weakC hlet (fun _ _ _ hp => hp) rfl (by rw [hvFlen]) (by simp)
    have hletC := letP hH3 hCand hAfterC
    refine weakC hletC (fun _ _ _ hp => hp) rfl ?_ (by simp)
    have hCaY : Ca * (wd + 1) ≤ Ca * Y := Nat.mul_le_mul_left Ca y8
    have e : (3 * Ca + CB + 60) * Y = 3 * (Ca * Y) + CB * Y + 60 * Y := by ring
    rw [hvClen, e]; omega
  -- Counts + arithmetic from level 28
  have hMid : ∀ (aEn aI0 aI2 : ℕ),
      let E28 : List ℤ := [(d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), (K₁ : ℤ), (K₂ : ℤ), (base : ℤ), (z : ℤ), (o : ℤ),
        (q₁ : ℤ), (q₂ : ℤ), (aP : ℤ), (aJ : ℤ), (aPow : ℤ), (h : ℤ), ((2 ^ a : ℕ) : ℤ), ((2 ^ (5 * a) : ℕ) : ℤ),
        (wd : ℤ), (1 : ℤ), ((aEn + 1 : ℕ) : ℤ), (aEn : ℤ), ((Idx.enable d a Q base : ℕ) : ℤ),
        (h : ℤ), ((aI0 + h : ℕ) : ℤ), (aI0 : ℤ), (h : ℤ), ((aI2 + h : ℕ) : ℤ), (aI2 : ℤ)]
      let H3 : Mem → Prop := fun m => ((H0 m ∧ HeapAt m aEn vEn) ∧ HeapAt m aI0 (encL I0)) ∧ HeapAt m aI2 (encL I2)
      IsTwin (pubWrapCntP T1 T3 (pubWrapArA (pubWrapArB (pubWrapTailP Ta TB))))
        28 (Pin E28 H3)
        (fun _ _ => encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
        (fun _ => (C1 + C3 + 3 * Ca + CB + 90) * Y) (fun _ => fit) := by
    intro aEn aI0 aI2 E28 H3
    have hH3 : HM H3 := ((hH0.and aEn vEn).and aI0 (encL I0)).and aI2 (encL I2)
    have hc1 : IsTwin (T1.call 5 28 [av 0, av 1, av 2, av 6, av 11]) 28
        (Pin E28 H3) (fun _ _ => encGtL gI) (fun _ => C1 * (d + 1) * (iw a + 1) ^ 2) (fun _ => fit) := by
      have hcall := callP (k := 28) (E := E28) (H := H3) (h1 d a Q base aP w) [av 0, av 1, av 2, av 6, av 11] rfl
        (by simp [Atom.WS]) (fun m hm => ⟨rfl, hm.1.1.1.1⟩)
      refine weakC hcall (fun _ _ _ hp => hp) rfl le_rfl ?_
      have s1 : (base + (d + 3) * iw a + lG d a Q).size ≤ cap.size :=
        Nat.size_le_size (by rw [hcap, ccY]; omega)
      have hlm : TW5.argsLmax [av 0, av 1, av 2, av 6, av 11] = 0 := by decide
      rw [hlm, hfit]; simp only [max_le_iff]; omega
    let E32 := E28 ++ [((3 * gI.length : ℕ) : ℤ), (gI.length : ℤ), ((nP d a Q base w : ℕ) : ℤ),
      ((bL d a Q base w : ℕ) : ℤ)]
    have hc3 : IsTwin (T3.call 8 32 [av 0, av 1, av 2, av 3, av 15, av 16, av 31, av 12]) 32
        (Pin E32 H3) (fun _ _ => encGtL lay) (fun _ => C3 * ((d + 1) * (wa a + 1) ^ 2)) (fun _ => fit) := by
      have hcall := callP (k := 32) (E := E32) (H := H3) (h3 d a Q B (bL d a Q base w) aJ p)
        [av 0, av 1, av 2, av 3, av 15, av 16, av 31, av 12] rfl (by simp [Atom.WS])
        (fun m hm => ⟨rfl, hm.1.1.1.2.1⟩)
      refine weakC hcall (fun _ _ _ hp => hp) rfl le_rfl ?_
      have s3 : (bL d a Q base w + C3 * ((d + 1) * (wa a + 1) ^ 2)).size ≤ cap.size :=
        Nat.size_le_size (by rw [hcap, ccY]; omega)
      have hlm : TW5.argsLmax [av 0, av 1, av 2, av 3, av 15, av 16, av 31, av 12] = 0 := by decide
      rw [hlm, hfit]; simp only [max_le_iff]; omega
    have hArB := arB_twin (bM := bM d a Q B base w p) (bMR := bM d a Q B base w p + lT.code.length)
      (wd := wd) (p2 := 2 ^ h) (cap := cap) (bB := fit)
      (E := E32 ++ [((3 * lay.length : ℕ) : ℤ)] ++ [(lay.length : ℤ), ((bM d a Q B base w p : ℕ) : ℤ),
        ((aPow + h : ℕ) : ℤ), ((2 ^ h : ℕ) : ℤ), ((3 * wd : ℕ) : ℤ), ((2 ^ h - 1 : ℕ) : ℤ),
        ((3 * wd * (2 ^ h - 1) : ℕ) : ℤ), ((bM d a Q B base w p + 3 * wd * (2 ^ h - 1) : ℕ) : ℤ),
        ((bM d a Q B base w p + 3 * wd * (2 ^ h - 1) + 3 * wd * (2 ^ h - 1) : ℕ) : ℤ)])
      (H := H3) rfl rfl rfl rfl (by show ((bM d a Q B base w p + 3 * wd * (2 ^ h - 1) : ℕ) : ℤ) = _; rw [tlLen])
      h2h (by rw [hcap, ccY]; omega) (by rw [hcap, ccY]; omega) (by rw [hcap, ccY]; omega)
      (by rw [hcap, ccY]; omega) (by rw [hfit]; omega)
      (rePin (by
        have hS : bM d a Q B base w p + 3 * wd * (2 ^ h - 1) + 3 * wd * (2 ^ h - 1) = bS d a Q B K₁ K₂ base z o w p := by
          unfold bS; rw [tlLen, trLen]
        rw [hS, ← tlLen]
        rfl) (hbP aEn aI0 aI2))
    have hArA : IsTwin (pubWrapArA (pubWrapArB (pubWrapTailP Ta TB))) 33
        (Pin (E32 ++ [((encGtL lay).length : ℤ)]) H3)
        (fun _ _ => encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
        (fun _ => (3 * Ca + CB + 60) * Y + 6 + 10) (fun _ => fit) := by
      rw [encGtL_len lay]
      exact arA_twin (aPow := aPow) (h := h) (wd := wd) (bL := bL d a Q base w) (layL := lay.length)
        (p2 := 2 ^ h) (cap := cap) (bB := fit) (E := E32 ++ [((3 * lay.length : ℕ) : ℤ)]) (H := H3)
        rfl rfl rfl rfl rfl rfl
        (fun m hm => by
          have hgt := hget_encL hm.1.1.1.2.2 (j := h) (by simp; omega)
          rw [pow_getD' hhn, Int.toNat_natCast] at hgt
          exact hgt)
        (by omega) (by rw [hcap, ccY]; omega) (by rw [hcap, ccY]; omega) (by rw [hcap, ccY]; omega)
        (by rw [hcap, ccY]; omega) (by rw [hcap, ccY]; omega) (by rw [hcap, ccY]; omega)
        (by rw [hfit]; omega) hArB
    have hcnt3 := countShiftP hH3 (by simp [E32, E28]) hc3 hArA
    have h29 : IsTwin (.bind .div (av 28) (al 3) <| .bind .add (av 6) (av 29) <| .bind .add (av 30) (al 1) <|
          .count (shiftP (T3.call 8 32 [av 0, av 1, av 2, av 3, av 15, av 16, av 31, av 12]) 32 1) <|
          pubWrapArA (pubWrapArB (pubWrapTailP Ta TB)))
        29 (Pin (E28 ++ [((encGtL gI).length : ℤ)]) H3)
        (fun _ _ => encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
        (fun _ => 4 + C3 * ((d + 1) * (wa a + 1) ^ 2) + ((3 * Ca + CB + 60) * Y + 16) + 3) (fun _ => fit) := by
      rw [encGtL_len gI]
      apply weakC (pre := Pin (E28 ++ [((3 * gI.length : ℕ) : ℤ)]) H3)
        (v := encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
      · apply bindP (s := (gI.length : ℤ)) (bV := cap.size)
        · simp [Atom.WS]
        · trivial
        · rfl
        · show ((3 * gI.length : ℕ) : ℤ) / 3 = _; push_cast; omega
        · exact fit_sz (y := cap) (c := 0) (by rw [hcap, ccY]; omega)
        apply bindP (s := ((nP d a Q base w : ℕ) : ℤ)) (bV := cap.size)
        · simp [Atom.WS]
        · simp [Atom.WS]
        · rfl
        · exact op_add base gI.length
        · exact fit_sz (y := cap) (c := 0) (by rw [hcap, ccY]; omega)
        apply bindP (s := ((bL d a Q base w : ℕ) : ℤ)) (bV := cap.size)
        · simp [Atom.WS]
        · trivial
        · rfl
        · exact op_add (nP d a Q base w) 1
        · exact fit_sz (y := cap) (c := 0) (by rw [hcap, ccY]; omega)
        exact rePin (by simp [E32, List.append_assoc]) hcnt3
      · exact fun _ _ _ hp => hp
      · rfl
      · omega
      · simp only [max_le_iff]; rw [hfit]; omega
    have hcnt1 := countShiftP hH3 (by simp [E28]) hc1 h29
    refine weakC hcnt1 (fun _ _ _ hp => hp) rfl ?_ (by simp)
    have e : (C1 + C3 + 3 * Ca + CB + 90) * Y = C1 * Y + C3 * Y + (3 * Ca + CB + 60) * Y + 30 * Y := by ring
    rw [e]; omega
  -- Levels 18..28: enable, aI0, aI2
  have hIdw : ∀ (k : ℕ) (E : List ℤ) (H : Mem → Prop)
      (hval : ℕ) (j : ℕ) (hj : j < 3) (args : List Atom) (hal : args.length = 6)
      (hws : ∀ x ∈ args, x.WS k) (hlm : TW5.argsLmax args ≤ 2)
      (haE : argVals E args = [(d : ℤ), (a : ℤ), (Q : ℤ), (base : ℤ), (hval : ℤ), (j : ℤ)])
      (hhle : hval + 1 ≤ Y),
      IsTwin (T2.call 6 k args) k (Pin E H)
        (fun _ _ => encL ((Idx.refs d a Q base j).take hval))
        (fun _ => 2 * C2 * Y) (fun _ => fit) := by
    intro k E H hval j hj args hal hws hlm haE hhle
    refine weakC (callP (pinEq (H := fun _ => True) (h2 d a Q base hval j hj)) args hal hws (fun _ _ => ⟨haE, trivial⟩))
      (fun _ _ _ hp => hp) rfl ?_ ?_
    · have h1 := Nat.mul_le_mul_left C2 y2
      have h2' := Nat.mul_le_mul_left C2 hhle
      have h2C : 2 * C2 * Y = C2 * Y + C2 * Y := by ring
      omega
    · have s2 : (base + C2 * ((d + 1) * (iw a + 1) ^ 3)).size ≤ cap.size :=
        Nat.size_le_size (by have := Nat.mul_le_mul_left C2 y2; rw [hcap, ccY]; omega)
      simp only [max_le_iff]; rw [hfit]; omega
  have hL25 : ∀ (aEn aI0 : ℕ),
      let E25 : List ℤ := E18 ++ [(1 : ℤ), ((aEn + 1 : ℕ) : ℤ), (aEn : ℤ), ((Idx.enable d a Q base : ℕ) : ℤ),
        (h : ℤ), ((aI0 + h : ℕ) : ℤ), (aI0 : ℤ)]
      let H2 : Mem → Prop := fun m => (H0 m ∧ HeapAt m aEn vEn) ∧ HeapAt m aI0 (encL I0)
      IsTwin (matP 25 (shiftP (T2.call 6 25 [av 0, av 1, av 2, av 6, av 14, al 2]) 25 1) <|
          pubWrapCntP T1 T3 (pubWrapArA (pubWrapArB (pubWrapTailP Ta TB))))
        25 (Pin E25 H2)
        (fun _ _ => encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
        (fun _ => 2 * C2 * Y + 7 * h + (C1 + C3 + 3 * Ca + CB + 90) * Y + 10) (fun _ => fit) := by
    intro aEn aI0 E25 H2
    have hH2 : HM H2 := (hH0.and aEn vEn).and aI0 (encL I0)
    have ht2 := hIdw 25 E25 H2 h 2 (by decide) [av 0, av 1, av 2, av 6, av 14, al 2] rfl
      (by simp [Atom.WS]) (by decide) rfl y7
    have hl2 : (encL (List.take h (Idx.refs d a Q base 2))).length = h := by
      have : List.take h (Idx.refs d a Q base 2) = I2 := rfl
      rw [this]; simp [encL, hI2l]
    have hlet := letP hH2 ht2 (fun aI2 =>
      rePin (by rw [hl2]; rfl) (hMid aEn aI0 aI2))
    exact weakC hlet (fun _ _ _ hp => hp) rfl (by rw [hl2]) (by simp)
  have hL22 : ∀ (aEn : ℕ),
      let E22 : List ℤ := E18 ++ [(1 : ℤ), ((aEn + 1 : ℕ) : ℤ), (aEn : ℤ), ((Idx.enable d a Q base : ℕ) : ℤ)]
      let H1 : Mem → Prop := fun m => H0 m ∧ HeapAt m aEn vEn
      IsTwin (matP 22 (shiftP (T2.call 6 22 [av 0, av 1, av 2, av 6, av 14, al 0]) 22 1) <|
          matP 25 (shiftP (T2.call 6 25 [av 0, av 1, av 2, av 6, av 14, al 2]) 25 1) <|
          pubWrapCntP T1 T3 (pubWrapArA (pubWrapArB (pubWrapTailP Ta TB))))
        22 (Pin E22 H1)
        (fun _ _ => encGtL (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code)
        (fun _ => 2 * C2 * Y + 7 * h + (2 * C2 * Y + 7 * h + (C1 + C3 + 3 * Ca + CB + 90) * Y + 10) + 10) (fun _ => fit) := by
    intro aEn E22 H1
    have hH1 : HM H1 := hH0.and aEn vEn
    have ht0 := hIdw 22 E22 H1 h 0 (by decide) [av 0, av 1, av 2, av 6, av 14, al 0] rfl
      (by simp [Atom.WS]) (by decide) rfl y7
    have hl0 : (encL (List.take h (Idx.refs d a Q base 0))).length = h := by
      have : List.take h (Idx.refs d a Q base 0) = I0 := rfl
      rw [this]; simp [encL, hI0l]
    have hlet := letP hH1 ht0 (fun aI0 =>
      rePin (by rw [hl0]; rfl) (hL25 aEn aI0))
    exact weakC hlet (fun _ _ _ hp => hp) rfl (by rw [hl0]) (by simp)
  have h1leY : 1 + 1 ≤ Y := by
    have hwa2 : 2 ≤ wa a + wd + 1 := by unfold wa; omega
    have hcub : 2 ≤ (wa a + wd + 1) ^ 3 := le_trans hwa2 (Nat.le_self_pow (by norm_num) _)
    have hd1 : 1 ≤ d + 1 := by omega
    rw [hY]; exact le_trans hcub (Nat.le_mul_of_pos_left _ hd1)
  have htEn : IsTwin (T2.call 6 18 [av 0, av 1, av 2, av 6, al 1, al 1]) 18 (Pin E18 H0)
      (fun _ _ => vEn) (fun _ => 2 * C2 * Y) (fun _ => fit) := by
    have h := hIdw 18 E18 H0 1 1 (by decide) [av 0, av 1, av 2, av 6, al 1, al 1] rfl
      (by simp [Atom.WS]) (by decide) rfl h1leY
    exact weakC h (fun _ _ _ hp => hp) (by rw [enable_take]; rfl) le_rfl le_rfl
  have hTop := letP hH0 htEn (fun aEn =>
    hgetP (E := E18 ++ [(vEn.length : ℤ), ((aEn + vEn.length : ℕ) : ℤ), (aEn : ℤ)])
      (H := fun m => H0 m ∧ HeapAt m aEn vEn)
      (av 20) (by dsimp [E18, pubWrapArgs]; simp [Atom.WS]) rfl (s := ((Idx.enable d a Q base : ℕ) : ℤ))
      (fun m hm => by
        have hgt := hget_encL (X := [Idx.enable d a Q base]) (a := aEn) hm.2 (j := 0) (by simp)
        simpa [vEn, encL, Atom.ev, E18, pubWrapArgs] using hgt)
      (rePin rfl (hL22 aEn)))
  refine weakC hTop (fun _ _ _ hp => hp) rfl ?_ (by simp)
  have hvEnl : vEn.length = 1 := rfl
  rw [hvEnl, ccY]
  have e : (C1 + C3 + 3 * Ca + CB + 90) * Y = C1 * Y + C3 * Y + 3 * (Ca * Y) + CB * Y + 90 * Y := by ring
  have e2 : 2 * C2 * Y = 2 * (C2 * Y) := by ring
  rw [e, e2]; omega


end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis
