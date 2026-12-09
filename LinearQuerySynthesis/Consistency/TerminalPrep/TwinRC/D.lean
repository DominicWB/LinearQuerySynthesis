import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Ben
set_option autoImplicit false

/-!
The statements of `Iface` part (d), proved: `lower_twin`, `fwd_twin`,
`fwdRev_twin`, `copy_twin`, `swaps_twin`, `bennett_twin`, `perm_twin`, `phase_twin`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC

@[simp] theorem ws_L {d : ℕ} {z : ℤ} : (L z).WS d := trivial

theorem lit_of_le {Z : ℕ} (hZ : 3 ≤ Z) {z : ℤ} (hz : z.natAbs ≤ 7) : (L z).Lit Z :=
  lt_of_le_of_lt hz (lt_of_lt_of_le (by norm_num) (two_le_pow hZ))

/-! ### Programs -/


/-- `bennett_twin`'s program over `[k, aP, aG, len, aL, lenL]`. -/
def bennettG : LProg := .bind .add (V 4) (L 1) (benG.call 8 7 [V 0, V 1, V 2, V 3, V 4, V 6, L 2, V 5])

/-- `perm_twin`'s program over `[m, aIn, aOut, kF, aPF, aGF, lenF, aOF, kI, aPI, aGI, lenI, aOI]`. -/
def permG : LProg :=
  .seq (benG.call 8 13 [V 3, V 4, V 5, V 6, V 7, V 2, L 1, V 0])
    (.seq (benG.call 8 13 [V 8, V 9, V 10, V 11, V 12, V 1, L 1, V 0])
      ((pairP .sw).call 5 13 [L 0, V 1, V 2, L 1, V 0]))

/-- One copy `CNOT (pos o) a` over `[k, aP, aG, len, o, a]`. -/
def cpOne : LProg := .bind .add (V 1) (V 4) (.hget (V 6) (emit (tCX (V 7) (V 5))))

/-- `zW a` over `[k, aP, aG, len, o, a]`. -/
def zOne : LProg := emit (tT (V 5) ++ tT (V 5) ++ tT (V 5) ++ tT (V 5))

/-- One Bennett block of the phase oracle. -/
def phB : LProg :=
  .seq ((fwdP false).call 4 6 [V 0, V 1, V 2, V 3]) (.seq cpOne ((fwdP true).call 4 6 [V 0, V 1, V 2, V 3]))

/-- `phase_twin`'s program over `[k, aP, aG, len, o, a]`. -/
def phaseG : LProg := .seq phB (.seq zOne phB)

/-! ### (d) -/


/-- **(d) Bennett's construction** `bennett pos k gs l`, lowered. -/
theorem bennett_twin : ∃ (T : LProg) (C : ℕ), ∀ (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt)
    (l : List (ℕ × ℕ)) (aP aG aL : ℕ),
    IsTwin T 6 (fun xs m => xs = [(k : ℤ), (aP : ℤ), (aG : ℤ), (gs.length : ℤ), (aL : ℤ),
        (l.length : ℤ)] ∧ HeapAt m aP (tbl N pos) ∧ HeapAt m aG (encGtL gs) ∧ HeapAt m aL (encPr l) ∧
        WF k gs ∧ k + gs.length ≤ N ∧ ∀ o ∈ l, o.1 < N)
      (fun _ _ => encC (RCirc.lower (bennett pos k gs l)))
      (fun _ => C * (gs.length + l.length + 1)) (fun _ => C) := by
  refine ⟨bennettG, 437, fun pos N k gs l aP aG aL => ?_⟩
  have h := (benTw pos N k gs l aP aG aL (aL + 1) 2).callT (d := 7)
    (args := [V 0, V 1, V 2, V 3, V 4, V 6, L 2, V 5]) rfl (by simp [ws_V])
    (fun ys m => ys = [(k : ℤ), (aP : ℤ), (aG : ℤ), (gs.length : ℤ), (aL : ℤ), (l.length : ℤ), (aL : ℤ) + 1] ∧
      HeapAt m aP (tbl N pos) ∧ HeapAt m aG (encGtL gs) ∧ HeapAt m aL (encPr l) ∧
      WF k gs ∧ k + gs.length ≤ N ∧ ∀ o ∈ l, o.1 < N)
    (by
      rintro ys m - ⟨rfl, hP, hG, hL, hw, hN, hq⟩
      exact ⟨by simp [argVals], hP, hG, hw, hN, pairsAt_encPr hL, hq⟩)
    (fun _ => 436 * (gs.length + l.length + 1)) (fun _ => 3) (fun _ _ _ _ => le_refl _)
    (fun Z _ _ _ _ hB => ⟨hB, by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact lit_V | exact lit_of_le hB (by decide)⟩)
  refine (h.bind .add (ws_V (by norm_num)) ws_L
    (fun xs m _ hp => ⟨by rw [hp.1]; simp [Op.app], hp.2⟩) (fun _ => 437 * (gs.length + l.length + 1))
    (fun _ => 437) (fun _ _ _ _ => by omega) ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  rintro Z xs m - ⟨rfl, -, -, hL, -⟩ hB - hM - h2
  refine ⟨?_, by omega⟩
  have := hL.1
  simp [Op.app]
  omega

/-- **(d) The permutation circuit** `permRC inW outW posF kF gsF oF posI kI gsI oI`, lowered. -/
theorem perm_twin : ∃ (T : LProg) (C : ℕ), ∀ (mw : ℕ) (inW outW : Fin mw ↪ ℕ) (posF : ℕ → ℕ)
    (NF kF : ℕ) (gsF : List Gt) (oF : Fin mw → ℕ) (posI : ℕ → ℕ) (NI kI : ℕ) (gsI : List Gt)
    (oI : Fin mw → ℕ) (aIn aOut aPF aGF aOF aPI aGI aOI : ℕ),
    IsTwin T 13 (fun xs m => xs = [(mw : ℤ), (aIn : ℤ), (aOut : ℤ), (kF : ℤ), (aPF : ℤ), (aGF : ℤ),
        (gsF.length : ℤ), (aOF : ℤ), (kI : ℤ), (aPI : ℤ), (aGI : ℤ), (gsI.length : ℤ), (aOI : ℤ)] ∧
        HeapAt m aIn (encL (List.ofFn fun j => inW j)) ∧ HeapAt m aOut (encL (List.ofFn fun j => outW j)) ∧
        HeapAt m aPF (tbl NF posF) ∧ HeapAt m aGF (encGtL gsF) ∧ HeapAt m aOF (encL (List.ofFn oF)) ∧
        HeapAt m aPI (tbl NI posI) ∧ HeapAt m aGI (encGtL gsI) ∧ HeapAt m aOI (encL (List.ofFn oI)) ∧
        WF kF gsF ∧ kF + gsF.length ≤ NF ∧ (∀ j, oF j < NF) ∧
        WF kI gsI ∧ kI + gsI.length ≤ NI ∧ (∀ j, oI j < NI))
      (fun _ _ => encC (RCirc.lower (permRC inW outW posF kF gsF oF posI kI gsI oI)))
      (fun _ => C * (gsF.length + gsI.length + mw + 1)) (fun _ => C) := by
  refine ⟨permG, 900, fun mw inW outW posF NF kF gsF oF posI NI kI gsI oI aIn aOut aPF aGF aOF aPI aGI aOI => ?_⟩
  set pre : List ℤ → Mem → Prop := fun xs m => xs = [(mw : ℤ), (aIn : ℤ), (aOut : ℤ), (kF : ℤ), (aPF : ℤ),
      (aGF : ℤ), (gsF.length : ℤ), (aOF : ℤ), (kI : ℤ), (aPI : ℤ), (aGI : ℤ), (gsI.length : ℤ), (aOI : ℤ)] ∧
      HeapAt m aIn (encL (List.ofFn fun j => inW j)) ∧ HeapAt m aOut (encL (List.ofFn fun j => outW j)) ∧
      HeapAt m aPF (tbl NF posF) ∧ HeapAt m aGF (encGtL gsF) ∧ HeapAt m aOF (encL (List.ofFn oF)) ∧
      HeapAt m aPI (tbl NI posI) ∧ HeapAt m aGI (encGtL gsI) ∧ HeapAt m aOI (encL (List.ofFn oI)) ∧
      WF kF gsF ∧ kF + gsF.length ≤ NF ∧ (∀ j, oF j < NF) ∧
      WF kI gsI ∧ kI + gsI.length ≤ NI ∧ (∀ j, oI j < NI) with hpre
  have keep : ∀ (P : LProg) xs m, pre xs m → pre xs (P.run xs m) := by
    rintro P xs m ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h0, HeapAt.run h1 _ _, HeapAt.run h2 _ _, HeapAt.run h3 _ _, HeapAt.run h4 _ _, HeapAt.run h5 _ _,
      HeapAt.run h6 _ _, HeapAt.run h7 _ _, HeapAt.run h8 _ _, h9⟩
  have litA : ∀ (Z : ℕ), 3 ≤ Z → ∀ (args : List Atom), (∀ x ∈ args, x = L 0 ∨ x = L 1 ∨ ∃ i, x = V i) →
      ∀ x ∈ args, x.Lit Z := by
    intro Z hZ args h x hx
    rcases h x hx with rfl | rfl | ⟨i, rfl⟩
    · exact lit_of_le hZ (by decide)
    · exact lit_of_le hZ (by decide)
    · exact lit_V
  have hF := (benTw posF NF kF gsF (List.ofFn fun j => (oF j, outW j)) aPF aGF aOF aOut 1).callT (d := 13)
    (args := [V 3, V 4, V 5, V 6, V 7, V 2, L 1, V 0]) rfl (by simp [ws_V]) pre
    (by
      rintro ys m - ⟨rfl, hIn, hOut, hPF, hGF, hOF, -, -, -, hwF, hNF, hoF, -⟩
      refine ⟨by simp [argVals], hPF, hGF, hwF, hNF, pairsAt_ofFn hOF hOut, ?_⟩
      intro q hq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
      exact hoF j)
    (fun _ => 436 * (gsF.length + mw + 1)) (fun _ => 3) (fun _ _ _ _ => by simp)
    (fun Z _ _ _ _ hB => ⟨hB, litA Z hB _ (by simp)⟩)
  have hI := (benTw posI NI kI gsI (List.ofFn fun j => (oI j, inW j)) aPI aGI aOI aIn 1).callT (d := 13)
    (args := [V 8, V 9, V 10, V 11, V 12, V 1, L 1, V 0]) rfl (by simp [ws_V]) pre
    (by
      rintro ys m - ⟨rfl, hIn, hOut, -, -, -, hPI, hGI, hOI, -, -, -, hwI, hNI, hoI⟩
      refine ⟨by simp [argVals], hPI, hGI, hwI, hNI, pairsAt_ofFn hOI hIn, ?_⟩
      intro q hq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
      exact hoI j)
    (fun _ => 436 * (gsI.length + mw + 1)) (fun _ => 3) (fun _ _ _ _ => by simp)
    (fun Z _ _ _ _ hB => ⟨hB, litA Z hB _ (by simp)⟩)
  have hS := (pairTw .sw id 0 (List.ofFn fun j => (inW j, outW j)) 0 aIn aOut 1).callT (d := 13)
    (args := [L 0, V 1, V 2, L 1, V 0]) rfl (by simp [ws_V]) pre
    (by
      rintro ys m - ⟨rfl, hIn, hOut, -⟩
      exact ⟨by simp [argVals], pairsAt_ofFn hIn hOut, fun h => absurd h (by decide)⟩)
    (fun _ => 28 * (mw + 1)) (fun _ => 3) (fun _ _ _ _ => by simp)
    (fun Z _ _ _ _ hB => ⟨hB, litA Z hB _ (by simp)⟩)
  refine (hF.seq (hI.seq hS (fun xs m _ h => keep _ xs m h)) (fun xs m _ h => keep _ xs m h)).mono
    (fun _ _ _ h => h) ?_ (fun _ => by ring_nf; omega) (fun _ => by norm_num)
  intro xs m _ _
  simp only [permRC, lower_append, encC_append, encC_swaps _ id, List.append_assoc]

theorem cpOneTw (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (o a aP aG : ℕ) :
    IsTwin cpOne 6 (fun xs m => xs = [(k : ℤ), (aP : ℤ), (aG : ℤ), (gs.length : ℤ), (o : ℤ), (a : ℤ)] ∧
        HeapAt m aP (tbl N pos) ∧ o < N)
      (fun _ _ => encC [EG.CNOT (pos o) a]) (fun _ => 9) (fun _ => 3) := by
  have rd : ∀ m : Mem, HeapAt m aP (tbl N pos) → o < N →
      aP + o < m.heap.length ∧ m.heap.getD (aP + o) 0 = (pos o : ℤ) := fun m h ho => by
    have := HeapAt.read h (j := o) (by rw [length_tbl]; exact ho)
    rwa [getD_tbl N pos ho] at this
  have t : ((aP : ℤ) + (o : ℤ)).toNat = aP + o := by omega
  refine isTwin_of (by simp [cpOne, LProg.WS, Atom.WS, emit, tCX]) ?_ ?_ ?_ (fun _ => by simp [cpOne,
    LProg.lmax, Atom.lmax, emit, tCX])
  · rintro _ m - ⟨rfl, h, ho⟩
    simp only [cpOne, LProg.run, ev_V, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, t, (rd m h ho).2]
    simp [tCX, encC, IBC.LP.encG]
  · rintro _ m - ⟨rfl, h, ho⟩
    simp [cpOne, LProg.work, tCX]
  · rintro Z _ m - ⟨rfl, h, ho⟩ hB - hM hb -
    have := (rd m h ho).1
    have := hM.2.2.2
    simp [cpOne, LProg.Fits, Op.app, t, fits_emit_iff, tCX]
    omega

theorem zOneTw (k aP aG len o a : ℕ) :
    IsTwin zOne 6 (fun xs _ => xs = [(k : ℤ), (aP : ℤ), (aG : ℤ), (len : ℤ), (o : ℤ), (a : ℤ)])
      (fun _ _ => encC (zW a)) (fun _ => 24) (fun _ => 3) := by
  refine isTwin_of (by simp [zOne, LProg.WS, Atom.WS, emit, tT]) ?_ ?_ ?_ (fun _ => by simp [zOne, LProg.lmax,
    Atom.lmax, emit, tT])
  · rintro _ m - rfl
    simp [zOne, tT, encC, IBC.LP.encG, zW]
  · rintro _ m - rfl
    simp [zOne, tT]
  · rintro Z _ m - rfl - - - hb -
    simp [zOne, fits_emit_iff, tT]
    omega

section Phase

variable (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (o a aP aG : ℕ)

/-- The precondition of the phase programs over `[k, aP, aG, len, o, a]`. -/
def prePh (xs : List ℤ) (m : Mem) : Prop :=
  xs = [(k : ℤ), (aP : ℤ), (aG : ℤ), (gs.length : ℤ), (o : ℤ), (a : ℤ)] ∧
    HeapAt m aP (tbl N pos) ∧ HeapAt m aG (encGtL gs) ∧ WF k gs ∧ k + gs.length ≤ N ∧ o < N

theorem prePh_keep (P : LProg) (xs : List ℤ) (m : Mem) (h : prePh pos N k gs o a aP aG xs m) :
    prePh pos N k gs o a aP aG xs (P.run xs m) :=
  ⟨h.1, HeapAt.run h.2.1 _ _, HeapAt.run h.2.2.1 _ _, h.2.2.2⟩

/-- **One Bennett block with a single copy** `bennett pos k gs [(o, a)]`, lowered. -/
theorem phBTw : IsTwin phB 6 (prePh pos N k gs o a aP aG)
    (fun _ _ => encC (RCirc.lower (bennett pos k gs [(o, a)]))) (fun _ => 417 * (gs.length + 1)) (fun _ => 3) := by
  have hFw : ∀ rv : Bool, IsTwin ((fwdP rv).call 4 6 [V 0, V 1, V 2, V 3]) 6 (prePh pos N k gs o a aP aG)
      (fun _ _ => encC (RCirc.lower (fwdV rv pos k gs))) (fun _ => 204 * (gs.length + 1)) (fun _ => 3) :=
    fun rv => (fwdTw rv pos N k gs aP aG).callT (d := 6) (args := [V 0, V 1, V 2, V 3]) rfl
      (by simp [ws_V]) _
      (by rintro ys m - ⟨rfl, hP, hG, hw, hN, -⟩; exact ⟨by simp [argVals], hP, hG, hw, hN⟩)
      (fun _ => 204 * (gs.length + 1)) (fun _ => 3) (fun _ _ _ _ => le_refl _)
      (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)
  have hC := (cpOneTw pos N k gs o a aP aG).mono (pre' := prePh pos N k gs o a aP aG)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.2.2.2⟩) (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => le_refl _)
  refine ((hFw false).seq (hC.seq (hFw true) (fun xs m _ h => prePh_keep pos N k gs o a aP aG _ xs m h))
    (fun xs m _ h => prePh_keep pos N k gs o a aP aG _ xs m h)).mono (fun _ _ _ h => h) ?_
    (fun _ => by ring_nf; omega) (fun _ => le_refl _)
  intro xs m _ _
  simp only [bennett, lower_append, encC_append, fwdV, Bool.false_eq_true, ↓reduceIte, copyRC,
    List.map_cons, List.map_nil, List.append_assoc]
  rfl

/-- **The phase oracle**, with explicit constants. -/
theorem phaseTw : IsTwin phaseG 6 (prePh pos N k gs o a aP aG)
    (fun _ _ => encC (phaseC pos k gs o a)) (fun _ => 858 * (gs.length + 1)) (fun _ => 3) := by
  have hB := phBTw pos N k gs o a aP aG
  have hZ := (zOneTw k aP aG gs.length o a).mono (pre' := prePh pos N k gs o a aP aG) (fun _ _ _ h => h.1)
    (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => le_refl _)
  refine (hB.seq (hZ.seq hB (fun xs m _ h => prePh_keep pos N k gs o a aP aG _ xs m h))
    (fun xs m _ h => prePh_keep pos N k gs o a aP aG _ xs m h)).mono
    (fun _ _ _ h => h) ?_ (fun _ => by ring_nf; omega) (fun _ => le_refl _)
  intro xs m _ _
  simp only [phaseC, encC_append, List.append_assoc]

end Phase

/-- **(d) The phase oracle** `phaseC pos k gs o a` (compute, `Z`, uncompute). -/
theorem phase_twin : ∃ (T : LProg) (C : ℕ), ∀ (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (o a aP aG : ℕ),
    IsTwin T 6 (fun xs m => xs = [(k : ℤ), (aP : ℤ), (aG : ℤ), (gs.length : ℤ), (o : ℤ), (a : ℤ)] ∧
        HeapAt m aP (tbl N pos) ∧ HeapAt m aG (encGtL gs) ∧ WF k gs ∧ k + gs.length ≤ N ∧ o < N)
      (fun _ _ => encC (phaseC pos k gs o a))
      (fun _ => C * (gs.length + 1)) (fun _ => C) :=
  ⟨phaseG, 858, fun pos N k gs o a aP aG => (phaseTw pos N k gs o a aP aG).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => by norm_num)⟩

end TwinRC

end LinearQuerySynthesis
