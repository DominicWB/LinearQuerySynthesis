import LinearQuerySynthesis.Consistency.UniformQGen.TW14.Parts

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* **`ben_twin`**: `RCirc.lower (lwordBenRC (K + r + 4) K gvSin gvSout gvSpad gvSwork gvTgt (gvSProg …) (gvSO r))`
  numbered by `gvNum K r o`, from TwinLX's `lwordBen_twin` (`BenSpec`).
* **`rd_twin`**: the round `roundW (gcw gvGw gvSout gvTgt …).y` numbered by `gvNum K r o ∘ gψ gvGw`, from
  TwinRC's `roundW_twin` (`RoundSpec`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW14

open IBC IBC.LP IBC.LP.TW14 Elem Elem.GenQ PrepG PrepGW CoefG NatW TwinRC TwinLX

/-! ### The Bennett half of the selection -/

/-- **The Bennett half** over `[K, k, |A|, 2^r, |B|, [A < 0], [B < 0], r, r + 1, K + r + 4, 2 r + 4, G,
sT, sO, sP, sP + r + 4, r + 4]`: six tables, then TwinLX's Bennett circuit `Tb`. -/
def bP (Tb : LProg) : LProg :=
  matP 17 (shiftP (runP.call 2 17 [.lit 0, .var 0]) 17 1) <|
  matP 20 (shiftP (runP.call 2 20 [.var 14, .var 16]) 20 1) <|
  matP 23 (shiftP (runP.call 2 23 [.var 15, .var 11]) 23 1) <|
  matP 26 (shiftP (runP.call 2 26 [.var 13, .var 10]) 26 1) <|
  matP 29 (shiftP (xSP.call 7 29 [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6]) 29 1) <|
  matP 32 (shiftP (oSP.call 2 32 [.var 7, .var 8]) 32 1) <|
  Tb.call 13 35 [.var 9, .var 0, .lit 1, .var 10, .var 11, .var 12, .var 19, .var 22, .var 25, .var 28,
    .var 31, .lit 104, .var 34]

/-- The parameters of the Bennett half. -/
def benV (K r o k : ℕ) (A B : ℤ) : List ℤ :=
  [(K : ℤ), (k : ℤ), ((A.natAbs : ℕ) : ℤ), (2 : ℤ) ^ r, ((B.natAbs : ℕ) : ℤ), (if A < 0 then 1 else 0),
    (if B < 0 then 1 else 0), (r : ℤ), ((r + 1 : ℕ) : ℤ), ((K + r + 4 : ℕ) : ℤ), ((2 * r + 4 : ℕ) : ℤ),
    ((gGv K r : ℕ) : ℤ), ((o + nW r : ℕ) : ℤ), ((sO K r o : ℕ) : ℤ), ((sP K r o : ℕ) : ℤ),
    ((sP K r o + (r + 4) : ℕ) : ℤ), ((r + 4 : ℕ) : ℤ)]

/-- The slots of the Bennett half. -/
def benS (K r o k : ℕ) (A B : ℤ) : List Slot :=
  (benV K r o k A B).map Slot.val ++
    [.any, .any, .tab (encL (List.range' 0 K)) 0,
      .any, .any, .tab (encL (List.range' (sP K r o) (r + 4))) 0,
      .any, .any, .tab (encL (List.range' (sP K r o + (r + 4)) (gGv K r))) 0,
      .any, .any, .tab (encL (List.range' (sO K r o) (2 * r + 4))) 0,
      .any, .any, .tab (encLEs (gvSProg K k r A B)) 0,
      .any, .any, .tab (TwinRC.encPr (List.ofFn (gvSO r))) 0]

/-- The work of the Bennett half. -/
def wBen (K r CB jB : ℕ) : ℕ :=
  12 * K + 12 * gGv K r + 80 * r + 1200 + CB * (2 * K + 4 * r + gGv K r + 117) ^ jB

set_option maxRecDepth 8000 in
theorem ben_twin {Tb : LProg} {CB jB : ℕ} (hB : BenSpec Tb CB jB) (K r o k : ℕ) (A B : ℤ) (Bc : ℕ)
    (hK : K ≤ o) (hBc : o + cGv K r < 2 ^ Bc) (hC : CB ≤ Bc) (h9 : 9 ≤ Bc) :
    IsTwin (bP Tb) 17 (fun xs _ => xs = benV K r o k A B)
      (fun _ _ => encC (ECirc.map (gvNum K r o) (RCirc.lower (LX.lwordBenRC (K + r + 4) K gvSin gvSout
        gvSpad gvSwork gvTgt (gvSProg K k r A B) (gvSO r)))))
      (fun _ => wBen K r CB jB) (fun _ => Bc) := by
  have h5 : 5 ≤ Bc := by omega
  have hcg := cGv_ge K r
  have hsO : sO K r o = o + nW r + K + 5 + gGv K r := rfl
  have hsP : sP K r o = o + nW r + K + 5 + gGv K r + (2 * r + 4) := rfl
  -- the call of the Bennett circuit (35 bound values)
  have cB := twin_call_slot' (Q := True) (S := benS K r o k A B) (d := 35)
    (args := [.var 9, .var 0, .lit 1, .var 10, .var 11, .var 12, .var 19, .var 22, .var 25, .var 28,
      .var 31, .lit 104, .var 34])
    (IsTwin.exists fun q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      hB (GvW K r) (K + r + 4) K 1 (2 * r + 4) (gGv K r) gvSin gvSout gvSpad gvSwork gvTgt
        (gvSProg K k r A B) (gvSO r) (gvNum K r o) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      obtain ⟨aD, e19, h19⟩ := slot_tab h (j := 19) rfl
      obtain ⟨aP, e22, h22⟩ := slot_tab h (j := 22) rfl
      obtain ⟨aW, e25, h25⟩ := slot_tab h (j := 25) rfl
      obtain ⟨aO, e28, h28⟩ := slot_tab h (j := 28) rfl
      obtain ⟨aX, e31, h31⟩ := slot_tab h (j := 31) rfl
      obtain ⟨aQ, e34, h34⟩ := slot_tab h (j := 34) rfl
      have e0 := slot_val h (j := 0) rfl
      have e9 := slot_val h (j := 9) rfl
      have e10 := slot_val h (j := 10) rfl
      have e11 := slot_val h (j := 11) rfl
      have e12 := slot_val h (j := 12) rfl
      refine ⟨(aD, aP, aW, aO, aX, aQ), ?_, ?_, ?_, ?_, ?_, h31, h34, gvSProg_ok K k r A B, by omega, ?_,
        gvNum_inj K r o hK⟩
      · simp only [argVals_cons, argVals_nil, Atom.ev, e0, e9, e10, e11, e12, e19, e22, e25, e28, e31, e34,
          gvNum_tgt, len_xS]
        simp
      · rw [tabD_eq, Nat.one_mul]; simpa using h19
      · rw [tabP_eq, show K + r + 4 - K = r + 4 by omega]; simpa using h22
      · rw [tabW_eq]; simpa using h25
      · rw [tabO_eq]; simpa using h28
      · intro q
        have hq := q.2
        simp only [gvSO, gvSProg_length]
        split_ifs <;> constructor <;> omega)
    hC (by simp [Atom.lmax]) h9
  have hrun : ∀ (d : ℕ) (S : List Slot) (s l : ℕ) (a b : ℕ), s + l ≤ o + cGv K r →
      (∀ ys m, ys.length = d → True → SlotsOK S ys m → argVals ys [.var a, .var b] = [(s : ℤ), (l : ℤ)]) →
      a < d → b < d →
      IsTwin (runP.call 2 d [.var a, .var b]) d (fun ys m => True ∧ SlotsOK S ys m)
        (fun _ _ => encL (List.range' s l)) (fun _ => 5 * l + 2) (fun _ => Bc) :=
    fun d S s l a b hsl hv ha hb => twin_call_slot (run_twin s l Bc (by omega)) rfl
      (by simp [Atom.WS]; omega) (fun ys m hl hq h => hv ys m hl hq h) le_rfl (by simp [Atom.lmax]) h5
  -- the output map
  have b32 := twin_mat_slot (Q := True) (S := (benS K r o k A B).take 32)
    (twin_call_slot (Q := True) (S := (benS K r o k A B).take 32) (d := 32) (args := [.var 7, .var 8])
      (oS_twin r Bc h5) rfl (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e7 := slot_val h (j := 7) rfl
        have e8 := slot_val h (j := 8) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e7, e8]) le_rfl (by simp [Atom.lmax]) h5)
    cB
  -- the let-program
  have b29 := twin_mat_slot (Q := True) (S := (benS K r o k A B).take 29)
    (twin_call_slot (Q := True) (S := (benS K r o k A B).take 29) (d := 29)
      (args := [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6])
      (xS_twin K k r A B Bc h5) rfl (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e0 := slot_val h (j := 0) rfl
        have e1 := slot_val h (j := 1) rfl
        have e2 := slot_val h (j := 2) rfl
        have e3 := slot_val h (j := 3) rfl
        have e4 := slot_val h (j := 4) rfl
        have e5 := slot_val h (j := 5) rfl
        have e6 := slot_val h (j := 6) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e0, e1, e2, e3, e4, e5, e6])
      le_rfl (by simp [Atom.lmax]) h5)
    b32
  -- the four runs
  have b26 := twin_mat_slot (Q := True) (S := (benS K r o k A B).take 26)
    (hrun 26 _ (sO K r o) (2 * r + 4) 13 10 (by omega)
      (fun ys m _ _ h => by
        have e13 := slot_val h (j := 13) rfl
        have e10 := slot_val h (j := 10) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e13, e10]) (by omega) (by omega)) b29
  have b23 := twin_mat_slot (Q := True) (S := (benS K r o k A B).take 23)
    (hrun 23 _ (sP K r o + (r + 4)) (gGv K r) 15 11 (by omega)
      (fun ys m _ _ h => by
        have e15 := slot_val h (j := 15) rfl
        have e11 := slot_val h (j := 11) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e15, e11]) (by omega) (by omega)) b26
  have b20 := twin_mat_slot (Q := True) (S := (benS K r o k A B).take 20)
    (hrun 20 _ (sP K r o) (r + 4) 14 16 (by omega)
      (fun ys m _ _ h => by
        have e14 := slot_val h (j := 14) rfl
        have e16 := slot_val h (j := 16) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e14, e16]) (by omega) (by omega)) b23
  have b17 := twin_mat_slot (Q := True) (S := (benS K r o k A B).take 17)
    (twin_call_slot (Q := True) (S := (benS K r o k A B).take 17) (d := 17) (args := [.lit 0, .var 0])
      (run_twin 0 K Bc (by omega)) rfl (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e0 := slot_val h (j := 0) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e0]; rfl) le_rfl (by simp [Atom.lmax]) h5) b20
  refine IBC.LP.TW14.IsTwin.monoP b17
    (fun xs m hl hx => ⟨trivial, slotsOK_vals (benV K r o k A B) xs m hx⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  simp only [encL, List.length_map, List.length_range']
  rw [len_xS, len_oS,
    show 1 * (K + r + 4) + (K + r + 4) + (2 * r + 4) + gGv K r + 104 + 1 = 2 * K + 4 * r + gGv K r + 117 by
      omega]
  unfold wBen
  omega

/-! ### The round -/

/-- **The round** over `[r, o, N, 2 r + 4, sO, sT]`: the two tables of its numbering, then TwinRC's round
`Tr`. -/
def rP (Tr : LProg) : LProg :=
  matP 6 (shiftP (.seq (runP.call 2 6 [.var 4, .var 3]) (outsP [.var 5])) 6 1) <|
  matP 9 (shiftP (runP.call 2 9 [.var 1, .var 2]) 9 1) <|
  Tr.call 4 12 [.var 0, .lit 0, .var 8, .var 11]

/-- The parameters of the round. -/
def rdV (K r o : ℕ) : List ℤ :=
  [(r : ℤ), (o : ℤ), ((nW r : ℕ) : ℤ), ((2 * r + 4 : ℕ) : ℤ), ((sO K r o : ℕ) : ℤ), ((o + nW r : ℕ) : ℤ)]

/-- The slots of the round. -/
def rdS (K r o : ℕ) : List Slot :=
  (rdV K r o).map Slot.val ++
    [.any, .any, .tab (encL (List.range' (sO K r o) (2 * r + 4) ++ [o + nW r])) 0,
      .any, .any, .tab (encL (List.range' o (nW r))) 0]

/-- The work of the round. -/
def wRd (r CR : ℕ) : ℕ := 24 * r + 12 * nW r + 120 + CR * (r + 1)

theorem rd_twin {Tr : LProg} {CR : ℕ} (hR : RoundSpec Tr CR) (K r o : ℕ) (Bc : ℕ)
    (hK : K ≤ o) (hBc : o + cGv K r < 2 ^ Bc) (hC : CR ≤ Bc) (h9 : 9 ≤ Bc) :
    IsTwin (rP Tr) 6 (fun xs _ => xs = rdV K r o)
      (fun _ _ => encC (ECirc.map (gvNum K r o ∘ PrepG.gψ gvGw)
        (roundW (gcw (gvGw (K₁ := K) (r := r)) gvSout gvTgt gv_hout gv_ht gv_hot) .y)))
      (fun _ => wRd r CR) (fun _ => Bc) := by
  have h5 : 5 ≤ Bc := by omega
  have hcg := cGv_ge K r
  have hsO : sO K r o = o + nW r + K + 5 + gGv K r := rfl
  have cR := twin_call_slot' (Q := True) (S := rdS K r o) (d := 12)
    (args := [.var 0, .lit 0, .var 8, .var 11])
    (IsTwin.exists fun q : ℕ × ℕ =>
      hR (Comp (gvGw (K₁ := K) (r := r))) r (gcw (gvGw (K₁ := K) (r := r)) gvSout gvTgt gv_hout gv_ht gv_hot)
        .y (gvNum K r o ∘ PrepG.gψ gvGw) q.1 q.2)
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      obtain ⟨aC, e8, h8⟩ := slot_tab h (j := 8) rfl
      obtain ⟨aG, e11, h11⟩ := slot_tab h (j := 11) rfl
      have e0 := slot_val h (j := 0) rfl
      refine ⟨(aC, aG), ?_, ?_, ?_, (gvNum_inj K r o hK).comp (PrepG.gψ gvGw).injective⟩
      · simp only [argVals_cons, argVals_nil, Atom.ev, e0, e8, e11]
        simp [pkN]
      · rw [tabC_eq]; simpa using h8
      · rw [tabG_eq]; simpa using h11)
    hC (by simp [Atom.lmax]) h9
  have b9 := twin_mat_slot (Q := True) (S := (rdS K r o).take 9)
    (twin_call_slot (Q := True) (S := (rdS K r o).take 9) (d := 9) (args := [.var 1, .var 2])
      (run_twin o (nW r) Bc (by omega)) rfl (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e1 := slot_val h (j := 1) rfl
        have e2 := slot_val h (j := 2) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e1, e2]) le_rfl (by simp [Atom.lmax]) h5) cR
  have c1 : IsTwin (runP.call 2 6 [.var 4, .var 3]) 6
      (fun ys m => True ∧ SlotsOK ((rdS K r o).take 6) ys m)
      (fun _ _ => encL (List.range' (sO K r o) (2 * r + 4))) (fun _ => 5 * (2 * r + 4) + 2) (fun _ => Bc) :=
    twin_call_slot (run_twin (sO K r o) (2 * r + 4) Bc (by omega)) rfl (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e4 := slot_val h (j := 4) rfl
        have e3 := slot_val h (j := 3) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e4, e3]) le_rfl (by simp [Atom.lmax]) h5
  have c2 : IsTwin (outsP [.var 5]) 6 (fun ys m => True ∧ SlotsOK ((rdS K r o).take 6) ys m)
      (fun _ _ => [((o + nW r : ℕ) : ℤ)]) (fun _ => 2) (fun _ => Bc) :=
    IBC.LP.TW14.IsTwin.monoP (isTwin_outs (k := 6)
      (pre := fun ys m => True ∧ SlotsOK ((rdS K r o).take 6) ys m) (B := fun _ => Bc)
      [.var 5] (by simp [Atom.WS]) (fun _ _ _ a ha => by
        simp only [List.mem_singleton] at ha; subst ha; trivial))
      (fun _ _ _ h => h)
      (fun ys m _ h => by
        have e5 := slot_val h.2 (j := 5) rfl
        simp only [List.map_cons, List.map_nil, Atom.ev, e5])
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have b6 := twin_mat_slot (Q := True) (S := (rdS K r o).take 6)
    (IBC.LP.TW14.IsTwin.monoP (c1.seq c2 (keep_slots _)) (fun _ _ _ h => h)
      (fun _ _ _ _ => by simp [encL]) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) b9
  refine IBC.LP.TW14.IsTwin.monoP b6
    (fun xs m hl hx => ⟨trivial, slotsOK_vals (rdV K r o) xs m hx⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  simp only [List.length_append, List.length_singleton, encL, List.length_map, List.length_range']
  unfold wRd
  omega

end TW14

end GenA2

end RS

end Refined

end LinearQuerySynthesis
