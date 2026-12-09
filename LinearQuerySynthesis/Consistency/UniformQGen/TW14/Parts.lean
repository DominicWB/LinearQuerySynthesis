import LinearQuerySynthesis.Consistency.UniformQGen.TW14.Small

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `LPermSpec` (TwinLX `lpermCan_twin`), **`tc_twin`**: the exchange `gvTC k`;
* Downstream in `TW14/Parts2.lean`: `ben_twin` (`RCirc.lower (lwordBenRC …)`) and `rd_twin` (`roundW`).

The environment is tracked by the slots (`Util`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW14

theorem lits_of' {Z : ℕ} {args : List Atom} (h : ∀ a ∈ args, a.lmax ≤ 255) (hZ : 9 ≤ Z) :
    ∀ a ∈ args, a.Lit Z := fun a ha =>
  atom_lit_of a (lt_of_le_of_lt (h a ha)
    (lt_of_lt_of_le (by norm_num : 255 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) hZ)))

/--  **A call** on arguments with literals below `256` (`twin_call_slot`, wider literals). -/
theorem twin_call_slot' {Q : Prop} {S : List Slot} {T' : LProg} {k' d : ℕ} {args : List Atom}
    {pre : List ℤ → Mem → Prop} {v : List ℤ} {WT BT Bc : ℕ}
    (h : IsTwin T' k' pre (fun _ _ => v) (fun _ => WT) (fun _ => BT))
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS d)
    (hpre : ∀ ys m, ys.length = d → Q → SlotsOK S ys m → pre (argVals ys args) m) (hB : BT ≤ Bc)
    (hlit : ∀ a ∈ args, a.lmax ≤ 255) (h9 : 9 ≤ Bc) :
    IsTwin (T'.call k' d args) d (fun ys m => Q ∧ SlotsOK S ys m) (fun _ _ => v) (fun _ => WT)
      (fun _ => Bc) :=
  h.callT hk hargs _ (fun ys m hl hp => hpre ys m hl hp.1 hp.2) _ _ (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ _ hZ => ⟨hB.trans hZ, lits_of' hlit (h9.trans hZ)⟩)

theorem argVals_cons (ys : List ℤ) (b : Atom) (bs : List Atom) :
    argVals ys (b :: bs) = b.ev ys :: argVals ys bs := rfl

theorem argVals_nil (ys : List ℤ) : argVals ys [] = [] := rfl

/-- `Q ∧ slots` survives every run. -/
theorem keep_slots {k : ℕ} {Q : Prop} {S : List Slot} (P : LProg) :
    ∀ xs m, xs.length = k → (Q ∧ SlotsOK S xs m) → Q ∧ SlotsOK S xs (P.run xs m) :=
  fun xs _ _ h => ⟨h.1, slotsOK_run h.2 P xs⟩

end TW14

end LP

end IBC

namespace Refined

namespace RS

namespace GenA2

namespace TW14

open IBC IBC.LP IBC.LP.TW14 Elem Elem.GenQ PrepG PrepGW CoefG NatW TwinRC TwinLX

/-! ### Component twin statements, as hypotheses -/

/-- TwinLX's `lpermCan_twin` at the program `T` and the constants `C`, `j` (its text). -/
def LPermSpec (T : LProg) (C j : ℕ) : Prop :=
  ∀ (Wd K n G : ℕ) (dflt : LocW Wd K n G)
    (xsF xsI : List LX.LE) (oF oI : Fin (n * K) → ℕ × ℕ) (ν : LocW Wd K n G → ℕ)
    (z aν aF aI aoF aoI : ℕ),
    IsTwin T 13 (fun ys m => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ),
        (((Enum.equiv dflt : Fin (Enum.card (LocW Wd K n G))) : ℕ) : ℤ), (z : ℤ), (aν : ℤ), (aF : ℤ),
        ((encLEs xsF).length : ℤ), (aI : ℤ), ((encLEs xsI).length : ℤ), (aoF : ℤ), (aoI : ℤ)] ∧
        HeapAt m aν (encL ((Enum.labels (LocW Wd K n G)).map ν)) ∧
        HeapAt m aF (encLEs xsF) ∧ HeapAt m aI (encLEs xsI) ∧
        HeapAt m aoF (TwinRC.encPr (List.ofFn oF)) ∧ HeapAt m aoI (TwinRC.encPr (List.ofFn oI)) ∧
        LX.LLetsOK xsF n ∧ LX.LLetsOK xsI n ∧ 1 ≤ Wd ∧
        (∀ q, (oF q).1 < n + xsF.length ∧ (oF q).2 < Wd) ∧
        (∀ q, (oI q).1 < n + xsI.length ∧ (oI q).2 < Wd))
      (fun _ _ => encCz z (ECirc.map ν (lpermCan Wd K n G dflt xsF xsI oF oI)))
      (fun _ => C * (n * (Wd + K) + Wd + G + (encLEs xsF).length + (encLEs xsI).length + z + 1) ^ j)
      (fun _ => C)

/-- TwinLX's `lwordBen_twin` (its text, at wire types in `Type`). -/
def BenSpec (T : LProg) (C j : ℕ) : Prop :=
  ∀ (W : Type) [DecidableEq W]
    (Wd K n m G : ℕ) (inW : Fin (n * K) ↪ W) (outW : Fin m ↪ W) (pad : Fin n × Fin (Wd - K) → W)
    (work : Fin G → W) (dflt : W) (xs : List LX.LE) (o : Fin m → ℕ × ℕ) (ν : W → ℕ)
    (aD aP aW aO aX aQ : ℕ),
    IsTwin T 13 (fun ys M => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (m : ℤ), (G : ℤ), ((ν dflt : ℕ) : ℤ),
        (aD : ℤ), (aP : ℤ), (aW : ℤ), (aO : ℤ), (aX : ℤ), ((encLEs xs).length : ℤ), (aQ : ℤ)] ∧
        HeapAt M aD (encL (List.ofFn fun d : Fin (n * K) => ν (inW d))) ∧
        HeapAt M aP (encL ((List.finRange n).flatMap fun i =>
          (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))) ∧
        HeapAt M aW (encL (List.ofFn fun g : Fin G => ν (work g))) ∧
        HeapAt M aO (encL (List.ofFn fun j : Fin m => ν (outW j))) ∧
        HeapAt M aX (encLEs xs) ∧ HeapAt M aQ (TwinRC.encPr (List.ofFn o)) ∧
        LX.LLetsOK xs n ∧ 1 ≤ Wd ∧ (∀ q, (o q).1 < n + xs.length ∧ (o q).2 < Wd) ∧
        Function.Injective ν)
      (fun _ _ => encC (ECirc.map ν (RCirc.lower (LX.lwordBenRC Wd K inW outW pad work dflt xs o))))
      (fun _ => C * (n * Wd + Wd + m + G + (encLEs xs).length + 1) ^ j) (fun _ => C)

/-- TwinRC's `roundW_twin` (its text). -/
def RoundSpec (T : LProg) (C : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (r : ℕ)
    (cw : Fin (2 * r + 5) ↪ X) (k : PK) (ρ : Wg X r → ℕ) (aC aG : ℕ),
    IsTwin T 4 (fun xs m => xs = [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ)] ∧
        HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ) ∧ Function.Injective ρ)
      (fun _ _ => encC (ECirc.map ρ (roundW cw k)))
      (fun _ => C * (r + 1)) (fun _ => C)

/-! ### Values -/

theorem natAbs_lt_of {x : ℕ} {Bc Z : ℕ} (hx : x < 2 ^ Bc) (hZ : Bc ≤ Z) : ((x : ℤ)).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hZ)

theorem cGv_ge (K r : ℕ) : nW r + K + 5 + gGv K r + (2 * r + 4) + (r + 4) + gGv K r = cGv K r := by
  unfold nW gGv cGv; omega

/-! ### The exchange -/

/-- **The exchange's table writer** over `[K, k, k + 1, K + 4, K + 1, G, sT, sTo, sTp, sTw]`: the runs of
`tabT`. -/
def t1W : LProg :=
  .seq (runP.call 2 10 [.lit 0, .var 0]) (.seq (outsP [.var 6]) (.seq (runP.call 2 10 [.var 7, .var 4])
    (.seq (runP.call 2 10 [.var 8, .lit 3]) (runP.call 2 10 [.var 9, .var 5]))))

/-- **The exchange** over `[K, k, k + 1, K + 4, K + 1, G, sT, sTo, sTp, sTw]`: the table, the
let-program, the output map, then TwinLX's canonical circuit `Tl`. -/
def tcP (Tl : LProg) : LProg :=
  matP 10 (shiftP t1W 10 1) <|
  matP 13 (shiftP (xTP.call 3 13 [.var 0, .var 1, .var 2]) 13 1) <|
  matP 16 (shiftP (oTP.call 1 16 [.var 0]) 16 1) <|
  Tl.call 13 19 [.var 3, .var 4, .lit 1, .var 5, .var 0, .lit 0, .var 12, .var 15, .lit 140, .var 15,
    .lit 140, .var 18, .var 18]

/-- The parameters of the exchange. -/
def tcV (K r o k : ℕ) : List ℤ :=
  [(K : ℤ), (k : ℤ), ((k + 1 : ℕ) : ℤ), ((K + 4 : ℕ) : ℤ), ((K + 1 : ℕ) : ℤ), ((gGv K r : ℕ) : ℤ),
    ((o + nW r : ℕ) : ℤ), ((o + nW r + 1 : ℕ) : ℤ), ((o + nW r + 1 + (K + 1) : ℕ) : ℤ),
    ((o + nW r + K + 5 : ℕ) : ℤ)]

/-- The slots of the exchange. -/
def tcS (K r o k : ℕ) : List Slot :=
  (tcV K r o k).map Slot.val ++
    [.any, .any, .tab (encL (gvTabT K r o)) 0,
      .any, .any, .tab (encLEs (gvTProg K k)) 0,
      .any, .any, .tab (TwinRC.encPr (List.ofFn (gvTO K))) 0]

/-- The work of the exchange. -/
def wTC (K r CL jL : ℕ) : ℕ := 44 * K + 12 * gGv K r + 1400 + CL * (3 * K + gGv K r + 290) ^ jL

theorem slotsOK_vals : ∀ (V : List ℤ) (ys : List ℤ) (m : Mem), ys = V → SlotsOK (V.map Slot.val) ys m
  | [], _, _, h => by subst h; trivial
  | v :: V, ys, m, h => by subst h; exact ⟨rfl, slotsOK_vals V V m rfl⟩

theorem tabT_split (K r o : ℕ) :
    encL (gvTabT K r o) = encL (List.range' 0 K) ++ ([((o + nW r : ℕ) : ℤ)] ++
      (encL (List.range' (o + nW r + 1) (K + 1)) ++ (encL (List.range' (o + nW r + 1 + (K + 1)) 3) ++
        encL (List.range' (o + nW r + K + 5) (gGv K r))))) := by
  simp only [gvTabT, encL, List.map_append, List.append_assoc, Nat.one_mul,
    show K + 4 - (K + 1) = 3 by omega, List.map_cons, List.cons_append, List.nil_append]

theorem len_tabT (K r o : ℕ) : (encL (gvTabT K r o)).length = 2 * K + gGv K r + 5 := by
  simp only [gvTabT, encL, List.length_map, List.length_append, List.length_range', List.length_cons,
    List.length_nil]
  omega

set_option maxRecDepth 8000 in
theorem len_xT (K k : ℕ) : (encLEs (gvTProg K k)).length = 140 := rfl

set_option maxRecDepth 8000 in
theorem len_xS (K k r : ℕ) (A B : ℤ) : (encLEs (gvSProg K k r A B)).length = 104 := rfl

theorem encPr_length : ∀ l : List (ℕ × ℕ), (TwinRC.encPr l).length = 2 * l.length
  | [] => rfl
  | a :: l => by
    have ih := encPr_length l
    simp only [TwinRC.encPr, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem len_oT (K : ℕ) : (TwinRC.encPr (List.ofFn (gvTO K))).length = 2 * K + 2 := by
  rw [encPr_length, List.length_ofFn]; ring

theorem len_oS (r : ℕ) : (TwinRC.encPr (List.ofFn (gvSO r))).length = 4 * r + 8 := by
  rw [encPr_length, List.length_ofFn]; ring

set_option maxRecDepth 8000 in
theorem tc_twin {Tl : LProg} {CL jL : ℕ} (hL : LPermSpec Tl CL jL) (K r o k Bc : ℕ)
    (hBc : o + cGv K r < 2 ^ Bc) (hC : CL ≤ Bc) (h9 : 9 ≤ Bc) :
    IsTwin (tcP Tl) 10 (fun xs _ => xs = tcV K r o k)
      (fun _ _ => encCz 0 (ECirc.map (gvNum K r o ∘ φT K r)
        (lpermCan (K + 4) (K + 1) 1 (gGv K r) (dfltT K r) (gvTProg K k) (gvTProg K k) (gvTO K) (gvTO K))))
      (fun _ => wTC K r CL jL) (fun _ => Bc) := by
  have h5 : 5 ≤ Bc := by omega
  have hcg := cGv_ge K r
  -- the call of the canonical circuit (19 bound values)
  have cL := twin_call_slot' (Q := True) (S := tcS K r o k) (d := 19)
    (args := [.var 3, .var 4, .lit 1, .var 5, .var 0, .lit 0, .var 12, .var 15, .lit 140, .var 15,
      .lit 140, .var 18, .var 18])
    (IsTwin.exists fun q : ℕ × ℕ × ℕ × ℕ × ℕ =>
      hL (K + 4) (K + 1) 1 (gGv K r) (dfltT K r) (gvTProg K k) (gvTProg K k) (gvTO K) (gvTO K)
        (gvNum K r o ∘ φT K r) 0 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      obtain ⟨a1, e12, h12⟩ := slot_tab h (j := 12) rfl
      obtain ⟨a2, e15, h15⟩ := slot_tab h (j := 15) rfl
      obtain ⟨a3, e18, h18⟩ := slot_tab h (j := 18) rfl
      have e0 := slot_val h (j := 0) rfl
      have e3 := slot_val h (j := 3) rfl
      have e4 := slot_val h (j := 4) rfl
      have e5 := slot_val h (j := 5) rfl
      refine ⟨(a1, a2, a2, a3, a3), ?_, ?_, h15, h15, h18, h18, gvTProg_ok K k, gvTProg_ok K k,
        by omega, ?_, ?_⟩
      · simp only [argVals_cons, argVals_nil, Atom.ev, e0, e3, e4, e5, e12, e15, e18]
        rfl
      · rw [tabT_eq]; simpa using h12
      all_goals
        intro q
        have hq := q.2
        simp only [gvTO, gvTProg_length]
        split_ifs <;> constructor <;> omega)
    hC (by simp [Atom.lmax]) h9
  -- the output map
  have b16 := twin_mat_slot (Q := True) (S := (tcS K r o k).take 16)
    (twin_call_slot (Q := True) (S := (tcS K r o k).take 16) (d := 16) (args := [.var 0])
      (oT_twin K Bc h5) rfl (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e0 := slot_val h (j := 0) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e0]) le_rfl (by simp [Atom.lmax]) h5)
    cL
  -- the let-program
  have b13 := twin_mat_slot (Q := True) (S := (tcS K r o k).take 13)
    (twin_call_slot (Q := True) (S := (tcS K r o k).take 13) (d := 13) (args := [.var 0, .var 1, .var 2])
      (xT_twin K k Bc h5) rfl (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e0 := slot_val h (j := 0) rfl
        have e1 := slot_val h (j := 1) rfl
        have e2 := slot_val h (j := 2) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e0, e1, e2]) le_rfl (by simp [Atom.lmax]) h5)
    b16
  -- the table: five runs
  have hrun : ∀ (s l : ℕ) (a b : ℕ), s + l ≤ o + cGv K r →
      (∀ ys m, ys.length = 10 → True → SlotsOK ((tcS K r o k).take 10) ys m →
        argVals ys [.var a, .var b] = [(s : ℤ), (l : ℤ)]) → a < 10 → b < 10 →
      IsTwin (runP.call 2 10 [.var a, .var b]) 10
        (fun ys m => True ∧ SlotsOK ((tcS K r o k).take 10) ys m) (fun _ _ => encL (List.range' s l))
        (fun _ => 5 * l + 2) (fun _ => Bc) :=
    fun s l a b hsl hv ha hb => twin_call_slot (run_twin s l Bc (by omega)) rfl
      (by simp [Atom.WS]; omega) (fun ys m hl hq h => hv ys m hl hq h) le_rfl (by simp [Atom.lmax]) h5
  have c1 : IsTwin (runP.call 2 10 [.lit 0, .var 0]) 10
      (fun ys m => True ∧ SlotsOK ((tcS K r o k).take 10) ys m) (fun _ _ => encL (List.range' 0 K))
      (fun _ => 5 * K + 2) (fun _ => Bc) :=
    twin_call_slot (run_twin 0 K Bc (by omega)) rfl (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e0 := slot_val h (j := 0) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e0]; rfl) le_rfl (by simp [Atom.lmax]) h5
  have c2 : IsTwin (outsP [.var 6]) 10
      (fun ys m => True ∧ SlotsOK ((tcS K r o k).take 10) ys m) (fun _ _ => [((o + nW r : ℕ) : ℤ)])
      (fun _ => 2) (fun _ => Bc) :=
    IBC.LP.TW14.IsTwin.monoP (isTwin_outs (k := 10)
      (pre := fun ys m => True ∧ SlotsOK ((tcS K r o k).take 10) ys m) (B := fun _ => Bc)
      [.var 6] (by simp [Atom.WS]) (fun _ _ _ a ha => by
        simp only [List.mem_singleton] at ha; subst ha; trivial))
      (fun _ _ _ h => h)
      (fun ys m _ h => by
        have e6 := slot_val h.2 (j := 6) rfl
        simp only [List.map_cons, List.map_nil, Atom.ev, e6])
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have c3 := hrun (o + nW r + 1) (K + 1) 7 4 (by omega)
    (fun ys m _ _ h => by
      have e7 := slot_val h (j := 7) rfl
      have e4 := slot_val h (j := 4) rfl
      simp only [argVals_cons, argVals_nil, Atom.ev, e7, e4]) (by omega) (by omega)
  have c4 : IsTwin (runP.call 2 10 [.var 8, .lit 3]) 10
      (fun ys m => True ∧ SlotsOK ((tcS K r o k).take 10) ys m)
      (fun _ _ => encL (List.range' (o + nW r + 1 + (K + 1)) 3)) (fun _ => 5 * 3 + 2) (fun _ => Bc) :=
    twin_call_slot (run_twin (o + nW r + 1 + (K + 1)) 3 Bc (by omega)) rfl (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e8 := slot_val h (j := 8) rfl
        simp only [argVals_cons, argVals_nil, Atom.ev, e8]; rfl) le_rfl (by simp [Atom.lmax]) h5
  have c5 := hrun (o + nW r + K + 5) (gGv K r) 9 5 (by omega)
    (fun ys m _ _ h => by
      have e9 := slot_val h (j := 9) rfl
      have e5 := slot_val h (j := 5) rfl
      simp only [argVals_cons, argVals_nil, Atom.ev, e9, e5]) (by omega) (by omega)
  have cT := c1.seq (c2.seq (c3.seq (c4.seq c5 (keep_slots _)) (keep_slots _)) (keep_slots _))
    (keep_slots _)
  have b10 := twin_mat_slot (Q := True) (S := (tcS K r o k).take 10)
    (IBC.LP.TW14.IsTwin.monoP cT (fun _ _ _ h => h) (fun _ _ _ _ => (tabT_split K r o).symm) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl)) b13
  refine IBC.LP.TW14.IsTwin.monoP b10 (fun xs m hl hx => ⟨trivial, slotsOK_vals (tcV K r o k) xs m hx⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
  rw [len_tabT, len_xT, len_oT,
    show 1 * (K + 4 + (K + 1)) + (K + 4) + gGv K r + 140 + 140 + 0 + 1 = 3 * K + gGv K r + 290 by omega]
  unfold wTC
  omega

end TW14

end GenA2

end RS

end Refined

end LinearQuerySynthesis
