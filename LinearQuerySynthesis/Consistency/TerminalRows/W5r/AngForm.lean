import LinearQuerySynthesis.Consistency.TerminalRows.W5r.FrontEnc
set_option autoImplicit false

/-!
`AngC.Ang W prec b 0 1 2` (the phase block of `WiredTerminalPhase.regs`): its TwinLX encoding is the
six fixed entries, then three entries per bisection step `s < nS b`, then the floor and the residue
(`encAng_eq`). Every entry except the floor is an expression template (`TE`) whose atoms are `W - 1`,
the step's variable numbers, the root numerators `rre`, `rim` and powers of two; the floor's sum is
written in closed form (`encWE_sumL`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC

/-- The entry `u` of the angle block, encoded. -/
def angEnt (W prec b u : ℕ) : List ℤ := TwinLX.encLE (.e (AngC.angE W prec b 0 1 2 u))

/-- **The angle block's encoding**, in pieces. -/
def encAng (W prec b : ℕ) : List ℤ :=
  (List.range 6).flatMap (angEnt W prec b) ++
    ((List.range (AngC.nS b)).flatMap (fun s => angEnt W prec b (6 + 3 * s) ++
      (angEnt W prec b (7 + 3 * s) ++ angEnt W prec b (8 + 3 * s))) ++
      (angEnt W prec b (6 + 3 * AngC.nS b) ++ angEnt W prec b (7 + 3 * AngC.nS b)))

theorem flatMap_range_three (g : ℕ → List ℤ) : ∀ n : ℕ,
    (List.range (3 * n)).flatMap g = (List.range n).flatMap (fun s => g (3 * s) ++ (g (3 * s + 1) ++ g (3 * s + 2)))
  | 0 => rfl
  | n + 1 => by
    rw [show 3 * (n + 1) = 3 * n + 3 by ring, List.range_add, List.flatMap_append, flatMap_range_three g n]
    simp [List.range_succ, List.flatMap_append]

theorem encAng_eq (W prec b : ℕ) :
    TwinLX.encLEs ((AngC.Ang W prec b 0 1 2).map Refined.LX.LE.e) = encAng W prec b := by
  rw [TwinLX.encLEs, AngC.Ang, Gen.ofFn_eq_range (AngC.nA b) (fun u => AngC.angE W prec b 0 1 2 u),
    List.map_map, List.flatMap_map, show AngC.nA b = 6 + 3 * AngC.nS b + 2 by simp [AngC.nA]; omega,
    List.range_add, List.flatMap_append, List.range_add, List.flatMap_append, List.flatMap_map,
    List.flatMap_map, flatMap_range_three, encAng, List.append_assoc]
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) (List.flatMap_congr fun s _ => ?_) ?_)
  · simp only [Function.comp_def, angEnt]; ring_nf
  · simp [List.range_succ, angEnt]; ring_nf

/-! ## The templates -/

/-- `geZ W x` with `W - 1` an atom. -/
def geZT (x : TE) (aW : Atom) : TE := .add (.cst (.lit 1)) (.sar x aW)

def vT (i : ℕ) : TE := .var (.lit i)
def cT (c : ℤ) : TE := .cst (.lit c)

def tA0 (aW : Atom) : TE := .mul (geZT (.sub (vT 0) (cT 1)) aW) (geZT (vT 1) aW)
def tA1 (aW : Atom) : TE := .mul (geZT (.sub (cT 0) (vT 0)) aW) (geZT (.sub (vT 1) (cT 1)) aW)
def tA2 (aW : Atom) : TE := .mul (geZT (.sub (cT (-1)) (vT 0)) aW) (geZT (.sub (cT 0) (vT 1)) aW)
def tA3 : TE := .sub (cT 1) (.add (vT 2) (.add (vT 3) (vT 4)))
def tA4 : TE := .add (.mul (.sub (vT 2) (vT 4)) (vT 0)) (.mul (.sub (vT 3) (vT 5)) (vT 1))
def tA5 : TE := .add (.mul (.sub (vT 2) (vT 4)) (vT 1)) (.mul (.sub (vT 5) (vT 3)) (vT 0))

/-- The six fixed entries. -/
def tokA (aW : Atom) : List Atom :=
  TE.tokLE (tA0 aW) ++ (TE.tokLE (tA1 aW) ++ (TE.tokLE (tA2 aW) ++ (TE.tokLE tA3 ++ (TE.tokLE tA4 ++
    TE.tokLE tA5))))

def tB0 (v6 v7 aRe aIm aW : Atom) : TE :=
  geZT (.sub (.mul (.var v7) (.cst aRe)) (.mul (.var v6) (.cst aIm))) aW
def tB1 (v6 v7 v8 aRe aIm aP : Atom) : TE :=
  .add (.mul (.var v8) (.add (.mul (.var v6) (.cst aRe)) (.mul (.var v7) (.cst aIm))))
    (.mul (.sub (cT 1) (.var v8)) (.mul (.var v6) (.cst aP)))
def tB2 (v6 v7 v8 aRe aIm aP : Atom) : TE :=
  .add (.mul (.var v8) (.sub (.mul (.var v7) (.cst aRe)) (.mul (.var v6) (.cst aIm))))
    (.mul (.sub (cT 1) (.var v8)) (.mul (.var v7) (.cst aP)))

/-- The three entries of a bisection step. -/
def tokB (v6 v7 v8 aRe aIm aP aW : Atom) : List Atom :=
  TE.tokLE (tB0 v6 v7 aRe aIm aW) ++ (TE.tokLE (tB1 v6 v7 v8 aRe aIm aP) ++ TE.tokLE (tB2 v6 v7 v8 aRe aIm aP))

/-- The weighted quadrant part of the floor. -/
def tX (a1 a2 a3 : Atom) : TE :=
  .add (.mul (vT 3) (.cst a1)) (.add (.mul (vT 4) (.cst a2)) (.mul (vT 5) (.cst a3)))

/-- The residue. -/
def tD (aV aPb aB1 : Atom) : TE :=
  .sub (.sar (.add (.var aV) (cT 1)) (.lit 1)) (.mul (.cst aPb) (.sar (.add (.var aV) (cT 1)) aB1))

/-! ## The entries as template instances -/

theorem angE_lt6 (W prec b u : ℕ) (hu : u < 6) (env : List ℤ) (hW : env.getD 3 0 = ((W - 1 : ℕ) : ℤ)) :
    AngC.angE W prec b 0 1 2 u = TE.inst env ([tA0 (.var 3), tA1 (.var 3), tA2 (.var 3), tA3, tA4, tA5].getD u tA3) := by
  have hW' : env[3]?.getD 0 = ((W - 1 : ℕ) : ℤ) := by simpa [List.getD_eq_getElem?_getD] using hW
  interval_cases u <;>
    simp [AngC.angE, WExp.geZ, tA0, tA1, tA2, tA3, tA4, tA5, geZT, vT, cT, TE.inst, Atom.ev, hW']


/-- **The six fixed entries.** -/
theorem partA_eq (W prec b : ℕ) (X : List ℤ) (hW : X.getD 3 0 = ((W - 1 : ℕ) : ℤ)) :
    (tokA (.var 3)).map (Atom.ev X) = (List.range 6).flatMap (angEnt W prec b) := by
  have hW' : X[3]?.getD 0 = ((W - 1 : ℕ) : ℤ) := by simpa [List.getD_eq_getElem?_getD] using hW
  have hn : ∀ e : TE, e ∈ [tA0 (.var 3), tA1 (.var 3), tA2 (.var 3), tA3, tA4, tA5] → e.NN X := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [TE.NN, tA0, tA1, tA2, tA3, tA4, tA5, geZT, vT, cT, Atom.ev, hW']
  have e : ∀ u < 6, angEnt W prec b u = TwinLX.encLE (.e (TE.inst X
      ([tA0 (.var 3), tA1 (.var 3), tA2 (.var 3), tA3, tA4, tA5].getD u tA3))) := fun u hu => by
    rw [angEnt, angE_lt6 W prec b u hu X hW]
  rw [show (List.range 6).flatMap (angEnt W prec b) = angEnt W prec b 0 ++ (angEnt W prec b 1 ++
      (angEnt W prec b 2 ++ (angEnt W prec b 3 ++ (angEnt W prec b 4 ++ angEnt W prec b 5)))) by
    simp [List.range_succ], e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega)]
  simp only [tokA, List.map_append]
  rw [TE.tokLE_ev X _ (hn _ (by simp)), TE.tokLE_ev X _ (hn _ (by simp)), TE.tokLE_ev X _ (hn _ (by simp)),
    TE.tokLE_ev X _ (hn _ (by simp)), TE.tokLE_ev X _ (hn _ (by simp)), TE.tokLE_ev X _ (hn _ (by simp))]
  rfl

theorem angE_s0 (W prec b px py o s : ℕ) (hs : s < AngC.nS b) :
    AngC.angE W prec b px py o (6 + 3 * s) = WExp.geZ W (.sub (.mul (.var (o + 3 * s + 5))
      (.cst (AngC.rre prec (s + 3)))) (.mul (.var (o + 3 * s + 4)) (.cst (AngC.rim prec (s + 3))))) := by
  have h1 : (6 + 3 * s - 6) % 3 = 0 := by omega
  have h2 : (6 + 3 * s - 6) / 3 = s := by omega
  unfold AngC.angE
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1, h2]

theorem angE_s1 (W prec b px py o s : ℕ) (hs : s < AngC.nS b) :
    AngC.angE W prec b px py o (7 + 3 * s) =
      .add (.mul (.var (o + 3 * s + 6)) (.add (.mul (.var (o + 3 * s + 4)) (.cst (AngC.rre prec (s + 3))))
          (.mul (.var (o + 3 * s + 5)) (.cst (AngC.rim prec (s + 3))))))
        (.mul (.sub (.cst 1) (.var (o + 3 * s + 6))) (.mul (.var (o + 3 * s + 4)) (.cst (2 ^ prec)))) := by
  have h0 : ¬ (7 + 3 * s - 6) % 3 = 0 := by omega
  have h1 : (7 + 3 * s - 6) % 3 = 1 := by omega
  have h2 : (7 + 3 * s - 6) / 3 = s := by omega
  unfold AngC.angE
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h0, ite_eq_left h1, h2]

theorem angE_s2 (W prec b px py o s : ℕ) (hs : s < AngC.nS b) :
    AngC.angE W prec b px py o (8 + 3 * s) =
      .add (.mul (.var (o + 3 * s + 6)) (.sub (.mul (.var (o + 3 * s + 5)) (.cst (AngC.rre prec (s + 3))))
          (.mul (.var (o + 3 * s + 4)) (.cst (AngC.rim prec (s + 3))))))
        (.mul (.sub (.cst 1) (.var (o + 3 * s + 6))) (.mul (.var (o + 3 * s + 5)) (.cst (2 ^ prec)))) := by
  have h0 : ¬ (8 + 3 * s - 6) % 3 = 0 := by omega
  have h1 : ¬ (8 + 3 * s - 6) % 3 = 1 := by omega
  have h2 : (8 + 3 * s - 6) / 3 = s := by omega
  unfold AngC.angE
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h0, ite_eq_right h1, h2]

/-- **The three entries of step `s`.** -/
theorem partB_eq (W prec b s : ℕ) (hs : s < AngC.nS b) (X : List ℤ) (v6 v7 v8 aRe aIm aP aW : Atom)
    (h6 : v6.ev X = ((3 * s + 6 : ℕ) : ℤ)) (h7 : v7.ev X = ((3 * s + 7 : ℕ) : ℤ))
    (h8 : v8.ev X = ((3 * s + 8 : ℕ) : ℤ)) (hRe : aRe.ev X = AngC.rre prec (s + 3))
    (hIm : aIm.ev X = AngC.rim prec (s + 3)) (hP : aP.ev X = 2 ^ prec) (hW : aW.ev X = ((W - 1 : ℕ) : ℤ)) :
    (tokB v6 v7 v8 aRe aIm aP aW).map (Atom.ev X) =
      angEnt W prec b (6 + 3 * s) ++ (angEnt W prec b (7 + 3 * s) ++ angEnt W prec b (8 + 3 * s)) := by
  have n6 : 0 ≤ v6.ev X := by rw [h6]; omega
  have n7 : 0 ≤ v7.ev X := by rw [h7]; omega
  have n8 : 0 ≤ v8.ev X := by rw [h8]; omega
  have nW : 0 ≤ aW.ev X := by rw [hW]; omega
  have t6 : (v6.ev X).toNat = 2 + 3 * s + 4 := by rw [h6]; omega
  have t7 : (v7.ev X).toNat = 2 + 3 * s + 5 := by rw [h7]; omega
  have t8 : (v8.ev X).toNat = 2 + 3 * s + 6 := by rw [h8]; omega
  have tW : (aW.ev X).toNat = W - 1 := by rw [hW]; omega
  simp only [tokB, List.map_append]
  rw [TE.tokLE_ev X _ (by simp [TE.NN, tB0, geZT, n6, n7, nW]),
    TE.tokLE_ev X _ (by simp [TE.NN, tB1, cT, n6, n7, n8]),
    TE.tokLE_ev X _ (by simp [TE.NN, tB2, cT, n6, n7, n8]), angEnt, angEnt, angEnt,
    angE_s0 W prec b 0 1 2 s hs, angE_s1 W prec b 0 1 2 s hs, angE_s2 W prec b 0 1 2 s hs]
  simp only [tB0, tB1, tB2, geZT, cT, TE.inst, ev_lit_eq, t6, t7, t8, tW, hRe, hIm, hP, WExp.geZ]

/-! ## The floor entry -/

def cTerm (n s : ℕ) : List ℤ := [1, (2 : ℤ) ^ (n - 1 - s), 0, 0, 4, 3 * (s : ℤ) + 8, -1, 0]
def cClose (j : ℕ) : List ℤ := [2, -2 - 3 * (j : ℤ), -1, 0]

/-- The terms of the floor's sum. -/
def sumT (n s : ℕ) : WExp := .mul (.var (2 + 3 * s + 6)) (.cst (2 ^ (n - 1 - s)))

theorem size_sumL (n : ℕ) : ∀ l : List ℕ, (WExp.sumE (l.map (sumT n))).size = 3 * l.length + 1
  | [] => rfl
  | s :: l => by
    simp only [List.map_cons, WExp.sumE, WExp.size, sumT, size_sumL n l, List.length_cons]; ring

theorem opd_sumE (n : ℕ) (l : List WExp) : TwinLX.opd n (WExp.sumE l) = -(n : ℤ) := by
  cases l <;> rfl

theorem encWE_sumL (n : ℕ) : ∀ l : List ℕ, TwinLX.encWE (WExp.sumE (l.map (sumT n))) =
    l.flatMap (cTerm n) ++ ([1, 0, 0, 0] ++ (List.range l.length).flatMap cClose)
  | [] => rfl
  | s :: l => by
    simp only [List.map_cons, WExp.sumE, TwinLX.encWE, encWE_sumL n l, opd_sumE, size_sumL n l, sumT,
      opd_mul, opd_var, opd_cst, WExp.size, List.flatMap_cons, List.length_cons, List.range_succ,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, cTerm, cClose,
      List.append_assoc, List.cons_append, List.nil_append]
    push_cast; ring_nf

theorem angE_C (W prec b : ℕ) :
    AngC.angE W prec b 0 1 2 (6 + 3 * AngC.nS b) =
      .add (.add (.mul (.var 3) (.cst (2 ^ (b - 1)))) (.add (.mul (.var 4) (.cst (2 * 2 ^ (b - 1))))
          (.mul (.var 5) (.cst (3 * 2 ^ (b - 1))))))
        (WExp.sumE ((List.range (AngC.nS b)).map (sumT (AngC.nS b)))) := by
  unfold AngC.angE
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  rfl

/-- **The floor entry.** -/
theorem partC_eq (W prec b : ℕ) (X : List ℤ) (a1 a2 a3 : Atom) (h1 : a1.ev X = 2 ^ (b - 1))
    (h2 : a2.ev X = 2 * 2 ^ (b - 1)) (h3 : a3.ev X = 3 * 2 ^ (b - 1)) :
    angEnt W prec b (6 + 3 * AngC.nS b) = (tX a1 a2 a3).tok.map (Atom.ev X) ++
      ((List.range (AngC.nS b)).flatMap (cTerm (AngC.nS b)) ++ ([1, 0, 0, 0] ++
        ((List.range (AngC.nS b)).flatMap cClose ++
          [2, -2 - 3 * (AngC.nS b : ℤ), -1, 0, 6, -1, 0, 0]))) := by
  rw [TE.tok_ev X _ (by simp [TE.NN, tX, vT])]
  rw [angEnt, angE_C, TwinLX.encLE, TwinLX.encWE, encWE_sumL, size_sumL, opd_sumE, opd_add, opd_add]
  simp only [tX, vT, TE.inst, ev_lit_eq, Int.toNat_natCast, h1, h2, h3, List.length_range,
    List.append_assoc, List.cons_append, List.nil_append]
  push_cast; ring_nf

theorem angE_D (W prec b : ℕ) :
    AngC.angE W prec b 0 1 2 (7 + 3 * AngC.nS b) =
      .sub (.sar (.add (.var (2 + 6 + 3 * AngC.nS b)) (.cst 1)) 1)
        (.mul (.cst (2 ^ b)) (.sar (.add (.var (2 + 6 + 3 * AngC.nS b)) (.cst 1)) (b + 1))) := by
  unfold AngC.angE
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The residue entry.** -/
theorem partD_eq (W prec b : ℕ) (X : List ℤ) (aV aPb aB1 : Atom)
    (hV : aV.ev X = ((3 * AngC.nS b + 8 : ℕ) : ℤ)) (hPb : aPb.ev X = 2 ^ b) (hB1 : aB1.ev X = ((b + 1 : ℕ) : ℤ)) :
    (TE.tokLE (tD aV aPb aB1)).map (Atom.ev X) = angEnt W prec b (7 + 3 * AngC.nS b) := by
  have nV : 0 ≤ aV.ev X := by rw [hV]; omega
  have nB : 0 ≤ aB1.ev X := by rw [hB1]; omega
  rw [TE.tokLE_ev X _ (by simp [TE.NN, tD, cT, nV, nB]), angEnt, angE_D]
  have tV : (aV.ev X).toNat = 2 + 6 + 3 * AngC.nS b := by rw [hV]; omega
  have tB : (aB1.ev X).toNat = b + 1 := by rw [hB1]; omega
  simp only [tD, cT, TE.inst, ev_lit_eq, tV, tB, hPb, Int.toNat_one]

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
