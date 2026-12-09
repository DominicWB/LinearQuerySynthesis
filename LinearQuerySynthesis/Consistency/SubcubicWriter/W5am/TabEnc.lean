import LinearQuerySynthesis.Consistency.SubcubicCounts.ColKeptCore
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.Lib
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5s.Enc2

set_option autoImplicit false

/-!
# The let-program of the kept block, encoded

`RecordColumnKept.prog Q k d W` (`ColKeptCore`: `d + 3` numerals, then `3 (d + 1)` fields, each
`cst`, a variable or `cE l = (Q / 4) · geZ W (min l k - 1 - x₀)`) in TwinLX's encoding `encLEs`, written
by one list program (`tabEnc_twin`, work linear in `d`). The expressions are the templates with
atoms (`ConnTwin.SE`, `entT`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open IBC IBC.LP SLC TwinRC TW5 ConnTwin RecordColumnKept

/-! ## One expression `cE l` -/

/-- `cE l` for `l ≠ 0` with atoms: `Q / 4` at level 4, `W - 1` at level 5, `min l k - 1` at level 8. -/
def cES : SE := .mul (.cst (av 4)) (.add (.cst (al 1)) (.sar (.sub (.cst (av 8)) (.var (al 0))) (av 5)))

/-- `[Q, k, W, l]`: the entry `e (cE Q k W l)`. -/
def cEP : LProg :=
  .bind .div (av 0) (al 4) <| .bind .monus (av 2) (al 1) <| .bind .monus (av 3) (av 1) <|
    .bind .sub (av 3) (av 6) <| .bind .monus (av 7) (al 1) <| .bind .eq (av 3) (al 0) <|
      .ite (av 9) (outs [al 1, al 0, al 0, al 0, al 6, al (-1), al 0, al 0]) (outs (entT cES))

theorem op_eq (x y : ℕ) : Op.app .eq (x : ℤ) (y : ℤ) = ((if x = y then 1 else 0 : ℕ) : ℤ) := by
  simp only [Op.app]
  by_cases h : x = y
  · simp [h]
  · simp [h]

theorem cE_twin : ∃ (T : LProg), ∀ (Q k W l : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(Q : ℤ), (k : ℤ), (W : ℤ), (l : ℤ)])
      (fun _ _ => TwinLX.encLE (.e (cE Q k W l))) (fun _ => 80) (fun _ => (Q + k + W + l + 1).size + 8) := by
  refine ⟨cEP, fun Q k W l => ?_⟩
  set cap := Q + k + W + l + 1 with hcap
  let H : Mem → Prop := fun _ => True
  have hH : HM H := hm_true
  let E4 : List ℤ := [(Q : ℤ), (k : ℤ), (W : ℤ), (l : ℤ)]
  let E10 : List ℤ := E4 ++ [((Q / 4 : ℕ) : ℤ), ((W - 1 : ℕ) : ℤ), ((l - k : ℕ) : ℤ), ((min l k : ℕ) : ℤ),
    ((min l k - 1 : ℕ) : ℤ), ((if l = 0 then 1 else 0 : ℕ) : ℤ)]
  have hfl : (if l = 0 then 1 else 0) ≤ cap := by split <;> omega
  have hws1 : (outs [al 1, al 0, al 0, al 0, al 6, al (-1), al 0, al 0]).WS 10 := by
    simp [outs, LProg.WS, Atom.WS]
  have hws2 : (outs (entT cES)).WS 10 :=
    TW5.outs_ws _ (entT_ws (k := 10) (e := cES) (by simp [cES, SE.AtWS, Atom.WS]))
  have hI : IsTwin (.ite (av 9) (outs [al 1, al 0, al 0, al 0, al 6, al (-1), al 0, al 0]) (outs (entT cES))) 10
      (Pin E10 H) (fun _ _ => TwinLX.encLE (.e (cE Q k W l))) (fun _ => 1 + max 16 (2 * (entT cES).length))
      (fun _ => max (TW5.argsLmax [al 1, al 0, al 0, al 0, al 6, al (-1), al 0, al 0]) (TW5.argsLmax (entT cES))) := by
    refine weakC (iteP (E := E10) (H := H) (av 9) (by simp [Atom.WS])
      (fun _ => outsP [al 1, al 0, al 0, al 0, al 6, al (-1), al 0, al 0] (by simp [Atom.WS]))
      (fun _ => outsP (entT cES) (entT_ws (k := 10) (e := cES) (by simp [cES, SE.AtWS, Atom.WS]))) hws1 hws2)
      (fun _ _ _ hp => hp) ?_ (by simp) le_rfl
    by_cases h0 : l = 0
    · subst h0
      simp [E10, E4, Atom.ev, cE, TwinLX.encLE, TwinLX.encWE, TwinLX.opd]
    · have hne : (if l = 0 then 1 else 0 : ℕ) = 0 := by simp [h0]
      have hv : (av 9).ev E10 = 0 := by simp [E10, E4, Atom.ev, hne]
      simp only [hv, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [entT_ev E10 cES (by simp [cES, SE.NN, E10, E4, Atom.ev])]
      congr 2
      simp [cES, SE.inst, E10, E4, Atom.ev, cE, h0, WExp.geZ]
  have hlen : (entT cES).length = 32 := by simp [entT, cES, SE.tmpl, SE.opd]
  refine weakC (bindP (E := E4) (H := H) .div (av 0) (al 4) (by simp [Atom.WS]) trivial (by rfl)
    (s := ((Q / 4 : ℕ) : ℤ)) (by exact op_div Q 4) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .monus (av 2) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((W - 1 : ℕ) : ℤ))
      (by exact op_monus W 1) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .monus (av 3) (av 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((l - k : ℕ) : ℤ))
      (by exact op_monus l k) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .sub (av 3) (av 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl) (s := ((min l k : ℕ) : ℤ))
      (by exact op_min l k) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .monus (av 7) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((min l k - 1 : ℕ) : ℤ))
      (by exact op_monus _ 1) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .eq (av 3) (al 0) (by simp [Atom.WS]) trivial (by rfl) (s := ((if l = 0 then 1 else 0 : ℕ) : ℤ))
      (by exact op_eq l 0) (fit_sz (y := cap) (c := 0) hfl) hI))))))
    (fun _ _ hl hp => ⟨hp, trivial⟩) rfl ?_ ?_
  · rw [hlen]; omega
  · have h2 : TW5.argsLmax [al 1, al 0, al 0, al 0, al 6, al (-1), al 0, al 0] ≤ 6 := by
      simp [TW5.argsLmax, Atom.lmax]
    have h3 : TW5.argsLmax (entT cES) ≤ 6 := by
      simp [TW5.argsLmax, entT, cES, SE.tmpl, SE.opd, SE.size, Atom.lmax]
    have h1 : 1 ≤ 2 := by norm_num
    simp only [max_le_iff]
    omega

/-! ## The let-program -/

/-- Numeral `j` (environment `[Q, k, d, W, d + 3, d + 1, 3 (d + 1), j]`): variables `1`, `2`, then
`cE (j - 2)`. -/
def numB (TC : LProg) : LProg :=
  .bind .eq (av 7) (al 0) <| .bind .eq (av 7) (al 1) <| .bind .monus (av 7) (al 2) <|
    .ite (av 8) (outs [al 6, al 1, al 0, al 0])
      (.ite (av 9) (outs [al 6, al 2, al 0, al 0]) (TC.call 4 11 [av 0, av 1, av 3, av 10]))

/-- Field `u` (environment `[Q, k, d, W, d + 3, d + 1, 3 (d + 1), u]`): `cE (u / 3)`, then
`cE (u / 3 + 1)` or `Q`, then `0`. -/
def fldB (TC : LProg) : LProg :=
  .bind .mod (av 7) (al 3) <| .bind .div (av 7) (al 3) <| .bind .add (av 9) (al 1) <|
    .bind .lt (av 9) (av 2) <| .bind .eq (av 8) (al 0) <| .bind .eq (av 8) (al 1) <|
      .ite (av 12) (TC.call 4 14 [av 0, av 1, av 3, av 9])
        (.ite (av 13)
          (.ite (av 11) (TC.call 4 14 [av 0, av 1, av 3, av 10])
            (outs [al 1, av 0, al 0, al 0, al 6, al (-1), al 0, al 0]))
          (outs [al 1, al 0, al 0, al 0, al 6, al (-1), al 0, al 0]))

/-- `[Q, k, d, W]`: the encoded let-program. -/
def tabEncP (TC : LProg) : LProg :=
  .bind .add (av 2) (al 3) <| .bind .add (av 2) (al 1) <| .bind .mul (al 3) (av 5) <|
    .seq (.loop (av 4) (numB TC)) (.loop (av 6) (fldB TC))

theorem encLEs_prog (Q k d W : ℕ) :
    TwinLX.encLEs ((RecordColumnKept.prog Q k d W).map Refined.LX.LE.e) =
      (List.range (d + 3)).flatMap (fun j => TwinLX.encLE (.e (numE Q k W j))) ++
        (List.range (3 * (d + 1))).flatMap (fun u => TwinLX.encLE (.e (fldE Q k d W u))) := by
  simp only [TwinLX.encLEs, RecordColumnKept.prog, List.map_append, List.flatMap_append, List.flatMap_map]

theorem tabEnc_twin : ∃ (T : LProg) (C : ℕ), ∀ (Q k d W : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(Q : ℤ), (k : ℤ), (d : ℤ), (W : ℤ)])
      (fun _ _ => TwinLX.encLEs ((RecordColumnKept.prog Q k d W).map Refined.LX.LE.e)) (fun _ => C * (d + 1))
      (fun _ => (Q + k + W + 3 * d + 4).size + 8) := by
  obtain ⟨TC, hC⟩ := cE_twin
  refine ⟨tabEncP TC, 800, fun Q k d W => ?_⟩
  set cap := Q + k + W + 3 * d + 4 with hcap
  let H : Mem → Prop := fun _ => True
  have hH : HM H := hm_true
  let E7 : List ℤ := [(Q : ℤ), (k : ℤ), (d : ℤ), (W : ℤ), ((d + 3 : ℕ) : ℤ), ((d + 1 : ℕ) : ℤ),
    ((3 * (d + 1) : ℕ) : ℤ)]
  have hcall : ∀ (l : ℕ) (k' : ℕ) (E : List ℤ) (args : List Atom), args.length = 4 → (∀ a ∈ args, a.WS k') →
      argVals E args = [(Q : ℤ), (k : ℤ), (W : ℤ), (l : ℤ)] → TW5.argsLmax args = 0 → l ≤ 3 * d + 3 →
      IsTwin (TC.call 4 k' args) k' (Pin E H) (fun _ _ => TwinLX.encLE (.e (cE Q k W l))) (fun _ => 80)
        (fun _ => cap.size + 8) := by
    intro l k' E args hl hws hv h0 hlc
    refine weakC (callP (pinEq (H := fun _ => True) (hC Q k W l)) args hl hws (fun m _ => ⟨hv, trivial⟩))
      (fun _ _ _ hp => hp) rfl le_rfl ?_
    rw [h0]
    have : (Q + k + W + l + 1).size ≤ cap.size := size_mono (by omega)
    omega
  -- numerals
  have hN : ∀ j < d + 3, IsTwin (numB TC) 8 (Pin (E7 ++ [(j : ℤ)]) H)
      (fun _ _ => TwinLX.encLE (.e (numE Q k W j))) (fun _ => 90) (fun _ => cap.size + 8) := by
    intro j hj
    let E11 : List ℤ := E7 ++ [(j : ℤ)] ++ [((if j = 0 then 1 else 0 : ℕ) : ℤ), ((if j = 1 then 1 else 0 : ℕ) : ℤ),
      ((j - 2 : ℕ) : ℤ)]
    have hc : IsTwin (TC.call 4 11 [av 0, av 1, av 3, av 10]) 11 (Pin E11 H)
        (fun _ _ => TwinLX.encLE (.e (cE Q k W (j - 2)))) (fun _ => 80) (fun _ => cap.size + 8) :=
      hcall (j - 2) 11 E11 _ rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev, E11, E7])
        (by simp [TW5.argsLmax, Atom.lmax]) (by omega)
    have hws1 : (outs [al 6, al 1, al 0, al 0]).WS 11 := by simp [outs, LProg.WS, Atom.WS]
    have hws2 : (outs [al 6, al 2, al 0, al 0]).WS 11 := by simp [outs, LProg.WS, Atom.WS]
    have hI : IsTwin (.ite (av 8) (outs [al 6, al 1, al 0, al 0])
        (.ite (av 9) (outs [al 6, al 2, al 0, al 0]) (TC.call 4 11 [av 0, av 1, av 3, av 10]))) 11 (Pin E11 H)
        (fun _ _ => TwinLX.encLE (.e (numE Q k W j))) (fun _ => 82) (fun _ => cap.size + 8) := by
      by_cases h0 : j = 0
      · subst h0
        exact weakC (iteT (by simp [Atom.WS]) (by simp [E11, E7, Atom.ev]) (outsP [al 6, al 1, al 0, al 0]
          (by simp [Atom.WS])) ⟨by simp [Atom.WS], hws2, hc.ws⟩) (fun _ _ _ hp => hp)
          (by simp [numE, TwinLX.encLE, TwinLX.encWE, TwinLX.opd, Atom.ev]) (by simp) (by simp [TW5.argsLmax, Atom.lmax])
      by_cases h1 : j = 1
      · subst h1
        exact weakC (iteF (by simp [Atom.WS]) (by simp [E11, E7, Atom.ev])
          (iteT (by simp [Atom.WS]) (by simp [E11, E7, Atom.ev]) (outsP [al 6, al 2, al 0, al 0]
            (by simp [Atom.WS])) hc.ws) hws1) (fun _ _ _ hp => hp)
          (by simp [numE, TwinLX.encLE, TwinLX.encWE, TwinLX.opd, Atom.ev]) (by simp) (by simp [TW5.argsLmax, Atom.lmax])
      · exact weakC (iteF (by simp [Atom.WS]) (by simp [E11, E7, Atom.ev, h0])
          (iteF (by simp [Atom.WS]) (by simp [E11, E7, Atom.ev, h1]) hc hws2) hws1) (fun _ _ _ hp => hp)
          (by simp [numE, h0, h1]) (by omega) le_rfl
    have hfl0 : (if j = 0 then 1 else 0) ≤ cap := by split <;> omega
    have hfl1 : (if j = 1 then 1 else 0) ≤ cap := by split <;> omega
    exact weakC (bindP (E := E7 ++ [(j : ℤ)]) (H := H) .eq (av 7) (al 0) (by simp [Atom.WS]) trivial (by rfl)
      (s := ((if j = 0 then 1 else 0 : ℕ) : ℤ)) (by exact op_eq j 0) (fit_sz (y := cap) (c := 0) hfl0)
      (bindP .eq (av 7) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((if j = 1 then 1 else 0 : ℕ) : ℤ))
        (by exact op_eq j 1) (fit_sz (y := cap) (c := 0) hfl1)
      (bindP .monus (av 7) (al 2) (by simp [Atom.WS]) trivial (by rfl) (s := ((j - 2 : ℕ) : ℤ))
        (by exact op_monus j 2) (fit_sz (y := cap) (c := 0) (by omega)) (rePin rfl hI))))
      (fun _ _ _ hp => hp) rfl (by omega) (by simp only [max_le_iff]; omega)
  -- fields
  have hF : ∀ u < 3 * (d + 1), IsTwin (fldB TC) 8 (Pin (E7 ++ [(u : ℤ)]) H)
      (fun _ _ => TwinLX.encLE (.e (fldE Q k d W u))) (fun _ => 100) (fun _ => cap.size + 8) := by
    intro u hu
    let E14 : List ℤ := E7 ++ [(u : ℤ)] ++ [((u % 3 : ℕ) : ℤ), ((u / 3 : ℕ) : ℤ), ((u / 3 + 1 : ℕ) : ℤ),
      ((if u / 3 < d then 1 else 0 : ℕ) : ℤ), ((if u % 3 = 0 then 1 else 0 : ℕ) : ℤ),
      ((if u % 3 = 1 then 1 else 0 : ℕ) : ℤ)]
    have hc1 : IsTwin (TC.call 4 14 [av 0, av 1, av 3, av 9]) 14 (Pin E14 H)
        (fun _ _ => TwinLX.encLE (.e (cE Q k W (u / 3)))) (fun _ => 80) (fun _ => cap.size + 8) :=
      hcall (u / 3) 14 E14 _ rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev, E14, E7])
        (by simp [TW5.argsLmax, Atom.lmax]) (by omega)
    have hc2 : IsTwin (TC.call 4 14 [av 0, av 1, av 3, av 10]) 14 (Pin E14 H)
        (fun _ _ => TwinLX.encLE (.e (cE Q k W (u / 3 + 1)))) (fun _ => 80) (fun _ => cap.size + 8) :=
      hcall (u / 3 + 1) 14 E14 _ rfl (by simp [Atom.WS]) (by simp [argVals, Atom.ev, E14, E7])
        (by simp [TW5.argsLmax, Atom.lmax]) (by omega)
    have hwQ : (outs [al 1, av 0, al 0, al 0, al 6, al (-1), al 0, al 0]).WS 14 := by
      simp [outs, LProg.WS, Atom.WS]
    have hw0 : (outs [al 1, al 0, al 0, al 0, al 6, al (-1), al 0, al 0]).WS 14 := by
      simp [outs, LProg.WS, Atom.WS]
    have hoQ : IsTwin (outs [al 1, av 0, al 0, al 0, al 6, al (-1), al 0, al 0]) 14 (Pin E14 H)
        (fun _ _ => TwinLX.encLE (.e (.cst (Q : ℤ)))) (fun _ => 16) (fun _ => cap.size + 8) :=
      weakC (outsP _ (by simp [Atom.WS])) (fun _ _ _ hp => hp)
        (by simp [E14, E7, Atom.ev, TwinLX.encLE, TwinLX.encWE, TwinLX.opd]) (by simp)
        (by simp [TW5.argsLmax, Atom.lmax])
    have ho0 : IsTwin (outs [al 1, al 0, al 0, al 0, al 6, al (-1), al 0, al 0]) 14 (Pin E14 H)
        (fun _ _ => TwinLX.encLE (.e (.cst 0))) (fun _ => 16) (fun _ => cap.size + 8) :=
      weakC (outsP _ (by simp [Atom.WS])) (fun _ _ _ hp => hp)
        (by simp [Atom.ev, TwinLX.encLE, TwinLX.encWE, TwinLX.opd]) (by simp)
        (by simp [TW5.argsLmax, Atom.lmax])
    have hI : IsTwin (.ite (av 12) (TC.call 4 14 [av 0, av 1, av 3, av 9])
        (.ite (av 13)
          (.ite (av 11) (TC.call 4 14 [av 0, av 1, av 3, av 10])
            (outs [al 1, av 0, al 0, al 0, al 6, al (-1), al 0, al 0]))
          (outs [al 1, al 0, al 0, al 0, al 6, al (-1), al 0, al 0]))) 14 (Pin E14 H)
        (fun _ _ => TwinLX.encLE (.e (fldE Q k d W u))) (fun _ => 83) (fun _ => cap.size + 8) := by
      have hws3 : (LProg.ite (av 13) (.ite (av 11) (TC.call 4 14 [av 0, av 1, av 3, av 10])
          (outs [al 1, av 0, al 0, al 0, al 6, al (-1), al 0, al 0]))
          (outs [al 1, al 0, al 0, al 0, al 6, al (-1), al 0, al 0])).WS 14 :=
        ⟨by simp [Atom.WS], ⟨by simp [Atom.WS], hc2.ws, hwQ⟩, hw0⟩
      by_cases r0 : u % 3 = 0
      · exact weakC (iteT (by simp [Atom.WS]) (by simp [E14, E7, Atom.ev, r0]) hc1 hws3)
          (fun _ _ _ hp => hp) (by simp [fldE, r0]) (by omega) le_rfl
      by_cases r1 : u % 3 = 1
      · by_cases hl : u / 3 < d
        · exact weakC (iteF (by simp [Atom.WS]) (by simp [E14, E7, Atom.ev, r0])
            (iteT (by simp [Atom.WS]) (by simp [E14, E7, Atom.ev, r1])
              (iteT (by simp [Atom.WS]) (by simp [E14, E7, Atom.ev, hl]) hc2 hwQ) hw0) hc1.ws)
            (fun _ _ _ hp => hp) (by simp [fldE, r1, hl]) (by omega) le_rfl
        · exact weakC (iteF (by simp [Atom.WS]) (by simp [E14, E7, Atom.ev, r0])
            (iteT (by simp [Atom.WS]) (by simp [E14, E7, Atom.ev, r1])
              (iteF (by simp [Atom.WS]) (by simp [E14, E7, Atom.ev, hl]) hoQ hc2.ws) hw0) hc1.ws)
            (fun _ _ _ hp => hp) (by simp [fldE, r1, hl]) (by omega) le_rfl
      · exact weakC (iteF (by simp [Atom.WS]) (by simp [E14, E7, Atom.ev, r0])
          (iteF (by simp [Atom.WS]) (by simp [E14, E7, Atom.ev, r1]) ho0 ⟨by simp [Atom.WS], hc2.ws, hwQ⟩) hc1.ws)
          (fun _ _ _ hp => hp) (by simp [fldE, r0, r1]) (by omega) le_rfl
    have b1 : u % 3 ≤ cap := by have := Nat.mod_lt u (show 0 < 3 by norm_num); omega
    have b2 : u / 3 + 1 ≤ cap := by omega
    have f1 : (if u / 3 < d then 1 else 0) ≤ cap := by split <;> omega
    have f2 : (if u % 3 = 0 then 1 else 0) ≤ cap := by split <;> omega
    have f3 : (if u % 3 = 1 then 1 else 0) ≤ cap := by split <;> omega
    exact weakC (bindP (E := E7 ++ [(u : ℤ)]) (H := H) .mod (av 7) (al 3) (by simp [Atom.WS]) trivial (by rfl)
      (s := ((u % 3 : ℕ) : ℤ)) (by exact op_mod u 3) (fit_sz (y := cap) (c := 0) b1)
      (bindP .div (av 7) (al 3) (by simp [Atom.WS]) trivial (by rfl) (s := ((u / 3 : ℕ) : ℤ))
        (by exact op_div u 3) (fit_sz (y := cap) (c := 0) (by omega))
      (bindP .add (av 9) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((u / 3 + 1 : ℕ) : ℤ))
        (by exact op_add _ 1) (fit_sz (y := cap) (c := 0) b2)
      (bindP .lt (av 9) (av 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
        (s := ((if u / 3 < d then 1 else 0 : ℕ) : ℤ)) (by exact op_lt _ _) (fit_sz (y := cap) (c := 0) f1)
      (bindP .eq (av 8) (al 0) (by simp [Atom.WS]) trivial (by rfl) (s := ((if u % 3 = 0 then 1 else 0 : ℕ) : ℤ))
        (by exact op_eq _ 0) (fit_sz (y := cap) (c := 0) f2)
      (bindP .eq (av 8) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((if u % 3 = 1 then 1 else 0 : ℕ) : ℤ))
        (by exact op_eq _ 1) (fit_sz (y := cap) (c := 0) f3) (rePin rfl hI)))))))
      (fun _ _ _ hp => hp) rfl (by omega) (by simp only [max_le_iff]; omega)
  have hl1 := loopP (hH := hH) (E := E7) (d + 3) (av 4) (by simp [Atom.WS]) rfl (by rfl)
    (by exact Int.toNat_natCast _) _ _ _ (hN 0 (by omega)).ws hN
  have hl2 := loopP (hH := hH) (E := E7) (3 * (d + 1)) (av 6) (by simp [Atom.WS]) rfl (by rfl)
    (by exact Int.toNat_natCast _) _ _ _ (hF 0 (by omega)).ws hF
  have hs := seqC (hH.pin E7) hl1 hl2
  refine weakC (bindP (E := [(Q : ℤ), (k : ℤ), (d : ℤ), (W : ℤ)]) (H := H) .add (av 2) (al 3)
    (by simp [Atom.WS]) trivial (by rfl) (s := ((d + 3 : ℕ) : ℤ)) (by exact op_add d 3)
    (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .add (av 2) (al 1) (by simp [Atom.WS]) trivial (by rfl) (s := ((d + 1 : ℕ) : ℤ))
      (by exact op_add d 1) (fit_sz (y := cap) (c := 0) (by omega))
    (bindP .mul (al 3) (av 5) trivial (by simp [Atom.WS]) (by rfl) (s := ((3 * (d + 1) : ℕ) : ℤ))
      (by exact op_mul 3 (d + 1)) (fit_sz (y := cap) (c := 0) (by omega)) (rePin rfl hs))))
    (fun _ _ _ hp => ⟨hp, trivial⟩) (by rw [encLEs_prog]) ?_ ?_
  · nlinarith
  · simp only [max_le_iff]; omega


end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis

