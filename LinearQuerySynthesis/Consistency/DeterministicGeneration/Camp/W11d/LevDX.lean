import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.LevDX1
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.LevDT
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

set_option autoImplicit false

/-!
# The template of `LevD` interprets to `LevD`

* `bodyY_eval`: a round (`DecC.DPar.rdBD`);
* **`levDY_eval`**: in an environment that fits the decoder (`DecOKD`), the template `levDY` is
  `DecC.DPar.LevD pg o`, entry for entry (every block's arguments, gates and outputs).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

namespace DecY

open SLC Gen RT XC YC DecC GenS.DecT

/-! ### A round (context `[j, t, o', pd]`) -/

section RoundEval

variable {D : DPar} {pg o : ℕ} {E : Env} (hE : DecOKD D pg o E) (j ob pd : ℕ)
include hE

theorem sY_eval : sY.eval E [j, D.tt j, ob, pd] = D.sBD j o pd ob := by
  simp only [sY, YP.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero, DPar.sBD, nST, hE.m]
  refine range_map_eq_ofFn fun w => ?_
  have hw : (w : ℕ) < 2 * D.tt j * D.m := w.2
  have hm : 0 < D.m := pos_of_lt_mul hw
  have hu : (w : ℕ) / D.m / 2 < D.L := by
    have h1 : (w : ℕ) / D.m < 2 * D.tt j := by rw [Nat.div_lt_iff_lt_mul hm]; exact hw
    have := tt_le_L D j
    omega
  have hh : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
  have hfil : (List.range (NE.eval E [j, D.tt j, ob, pd, (w : ℕ)] Sp)).filter
      (fun u => decide (ZE.eval E [j, D.tt j, ob, pd, (w : ℕ), u] bnS = 1)) =
      (List.range D.s).filter fun i => decide (D.bn ((w : ℕ) / D.m / 2) ((w : ℕ) % D.m) i = 1) := by
    simp only [NE.eval, hE.s]
    exact List.filter_congr fun i hi => by
      simp only [bnS, bnI, ZE.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero, hE.m, hE.s,
        hE.bn _ hu _ hh i (List.mem_range.1 hi)]
  simp only [YT.eval, AT.eval, G1.eval, cntF, List.cons_append, List.nil_append]
  rw [hfil]
  simp only [NE.eval, ZE.eval, rtZ, rtI, sA, List.getD_cons_succ, List.getD_cons_zero, Cmp.sel_eq, hE.m,
    hE.eo, bitsA, varsA]
  by_cases h0 : (w : ℕ) / D.m % 2 = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    exact congrArg (YC.bc1 _) (fsqL_congr fun u hu => hE.rt u hu u hu _ hh)

theorem colY_eval (hb : E.tn 4 j = DPar.bR (D.tt j)) (c : ℕ) :
    colY.eval E [j, D.tt j, ob, pd, c] =
      D.colBD (D.tt j) (D.pMc j ob c) (D.prc j ob c) c (D.oCl j ob c) := by
  simp only [colY, YP.eval, List.cons_append, List.nil_append]
  have e1 : (oClT (.lv 4)).eval E [j, D.tt j, ob, pd, c] = D.oCl j ob c := by
    simpa using oClT_eval hE.toDecOK j ob pd c []
  rw [e1]
  have e2 : (NE.ite .eq (.lv 4) (.lit 0) (.add OB nST) (oRoAt (oClT (.sub (.lv 4) (.lit 1))))).eval E
      [j, D.tt j, ob, pd, c, D.oCl j ob c] = D.prc j ob c := by
    simp only [NE.eval, Cmp.sel_eq, List.getD_cons_succ, List.getD_cons_zero, nST, hE.m,
      oRoAt, oNwAt, oElAt, oSrAt, oNRAt, oIvAt, oRRAt, oPRAt, nMT, nXT,
      oClT_eval' hE.toDecOK j ob (.sub (.lv 4) (.lit 1)) [j, D.tt j, ob, pd, c, D.oCl j ob c] rfl rfl]
    unfold DPar.prc
    rfl
  rw [e2]
  have e3 : (oNwAt (oClT (.sub (.lv 4) (.lit 1)))).eval E
      [j, D.tt j, ob, pd, c, D.oCl j ob c, D.prc j ob c] = D.oNw (D.tt j) (D.oCl j ob (c - 1)) := by
    simp only [NE.eval, List.getD_cons_succ, List.getD_cons_zero, hE.m,
      oNwAt, oElAt, oSrAt, oNRAt, oIvAt, oRRAt, oPRAt, nMT, nXT,
      oClT_eval' hE.toDecOK j ob (.sub (.lv 4) (.lit 1)) [j, D.tt j, ob, pd, c, D.oCl j ob c, D.prc j ob c]
        rfl rfl]
  rw [e3]
  exact colBY_eval hE j (D.tt j) ob pd c _ _ _ hb

omit hE in
theorem colsBD_eq (o' : ℕ) : ∀ c, D.colsBD j o' c =
    ((List.range c).map fun c' => D.colBD (D.tt j) (D.pMc j o' c') (D.prc j o' c') c' (D.oCl j o' c')).flatten
  | 0 => rfl
  | c + 1 => by
    rw [DPar.colsBD, colsBD_eq o' c, List.range_succ, List.map_append, List.flatten_append]
    simp

theorem colsY_eval (hb : E.tn 4 j = DPar.bR (D.tt j)) :
    colsY.eval E [j, D.tt j, ob, pd] = D.colsBD j ob (D.tt j + 1) := by
  simp only [colsY, YP.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero, List.cons_append,
    List.nil_append]
  rw [colsBD_eq]
  congr 1
  exact List.map_congr_left fun c _ => colY_eval hE j ob pd hb c

omit hE in
theorem zeroY_eval : zeroY.eval E [j, D.tt j, ob, pd] = [bcE [] (pure [])] := by
  simp only [zeroY, YP.eval, YT.eval, AT.eval, GC.eval]

theorem apY_eval : apY.eval E [j, D.tt j, ob, pd] = D.apBD j ob := by
  simp only [apY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.apBD, Cmp.sel_eq]
  refine range_map_eq_ofFn fun k => ?_
  by_cases h : (k : ℕ) = 0
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, oTT, oFdAt, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
      oClT_eval' hE.toDecOK j ob _ [j, D.tt j, ob, pd, ↑k] rfl rfl]

theorem fnY_eval : fnY.eval E [j, D.tt j, ob, pd] = D.fnBD j ob := by
  simp only [fnY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.fnBD, oTT, oFdAt]
  refine range_map_eq_ofFn fun k => ?_
  simp only [oClT_eval' hE.toDecOK j ob _ [j, D.tt j, ob, pd, ↑k] rfl rfl, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero]

theorem e2Y_eval : e2Y.eval E [j, D.tt j, ob, pd] = D.e2BD j ob := by
  simp only [e2Y, YP.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero, nMT, hE.m, hE.s, DPar.e2BD]
  refine range_map_eq_ofFn fun w => ?_
  have hw : (w : ℕ) < D.s * ((D.tt j + 1) * D.m) := w.2
  have hm : 0 < D.m := by
    rcases Nat.eq_zero_or_pos D.m with h' | h'
    · simp [h'] at hw
    · exact h'
  have hnm : 0 < (D.tt j + 1) * D.m := Nat.mul_pos (Nat.succ_pos _) hm
  have hi : (w : ℕ) / ((D.tt j + 1) * D.m) < D.s := by rw [Nat.div_lt_iff_lt_mul hnm]; exact hw
  have hts := tt_le_s D j
  have hy : (w : ℕ) / D.m % (D.tt j + 1) < D.tt j + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hk : (w : ℕ) / D.m % (D.tt j + 1) < D.s + 1 := by omega
  have hh : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
  have hmin : D.tt j + 1 - (D.tt j + 1 - (w : ℕ) / D.m % (D.tt j + 1)) = (w : ℕ) / D.m % (D.tt j + 1) :=
    Nat.sub_sub_self (Nat.le_of_lt hy)
  simp only [YT.eval, AT.eval, G1.eval, yE2B, yE2, ZE.eval, NE.eval, caI, cmI, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, hmin, hE.m, hE.s, hE.ca _ hi _ hk _ hh, DPar.pMc,
    Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, oNwAt, oElAt, oSrAt, oNRAt, oIvAt, oRRAt, oPRAt,
    nMT, nXT, oClT_eval' hE.toDecOK j ob, varsA]
  refine congrArg (YC.bc1 _) (congrArg (linL _) (List.filter_congr fun q hq => ?_))
  have hq : q / D.m < D.s + 1 := by
    have := (Nat.div_lt_iff_lt_mul hm).2 (List.mem_range.1 hq)
    omega
  rw [hE.cm _ hi _ hq _ (Nat.mod_lt _ hm) _ hh]

theorem zY_eval : zY.eval E [j, D.tt j, ob, pd] = D.zBD j ob := by
  simp only [zY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.zBD, hE.m, hE.s,
    oE2T, oFnT, oTT, oClT_eval' hE.toDecOK j ob, varsA]
  exact range_map_eq_ofFn fun w => rfl

theorem hY_eval : hY.eval E [j, D.tt j, ob, pd] = D.hBD j ob := by
  simp only [hY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.hBD, hE.m, hE.s,
    oZT, oE2T, oFnT, oTT, nMT, oClT_eval' hE.toDecOK j ob, varsA]
  exact range_map_eq_ofFn fun i => rfl

theorem dY_eval : dY.eval E [j, D.tt j, ob, pd] = D.dBD j pd ob := by
  simp only [dY, YP.eval, YT.eval, AT.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.dBD, hE.m, hE.s,
    oHT, oZT, oE2T, oFnT, oTT, nMT, oClT_eval' hE.toDecOK j ob, bitsA]
  exact range_map_eq_ofFn fun i => rfl

/-- **The template of a round interprets to round `j` of `LevD`.** -/
theorem bodyY_eval (hj : j ≤ D.L) : bodyY.eval E [j, D.tt j, ob, pd] = D.rdBD j o pd ob := by
  simp only [bodyY, YP.eval, sY_eval hE, zeroY_eval (E := E), colsY_eval hE j ob pd (hE.bR j hj),
    apY_eval hE, fnY_eval hE, e2Y_eval hE, zY_eval hE, hY_eval hE, dY_eval hE, DPar.rdBD,
    List.append_assoc, List.cons_append, List.nil_append]

end RoundEval

/-! ### The decoder -/

section LevEval

variable {D : DPar} {pg o : ℕ} {E : Env} (hE : DecOKD D pg o E)
include hE

theorem roundY_eval {j : ℕ} (hj : j ≤ D.L) :
    roundY.eval E [j] = D.rdBD j o (D.pdR o j) (D.oR0 o + D.oRd j) := by
  simp only [roundY, YP.eval, NE.eval, List.getD_cons_zero, List.cons_append, List.nil_append,
    hE.tt j hj, hE.oR0, hE.oRd j (by omega), hE.pdR j (by omega)]
  exact bodyY_eval hE j _ _ hj

omit hE in
theorem rdsBD_eq : ∀ j, D.rdsBD o j =
    ((List.range j).map fun j' => D.rdBD j' o (D.pdR o j') (D.oR0 o + D.oRd j')).flatten
  | 0 => rfl
  | j + 1 => by
    rw [DPar.rdsBD, rdsBD_eq j, List.range_succ, List.map_append, List.flatten_append]
    simp

theorem rdsY_eval : rdsY.eval E [] = D.rdsBD o (D.L + 1) := by
  simp only [rdsY, YP.eval, NE.eval, hE.L, List.nil_append]
  rw [rdsBD_eq]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  exact roundY_eval hE (by omega)

theorem wvY_eval : wvY.eval E [] = D.wvBD pg := by
  simp only [wvY, YP.eval, NE.eval, List.nil_append, DPar.wvBD, hE.nW]
  refine range_map_eq_ofFn fun w => ?_
  have hw : (w : ℕ) < D.L * D.m := w.2
  have hm : 0 < D.m := pos_of_lt_mul hw
  have hu : (w : ℕ) / D.m < D.L := by rw [Nat.div_lt_iff_lt_mul hm]; exact hw
  simp only [YT.eval, AT.eval, GC.eval, euN, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, hE.m, hE.epg, hE.eu _ hu, bitsA]

theorem d0Y_eval : d0Y.eval E [] = D.d0BD := by
  simp only [d0Y, YP.eval, YT.eval, AT.eval, GC.eval, NE.eval, DPar.d0BD, hE.s]
  exact range_map_eq_ofFn fun _ => rfl

theorem cuY_eval : cuY.eval E [] = D.cuBD pg o := by
  have hL1 := hE.pdR (D.L + 1) le_rfl
  simp only [cuY, YP.eval, NE.eval, List.nil_append, DPar.cuBD, hE.nW]
  refine range_map_eq_ofFn fun w => ?_
  have hw : (w : ℕ) < D.L * D.m := w.2
  have hm : 0 < D.m := pos_of_lt_mul hw
  have hu : (w : ℕ) / D.m < D.L := by rw [Nat.div_lt_iff_lt_mul hm]; exact hw
  have hh : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
  have hfil : (List.range (NE.eval E [(w : ℕ)] Sp)).filter
      (fun u => decide (ZE.eval E [(w : ℕ), u] bnC = 1)) =
      (List.range D.s).filter fun i => decide (D.bn ((w : ℕ) / D.m) ((w : ℕ) % D.m) i = 1) := by
    simp only [NE.eval, hE.s]
    exact List.filter_congr fun i hi => by
      simp only [bnC, bnI, ZE.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero, hE.m, hE.s,
        hE.bn _ hu _ hh i (List.mem_range.1 hi)]
  simp only [YT.eval, AT.eval, G1.eval, cntF, List.cons_append, List.nil_append]
  rw [hfil]
  simp only [euN, pdL, NE.eval, List.getD_cons_succ, List.getD_cons_zero, hE.m, hE.epg, hE.L,
    hE.eu _ hu, hL1, bitsA]

theorem finY_eval : finY.eval E [] = D.finBD pg o := by
  have hL1 := hE.pdR (D.L + 1) le_rfl
  have hF : (YP.ofFn Sp fFY).eval E [] = List.ofFn fun i : Fin D.s =>
      bc1 (bitsA (D.pdR o (D.L + 1) + i) (D.L + 1)) (orL (List.range (D.L + 1))) := by
    simp only [YP.eval, fFY, YT.eval, AT.eval, G1.eval, NE.eval, pdL, List.getD_cons_zero,
      List.cons_append, List.nil_append, hE.L, hE.s, hL1, bitsA]
    exact range_map_eq_ofFn fun i => rfl
  have e : finY.eval E [] = [fAY.eval E []] ++ ([fBY.eval E []] ++ [fCY.eval E []]) ++ cuY.eval E [] ++
      [fDY.eval E []] ++ (YP.ofFn Sp fFY).eval E [] := rfl
  rw [e, hF, cuY_eval hE]
  simp only [fAY, fBY, fCY, fDY, YT.eval, AT.eval, G1.eval, GC.eval, NE.eval, pdL, List.getD_cons_zero,
    List.getD_cons_succ, List.cons_append, List.nil_append, List.append_assoc, hE.L, hE.s, hE.nW, hE.bS,
    hE.oFi, hE.es, hE.epg, hL1, DPar.finBD, bitsA, varsA]

/-- **The template of the bit-level decoder interprets to `LevD`**: in an environment that fits the
decoder, `levDY` is `DecC.DPar.LevD pg o`. -/
theorem levDY_eval : levDY.eval E [] = D.LevD pg o := by
  simp only [levDY, YP.eval, wvY_eval hE, d0Y_eval hE, rdsY_eval hE, finY_eval hE, DPar.LevD,
    List.append_assoc]

end LevEval

end DecY

end YGen

end Refined

end LinearQuerySynthesis
