import LinearQuerySynthesis.Refined.GenPhase
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.LevDT
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

set_option autoImplicit false

/-!
# The template of `LevD`, the column block

* congruence of the gadgets in their tables (`fsqL_congr`, `fmulL_congr`, `faddMulL_congr`: a gadget reads
  its table only at indices below `m`, resp. degrees below `2m - 1`), and of `List.mapM` in `Bld`;
* `colBY_eval`: the template of a column block interprets to `DecC.DPar.colBD`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

namespace DecY

open SLC Gen RT XC YC DecC GenS.DecT

/-! ### Lists and gadgets -/

export _root_.LinearQuerySynthesis.Refined.GenS (range_map_eq_ofFn)

theorem mapM_loop_congr {α β : Type} {f g : α → Bld β} :
    ∀ (l : List α) (acc : List β), (∀ x ∈ l, f x = g x) → List.mapM.loop f l acc = List.mapM.loop g l acc
  | [], _, _ => rfl
  | a :: l, acc, h => by
    simp only [List.mapM.loop]
    rw [h a (by simp)]
    congr 1
    funext b
    exact mapM_loop_congr l _ fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- `List.mapM` in `Bld` reads its function on the members only. -/
theorem mapM_congr' {α β : Type} {f g : α → Bld β} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.mapM f = l.mapM g :=
  mapM_loop_congr l [] h

/-- **A square reads its table at `u < m` only.** -/
theorem fsqL_congr {m : ℕ} {rt rt' : ℕ → ℕ → ℕ → ℤ} {a : ℕ → ℕ} {h : ℕ}
    (H : ∀ u < m, rt u u h = rt' u u h) : fsqL m rt a h = fsqL m rt' a h := by
  unfold fsqL
  congr 2
  exact List.filter_congr fun u hu => by rw [H u (List.mem_range.1 hu)]

/-- **A product reads its reduction table at degrees `d < 2m - 1` and bits `h < m` only.** -/
theorem fmulL_congr {m : ℕ} {rd rd' : ℕ → ℕ → ℤ} {a b : ℕ → ℕ}
    (H : ∀ d < 2 * m - 1, ∀ h < m, rd d h = rd' d h) : fmulL m rd a b = fmulL m rd' a b := by
  unfold fmulL
  congr 1
  funext P
  congr 1
  funext C
  refine mapM_congr' fun h hh => ?_
  congr 2
  exact List.filter_congr fun d hd => by rw [H d (List.mem_range.1 hd) h (List.mem_range.1 hh)]

theorem faddMulL_congr {m : ℕ} {rd rd' : ℕ → ℕ → ℤ} {c a b : ℕ → ℕ}
    (H : ∀ d < 2 * m - 1, ∀ h < m, rd d h = rd' d h) : faddMulL m rd c a b = faddMulL m rd' c a b := by
  unfold faddMulL
  rw [fmulL_congr H]

/-- The reduction table read off the multiplication table of the environment. -/
theorem rd_tab {D : DPar} {pg o : ℕ} {E : Env} (hE : DecOKD D pg o E) (hm : 0 < D.m) {d h : ℕ}
    (hd : d < 2 * D.m - 1) (hh : h < D.m) :
    E.tz 3 ((min d (D.m - 1) * D.m + (d - min d (D.m - 1))) * D.m + h) = D.rd d h :=
  hE.rt _ (by omega) _ (by omega) _ hh

/-! ### One column block (context `[j, t, o', pd, c, oc, pr, pb]`) -/

section ColEval

variable {D : DPar} {pg o : ℕ} {E : Env} (hE : DecOKD D pg o E) (j t ob pd c oc pr pb : ℕ)
include hE

omit hE in
theorem isrY_eval (hb : E.tn 4 j = DPar.bR t) :
    isrY.eval E [j, t, ob, pd, c, oc, pr, pb] = DPar.isrBD t pr := by
  simp only [isrY, YP.eval, YT.eval, AT.eval, G1.eval, bRN, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, hb, DPar.isrBD, bitsA]
  exact range_map_eq_ofFn fun x => rfl

omit hE in
theorem geY_eval : geY.eval E [j, t, ob, pd, c, oc, pr, pb] = DPar.geBD t oc := by
  simp only [geY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.geBD, varsA]
  exact range_map_eq_ofFn fun x => rfl

theorem candY_eval :
    candY.eval E [j, t, ob, pd, c, oc, pr, pb] = D.candBD t (pMF D t ob c pb) c oc := by
  simp only [candY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.candBD, varsA, pMT, nMT, Cmp.sel_eq, hE.m]
  exact range_map_eq_ofFn fun x => rfl

omit hE in
theorem npY_eval : npY.eval E [j, t, ob, pd, c, oc, pr, pb] = DPar.npBD t oc := by
  simp only [npY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.npBD, Cmp.sel_eq]
  refine range_map_eq_ofFn fun x => ?_
  by_cases h : (x : ℕ) = 0 <;> simp only [h, ↓reduceIte]

omit hE in
theorem fsY_eval : fsY.eval E [j, t, ob, pd, c, oc, pr, pb] = DPar.fsBD t oc := by
  simp only [fsY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.fsBD]
  exact range_map_eq_ofFn fun x => rfl

omit hE in
theorem fdY_eval : fdY.eval E [j, t, ob, pd, c, oc, pr, pb] = [DPar.fdED t oc] := by
  simp only [fdY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero]
  rfl

theorem prY_eval : prY.eval E [j, t, ob, pd, c, oc, pr, pb] = D.prBD t (pMF D t ob c pb) oc := by
  simp only [prY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.prBD, varsA, pMT, nMT, Cmp.sel_eq, hE.m]
  exact range_map_eq_ofFn fun x => rfl

theorem rrY_eval : rrY.eval E [j, t, ob, pd, c, oc, pr, pb] = D.rrBD t (pMF D t ob c pb) oc := by
  simp only [rrY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.rrBD, varsA, pMT, nMT, Cmp.sel_eq, hE.m]
  exact range_map_eq_ofFn fun x => rfl

theorem ivY_eval : ivY.eval E [j, t, ob, pd, c, oc, pr, pb] = D.ivBD t c oc := by
  simp only [ivY, YP.eval, NE.eval, hE.m, DPar.ivBD]
  refine range_map_eq_ofFn fun w => ?_
  have hm : 0 < D.m := by
    rcases w with ⟨w, hw⟩
    rcases Nat.eq_zero_or_pos D.m with h | h
    · simp [h] at hw
    · exact h
  have hw : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
  simp only [YT.eval, AT.eval, G1.eval, GC.eval, NE.eval, ZE.eval, rtZ, rdZ, rtI, ivA, oIvAt, oRRAt,
    oPRAt, nMT, List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, Cmp.sel_eq,
    hE.m, varsA]
  by_cases h0 : (w : ℕ) / D.m = 0
  · by_cases h1 : (w : ℕ) % D.m = 0 <;> simp only [h0, h1, ↓reduceIte]
  · by_cases h1 : (w : ℕ) / D.m % 2 = 1
    · simp only [h0, h1, ↓reduceIte]
      congr 1
      exact fsqL_congr fun u hu => hE.rt u hu u hu _ hw
    · simp only [h0, h1, ↓reduceIte]
      congr 1
      exact fmulL_congr fun d hd h hh => rd_tab hE hm hd hh

theorem nrY_eval : nrY.eval E [j, t, ob, pd, c, oc, pr, pb] = D.nrBD t oc := by
  simp only [nrY, YP.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero, nMT, hE.m, DPar.nrBD]
  refine range_map_eq_ofFn fun w => ?_
  have hm : 0 < D.m := by
    rcases w with ⟨w, hw⟩
    rcases Nat.eq_zero_or_pos D.m with h | h
    · simp [h] at hw
    · exact h
  simp only [YT.eval, AT.eval, GC.eval, NE.eval, ZE.eval, rdZ, rtI, oIvAt, oRRAt, oPRAt, nMT,
    List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, hE.m, varsA]
  congr 1
  exact fmulL_congr fun d hd h hh => rd_tab hE hm hd hh

theorem srY_eval : srY.eval E [j, t, ob, pd, c, oc, pr, pb] = D.srBD t (pMF D t ob c pb) oc := by
  simp only [srY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.srBD, pMT, nMT, nXT, oRRAt, oPRAt,
    Cmp.sel_eq, hE.m]
  exact range_map_eq_ofFn fun x => rfl

theorem elY_eval : elY.eval E [j, t, ob, pd, c, oc, pr, pb] = D.elBD t c oc := by
  simp only [elY, YP.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero, nMT, nXT, hE.m, DPar.elBD]
  refine range_map_eq_ofFn fun w => ?_
  have hm : 0 < D.m := by
    rcases w with ⟨w, hw⟩
    rcases Nat.eq_zero_or_pos D.m with h | h
    · simp [h] at hw
    · exact h
  simp only [YT.eval, AT.eval, GC.eval, NE.eval, ZE.eval, rdZ, rtI, oSrAt, oNRAt, oIvAt, oRRAt, oPRAt,
    nMT, List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, hE.m, varsA]
  congr 1
  exact faddMulL_congr fun d hd h hh => rd_tab hE hm hd hh

theorem nwY_eval : nwY.eval E [j, t, ob, pd, c, oc, pr, pb] = D.nwBD t (pMF D t ob c pb) oc := by
  simp only [nwY, YP.eval, YT.eval, AT.eval, G1.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.nwBD, pMT, nMT, nXT, oFdAt, oNRAt,
    oIvAt, oRRAt, oPRAt, oElAt, oSrAt, Cmp.sel_eq, hE.m]
  exact range_map_eq_ofFn fun x => rfl

omit hE in
theorem pcY_eval (hb : E.tn 4 j = DPar.bR t) :
    pcY.eval E [j, t, ob, pd, c, oc, pr, pb] = [DPar.pcED t pr oc] := by
  simp only [pcY, YP.eval, YT.eval, AT.eval, GC.eval, bRN, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, hb, oFdAt]
  rfl

/-- **The template of a column block interprets to the column block of `LevD`.** -/
theorem colBY_eval (hb : E.tn 4 j = DPar.bR t) :
    colBY.eval E [j, t, ob, pd, c, oc, pr, pb] = D.colBD t (pMF D t ob c pb) pr c oc := by
  simp only [colBY, YP.eval, isrY_eval j t ob pd c oc pr pb hb, geY_eval (E := E), candY_eval hE,
    npY_eval (E := E), fsY_eval (E := E), fdY_eval (E := E), prY_eval hE, rrY_eval hE, ivY_eval hE,
    nrY_eval hE, srY_eval hE, elY_eval hE, nwY_eval hE, pcY_eval j t ob pd c oc pr pb hb, DPar.colBD,
    List.append_assoc, List.cons_append, List.nil_append]

end ColEval

end DecY

end YGen

end Refined

end LinearQuerySynthesis
