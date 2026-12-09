import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat2
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMList
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-! # `matP` on `rng`, `rng'`, `rep` -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

variable {Y : GLay} {G : GPar}

theorem matP_rng (H : GHyp Y G) (n j d A Lr Q : ℕ) (m : NE) : MatOk Y G n j d A Lr Q (.rng m) := by
  intro c₀ ns ls s q acc hn hj hnD hjD hdD hc0 hLr hQ hA hc hok _ hvb hq hqZ hLs hacc hfit
  have hev : (GlW.rng m).eval G.E c₀ ns ls = List.range (m.eval G.E ns) := rfl
  rw [hev] at hfit ⊢
  simp only [List.length_range] at hfit ⊢
  have hfit2 := H.fit
  simp only [GLay.OL, GLay.LL, GLay.S, GLay.OA, GLay.XA, GLay.YA, GLay.LA, GLay.AA, GLay.BB] at hLr hQ hA hfit2
  have hnc : Y.ns 0 + n ≤ Y.BB := by simp only [GLay.ns, GLay.BB]; omega
  obtain ⟨a1, a2, a3, a4⟩ := callN_spec H hn hnc hok hc.env hc.nsC (S_lt_BB hdD (by omega) : Y.S d 9 < Y.BB)
  generalize hs1 : ((Y.callN n m (Y.ns 0) (Y.S d 9)).run s).val = s1 at a1 a3
  have hq1 : s1.reg Q = q := by rw [a3.1 _ (by simp only [GLay.S, GLay.BB]; omega)]; exact hq
  have hL1 : s1.reg Lr = acc.length := by rw [a3.1 _ (by simp only [GLay.S, GLay.BB]; omega)]; exact hLs
  have hacc1 : LStore s1 A 0 acc := fun i hi => by rw [a3.2.1 A (fun h => h)]; exact hacc i hi
  obtain ⟨p1, p2, p3, p4, p5⟩ := takeLoop (Rb := fun r => r < 0) H (n := n) (d := d) (A := A) (Lr := Lr) (Q := Q)
    (L := Y.S d 9) (x := Y.S d 9) (body := mv (Y.S d 9) (Y.ns n)) (fun u => u) (4 * cB G.Z)
    (t := s1) (q := q) (len := m.eval G.E ns) (acc := acc) hnD hdD
    (by simp only [GLay.BB]; omega) (by simp only [GLay.S, GLay.BB]; omega) (by simp only [GLay.BB]; omega)
    (by simp only [GLay.S, GLay.BB]; omega) (by simp only [GLay.AA]; omega)
    (by simp only [GLay.S]; omega) (by simp only [GLay.S]; omega) (by omega) (by simp only [GLay.ns]; omega)
    (by simp only [GLay.S]; omega) (by simp only [GLay.S, GLay.ns]; omega) (by simp only [GLay.S, GLay.ns]; omega)
    (by simp only [GLay.S]; omega) (by simp only [GLay.ns]; omega) (Nat.not_lt_zero _) (Nat.not_lt_zero _) (Nat.not_lt_zero _) hq1 a1 hqZ a2 hL1 hacc1 hfit
    (fun u hu => by omega)
    (fun u hu t' ho hru => by
      refine ⟨by rw [mv_run, sR_self, hru],
        by rw [mv_run]; exact ((Only.setReg t' _ _).mono (fun x h => Or.inl h) (fun _ h => h)), ?_⟩
      exact mv_cost_le (lt_Z_of_BB H (S_lt_BB hdD (by omega)).le) (lt_Z_of_BB H (ns_lt_BB (by omega)).le)
        (by rw [hru]; simp; omega))
  have hrun : ((Y.matP n j d A Lr Q (.rng m)).run s).val = ((Prog.seq (Y.takeP d Q (Y.S d 9))
      (forM (Y.S d 8) (Y.ns n) (.seq (mv (Y.S d 9) (Y.ns n)) (pushA A Lr (Y.S d 9))))).run s1).val := by
    rw [← hs1]; rfl
  have hcost : ((Y.matP n j d A Lr Q (.rng m)).run s).cost = ((Y.callN n m (Y.ns 0) (Y.S d 9)).run s).cost +
      ((Prog.seq (Y.takeP d Q (Y.S d 9))
      (forM (Y.S d 8) (Y.ns n) (.seq (mv (Y.S d 9) (Y.ns n)) (pushA A Lr (Y.S d 9))))).run s1).cost := by
    rw [← hs1]; rfl
  rw [hrun, hcost]
  refine ⟨by rw [List.take_range]; rw [List.map_id'] at p1; exact p1, p2, p3, (a3.trans p4).mono (fun x hx => by
      simp only [WM, GLay.S, GLay.ns] at hx ⊢; omega) (fun _ h => by revert h; simp), ?_⟩
  simp only [wmcP]
  have e1 : min q (m.eval G.E ns) * (4 * cB G.Z + 13 * cB G.Z) = 17 * (cB G.Z * min q (m.eval G.E ns)) := by ring
  have e2 : 24 * cB G.Z * (min q (m.eval G.E ns) + 1) = 24 * (cB G.Z * min q (m.eval G.E ns)) + 24 * cB G.Z := by ring
  rw [e1] at p5; rw [e2]; omega

set_option maxHeartbeats 1000000 in
theorem matP_rng' (H : GHyp Y G) (n j d A Lr Q : ℕ) (x m : NE) : MatOk Y G n j d A Lr Q (.rng' x m) := by
  intro c₀ ns ls s q acc hn hj hnD hjD hdD hc0 hLr hQ hA hc hok _ hvb hq hqZ hLs hacc hfit
  have hev : (GlW.rng' x m).eval G.E c₀ ns ls = List.range' (x.eval G.E ns) (m.eval G.E ns) := rfl
  rw [hev] at hfit ⊢
  simp only [List.length_range'] at hfit ⊢
  have hfit2 := H.fit
  simp only [GLay.OL, GLay.LL, GLay.S, GLay.OA, GLay.XA, GLay.YA, GLay.LA, GLay.AA, GLay.BB] at hLr hQ hA hfit2
  have hnc : Y.ns 0 + n ≤ Y.BB := by simp only [GLay.ns, GLay.BB]; omega
  obtain ⟨a1, a2, a3, a4⟩ := callN_spec H hn hnc hok.1 hc.env hc.nsC (S_lt_BB hdD (by omega) : Y.S d 10 < Y.BB)
  have hc1 : GCtx Y G c₀ ns ls ((Y.callN n x (Y.ns 0) (Y.S d 10)).run s).val := hc.of_only a3 H.ga hc0
    (fun z hz h => by simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hz h; omega)
    (fun _ _ h => h)
  generalize hs1 : ((Y.callN n x (Y.ns 0) (Y.S d 10)).run s).val = s1 at a1 a3 hc1
  obtain ⟨b1, b2, b3, b4⟩ := callN_spec H hn hnc hok.2.1 hc1.env hc1.nsC (S_lt_BB hdD (by omega) : Y.S d 9 < Y.BB)
  generalize hs2 : ((Y.callN n m (Y.ns 0) (Y.S d 9)).run s1).val = s2 at b1 b3
  have ho12 := a3.trans b3
  have hq2 : s2.reg Q = q := by rw [ho12.1 _ (by simp only [GLay.S, GLay.BB]; omega)]; exact hq
  have hL2 : s2.reg Lr = acc.length := by rw [ho12.1 _ (by simp only [GLay.S, GLay.BB]; omega)]; exact hLs
  have hacc2 : LStore s2 A 0 acc := fun i hi => by rw [ho12.2.1 A (fun h => by revert h; simp)]; exact hacc i hi
  have h10 : s2.reg (Y.S d 10) = (x.eval G.E ns : ℤ) := by
    rw [b3.1 _ (by simp only [GLay.S, GLay.BB]; omega)]; exact a1
  obtain ⟨p1, p2, p3, p4, p5⟩ := takeLoop (Rb := fun r => r < 0) H (n := n) (d := d) (A := A) (Lr := Lr) (Q := Q)
    (L := Y.S d 9) (x := Y.S d 9) (body := opr .add (Y.S d 9) (Y.S d 10) (Y.ns n)) (fun u => x.eval G.E ns + u)
    (4 * cB G.Z) (t := s2) (q := q) (len := m.eval G.E ns) (acc := acc) hnD hdD
    (by simp only [GLay.BB]; omega) (by simp only [GLay.S, GLay.BB]; omega) (by simp only [GLay.BB]; omega)
    (by simp only [GLay.S, GLay.BB]; omega) (by simp only [GLay.AA]; omega)
    (by simp only [GLay.S]; omega) (by simp only [GLay.S]; omega) (by omega) (by simp only [GLay.ns]; omega)
    (by simp only [GLay.S]; omega) (by simp only [GLay.S, GLay.ns]; omega) (by simp only [GLay.S, GLay.ns]; omega)
    (by simp only [GLay.S]; omega) (by simp only [GLay.ns]; omega) (Nat.not_lt_zero _) (Nat.not_lt_zero _) (Nat.not_lt_zero _) hq2 b1 hqZ b2 hL2 hacc2 hfit
    (fun u hu => by show x.eval G.E ns + u < 2 ^ G.Z; have := hok.2.2; omega)
    (fun u hu t' ho hru => by
      have h10' : t'.reg (Y.S d 10) = (x.eval G.E ns : ℤ) := by
        rw [ho.1 _ (by simp only [GLay.S, GLay.ns]; omega)]; exact h10
      refine ⟨by rw [opr_run, sR_self, h10', hru]; simp [Op.app],
        by rw [opr_run]; exact ((Only.setReg t' _ _).mono (fun z h => Or.inl h) (fun _ h => h)), ?_⟩
      have := hok.2.2
      exact opr_cost_le (lt_Z_of_BB H (S_lt_BB hdD (by omega)).le) (lt_Z_of_BB H (S_lt_BB hdD (by omega)).le)
        (lt_Z_of_BB H (ns_lt_BB (by omega)).le) (by rw [h10']; simp; omega) (by rw [hru]; simp; omega)
        (by rw [h10', hru]; simp only [Op.app]; rw [← Nat.cast_add, Int.natAbs_natCast]; omega))
  have hrun : ((Y.matP n j d A Lr Q (.rng' x m)).run s).val = ((Prog.seq (Y.takeP d Q (Y.S d 9))
      (forM (Y.S d 8) (Y.ns n) (.seq (opr .add (Y.S d 9) (Y.S d 10) (Y.ns n)) (pushA A Lr (Y.S d 9))))).run s2).val := by
    rw [← hs2, ← hs1]; rfl
  have hcost : ((Y.matP n j d A Lr Q (.rng' x m)).run s).cost = ((Y.callN n x (Y.ns 0) (Y.S d 10)).run s).cost +
      (((Y.callN n m (Y.ns 0) (Y.S d 9)).run s1).cost + ((Prog.seq (Y.takeP d Q (Y.S d 9))
      (forM (Y.S d 8) (Y.ns n) (.seq (opr .add (Y.S d 9) (Y.S d 10) (Y.ns n)) (pushA A Lr (Y.S d 9))))).run s2).cost) := by
    rw [← hs2, ← hs1]; rfl
  rw [hrun, hcost]
  refine ⟨?_, p2, p3, (ho12.trans p4).mono (fun z hz => by
      simp only [WM, GLay.S, GLay.ns] at hz ⊢; omega) (fun _ h => by revert h; simp), ?_⟩
  · rw [List.range'_eq_map_range, ← List.map_take, List.take_range]; exact p1
  · simp only [wmcP]
    have e1 : min q (m.eval G.E ns) * (4 * cB G.Z + 13 * cB G.Z) = 17 * (cB G.Z * min q (m.eval G.E ns)) := by ring
    have e2 : 32 * cB G.Z * (min q (m.eval G.E ns) + 1) = 32 * (cB G.Z * min q (m.eval G.E ns)) + 32 * cB G.Z := by
      ring
    rw [e1] at p5; rw [e2]; omega

set_option maxHeartbeats 1000000 in
theorem matP_rep (H : GHyp Y G) (n j d A Lr Q : ℕ) (m : NE) (e : GlE) : MatOk Y G n j d A Lr Q (.rep m e) := by
  intro c₀ ns ls s q acc hn hj hnD hjD hdD hc0 hLr hQ hA hc hok _ hvb hq hqZ hLs hacc hfit
  have hev : (GlW.rep m e).eval G.E c₀ ns ls = List.replicate (m.eval G.E ns) (e.eval G.E ns ls) := rfl
  rw [hev] at hfit ⊢
  simp only [List.length_replicate] at hfit ⊢
  have hfit2 := H.fit
  simp only [GLay.OL, GLay.LL, GLay.S, GLay.OA, GLay.XA, GLay.YA, GLay.LA, GLay.AA, GLay.BB] at hLr hQ hA hfit2
  have hnc : Y.ns 0 + n ≤ Y.BB := by simp only [GLay.ns, GLay.BB]; omega
  obtain ⟨a1, a2, a3, a4⟩ := callN_spec H hn hnc hok.1 hc.env hc.nsC (S_lt_BB hdD (by omega) : Y.S d 9 < Y.BB)
  have hc1 : GCtx Y G c₀ ns ls ((Y.callN n m (Y.ns 0) (Y.S d 9)).run s).val := hc.of_only a3 H.ga hc0
    (fun z hz h => by simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hz h; omega)
    (fun _ _ h => h)
  generalize hs1 : ((Y.callN n m (Y.ns 0) (Y.S d 9)).run s).val = s1 at a1 a3 hc1
  have hq1 : s1.reg Q = q := by rw [a3.1 _ (by simp only [GLay.S, GLay.BB]; omega)]; exact hq
  obtain ⟨k1, k2, k3, k4⟩ := takeP_spec H (Q := Q) (L := Y.S d 9) hdD (by simp only [GLay.BB]; omega)
    (by simp only [GLay.S, GLay.BB]; omega) (by simp only [GLay.S]; omega) hq1 a1 hqZ a2
  have hc2 : GCtx Y G c₀ ns ls ((Y.takeP d Q (Y.S d 9)).run s1).val := hc1.of_only k3 H.ga hc0
    (fun z hz h => by simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S] at hz h; omega)
    (fun _ _ h => h)
  generalize hs2 : ((Y.takeP d Q (Y.S d 9)).run s1).val = s2 at k1 k2 k3 hc2
  obtain ⟨c1, c2, c3, c4⟩ := codeE_spec H (d := d) (r := Y.S d 9) e hc2 hn hj (by omega) hjD hdD hok.2 hvb
    (S_lt_BB hdD (by omega))
  generalize hs3 : ((Y.codeE n j d e (Y.S d 9)).run s2).val = s3 at c1 c3
  have ho123 := (a3.trans k3).trans c3
  have h8 : s3.reg (Y.S d 8) = (min q (m.eval G.E ns) : ℕ) := by
    rw [c3.1 _ (by simp only [GLay.S, GLay.BB]; omega)]; exact k1
  have hL3 : s3.reg Lr = acc.length := by rw [ho123.1 _ (by simp only [GLay.S, GLay.BB] at *; omega)]; exact hLs
  have hacc3 : LStore s3 A 0 acc := fun i hi => by rw [ho123.2.1 A (fun h => by revert h; simp)]; exact hacc i hi
  have hQ3 : s3.reg Q = (q - min q (m.eval G.E ns) : ℕ) := by
    rw [c3.1 _ (by simp only [GLay.S, GLay.BB]; omega)]; exact k2
  obtain ⟨p1, p2, p3, p4, p5⟩ := pushLoop (Rb := fun r => r < 0) H (rc := Y.S d 8) (ru := Y.ns n) (x := Y.S d 10)
    (A := A) (Lr := Lr) (body := mv (Y.S d 10) (Y.S d 9)) (fun _ => e.eval G.E ns ls) (4 * cB G.Z) (s := s3)
    (cnt := min q (m.eval G.E ns)) (acc := acc) (S_lt_BB hdD (by omega)).le (ns_lt_BB (by omega)).le
    (S_lt_BB hdD (by omega)).le (by simp only [GLay.BB]; omega) (by simp only [GLay.AA]; omega)
    (by simp only [GLay.S, GLay.ns]; omega) (by simp only [GLay.ns]; omega) (by simp only [GLay.S]; omega)
    (by simp only [GLay.S, GLay.ns]; omega) (Nat.not_lt_zero _) (Nat.not_lt_zero _) h8 hfit hL3 hacc3 (fun _ _ => c2)
    (fun u hu t' ho hru => by
      have h9 : t'.reg (Y.S d 9) = (e.eval G.E ns ls : ℤ) := by
        rw [ho.1 _ (by simp only [GLay.S, GLay.ns]; omega)]; exact c1
      refine ⟨by rw [mv_run, sR_self, h9],
        by rw [mv_run]; exact ((Only.setReg t' _ _).mono (fun x h => Or.inl h) (fun _ h => h)), ?_⟩
      exact mv_cost_le (lt_Z_of_BB H (S_lt_BB hdD (by omega)).le) (lt_Z_of_BB H (S_lt_BB hdD (by omega)).le)
        (by rw [h9]; simpa using c2))
  have hrun : ((Y.matP n j d A Lr Q (.rep m e)).run s).val =
      ((forM (Y.S d 8) (Y.ns n) (.seq (mv (Y.S d 10) (Y.S d 9)) (pushA A Lr (Y.S d 10)))).run s3).val := by
    rw [← hs3, ← hs2, ← hs1]; rfl
  have hcost : ((Y.matP n j d A Lr Q (.rep m e)).run s).cost = ((Y.callN n m (Y.ns 0) (Y.S d 9)).run s).cost +
      (((Y.takeP d Q (Y.S d 9)).run s1).cost + (((Y.codeE n j d e (Y.S d 9)).run s2).cost +
        ((forM (Y.S d 8) (Y.ns n) (.seq (mv (Y.S d 10) (Y.S d 9)) (pushA A Lr (Y.S d 10)))).run s3).cost)) := by
    rw [← hs3, ← hs2, ← hs1]; rfl
  rw [hrun, hcost]
  refine ⟨?_, p2, by rw [p4.1 _ (by simp only [GLay.S, GLay.ns]; omega)]; exact hQ3,
    (ho123.trans p4).mono (fun z hz => by simp only [WM, GLay.S, GLay.ns] at hz ⊢; omega)
      (fun _ h => by revert h; simp), ?_⟩
  · rw [List.take_replicate]; rw [List.map_const', List.length_range] at p1; exact p1
  · simp only [wmcP]
    have e1 : min q (m.eval G.E ns) * (4 * cB G.Z + 13 * cB G.Z) = 17 * (cB G.Z * min q (m.eval G.E ns)) := by ring
    have e2 : 32 * cB G.Z * (min q (m.eval G.E ns) + 1) = 32 * (cB G.Z * min q (m.eval G.E ns)) + 32 * cB G.Z := by
      ring
    rw [e1] at p5; rw [e2]; omega

end GLM

end D11G

end IBC

end LinearQuerySynthesis
