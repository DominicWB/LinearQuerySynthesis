import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMList
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTest
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

/-!
# Counting loops and the length of a wire-list expression

* `cnt_succ`: the count of `Gl.cnt` one step further;
* `cntLoop`: `forM (S d 8) (ns n) (codeB c (S d 4); r += S d 4)` adds `GlB.cnt` to `r` (used by `lenW` on a
  filtered map and by the node `cnt`);
* `lenW_spec`: `r += |w|`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

variable {Y : GLay} {G : GPar}

theorem cnt_succ (E : Env) (c₀ ns : List ℕ) (c : GlB) (u : ℕ) :
    GlB.cnt E c₀ ns (u + 1) c = GlB.cnt E c₀ ns u c + (if c.eval E c₀ (ns ++ [u]) then 1 else 0) := by
  simp only [GlB.cnt, List.range_succ, List.filter_append, List.length_append]
  congr 1
  by_cases h : c.eval E c₀ (ns ++ [u]) = true <;> simp [List.filter, h]

theorem cnt_mono (E : Env) (c₀ ns : List ℕ) (c : GlB) {u v : ℕ} (h : u ≤ v) :
    GlB.cnt E c₀ ns u c ≤ GlB.cnt E c₀ ns v c := by
  induction v with
  | zero => have : u = 0 := by omega
            subst this; exact le_rfl
  | succ v ih =>
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · rw [h']
    · have := ih (by omega); rw [cnt_succ]; omega

/-- The registers written by a test at `n + 1` and the counting loop. -/
def WB (Y : GLay) (n d r : ℕ) (x : ℕ) : Prop :=
  x = r ∨ x = Y.S d 2 ∨ x = Y.S d 3 ∨ x = Y.S d 4 ∨ (Y.tb Y.L0 ≤ x ∧ x < Y.tb (Y.L0 + Y.D)) ∨ x = Y.ns n ∨
    Y.BB ≤ x

/-- **The counting loop.** -/
theorem cntLoop (H : GHyp Y G) {n d r : ℕ} {c₀ ns : List ℕ} {ls : List (List ℕ)} {c : GlB} {s : St} {m a : ℕ}
    (hn : ns.length = n) (hnD : n + 1 ≤ Y.D) (hjD : ls.length ≤ Y.D) (hdD : d ≤ Y.D) (hc0 : c₀.length = Y.L0)
    (hsz : c.sz ≤ Y.D) (hr : ∃ i, 9 ≤ i ∧ i < 16 ∧ r = Y.S d i) (hc : GCtx Y G c₀ ns ls s)
    (hm : s.reg (Y.S d 8) = m) (hmZ : m < 2 ^ G.Z) (hcZ : a + GlB.cnt G.E c₀ ns m c < 2 ^ G.Z) (ha : s.reg r = a)
    (hok : ∀ u < m, bOk G c₀ (ns ++ [u]) c) :
    ((forM (Y.S d 8) (Y.ns n) (.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4)))).run s).val.reg r =
        (a + GlB.cnt G.E c₀ ns m c : ℕ) ∧
      ((forM (Y.S d 8) (Y.ns n) (.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4)))).run s).val.reg
        (Y.ns n) = m ∧
      Only (WB Y n d r) (fun _ => False) s
        ((forM (Y.S d 8) (Y.ns n) (.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4)))).run s).val ∧
      ((forM (Y.S d 8) (Y.ns n) (.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4)))).run s).cost ≤
        6 * cB G.Z + m * (bmc G c + 9 * cB G.Z) := by
  obtain ⟨ir, hir1, hir2, hrr⟩ := hr
  have hS4 : Y.S d 4 < Y.BB := S_lt_BB hdD (by omega)
  have hrB : r < Y.BB := by rw [hrr]; exact S_lt_BB hdD hir2
  let I : ℕ → St → Prop := fun u t => Only (WB Y n d r) (fun _ => False) s t ∧
    t.reg r = (a + GlB.cnt G.E c₀ ns u c : ℕ)
  have h0 : I 0 (s.setReg (Y.ns n) 0) := ⟨(Only.setReg s (Y.ns n) 0).mono
    (fun x h => by simp only [WB]; omega) (fun _ h => h.elim),
    by rw [sR_ne _ _ (by rw [hrr]; simp only [GLay.S, GLay.ns]; omega), ha]; simp [GlB.cnt]⟩
  have hstep : ∀ u < m, ∀ t, I u t → t.reg (Y.ns n) = u →
      I (u + 1) (((Prog.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4))).run t).val.setReg
        (Y.ns n) ((u + 1 : ℕ) : ℤ)) ∧
        ((Prog.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4))).run t).val.reg (Y.ns n) = u ∧
        ((Prog.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4))).run t).cost ≤
          bmc G c + 4 * cB G.Z := by
    intro u hu t ⟨i1, i2⟩ hu'
    have hct : GCtx Y G c₀ ns ls t := hc.of_only i1 H.ga hc0 (fun x hx h => by
      simp only [WB, KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hx h hrr; omega)
      (fun _ _ h => h)
    have hct' : GCtx Y G c₀ (ns ++ [u]) ls t := ⟨hct.env, hct.c0, ctxAt_append hct.nsC (fun i hi => by
      simp only [List.length_singleton] at hi
      have : i = 0 := by omega
      subst this
      rw [show Y.ns 0 + ns.length + 0 = Y.ns n by simp only [GLay.ns]; omega, hu']; rfl), hct.lsC⟩
    obtain ⟨b1, b2, b3⟩ := codeB_spec H (n := n + 1) (d := d) (c₀ := c₀) (ns := ns ++ [u]) (ls := ls) (by simp [hn])
      (by omega) hjD hdD hc0 c t hct' hsz (hok u hu)
    generalize ht1 : ((Y.codeB (n + 1) d c (Y.S d 4)).run t).val = t1 at b1 b2
    have hr1 : t1.reg r = (a + GlB.cnt G.E c₀ ns u c : ℕ) := by
      rw [b2.1 _ (by rw [hrr]; simp only [GLay.S, GLay.tb, GLay.BB]; omega)]; exact i2
    have hcs := cnt_succ G.E c₀ ns c u
    have hcle : GlB.cnt G.E c₀ ns (u + 1) c ≤ u + 1 := by
      simp only [GlB.cnt]; exact (List.length_filter_le _ _).trans (by simp)
    have e2 : ((opr .add r r (Y.S d 4)).run t1).val = t1.setReg r ((a + GlB.cnt G.E c₀ ns (u + 1) c : ℕ) : ℤ) := by
      rw [opr_run, hr1, b1, hcs]
      by_cases hc : GlB.eval G.E c₀ (ns ++ [u]) c = true <;>
        simp only [hc, ↓reduceIte, Op.app, Bool.false_eq_true] <;> push_cast <;> ring_nf
    have hcu : GlB.cnt G.E c₀ ns (u + 1) c ≤ GlB.cnt G.E c₀ ns m c := cnt_mono G.E c₀ ns c (by omega)
    have c2 : ((opr .add r r (Y.S d 4)).run t1).cost ≤ 4 * cB G.Z :=
      opr_cost_le (lt_Z_of_BB H hrB.le) (lt_Z_of_BB H hrB.le) (lt_Z_of_BB H hS4.le)
        (by rw [hr1, Int.natAbs_natCast]; omega)
        (by rw [b1]; have := one_le_two_pow_Z H; split <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)
        (by
          rw [hr1, b1]; simp only [Op.app]
          have e : ((a + GlB.cnt G.E c₀ ns u c : ℕ) : ℤ) + (if GlB.eval G.E c₀ (ns ++ [u]) c = true then 1 else 0) =
              ((a + GlB.cnt G.E c₀ ns (u + 1) c : ℕ) : ℤ) := by
            rw [hcs]; split <;> push_cast <;> ring
          rw [e, Int.natAbs_natCast]; omega)
    have hrun : ((Prog.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4))).run t).val =
        t1.setReg r ((a + GlB.cnt G.E c₀ ns (u + 1) c : ℕ) : ℤ) := by rw [← e2, ← ht1]; rfl
    have hcost : ((Prog.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4))).run t).cost =
        ((Y.codeB (n + 1) d c (Y.S d 4)).run t).cost + ((opr .add r r (Y.S d 4)).run t1).cost := by rw [← ht1]; rfl
    rw [hrun, hcost]
    refine ⟨⟨?_, ?_⟩, ?_, by omega⟩
    · refine (((i1.trans b2).trans (Only.setReg t1 r _)).trans (Only.setReg _ (Y.ns n) _)).mono (fun x hx => ?_)
        (fun _ h => by revert h; simp)
      simp only [WB] at hx ⊢; omega
    · rw [sR_ne _ _ (by rw [hrr]; simp only [GLay.S, GLay.ns]; omega), sR_self]
    · rw [sR_ne _ _ (by rw [hrr]; simp only [GLay.S, GLay.ns]; omega),
        b2.1 _ (by simp only [GLay.S, GLay.ns, GLay.tb, GLay.BB]; omega)]; exact hu'
  obtain ⟨r1, r2, r3⟩ := forM_spec (Z := G.Z) (rc := Y.S d 8) (ru := Y.ns n)
    (body := .seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4))) I (fun _ => bmc G c + 4 * cB G.Z)
    (s := s) (m := m) (lt_Z_of_BB H (S_lt_BB hdD (by omega)).le) (lt_Z_of_BB H (ns_lt_BB (by omega)).le)
    (by simp only [GLay.S, GLay.ns]; omega) hm (by omega) h0 hstep
  refine ⟨r1.2, r2, r1.1, ?_⟩
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at r3
  have : m * (bmc G c + 4 * cB G.Z + 5 * cB G.Z) = m * (bmc G c + 9 * cB G.Z) := by ring
  omega

/-- The registers written by `lenW` into `r`. -/
def WL (Y : GLay) (n d r : ℕ) (x : ℕ) : Prop :=
  WB Y n d r x ∨ x = Y.S d 8 ∨ x = Y.S d 10

/-- `lenW` on a count template (`rng`, `rng'`, `rep`): one call into `S d 10`, one addition. -/
theorem lenW_one (H : GHyp Y G) {n d r : ℕ} {c₀ ns : List ℕ} {ls : List (List ℕ)} (hn : ns.length = n)
    (hnD : n + 1 ≤ Y.D) (hdD : d ≤ Y.D) (hc0 : c₀.length = Y.L0) (hr : ∃ i, 11 ≤ i ∧ i < 16 ∧ r = Y.S d i)
    {m : NE} {w : GlW} (P : Prog) (hP : P = .seq (Y.callN n m (Y.ns 0) (Y.S d 10)) (opr .add r r (Y.S d 10)))
    (hlen : (w.eval G.E c₀ ns ls).length = m.eval G.E ns) (hmc : wmcL G ns w = G.cN m + 8 * cB G.Z)
    (s : St) (a : ℕ) (hc : GCtx Y G c₀ ns ls s) (hok : G.okN m ns) (ha : s.reg r = a)
    (hk : a + (w.eval G.E c₀ ns ls).length < 2 ^ G.Z) :
    (P.run s).val.reg r = (a + (w.eval G.E c₀ ns ls).length : ℕ) ∧ Only (WL Y n d r) (fun _ => False) s (P.run s).val ∧
      (P.run s).cost ≤ wmcL G ns w := by
  obtain ⟨ir, hir1, hir2, hrr⟩ := hr
  subst hP
  have hnc : Y.ns 0 + n ≤ Y.BB := by simp only [GLay.ns, GLay.BB]; omega
  have hS10 : Y.S d 10 < Y.BB := S_lt_BB hdD (by omega)
  have hrB : r < Y.BB := by rw [hrr]; exact S_lt_BB hdD hir2
  obtain ⟨a1, a2, a3, a4⟩ := callN_spec H hn hnc hok hc.env hc.nsC hS10
  generalize hs1 : ((Y.callN n m (Y.ns 0) (Y.S d 10)).run s).val = s1 at a1 a3
  have ha1 : s1.reg r = a := by rw [a3.1 _ (by rw [hrr]; simp only [GLay.S, GLay.BB]; omega)]; exact ha
  rw [hlen] at hk ⊢
  have hrun : ((Prog.seq (Y.callN n m (Y.ns 0) (Y.S d 10)) (opr .add r r (Y.S d 10))).run s).val =
      ((opr .add r r (Y.S d 10)).run s1).val := by rw [← hs1]; rfl
  have hcost : ((Prog.seq (Y.callN n m (Y.ns 0) (Y.S d 10)) (opr .add r r (Y.S d 10))).run s).cost =
      ((Y.callN n m (Y.ns 0) (Y.S d 10)).run s).cost + ((opr .add r r (Y.S d 10)).run s1).cost := by rw [← hs1]; rfl
  rw [hrun, hcost, hmc]
  refine ⟨by rw [opr_run]; simp only [ha1, a1, sR_self, Op.app]; push_cast; ring_nf, ?_, ?_⟩
  · rw [opr_run]
    exact (a3.trans (Only.setReg s1 r _)).mono (fun x h => by simp only [WL, WB] at h ⊢; omega) (fun _ h => by revert h; simp)
  · have := opr_cost_le (Z := G.Z) (o := .add) (d := r) (x := r) (y := Y.S d 10) (s := s1) (lt_Z_of_BB H hrB.le)
      (lt_Z_of_BB H hrB.le) (lt_Z_of_BB H hS10.le) (by rw [ha1]; simp; omega) (by rw [a1]; simp; omega)
      (by rw [ha1, a1]; simp only [Op.app]; omega)
    omega

set_option maxHeartbeats 1000000 in
/-- **The length of a wire-list expression added to `r`.** -/
theorem lenW_spec (H : GHyp Y G) {n j d r : ℕ} {c₀ ns : List ℕ} {ls : List (List ℕ)} (hn : ns.length = n)
    (hj : ls.length = j) (hnD : n + 1 ≤ Y.D) (hjD : j ≤ Y.D) (hdD : d ≤ Y.D) (hc0 : c₀.length = Y.L0)
    (hr : ∃ i, 11 ≤ i ∧ i < 16 ∧ r = Y.S d i) :
    ∀ (w : GlW) (s : St) (a : ℕ), GCtx Y G c₀ ns ls s → wOk G c₀ ns w → w.sz ≤ Y.D → s.reg r = a →
      a + (w.eval G.E c₀ ns ls).length < 2 ^ G.Z →
      ((Y.lenW n j d w r).run s).val.reg r = (a + (w.eval G.E c₀ ns ls).length : ℕ) ∧
        Only (WL Y n d r) (fun _ => False) s ((Y.lenW n j d w r).run s).val ∧
        ((Y.lenW n j d w r).run s).cost ≤ wmcL G ns w
  | .var jj, s, a, hc, _, _, ha, hk => by
    obtain ⟨ir, hir1, hir2, hrr⟩ := hr
    have hrB : r < Y.BB := by rw [hrr]; exact S_lt_BB hdD hir2
    by_cases hjj : jj < j
    · obtain ⟨l1, -⟩ := hc.lsC jj (by omega)
      have hcode : Y.lenW n j d (.var jj) r = opr .add r r (Y.LL jj) := by simp only [GLay.lenW, hjj, ↓reduceIte]
      rw [hcode]
      have hv : (GlW.var jj).eval G.E c₀ ns ls = ls.getD jj [] := rfl
      rw [hv] at hk ⊢
      refine ⟨by rw [opr_run]; simp only [ha, l1, sR_self, Op.app]; push_cast; ring, ?_, ?_⟩
      · rw [opr_run]; exact (Only.setReg s r _).mono (fun x h => by simp only [WL, WB]; omega) (fun _ h => h)
      · simp only [wmcL]
        exact opr_cost_le (lt_Z_of_BB H hrB.le) (lt_Z_of_BB H hrB.le) (lt_Z_of_BB H (LL_lt_BB (by omega)).le)
          (by rw [ha, Int.natAbs_natCast]; omega) (by rw [l1, Int.natAbs_natCast]; omega)
          (by rw [ha, l1]; simp only [Op.app]; rw [← Nat.cast_add, Int.natAbs_natCast]; omega)
    · have hcode : Y.lenW n j d (.var jj) r = .skip := by simp only [GLay.lenW, hjj, ↓reduceIte]
      rw [hcode]
      have hv : (GlW.var jj).eval G.E c₀ ns ls = [] := by
        show ls.getD jj [] = []; rw [List.getD_eq_default _ _ (by omega)]
      rw [hv]
      refine ⟨by simpa using ha, Only.refl _ _ s, by simp [wmcL]⟩
  | .rng m, s, a, hc, hok, _, ha, hk => lenW_one H hn hnD hdD hc0 hr (m := m) (Y.lenW n j d (.rng m) r) rfl
      (by simp [GlW.eval]) (by simp [wmcL]) s a hc hok ha hk
  | .rng' x m, s, a, hc, hok, _, ha, hk => lenW_one H hn hnD hdD hc0 hr (m := m) (Y.lenW n j d (.rng' x m) r) rfl
      (by simp [GlW.eval]) (by simp [wmcL]) s a hc hok.2.1 ha hk
  | .rep m e, s, a, hc, hok, _, ha, hk => lenW_one H hn hnD hdD hc0 hr (m := m) (Y.lenW n j d (.rep m e) r) rfl
      (by simp [GlW.eval]) (by simp [wmcL]) s a hc hok.1 ha hk
  | .app x y, s, a, hc, hok, hsz, ha, hk => by
    simp only [GlW.sz] at hsz
    have hev : (GlW.app x y).eval G.E c₀ ns ls = x.eval G.E c₀ ns ls ++ y.eval G.E c₀ ns ls := rfl
    rw [hev, List.length_append] at hk ⊢
    obtain ⟨a1, a2, a3⟩ := lenW_spec H hn hj hnD hjD hdD hc0 hr x s a hc hok.1 (by omega) ha (by omega)
    obtain ⟨ir, hir1, hir2, hrr⟩ := hr
    have hc1 : GCtx Y G c₀ ns ls ((Y.lenW n j d x r).run s).val := hc.of_only a2 H.ga hc0 (fun z hz h => by
      simp only [WL, WB, KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hz h hrr; omega)
      (fun _ _ h => h)
    obtain ⟨b1, b2, b3⟩ := lenW_spec H hn hj hnD hjD hdD hc0 ⟨ir, hir1, hir2, hrr⟩ y _ _ hc1 hok.2 (by omega) a1
      (by omega)
    have hrun : ((Y.lenW n j d (.app x y) r).run s).val = ((Y.lenW n j d y r).run ((Y.lenW n j d x r).run s).val).val :=
      rfl
    have hcost : ((Y.lenW n j d (.app x y) r).run s).cost =
        ((Y.lenW n j d x r).run s).cost + ((Y.lenW n j d y r).run ((Y.lenW n j d x r).run s).val).cost := rfl
    rw [hrun, hcost]
    exact ⟨by rw [b1]; push_cast; ring, (a2.trans b2).mono (fun z hz => by simp only [WL, WB] at hz ⊢; omega)
      (fun _ h => by revert h; simp), by simp only [wmcL]; omega⟩
  | .fmap m c e, s, a, hc, hok, hsz, ha, hk => by
    simp only [GlW.sz] at hsz
    obtain ⟨ir, hir1, hir2, hrr⟩ := hr
    have hnc : Y.ns 0 + n ≤ Y.BB := by simp only [GLay.ns, GLay.BB]; omega
    have hS8 : Y.S d 8 < Y.BB := S_lt_BB hdD (by omega)
    obtain ⟨a1, a2, a3, a4⟩ := callN_spec H hn hnc hok.1 hc.env hc.nsC hS8
    have hc1 : GCtx Y G c₀ ns ls ((Y.callN n m (Y.ns 0) (Y.S d 8)).run s).val := hc.of_only a3 H.ga hc0
      (fun z hz h => by
        simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hz h; omega)
      (fun _ _ h => h)
    have ha1 : ((Y.callN n m (Y.ns 0) (Y.S d 8)).run s).val.reg r = a := by
      rw [a3.1 _ (by rw [hrr]; simp only [GLay.S, GLay.BB]; omega)]; exact ha
    have hev : ((GlW.fmap m c e).eval G.E c₀ ns ls).length = GlB.cnt G.E c₀ ns (m.eval G.E ns) c := by
      simp [GlW.eval, GlB.cnt]
    rw [hev] at hk ⊢
    have hle : GlB.cnt G.E c₀ ns (m.eval G.E ns) c ≤ m.eval G.E ns := by
      have := List.length_filter_le (fun x => c.eval G.E c₀ (ns ++ [x])) (List.range (m.eval G.E ns))
      simp only [List.length_range] at this; simp only [GlB.cnt]; omega
    obtain ⟨b1, -, b3, b4⟩ := cntLoop H (r := r) (c := c) (m := m.eval G.E ns) (a := a) hn hnD (by omega) hdD hc0
      (by omega) ⟨ir, by omega, hir2, hrr⟩ hc1 a1 a2 (by omega) ha1 (fun u hu => (hok.2 u hu).1)
    have hrun : ((Y.lenW n j d (.fmap m c e) r).run s).val = ((forM (Y.S d 8) (Y.ns n)
        (.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4)))).run
          ((Y.callN n m (Y.ns 0) (Y.S d 8)).run s).val).val := rfl
    have hcost : ((Y.lenW n j d (.fmap m c e) r).run s).cost = ((Y.callN n m (Y.ns 0) (Y.S d 8)).run s).cost +
        ((forM (Y.S d 8) (Y.ns n) (.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4)))).run
          ((Y.callN n m (Y.ns 0) (Y.S d 8)).run s).val).cost := rfl
    rw [hrun, hcost]
    refine ⟨b1, (a3.trans b3).mono (fun z hz => by simp only [WL, WB] at hz ⊢; omega) (fun _ h => by revert h; simp), ?_⟩
    simp only [wmcL]
    have : m.eval G.E ns * (bmc G c + 9 * cB G.Z) ≤ m.eval G.E ns * (bmc G c + 16 * cB G.Z) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end GLM

end D11G

end IBC

end LinearQuerySynthesis
