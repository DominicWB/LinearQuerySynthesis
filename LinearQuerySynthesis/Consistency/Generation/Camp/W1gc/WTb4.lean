import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.GenTA
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.WTbC

set_option autoImplicit false

/-!
The program is `wt1 b` (the atoms) then `wt2 PR g b` (the arrays); the constant is `KW KR`, the time
`KW KR · BdG n p · cB Zi`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

theorem scr_rE : scr rE = 36 := by decide
theorem ScT_eq : ScT = 23908 := by decide


/-- A sequence meets a triple when its two runs, composed, do (no unfolding of the programs). -/
theorem triple_seq_of {pre : St → Prop} {P Q : Prog} {post : St → St → Prop} {T : ℕ}
    (h : ∀ s, pre s → post s (Q.run (P.run s).val).val ∧ (P.run s).cost + (Q.run (P.run s).val).cost ≤ T) :
    Triple pre (.seq P Q) post T := fun s hs => h s hs

theorem envWTb_en (n p r i : ℕ) :
    (WTermT.envWTb n p r).en i = (WTermT.prmsT n p r ++ WTermT.prmsW n p r).getD i 0 := rfl

theorem envWTb_ez (n p r i : ℕ) : (WTermT.envWTb n p r).ez i = [WireT.wrR n p r, WireT.wiR n p r].getD i 0 := rfl

theorem envWTb_tn (n p r t i : ℕ) : (WTermT.envWTb n p r).tn t i = 0 := rfl

theorem envWTb_tz (n p r t i : ℕ) (h : t < 6) :
    (WTermT.envWTb n p r).tz t i =
      AsmT.termTabs (WireT.T n p r) (fun i => (AsmT.powL (WTermT.bdT n p r + 1)).getD i 0) t i := by
  show (if t < 6 then _ else 0) = _; rw [itT h]; rfl

theorem termTabs0 (n p r i : ℕ) (top : ℕ → ℤ) : AsmT.termTabs (WireT.T n p r) top 0 i =
    (AsmT.powL (max (GtC.Ks (WireT.T n p r).qQ (WireT.T n p r).bF) (AngC.nS (WireT.T n p r).bB))).getD i 0 := rfl
theorem termTabs1 (n p r i : ℕ) (top : ℕ → ℤ) : AsmT.termTabs (WireT.T n p r) top 1 i =
    (AsmT.rreL (WireT.T n p r).prec (Prm.bB n p)).getD i 0 := rfl
theorem termTabs2 (n p r i : ℕ) (top : ℕ → ℤ) : AsmT.termTabs (WireT.T n p r) top 2 i =
    (AsmT.rimL (WireT.T n p r).prec (Prm.bB n p)).getD i 0 := rfl
theorem termTabs3 (n p r i : ℕ) (top : ℕ → ℤ) : AsmT.termTabs (WireT.T n p r) top 3 i =
    (AsmT.rreL (GtC.pF 1) 1).getD i 0 := rfl
theorem termTabs4 (n p r i : ℕ) (top : ℕ → ℤ) : AsmT.termTabs (WireT.T n p r) top 4 i =
    (AsmT.rimL (GtC.pF 1) 1).getD i 0 := rfl
theorem termTabs5 (n p r i : ℕ) (top : ℕ → ℤ) : AsmT.termTabs (WireT.T n p r) top 5 i = top i := rfl

set_option maxHeartbeats 1000000 in
/-- **`GenWTb` from the root-table writer.** -/
theorem genWTb_of (hRT : RootTabW) : GenWTb := by
  intro T hT g hg
  obtain ⟨PR, KR, hPR⟩ := rootTabW_body hRT
  refine ⟨fun b _ => .seq (wt1 b) (wt2 PR g b), KW KR, ?_⟩
  intro b a Zi hb ha _ hZ n p Uin _
  apply triple_seq_of
  intro s ⟨h0, h1, _, hz⟩
  have hp := _root_.LinearQuerySynthesis.IBC.W12m.pow20 Zi
  have hY1 : b + 128 + scr rE < 2 ^ (Zi + 20) := by rw [scr_rE, hp]; omega
  have hY2 : b + 2 * g + 128 + ScT < 2 ^ (Zi + 20) := by rw [ScT_eq, hp]; omega
  obtain ⟨⟨A1, lo1, ar1, ou1⟩, c1⟩ := wt1_spec b (Zi + 20) n p hb hY1 s h0 h1
  obtain ⟨⟨e0, e1, e2, e3, e4, e5, e6, e12, eo, lo2, ou2⟩, c2⟩ := wt2_spec PR KR hPR g b (Zi + 20) n p hb hY2
    ((wt1 b).run s).val A1 (fun A hA1 hA2 i => by rw [ar1]; exact hz A hA1 (by omega) i)
  have keep : ∀ A, A ≠ g → A ≠ g + 1 → A ≠ g + 2 → A ≠ g + 3 → A ≠ g + 4 → A ≠ g + 5 → A ≠ g + 6 →
      A ≠ g + 12 → ((wt2 PR g b).run ((wt1 b).run s).val).val.arr A = s.arr A :=
    fun A a0 a1 a2 a3 a4 a5 a6 a12 => by rw [eo A a0 a1 a2 a3 a4 a5 a6 a12, ar1]
  have z0 : ∀ A, g ≤ A → A < g + 2 + 2 * T → A ≠ g → A ≠ g + 1 → A ≠ g + 2 → A ≠ g + 3 → A ≠ g + 4 →
      A ≠ g + 5 → A ≠ g + 6 → A ≠ g + 12 → ∀ i, ((wt2 PR g b).run ((wt1 b).run s).val).val.arr A i = 0 :=
    fun A l u a0 a1 a2 a3 a4 a5 a6 a12 i => by rw [keep A a0 a1 a2 a3 a4 a5 a6 a12]; exact hz A l u i
  refine ⟨⟨⟨fun i => by rw [envWTb_en]; exact e0 i, fun i => by rw [envWTb_ez]; exact e1 i, fun t ht i => ?_, fun t ht i => WTermT.envWTb_zero n p _ t (by omega) i⟩,
    fun j hj => (lo2 j hj).trans (lo1 j hj),
    fun A hA hor => keep A (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    ou2.trans ou1⟩, ?_⟩
  · -- the tables
    rw [envWTb_tn]
    rcases Nat.lt_or_ge t 6 with h6 | h6
    · rw [envWTb_tz _ _ _ _ _ h6]
      interval_cases t
      · rw [termTabs0]; exact ⟨e2 i, e3 i⟩
      · rw [termTabs1]; exact ⟨e4 i, e5 i⟩
      · rw [termTabs2]; refine ⟨e6 i, z0 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) i⟩
      · rw [termTabs3]
        refine ⟨?_, z0 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) i⟩
        exact (z0 (g + 2 + 2 * 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) i).trans (rreL_len_zero _ 1 i (by omega)).symm
      · rw [termTabs4]
        refine ⟨?_, z0 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) i⟩
        exact (z0 (g + 2 + 2 * 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) i).trans (rimL_len_zero _ 1 i (by omega)).symm
      · rw [termTabs5]; refine ⟨e12 i, z0 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) i⟩
    · have htz : (WTermT.envWTb n p (RS.rCh n p)).tz t i = 0 := (WTermT.envWTb_zero n p _ t h6 i).1
      rw [htz]
      exact ⟨z0 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) i,
        z0 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) i⟩
  · -- the time
    exact (Nat.add_le_add c1 c2).trans (cost_wt KR n p Zi)

end W1gc

end IBC

end LinearQuerySynthesis

