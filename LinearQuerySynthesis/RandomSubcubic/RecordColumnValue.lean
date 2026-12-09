import LinearQuerySynthesis.RandomSubcubic.RecordColumnRange
import LinearQuerySynthesis.FbCirc.ColVal
/-! Agreement between the physical row-cache gates and the appendix's
per-degree records. The live row is passed once. No contraction, good tape,
correct selection, bound on total mass, or assumption about intermediate
words is needed. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumn.Shape
open SLC SLC.WExp Exec FbC Matrix
open ClC.CPar (sum_rnd pathRow_zero_get pathRow_succ_get pathOut_get)
variable (P : Shape)
structure Input (v : ℕ → ℤ) (Z X : QArr P.s P.s) (C : QArr P.s P.k) (i : Fin P.s) : Prop where
  row : ∀ (l : Fin P.s) (q : ℕ),q<2 → ((v (2*l.val+q):ℤ):ℚ)=part q (Z.get i l)*2^P.E
  matX : ∀ (l c : Fin P.s) (q : ℕ),q<2 →
    ((v (P.mat l.val c.val q):ℤ):ℚ)=part q (X.get l c)*2^P.E
  matC : ∀ (l : Fin P.s) (a : Fin P.k) (q : ℕ),q<2 →
    ((v (P.mat l.val (P.s+a.val) q):ℤ):ℚ)=part q (C.get l a)*2^P.E

private theorem dot (v : ℕ → ℤ) (j c q : ℕ) (hc : c<P.cols) (hq : q<2) (hb : P.b≤P.E)
    (u y : Fin P.s → QC)
    (hu : ∀ l : Fin P.s, ∀ q'<2,((P.env v j (P.row j l.val q'):ℤ):ℚ)=part q' (u l)*2^P.sc j)
    (hy : ∀ l : Fin P.s, ∀ q'<2,((v (P.mat l.val c q'):ℤ):ℚ)=part q' (y l)*2^P.E) :
    (((P.term j c q).eval (P.env v j):ℤ):ℚ)=part q (rndC P.b (∑ l,u l*y l))*2^P.b := by
  apply sum_rnd hq (a:=P.row j) (b:=fun l q' => P.mat l c q') (Sa:=(2:ℚ)^P.sc j) (Sb:=(2:ℚ)^P.E)
  · exact fun l => ⟨hu l 0 (by decide), hu l 1 (by decide)⟩
  · intro l
    have e (q') (hh : q'<2) : P.env v j (P.mat l.val c q')=v (P.mat l.val c q') :=
      letsEval_lt _ _ _ (P.mat_lt l.isLt hc hh)
    rw [e 0 (by decide),e 1 (by decide)]
    exact ⟨hy l 0 (by decide),hy l 1 (by decide)⟩
  · rw [←pow_add,←pow_add]
    congr 1
    unfold shift
    omega

theorem row_val {v : ℕ → ℤ} {Z X : QArr P.s P.s} {C : QArr P.s P.k} {i : Fin P.s}
    (I : P.Input v Z X C i) (hb : P.b≤P.E) (j : ℕ) : ∀ (l : Fin P.s) (q : ℕ),q<2 →
    ((P.env v j (P.row j l.val q):ℤ):ℚ) = part q ((pathRow P.b Z X i j).get 0 l)*2^P.sc j := by
  induction j with
  | zero =>
    intro l q hq
    simpa only [row,ite_true,Nat.zero_add,env,code,letsEval,pathRow_zero_get,sc] using I.row l q hq
  | succ j ih =>
    intro l q hq
    have hc : l.val<P.cols := by unfold cols;omega
    have atJ : P.row (j+1) l.val q=P.t j+(2*l.val+q) := by simp [row,Nat.add_assoc]
    rw [atJ,P.save v j hc hq,pathRow_succ_get]
    exact P.dot v j l.val q hc hq hb _ _ ih (fun k q' h => I.matX k l q' h)

theorem entry {v : ℕ → ℤ} {Z X : QArr P.s P.s} {C : QArr P.s P.k} {i : Fin P.s}
    (I : P.Input v Z X C i) (hb : P.b≤P.E) {j L : ℕ} (hj : j<L) (a : Fin P.k) (q : ℕ) (hq : q<2) :
    P.env v L (P.t j+(2*(P.s+a.val)+q)) =
      DyadicM10b.word P.b (part q ((colRow P.b Z X C i (j+1)).get 0 a)) := by
  have hc : P.s+a.val<P.cols := by unfold cols;omega
  have pos : P.t j+(2*(P.s+a.val)+q)<P.t (j+1) := by
    have h : 2*(P.s+a.val)+q<P.stride := by unfold stride;omega
    simp only [t,Nat.add_mul,Nat.one_mul];omega
  rw [P.persist v hj pos,P.save v j hc hq]
  have h := P.dot v j (P.s+a.val) q hc hq hb _ _ (P.row_val I hb j) (fun l q' hh => I.matC l a q' hh)
  change (_:ℚ)=_ at h
  unfold DyadicM10b.word
  simp only [colRow,Nat.add_sub_cancel,pathOut_get]
  rw [←h,Int.floor_intCast]

/-- A single compiled gate list contains all L ordinary internal-column
amplitudes before the phase and interval record encoders. Output addresses
are public degree/output/component coordinates. -/
theorem cached_circuit {L n m : ℕ} (hs : P.s≤2^n) {v : ℕ → ℤ} (hv : ∀ u<P.n,(v u).natAbs≤2^m)
    {Z X : QArr P.s P.s} {C : QArr P.s P.k} {i : Fin P.s}
    (h : P.Input v Z X C i) (hb : P.b≤P.E) :
    let w := W n m L
    let gs := P.gates w L
    let x := run (inBits w P.n v) (P.n*w) gs
    WF (P.n*w) gs ∧ gs.length≤2+6*w^2*(L*P.stride*(4*P.s+2)) ∧
      ∀ j<L,∀ a : Fin P.k, ∀ q<2,
        Holds x (P.port w L (P.t j+(2*(P.s+a.val)+q))) w
          (DyadicM10b.word P.b (part q ((colRow P.b Z X C i (j+1)).get 0 a))) := by
  obtain ⟨wf,len,out⟩ := P.circuit (L:=L) hs v hv
  refine ⟨wf,len,?_⟩
  intro j hj a q hq
  rw [←P.entry h hb hj a q hq]
  apply out
  have hh : 2*(P.s+a.val)+q<P.stride := by unfold stride cols;omega
  have e := Nat.mul_le_mul_right P.stride (by omega : j+1≤L)
  rw [Nat.succ_mul] at e
  unfold t;omega

end LinearQuerySynthesis.RandomSubcubic.RecordColumn.Shape
