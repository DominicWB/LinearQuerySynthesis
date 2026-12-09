import LinearQuerySynthesis.RandomSubcubic.RecordColumnValue
import LinearQuerySynthesis.RandomSubcubic.WiredRowsPort
/-! Install the shared cache directly on previous wire identifiers.
No contiguous input copy, opin set of products, and all degree outputs are
still available to the interval and angle encoders. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumn.Shape
open SLC SLC.WExp Exec FbC
variable (P : Shape)
def plan (w L base zpin opin : ℕ) (pins : ℕ → List ℕ) :=
  SLC.comp w zpin opin base pins P.n (letsProg P.n (P.code L))
def out (w L base zpin opin : ℕ) (pins : ℕ → List ℕ) (u : ℕ) :=
  (P.plan w L base zpin opin pins).2 (letsReg P.n (P.code L) u)

theorem live_cache {L n m base zpin opin : ℕ} {x : ℕ → ZMod 2} (hz : zpin<base) (ho : opin<base)
    (zv : x zpin=0) (ov : x opin=1) (hs : P.s≤2^n) {v : ℕ → ℤ} (hv : ∀ u<P.n,(v u).natAbs≤2^m)
    (pins : ℕ → List ℕ) (HP : ∀ u<P.n,Holds x (pins u) (W n m L) (v u) ∧ Below base (pins u))
    {Z X : QArr P.s P.s} {C : QArr P.s P.k} {i : Fin P.s}
    (h : P.Input v Z X C i) (hb : P.b≤P.E) :
    let w := W n m L
    let gs := (P.plan w L base zpin opin pins).1
    WF base gs ∧ gs.length≤6*w^2*(L*P.stride*(4*P.s+2)) ∧
      ∀ j<L,∀ a : Fin P.k, ∀ q<2,
      let ws := P.out w L base zpin opin pins (P.t j+(2*(P.s+a.val)+q))
      let val := DyadicM10b.word P.b (part q ((colRow P.b Z X C i (j+1)).get 0 a))
      Holds (run x base gs) ws w val ∧ Below (base+gs.length) ws ∧ InRange w val := by
  let w := W n m L
  let es := P.code L
  let p := letsProg P.n es
  have en : EnvOK id P.n P.n v v := fun _ hx => ⟨hx,rfl⟩
  obtain ⟨wf,_,vs,hr⟩ := letsComp_spec es id P.n P.n v v (P.ok L) en
  have safe (u) (hu : u<P.n+p.length) : InRange w (wexec v P.n p u) := by
    by_cases hx : u<P.n
    · rw [wexec_lt _ _ _ hx]
      exact inRange_of_abs (by rw [Int.abs_eq_natAbs];exact_mod_cast hv u hx) (input_room n m L)
    · exact hr w (P.uniform hs v hv) _ (by omega) hu
  obtain ⟨good,read,len⟩ := comp_spec (W:=w) (by unfold w W;omega) p x base pins P.n v wf hz ho zv ov HP safe
  have le : p.length≤L*P.stride*(4*P.s+2) := by
    change (letsComp (P.code L) id P.n P.n).1.length≤_
    rw [length_letsComp];exact P.code_size L
  refine ⟨good,len.trans (Nat.mul_le_mul_left _ le),?_⟩
  intro j hj a q hq
  let u := P.t j+(2*(P.s+a.val)+q)
  have slot : u<P.n+es.length := by
    have aa : 2*(P.s+a.val)+q<P.stride := by unfold stride cols;omega
    have bb := Nat.mul_le_mul_right P.stride (by omega : j+1≤L)
    rw [Nat.succ_mul] at bb
    dsimp [u,t,es];rw [P.length];omega
  obtain ⟨idx,eq⟩ := vs u slot
  have eq' := eq.trans (P.entry h hb hj a q hq)
  exact ⟨eq' ▸ (read _ idx).1,(read _ idx).2,eq' ▸ safe _ idx⟩
end LinearQuerySynthesis.RandomSubcubic.RecordColumn.Shape
