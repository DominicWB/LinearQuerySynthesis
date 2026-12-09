import LinearQuerySynthesis.RandomSubcubic.RecordColumnWriter
import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackInput
/-! Public indexing of the numerical writer's input pins from the ordinary
phase and selected arrays. The same map supplies the source-value proof;
it does not synthesize a separate copy of any dense matrix. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumn.Seed
open Exec SLC Matrix FbC ComplexFeedbackInput
variable (P : Shape)
def gather {α : Type} (ix default : α) (ph : Fin P.s → Fin 2 → α)
    (D : Fin P.s → Fin P.s → Fin 2 → α) (C : Fin P.s → Fin P.k → Fin 2 → α)
    (u : ℕ) : α :=
  if u=0 then ix else
  let a := u-1
  let q : Fin 2 := ⟨a%2,Nat.mod_lt _ (by decide)⟩
  if hp : a<2*P.s then ph ⟨a/2,by omega⟩ q else
  let b := a-2*P.s
  let l := b/2/P.cols
  let c := b/2%P.cols
  if hl : l<P.s then
    if hc : c<P.s then D ⟨l,hl⟩ ⟨c,hc⟩ q else
    if hk : c-P.s<P.k then C ⟨l,hl⟩ ⟨c-P.s,hk⟩ q else default
  else default

variable {α : Type} (ix dv : α) (ph : Fin P.s → Fin 2 → α)
    (D : Fin P.s → Fin P.s → Fin 2 → α) (C : Fin P.s → Fin P.k → Fin 2 → α)

theorem phase_at (j : Fin P.s) (q : Fin 2) :
    gather P ix dv ph D C (diag j.val q.val)=ph j q := by
  have le := j.isLt
  have qe := q.isLt
  simp only [diag,gather,show 1+2*j.val+q.val≠0 by omega,ite_false,
    show 1+2*j.val+q.val-1=2*j.val+q.val by omega,
    dite_eq_left (show 2*j.val+q.val<2*P.s by omega),
    show (2*j.val+q.val)/2=j.val by omega,show (2*j.val+q.val)%2=q.val by omega]

private theorem geom (j : Fin P.s) {c q : ℕ} (hc : c<P.cols) (hq : q<2) :
    let a := P.mat j c q
    let b := a-2*P.s
    ¬a<2*P.s ∧ b/2/P.cols=j.val ∧ b/2%P.cols=c ∧ a%2=q := by
  have h := dec3 (a:=j.val) hc hq
  have e : P.mat j c q=2*P.s+(2*(j.val*P.cols+c)+q) := by unfold Shape.mat Shape.stride;ring
  simp only [e,Nat.add_sub_cancel_left]
  exact ⟨by omega,h.1,h.2.1,by omega⟩

theorem d_at (l c : Fin P.s) (q : Fin 2) :
    gather P ix dv ph D C (P.mat l c q+1)=D l c q := by
  obtain ⟨ha,hb,hc,hd⟩ := geom P l (by unfold Shape.cols;exact lt_of_lt_of_le c.isLt (Nat.le_add_right ..)) q.isLt
  simp only [gather,Nat.add_one_ne_zero,ite_false,Nat.add_one_sub_one,dite_eq_right ha,hb,hc,hd,
    dite_eq_left l.isLt,dite_eq_left c.isLt]

theorem c_at (l : Fin P.s) (a : Fin P.k) (q : Fin 2) :
    gather P ix dv ph D C (P.mat l (P.s+a.val) q+1)=C l a q := by
  obtain ⟨ha,hb,hc,hd⟩ := geom P l (by unfold Shape.cols;exact Nat.add_lt_add_left a.isLt _) q.isLt
  simp only [gather,Nat.add_one_ne_zero,ite_false,Nat.add_one_sub_one,dite_eq_right ha,hb,hc,hd,
    dite_eq_left l.isLt,dite_eq_right (by omega : ¬P.s+a.val<P.s),Nat.add_sub_cancel_left,dite_eq_left a.isLt]

theorem gather_property {F : ℕ → Prop} (idx : F 0)
    (gz : ∀ l : Fin P.s,∀ q : Fin 2,F (diag l.val q.val))
    (gd : ∀ l c : Fin P.s,∀ q : Fin 2,F (P.mat l c q+1))
    (gc : ∀ (l : Fin P.s) (a : Fin P.k) (q : Fin 2), F (P.mat l (P.s+a.val) q+1)) :
    ∀ u<P.n+1,F u := by
  intro u hu
  cases u with
  | zero => exact idx
  | succ u =>
    rcases cases_ix P (Nat.lt_of_succ_lt_succ hu) with ⟨l,hl,q,hq,eu⟩|⟨l,hl,c,hc,q,hq,eu⟩
    · rw [eu];exact (show diag l q=2*l+q+1 by unfold diag;omega) ▸ gz ⟨l,hl⟩ ⟨q,hq⟩
    · rw [eu]
      by_cases cl : c<P.s
      · exact gd ⟨l,hl⟩ ⟨c,cl⟩ ⟨q,hq⟩
      · have eq : c=P.s+(c-P.s) := by omega
        have hh : c-P.s<P.k := by unfold Shape.cols at hc;omega
        exact eq ▸ gc ⟨l,hl⟩ ⟨c-P.s,hh⟩ ⟨q,hq⟩
end LinearQuerySynthesis.RandomSubcubic.RecordColumn.Seed
