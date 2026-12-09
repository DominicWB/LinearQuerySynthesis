import LinearQuerySynthesis.RandomSubcubic.RecordColumnFloorPort
import LinearQuerySynthesis.RandomSubcubic.RecordColumnInstalled
/-! Weighted floors on the live internal-column amplitudes in exactly the
enumeration used by colRecsQ. Degree zero contributes zero without reading
one of the computed amplitude words; this also covers a zero truncation. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumnMass
open SLC Exec FbC TermS Matrix RecordColumn
abbrev Label (L k : ℕ) := Fin (L+1) × Fin k
abbrev dim (L k : ℕ) := (L+1)*k
def atLabel (L k : ℕ) (t : Fin (dim L k)) : Label L k := Enum.equiv.symm t
def degree (L k i : ℕ) := if h : i<dim L k then (atLabel L k ⟨i,h⟩).1.val else 0

def select {α : Type} (L k : ℕ) (default : α) (R : ℕ → Fin k → ℕ → α) (u : ℕ) :=
  if h : u/2<dim L k then
    let ma:=atLabel L k ⟨u/2,h⟩
    if ma.1.val=0 then default else R (ma.1.val-1) ma.2 (u%2)
  else default

def partZ {s k : ℕ} (b : ℕ) (Z X : QArr s s) (C : QArr s k) (i : Fin s) (j : ℕ) (a : Fin k) (q : ℕ) :=
  DyadicM10b.word b (part q ((colRow b Z X C i (j+1)).get 0 a))
def values {s k : ℕ} (L b : ℕ) (Z X : QArr s s) (C : QArr s k) (i : Fin s) :=
  select L k 0 (partZ b Z X C i)

theorem select_at {α : Type} (L k : ℕ) (default : α) (R : ℕ → Fin k → ℕ → α)
    (t : Fin (dim L k)) (q : ℕ) (hq : q<2) :
    let ma := atLabel L k t
    select L k default R (2*t.val+q) = if ma.1.val=0 then default else R (ma.1.val-1) ma.2 q := by
  simp only [select,show (2*t.val+q)/2=t.val by omega,show (2*t.val+q)%2=q by omega,dite_eq_left t.isLt]

private theorem part_fraction {s k : ℕ} (b : ℕ) (Z X : QArr s s) (C : QArr s k) (i : Fin s)
    (j : ℕ) (a : Fin k) (q : ℕ) : ((partZ b Z X C i j a q:ℤ):ℚ)/2^b =
    part q ((colRow b Z X C i (j+1)).get 0 a) := by
  apply div_eq_iff (by positivity : (2:ℚ)^b≠0) |>.mpr
  apply Exec.numQ_eq
  unfold colRow pathOut
  rw [QArr.get_ofMat]
  unfold rndM part rndC
  split <;> exact den_rndQ_dvd _ _

theorem mass {s k : ℕ} (L b : ℕ) (Z X : QArr s s) (C : QArr s k) (i : Fin s) :
    RecordColumnFloor.signal (degree L k) (dim L k) b (values L b Z X C i)=
      fun a => colMassQ b Z X C i (atLabel L k a) := by
  funext a
  let ma := atLabel L k a
  change RecordColumnFloor.mass _ _ _ _=_
  rw [RecordColumnFloor.mass_eq]
  have deg : degree L k a.val=ma.1.val := dite_eq_left a.isLt
  rw [deg]
  unfold values colMassQ
  rw [show 2*a.val=2*a.val+0 by omega,select_at L k _ _ a 0 (by decide)]
  -- The previous rewrite may also turn the imaginary index into (2*i+0)+1.
  rw [show 2*a.val+0=2*a.val from rfl,select_at L k _ _ a 1 (by decide)]
  by_cases hz : ma.1.val=0
  · simp only [ma] at hz
    simp [ma,hz]
  · have eq : ma.1.val-1+1=ma.1.val := by omega
    change _=if ma.1.val=0 then _ else _
    rw [ite_eq_right hz,ite_eq_right hz,ite_eq_right hz,part_fraction,part_fraction]
    rw [eq]
    change (ma.1.val:ℚ)*QC.normSq ((colRow b Z X C i ma.1.val).get 0 ma.2)/4=
      (ma.1.val:ℚ)/4*QC.normSq ((colRow b Z X C i ma.1.val).get 0 ma.2)
    ring

def ports (L k w z : ℕ) (r : ℕ → Fin k → ℕ → List ℕ) :=
  select L k (List.replicate w z) r

theorem spec {s k L b w base z : ℕ} {x : ℕ → ZMod 2} {Z X : QArr s s}
    {C : QArr s k} {i : Fin s} (hz : z<base) (zv : x z=0)
    (r : ℕ → Fin k → ℕ → List ℕ)
    (H : ∀ j<L,∀ a q,q<2 → Holds x (r j a q) w (partZ b Z X C i j a q) ∧
      Below base (r j a q) ∧ InRange w (partZ b Z X C i j a q)) :
    ∀ u<2*dim L k,
      let v := values L b Z X C i u
      let ws := ports L k w z r u
      Holds x ws w v ∧ Below base ws ∧ InRange w v := by
  intro u hu
  have ht : u/2<dim L k := by omega
  let t : Fin (dim L k) := ⟨u/2,ht⟩
  have e : u=2*t.val+u%2 := by dsimp [t];omega
  have ha := select_at L k 0 (partZ b Z X C i) t (u%2) (by omega)
  have hb := select_at L k (List.replicate w z) r t (u%2) (by omega)
  unfold values ports
  rw [←e] at ha hb
  rw [ha,hb]
  let ma := atLabel L k t
  by_cases zdeg : ma.1.val=0
  · simp only [show (atLabel L k t).1.val=0 from zdeg,ite_true]
    have zeroWord : Holds x (List.replicate w z) w 0 := by
      refine ⟨List.length_replicate,?_⟩
      have hh := numW_replicate x z w
      simp [zv] at hh
      simp [hh]
    have pos : 0<(2:ℤ)^(w-1) := by positivity
    exact ⟨zeroWord,fun x hx => (List.mem_replicate.mp hx).2 ▸ hz,by constructor <;> omega⟩
  · simp only [ite_eq_right (show (atLabel L k t).1.val≠0 from zdeg)]
    exact H _ (by have := ma.1.isLt;omega) _ _ (by omega)

end LinearQuerySynthesis.RandomSubcubic.RecordColumnMass
