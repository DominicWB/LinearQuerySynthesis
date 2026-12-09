import LinearQuerySynthesis.RandomSubcubic.SampledCodeBank

/-! The probability argument only consults the first J depths. A helper
experiment reuses the root data past the horizon; no hypothesis about the
actual post-horizon matrices, walks, history sets or design errors is needed.
All complete length-J tapes see exactly the original tests. -/
namespace LinearQuerySynthesis.RandomSubcubic.FiniteHorizon
open History Pipeline Exec ScreenMatrix
open scoped Matrix Matrix.Norms.L2Operator
variable {W Y : Type}

/-- One fixed depth/prefix: no assumptions on future lists or matrices. -/
structure Step (D : Certified.Data W Y) (H : Nat) (p : SeedPrefix) : Prop where
  sizes : 0 < D.s p ∧ D.s p ≤ 2^(D.k p) ∧ 0 < D.k p ∧
    0 < (D.ws p).length ∧ 4*(D.ws p).length ≤ 2^D.bits ∧ (D.hist p).length ≤ 2^H
  accuracy : ∀ y ∈ D.hist p, ∀ w ∈ D.ws p,
    ‖cm (D.coarseBlock p y w).get - D.exactBlock p y w‖ ≤ 1/64
  mean : ∀ y ∈ D.hist p,
    (64:ℝ)^(3*D.k p) * ((D.ws p).map fun w => moment (D.exactBlock p y w) (3*D.k p)).sum ≤
      (2*(D.s p:ℝ)+1)*(D.ws p).length

/-- Apply the published-design and Haar reduction at this single prefix.
The finite family, matrices and dimension limits need only be supplied here. -/
theorem step_of_design (D : Certified.Data W Y) (H : Nat) (p : SeedPrefix)
    (q g : Nat) {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (S : ∀ y ∈ D.hist p, LocalDesign.Setup W Ω μ q (D.s p) (D.k p) g)
    (words : ∀ y hy, (S y hy).words = D.ws p)
    (mat : ∀ y hy w, D.exactBlock p y w = (S y hy).P * (S y hy).word w * (S y hy).Y)
    (cut : LocalDesign.cutoff ≤ q)
    (sizes : 0 < D.s p ∧ D.s p ≤ 2^(D.k p) ∧ 0 < D.k p ∧
      0 < (D.ws p).length ∧ 4*(D.ws p).length ≤ 2^D.bits ∧ (D.hist p).length ≤ 2^H)
    (acc : ∀ y ∈ D.hist p, ∀ w ∈ D.ws p,
      ‖cm (D.coarseBlock p y w).get - D.exactBlock p y w‖ ≤ 1/64) : Step D H p := by
  refine ⟨sizes,acc,?_⟩
  intro y hy
  have h := LocalDesign.mean (S y hy) cut
  simpa only [words, mat y hy] using h

private def ix (J : Nat) (p : SeedPrefix) : SeedPrefix := if p.length < J then p else []
private def cap (D : Certified.Data W Y) (J : Nat) : Certified.Data W Y where
  bits := D.bits
  hist p := D.hist (ix J p)
  ws p := D.ws (ix J p)
  dflt := D.dflt
  s p := D.s (ix J p)
  k p := D.k (ix J p)
  exactBlock p := D.exactBlock (ix J p)
  coarseBlock p := D.coarseBlock (ix J p)

private def passes (D : Certified.Data W Y) (p : SeedPrefix) (w : List Nat) : Prop :=
  ∀ y ∈ D.hist p, ∃ i ∈ w, firstPass (Certified.rejectSeed D p y) w = some i ∧
    ‖D.exactBlock p y (Certified.actual D p i)‖ < 1/2

private theorem cap_good (D : Certified.Data W Y) (J : Nat) (p : SeedPrefix) (h : p.length≤J) :
    Certified.Good (cap D J) p ↔ Certified.Good D p := by
  induction p with
  | nil => rfl
  | cons w p ih =>
    have hp : p.length < J := by simpa using h
    have hi : ix J p = p := by simp [ix,hp]
    change Certified.Good (cap D J) p ∧ passes D (ix J p) w ↔ Certified.Good D p ∧ passes D p w
    rw [ih hp.le, hi]

private theorem capHyp (D : Certified.Data W Y) (H J : Nat) (hJ : 0<J)
    (step : ∀ p, Certified.Good D p → p.length<J → Step D H p) :
    Certified.Hyp (cap D J) H := by
  have get (p : SeedPrefix) (hg : Certified.Good (cap D J) p) : Step D H (ix J p) := by
    by_cases hp : p.length < J
    · rw [ix, ite_eq_left hp]
      exact step p ((cap_good D J p hp.le).mp hg) hp
    · rw [ix, ite_eq_right hp]
      exact step [] True.intro hJ
  exact ⟨fun p h => (get p h).sizes, fun p h => (get p h).accuracy, fun p h => (get p h).mean⟩

private theorem paths_agree (seeds : List Nat) (R J : Nat) (f g : SeedPrefix → Nat)
    (h : ∀ p : SeedPrefix, p.length = J → f p = g p)
    (j : Nat) (p : SeedPrefix) (hp : p.length+j=J) : paths seeds R f j p = paths seeds R g j p := by
  induction j generalizing p with
  | zero => exact h p (by simpa using hp)
  | succ j ih =>
    change draws _ _ _ = draws _ _ _
    congr 1
    funext w
    exact ih (w::p) (by simp only [List.length_cons]; omega)

/-- No conditions are imposed when J=0, and none are imposed beyond J−1
when J>0. Crucial if one has a nonconstant design size threshold or an end
schedule at which the number of removed rows becomes zero. -/
theorem good_failure (D : Certified.Data W Y) (H e r J : Nat) (hj : J≤2^e)
    (step : ∀ p, Certified.Good D p → p.length<J → Step D H p) :
    let seeds := List.range (2^D.bits)
    let R := H+e+r+2
    let bad := fun p => @decide (¬Certified.Good D p) (Classical.propDecidable _)
    2^r * paths seeds R (fun p => bit (bad p)) J [] ≤ (seeds.length^R)^J := by
  classical
  cases J with
  | zero => simp [paths,Certified.Good,bit]
  | succ J =>
    dsimp only
    have h := Certified.all_selected_contract (cap D (J+1)) (capHyp D H (J+1) (by omega) step)
      e r (J+1) hj
    dsimp only at h
    let f := fun p => bit (@decide (¬Certified.Good D p) (Classical.propDecidable _))
    let g := fun p => bit (@decide (¬Certified.Good (cap D (J+1)) p) (Classical.propDecidable _))
    have same (p : SeedPrefix) (hp : p.length = J+1) : f p = g p := by
      by_cases hd : Certified.Good D p
      · have hc := (cap_good D (J+1) p hp.le).2 hd
        simp [f,g,hd,hc]
      · have hc : ¬Certified.Good (cap D (J+1)) p := fun v => hd ((cap_good D (J+1) p hp.le).1 v)
        simp [f,g,hd,hc]
    change 2^r * paths (List.range (2^D.bits)) (H+e+r+2) f (J+1) [] ≤ _
    rw [paths_agree _ _ _ f g same _ [] (by simp)]
    exact h

open OracleRecords SampledRecords SampledCodeBank

/-- Failure at any reached record selection, with one-step numerical and
design estimates needed only at active prefixes of this actual run. -/
theorem selected_failure {C : Config} (S : Setup C) (target : Exact C) (H e r : Nat)
    (hj : C.J ≤ 2^e)
    (step : ∀ p, Certified.Good (data S target) p → p.length<C.J → Step (data S target) H p) :
    let seeds := List.range (2^S.bits)
    let R := H+e+r+2
    let bad := fun p => @decide (¬Works S target p) (Classical.propDecidable _)
    2^r * paths seeds R (fun p => bit (bad p)) C.J [] ≤ (seeds.length^R)^C.J := by
  classical
  dsimp only
  let f := fun p => bit (@decide (¬Works S target p) (Classical.propDecidable _))
  let g := fun p => bit (@decide (¬Certified.Good (data S target) p) (Classical.propDecidable _))
  have hm (p : SeedPrefix) : f p ≤ g p := by
    by_cases h : Certified.Good (data S target) p
    · simp [f,g,h,works_of_good S target h,History.bit]
    · have h1 := @decide_eq_true _ (Classical.propDecidable _) h
      simp only [g,h1]
      have hb (b : Bool) : History.bit b ≤ History.bit true := by cases b <;> decide
      exact hb _
  have mono (j : Nat) (p : SeedPrefix) :
      paths (List.range (2^S.bits)) (H+e+r+2) f j p ≤ paths (List.range (2^S.bits)) (H+e+r+2) g j p := by
    induction j generalizing p with
    | zero => exact hm p
    | succ j ih => exact draws_mono _ _ (fun w => ih (w::p))
  exact (Nat.mul_le_mul_left _ (mono C.J [])).trans (good_failure _ H e r C.J hj step)

end LinearQuerySynthesis.RandomSubcubic.FiniteHorizon
