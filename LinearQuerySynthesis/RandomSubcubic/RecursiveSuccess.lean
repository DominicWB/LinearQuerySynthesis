import LinearQuerySynthesis.RandomSubcubic.RecursiveSchedule
/-! Quantifier and boundary checks for the closed raw-query theorem. In
particular, a successful tape is a *sampleable* table with exactly R seeds
in each of its J rows; it need not work simultaneously for all inputs. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecursiveSchedule
noncomputable section
open Matrix OracleRecords RecordHistory SampledCodeBank
open scoped Matrix Matrix.Norms.L2Operator

theorem top_dim (C₀ n p : ℕ) : dim (scheduled C₀ n p) (scheduled C₀ n p).J=2^n :=
  ScheduledBank.top _ _ _

theorem zero_stages (n : ℕ) : PublicDepth.levels n=0 ↔ n≤30 := by
  constructor
  · intro he
    have h := PublicDepth.terminal n
    rw [he] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (show 2^n≤2^30 from h)
  · intro h
    have H : PublicDepth.atDepth n 0 ≤ PublicDepth.cutoff := Nat.pow_le_pow_right (by decide) h
    by_contra! hz
    have hh := PublicDepth.active (n:=n) (j:=0) (Nat.pos_of_ne_zero hz)
    exact (not_lt_of_ge H) hh

def Legal (seeds : List ℕ) (R : ℕ) (t : Pipeline.SeedPrefix) :=
  ∀ w∈t, w.length=R ∧ ∀ x∈w, x∈seeds

private theorem mass_on (seeds : List ℕ) (f : ℕ→ℕ) (c : ℕ)
    (h : ∀ x∈seeds, f x=c) : History.mass seeds f=seeds.length*c := by
  induction seeds with
  | nil => simp [History.mass]
  | cons x xs ih =>
    rw [History.mass,h x (by simp),ih (fun y hy => h y (by simp [hy]))]
    simp [Nat.add_mul,Nat.add_comm]

private theorem draws_on (seeds : List ℕ) (c r : ℕ) (f : List ℕ→ℕ)
    (h : ∀ w, w.length=r → (∀ x∈w,x∈seeds) → f w=c) :
    History.draws seeds r f = seeds.length^r*c := by
  induction r generalizing f with
  | zero => simpa [History.draws] using h [] rfl (by simp)
  | succ r ih =>
    rw [History.draws]
    calc
      _ = seeds.length*(seeds.length^r*c) := by
        apply mass_on
        intro x hx
        apply ih
        intro w hw good
        exact h (x::w) (by simp [hw]) (by simpa using And.intro hx good)
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

private theorem paths_on (seeds : List ℕ) (R J : ℕ) (f : Pipeline.SeedPrefix→ℕ)
    (h : ∀ p, p.length=J → Legal seeds R p → f p=1)
    (j : ℕ) (p : Pipeline.SeedPrefix) (n : p.length+j=J) (good : Legal seeds R p) :
    Pipeline.paths seeds R f j p = (seeds.length^R)^j := by
  induction j generalizing p with
  | zero => simpa [Pipeline.paths] using h p (by simpa using n) good
  | succ j ih =>
    rw [Pipeline.paths]
    calc
      _ = seeds.length^R * (seeds.length^R)^j := by
        apply draws_on
        intro w hw ok
        exact ih (w::p) (by simp only [List.length_cons]; omega) (by
          intro v hv
          rcases List.mem_cons.mp hv with he|he
          · subst v; exact ⟨hw,ok⟩
          · exact good v he)
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem exists_legal (seeds : List ℕ) (hn : 0<seeds.length) (R J : ℕ)
    (P : Pipeline.SeedPrefix→Prop)
    (h : 2*Pipeline.paths seeds R (fun t => History.bit
      (@decide (¬P t) (Classical.propDecidable _))) J [] ≤ (seeds.length^R)^J) :
    ∃ t, t.length=J ∧ Legal seeds R t ∧ P t := by
  classical
  by_contra! bad
  have ha := paths_on seeds R J (fun t => History.bit
    (@decide (¬P t) (Classical.propDecidable _))) (fun t ht ok => by simp [bad t ht ok,History.bit])
    J [] (by simp) (by simp [Legal])
  rw [ha] at h
  have hp := Nat.pow_pos (Nat.pow_pos hn (n:=R)) (n:=J)
  omega

/-- An actual finite tape for every target; there are no nonexistent rows
or out-of-alphabet seed witnesses. The exact circuit in Passes depends only
on the public sizes/walk schedule, while the oracle can depend on U and t. -/
theorem successful (C₀ n p : ℕ) (mix : ScheduledBank.Mixing C₀)
    (U : Mat (scheduled C₀ n p) (scheduled C₀ n p).J) (hU : U∈unitaryGroup _ ℂ) :
    let D := scheduled C₀ n p
    let g := ScheduledBank.steps D C₀
    let C := final C₀ n p
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
    let bits := ScheduledBank.seedBits C₀ n
    let X := rounded C₀ n p U
    let S := PhysicalBank.setup C g bits X
    let R := D.K*(D.L+1)*D.J+Nat.clog 2 (D.J+1)+1+2
    ∃ t, t.length=D.J ∧ Legal (List.range (2^bits)) R t ∧
      RecursiveAccuracy.Passes Strassen.formula (by decide) g (fill S t) PublicDepth.cutoff
        (11010048*n+786462) p X U := by
  exact exists_legal _ (by rw [List.length_range]; exact Nat.two_pow_pos _) _ _ _
    (strassen C₀ n p 1 mix U hU)
end
end LinearQuerySynthesis.RandomSubcubic.RecursiveSchedule
