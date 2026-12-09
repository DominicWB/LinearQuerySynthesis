import LinearQuerySynthesis.RandomSubcubic.RecursiveConfidence
/-! Choose an explicit precision offset for the fixed terminal amplifier.
The requested error is for the joint output channel; the success fraction
has no path-length qualification. Gate decompositions for fixed matrices
are not counted by this raw Boolean query theorem. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecursiveAccuracy
noncomputable section
open Matrix OracleRecords RecordHistory SampledCodeBank RecursiveCircuit
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def lipBound (q : ℕ) := 2*(q+1)*(2*q+1)*7^q
def offset (q J : ℕ) := Nat.clog 2 (lipBound q+32*J+1)
def depth (q J p : ℕ) := p+offset q J+3

theorem offset_bound (q J : ℕ) : offset q J ≤
    Nat.clog 2 (lipBound q+33) + Nat.clog 2 (J+1) := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact (by nlinarith [Nat.zero_le (lipBound q * J)] :
    lipBound q+32*J+1 ≤ (lipBound q+33)*(J+1)).trans
    (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))

theorem error (C : Config) (cut p a : ℕ)
    (hl : depth (FixedTerminal.rounds cut) C.J p ≤ C.L)
    (ha : depth (FixedTerminal.rounds cut) C.J p ≤ a) :
    4*Real.sqrt 2*err C cut ((1/2:ℝ)^a) ((1/2:ℝ)^a) C.J ≤ (1/2:ℝ)^p := by
  let q := FixedTerminal.rounds cut
  let v := offset q C.J
  let s := depth q C.J p
  have h₁ : (1/2:ℝ)^a ≤ (1/2:ℝ)^s := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have h₂ : (1/2:ℝ)^(2*C.L) ≤ (1/2:ℝ)^s :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [s,q]; omega)
  have hlip : 0≤ampLip q := by unfold ampLip; positivity
  have hq : ampLip q ≤ (lipBound q:ℕ) := by
    simpa [lipBound] using ampLip_le q
  have hbudget : ampLip q + 32*(C.J:ℝ) ≤ (2:ℝ)^v := by
    have hh : lipBound q+32*C.J ≤ 2^v :=
      (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
    have hh' : (lipBound q:ℝ)+32*(C.J:ℝ) ≤ (2:ℝ)^v := by exact_mod_cast hh
    linarith
  have he : err C cut ((1/2:ℝ)^a) ((1/2:ℝ)^a) C.J ≤ (2:ℝ)^v * (1/2:ℝ)^s := by
    change ampLip q * _ + (C.J:ℝ) * (16*(_+_)) ≤ _
    calc
      _ ≤ ampLip q * (1/2:ℝ)^s + (C.J:ℝ)*(16*((1/2:ℝ)^s+(1/2:ℝ)^s)) := by gcongr
      _ = (ampLip q+32*(C.J:ℝ))*(1/2:ℝ)^s := by ring
      _ ≤ _ := by gcongr
  have hsqrt : 4*Real.sqrt 2 ≤ 8 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2), Real.sqrt_nonneg 2]
  calc
    _ ≤ (4*Real.sqrt 2)*((2:ℝ)^v*(1/2:ℝ)^s) := by gcongr
    _ ≤ 8*((2:ℝ)^v*(1/2:ℝ)^s) := by gcongr
    _ = (1/2:ℝ)^p := by
      dsimp [s,depth]
      change 8*((2:ℝ)^v*(1/2:ℝ)^(p+v+3)) = _
      rw [pow_add,pow_add]
      rw [one_div,inv_pow,inv_pow]
      field_simp
      ring

theorem calls (n : ℕ) :
    3*(28*PublicDepth.levels n+2*(2*FixedTerminal.rounds PublicDepth.cutoff+1))
      ≤ 11010048*n+786462 := by
  have h := PublicDepth.linear n
  change PublicDepth.levels n ≤ 131072*n at h
  have H : FixedTerminal.rounds PublicDepth.cutoff = 65538 := by
    change 2 * (Nat.sqrt (32768^2) + 1) = 65538
    rw [Nat.sqrt_eq']
  rw [H]
  omega

/-- Inspect the actual circuit, evaluated with the raw Boolean oracle and with
the clean joint port, on every complete tape. -/
def Passes {C : Config} [NeZero C.Q] {k r : ℕ} (S : Bilinear.Scheme k r) (hk : 1<k)
    (length : ℕ → ℕ) (b : Bank C) (cut maxCalls p : ℕ) (X : ArrayAt C C.J)
    (U : Mat C C.J) : Prop :=
  let core := ext C cut length
  let E := outPort C cut length
  let fa := (routing C cut length).append ((false,false) : QuantumAssembly.Aux)
  let enc := Equiv.refl (Fin (card C C.J))
  let circuit := ProjectedAddress.recompile fa enc (QuantumAssembly.clean core E E)
  let A := ProjectedAddress.port fa enc * withAncillas E
  circuit.queries ≤ maxCalls ∧
    Channels.DiamondNormLE (Channels.conjMap (circuit.eval (fastBit S hk b X) * A) -
      Channels.conjMap (A*U)) ((1/2:ℝ)^p)

private theorem bad_complete (seeds : List ℕ) (R J : ℕ) (f g : Pipeline.SeedPrefix → Prop)
    (h : ∀ p, p.length=J → f p → g p) (j : ℕ) (p : Pipeline.SeedPrefix)
    (hp : p.length+j=J) :
    Pipeline.paths seeds R (fun t => History.bit (@decide (¬g t) (Classical.propDecidable _))) j p ≤
    Pipeline.paths seeds R (fun t => History.bit (@decide (¬f t) (Classical.propDecidable _))) j p := by
  classical
  induction j generalizing p with
  | zero =>
    simp only [Pipeline.paths]
    by_cases hf : f p
    · simp [hf,h p (by simpa using hp) hf]
    · by_cases hg : g p <;> simp [hf,hg,History.bit]
  | succ j ih =>
    exact History.draws_mono _ _ (fun w => ih (w::p) (by simp only [List.length_cons]; omega))

/-- In the exact fixed-matrix/Boolean query model: error 2^-p, failure
probability at most 2^-r, and at most a universal affine function of n queries.
The hypotheses on the record writer and address registers here are scalar
public sizing conditions and do not refer to circuit behaviour or to a tape. -/
theorem compiled (C : Config) [NeZero C.Q] {k rank : ℕ}
    (sch : Bilinear.Scheme k rank) (hq : Bilinear.BaseIdentity sch) (hk : 1<k)
    (C₀ n u r p a : ℕ) (mix : ScheduledBank.Mixing C₀)
    (X : ArrayAt (ScheduledBank.config C C₀ n) (ScheduledBank.config C C₀ n).J)
    (U : Mat (ScheduledBank.config C C₀ n) (ScheduledBank.config C C₀ n).J)
    (hU : U∈unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget (u+8) (ScheduledBank.config C C₀ n).J)
    (δ : ℝ) :
    let D := ScheduledBank.config C C₀ n
    let g := ScheduledBank.steps D C₀
    let D' := PrecisionSchedule.configure D (u+8) n g
    letI : NeZero D'.Q := ‹NeZero C.Q›
    let bits := ScheduledBank.seedBits C₀ n
    let S := PhysicalBank.setup D' g bits X
    let H := (D.K*(D.L+1))*D.J
    let e := Nat.clog 2 (D.J+1)
    let t := depth (FixedTerminal.rounds PublicDepth.cutoff) D.J p
    t≤D.L → t≤a →
    RecursiveConfidence.Parameters D' (PrecisionSchedule.budget (u+8)) PublicDepth.cutoff
      ((1/2:ℝ)^a) ((1/2:ℝ)^a) δ →
    let bad := fun v => @decide (¬Passes sch hk g (fill S v) PublicDepth.cutoff
      (11010048*n+786462) p X U) (Classical.propDecidable _)
    2^r * Pipeline.paths (List.range (2^bits)) (H+e+r+2) (fun v => History.bit (bad v)) D.J [] ≤
      (((List.range (2^bits)).length)^(H+e+r+2))^D.J := by
  let D := ScheduledBank.config C C₀ n
  let g := ScheduledBank.steps D C₀
  let D' := PrecisionSchedule.configure D (u+8) n g
  let _ : NeZero D'.Q := ‹NeZero C.Q›
  let S := PhysicalBank.setup D' g (ScheduledBank.seedBits C₀ n) X
  dsimp only
  intro hl ha P
  have conf := RecursiveConfidence.compiled C sch hq hk C₀ n u r mix X U hU hin
    ((1/2:ℝ)^a) ((1/2:ℝ)^a) δ P
  have imp (t : Pipeline.SeedPrefix) (len : t.length = D.J)
      (hh : t.length=D.J → RecursiveConfidence.Quantum sch hk g
        (fill S t) PublicDepth.cutoff ((1/2:ℝ)^a) ((1/2:ℝ)^a) X U) :
      Passes sch hk g (fill S t) PublicDepth.cutoff (11010048*n+786462) p X U := by
    obtain ⟨hc,he⟩ := hh len
    refine ⟨hc.le.trans (calls n), he.mono (error D' _ p a hl ha)⟩
  exact (Nat.mul_le_mul_left (2^r) (bad_complete _ _ D.J _ _ imp D.J [] (by simp))).trans conf

end
end LinearQuerySynthesis.RandomSubcubic.RecursiveAccuracy
