import LinearQuerySynthesis.RandomSubcubic.FixedTerminal
import LinearQuerySynthesis.RandomSubcubic.PhysicalDesign

/-! On one good tape the *same* terminal circuit works on the leaf records
produced along every phase history. This is a probability theorem about a
physical Boolean-query leaf circuit, not about the still-unassembled coherent
composition of all parent and child circuits. -/
namespace LinearQuerySynthesis.RandomSubcubic.TerminalFamily
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
open Matrix OracleRecords RecordHistory SampledRecords SampledCodeBank FixedTerminal
open scoped Matrix Matrix.Norms.L2Operator
variable {C : Config} [NeZero C.Q] [NeZero C.d₀]

/-- The record precision and public capacities, independent of the target and seeds. -/
structure Budget (C : Config) (cut : ℕ) (e ν : ℝ) : Prop where
  dim : C.d₀ ≤ cut
  label : 2*C.d₀ ≤ 2^C.K₁
  record : (C.Q+1)*(C.Q+1)*2^C.Bbits ≤ 2^C.K₂
  e₀ : 0 ≤ e
  e₁ : e ≤ 1
  prec : 7 ≤ C.prec
  bits : 1 ≤ C.Bbits
  phase : (C.Bbits-1 : ℕ)*(Real.pi*(28*(1/2:ℝ)^C.prec)) ≤ Real.pi/8
  coarse : 28*(1/2:ℝ)^C.prec ≤ 1/2
  ν₀ : 0 ≤ ν
  combined : Real.pi/2^C.Bbits + 2*(C.Bbits-1 : ℕ)*(Real.pi*(28*(1/2:ℝ)^C.prec)) +
    Real.sqrt (2*Fintype.card (Fin C.d₀ ⊕ Unit)/C.Q) + e/2 ≤ ν

def circuit (C : Config) [NeZero C.Q] [NeZero C.d₀] (cut : ℕ) :=
  let q := rounds cut
  compile (amplify (d := C.d₀) (L := C.L) (K₁ := C.K₁) (K₂ := C.K₂) (Q := C.Q)
    (2^C.Bbits) (atten C.d₀ q) (recordTag C 0 0) (recordTag C 0 1) q)

def port (C : Config) [NeZero C.Q] [NeZero C.d₀] :
    Matrix (CReg (Tag C) (C.K₁+C.K₂) (FixedTerminal.Register C)) (Fin C.d₀) ℂ :=
  cleanEmb (Y := FixedTerminal.Register C) (T := Tag C) (K := C.K₁+C.K₂) *
    tPortM (d := C.d₀) (L := C.L) (K₁ := C.K₁) (K₂ := C.K₂) (Q := C.Q)

def Works (S : Setup C) (F : Rot C) (U : Mat C C.J) (cut : ℕ) (ν : ℝ)
    (tape : Pipeline.SeedPrefix) : Prop :=
  tape.length=C.J → ∀ ps : PhasePath C C.J, ∃ (A : ArrayAt C 0) (V : Matrix (Fin C.d₀) (Fin C.d₀) ℂ),
    follow (fill S tape) C.J S.root ps = some A ∧ Reach (fill S tape) F S.root U 0 A V ∧
    V ∈ unitaryGroup _ ℂ ∧ (circuit C cut).queries = 2*(2*rounds cut+1) ∧
    ‖(port C)ᴴ * (circuit C cut).eval (tagOracle (values (fill S tape) A)) * port C - (V : Matrix (Fin C.d₀) (Fin C.d₀) ℂ)‖ ≤ ampLip (rounds cut)*ν

theorem of_paths (S : Setup C) (F : Rot C) (U : Mat C C.J) (B : ℕ → ℝ)
    {cut : ℕ} {ν : ℝ} (P : Budget C cut (B 0) ν) (tape : Pipeline.SeedPrefix)
    (all : JoinedHistory.AllPaths S F U B tape) : Works S F U cut ν tape := by
  intro hl ps
  obtain ⟨A,V,ha,hr,hv,he⟩ := all hl ps
  have h := reader_cutoff (fill S tape) A cut P.dim hv P.label P.record P.e₀ P.e₁ he
    P.prec P.bits P.phase P.coarse P.ν₀ P.combined
  exact ⟨A,V,ha,hr,hv,h.2.1,h.2.2.2⟩

private theorem transfer (seeds : List ℕ) (R : ℕ) (f g : Pipeline.SeedPrefix → Prop)
    (h : ∀ p, f p → g p) (j : ℕ) (p : Pipeline.SeedPrefix) :
    Pipeline.paths seeds R (fun t => History.bit (@decide (¬g t) (Classical.propDecidable _))) j p ≤
    Pipeline.paths seeds R (fun t => History.bit (@decide (¬f t) (Classical.propDecidable _))) j p := by
  classical
  induction j generalizing p with
  | zero =>
    simp only [Pipeline.paths]
    by_cases hf : f p
    · simp [hf,h p hf]
    · by_cases hg : g p <;> simp [hf,hg,History.bit]
  | succ j ih => exact History.draws_mono _ _ (fun w => ih (w::p))

/-- The confidence estimate now applies to a physical computed leaf output
on every phase history; no new union bound and no extra random tape. -/
theorem failure (C : Config) [NeZero C.Q] [NeZero C.d₀]
    (u n : ℕ) (hu : 8≤u) (steps : ℕ → ℕ) (bits : ℕ)
    (P : PhysicalDesign.Public C steps bits) (X : ArrayAt C C.J) (U : Mat C C.J)
    (hU : U ∈ unitaryGroup _ ℂ) (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget u C.J)
    (hd : ∀ i<C.J, dim C (i+1)≤2^n) (hs : ∀ i<C.J, 0<C.drop (i+1))
    (e r cut : ℕ) (ν : ℝ) (hj : C.J≤2^e)
    (bud : Budget (PrecisionSchedule.configure C u n steps) cut (PrecisionSchedule.budget u 0) ν) :
    let C' := PrecisionSchedule.configure C u n steps
    letI : NeZero C'.Q := ‹NeZero C.Q›
    letI : NeZero C'.d₀ := ‹NeZero C.d₀›
    let S := PhysicalBank.setup C' steps bits X
    let F := GateBank.mixer (C := C') steps (GateFactor.front C')
    let H := C.K*(C.L+1)*C.J
    let bad := fun t => @decide (¬Works S F U cut ν t) (Classical.propDecidable _)
    2^r * Pipeline.paths (List.range (2^bits)) (H+e+r+2) (fun t => History.bit (bad t)) C.J [] ≤
      (((List.range (2^bits)).length)^(H+e+r+2))^C.J := by
  let C' := PrecisionSchedule.configure C u n steps
  let _ : NeZero C'.Q := ‹NeZero C.Q›
  let _ : NeZero C'.d₀ := ‹NeZero C.d₀›
  let S := PhysicalBank.setup C' steps bits X
  let F := GateBank.mixer (C := C') steps (GateFactor.front C')
  have h := PhysicalDesign.terminal C u n hu steps bits P X U hU hin hd hs e r hj
  exact (Nat.mul_le_mul_left _ (transfer _ _ _ _ (fun t v => of_paths S F U _ bud t v) C.J [])).trans h

end
end LinearQuerySynthesis.RandomSubcubic.TerminalFamily
