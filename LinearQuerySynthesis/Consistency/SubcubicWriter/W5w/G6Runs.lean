import LinearQuerySynthesis.Consistency.SubcubicWriter.W5w.G6Claim
import LinearQuerySynthesis.Consistency.SubcubicWriter.SubcubicJoin.BodyUncond

/-! Supporting definitions and lemmas (`BodyRuns`, `bodyRuns`, `TermRuns`, `termRuns`, `RootRuns`, `rootRuns`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section

namespace G6

section
open IBC IBC.LP RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin FrontTwin
/-- Level-body runner contract for one program `T` and constants `c, j` (discharged by `SubcubicJoin.bodyC_spec_uncond`). -/
def BodyRuns (T : LProg) (c j : ℕ) : Prop :=
  ∀ (C₀ n p : ℕ) (R : Recipe (final C₀ n p))
      (i aK aU Z : ℕ) (m : Mem) (s : St),
      FrontOK (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) → i < (final C₀ n p).J →
      Bilinear.BaseIdentity R.formula →
      FrontHeap (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU m →
      bodyFit R i c j ≤ Z → T.lmax ≤ Z → 3 + 64 + T.depth < 2 ^ Z →
      EnvB Z (frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++ pubArgs C₀ n p i) →
      MemB Z m →
      m.buf.length + (c * (frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 1) +
        tailWork C₀ n p i c j) < 2 ^ Z →
      m.heap.length + (c * (frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 1) +
        tailWork C₀ n p i c j) < 2 ^ Z →
      Inv (frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++ pubArgs C₀ n p i) m s →
      let xs := frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++ pubArgs C₀ n p i
      (bodyC R i c j Z).val = bodies R i ∧
        (T.run xs m).buf = m.buf ++ encBody (bodyC R i c j Z).val ∧
        Inv xs (T.run xs m) ((comp 64 T).run s).val ∧ MemB Z (T.run xs m) ∧
        ((comp 64 T).run s).val.out = s.out ∧
        ((comp 64 T).run s).cost ≤ (bodyC R i c j Z).cost

theorem bodyRuns : ∃ (T : LProg) (c j : ℕ), BodyRuns T c j := SubcubicJoin.bodyC_spec_uncond
end

section
open IBC IBC.LP WiredChain TermTwin RecursiveSchedule
/-- Terminal-circuit runner contract for one program `T` and constants `c, j` (discharged by `SubcubicFile.terminalC_machine_v3_pf`). -/
def TermRuns (T : LProg) (c j : ℕ) : Prop :=
  ∀ (C₀ n p : ℕ)
      (R : RecordRoot.Recipe (final C₀ n p)) (Z : ℕ) (m : Mem) (s : St),
      c * (termSize (final C₀ n p) (RecordRoot.exponent C₀ n p) + 1) ≤ Z → T.lmax ≤ Z →
      3 + 9 + T.depth < 2 ^ Z → EnvB Z (termArgs (final C₀ n p) (RecordRoot.exponent C₀ n p)) → MemB Z m →
      m.buf.length + c * (termSize (final C₀ n p) (RecordRoot.exponent C₀ n p) + 1) ^ j < 2 ^ Z →
      m.heap.length + c * (termSize (final C₀ n p) (RecordRoot.exponent C₀ n p) + 1) ^ j < 2 ^ Z →
      Inv (termArgs (final C₀ n p) (RecordRoot.exponent C₀ n p)) m s →
      let xs := termArgs (final C₀ n p) (RecordRoot.exponent C₀ n p)
      Inv xs (T.run xs m) ((comp 9 T).run s).val ∧
        (T.run xs m).buf = m.buf ++ encCirc (terminalC R c j Z).val ∧
        ((comp 9 T).run s).val.out = s.out ∧ ((comp 9 T).run s).cost ≤ (terminalC R c j Z).cost

theorem termRuns : ∃ (T : LProg) (c j : ℕ), TermRuns T c j := terminalC_machine_v3_pf
end

section
open IBC IBC.LP RootTwin
/-- Root-port runner contract for one program `T` and constant `c` (discharged by `rootC_machine`). -/
def RootRuns (T : LProg) (c : ℕ) : Prop :=
  ∀ (d W e : ℕ) (X : Exec.QArr d d) (aX Z : ℕ) (m : Mem)
      (s : St), HeapAt m aX (rootIn e X) → (2 * d * d + W + e).size + c ≤ Z →
      EnvB Z [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] → MemB Z m →
      m.buf.length + c * (RecordRoot.cap d W e + 1) < 2 ^ Z →
      m.heap.length + c * (RecordRoot.cap d W e + 1) < 2 ^ Z →
      Inv [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] m s →
      (rootC c Z W e X).val = RecordRoot.rootPorts W e X ∧
        (T.run [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] m).buf = m.buf ++ encPins (rootC c Z W e X).val ∧
        Inv [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] (T.run [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] m)
          ((LP.comp 4 T).run s).val ∧
        ((LP.comp 4 T).run s).val.out = s.out ∧
        ((LP.comp 4 T).run s).cost ≤ (rootC c Z W e X).cost

theorem rootRuns : ∃ (T : LProg) (c : ℕ), RootRuns T c := rootC_machine
end

section
open IBC IBC.LP SampleTwin RecursiveSchedule
/-- Sampled-code runner contract for one program `T` (discharged by `codesC_machine`). -/
def CodesRuns (T : LProg) : Prop :=
  ∀ (C₀ n p : ℕ) (tape : Pipeline.SeedPrefix) (Z aT aW : ℕ)
      (m : Mem) (s : St), (∀ w ∈ tape, w.length = tapeR tape) →
      HeapAt m aT (encL tape.flatten) →
      HeapAt m aW (tbl (final C₀ n p).J (GateBank.wires (final C₀ n p)) (ScheduledBank.steps (scheduled C₀ n p) C₀)) →
      codesB (final C₀ n p).J (ScheduledBank.seedBits C₀ n) (GateBank.wires (final C₀ n p))
        (ScheduledBank.steps (scheduled C₀ n p) C₀) ≤ Z →
      T.lmax ≤ Z → 3 + 7 + T.depth < 2 ^ Z →
      EnvB Z (args (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
        (tapeR tape) tape.length aT aW) → MemB Z m →
      m.buf.length + codesW (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂)
        (ScheduledBank.seedBits C₀ n) (tapeR tape) (ScheduledBank.steps (scheduled C₀ n p) C₀) < 2 ^ Z →
      m.heap.length + codesW (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂)
        (ScheduledBank.seedBits C₀ n) (tapeR tape) (ScheduledBank.steps (scheduled C₀ n p) C₀) < 2 ^ Z →
      Inv (args (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
        (tapeR tape) tape.length aT aW) m s →
      let xs := args (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
        (tapeR tape) tape.length aT aW
      Inv xs (T.run xs m) ((comp 7 T).run s).val ∧
        (T.run xs m).buf = m.buf ++ encCodes (codesC C₀ n p tape Z).val ∧
        ((comp 7 T).run s).val.out = s.out ∧ ((comp 7 T).run s).cost ≤ (codesC C₀ n p tape Z).cost

theorem codesRuns : ∃ T : LProg, CodesRuns T := codesC_machine
end

section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
attribute [local instance] instQ

/-- Auxiliary specification `linked_front`. -/
theorem linked_front (rank : RationalNineQuarters) (γ : ℝ) (hγ : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (cf S : ℕ) (B : ℝ), 0<B ∧ SameFormula.Works f ∧ FrontBound γ f cf S ∧
      ∀ (C₀ n p : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix) (i : ℕ),
        i<(final C₀ n p).J → ((frame f cf S C₀ n p X tape i).F.K.cost : ℝ) ≤
          2*((f.k*ComplexStageExponent.xsize n : ℕ):ℝ)^2*
            ((ComplexStageSchedule.coeff (Rational.clear f.formula) cf S*ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)+1+
          B*((ComplexStageExponent.xsize n : ℕ):ℝ)^(9/4+γ)*((ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)^3 := by
  obtain ⟨f, cf, S, B, Bp, lk⟩ := ComplexStageExponent.linked rank γ hγ
  refine ⟨f, cf, S, B, Bp, SameFormula.works f, fun C₀ => ?_,
    fun C₀ n p X tape i hi => (lk C₀ n p i hi).2⟩
  have hE : Enveloped γ (fun n p r =>
      (FrontCount.EQ C₀ n p (RecursiveTape.candidates C₀ n p r)
        (ComplexStageSchedule.coeff (Rational.clear f.formula) cf S) : ℝ)+
      (FrontCount.EP n p (RecursiveTape.candidates C₀ n p r) : ℝ)*
      (2*((f.k*ComplexStageExponent.xsize n : ℕ):ℝ)^2*
        ((ComplexStageSchedule.coeff (Rational.clear f.formula) cf S*ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)+1+
        B*((ComplexStageExponent.xsize n : ℕ):ℝ)^(9/4+γ)*((ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)^3)) :=
    Enveloped.add ((FrontCount.QEQ C₀ _).quad.env (by linarith))
      (Enveloped.poly_mul (FrontCount.PEP C₀).real (fun _ _ _ => Nat.cast_nonneg _)
        (linked_enveloped hγ C₀ f.k _ B Bp.le))
  obtain ⟨K, c, hK⟩ := hE
  refine ⟨K, c, fun n p r X tape legal i hi => ?_⟩
  obtain ⟨ct, kc⟩ := lk C₀ n p i hi
  refine ⟨ct, le_trans ?_ (hK n p r)⟩
  let H := frame f cf S C₀ n p X tape i
  have hm := FrontCount.ds_le f cf S C₀ n p r X tape legal i
  have n1 : H.front.length ≤ FrontCount.EQ C₀ n p (RecursiveTape.candidates C₀ n p r)
      (ComplexStageSchedule.coeff (Rational.clear f.formula) cf S)+
      FrontCount.EP n p (RecursiveTape.candidates C₀ n p r)*H.F.K.cost :=
    (FrontCount.front_le H hi ct).trans (Nat.add_le_add
      (FrontCount.quad_le H hi _ (FrontCount.KW_le H hi) _ hm)
      (Nat.mul_le_mul_right _ (FrontCount.lin_le H hi _ hm)))
  have r1 : (H.front.length : ℝ) ≤ (FrontCount.EQ C₀ n p (RecursiveTape.candidates C₀ n p r)
      (ComplexStageSchedule.coeff (Rational.clear f.formula) cf S) : ℝ)+
      (FrontCount.EP n p (RecursiveTape.candidates C₀ n p r) : ℝ)*(H.F.K.cost : ℝ) := by
    exact_mod_cast n1
  exact r1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left kc (Nat.cast_nonneg _)))
end

end G6
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile

