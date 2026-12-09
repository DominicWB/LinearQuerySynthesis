import LinearQuerySynthesis.Consistency.SubcubicCounts.ColOne
import LinearQuerySynthesis.Consistency.SubcubicLevel
import LinearQuerySynthesis.Consistency.SubcubicCounts.Kinds

/-!
Right after the guarded front `H.front` of a `ChildFrame`, the block `colGates` of
`ColBlock` reads the live chosen array `H.chosen` (`ChildFrame.parent`), which is the
picked candidate's array whenever a candidate is picked (`picked_eq`). The precision facts of
the scheduled configuration are discharged here: `zbits_good`, `7 ≤ prec`, `1 ≤ Bbits`
(`final_values`) and `0 < drop (i+1)` (`PublicDepth.stage`).
-/
namespace LinearQuerySynthesis.RandomSubcubic.ColKinds
open SLC Exec WiredProduct WiredChain OracleRecords RecursiveSchedule RecordRoot RecordDispatchStage
open RecordLevelBody ComplexWireChain ComplexFeedbackInput ColumnKinds
set_option synthInstance.maxSize 8192
attribute [-instance] Refined.instEnumPiFin

local instance instQ (C₀ n p : ℕ) : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)

variable {C₀ n p i : ℕ}

noncomputable section
variable (H : ChildFrame C₀ n p i (final C₀ n p)) (kb : ℕ → List Gt) (k0 k1 : ℕ → List ℕ)

/-- Gates of the column part when its first gate writes wire `base`. -/
def gatesK (base : ℕ) : List Gt :=
  colGates H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b H.F.layout.outW H.F.layout.outW
    H.chosen kb k0 k1 base
/-- Output pins of kind `k` (meaningful for `k = 0, 1, 4, 5`). -/
def pinsK (base : ℕ) (k : Fin 8) : List ℕ :=
  if k=0 then out₀ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b H.F.layout.outW
    H.F.layout.outW H.chosen kb k0 base
  else if k=1 then out₁ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b H.F.layout.outW
    H.F.layout.outW H.chosen kb k1 base
  else if k=4 then out₄ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b H.F.layout.outW
    H.F.layout.outW H.chosen kb k0 base
  else out₅ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b H.F.layout.outW
    H.F.layout.outW H.chosen kb k1 base
/-- Auxiliary specification `costK`. -/
def costK (kc : ℕ) : ℕ :=
  colCost H.C (exponent C₀ n p) i H.F.layout.b H.F.layout.outW H.F.layout.outW kc
end


set_option maxHeartbeats 400000 in
/--
 Right after `H.front`, the column part is well formed,
within `costK`, and carries the record words of kinds 0, 1, 4 and 5.
-/
theorem kindsK (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J) (ct : Certified H.F.K)
    (idn : Bilinear.BaseIdentity H.recipe.formula) (rows : H.ds=H.F.bank.codes i)
    {kb : ℕ → List Gt} {k0 k1 : ℕ → List ℕ} {kc : ℕ}
    (keep : KeptSpec H.C (exponent C₀ n p) i kb k0 k1 kc) (base : ℕ)
    (hbase : base=H.base+H.front.length) :
    WF base (gatesK H kb k0 k1 base) ∧ (gatesK H kb k0 k1 base).length≤costK H kc ∧
      ∀ k : Fin 8, (k=0 ∨ k=1 ∨ k=4 ∨ k=5) →
        Below (base+(gatesK H kb k0 k1 base).length) (pinsK H kb k0 k1 base k) ∧
        (pinsK H kb k0 k1 base k).length=AssembledBit.K H.C ∧
        KindWords H.F.bank (eng H) (exponent C₀ n p) i (H.front++gatesK H kb k0 k1 base) k
          (pinsK H kb k0 k1 base k) := by
  have hi' : i+1≤H.C.J := hi
  have good := ZPhase.zbits_good C₀ n p
  have vals := ZPhase.final_values C₀ n p
  have hp : 7≤H.C.prec := by
    show 7≤(final C₀ n p).prec
    rw [vals.prec]; unfold RecordPrecision.bits; omega
  have hbB : 1≤H.C.Bbits := by
    show 1≤(final C₀ n p).Bbits
    rw [vals.bbits]; unfold RecordPrecision.bits; omega
  have hs0 : 0<H.C.drop (i+1) :=
    (PublicDepth.stage (ScheduledBank.pad (config n p) C₀ n) n i hi).2.2.2.1
  have hb' : base=width H.C (exponent C₀ n p) (i+1)+H.front.length := hbase
  -- the block on one state, with the parent's live array
  have at1 (x : WiredChainOracle.State H.C (i+1)) (hx : admissible H.C (exponent C₀ n p) (i+1) x) :=
    one hi' good hp hbB hs0 (H.F.bank.perm i) H.F.layout.b H.F.layout.outW H.F.layout.outW
      H.chosen keep x hx H.front base hb' _ rfl (H.F.layout.actual x.1 H.ds)
      (by rw [hbase]; exact (H.parent hi ct x hx).2.2.2.2.1)
  obtain ⟨wf,len,⟨b0,b1,b4,b5⟩,⟨l0,l1,l4,l5⟩,-⟩ := at1 _ (demo H)
  refine ⟨wf,len,?_⟩
  have e0 : pinsK H kb k0 k1 base 0=out₀ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b
      H.F.layout.outW H.F.layout.outW H.chosen kb k0 base := ite_eq_left rfl
  have e1 : pinsK H kb k0 k1 base 1=out₁ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b
      H.F.layout.outW H.F.layout.outW H.chosen kb k1 base := by
    unfold pinsK; rw [ite_eq_right (by decide),ite_eq_left rfl]
  have e4 : pinsK H kb k0 k1 base 4=out₄ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b
      H.F.layout.outW H.F.layout.outW H.chosen kb k0 base := by
    unfold pinsK; rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left rfl]
  have e5 : pinsK H kb k0 k1 base 5=out₅ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b
      H.F.layout.outW H.F.layout.outW H.chosen kb k1 base := by
    unfold pinsK; rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide)]
  -- the record words
  have words (x : WiredChainOracle.State H.C (i+1)) (hx : admissible H.C (exponent C₀ n p) (i+1) x)
      (w : Code H.C) (A : ArrayAt H.C (i+1)) (pk : RecordDispatchLocal.picked (eng H) i x=some (w,A)) :
      H.F.layout.actual x.1 H.ds=A := by
    rw [picked_eq H idn rows] at pk
    have ch : chooseList H.F.bank i x.1 H.ds=some (w,A) := by
      split at pk
      · exact pk
      · cases pk
    show ((chooseList H.F.bank i x.1 H.ds).map Prod.snd).getD (QArr.ofMat 0)=A
    rw [ch]; rfl
  have split (x : WiredChainOracle.State H.C (i+1)) :
      run (state H.C (exponent C₀ n p) (i+1) x) (width H.C (exponent C₀ n p) (i+1))
          (H.front++gatesK H kb k0 k1 base)=
        run (run (state H.C (exponent C₀ n p) (i+1) x) (width H.C (exponent C₀ n p) (i+1)) H.front)
          base (gatesK H kb k0 k1 base) := by
    rw [run_append,hb']
  intro k hk
  rcases hk with rfl|rfl|rfl|rfl
  · rw [e0]
    refine ⟨b0,l0,fun x hx w A pk => ?_⟩
    obtain ⟨-,-,-,-,v,-,-,-⟩ := at1 x hx
    rw [words x hx w A pk] at v
    dsimp only
    rw [split]
    exact v
  · rw [e1]
    refine ⟨b1,l1,fun x hx w A pk => ?_⟩
    obtain ⟨-,-,-,-,-,v,-,-⟩ := at1 x hx
    rw [words x hx w A pk] at v
    dsimp only
    rw [split]
    exact v
  · rw [e4]
    refine ⟨b4,l4,fun x hx w A pk => ?_⟩
    obtain ⟨-,-,-,-,-,-,v,-⟩ := at1 x hx
    rw [words x hx w A pk] at v
    dsimp only
    rw [split]
    exact v
  · rw [e5]
    refine ⟨b5,l5,fun x hx w A pk => ?_⟩
    obtain ⟨-,-,-,-,-,-,-,v⟩ := at1 x hx
    rw [words x hx w A pk] at v
    dsimp only
    rw [split]
    exact v

end LinearQuerySynthesis.RandomSubcubic.ColKinds
