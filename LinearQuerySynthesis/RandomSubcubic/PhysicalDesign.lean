import LinearQuerySynthesis.RandomSubcubic.PhysicalComparator
import LinearQuerySynthesis.RandomSubcubic.SlotTwirl

/-! Local-design input for the public physical walk, with no numerical or
target-dependent premiss. In the final theorem the exact paired comparator,
its norm and its true relation to the rounded Gram test are constructed
internally. The distribution and design tolerance depend on public sizes only. -/
namespace LinearQuerySynthesis.RandomSubcubic.PhysicalDesign
noncomputable section
open Matrix MeasureTheory OracleRecords SampledRecords GateFactor
open scoped Matrix Matrix.Norms.L2Operator

local instance (d : ℕ) : MeasurableSpace (HaarMatrix.GroupM d) := borel _
local instance (d : ℕ) : BorelSpace (HaarMatrix.GroupM d) := ⟨rfl⟩

def alphabetWords (a g : ℕ) := Walk.wordSeeds (SampledCodes.alphabet a) g

def raw (a : ℕ) (w : List ℕ) : Matrix (Fin (2^a)) (Fin (2^a)) ℂ :=
  let u := (wordEquiv a).symm
  (UndoBasis.eval Elem.EG.mat (w.filterMap (GateFields.localGate a))).submatrix u u

def fetched (C : Config) (steps : ℕ → ℕ) (i : ℕ) (w : List ℕ) :
    Matrix (Fin (2^(GateBank.wires C i))) (Fin (2^(GateBank.wires C i))) ℂ :=
  let a := GateBank.wires C i
  let u := (wordEquiv a).symm
  (UndoBasis.eval Elem.EG.mat (GateBank.gates C steps i (GateFields.code a (C.K₁+C.K₂) w))).submatrix u u

private theorem word_length {xs : List ℕ} {w : List ℕ} {g : ℕ} (h : w ∈ Walk.wordSeeds xs g) :
    w.length = g := by
  induction g generalizing w with
  | zero =>
    have eq : w = [] := by simpa [Walk.wordSeeds] using h
    simp [eq]
  | succ g ih =>
    obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp h
    simp [ih hy]

theorem fetch_eq (C : Config) (steps : ℕ → ℕ) (i : ℕ) (w : List ℕ)
    (hw : w ∈ alphabetWords (GateBank.wires C i) (steps i))
    (cap : (GateFields.radix (GateBank.wires C i))^(steps i) ≤ 2^(C.K₁+C.K₂)) :
    fetched C steps i w = raw (GateBank.wires C i) w := by
  have len := word_length hw
  have digits (x : ℕ) (hx : x∈w) :=
    SampledCodes.alphabet_valid (PublicWalk.mem_word hw x hx)
  have h := GateFields.decode_code (GateBank.wires C i) (C.K₁+C.K₂) w digits (len ▸ cap)
  rw [len] at h
  dsimp only [fetched, raw, GateBank.gates]
  rw [h]

/-- This is the sole distributional input: a *single* target-independent
finite-word twirl on a public number of qubits. The law is the physical
eleven-slot law (expressed as nine wire codes with repetitions). The
Haar measure witness is normalised and right invariant. -/
structure WalkInput (a s g : ℕ) where
  μ : Measure (HaarMatrix.GroupM (2^a))
  prob : IsProbabilityMeasure μ
  inv : μ.IsMulRightInvariant
  design : letI := prob
    let words := alphabetWords a g
    let t := HaarCutoff.order s
    Channels.DiamondNormLE
      (TwirlChannel.walkTwirl (fun i : Fin words.length => raw a (words.get i)) t -
       TwirlChannel.lawTwirl μ (fun u : HaarMatrix.GroupM (2^a) => u.val) t (HaarMatrix.integral μ t))
      (HaarCutoff.twirlTolerance s t)

/-- All fields below are public dimension, word-capacity or seed-budget
inequalities, apart from the external finite-walk design theorem. No
probability, precision or trace-moment statement about the target is input. -/
structure Public (C : Config) (steps : ℕ → ℕ) (bits : ℕ) where
  big : ∀ i<C.J, LocalDesign.cutoff ≤ 2^(GateBank.wires C i)
  thin : ∀ i<C.J, 32768*C.drop (i+1) ≤ 2^(GateBank.wires C i)
  packed : ∀ i<C.J, (GateFields.radix (GateBank.wires C i))^(steps i) ≤ 2^(C.K₁+C.K₂)
  seed : ∀ i<C.J, 4*(SampledCodes.alphabet (GateBank.wires C i)).length^(steps i) ≤ 2^bits
  walk : ∀ i<C.J, WalkInput (GateBank.wires C i) (C.drop (i+1)) (steps i)

theorem local_step (C : Config) (u n : ℕ) (hu : 8≤u) (steps : ℕ → ℕ) (bits : ℕ)
    (P : Public C steps bits) (X : ArrayAt C C.J) (U : RecordHistory.Mat C C.J)
    (hU : U ∈ unitaryGroup _ ℂ) (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget u C.J)
    (hd : ∀ i<C.J, dim C (i+1)≤2^n) (hs : ∀ i<C.J, 0<C.drop (i+1))
    (p : Pipeline.SeedPrefix) (hp : p.length<C.J) :
    let C' := PrecisionSchedule.configure C u n steps
    let S := PhysicalBank.setup C' steps bits X
    let F := GateBank.mixer (C := C') steps (GateFactor.front C')
    let target := PrefixComparator.target S F U
    FiniteHorizon.Step (data S target) ((C.K*(C.L+1))*C.J) p := by
  let C' := PrecisionSchedule.configure C u n steps
  let S := PhysicalBank.setup C' steps bits X
  let F := GateBank.mixer (C := C') steps (GateFactor.front C')
  let T := PrefixComparator.target S F U
  let D := data S T
  let i := level C' p
  let a := GateBank.wires C i
  let s := C.drop (i+1)
  let k := Nat.clog 2 (s+1)
  let t := 3*k
  let words := alphabetWords a (steps i)
  have hi : i<C.J := by change C.J-(p.length+1)<C.J; omega
  have hs' : 0<s := hs i hi
  have cut : LocalDesign.cutoff ≤ 2^a := P.big i hi
  have small : 32768*s ≤ 2^a := P.thin i hi
  have hsQ : s≤2^a := by omega
  have hk : 0<k := Nat.clog_pos (by decide) (by omega)
  have ht : (t-1)+1=t := by dsimp [t]; omega
  have nwords : words.length=(SampledCodes.alphabet a).length^(steps i) := Walk.wordSeeds_size ..
  have hw : 0<words.length := by
    rw [nwords]
    exact Nat.pow_pos ((SampledCodes.schedule (fun _ => a) (fun _ => steps i)).nonempty 0)
  have wp : D.ws p = words := rfl
  let WI := P.walk i hi
  let probAt : IsProbabilityMeasure WI.μ := WI.prob
  let invAt : WI.μ.IsMulRightInvariant := WI.inv
  let pr := proj (fun j : Fin s => j.castLE hsQ)
  let V := fun y => RecordHistory.split i (PrefixComparator.exactAt S F U p y)
  let Y := fun y => (input (activeLayout C' i) (V y)).submatrix (wordEquiv a).symm id
  have PP : pr * prᴴ = 1 :=
    proj_coisometry (fun _ _ h => Fin.ext (congrArg (fun z : Fin (2^a) => z.val) h))
  have Yc (y) : ‖Y y‖ ≤ 1 := PhysicalComparator.input_contract C u n hu steps bits X U hU hin hd hs hp y
  have mats : (fun j : Fin words.length => fetched C' steps i (words.get j)) =
        fun j : Fin words.length => raw a (words.get j) := by
    funext j
    exact fetch_eq C' steps i (words.get j) (List.get_mem ..) (P.packed i hi)
  have hdesign := WI.design
  change Channels.DiamondNormLE (TwirlChannel.walkTwirl (fun j : Fin words.length => raw a (words.get j)) t -
      TwirlChannel.lawTwirl WI.μ _ t _) (HaarCutoff.twirlTolerance s t) at hdesign
  rw [← mats] at hdesign
  let family (y : List (Phase C)) :=
    HaarMatrix.setup WI.μ s k (t-1) (show 4096≤2^a by
      change 2^20 ≤ 2^a at cut
      exact (by decide : 4096 ≤ 2^20).trans cut) small hs' rfl ht pr (Y y) PP (Yc y)
      words hw (fetched C' steps i) (by rw [ht]; exact hdesign)
  change FiniteHorizon.Step D _ p
  apply FiniteHorizon.step_of_design D _ p (2^a) (t-1) WI.μ (fun y _ => family y)
  · intro y hy; exact wp.symm
  · intro y hy w
    exact PrefixComparator.exact_factor S steps U p y w hsQ
  · exact cut
  · refine ⟨hs', (by omega : s≤s+1).trans (Nat.le_pow_clog (by decide) _), hk, ?_, ?_, ?_⟩
    · exact hw
    · rw [wp,nwords]
      exact P.seed i hi
    · exact history_bits S T p
  · intro y hy w hw'
    exact PhysicalComparator.coarse_close C u n hu steps bits X U hU hin hd hs hp y w

/-- Failure probability on complete fair tapes for the actual computed terminal
matrices, simultaneously on all histories. The only non-elementary hypothesis
is the one-word public design estimate in Public.walk. -/
theorem terminal (C : Config) (u n : ℕ) (hu : 8≤u) (steps : ℕ → ℕ) (bits : ℕ)
    (P : Public C steps bits) (X : ArrayAt C C.J) (U : RecordHistory.Mat C C.J)
    (hU : U ∈ unitaryGroup _ ℂ) (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget u C.J)
    (hd : ∀ i<C.J, dim C (i+1)≤2^n) (hs : ∀ i<C.J, 0<C.drop (i+1))
    (e r : ℕ) (hj : C.J≤2^e) :
    let C' := PrecisionSchedule.configure C u n steps
    let S := PhysicalBank.setup C' steps bits X
    let F := GateBank.mixer (C := C') steps (GateFactor.front C')
    let H := (C.K*(C.L+1))*C.J
    let bad := fun tape => @decide
      (¬JoinedHistory.AllPaths S F U (PrecisionSchedule.budget u) tape) (Classical.propDecidable _)
    2^r * Pipeline.paths (List.range (2^bits)) (H+e+r+2) (fun p => History.bit (bad p)) C.J [] ≤
      (((List.range (2^bits)).length)^(H+e+r+2))^C.J := by
  exact PhysicalBank.numerical_synthesis C u n hu steps bits X U hU hin hd hs _ e r hj
    (PrefixComparator.target _ _ U) (fun p _ hp => local_step C u n hu steps bits P X U hU hin hd hs p hp)

end
end LinearQuerySynthesis.RandomSubcubic.PhysicalDesign
