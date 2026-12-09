import LinearQuerySynthesis.RandomSubcubic.PhysicalDesign
import LinearQuerySynthesis.RandomSubcubic.PublicDepth

/-! One public polynomial layout for the physical sampled walks at all
nonterminal depths. The single external input is a finite-walk mixing theorem
for each admissible PUBLIC size; there are no per-input design hypotheses. -/
namespace LinearQuerySynthesis.RandomSubcubic.ScheduledBank
noncomputable section
open OracleRecords PhysicalDesign
open scoped Matrix Matrix.Norms.L2Operator

/-- The constant is fixed by the chosen gate alphabet (not the precision,
matrix, dimension or failure probability). This is the isolated literature
input, in exactly the channel metric consumed by the proof. -/
abbrev Mixing (C₀ : ℕ) := ∀ (a s : ℕ), 30≤a → 0<s → 32768*s≤2^a →
    3*Nat.clog 2 (4*HaarCutoff.order s) ≤ a →
    WalkInput a s (WalkParams.steps C₀ a (HaarCutoff.order s))

def maxSteps (C₀ n : ℕ) := C₀*(4^12*27)*(n+1)^15
def symbolBits (n : ℕ) := Nat.clog 2 (11*(n+1))
def wordBits (C₀ n : ℕ) := symbolBits n * maxSteps C₀ n
def seedBits (C₀ n : ℕ) := wordBits C₀ n+2

def pad (C : Config) (C₀ n : ℕ) := { C with K₂ := max C.K₂ (wordBits C₀ n) }
def config (C : Config) (C₀ n : ℕ) := PublicDepth.configure (pad C C₀ n) n
def steps (D : Config) (C₀ i : ℕ) :=
  WalkParams.steps C₀ (GateBank.wires D i) (HaarCutoff.order (D.drop (i+1)))

theorem wordBits_bound (C₀ n : ℕ) :
    wordBits C₀ n ≤ (11*C₀*(4^12*27))*(n+1)^16 := by
  have hb : symbolBits n ≤ 11*(n+1) :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  calc
    wordBits C₀ n ≤ _ := Nat.mul_le_mul_right (maxSteps C₀ n) hb
    _ = _ := by unfold maxSteps; ring

theorem stage_bounds (C : Config) (C₀ n i : ℕ) (hi : i<PublicDepth.levels n) :
    let D := config C C₀ n
    let a := GateBank.wires D i
    a ≤ n ∧ steps D C₀ i ≤ maxSteps C₀ n ∧ GateFields.radix a ≤ 2^(symbolBits n) ∧
      (SampledCodes.alphabet a).length ≤ 2^(symbolBits n) := by
  let D := config C C₀ n
  let a := GateBank.wires D i
  let s := D.drop (i+1)
  obtain ⟨hd,ha,_,hs,thin,_⟩ := PublicDepth.stage (pad C C₀ n) n i hi
  change dim D (i+1) ≤ 2^n at hd
  have a_le : a ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1<2)).1
    (((Nat.le_log2 (Nat.ne_of_gt (dimR_pos D.drop D.positive (i+1)))).mp (le_refl _)).trans hd)
  have hsQ : s ≤ 2^a := by change 32768*s ≤ 2^a at thin; omega
  have hpow : 11*(n+1) ≤ 2^(symbolBits n) := Nat.le_pow_clog (by decide) _
  refine ⟨a_le,(WalkParams.steps_bound hsQ C₀).trans ?_,?_,?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · exact (show GateFields.radix a ≤ 11*(n+1) by unfold GateFields.radix; omega).trans hpow
  · change (SampledCodes.alphabet a).length ≤ _
    rw [SampledCodes.alphabet_length]
    split <;> omega

/-- All the dimensions, stage orders, word budgets and seed budgets are
discharged by the one public schedule. Padding only enlarges the return-word
mask; no packed prefix can overflow the single common port. -/
def parameters (C : Config) (C₀ n : ℕ) (mix : Mixing C₀) :
    PhysicalDesign.Public (config C C₀ n) (steps (config C C₀ n) C₀) (seedBits C₀ n) where
  big i hi := (PublicDepth.stage (pad C C₀ n) n i hi).2.2.1
  thin i hi := (PublicDepth.stage (pad C C₀ n) n i hi).2.2.2.2.1
  packed i hi := by
    let D := config C C₀ n
    let a := GateBank.wires D i
    let g := steps D C₀ i
    obtain ⟨_,hg,hr,_⟩ := stage_bounds C C₀ n i hi
    have cap : wordBits C₀ n ≤ D.K₁+D.K₂ := by
      change _ ≤ C.K₁+max C.K₂ _
      omega
    calc
      (GateFields.radix a)^g ≤ (2^(symbolBits n))^g := Nat.pow_le_pow_left hr _
      _ = 2^(symbolBits n*g) := (Nat.pow_mul ..).symm
      _ ≤ 2^(wordBits C₀ n) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hg)
      _ ≤ _ := Nat.pow_le_pow_right (by decide) cap
  seed i hi := by
    obtain ⟨_,hg,_,ha⟩ := stage_bounds C C₀ n i hi
    exact WalkParams.common_seed ha hg
  walk i hi := by
    obtain ⟨_,ha,_,hs,ht,hreq⟩ := PublicDepth.stage (pad C C₀ n) n i hi
    exact mix _ _ ha hs ht hreq

theorem top (C : Config) (C₀ n : ℕ) :
    dim (config C C₀ n) (config C C₀ n).J = 2^n := PublicDepth.top _ _

theorem seed_terminal (C : Config) (C₀ n u r : ℕ) (mix : Mixing C₀)
    (X : ArrayAt (config C C₀ n) (config C C₀ n).J)
    (U : RecordHistory.Mat (config C C₀ n) (config C C₀ n).J)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget (u+8) (config C C₀ n).J) :
    let D := config C C₀ n
    let g := steps D C₀
    let bits := seedBits C₀ n
    let D' := PrecisionSchedule.configure D (u+8) n g
    let S := PhysicalBank.setup D' g bits X
    let F := GateBank.mixer (C := D') g (GateFactor.front D')
    let H := (D.K*(D.L+1))*D.J
    let e := Nat.clog 2 (D.J+1)
    let bad := fun tape => @decide
      (¬JoinedHistory.AllPaths S F U (PrecisionSchedule.budget (u+8)) tape) (Classical.propDecidable _)
    2^r * Pipeline.paths (List.range (2^bits)) (H+e+r+2) (fun p => History.bit (bad p)) D.J [] ≤
      (((List.range (2^bits)).length)^(H+e+r+2))^D.J := by
  let D := config C C₀ n
  exact PhysicalDesign.terminal D (u+8) n (by omega) (steps D C₀) (seedBits C₀ n) (parameters C C₀ n mix)
    X U hU hin (fun i hi => (PublicDepth.stage (pad C C₀ n) n i hi).1)
    (fun i hi => (PublicDepth.stage (pad C C₀ n) n i hi).2.2.2.1)
    (Nat.clog 2 (D.J+1)) r ((Nat.le_succ D.J).trans (Nat.le_pow_clog (by decide) _))

end
end LinearQuerySynthesis.RandomSubcubic.ScheduledBank
