import LinearQuerySynthesis.RandomSubcubic.GateBank
import LinearQuerySynthesis.RandomSubcubic.QuantumAssembly

/-! Use the concrete equal-register record word reader to control the inverse
of the *same actual gate matrix* used by the numerical row kernel. This is a
per-level theorem. The supplied core has already undone the public row
permutation via the equal-register stage; this circuit therefore undoes only
the selected basis word. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRecovery
open Matrix OracleRecords LookupUndo QuantumAssembly
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {C : Config} [NeZero C.Q] {H : Type} [Fintype H] [DecidableEq H]

abbrev D (C : Config) (i : ℕ) := Fin (dim C (i+1))
abbrev Y (C : Config) (i : ℕ) (H : Type) := Reg H (D C i) (C.K₁+C.K₂)

def reader (b : Bank C) (i : ℕ) (x : H → ArrayAt C (i+1))
    (address : Y C i H → ℕ) : Tag C → Y C i H → Code C :=
  fun tag y => word b (i+1) (x y.1.1) tag (address y)

omit [Fintype H] [DecidableEq H] in
theorem read_tag (b : Bank C) (i : ℕ) (x a : H → ArrayAt C (i+1)) (g : H → Code C)
    (address : Y C i H → ℕ) (hx : ∀ h, fits (x h) = true)
    (hc : ∀ h, choose b i (x h) = some (g h,a h)) :
    reader b i x address (undoTag C (i+1)) = table (D := D C i) g () := by
  funext y
  exact word_undo b _ _ _ (hx _) (hc _) _

noncomputable def program (length : ℕ → ℕ) (i : ℕ) (core : WCirc (Tag C) (C.K₁+C.K₂) (Y C i H)) :=
  WCirc.seq core (recover (undoTag C (i+1)) (fun w => (GateBank.matrix C length i w)ᴴ))

/-- The selected array and the acted-on word come from the same classical
acceptance. The register-number argument can be arbitrary on the undo tag.
Other tags use the concrete evaluator, not a separately postulated oracle. -/
theorem error (length : ℕ → ℕ) (lists : ℕ → List (Code C))
    (π : (i : ℕ) → Equiv.Perm (Split C i)) (i : ℕ) (x a : H → ArrayAt C (i+1))
    (g : H → Code C) (address : Y C i H → ℕ) (hx : ∀ h, fits (x h) = true)
    (hc : ∀ h, choose (GateBank.bank C length lists π) i (x h) = some (g h,a h))
    (core : WCirc (Tag C) (C.K₁+C.K₂) (Y C i H)) (U : Matrix (H × D C i) (H × D C i) ℂ) :
    let G := reader (GateBank.bank C length lists π) i x address
    let J := slot (D := D C i) (fun _ : H => (0 : Code C))
    ‖Jᴴ * (program length i core).evalW G * J - U‖ =
      ‖Jᴴ * core.evalW G * J - ctrl (fun h => GateBank.matrix C length i (g h)) * U‖ := by
  exact recovered_error _ _ _ (read_tag _ i x a g address hx hc) _ (GateBank.unitary length i) core U

/-- The same record reader on all three traversals gives joint diamond error
from just the mixed-core block bound. No further acceptance is performed. -/
theorem joint (length : ℕ → ℕ) (lists : ℕ → List (Code C))
    (π : (i : ℕ) → Equiv.Perm (Split C i)) (i : ℕ) (x a : H → ArrayAt C (i+1))
    (g : H → Code C) (address : Y C i H → ℕ) (hx : ∀ h, fits (x h) = true)
    (hc : ∀ h, choose (GateBank.bank C length lists π) i (x h) = some (g h,a h))
    (core : WCirc (Tag C) (C.K₁+C.K₂) (Y C i H)) (hu : core.IsUnitary)
    (U : Matrix (H × D C i) (H × D C i) ℂ) (hU : U ∈ unitaryGroup _ ℂ) {η : ℝ} :
    let G := reader (GateBank.bank C length lists π) i x address
    let J := slot (D := D C i) (fun _ : H => (0 : Code C))
    let E := cleanEmb (Y := Y C i H × Aux) (T := Tag C) (K := C.K₁+C.K₂)
    let c := clean (program length i core) J J
    ‖Jᴴ * core.evalW G * J - ctrl (fun h => GateBank.matrix C length i (g h)) * U‖ ≤ η →
      (compile c).queries = 3*(core.queries+2) ∧ Channels.DiamondNormLE
        (Channels.conjMap ((compile c).eval (tagOracle (forwardWords G)) * (E * withAncillas J)) -
          Channels.conjMap ((E * withAncillas J) * U)) (2 * (2 * Real.sqrt 2 * η)) := by
  dsimp only
  intro h
  let J := slot (D := D C i) (fun _ : H => (0 : Code C))
  have hJ : Jᴴ * J = 1 := by
    apply basisEmb_isometry
    intro ⟨h,d⟩ ⟨h',d'⟩ he
    exact Prod.ext (congrArg (fun y : Y C i H => y.1.1) he) (congrArg (fun y : Y C i H => y.2) he)
  have hp : (program length i core).IsUnitary := by
    refine ⟨hu, recover_unitary (H := H) ?_ _⟩
    intro w
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem (GateBank.unitary length i w)
  constructor
  · rw [clean_queries]
    rfl
  · have hb := (error length lists π i x a g address hx hc core U).le.trans h
    exact clean_joint (program length i core) hp (reader (GateBank.bank C length lists π) i x address) hJ hJ hU hb

end LinearQuerySynthesis.RandomSubcubic.RecordRecovery
