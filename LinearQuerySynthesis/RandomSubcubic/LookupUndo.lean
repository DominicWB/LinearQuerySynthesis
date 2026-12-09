import LinearQuerySynthesis.RandomSubcubic.UndoBasis
import LinearQuerySynthesis.WordCircuit

/-!
# Two Boolean queries undo the actual selected word and restore the scratch

A fixed interpreter is controlled by the bits in the loaded word, not by the
target-dependent history table. The only target-dependent gate is the parity
oracle for that table. The clean-embedding identity is an equality of linear
maps on all histories and data. The elementary cost of the fixed interpreter
is a separate resource from this Boolean-query count.
-/
namespace LinearQuerySynthesis.RandomSubcubic.LookupUndo
open Matrix
open scoped Matrix
set_option synthInstance.maxSize 1024

abbrev Bits (k : ℕ) := Fin k → ZMod 2
abbrev Reg (H D : Type*) (k : ℕ) := (H × Bits k) × D

variable {H D : Type*} {k : ℕ}
variable [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]

def lens : BitLens (Reg H D k) k where
  get := fun y => y.1.2
  set := fun y w => ((y.1.1,w),y.2)
  get_set := by intros; rfl
  set_get := by intros; rfl
  set_set := by intros; rfl

def table (g : H → Bits k) : Unit → Reg H D k → Bits k := fun _ y => g y.1.1

def slot (g : H → Bits k) : Matrix (Reg H D k) (H × D) ℂ :=
  basisEmb fun y => ((y.1, g y.1), y.2)

def readMatrix (g : H → Bits k) : Matrix (Reg H D k) (Reg H D k) ℂ :=
  permMat (lens.xorEquiv (table g ()))

theorem load (g : H → Bits k) :
    readMatrix (D := D) g * slot (fun _ => 0) = slot g := by
  rw [readMatrix, slot, permMat_mul_basisEmb]
  unfold slot
  congr 1
  funext x
  simp [BitLens.xorEquiv, BitLens.xorFun, lens, table]

theorem unload (g : H → Bits k) :
    readMatrix (D := D) g * slot g = slot (fun _ => 0) := by
  rw [readMatrix, slot, permMat_mul_basisEmb]
  unfold slot
  congr 1
  funext x
  have hh := word_add_add_self (0 : Bits k) (g x.1)
  simp only [zero_add] at hh
  simp [BitLens.xorEquiv, BitLens.xorFun, lens, table, hh]

private theorem mul_slot (g : H → Bits k) (M : Matrix (Reg H D k) (Reg H D k) ℂ)
    (y : Reg H D k) (x : H × D) :
    (M * slot (D := D) g) y x = M y ((x.1, g x.1), x.2) := by
  simp only [Matrix.mul_apply, slot, basisEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

def interpreter (F : Bits k → Matrix D D ℂ) : Matrix (Reg H D k) (Reg H D k) ℂ :=
  ctrl fun hw => F hw.2

theorem apply_loaded (g : H → Bits k) (F : Bits k → Matrix D D ℂ) :
    interpreter F * slot g = slot g * ctrl (fun h => F (g h)) := by
  ext ⟨⟨h,w⟩,v⟩ ⟨h',v'⟩
  rw [mul_slot]
  simp only [interpreter, ctrl_apply, Matrix.mul_apply, slot, basisEmb, Matrix.of_apply,
    Fintype.sum_prod_type, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul]
  by_cases he : h = h'
  · subst h'
    by_cases hw : w = g h <;> simp [hw] at *
  · simp [he]

/-- The only circuit gates accessing the table are the two lookups. -/
def circuit (F : Bits k → Matrix D D ℂ) : WCirc Unit k (Reg H D k) :=
  .seq (.look () lens) (.seq (.gate (interpreter F)) (.look () lens))

theorem eval_clean (g : H → Bits k) (F : Bits k → Matrix D D ℂ) :
    (circuit F).evalW (table g) * slot (fun _ => 0) =
      slot (fun _ => 0) * ctrl (fun h => F (g h)) := by
  change (readMatrix g * interpreter F * readMatrix g) * slot (fun _ => 0) = _
  rw [Matrix.mul_assoc, load, Matrix.mul_assoc, apply_loaded, ← Matrix.mul_assoc, unload]

theorem two_queries (F : Bits k → Matrix D D ℂ) :
    (compile (circuit (H := H) F)).queries = 2 := by rw [queries_compile]; rfl

/-- The physical circuit is unitary whenever each decoded payload acts
unitarily, including on malformed codes given any fixed unitary default. -/
theorem compiled_unitary {F : Bits k → Matrix D D ℂ}
    (hF : ∀ w, F w ∈ unitaryGroup D ℂ) :
    (compile (circuit (H := H) F)).IsUnitary := by
  apply isUnitary_compile
  exact ⟨trivial, ctrl_mem_unitaryGroup (fun hw => hF hw.2), trivial⟩

/-- The full Boolean oracle circuit returns both the word register and the
compiler's own response/tag/buffer to their specified clean states. -/
theorem compiled_clean (g : H → Bits k) (F : Bits k → Matrix D D ℂ) :
    ((compile (circuit (H := H) F)).eval (tagOracle (table (D := D) g)) *
        (cleanEmb (Y := Reg H D k) (T := Unit) (K := k) * slot (D := D) (fun _ : H => 0)) :
        Matrix (CReg Unit k (Reg H D k)) (H × D) ℂ) =
      (cleanEmb (Y := Reg H D k) (T := Unit) (K := k) * slot (D := D) (fun _ : H => 0)) * ctrl (fun h => F (g h)) := by
  rw [← Matrix.mul_assoc, compile_correct, Matrix.mul_assoc, eval_clean, ← Matrix.mul_assoc]

/-- In particular, it implements the adjoint of the coherently selected
mixer, including relative phase. X may encode correlations with an arbitrary
reference index E (Schmidt coefficients can be included in its columns). -/
theorem inverse_on_reference {E A B α : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (g : H → Bits k) (decode : Bits k → List α)
    (P : Matrix (A ⊕ B) (A ⊕ B) ℂ) (gate : α → Matrix A A ℂ)
    (X : Matrix (H × (A ⊕ B)) E ℂ) :
    let F := fun w => UndoBasis.undo P gate (decode w)
    let J := cleanEmb (Y := Reg H (A ⊕ B) k) (T := Unit) (K := k) * slot (D := A ⊕ B) (fun _ : H => 0)
    ((compile (circuit (H := H) F)).eval (tagOracle (table (D := A ⊕ B) g)) * (J * X) :
      Matrix (CReg Unit k (Reg H (A ⊕ B) k)) E ℂ) =
      J * ((ctrl (fun h => UndoBasis.mixer P gate (decode (g h))))ᴴ * X) := by
  dsimp only
  rw [← Matrix.mul_assoc, compiled_clean, Matrix.mul_assoc, UndoBasis.coherent_undo_eq_adjoint]

end LinearQuerySynthesis.RandomSubcubic.LookupUndo
