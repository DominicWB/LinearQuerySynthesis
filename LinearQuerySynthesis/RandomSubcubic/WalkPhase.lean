import LinearQuerySynthesis.RandomSubcubic.TwirlChannel

/-! A determinant-normalised local walk can be used as a design witness for
the physical walk, without applying its scalar phases during coherent undo. -/
namespace LinearQuerySynthesis.RandomSubcubic.WalkPhase
open Matrix Channels TwirlChannel TwirlTrace
open scoped Matrix Matrix.Norms.L2Operator

theorem tensor_smul {τ : Type} (A : Matrix τ τ ℂ) (c : ℂ) (t : ℕ) :
    tensor (c • A) t = c^t • tensor A t := by
  induction t with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ t ih =>
    ext i j
    change (c*A i.1 j.1) * tensor (c • A) t i.2 j.2 =
      c^(t+1) * (A i.1 j.1 * tensor A t i.2 j.2)
    rw [ih, pow_succ]
    change _ * (c^t * _) = _
    ring

theorem conj_phase {τ : Type} [Fintype τ] [DecidableEq τ]
    (A : Matrix τ τ ℂ) (c : ℂ) (phase : c*star c=1) (t : ℕ) :
    conjMap (tensor (c • A) t) = conjMap (tensor A t) := by
  rw [tensor_smul]
  apply LinearMap.ext
  intro X
  change ((c^t) • tensor A t) * X * ((c^t) • tensor A t)ᴴ = _
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, star_pow, ← mul_pow, phase, one_pow, one_smul]
  rfl

/-- Distinct slots (and hence entire words) can have different scalar
phases. Multiplicities in the uniform walk law are unchanged. -/
theorem walk_twirl {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (A : ι → Matrix τ τ ℂ) (c : ι → ℂ) (phase : ∀ i, c i * star (c i)=1) (t : ℕ) :
    walkTwirl (fun i => c i • A i) t = walkTwirl A t := by
  unfold walkTwirl
  simp only [conj_phase _ _ (phase _) _]

/-- Chronologically ordered multiplication, with the first gate acting first. -/
def product {α τ : Type} [Fintype τ] [DecidableEq τ]
    (A : α → Matrix τ τ ℂ) : List α → Matrix τ τ ℂ
  | [] => 1
  | x::xs => product A xs * A x

theorem product_smul {α τ : Type} [Fintype τ] [DecidableEq τ]
    (A : α → Matrix τ τ ℂ) (c : α → ℂ) (xs : List α) :
    product (fun i => c i • A i) xs = (xs.map c).prod • product A xs := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp [product, ih, smul_smul]

theorem product_phase {α : Type} (c : α → ℂ) (h : ∀ x, c x * star (c x) = 1) (xs : List α) :
    (xs.map c).prod * star (xs.map c).prod = 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, star_mul]
    calc
      _ = (c x * star (c x)) * ((xs.map c).prod * star (xs.map c).prod) := by ring
      _ = _ := by rw [h, ih, mul_one]

/-- The published-design comparison for a rephased letter alphabet uses
the very same finite twirl as the actual chronological Clifford+T words. -/
theorem letter_twirl {ι α τ : Type} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (A : α → Matrix τ τ ℂ) (c : α → ℂ) (phase : ∀ x, c x * star (c x)=1)
    (words : ι → List α) (t : ℕ) :
    walkTwirl (fun i => product (fun x => c x • A x) (words i)) t =
      walkTwirl (fun i => product A (words i)) t := by
  simp only [product_smul]
  exact walk_twirl _ _ (fun i => product_phase c phase (words i)) t

end LinearQuerySynthesis.RandomSubcubic.WalkPhase
