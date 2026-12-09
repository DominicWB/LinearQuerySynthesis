import LinearQuerySynthesis.RandomSubcubic.PublicCutoff
import LinearQuerySynthesis.RandomSubcubic.Screen

/-! Public integer parameters for the walk. The gate-set constant in the
published local-design mixing bound remains a parameter. For qubits, the
factor t^{5+3.1/log(2)} is dominated by t^10; using a larger fixed power
also absorbs the squared ceiling of log₂(4t). The polynomial below is a
deliberate upper envelope, not a practical estimate of the walk length. -/
namespace LinearQuerySynthesis.RandomSubcubic.WalkParams
open HaarCutoff

/-- An inverse relative error with a factor-four safety margin, expressed
in bits; s≤2^a implies 4(64s)^t≤2^precision. -/
def precision (a t : ℕ) := 2+(6+a)*t

theorem precision_fits {a s : ℕ} (hs : s ≤ 2^a) (t : ℕ) :
    4*(64*s)^t ≤ 2^(precision a t) := by
  have h : 64*s ≤ 2^(6+a) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ hs
  unfold precision
  rw [Nat.pow_add, Nat.pow_mul]
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h t)

theorem moment_order {a s : ℕ} (hs : s ≤ 2^a) : order s ≤ 3*(a+1) := by
  apply Nat.mul_le_mul_left
  apply Nat.clog_le_of_le_pow
  have hp := Nat.two_pow_pos a
  rw [Nat.pow_succ]
  omega

private theorem power_for_size (b : ℕ) (hb : 10 ≤ b) : 36*(b+1) ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih => rw [Nat.pow_succ]; omega

/-- A simple sufficient size condition for the published local-walk estimate.
Thirty or more qubits suffice for this part: 3⌈log₂(4t)⌉ ≤ a. This cutoff
may exceed the explicit analytic Haar threshold. -/
theorem design_size {a s : ℕ} (ha : 30 ≤ a) (hs : s ≤ 2^a) :
    3 * Nat.clog 2 (4*order s) ≤ a := by
  have hb : 10 ≤ a/3 := by omega
  have ht := moment_order hs
  have hsmall : 4*order s ≤ 36*(a/3+1) := by omega
  have hk := Nat.clog_le_of_le_pow (hsmall.trans (power_for_size _ hb))
  omega

/-- A ceiling of the fixed gate-set-dependent prefactor is absorbed in C. -/
def steps (C a t : ℕ) := C*(a+1)*(t+1)^12*(1+a*t+precision a t)

theorem steps_bound {a s : ℕ} (hs : s ≤ 2^a) (C : ℕ) :
    steps C a (order s) ≤ C * (4^12*27) * (a+1)^15 := by
  have ht := moment_order hs
  have ha : 1 ≤ a+1 := by omega
  have p1 : order s + 1 ≤ 4*(a+1) := by omega
  have p2 : 1+a*order s+precision a (order s) ≤ 27*(a+1)^2 := by
    unfold precision
    have h1 := Nat.mul_le_mul_left a ht
    have h2 := Nat.mul_le_mul_left (6+a) ht
    nlinarith
  calc
    _ ≤ C*(a+1)*(4*(a+1))^12*(27*(a+1)^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p1 _)) p2
    _ = _ := by ring

/-- One public seed width for all depths. Depth j may use fewer letters
and a shorter walk; the extra bits still give a bounded complete-word
sampler with the same half-success guarantee. -/
theorem common_seed {m b g G : ℕ} (hm : m ≤ 2^b) (hg : g ≤ G) :
    4*m^g ≤ 2^(b*G+2) := by
  exact (Screen.wordSeed_budget hm g).trans <| Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.mul_le_mul_left b hg) _)

end LinearQuerySynthesis.RandomSubcubic.WalkParams
