import LinearQuerySynthesis.RandomSubcubic.RecursiveSuccess
/-! Size of the random tape in the scheduled quantum synthesis theorem.
These are one-time independent fair bits used by the classical compiler,
not quantum oracle calls and not the cost of expanding the associated words. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecursiveTape
open RecursiveSchedule

/-- One common row per public depth, R candidates per row, one seed per candidate. -/
def candidates (C₀ n p r : ℕ) :=
  let D := scheduled C₀ n p
  D.K*(D.L+1)*D.J+Nat.clog 2 (D.J+1)+r+2
def draws (C₀ n p r : ℕ) := (scheduled C₀ n p).J*candidates C₀ n p r
def fairBits (C₀ n p r : ℕ) := draws C₀ n p r*ScheduledBank.seedBits C₀ n

private theorem symmetricProduct (b R j : ℕ) : (((List.range (2^b)).length)^R)^j = 2^(j*R*b) := by
  rw [List.length_range,←pow_mul,←pow_mul]
  congr 1
  ring

/-- The denominator of the actual unnormalised success/failure law is exactly
2 to the number of bits. In the zero-level case it is 1. -/
theorem denominator (C₀ n p r : ℕ) :
    (((List.range (2^ScheduledBank.seedBits C₀ n)).length)^(candidates C₀ n p r))^
      (scheduled C₀ n p).J = 2^(fairBits C₀ n p r) :=
  symmetricProduct _ _ _

private theorem entries_eq (seeds : List ℕ) (R : ℕ) (t : Pipeline.SeedPrefix)
    (h : Legal seeds R t) : (t.map List.length).sum=t.length*R := by
  induction t with
  | nil => simp
  | cons w t ih =>
    have hw := (h w (by simp)).1
    have ht : Legal seeds R t := fun u hu => h u (by simp [hu])
    simp only [List.map_cons,List.sum_cons,List.length_cons,hw,ih ht,Nat.add_mul,Nat.one_mul]
    omega

theorem legal_fair_bits (C₀ n p r : ℕ) (t : Pipeline.SeedPrefix)
    (hlen : t.length=(scheduled C₀ n p).J)
    (legal : Legal (List.range (2^ScheduledBank.seedBits C₀ n)) (candidates C₀ n p r) t) :
    (t.map List.length).sum*ScheduledBank.seedBits C₀ n = fairBits C₀ n p r := by
  rw [entries_eq _ _ _ legal,hlen]
  rfl

/-- The first summand in W is a universal constant fixed by the terminal
cutoff. All other terms are linear in n+p. -/
def W (n p : ℕ) := Nat.clog 2 (RecursiveAccuracy.lipBound
  (FixedTerminal.rounds PublicDepth.cutoff)+33)+n+p+24
def Jmax (n : ℕ) := 131072*n
def maxDraws (n p r : ℕ) := Jmax n * (4*(W n p)^2*Jmax n+n+r+20)
def maxBits (C₀ n p r : ℕ) :=
  maxDraws n p r * ((11*C₀*(4^12*27))*(n+1)^16+2)

private theorem log_stages (n : ℕ) : Nat.clog 2 (PublicDepth.levels n+1)≤n+18 := by
  have hj := PublicDepth.linear n
  change PublicDepth.levels n≤131072*n at hj
  have hx : n≤2^n := Nat.lt_two_pow_self.le
  have hp := Nat.two_pow_pos n
  apply Nat.clog_le_of_le_pow
  rw [pow_add]; norm_num
  omega

/-- Explicit polynomial, including confidence bits r (which affect the
number of draws, not the width of each seed). -/
theorem count (C₀ n p r : ℕ) :
    draws C₀ n p r ≤ maxDraws n p r ∧ fairBits C₀ n p r ≤ maxBits C₀ n p r := by
  have hj : PublicDepth.levels n ≤ Jmax n := PublicDepth.linear n
  have hl := input_width n p
  have he := log_stages n
  have hw : trunc n p+1≤W n p := by unfold W; omega
  have hcap : (scheduled C₀ n p).K≤4*W n p := by
    change 2*(n+trunc n p)+3≤4*W n p
    have hn : n+1≤W n p := by unfold W; omega
    omega
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul hcap hw) hj
  have hR : candidates C₀ n p r ≤ 4*(W n p)^2*Jmax n+n+r+20 := by
    calc
      _ ≤ ((4*W n p)*W n p)*Jmax n + (n+18) + r+2 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hprod he) _) _
      _ = _ := by ring
  have hD : draws C₀ n p r≤maxDraws n p r := Nat.mul_le_mul hj hR
  exact ⟨hD,Nat.mul_le_mul hD (Nat.add_le_add_right (ScheduledBank.wordBits_bound C₀ n) 2)⟩

end LinearQuerySynthesis.RandomSubcubic.RecursiveTape
