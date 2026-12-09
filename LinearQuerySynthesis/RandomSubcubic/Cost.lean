import Std

/-!
# Cost of a fixed bilinear matrix-multiplication recursion

This module proves finite, non-asymptotic integer inequalities for the part of
the randomised appendix which turns a fixed rational bilinear formula into a
word-arithmetic budget.  It distinguishes the scalar-operation count, the
maximum integer magnitude and the bits of the emitted description.  No
floating-point stability or circuit-lower-bound assertion is used.
-/

namespace LinearQuerySynthesis.RandomSubcubic.Cost

/-- A padded tree of bilinear multiplications. A nonleaf node on side
`k^(h+1)` has `rank` recursive children and is charged at most `c`
scalar operations per matrix entry (coefficient lists are fixed). -/
def slots (k rank c leaf : Nat) : Nat → Nat
  | 0 => leaf
  | h + 1 => rank * slots k rank c leaf h + c * (k*k)^(h+1)

/-- Ranks may be padded up to k². Even at exact equality one only loses the
factor linear in height displayed here, rather than a power of k^h. -/
theorem slots_le (k rank c leaf h : Nat) (hr : k*k ≤ rank) :
    slots k rank c leaf h ≤ (leaf + c*h)*rank^h := by
  induction h with
  | zero => simp [slots]
  | succ h ih =>
    calc
      slots k rank c leaf (h+1)
          ≤ rank * ((leaf + c*h)*rank^h) + c * rank^(h+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))
      _ = (leaf+c*(h+1))*rank^(h+1) := by
        simp [Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.mul_comm,
          Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Exact integral form of the exponent certificate. It avoids coercing
fractional real exponents or implicitly assuming that 9/4 is attained. -/
theorem exponent_transfer (k rank num den h : Nat) (cert : rank^den ≤ k^num) :
    (rank^h)^den ≤ (k^h)^num := by
  calc
    (rank^h)^den = (rank^den)^h := by simp only [← Nat.pow_mul, Nat.mul_comm h den]
    _ ≤ (k^num)^h := Nat.pow_le_pow_left cert h
    _ = (k^h)^num := by simp only [← Nat.pow_mul, Nat.mul_comm num h]

/-- If the previous block side did not cover d, padding to the next one
enlarges d by at most a factor k. Covers the height-zero base case as well. -/
theorem pad_le (k d h : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hmin : ∀ t, h=t+1 → k^t < d) : k^h ≤ d*k := by
  cases h with
  | zero => simpa using Nat.mul_le_mul hd hk
  | succ h => rw [Nat.pow_succ]; exact Nat.mul_le_mul_right k (Nat.le_of_lt (hmin h rfl))

/-- Concretely combines gate count and exponent slack for non-power sides.
`num/den` may be any rational exponent above the all-fields exponent
for which a fixed formula has been chosen. -/
theorem slots_transfer (k rank c leaf num den d h : Nat) (hr : k*k ≤ rank)
    (cert : rank^den ≤ k^num) (hp : k^h ≤ d*k) :
    (slots k rank c leaf h)^den ≤ (leaf+c*h)^den * (d*k)^num := by
  calc
    _ ≤ ((leaf+c*h)*rank^h)^den := Nat.pow_le_pow_left (slots_le k rank c leaf h hr) den
    _ = (leaf+c*h)^den * (rank^h)^den := Nat.mul_pow _ _ _
    _ ≤ (leaf+c*h)^den * (d*k)^num := Nat.mul_le_mul_left _
      (Nat.le_trans (exponent_transfer k rank num den h cert) (Nat.pow_le_pow_left hp num))

/-- An integer row applied to its inputs; the two lists are paired so no
invariant on list lengths is needed. -/
def rowValue : List (Int × Int) → Int
  | [] => 0
  | (a,x)::xs => a*x + rowValue xs

def rowMass : List (Int × Int) → Nat
  | [] => 0
  | (a,_)::xs => a.natAbs + rowMass xs

/-- The l1 mass of the fixed coefficient row bounds every intermediate
linear combination (also valid for any prefix of that row). -/
theorem abs_rowValue (xs : List (Int × Int)) (B : Nat)
    (hx : ∀ t ∈ xs, t.2.natAbs ≤ B) : (rowValue xs).natAbs ≤ rowMass xs * B := by
  induction xs with
  | nil => simp [rowValue, rowMass]
  | cons t xs ih =>
    obtain ⟨a,x⟩ := t
    calc
      _ ≤ (a*x).natAbs + (rowValue xs).natAbs := Int.natAbs_add_le _ _
      _ ≤ a.natAbs*B + rowMass xs*B := by
        rw [Int.natAbs_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (hx (a,x) (by simp)))
          (ih (fun t ht => hx t (by simp [ht])))
      _ = _ := by simp [rowMass, Nat.add_mul]

/-- Ceiling on magnitudes along a path through fixed integer linear maps. -/
def grow (mass : Nat) : Nat → Nat → Nat
  | 0, B => B
  | h+1, B => grow mass h (B*mass)

theorem grow_eq (mass h B : Nat) : grow mass h B = B * mass^h := by
  induction h generalizing B with
  | zero => simp [grow]
  | succ h ih =>
    simp [grow, ih, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- Bilinear descent on two operands, one integer leaf product, then ascent
through output linear combinations. -/
def magnitude (mass h B : Nat) : Nat :=
  grow mass h (grow mass h B * grow mass h B)

/-- Ignoring an optional sign bit, every coefficient row with l1 mass at
most 2^a costs at most a extra bits per level in a linear map.  The leaf
product doubles the input bit budget. -/
theorem magnitude_bits (mass h w a : Nat) (hm : mass ≤ 2^a) :
    magnitude mass h (2^w) ≤ 2^(2*w + 3*a*h) := by
  have hg : mass^h ≤ (2^a)^h := Nat.pow_le_pow_left hm h
  simp only [magnitude, grow_eq]
  calc
    _ ≤ ((2^w * (2^a)^h) * (2^w * (2^a)^h)) * (2^a)^h :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_left _ hg)) hg
    _ = 2^(2*w + 3*a*h) := by
      simp only [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      simp only [Nat.mul_assoc]
      omega

/-- Charge for compiling an explicitly emitted fixed-capacity two-input
Boolean gate. The 2-bit tag is followed by two v-bit wire IDs. -/
def bits (width x : Nat) : List Bool :=
  (List.range width).map (fun i => x.testBit i)

structure Gate where
  tag : Nat
  leftWire : Nat
  rightWire : Nat

def emit (v : Nat) (g : Gate) : List Bool :=
  bits 2 g.tag ++ bits v g.leftWire ++ bits v g.rightWire

def emitAll (v : Nat) : List Gate → List Bool
  | [] => []
  | g::gs => emit v g ++ emitAll v gs

theorem bits_length (width x : Nat) : (bits width x).length = width := by simp [bits]

theorem emit_length (v : Nat) (g : Gate) : (emit v g).length = 2 + 2*v := by
  simp only [emit, List.length_append, bits_length]; omega

theorem emitAll_length (v : Nat) (gs : List Gate) :
    (emitAll v gs).length = gs.length*(2+2*v) := by
  induction gs with
  | nil => simp [emitAll]
  | cons g gs ih =>
    simp only [emitAll, List.length_append, emit_length, ih, List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

/-- Cost envelope for an emitter that visits the fixed tree, emitting at
most `localGates` gates per charged word operation. Includes the cost of
writing the literal bits. Computation of the predecessor indices themselves
must also be bounded by the chosen implementation. -/
theorem emitAll_bound (k rank c leaf h localGates v : Nat) (hr : k*k ≤ rank)
    (gs : List Gate) (hn : gs.length ≤ slots k rank c leaf h * localGates) :
    (emitAll v gs).length ≤ ((leaf+c*h)*rank^h*localGates)*(2+2*v) := by
  rw [emitAll_length]
  exact Nat.mul_le_mul_right _ (Nat.le_trans hn
    (Nat.mul_le_mul_right _ (slots_le k rank c leaf h hr)))

/-- The elementary fact that a fixed polynomial in log₂ N can be absorbed
by an arbitrarily small positive power of N. The constant is explicit. -/
theorem poly_absorb (e n : Nat) : (n+1)^e ≤ (e+1)^e * 2^n := by
  let t := e+1
  let q := n/t
  have ht : 0 < t := by dsimp [t]; omega
  have hdiv : n%t + t*q = n := Nat.mod_add_div n t
  have hrem : n%t < t := Nat.mod_lt _ ht
  have hpad : n+1 ≤ t*(q+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hpow : ∀ j : Nat, j+1 ≤ 2^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; omega
  have hexp : q*e ≤ n := by
    have he : q*e ≤ t*q := by
      rw [Nat.mul_comm t q]
      exact Nat.mul_le_mul_left q (by dsimp [t]; omega)
    omega
  calc
    (n+1)^e ≤ (t*(q+1))^e := Nat.pow_le_pow_left hpad e
    _ = t^e*(q+1)^e := Nat.mul_pow _ _ _
    _ ≤ t^e*(2^q)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hpow q) e)
    _ = t^e*2^(q*e) := by rw [Nat.pow_mul]
    _ ≤ t^e*2^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)

/-- If the integer certificate for the operation count has an extra
polynomial in n, then for each D ≥ 1 the exponent of N = 2^n can be
increased by just 1/(B D). The constant is independent of n. B,D > 0
are required only to interpret the resulting exponent as a rational. -/
theorem with_poly_slack (C A B D M : Nat) :
    ∃ K : Nat, ∀ n ops : Nat, ops^B ≤ (C*(2^n)^A)*(n+1)^M →
      ops^(B*D) ≤ K*(2^n)^(A*D+1) := by
  refine ⟨C^D*(M*D+1)^(M*D), ?_⟩
  intro n ops hyp
  calc
    ops^(B*D) ≤ ((C*(2^n)^A)*(n+1)^M)^D := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hyp D
    _ = (C^D*(2^n)^(A*D))*(n+1)^(M*D) := by simp only [Nat.mul_pow, Nat.pow_mul]
    _ ≤ (C^D*(2^n)^(A*D))*((M*D+1)^(M*D)*2^n) :=
      Nat.mul_le_mul_left _ (poly_absorb (M*D) n)
    _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- For a k-adic padding of a side at most 2^n, its height is at most n.
No search for logarithms or real powers is needed in cost certificates. -/
theorem pad_height_le (k d h n : Nat) (hk : 2 ≤ k) (hd : d ≤ 2^n)
    (hmin : ∀ t, h=t+1 → k^t < d) : h ≤ n := by
  cases h with
  | zero => omega
  | succ t =>
    apply Classical.byContradiction
    intro hn
    have hnt : n ≤ t := by omega
    have hp : 2^n ≤ k^t := Nat.le_trans (Nat.pow_le_pow_right (by decide) hnt)
      (Nat.pow_le_pow_left hk t)
    have hlt := hmin t rfl
    omega

/-- Finite, uniform fixed-accuracy cost theorem for the fixed formula plus
any certified polynomial overhead per slot. One constant works for all input
sizes, padded heights, per-slot budgets, and costs. Choosing D increasingly
large adds arbitrarily little rational exponent slack. This theorem does
not itself construct the quantum compiler or its Boolean backend. -/
theorem fixed_accuracy (k rank c leaf num den D u m : Nat) (hr : k*k ≤ rank)
    (cert : rank^den ≤ k^num) :
    ∃ K : Nat, ∀ n h unit ops : Nat, h ≤ n → k^h ≤ (2^n)*k →
      unit ≤ u*(n+1)^m → ops ≤ slots k rank c leaf h * unit →
      ops^(den*D) ≤ K*(2^n)^(num*D+1) := by
  obtain ⟨K, hK⟩ := with_poly_slack ((leaf+c)^den*k^num*u^den) num den D (den+m*den)
  refine ⟨K, ?_⟩
  intro n h unit ops hh hp hu ho
  apply hK
  have hb : leaf+c*h ≤ (leaf+c)*(n+1) := by
    calc
      leaf+c*h ≤ leaf+c*n := Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _
      _ ≤ (leaf+c)*(n+1) := by rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
  calc
    ops^den ≤ (slots k rank c leaf h * unit)^den := Nat.pow_le_pow_left ho den
    _ = _ := Nat.mul_pow _ _ _
    _ ≤ ((leaf+c*h)^den * ((2^n)*k)^num)*(u*(n+1)^m)^den :=
      Nat.mul_le_mul (slots_transfer k rank c leaf num den (2^n) h hr cert hp)
        (Nat.pow_le_pow_left hu den)
    _ ≤ (((leaf+c)*(n+1))^den*((2^n)*k)^num)*(u*(n+1)^m)^den :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb den))
    _ = _ := by simp only [Nat.mul_pow, Nat.pow_add, Nat.pow_mul]; ac_rfl

end LinearQuerySynthesis.RandomSubcubic.Cost
