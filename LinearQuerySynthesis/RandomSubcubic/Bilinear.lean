import Std

/-!
# An integer circuit identity for a rational matrix multiplication formula

A formula has three integer coefficient arrays and a common positive denominator
`den`. Its sole algebraic precondition `BaseIdentity` is for *scalar*, side-`k`
matrix multiplication, not for block matrices or arbitrary recursion heights.
`fast_eq_scaled_mul` derives the block recursion at every height from this single
identity; `unscale_eq_mul` proves exact recovery by integer division.

The indices of a side-`k^h` matrix are tuples of `h` radix-`k` digits, avoiding
division/remainder casts. This is a value semantics; `fast` uses functions for
submatrices and is not on its own a time bound for evaluating Lean closures.
-/

namespace LinearQuerySynthesis.RandomSubcubic.Bilinear

def isum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + isum xs f

private theorem isum_add {α : Type} (xs : List α) (f g : α → Int) :
    isum xs (fun x => f x + g x) = isum xs f + isum xs g := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih => simp only [isum, ih]; omega

private theorem isum_zero {α : Type} (xs : List α) : isum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [isum, ih]

private theorem isum_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    isum xs (fun x => c * f x) = c * isum xs f := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih => simp only [isum, ih, Int.mul_add]

private theorem isum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    isum xs (fun x => isum ys (f x)) = isum ys (fun y => isum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [isum, isum_zero]
  | cons x xs ih => simp only [isum, ih, isum_add]

/-- Sum over one radix digit, or over the products of the chosen formula. -/
def fsum (k : Nat) (f : Fin k → Int) : Int := isum (List.finRange k) f

private theorem fsum_left (k : Nat) (c : Int) (f : Fin k → Int) :
    fsum k (fun x => c * f x) = c * fsum k f :=
  isum_left _ _ _

private theorem fsum_swap (k r : Nat) (f : Fin k → Fin r → Int) :
    fsum k (fun x => fsum r (f x)) = fsum r (fun y => fsum k (fun x => f x y)) :=
  isum_swap _ _ _

private theorem fsum_congr (k : Nat) {a b : Fin k → Int} (h : ∀ x, a x = b x) :
    fsum k a = fsum k b := congrArg (fsum k) (funext h)

/-- A single linear combination on all entries of a fixed block. -/
def lin (k : Nat) (weights x : Fin k → Fin k → Int) : Int :=
  fsum k fun i => fsum k fun j => weights i j * x i j

/-- The fixed integral coefficients obtained by clearing the three rational maps. -/
structure Scheme (k r : Nat) where
  den : Nat
  den_pos : 0 < den
  left : Fin r → Fin k → Fin k → Int
  right : Fin r → Fin k → Fin k → Int
  out : Fin k → Fin k → Fin r → Int

def Scheme.factor {k r : Nat} (q : Scheme k r) : Int := (q.den : Int) ^ 3

/-- The polynomial identity to check on a fixed integer formula: its output is
`den^3` times the ordinary scalar matrix product. -/
def BaseIdentity {k r : Nat} (q : Scheme k r) : Prop :=
  ∀ (a b : Fin k → Fin k → Int) (i j : Fin k),
    fsum r (fun t => q.out i j t * (lin k (q.left t) a * lin k (q.right t) b)) =
      q.factor * fsum k (fun l => a i l * b l j)

/-- Fixed coefficient tensor identity. It has six bounded radix indices and
requires only finitely many checks, irrespective of the target matrix size. -/
def TensorCertificate {k r : Nat} (q : Scheme k r) : Prop :=
  ∀ i j x y z w : Fin k,
    fsum r (fun t => (q.out i j t * q.left t x y) * q.right t z w) =
      if x = i ∧ z = y ∧ w = j then q.factor else 0

private def pairs (k : Nat) (f : Fin k → Fin k → Int) := fsum k fun i => fsum k (f i)

private theorem pairs_left (k : Nat) (c : Int) (f : Fin k → Fin k → Int) :
    pairs k (fun i j => c * f i j) = c * pairs k f := by simp only [pairs, fsum_left]

private theorem pairs_swap (k r : Nat) (f : Fin r → Fin k → Fin k → Int) :
    fsum r (fun t => pairs k (f t)) = pairs k (fun i j => fsum r (fun t => f t i j)) := by
  unfold pairs
  rw [fsum_swap]
  exact fsum_congr k fun i => fsum_swap r k (fun t j => f t i j)

private theorem distribute (k r : Nat) (w : Fin r → Int) (v : Fin r → Fin k → Fin k → Int)
    (a : Fin k → Fin k → Int) :
    fsum r (fun t => w t * lin k (v t) a) =
      pairs k (fun i j => a i j * fsum r (fun t => w t * v t i j)) := by
  calc
    _ = fsum r (fun t => pairs k (fun i j => w t * (v t i j * a i j))) := by
      simp only [pairs_left]; rfl
    _ = pairs k (fun i j => fsum r (fun t => w t * (v t i j * a i j))) := pairs_swap _ _ _
    _ = _ := by
      apply congrArg (pairs k)
      funext i j
      rw [← fsum_left]
      apply fsum_congr
      intro t
      ac_rfl

private theorem isum_pick {α : Type} [DecidableEq α] (l : List α) (x : α) (c : Int)
    (hn : l.Nodup) :
    isum l (fun a => if a = x then c else 0) = if x ∈ l then c else 0 := by
  induction l with
  | nil => simp [isum]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    by_cases e : a = x
    · subst a; simp [isum, ih hl, ha]
    · simp [isum, ih hl, e, Ne.symm e]

private theorem fsum_pick (k : Nat) (x : Fin k) (c : Int) :
    fsum k (fun a => if a=x then c else 0) = c := by
  simp only [fsum, isum_pick _ _ _ (List.nodup_finRange _), List.mem_finRange, ite_true]

private theorem fsum_zero (k : Nat) : fsum k (fun _ => 0) = 0 := isum_zero _

private theorem pairs_pick (k : Nat) (x y : Fin k) (c : Int) :
    pairs k (fun a b => if a = x ∧ b = y then c else 0) = c := by
  unfold pairs
  have inner (a : Fin k) :
      fsum k (fun b => if a = x ∧ b = y then c else 0) = if a = x then c else 0 := by
    by_cases e : a = x
    · simp [e, fsum_pick]
    · simp [e, fsum_zero]
  simp only [inner, fsum_pick]

/-- Checking the finite tensor of a proposed integer formula is sufficient for
its correctness on arbitrary integer input matrices at the base side. -/
theorem base_of_certificate {k r : Nat} (q : Scheme k r) (hc : TensorCertificate q) :
    BaseIdentity q := by
  intro a b i j
  calc
    _ = fsum r (fun t => (q.out i j t * lin k (q.right t) b) * lin k (q.left t) a) := by
      apply fsum_congr; intro t; ac_rfl
    _ = pairs k (fun x y => a x y *
        fsum r (fun t => (q.out i j t * lin k (q.right t) b) * q.left t x y)) :=
      distribute _ _ _ _ _
    _ = pairs k (fun x y => a x y * pairs k (fun z w => b z w *
        (if x = i ∧ z = y ∧ w = j then q.factor else 0))) := by
      apply congrArg (pairs k)
      funext x y
      apply congrArg (fun v : Int => a x y * v)
      calc
        _ = fsum r (fun t => (q.out i j t * q.left t x y) * lin k (q.right t) b) := by
          apply fsum_congr; intro t; ac_rfl
        _ = pairs k (fun z w => b z w * fsum r (fun t => (q.out i j t * q.left t x y) *
              q.right t z w)) := distribute _ _ _ _ _
        _ = _ := by
          apply congrArg (pairs k)
          funext z w
          rw [hc i j x y z w]
    _ = pairs k (fun x y => if x = i then q.factor * (a i y * b y j) else 0) := by
      apply congrArg (pairs k)
      funext x y
      by_cases hx : x = i
      · subst x
        simp only [true_and, ite_true]
        have e : pairs k (fun z w => b z w * (if z = y ∧ w = j then q.factor else 0)) =
            b y j * q.factor := by
          rw [← pairs_pick k y j (b y j * q.factor)]
          apply congrArg (pairs k)
          funext z w
          by_cases hp : z = y ∧ w = j
          · obtain ⟨rfl,rfl⟩ := hp; simp
          · simp [hp]
        rw [e]
        ac_rfl
      · simp [hx, pairs, fsum_zero]
    _ = _ := by
      unfold pairs
      have inn (x : Fin k) :
          fsum k (fun y => if x = i then q.factor * (a i y * b y j) else 0) =
            if x = i then q.factor * fsum k (fun y => a i y * b y j) else 0 := by
        by_cases h : x = i <;> simp [h, fsum_left, fsum_zero]
      simp only [inn, fsum_pick]

def Digits (k : Nat) : Nat → Type
  | 0 => Unit
  | h + 1 => Fin k × Digits k h

abbrev Mat (α : Type) := α → α → Int

/-- Sum over every digit tuple exactly once. -/
def dsum (k : Nat) : (h : Nat) → (Digits k h → Int) → Int
  | 0, f => f ()
  | h+1, f => fsum k fun i => dsum k h fun u => f (i, u)

private theorem dsum_left (k h : Nat) (c : Int) (f : Digits k h → Int) :
    dsum k h (fun x => c * f x) = c * dsum k h f := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [dsum, ih, fsum_left]

private theorem dsum_swap (k h s : Nat) (f : Fin s → Digits k h → Int) :
    fsum s (fun t => dsum k h (f t)) = dsum k h (fun u => fsum s (fun t => f t u)) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change fsum s (fun t => fsum k (fun i => dsum k h (fun u => f t (i,u)))) =
      fsum k (fun i => dsum k h (fun u => fsum s (fun t => f t (i,u))))
    rw [fsum_swap]
    exact fsum_congr k (fun i => ih (fun t u => f t (i,u)))

/-- Ordinary matrix product on all `k^h` columns/rows. -/
def mul (k h : Nat) (a b : Mat (Digits k h)) (i j : Digits k h) : Int :=
  dsum k h fun u => a i u * b u j

/-- Submatrix input for a recursive child of a bilinear formula. -/
def combine (k h : Nat) (weights : Fin k → Fin k → Int)
    (a : Mat (Digits k (h+1))) (u v : Digits k h) : Int :=
  lin k weights fun i j => a (i,u) (j,v)

/-- Semantics of the recursively composed fixed block formula. -/
def fast {k r : Nat} (q : Scheme k r) :
    (h : Nat) → Mat (Digits k h) → Mat (Digits k h) → Mat (Digits k h)
  | 0, a, b => fun i j => a i () * b () j
  | h+1, a, b => fun i j =>
    fsum r fun t => q.out i.1 j.1 t *
      fast q h (combine k h (q.left t) a) (combine k h (q.right t) b) i.2 j.2

/-- Scalar tensor identity lifted to arbitrary integer matrices of recursively
blocked dimension. The only division needed is the final exact division. -/
theorem fast_eq_scaled_mul {k r : Nat} (q : Scheme k r) (hq : BaseIdentity q) (h : Nat)
    (a b : Mat (Digits k h)) (i j : Digits k h) :
    fast q h a b i j = q.factor ^ h * mul k h a b i j := by
  induction h with
  | zero => simp [fast, mul, dsum]
  | succ h ih =>
    obtain ⟨i,u⟩ := i
    obtain ⟨j,v⟩ := j
    let term (t : Fin r) (w : Digits k h) :=
      combine k h (q.left t) a u w * combine k h (q.right t) b w v
    calc
      fast q (h+1) a b (i,u) (j,v) =
          fsum r (fun t => q.factor^h * (q.out i j t * dsum k h (term t))) := by
        apply fsum_congr
        intro t
        rw [ih]
        change q.out i j t * (q.factor ^ h * dsum k h (term t)) = _
        ac_rfl
      _ = q.factor^h * fsum r (fun t => dsum k h (fun w => q.out i j t * term t w)) := by
        rw [fsum_left]
        simp only [dsum_left]
      _ = q.factor^h * dsum k h (fun w => fsum r (fun t => q.out i j t * term t w)) := by
        rw [dsum_swap]
      _ = q.factor^h * dsum k h (fun w => q.factor * fsum k (fun l => a (i,u) (l,w) * b (l,w) (j,v))) := by
        apply congrArg (fun z : Int => q.factor^h * z)
        apply congrArg (dsum k h)
        funext w
        exact hq (fun ii jj => a (ii,u) (jj,w)) (fun ii jj => b (ii,w) (jj,v)) i j
      _ = q.factor^(h+1) * mul k (h+1) a b (i,u) (j,v) := by
        rw [dsum_left, ← dsum_swap, Int.pow_succ]
        change q.factor ^ h * (q.factor * _) = (q.factor ^ h * q.factor) * _
        exact (Int.mul_assoc _ _ _).symm

/-- Final division by the propagated denominator recovers an exact integer,
including when the corresponding output entry is negative. -/
theorem unscale_eq_mul {k r : Nat} (q : Scheme k r) (hq : BaseIdentity q) (h : Nat)
    (a b : Mat (Digits k h)) (i j : Digits k h) :
    fast q h a b i j / q.factor ^ h = mul k h a b i j := by
  have hpos : 0 < (q.den : Int) := by have := q.den_pos; omega
  have hfac : 0 < q.factor := Int.pow_pos hpos
  rw [fast_eq_scaled_mul q hq, Int.mul_ediv_cancel_left _ (Int.ne_of_gt (Int.pow_pos hfac))]

end LinearQuerySynthesis.RandomSubcubic.Bilinear
