import LinearQuerySynthesis.RandomSubcubic.Bilinear
import Init.Data.Rat.Lemmas

/-!
# Rational rank to an exact integer matrix product

A rational tensor certificate consists of three finite arrays and the
coefficient identity of matrix multiplication. The denominator clearing in this
file is constructive: it multiplies the denominators of the finite coefficient
list. This choice is independent of the side to which the fixed formula will be
applied. No rational-arithmetic assumption survives in the integer recursion.
-/

namespace LinearQuerySynthesis.RandomSubcubic.Rational

open Bilinear

private theorem rat_lcomm (a b c : Rat) : a * (b*c) = b * (a*c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

structure Formula (k r : Nat) where
  left : Fin r → Fin k → Fin k → Rat
  right : Fin r → Fin k → Fin k → Rat
  out : Fin k → Fin k → Fin r → Rat

private def allList {α : Type} (n : Nat) (f : Fin n → List α) :=
  (List.finRange n).flatMap f

private theorem mem_all {α : Type} (n : Nat) (f : Fin n → List α) (i : Fin n)
    {x : α} (h : x ∈ f i) : x ∈ allList n f :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h⟩

/-- List of all coefficients of the three maps. -/
def Formula.coeffs {k r : Nat} (q : Formula k r) : List Rat :=
  allList r fun t => allList k fun i => allList k fun j =>
    [q.left t i j, q.right t i j, q.out i j t]

private theorem members {k r : Nat} (q : Formula k r) (t : Fin r) (i j : Fin k) :
    q.left t i j ∈ q.coeffs ∧ q.right t i j ∈ q.coeffs ∧ q.out i j t ∈ q.coeffs := by
  have mem (x : Rat) (hx : x ∈ [q.left t i j, q.right t i j, q.out i j t]) :
      x ∈ q.coeffs :=
    mem_all r _ t (mem_all k _ i (mem_all k _ j hx))
  exact ⟨mem _ (by simp), mem _ (by simp), mem _ (by simp)⟩

private def denom : List Rat → Nat
  | [] => 1
  | c :: cs => c.den * denom cs

private theorem denom_pos (cs : List Rat) : 0 < denom cs := by
  induction cs with
  | nil => decide
  | cons c cs ih => exact Nat.mul_pos (Nat.pos_of_ne_zero c.den_nz) ih

private theorem dvd_denom (cs : List Rat) (c : Rat) (hc : c ∈ cs) : c.den ∣ denom cs := by
  induction cs with
  | nil => contradiction
  | cons x cs ih =>
    rcases List.mem_cons.mp hc with h | h
    · subst x; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih h) _

private def coeff (d : Nat) (c : Rat) : Int := c.num * (d / c.den : Nat)

private theorem cast_coeff (d : Nat) (c : Rat) (hc : c.den ∣ d) :
    ((coeff d c : Int) : Rat) = (d : Rat) * c := by
  obtain ⟨m,rfl⟩ := hc
  have he : c * (c.den : Rat) = c.num := by
    have hre : (c.num : Rat) / (c.den : Rat) = c := by
      rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
    calc
      c * (c.den : Rat) = ((c.num : Rat) / (c.den : Rat)) * (c.den : Rat) :=
        congrArg (fun v : Rat => v * (c.den : Rat)) hre.symm
      _ = _ := Rat.div_mul_cancel (by simpa using c.den_nz)
  simp only [coeff, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero c.den_nz),
    Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul]
  rw [← he]
  simp only [Rat.mul_comm, rat_lcomm]

/-- Integer formula with the same radix and number of products. -/
def clear {k r : Nat} (q : Formula k r) : Scheme k r where
  den := denom q.coeffs
  den_pos := denom_pos _
  left t i j := coeff (denom q.coeffs) (q.left t i j)
  right t i j := coeff (denom q.coeffs) (q.right t i j)
  out i j t := coeff (denom q.coeffs) (q.out i j t)

private def ratSumList {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | x :: xs, f => f x + ratSumList xs f

def ratSum (r : Nat) (f : Fin r → Rat) : Rat := ratSumList (List.finRange r) f

private theorem cast_sum_list {α : Type} (xs : List α) (f : α → Int) :
    ((isum xs f : Int) : Rat) = ratSumList xs (fun i => f i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [isum, ratSumList, Rat.intCast_add, ih]

private theorem rat_sum_left {α : Type} (xs : List α) (d : Rat) (f : α → Rat) :
    ratSumList xs (fun i => d * f i) = d * ratSumList xs f := by
  induction xs with
  | nil => simp [ratSumList]
  | cons x xs ih => simp only [ratSumList, ih, Rat.mul_add]

private theorem cast_sum (r : Nat) (f : Fin r → Int) :
    ((fsum r f : Int) : Rat) = ratSum r (fun i => f i) := cast_sum_list _ _

/-- Exactly the rational coefficient equations for rank at most r on side k. -/
def TensorIdentity {k r : Nat} (q : Formula k r) : Prop :=
  ∀ i j x y z w : Fin k,
    ratSum r (fun t => (q.out i j t * q.left t x y) * q.right t z w) =
      if x = i ∧ z = y ∧ w = j then 1 else 0

/-- Denominator clearing turns the finite rational tensor identity into the
finite *integer* certificate, without changing the rank. -/
theorem certificate_clear {k r : Nat} (q : Formula k r) (hq : TensorIdentity q) :
    TensorCertificate (clear q) := by
  intro i j x y z w
  let D : Rat := ((clear q).den : Rat)
  have ht (t : Fin r) :
      ((((clear q).out i j t * (clear q).left t x y) * (clear q).right t z w : Int) : Rat) =
        D^3 * ((q.out i j t * q.left t x y) * q.right t z w) := by
    change (((coeff (denom q.coeffs) (q.out i j t) * coeff (denom q.coeffs) (q.left t x y)) *
      coeff (denom q.coeffs) (q.right t z w) : Int) : Rat) = _
    simp only [Rat.intCast_mul, cast_coeff _ _ (dvd_denom _ _ (members q t i j).2.2),
      cast_coeff _ _ (dvd_denom _ _ (members q t x y).1),
      cast_coeff _ _ (dvd_denom _ _ (members q t z w).2.1)]
    change ((D * _) * (D * _)) * (D * _) = D^3 * _
    rw [show D^3 = D * D * D by simp [Rat.pow_succ]]
    simp only [Rat.mul_assoc, Rat.mul_comm, rat_lcomm]
  apply Rat.intCast_inj.mp
  rw [cast_sum]
  calc
    _ = ratSum r (fun t => D^3 * ((q.out i j t * q.left t x y) * q.right t z w)) :=
      congrArg (ratSum r) (funext ht)
    _ = D^3 * ratSum r (fun t => (q.out i j t * q.left t x y) * q.right t z w) :=
      rat_sum_left _ _ _
    _ = _ := by
      rw [hq i j x y z w]
      by_cases h : x = i ∧ z = y ∧ w = j
      · simp only [ite_eq_left h, Rat.mul_one, Scheme.factor, Rat.intCast_pow, Rat.intCast_natCast]
        rfl
      · simp [h]

/-- Integer evaluation from a rational matrix-multiplication tensor. -/
theorem cleared_product {k r : Nat} (q : Formula k r) (hq : TensorIdentity q) (h : Nat)
    (a b : Mat (Digits k h)) (i j : Digits k h) :
    fast (clear q) h a b i j / (clear q).factor ^ h = mul k h a b i j :=
  unscale_eq_mul _ (base_of_certificate _ (certificate_clear q hq)) h a b i j

end LinearQuerySynthesis.RandomSubcubic.Rational
