import Std

/-!
# A counted rounded feedback kernel

Every matrix multiplication is exposed at one of four sites. The two products
with the phase matrix are evaluated once; the first product is shared by all
Horner steps. A replacement for multiplication must return the exact product
before each indicated rounding. Bounds on bit lengths, allocation, addition,
rounding and cost per multiplication are separate obligations.

This file needs only Lean's standard library.
-/
namespace LinearQuerySynthesis.RandomSubcubic.Feedback

universe u
variable {M : Nat → Nat → Type u}

/-- The parameter of the round-to-grid operation is fixed for a call. -/
structure Kernel (M : Nat → Nat → Type u) where
  zero : {a b : Nat} → M a b
  addRound : {a b : Nat} → M a b → M a b → M a b
  mul : {a b c : Nat} → M a b → M b c → M a c

/-- Pair an actual product with its one multiplication charge. -/
def prod (K : Kernel M) {a b c : Nat} (A : M a b) (B : M b c) : M a c × Nat :=
  (K.mul A B, 1)

/-- Evaluate H₀=0, Hⱼ₊₁=round(C+X Hⱼ) with X already computed. -/
def horner (K : Kernel M) {s k : Nat} (C : M s k) (X : M s s) :
    Nat → M s k × Nat
  | 0 => (K.zero, 0)
  | n + 1 =>
    let old := horner K C X n
    let p := prod K X old.1
    (K.addRound C p.1, old.2 + p.2)

theorem horner_calls (K : Kernel M) {s k : Nat} (C : M s k) (X : M s s) (n : Nat) :
    (horner K C X n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [horner, prod, ih]

/-- A general square parent can have rectangular off-diagonal blocks. -/
def run (K : Kernel M) {s k : Nat} (A : M k k) (B : M k s) (C : M s k)
    (D Z : M s s) (n : Nat) : M k k × Nat :=
  let x := prod K D Z
  let bz := prod K B Z
  let h := horner K C x.1 n
  let p := prod K bz.1 h.1
  (K.addRound A p.1, x.2 + bz.2 + h.2 + p.2)

/-- A finite count of calls, including both initial products and the readout.
When Z is diagonal the two initial products can instead be implemented by
column scaling. This bound does not need that optimisation. -/
theorem run_calls (K : Kernel M) {s k : Nat} (A : M k k) (B : M k s)
    (C : M s k) (D Z : M s s) (n : Nat) :
    (run K A B C D Z n).2 = n + 3 := by
  simp only [run, prod, horner_calls]
  omega

/-- Simulation for different matrix representations, not necessarily identical
as data. No associativity of rounded addition or rounded multiplication is
assumed. -/
structure Sim {P : Nat → Nat → Type _} (K : Kernel M) (L : Kernel P)
    (view : {a b : Nat} → M a b → P a b) : Prop where
  zero : ∀ a b, view (K.zero (a := a) (b := b)) = L.zero
  addRound : ∀ {a b} (A B : M a b),
    view (K.addRound A B) = L.addRound (view A) (view B)
  mul : ∀ {a b c} (A : M a b) (B : M b c),
    view (K.mul A B) = L.mul (view A) (view B)

theorem horner_sim {P : Nat → Nat → Type _} {K : Kernel M} {L : Kernel P}
    {view : {a b : Nat} → M a b → P a b} (hv : Sim K L @view)
    {s k : Nat} (C : M s k) (X : M s s) (n : Nat) :
    view (horner K C X n).1 = (horner L (view C) (view X) n).1 := by
  induction n with
  | zero => exact hv.zero _ _
  | succ n ih => simp only [horner, prod, hv.addRound, hv.mul, ih]

theorem run_sim {P : Nat → Nat → Type _} {K : Kernel M} {L : Kernel P}
    {view : {a b : Nat} → M a b → P a b} (hv : Sim K L @view)
    {s k : Nat} (A : M k k) (B : M k s) (C : M s k) (D Z : M s s) (n : Nat) :
    view (run K A B C D Z n).1 =
      (run L (view A) (view B) (view C) (view D) (view Z) n).1 := by
  simp only [run, prod, hv.addRound, hv.mul, horner_sim hv]

/-- Bootstrap an estimate only proved while the accumulated error stays
within the validity threshold. Works both for ordinary errors after integer
rescaling and for interval numerators; no assumptions after the stopping
depth are needed. -/
theorem guarded_prefix {J factor slack cap : Nat} (e budget : Nat → Nat)
    (h0 : e 0 ≤ budget 0) (hcap : ∀ j, j < J → budget j ≤ cap)
    (hb : ∀ j, j < J → factor * budget j + slack ≤ budget (j+1))
    (hs : ∀ j, j < J → e j ≤ cap → e (j+1) ≤ factor * e j + slack) :
    ∀ j, j ≤ J → e j ≤ budget j := by
  intro j hj
  induction j with
  | zero => exact h0
  | succ j ih =>
    have h : j < J := by omega
    have hh := ih (Nat.le_of_lt h)
    exact Nat.le_trans (hs j h (Nat.le_trans hh (hcap j h)))
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _) (hb j h))

end LinearQuerySynthesis.RandomSubcubic.Feedback
