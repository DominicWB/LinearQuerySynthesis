import Std

/-!
# One random list per depth works on all histories

A list enumerates the *equiprobable seeds*, not necessarily distinct proposed
words.  The tests for a depth and even the list of histories may depend on
every earlier list.  The hypothesis about one seed is required only at
admissible prefixes.  Nothing assumes independence between histories.

All comparisons of probabilities are cross-multiplied comparisons of natural
counts.  The uniform experiment requires a nonempty seed space; the counting
lemmas themselves also hold for an empty one.
-/

namespace LinearQuerySynthesis.RandomSubcubic.History

universe u v
variable {α : Type u} {β : Type v}

/-- Sum over equiprobable seeds, including multiplicity. -/
def mass (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: ts => f x + mass ts f

theorem mass_congr (xs : List α) {f g : α → Nat} (h : ∀ x, f x = g x) :
    mass xs f = mass xs g := by
  rw [show f = g from funext h]

theorem mass_mono (xs : List α) {f g : α → Nat} (h : ∀ x, f x ≤ g x) :
    mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem mass_const (xs : List α) (c : Nat) :
    mass xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih, Nat.add_mul, Nat.add_comm]

theorem mass_add (xs : List α) (f g : α → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass, ih]; ac_rfl

theorem mass_scale (xs : List α) (c : Nat) (f : α → Nat) :
    mass xs (fun x => c * f x) = c * mass xs f := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [mass, ih, Nat.mul_add]

/-- Unnormalised expectation of a statistic of R independent draws with
replacement from the same finite uniform seed list. It need not be computed
by the oracle compiler. -/
def draws (seeds : List α) : Nat → (List α → Nat) → Nat
  | 0, f => f []
  | R+1, f => mass seeds (fun x => draws seeds R (fun w => f (x :: w)))

theorem draws_congr (seeds : List α) (R : Nat) {f g : List α → Nat}
    (h : ∀ w, f w = g w) : draws seeds R f = draws seeds R g := by
  rw [show f = g from funext h]

theorem draws_mono (seeds : List α) (R : Nat) {f g : List α → Nat}
    (h : ∀ w, f w ≤ g w) : draws seeds R f ≤ draws seeds R g := by
  induction R generalizing f g with
  | zero => exact h []
  | succ R ih =>
    apply mass_mono
    intro x
    exact ih (fun w => h (x :: w))

theorem draws_const (seeds : List α) (R c : Nat) :
    draws seeds R (fun _ => c) = seeds.length ^ R * c := by
  induction R with
  | zero => simp [draws]
  | succ R ih =>
    simp only [draws, ih, mass_const, Nat.pow_succ]
    ac_rfl

theorem draws_add (seeds : List α) (R : Nat) (f g : List α → Nat) :
    draws seeds R (fun w => f w + g w) = draws seeds R f + draws seeds R g := by
  induction R generalizing f g with
  | zero => rfl
  | succ R ih =>
    simp only [draws]
    rw [← mass_add]
    apply mass_congr
    intro x
    exact ih (fun w => f (x :: w)) (fun w => g (x :: w))

theorem draws_scale (seeds : List α) (R c : Nat) (f : List α → Nat) :
    draws seeds R (fun w => c * f w) = c * draws seeds R f := by
  induction R generalizing f with
  | zero => rfl
  | succ R ih =>
    simp only [draws]
    rw [← mass_scale]
    apply mass_congr
    intro x
    exact ih (fun w => f (x :: w))

def bit (v : Bool) : Nat := if v then 1 else 0

theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> decide

theorem bit_or_le (a b : Bool) : bit (a || b) ≤ bit a + bit b := by
  cases a <;> cases b <;> decide

/-- True precisely if all proposals fail the one specified test. -/
def miss (bad : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => bad x && miss bad xs

theorem draws_miss (seeds : List α) (R : Nat) (bad : α → Bool) :
    draws seeds R (fun w => bit (miss bad w)) =
      (mass seeds (fun x => bit (bad x))) ^ R := by
  induction R with
  | zero => simp [draws, miss, bit]
  | succ R ih =>
    simp only [draws, miss, bit_and, draws_scale, ih, Nat.pow_succ]
    let k := mass seeds (fun x => bit (bad x))
    change mass seeds (fun x => bit (bad x) * k ^ R) = k ^ R * k
    calc
      _ = mass seeds (fun x => k ^ R * bit (bad x)) :=
        mass_congr _ (fun _ => Nat.mul_comm _ _)
      _ = _ := mass_scale _ _ _

/-- If at least half the equiprobable seeds pass, the miss probability
for one history is at most 2^{-R}. -/
theorem one_history (seeds : List α) (R : Nat) (bad : α → Bool)
    (half : 2 * mass seeds (fun x => bit (bad x)) ≤ seeds.length) :
    2 ^ R * draws seeds R (fun w => bit (miss bad w)) ≤ seeds.length ^ R := by
  rw [draws_miss, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left half R

def anyMiss (bad : β → α → Bool) (w : List α) : List β → Bool
  | [] => false
  | y :: ys => miss (bad y) w || anyMiss bad w ys

/-- Union over histories with the *same* random list. -/
theorem one_depth (seeds : List α) (R : Nat) (hs : List β)
    (bad : β → α → Bool)
    (half : ∀ y ∈ hs, 2 * mass seeds (fun x => bit (bad y x)) ≤ seeds.length) :
    2 ^ R * draws seeds R (fun w => bit (anyMiss bad w hs)) ≤
      hs.length * seeds.length ^ R := by
  induction hs with
  | nil => simp [anyMiss, bit, draws_const]
  | cons y ys ih =>
    have hy := one_history seeds R (bad y) (half y (by simp))
    have ht := ih (fun z hz => half z (by simp [hz]))
    have hu : draws seeds R (fun w => bit (anyMiss bad w (y :: ys))) ≤
        draws seeds R (fun w => bit (miss (bad y) w)) +
          draws seeds R (fun w => bit (anyMiss bad w ys)) := by
      rw [← draws_add]
      exact draws_mono _ _ (fun w => bit_or_le _ _)
    calc
      _ ≤ _ := Nat.mul_le_mul_left (2 ^ R) hu
      _ = _ := Nat.mul_add _ _ _
      _ ≤ _ := Nat.add_le_add hy ht
      _ = (y :: ys).length * seeds.length ^ R := by
        simp [Nat.add_mul, Nat.add_comm]

/-- Lists already sampled, most recent first. The tests may depend on the
entire prefix, and each history at this depth uses this same prefix. -/
abbrev Prefix (α : Type u) := List (List α)

/-- Number of samples with a first failure in the remaining j depths. A
failed depth counts every completion, whether or not subsequent tests are
meaningful. Each candidate list is drawn independently of earlier lists. -/
def failed (seeds : List α) (R : Nat) (hist : Prefix α → List β)
    (bad : Prefix α → β → α → Bool) : Nat → Prefix α → Nat
  | 0, _ => 0
  | j+1, p => draws seeds R fun w =>
      if anyMiss (bad p) w (hist p) then (seeds.length ^ R) ^ j
      else failed seeds R hist bad j (w :: p)

/-- The conditional first-failure bound. At most H histories per depth;
at each admissible prefix and history, at most half the proposal seeds fail.
The right-hand side is j H times the unnormalised sample-space size. -/
theorem all_histories (seeds : List α) (R H : Nat) (hist : Prefix α → List β)
    (bad : Prefix α → β → α → Bool) (ok : Prefix α → Prop)
    (count : ∀ p, ok p → (hist p).length ≤ H)
    (half : ∀ p, ok p → ∀ y ∈ hist p,
      2 * mass seeds (fun x => bit (bad p y x)) ≤ seeds.length)
    (hnext : ∀ p w, ok p → anyMiss (bad p) w (hist p) = false → ok (w :: p))
    (j : Nat) (p : Prefix α) (hp : ok p) :
    2 ^ R * failed seeds R hist bad j p ≤ j * H * (seeds.length ^ R) ^ j := by
  let m := seeds.length ^ R
  induction j generalizing p with
  | zero => simp [failed]
  | succ j ih =>
    let B := fun w => bit (anyMiss (bad p) w (hist p))
    have hb : 2 ^ R * draws seeds R B ≤ H * m :=
      Nat.le_trans (one_depth seeds R (hist p) (bad p) (half p hp))
        (Nat.mul_le_mul_right m (count p hp))
    let V := fun w =>
      if anyMiss (bad p) w (hist p) then m ^ j
      else failed seeds R hist bad j (w :: p)
    have point (w : List α) :
        2 ^ R * V w ≤ (m ^ j * 2 ^ R) * B w + j * H * m ^ j := by
      cases h : anyMiss (bad p) w (hist p) with
      | false =>
        have hh := ih (w :: p) (hnext p w hp h)
        simpa [V, B, h, bit, m] using hh
      | true =>
        simp [V, B, bit, h, Nat.mul_comm]
    change 2 ^ R * draws seeds R V ≤ (j + 1) * H * m ^ (j+1)
    calc
      _ = draws seeds R (fun w => 2 ^ R * V w) := (draws_scale _ _ _ _).symm
      _ ≤ _ := draws_mono _ _ point
      _ = (m ^ j * 2 ^ R) * draws seeds R B + m * (j * H * m ^ j) := by
        rw [draws_add, draws_scale, draws_const]
      _ = m ^ j * (2 ^ R * draws seeds R B) + m * (j * H * m ^ j) := by ac_rfl
      _ ≤ m ^ j * (H * m) + m * (j * H * m ^ j) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _
      _ = (j + 1) * H * m ^ (j+1) := by
        simp only [Nat.add_mul, Nat.one_mul, Nat.pow_succ]
        ac_rfl

/-- If J ≤ 2^e and H is the number of history *bits*, the manuscript's
R = H+e+r+2 gives failure fraction at most 2^{-r}, hence ≤ δ when
r=ceil(log₂(1/δ)). The two extra draws are slack. -/
theorem appendix_confidence (seeds : List α) (H e r J : Nat) (hj : J ≤ 2 ^ e)
    (hist : Prefix α → List β) (bad : Prefix α → β → α → Bool)
    (ok : Prefix α → Prop) (h0 : ok [])
    (count : ∀ p, ok p → (hist p).length ≤ 2 ^ H)
    (half : ∀ p, ok p → ∀ y ∈ hist p,
      2 * mass seeds (fun x => bit (bad p y x)) ≤ seeds.length)
    (hnext : ∀ p w, ok p → anyMiss (bad p) w (hist p) = false → ok (w :: p)) :
    let R := H + e + r + 2
    2 ^ r * failed seeds R hist bad J [] ≤ (seeds.length ^ R) ^ J := by
  let R := H + e + r + 2
  let m := (seeds.length ^ R) ^ J
  let f := failed seeds R hist bad J []
  change 2 ^ r * f ≤ m
  have h : 2 ^ R * f ≤ J * 2 ^ H * m :=
    all_histories seeds R (2 ^ H) hist bad ok count half hnext J [] h0
  have pref : 2 ^ r * (J * 2 ^ H) ≤ 2 ^ R := by
    calc
      _ ≤ 2 ^ r * (2 ^ e * 2 ^ H) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj)
      _ = 2 ^ (H + e + r) := by
        simp only [Nat.pow_add]
        ac_rfl
      _ ≤ 2 ^ R := by
        change 2 ^ (H + e + r) ≤ 2 ^ (H + e + r + 2)
        rw [Nat.pow_add (2 : Nat) (H + e + r) 2]
        omega
  have q : 2 ^ R * (2 ^ r * f) ≤ 2 ^ R * m := calc
    _ = 2 ^ r * (2 ^ R * f) := by ac_rfl
    _ ≤ 2 ^ r * (J * 2 ^ H * m) := Nat.mul_le_mul_left _ h
    _ = (2 ^ r * (J * 2 ^ H)) * m := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ pref
  exact Nat.le_of_mul_le_mul_left q (Nat.two_pow_pos R)

end LinearQuerySynthesis.RandomSubcubic.History
