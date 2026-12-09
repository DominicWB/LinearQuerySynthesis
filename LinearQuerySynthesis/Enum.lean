/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# Explicit enumerations and binary codes

The oracle of the synthesis circuit is a Boolean function on binary addresses, so every label,
record and register value that the oracle reads or writes needs an explicit binary code. This
file gives them.

* `Enum α`: an explicit enumeration, a computable equivalence `α ≃ Fin (card α)`. Instances for
  `Fin n`, `Unit`, `Bool`, `ZMod M`, products, sums, `Option` and functions `Fin n → α`, all by the
  standard mixed-radix equivalences (`finProdFinEquiv`, `finSumFinEquiv`, `finFunctionFinEquiv`).
* `wordEquiv K : (Fin K → ZMod 2) ≃ Fin (2^K)`, `natBits K v`, `bitsNat K w`: binary words
  (little-endian, `natBits_apply`, `bitsNat_eq_sum`); the compiled code uses `Nat.testBit` and
  Horner's rule (`natBits_eq_fast`, `bitsNat_eq_fast`).
* `enumCode α K a`: the `K`-bit word of the index of `a`; `zcode α K a₀`: the same, shifted (by
  `XOR`) so that `a₀` has code `0`; the decoders `edec` and `zdec`. All are executable, and
  `enumCode_injective`, `zcode_injective`, `zcode_self`, `edec_enumCode`, `zdec_zcode` hold as soon
  as `card α ≤ 2^K`.
-/

namespace LinearQuerySynthesis

universe u v

/-- An explicit enumeration of a finite type: a computable equivalence with `Fin card`. -/
class Enum (α : Type u) where
  /-- The number of elements. -/
  card : ℕ
  /-- The enumeration. -/
  equiv : α ≃ Fin card

namespace Enum

variable {α : Type u} {β : Type v}

instance instFin (n : ℕ) : Enum (Fin n) := ⟨n, Equiv.refl _⟩

instance instUnit : Enum Unit := ⟨1, finOneEquiv.symm⟩

instance instBool : Enum Bool := ⟨2, finTwoEquiv.symm⟩

instance instProd [Enum α] [Enum β] : Enum (α × β) :=
  ⟨card α * card β, (Equiv.prodCongr equiv equiv).trans finProdFinEquiv⟩

instance instSum [Enum α] [Enum β] : Enum (α ⊕ β) :=
  ⟨card α + card β, (Equiv.sumCongr equiv equiv).trans finSumFinEquiv⟩

instance instZMod (M : ℕ) [NeZero M] : Enum (ZMod M) := ⟨M, (ZMod.finEquiv M).toEquiv.symm⟩

instance instPi (n : ℕ) [Enum α] : Enum (Fin n → α) :=
  ⟨card α ^ n, (Equiv.arrowCongr (Equiv.refl _) equiv).trans finFunctionFinEquiv⟩

/-- `Option α ≃ Fin (card α + 1)`: `some a` at the index of `a`, `none` last. -/
def optionEquiv [Enum α] : Option α ≃ Fin (card α + 1) where
  toFun o := match o with
    | some a => Fin.castSucc (equiv a)
    | none => Fin.last _
  invFun i := if h : (i : ℕ) < card α then some (equiv.symm ⟨i, h⟩) else none
  left_inv o := by
    cases o with
    | none => simp
    | some a => simp
  right_inv i := by
    by_cases h : (i : ℕ) < card α
    · simp only [h, dite_true]
      ext; simp
    · simp only [h, dite_false]
      ext; simp only [Fin.val_last]; have := i.2; omega

instance instOption [Enum α] : Enum (Option α) := ⟨card α + 1, optionEquiv⟩

theorem card_eq [Fintype α] [Enum α] : Fintype.card α = card α := by
  rw [Fintype.card_congr (equiv (α := α)), Fintype.card_fin]

theorem card_fin (n : ℕ) : card (Fin n) = n := rfl
theorem card_unit : card Unit = 1 := rfl
theorem card_bool : card Bool = 2 := rfl
theorem card_prod [Enum α] [Enum β] : card (α × β) = card α * card β := rfl
theorem card_sum [Enum α] [Enum β] : card (α ⊕ β) = card α + card β := rfl
theorem card_zmod (M : ℕ) [NeZero M] : card (ZMod M) = M := rfl
theorem card_pi (n : ℕ) [Enum α] : card (Fin n → α) = card α ^ n := rfl
theorem card_option [Enum α] : card (Option α) = card α + 1 := rfl

theorem equiv_prod_val [Enum α] [Enum β] (a : α) (b : β) :
    ((equiv (a, b) : Fin (card (α × β))) : ℕ) = (equiv b : ℕ) + card β * (equiv a : ℕ) := rfl

/-- All elements, in the order of the enumeration. -/
def labels (α : Type u) [Enum α] : List α := (List.finRange (card α)).map equiv.symm

theorem labels_nodup [Enum α] : (labels α).Nodup :=
  (List.nodup_finRange _).map equiv.symm.injective

theorem mem_labels [Enum α] (a : α) : a ∈ labels α :=
  List.mem_map.2 ⟨equiv a, List.mem_finRange _, equiv.symm_apply_apply a⟩

end Enum

/-! ### Binary words -/

section Bits

open Enum

/-- The binary words of length `K` and their values. -/
def wordEquiv (K : ℕ) : (Fin K → ZMod 2) ≃ Fin (2 ^ K) := Enum.equiv

instance instNeZeroTwoPow (K : ℕ) : NeZero (2 ^ K) := ⟨(Nat.two_pow_pos K).ne'⟩

/-- The `K`-bit binary word of `v` (modulo `2^K`). -/
def natBits (K v : ℕ) : Fin K → ZMod 2 := (wordEquiv K).symm (Fin.ofNat (2 ^ K) v)

/-- The value of a binary word. -/
def bitsNat {K : ℕ} (w : Fin K → ZMod 2) : ℕ := (wordEquiv K w : ℕ)

theorem bitsNat_lt {K : ℕ} (w : Fin K → ZMod 2) : bitsNat w < 2 ^ K := (wordEquiv K w).2

theorem bitsNat_natBits {K v : ℕ} (h : v < 2 ^ K) : bitsNat (natBits K v) = v := by
  simp [bitsNat, natBits, Nat.mod_eq_of_lt h]

theorem natBits_bitsNat {K : ℕ} (w : Fin K → ZMod 2) : natBits K (bitsNat w) = w := by
  simp only [natBits, bitsNat]
  rw [Fin.ofNat_val_eq_self]; simp

theorem natBits_injOn {K v v' : ℕ} (hv : v < 2 ^ K) (hv' : v' < 2 ^ K)
    (h : natBits K v = natBits K v') : v = v' := by
  rw [← bitsNat_natBits hv, ← bitsNat_natBits hv', h]

/-- `natBits K v` holds the little-endian binary digits of `v mod 2^K`. -/
theorem natBits_apply (K v : ℕ) (i : Fin K) :
    (natBits K v i).val = v % 2 ^ K / 2 ^ (i : ℕ) % 2 := by
  simp only [natBits, wordEquiv, Enum.equiv]
  rfl

/-- The value of a binary word is `∑ w_i 2^i`. -/
theorem bitsNat_eq_sum {K : ℕ} (w : Fin K → ZMod 2) :
    bitsNat w = ∑ i : Fin K, (w i).val * 2 ^ (i : ℕ) := by
  simp only [bitsNat, wordEquiv, Enum.equiv, Equiv.trans_apply, finFunctionFinEquiv_apply,
    Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id]
  rfl

/-- The compiled implementation of `natBits`: the bits of `v` by `Nat.testBit`
(`natBits_eq_fast`). -/
def natBitsFast (K v : ℕ) : Fin K → ZMod 2 := fun i => if v.testBit i then 1 else 0

/-- The compiled implementation of `bitsNat`: Horner's rule (`bitsNat_eq_fast`). -/
def bitsNatFast {K : ℕ} (w : Fin K → ZMod 2) : ℕ :=
  (List.finRange K).foldr (fun i acc => (w i).val + 2 * acc) 0

theorem horner_eq_sum : ∀ {K : ℕ} (a : Fin K → ℕ),
    (List.finRange K).foldr (fun i acc => a i + 2 * acc) 0 = ∑ i : Fin K, a i * 2 ^ (i : ℕ)
  | 0, a => by simp
  | K + 1, a => by
    rw [List.finRange_succ, List.foldr_cons, Fin.sum_univ_succ, List.foldr_map]
    have ih := horner_eq_sum (fun i : Fin K => a i.succ)
    rw [ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.mul_left_comm, Nat.mul_comm 2 (2 ^ (i : ℕ)), ← Nat.mul_assoc]

@[csimp] theorem bitsNat_eq_fast : @bitsNat = @bitsNatFast := by
  funext K w
  rw [bitsNat_eq_sum, bitsNatFast, horner_eq_sum]

@[csimp] theorem natBits_eq_fast : @natBits = @natBitsFast := by
  funext K v i
  apply ZMod.val_injective
  rw [natBits_apply]
  simp only [natBitsFast]
  have h1 : (v % 2 ^ K).testBit i = v.testBit i := by
    rw [Nat.testBit_mod_two_pow]; simp [i.isLt]
  rw [← h1, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (v % 2 ^ K / 2 ^ (i : ℕ)) with h | h
  · simp [h]
  · simp [h]; rfl

end Bits

/-! ### Codes of enumerated labels -/

section Codes

open Enum

variable (α : Type u) [Enum α] (K : ℕ)

/-- The `K`-bit word of the index of `a`. -/
def enumCode (a : α) : Fin K → ZMod 2 := natBits K (equiv a : ℕ)

/-- The code shifted so that `a₀` has code `0` (`XOR` with the code of `a₀`). -/
def zcode (a₀ a : α) : Fin K → ZMod 2 := enumCode α K a + enumCode α K a₀

/-- The decoder of `enumCode`: the label with the index read from the word, if any. -/
def edec (w : Fin K → ZMod 2) : Option α :=
  if h : bitsNat w < card α then some (equiv.symm ⟨bitsNat w, h⟩) else none

/-- The decoder of `zcode`. -/
def zdec (a₀ : α) (w : Fin K → ZMod 2) : Option α := edec α K (w + enumCode α K a₀)

variable {α K}

theorem word_add_add_self' {K : ℕ} (v w : Fin K → ZMod 2) : v + w + w = v := by
  funext i; simp only [Pi.add_apply]
  generalize v i = a; generalize w i = b; revert a b; decide

theorem enumCode_injective (h : card α ≤ 2 ^ K) : Function.Injective (enumCode α K) := by
  intro a a' haa
  have h1 := (equiv a).2
  have h2 := (equiv a').2
  exact equiv.injective (Fin.ext (natBits_injOn (by omega) (by omega) haa))

theorem zcode_injective (a₀ : α) (h : card α ≤ 2 ^ K) : Function.Injective (zcode α K a₀) := by
  intro a a' haa
  apply enumCode_injective h
  have := congrArg (· + enumCode α K a₀) haa
  simpa only [zcode, word_add_add_self'] using this

theorem zcode_self (a₀ : α) : zcode α K a₀ a₀ = 0 := by
  funext i; simp only [zcode, Pi.add_apply, Pi.zero_apply]
  generalize enumCode α K a₀ i = b; revert b; decide

theorem edec_enumCode (h : card α ≤ 2 ^ K) (a : α) : edec α K (enumCode α K a) = some a := by
  have ha : (equiv a : ℕ) < 2 ^ K := lt_of_lt_of_le (equiv a).2 h
  have hb : bitsNat (enumCode α K a) = (equiv a : ℕ) := bitsNat_natBits ha
  unfold edec
  split_ifs with h'
  · congr 1
    apply equiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext hb
  · exact absurd (by rw [hb]; exact (equiv a).2) h'

theorem zdec_zcode (h : card α ≤ 2 ^ K) (a₀ a : α) : zdec α K a₀ (zcode α K a₀ a) = some a := by
  simp only [zdec, zcode, word_add_add_self', edec_enumCode h]

end Codes

end LinearQuerySynthesis
