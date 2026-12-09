/-
Copyright (c) 2026. All rights reserved.
-/
import LinearQuerySynthesis.Exec.RecCost
import LinearQuerySynthesis.PrepStd
import LinearQuerySynthesis.DensePrep

/-!
# The bit cost of the combinatorial glue

Counted versions of the combinatorial steps of a word: the mixed-radix decoding and encoding of
the explicit enumerations (`CEnum`), the binary words of numbers (`natBits`, `bitsNat`), the codes
of the labels (`enumCode`, `zcode`, `zdec`), the interval lengths of the records in one pass
(`lensC`, equal to `lensQ`), the search of the interval containing a point (`scanC`, equal to
`ivLabel` and `ivLeft`), and the record words (`wordR₁C`, `wordR₂C`, equal to `wordR₁`, `wordR₂`).

**The cost of a natural-number operation** (sum, difference, product, quotient, remainder,
comparison) on `a` and `b` is `cN a b = 4 (size a + size b + 1)²`, as for the rationals of
`Exec.RowCost`.

**Decoding an enumeration** (`CEnum.dcost`) follows the structure of the type: a product costs one
quotient and one remainder by the number of values of its second factor, a sum one comparison
(and a subtraction for the right summand), a function type `Fin n → α` one quotient and one
remainder per coordinate; encoding is the reverse. `CEnum.dcost_le` bounds the cost by
`dsteps · cN(c, c)` for `c` values, where `dsteps` counts the steps of the type. The values are the
explicit enumerations themselves (`Enum.equiv`); the costs are those of their mixed-radix steps on
the actual number.
-/

namespace LinearQuerySynthesis

namespace Exec

/-! ### Counted enumerations -/

/-- **Counted enumerations**: the costs of decoding a number and of encoding a value, with a bound by
the number of steps. -/
class CEnum (α : Type*) [Enum α] where
  /-- The cost of decoding the number `x`. -/
  dcost : ℕ → ℕ
  /-- The cost of encoding `a`. -/
  ecost : α → ℕ
  /-- The number of steps of the decoding and of the encoding. -/
  dsteps : ℕ
  dcost_le : ∀ x < Enum.card α, dcost x ≤ dsteps * cN (Enum.card α) (Enum.card α)
  ecost_le : ∀ a, ecost a ≤ dsteps * cN (Enum.card α) (Enum.card α)

namespace CEnum

variable {α β : Type*}

instance instFin (n : ℕ) : CEnum (Fin n) where
  dcost _ := 0
  ecost _ := 0
  dsteps := 0
  dcost_le _ _ := Nat.zero_le _
  ecost_le _ := Nat.zero_le _

instance instUnit : CEnum Unit where
  dcost _ := 0
  ecost _ := 0
  dsteps := 0
  dcost_le _ _ := Nat.zero_le _
  ecost_le _ := Nat.zero_le _

instance instBool : CEnum Bool where
  dcost x := cN x 1
  ecost _ := cN 1 1
  dsteps := 1
  dcost_le x hx := by
    have hc : Enum.card Bool = 2 := rfl
    have : x ≤ Enum.card Bool := hx.le
    rw [one_mul]
    exact cN_mono this (by rw [hc]; norm_num)
  ecost_le _ := by
    have hc : Enum.card Bool = 2 := rfl
    rw [one_mul]
    exact cN_mono (by rw [hc]; norm_num) (by rw [hc]; norm_num)

instance instZMod (M : ℕ) [NeZero M] : CEnum (ZMod M) where
  dcost _ := 0
  ecost _ := 0
  dsteps := 0
  dcost_le _ _ := Nat.zero_le _
  ecost_le _ := Nat.zero_le _

theorem card_pos_of [Enum α] (a : α) : 0 < Enum.card α :=
  lt_of_le_of_lt (Nat.zero_le _) (Enum.equiv a).2

instance instProd [Enum α] [Enum β] [CEnum α] [CEnum β] : CEnum (α × β) where
  dcost x := 2 * cN x (Enum.card β) + dcost (α := α) (x / Enum.card β) +
    dcost (α := β) (x % Enum.card β)
  ecost p := ecost p.1 + ecost p.2 + 2 * cN (Enum.card α * Enum.card β) (Enum.card β)
  dsteps := dsteps α + dsteps β + 2
  dcost_le x hx := by
    have hx' : x < Enum.card α * Enum.card β := hx
    have hb : 0 < Enum.card β := by
      rcases Nat.eq_zero_or_pos (Enum.card β) with h | h
      · rw [h, Nat.mul_zero] at hx'; omega
      · exact h
    have ha : 0 < Enum.card α := by
      rcases Nat.eq_zero_or_pos (Enum.card α) with h | h
      · rw [h, Nat.zero_mul] at hx'; omega
      · exact h
    have h1 : x / Enum.card β < Enum.card α := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have h2 : x % Enum.card β < Enum.card β := Nat.mod_lt _ hb
    have hA : Enum.card α ≤ Enum.card α * Enum.card β := Nat.le_mul_of_pos_right _ hb
    have hB : Enum.card β ≤ Enum.card α * Enum.card β := Nat.le_mul_of_pos_left _ ha
    have c1 := dcost_le (α := α) _ h1
    have c2 := dcost_le (α := β) _ h2
    have m1 : cN (Enum.card α) (Enum.card α) ≤ cN (Enum.card (α × β)) (Enum.card (α × β)) :=
      cN_mono hA hA
    have m2 : cN (Enum.card β) (Enum.card β) ≤ cN (Enum.card (α × β)) (Enum.card (α × β)) :=
      cN_mono hB hB
    have m3 : cN x (Enum.card β) ≤ cN (Enum.card (α × β)) (Enum.card (α × β)) :=
      cN_mono hx.le hB
    have k1 := Nat.mul_le_mul_left (dsteps α) m1
    have k2 := Nat.mul_le_mul_left (dsteps β) m2
    have e : (dsteps α + dsteps β + 2) * cN (Enum.card (α × β)) (Enum.card (α × β)) =
        dsteps α * cN (Enum.card (α × β)) (Enum.card (α × β)) +
        dsteps β * cN (Enum.card (α × β)) (Enum.card (α × β)) +
        2 * cN (Enum.card (α × β)) (Enum.card (α × β)) := by ring
    show 2 * cN x (Enum.card β) + dcost (α := α) (x / Enum.card β) +
      dcost (α := β) (x % Enum.card β) ≤ _
    rw [e]; omega
  ecost_le p := by
    have ha := card_pos_of p.1
    have hb := card_pos_of p.2
    have hA : Enum.card α ≤ Enum.card α * Enum.card β := Nat.le_mul_of_pos_right _ hb
    have hB : Enum.card β ≤ Enum.card α * Enum.card β := Nat.le_mul_of_pos_left _ ha
    have c1 := ecost_le p.1
    have c2 := ecost_le p.2
    have m1 : cN (Enum.card α) (Enum.card α) ≤ cN (Enum.card (α × β)) (Enum.card (α × β)) :=
      cN_mono hA hA
    have m2 : cN (Enum.card β) (Enum.card β) ≤ cN (Enum.card (α × β)) (Enum.card (α × β)) :=
      cN_mono hB hB
    have m3 : cN (Enum.card α * Enum.card β) (Enum.card β) ≤
        cN (Enum.card (α × β)) (Enum.card (α × β)) := cN_mono le_rfl hB
    have k1 := Nat.mul_le_mul_left (dsteps α) m1
    have k2 := Nat.mul_le_mul_left (dsteps β) m2
    have e : (dsteps α + dsteps β + 2) * cN (Enum.card (α × β)) (Enum.card (α × β)) =
        dsteps α * cN (Enum.card (α × β)) (Enum.card (α × β)) +
        dsteps β * cN (Enum.card (α × β)) (Enum.card (α × β)) +
        2 * cN (Enum.card (α × β)) (Enum.card (α × β)) := by ring
    show ecost p.1 + ecost p.2 + 2 * cN (Enum.card α * Enum.card β) (Enum.card β) ≤ _
    rw [e]; omega

instance instSum [Enum α] [Enum β] [CEnum α] [CEnum β] : CEnum (α ⊕ β) where
  dcost x := cN x (Enum.card α) + if x < Enum.card α then dcost (α := α) x
    else cN x (Enum.card α) + dcost (α := β) (x - Enum.card α)
  ecost p := match p with
    | Sum.inl a => ecost a
    | Sum.inr b => ecost b + cN (Enum.card α) (Enum.card β)
  dsteps := dsteps α + dsteps β + 2
  dcost_le x hx := by
    have hx' : x < Enum.card α + Enum.card β := hx
    have hA : Enum.card α ≤ Enum.card (α ⊕ β) := Nat.le_add_right _ _
    have hB : Enum.card β ≤ Enum.card (α ⊕ β) := Nat.le_add_left _ _
    have m1 : cN (Enum.card α) (Enum.card α) ≤ cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) :=
      cN_mono hA hA
    have m2 : cN (Enum.card β) (Enum.card β) ≤ cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) :=
      cN_mono hB hB
    have m3 : cN x (Enum.card α) ≤ cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) :=
      cN_mono hx.le hA
    have k1 := Nat.mul_le_mul_left (dsteps α) m1
    have k2 := Nat.mul_le_mul_left (dsteps β) m2
    have e : (dsteps α + dsteps β + 2) * cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) =
        dsteps α * cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) +
        dsteps β * cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) +
        2 * cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) := by ring
    show cN x (Enum.card α) + (if x < Enum.card α then dcost (α := α) x
      else cN x (Enum.card α) + dcost (α := β) (x - Enum.card α)) ≤ _
    rw [e]
    split_ifs with h
    · have c1 := dcost_le (α := α) x h
      omega
    · have c2 := dcost_le (α := β) (x - Enum.card α) (by omega)
      omega
  ecost_le p := by
    have hA : Enum.card α ≤ Enum.card (α ⊕ β) := Nat.le_add_right _ _
    have hB : Enum.card β ≤ Enum.card (α ⊕ β) := Nat.le_add_left _ _
    have m1 : cN (Enum.card α) (Enum.card α) ≤ cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) :=
      cN_mono hA hA
    have m2 : cN (Enum.card β) (Enum.card β) ≤ cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) :=
      cN_mono hB hB
    have m3 : cN (Enum.card α) (Enum.card β) ≤ cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) :=
      cN_mono hA hB
    have k1 := Nat.mul_le_mul_left (dsteps α) m1
    have k2 := Nat.mul_le_mul_left (dsteps β) m2
    have e : (dsteps α + dsteps β + 2) * cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) =
        dsteps α * cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) +
        dsteps β * cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) +
        2 * cN (Enum.card (α ⊕ β)) (Enum.card (α ⊕ β)) := by ring
    rw [e]
    rcases p with a | b
    · have := ecost_le a; show ecost a ≤ _; omega
    · have := ecost_le b; show ecost b + cN (Enum.card α) (Enum.card β) ≤ _; omega

instance instPi (n : ℕ) [Enum α] [CEnum α] : CEnum (Fin n → α) where
  dcost x := ∑ i : Fin n, (2 * cN (x / Enum.card α ^ (i : ℕ)) (Enum.card α) +
    dcost (α := α) (x / Enum.card α ^ (i : ℕ) % Enum.card α))
  ecost f := ∑ i : Fin n, (2 * cN (Enum.card α ^ n) (Enum.card α) + ecost (f i))
  dsteps := n * (dsteps α + 2)
  dcost_le x hx := by
    have hx' : x < Enum.card α ^ n := hx
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    have hm : 0 < Enum.card α := by
      rcases Nat.eq_zero_or_pos (Enum.card α) with h | h
      · rw [h, zero_pow (by omega)] at hx'; omega
      · exact h
    have hmn : Enum.card α ≤ Enum.card α ^ n :=
      le_self_pow₀ (Nat.one_le_iff_ne_zero.2 (by omega)) (by omega)
    have hC : Enum.card (Fin n → α) = Enum.card α ^ n := rfl
    have key : ∀ i : Fin n, 2 * cN (x / Enum.card α ^ (i : ℕ)) (Enum.card α) +
        dcost (α := α) (x / Enum.card α ^ (i : ℕ) % Enum.card α) ≤
        (dsteps α + 2) * cN (Enum.card (Fin n → α)) (Enum.card (Fin n → α)) := fun i => by
      have h1 : x / Enum.card α ^ (i : ℕ) ≤ Enum.card α ^ n :=
        (Nat.div_le_self _ _).trans hx'.le
      have h2 : x / Enum.card α ^ (i : ℕ) % Enum.card α < Enum.card α := Nat.mod_lt _ hm
      have c1 := dcost_le (α := α) _ h2
      have m1 : cN (Enum.card α) (Enum.card α) ≤ cN (Enum.card (Fin n → α)) (Enum.card (Fin n → α)) := by
        rw [hC]; exact cN_mono hmn hmn
      have m2 : cN (x / Enum.card α ^ (i : ℕ)) (Enum.card α) ≤
          cN (Enum.card (Fin n → α)) (Enum.card (Fin n → α)) := by rw [hC]; exact cN_mono h1 hmn
      have k1 := Nat.mul_le_mul_left (dsteps α) m1
      have e : (dsteps α + 2) * cN (Enum.card (Fin n → α)) (Enum.card (Fin n → α)) =
          dsteps α * cN (Enum.card (Fin n → α)) (Enum.card (Fin n → α)) +
          2 * cN (Enum.card (Fin n → α)) (Enum.card (Fin n → α)) := by ring
      rw [e]; omega
    have := finset_sum_le _ _ key
    simp only [Fintype.card_fin] at this
    show (∑ i : Fin n, (2 * cN (x / Enum.card α ^ (i : ℕ)) (Enum.card α) +
      dcost (α := α) (x / Enum.card α ^ (i : ℕ) % Enum.card α))) ≤ _
    rw [Nat.mul_assoc]; exact this
  ecost_le f := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    have hm : 0 < Enum.card α := card_pos_of (f ⟨0, hn⟩)
    have hmn : Enum.card α ≤ Enum.card α ^ n :=
      le_self_pow₀ (Nat.one_le_iff_ne_zero.2 (by omega)) (by omega)
    have hC : Enum.card (Fin n → α) = Enum.card α ^ n := rfl
    have key : ∀ i : Fin n, 2 * cN (Enum.card α ^ n) (Enum.card α) + ecost (f i) ≤
        (dsteps α + 2) * cN (Enum.card (Fin n → α)) (Enum.card (Fin n → α)) := fun i => by
      have c1 := ecost_le (f i)
      have m1 : cN (Enum.card α) (Enum.card α) ≤ cN (Enum.card (Fin n → α)) (Enum.card (Fin n → α)) := by
        rw [hC]; exact cN_mono hmn hmn
      have m2 : cN (Enum.card α ^ n) (Enum.card α) ≤
          cN (Enum.card (Fin n → α)) (Enum.card (Fin n → α)) := by rw [hC]; exact cN_mono le_rfl hmn
      have k1 := Nat.mul_le_mul_left (dsteps α) m1
      have e : (dsteps α + 2) * cN (Enum.card (Fin n → α)) (Enum.card (Fin n → α)) =
          dsteps α * cN (Enum.card (Fin n → α)) (Enum.card (Fin n → α)) +
          2 * cN (Enum.card (Fin n → α)) (Enum.card (Fin n → α)) := by ring
      rw [e]; omega
    have := finset_sum_le _ _ key
    simp only [Fintype.card_fin] at this
    show (∑ i : Fin n, (2 * cN (Enum.card α ^ n) (Enum.card α) + ecost (f i))) ≤ _
    rw [Nat.mul_assoc]; exact this

end CEnum


/-! ### Binary words and codes -/

section Codes

/-- The cost of the `K`-bit word of a number at most `v`: `K` halvings and parities. -/
def natBitsCost (K v : ℕ) : ℕ := 2 * K * cN v 2

/-- The cost of the number of a `K`-bit word: `K` doublings and additions (Horner's rule). -/
def bitsNatCost (K : ℕ) : ℕ := 2 * K * cN (2 ^ K) 2

/-- The cost of the code of `a`: its number, then its `K`-bit word. -/
def enumCodeCost (α : Type*) [Enum α] [CEnum α] (K : ℕ) (a : α) : ℕ :=
  CEnum.ecost a + natBitsCost K (Enum.card α)

/-- The cost of `zcode a₀ a`: the two codes and `K` exclusive ors. -/
def zcodeCost (α : Type*) [Enum α] [CEnum α] (K : ℕ) (a₀ a : α) : ℕ :=
  enumCodeCost α K a + enumCodeCost α K a₀ + K * cN 1 1

/-- The cost of `zdec a₀ w`: the code of `a₀`, `K` exclusive ors, the number of the word, a
comparison and, for a number in range, the decoding. -/
def zdecCost (α : Type*) [Enum α] [CEnum α] (K : ℕ) (a₀ : α) (w : Fin K → ZMod 2) : ℕ :=
  enumCodeCost α K a₀ + K * cN 1 1 + bitsNatCost K + cN (2 ^ K) (Enum.card α) +
    if bitsNat (w + enumCode α K a₀) < Enum.card α then
      CEnum.dcost α (bitsNat (w + enumCode α K a₀)) else 0

end Codes

/-! ### Sums, lengths and the interval search -/

section Lengths

/-- The counted sum of natural numbers. -/
def sumNC : List ℕ → ℕ → Cnt ℕ
  | [], acc => ⟨acc, 0⟩
  | l :: ls, acc => let r := sumNC ls (acc + l); ⟨r.val, cN acc l + r.cost⟩

theorem sumNC_val : ∀ (ls : List ℕ) (acc : ℕ), (sumNC ls acc).val = acc + ls.sum
  | [], _ => by simp [sumNC]
  | l :: ls, acc => by simp only [sumNC, sumNC_val ls, List.sum_cons]; ring

/-- The counted sum of rationals. -/
def sumQC : List ℚ → ℚ → Cnt ℚ
  | [], acc => ⟨acc, 0⟩
  | x :: l, acc => let r := sumQC l (acc + x); ⟨r.val, cQ acc x + r.cost⟩

theorem sumQC_val : ∀ (l : List ℚ) (acc : ℚ), (sumQC l acc).val = acc + l.sum
  | [], _ => by simp [sumQC]
  | x :: l, acc => by simp only [sumQC, sumQC_val l, List.sum_cons]; ring

/-- **The counted interval lengths in one pass**: `⌊Q S_{j+1}⌋ - ⌊Q S_j⌋` for the prefix sums
`S_j` of the masses. -/
def lensC (Q : ℕ) : List ℚ → ℚ → Cnt (List ℕ)
  | [], _ => ⟨[], 0⟩
  | m :: ms, acc =>
    let r := lensC Q ms (acc + m)
    ⟨(⌊(Q : ℚ) * (acc + m)⌋₊ - ⌊(Q : ℚ) * acc⌋₊) :: r.val,
      cQ acc m + 2 * cQ (Q : ℚ) (acc + m) + cN ⌊(Q : ℚ) * (acc + m)⌋₊ ⌊(Q : ℚ) * acc⌋₊ + r.cost⟩

/-- The one-pass lengths are those of `lensQ`. -/
theorem lensC_val {X : Type*} [DecidableEq X] (Q : ℕ) (mass : X → ℚ) :
    ∀ (xs : List X) (acc : ℚ), xs.Nodup →
      (lensC Q (xs.map mass) acc).val = xs.map (lensAux Q mass xs acc)
  | [], _, _ => rfl
  | y :: ys, acc, h => by
    have hy : y ∉ ys := (List.nodup_cons.1 h).1
    have hys := (List.nodup_cons.1 h).2
    simp only [List.map_cons, lensC]
    rw [lensC_val Q mass ys (acc + mass y) hys]
    simp only [lensAux]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hxy : x ≠ y := fun e => hy (e ▸ hx)
    simp [hxy]

/-- **The counted search of the interval containing `t`**: the index and the left end. -/
def scanC (t : ℕ) : List ℕ → ℕ → ℕ → Cnt (ℕ × ℕ)
  | [], j, S => ⟨(j, S), 0⟩
  | l :: ls, j, S =>
    if t < S + l then ⟨(j, S), cN S l + cN t (S + l)⟩
    else
      let r := scanC t ls (j + 1) (S + l)
      ⟨r.val, cN S l + cN t (S + l) + cN j 1 + r.cost⟩

theorem scanC_spec (t : ℕ) : ∀ (ls : List ℕ) (j S : ℕ), S ≤ t → t < S + ls.sum →
    ∃ k, k < ls.length ∧ (scanC t ls j S).val = (j + k, S + (ls.take k).sum) ∧
      S + (ls.take k).sum ≤ t ∧ t < S + (ls.take k).sum + ls.getD k 0
  | [], j, S, h1, h2 => by simp at h2; omega
  | l :: ls, j, S, h1, h2 => by
    by_cases ht : t < S + l
    · refine ⟨0, by simp, ?_, by simpa using h1, by simpa using ht⟩
      simp [scanC, ht]
    · have h2' : t < (S + l) + ls.sum := by simp only [List.sum_cons] at h2; omega
      obtain ⟨k, hk, hv, hk1, hk2⟩ := scanC_spec t ls (j + 1) (S + l) (by omega) h2'
      refine ⟨k + 1, by simp; omega, ?_, ?_, ?_⟩
      · simp only [scanC, ht, ite_false]
        rw [hv]
        simp only [List.take_succ_cons, List.sum_cons, Prod.mk.injEq]
        constructor <;> ring
      · simp only [List.take_succ_cons, List.sum_cons]; omega
      · simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ]; omega

end Lengths

/-! ### The enumeration order -/

section Order

variable {α β : Type*}

theorem labels_fin (n : ℕ) : Enum.labels (Fin n) = List.finRange n := by
  show List.map (Equiv.refl (Fin n)).symm (List.finRange n) = List.finRange n
  simp

theorem labels_unit : Enum.labels Unit = [()] := rfl

theorem labels_sum [Enum α] [Enum β] :
    Enum.labels (α ⊕ β) = (Enum.labels α).map Sum.inl ++ (Enum.labels β).map Sum.inr := by
  simp only [Enum.labels, List.finRange, List.map_ofFn]
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply]
    show (((Equiv.sumCongr Enum.equiv Enum.equiv).trans finSumFinEquiv).symm
      (Fin.castAdd (Enum.card β) i)) = Sum.inl (Enum.equiv.symm i)
    simp
  · apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply]
    show (((Equiv.sumCongr Enum.equiv Enum.equiv).trans finSumFinEquiv).symm
      (Fin.natAdd (Enum.card α) i)) = Sum.inr (Enum.equiv.symm i)
    simp

theorem labels_prod [Enum α] [Enum β] :
    Enum.labels (α × β) = List.product (Enum.labels α) (Enum.labels β) := by
  simp only [Enum.labels, List.finRange, List.map_ofFn]
  rw [List.ofFn_mul, List.product, List.flatMap, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply]
  show (((Equiv.prodCongr Enum.equiv Enum.equiv).trans finProdFinEquiv).symm _) = _
  have hb : 0 < Enum.card β := lt_of_le_of_lt (Nat.zero_le _) j.2
  have h1 : ((i : ℕ) * Enum.card β + j) / Enum.card β = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have h2 : ((i : ℕ) * Enum.card β + j) % Enum.card β = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  simp only [Equiv.symm_trans_apply, finProdFinEquiv_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply]
  congr 2 <;> apply Fin.ext
  · simp [Fin.divNat, h1]
  · simp [Fin.modNat, h2]

/-- The labels of a sum with a unit label, in the enumeration order. -/
theorem labels_sum_unit [Enum α] :
    Enum.labels (α ⊕ Unit) = (Enum.labels α).map Sum.inl ++ [Sum.inr ()] := by
  rw [labels_sum, labels_unit]; rfl

/-- A sum over a type is the sum over its labels. -/
theorem sum_eq_labels {M : Type*} [AddCommMonoid M] [Fintype α] [DecidableEq α] [Enum α]
    (f : α → M) : ∑ x, f x = ((Enum.labels α).map f).sum := by
  rw [← List.sum_toFinset _ Enum.labels_nodup]
  congr 1
  ext x
  simp [Enum.mem_labels x]

theorem labels_eq_map [Enum α] :
    Enum.labels α = (List.finRange (Enum.card α)).map Enum.equiv.symm := rfl

theorem take_map_finRange {n : ℕ} (g : Fin n → ℕ) (i : ℕ) (hi : i ≤ n) :
    ((List.finRange n).map g).take i = (List.finRange i).map fun j => g (Fin.castLE hi j) := by
  apply List.ext_getElem
  · simp; omega
  · intro m h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_finRange]
    rfl

theorem getD_map_finRange {n : ℕ} (g : Fin n → ℕ) (j : Fin n) :
    ((List.finRange n).map g).getD j 0 = g j := by
  simp [List.getD_eq_getElem?_getD]

/-- The left ends are the prefix sums of the lengths in the enumeration order. -/
theorem ivLeft_eq_take {X : Type*} {n : ℕ} (e : X ≃ Fin n) (d : X → ℕ) (i : Fin n) :
    ivLeft e d i = (((List.finRange n).map fun j => d (e.symm j)).take i).sum := by
  rw [take_map_finRange _ _ i.2.le]
  unfold ivLeft
  rw [Fin.sum_univ_def]

/-- **The interval search finds the label of `ivLabel`.** -/
theorem ivLabel_eq_of {X : Type*} [Fintype X] [DecidableEq X] {n Q : ℕ} (e : X ≃ Fin n)
    (d : X → ℕ) (hd : ∑ x, d x = Q) (t : Fin Q) (k : ℕ) (hk : k < n)
    (h1 : ivLeft e d ⟨k, hk⟩ ≤ t) (h2 : (t : ℕ) < ivLeft e d ⟨k, hk⟩ + d (e.symm ⟨k, hk⟩)) :
    ivLabel e d hd t = e.symm ⟨k, hk⟩ := by
  have hp : ivEquiv e d hd ⟨⟨k, hk⟩, ⟨t - ivLeft e d ⟨k, hk⟩, by omega⟩⟩ = t := by
    apply Fin.ext
    rw [ivEquiv_val]
    simp only
    omega
  unfold ivLabel
  rw [← hp, Equiv.symm_apply_apply]

end Order


/-! ### The record words -/

section Words

variable {X Tg : Type*} [Fintype X] [DecidableEq X] [Enum X] [CEnum X]

/-- **The counted first word of a record lookup** at the offset `t`: the sum of the lengths, the
interval search, the label, its phase residue, the record, its code and the code of the label. -/
def wordR₁C (K₁ K₂ Q B : ℕ) [NeZero B] (codeC : Tg → Cnt (Fin K₁ → ZMod 2)) (ls : List ℕ)
    (phC : X → Cnt ℕ) (lg : X → Tg) (t : Fin Q) : Cnt (Fin (K₁ + K₂) → ZMod 2) :=
  let tot := sumNC ls 0
  if tot.val = Q then
    let sc := scanC t ls 0 0
    if hj : sc.val.1 < Enum.card X then
      let x : X := Enum.equiv.symm ⟨sc.val.1, hj⟩
      let ph := phC x
      let rc : RecT Q B := (Fin.ofNat (Q + 1) sc.val.2, Fin.ofNat (Q + 1) (ls.getD sc.val.1 0),
        Fin.ofNat B ph.val)
      let cd := codeC (lg x)
      ⟨Fin.append cd.val (recCode K₂ Q B rc),
        tot.cost + cN tot.val Q + sc.cost + CEnum.dcost X sc.val.1 + ph.cost +
          cN sc.val.2 (Q + 1) + cN (ls.getD sc.val.1 0) (Q + 1) + cN ph.val B +
          enumCodeCost (RecT Q B) K₂ rc + cd.cost⟩
    else ⟨0, tot.cost + cN tot.val Q + sc.cost⟩
  else ⟨0, tot.cost + cN tot.val Q⟩

/-- **The counted second word of a record lookup** for the label word `lb`: the label, its number,
the left end, its phase residue, the record and its code. -/
def wordR₂C (K₁ K₂ Q B : ℕ) [NeZero B] (decC : (Fin K₁ → ZMod 2) → Cnt X) (ls : List ℕ)
    (phC : X → Cnt ℕ) (lb : Fin K₁ → ZMod 2) : Cnt (Fin (K₁ + K₂) → ZMod 2) :=
  let x := decC lb
  let j : ℕ := Enum.equiv x.val
  let S := sumNC (ls.take j) 0
  let ph := phC x.val
  let rc : RecT Q B := (Fin.ofNat (Q + 1) S.val, Fin.ofNat (Q + 1) (ls.getD j 0), Fin.ofNat B ph.val)
  ⟨Fin.append 0 (recCode K₂ Q B rc),
    x.cost + CEnum.ecost x.val + S.cost + ph.cost + cN S.val (Q + 1) + cN (ls.getD j 0) (Q + 1) +
      cN ph.val B + enumCodeCost (RecT Q B) K₂ rc⟩

theorem labels_map_len (r : Recs X) :
    (Enum.labels X).map r.len =
      (List.finRange (Enum.card X)).map fun j => r.len (Enum.equiv.symm j) := by
  rw [labels_eq_map, List.map_map]; rfl

/-- **The counted first word is the first word of the records.** -/
theorem wordR₁C_val (K₁ K₂ Q B : ℕ) [NeZero B] {code : Tg → Fin K₁ → ZMod 2}
    {codeC : Tg → Cnt (Fin K₁ → ZMod 2)} (hcode : ∀ g, (codeC g).val = code g) (r : Recs X)
    {phC : X → Cnt ℕ} (hph : ∀ x, (phC x).val = r.ph x) (lg : X → Tg) (t : Fin Q) :
    (wordR₁C K₁ K₂ Q B codeC ((Enum.labels X).map r.len) phC lg t).val =
      wordR₁ K₁ K₂ Q B code r lg t := by
  have hs : (sumNC ((Enum.labels X).map r.len) 0).val = ∑ x, r.len x := by
    rw [sumNC_val, zero_add, sum_eq_labels]
  unfold wordR₁C wordR₁
  by_cases h : ∑ x, r.len x = Q
  · rw [dite_eq_left h]
    simp only [hs, h, ite_true]
    set ls := (Enum.labels X).map r.len with hls
    have hlsum : ls.sum = Q := by rw [hls, ← sum_eq_labels]; exact h
    have hlen : ls.length = Enum.card X := by simp [hls, labels_eq_map]
    obtain ⟨k, hk, hv, hk1, hk2⟩ := scanC_spec t ls 0 0 (Nat.zero_le _)
      (by rw [zero_add, hlsum]; exact t.2)
    have hkn : k < Enum.card X := hlen ▸ hk
    have hj : (scanC t ls 0 0).val.1 < Enum.card X := by rw [hv]; simpa using hkn
    rw [dite_eq_left hj]
    have hv1 : (scanC t ls 0 0).val.1 = k := by rw [hv]; simp
    have hv2 : (scanC t ls 0 0).val.2 = (ls.take k).sum := by rw [hv]; simp
    have hls' : ls = (List.finRange (Enum.card X)).map fun j => r.len (Enum.equiv.symm j) := by
      rw [hls, labels_map_len]
    have hleft : ivLeft Enum.equiv r.len ⟨k, hkn⟩ = (ls.take k).sum := by
      rw [ivLeft_eq_take, ← hls']
    have hd : ls.getD k 0 = r.len (Enum.equiv.symm ⟨k, hkn⟩) := by
      rw [hls']; exact getD_map_finRange _ ⟨k, hkn⟩
    have hlab : ivLabel Enum.equiv r.len h t = Enum.equiv.symm ⟨k, hkn⟩ := by
      refine ivLabel_eq_of Enum.equiv r.len h t k hkn ?_ ?_
      · rw [hleft]; simpa using hk1
      · rw [hleft, ← hd]; simpa using hk2
    have hx : (Enum.equiv.symm ⟨(scanC t ls 0 0).val.1, hj⟩ : X) = Enum.equiv.symm ⟨k, hkn⟩ := by
      congr 1; exact Fin.ext hv1
    simp only
    rw [hx, hcode, hph, hlab]
    congr 2
    simp only [recOfR, Equiv.apply_symm_apply, hleft, hv2, hv1, hd]
  · rw [dite_eq_right h]
    simp only [hs, h, ite_false]

/-- **The counted second word is the second word of the records.** -/
theorem wordR₂C_val (K₁ K₂ Q B : ℕ) [NeZero B] {dec : (Fin K₁ → ZMod 2) → X}
    {decC : (Fin K₁ → ZMod 2) → Cnt X} (hdec : ∀ w, (decC w).val = dec w) (r : Recs X)
    {phC : X → Cnt ℕ} (hph : ∀ x, (phC x).val = r.ph x) (lb : Fin K₁ → ZMod 2) :
    (wordR₂C K₁ K₂ Q B decC ((Enum.labels X).map r.len) phC lb).val =
      wordR₂ K₁ K₂ Q B dec r lb := by
  unfold wordR₂C wordR₂
  simp only [hdec, hph, sumNC_val, zero_add]
  congr 2
  have hls' : (Enum.labels X).map r.len =
      (List.finRange (Enum.card X)).map fun j => r.len (Enum.equiv.symm j) := labels_map_len r
  simp only [recOfR, hls', ivLeft_eq_take, getD_map_finRange, Equiv.symm_apply_apply]

end Words

end Exec

end LinearQuerySynthesis
