import LinearQuerySynthesis.Consistency.LinGeneric
import LinearQuerySynthesis.Refined.LinBlk
import LinearQuerySynthesis.Elem.PrSub
import LinearQuerySynthesis.Consistency.LinDecL
import LinearQuerySynthesis.Elem.DenseMain
import LinearQuerySynthesis.Consistency.AddressBuffer
import LinearQuerySynthesis.Consistency.LinPhLCore

/-! # Corollary D.2 with a linear number of wires: the gadgets -/

/-!
The theorems below are assembled across `LinGeneric.lean`, `LinDecL.lean`, `LinPhLCore.lean`, `LinDgL.lean`, and `LinCorL.lean`.

Route (no new reversible compiler, no in-place arithmetic, no reversible division):
every gadget of `Elem/Dense*.lean` is recompiled with the existing word-input compiler of
`Refined/LinAct.lean` from a let-program WITHOUT multiplications (`Consistency.LinGeneric`:
`lin_gadget_width`), so that Bennett's one-wire-per-gate costs `O(K₂)` wires per gadget:

* the binary numbers are read as input WORDS (no `binExp`, no per-bit padding);
* `[c] · x` becomes the selection `LE.sel`;
* the division by `(2^q + 1) 2^b` of the mixed-radix record code becomes two shifts, one
  subtraction and two comparisons (`div_two_pow_succ`; program `subLProg` below, checked
  exhaustively, range included, at four parameter sets by `#guard`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC Refined LX

open _root_.LinearQuerySynthesis.Dense Exec

/-! ### The offset update on the mixed-radix record, without multiplications -/

/-- **The offset update program with word inputs and no multiplication.** Input word `0` is the
number `R` of the `K`-bit record word, input word `1` the offset `O` (`q` bits). With
`N = (2^q + 1)² 2^b` the number of codes: variable `2` is `[R < N]`, `3` is `x = ⌊R / 2^b⌋`,
`4` is `a = ⌊x / 2^q⌋`, `5` is `a 2^q`, `6` is `c = x mod 2^q`, `7` is `[c < a]`, `8` is
`[c + 2^q + 1 < a]`, `9` is `⌊x / (2^q + 1)⌋` (`div_two_pow_succ`), `10` the default `l₀`, `11` the
left end `L` (`9` for a code word, `l₀` otherwise) and `12` the new offset `O - L + 2^q` (forward)
or `O + L` (inverse). It replaces `Elem.subProg` (`Elem/DenseSub.lean`), whose `divE` multiplies. -/
def subLProg (K q b N l₀ : ℕ) (fwd : Bool) : List LE :=
  [.e (.sub (.cst 0) (.sar (.sub (.var 0) (.cst (N : ℤ))) K)),
    .e (.sar (.var 0) b),
    .e (.sar (.var 3) q),
    .shl 4 q,
    .e (.sub (.var 3) (.var 5)),
    .e (.sub (.cst 0) (.sar (.sub (.var 6) (.var 4)) K)),
    .e (.sub (.cst 0) (.sar (.sub (.add (.var 6) (.cst ((2 ^ q + 1 : ℕ) : ℤ))) (.var 4)) K)),
    .e (.sub (.sub (.var 4) (.var 7)) (.var 8)),
    .e (.cst (l₀ : ℤ)),
    .sel 2 9 10,
    .e (if fwd then .add (.sub (.var 1) (.var 11)) (.cst ((2 ^ q : ℕ) : ℤ))
      else .add (.var 1) (.var 11))]

/-!  #### standalone check of `subLProg_spec`: a Boolean form of `LLetsIn`, proved equal, evaluated exhaustively -/

/-- `InRange W x` as a Boolean. -/
def inRB (W : ℕ) (x : ℤ) : Bool := decide (-2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1))

/-- `WExp.AllIn` as a Boolean. -/
def wAllInB (W : ℕ) (v : ℕ → ℤ) : WExp → Bool
  | .var t => inRB W (v t)
  | .cst c => inRB W c
  | .add a b => wAllInB W v a && wAllInB W v b && inRB W (a.eval v + b.eval v)
  | .sub a b => wAllInB W v a && wAllInB W v b && inRB W (a.eval v - b.eval v)
  | .mul a b => wAllInB W v a && wAllInB W v b && inRB W (a.eval v * b.eval v)
  | .sar a c => wAllInB W v a && inRB W (a.eval v / 2 ^ c)

/-- `LE.AllIn` as a Boolean. -/
def leAllInB (W : ℕ) (v : ℕ → ℤ) : LE → Bool
  | .e x => wAllInB W v x
  | .sel c i j => inRB W (if v c % 2 = 1 then v i else v j)
  | .shl i s => inRB W (v i * 2 ^ s)

/-- `LLetsIn` as a Boolean. -/
def lletsInB (W : ℕ) : List LE → (ℕ → ℤ) → ℕ → Bool
  | [], _, _ => true
  | x :: xs, v, t => leAllInB W v x && lletsInB W xs (Function.update v t (x.eval v)) (t + 1)

theorem inRB_iff (W : ℕ) (x : ℤ) : inRB W x = true ↔ InRange W x := by
  simp [inRB, InRange]

theorem wAllInB_iff (W : ℕ) (v : ℕ → ℤ) : ∀ e : WExp, wAllInB W v e = true ↔ e.AllIn W v
  | .var _ => inRB_iff _ _
  | .cst _ => inRB_iff _ _
  | .add a b => by
    simp only [wAllInB, WExp.AllIn, Bool.and_eq_true, wAllInB_iff W v a, wAllInB_iff W v b,
      inRB_iff, and_assoc]
  | .sub a b => by
    simp only [wAllInB, WExp.AllIn, Bool.and_eq_true, wAllInB_iff W v a, wAllInB_iff W v b,
      inRB_iff, and_assoc]
  | .mul a b => by
    simp only [wAllInB, WExp.AllIn, Bool.and_eq_true, wAllInB_iff W v a, wAllInB_iff W v b,
      inRB_iff, and_assoc]
  | .sar a _ => by
    simp only [wAllInB, WExp.AllIn, Bool.and_eq_true, wAllInB_iff W v a, inRB_iff]

theorem leAllInB_iff (W : ℕ) (v : ℕ → ℤ) : ∀ x : LE, leAllInB W v x = true ↔ x.AllIn W v
  | .e x => wAllInB_iff W v x
  | .sel _ _ _ => inRB_iff _ _
  | .shl _ _ => inRB_iff _ _

/-- **The Boolean form is exactly `LLetsIn`.** -/
theorem lletsInB_iff (W : ℕ) : ∀ (xs : List LE) (v : ℕ → ℤ) (t : ℕ),
    lletsInB W xs v t = true ↔ LLetsIn W xs v t
  | [], _, _ => by simp [lletsInB, LLetsIn]
  | x :: xs, v, t => by
    simp only [lletsInB, LLetsIn, Bool.and_eq_true, leAllInB_iff, lletsInB_iff W xs]

/-- **Exhaustive check of the whole conclusion of `subLProg_spec`** at fixed `K, q, b, l₀`: for
every record number `R < 2^K`, every offset `O < 2^q` and both directions, the program is in range
on `(K + 3)`-bit words (`lletsInB`, equal to `LLetsIn`), variable `11` is the left end and variable
`12` the new offset. -/
def subLChk (K q b l₀ : ℕ) : Bool :=
  let N := (2 ^ q + 1) ^ 2 * 2 ^ b
  (List.range (2 ^ K)).all fun R => (List.range (2 ^ q)).all fun O =>
    [true, false].all fun fwd =>
      let v : ℕ → ℤ := fun i => if i = 0 then (R : ℤ) else if i = 1 then (O : ℤ) else 0
      let L : ℤ := ((if R < N then R / ((2 ^ q + 1) * 2 ^ b) else l₀ : ℕ) : ℤ)
      lletsInB (K + 3) (subLProg K q b N l₀ fwd) v 2 &&
        lletsEval (subLProg K q b N l₀ fwd) v 2 11 == L &&
        lletsEval (subLProg K q b N l₀ fwd) v 2 12 ==
          (if fwd then (O : ℤ) - L + 2 ^ q else (O : ℤ) + L)

-- `N ≤ 2^K` and `l₀ ≤ 2^q` hold at each: 50 ≤ 64, 100 ≤ 128, 324 ≤ 512, 578 ≤ 1024.
#guard subLChk 6 2 1 3
#guard subLChk 7 2 2 4
#guard subLChk 9 3 2 5
#guard subLChk 10 4 1 0

theorem subLProg_mulFree (K q b N l₀ : ℕ) (fwd : Bool) :
    ∀ x ∈ subLProg K q b N l₀ fwd, x.MulFree := by
  intro x hx
  simp only [subLProg, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (cases fwd <;> simp [LE.MulFree, WExp.MulFree])

/-- The gates charged to the program: at most `80 (K + 3)`, so at most `2 + 80 (K + 3)` work
wires. -/
theorem lletsCost_subLProg_le (K q b N l₀ : ℕ) (fwd : Bool) :
    lletsCost (K + 3) (subLProg K q b N l₀ fwd) ≤ 80 * (K + 3) := by
  cases fwd <;> simp only [lletsCost, subLProg, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, LE.cost, wcostE, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-! ### The prefix and the suffix of the program -/

/-- **The prefix of `subLProg`** (variables `2, …, 9`): the code test `[R < N]` and the division
of the record number by `(2^q + 1) 2^b` without a divider. -/
def subLPre (K q b N : ℕ) : List LE :=
  [.e (.sub (.cst 0) (.sar (.sub (.var 0) (.cst (N : ℤ))) K)),
    .e (.sar (.var 0) b),
    .e (.sar (.var 3) q),
    .shl 4 q,
    .e (.sub (.var 3) (.var 5)),
    .e (.sub (.cst 0) (.sar (.sub (.var 6) (.var 4)) K)),
    .e (.sub (.cst 0) (.sar (.sub (.add (.var 6) (.cst ((2 ^ q + 1 : ℕ) : ℤ))) (.var 4)) K)),
    .e (.sub (.sub (.var 4) (.var 7)) (.var 8))]

/-- The suffix of `subLProg` (variables `10, 11, 12`): the default, the left end, the new
offset. -/
def subLSuf (q l₀ : ℕ) (fwd : Bool) : List LE :=
  [.e (.cst (l₀ : ℤ)),
    .sel 2 9 10,
    .e (if fwd then .add (.sub (.var 1) (.var 11)) (.cst ((2 ^ q : ℕ) : ℤ))
      else .add (.var 1) (.var 11))]

theorem subLProg_eq (K q b N l₀ : ℕ) (fwd : Bool) :
    subLProg K q b N l₀ fwd = subLPre K q b N ++ subLSuf q l₀ fwd := rfl

theorem subLPre_length (K q b N : ℕ) : (subLPre K q b N).length = 8 := rfl

theorem subLPre_ok (K q b N : ℕ) : LLetsOK (subLPre K q b N) 2 := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_nil _))))))))
  all_goals simp only [LE.VarsLt, WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem subLSuf_ok (q l₀ : ℕ) (fwd : Bool) : LLetsOK (subLSuf q l₀ fwd) 10 := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_nil _)))
  · trivial
  · simp only [LE.VarsLt]; omega
  · cases fwd <;> simp only [LE.VarsLt, WExp.VarsLt, and_true, Bool.false_eq_true, ite_false,
      ite_true] <;> omega

/-- **The offset update program reads only earlier variables.** -/
theorem subLProg_ok (K q b N l₀ : ℕ) (fwd : Bool) : LLetsOK (subLProg K q b N l₀ fwd) 2 := by
  rw [subLProg_eq]
  refine LLetsOK_append (subLPre_ok K q b N) ?_
  rw [subLPre_length]
  exact subLSuf_ok q l₀ fwd

/-- `InRange (K + 3)` in the form used below. -/
theorem inRange_K3 (K : ℕ) {x : ℤ} : InRange (K + 3) x ↔ -(4 * 2 ^ K) ≤ x ∧ x < 4 * 2 ^ K := by
  have : (2 : ℤ) ^ (K + 3 - 1) = 4 * 2 ^ K := by
    rw [show K + 3 - 1 = K + 2 by omega, pow_add]; ring
  rw [InRange, this]

/-- The record codes fit: `2^q + 2^q + 1 < 2^K`. -/
theorem subL_qK {K q b N : ℕ} (hN : N = (2 ^ q + 1) ^ 2 * 2 ^ b) (hNK : N ≤ 2 ^ K) :
    (2 : ℤ) ^ q + 2 ^ q + 1 < 2 ^ K := by
  have hNq : (2 ^ q + 1) ^ 2 ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h1 : ((2 : ℤ) ^ q + 1) ^ 2 ≤ N := by exact_mod_cast hNq
  have h2 : (N : ℤ) ≤ 2 ^ K := by exact_mod_cast hNK
  have pq : (1 : ℤ) ≤ 2 ^ q := by exact_mod_cast Nat.one_le_two_pow
  nlinarith

/-- Auxiliary specification `subLPre_spec`. -/
theorem subLPre_spec {K q b N R : ℕ} (hN : N = (2 ^ q + 1) ^ 2 * 2 ^ b) (hNK : N ≤ 2 ^ K)
    (hR : R < 2 ^ K) {v : ℕ → ℤ} (h0 : v 0 = R) :
    LLetsIn (K + 3) (subLPre K q b N) v 2 ∧
      lletsEval (subLPre K q b N) v 2 2 = (if R < N then 1 else 0) ∧
      lletsEval (subLPre K q b N) v 2 3 = ((R / 2 ^ b : ℕ) : ℤ) ∧
      lletsEval (subLPre K q b N) v 2 4 = ((R / 2 ^ b / 2 ^ q : ℕ) : ℤ) ∧
      lletsEval (subLPre K q b N) v 2 6 = ((R / 2 ^ b % 2 ^ q : ℕ) : ℤ) ∧
      0 ≤ lletsEval (subLPre K q b N) v 2 9 ∧
      lletsEval (subLPre K q b N) v 2 9 ≤ ((R / 2 ^ b : ℕ) : ℤ) ∧
      (R < N → lletsEval (subLPre K q b N) v 2 9 = ((R / 2 ^ b / (2 ^ q + 1) : ℕ) : ℤ)) := by
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (subLPre K q b N) v 2 = F := ⟨_, rfl⟩
  have hok := subLPre_ok K q b N
  have hfix : ∀ j (hj : j < 8), F (2 + j) =
      ((subLPre K q b N)[j]'(by rw [subLPre_length]; exact hj)).eval F :=
    fun j hj => by rw [← hF]; exact lletsEval_fix _ _ _ hok j _
  obtain ⟨x, hx⟩ : ∃ x, R / 2 ^ b = x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, x / 2 ^ q = a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, x % 2 ^ q = c := ⟨_, rfl⟩
  rw [hF, hx, ha, hc]
  -- facts on the naturals, then on the integers
  have hxR : x ≤ R := hx ▸ Nat.div_le_self _ _
  have hax : a ≤ x := ha ▸ Nat.div_le_self _ _
  have hcq : c < 2 ^ q := hc ▸ Nat.mod_lt _ (by positivity)
  have hxe : c + 2 ^ q * a = x := by rw [← hc, ← ha]; exact Nat.mod_add_div x (2 ^ q)
  have pK : (0 : ℤ) < 2 ^ K := by positivity
  have pq : (1 : ℤ) ≤ 2 ^ q := by exact_mod_cast Nat.one_le_two_pow
  have Rz : (R : ℤ) < 2 ^ K := by exact_mod_cast hR
  have xRz : (x : ℤ) ≤ R := by exact_mod_cast hxR
  have axz : (a : ℤ) ≤ x := by exact_mod_cast hax
  have cqz : (c : ℤ) < 2 ^ q := by exact_mod_cast hcq
  have xez : (c : ℤ) + 2 ^ q * a = x := by exact_mod_cast hxe
  have hNz : (N : ℤ) ≤ 2 ^ K := by exact_mod_cast hNK
  have hqK := subL_qK hN hNK
  have hcomm : (a : ℤ) * 2 ^ q = 2 ^ q * a := mul_comm _ _
  have hpa : (0 : ℤ) ≤ 2 ^ q * a := by positivity
  have hRb : (R : ℤ) / 2 ^ b = x := by rw [← hx]; exact_mod_cast (Int.natCast_div R (2 ^ b)).symm
  have hxq : (x : ℤ) / 2 ^ q = a := by rw [← ha]; exact_mod_cast (Int.natCast_div x (2 ^ q)).symm
  -- the values
  have f0 : F 0 = R := by rw [← hF, lletsEval_lt _ _ _ (by norm_num), h0]
  have hs0 : ((R : ℤ) - N) / 2 ^ K = if R < N then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have f2 : F 2 = if R < N then 1 else 0 := by
    rw [hfix 0 (by omega)]
    show 0 - (F 0 - N) / 2 ^ K = _
    rw [f0, hs0]
    split_ifs <;> simp
  have f3 : F 3 = x := by
    rw [hfix 1 (by omega)]
    show F 0 / 2 ^ b = _
    rw [f0, hRb]
  have f4 : F 4 = a := by
    rw [hfix 2 (by omega)]
    show F 3 / 2 ^ q = _
    rw [f3, hxq]
  have f5 : F 5 = a * 2 ^ q := by
    rw [hfix 3 (by omega)]
    show F 4 * 2 ^ q = _
    rw [f4]
  have f6 : F 6 = c := by
    rw [hfix 4 (by omega)]
    show F 3 - F 5 = _
    rw [f3, f5]
    linarith
  have hs7 : ((c : ℤ) - a) / 2 ^ K = if c < a then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have f7 : F 7 = if c < a then 1 else 0 := by
    rw [hfix 5 (by omega)]
    show 0 - (F 6 - F 4) / 2 ^ K = _
    rw [f6, f4, hs7]
    split_ifs <;> simp
  have hs8 : ((c : ℤ) + (2 ^ q + 1) - a) / 2 ^ K = if c + 2 ^ q + 1 < a then -1 else 0 := by
    split_ifs with h
    · have h' : (c : ℤ) + 2 ^ q + 1 < a := by exact_mod_cast h
      exact ediv_pow_neg_one (by omega) (by omega)
    · have h' : ¬ ((c : ℤ) + 2 ^ q + 1 < a) := by exact_mod_cast h
      exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have f8 : F 8 = if c + 2 ^ q + 1 < a then 1 else 0 := by
    rw [hfix 6 (by omega)]
    show 0 - (F 6 + ((2 ^ q + 1 : ℕ) : ℤ) - F 4) / 2 ^ K = _
    rw [f6, f4, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hs8]
    split_ifs <;> simp
  have f9 : F 9 = a - (if c < a then 1 else 0) - (if c + 2 ^ q + 1 < a then 1 else 0) := by
    rw [hfix 7 (by omega)]
    show F 4 - F 7 - F 8 = _
    rw [f4, f7, f8]
  have f9lo : 0 ≤ F 9 := by
    rw [f9]
    by_cases h1 : c < a <;> by_cases h2 : c + 2 ^ q + 1 < a <;>
      simp only [h1, h2, ite_true, ite_false] <;> omega
  have f9hi : F 9 ≤ x := by
    rw [f9]
    by_cases h1 : c < a <;> by_cases h2 : c + 2 ^ q + 1 < a <;>
      simp only [h1, h2, ite_true, ite_false] <;> omega
  have f9c : R < N → F 9 = ((x / (2 ^ q + 1) : ℕ) : ℤ) := fun h => by
    have hxN : x < (2 ^ q + 1) ^ 2 := by
      rw [← hx, Nat.div_lt_iff_lt_mul (by positivity)]
      rw [hN] at h
      exact h
    have hd := div_two_pow_succ q x hxN
    rw [ha, hc] at hd
    obtain ⟨y, hy⟩ : ∃ y, x / (2 ^ q + 1) = y := ⟨_, rfl⟩
    rw [hy] at hd ⊢
    rw [f9]
    by_cases h1 : c < a <;> by_cases h2 : c + 2 ^ q + 1 < a <;>
      simp only [h1, h2, ite_true, ite_false] at hd ⊢ <;> omega
  refine ⟨?_, f2, f3, f4, f6, f9lo, f9hi, f9c⟩
  -- the ranges
  refine LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
  rw [hF]
  have hj8 : j < 8 := by rwa [subLPre_length] at hj
  interval_cases j
  · simp only [subLPre, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, WExp.eval, inRange_K3,
      f0, hs0]
    split_ifs <;> and_intros <;> omega
  · simp only [subLPre, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, inRange_K3, f0, hRb]
    and_intros <;> omega
  · simp only [subLPre, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, inRange_K3, f3, hxq]
    and_intros <;> omega
  · simp only [subLPre, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, inRange_K3,
      f4]
    and_intros <;> omega
  · simp only [subLPre, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, inRange_K3, f3, f5]
    and_intros <;> omega
  · simp only [subLPre, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, inRange_K3, f6, f4, hs7]
    split_ifs <;> and_intros <;> omega
  · simp only [subLPre, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, inRange_K3, f6, f4, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      hs8]
    split_ifs <;> and_intros <;> omega
  · simp only [subLPre, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, inRange_K3, f4, f7, f8]
    split_ifs <;> and_intros <;> omega

/--
 **The program is in range and computes the left end and the new offset.**
Manuscript: Appendix D.3 (proof of Lemma D.1, "then subtract $\ell_x$
in the $q$-bit $t$ register modulo $Q$"), with the record code of the Lean package
(`Dense.recCode` = `enumCode`, mixed radix `k + B d + (Q + 1) B l`, `Enum.equiv_prod_val`).
Hypotheses: `hN` is the number of codes of `Dense.recCode`; `hNK` is `Dense.recCode`'s
`(Q + 1)² B ≤ 2^{K₂}` (`rec_fits`); `hl₀` is `lFld_le`.
-/
theorem subLProg_spec {K q b N l₀ R O : ℕ} (fwd : Bool) (hN : N = (2 ^ q + 1) ^ 2 * 2 ^ b)
    (hNK : N ≤ 2 ^ K) (hR : R < 2 ^ K) (hO : O < 2 ^ q) (hl₀ : l₀ ≤ 2 ^ q) {v : ℕ → ℤ}
    (h0 : v 0 = R) (h1 : v 1 = O) :
    LLetsIn (K + 3) (subLProg K q b N l₀ fwd) v 2 ∧
      lletsEval (subLProg K q b N l₀ fwd) v 2 11 =
        ((if R < N then R / ((2 ^ q + 1) * 2 ^ b) else l₀ : ℕ) : ℤ) ∧
      lletsEval (subLProg K q b N l₀ fwd) v 2 12 =
        (if fwd then (O : ℤ) - ((if R < N then R / ((2 ^ q + 1) * 2 ^ b) else l₀ : ℕ) : ℤ) + 2 ^ q
          else (O : ℤ) + ((if R < N then R / ((2 ^ q + 1) * 2 ^ b) else l₀ : ℕ) : ℤ)) := by
  obtain ⟨hpre, p2, -, -, -, -, -, p9c⟩ := subLPre_spec (q := q) hN hNK hR h0
  obtain ⟨G, hG⟩ : ∃ G, lletsEval (subLPre K q b N) v 2 = G := ⟨_, rfl⟩
  rw [hG] at p2 p9c
  have happ : lletsEval (subLProg K q b N l₀ fwd) v 2 = lletsEval (subLSuf q l₀ fwd) G 10 := by
    rw [subLProg_eq, lletsEval_append, hG, subLPre_length]
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (subLSuf q l₀ fwd) G 10 = F := ⟨_, rfl⟩
  have hok := subLSuf_ok q l₀ fwd
  have hlen : (subLSuf q l₀ fwd).length = 3 := rfl
  have hfix : ∀ j (hj : j < 3), F (10 + j) =
      ((subLSuf q l₀ fwd)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => by rw [← hF]; exact lletsEval_fix _ _ _ hok j _
  have hlt : ∀ u < 10, F u = G u := fun u hu => by rw [← hF]; exact lletsEval_lt _ _ _ hu
  have g1 : G 1 = O := by rw [← hG, lletsEval_lt _ _ _ (by norm_num), h1]
  -- the left end
  obtain ⟨L, hL⟩ : ∃ L, (if R < N then R / ((2 ^ q + 1) * 2 ^ b) else l₀) = L := ⟨_, rfl⟩
  rw [hL]
  have hLq : L ≤ 2 ^ q := by
    rw [← hL]
    split_ifs with h
    · have : R / ((2 ^ q + 1) * 2 ^ b) < 2 ^ q + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc R < N := h
          _ = (2 ^ q + 1) * ((2 ^ q + 1) * 2 ^ b) := by rw [hN]; ring
      omega
    · exact hl₀
  have pK : (0 : ℤ) < 2 ^ K := by positivity
  have hqK := subL_qK hN hNK
  have hLz : (L : ℤ) ≤ 2 ^ q := by exact_mod_cast hLq
  have hOz : (O : ℤ) < 2 ^ q := by exact_mod_cast hO
  have hl₀z : (l₀ : ℤ) ≤ 2 ^ q := by exact_mod_cast hl₀
  have e1 : F 1 = O := by rw [hlt 1 (by norm_num), g1]
  have e10 : F 10 = l₀ := by
    rw [hfix 0 (by omega)]
    rfl
  have e11' : F 11 = if F 2 % 2 = 1 then F 9 else F 10 := by
    rw [hfix 1 (by omega)]
    rfl
  have e11 : F 11 = L := by
    rw [e11', hlt 2 (by norm_num), hlt 9 (by norm_num), e10, p2, ← hL]
    by_cases h : R < N
    · rw [p9c h, Nat.div_div_eq_div_mul, mul_comm (2 ^ b)]
      simp [h]
    · simp [h]
  have e12 : F 12 = if fwd then F 1 - F 11 + ((2 ^ q : ℕ) : ℤ) else F 1 + F 11 := by
    rw [hfix 2 (by omega)]
    cases fwd <;> rfl
  refine ⟨?_, by rw [happ, hF, e11], ?_⟩
  · rw [subLProg_eq]
    refine LLetsIn_append (K + 3) _ _ v 2 hpre ?_
    rw [hG, subLPre_length]
    refine LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
    rw [hF]
    have hj3 : j < 3 := by rwa [hlen] at hj
    interval_cases j
    · simp only [subLSuf, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, inRange_K3]
      and_intros <;> omega
    · simp only [subLSuf, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn]
      rw [← e11', e11, inRange_K3]
      and_intros <;> omega
    · cases fwd <;> simp only [subLSuf, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn,
        WExp.AllIn, WExp.eval, inRange_K3, e1, e11, Nat.cast_pow, Nat.cast_ofNat,
        Bool.false_eq_true, ite_false, ite_true] <;> and_intros <;> omega
  · rw [happ, hF, e12, e1, e11]
    cases fwd <;> simp

/-! ### Label-exchange gadget recompiled under `lin_gadget_width`

`Elem.decC` (the label exchange; `2 + 6 (K₁ + 4)² (6 K₁ + 13)` work wires) is recompiled as
`Elem.decLC` (`Consistency.LinDecL`): the word-input compiler `lwordPermRC` on the multiplication-free
program `ldecProg`. Its ancilla type IS the generic pool `LPool` of that program
(`decLA_eq_pool`), so `lin_gadget_width` bounds it linearly (`card_decLA_generic`); `decLG_impl`
has the same `Impl` statement as `Elem.decG_impl`. -/

theorem ldecProg_mulFree (K D : ℕ) : ∀ x ∈ ldecProg K D, x.MulFree := by
  intro x hx
  simp only [ldecProg, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [LE.MulFree, WExp.MulFree]

theorem lletsSize_ldecProg (K D : ℕ) : lletsSize (ldecProg K D) = 7 := by
  simp [lletsSize, ldecProg, LE.size, WExp.size]

/-- **The ancillas of the linear label exchange are the generic pool of its program.** -/
theorem decLA_eq_pool (K D : ℕ) :
    LBsA K = LPool (K + 2) K 2 (2 + lletsCost (K + 2) (ldecProg K D)) := by
  rw [lletsCost_ldecProg]; rfl

/-- **The generic width theorem applied to the label exchange**: `44 K + 90` ancillas. -/
theorem card_decLA_generic (K D : ℕ) : Fintype.card (LBsA K) ≤ 44 * K + 90 := by
  have h := lin_gadget_width (Wd := K + 2) (K := K) (by omega) 2 (ldecProg K D)
    (ldecProg_mulFree K D)
  rw [lletsSize_ldecProg] at h
  calc Fintype.card (LBsA K)
      = Fintype.card (LPool (K + 2) K 2 (2 + lletsCost (K + 2) (ldecProg K D))) :=
        Fintype.card_congr (Equiv.cast (decLA_eq_pool K D))
    _ ≤ 2 * (K + 2) + 2 + 6 * (K + 2) * 7 := h
    _ = 44 * K + 90 := by ring

/-! ### Preparation gates for general parameters

Shared by Corollary D.2 and the linear-ancilla route for the equal-register construction.

The register of Corollary D.2 is the preparation register `Elem.pEnc` of `Elem/PrReg.lean` at the
parameters `ppD D e` (definitionally: `ppD_reg` below), so each linear gate is built ONCE for
general parameters `pp : PPar`. The mask flip and both exchanges already exist in this form
(`Refined.LHh.lpXor_impl`, `Refined.LHh.lpHh_impl`, `Refined.LX.lpDecR_impl`, `Refined/LinMix.lean`). -/

/-! ### The linear offset subtraction -/

section SubL

variable (pp : PPar)

/-- The number of record codes, `(2^q + 1)² 2^{bB}`. -/
abbrev pN : ℕ := (2 ^ pp.q + 1) ^ 2 * 2 ^ pp.bB

/-- The number of work wires of the linear offset subtraction: `2 + 80 (K₂ + 3)`. -/
def pSubLG : ℕ := 2 + 80 * (pp.K₂ + 3)

theorem pSubLG_pos : 0 < pSubLG pp := by unfold pSubLG; omega

/-- **The ancillas of the linear offset subtraction**: the generic pool of the two-word program
(copy, padding and work wires) and `K₂ - q` filler wires completing the offset word. -/
abbrev PSubLA : Type := LPool (pp.K₂ + 3) pp.K₂ 2 (pSubLG pp) ⊕ Fin (pp.K₂ - pp.q)

/-- The outputs: the record bits (bits of variable `0`), the low `q` bits of the new offset
(variable `12`), and for the fillers the bits `≥ q` of variable `1`. -/
def pSubLO (j : Fin (2 * pp.K₂)) : ℕ × ℕ :=
  if (j : ℕ) < pp.K₂ then (0, (j : ℕ))
  else if (j : ℕ) < pp.K₂ + pp.q then (12, (j : ℕ) - pp.K₂)
  else (1, (j : ℕ) - pp.K₂)

variable (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P]
variable (pa : PSubLA pp ↪ P)

/-- The data wires: the record part of the record word, the offset, the fillers. -/
def pSubLInF (j : Fin (2 * pp.K₂)) : PW WT pp ⊕ P :=
  if h : (j : ℕ) < pp.K₂ then
    Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (pp.Kh + pp.b) ⟨j, h⟩)))))
  else if h' : (j : ℕ) < pp.K₂ + pp.q then Sum.inl (Sum.inr (Sum.inl ⟨j - pp.K₂, by omega⟩))
  else Sum.inr (pa (Sum.inr ⟨j - pp.K₂ - pp.q, by have := j.2; omega⟩))

omit [Fintype WT] [DecidableEq WT] [Fintype P] [DecidableEq P] in
theorem pSubLInF_inj : Function.Injective (pSubLInF pp WT pa) := by
  intro j j' h
  have := j.2
  have := j'.2
  unfold pSubLInF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The data wires. -/
def pSubLIn : Fin (2 * pp.K₂) ↪ PW WT pp ⊕ P := ⟨pSubLInF pp WT pa, pSubLInF_inj pp WT pa⟩

/-- The copy wires. -/
def pSubLOut : Fin (2 * pp.K₂) ↪ PW WT pp ⊕ P :=
  ⟨fun j => Sum.inr (pa (Sum.inl (Sum.inl j))), fun a b h => by simpa using h⟩

/-- **The linear offset subtraction circuit**: the permutation circuit of `subLProg` on two
words. -/
noncomputable def pSubLRC : RCirc (PW WT pp ⊕ P) :=
  lwordPermRC (pp.K₂ + 3) pp.K₂ (pSubLIn pp WT pa) (pSubLOut pp WT pa)
    (fun p => Sum.inr (pa (Sum.inl (Sum.inr (Sum.inl p)))))
    (fun g => Sum.inr (pa (Sum.inl (Sum.inr (Sum.inr g)))))
    (Sum.inr (pa (Sum.inl (Sum.inr (Sum.inr ⟨0, pSubLG_pos pp⟩)))))
    (subLProg pp.K₂ pp.q pp.bB (pN pp) (pl₀ pp) true)
    (subLProg pp.K₂ pp.q pp.bB (pN pp) (pl₀ pp) false)
    (pSubLO pp) (pSubLO pp)

/-- The linear offset subtraction in elementary gates. -/
noncomputable def pSubLC : ECirc (PW WT pp ⊕ P) := RCirc.lower (pSubLRC pp WT pa)

variable {pp WT}

omit [Fintype WT] [DecidableEq WT] [Fintype P] [DecidableEq P] in
theorem pSubLIn_lo {j : Fin (2 * pp.K₂)} (h : (j : ℕ) < pp.K₂) :
    pSubLIn pp WT pa j =
      Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (pp.Kh + pp.b) ⟨j, h⟩))))) := by
  show pSubLInF pp WT pa j = _
  rw [pSubLInF, dite_eq_left h]

omit [Fintype WT] [DecidableEq WT] [Fintype P] [DecidableEq P] in
theorem pSubLIn_mid {j : Fin (2 * pp.K₂)} (h1 : ¬ (j : ℕ) < pp.K₂)
    (h2 : (j : ℕ) < pp.K₂ + pp.q) :
    pSubLIn pp WT pa j = Sum.inl (Sum.inr (Sum.inl ⟨j - pp.K₂, by omega⟩)) := by
  show pSubLInF pp WT pa j = _
  rw [pSubLInF, dite_eq_right h1, dite_eq_left h2]

omit [Fintype WT] [DecidableEq WT] [Fintype P] [DecidableEq P] in
theorem pSubLIn_hi {j : Fin (2 * pp.K₂)} (h2 : ¬ (j : ℕ) < pp.K₂ + pp.q) :
    pSubLIn pp WT pa j = Sum.inr (pa (Sum.inr ⟨j - pp.K₂ - pp.q, by have := j.2; omega⟩)) := by
  show pSubLInF pp WT pa j = _
  rw [pSubLInF, dite_eq_right (show ¬ (j : ℕ) < pp.K₂ by omega), dite_eq_right h2]

omit [Fintype WT] [DecidableEq WT] [Fintype P] [DecidableEq P] in
/-- A data wire is no wire of the generic pool. -/
theorem pSubLIn_ne_pool (j : Fin (2 * pp.K₂)) (a : LPool (pp.K₂ + 3) pp.K₂ 2 (pSubLG pp)) :
    pSubLIn pp WT pa j ≠ Sum.inr (pa (Sum.inl a)) := by
  by_cases hA : (j : ℕ) < pp.K₂
  · rw [pSubLIn_lo pa hA]; simp
  · by_cases hB : (j : ℕ) < pp.K₂ + pp.q
    · rw [pSubLIn_mid pa hA hB]; simp
    · rw [pSubLIn_hi pa hB]; simp

variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

omit [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] [DecidableEq P] in
/-- **The two input words**: the number of the record part and the offset. -/
theorem pSubL_words (hp : pp.OK) (y : PRg Tg pp) :
    wordsZ (fun i => (pEnc NT pp P).enc y (pSubLIn pp WT pa i)) 0 =
        (bitsNat (splitL y.1.2.2.1) : ℤ) ∧
      wordsZ (fun i => (pEnc NT pp P).enc y (pSubLIn pp WT pa i)) 1 = (y.2.1.val : ℤ) := by
  have hqK := hp.qK
  have hO : y.2.1.val < 2 ^ pp.q := y.2.1.2
  have hOK : y.2.1.val < 2 ^ pp.K₂ := lt_of_lt_of_le hO (Nat.pow_le_pow_right (by norm_num) hqK)
  constructor
  · rw [wordsZ, dite_eq_left (show 0 < 2 by norm_num)]
    congr 2
    funext j
    rw [pSubLIn_lo pa (show ((⟨(j : ℕ) + pp.K₂ * 0, _⟩ : Fin (2 * pp.K₂)) : ℕ) < pp.K₂ by simp),
      pg_rec]
    show y.1.2.2.1 _ = y.1.2.2.1 (Fin.castAdd _ j)
    congr 1
  · rw [wordsZ, dite_eq_left (show 1 < 2 by norm_num)]
    have e : (fun j : Fin pp.K₂ => (pEnc NT pp P).enc y
        (pSubLIn pp WT pa ⟨(j : ℕ) + pp.K₂ * 1, flat_lt (show 1 < 2 by norm_num) j.2⟩)) =
        natBits pp.K₂ y.2.1.val := by
      funext j
      apply ZMod.val_injective
      rw [natBits_apply, Nat.mod_eq_of_lt hOK]
      have hj := j.2
      by_cases h : (j : ℕ) < pp.q
      · rw [pSubLIn_mid pa (by simp) (by simp only; omega), pg_off, natBits_apply,
          Nat.mod_eq_of_lt hO]
        simp only [Nat.mul_one, Nat.add_sub_cancel]
      · rw [pSubLIn_hi pa (by simp only; omega), pg_pool, ZMod.val_zero,
          Nat.div_eq_of_lt (lt_of_lt_of_le hO (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [e, bitsNat_natBits hOK]

/-- **The left end of a record word** in the form computed by `subLProg`. -/
theorem pLF_eq_subL (hp : pp.OK) (w : Fin pp.KW → ZMod 2) :
    pLF pp w = if bitsNat (splitL w) < pN pp then
      bitsNat (splitL w) / ((2 ^ pp.q + 1) * 2 ^ pp.bB) else pl₀ pp := by
  have hNeq : (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn = pN pp := by
    simp only [PPar.Qn, PPar.Bn, pN]; ring
  rw [pLF, lFld_eq hp.hrec, hNeq]

omit [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] [DecidableEq P] in
/-- **The linear offset update program computes the bits of an updated register**: of `y'` with
the record and flag of `y` and the offset `O - L mod Q` (forward) or `O + L mod Q` (inverse). -/
theorem pSubLBits (hp : pp.OK) (fwd : Bool) (y y' : PRg Tg pp) (h1 : y'.1 = y.1)
    (hoff : (y'.2.1 : ℕ) = (if fwd then y.2.1.val + pp.Qn - pLF pp y.1.2.2.1
      else y.2.1.val + pLF pp y.1.2.2.1) % pp.Qn) :
    LProgBits (pp.K₂ + 3) (subLProg pp.K₂ pp.q pp.bB (pN pp) (pl₀ pp) fwd) (pSubLO pp)
      (fun i => (pEnc NT pp P).enc y (pSubLIn pp WT pa i))
      (fun i => (pEnc NT pp P).enc y' (pSubLIn pp WT pa i)) := by
  obtain ⟨w0, w1⟩ := pSubL_words (NT := NT) pa hp y
  obtain ⟨R, hR⟩ : ∃ R, bitsNat (splitL y.1.2.2.1) = R := ⟨_, rfl⟩
  rw [hR] at w0
  have hRb : natBits pp.K₂ R = splitL y.1.2.2.1 := by rw [← hR, natBits_bitsNat]
  have hRlt : R < 2 ^ pp.K₂ := hR ▸ bitsNat_lt _
  have hO : y.2.1.val < 2 ^ pp.q := y.2.1.2
  have hNK : pN pp ≤ 2 ^ pp.K₂ := by
    have := hp.hrec
    simp only [PPar.Qn, PPar.Bn] at this
    simp only [pN, sq]
    exact this
  have hLF := pLF_eq_subL hp y.1.2.2.1
  rw [hR] at hLF
  have hL : (if R < pN pp then R / ((2 ^ pp.q + 1) * 2 ^ pp.bB) else pl₀ pp) ≤ pp.Qn := by
    rw [← hLF]; exact lFld_le _
  obtain ⟨hLets, -, h12⟩ := subLProg_spec (K := pp.K₂) (q := pp.q) (b := pp.bB) (N := pN pp)
    (l₀ := pl₀ pp) fwd rfl hNK hRlt hO (lFld_le _) w0 w1
  have hlen : (subLProg pp.K₂ pp.q pp.bB (pN pp) (pl₀ pp) fwd).length = 11 := rfl
  refine ⟨hLets, fun j => ?_⟩
  have hj := j.2
  by_cases hA : (j : ℕ) < pp.K₂
  · have hO' : pSubLO pp j = (0, (j : ℕ)) := by rw [pSubLO, ite_eq_left hA]
    rw [hO', lletsEval_lt _ _ _ (show 0 < 2 by norm_num), w0]
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = ((pEnc NT pp P).enc y' (pSubLIn pp WT pa j)).val
    rw [pSubLIn_lo pa hA, pg_rec, h1]
    have e := natBits_apply pp.K₂ R ⟨j, hA⟩
    rw [hRb, Nat.mod_eq_of_lt hRlt] at e
    exact e.symm
  · by_cases hB : (j : ℕ) < pp.K₂ + pp.q
    · have hO' : pSubLO pp j = (12, (j : ℕ) - pp.K₂) := by rw [pSubLO, ite_eq_right hA, ite_eq_left hB]
      rw [hO', h12]
      have hval : (if fwd then (y.2.1.val : ℤ) - ((if R < pN pp then
          R / ((2 ^ pp.q + 1) * 2 ^ pp.bB) else pl₀ pp : ℕ) : ℤ) + 2 ^ pp.q
          else (y.2.1.val : ℤ) + ((if R < pN pp then
          R / ((2 ^ pp.q + 1) * 2 ^ pp.bB) else pl₀ pp : ℕ) : ℤ)) =
          ((if fwd then y.2.1.val + pp.Qn - pLF pp y.1.2.2.1
            else y.2.1.val + pLF pp y.1.2.2.1 : ℕ) : ℤ) := by
        rw [hLF]
        cases fwd
        · simp
        · simp only [ite_true]
          rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hval]
      refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
      rw [Int.toNat_natCast]
      show _ = ((pEnc NT pp P).enc y' (pSubLIn pp WT pa j)).val
      rw [pSubLIn_mid pa hA hB, pg_off, natBits_apply, Nat.mod_eq_of_lt y'.2.1.2, hoff,
        bit_mod_pow _ (show (j : ℕ) - pp.K₂ < pp.q by omega)]
    · have hO' : pSubLO pp j = (1, (j : ℕ) - pp.K₂) := by rw [pSubLO, ite_eq_right hA, ite_eq_right hB]
      rw [hO', lletsEval_lt _ _ _ (show 1 < 2 by norm_num), w1]
      refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
      rw [Int.toNat_natCast]
      show _ = ((pEnc NT pp P).enc y' (pSubLIn pp WT pa j)).val
      rw [pSubLIn_hi pa hB, pg_pool, ZMod.val_zero,
        Nat.div_eq_of_lt (lt_of_lt_of_le hO (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem pSubLG_bound (fwd : Bool) :
    2 + lletsCost (pp.K₂ + 3) (subLProg pp.K₂ pp.q pp.bB (pN pp) (pl₀ pp) fwd) ≤ pSubLG pp := by
  have := lletsCost_subLProg_le pp.K₂ pp.q pp.bB (pN pp) (pl₀ pp) fwd
  unfold pSubLG; omega

/-- **The offset subtraction of a preparation, exactly, with the linear circuit** (the statement
of `Elem.pSub_impl`). -/
theorem pSubL_impl (hp : pp.OK) : Impl (pEnc NT pp P) (ECirc.eval (pSubLC pp WT pa))
    (permMat (subPermg (Tg := Tg) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn) (pLF pp))) 0 := by
  have hqK := hp.qK
  have hinj : Function.Injective (Sum.elim (pSubLIn pp WT pa) (Sum.elim (pSubLOut pp WT pa)
      (Sum.elim (fun p => (Sum.inr (pa (Sum.inl (Sum.inr (Sum.inl p)))) : PW WT pp ⊕ P))
        (fun g => Sum.inr (pa (Sum.inl (Sum.inr (Sum.inr g)))))))) := by
    have hpool : Sum.elim (pSubLOut pp WT pa)
        (Sum.elim (fun p => (Sum.inr (pa (Sum.inl (Sum.inr (Sum.inl p)))) : PW WT pp ⊕ P))
          (fun g => Sum.inr (pa (Sum.inl (Sum.inr (Sum.inr g)))))) =
        fun a => Sum.inr (pa (Sum.inl a)) := by
      funext a; rcases a with i | p | g <;> rfl
    rw [hpool]
    exact Function.Injective.sumElim (pSubLIn pp WT pa).injective
      (fun a b h => by simpa using h) (fun j a => pSubLIn_ne_pool pa j a)
  have hok := subLProg_ok pp.K₂ pp.q pp.bB (pN pp) (pl₀ pp)
  unfold pSubLC pSubLRC
  refine Impl.of_lwordPerm (by omega) hinj (hok true) (hok false) (pSubLG_bound true)
    (pSubLG_bound false) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun y w hw => ?_)
    (fun y => pSubLBits pa hp true y _ rfl (pSubPermg_off y)) (fun y => ?_)
  · rcases w with (((j | j | j | j) | (j | j)) | p)
    · rfl
    · rfl
    · rfl
    · rfl
    · have hj := j.2
      refine absurd ?_ (hw ⟨pp.K₂ + j, by omega⟩)
      rw [pSubLIn_mid pa (by simp) (by simp only; omega)]
      congr 3; ext; simp
    · rfl
    · rfl
  · refine pSubLBits pa hp false _ y rfl ?_
    have h2 : (subPermg (Tg := Tg) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn) (pLF pp) y).1 =
      y.1 := rfl
    simp only [ite_false, Bool.false_eq_true]
    rw [h2]
    show y.2.1.val = ((y.2.1 - Fin.ofNat pp.Qn (pLF pp y.1.2.2.1) : Fin pp.Qn).val +
      pLF pp y.1.2.2.1) % pp.Qn
    have h3 := congrArg Fin.val (sub_add_cancel y.2.1 (Fin.ofNat pp.Qn (pLF pp y.1.2.2.1)))
    rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod] at h3
    exact h3.symm

/-- The gates of the linear offset subtraction: at most `12350 K₂ + 36784`. -/
theorem length_pSubLC_le : (pSubLC pp WT pa).length ≤ 15000 * (pp.K₂ + 4) := by
  have h := length_lowerLPerm_le (pp.K₂ + 3) pp.K₂ (pSubLIn pp WT pa) (pSubLOut pp WT pa)
    (fun p => Sum.inr (pa (Sum.inl (Sum.inr (Sum.inl p)))))
    (fun g => Sum.inr (pa (Sum.inl (Sum.inr (Sum.inr g)))))
    (Sum.inr (pa (Sum.inl (Sum.inr (Sum.inr ⟨0, pSubLG_pos pp⟩)))))
    (subLProg pp.K₂ pp.q pp.bB (pN pp) (pl₀ pp) true)
    (subLProg pp.K₂ pp.q pp.bB (pN pp) (pl₀ pp) false)
    (pSubLO pp) (pSubLO pp) (pSubLG_bound true) (pSubLG_bound false)
  unfold pSubLC pSubLRC
  refine h.trans ?_
  unfold pSubLG
  omega

/-- The ancillas of the linear offset subtraction: at most `83 K₂ + 248`. -/
theorem card_PSubLA_le : Fintype.card (PSubLA pp) ≤ 84 * (pp.K₂ + 4) := by
  rw [Fintype.card_sum, card_LPool (by omega), Fintype.card_fin]
  unfold pSubLG
  omega

end SubL

section PGates

variable (pp : PPar) {Tg WT : Type} [Fintype Tg] [DecidableEq Tg] [Fintype WT] [DecidableEq WT]

/-- **A gate of a preparation register in elementary gates with `C (K₂ + 4)` ancillas**: an
ancilla type of at most `C (K₂ + 4)` wires such that, wherever it sits in a pool of clean wires,
some circuit of at most `len` elementary gates implements `G` within `ε`. -/
def PLinGate (NT : NumEnc Tg WT) (G : Matrix (PRg Tg pp) (PRg Tg pp) ℂ) (ε : ℝ) (len C : ℕ) :
    Prop :=
  ∃ (A : Type) (_ : Fintype A), Fintype.card A ≤ C * (pp.K₂ + 4) ∧
    ∀ (P : Type) [Fintype P] [DecidableEq P] (_ : A ↪ P),
      ∃ c : ECirc (PW WT pp ⊕ P), c.length ≤ len ∧ Impl (pEnc NT pp P) c.eval G ε

/--
 **The offset subtraction of a preparation, exactly** (the matrix of
`Elem.pSub_impl`), with at most `84 (K₂ + 4)` ancillas and `15000 (K₂ + 4)` gates:
`lwordPermRC (K₂ + 3) K₂` on two input words (the record part, and the offset with `K₂ - q` clean
filler wires from the ancilla type) with the programs `subLProg`; the outputs are the low `q` bits
of variable `12`. Manuscript: Appendix D.3, proof of Lemma D.1 ("subtract $\ell_x$") and
its workspace estimate ("The comparison, subtraction, variable Hadamards and reflections about all-zero
register states require at most a number of temporary work qubits linear in their register
lengths"). Hypothesis `pp.OK` is `pSub_impl`'s.
-/
theorem pSubL_lin (hp : pp.OK) (NT : NumEnc Tg WT) :
    PLinGate pp NT (permMat (subPermg (pLF pp))) 0 (15000 * (pp.K₂ + 4)) 84 :=
  ⟨PSubLA pp, inferInstance, card_PSubLA_le, fun _ _ _ pa =>
    ⟨pSubLC pp WT pa, length_pSubLC_le pa, pSubL_impl pa hp⟩⟩

/--
 **The phase gate of a preparation** (the matrix and error of
`Elem.pPh_impl`), with at most `32 (K₂ + 4)` ancillas and `10000 (K₂ + 4)(L + 1)` gates. The
phase integer is `R mod B` (two shifts and a subtraction, `[R < N]` selecting the default).
Manuscript: Lemma D.1 (Eq. (D.30), phase $2\pi k_x/B$) and its workspace estimate in Appendix D.3. Hypotheses are
`pPh_impl`'s; `hL` bounds the rotation words.
-/
theorem pPhL_lin (hp : pp.OK) (NT : NumEnc Tg WT) {wd : ℝ → List OG} {η : ℝ}
    (hwd : WordsOK wd η) {L : ℕ} (hL : ∀ β, (wd β).length ≤ L) :
    PLinGate pp NT
      (ctrl fun c : PCt Tg pp =>
        binPhase pp.Bn (kFld pp.K₂ pp.Qn pp.Bn (splitL c.2.2.1)) •
          (1 : Matrix (Fin pp.Qn × Bool) (Fin pp.Qn × Bool) ℂ))
      (2 * η * pp.bB) (10000 * (pp.K₂ + 4) * (L + 1)) 32 := by
  refine ⟨PPhLA pp, inferInstance, ?_, fun P _ _ pa => ⟨pPhLC pp WT pa wd, ?_, pPhL_impl pa hp hwd⟩⟩
  · rw [card_PPhLA]
    have := hp.bBK
    omega
  · obtain ⟨X, hX⟩ : ∃ X, (pp.K₂ + 4) * (L + 1) = X := ⟨_, rfl⟩
    have h := length_pPhLC_le (WT := WT) (wd := wd) pa hL
    have hb := hp.bBK
    have h1 : pp.bB * (2 * L + 2) ≤ pp.K₂ * (2 * L + 2) := Nat.mul_le_mul_right _ hb
    have h2 : pp.K₂ * (2 * L + 2) ≤ 2 * X := by rw [← hX]; nlinarith
    have h3 : pp.K₂ + 4 ≤ X := by rw [← hX]; exact Nat.le_mul_of_pos_right _ (by omega)
    have e : 10000 * (pp.K₂ + 4) * (L + 1) = 10000 * X := by rw [← hX]; ring
    rw [e]
    omega

end PGates

/-- **The parameters of Corollary D.2 as preparation parameters.** -/
abbrev ppD (D e : ℕ) : PPar := ⟨K₁ D, q D e, K₂ D e, Kh D e, bF e, bP e⟩

theorem ppD_ok (D e : ℕ) : (ppD D e).OK where
  hrec := rec_fits D e
  qK := q_le_K₂
  qKh := q_lt_two_pow_Kh

/-- **The register of Corollary D.2 is a preparation register**, definitionally. -/
theorem ppD_reg (D e : ℕ) [NeZero D] (P : Type) [Fintype P] :
    dgEnc D e P = pEnc (NumEnc.leaf (Fin D) (K₁ D) (card_le D) (NeZero.pos D)) (ppD D e) P := rfl

/-- `K₂ = 2⌈log₂ D⌉ + 5e + 22 ≥ 22`, and it dominates the label width and the phase bits. -/
theorem K₂_ge (D e : ℕ) : 22 ≤ K₂ D e ∧ 2 * K₁ D + 22 ≤ K₂ D e ∧ bF e + 16 ≤ K₂ D e := by
  unfold K₂ q bP K₁ bF; omega

/-! ### The gates of `prepG` with a linear number of wires -/

section Gates

variable (D e : ℕ) [NeZero D]

/-- **A gate of the register of Corollary D.2 in elementary gates with `C K₂` ancillas**: an
ancilla type of at most `C K₂` wires such that, wherever it sits in a pool of clean wires, some
circuit of at most `len` elementary gates implements `G` within `ε`. -/
def LinGate (G : Matrix (RegG D e) (RegG D e) ℂ) (ε : ℝ) (len C : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A), Fintype.card A ≤ C * K₂ D e ∧
    ∀ (P : Type) [Fintype P] [DecidableEq P] (_ : A ↪ P),
      ∃ c : ECirc (DgW D e ⊕ P), c.length ≤ len ∧ Impl (dgEnc D e P) c.eval G ε

variable {D e}

/--
 standalone check, proved: the label exchange (`Elem.decG_impl`) with `22 K₁ + 46 ≤ 14 K₂`
ancillas.
-/
theorem decLG_lin : LinGate D e
    (decGateg (K₂ := K₂ D e + Kx D e) (Q := Qn D e) (code D)) 0 (lbsB (K₁ D)) 14 := by
  refine ⟨LBsA (K₁ D), inferInstance, ?_, fun P _ _ pa =>
    ⟨decLC D e pa, length_lbinSwapC_le _ _ _ _ _, decLG_impl pa⟩⟩
  rw [card_decLA]
  have := (K₂_ge D e).2.1
  omega

/-- **The offset subtraction of `prepG`, exactly** (the matrix of `Elem.subG_impl`), with at most
`100 K₂` ancillas: `pSubL_lin` at the parameters of Corollary D.2. Proved from the target. -/
theorem subLG_lin : LinGate D e
    (permMat (subPermg (Tg := Fin D) (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e)
      (dLF D e))) 0 (20000 * K₂ D e) 100 := by
  obtain ⟨A, i, hA, h⟩ := pSubL_lin (ppD D e) (ppD_ok D e)
    (NumEnc.leaf (Fin D) (K₁ D) (card_le D) (NeZero.pos D))
  have h22 := (K₂_ge D e).1
  refine ⟨A, i, hA.trans ?_, fun P _ _ pa => ?_⟩
  · show 84 * (K₂ D e + 4) ≤ 100 * K₂ D e
    omega
  · obtain ⟨c, hc, hI⟩ := h P pa
    refine ⟨c, hc.trans ?_, hI⟩
    show 15000 * (K₂ D e + 4) ≤ 20000 * K₂ D e
    omega

/-- **The phase gate of `prepG`** (the matrix and error of `Elem.phG_impl`), with at most `40 K₂`
ancillas: `pPhL_lin` at the parameters of Corollary D.2. Proved from the target. -/
theorem phLG_lin {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {L : ℕ}
    (hL : ∀ β, (wd β).length ≤ L) : LinGate D e
    (ctrl fun c : PCtl (Fin D) (K₁ D) (K₂ D e + Kx D e) =>
      binPhase (Bn e) (kFld (K₂ D e) (Qn D e) (Bn e) (splitL c.2.2.1)) •
        (1 : Matrix (Fin (Qn D e) × Bool) (Fin (Qn D e) × Bool) ℂ))
    (2 * η * bP e) (1000000 * K₂ D e * (L + 1)) 40 := by
  obtain ⟨A, i, hA, h⟩ := pPhL_lin (ppD D e) (ppD_ok D e)
    (NumEnc.leaf (Fin D) (K₁ D) (card_le D) (NeZero.pos D)) hwd hL
  have h22 := (K₂_ge D e).1
  refine ⟨A, i, hA.trans ?_, fun P _ _ pa => ?_⟩
  · show 32 * (K₂ D e + 4) ≤ 40 * K₂ D e
    omega
  · obtain ⟨c, hc, hI⟩ := h P pa
    refine ⟨c, hc.trans ?_, hI⟩
    show 10000 * (K₂ D e + 4) * (L + 1) ≤ 1000000 * K₂ D e * (L + 1)
    exact Nat.mul_le_mul_right _ (by omega)


end Gates

/-! ### Corollary D.2: one circuit with `O(K₂)` wires and `O(K₂ (ℓ_w + 1))` elementary gates -/

section Linear

variable (D e : ℕ) [NeZero D]

/-- **The pool of clean wires of the linear circuit**: `600 K₂` wires, shared by all gates. -/
abbrev PoolDL := Fin (600 * K₂ D e)

/-- The wires of the linear elementary word circuit of Corollary D.2. -/
abbrev WDL := DgW D e ⊕ PoolDL D e

variable {D e}

/-- **The word function of the Boolean oracle** (`Elem.gD` on the wires `WDL`): the words of the
lookups of `prepG`, read at the tag on the address wire and the register decoded from its wires. -/
noncomputable def gDL (y : Fin D → QC) (p : St Unit × St (WDL D e)) : Fin (KD D e) → ZMod 2 :=
  wordsG D e y (decide (p.1 () = 1)) ((dgEnc D e (PoolDL D e)).dec p.2)

/-- The clean wires of the compiled circuit with logical target `x` (`Elem.clE` on `WDL`). -/
noncomputable def clEL (x : Fin D) : St (CW (WDL D e) (KD D e) Unit) :=
  ((dgEnc D e (PoolDL D e)).clean (K := KD D e) (A := Unit)).enc
    (gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) x)

theorem clEL_injective : Function.Injective (clEL (D := D) (e := e)) := fun x x' h => by
  have := Enc.enc_injective _ h
  simpa [gClean] using this

omit [NeZero D] in
/-- **The wires of the linear circuit: at most `610 K₂`**, `K₂ = 2⌈log₂ D⌉ + 5e + 22`: register,
pool, mask buffer, tag and response wires. Proved. -/
theorem card_wiresL_le : Fintype.card (CW (WDL D e) (KD D e) Unit) ≤ 610 * K₂ D e := by
  have hKh : Kh D e ≤ q D e := Kh_le_q
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  unfold KD Kx K₂ K₁ q bP bF at *
  omega


end Linear

/-! ### The address computation with a linear number of wires (linear-ancilla route) -/

section Conv

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- The work wires of the linear address computation: `60 (aw + 3)`. -/
def convLG (aw : ℕ) : ℕ := 60 * (aw + 3)

/-- **The address of a register state**: the `aw` bits of the linear form `C + ∑_w c_w x_w` on the
address wires, zero on the work wires (`Elem.convA` without padding wires). -/
def convLA (aw : ℕ) (c : W → ℕ) (C : ℕ) (x : St W) : St (AW 0 1 (convLG aw) aw)
  | Sum.inr (Sum.inr j) => natBits aw (C + ∑ w, c w * (x w).val) j
  | _ => 0


/-- The address wires of the linear address computation: `61 (aw + 3)` at most. Proved. -/
theorem card_AWL (aw : ℕ) : Fintype.card (AW 0 1 (convLG aw) aw) ≤ 61 * (aw + 3) := by
  rw [card_AW]
  unfold convLG
  omega

end Conv

end Elem

end LinearQuerySynthesis
