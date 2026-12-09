/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GadgetReg
import LinearQuerySynthesis.Elem.DegTest
import LinearQuerySynthesis.Elem.EncPerm
import LinearQuerySynthesis.Refined.LinAct

/-!
# The let-programs of the coefficient records

The gadget of `CoefG` reads its coefficients as magnitude bits and a sign bit with the sign of a
zero coefficient clear (`CoefG.Sys`). The signed fields of a record word (`CoefR.sField`) may carry
a set sign on a zero magnitude when the word is not a code; their value `CoefR.sDec` is then `0`.
These let-programs write the canonical bits of the coefficients onto clean wires:

* `phProg`, **`phProg_spec`**: the canonical bits of two signed fields (the phase coefficients);
* `crProg`, **`crProg_bits`**: the canonical bits of two signed fields when the offset `O` is
  below the length `D`, and those of the identity coefficients `(2^r, 0)` otherwise (the flag
  rotation of `IvC.crotW`).
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace PrepGW

open Elem SLC

/-- The value of a signed field of magnitude `M` and sign bit `s`. -/
def sval (M s : ℕ) : ℤ := if s = 1 ∧ 1 ≤ M then -(M : ℤ) else M

theorem sval_natAbs (M s : ℕ) : (sval M s).natAbs = M := by
  unfold sval; split_ifs <;> simp

theorem sval_neg_iff (M s : ℕ) : sval M s < 0 ↔ s = 1 ∧ 1 ≤ M := by
  unfold sval
  constructor
  · intro h
    split_ifs at h with h1
    · exact h1
    · omega
  · intro h; rw [ite_eq_left h]; omega

theorem inRange_coef (K : ℕ) {x : ℤ} :
    InRange (K + 4) x ↔ -(8 * 2 ^ K) ≤ x ∧ x < 8 * 2 ^ K := by
  have : (2 : ℤ) ^ (K + 4 - 1) = 8 * 2 ^ K := by
    rw [show K + 4 - 1 = K + 3 by omega, pow_add]; ring
  rw [InRange, this]

theorem nz_eval {M r : ℕ} (hM : M < 2 ^ (r + 1)) :
    1 + ((M : ℤ) - 1) / 2 ^ (r + 1) = if 1 ≤ M then 1 else 0 := by
  have hp : (0 : ℤ) < 2 ^ (r + 1) := by positivity
  have hMz : (M : ℤ) < 2 ^ (r + 1) := by exact_mod_cast hM
  split_ifs with h
  · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; rfl
  · have h0 : M = 0 := by omega
    subst h0
    have : ((0 : ℕ) : ℤ) - 1 = -1 := by simp
    have h1 : (1 : ℤ) ≤ 2 ^ (r + 1) := by
      have := pow_pos (show (0 : ℤ) < 2 by norm_num) (r + 1); omega
    rw [this, ediv_pow_neg_one (by omega) (by norm_num)]
    norm_num

theorem bitsZ_val {n : ℕ} (b : Fin n → ZMod 2) {i : ℕ} (hi : i < n) :
    bitsZ b i = ((b ⟨i, hi⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hi]

/-- The magnitude of the field at `base`: the number of its `r + 1` bits. -/
def magAt {n : ℕ} (r base : ℕ) (b : Fin n → ZMod 2) (h : base + (r + 1) ≤ n) : ℕ :=
  bitsNat fun j : Fin (r + 1) => b ⟨base + j, by omega⟩

theorem magAt_lt {n : ℕ} (r base : ℕ) (b : Fin n → ZMod 2) (h : base + (r + 1) ≤ n) :
    magAt r base b h < 2 ^ (r + 1) := bitsNat_lt _

theorem magAt_bit {n : ℕ} (r base : ℕ) (b : Fin n → ZMod 2) (h : base + (r + 1) ≤ n)
    (j : Fin (r + 1)) : bitsZ b (base + j) = ((natBits (r + 1) (magAt r base b h) j).val : ℤ) := by
  rw [magAt, natBits_bitsNat, bitsZ_val b (by omega)]

theorem magAt_zbit {n : ℕ} (r base : ℕ) (b : Fin n → ZMod 2) (h : base + (r + 1) ≤ n)
    (j : Fin (r + 1)) : b ⟨base + j, by omega⟩ = CoefG.zbit (magAt r base b h) j := by
  have h1 : natBits (r + 1) (magAt r base b h) j = b ⟨base + j, by omega⟩ := by
    rw [magAt, natBits_bitsNat]
  rw [← h1]
  apply ZMod.val_injective
  rw [natBits_apply, CoefG.zbit_val, Nat.mod_eq_of_lt (magAt_lt r base b h)]

theorem bit01 (z : ZMod 2) : z.val = 0 ∨ z.val = 1 := by
  have := ZMod.val_lt z; omega

/-- The number of `k + 1` bits: the low `k` bits and the top bit. -/
theorem bitsNat_castSucc {k : ℕ} (w : Fin (k + 1) → ZMod 2) :
    bitsNat w = bitsNat (fun j : Fin k => w j.castSucc) + 2 ^ k * (w (Fin.last k)).val := by
  rw [bitsNat_eq_sum, bitsNat_eq_sum, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  ring

/-- The number of `a + b` bits: the low `a` bits and the high `b` bits. -/
theorem bitsNat_add {a b : ℕ} (w : Fin (a + b) → ZMod 2) :
    bitsNat w = bitsNat (fun j : Fin a => w ⟨j, by omega⟩) +
      2 ^ a * bitsNat (fun j : Fin b => w ⟨a + j, by omega⟩) := by
  rw [bitsNat_eq_sum, bitsNat_eq_sum, bitsNat_eq_sum, Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : Fin.natAdd a j = ⟨a + j, by omega⟩ := rfl
  rw [e]
  simp only [pow_add]
  ring

/-- The number of `n = a + b` bits: the low `a` bits and the high `b` bits. -/
theorem bitsNat_split {n a b : ℕ} (hab : a + b = n) (w : Fin n → ZMod 2) :
    bitsNat w = bitsNat (fun j : Fin a => w ⟨j, by omega⟩) +
      2 ^ a * bitsNat (fun j : Fin b => w ⟨a + j, by omega⟩) := by
  subst hab; exact bitsNat_add w

/-- **The field of `m` bits at offset `o`** of a bit word. -/
def fld {n : ℕ} (b : Fin n → ZMod 2) (o m : ℕ) (h : o + m ≤ n) : ℕ :=
  bitsNat fun j : Fin m => b ⟨o + j, by omega⟩

theorem fld_congr {n : ℕ} (b : Fin n → ZMod 2) {o o' m m' : ℕ} (ho : o = o') (hm : m = m')
    (h : o + m ≤ n) : fld b o m h = fld b o' m' (by omega) := by
  subst ho; subst hm; rfl

theorem fld_add {n : ℕ} (b : Fin n → ZMod 2) (o a c : ℕ) (h : o + (a + c) ≤ n) :
    fld b o (a + c) h = fld b o a (by omega) + 2 ^ a * fld b (o + a) c (by omega) := by
  unfold fld
  rw [bitsNat_add]
  have e : (fun j : Fin c => b ⟨o + (a + j), by omega⟩) = fun j : Fin c => b ⟨o + a + j, by omega⟩ := by
    funext j; congr 1; ext; simp; omega
  simp only [e]

theorem bitsNat_eq_fld {n : ℕ} (b : Fin n → ZMod 2) : bitsNat b = fld b 0 n (by omega) := by
  unfold fld; congr 1; funext j; congr 1; ext; simp

theorem fld_one {n : ℕ} (b : Fin n → ZMod 2) (o : ℕ) (h : o + 1 ≤ n) :
    fld b o 1 h = (b ⟨o, by omega⟩).val := by
  rw [fld, bitsNat_eq_sum, Fin.sum_univ_one]
  simp

/-- A low field: `(X + 2^a Y) / 2^a = Y` for `0 ≤ X < 2^a`. -/
theorem low_split {X Y : ℤ} {a : ℕ} (h0 : 0 ≤ X) (h1 : X < 2 ^ a) :
    (X + 2 ^ a * Y) / 2 ^ a = Y := by
  have hp : (0 : ℤ) < 2 ^ a := by positivity
  rw [Int.add_mul_ediv_left _ _ hp.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]

/-- **Packing two fields**: `X + 2^a Y < 2^{a+b}` for `X < 2^a` and `Y < 2^b`. -/
theorem pack_lt {X Y : ℤ} {a b : ℕ} (hX : X < 2 ^ a) (hY : Y < 2 ^ b) :
    X + 2 ^ a * Y < 2 ^ (a + b) := by
  have h1 : Y ≤ 2 ^ b - 1 := by omega
  have h2 : 2 ^ a * Y ≤ 2 ^ a * (2 ^ b - 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have e : (2 : ℤ) ^ a * (2 ^ b - 1) = 2 ^ (a + b) - 2 ^ a := by rw [pow_add]; ring
  linarith

theorem pack_nonneg {X Y : ℤ} {a : ℕ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ X + 2 ^ a * Y := by
  positivity

theorem le_pack_low {X Y : ℤ} {a : ℕ} (hY : 0 ≤ Y) : X ≤ X + 2 ^ a * Y := by
  have : 0 ≤ 2 ^ a * Y := by positivity
  linarith

theorem le_pack_high {X Y : ℤ} {a : ℕ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : Y ≤ X + 2 ^ a * Y := by
  have : Y ≤ 2 ^ a * Y := le_mul_of_one_le_left hY (one_le_pow₀ (by norm_num))
  linarith

theorem shl_le_pack {X Y : ℤ} {a : ℕ} (hX : 0 ≤ X) : Y * 2 ^ a ≤ X + 2 ^ a * Y := by
  rw [mul_comm]; linarith

/-- A field and its sign bit: `(M + 2^{r+1} s) / 2^{r+1} = s` and the difference is `M`. -/
theorem field_split {M s r : ℕ} (hM : M < 2 ^ (r + 1)) :
    ((M : ℤ) + 2 ^ (r + 1) * s) / 2 ^ (r + 1) = s := by
  have hp : (0 : ℤ) < 2 ^ (r + 1) := by positivity
  rw [Int.add_mul_ediv_left _ _ hp.ne', Int.ediv_eq_zero_of_lt (by positivity)
    (by exact_mod_cast hM), zero_add]

/-! ### The phase coefficients -/

section Ph

open LX

variable (r : ℕ)

/-- **The canonical bits of two signed fields**, on two input words `V_a`, `V_b` of `r + 2` bits
(the magnitude bits, then the sign): variables `2`, `7` are the signs, `4`, `9` the magnitudes,
`5`, `10` the tests `[M ≥ 1]` and `6`, `11` the signs cleared on zero magnitudes. -/
def phProg : List LE :=
  [.e (.sar (.var 0) (r + 1)), .shl 2 (r + 1), .e (.sub (.var 0) (.var 3)),
    .e (.add (.cst 1) (.sar (.sub (.var 4) (.cst 1)) (r + 1))),
    .e (.sar (.add (.var 2) (.var 5)) 1),
    .e (.sar (.var 1) (r + 1)), .shl 7 (r + 1), .e (.sub (.var 1) (.var 8)),
    .e (.add (.cst 1) (.sar (.sub (.var 9) (.cst 1)) (r + 1))),
    .e (.sar (.add (.var 7) (.var 10)) 1)]

/-- The outputs: the magnitude bits of `a` and `b`, then the two signs. -/
def phO (j : Fin (2 * r + 4)) : ℕ × ℕ :=
  if (j : ℕ) < r + 1 then (4, (j : ℕ))
  else if (j : ℕ) < 2 * r + 2 then (9, (j : ℕ) - (r + 1))
  else if (j : ℕ) = 2 * r + 2 then (6, 0) else (11, 0)

theorem phProg_ok : LLetsOK (phProg r) 2 := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_nil _))))))))))
  all_goals simp only [LE.VarsLt, WExp.VarsLt, true_and, and_true]; omega

theorem lletsCost_phProg (W : ℕ) : lletsCost W (phProg r) ≤ 48 * W := by
  simp only [lletsCost, phProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LE.cost,
    wcostE]
  omega

/-- The magnitude and sign of the first field and of the second field. -/
abbrev phA (b : Fin (2 * r + 4) → ZMod 2) : ℕ := magAt r 0 b (by omega)
abbrev phB (b : Fin (2 * r + 4) → ZMod 2) : ℕ := magAt r (r + 2) b (by omega)
abbrev phSa (b : Fin (2 * r + 4) → ZMod 2) : ℕ := (b ⟨r + 1, by omega⟩).val
abbrev phSb (b : Fin (2 * r + 4) → ZMod 2) : ℕ := (b ⟨2 * r + 3, by omega⟩).val

variable {r}

theorem sign_prod {s M : ℕ} (hs : s = 0 ∨ s = 1) :
    (s : ℤ) * (if 1 ≤ M then 1 else 0) = if sval M s < 0 then 1 else 0 := by
  have key := sval_neg_iff M s
  by_cases h : sval M s < 0
  · obtain ⟨h1, h2⟩ := key.1 h
    rw [ite_eq_left h, ite_eq_left h2, h1]; norm_num
  · rw [ite_eq_right h]
    rcases hs with h0 | h0
    · rw [h0]; simp
    · have : ¬ 1 ≤ M := fun hM => h (key.2 ⟨h0, hM⟩)
      rw [ite_eq_right this]; simp

/-- The sign cleared on a zero magnitude: `⌊(s + [M ≥ 1]) / 2⌋ = [sval M s < 0]`. -/
theorem sign_and {s M : ℕ} (hs : s = 0 ∨ s = 1) :
    ((s : ℤ) + (if 1 ≤ M then 1 else 0)) / 2 = if sval M s < 0 then 1 else 0 := by
  have key := sval_neg_iff M s
  rcases hs with h0 | h0 <;> subst h0 <;> by_cases hM : 1 ≤ M
  · have : ¬ sval M 0 < 0 := fun h => by have := (key.1 h).1; omega
    rw [ite_eq_left hM, ite_eq_right this]; norm_num
  · have : ¬ sval M 0 < 0 := fun h => by have := (key.1 h).1; omega
    rw [ite_eq_right hM, ite_eq_right this]; norm_num
  · rw [ite_eq_left hM, ite_eq_left (key.2 ⟨rfl, hM⟩)]; norm_num
  · have : ¬ sval M 1 < 0 := fun h => hM (key.1 h).2
    rw [ite_eq_right hM, ite_eq_right this]; norm_num

/-- The two input words of the phase program. -/
theorem ph_words (b : Fin (2 * r + 4) → ZMod 2) :
    wordsZ (n := 2) (K := r + 2) b 0 = (phA r b : ℤ) + 2 ^ (r + 1) * (phSa r b : ℤ) ∧
      wordsZ (n := 2) (K := r + 2) b 1 = (phB r b : ℤ) + 2 ^ (r + 1) * (phSb r b : ℤ) := by
  constructor
  · have e1 : (bitsNat fun j : Fin (r + 1) => b ⟨((j.castSucc : Fin (r + 2)) : ℕ) + (r + 2) * 0,
        flat_lt (show 0 < 2 by norm_num) (j.castSucc : Fin (r + 2)).2⟩) = phA r b := by
      show _ = bitsNat _
      congr 1; funext j; congr 1; ext; simp
    have e2 : b ⟨((Fin.last (r + 1) : Fin (r + 2)) : ℕ) + (r + 2) * 0,
        flat_lt (show 0 < 2 by norm_num) (Fin.last (r + 1)).2⟩ = b ⟨r + 1, by omega⟩ := rfl
    rw [wordsZ, dite_eq_left (show 0 < 2 by norm_num), bitsNat_castSucc, e1, e2]
    push_cast; ring
  · have e1 : (bitsNat fun j : Fin (r + 1) => b ⟨((j.castSucc : Fin (r + 2)) : ℕ) + (r + 2) * 1,
        flat_lt (show 1 < 2 by norm_num) (j.castSucc : Fin (r + 2)).2⟩) = phB r b := by
      show _ = bitsNat _
      congr 1; funext j; congr 1; ext; simp; omega
    have e2 : b ⟨((Fin.last (r + 1) : Fin (r + 2)) : ℕ) + (r + 2) * 1,
        flat_lt (show 1 < 2 by norm_num) (Fin.last (r + 1)).2⟩ = b ⟨2 * r + 3, by omega⟩ := by
      congr 1; ext; simp; omega
    rw [wordsZ, dite_eq_left (show 1 < 2 by norm_num), bitsNat_castSucc, e1, e2]
    push_cast; ring

set_option maxHeartbeats 2000000 in
/-- **The phase program writes the canonical bits** of the two signed fields. -/
theorem phProg_bits (b : Fin (2 * r + 4) → ZMod 2) :
    LProgBits (r + 4) (phProg r) (phO r) (n := 2) (K := r + 2) b
      (PrepG.coefBits r (sval (phA r b) (phSa r b)) (sval (phB r b) (phSb r b))) := by
  set v := wordsZ (n := 2) (K := r + 2) b with hv
  set F := lletsEval (phProg r) v 2 with hF
  have hok := phProg_ok r
  have hlen : (phProg r).length = 10 := rfl
  have hfix : ∀ j (hj : j < 10), F (2 + j) =
      ((phProg r)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => lletsEval_fix _ _ _ hok j _
  obtain ⟨w0, w1⟩ := ph_words b
  have hA := magAt_lt r 0 b (by omega)
  have hB := magAt_lt r (r + 2) b (by omega)
  have hsa01 : phSa r b = 0 ∨ phSa r b = 1 := bit01 _
  have hsb01 : phSb r b = 0 ∨ phSb r b = 1 := bit01 _
  have hAz : ((phA r b : ℕ) : ℤ) < 2 ^ (r + 1) := by exact_mod_cast hA
  have hBz : ((phB r b : ℕ) : ℤ) < 2 ^ (r + 1) := by exact_mod_cast hB
  have hp : (0 : ℤ) < 2 ^ r := by positivity
  have hpr : (2 : ℤ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
  have f0 : F 0 = (phA r b : ℤ) + 2 ^ (r + 1) * (phSa r b : ℤ) := by
    rw [hF, lletsEval_lt _ _ _ (by norm_num)]; exact w0
  have f1 : F 1 = (phB r b : ℤ) + 2 ^ (r + 1) * (phSb r b : ℤ) := by
    rw [hF, lletsEval_lt _ _ _ (by norm_num)]; exact w1
  have e2 : F 2 = phSa r b := by
    rw [hfix 0 (by omega)]; show F 0 / 2 ^ (r + 1) = _; rw [f0, field_split hA]
  have e3 : F 3 = (phSa r b : ℤ) * 2 ^ (r + 1) := by
    rw [hfix 1 (by omega)]; show F 2 * 2 ^ (r + 1) = _; rw [e2]
  have e4 : F 4 = phA r b := by
    rw [hfix 2 (by omega)]; show F 0 - F 3 = _; rw [f0, e3]; ring
  have e5 : F 5 = if 1 ≤ phA r b then 1 else 0 := by
    rw [hfix 3 (by omega)]; show 1 + (F 4 - 1) / 2 ^ (r + 1) = _; rw [e4, nz_eval hA]
  have e6 : F 6 = if sval (phA r b) (phSa r b) < 0 then 1 else 0 := by
    rw [hfix 4 (by omega)]; show (F 2 + F 5) / 2 = _; rw [e2, e5, sign_and hsa01]
  have e7 : F 7 = phSb r b := by
    rw [hfix 5 (by omega)]; show F 1 / 2 ^ (r + 1) = _; rw [f1, field_split hB]
  have e8 : F 8 = (phSb r b : ℤ) * 2 ^ (r + 1) := by
    rw [hfix 6 (by omega)]; show F 7 * 2 ^ (r + 1) = _; rw [e7]
  have e9 : F 9 = phB r b := by
    rw [hfix 7 (by omega)]; show F 1 - F 8 = _; rw [f1, e8]; ring
  have e10 : F 10 = if 1 ≤ phB r b then 1 else 0 := by
    rw [hfix 8 (by omega)]; show 1 + (F 9 - 1) / 2 ^ (r + 1) = _; rw [e9, nz_eval hB]
  have e11 : F 11 = if sval (phB r b) (phSb r b) < 0 then 1 else 0 := by
    rw [hfix 9 (by omega)]; show (F 7 + F 10) / 2 = _; rw [e7, e10, sign_and hsb01]
  have hdA : ((phA r b : ℤ) - 1) / 2 ^ (r + 1) = (if 1 ≤ phA r b then 1 else 0) - 1 := by
    rw [← nz_eval hA]; ring
  have hdB : ((phB r b : ℤ) - 1) / 2 ^ (r + 1) = (if 1 ≤ phB r b then 1 else 0) - 1 := by
    rw [← nz_eval hB]; ring
  have hsa' : (phSa r b : ℤ) = 0 ∨ (phSa r b : ℤ) = 1 := by rcases hsa01 with h | h <;> simp [h]
  have hsb' : (phSb r b : ℤ) = 0 ∨ (phSb r b : ℤ) = 1 := by rcases hsb01 with h | h <;> simp [h]
  refine ⟨LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_, fun j => ?_⟩
  · rw [← hF]
    rw [hlen] at hj
    have hAz' : (phA r b : ℤ) < 2 * 2 ^ r := by rw [← hpr]; exact hAz
    have hBz' : (phB r b : ℤ) < 2 * 2 ^ r := by rw [← hpr]; exact hBz
    have hA0 : (0 : ℤ) ≤ phA r b := by positivity
    have hB0 : (0 : ℤ) ≤ phB r b := by positivity
    interval_cases j <;> simp only [phProg, List.getElem_cons_succ, List.getElem_cons_zero,
      LE.AllIn, WExp.AllIn, WExp.eval, inRange_coef]
    · rw [f0, field_split hA, hpr]; rcases hsa' with h | h <;> rw [h] <;> omega
    · rw [e2, hpr]; rcases hsa' with h | h <;> rw [h] <;> omega
    · rw [f0, e3, hpr]; rcases hsa' with h | h <;> rw [h] <;> omega
    · rw [e4, hdA]; split_ifs <;> omega
    · rw [e2, e5]; rcases hsa' with h | h <;> rw [h] <;> split_ifs <;> norm_num <;> omega
    · rw [f1, field_split hB, hpr]; rcases hsb' with h | h <;> rw [h] <;> omega
    · rw [e7, hpr]; rcases hsb' with h | h <;> rw [h] <;> omega
    · rw [f1, e8, hpr]; rcases hsb' with h | h <;> rw [h] <;> omega
    · rw [e9, hdB]; split_ifs <;> omega
    · rw [e7, e10]; rcases hsb' with h | h <;> rw [h] <;> split_ifs <;> norm_num <;> omega
  · have hj := j.2
    simp only [phO]
    by_cases h1 : (j : ℕ) < r + 1
    · rw [ite_eq_left h1]
      dsimp only
      refine ⟨by simp [phProg], by omega, by rw [← hF, e4]; positivity, ?_⟩
      rw [← hF, e4, Int.toNat_natCast]
      simp only [PrepG.coefBits, ite_eq_left h1, sval_natAbs]
      rw [CoefG.zbit_val]
    · rw [ite_eq_right h1]
      by_cases h2 : (j : ℕ) < 2 * r + 2
      · rw [ite_eq_left h2]
        dsimp only
        refine ⟨by simp [phProg], by omega, by rw [← hF, e9]; positivity, ?_⟩
        rw [← hF, e9, Int.toNat_natCast]
        simp only [PrepG.coefBits, ite_eq_right h1, ite_eq_left h2, sval_natAbs]
        rw [CoefG.zbit_val]
      · rw [ite_eq_right h2]
        by_cases h3 : (j : ℕ) = 2 * r + 2
        · rw [ite_eq_left h3]
          dsimp only
          refine ⟨by simp [phProg], by omega, ?_, ?_⟩
          · rw [← hF, e6]; split_ifs <;> norm_num
          · rw [← hF, e6]
            simp only [PrepG.coefBits, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            split_ifs <;> rfl
        · rw [ite_eq_right h3]
          dsimp only
          refine ⟨by simp [phProg], by omega, ?_, ?_⟩
          · rw [← hF, e11]; split_ifs <;> norm_num
          · rw [← hF, e11]
            simp only [PrepG.coefBits, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            split_ifs <;> rfl

end Ph

/-! ### The flag coefficients, selected by the length -/

section Cr

open LX

variable (q r : ℕ)

/-- The word width of the selection program. -/
abbrev crWd (q r : ℕ) : ℕ := 2 * q + 2 * r + 7

/-- **The canonical bits of the flag coefficients selected by the length**, on one input word
holding the length `D` (`q + 1` bits), the offset `O` (`q` bits) and the signed fields of `a` and
`b` (`r + 2` bits each): variables `3`, `6`, `13`, `18` are `D`, `O`, `|a|`, `|b|`, `10` is
`[O < D]`, `15`, `20` the canonical signs; `23`–`26` select `(|a|, |b|)` and the signs if `O < D`,
`(2^r, 0)` and clear signs otherwise. -/
def crProg : List LE :=
  [.e (.sar (.var 0) (q + 1)), .shl 1 (q + 1), .e (.sub (.var 0) (.var 2)),
    .e (.sar (.var 1) q), .shl 4 q, .e (.sub (.var 1) (.var 5)),
    .e (.sar (.var 4) (r + 2)), .shl 7 (r + 2), .e (.sub (.var 4) (.var 8)),
    .e (.sub (.cst 0) (.sar (.sub (.var 6) (.var 3)) (q + 1))),
    .e (.sar (.var 9) (r + 1)), .shl 11 (r + 1), .e (.sub (.var 9) (.var 12)),
    .e (.add (.cst 1) (.sar (.sub (.var 13) (.cst 1)) (r + 1))),
    .e (.sar (.add (.var 11) (.var 14)) 1),
    .e (.sar (.var 7) (r + 1)), .shl 16 (r + 1), .e (.sub (.var 7) (.var 17)),
    .e (.add (.cst 1) (.sar (.sub (.var 18) (.cst 1)) (r + 1))),
    .e (.sar (.add (.var 16) (.var 19)) 1),
    .e (.cst (2 ^ r)), .e (.cst 0),
    .sel 10 13 21, .sel 10 18 22, .sel 10 15 22, .sel 10 20 22]

/-- The outputs: the bits of the selected magnitudes, then the selected signs. -/
def crO (j : Fin (2 * r + 4)) : ℕ × ℕ :=
  if (j : ℕ) < r + 1 then (23, (j : ℕ))
  else if (j : ℕ) < 2 * r + 2 then (24, (j : ℕ) - (r + 1))
  else if (j : ℕ) = 2 * r + 2 then (25, 0) else (26, 0)

theorem crProg_ok : LLetsOK (crProg q r) 1 := by
  unfold crProg
  repeat' refine lletsOK_cons ?_ ?_
  all_goals first
    | exact lletsOK_nil _
    | simp only [LE.VarsLt, WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem lletsCost_crProg (W : ℕ) : lletsCost W (crProg q r) ≤ 100 * W := by
  simp only [lletsCost, crProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LE.cost,
    wcostE]
  omega

/-- The length, the offset, and the magnitudes and signs of the two fields. -/
abbrev crD (b : Fin (2 * q + 2 * r + 5) → ZMod 2) : ℕ :=
  bitsNat fun j : Fin (q + 1) => b ⟨j, by omega⟩
abbrev crOf (b : Fin (2 * q + 2 * r + 5) → ZMod 2) : ℕ :=
  bitsNat fun j : Fin q => b ⟨q + 1 + j, by omega⟩
abbrev crA (b : Fin (2 * q + 2 * r + 5) → ZMod 2) : ℕ := magAt r (2 * q + 1) b (by omega)
abbrev crB (b : Fin (2 * q + 2 * r + 5) → ZMod 2) : ℕ := magAt r (2 * q + r + 3) b (by omega)
abbrev crSa (b : Fin (2 * q + 2 * r + 5) → ZMod 2) : ℕ := (b ⟨2 * q + r + 2, by omega⟩).val
abbrev crSb (b : Fin (2 * q + 2 * r + 5) → ZMod 2) : ℕ := (b ⟨2 * q + 2 * r + 4, by omega⟩).val

/-- The selected coefficients. -/
def selA (b : Fin (2 * q + 2 * r + 5) → ZMod 2) : ℤ :=
  if crOf q r b < crD q r b then sval (crA q r b) (crSa q r b) else 2 ^ r
def selB (b : Fin (2 * q + 2 * r + 5) → ZMod 2) : ℤ :=
  if crOf q r b < crD q r b then sval (crB q r b) (crSb q r b) else 0

variable {q r}

theorem inRange_cr {x : ℤ} :
    InRange (crWd q r) x ↔ -(2 ^ (2 * q + 2 * r + 6)) ≤ x ∧ x < 2 ^ (2 * q + 2 * r + 6) := by
  rw [InRange, show crWd q r - 1 = 2 * q + 2 * r + 6 by unfold crWd; omega]

/-- The data bits of a single input word. -/
abbrev crBits (b : Fin (2 * q + 2 * r + 5) → ZMod 2) : Fin (1 * (2 * q + 2 * r + 5)) → ZMod 2 :=
  fun d => b ⟨d, by have := d.2; omega⟩

/-- **The input word of the selection program**: `D + 2^{q+1}(O + 2^q (V_a + 2^{r+2} V_b))`. -/
theorem cr_word (b : Fin (2 * q + 2 * r + 5) → ZMod 2) :
    wordsZ (crBits b) 0 = (crD q r b : ℤ) + 2 ^ (q + 1) * ((crOf q r b : ℤ) + 2 ^ q *
      (((crA q r b : ℤ) + 2 ^ (r + 1) * (crSa q r b : ℤ)) +
        2 ^ (r + 2) * ((crB q r b : ℤ) + 2 ^ (r + 1) * (crSb q r b : ℤ)))) := by
  rw [wordsZ, dite_eq_left (show 0 < 1 by norm_num)]
  have e0 : (bitsNat fun j : Fin (2 * q + 2 * r + 5) => crBits b ⟨(j : ℕ) + (2 * q + 2 * r + 5) * 0,
      flat_lt (show 0 < 1 by norm_num) j.2⟩) = bitsNat b := rfl
  rw [e0, bitsNat_eq_fld,
    fld_congr b rfl (show 2 * q + 2 * r + 5 = (q + 1) + (q + ((r + 1) + (1 + ((r + 1) + 1)))) by
      omega),
    fld_add b 0 (q + 1) _, fld_add b (0 + (q + 1)) q _, fld_add b (0 + (q + 1) + q) (r + 1) _,
    fld_add b (0 + (q + 1) + q + (r + 1)) 1 _, fld_add b (0 + (q + 1) + q + (r + 1) + 1) (r + 1) 1]
  have hD : fld b 0 (q + 1) (by omega) = crD q r b := by
    unfold fld; congr 1; funext j; congr 1; ext; simp
  have hO : fld b (0 + (q + 1)) q (by omega) = crOf q r b := by
    unfold fld; congr 1; funext j; congr 1; ext; simp
  have hA : fld b (0 + (q + 1) + q) (r + 1) (by omega) = crA q r b := by
    show _ = bitsNat _; unfold fld; congr 1; funext j; congr 1; ext; simp; omega
  have hSa : fld b (0 + (q + 1) + q + (r + 1)) 1 (by omega) = crSa q r b := by
    rw [fld_one]; congr 2; ext; simp; omega
  have hB : fld b (0 + (q + 1) + q + (r + 1) + 1) (r + 1) (by omega) = crB q r b := by
    show _ = bitsNat _; unfold fld; congr 1; funext j; congr 1; ext; simp; omega
  have hSb : fld b (0 + (q + 1) + q + (r + 1) + 1 + (r + 1)) 1 (by omega) = crSb q r b := by
    rw [fld_one]; congr 2; ext; simp; omega
  rw [hD, hO, hA, hSa, hB, hSb]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
/-- **The selection program writes the canonical bits** of the selected coefficients. -/
theorem crProg_bits (b : Fin (2 * q + 2 * r + 5) → ZMod 2) :
    LProgBits (crWd q r) (crProg q r) (crO r) (crBits b)
      (PrepG.coefBits r (selA q r b) (selB q r b)) := by
  have hok := crProg_ok q r
  have hlen : (crProg q r).length = 26 := rfl
  have hD : crD q r b < 2 ^ (q + 1) := bitsNat_lt _
  have hO : crOf q r b < 2 ^ q := bitsNat_lt _
  have hA := magAt_lt r (2 * q + 1) b (by omega)
  have hB := magAt_lt r (2 * q + r + 3) b (by omega)
  have hsa01 : crSa q r b = 0 ∨ crSa q r b = 1 := bit01 _
  have hsb01 : crSb q r b = 0 ∨ crSb q r b = 1 := bit01 _
  have hcmp : (crOf q r b < crD q r b) ↔ (crOf q r b : ℤ) < crD q r b := by
    constructor <;> intro h <;> exact_mod_cast h
  -- the integer fields, as opaque numbers
  obtain ⟨D, hDdef⟩ : ∃ D : ℤ, D = (crD q r b : ℤ) := ⟨_, rfl⟩
  obtain ⟨O, hOdef⟩ : ∃ O : ℤ, O = (crOf q r b : ℤ) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℤ, A = (crA q r b : ℤ) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ, B = (crB q r b : ℤ) := ⟨_, rfl⟩
  obtain ⟨sa, hsadef⟩ : ∃ sa : ℤ, sa = (crSa q r b : ℤ) := ⟨_, rfl⟩
  obtain ⟨sb, hsbdef⟩ : ∃ sb : ℤ, sb = (crSb q r b : ℤ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  have hO0 : 0 ≤ O := by rw [hOdef]; positivity
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hDz : D < 2 ^ (q + 1) := by rw [hDdef]; exact_mod_cast hD
  have hOz : O < 2 ^ q := by rw [hOdef]; exact_mod_cast hO
  have hAz : A < 2 ^ (r + 1) := by rw [hAdef]; exact_mod_cast hA
  have hBz : B < 2 ^ (r + 1) := by rw [hBdef]; exact_mod_cast hB
  have hsa' : sa = 0 ∨ sa = 1 := by rcases hsa01 with h | h <;> simp [hsadef, h]
  have hsb' : sb = 0 ∨ sb = 1 := by rcases hsb01 with h | h <;> simp [hsbdef, h]
  have hsa0 : 0 ≤ sa := by rcases hsa' with h | h <;> omega
  have hsb0 : 0 ≤ sb := by rcases hsb' with h | h <;> omega
  have hsa2 : sa < 2 ^ 1 := by rcases hsa' with h | h <;> rw [h] <;> norm_num
  have hsb2 : sb < 2 ^ 1 := by rcases hsb' with h | h <;> rw [h] <;> norm_num
  obtain ⟨Va, hVa⟩ : ∃ Va : ℤ, Va = A + 2 ^ (r + 1) * sa := ⟨_, rfl⟩
  obtain ⟨Vb, hVb⟩ : ∃ Vb : ℤ, Vb = B + 2 ^ (r + 1) * sb := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2 : ℤ, T2 = Va + 2 ^ (r + 2) * Vb := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℤ, T1 = O + 2 ^ q * T2 := ⟨_, rfl⟩
  have hVa0 : 0 ≤ Va := by rw [hVa]; positivity
  have hVb0 : 0 ≤ Vb := by rw [hVb]; positivity
  have hT20 : 0 ≤ T2 := by rw [hT2]; positivity
  have hT10 : 0 ≤ T1 := by rw [hT1]; positivity
  have hVaz : Va < 2 ^ (r + 2) := by rw [hVa]; exact pack_lt hAz hsa2
  have hVbz : Vb < 2 ^ (r + 2) := by rw [hVb]; exact pack_lt hBz hsb2
  have hT2z : T2 < 2 ^ (r + 2 + (r + 2)) := by rw [hT2]; exact pack_lt hVaz hVbz
  have hT1z : T1 < 2 ^ (q + (r + 2 + (r + 2))) := by rw [hT1]; exact pack_lt hOz hT2z
  have hVz : D + 2 ^ (q + 1) * T1 < 2 ^ (q + 1 + (q + (r + 2 + (r + 2)))) := pack_lt hDz hT1z
  -- the values of the variables
  set v := wordsZ (crBits b) with hv
  set F := lletsEval (crProg q r) v 1 with hF
  have hfix : ∀ j (hj : j < 26), F (1 + j) =
      ((crProg q r)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => lletsEval_fix _ _ _ hok j _
  have f0 : F 0 = D + 2 ^ (q + 1) * T1 := by
    rw [hF, lletsEval_lt _ _ _ (by norm_num), hT1, hT2, hVa, hVb, hDdef, hOdef, hAdef, hBdef,
      hsadef, hsbdef]
    exact cr_word b
  have e1 : F 1 = T1 := by
    rw [hfix 0 (by omega)]; show F 0 / 2 ^ (q + 1) = _; rw [f0, low_split hD0 hDz]
  have e2 : F 2 = T1 * 2 ^ (q + 1) := by
    rw [hfix 1 (by omega)]; show F 1 * 2 ^ (q + 1) = _; rw [e1]
  have e3 : F 3 = D := by
    rw [hfix 2 (by omega)]; show F 0 - F 2 = _; rw [f0, e2]; ring
  have e4 : F 4 = T2 := by
    rw [hfix 3 (by omega)]; show F 1 / 2 ^ q = _; rw [e1, hT1, low_split hO0 hOz]
  have e5 : F 5 = T2 * 2 ^ q := by
    rw [hfix 4 (by omega)]; show F 4 * 2 ^ q = _; rw [e4]
  have e6 : F 6 = O := by
    rw [hfix 5 (by omega)]; show F 1 - F 5 = _; rw [e1, e5, hT1]; ring
  have e7 : F 7 = Vb := by
    rw [hfix 6 (by omega)]; show F 4 / 2 ^ (r + 2) = _; rw [e4, hT2, low_split hVa0 hVaz]
  have e8 : F 8 = Vb * 2 ^ (r + 2) := by
    rw [hfix 7 (by omega)]; show F 7 * 2 ^ (r + 2) = _; rw [e7]
  have e9 : F 9 = Va := by
    rw [hfix 8 (by omega)]; show F 4 - F 8 = _; rw [e4, e8, hT2]; ring
  have hdc : (O - D) / 2 ^ (q + 1) = if crOf q r b < crD q r b then -1 else 0 := by
    split_ifs with h
    · have : O < D := by rw [hOdef, hDdef]; exact hcmp.1 h
      exact ediv_pow_neg_one (by omega) (by
        have : (2 : ℤ) ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
        omega)
    · have : D ≤ O := by
        rw [hOdef, hDdef]; exact not_lt.1 (fun h' => h (hcmp.2 h'))
      exact Int.ediv_eq_zero_of_lt (by omega) (by
        have : (2 : ℤ) ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
        omega)
  have e10 : F 10 = if crOf q r b < crD q r b then 1 else 0 := by
    rw [hfix 9 (by omega)]; show 0 - (F 6 - F 3) / 2 ^ (q + 1) = _
    rw [e6, e3, hdc]; split_ifs <;> simp
  have e11 : F 11 = sa := by
    rw [hfix 10 (by omega)]; show F 9 / 2 ^ (r + 1) = _; rw [e9, hVa, low_split hA0 hAz]
  have e12 : F 12 = sa * 2 ^ (r + 1) := by
    rw [hfix 11 (by omega)]; show F 11 * 2 ^ (r + 1) = _; rw [e11]
  have e13 : F 13 = A := by
    rw [hfix 12 (by omega)]; show F 9 - F 12 = _; rw [e9, e12, hVa]; ring
  have e14 : F 14 = if 1 ≤ crA q r b then 1 else 0 := by
    rw [hfix 13 (by omega)]; show 1 + (F 13 - 1) / 2 ^ (r + 1) = _
    rw [e13, hAdef, nz_eval hA]
  have e15 : F 15 = if sval (crA q r b) (crSa q r b) < 0 then 1 else 0 := by
    rw [hfix 14 (by omega)]; show (F 11 + F 14) / 2 = _
    rw [e11, e14, hsadef, sign_and hsa01]
  have e16 : F 16 = sb := by
    rw [hfix 15 (by omega)]; show F 7 / 2 ^ (r + 1) = _; rw [e7, hVb, low_split hB0 hBz]
  have e17 : F 17 = sb * 2 ^ (r + 1) := by
    rw [hfix 16 (by omega)]; show F 16 * 2 ^ (r + 1) = _; rw [e16]
  have e18 : F 18 = B := by
    rw [hfix 17 (by omega)]; show F 7 - F 17 = _; rw [e7, e17, hVb]; ring
  have e19 : F 19 = if 1 ≤ crB q r b then 1 else 0 := by
    rw [hfix 18 (by omega)]; show 1 + (F 18 - 1) / 2 ^ (r + 1) = _
    rw [e18, hBdef, nz_eval hB]
  have e20 : F 20 = if sval (crB q r b) (crSb q r b) < 0 then 1 else 0 := by
    rw [hfix 19 (by omega)]; show (F 16 + F 19) / 2 = _
    rw [e16, e19, hsbdef, sign_and hsb01]
  have e21 : F 21 = 2 ^ r := by rw [hfix 20 (by omega)]; rfl
  have e22 : F 22 = 0 := by rw [hfix 21 (by omega)]; rfl
  have hc1 : crOf q r b < crD q r b → F 10 % 2 = 1 := fun hc => by
    rw [e10, ite_eq_left hc]; rfl
  have hc0 : ¬ crOf q r b < crD q r b → ¬ F 10 % 2 = 1 := fun hc => by
    rw [e10, ite_eq_right hc]; decide
  have e23 : F 23 = ((selA q r b).natAbs : ℤ) := by
    rw [hfix 22 (by omega)]; show (if F 10 % 2 = 1 then F 13 else F 21) = _
    rw [e13, e21, selA]
    by_cases hc : crOf q r b < crD q r b
    · rw [ite_eq_left (hc1 hc), ite_eq_left hc, sval_natAbs, hAdef]
    · rw [ite_eq_right (hc0 hc), ite_eq_right hc]; simp
  have e24 : F 24 = ((selB q r b).natAbs : ℤ) := by
    rw [hfix 23 (by omega)]; show (if F 10 % 2 = 1 then F 18 else F 22) = _
    rw [e18, e22, selB]
    by_cases hc : crOf q r b < crD q r b
    · rw [ite_eq_left (hc1 hc), ite_eq_left hc, sval_natAbs, hBdef]
    · rw [ite_eq_right (hc0 hc), ite_eq_right hc]; simp
  have e25 : F 25 = if selA q r b < 0 then 1 else 0 := by
    rw [hfix 24 (by omega)]; show (if F 10 % 2 = 1 then F 15 else F 22) = _
    rw [e15, e22, selA]
    by_cases hc : crOf q r b < crD q r b
    · rw [ite_eq_left (hc1 hc), ite_eq_left hc]
    · rw [ite_eq_right (hc0 hc), ite_eq_right hc,
        ite_eq_right (not_lt.2 (by positivity : (0 : ℤ) ≤ 2 ^ r))]
  have e26 : F 26 = if selB q r b < 0 then 1 else 0 := by
    rw [hfix 25 (by omega)]; show (if F 10 % 2 = 1 then F 20 else F 22) = _
    rw [e20, e22, selB]
    by_cases hc : crOf q r b < crD q r b
    · rw [ite_eq_left (hc1 hc), ite_eq_left hc]
    · rw [ite_eq_right (hc0 hc), ite_eq_right hc, ite_eq_right (lt_irrefl 0)]
  have hdA : (A - 1) / 2 ^ (r + 1) = (if 1 ≤ crA q r b then 1 else 0) - 1 := by
    rw [hAdef, ← nz_eval hA]; ring
  have hdB : (B - 1) / 2 ^ (r + 1) = (if 1 ≤ crB q r b then 1 else 0) - 1 := by
    rw [hBdef, ← nz_eval hB]; ring
  -- the bounds used by the range conditions
  have hM : (2 : ℤ) ^ (q + 1 + (q + (r + 2 + (r + 2)))) ≤ 2 ^ (2 * q + 2 * r + 6) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have pq1 : (2 : ℤ) ^ (q + 1) ≤ 2 ^ (2 * q + 2 * r + 6) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have pr1 : (2 : ℤ) ^ (r + 1) ≤ 2 ^ (2 * q + 2 * r + 6) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have pr0 : (2 : ℤ) ^ r ≤ 2 ^ (2 * q + 2 * r + 6) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have p0 : (0 : ℤ) < 2 ^ r := by positivity
  have hT1b : T1 ≤ D + 2 ^ (q + 1) * T1 := le_pack_high hD0 hT10
  have hT1q : T1 * 2 ^ (q + 1) ≤ D + 2 ^ (q + 1) * T1 := shl_le_pack hD0
  have hT2b : T2 ≤ T1 := by rw [hT1]; exact le_pack_high hO0 hT20
  have hT2q : T2 * 2 ^ q ≤ T1 := by rw [hT1]; exact shl_le_pack hO0
  have hVab : Va ≤ T2 := by rw [hT2]; exact le_pack_low hVb0
  have hVbb : Vb ≤ T2 := by rw [hT2]; exact le_pack_high hVa0 hVb0
  have hVb2 : Vb * 2 ^ (r + 2) ≤ T2 := by rw [hT2]; exact shl_le_pack hVa0
  have hAVa : A ≤ Va := by rw [hVa]; exact le_pack_low hsa0
  have hsaV : sa * 2 ^ (r + 1) ≤ Va := by rw [hVa]; exact shl_le_pack hA0
  have hBVb : B ≤ Vb := by rw [hVb]; exact le_pack_low hsb0
  have hsbV : sb * 2 ^ (r + 1) ≤ Vb := by rw [hVb]; exact shl_le_pack hB0
  have c1 : T1 * 2 ^ (q + 1) = 2 ^ (q + 1) * T1 := mul_comm _ _
  have c2 : T2 * 2 ^ q = 2 ^ q * T2 := mul_comm _ _
  have c3 : Vb * 2 ^ (r + 2) = 2 ^ (r + 2) * Vb := mul_comm _ _
  have c4 : sa * 2 ^ (r + 1) = 2 ^ (r + 1) * sa := mul_comm _ _
  have c5 : sb * 2 ^ (r + 1) = 2 ^ (r + 1) * sb := mul_comm _ _
  have n1 : 0 ≤ T1 * 2 ^ (q + 1) := by positivity
  have n2 : 0 ≤ T2 * 2 ^ q := by positivity
  have n3 : 0 ≤ Vb * 2 ^ (r + 2) := by positivity
  have n4 : 0 ≤ sa * 2 ^ (r + 1) := by positivity
  have n5 : 0 ≤ sb * 2 ^ (r + 1) := by positivity
  have hN4 : (4 : ℤ) ≤ 2 ^ (2 * q + 2 * r + 6) := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * q + 2 * r + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hall : ∀ x ∈ crProg q r, x.AllIn (crWd q r) F := by
    simp only [crProg, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    simp only [LE.AllIn, WExp.AllIn, WExp.eval, inRange_cr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [f0, low_split hD0 hDz]; omega
    · rw [e1]; omega
    · rw [f0, e2]; omega
    · rw [e1, hT1, low_split hO0 hOz, ← hT1]; omega
    · rw [e4]; omega
    · rw [e1, e5]; omega
    · rw [e4, hT2, low_split hVa0 hVaz, ← hT2]; omega
    · rw [e7]; omega
    · rw [e4, e8]; omega
    · rw [e6, e3, hdc]; split_ifs <;> omega
    · rw [e9, hVa, low_split hA0 hAz, ← hVa]; omega
    · rw [e11]; omega
    · rw [e9, e12]; omega
    · rw [e13, hdA]; split_ifs <;> omega
    · rw [e11, e14]; rcases hsa' with h | h <;> rw [h] <;> split_ifs <;> norm_num <;> omega
    · rw [e7, hVb, low_split hB0 hBz, ← hVb]; omega
    · rw [e16]; omega
    · rw [e7, e17]; omega
    · rw [e18, hdB]; split_ifs <;> omega
    · rw [e16, e19]; rcases hsb' with h | h <;> rw [h] <;> split_ifs <;> norm_num <;> omega
    · omega
    · norm_num
    · rw [e10, e13, e21]; split_ifs <;> omega
    · rw [e10, e18, e22]; split_ifs <;> norm_num <;> omega
    · rw [e10, e15, e22]; split_ifs <;> norm_num <;> omega
    · rw [e10, e20, e22]; split_ifs <;> norm_num <;> omega
  refine ⟨LLetsIn_of_fix _ _ _ _ hok fun j hj => hall _ (List.getElem_mem hj), fun j => ?_⟩
  have hj := j.2
  simp only [crO]
  by_cases h1 : (j : ℕ) < r + 1
  · rw [ite_eq_left h1]
    dsimp only
    refine ⟨by simp [crProg], by unfold crWd; omega, by rw [← hF, e23]; positivity, ?_⟩
    rw [← hF, e23, Int.toNat_natCast]
    simp only [PrepG.coefBits, ite_eq_left h1]
    rw [CoefG.zbit_val]
  · rw [ite_eq_right h1]
    by_cases h2 : (j : ℕ) < 2 * r + 2
    · rw [ite_eq_left h2]
      dsimp only
      refine ⟨by simp [crProg], by unfold crWd; omega, by rw [← hF, e24]; positivity, ?_⟩
      rw [← hF, e24, Int.toNat_natCast]
      simp only [PrepG.coefBits, ite_eq_right h1, ite_eq_left h2]
      rw [CoefG.zbit_val]
    · rw [ite_eq_right h2]
      by_cases h3 : (j : ℕ) = 2 * r + 2
      · rw [ite_eq_left h3]
        dsimp only
        refine ⟨by simp [crProg], by unfold crWd; omega, ?_, ?_⟩
        · rw [← hF, e25]; split_ifs <;> norm_num
        · rw [← hF, e25]
          simp only [PrepG.coefBits, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          split_ifs <;> rfl
      · rw [ite_eq_right h3]
        dsimp only
        refine ⟨by simp [crProg], by unfold crWd; omega, ?_, ?_⟩
        · rw [← hF, e26]; split_ifs <;> norm_num
        · rw [← hF, e26]
          simp only [PrepG.coefBits, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          split_ifs <;> rfl

end Cr

end PrepGW

end Refined

end LinearQuerySynthesis
