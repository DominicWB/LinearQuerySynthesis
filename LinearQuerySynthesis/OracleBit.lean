/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Transport
import LinearQuerySynthesis.EvalDyadic
import LinearQuerySynthesis.Exec.RowCost

/-!
# The executable oracle bit on binary addresses

The synthesis circuit is moved to binary addresses, and its Boolean oracle becomes one explicit,
executable function `Prm.oracleBit n p Uin a` of a bounded-precision input matrix `Uin` and a
binary address `a`.

**Inputs.** An entry of the input matrix is a dyadic Gaussian number `(a + b i)/2^E` with integer
numerators at the fixed precision `E = 800(n+p+1)` (`DyC E`). Rounding any unitary gives a valid
input (`DyC.norm_round_sub`), and every valid input has numerators of absolute value at most
`2^{E+1}` (`DyC.bounded`), so an input entry is two `(E + 3)`-bit signed integers.

**Addresses.** An address is a word of `width n p = K₁ + K₂ + addrW` bits:

* bits `0, …, K₁ + K₂ - 1` are the *mask* (the word buffer of the compiled circuit);
* the remaining `addrW = ⌈log₂((8(J+1)+1)·2^n·c_R)⌉` bits are the little-endian binary digits of
  `v = r + c_R (u + 2^n τ)`, where `τ = 8 j + k` is the lookup site `(j, k)` (`τ = 8(J+1)` for the
  idle tag), `u` the data index and `r < c_R` the number of the register value.

Register values are numbered level by level (`cRB`, `WB` of `Evaluator.lean`): at a stage the
encoder registers come first in the `Enum` order and the child's number is the remainder modulo
the child's count. Labels, tags and interval records inside the words are the explicit codes of
`Enum.lean` (`enumCode`, `zcode`), the phase-grid decoder is the Newton-identity decoder
`Exec.decodeQ` with its re-encoding check, and the row records are built from integer interval
lengths (`Exec.rowRecsQ`).

**The bit** (`oracleN`): with `τ = ⌊v/(2^n c_R)⌋` and `r = v mod c_R`, the bit is the parity of the
word `W(τ, r)` of the explicit word function `WTop` under the mask, and `0` for the idle tag.

* `oracleN_addrMap`: on the image of the injective address map `addrMap`, `oracleN` is the tagged
  oracle of the compiled circuit.
* `topBit_of_levelSpecG`: the top of the recursion on binary addresses, for any evaluator.
* **`oracle_synthesis_bit`**: one oracle circuit `C` on `width n p`-bit addresses, with at most
  `4680 n + 106` queries, such that for every unitary `U` and every input `Uin` with entries
  within `2^{-800(n+p+1)}` of those of `U`, the channel of `C[oracleBit n p Uin]` is within
  diamond norm `2^{-p}` of `ρ ↦ U ρ U†`.
* `top_rowsC_cost`: the counted row choice of the top stage (`Exec/RowCost.lean`) for such an input
  costs `O(2^{4n} n (n + p)²)` bit operations.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

/-! ### Binary addresses -/

section Addr

variable {J K N cR : ℕ}

/-- The number of a tag: `8 j + k` for the lookup site `(j, k)` (the `Enum` order of
`Fin (J + 1) × Fin 8`), and `8 (J + 1)` for the idle tag. -/
def tagIdx (J : ℕ) : Option (Fin (J + 1) × Fin 8) → ℕ
  | none => (J + 1) * 8
  | some t => (Enum.equiv t : ℕ)

theorem tagIdx_some (t : Fin (J + 1) × Fin 8) : tagIdx J (some t) = 8 * t.1 + t.2 := by
  simp only [tagIdx, Enum.equiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    finProdFinEquiv_apply_val, Equiv.refl_apply, Enum.card_fin]
  ring

theorem tagIdx_some_lt (t : Fin (J + 1) × Fin 8) : tagIdx J (some t) < (J + 1) * 8 :=
  (Enum.equiv t).isLt

theorem tagIdx_le (o : Option (Fin (J + 1) × Fin 8)) : tagIdx J o ≤ (J + 1) * 8 := by
  cases o with
  | none => exact le_rfl
  | some t => exact (tagIdx_some_lt t).le

theorem tagIdx_injective : Function.Injective (tagIdx J) := by
  intro o o' h
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some t' => exact absurd h (ne_of_gt (tagIdx_some_lt t'))
  | some t =>
    cases o' with
    | none => exact absurd h (ne_of_lt (tagIdx_some_lt t))
    | some t' => exact congrArg some (Enum.equiv.injective (Fin.ext h))

/-- The width of the tag-and-register field of a binary address. -/
def addrW (J N cR : ℕ) : ℕ := Nat.clog 2 (((J + 1) * 8 + 1) * (N * cR))

theorem addrW_le {J m cR w : ℕ} (h : cR ≤ 2 ^ w) :
    addrW J (2 ^ m) cR ≤ Nat.clog 2 ((J + 1) * 8 + 1) + m + w := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_add]
  calc ((J + 1) * 8 + 1) * (2 ^ m * cR) ≤ 2 ^ Nat.clog 2 ((J + 1) * 8 + 1) * (2 ^ m * 2 ^ w) :=
        Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) _) (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

variable {R : Type}

/-- The number coding the tag, the data index and the register of an address:
`v = r + c_R (u + N τ)`. -/
def addrCode (encR : R ≃ Fin cR) (a : CAddr (Fin (J + 1) × Fin 8) K (Fin N × R)) : ℕ :=
  (encR a.2.2.2 : ℕ) + cR * ((a.2.2.1 : ℕ) + N * tagIdx J a.2.1)

theorem addrCode_mod (encR : R ≃ Fin cR) (a : CAddr (Fin (J + 1) × Fin 8) K (Fin N × R)) :
    addrCode encR a % cR = encR a.2.2.2 := by
  unfold addrCode
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (encR _).isLt]

theorem addrCode_div (encR : R ≃ Fin cR) (a : CAddr (Fin (J + 1) × Fin 8) K (Fin N × R)) :
    addrCode encR a / cR = a.2.2.1 + N * tagIdx J a.2.1 := by
  unfold addrCode
  have hc : 0 < cR := lt_of_le_of_lt (Nat.zero_le _) (encR a.2.2.2).isLt
  rw [Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt (encR _).isLt, zero_add]

theorem addrCode_tag (encR : R ≃ Fin cR) (a : CAddr (Fin (J + 1) × Fin 8) K (Fin N × R)) :
    addrCode encR a / (N * cR) = tagIdx J a.2.1 := by
  rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul, addrCode_div]
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) a.2.2.1.isLt
  rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt a.2.2.1.isLt, zero_add]

theorem addrCode_lt (encR : R ≃ Fin cR) (a : CAddr (Fin (J + 1) × Fin 8) K (Fin N × R)) :
    addrCode encR a < ((J + 1) * 8 + 1) * (N * cR) := by
  unfold addrCode
  have h1 := (encR a.2.2.2).isLt
  have h2 := a.2.2.1.isLt
  have h3 := tagIdx_le a.2.1
  calc (encR a.2.2.2 : ℕ) + cR * ((a.2.2.1 : ℕ) + N * tagIdx J a.2.1)
      < cR + cR * ((a.2.2.1 : ℕ) + N * tagIdx J a.2.1) := Nat.add_lt_add_right h1 _
    _ = cR * ((a.2.2.1 : ℕ) + 1 + N * tagIdx J a.2.1) := by ring
    _ ≤ cR * (N + N * tagIdx J a.2.1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.succ_le_of_lt h2) _)
    _ = cR * N * (tagIdx J a.2.1 + 1) := by ring
    _ ≤ cR * N * ((J + 1) * 8 + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = ((J + 1) * 8 + 1) * (N * cR) := by ring

theorem addrCode_lt_pow (encR : R ≃ Fin cR) (a : CAddr (Fin (J + 1) × Fin 8) K (Fin N × R)) :
    addrCode encR a < 2 ^ addrW J N cR :=
  (addrCode_lt encR a).trans_le (Nat.le_pow_clog (by norm_num) _)

theorem addrCode_inj (encR : R ≃ Fin cR) {a a' : CAddr (Fin (J + 1) × Fin 8) K (Fin N × R)}
    (h : addrCode encR a = addrCode encR a') : a.2 = a'.2 := by
  have h1 : a.2.2.2 = a'.2.2.2 := by
    have e := addrCode_mod encR a
    rw [h, addrCode_mod] at e
    exact encR.injective (Fin.ext e.symm)
  have h3 : a.2.1 = a'.2.1 := by
    have e := addrCode_tag encR a
    rw [h, addrCode_tag] at e
    exact tagIdx_injective e.symm
  have h2 : a.2.2.1 = a'.2.2.1 := by
    have e := addrCode_div encR a
    rw [h, addrCode_div, h3] at e
    apply Fin.ext
    omega
  exact Prod.ext h3 (Prod.ext h2 h1)

/-- **The binary address** of an address of the compiled circuit: the word buffer, followed by the
binary digits of `addrCode`. -/
def addrMap (encR : R ≃ Fin cR) (a : CAddr (Fin (J + 1) × Fin 8) K (Fin N × R)) :
    Fin (K + addrW J N cR) → ZMod 2 :=
  Fin.append a.1 (natBits (addrW J N cR) (addrCode encR a))

theorem addrMap_injective (encR : R ≃ Fin cR) :
    Function.Injective (addrMap (J := J) (K := K) (N := N) encR) := by
  intro a a' h
  have h1 : a.1 = a'.1 := funext fun i => by
    have e := congrFun h (Fin.castAdd _ i)
    simpa [addrMap] using e
  have h2 : natBits (addrW J N cR) (addrCode encR a) =
      natBits (addrW J N cR) (addrCode encR a') := funext fun i => by
    have e := congrFun h (Fin.natAdd K i)
    simpa [addrMap] using e
  exact Prod.ext h1 (addrCode_inj encR
    (natBits_injOn (addrCode_lt_pow encR a) (addrCode_lt_pow encR a') h2))

end Addr

/-! ### The Boolean oracle on binary addresses -/

section Oracle

/-- **The Boolean oracle on binary addresses.** The first `K` bits of `b` are the mask and the
remaining `addrW J N cR` bits the binary number `v`; with the tag `τ = ⌊v/(N c_R)⌋` and the register
number `r = v mod c_R`, the bit is the parity `W(τ, r) · mask` of the word of site `τ` and register
`r`, and `0` when `τ` is the idle tag. -/
def oracleN (J K N cR : ℕ) (Wd : Fin (J + 1) × Fin 8 → ℕ → Fin K → ZMod 2)
    (b : Fin (K + addrW J N cR) → ZMod 2) : ZMod 2 :=
  let v := bitsNat fun i : Fin (addrW J N cR) => b (Fin.natAdd K i)
  if h : v / (N * cR) < (J + 1) * 8 then
    dot (Wd (Enum.equiv.symm ⟨v / (N * cR), h⟩) (v % cR)) fun i : Fin K => b (Fin.castAdd _ i)
  else 0

variable {J K N cR : ℕ} {R : Type}

theorem dot_zero_left {k : ℕ} (y : Fin k → ZMod 2) : dot 0 y = 0 := by
  simp [dot]

/-- **The binary oracle is the tagged oracle** on the image of the address map. -/
theorem oracleN_addrMap (Wd : Fin (J + 1) × Fin 8 → ℕ → Fin K → ZMod 2) (encR : R ≃ Fin cR)
    (a : CAddr (Fin (J + 1) × Fin 8) K (Fin N × R)) :
    oracleN J K N cR Wd (addrMap encR a) = tagOracle (fun t y => Wd t (encR y.2)) a := by
  have hv : (bitsNat fun i : Fin (addrW J N cR) => addrMap encR a (Fin.natAdd K i)) =
      addrCode encR a := by
    have e : (fun i : Fin (addrW J N cR) => addrMap encR a (Fin.natAdd K i)) =
        natBits _ (addrCode encR a) := funext fun i => by simp [addrMap]
    rw [e, bitsNat_natBits (addrCode_lt_pow encR a)]
  have hm : (fun i : Fin K => addrMap encR a (Fin.castAdd _ i)) = a.1 :=
    funext fun i => by simp [addrMap]
  have htag := addrCode_tag encR a
  have hmod := addrCode_mod encR a
  unfold oracleN
  simp only [hv, hm]
  obtain ⟨mask, ot, u, r⟩ := a
  cases ot with
  | none =>
    have hn : ¬ addrCode encR (mask, ((none : Option (Fin (J + 1) × Fin 8)), u, r)) / (N * cR) <
        (J + 1) * 8 := by rw [htag]; exact lt_irrefl _
    rw [dite_eq_right hn]
    simp [tagOracle, wordFn, tagWord, dot_zero_left]
  | some t =>
    have hs : addrCode encR (mask, (some t, u, r)) / (N * cR) < (J + 1) * 8 := by
      rw [htag]; exact tagIdx_some_lt t
    rw [dite_eq_left hs]
    have ht : (Enum.equiv.symm ⟨addrCode encR (mask, (some t, u, r)) / (N * cR), hs⟩ :
        Fin (J + 1) × Fin 8) = t := by
      rw [Equiv.symm_apply_eq]
      exact Fin.ext htag
    rw [ht, hmod]
    rfl

/-- **What the oracle bit is**: at the binary address with mask `m` and number
`v = r + c_R (u + N τ(t))` for a lookup site `t`, a data index `u < N` and a register number
`r < c_R`, the bit is the parity `W(t, r) · m`. -/
theorem oracleN_apply (Wd : Fin (J + 1) × Fin 8 → ℕ → Fin K → ZMod 2) (m : Fin K → ZMod 2)
    (t : Fin (J + 1) × Fin 8) {u r : ℕ} (hu : u < N) (hr : r < cR) :
    oracleN J K N cR Wd (Fin.append m (natBits (addrW J N cR)
      (r + cR * (u + N * tagIdx J (some t))))) = dot (Wd t r) m :=
  oracleN_addrMap (N := N) Wd (Equiv.refl (Fin cR)) (m, (some t, (⟨u, hu⟩, ⟨r, hr⟩)))

/-- At the idle tag the oracle bit is `0`. -/
theorem oracleN_idle (Wd : Fin (J + 1) × Fin 8 → ℕ → Fin K → ZMod 2) (m : Fin K → ZMod 2)
    {u r : ℕ} (hu : u < N) (hr : r < cR) :
    oracleN J K N cR Wd (Fin.append m (natBits (addrW J N cR)
      (r + cR * (u + N * ((J + 1) * 8))))) = 0 := by
  have e := oracleN_addrMap (N := N) Wd (Equiv.refl (Fin cR)) (m, (none, (⟨u, hu⟩, ⟨r, hr⟩)))
  refine e.trans ?_
  simp [tagOracle, wordFn, tagWord, dot_zero_left]

end Oracle

/-! ### The top of the recursion on binary addresses -/

section TopBit

/-- The cardinality relation of a register splitting. -/
theorem card_reg_eq {A Wk : Type} [Fintype A] [Fintype Wk] {N : ℕ}
    (e : (A × ZMod 2) × Unit ≃ Fin N × Wk) : Fintype.card A * 2 = N * Fintype.card Wk := by
  have := Fintype.card_congr e
  simpa [Fintype.card_prod] using this

variable {J L K₁ K₂ : ℕ}

/-- **The top of the recursion on binary addresses, for any evaluator**: one oracle circuit on
`(K₁ + K₂ + addrW)`-bit addresses with `26 J + 106` queries whose channel with the binary oracle
`oracleN` of the words `W o` is within diamond norm `4α` of `U` for every unitary `U` and every
output `o` with `good U o`. The data register is `Fin (2^m)`, the workspace the remaining
`K₁ + K₂ + addrW + 1 - m` qubits. -/
theorem topBit_of_levelSpecG {m w : ℕ} {α : ℝ} {Tr : Type}
    {good : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ → Tr → Prop} {cR : ℕ}
    {W : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2}
    (h : LevelSpecG J L K₁ K₂ J (2 ^ m) α w Tr good cR W)
    (hm : m ≤ K₁ + K₂ + addrW J (2 ^ m) cR + 1) :
    ∃ (w₀ : Fin (2 ^ (K₁ + K₂ + addrW J (2 ^ m) cR + 1 - m)))
      (eR : ((Fin (K₁ + K₂ + addrW J (2 ^ m) cR) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ m) × Fin (2 ^ (K₁ + K₂ + addrW J (2 ^ m) cR + 1 - m)))
      (C : OCirc (Fin (K₁ + K₂ + addrW J (2 ^ m) cR) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries = 26 * J + 106 ∧ cR ≤ 2 ^ w ∧
      ∀ U : unitaryGroup (Fin (2 ^ m)) ℂ, ∀ o : Tr, good U o →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (oracleN J (K₁ + K₂) (2 ^ m) cR (W o))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (4 * α) := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  obtain ⟨R, iR, jR, encR, Wk, iW, jW, w₀, eR, C, hcR, hCU, hCq, hC⟩ :=
    topTag_of_levelSpecG h
  set Wa := addrW J (2 ^ m) cR with hWa
  have hι := addrMap_injective (J := J) (K := K₁ + K₂) (N := 2 ^ m) encR
  have hA : Fintype.card (CAddr (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin (2 ^ m) × R)) ≤
      2 ^ (K₁ + K₂ + Wa) := by
    have e := Fintype.card_le_of_injective _ hι
    rwa [card_word] at e
  have hpow : 2 ^ (K₁ + K₂ + Wa + 1) = 2 ^ m * 2 ^ (K₁ + K₂ + Wa + 1 - m) := by
    rw [← pow_add]; congr 1; omega
  have hcard : Fintype.card (((Fin (K₁ + K₂ + Wa) → ZMod 2) × ZMod 2) × Unit) =
      2 ^ m * Fintype.card (Fin (2 ^ (K₁ + K₂ + Wa + 1 - m))) := by
    rw [Fintype.card_prod, Fintype.card_prod, card_word, ZMod.card, Fintype.card_unit,
      Fintype.card_fin, mul_one, ← pow_succ, hpow]
  have hWk : Fintype.card Wk ≤ Fintype.card (Fin (2 ^ (K₁ + K₂ + Wa + 1 - m))) := by
    have e := card_reg_eq eR
    rw [Fintype.card_fin]
    have hle : 2 ^ m * Fintype.card Wk ≤ 2 ^ m * 2 ^ (K₁ + K₂ + Wa + 1 - m) := by
      rw [← e, ← hpow, pow_succ]
      exact Nat.mul_le_mul_right _ hA
    exact Nat.le_of_mul_le_mul_left hle (by positivity)
  obtain ⟨eR', w₀', hT⟩ := transport_channel hι C eR w₀ hcard hWk
  refine ⟨w₀', eR', C.transport (addrMap encR), transport_isUnitary hι hCU,
    by rw [transport_queries]; exact hCq, ?_, fun U o ho => hT _ _ _ ?_⟩
  · have e := Fintype.card_congr encR
    rw [Fintype.card_fin] at e
    omega
  · have hf : (oracleN J (K₁ + K₂) (2 ^ m) cR (W o)) ∘ addrMap encR =
        tagOracle fun t y => W o t (encR y.2) :=
      funext fun a => oracleN_addrMap (W o) encR a
    rw [hf]
    exact hC U o ho

end TopBit

/-! ### Bounded-precision inputs -/

/-- A dyadic Gaussian number `(re + im i)/2^E` with integer numerators: an entry of the input
matrix at the fixed precision `E`. -/
structure DyC (E : ℕ) where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace DyC

variable {E : ℕ}

/-- The Gaussian rational of a dyadic entry. -/
def toQC (x : DyC E) : Exec.QC := ⟨(x.re : ℚ) / 2 ^ E, (x.im : ℚ) / 2 ^ E⟩

/-- The complex number of a dyadic entry. -/
noncomputable def toC (x : DyC E) : ℂ := Exec.QC.toC x.toQC

theorem toC_re (x : DyC E) : x.toC.re = (x.re : ℝ) / 2 ^ E := by
  simp [toC, toQC, Exec.QC.toC]

theorem toC_im (x : DyC E) : x.toC.im = (x.im : ℝ) / 2 ^ E := by
  simp [toC, toQC, Exec.QC.toC]

/-- Rounding a complex number to the grid `2^{-E}(ℤ + ℤ i)`. -/
noncomputable def round (z : ℂ) : DyC E :=
  ⟨_root_.round (z.re * 2 ^ E), _root_.round (z.im * 2 ^ E)⟩

theorem abs_round_div_sub (x : ℝ) :
    |((_root_.round (x * 2 ^ E) : ℤ) : ℝ) / 2 ^ E - x| ≤ 1 / 2 * (1 / 2 : ℝ) ^ E := by
  have hE : (0 : ℝ) < 2 ^ E := by positivity
  have h1 := abs_sub_round (x * 2 ^ E)
  have h2 : ((_root_.round (x * 2 ^ E) : ℤ) : ℝ) / 2 ^ E - x =
      -((x * 2 ^ E - _root_.round (x * 2 ^ E)) / 2 ^ E) := by
    field_simp
    ring
  rw [h2, abs_neg, abs_div, abs_of_pos hE, div_le_iff₀ hE]
  calc |x * 2 ^ E - ↑(_root_.round (x * 2 ^ E))| ≤ 1 / 2 := h1
    _ = 1 / 2 * (1 / 2 : ℝ) ^ E * 2 ^ E := by
        rw [mul_assoc, ← mul_pow]; norm_num

/-- **Rounding gives a valid input**: every complex number is within `2^{-E}` of its rounding. -/
theorem norm_round_sub (z : ℂ) : ‖(round z : DyC E).toC - z‖ ≤ (1 / 2 : ℝ) ^ E := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, toC_re, toC_im]
  have h1 := abs_round_div_sub (E := E) z.re
  have h2 := abs_round_div_sub (E := E) z.im
  simp only [round]
  linarith

/-- **Valid inputs have bounded numerators**: an entry within `2^{-E}` of a complex number of norm
at most `1` has numerators of absolute value at most `2^{E+1}`. -/
theorem bounded {x : DyC E} {z : ℂ} (hz : ‖z‖ ≤ 1) (h : ‖x.toC - z‖ ≤ (1 / 2 : ℝ) ^ E) :
    |x.re| ≤ (2 : ℤ) ^ (E + 1) ∧ |x.im| ≤ (2 : ℤ) ^ (E + 1) := by
  have hE : (0 : ℝ) < 2 ^ E := by positivity
  have hE1 : (1 / 2 : ℝ) ^ E ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx : ‖x.toC‖ ≤ 2 := by
    have := norm_sub_norm_le x.toC z
    linarith
  have hre : |(x.re : ℝ)| ≤ 2 ^ (E + 1) := by
    have h1 : |x.toC.re| ≤ 2 := (Complex.abs_re_le_norm _).trans hx
    rw [toC_re, abs_div, abs_of_pos hE, div_le_iff₀ hE] at h1
    rw [pow_succ]; linarith
  have him : |(x.im : ℝ)| ≤ 2 ^ (E + 1) := by
    have h1 : |x.toC.im| ≤ 2 := (Complex.abs_im_le_norm _).trans hx
    rw [toC_im, abs_div, abs_of_pos hE, div_le_iff₀ hE] at h1
    rw [pow_succ]; linarith
  exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

end DyC

/-! ### The oracle bit -/

namespace Prm

variable (n p : ℕ)

/-- The number of register values of the level-`J` circuit. -/
def cRTop : ℕ := cRB (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (d₀ n) (s n) (J n)

/-- The explicit word function of the level-`J` circuit: the word of every lookup site and
register number, for every evaluator output. -/
def WTop : Tree n p → Fin (J n + 1) × Fin 8 → ℕ → Fin (K₁ n p + K₂ n p) → ZMod 2 :=
  WB (J n) (P n p) (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (B n p) (d₀ n) (ok n p).hd0 (s n)
    (J n)

/-- The address width `K₁ + K₂ + ⌈log₂((8(J+1)+1) 2^n c_R)⌉`. -/
abbrev width : ℕ := K₁ n p + K₂ n p + addrW (J n) (2 ^ n) (cRTop n p)

/-- The input precision `E = 800 (n + p + 1)`. -/
def inExp : ℕ := 800 * (n + p + 1)

/-- The input matrix as Gaussian rationals. -/
def inQC (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) Exec.QC :=
  fun i j => (Uin i j).toQC

/-- The binary address with mask `mask` (the first `K₁ + K₂` bits) and number `v` (the
remaining bits). -/
def addrOf (mask v : ℕ) : Fin (width n p) → ZMod 2 :=
  Fin.append (natBits (K₁ n p + K₂ n p) mask) (natBits (addrW (J n) (2 ^ n) (cRTop n p)) v)

/-- The number of the lookup site `t`, the data index `u` and the register number `r`. -/
def addrNum (t : Fin (J n + 1) × Fin 8) (u r : ℕ) : ℕ :=
  r + cRTop n p * (u + 2 ^ n * tagIdx (J n) (some t))

/-- The oracle bit of an evaluator output `o` at the binary address `a`. -/
def oracleOut (o : Tree n p) (a : Fin (width n p) → ZMod 2) : ZMod 2 :=
  oracleN (J n) (K₁ n p + K₂ n p) (2 ^ n) (cRTop n p) (WTop n p o) a

/-- **The oracle bit**: the executable Boolean oracle of the synthesis circuit for the input
matrix `Uin`, at the binary address `a`. The evaluator is `qEval` (exact Gaussian-rational
arithmetic with the dyadic roundings of `EvalDyadic.lean`), the words are `WTop`, and the bit is
read off by `oracleN`. -/
def oracleBit (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (width n p) → ZMod 2) : ZMod 2 :=
  oracleOut n p (qEval n p (inQC n p Uin)) a

/-- **What the oracle bit is**: at the address with mask `mask`, lookup site `t`, data index
`u < 2^n` and register number `r < c_R`, the oracle bit is the parity of the binary word of
`mask` with the word `WTop n p (qEval n p (inQC n p Uin)) t r`. -/
theorem oracleBit_apply (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (mask : ℕ)
    (t : Fin (J n + 1) × Fin 8) {u r : ℕ} (hu : u < 2 ^ n) (hr : r < cRTop n p) :
    oracleBit n p Uin (addrOf n p mask (addrNum n p t u r)) =
      dot (WTop n p (qEval n p (inQC n p Uin)) t r) (natBits _ mask) :=
  oracleN_apply _ _ t hu hr

end Prm

section Main

/-- **Equal-register synthesis with the executable oracle bit.** For every `n` and `p` there is one oracle
circuit `C` on `Prm.width n p`-bit binary addresses (fixed gates, at most `4680 n + 106` Boolean
queries, `width + 1 ≤ 464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)`), a splitting of its register into
the data register `Fin (2^n)` and the workspace, and a clean workspace state `w₀`, such that for
**every** unitary `U` on `n` qubits and **every** input matrix `Uin` of dyadic entries
`(a + b i)/2^{800(n+p+1)}` within `2^{-800(n+p+1)}` of those of `U`, the channel of
`C[oracleBit n p Uin]` is within diamond norm `2^{-p}` of `ρ ↦ U ρ U†`. -/
theorem oracle_synthesis_bit (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.width n p + 1 - n)))
      (eR : ((Fin (Prm.width n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.width n p + 1 - n)))
      (C : OCirc (Fin (Prm.width n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.width n p + 1 ≤ 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hchain := levelSpecG_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (K₂ := Prm.K₂ n p) (d₀ := Prm.d₀ n) (s := Prm.s n) h.hd0 h.hd0' (Nmax := 2 ^ n) h.hDmax
    (P := Prm.P n p) (M := Prm.M n p) (Q := Prm.Q n p) (B := Prm.B n p) (KM := Prm.KM n p) h.hP
    h.hNP h.hLP h.hM h.hL1 h.hLM h.hη hν h.hK h.hK' h.hrec h.hMK h.hδ
    (by have := h.hδτ; have : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p :=
      mul_nonneg (by positivity) h.hτ₀; linarith) h.hQ h.hBB (Prm.J n) le_rfl
  have hle : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 4 := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
    nlinarith
  have hJ' := (hchain.mono (h.hacc.trans hle) le_rfl).reindex (Prm.topEquiv n).symm
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) h.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  have hm : n ≤ Prm.K₁ n p + Prm.K₂ n p + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 1 := by
    omega
  obtain ⟨w₀, eR, C, hCU, hCq, hcR, hC⟩ := topBit_of_levelSpecG hJ' hm
  have hW : addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) ≤
      Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n + Prm.w n p := by
    have e1 := addrW_le (J := Prm.J n) (m := n) hcR
    rw [Nat.mul_comm (Prm.J n + 1) 8] at e1
    exact e1
  have hwidth : Prm.width n p + 1 ≤
      464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) := by
    have e := h.hwidth
    show Prm.K₁ n p + Prm.K₂ n p + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 1 ≤ _
    omega
  refine ⟨w₀, eR, C, hCU, hCq.le.trans (by have := h.hJ; omega), hwidth, fun U Uin hU' => ?_⟩
  have hf := hC U (Prm.qEval n p (Prm.inQC n p Uin))
    (qEval_goodTop n p U (Prm.inQC n p Uin) hU')
  have e : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e] at hf
  exact hf

/-- **The rounded input works**: for every unitary `U`, the circuit of `oracle_synthesis_bit` with
the oracle bit of the entrywise rounding of `U` to the grid `2^{-800(n+p+1)}(ℤ + ℤ i)` is within
diamond norm `2^{-p}` of `U`. -/
theorem oracle_synthesis_bit_round (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.width n p + 1 - n)))
      (eR : ((Fin (Prm.width n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.width n p + 1 - n)))
      (C : OCirc (Fin (Prm.width n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBit n p fun i j =>
              DyC.round ((U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j))).submatrix
            eR.symm eR.symm * basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, _, hC⟩ := oracle_synthesis_bit n p
  exact ⟨w₀, eR, C, hCU, hCq, fun U => hC U _ fun i j => DyC.norm_round_sub _⟩

/-! ### The row choice of the top stage -/

theorem DyC.denC_toQC {E : ℕ} (x : DyC E) : Exec.DenC (2 ^ E) x.toQC := by
  have h1 := Exec.den_intDiv_dvd x.re (2 ^ E)
  have h2 := Exec.den_intDiv_dvd x.im (2 ^ E)
  push_cast at h1 h2
  exact ⟨h1, h2⟩

/-- **The bit cost of the row choice of the top stage**: for an input `Uin` meeting the hypothesis
of `oracle_synthesis_bit` and any splitting `Fin (2^n) ≃ Fin k ⊕ Fin s` with `2^n ≥ 256` and
`s = ⌊2^n/128⌋` (the top stage of the evaluator uses `finSumFinEquiv` and `topEquiv`), the counted
row choice of the supplied matrix computes `execRows` and costs at most
`2²⁹ 2^{4n} (n + 1)(n + 800(n + p + 1) + 6)²` bit operations: `O(2^{4n} n (n + p)²)`. -/
theorem top_rowsC_cost (n p : ℕ) {k s : ℕ} (e : Fin k ⊕ Fin s ≃ Fin (2 ^ n)) (hd : 256 ≤ k + s)
    (hs : s = (k + s) / 128) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU' : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) (dflt : Fin k ⊕ Fin s) :
    (Exec.execRowsC ((Prm.inQC n p Uin).submatrix e e) dflt).val =
        Exec.execRows ((Prm.inQC n p Uin).submatrix e e) dflt ∧
      (Exec.execRowsC ((Prm.inQC n p Uin).submatrix e e) dflt).cost ≤
        2 ^ 29 * (2 ^ n) ^ 4 * (n + 1) * (n + 800 * (n + p + 1) + 6) ^ 2 := by
  have hks : k + s = 2 ^ n := by simpa using Fintype.card_congr e
  have hnorm : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      (1 / 2 : ℝ) ^ (799 * (n + p + 1)) :=
    entry_tol fun i j => by
      rw [Matrix.sub_apply]
      exact hU' i j
  have hsub : Exec.cm ((Prm.inQC n p Uin).submatrix e e) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix e e =
      (Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix e e := by
    ext a b; simp [Exec.cm]
  have hUe : ‖Exec.cm ((Prm.inQC n p Uin).submatrix e e) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix e e‖ ≤
      (1 / 2 : ℝ) ^ (799 * (n + p + 1)) := by
    rw [hsub]
    exact (norm_submatrix_le _ e.injective e.injective).trans hnorm
  have he1 : (1 / 2 : ℝ) ^ (799 * (n + p + 1)) ≤ 1 / 16 := by
    calc (1 / 2 : ℝ) ^ (799 * (n + p + 1)) ≤ (1 / 2) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  have hU1 : ‖(U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix e e‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (WCirc.submatrix_equiv_mem_unitaryGroup U.2 e)
  have hV : ∀ i j, Exec.DenC (2 ^ Prm.inExp n p) ((Prm.inQC n p Uin).submatrix e e i j) :=
    fun i j => DyC.denC_toQC _
  refine ⟨Exec.execRowsC_val _ _, ?_⟩
  have h := Exec.execRowsC_cost _ dflt hd hs hU1 hUe he1 hV
  rw [hks, Nat.clog_pow 2 n (by norm_num)] at h
  exact h

end Main

end LinearQuerySynthesis
