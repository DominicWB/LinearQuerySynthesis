import LinearQuerySynthesis.DenseCircuit
import LinearQuerySynthesis.GateCost
import LinearQuerySynthesis.Elem.DenseMain

/-!
# Corollary D.2: the generator of the oracle with the extended record

`Dense.generator` emits a Boolean formula for the oracle `Dense.oracle` of the original record.
Here the same is done for the oracle `Dense.oracleX` of the complete record (the record word
followed by the gate fields `h_x` and the flag residue of `d_x`), which is the oracle queried by
the explicit-gate circuit `Dense.circG` (`oracleG`) and by the elementary circuit `Elem.circE`
(`wordFn (gD y)`).

* `inBitsX`: the binary encoding of an address: the encoding `inBits` of `DenseCircuit.lean` for
  the address without the gate fields, then the `Kx` mask bits of the gate fields at
  `nIn, …, nIn + Kx - 1`.
* `formX`: the emitted formula, `form` plus the parities of the gate fields of the selected entry.
* `genXC`: the self-contained counted generator computing the dense layout once
  (`denseLayoutLocalC`, including `Bn` and `Bn / 2`), carrying prefix endpoints (`lensLocalC`),
  precomputing flag powers and phase powers once (`flagPowsLocalC`), scanning numeric entries once
  (`denseRowScanLocalC` with `angleIdxWithPowLocalC`, direct mixed-radix encoding, and one
  gate-field computation per entry), and emitting both the base formula and complete-record
  extension in one pass (`emitFormXLocalC`, materializing `selF`, `eqF`, record-suffix parity, and
  gate-field parity once per entry).
* `Dense.generatorX`, `Dense.generatorG`, `Elem.generatorE`: correctness on every encoded address,
  input-wire bound, formula size at most `401 D (⌈log₂ D⌉ + e + 1)` nodes, and generation cost at
  most `cGenX · D (⌈log₂ D⌉ + e + bi + 1)⁵`.
* `Elem.cor42_elementary_gen`: the two-query elementary preparation together with this generator
  (cubic qubit clause; see `Consistency/MinorCov/DenseLinIBCGen.lean` for the linear-width
  indexed bit-cost version).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

open Exec

namespace Dense

variable (D e : ℕ) [NeZero D]

/-! ### The input layout -/

/-- The number of input bits with complete records. -/
abbrev nInX : ℕ := nIn D e + Kx D e

/-- The mask without the gate fields. -/
def maskLo (m : Fin (K₁ D + (K₂ D e + Kx D e)) → ZMod 2) : Fin (K₁ D + K₂ D e) → ZMod 2 :=
  Fin.append (splitL m) (splitL (splitR m))

/-- The address without the gate fields. -/
def addrLo (a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) :
    CAddr Bool (K₁ D + K₂ D e) (Reg D e) :=
  (maskLo D e a.1, (a.2.1, projReg D e a.2.2))

/-- **The binary encoding of an address with complete records**: the encoding `inBits` of the
address without the gate fields at `0, …, nIn - 1`, the mask bits of the gate fields at
`nIn, …, nIn + Kx - 1`, and `0` elsewhere. -/
def inBitsX (a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) (i : ℕ) : ZMod 2 :=
  if h1 : i < nIn D e then inBits D e (addrLo D e a) i
  else if h : i < nIn D e + Kx D e then splitR (splitR a.1) ⟨i - nIn D e, by omega⟩
  else 0

/-! ### Local counted arithmetic, phase-search, and carried-endpoint routines -/

section LocalCounted

private theorem size_le_self_d (n : ℕ) : n.size ≤ n :=
  Nat.size_le.2 Nat.lt_two_pow_self

private theorem size_mul_le_d (x y : ℕ) : (x * y).size ≤ x.size + y.size :=
  Nat.size_le.2 (by
    rw [pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y))

private theorem szQ_mul_le_d (a b : ℚ) : szQ (a * b) ≤ szQ a + szQ b := by
  have hden : (a * b).den ≤ a.den * b.den :=
    Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.mul_den_dvd a b)
  have hnum : (a * b).num.natAbs ≤ a.num.natAbs * b.num.natAbs := by
    have hmul : (a * b).num.natAbs * (a.den * b.den) = a.num.natAbs * b.num.natAbs * (a * b).den := by
      have h1 : (a * b).num * ((a.den : ℤ) * b.den) = (a.num * b.num) * ((a * b).den : ℤ) := by
        have ha : (a : ℚ) = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
        have hb : (b : ℚ) = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
        have hab : (a * b : ℚ) = ((a * b).num : ℚ) / ((a * b).den : ℚ) := (Rat.num_div_den (a * b)).symm
        have hda : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.den_nz
        have hdb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.den_nz
        have hdab : ((a * b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (a * b).den_nz
        have hq : ((a * b).num : ℚ) * ((a.den : ℚ) * (b.den : ℚ)) =
            ((a.num : ℚ) * (b.num : ℚ)) * ((a * b).den : ℚ) := by
          have heq : ((a * b).num : ℚ) / ((a * b).den : ℚ) =
              ((a.num : ℚ) / (a.den : ℚ)) * ((b.num : ℚ) / (b.den : ℚ)) := by
            rw [← hab, ← ha, ← hb]
          field_simp at heq
          linarith
        exact_mod_cast hq
      have h2 := congrArg Int.natAbs h1
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h2
      exact h2
    by_contra hlt
    push Not at hlt
    have h1 : a.num.natAbs * b.num.natAbs * (a * b).den < (a * b).num.natAbs * (a.den * b.den) := by
      calc a.num.natAbs * b.num.natAbs * (a * b).den
          ≤ a.num.natAbs * b.num.natAbs * (a.den * b.den) := Nat.mul_le_mul_left _ hden
        _ < (a * b).num.natAbs * (a.den * b.den) :=
            Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos a.den_pos b.den_pos)
    omega
  have s1 := (Nat.size_le_size hnum).trans (size_mul_le_d a.num.natAbs b.num.natAbs)
  have s2 := (Nat.size_le_size hden).trans (size_mul_le_d a.den b.den)
  unfold szQ
  omega

private theorem one_le_szQ_d (q : ℚ) : 1 ≤ szQ q := by
  have hd : 1 ≤ q.den := q.den_pos
  have hs : 1 ≤ q.den.size := by
    have : (1 : ℕ).size ≤ q.den.size := Nat.size_le_size hd
    simpa using this
  unfold szQ; omega

private theorem cQ_zero_le_cQ_d (x y : ℚ) : cQ 0 x ≤ cQ x y ∧ cQ 0 y ≤ cQ x y := by
  have hx := one_le_szQ_d x
  have hy := one_le_szQ_d y
  unfold cQ
  rw [szQ_zero]
  constructor
  · exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  · exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)

/-- Counted exponentiation `2 ^ k` by repeated doubling, charging counter decrement and doubling. -/
def pow2LocalC : ℕ → Cnt ℕ
  | 0 => ⟨1, 0⟩
  | k + 1 =>
      let r := pow2LocalC k
      ⟨2 * r.val, cN (k + 1) 1 + cN 2 r.val + r.cost⟩

theorem pow2LocalC_val : ∀ k : ℕ, (pow2LocalC k).val = 2 ^ k
  | 0 => rfl
  | k + 1 => by simp only [pow2LocalC, pow2LocalC_val k, pow_succ']

theorem pow2LocalC_cost_le : ∀ (k W : ℕ), 2 ≤ W → k + 1 ≤ W → (pow2LocalC k).cost ≤ 2 * k * uN W
  | 0, _, _, _ => by simp [pow2LocalC]
  | k + 1, W, hW, hk => by
      simp only [pow2LocalC, pow2LocalC_val]
      have h1 : (k + 1).size ≤ W := le_trans (size_le_self_d (k + 1)) (by omega)
      have h2 : (2 : ℕ).size = 2 := by decide
      have h3 : (1 : ℕ).size = 1 := by simp
      have c1 : cN (k + 1) 1 ≤ uN W := cN_le_uN h1 (by omega)
      have c2 : cN 2 (2 ^ k) ≤ uN W := cN_le_uN (by omega) (by rw [size_two_pow]; omega)
      have ih := pow2LocalC_cost_le k W hW (by omega)
      have hr : 2 * (k + 1) * uN W = 2 * uN W + 2 * k * uN W := by ring
      omega

/-- Counted loop computing `(v.size, 2 ^ v.size)` by doubling `pw = 2 ^ k` until `v < pw`,
charging fuel decrement, comparison `v < pw`, increment `k + 1`, and doubling `2 * pw`. -/
def sizePowLoopLocalC (v : ℕ) : ℕ → ℕ → ℕ → Cnt (ℕ × ℕ)
  | 0, k, pw => ⟨(k, pw), 0⟩
  | fuel + 1, k, pw =>
      if v < pw then ⟨(k, pw), cN (fuel + 1) 1 + cN v pw⟩
      else
        let rest := sizePowLoopLocalC v fuel (k + 1) (2 * pw)
        ⟨rest.val, cN (fuel + 1) 1 + cN v pw + cN k 1 + cN 2 pw + rest.cost⟩

/-- Counted bit-length and upper power `(v.size, 2 ^ v.size)` computed together in one loop. -/
def sizePowLocalC (v : ℕ) : Cnt (ℕ × ℕ) :=
  sizePowLoopLocalC v v 0 1

theorem sizePowLoopLocalC_val (v : ℕ) :
    ∀ (fuel k : ℕ), k ≤ v.size → v.size - k ≤ fuel →
      (sizePowLoopLocalC v fuel k (2 ^ k)).val = (v.size, 2 ^ v.size)
  | 0, k, hk, hrem => by
      have hk_eq : k = v.size := by omega
      subst hk_eq; rfl
  | fuel + 1, k, hk, hrem => by
      unfold sizePowLoopLocalC
      split_ifs with hlt
      · have hle : v.size ≤ k := Nat.size_le.2 hlt
        have hk_eq : k = v.size := by omega
        subst hk_eq; rfl
      · have hlt' : k < v.size := by
          by_contra hge
          have h1 : v < 2 ^ v.size := Nat.lt_size_self v
          have h2 : 2 ^ v.size ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact hlt (lt_of_lt_of_le h1 h2)
        have hp : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
        rw [hp]
        exact sizePowLoopLocalC_val v fuel (k + 1) (by omega) (by omega)

theorem sizePowLocalC_val (v : ℕ) : (sizePowLocalC v).val = (v.size, 2 ^ v.size) := by
  unfold sizePowLocalC
  have hle : v.size ≤ v := size_le_self_d v
  simpa using sizePowLoopLocalC_val v v 0 (Nat.zero_le _) (by omega)

theorem sizePowLoopLocalC_cost_le (v W : ℕ) (hW : 1 ≤ W) (hv : v.size ≤ W) :
    ∀ (fuel k : ℕ), fuel ≤ v → k ≤ v.size →
      (sizePowLoopLocalC v fuel k (2 ^ k)).cost ≤ (4 * (v.size - k) + 2) * uN (W + 1)
  | 0, _, _, _ => by simp [sizePowLoopLocalC]
  | fuel + 1, k, hf, hk => by
      have hv_lt : v < 2 ^ W := (Nat.lt_size_self v).trans_le (Nat.pow_le_pow_right (by norm_num) hv)
      have hf1 : (fuel + 1).size ≤ W + 1 :=
        Nat.size_le.2 (lt_of_le_of_lt (by omega : fuel + 1 ≤ 2 ^ W)
          (Nat.pow_lt_pow_right (by norm_num) (by omega)))
      have h1 : (1 : ℕ).size = 1 := by simp
      have h2 : (2 : ℕ).size = 2 := by decide
      have hpw : (2 ^ k).size ≤ W + 1 := by rw [size_two_pow]; omega
      have hk_sz : k.size ≤ W + 1 := le_trans (size_le_self_d k) (by omega)
      have c1 : cN (fuel + 1) 1 ≤ uN (W + 1) := cN_le_uN hf1 (by omega)
      have c2 : cN v (2 ^ k) ≤ uN (W + 1) := cN_le_uN (by omega) hpw
      unfold sizePowLoopLocalC
      split_ifs with hlt
      · dsimp only
        have hr : 2 * uN (W + 1) ≤ (4 * (v.size - k) + 2) * uN (W + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have hlt' : k < v.size := by
          by_contra hge
          have h3 : v < 2 ^ v.size := Nat.lt_size_self v
          have h4 : 2 ^ v.size ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact hlt (lt_of_lt_of_le h3 h4)
        have c3 : cN k 1 ≤ uN (W + 1) := cN_le_uN hk_sz (by omega)
        have c4 : cN 2 (2 ^ k) ≤ uN (W + 1) := cN_le_uN (by omega) hpw
        have hp : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
        rw [hp]
        have ih := sizePowLoopLocalC_cost_le v W hW hv fuel (k + 1) (by omega) (by omega)
        have hdiff : v.size - k = (v.size - (k + 1)) + 1 := by omega
        rw [hdiff]
        have hr : (4 * (v.size - (k + 1) + 1) + 2) * uN (W + 1) =
            4 * uN (W + 1) + (4 * (v.size - (k + 1)) + 2) * uN (W + 1) := by ring
        dsimp only; omega

theorem sizePowLocalC_cost_le (v W : ℕ) (hW : 1 ≤ W) (hv : v.size ≤ W) :
    (sizePowLocalC v).cost ≤ (4 * W + 2) * uN (W + 1) := by
  unfold sizePowLocalC
  have h := sizePowLoopLocalC_cost_le v W hW hv v 0 le_rfl (Nat.zero_le _)
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

/-- Counted integer square root loop carrying `pw = 2 ^ j` (halved by `pw / 2` per step) and
charging loop counter, halving, candidate sum, square, and comparison. -/
def isqrtAuxLocalC (v : ℕ) : ℕ → ℕ → ℕ → Cnt ℕ
  | 0, r, _ => ⟨r, 0⟩
  | j + 1, r, pw =>
      let half := pw / 2
      let cand := r + half
      let sq := cand * cand
      let stepCost := cN (j + 1) 1 + cN pw 2 + cN r half + cN cand cand + cN sq v
      if sq ≤ v then
        let rest := isqrtAuxLocalC v j cand half
        ⟨rest.val, stepCost + rest.cost⟩
      else
        let rest := isqrtAuxLocalC v j r half
        ⟨rest.val, stepCost + rest.cost⟩

/-- Counted integer square root using `sizePowLocalC` and carried-power `isqrtAuxLocalC`. -/
def isqrtLocalC (v : ℕ) : Cnt ℕ :=
  let sp := sizePowLocalC v
  let r := isqrtAuxLocalC v sp.val.1 0 sp.val.2
  ⟨r.val, sp.cost + r.cost⟩

theorem isqrtAuxLocalC_val (v : ℕ) : ∀ (j r : ℕ), (isqrtAuxLocalC v j r (2 ^ j)).val = isqrtAux v j r
  | 0, _ => rfl
  | j + 1, r => by
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
      unfold isqrtAuxLocalC isqrtAux
      rw [hdiv]
      dsimp only
      split_ifs
      · exact isqrtAuxLocalC_val v j (r + 2 ^ j)
      · exact isqrtAuxLocalC_val v j r

theorem isqrtLocalC_val (v : ℕ) : (isqrtLocalC v).val = Nat.sqrt v := by
  unfold isqrtLocalC
  dsimp only
  rw [sizePowLocalC_val, isqrtAuxLocalC_val]
  refine isqrtAux_eq v _ 0 (by simp) ?_
  have h1 := Nat.lt_size_self v
  have h2 := Nat.one_le_two_pow (n := Nat.size v)
  rw [zero_add]
  nlinarith

theorem isqrtAuxLocalC_cost_le (v W : ℕ) (hW : 1 ≤ W) (hv : v.size ≤ W) :
    ∀ (j r : ℕ), j ≤ W → r * r ≤ v → 2 ^ j ≤ 2 * v + 1 →
      (isqrtAuxLocalC v j r (2 ^ j)).cost ≤ j * (4 * uN (W + 1) + uN (2 * W + 3))
  | 0, _, _, _, _ => by simp [isqrtAuxLocalC]
  | j + 1, r, hjW, hr, hj => by
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
      have hj' : 2 ^ j ≤ v := by rw [pow_succ] at hj; omega
      have hrv : r ≤ v := le_trans (Nat.le_mul_self r) hr
      have hv_lt : v < 2 ^ W := (Nat.lt_size_self v).trans_le (Nat.pow_le_pow_right (by norm_num) hv)
      have hcand_lt : r + 2 ^ j < 2 ^ (W + 1) := by rw [pow_succ']; omega
      have hsq_lt : (r + 2 ^ j) * (r + 2 ^ j) < 2 ^ (2 * W + 3) := by
        have h1 : (r + 2 ^ j) * (r + 2 ^ j) < 2 ^ (W + 1) * 2 ^ (W + 1) :=
          Nat.mul_lt_mul'' hcand_lt hcand_lt
        have h2 : 2 ^ (W + 1) * 2 ^ (W + 1) = 2 ^ (2 * W + 2) := by rw [← pow_add]; congr 1; ring
        have h3 : 2 ^ (2 * W + 2) ≤ 2 ^ (2 * W + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact lt_of_lt_of_le (h1.trans_eq h2) h3
      have h1 : (1 : ℕ).size = 1 := by simp
      have h2 : (2 : ℕ).size = 2 := by decide
      have c1 : cN (j + 1) 1 ≤ uN (W + 1) :=
        cN_le_uN (le_trans (size_le_self_d (j + 1)) (by omega)) (by omega)
      have c2 : cN (2 ^ (j + 1)) 2 ≤ uN (W + 1) :=
        cN_le_uN (by rw [size_two_pow]; omega) (by omega)
      have c3 : cN r (2 ^ j) ≤ uN (W + 1) :=
        cN_le_uN (le_trans (Nat.size_le_size hrv) (by omega)) (by rw [size_two_pow]; omega)
      have c4 : cN (r + 2 ^ j) (r + 2 ^ j) ≤ uN (W + 1) :=
        cN_le_uN (Nat.size_le.2 hcand_lt) (Nat.size_le.2 hcand_lt)
      have c5 : cN ((r + 2 ^ j) * (r + 2 ^ j)) v ≤ uN (2 * W + 3) :=
        cN_le_uN (Nat.size_le.2 hsq_lt) (by omega)
      unfold isqrtAuxLocalC
      rw [hdiv]
      dsimp only
      split_ifs with hle
      · have ih := isqrtAuxLocalC_cost_le v W hW hv j (r + 2 ^ j) (by omega) hle (by omega)
        dsimp only; rw [Nat.add_one_mul]; omega
      · have ih := isqrtAuxLocalC_cost_le v W hW hv j r (by omega) hr (by omega)
        dsimp only; rw [Nat.add_one_mul]; omega

private theorem three_mul_uN_le_d (W : ℕ) : 3 * uN (W + 1) ≤ uN (2 * W + 3) := by
  unfold uN
  have h1 : 3 * (4 * (2 * (W + 1) + 1) ^ 2) = 48 * W ^ 2 + 144 * W + 108 := by ring
  have h2 : 4 * (2 * (2 * W + 3) + 1) ^ 2 = 64 * W ^ 2 + 224 * W + 196 := by ring
  rw [h1, h2]; nlinarith

theorem isqrtLocalC_cost_le (v W : ℕ) (hW : 1 ≤ W) (hv : v.size ≤ W) :
    (isqrtLocalC v).cost ≤ (4 * W + 1) * uN (2 * W + 3) := by
  unfold isqrtLocalC
  dsimp only
  have hsp := sizePowLocalC_cost_le v W hW hv
  rw [sizePowLocalC_val]
  dsimp only
  have h2s : 2 ^ v.size ≤ 2 * v + 1 := by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hpos : 1 ≤ v.size := by
        have : (1 : ℕ).size ≤ v.size := Nat.size_le_size (Nat.one_le_iff_ne_zero.2 hv0)
        simpa using this
      have hlt : 2 ^ (v.size - 1) ≤ v := by
        by_contra h
        have hlt' : v < 2 ^ (v.size - 1) := by omega
        have := Nat.size_le.2 hlt'
        omega
      rw [show v.size = (v.size - 1) + 1 by omega, pow_succ']
      omega
  have haux := isqrtAuxLocalC_cost_le v W hW hv v.size 0 hv (by simp) h2s
  have h3 := three_mul_uN_le_d W
  have hvs : v.size * (4 * uN (W + 1) + uN (2 * W + 3)) ≤ W * (4 * uN (W + 1) + uN (2 * W + 3)) :=
    Nat.mul_le_mul_right _ hv
  have hcomb : (4 * W + 2) * uN (W + 1) + W * (4 * uN (W + 1) + uN (2 * W + 3)) ≤
      (4 * W + 1) * uN (2 * W + 3) := by
    have e1 : (4 * W + 2) * uN (W + 1) + W * (4 * uN (W + 1) + uN (2 * W + 3)) =
        (8 * W + 2) * uN (W + 1) + W * uN (2 * W + 3) := by ring
    have e2 : (8 * W + 2) * uN (W + 1) ≤ (3 * W + 1) * (3 * uN (W + 1)) := by
      have : 8 * W + 2 ≤ 3 * (3 * W + 1) := by omega
      calc (8 * W + 2) * uN (W + 1) ≤ (3 * (3 * W + 1)) * uN (W + 1) := Nat.mul_le_mul_right _ this
        _ = (3 * W + 1) * (3 * uN (W + 1)) := by ring
    have e3 : (3 * W + 1) * (3 * uN (W + 1)) ≤ (3 * W + 1) * uN (2 * W + 3) :=
      Nat.mul_le_mul_left _ h3
    have e4 : (3 * W + 1) * uN (2 * W + 3) + W * uN (2 * W + 3) = (4 * W + 1) * uN (2 * W + 3) := by
      ring
    omega
  omega

/-- Local counted half-angle recurrence matching `Exec.halfAngle`, charging every counter decrement
`cN (n + 1) 1` together with all rational arithmetic, square-root, and rounding costs. -/
def halfAngleLocalC (b : ℕ) : ℕ → Cnt (ℚ × ℚ)
  | 0 => ⟨(0, 1), 0⟩
  | n + 1 =>
      let p := halfAngleLocalC b n
      let s := 1 + p.val.1
      let x := s / 2
      let c := qsqrt b x
      let c2 := 2 * c
      let q := p.val.2 / c2
      ⟨(c, rndQ b q),
       cN (n + 1) 1 + p.cost + cQ 1 p.val.1 + cQ s 2 + cSqrt b x + cQ 2 c +
         cQ p.val.2 c2 + cRndQ b q⟩

theorem halfAngleLocalC_val (b : ℕ) : ∀ n, (halfAngleLocalC b n).val = halfAngle b n
  | 0 => rfl
  | n + 1 => by simp only [halfAngleLocalC, halfAngle, halfAngleLocalC_val b n]

theorem halfAngleLocalC_cost_le (b : ℕ) :
    ∀ n, (halfAngleLocalC b n).cost ≤ (halfAngleC b n).cost + n * cN n 1
  | 0 => by simp [halfAngleLocalC]
  | n + 1 => by
      have ih := halfAngleLocalC_cost_le b n
      have hval : (halfAngleLocalC b n).val = (halfAngleC b n).val := by
        rw [halfAngleLocalC_val, halfAngleC_val]
      have hmono : cN n 1 ≤ cN (n + 1) 1 := cN_mono (by omega) le_rfl
      have hmul : n * cN n 1 ≤ n * cN (n + 1) 1 := Nat.mul_le_mul_left n hmono
      have hring : (n + 1) * cN (n + 1) 1 = cN (n + 1) 1 + n * cN (n + 1) 1 := by ring
      unfold halfAngleLocalC halfAngleC
      dsimp only
      rw [hval, hring]
      omega

/-- Local counted root of unity `exp(2πi / 2^K)` matching `Exec.rootQ`, explicitly charging the
`K = 0` and `K = 1` tests, the subtraction `K - 2`, and `halfAngleLocalC`. -/
def rootQLocalC (b K : ℕ) : Cnt QC :=
  if K = 0 then ⟨1, cN K 0⟩
  else if K = 1 then ⟨-1, cN K 0 + cN K 1⟩
  else
    let p := halfAngleLocalC b (K - 2)
    ⟨⟨p.val.1, p.val.2⟩, cN K 0 + cN K 1 + cN K 2 + p.cost⟩

theorem rootQLocalC_val (b K : ℕ) : (rootQLocalC b K).val = rootQ b K := by
  unfold rootQLocalC rootQ
  split_ifs <;> simp [halfAngleLocalC_val]

theorem rootQLocalC_cost_le (b K : ℕ) :
    (rootQLocalC b K).cost ≤ (rootQC b K).cost + (K + 3) * cN (max K 2) 2 := by
  have c0 : cN K 0 ≤ cN (max K 2) 2 := cN_mono (le_max_left K 2) (by omega)
  have c1 : cN K 1 ≤ cN (max K 2) 2 := cN_mono (le_max_left K 2) (by omega)
  have c2 : cN K 2 ≤ cN (max K 2) 2 := cN_mono (le_max_left K 2) le_rfl
  unfold rootQLocalC rootQC
  split_ifs with h0 h1
  · dsimp only
    have : cN (max K 2) 2 ≤ (K + 3) * cN (max K 2) 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · dsimp only
    have h2 : 2 * cN (max K 2) 2 ≤ (K + 3) * cN (max K 2) 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  · dsimp only
    have hha := halfAngleLocalC_cost_le b (K - 2)
    have hmono : cN (K - 2) 1 ≤ cN (max K 2) 2 :=
      cN_mono (le_trans (Nat.sub_le K 2) (le_max_left K 2)) (by omega)
    have hmul : (K - 2) * cN (K - 2) 1 ≤ K * cN (max K 2) 2 :=
      Nat.mul_le_mul (Nat.sub_le K 2) hmono
    have hring : (K + 3) * cN (max K 2) 2 = K * cN (max K 2) 2 + 3 * cN (max K 2) 2 := by ring
    omega

private theorem szQ_le_of_bd_d {q : ℚ} {b : ℕ} (hden : q.den ∣ 2 ^ b) (habs : |(q : ℝ)| ≤ 2) :
    szQ q ≤ 2 * b + 4 := by
  have h := szQ_le hden (Nat.two_pow_pos b) habs
  have s1 : (2 * 2 ^ b).size = b + 2 := by
    rw [show 2 * 2 ^ b = 2 ^ (b + 1) by ring, size_two_pow]
  have s2 : (2 ^ b).size = b + 1 := size_two_pow b
  rw [s1, s2] at h
  omega

private theorem cQ_zero_rootQ_im_le_d {prec : ℕ} (hp : 7 ≤ prec) (K : ℕ) :
    cQ 0 (rootQ prec K).im ≤ 16 * (prec + 4) ^ 2 := by
  have hbd := rootQ_bd hp K
  have him_den : (rootQ prec K).im.den ∣ 2 ^ prec := hbd.1.2
  have him_abs : |((rootQ prec K).im : ℝ)| ≤ 2 := by
    have h1 : |((rootQ prec K).im : ℝ)| ≤ ‖QC.toC (rootQ prec K)‖ := by
      simpa [QC.toC] using Complex.abs_im_le_norm (QC.toC (rootQ prec K))
    exact h1.trans hbd.2
  have hsz : szQ (rootQ prec K).im ≤ 2 * prec + 4 := szQ_le_of_bd_d him_den him_abs
  unfold cQ
  rw [szQ_zero]
  have hle : 1 + szQ (rootQ prec K).im + 1 ≤ 2 * (prec + 4) := by omega
  calc 4 * (1 + szQ (rootQ prec K).im + 1) ^ 2
      ≤ 4 * (2 * (prec + 4)) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
    _ = 16 * (prec + 4) ^ 2 := by ring

/-- Direct four-case counted quadrant selection and rotation `z ↦ (quadrant z, rotQuad (quadrant z) z)`,
charging every sign comparison against `0` and every rational negation in each branch directly. -/
def quadRotLocalC (z : QC) : Cnt (ℕ × QC) :=
  let t0 := cQ 0 z.re + cQ 0 z.im
  if 0 < z.re ∧ 0 ≤ z.im then
    ⟨(0, z), t0⟩
  else if z.re ≤ 0 ∧ 0 < z.im then
    ⟨(1, ⟨z.im, -z.re⟩), t0 + t0 + cQ 0 z.re⟩
  else if z.re < 0 ∧ z.im ≤ 0 then
    ⟨(2, ⟨-z.re, -z.im⟩), t0 + t0 + t0 + cQ 0 z.re + cQ 0 z.im⟩
  else
    ⟨(3, ⟨-z.im, z.re⟩), t0 + t0 + t0 + cQ 0 z.im⟩

theorem quadRotLocalC_val (z : QC) :
    (quadRotLocalC z).val = (quadrant z, rotQuad (quadrant z) z) := by
  unfold quadRotLocalC quadrant
  split_ifs <;> simp [rotQuad, rotNegI]

theorem quadRotLocalC_cost_le (z : QC) :
    (quadRotLocalC z).cost ≤ cQuad z + 2 * cQ z.re z.im := by
  obtain ⟨hr, hi⟩ := cQ_zero_le_cQ_d z.re z.im
  unfold quadRotLocalC cQuad
  split_ifs <;> dsimp only <;> omega

/-- Counted bisection loop carrying `wBit = 2 ^ j` (halved by `wBit / 2` per step), using
`rootQLocalC`, and charging step decrement, shift `b - j`, bit-weight halving, root conjugation,
complex multiplication, sign test, and positive-branch addition. -/
def bisectLocalC (prec b : ℕ) : ℕ → ℕ → QC → Cnt ℕ
  | 0, _, _ => ⟨0, 0⟩
  | j + 1, wBit, w =>
      let idx := b - j
      let half := wBit / 2
      let r := rootQLocalC prec idx
      let rStar := star r.val
      let u := w * rStar
      let stepBase :=
        cN (j + 1) 1 + cN b j + cN wBit 2 + r.cost + cQ 0 r.val.im + cMul w rStar + cQ 0 u.im
      if 0 ≤ u.im then
        let q := bisectLocalC prec b j half u
        ⟨half + q.val, stepBase + cN half q.val + q.cost⟩
      else
        let q := bisectLocalC prec b j half w
        ⟨q.val, stepBase + q.cost⟩

theorem bisectLocalC_val (prec b : ℕ) :
    ∀ (j : ℕ) (w : QC), (bisectLocalC prec b j (2 ^ j) w).val = bisect prec b j w
  | 0, _ => rfl
  | j + 1, w => by
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
      unfold bisectLocalC bisect
      rw [hdiv]
      dsimp only
      rw [rootQLocalC_val]
      split_ifs
      · simp [bisectLocalC_val prec b j]
      · exact bisectLocalC_val prec b j w

theorem bisectLocalC_lt (prec b : ℕ) :
    ∀ (j : ℕ) (w : QC), (bisectLocalC prec b j (2 ^ j) w).val < 2 ^ j
  | 0, _ => by simp [bisectLocalC]
  | j + 1, w => by
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
      unfold bisectLocalC
      rw [hdiv]
      dsimp only
      split_ifs
      · dsimp only
        have ih := bisectLocalC_lt prec b j (w * star (rootQLocalC prec (b - j)).val)
        rw [pow_succ']; omega
      · dsimp only
        have ih := bisectLocalC_lt prec b j w
        rw [pow_succ']; omega

theorem bisectLocalC_cost_le (prec b : ℕ) (hp : 7 ≤ prec) :
    ∀ (j : ℕ) (w : QC), j ≤ b →
      (bisectLocalC prec b j (2 ^ j) w).cost ≤
        (bisectC prec b j w).cost +
          4 * j * cN (2 ^ (b + 2)) (2 ^ (b + 2)) +
          j * ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2)
  | 0, _, _ => by simp [bisectLocalC]
  | j + 1, w, hjb => by
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
      have h1B : 1 ≤ 2 ^ (b + 2) := Nat.one_le_two_pow
      have h2B : 2 ≤ 2 ^ (b + 2) := le_trans (by norm_num : 2 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hbB : b ≤ 2 ^ (b + 2) := le_trans (le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hj1B : j + 1 ≤ 2 ^ (b + 2) := le_trans hjb hbB
      have hjB : j ≤ 2 ^ (b + 2) := le_trans (by omega) hbB
      have hp1B : 2 ^ (j + 1) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp0B : 2 ^ j ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have c1 : cN (j + 1) 1 ≤ cN (2 ^ (b + 2)) (2 ^ (b + 2)) := cN_mono hj1B h1B
      have c2 : cN b j ≤ cN (2 ^ (b + 2)) (2 ^ (b + 2)) := cN_mono hbB hjB
      have c3 : cN (2 ^ (j + 1)) 2 ≤ cN (2 ^ (b + 2)) (2 ^ (b + 2)) := cN_mono hp1B h2B
      have hrv : (rootQLocalC prec (b - j)).val = (rootQC prec (b - j)).val := by
        rw [rootQLocalC_val, rootQC_val]
      have hrc : (rootQLocalC prec (b - j)).cost ≤
          (rootQC prec (b - j)).cost + (b + 3) * cN (max b 2) 2 := by
        have h1 := rootQLocalC_cost_le prec (b - j)
        have h2 : (b - j + 3) * cN (max (b - j) 2) 2 ≤ (b + 3) * cN (max b 2) 2 :=
          Nat.mul_le_mul (by omega) (cN_mono (by omega) le_rfl)
        omega
      have hconj : cQ 0 (rootQLocalC prec (b - j)).val.im ≤ 16 * (prec + 4) ^ 2 := by
        rw [rootQLocalC_val]; exact cQ_zero_rootQ_im_le_d hp (b - j)
      have hr : 4 * (j + 1) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) =
          4 * cN (2 ^ (b + 2)) (2 ^ (b + 2)) + 4 * j * cN (2 ^ (b + 2)) (2 ^ (b + 2)) := by ring
      have hr2 : (j + 1) * ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2) =
          ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2) +
          j * ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2) := by ring
      unfold bisectLocalC bisectC
      rw [hdiv]
      dsimp only
      rw [hrv]
      split_ifs with him
      · have ih := bisectLocalC_cost_le prec b hp j (w * star (rootQC prec (b - j)).val) (by omega)
        have hq_lt := bisectLocalC_lt prec b j (w * star (rootQC prec (b - j)).val)
        have c4 : cN (2 ^ j) (bisectLocalC prec b j (2 ^ j) (w * star (rootQC prec (b - j)).val)).val ≤
            cN (2 ^ (b + 2)) (2 ^ (b + 2)) := cN_mono hp0B (le_trans (le_of_lt hq_lt) hp0B)
        have hconj' : cQ 0 (rootQC prec (b - j)).val.im ≤ 16 * (prec + 4) ^ 2 := by rwa [← hrv]
        dsimp only; rw [hr, hr2]; omega
      · have ih := bisectLocalC_cost_le prec b hp j w (by omega)
        have hconj' : cQ 0 (rootQC prec (b - j)).val.im ≤ 16 * (prec + 4) ^ 2 := by rwa [← hrv]
        dsimp only; rw [hr, hr2]; omega

/-- Local counted floor residue using direct four-case `quadRotLocalC`, `pow2LocalC`, and
`bisectLocalC`. -/
def angleFloorLocalC (prec b : ℕ) (z : QC) : Cnt ℕ :=
  let qr := quadRotLocalC z
  let q := qr.val.1
  let rot := qr.val.2
  let rem := b - 2
  let pw := pow2LocalC rem
  let r := bisectLocalC prec b rem pw.val rot
  let base := q * pw.val
  ⟨base + r.val,
    qr.cost + cN b 2 + pw.cost + r.cost + cN q pw.val + cN base r.val⟩

theorem angleFloorLocalC_val (prec b : ℕ) (z : QC) :
    (angleFloorLocalC prec b z).val = angleFloor prec b z := by
  simp only [angleFloorLocalC, angleFloor, quadRotLocalC_val, pow2LocalC_val, bisectLocalC_val]

theorem angleFloorLocalC_lt (prec b : ℕ) (z : QC) :
    (angleFloorLocalC prec b z).val < 2 ^ (b + 2) := by
  unfold angleFloorLocalC
  dsimp only
  rw [quadRotLocalC_val, pow2LocalC_val]
  have hq : quadrant z ≤ 3 := quadrant_le z
  have hr : (bisectLocalC prec b (b - 2) (2 ^ (b - 2)) (rotQuad (quadrant z) z)).val < 2 ^ (b - 2) :=
    bisectLocalC_lt prec b (b - 2) _
  have hp : 2 ^ (b - 2) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 4 * 2 ^ b = 2 ^ (b + 2) := by rw [pow_add]; ring
  nlinarith

private theorem uN_le_cN_two_pow_d (k : ℕ) : uN k ≤ cN (2 ^ k) (2 ^ k) := by
  unfold uN cN
  rw [size_two_pow]
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)

theorem angleFloorLocalC_cost_le (prec b : ℕ) (hp : 7 ≤ prec) (z : QC) :
    (angleFloorLocalC prec b z).cost ≤
      (angleFloorC prec b z).cost + 2 * cQ z.re z.im +
        (6 * b + 3) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) +
        b * ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2) := by
  unfold angleFloorLocalC angleFloorC
  dsimp only
  rw [quadRotLocalC_val, pow2LocalC_val]
  have hqr := quadRotLocalC_cost_le z
  have h2B : 2 ≤ 2 ^ (b + 2) := le_trans (by norm_num : 2 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3B : 3 ≤ 2 ^ (b + 2) := le_trans (by norm_num : 3 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbB : b ≤ 2 ^ (b + 2) := le_trans (le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpB : 2 ^ (b - 2) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq3 : quadrant z ≤ 3 := quadrant_le z
  have hbaseB : quadrant z * 2 ^ (b - 2) ≤ 2 ^ (b + 2) := by
    have h1 : 2 ^ (b - 2) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 4 * 2 ^ b = 2 ^ (b + 2) := by rw [pow_add]; ring
    nlinarith
  have hr_lt := bisectLocalC_lt prec b (b - 2) (rotQuad (quadrant z) z)
  have hbis := bisectLocalC_cost_le prec b hp (b - 2) (rotQuad (quadrant z) z) (by omega)
  have hbis2 : (b - 2) * ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2) ≤
      b * ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2) :=
    Nat.mul_le_mul_right _ (Nat.sub_le b 2)
  have hpw : (pow2LocalC (b - 2)).cost ≤ 2 * (b - 2) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) :=
    (pow2LocalC_cost_le (b - 2) (b + 2) (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (uN_le_cN_two_pow_d (b + 2)))
  have c1 : cN b 2 ≤ cN (2 ^ (b + 2)) (2 ^ (b + 2)) := cN_mono hbB h2B
  have c2 : cN (quadrant z) (2 ^ (b - 2)) ≤ cN (2 ^ (b + 2)) (2 ^ (b + 2)) :=
    cN_mono (le_trans hq3 h3B) hpB
  have c3 : cN (quadrant z * 2 ^ (b - 2))
      (bisectLocalC prec b (b - 2) (2 ^ (b - 2)) (rotQuad (quadrant z) z)).val ≤
      cN (2 ^ (b + 2)) (2 ^ (b + 2)) := cN_mono hbaseB (le_trans (le_of_lt hr_lt) hpB)
  have hcoef : (4 * (b - 2) + 2 * (b - 2) + 3) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) ≤
      (6 * b + 3) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) := Nat.mul_le_mul_right _ (by omega)
  have hring :
      4 * (b - 2) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) + 2 * (b - 2) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) +
      3 * cN (2 ^ (b + 2)) (2 ^ (b + 2)) =
      (4 * (b - 2) + 2 * (b - 2) + 3) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) := by ring
  have hidx0 : 0 ≤ 2 * cIdx (2 ^ (b + 2)) := Nat.zero_le _
  linarith only [hqr, hbis, hbis2, hpw, c1, c2, c3, hcoef, hring, hidx0]

/-- Local counted phase residue at resolution `2 ^ b`, computing `2 ^ b` once via `pow2LocalC`
and charging every counter, rotation, and arithmetic update via `angleFloorLocalC`. -/
def angleIdxLocalC (prec b : ℕ) (z : QC) : Cnt ℕ :=
  let b1 := b + 1
  let f := angleFloorLocalC prec b1 z
  let pwB := pow2LocalC b
  let fp1 := f.val + 1
  let half := fp1 / 2
  ⟨half % pwB.val,
    cN b 1 + f.cost + pwB.cost + cN f.val 1 + cN fp1 2 + cN half pwB.val⟩

theorem angleIdxLocalC_val (prec b : ℕ) (z : QC) :
    (angleIdxLocalC prec b z).val = angleIdx prec b z := by
  simp only [angleIdxLocalC, angleIdx, angleFloorLocalC_val, pow2LocalC_val]

theorem angleIdxLocalC_lt (prec b : ℕ) (z : QC) :
    (angleIdxLocalC prec b z).val < 2 ^ b := by
  unfold angleIdxLocalC
  dsimp only
  rw [pow2LocalC_val]
  exact Nat.mod_lt _ (Nat.two_pow_pos b)

theorem angleIdxLocalC_cost_le (prec b : ℕ) (hp : 7 ≤ prec) (z : QC) :
    (angleIdxLocalC prec b z).cost ≤
      (angleIdxC prec b z).cost + 2 * cQ z.re z.im +
        (8 * b + 13) * cN (2 ^ (b + 3)) (2 ^ (b + 3)) +
        (b + 1) * ((b + 4) * cN (max (b + 1) 2) 2 + 16 * (prec + 4) ^ 2) := by
  unfold angleIdxLocalC angleIdxC
  dsimp only
  rw [pow2LocalC_val]
  have h1B : 1 ≤ 2 ^ (b + 3) := Nat.one_le_two_pow
  have h2B : 2 ≤ 2 ^ (b + 3) := le_trans (by norm_num : 2 ≤ 2 ^ 3)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbB : b ≤ 2 ^ (b + 3) := le_trans (le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpB : 2 ^ b ≤ 2 ^ (b + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf_lt := angleFloorLocalC_lt prec (b + 1) z
  have hf1 : (angleFloorLocalC prec (b + 1) z).val + 1 ≤ 2 ^ (b + 3) := hf_lt
  have hhalf : ((angleFloorLocalC prec (b + 1) z).val + 1) / 2 ≤ 2 ^ (b + 3) :=
    le_trans (Nat.div_le_self _ _) hf1
  have hf := angleFloorLocalC_cost_le prec (b + 1) hp z
  have hpw : (pow2LocalC b).cost ≤ 2 * b * cN (2 ^ (b + 3)) (2 ^ (b + 3)) :=
    (pow2LocalC_cost_le b (b + 3) (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (uN_le_cN_two_pow_d (b + 3)))
  have c1 : cN b 1 ≤ cN (2 ^ (b + 3)) (2 ^ (b + 3)) := cN_mono hbB h1B
  have c2 : cN (angleFloorLocalC prec (b + 1) z).val 1 ≤ cN (2 ^ (b + 3)) (2 ^ (b + 3)) :=
    cN_mono (le_of_lt hf_lt) h1B
  have c3 : cN ((angleFloorLocalC prec (b + 1) z).val + 1) 2 ≤ cN (2 ^ (b + 3)) (2 ^ (b + 3)) :=
    cN_mono hf1 h2B
  have c4 : cN (((angleFloorLocalC prec (b + 1) z).val + 1) / 2) (2 ^ b) ≤
      cN (2 ^ (b + 3)) (2 ^ (b + 3)) := cN_mono hhalf hpB
  have hring : (6 * (b + 1) + 3) * cN (2 ^ (b + 3)) (2 ^ (b + 3)) +
      2 * b * cN (2 ^ (b + 3)) (2 ^ (b + 3)) + 4 * cN (2 ^ (b + 3)) (2 ^ (b + 3)) =
      (8 * b + 13) * cN (2 ^ (b + 3)) (2 ^ (b + 3)) := by ring
  have hsub : b + 1 + 2 = b + 3 := by omega
  rw [hsub] at hf
  have hidx0 : 0 ≤ 3 * cIdx (2 ^ (b + 3)) := Nat.zero_le _
  linarith only [hf, hpw, c1, c2, c3, c4, hring, hidx0]

/-- Local counted floor residue reusing precomputed `pwRem = 2 ^ (b - 2)` so per-entry calls
do not recompute `pow2LocalC`. -/
def angleFloorWithPowLocalC (prec b pwRem : ℕ) (z : QC) : Cnt ℕ :=
  let qr := quadRotLocalC z
  let q := qr.val.1
  let rot := qr.val.2
  let rem := b - 2
  let r := bisectLocalC prec b rem pwRem rot
  let base := q * pwRem
  ⟨base + r.val,
    qr.cost + cN b 2 + r.cost + cN q pwRem + cN base r.val⟩

theorem angleFloorWithPowLocalC_val (prec b : ℕ) (z : QC) :
    (angleFloorWithPowLocalC prec b (2 ^ (b - 2)) z).val = angleFloor prec b z := by
  simp only [angleFloorWithPowLocalC, angleFloor, quadRotLocalC_val, bisectLocalC_val]

theorem angleFloorWithPowLocalC_cost_le (prec b : ℕ) (z : QC) :
    (angleFloorWithPowLocalC prec b (2 ^ (b - 2)) z).cost ≤ (angleFloorLocalC prec b z).cost := by
  unfold angleFloorWithPowLocalC angleFloorLocalC
  dsimp only
  rw [pow2LocalC_val]
  omega

/-- Local counted phase residue at resolution `2 ^ b`, reusing precomputed
`(pwB, pwRem) = (2 ^ b, 2 ^ (b + 1 - 2))` so per-entry calls do not invoke `pow2LocalC`. -/
def angleIdxWithPowLocalC (prec b pwB pwRem : ℕ) (z : QC) : Cnt ℕ :=
  let b1 := b + 1
  let f := angleFloorWithPowLocalC prec b1 pwRem z
  let fp1 := f.val + 1
  let half := fp1 / 2
  ⟨half % pwB,
    cN b 1 + f.cost + cN f.val 1 + cN fp1 2 + cN half pwB⟩

theorem angleIdxWithPowLocalC_val (prec b : ℕ) (z : QC) :
    (angleIdxWithPowLocalC prec b (2 ^ b) (2 ^ (b + 1 - 2)) z).val = angleIdx prec b z := by
  simp only [angleIdxWithPowLocalC, angleIdx, angleFloorWithPowLocalC_val]

theorem angleIdxWithPowLocalC_cost_le (prec b : ℕ) (z : QC) :
    (angleIdxWithPowLocalC prec b (2 ^ b) (2 ^ (b + 1 - 2)) z).cost ≤
      (angleIdxLocalC prec b z).cost := by
  unfold angleIdxWithPowLocalC angleIdxLocalC
  dsimp only
  rw [pow2LocalC_val, angleFloorWithPowLocalC_val, angleFloorLocalC_val]
  have h := angleFloorWithPowLocalC_cost_le prec (b + 1) z
  omega

/-- Precomputed flag-residue powers and precision `(2^s, 4^s, 2*b+12, 2^b, 2^(b+1-2))` computed
once per generator run via `pow2LocalC`. -/
structure FlagPows where
  p2 : ℕ
  p4 : ℕ
  precF : ℕ
  pBF : ℕ
  pBFHalf : ℕ

/-- Counted precomputation of flag-residue powers and phase resolution `(p2, p4, precF, pBF, pBFHalf)`. -/
def flagPowsLocalC (b : ℕ) : Cnt FlagPows :=
  let b2 := 2 * b
  let s := b2 + 10
  let precF := b2 + 12
  let p2 := pow2LocalC s
  let p4 := p2.val * p2.val
  let pBF := pow2LocalC b
  let pBFHalf := if b = 0 then 1 else pBF.val / 2
  ⟨{ p2 := p2.val, p4 := p4, precF := precF, pBF := pBF.val, pBFHalf := pBFHalf },
   cN 2 b + cN b2 10 + cN b2 12 + p2.cost + cN p2.val p2.val +
   pBF.cost + cN b 1 + cN pBF.val 2⟩

theorem flagPowsLocalC_val (b : ℕ) :
    (flagPowsLocalC b).val =
      { p2 := 2 ^ (2 * b + 10), p4 := 4 ^ (2 * b + 10), precF := 2 * b + 12,
        pBF := 2 ^ b, pBFHalf := 2 ^ (b + 1 - 2) } := by
  unfold flagPowsLocalC
  dsimp only
  rw [pow2LocalC_val, pow2LocalC_val]
  have h4 : 2 ^ (2 * b + 10) * 2 ^ (2 * b + 10) = 4 ^ (2 * b + 10) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  have hh : (if b = 0 then 1 else 2 ^ b / 2) = 2 ^ (b + 1 - 2) := by
    cases b with
    | zero => rfl
    | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ]
        rw [Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
        congr 1
  rw [h4, hh]

theorem flagPowsLocalC_cost_le {b T : ℕ} (hT : b + 8 ≤ T) :
    (flagPowsLocalC b).cost ≤ 5000 * T ^ 3 := by
  unfold flagPowsLocalC
  dsimp only
  rw [pow2LocalC_val, pow2LocalC_val]
  set s := 2 * b + 10
  have hT1 : 1 ≤ T := by omega
  have hs_le : s ≤ 2 * T := by omega
  have hu : uN (s + 1) ≤ 400 * T ^ 2 := by
    unfold uN
    have h1 : 2 * (s + 1) + 1 ≤ 10 * T := by omega
    calc 4 * (2 * (s + 1) + 1) ^ 2 ≤ 4 * (10 * T) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
      _ = 400 * T ^ 2 := by ring
  have hpw : (pow2LocalC s).cost ≤ 1600 * T ^ 3 := by
    have h1 := pow2LocalC_cost_le s (s + 1) (by omega) le_rfl
    calc (pow2LocalC s).cost ≤ 2 * s * uN (s + 1) := h1
      _ ≤ (4 * T) * (400 * T ^ 2) := Nat.mul_le_mul (by omega) hu
      _ = 1600 * T ^ 3 := by ring
  have hpwB : (pow2LocalC b).cost ≤ 800 * T ^ 3 := by
    have h1 := pow2LocalC_cost_le b (s + 1) (by omega) (by omega)
    calc (pow2LocalC b).cost ≤ 2 * b * uN (s + 1) := h1
      _ ≤ (2 * T) * (400 * T ^ 2) := Nat.mul_le_mul (by omega) hu
      _ = 800 * T ^ 3 := by ring
  have hcN : ∀ x y : ℕ, x.size ≤ s + 1 → y.size ≤ s + 1 → cN x y ≤ 400 * T ^ 2 :=
    fun x y hx hy => (cN_le_uN hx hy).trans hu
  have h1sz : (1 : ℕ).size ≤ s + 1 := by simp
  have h2sz : (2 : ℕ).size ≤ s + 1 := by
    have h2 : (2 : ℕ).size = 2 := by decide
    omega
  have h10sz : (10 : ℕ).size ≤ s + 1 := by
    have h10 : (10 : ℕ).size = 4 := by decide
    omega
  have h12sz : (12 : ℕ).size ≤ s + 1 := by
    have h12 : (12 : ℕ).size = 4 := by decide
    omega
  have hbsz : b.size ≤ s + 1 := le_trans (size_le_self_d b) (by omega)
  have hb2sz : (2 * b).size ≤ s + 1 := le_trans (size_le_self_d (2 * b)) (by omega)
  have hpsz : (2 ^ s).size ≤ s + 1 := by rw [size_two_pow]
  have hpBsz : (2 ^ b).size ≤ s + 1 := by rw [size_two_pow]; omega
  have c1 := hcN 2 b h2sz hbsz
  have c2 := hcN (2 * b) 10 hb2sz h10sz
  have c3 := hcN (2 * b) 12 hb2sz h12sz
  have c4 := hcN (2 ^ s) (2 ^ s) hpsz hpsz
  have c5 := hcN b 1 hbsz h1sz
  have c6 := hcN (2 ^ b) 2 hpBsz h2sz
  have hT2 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by norm_num)
  nlinarith

/-- Single-loop counted pair `(flagH d, 2 ^ flagH d)` via `sizePowLocalC (d - 1)`. -/
def flagHPowLocalC (d : ℕ) : Cnt (ℕ × ℕ) :=
  let sp := sizePowLocalC (d - 1)
  ⟨sp.val, cN d 1 + sp.cost⟩

theorem flagHPowLocalC_val (d : ℕ) : (flagHPowLocalC d).val = (flagH d, 2 ^ flagH d) := by
  simp only [flagHPowLocalC, flagH, sizePowLocalC_val]

theorem flagHPowLocalC_cost_le {d Q T : ℕ} (hdQ : d ≤ Q) (hT : Nat.size Q + 8 ≤ T) :
    (flagHPowLocalC d).cost ≤ 1000 * T ^ 3 := by
  have hT1 : 1 ≤ T := by omega
  have hdm1 : (d - 1).size ≤ T := le_trans (Nat.size_le_size (by omega : d - 1 ≤ Q)) (by omega)
  have hu : uN (T + 1) ≤ 36 * T ^ 2 := by
    unfold uN
    have h1 : 2 * (T + 1) + 1 ≤ 3 * T := by omega
    calc 4 * (2 * (T + 1) + 1) ^ 2 ≤ 4 * (3 * T) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
      _ = 36 * T ^ 2 := by ring
  have hsp : (sizePowLocalC (d - 1)).cost ≤ 216 * T ^ 3 := by
    have h1 := sizePowLocalC_cost_le (d - 1) T hT1 hdm1
    calc (sizePowLocalC (d - 1)).cost ≤ (4 * T + 2) * uN (T + 1) := h1
      _ ≤ (6 * T) * (36 * T ^ 2) := Nat.mul_le_mul (by omega) hu
      _ = 216 * T ^ 3 := by ring
  have hd_sz : d.size ≤ T + 1 := le_trans (Nat.size_le_size hdQ) (by omega)
  have h1_sz : (1 : ℕ).size ≤ T + 1 := by simp
  have c1 : cN d 1 ≤ 36 * T ^ 2 := (cN_le_uN hd_sz h1_sz).trans hu
  have hT2 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by norm_num)
  unfold flagHPowLocalC; dsimp only; nlinarith

/-- Counted flag residue reusing precomputed `fp : FlagPows` and `H = 2 ^ flagH d`,
using carried-power `isqrtLocalC` and `angleIdxWithPowLocalC` (no `pow2LocalC` per entry). -/
def flagResLocalC (b : ℕ) (fp : FlagPows) (d H : ℕ) : Cnt ℕ :=
  if d = 0 then ⟨0, cN d 1⟩
  else
    let d2 := 2 * d
    let d4 := 4 * d
    let reN := d2 - H
    let diff4 := d4 - H
    let prod1 := H * diff4
    let rad := prod1 * fp.p4
    let sq := isqrtLocalC rad
    let z : QC := ⟨(reN : ℚ), (sq.val : ℚ) / (fp.p2 : ℚ)⟩
    let ang := angleIdxWithPowLocalC fp.precF b fp.pBF fp.pBFHalf z
    ⟨ang.val,
      cN d 1 + cN 2 d + cN 4 d + cN d2 H + cN d4 H +
      cN H diff4 + cN prod1 fp.p4 + sq.cost +
      cQ (sq.val : ℚ) (fp.p2 : ℚ) + ang.cost⟩

theorem flagResLocalC_val (b d : ℕ) :
    (flagResLocalC b (flagPowsLocalC b).val d (2 ^ flagH d)).val = flagRes b d := by
  unfold flagResLocalC flagRes
  rw [flagPowsLocalC_val]
  dsimp only
  split_ifs with hd0
  · rfl
  · dsimp only
    rw [isqrtLocalC_val, angleIdxWithPowLocalC_val]
    unfold flagZ
    push_cast
    rfl

theorem flagResLocalC_cost_le {b d Q T : ℕ} (hdQ : d ≤ Q) (hT : Nat.size Q + b + 8 ≤ T) :
    (flagResLocalC b (flagPowsLocalC b).val d (2 ^ flagH d)).cost ≤
      cAngW 16 2 1 * T ^ 5 + 160000 * T ^ 5 := by
  have hT1 : 1 ≤ T := by omega
  have hT3 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hT4 : T ^ 4 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hT5 : T ^ 3 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  unfold flagResLocalC
  rw [flagPowsLocalC_val]
  dsimp only
  split_ifs with hd0
  · subst hd0
    have h16 : cN 0 1 = 16 := by decide
    have hT51 : 1 ≤ T ^ 5 := Nat.one_le_pow 5 T hT1
    dsimp only; rw [h16]; nlinarith
  · dsimp only
    rw [isqrtLocalC_val]
    have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
    have hQ : Q < 2 ^ T := lt_of_lt_of_le (Nat.lt_size_self Q)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hdT : d < 2 ^ T := lt_of_le_of_lt hdQ hQ
    set H := 2 ^ flagH d with hH
    have hH1 : d ≤ H := le_two_pow_flagH d
    have hH2 : H < 2 * d := two_pow_flagH_lt hd
    set s := 2 * b + 10 with hs
    have hd7 : d < 2 ^ (7 * T) := lt_of_lt_of_le hdT (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4d : 4 * d < 2 ^ (7 * T) := by
      have h1 : 4 * d < 4 * 2 ^ T := by omega
      have h4 : 4 * 2 ^ T = 2 ^ (T + 2) := by rw [pow_add]; ring
      exact lt_of_lt_of_le (h1.trans_eq h4) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2d : 2 * d < 2 ^ (7 * T) := by omega
    have hH7 : H < 2 ^ (7 * T) := lt_of_lt_of_le (by omega) h4d.le
    have hdiff4 : 4 * d - H < 2 ^ (7 * T) := by omega
    have hX : H * (4 * d - H) < 2 ^ (3 * T) := by
      have e1 : H * (4 * d - H) ≤ (4 * d) * (4 * d) := Nat.mul_le_mul (by omega) (by omega)
      have e2 : (4 * d) * (4 * d) < 2 ^ (T + 2) * 2 ^ (T + 2) := by
        have : 4 * d < 2 ^ (T + 2) := by rw [pow_add]; omega
        exact Nat.mul_lt_mul'' this this
      have e3 : 2 ^ (T + 2) * 2 ^ (T + 2) ≤ 2 ^ (3 * T) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h4s : 4 ^ s < 2 ^ (4 * T) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    set m := H * (4 * d - H) * 4 ^ s with hm
    have hm7 : m < 2 ^ (7 * T) := by
      have : m < 2 ^ (3 * T) * 2 ^ (4 * T) := Nat.mul_lt_mul'' hX h4s
      rw [← pow_add] at this
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hX7 : H * (4 * d - H) < 2 ^ (7 * T) :=
      lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4s7 : 4 ^ s < 2 ^ (7 * T) :=
      lt_of_lt_of_le h4s (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h17 : 1 < 2 ^ (7 * T) := Nat.one_lt_two_pow (by omega)
    have h47 : 4 < 2 ^ (7 * T) := by
      have : 2 ^ 3 ≤ 2 ^ (7 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h27 : 2 < 2 ^ (7 * T) := by omega
    have c1 : cN d 1 ≤ 900 * T ^ 2 := cN_le_T hT1 hd7 h17
    have c2 : cN 2 d ≤ 900 * T ^ 2 := cN_le_T hT1 h27 hd7
    have c3 : cN 4 d ≤ 900 * T ^ 2 := cN_le_T hT1 h47 hd7
    have c4 : cN (2 * d) H ≤ 900 * T ^ 2 := cN_le_T hT1 h2d hH7
    have c5 : cN (4 * d) H ≤ 900 * T ^ 2 := cN_le_T hT1 h4d hH7
    have c6 : cN H (4 * d - H) ≤ 900 * T ^ 2 := cN_le_T hT1 hH7 hdiff4
    have c7 : cN (H * (4 * d - H)) (4 ^ s) ≤ 900 * T ^ 2 := cN_le_T hT1 hX7 h4s7
    have c8 : (isqrtLocalC m).cost ≤ 142100 * T ^ 3 := by
      have hm_sz : m.size ≤ 7 * T := Nat.size_le.2 hm7
      have h1 := isqrtLocalC_cost_le m (7 * T) (by omega) hm_sz
      have hu : uN (2 * (7 * T) + 3) ≤ 4900 * T ^ 2 := by
        unfold uN
        have hle : 2 * (2 * (7 * T) + 3) + 1 ≤ 35 * T := by omega
        calc 4 * (2 * (2 * (7 * T) + 3) + 1) ^ 2
            ≤ 4 * (35 * T) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
          _ = 4900 * T ^ 2 := by ring
      calc (isqrtLocalC m).cost ≤ (4 * (7 * T) + 1) * uN (2 * (7 * T) + 3) := h1
        _ ≤ (29 * T) * (4900 * T ^ 2) := Nat.mul_le_mul (by omega) hu
        _ = 142100 * T ^ 3 := by ring
    have c9 : cQ ((Nat.sqrt m : ℕ) : ℚ) ((2 ^ s : ℕ) : ℚ) ≤ 900 * T ^ 2 := by
      have hs1 : szQ ((Nat.sqrt m : ℕ) : ℚ) ≤ 7 * T + 1 := by
        rw [szQ_natCast]
        have := Nat.size_le.2 (lt_of_le_of_lt (Nat.sqrt_le_self m) hm7)
        omega
      have hs2 : szQ ((2 ^ s : ℕ) : ℚ) ≤ 7 * T + 1 := by
        rw [szQ_natCast]
        have := Nat.size_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega : s < 7 * T))
        omega
      unfold cQ
      have k : szQ ((Nat.sqrt m : ℕ) : ℚ) + szQ ((2 ^ s : ℕ) : ℚ) + 1 ≤ 15 * T := by omega
      have := Nat.pow_le_pow_left k 2
      nlinarith
    have hz_eq : (⟨((2 * d - H : ℕ) : ℚ), ((Nat.sqrt m : ℕ) : ℚ) / ((2 ^ s : ℕ) : ℚ)⟩ : QC) =
        flagZ s d := by
      unfold flagZ; push_cast; rfl
    have hcqZ : 2 * cQ (flagZ s d).re (flagZ s d).im ≤ 1800 * T ^ 2 := by
      have hre_sz : szQ (flagZ s d).re ≤ 7 * T + 1 := by
        have hre : (flagZ s d).re = ((2 * d - H : ℕ) : ℚ) := by unfold flagZ; rw [← hH]
        rw [hre, szQ_natCast]
        have := Nat.size_le.2 (show 2 * d - H < 2 ^ (7 * T) by omega)
        omega
      have him_sz : szQ (flagZ s d).im ≤ 7 * T + 1 := by
        have hbd := flagZ_bd (s := s) hd
        have h1 := szQ_le hbd.1.2 (Nat.two_pow_pos s) (by
          have ha : |((flagZ s d).im : ℝ)| ≤ ‖QC.toC (flagZ s d)‖ := by
            simpa [QC.toC] using Complex.abs_im_le_norm (QC.toC (flagZ s d))
          exact_mod_cast ha.trans hbd.2)
        have h2 : (4 * d * 2 ^ s).size ≤ 4 * T := by
          apply Nat.size_le.2
          have h4d' : 4 * d < 2 ^ (T + 2) := by rw [pow_add]; omega
          have h2s' : 2 ^ s < 2 ^ (2 * T + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
          have hprod := Nat.mul_lt_mul'' h4d' h2s'
          rw [← pow_add] at hprod
          exact lt_of_lt_of_le hprod (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h3 : (2 ^ s).size ≤ 2 * T + 2 := by rw [size_two_pow]; omega
        omega
      unfold cQ
      have k : szQ (flagZ s d).re + szQ (flagZ s d).im + 1 ≤ 15 * T := by omega
      calc 2 * (4 * (szQ (flagZ s d).re + szQ (flagZ s d).im + 1) ^ 2)
          ≤ 2 * (4 * (15 * T) ^ 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left k 2))
        _ = 1800 * T ^ 2 := by ring
    have c10 : (angleIdxWithPowLocalC (2 * b + 12) b (2 ^ b) (2 ^ (b + 1 - 2)) (flagZ s d)).cost ≤
        cAngW 16 2 1 * T ^ 5 + 1800 * T ^ 2 + 192 * T ^ 3 + 16 * T ^ 4 := by
      have hwp := angleIdxWithPowLocalC_cost_le (2 * b + 12) b (flagZ s d)
      have hloc := angleIdxLocalC_cost_le (2 * b + 12) b (by omega) (flagZ s d)
      have hang : (angleIdxC (2 * b + 12) b (flagZ s d)).cost ≤ cAngW 16 2 1 * T ^ 5 := by
        refine (angleIdxC_cost (Dz := 2 ^ s) (Mz := 4 * d) (by omega) (by positivity) (by omega)
          (by have := flagZ_bd (s := s) hd; push_cast at this ⊢; exact this)).trans ?_
        exact angCost_le_W hT1 (by omega) (by omega) (zof_flag_le hdQ hT)
      have hextra : (8 * b + 13) * cN (2 ^ (b + 3)) (2 ^ (b + 3)) ≤ 128 * T ^ 3 := by
        have h1 : 8 * b + 13 ≤ 8 * T := by omega
        have h2 : cN (2 ^ (b + 3)) (2 ^ (b + 3)) ≤ 16 * T ^ 2 := by
          unfold cN; rw [size_two_pow]
          have hle : b + 3 + 1 + (b + 3 + 1) + 1 ≤ 2 * T := by omega
          calc 4 * (b + 3 + 1 + (b + 3 + 1) + 1) ^ 2
              ≤ 4 * (2 * T) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
            _ = 16 * T ^ 2 := by ring
        calc (8 * b + 13) * cN (2 ^ (b + 3)) (2 ^ (b + 3))
            ≤ (8 * T) * (16 * T ^ 2) := Nat.mul_le_mul h1 h2
          _ = 128 * T ^ 3 := by ring
      have hcmax : cN (max (b + 1) 2) 2 ≤ 16 * T ^ 2 := by
        unfold cN
        have hm_le : max (b + 1) 2 ≤ T := by omega
        have hszm : (max (b + 1) 2).size ≤ T :=
          Nat.size_le.2 (lt_of_le_of_lt hm_le Nat.lt_two_pow_self)
        have hsz2 : (2 : ℕ).size = 2 := by decide
        have hle : (max (b + 1) 2).size + (2 : ℕ).size + 1 ≤ 2 * T := by omega
        calc 4 * ((max (b + 1) 2).size + (2 : ℕ).size + 1) ^ 2
            ≤ 4 * (2 * T) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
          _ = 16 * T ^ 2 := by ring
      have hextra2 : (b + 1) * ((b + 4) * cN (max (b + 1) 2) 2) ≤ 16 * T ^ 4 := by
        calc (b + 1) * ((b + 4) * cN (max (b + 1) 2) 2)
            ≤ T * (T * (16 * T ^ 2)) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hcmax)
          _ = 16 * T ^ 4 := by ring
      have hextra3 : (b + 1) * (16 * (2 * b + 12 + 4) ^ 2) ≤ 64 * T ^ 3 := by
        calc (b + 1) * (16 * (2 * b + 12 + 4) ^ 2)
            ≤ T * (16 * (2 * T) ^ 2) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
          _ = 64 * T ^ 3 := by ring
      have hdist : (b + 1) * ((b + 4) * cN (max (b + 1) 2) 2 + 16 * (2 * b + 12 + 4) ^ 2) =
          (b + 1) * ((b + 4) * cN (max (b + 1) 2) 2) +
            (b + 1) * (16 * (2 * b + 12 + 4) ^ 2) := Nat.mul_add _ _ _
      linarith only [hwp, hloc, hang, hcqZ, hextra, hextra2, hextra3, hdist]
    rw [hz_eq]
    have hrem : 9000 * T ^ 2 + 142292 * T ^ 3 + 16 * T ^ 4 ≤ 160000 * T ^ 5 := by
      calc 9000 * T ^ 2 + 142292 * T ^ 3 + 16 * T ^ 4
          ≤ 9000 * T ^ 3 + 142292 * T ^ 3 + 16 * T ^ 5 :=
            Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hT3) _)
              (Nat.mul_le_mul_left _ hT4)
        _ = 151292 * T ^ 3 + 16 * T ^ 5 := by ring
        _ ≤ 151292 * T ^ 5 + 16 * T ^ 5 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hT5) _
        _ = 151308 * T ^ 5 := by ring
        _ ≤ 160000 * T ^ 5 := Nat.mul_le_mul_right _ (by norm_num)
    omega

/-- Single-pass counted list builder over `Fin N`, charging loop-counter decrement `cN (k + 1) 1`
at every step without allocating an uncharged index list. -/
def buildListLoopLocalC {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    (k : ℕ) → k ≤ N → List α → ℕ → Cnt (List α)
  | 0, _, acc, c => ⟨acc, c⟩
  | k + 1, hk, acc, c =>
      let r := f ⟨k, hk⟩
      buildListLoopLocalC f k (Nat.le_of_lt hk) (r.val :: acc) (c + r.cost + cN (k + 1) 1)

def buildListLocalC {α : Type*} (N : ℕ) (f : Fin N → Cnt α) : Cnt (List α) :=
  buildListLoopLocalC f N le_rfl [] 0

private theorem finRange_succ_eq_append_d (k : ℕ) :
    List.finRange (k + 1) =
      (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_finRange] at h1
    by_cases hk : i < k
    · rw [List.getElem_append_left (by simp [hk])]
      simp
    · have hi : i = k := by omega
      subst hi
      rw [List.getElem_append_right (by simp)]
      simp [Fin.ext_iff]

theorem buildListLoopLocalC_val {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    ∀ (k : ℕ) (hk : k ≤ N) (acc : List α) (c : ℕ),
      (buildListLoopLocalC f k hk acc c).val =
        ((List.finRange k).map fun i => (f ⟨i.val, lt_of_lt_of_le i.2 hk⟩).val) ++ acc
  | 0, _, _, _ => rfl
  | k + 1, hk, acc, c => by
      unfold buildListLoopLocalC
      rw [buildListLoopLocalC_val f k (Nat.le_of_lt hk), finRange_succ_eq_append_d k,
        List.map_append, List.map_map, List.map_singleton, List.append_assoc]
      rfl

theorem buildListLocalC_val {α : Type*} (N : ℕ) (f : Fin N → Cnt α) :
    (buildListLocalC N f).val = (List.finRange N).map fun i => (f i).val := by
  unfold buildListLocalC
  rw [buildListLoopLocalC_val, List.append_nil]

theorem buildListLoopLocalC_cost {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    ∀ (k : ℕ) (hk : k ≤ N) (acc : List α) (c : ℕ),
      (buildListLoopLocalC f k hk acc c).cost =
        c + ((List.finRange k).map fun i =>
          (f ⟨i.val, lt_of_lt_of_le i.2 hk⟩).cost + cN (i.val + 1) 1).sum
  | 0, _, _, c => by simp [buildListLoopLocalC]
  | k + 1, hk, acc, c => by
      unfold buildListLoopLocalC
      rw [buildListLoopLocalC_cost f k (Nat.le_of_lt hk), finRange_succ_eq_append_d k,
        List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
      dsimp [Function.comp_def]
      omega

theorem buildListLocalC_cost {α : Type*} (N : ℕ) (f : Fin N → Cnt α) :
    (buildListLocalC N f).cost =
      ((List.finRange N).map fun i => (f i).cost + cN (i.val + 1) 1).sum := by
  unfold buildListLocalC
  rw [buildListLoopLocalC_cost, zero_add]

/-- Single-pass counted normalization of squared norms by total mass `S`. -/
def massListLocalC (S : ℚ) : List ℚ → Cnt (List ℚ)
  | [] => ⟨[], 0⟩
  | a :: as =>
      let rest := massListLocalC S as
      ⟨(a / S) :: rest.val, cQ a S + rest.cost⟩

theorem massListLocalC_val (S : ℚ) : ∀ as : List ℚ, (massListLocalC S as).val = as.map (· / S)
  | [] => rfl
  | a :: as => by simp [massListLocalC, massListLocalC_val S as]

theorem massListLocalC_cost (S : ℚ) :
    ∀ as : List ℚ, (massListLocalC S as).cost = (as.map fun a => cQ a S).sum
  | [] => rfl
  | a :: as => by simp [massListLocalC, massListLocalC_cost S as]

/-- Single-pass counted prefix-interval length builder carrying `prev = ⌊(Q : ℚ) * acc⌋₊`,
binding `next := acc + m` and `prod := (Q : ℚ) * next` once and charging the addition,
multiplication, floor division, and endpoint subtraction on their actual operands. -/
def lensLocalC (Q : ℕ) : List ℚ → ℚ → ℕ → Cnt (List ℕ)
  | [], _, _ => ⟨[], 0⟩
  | m :: ms, acc, prev =>
      let next := acc + m
      let prod := (Q : ℚ) * next
      let cur := ⌊prod⌋₊
      let r := lensLocalC Q ms next cur
      ⟨(cur - prev) :: r.val,
       cQ acc m + cQ (Q : ℚ) next + cN prod.num.natAbs prod.den + cN cur prev + r.cost⟩

theorem lensLocalC_val (Q : ℕ) :
    ∀ (ms : List ℚ) (acc : ℚ),
      (lensLocalC Q ms acc ⌊(Q : ℚ) * acc⌋₊).val = (Exec.lensC Q ms acc).val
  | [], _ => rfl
  | m :: ms, acc => by simp only [lensLocalC, Exec.lensC, lensLocalC_val Q ms]

theorem lensLocalC_cost_le (Q : ℕ) :
    ∀ (ms : List ℚ) (acc : ℚ),
      (lensLocalC Q ms acc ⌊(Q : ℚ) * acc⌋₊).cost ≤ (Exec.lensC Q ms acc).cost
  | [], _ => le_rfl
  | m :: ms, acc => by
      have ih := lensLocalC_cost_le Q ms (acc + m)
      have hfl : cN (((Q : ℚ) * (acc + m)).num.natAbs) (((Q : ℚ) * (acc + m)).den) ≤
          cQ (Q : ℚ) (acc + m) := by
        have hsz : szQ ((Q : ℚ) * (acc + m)) ≤ szQ (Q : ℚ) + szQ (acc + m) :=
          szQ_mul_le_d (Q : ℚ) (acc + m)
        unfold cN cQ
        unfold szQ at hsz ⊢
        exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
      simp only [lensLocalC, Exec.lensC]
      omega

/-- Counted ceiling base-2 logarithm `Nat.clog 2 n` via `sizePowLocalC (n - 1)`, charging the
decrement `n - 1` and every loop comparison and doubling step. -/
def clog2LocalC (n : ℕ) : Cnt ℕ :=
  let nm1 := n - 1
  let sp := sizePowLocalC nm1
  ⟨sp.val.1, cN n 1 + sp.cost⟩

theorem clog2LocalC_val (n : ℕ) : (clog2LocalC n).val = Nat.clog 2 n := by
  unfold clog2LocalC
  dsimp only
  rw [sizePowLocalC_val]
  dsimp only
  by_cases hn : n ≤ 1
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> decide
  · apply le_antisymm
    · exact Nat.size_le.2 (by
        have h := Nat.le_pow_clog (by norm_num : 1 < 2) n
        omega)
    · exact Nat.clog_le_of_le_pow (by
        have h := Nat.lt_size_self (n - 1)
        omega)

theorem clog2LocalC_cost_le (n W : ℕ) (hW : 1 ≤ W) (hn : n.size ≤ W) :
    (clog2LocalC n).cost ≤ (4 * W + 3) * uN (W + 1) := by
  unfold clog2LocalC
  dsimp only
  have h1 : (n - 1).size ≤ W := le_trans (Nat.size_le_size (Nat.sub_le n 1)) hn
  have hsp := sizePowLocalC_cost_le (n - 1) W hW h1
  have hsz1 : (1 : ℕ).size ≤ W + 1 := by simp
  have hc1 : cN n 1 ≤ uN (W + 1) := cN_le_uN (by omega) hsz1
  have hr : (4 * W + 3) * uN (W + 1) = uN (W + 1) + (4 * W + 2) * uN (W + 1) := by ring
  omega

/-- Precomputed dense-oracle parameter and wire-index layout computed once per generator run. -/
structure DenseLayout where
  k1 : ℕ
  qVal : ℕ
  qn : ℕ
  qn1 : ℕ
  bPVal : ℕ
  bnHalf : ℕ
  bn : ℕ
  precVal : ℕ
  bFVal : ℕ
  khVal : ℕ
  k2Val : ℕ
  kxVal : ℕ
  pTVal : ℕ
  pT1Val : ℕ
  pLVal : ℕ
  pOVal : ℕ
  nInVal : ℕ
  nInKhVal : ℕ
  nInXVal : ℕ

/-- Counted computation of the dense layout `(K₁, q, Qn, Qn+1, bP, Bn/2, Bn, prec, bF, Kh, K₂, Kx,
pT, pT+1, pL, pO, nIn, nIn+Kh, nInX)` performed once via `clog2LocalC`, `pow2LocalC`, and charged
scalar arithmetic. -/
def denseLayoutLocalC (D e : ℕ) : Cnt DenseLayout :=
  let k1 := clog2LocalC D
  let twoE := 2 * e
  let q0 := k1.val + twoE
  let qVal := q0 + 8
  let qn := pow2LocalC qVal
  let qn1 := qn.val + 1
  let bPVal := e + 4
  let bPSub1 := e + 3
  let bnHalf := pow2LocalC bPSub1
  let bn := 2 * bnHalf.val
  let precVal := twoE + 18
  let bFVal := e + 6
  let qPlus1 := qVal + 1
  let kh := clog2LocalC qPlus1
  let twoQ := 2 * qVal
  let k2_0 := twoQ + bPVal
  let k2Val := k2_0 + 2
  let kxVal := kh.val + bFVal
  let pTVal := k1.val + k2Val
  let pT1Val := pTVal + 1
  let pLVal := pTVal + 2
  let pOVal := pLVal + k1.val
  let nInVal := pOVal + qVal
  let nInKhVal := nInVal + kh.val
  let nInXVal := nInVal + kxVal
  ⟨{ k1 := k1.val, qVal := qVal, qn := qn.val, qn1 := qn1,
     bPVal := bPVal, bnHalf := bnHalf.val, bn := bn, precVal := precVal, bFVal := bFVal,
     khVal := kh.val, k2Val := k2Val, kxVal := kxVal,
     pTVal := pTVal, pT1Val := pT1Val, pLVal := pLVal, pOVal := pOVal,
     nInVal := nInVal, nInKhVal := nInKhVal, nInXVal := nInXVal },
   k1.cost + cN 2 e + cN k1.val twoE + cN q0 8 + qn.cost + cN qn.val 1 +
   cN e 4 + cN e 3 + bnHalf.cost + cN 2 bnHalf.val + cN twoE 18 + cN e 6 + cN qVal 1 + kh.cost +
   cN 2 qVal + cN twoQ bPVal + cN k2_0 2 + cN kh.val bFVal +
   cN k1.val k2Val + cN pTVal 1 + cN pTVal 2 + cN pLVal k1.val +
   cN pOVal qVal + cN nInVal kh.val + cN nInVal kxVal⟩

omit [NeZero D] in
theorem denseLayoutLocalC_val (D e : ℕ) :
    (denseLayoutLocalC D e).val =
      { k1 := K₁ D, qVal := q D e, qn := Qn D e, qn1 := Qn D e + 1,
        bPVal := bP e, bnHalf := 2 ^ (bP e + 1 - 2), bn := Bn e, precVal := prec e, bFVal := bF e,
        khVal := Kh D e, k2Val := K₂ D e, kxVal := Kx D e,
        pTVal := pT D e, pT1Val := pT D e + 1, pLVal := pL D e, pOVal := pO D e,
        nInVal := nIn D e, nInKhVal := nIn D e + Kh D e, nInXVal := nInX D e } := by
  unfold denseLayoutLocalC
  dsimp only
  rw [clog2LocalC_val, pow2LocalC_val, pow2LocalC_val, clog2LocalC_val]
  have hbnH : e + 3 = bP e + 1 - 2 := by unfold bP; omega
  have hbn : 2 * 2 ^ (e + 3) = Bn e := by
    unfold Bn bP; rw [← pow_succ']
  rw [hbn, hbnH]
  rfl

omit [NeZero D] in
theorem denseLayoutLocalC_cost_le (D e T : ℕ) (hT : TG D e ≤ T) :
    (denseLayoutLocalC D e).cost ≤ 2000 * T ^ 3 := by
  have hKh : Kh D e ≤ q D e := Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have hq_def : q D e = K₁ D + 2 * e + 8 := rfl
  have hk2_def : K₂ D e = 2 * q D e + bP e + 2 := rfl
  have hbP_def : bP e = e + 4 := rfl
  have hbF_def : bF e = e + 6 := rfl
  have hQn_sz : (Qn D e).size = q D e + 1 := size_two_pow _
  have hBn_sz : (Bn e).size = bP e + 1 := size_two_pow _
  have hTG_def : TG D e = K₂ D e + Kh D e + bF e + (Qn D e).size + (Bn e).size + 8 := rfl
  have hT_ge : 3 * K₁ D + 9 * e + 50 ≤ T := by omega
  have hT1 : 1 ≤ T := by omega
  have hT2 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hu : uN (T + 1) ≤ 36 * T ^ 2 := by
    unfold uN
    have h1 : 2 * (T + 1) + 1 ≤ 3 * T := by omega
    calc 4 * (2 * (T + 1) + 1) ^ 2 ≤ 4 * (3 * T) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
      _ = 36 * T ^ 2 := by ring
  have hlt2T : ∀ x, x ≤ 2 * T → x.size ≤ T + 1 := fun x hx =>
    Nat.size_le.2 (by
      have hself : T < 2 ^ T := Nat.lt_two_pow_self
      rw [pow_succ]; omega)
  have hcN_le : ∀ x y, x.size ≤ T + 1 → y.size ≤ T + 1 → cN x y ≤ 36 * T ^ 2 :=
    fun x y hx hy => (cN_le_uN hx hy).trans hu
  have hDsz : D.size ≤ T := by
    apply Nat.size_le.2
    have h1 : D ≤ 2 ^ K₁ D := Nat.le_pow_clog (by norm_num) D
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hqp1_sz : (q D e + 1).size ≤ T := le_trans (size_le_self_d _) (by omega)
  have hk1_c : (clog2LocalC D).cost ≤ 180 * T ^ 3 := by
    have h1 := clog2LocalC_cost_le D T hT1 hDsz
    calc (clog2LocalC D).cost ≤ (4 * T + 3) * uN (T + 1) := h1
      _ ≤ (5 * T) * (36 * T ^ 2) := Nat.mul_le_mul (by omega) hu
      _ = 180 * T ^ 3 := by ring
  have hkh_c : (clog2LocalC (q D e + 1)).cost ≤ 180 * T ^ 3 := by
    have h1 := clog2LocalC_cost_le (q D e + 1) T hT1 hqp1_sz
    calc (clog2LocalC (q D e + 1)).cost ≤ (4 * T + 3) * uN (T + 1) := h1
      _ ≤ (5 * T) * (36 * T ^ 2) := Nat.mul_le_mul (by omega) hu
      _ = 180 * T ^ 3 := by ring
  have hqn_c : (pow2LocalC (q D e)).cost ≤ 72 * T ^ 3 := by
    have h1 := pow2LocalC_cost_le (q D e) (T + 1) (by omega) (by omega)
    calc (pow2LocalC (q D e)).cost ≤ 2 * q D e * uN (T + 1) := h1
      _ ≤ (2 * T) * (36 * T ^ 2) := Nat.mul_le_mul (by omega) hu
      _ = 72 * T ^ 3 := by ring
  have hbn_c : (pow2LocalC (e + 3)).cost ≤ 72 * T ^ 3 := by
    have h1 := pow2LocalC_cost_le (e + 3) (T + 1) (by omega) (by omega)
    calc (pow2LocalC (e + 3)).cost ≤ 2 * (e + 3) * uN (T + 1) := h1
      _ ≤ (2 * T) * (36 * T ^ 2) := Nat.mul_le_mul (by omega) hu
      _ = 72 * T ^ 3 := by ring
  unfold denseLayoutLocalC
  dsimp only
  rw [clog2LocalC_val, pow2LocalC_val, pow2LocalC_val, clog2LocalC_val]
  change (clog2LocalC D).cost + cN 2 e + cN (K₁ D) (2 * e) + cN (K₁ D + 2 * e) 8 +
      (pow2LocalC (q D e)).cost + cN (Qn D e) 1 + cN e 4 + cN e 3 +
      (pow2LocalC (e + 3)).cost + cN 2 (2 ^ (e + 3)) +
      cN (2 * e) 18 + cN e 6 + cN (q D e) 1 + (clog2LocalC (q D e + 1)).cost +
      cN 2 (q D e) + cN (2 * q D e) (bP e) + cN (2 * q D e + bP e) 2 + cN (Kh D e) (bF e) +
      cN (K₁ D) (K₂ D e) + cN (pT D e) 1 + cN (pT D e) 2 + cN (pL D e) (K₁ D) +
      cN (pO D e) (q D e) + cN (nIn D e) (Kh D e) + cN (nIn D e) (Kx D e) ≤ _
  have hbnH_sz : (2 ^ (e + 3)).size ≤ T + 1 := by rw [size_two_pow]; omega
  have s1 := hcN_le 2 e (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s2 := hcN_le (K₁ D) (2 * e) (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s3 := hcN_le (K₁ D + 2 * e) 8 (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s4 := hcN_le (Qn D e) 1 (by omega) (hlt2T _ (by omega))
  have s5 := hcN_le e 4 (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s5b := hcN_le e 3 (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s5c := hcN_le 2 (2 ^ (e + 3)) (hlt2T _ (by omega)) hbnH_sz
  have s6 := hcN_le (2 * e) 18 (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s7 := hcN_le e 6 (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s8 := hcN_le (q D e) 1 (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s9 := hcN_le 2 (q D e) (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s10 := hcN_le (2 * q D e) (bP e) (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s11 := hcN_le (2 * q D e + bP e) 2 (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s12 := hcN_le (Kh D e) (bF e) (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s13 := hcN_le (K₁ D) (K₂ D e) (hlt2T _ (by omega)) (hlt2T _ (by omega))
  have s14 := hcN_le (pT D e) 1 (hlt2T _ (by simp only [pT]; omega)) (hlt2T _ (by omega))
  have s15 := hcN_le (pT D e) 2 (hlt2T _ (by simp only [pT]; omega)) (hlt2T _ (by omega))
  have s16 := hcN_le (pL D e) (K₁ D) (hlt2T _ (by simp only [pL]; omega)) (hlt2T _ (by omega))
  have s17 := hcN_le (pO D e) (q D e) (hlt2T _ (by simp only [pO]; omega)) (hlt2T _ (by omega))
  have hK1_def : K₁ D = Nat.clog 2 D := rfl
  have s17b := hcN_le (nIn D e) (Kh D e)
    (hlt2T _ (by rw [nIn_eq, ← hK1_def]; omega)) (hlt2T _ (by omega))
  have s18 := hcN_le (nIn D e) (Kx D e)
    (hlt2T _ (by rw [nIn_eq, ← hK1_def]; omega)) (hlt2T _ (by simp only [Kx]; omega))
  linarith only [hk1_c, hkh_c, hqn_c, hbn_c, hT2, s1, s2, s3, s4, s5, s5b, s5c, s6, s7, s8, s9,
    s10, s11, s12, s13, s14, s15, s16, s17, s17b, s18]

/-- Counted bottom-up loop building `BF.ltF b c (j + steps)` by shifting `rem = c / 2^j` right
by 1 bit per step, charging counter decrement, bit extraction (`rem % 2`, `bit = 1`, `rem / 2`),
wire-index increment, and BF node construction. -/
def ltFLoopLocalC (nInX : ℕ) : ℕ → ℕ → ℕ → BF → Cnt BF
  | 0, _, _, acc => ⟨acc, 0⟩
  | steps + 1, idx, rem, acc =>
      let bit := rem % 2
      let rem' := rem / 2
      let idx' := idx + 1
      let acc' :=
        if bit = 1 then BF.not (BF.and (BF.var idx) (BF.not acc))
        else BF.and (BF.not (BF.var idx)) acc
      let nodeCost := (if bit = 1 then 4 else 3) * cN nInX nInX
      let stepCost := cN (steps + 1) 1 + cN rem 2 + cN bit 1 + cN rem 2 + cN idx 1 + nodeCost
      let rest := ltFLoopLocalC nInX steps idx' rem' acc'
      ⟨rest.val, stepCost + rest.cost⟩

/-- Counted constant-comparison formula `BF.ltF b c k`, charging the base `.const 0` node and
every sequential constant-bit extraction and gate emission. -/
def ltFLocalC (nInX b c k : ℕ) : Cnt BF :=
  let r := ltFLoopLocalC nInX k b c (BF.const 0)
  ⟨r.val, cN nInX nInX + r.cost⟩

theorem ltFLoopLocalC_val (nInX b c : ℕ) :
    ∀ (steps j : ℕ),
      (ltFLoopLocalC nInX steps (b + j) (c / 2 ^ j) (BF.ltF b c j)).val = BF.ltF b c (j + steps)
  | 0, _ => rfl
  | steps + 1, j => by
      unfold ltFLoopLocalC
      dsimp only
      have hdiv : c / 2 ^ j / 2 = c / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have hidx : b + j + 1 = b + (j + 1) := by omega
      have hacc : (if c / 2 ^ j % 2 = 1 then BF.not (BF.and (BF.var (b + j)) (BF.not (BF.ltF b c j)))
          else BF.and (BF.not (BF.var (b + j))) (BF.ltF b c j)) = BF.ltF b c (j + 1) := rfl
      rw [hdiv, hidx, hacc, ltFLoopLocalC_val nInX b c steps (j + 1)]
      congr 1; omega

theorem ltFLocalC_val (nInX b c k : ℕ) : (ltFLocalC nInX b c k).val = BF.ltF b c k := by
  unfold ltFLocalC
  simpa [BF.ltF] using ltFLoopLocalC_val nInX b c k 0

theorem ltFLoopLocalC_cost_le {nInX Z : ℕ} (hZ : 2 ≤ Z) (hn : nInX.size ≤ Z) :
    ∀ (steps idx rem : ℕ) (acc : BF),
      steps.size ≤ Z → (idx + steps).size ≤ Z → rem.size ≤ Z →
      (ltFLoopLocalC nInX steps idx rem acc).cost ≤ 9 * steps * uN Z
  | 0, _, _, _, _, _, _ => by simp [ltFLoopLocalC]
  | steps + 1, idx, rem, acc, hs, hi, hr => by
      have h1 : (1 : ℕ).size ≤ Z := by simp; omega
      have h2 : (2 : ℕ).size ≤ Z := by
        have : (2 : ℕ).size = 2 := by decide
        omega
      have hc1 : cN (steps + 1) 1 ≤ uN Z := cN_le_uN hs h1
      have hc2 : cN rem 2 ≤ uN Z := cN_le_uN hr h2
      have hbit : (rem % 2).size ≤ Z := le_trans (Nat.size_le_size (by omega : rem % 2 ≤ 1)) h1
      have hc3 : cN (rem % 2) 1 ≤ uN Z := cN_le_uN hbit h1
      have hidx : idx.size ≤ Z := le_trans (Nat.size_le_size (by omega : idx ≤ idx + (steps + 1))) hi
      have hc4 : cN idx 1 ≤ uN Z := cN_le_uN hidx h1
      have hcn : cN nInX nInX ≤ uN Z := cN_le_uN hn hn
      have hnd : (if rem % 2 = 1 then 4 else 3) * cN nInX nInX ≤ 4 * uN Z := by
        split_ifs <;> omega
      have ih := ltFLoopLocalC_cost_le hZ hn steps (idx + 1) (rem / 2)
        (if rem % 2 = 1 then BF.not (BF.and (BF.var idx) (BF.not acc))
          else BF.and (BF.not (BF.var idx)) acc)
        (le_trans (Nat.size_le_size (Nat.le_succ _)) hs)
        (by rwa [show idx + 1 + steps = idx + (steps + 1) by omega])
        (le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hr)
      unfold ltFLoopLocalC
      dsimp only
      have hring : 9 * (steps + 1) * uN Z = 9 * uN Z + 9 * steps * uN Z := by ring
      omega

theorem ltFLocalC_cost_le {nInX b c k Z : ℕ} (hZ : 2 ≤ Z) (hn : nInX.size ≤ Z)
    (hk : k.size ≤ Z) (hb : (b + k).size ≤ Z) (hc : c.size ≤ Z) :
    (ltFLocalC nInX b c k).cost ≤ (9 * k + 1) * uN Z := by
  unfold ltFLocalC
  dsimp only
  have h1 : cN nInX nInX ≤ uN Z := cN_le_uN hn hn
  have h2 := ltFLoopLocalC_cost_le hZ hn k b c (BF.const 0) hk hb hc
  have hr : (9 * k + 1) * uN Z = uN Z + 9 * k * uN Z := by ring
  omega

/-- Counted bottom-up loop building `BF.eqF b c (j + steps)` by shifting `rem = c / 2^j` right
by 1 bit per step, charging counter decrement, bit extraction (`rem % 2`, `bit = 1`, `rem / 2`),
wire-index increment, and BF node construction. -/
def eqFLoopLocalC (nInX : ℕ) : ℕ → ℕ → ℕ → BF → Cnt BF
  | 0, _, _, acc => ⟨acc, 0⟩
  | steps + 1, idx, rem, acc =>
      let bit := rem % 2
      let rem' := rem / 2
      let idx' := idx + 1
      let acc' := BF.and acc (if bit = 1 then BF.var idx else BF.not (BF.var idx))
      let nodeCost := (if bit = 1 then 2 else 3) * cN nInX nInX
      let stepCost := cN (steps + 1) 1 + cN rem 2 + cN bit 1 + cN rem 2 + cN idx 1 + nodeCost
      let rest := eqFLoopLocalC nInX steps idx' rem' acc'
      ⟨rest.val, stepCost + rest.cost⟩

/-- Counted constant-equality formula `BF.eqF b c k`, charging the base `.const 1` node and
every sequential constant-bit extraction and gate emission. -/
def eqFLocalC (nInX b c k : ℕ) : Cnt BF :=
  let r := eqFLoopLocalC nInX k b c (BF.const 1)
  ⟨r.val, cN nInX nInX + r.cost⟩

theorem eqFLoopLocalC_val (nInX b c : ℕ) :
    ∀ (steps j : ℕ),
      (eqFLoopLocalC nInX steps (b + j) (c / 2 ^ j) (BF.eqF b c j)).val = BF.eqF b c (j + steps)
  | 0, _ => rfl
  | steps + 1, j => by
      unfold eqFLoopLocalC
      dsimp only
      have hdiv : c / 2 ^ j / 2 = c / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have hidx : b + j + 1 = b + (j + 1) := by omega
      have hacc : BF.and (BF.eqF b c j)
          (if c / 2 ^ j % 2 = 1 then BF.var (b + j) else BF.not (BF.var (b + j))) =
          BF.eqF b c (j + 1) := rfl
      rw [hdiv, hidx, hacc, eqFLoopLocalC_val nInX b c steps (j + 1)]
      congr 1; omega

theorem eqFLocalC_val (nInX b c k : ℕ) : (eqFLocalC nInX b c k).val = BF.eqF b c k := by
  unfold eqFLocalC
  simpa [BF.eqF] using eqFLoopLocalC_val nInX b c k 0

theorem eqFLoopLocalC_cost_le {nInX Z : ℕ} (hZ : 2 ≤ Z) (hn : nInX.size ≤ Z) :
    ∀ (steps idx rem : ℕ) (acc : BF),
      steps.size ≤ Z → (idx + steps).size ≤ Z → rem.size ≤ Z →
      (eqFLoopLocalC nInX steps idx rem acc).cost ≤ 8 * steps * uN Z
  | 0, _, _, _, _, _, _ => by simp [eqFLoopLocalC]
  | steps + 1, idx, rem, acc, hs, hi, hr => by
      have h1 : (1 : ℕ).size ≤ Z := by simp; omega
      have h2 : (2 : ℕ).size ≤ Z := by
        have : (2 : ℕ).size = 2 := by decide
        omega
      have hc1 : cN (steps + 1) 1 ≤ uN Z := cN_le_uN hs h1
      have hc2 : cN rem 2 ≤ uN Z := cN_le_uN hr h2
      have hbit : (rem % 2).size ≤ Z := le_trans (Nat.size_le_size (by omega : rem % 2 ≤ 1)) h1
      have hc3 : cN (rem % 2) 1 ≤ uN Z := cN_le_uN hbit h1
      have hidx : idx.size ≤ Z := le_trans (Nat.size_le_size (by omega : idx ≤ idx + (steps + 1))) hi
      have hc4 : cN idx 1 ≤ uN Z := cN_le_uN hidx h1
      have hcn : cN nInX nInX ≤ uN Z := cN_le_uN hn hn
      have hnd : (if rem % 2 = 1 then 2 else 3) * cN nInX nInX ≤ 3 * uN Z := by
        split_ifs <;> omega
      have ih := eqFLoopLocalC_cost_le hZ hn steps (idx + 1) (rem / 2)
        (BF.and acc (if rem % 2 = 1 then BF.var idx else BF.not (BF.var idx)))
        (le_trans (Nat.size_le_size (Nat.le_succ _)) hs)
        (by rwa [show idx + 1 + steps = idx + (steps + 1) by omega])
        (le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hr)
      unfold eqFLoopLocalC
      dsimp only
      have hring : 8 * (steps + 1) * uN Z = 8 * uN Z + 8 * steps * uN Z := by ring
      omega

theorem eqFLocalC_cost_le {nInX b c k Z : ℕ} (hZ : 2 ≤ Z) (hn : nInX.size ≤ Z)
    (hk : k.size ≤ Z) (hb : (b + k).size ≤ Z) (hc : c.size ≤ Z) :
    (eqFLocalC nInX b c k).cost ≤ (8 * k + 1) * uN Z := by
  unfold eqFLocalC
  dsimp only
  have h1 : cN nInX nInX ≤ uN Z := cN_le_uN hn hn
  have h2 := eqFLoopLocalC_cost_le hZ hn k b c (BF.const 1) hk hb hc
  have hr : (8 * k + 1) * uN Z = uN Z + 8 * k * uN Z := by ring
  omega

/-- Counted interval-selector formula `selF D e lo hi`, consuming precomputed `(nInX, pO, q, qn)`
and calling `ltFLocalC` for each constant comparison. -/
def selFLocalC (nInX pO q qn lo hi : ℕ) : Cnt BF :=
  let cCmp := cN lo hi + cN lo qn
  if lo < hi ∧ lo < qn then
    let fLo := ltFLocalC nInX pO lo q
    let cHi := cN qn hi
    if qn ≤ hi then
      ⟨BF.and (BF.not fLo.val) (BF.const 1), cCmp + fLo.cost + cHi + 3 * cN nInX nInX⟩
    else
      let fHi := ltFLocalC nInX pO hi q
      ⟨BF.and (BF.not fLo.val) fHi.val, cCmp + fLo.cost + cHi + fHi.cost + 2 * cN nInX nInX⟩
  else
    ⟨BF.const 0, cCmp + cN nInX nInX⟩

omit [NeZero D] in
theorem selFLocalC_val (nInX lo hi : ℕ) :
    (selFLocalC nInX (pO D e) (q D e) (Qn D e) lo hi).val = selF D e lo hi := by
  unfold selFLocalC selF Qn
  split_ifs <;> simp only [ltFLocalC_val]

theorem selFLocalC_cost_le {nInX pO q qn lo hi Z : ℕ} (hZ : 2 ≤ Z) (hn : nInX.size ≤ Z)
    (hq : q.size ≤ Z) (hpO : (pO + q).size ≤ Z) (hqn : qn.size ≤ Z)
    (hlo : lo.size ≤ Z) (hhi : hi.size ≤ Z) :
    (selFLocalC nInX pO q qn lo hi).cost ≤ (18 * q + 8) * uN Z := by
  have c1 : cN lo hi ≤ uN Z := cN_le_uN hlo hhi
  have c2 : cN lo qn ≤ uN Z := cN_le_uN hlo hqn
  have c3 : cN qn hi ≤ uN Z := cN_le_uN hqn hhi
  have cn : cN nInX nInX ≤ uN Z := cN_le_uN hn hn
  have fl1 := ltFLocalC_cost_le hZ hn hq hpO hlo
  have fl2 := ltFLocalC_cost_le hZ hn hq hpO hhi
  unfold selFLocalC
  split_ifs <;> dsimp only
  · have hr : (18 * q + 8) * uN Z = (9 * q + 1) * uN Z + 9 * q * uN Z + 7 * uN Z := by ring
    omega
  · have hr : (18 * q + 8) * uN Z = (9 * q + 1) * uN Z + (9 * q + 1) * uN Z + 6 * uN Z := by ring
    omega
  · have hr : (18 * q + 8) * uN Z = 18 * q * uN Z + 8 * uN Z := by ring
    omega

private def xorLAcc : List BF → BF → BF
  | [], acc => acc
  | f :: fs, acc => BF.xor f (xorLAcc fs acc)

private theorem xorLAcc_append_list (fs gs : List BF) (acc : BF) :
    xorLAcc (fs ++ gs) acc = xorLAcc fs (xorLAcc gs acc) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [xorLAcc, ih]

private theorem xorLAcc_const0 (fs : List BF) : xorLAcc fs (BF.const 0) = BF.xorL fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [xorLAcc, BF.xorL, ih]

private theorem finRange_add_d (m n : ℕ) :
    List.finRange (m + n) =
      (List.finRange m).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd m) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_finRange] at h1
    by_cases hm : i < m
    · rw [List.getElem_append_left (by simp [hm])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_finRange, List.getElem_map, List.length_map, List.length_finRange,
        Fin.ext_iff, Fin.val_natAdd, Fin.val_cast]
      omega

/-- Counted parity-formula loop emitting `xorLAcc [bit j of rem ? var (idx + j) : const 0 | j < steps] acc`
by shifting `rem` right by 1 bit per step, driven by the single cached length `steps`, charging
counter decrement, bit extraction (`rem % 2`, `bit = 1`, `rem / 2`), wire-index increment, and
both BF nodes (`.var`/`.const` + `.xor`). -/
def parNatLoopLocalC (nInX : ℕ) : ℕ → ℕ → ℕ → BF → Cnt BF
  | 0, _, _, acc => ⟨acc, 0⟩
  | steps + 1, idx, rem, acc =>
      let bit := rem % 2
      let rem' := rem / 2
      let idx' := idx + 1
      let leaf := if bit = 1 then BF.var idx else BF.const 0
      let rest := parNatLoopLocalC nInX steps idx' rem' acc
      let stepCost := cN (steps + 1) 1 + cN rem 2 + cN bit 1 + cN rem 2 + cN idx 1 +
        2 * cN nInX nInX
      ⟨BF.xor leaf rest.val, stepCost + rest.cost⟩

/-- Counted zero-prefix parity loop emitting `steps` `.xor (BF.const 0)` nodes around `acc`,
charging loop-counter decrement and both BF nodes per step. -/
def parZeroLoopLocalC (nInX : ℕ) : ℕ → BF → Cnt BF
  | 0, acc => ⟨acc, 0⟩
  | steps + 1, acc =>
      let rest := parZeroLoopLocalC nInX steps acc
      ⟨BF.xor (BF.const 0) rest.val, cN (steps + 1) 1 + 2 * cN nInX nInX + rest.cost⟩

theorem size_parNatLoopLocalC (nInX : ℕ) :
    ∀ (steps idx rem : ℕ) (acc : BF),
      (parNatLoopLocalC nInX steps idx rem acc).val.size = 2 * steps + acc.size
  | 0, _, _, _ => by simp [parNatLoopLocalC]
  | steps + 1, idx, rem, acc => by
      unfold parNatLoopLocalC
      dsimp only [BF.size]
      have hleaf : (if rem % 2 = 1 then BF.var idx else BF.const 0).size = 1 := by
        split_ifs <;> rfl
      rw [hleaf, size_parNatLoopLocalC nInX steps (idx + 1) (rem / 2) acc]
      omega

theorem size_parZeroLoopLocalC (nInX : ℕ) :
    ∀ (steps : ℕ) (acc : BF),
      (parZeroLoopLocalC nInX steps acc).val.size = 2 * steps + acc.size
  | 0, _ => by simp [parZeroLoopLocalC]
  | steps + 1, acc => by
      unfold parZeroLoopLocalC
      dsimp only [BF.size]
      rw [size_parZeroLoopLocalC nInX steps acc]
      omega

theorem parNatLoopLocalC_val (nInX b v : ℕ) :
    ∀ (steps j : ℕ) (acc : BF),
      (parNatLoopLocalC nInX steps (b + j) (v / 2 ^ j) acc).val =
        xorLAcc ((List.finRange steps).map fun i =>
          if v / 2 ^ (j + i.val) % 2 = 1 then BF.var (b + (j + i.val)) else BF.const 0) acc
  | 0, _, _ => rfl
  | steps + 1, j, acc => by
      unfold parNatLoopLocalC
      dsimp only
      have hdiv : v / 2 ^ j / 2 = v / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have hidx : b + j + 1 = b + (j + 1) := by omega
      rw [hdiv, hidx, parNatLoopLocalC_val nInX b v steps (j + 1) acc,
        List.finRange_succ, List.map_cons, List.map_map, xorLAcc]
      congr 2
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Fin.val_succ]
      rw [show j + 1 + i.val = j + (i.val + 1) by omega]

theorem parZeroLoopLocalC_val (nInX : ℕ) :
    ∀ (steps : ℕ) (acc : BF),
      (parZeroLoopLocalC nInX steps acc).val =
        xorLAcc ((List.finRange steps).map fun _ => BF.const 0) acc
  | 0, _ => rfl
  | steps + 1, acc => by
      unfold parZeroLoopLocalC
      dsimp only
      rw [parZeroLoopLocalC_val nInX steps acc, List.finRange_succ, List.map_cons,
        List.map_map, xorLAcc]
      rfl

theorem parF_append_eq (b : ℕ) {K₁ K₂ : ℕ} (w₁ : Fin K₁ → ZMod 2) (w₂ : Fin K₂ → ZMod 2) :
    BF.parF b (Fin.append w₁ w₂) =
      xorLAcc ((List.finRange K₁).map fun i => if w₁ i = 1 then BF.var (b + i.val) else BF.const 0)
        (BF.parF (b + K₁) w₂) := by
  unfold BF.parF
  rw [← xorLAcc_const0, finRange_add_d, List.map_append, xorLAcc_append_list,
    List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Fin.append_left, Fin.val_castAdd]
  · rw [xorLAcc_const0]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Fin.append_right, Fin.val_natAdd, Nat.add_assoc]

theorem parNatLoopLocalC_eq_parF_natBits (nInX b v K : ℕ) (hv : v < 2 ^ K) :
    (parNatLoopLocalC nInX K b v (BF.const 0)).val = BF.parF b (natBits K v) := by
  have h := parNatLoopLocalC_val nInX b v K 0 (BF.const 0)
  simp only [add_zero, pow_zero, Nat.div_one, zero_add] at h
  rw [h, xorLAcc_const0]
  unfold BF.parF
  congr 1
  apply List.map_congr_left
  intro i _
  rw [natBits_bit hv i]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ (i : ℕ)) with h0 | h1
  · simp [h0]
  · simp [h1]

theorem parNatLoopLocalC_append_eq (nInX b v₁ v₂ K₁ K₂ : ℕ) (h1 : v₁ < 2 ^ K₁) (h2 : v₂ < 2 ^ K₂) :
    (parNatLoopLocalC nInX K₁ b v₁
      (parNatLoopLocalC nInX K₂ (b + K₁) v₂ (BF.const 0)).val).val =
      BF.parF b (Fin.append (natBits K₁ v₁) (natBits K₂ v₂)) := by
  rw [parF_append_eq, ← parNatLoopLocalC_eq_parF_natBits nInX (b + K₁) v₂ K₂ h2]
  have h := parNatLoopLocalC_val nInX b v₁ K₁ 0
    (parNatLoopLocalC nInX K₂ (b + K₁) v₂ (BF.const 0)).val
  simp only [add_zero, pow_zero, Nat.div_one, zero_add] at h
  rw [h]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [natBits_bit h1 i]
  rcases Nat.mod_two_eq_zero_or_one (v₁ / 2 ^ (i : ℕ)) with h0 | h1'
  · simp [h0]
  · simp [h1']

theorem parZeroLoopLocalC_append_eq (nInX b v₂ K₁ K₂ : ℕ) (h2 : v₂ < 2 ^ K₂) :
    (parZeroLoopLocalC nInX K₁
      (parNatLoopLocalC nInX K₂ (b + K₁) v₂ (BF.const 0)).val).val =
      BF.parF b (Fin.append (0 : Fin K₁ → ZMod 2) (natBits K₂ v₂)) := by
  rw [parF_append_eq, ← parNatLoopLocalC_eq_parF_natBits nInX (b + K₁) v₂ K₂ h2,
    parZeroLoopLocalC_val]
  congr 1

theorem parZeroLoopLocalC_zero_eq (nInX b K : ℕ) :
    (parZeroLoopLocalC nInX K (BF.const 0)).val = BF.parF b (0 : Fin K → ZMod 2) := by
  rw [parZeroLoopLocalC_val, xorLAcc_const0]
  unfold BF.parF
  congr 1

theorem parNatLoopLocalC_cost_le {nInX Z : ℕ} (hZ : 2 ≤ Z) (hn : nInX.size ≤ Z) :
    ∀ (steps idx rem : ℕ) (acc : BF),
      steps.size ≤ Z → (idx + steps).size ≤ Z → rem.size ≤ Z →
      (parNatLoopLocalC nInX steps idx rem acc).cost ≤ 7 * steps * uN Z
  | 0, _, _, _, _, _, _ => by simp [parNatLoopLocalC]
  | steps + 1, idx, rem, acc, hs, hi, hr => by
      have h1 : (1 : ℕ).size ≤ Z := by simp; omega
      have h2 : (2 : ℕ).size ≤ Z := by
        have : (2 : ℕ).size = 2 := by decide
        omega
      have hc1 : cN (steps + 1) 1 ≤ uN Z := cN_le_uN hs h1
      have hc2 : cN rem 2 ≤ uN Z := cN_le_uN hr h2
      have hbit : (rem % 2).size ≤ Z := le_trans (Nat.size_le_size (by omega : rem % 2 ≤ 1)) h1
      have hc3 : cN (rem % 2) 1 ≤ uN Z := cN_le_uN hbit h1
      have hidx : idx.size ≤ Z := le_trans (Nat.size_le_size (by omega : idx ≤ idx + (steps + 1))) hi
      have hc4 : cN idx 1 ≤ uN Z := cN_le_uN hidx h1
      have hcn : cN nInX nInX ≤ uN Z := cN_le_uN hn hn
      have ih := parNatLoopLocalC_cost_le hZ hn steps (idx + 1) (rem / 2) acc
        (le_trans (Nat.size_le_size (Nat.le_succ _)) hs)
        (by rwa [show idx + 1 + steps = idx + (steps + 1) by omega])
        (le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hr)
      unfold parNatLoopLocalC
      dsimp only
      have hring : 7 * (steps + 1) * uN Z = 7 * uN Z + 7 * steps * uN Z := by ring
      omega

theorem parZeroLoopLocalC_cost_le {nInX Z : ℕ} (hZ : 2 ≤ Z) (hn : nInX.size ≤ Z) :
    ∀ (steps : ℕ) (acc : BF), steps.size ≤ Z →
      (parZeroLoopLocalC nInX steps acc).cost ≤ 3 * steps * uN Z
  | 0, _, _ => by simp [parZeroLoopLocalC]
  | steps + 1, acc, hs => by
      have h1 : (1 : ℕ).size ≤ Z := by simp; omega
      have hc1 : cN (steps + 1) 1 ≤ uN Z := cN_le_uN hs h1
      have hcn : cN nInX nInX ≤ uN Z := cN_le_uN hn hn
      have ih := parZeroLoopLocalC_cost_le hZ hn steps acc
        (le_trans (Nat.size_le_size (Nat.le_succ _)) hs)
      unfold parZeroLoopLocalC
      dsimp only
      have hring : 3 * (steps + 1) * uN Z = 3 * uN Z + 3 * steps * uN Z := by ring
      omega

/-- Counted Horner extraction of the `k`-bit slice starting at `k1Val` of `w : Fin Wlen → ZMod 2`,
computing `idx = k1Val + j` directly from the supplied offset `k1Val` and length `k`, and charging
counter decrement, index addition, doubling, and bit addition on every bit without allocating
`List.finRange` or calling `bitsNatFast`. -/
def bitsNatRightLoopLocalC {Wlen : ℕ} (w : Fin Wlen → ZMod 2) (k1Val : ℕ) :
    (k : ℕ) → k1Val + k ≤ Wlen → ℕ → ℕ → Cnt ℕ
  | 0, _, acc, c => ⟨acc, c⟩
  | k + 1, hk, acc, c =>
      let idx := k1Val + k
      let bit := (w ⟨idx, by omega⟩).val
      let dbl := 2 * acc
      let acc' := bit + dbl
      let stepCost := cN (k + 1) 1 + cN k1Val k + cN 2 acc + cN bit dbl
      bitsNatRightLoopLocalC w k1Val k (by omega) acc' (c + stepCost)

theorem bitsNatRightLoopLocalC_val {Wlen : ℕ} (w : Fin Wlen → ZMod 2) (k1Val : ℕ) :
    ∀ (k : ℕ) (hk : k1Val + k ≤ Wlen) (acc c : ℕ),
      (bitsNatRightLoopLocalC w k1Val k hk acc c).val =
        (∑ i : Fin k, (w ⟨k1Val + i.val, by have := i.2; omega⟩).val * 2 ^ (i : ℕ)) + acc * 2 ^ k
  | 0, _, acc, _ => by simp [bitsNatRightLoopLocalC]
  | k + 1, hk, acc, c => by
      unfold bitsNatRightLoopLocalC
      dsimp only
      rw [bitsNatRightLoopLocalC_val w k1Val k (by omega), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [pow_succ]
      ring

theorem bitsNatRightLocalC_val {K₁ K₂ : ℕ} (w : Fin (K₁ + K₂) → ZMod 2) :
    (bitsNatRightLoopLocalC w K₁ K₂ le_rfl 0 0).val = bitsNat (splitR w) := by
  rw [bitsNatRightLoopLocalC_val, zero_mul, add_zero, bitsNat_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

theorem bitsNatRightLoopLocalC_cost_le {Wlen k1Val K₂ T : ℕ} (w : Fin Wlen → ZMod 2)
    (hT1 : 1 ≤ T) (hK1 : k1Val ≤ T) (hK2 : K₂ ≤ T) :
    ∀ (k : ℕ) (hk : k1Val + k ≤ Wlen) (_ : k ≤ K₂) (acc c : ℕ), acc < 2 ^ (K₂ - k) →
      (bitsNatRightLoopLocalC w k1Val k hk acc c).cost ≤ c + k * (3600 * T ^ 2)
  | 0, _, _, _, c, _ => by simp [bitsNatRightLoopLocalC]
  | k + 1, hk, hk2, acc, c, hacc => by
      have h17 : 1 < 2 ^ (7 * T) := Nat.one_lt_two_pow (by omega)
      have h27 : 2 < 2 ^ (7 * T) := by
        have : 2 ^ 2 ≤ 2 ^ (7 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hk1_lt : k + 1 < 2 ^ (7 * T) :=
        lt_of_le_of_lt (by omega : k + 1 ≤ T) (lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hK1_lt : k1Val < 2 ^ (7 * T) :=
        lt_of_le_of_lt hK1 (lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hk_lt : k < 2 ^ (7 * T) := by omega
      have hbit_lt : (w ⟨k1Val + k, by omega⟩).val < 2 := ZMod.val_lt _
      have hacc' : (w ⟨k1Val + k, by omega⟩).val + 2 * acc < 2 ^ (K₂ - k) := by
        have hsub : K₂ - k = (K₂ - (k + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        omega
      have h2acc_lt : 2 * acc < 2 ^ (7 * T) := by
        have h1 : 2 * acc < 2 ^ (K₂ - k) := by omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hacc_lt : acc < 2 ^ (7 * T) := by omega
      have c1 : cN (k + 1) 1 ≤ 900 * T ^ 2 := cN_le_T hT1 hk1_lt h17
      have c2 : cN k1Val k ≤ 900 * T ^ 2 := cN_le_T hT1 hK1_lt hk_lt
      have c3 : cN 2 acc ≤ 900 * T ^ 2 := cN_le_T hT1 h27 hacc_lt
      have c4 : cN (w ⟨k1Val + k, by omega⟩).val (2 * acc) ≤ 900 * T ^ 2 :=
        cN_le_T hT1 (by omega) h2acc_lt
      have ih := bitsNatRightLoopLocalC_cost_le w hT1 hK1 hK2 k (by omega) (Nat.le_of_lt hk2)
        ((w ⟨k1Val + k, by omega⟩).val + 2 * acc)
        (c + (cN (k + 1) 1 + cN k1Val k + cN 2 acc + cN (w ⟨k1Val + k, by omega⟩).val (2 * acc))) hacc'
      unfold bitsNatRightLoopLocalC
      dsimp only
      have hr : (k + 1) * (3600 * T ^ 2) = 3600 * T ^ 2 + k * (3600 * T ^ 2) := by ring
      omega

end LocalCounted

/-! ### The formula -/

/-- Local counted gate fields for standalone word inputs, driven solely by the supplied layout
widths `(k1Val, k2Val, bn, qn1, bFVal, khVal)` for both extraction (`bitsNatRightLoopLocalC`),
constructing the bit-field function `Fin.append (natBits khVal …) (natBits bFVal …)` and assigning its encoding tariffs (with matching supplied widths), using
precomputed `fp : FlagPows` (no `pow2LocalC` inside `flagResLocalC`). Note: `genXC` bypasses
`gfLocalC` entirely, carrying numeric `DenseRow` records directly from `denseRowScanLocalC` to
`emitFormXLocalC`. -/
def gfLocalC {Wlen : ℕ} (k1Val k2Val bn qn1 bFVal khVal : ℕ) (hk12 : k1Val + k2Val ≤ Wlen)
    (fp : FlagPows) (w : Fin Wlen → ZMod 2) : Cnt (Fin (khVal + bFVal) → ZMod 2) :=
  let bnC := bitsNatRightLoopLocalC w k1Val k2Val hk12 0 0
  let q1 := bnC.val / bn
  let d := q1 % qn1
  let hPow := flagHPowLocalC d
  let fRes := flagResLocalC bFVal fp d hPow.val.2
  ⟨Fin.append (natBits khVal hPow.val.1) (natBits bFVal fRes.val),
    bnC.cost + cN bnC.val bn + cN q1 qn1 +
    hPow.cost + fRes.cost + natBitsCost khVal hPow.val.1 + natBitsCost bFVal fRes.val⟩

omit [NeZero D] in
theorem gfLocalC_val (w : Fin (K₁ D + K₂ D e) → ZMod 2) :
    (gfLocalC (K₁ D) (K₂ D e) (Bn e) (Qn D e + 1) (bF e) (Kh D e) le_rfl
      (flagPowsLocalC (bF e)).val w).val =
      gateFields (Kh D e) (bF e) (dNum (K₂ D e) (Qn D e) (Bn e) (splitR w)) := by
  simp only [gfLocalC, bitsNatRightLocalC_val, flagHPowLocalC_val, flagResLocalC_val,
    gateFields, dNum]

/-- The counted gate fields of the record part of a lookup word, passing the certified layout
widths from `denseLayoutLocalC` to `gfLocalC`, returning the bit-field function `Fin (Kx D e) → ZMod 2` together with its extraction and bit-encoding tariffs. -/
def gfC (w : Fin (K₁ D + K₂ D e) → ZMod 2) : Cnt (Fin (Kx D e) → ZMod 2) :=
  let lay := denseLayoutLocalC D e
  let L := lay.val
  let fp := flagPowsLocalC L.bFVal
  have hk12 : L.k1 + L.k2Val ≤ K₁ D + K₂ D e := by
    change (denseLayoutLocalC D e).val.k1 + (denseLayoutLocalC D e).val.k2Val ≤ K₁ D + K₂ D e
    rw [denseLayoutLocalC_val]
  have hkx : L.khVal + L.bFVal = Kx D e := by
    change (denseLayoutLocalC D e).val.khVal + (denseLayoutLocalC D e).val.bFVal = Kh D e + bF e
    rw [denseLayoutLocalC_val]
  let r := gfLocalC L.k1 L.k2Val L.bn L.qn1 L.bFVal L.khVal hk12 fp.val w
  ⟨fun i => r.val (Fin.cast hkx.symm i), lay.cost + fp.cost + r.cost⟩

omit [NeZero D] in
theorem gfC_val (w : Fin (K₁ D + K₂ D e) → ZMod 2) :
    (gfC D e w).val = gateFields (Kh D e) (bF e) (dNum (K₂ D e) (Qn D e) (Bn e) (splitR w)) := by
  unfold gfC
  dsimp only
  generalize_proofs hk12 hkx
  generalize hL : (denseLayoutLocalC D e).val = L at hk12 hkx ⊢
  have hLeq := hL.symm.trans (denseLayoutLocalC_val D e)
  subst hLeq
  exact gfLocalC_val (D := D) (e := e) w

/-- The first part of the gate fields: those of the interval that contains the offset. -/
def partX₁ (es : List (Ent D e)) (vd : Bool) : BF :=
  if vd then BF.xorL (es.map fun en =>
    .and (selF D e en.2.1 en.2.2.1) (BF.parF (nIn D e) (gfC D e en.2.2.2.1).val))
  else .const 0

/-- The second part of the gate fields: those of the label whose code is the label word, and of
the label `0` (the first entry) if the label word is no label's code. -/
def partX₂ (es : List (Ent D e)) : BF :=
  .xor (BF.xorL (es.map fun en =>
      .and (BF.eqF (pL D e) en.1 (K₁ D)) (BF.parF (nIn D e) (gfC D e en.2.2.2.2).val)))
    (.and (.not (BF.xorL (es.map fun en => BF.eqF (pL D e) en.1 (K₁ D))))
      (BF.parF (nIn D e) (gfC D e (es.getD 0 default).2.2.2.2).val))

/-- **The emitted formula with complete records**: the formula `form` of the record words plus
`[tag present] · ([tag = false] X₁ ⊕ [tag = true] X₂)` for the gate fields. -/
def formX (es : List (Ent D e)) (vd : Bool) : BF :=
  .xor (form D e es vd)
    (.and (.var (pT D e))
      (.xor (.and (.not (.var (pT D e + 1))) (partX₁ D e es vd))
        (.and (.var (pT D e + 1)) (partX₂ D e es))))

/-- Numeric record for one dense-oracle entry `(k, lo, hi, rIdx, hVal, fResVal)`: carries the
mixed-radix record index `rIdx` and single gate-field pair `(hVal, fResVal)` computed once per
entry so formula emission reads numeric fields directly without constructing `Fin`-function
words or unpacking them via `bitsNat`. -/
structure DenseRow where
  k : ℕ
  lo : ℕ
  hi : ℕ
  rIdx : ℕ
  hVal : ℕ
  fResVal : ℕ

/-- Compatibility between a numeric `DenseRow` and an `Ent D e` entry: matching label, interval,
record code `natBits (K₂ D e) row.rIdx`, and identical gate fields for both lookup words. -/
def RowMatchesEnt (row : DenseRow) (en : Ent D e) : Prop :=
  row.k = en.1 ∧ row.lo = en.2.1 ∧ row.hi = en.2.2.1 ∧
  row.k < 2 ^ K₁ D ∧ row.rIdx < 2 ^ K₂ D e ∧
  row.hVal < 2 ^ Kh D e ∧ row.fResVal < 2 ^ bF e ∧
  en.2.2.2.1 = Fin.append (natBits (K₁ D) row.k) (natBits (K₂ D e) row.rIdx) ∧
  en.2.2.2.2 = Fin.append 0 (natBits (K₂ D e) row.rIdx) ∧
  (gfC D e en.2.2.2.1).val = Fin.append (natBits (Kh D e) row.hVal) (natBits (bF e) row.fResVal) ∧
  (gfC D e en.2.2.2.2).val = Fin.append (natBits (Kh D e) row.hVal) (natBits (bF e) row.fResVal)

/-- Assembled per-entry formula parts emitted in one pass so each materialized `selF`, `eqF`,
record-suffix parity, and gate-field parity is built once and shared across base and
complete-record parts. -/
structure EmitParts where
  p1 : BF
  p2Main : BF
  eqXor : BF
  pX1 : BF
  pX2Main : BF
  headPar : Option (BF × BF)

/-- Single-pass counted emitter over numeric `DenseRow` records: builds `eqF`, the shared
record-suffix parity `parRec`, word-2 parity `parW2`, and the single gate-field parity `parG`
once per entry; when `vd` holds, builds `selF` and word-1 prefix parity `parW1` once per entry
and reuses `sel`, `parRec`, and `parG` with explicit tree-copy charges. -/
def emitEntriesLocalC (L : DenseLayout) (vd : Bool) : List DenseRow → Cnt EmitParts
  | [] =>
      ⟨{ p1 := BF.const 0, p2Main := BF.const 0, eqXor := BF.const 0,
         pX1 := BF.const 0, pX2Main := BF.const 0, headPar := none },
       5 * cN L.nInXVal L.nInXVal⟩
  | row :: rest =>
      let cNode := cN L.nInXVal L.nInXVal
      let eq := eqFLocalC L.nInXVal L.pLVal row.k L.k1
      let parRec := parNatLoopLocalC L.nInXVal L.k2Val L.k1 row.rIdx (BF.const 0)
      let parW2 := parZeroLoopLocalC L.nInXVal L.k1 parRec.val
      let parGF := parNatLoopLocalC L.nInXVal L.bFVal L.nInKhVal row.fResVal (BF.const 0)
      let parG := parNatLoopLocalC L.nInXVal L.khVal L.nInVal row.hVal parGF.val
      let recRes := emitEntriesLocalC L vd rest
      let p2Main := BF.xor (BF.and eq.val parW2.val) recRes.val.p2Main
      let eqXor := BF.xor eq.val recRes.val.eqXor
      let pX2Main := BF.xor (BF.and eq.val parG.val) recRes.val.pX2Main
      let baseCost := eq.cost + parRec.cost + parW2.cost + parGF.cost + parG.cost + recRes.cost +
        (2 * eq.val.size + 7) * cNode
      if vd then
        let sel := selFLocalC L.nInXVal L.pOVal L.qVal L.qn row.lo row.hi
        let parW1 := parNatLoopLocalC L.nInXVal L.k1 0 row.k parRec.val
        let p1 := BF.xor (BF.and sel.val parW1.val) recRes.val.p1
        let pX1 := BF.xor (BF.and sel.val parG.val) recRes.val.pX1
        ⟨{ p1 := p1, p2Main := p2Main, eqXor := eqXor, pX1 := pX1, pX2Main := pX2Main,
           headPar := some (parW2.val, parG.val) },
         baseCost + sel.cost + parW1.cost +
           (sel.val.size + parRec.val.size + parG.val.size + 4) * cNode⟩
      else
        ⟨{ p1 := BF.const 0, p2Main := p2Main, eqXor := eqXor,
           pX1 := BF.const 0, pX2Main := pX2Main,
           headPar := some (parW2.val, parG.val) },
         baseCost + 2 * cNode⟩

/-- Single-pass counted emitter of the complete-record formula `formX` from numeric `DenseRow`
records: reuses `emitEntriesLocalC` parts, head-entry fallback parities, and `notEqXor` across
base and complete-record halves, charging every reused tree copy and all 22 top-level gates. -/
def emitFormXLocalC (L : DenseLayout) (rows : List DenseRow) (vd : Bool) : Cnt BF :=
  let parts := emitEntriesLocalC L vd rows
  let cNode := cN L.nInXVal L.nInXVal
  let fb : Cnt (BF × BF) :=
    match parts.val.headPar with
    | some p => ⟨p, (p.1.size + p.2.size) * cNode⟩
    | none =>
        let pw := parZeroLoopLocalC L.nInXVal L.pTVal (BF.const 0)
        let pg := parZeroLoopLocalC L.nInXVal L.kxVal (BF.const 0)
        ⟨(pw.val, pg.val), pw.cost + pg.cost + 2 * cNode⟩
  let notEqXor := BF.not parts.val.eqXor
  let part2 := BF.xor parts.val.p2Main (BF.and notEqXor fb.val.1)
  let partX2 := BF.xor parts.val.pX2Main (BF.and notEqXor fb.val.2)
  let f0 := BF.and (BF.var L.pTVal)
    (BF.xor (BF.and (BF.not (BF.var L.pT1Val)) parts.val.p1)
      (BF.and (BF.var L.pT1Val) part2))
  let f := BF.xor f0
    (BF.and (BF.var L.pTVal)
      (BF.xor (BF.and (BF.not (BF.var L.pT1Val)) parts.val.pX1)
        (BF.and (BF.var L.pT1Val) partX2)))
  ⟨f, parts.cost + fb.cost + (notEqXor.size + 22) * cNode⟩

omit [NeZero D] in
theorem emitEntriesLocalC_val (vd : Bool) :
    ∀ {rows : List DenseRow} {es : List (Ent D e)},
      List.Forall₂ (RowMatchesEnt D e) rows es →
      (emitEntriesLocalC (denseLayoutLocalC D e).val vd rows).val =
        { p1 := part₁ D e es vd,
          p2Main := BF.xorL (es.map fun en =>
            BF.and (BF.eqF (pL D e) en.1 (K₁ D)) (BF.parF 0 en.2.2.2.2)),
          eqXor := BF.xorL (es.map fun en => BF.eqF (pL D e) en.1 (K₁ D)),
          pX1 := partX₁ D e es vd,
          pX2Main := BF.xorL (es.map fun en =>
            BF.and (BF.eqF (pL D e) en.1 (K₁ D)) (BF.parF (nIn D e) (gfC D e en.2.2.2.2).val)),
          headPar := match es with
            | [] => none
            | en :: _ => some (BF.parF 0 en.2.2.2.2, BF.parF (nIn D e) (gfC D e en.2.2.2.2).val) }
  | [], [], .nil => by
      cases vd <;> rfl
  | row :: rest, en :: esRest, .cons hr hrest => by
      obtain ⟨hk_eq, hlo_eq, hhi_eq, hk_lt, hr_lt, hh_lt, hf_lt, hw1, hw2, hg1, hg2⟩ := hr
      have ih := emitEntriesLocalC_val vd hrest
      have hpW2 : (parZeroLoopLocalC (nInX D e) (K₁ D)
          (parNatLoopLocalC (nInX D e) (K₂ D e) (K₁ D) row.rIdx (BF.const 0)).val).val =
          BF.parF 0 en.2.2.2.2 := by
        rw [hw2]
        simpa [zero_add] using parZeroLoopLocalC_append_eq (nInX D e) 0 row.rIdx (K₁ D) (K₂ D e) hr_lt
      have hpW1 : (parNatLoopLocalC (nInX D e) (K₁ D) 0 row.k
          (parNatLoopLocalC (nInX D e) (K₂ D e) (K₁ D) row.rIdx (BF.const 0)).val).val =
          BF.parF 0 en.2.2.2.1 := by
        rw [hw1]
        simpa [zero_add] using parNatLoopLocalC_append_eq (nInX D e) 0 row.k row.rIdx (K₁ D) (K₂ D e) hk_lt hr_lt
      have hpG2 : (parNatLoopLocalC (nInX D e) (Kh D e) (nIn D e) row.hVal
          (parNatLoopLocalC (nInX D e) (bF e) (nIn D e + Kh D e) row.fResVal (BF.const 0)).val).val =
          BF.parF (nIn D e) (gfC D e en.2.2.2.2).val := by
        rw [hg2]
        exact parNatLoopLocalC_append_eq (nInX D e) (nIn D e) row.hVal row.fResVal (Kh D e) (bF e) hh_lt hf_lt
      have hgf_eq : (gfC D e en.2.2.2.1).val = (gfC D e en.2.2.2.2).val := hg1.trans hg2.symm
      unfold emitEntriesLocalC
      rw [denseLayoutLocalC_val]
      dsimp only
      rw [← denseLayoutLocalC_val D e, ih]
      simp only [eqFLocalC_val, selFLocalC_val, hlo_eq, hhi_eq]
      rw [hpW2, hpG2]
      cases vd
      · simp only [Bool.false_eq_true, ↓reduceIte, hk_eq, part₁, partX₁, List.map_cons, BF.xorL]
      · simp only [↓reduceIte, part₁, partX₁, List.map_cons, BF.xorL, hgf_eq]
        rw [hpW1, hk_eq]

omit [NeZero D] in
theorem emitFormXLocalC_val (vd : Bool) {rows : List DenseRow} {es : List (Ent D e)}
    (h : List.Forall₂ (RowMatchesEnt D e) rows es) :
    (emitFormXLocalC (denseLayoutLocalC D e).val rows vd).val = formX D e es vd := by
  unfold emitFormXLocalC
  dsimp only
  rw [emitEntriesLocalC_val D e vd h]
  rw [denseLayoutLocalC_val]
  dsimp only
  cases h with
  | nil =>
      have hpw : (parZeroLoopLocalC (nInX D e) (pT D e) (BF.const 0)).val =
          BF.parF 0 (default : Ent D e).2.2.2.2 :=
        parZeroLoopLocalC_zero_eq (nInX D e) 0 (K₁ D + K₂ D e)
      have hgf0 : (gfC D e (default : Ent D e).2.2.2.2).val = (0 : Fin (Kx D e) → ZMod 2) := by
        rw [gfC_val]
        change gateFields (Kh D e) (bF e) (dNum (K₂ D e) (Qn D e) (Bn e) (splitR (0 : Fin (K₁ D + K₂ D e) → ZMod 2))) = 0
        rw [splitR_zero, dNum_zero, gateFields_zero]
      have hpg : (parZeroLoopLocalC (nInX D e) (Kx D e) (BF.const 0)).val =
          BF.parF (nIn D e) (gfC D e (default : Ent D e).2.2.2.2).val := by
        rw [hgf0]; exact parZeroLoopLocalC_zero_eq (nInX D e) (nIn D e) (Kx D e)
      simp only [hpw, hpg, List.map_nil, formX, form, part₂, partX₂, List.getD_nil]
  | cons _ _ =>
      simp only [List.map_cons, formX, form, part₂, partX₂, List.getD_cons_zero]

private theorem emitEntriesLocalC_eqXor_size (L : DenseLayout) (vd : Bool) :
    ∀ rows : List DenseRow,
      (emitEntriesLocalC L vd rows).val.eqXor.size ≤ rows.length * (3 * L.k1 + 2) + 1
  | [] => by simp [emitEntriesLocalC, BF.size]
  | row :: rest => by
      have ih := emitEntriesLocalC_eqXor_size L vd rest
      have heq : (eqFLocalC L.nInXVal L.pLVal row.k L.k1).val.size ≤ 3 * L.k1 + 1 := by
        rw [eqFLocalC_val]; exact BF.size_eqF _ _ _
      unfold emitEntriesLocalC
      dsimp only
      split_ifs <;> dsimp only [BF.size]
      · have hr : (row :: rest).length * (3 * L.k1 + 2) =
            (3 * L.k1 + 2) + rest.length * (3 * L.k1 + 2) := by simp; ring
        omega
      · have hr : (row :: rest).length * (3 * L.k1 + 2) =
            (3 * L.k1 + 2) + rest.length * (3 * L.k1 + 2) := by simp; ring
        omega

private theorem emitEntriesLocalC_headPar_size (L : DenseLayout) (vd : Bool) :
    ∀ (rows : List DenseRow) (p : BF × BF),
      (emitEntriesLocalC L vd rows).val.headPar = some p →
      p.1.size = 2 * (L.k1 + L.k2Val) + 1 ∧ p.2.size = 2 * (L.khVal + L.bFVal) + 1
  | [], _, h => by simp [emitEntriesLocalC] at h
  | row :: rest, p, h => by
      unfold emitEntriesLocalC at h
      dsimp only at h
      split_ifs at h <;> dsimp only at h <;> cases h <;>
        simp only [size_parZeroLoopLocalC, size_parNatLoopLocalC, BF.size] <;>
        exact ⟨by omega, by omega⟩

omit [NeZero D] in
theorem emitEntriesLocalC_cost_le {X0 Z : ℕ} (hZ : 2 ≤ Z) (hX : X0.size ≤ Z)
    (hD : D ≤ X0) (hQ : Qn D e ≤ X0) (hnX : (nInX D e).size ≤ Z)
    (hK1 : (K₁ D).size ≤ Z) (hK2 : (K₂ D e).size ≤ Z) (hq : (q D e).size ≤ Z)
    (hKh : (Kh D e).size ≤ Z) (hbF : (bF e).size ≤ Z)
    (hpL : (pL D e + K₁ D).size ≤ Z) (hpO : (pO D e + q D e).size ≤ Z)
    (hK1K2 : (K₁ D + K₂ D e).size ≤ Z) (hnInKh : (nIn D e + Kh D e).size ≤ Z)
    (hvd : Bool) :
    ∀ rows : List DenseRow,
      (∀ r ∈ rows, r.k < D ∧ r.lo ≤ X0 ∧ r.hi ≤ X0 ∧
        r.rIdx.size ≤ Z ∧ r.hVal.size ≤ Z ∧ r.fResVal.size ≤ Z) →
      (emitEntriesLocalC (denseLayoutLocalC D e).val hvd rows).cost ≤
        rows.length * ((24 * K₁ D + 9 * K₂ D e + 26 * q D e + 9 * Kx D e + 28) * uN Z) +
          5 * uN Z
  | [], _ => by
      unfold emitEntriesLocalC
      rw [denseLayoutLocalC_val]
      dsimp only
      have cn : cN (nInX D e) (nInX D e) ≤ uN Z := cN_le_uN hnX hnX
      omega
  | row :: rest, hmem => by
      have h0 := hmem row List.mem_cons_self
      have ih := emitEntriesLocalC_cost_le hZ hX hD hQ hnX hK1 hK2 hq hKh hbF hpL hpO hK1K2 hnInKh
        hvd rest (fun r hr => hmem r (List.mem_cons_of_mem _ hr))
      have cn : cN (nInX D e) (nInX D e) ≤ uN Z := cN_le_uN hnX hnX
      have h0_k : row.k.size ≤ Z := le_trans (Nat.size_le_size (by omega : row.k ≤ X0)) hX
      have h0_lo : row.lo.size ≤ Z := le_trans (Nat.size_le_size h0.2.1) hX
      have h0_hi : row.hi.size ≤ Z := le_trans (Nat.size_le_size h0.2.2.1) hX
      have hQn_sz : (Qn D e).size ≤ Z := le_trans (Nat.size_le_size hQ) hX
      have h0K1 : (0 + K₁ D).size ≤ Z := by simpa using hK1
      have hnInKhBF : (nIn D e + Kh D e + bF e).size ≤ Z := by
        simpa [nInX, Kx, Nat.add_assoc] using hnX
      have ceq := eqFLocalC_cost_le (nInX := nInX D e) (b := pL D e) (c := row.k) (k := K₁ D)
        hZ hnX hK1 hpL h0_k
      have csel := selFLocalC_cost_le (nInX := nInX D e) (pO := pO D e) (q := q D e)
        (qn := Qn D e) (lo := row.lo) (hi := row.hi) hZ hnX hq hpO hQn_sz h0_lo h0_hi
      have cpRec := parNatLoopLocalC_cost_le (nInX := nInX D e) hZ hnX (K₂ D e) (K₁ D) row.rIdx
        (BF.const 0) hK2 hK1K2 h0.2.2.2.1
      have cpW2 := parZeroLoopLocalC_cost_le (nInX := nInX D e) hZ hnX (K₁ D)
        (parNatLoopLocalC (nInX D e) (K₂ D e) (K₁ D) row.rIdx (BF.const 0)).val hK1
      have cpW1 := parNatLoopLocalC_cost_le (nInX := nInX D e) hZ hnX (K₁ D) 0 row.k
        (parNatLoopLocalC (nInX D e) (K₂ D e) (K₁ D) row.rIdx (BF.const 0)).val hK1 h0K1 h0_k
      have cpGF := parNatLoopLocalC_cost_le (nInX := nInX D e) hZ hnX (bF e) (nIn D e + Kh D e)
        row.fResVal (BF.const 0) hbF hnInKhBF h0.2.2.2.2.2
      have cpG := parNatLoopLocalC_cost_le (nInX := nInX D e) hZ hnX (Kh D e) (nIn D e) row.hVal
        (parNatLoopLocalC (nInX D e) (bF e) (nIn D e + Kh D e) row.fResVal (BF.const 0)).val
        hKh hnInKh h0.2.2.2.2.1
      have hszEq : (eqFLocalC (nInX D e) (pL D e) row.k (K₁ D)).val.size ≤ 3 * K₁ D + 1 := by
        rw [eqFLocalC_val]; exact BF.size_eqF _ _ _
      have hszSel : (selFLocalC (nInX D e) (pO D e) (q D e) (Qn D e) row.lo row.hi).val.size ≤
          8 * q D e + 4 := by
        rw [selFLocalC_val]; exact size_selF _ _
      have hszRec : (parNatLoopLocalC (nInX D e) (K₂ D e) (K₁ D) row.rIdx (BF.const 0)).val.size =
          2 * K₂ D e + 1 := by
        rw [size_parNatLoopLocalC]; rfl
      have hszG : (parNatLoopLocalC (nInX D e) (Kh D e) (nIn D e) row.hVal
          (parNatLoopLocalC (nInX D e) (bF e) (nIn D e + Kh D e) row.fResVal (BF.const 0)).val).val.size =
          2 * Kx D e + 1 := by
        rw [size_parNatLoopLocalC, size_parNatLoopLocalC]; simp only [BF.size, Kx]; omega
      have hcopyEq : (2 * (eqFLocalC (nInX D e) (pL D e) row.k (K₁ D)).val.size + 7) *
          cN (nInX D e) (nInX D e) ≤ (6 * K₁ D + 9) * uN Z :=
        Nat.mul_le_mul (by omega) cn
      have hcopyVd : ((selFLocalC (nInX D e) (pO D e) (q D e) (Qn D e) row.lo row.hi).val.size +
          (parNatLoopLocalC (nInX D e) (K₂ D e) (K₁ D) row.rIdx (BF.const 0)).val.size +
          (parNatLoopLocalC (nInX D e) (Kh D e) (nIn D e) row.hVal
            (parNatLoopLocalC (nInX D e) (bF e) (nIn D e + Kh D e) row.fResVal (BF.const 0)).val).val.size +
          4) * cN (nInX D e) (nInX D e) ≤ (8 * q D e + 2 * K₂ D e + 2 * Kx D e + 10) * uN Z :=
        Nat.mul_le_mul (by omega) cn
      unfold emitEntriesLocalC
      rw [denseLayoutLocalC_val]
      dsimp only
      rw [← denseLayoutLocalC_val D e]
      have hKx_def : Kx D e = Kh D e + bF e := rfl
      have hstep : (24 * K₁ D + 9 * K₂ D e + 26 * q D e + 9 * Kx D e + 28) * uN Z =
          (8 * K₁ D + 1) * uN Z + 7 * K₂ D e * uN Z + 3 * K₁ D * uN Z +
          7 * bF e * uN Z + 7 * Kh D e * uN Z + (6 * K₁ D + 9) * uN Z +
          (18 * q D e + 8) * uN Z + 7 * K₁ D * uN Z +
          (8 * q D e + 2 * K₂ D e + 2 * Kx D e + 10) * uN Z := by rw [hKx_def]; ring
      have hlen : (row :: rest).length *
          ((24 * K₁ D + 9 * K₂ D e + 26 * q D e + 9 * Kx D e + 28) * uN Z) =
          (24 * K₁ D + 9 * K₂ D e + 26 * q D e + 9 * Kx D e + 28) * uN Z +
          rest.length * ((24 * K₁ D + 9 * K₂ D e + 26 * q D e + 9 * Kx D e + 28) * uN Z) := by
        simp only [List.length_cons]; ring
      split_ifs <;> dsimp only
      · linarith only [ih, ceq, csel, cpRec, cpW2, cpW1, cpGF, cpG, hcopyEq, hcopyVd, hstep, hlen]
      · have h2c : 2 * cN (nInX D e) (nInX D e) ≤
            (8 * q D e + 2 * K₂ D e + 2 * Kx D e + 10) * uN Z :=
          Nat.mul_le_mul (by omega) cn
        have h0a : 0 ≤ (18 * q D e + 8) * uN Z := Nat.zero_le _
        have h0b : 0 ≤ 7 * K₁ D * uN Z := Nat.zero_le _
        linarith only [ih, ceq, cpRec, cpW2, cpGF, cpG, hcopyEq, h2c, hstep, hlen, h0a, h0b]

omit [NeZero D] in
theorem emitFormXLocalC_cost_le {X0 Z : ℕ} (hZ : 2 ≤ Z) (hX : X0.size ≤ Z)
    (hD : D ≤ X0) (hQ : Qn D e ≤ X0) (hnX : (nInX D e).size ≤ Z)
    (hK1 : (K₁ D).size ≤ Z) (hK2 : (K₂ D e).size ≤ Z) (hq : (q D e).size ≤ Z)
    (hKh : (Kh D e).size ≤ Z) (hbF : (bF e).size ≤ Z)
    (hpT : (pT D e).size ≤ Z) (hKx : (Kx D e).size ≤ Z)
    (hpL : (pL D e + K₁ D).size ≤ Z) (hpO : (pO D e + q D e).size ≤ Z)
    (hnInKh : (nIn D e + Kh D e).size ≤ Z)
    (rows : List DenseRow) (vd : Bool)
    (hmem : ∀ r ∈ rows, r.k < D ∧ r.lo ≤ X0 ∧ r.hi ≤ X0 ∧
      r.rIdx.size ≤ Z ∧ r.hVal.size ≤ Z ∧ r.fResVal.size ≤ Z) :
    (emitFormXLocalC (denseLayoutLocalC D e).val rows vd).cost ≤
      (rows.length * (27 * K₁ D + 9 * K₂ D e + 26 * q D e + 9 * Kx D e + 30) +
        3 * (K₁ D + K₂ D e) + 3 * Kx D e + 31) * uN Z := by
  have cn : cN (nInX D e) (nInX D e) ≤ uN Z := cN_le_uN hnX hnX
  have hparts := emitEntriesLocalC_cost_le D e hZ hX hD hQ hnX hK1 hK2 hq hKh hbF hpL hpO hpT
    hnInKh vd rows hmem
  have heqXor_sz : (emitEntriesLocalC (denseLayoutLocalC D e).val vd rows).val.eqXor.size ≤
      rows.length * (3 * K₁ D + 2) + 1 := by
    have h1 := emitEntriesLocalC_eqXor_size (denseLayoutLocalC D e).val vd rows
    have hk1 : (denseLayoutLocalC D e).val.k1 = K₁ D := by rw [denseLayoutLocalC_val]
    rwa [hk1] at h1
  have hfb : (match (emitEntriesLocalC (denseLayoutLocalC D e).val vd rows).val.headPar with
      | some p => (⟨p, (p.1.size + p.2.size) * cN (nInX D e) (nInX D e)⟩ : Cnt (BF × BF))
      | none =>
          let pw := parZeroLoopLocalC (nInX D e) (pT D e) (BF.const 0)
          let pg := parZeroLoopLocalC (nInX D e) (Kx D e) (BF.const 0)
          ⟨(pw.val, pg.val), pw.cost + pg.cost + 2 * cN (nInX D e) (nInX D e)⟩).cost ≤
      (3 * (K₁ D + K₂ D e) + 3 * Kx D e + 2) * uN Z := by
    cases hhp : (emitEntriesLocalC (denseLayoutLocalC D e).val vd rows).val.headPar with
    | none =>
        dsimp only
        have cp1 := parZeroLoopLocalC_cost_le (nInX := nInX D e) hZ hnX (pT D e) (BF.const 0) hpT
        have cp2 := parZeroLoopLocalC_cost_le (nInX := nInX D e) hZ hnX (Kx D e) (BF.const 0) hKx
        have hpT_def : pT D e = K₁ D + K₂ D e := rfl
        rw [hpT_def] at cp1 ⊢
        have hr : (3 * (K₁ D + K₂ D e) + 3 * Kx D e + 2) * uN Z =
            3 * (K₁ D + K₂ D e) * uN Z + 3 * Kx D e * uN Z + 2 * uN Z := by ring
        omega
    | some p =>
        dsimp only
        have hps := emitEntriesLocalC_headPar_size (denseLayoutLocalC D e).val vd rows p hhp
        rw [denseLayoutLocalC_val] at hps
        dsimp only at hps
        have hKx_def : Kx D e = Kh D e + bF e := rfl
        exact Nat.mul_le_mul (by omega) cn
  have htop : ((BF.not (emitEntriesLocalC (denseLayoutLocalC D e).val vd rows).val.eqXor).size + 22) *
      cN (nInX D e) (nInX D e) ≤ (rows.length * (3 * K₁ D + 2) + 24) * uN Z := by
    simp only [BF.size]
    exact Nat.mul_le_mul (by omega) cn
  unfold emitFormXLocalC
  dsimp only
  have hLval : (denseLayoutLocalC D e).val.nInXVal = nInX D e ∧
      (denseLayoutLocalC D e).val.pTVal = pT D e ∧
      (denseLayoutLocalC D e).val.kxVal = Kx D e := by
    rw [denseLayoutLocalC_val]; exact ⟨rfl, rfl, rfl⟩
  rw [hLval.1, hLval.2.1, hLval.2.2]
  have hring :
      (rows.length * (27 * K₁ D + 9 * K₂ D e + 26 * q D e + 9 * Kx D e + 30) +
        3 * (K₁ D + K₂ D e) + 3 * Kx D e + 31) * uN Z =
      (rows.length * ((24 * K₁ D + 9 * K₂ D e + 26 * q D e + 9 * Kx D e + 28) * uN Z) +
        5 * uN Z) +
      (3 * (K₁ D + K₂ D e) + 3 * Kx D e + 2) * uN Z +
      (rows.length * (3 * K₁ D + 2) + 24) * uN Z := by ring
  linarith only [hparts, hfb, htop, hring]

variable {D e}

/-! ### Correctness -/

omit [NeZero D] in
theorem recAt_lo (y : Fin D → QC) (x : Fin D) :
    recAt D e y x (lo D e y x) = recOfR (Qn D e) (Bn e) (recs D e y) x := rfl

omit [NeZero D] in
theorem addrLo_reg (a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) :
    (addrLo D e a).2.2 = projReg D e a.2.2 := rfl

omit [NeZero D] in
theorem inBitsX_lo (a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) {i : ℕ}
    (hi : i < nIn D e) : inBitsX D e a i = inBits D e (addrLo D e a) i := by
  simp only [inBitsX, hi, ↓reduceDIte]

omit [NeZero D] in
theorem evalX_lo (a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) {f : BF}
    (hf : f.VarsLt (nIn D e)) :
    f.eval (inBitsX D e a) = f.eval (inBits D e (addrLo D e a)) :=
  BF.eval_congr (fun _ hi => inBitsX_lo a hi) hf

omit [NeZero D] in
theorem eval_parF_X (g : Fin (Kx D e) → ZMod 2)
    (a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) :
    (BF.parF (nIn D e) g).eval (inBitsX D e a) = dot g (splitR (splitR a.1)) := by
  rw [BF.eval_parF, dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ¬ nIn D e + (i : ℕ) < nIn D e := by omega
  have h2 : nIn D e + (i : ℕ) < nIn D e + Kx D e := by have := i.2; omega
  simp only [inBitsX, h1, h2, ↓reduceDIte]
  congr 2
  exact Fin.ext (Nat.add_sub_cancel_left _ _)

omit [NeZero D] in
/-- The parity of a complete word: the parity of the record word with the mask without the gate
fields, plus the parity of the gate fields. -/
theorem dot_gWord_split (w : Fin (K₁ D + K₂ D e) → ZMod 2)
    (m : Fin (K₁ D + (K₂ D e + Kx D e)) → ZMod 2) :
    dot (gWord (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e) w) m =
      dot w (maskLo D e m) +
        dot (gateFields (Kh D e) (bF e) (dNum (K₂ D e) (Qn D e) (Bn e) (splitR w)))
          (splitR (splitR m)) := by
  have hm : m = Fin.append (splitL m) (Fin.append (splitL (splitR m)) (splitR (splitR m))) := by
    rw [append_split, append_split]
  have hw : dot w (maskLo D e m) =
      dot (Fin.append (splitL w) (splitR w)) (maskLo D e m) := by rw [append_split]
  rw [hw, maskLo, dot_append]
  conv_lhs => rw [hm]
  rw [gWord, gRec, dot_append, dot_append, add_assoc]

theorem eval_partX₁ (y : Fin D → QC) (a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) :
    (partX₁ D e (ents D e y) (valid D e y)).eval (inBitsX D e a) =
      dot (gateFields (Kh D e) (bF e) (dNum (K₂ D e) (Qn D e) (Bn e)
        (splitR (words D e y false (projReg D e a.2.2))))) (splitR (splitR a.1)) := by
  unfold partX₁ valid
  by_cases h : ∑ x, (recs D e y).len x = Qn D e
  · simp only [h, decide_true, ↓reduceIte]
    rw [BF.eval_xorL, ents, List.map_map, List.map_map, ← Fin.sum_univ_def]
    simp only [Function.comp_apply, entAt, BF.eval, evalX_lo a (varsLt_selF _ _), eval_selF,
      eval_parF_X, iv_iff y h (addrLo D e a).2.2.2, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, words, wordR₁, h, ↓reduceDIte, id, gfC_val,
      splitR_append, Bool.false_eq_true, recAt_lo, addrLo_reg]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BF.eval, words, wordR₁,
      ↓reduceDIte, splitR_zero, dNum_zero, gateFields_zero, dot_zero_left]

theorem eval_partX₂ (y : Fin D → QC) (a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) :
    (partX₂ D e (ents D e y)).eval (inBitsX D e a) =
      dot (gateFields (Kh D e) (bF e) (dNum (K₂ D e) (Qn D e) (Bn e)
        (splitR (words D e y true (projReg D e a.2.2))))) (splitR (splitR a.1)) := by
  have hK : ∀ x : Fin D, (x : ℕ) < 2 ^ K₁ D := fun x => lt_of_lt_of_le x.2 (card_le D)
  have heq : ∀ c, (BF.eqF (pL D e) c (K₁ D)).VarsLt (nIn D e) := fun c =>
    BF.varsLt_eqF c (by simp only [pL, nIn]; omega)
  unfold partX₂
  rw [ents_getD]
  simp only [BF.eval, BF.eval_xorL, ents, List.map_map, ← Fin.sum_univ_def, Function.comp_apply,
    entAt, eval_parF_X, evalX_lo a (heq _), eval_eqF_lb (addrLo D e a) (hK _)]
  have hs := sum_lb (D := D) (bitsNat (addrLo D e a).2.2.1.2.1) fun _ => 1
  simp only [mul_one] at hs
  rw [sum_lb, hs]
  simp only [words, ↓reduceIte, wordR₂, dec_eq, gfC_val, splitR_append]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [recAt_lo, addrLo_reg] at hs ⊢
  by_cases h : bitsNat (projReg D e a.2.2).1.2.1 < D
  · simp only [h, ↓reduceDIte, h11, zero_mul, add_zero]
  · simp only [h, ↓reduceDIte, add_zero, one_mul, zero_add]

/-- **The formula of the exact entries computes the oracle with complete records** on every
encoded address. -/
theorem eval_formX (y : Fin D → QC) (a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) :
    (formX D e (ents D e y) (valid D e y)).eval (inBitsX D e a) = oracleX D e y a := by
  have h0 : K₁ D + K₂ D e < nIn D e := by simp only [nIn]; omega
  have h1 : K₁ D + K₂ D e + 1 < nIn D e := by simp only [nIn]; omega
  have hP : inBitsX D e a (pT D e) = if a.2.1 = none then 0 else 1 := by
    rw [inBitsX_lo a h0, inBits_tagP]; rfl
  have hV : inBitsX D e a (pT D e + 1) = if a.2.1 = some true then 1 else 0 := by
    rw [inBitsX_lo a h1, inBits_tagV]; rfl
  have hF := eval_form y (addrLo D e a)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [formX, BF.eval, evalX_lo a (varsLt_form _ _), hF, hP, hV, eval_partX₁, eval_partX₂]
  obtain ⟨m, ot, r⟩ := a
  cases ot with
  | none => simp [oracle, oracleX, tagOracle, wordFn, tagWord, addrLo, dot_zero_left]
  | some t =>
    have hX : oracleX D e y (m, (some t, r)) =
        dot (gWord (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
          (words D e y t (projReg D e r))) m := rfl
    have hO : oracle D e y (addrLo D e (m, (some t, r))) =
        dot (words D e y t (projReg D e r)) (maskLo D e m) := rfl
    rw [hX, hO, dot_gWord_split]
    cases t
    · simp
    · simp [h11]

/-! ### The counted generator -/

variable (D e)

/-- Single-pass counted numeric record scan over `k = 0..D-1`, consuming precomputed layout `L`
and flag powers `fp`: computes each phase residue via `angleIdxWithPowLocalC` (reusing `L.bn` and
`L.bnHalf` with no `pow2LocalC` per entry), encodes `rIdx = phM + L.bn * (lM + L.qn1 * loM)`
directly with cached radices and counted multiply/add ops (no `recCode`/`codeC`/`enumCodeCost`),
and computes one gate-field pair `(hVal, fResVal)` per entry. -/
def denseRowScanLocalC (L : DenseLayout) (fp : FlagPows) (y : Fin D → QC) :
    ℕ → List ℕ → ℕ → Cnt (List DenseRow)
  | _, [], _ => ⟨[], 0⟩
  | k, l :: ls, lo =>
      if hk : k < D then
        let x : Fin D := ⟨k, hk⟩
        let ph := angleIdxWithPowLocalC L.precVal L.bPVal L.bn L.bnHalf (y x)
        let loM := lo % L.qn1
        let lM := l % L.qn1
        let phM := ph.val % L.bn
        let t1 := L.qn1 * loM
        let t2 := lM + t1
        let t3 := L.bn * t2
        let rIdx := phM + t3
        let hPow := flagHPowLocalC lM
        let fRes := flagResLocalC L.bFVal fp lM hPow.val.2
        let hi := lo + l
        let rest := denseRowScanLocalC L fp y (k + 1) ls hi
        ⟨{ k := k, lo := lo, hi := hi, rIdx := rIdx, hVal := hPow.val.1, fResVal := fRes.val } ::
          rest.val,
         cN k D + ph.cost + cN lo L.qn1 + cN l L.qn1 + cN ph.val L.bn +
         cN L.qn1 loM + cN lM t1 + cN L.bn t2 + cN phM t3 +
         hPow.cost + fRes.cost + cN lo l + cN k 1 + rest.cost⟩
      else
        ⟨[], cN k D⟩

/-- **The self-contained counted generator of the formula with complete records**: computes the
dense layout once (`denseLayoutLocalC`, including `Bn` and `Bn / 2`), builds squared norms once
(`buildListLocalC`), sums them once (`sumQC`), normalizes masses (`massListLocalC`), computes
carried-endpoint interval lengths (`lensLocalC`), sums lengths (`sumNC`), precomputes flag powers
and phase powers once (`flagPowsLocalC`), scans numeric records once (`denseRowScanLocalC`,
using cached radices, counted multiply/add encoding, and one gate-field computation per entry),
and emits both the base formula and complete-record extension in one pass via `emitFormXLocalC`
(materializing `selF`, `eqF`, record-suffix parity, and gate-field parity once per entry). -/
def genXC (y : Fin D → QC) : Cnt BF :=
  let lay := denseLayoutLocalC D e
  let L := lay.val
  let ns := buildListLocalC D fun x => nsqC (y x)
  let S := sumQC ns.val 0
  let ms := massListLocalC S.val ns.val
  let ls := lensLocalC L.qn ms.val 0 0
  let tl := sumNC ls.val 0
  let vd := decide (tl.val = L.qn)
  let fp := flagPowsLocalC L.bFVal
  let rows := denseRowScanLocalC D L fp.val y 0 ls.val 0
  let emitted := emitFormXLocalC L rows.val vd
  ⟨emitted.val, lay.cost + ns.cost + S.cost + ms.cost + ls.cost + tl.cost + cN tl.val L.qn +
    fp.cost + rows.cost + emitted.cost⟩

variable {D e}

omit [NeZero D] in
private theorem finRange_drop_cons_d {k : ℕ} (hk : k < D) :
    (List.finRange D).drop k = ⟨k, hk⟩ :: (List.finRange D).drop (k + 1) := by
  have hk' : k < (List.finRange D).length := by simp [hk]
  rw [List.drop_eq_getElem_cons hk']
  simp

private theorem code_eq_natBits_d (x : Fin D) : code D x = natBits (K₁ D) x.val := by
  unfold code zcode enumCode
  have h0 : ((Enum.equiv (0 : Fin D) : Fin (Enum.card (Fin D))) : ℕ) = 0 := rfl
  rw [h0, natBits_zero, add_zero]
  rfl

omit [NeZero D] in
private theorem recIdx_eq_equiv_d (lo l ph : ℕ) :
    let rc : RecT (Qn D e) (Bn e) :=
      (Fin.ofNat (Qn D e + 1) lo, Fin.ofNat (Qn D e + 1) l, Fin.ofNat (Bn e) ph)
    ph % Bn e + Bn e * (l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1))) =
      (Enum.equiv rc : ℕ) := by
  dsimp only
  rw [Enum.equiv_prod_val, Enum.equiv_prod_val]
  change ph % Bn e + Bn e * (l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1))) =
    (ph % Bn e + Bn e * (l % (Qn D e + 1))) + (Qn D e + 1) * Bn e * (lo % (Qn D e + 1))
  ring

omit [NeZero D] in
private theorem recIdx_lt_d (lo l ph : ℕ) :
    ph % Bn e + Bn e * (l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1))) < 2 ^ K₂ D e := by
  rw [recIdx_eq_equiv_d]
  have h1 : (Enum.equiv ((Fin.ofNat (Qn D e + 1) lo, Fin.ofNat (Qn D e + 1) l,
      Fin.ofNat (Bn e) ph) : RecT (Qn D e) (Bn e))).val < Enum.card (RecT (Qn D e) (Bn e)) :=
    (Enum.equiv _).2
  have h2 : Enum.card (RecT (Qn D e) (Bn e)) = (Qn D e + 1) * (Qn D e + 1) * Bn e := by
    change (Qn D e + 1) * ((Qn D e + 1) * Bn e) = _; ring
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq h1 h2) (rec_fits D e)

omit [NeZero D] in
private theorem dNum_natBits_recIdx_d (lo l ph : ℕ) :
    dNum (K₂ D e) (Qn D e) (Bn e)
      (natBits (K₂ D e) (ph % Bn e + Bn e * (l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1))))) =
      l % (Qn D e + 1) := by
  unfold dNum
  rw [bitsNat_natBits (recIdx_lt_d (D := D) (e := e) lo l ph)]
  have hBpos : 0 < Bn e := Nat.two_pow_pos _
  rw [Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt (Nat.mod_lt ph hBpos), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem denseRowScanLocalC_matches (y : Fin D → QC) :
    ∀ (ls : List ℕ) (k lo : ℕ),
      List.Forall₂ (RowMatchesEnt D e)
        (denseRowScanLocalC D (denseLayoutLocalC D e).val (flagPowsLocalC (bF e)).val y k ls lo).val
        (entsC D e y ((List.finRange D).drop k) ls lo).val
  | [], _, _ => by
      cases ((List.finRange D).drop _) <;> exact List.Forall₂.nil
  | l :: ls, k, lo => by
      unfold denseRowScanLocalC
      split_ifs with hk
      · rw [finRange_drop_cons_d hk]
        dsimp only [entsC]
        have ih := denseRowScanLocalC_matches y ls (k + 1) (lo + l)
        rw [denseLayoutLocalC_val]
        dsimp only
        rw [← denseLayoutLocalC_val D e]
        refine List.Forall₂.cons ?_ ih
        have hph : (angleIdxWithPowLocalC (prec e) (bP e) (Bn e) (2 ^ (bP e + 1 - 2)) (y ⟨k, hk⟩)).val =
            (phC D e y ⟨k, hk⟩).val := by
          unfold Bn phC
          rw [angleIdxWithPowLocalC_val, angleIdxC_val]
        have hk_lt : k < 2 ^ K₁ D := lt_of_lt_of_le hk (card_le D)
        have hr_lt : (phC D e y ⟨k, hk⟩).val % Bn e +
            Bn e * (l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1))) < 2 ^ K₂ D e :=
          recIdx_lt_d lo l _
        have hlM_le : l % (Qn D e + 1) ≤ Qn D e := Nat.lt_succ_iff.1 (Nat.mod_lt l (Nat.succ_pos _))
        have hh_lt : flagH (l % (Qn D e + 1)) < 2 ^ Kh D e := flagH_lt_Kh D e hlM_le
        have hf_lt : flagRes (bF e) (l % (Qn D e + 1)) < 2 ^ bF e := flagRes_lt _ _
        have hrc_eq : recCode (K₂ D e) (Qn D e) (Bn e)
            (Fin.ofNat (Qn D e + 1) lo, Fin.ofNat (Qn D e + 1) l,
              Fin.ofNat (Bn e) (phC D e y ⟨k, hk⟩).val) =
            natBits (K₂ D e) ((phC D e y ⟨k, hk⟩).val % Bn e +
              Bn e * (l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1)))) := by
          unfold recCode enumCode
          rw [recIdx_eq_equiv_d]
        have hcd_eq : (codeC D ⟨k, hk⟩).val = natBits (K₁ D) k := code_eq_natBits_d ⟨k, hk⟩
        have hgf_eq : ∀ u : Fin (K₁ D) → ZMod 2,
            (gfC D e (Fin.append u (natBits (K₂ D e) ((phC D e y ⟨k, hk⟩).val % Bn e +
              Bn e * (l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1))))))).val =
            Fin.append (natBits (Kh D e) (flagH (l % (Qn D e + 1))))
              (natBits (bF e) (flagRes (bF e) (l % (Qn D e + 1)))) := fun u => by
          rw [gfC_val, splitR_append, dNum_natBits_recIdx_d, gateFields]
        simp only [RowMatchesEnt, hph, flagHPowLocalC_val, flagResLocalC_val, hrc_eq, hcd_eq]
        exact ⟨trivial, trivial, trivial, hk_lt, hr_lt, hh_lt, hf_lt, trivial, trivial, hgf_eq _, hgf_eq _⟩
      · have hnil : (List.finRange D).drop k = [] := by
          rw [List.drop_eq_nil_iff, List.length_finRange]; omega
        rw [hnil]; exact List.Forall₂.nil

theorem denseRowScanLocalC_cost_le (y : Fin D → QC) {extraPh Z T : ℕ}
    (hph : ∀ x : Fin D, (angleIdxLocalC (prec e) (bP e) (y x)).cost ≤ (phC D e y x).cost + extraPh)
    (hK2Z : K₂ D e ≤ Z) (hT : TG D e ≤ T) :
    ∀ (ls : List ℕ) (k lo : ℕ), k + ls.length ≤ D →
      (denseRowScanLocalC D (denseLayoutLocalC D e).val (flagPowsLocalC (bF e)).val y k ls lo).cost ≤
        (entsC D e y ((List.finRange D).drop k) ls lo).cost +
          ls.length * (extraPh + cN D D + cN D 1 + 4 * uN Z + (cAngW 16 2 1 + 161000) * T ^ 5)
  | [], _, _, _ => by simp [denseRowScanLocalC]
  | l :: ls, k, lo, hlen => by
      have hk : k < D := by simp only [List.length_cons] at hlen; omega
      unfold denseRowScanLocalC
      simp only [hk, ↓reduceDIte]
      rw [finRange_drop_cons_d hk]
      dsimp only [entsC]
      have ih := denseRowScanLocalC_cost_le y hph hK2Z hT ls (k + 1) (lo + l)
        (by simp only [List.length_cons] at hlen; omega)
      rw [denseLayoutLocalC_val]
      dsimp only
      rw [← denseLayoutLocalC_val D e]
      have hph_c : (angleIdxWithPowLocalC (prec e) (bP e) (Bn e) (2 ^ (bP e + 1 - 2)) (y ⟨k, hk⟩)).cost ≤
          (phC D e y ⟨k, hk⟩).cost + extraPh :=
        (angleIdxWithPowLocalC_cost_le (prec e) (bP e) (y ⟨k, hk⟩)).trans (hph ⟨k, hk⟩)
      have hph_v : (angleIdxWithPowLocalC (prec e) (bP e) (Bn e) (2 ^ (bP e + 1 - 2)) (y ⟨k, hk⟩)).val =
          (phC D e y ⟨k, hk⟩).val := by
        unfold Bn phC; rw [angleIdxWithPowLocalC_val, angleIdxC_val]
      have hQn1_lt : Qn D e + 1 < 2 ^ K₂ D e := by
        have h1 : Qn D e + 1 ≤ 2 ^ (q D e + 1) := by
          unfold Qn; rw [pow_succ]; have := Nat.one_le_two_pow (n := q D e); omega
        exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) (by unfold K₂ bP; omega))
      have hBn_lt : Bn e < 2 ^ K₂ D e :=
        Nat.pow_lt_pow_right (by norm_num) (by unfold K₂; omega)
      have hloM_lt : lo % (Qn D e + 1) < Qn D e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
      have hlM_lt : l % (Qn D e + 1) < Qn D e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
      have hphM_lt : (phC D e y ⟨k, hk⟩).val % Bn e < Bn e := Nat.mod_lt _ (Nat.two_pow_pos _)
      have ht2_lt : l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1)) <
          (Qn D e + 1) * (Qn D e + 1) := by
        have h1 : (Qn D e + 1) * (lo % (Qn D e + 1)) + (Qn D e + 1) ≤ (Qn D e + 1) * (Qn D e + 1) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hloM_lt
        omega
      have ht1_lt : (Qn D e + 1) * (lo % (Qn D e + 1)) < 2 ^ K₂ D e := by
        have h1 : (Qn D e + 1) * (Qn D e + 1) ≤ (Qn D e + 1) * (Qn D e + 1) * Bn e :=
          Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        exact lt_of_lt_of_le (by omega) (h1.trans (rec_fits D e))
      have ht2_lt2 : l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1)) < 2 ^ K₂ D e := by
        have h1 : (Qn D e + 1) * (Qn D e + 1) ≤ (Qn D e + 1) * (Qn D e + 1) * Bn e :=
          Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        exact lt_of_lt_of_le ht2_lt (h1.trans (rec_fits D e))
      have ht3_lt : Bn e * (l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1))) < 2 ^ K₂ D e := by
        have h1 : Bn e * (l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1))) <
            Bn e * ((Qn D e + 1) * (Qn D e + 1)) :=
          Nat.mul_lt_mul_of_pos_left ht2_lt (Nat.two_pow_pos _)
        have h2 : Bn e * ((Qn D e + 1) * (Qn D e + 1)) = (Qn D e + 1) * (Qn D e + 1) * Bn e := by ring
        rw [h2] at h1
        exact lt_of_lt_of_le h1 (rec_fits D e)
      have hszK : ∀ u, u < 2 ^ K₂ D e → u.size ≤ Z := fun u hu => (Nat.size_le.2 hu).trans hK2Z
      have hm1 : cN (Qn D e + 1) (lo % (Qn D e + 1)) ≤ uN Z :=
        cN_le_uN (hszK _ hQn1_lt) (hszK _ (lt_trans hloM_lt hQn1_lt))
      have hm2 : cN (l % (Qn D e + 1)) ((Qn D e + 1) * (lo % (Qn D e + 1))) ≤ uN Z :=
        cN_le_uN (hszK _ (lt_trans hlM_lt hQn1_lt)) (hszK _ ht1_lt)
      have hm3 : cN (Bn e) (l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1))) ≤ uN Z :=
        cN_le_uN (hszK _ hBn_lt) (hszK _ ht2_lt2)
      have hm4 : cN ((phC D e y ⟨k, hk⟩).val % Bn e)
          (Bn e * (l % (Qn D e + 1) + (Qn D e + 1) * (lo % (Qn D e + 1)))) ≤ uN Z :=
        cN_le_uN (hszK _ (lt_trans hphM_lt hBn_lt)) (hszK _ ht3_lt)
      have hlM_le : l % (Qn D e + 1) ≤ Qn D e := Nat.lt_succ_iff.1 hlM_lt
      have hTge : Nat.size (Qn D e) + bF e + 8 ≤ T := by
        have : Nat.size (Qn D e) + bF e + 8 ≤ TG D e := by unfold TG; omega
        omega
      have hT1 : 1 ≤ T := by omega
      have hT35 : T ^ 3 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
      have hh_c : (flagHPowLocalC (l % (Qn D e + 1))).cost ≤ 1000 * T ^ 5 :=
        (flagHPowLocalC_cost_le hlM_le (by omega)).trans (Nat.mul_le_mul_left 1000 hT35)
      have hf_c : (flagResLocalC (bF e) (flagPowsLocalC (bF e)).val (l % (Qn D e + 1))
          (flagHPowLocalC (l % (Qn D e + 1))).val.2).cost ≤
          cAngW 16 2 1 * T ^ 5 + 160000 * T ^ 5 := by
        rw [flagHPowLocalC_val]
        exact flagResLocalC_cost_le hlM_le hTge
      have ck1 : cN k D ≤ cN D D := cN_mono hk.le le_rfl
      have ck2 : cN k 1 ≤ cN D 1 := cN_mono hk.le le_rfl
      have hring : (l :: ls).length * (extraPh + cN D D + cN D 1 + 4 * uN Z + (cAngW 16 2 1 + 161000) * T ^ 5) =
          (extraPh + cN D D + cN D 1 + 4 * uN Z + (cAngW 16 2 1 + 161000) * T ^ 5) +
          ls.length * (extraPh + cN D D + cN D 1 + 4 * uN Z + (cAngW 16 2 1 + 161000) * T ^ 5) := by
        simp only [List.length_cons]; ring
      rw [hph_v, hring]
      have h0e : 0 ≤ enumCodeCost (RecT (Qn D e) (Bn e)) (K₂ D e)
          (Fin.ofNat (Qn D e + 1) lo, Fin.ofNat (Qn D e + 1) l, Fin.ofNat (Bn e) (phC D e y ⟨k, hk⟩).val) :=
        Nat.zero_le _
      have h0c : 0 ≤ (codeC D ⟨k, hk⟩).cost := Nat.zero_le _
      linarith only [ih, hph_c, hm1, hm2, hm3, hm4, hh_c, hf_c, ck1, ck2, h0e, h0c]

private theorem genXC_ms_eq (y : Fin D → QC) :
    ((massListLocalC (sumQC ((buildListLocalC D fun x => nsqC (y x)).val) 0).val
        (buildListLocalC D fun x => nsqC (y x)).val).val) =
      ((Enum.labels (Fin D)).map fun x => massC D y (totC D y).val x).map Cnt.val := by
  rw [massListLocalC_val, buildListLocalC_val, labels_fin, List.map_map, List.map_map]
  have hS : (sumQC ((List.finRange D).map fun x => (nsqC (y x)).val) 0).val = (totC D y).val := by
    rw [totC_val, sumQC_val, zero_add, tot, sum_eq_labels, labels_fin]; rfl
  rw [hS]
  rfl

/-- **The generator emits the formula of the exact entries.** -/
theorem genXC_val (y : Fin D → QC) :
    (genXC D e y).val = formX D e (ents D e y) (valid D e y) := by
  unfold genXC
  dsimp only
  have hms := genXC_ms_eq (D := D) y
  have hqn : (denseLayoutLocalC D e).val.qn = Qn D e := by rw [denseLayoutLocalC_val]
  have hbF : (denseLayoutLocalC D e).val.bFVal = bF e := by rw [denseLayoutLocalC_val]
  have hls : (lensLocalC (denseLayoutLocalC D e).val.qn
      (massListLocalC (sumQC (buildListLocalC D fun x => nsqC (y x)).val 0).val
        (buildListLocalC D fun x => nsqC (y x)).val).val 0 0).val =
      (lensC (Qn D e) (((Enum.labels (Fin D)).map fun x => massC D y (totC D y).val x).map Cnt.val) 0).val := by
    rw [hqn, hms]
    have h0 : (0 : ℕ) = ⌊((Qn D e : ℚ) * (0 : ℚ))⌋₊ := by simp
    conv_lhs => rw [h0]
    exact lensLocalC_val (Qn D e) _ 0
  set L := (denseLayoutLocalC D e).val
  set ls := lensLocalC L.qn
    (massListLocalC (sumQC (buildListLocalC D fun x => nsqC (y x)).val 0).val
      (buildListLocalC D fun x => nsqC (y x)).val).val 0 0
  have hmatches : List.Forall₂ (RowMatchesEnt D e)
      (denseRowScanLocalC D L (flagPowsLocalC L.bFVal).val y 0 ls.val 0).val
      (ents D e y) := by
    rw [hbF]
    have hm := denseRowScanLocalC_matches (D := D) (e := e) y ls.val 0 0
    have hes : (entsC D e y ((List.finRange D).drop 0) ls.val 0).val = ents D e y := by
      rw [List.drop_zero, ← labels_fin, hls, genC_ls, entsC_val, labels_fin, scanEnts_finRange]
    rw [hes] at hm
    exact hm
  rw [emitFormXLocalC_val D e _ hmatches, hls, genC_ls, sumNC_val, hqn]
  congr 1
  simp only [valid, zero_add, Fin.sum_univ_def, labels_fin]

/-! ### Size and inputs -/

omit [NeZero D] in
theorem size_partX₁ (es : List (Ent D e)) (vd : Bool) :
    (partX₁ D e es vd).size ≤ es.length * (8 * q D e + 2 * Kx D e + 7) + 1 := by
  unfold partX₁
  split_ifs
  · rw [BF.size_xorL, List.map_map, List.length_map]
    have h := list_sum_map_le es
      (BF.size ∘ fun en => BF.and (selF D e en.2.1 en.2.2.1)
        (BF.parF (nIn D e) (gfC D e en.2.2.2.1).val))
      (8 * q D e + 2 * Kx D e + 6) (fun en _ => by
        simp only [Function.comp_apply, BF.size, BF.size_parF]
        have := size_selF (D := D) (e := e) en.2.1 en.2.2.1
        omega)
    have e1 : es.length * (8 * q D e + 2 * Kx D e + 7) =
        es.length * (8 * q D e + 2 * Kx D e + 6) + es.length := by ring
    omega
  · simp only [BF.size]; omega

omit [NeZero D] in
theorem size_partX₂ (es : List (Ent D e)) :
    (partX₂ D e es).size ≤ es.length * (6 * K₁ D + 2 * Kx D e + 6) + 2 * Kx D e + 6 := by
  unfold partX₂
  simp only [BF.size, BF.size_xorL, List.map_map, List.length_map, BF.size_parF]
  have h1 := list_sum_map_le es
    (BF.size ∘ fun en => BF.and (BF.eqF (pL D e) en.1 (K₁ D))
      (BF.parF (nIn D e) (gfC D e en.2.2.2.2).val))
    (3 * K₁ D + 2 * Kx D e + 3) (fun en _ => by
      simp only [Function.comp_apply, BF.size, BF.size_parF]
      have := BF.size_eqF (pL D e) en.1 (K₁ D)
      omega)
  have h2 := list_sum_map_le es (BF.size ∘ fun en => BF.eqF (pL D e) en.1 (K₁ D))
    (3 * K₁ D + 1) (fun en _ => by
      simp only [Function.comp_apply]
      exact BF.size_eqF (pL D e) en.1 (K₁ D))
  have e1 : es.length * (6 * K₁ D + 2 * Kx D e + 6) =
      es.length * (3 * K₁ D + 2 * Kx D e + 3) + es.length * (3 * K₁ D + 1) +
        2 * es.length := by ring
  omega

omit [NeZero D] in
theorem Kh_le_q' : Kh D e ≤ q D e :=
  Nat.clog_le_of_le_pow (Nat.succ_le_of_lt Nat.lt_two_pow_self)

omit [NeZero D] in
/-- **The size of the formula with complete records.** -/
theorem size_formX (es : List (Ent D e)) (vd : Bool) :
    (formX D e es vd).size ≤ es.length * (44 * Nat.clog 2 D + 64 * e + 298) +
      (8 * Nat.clog 2 D + 16 * e + 103) := by
  have h0 := size_form es vd
  have h1 := size_partX₁ es vd
  have h2 := size_partX₂ es
  have hq : q D e = Nat.clog 2 D + 2 * e + 8 := rfl
  have hk : K₂ D e = 2 * Nat.clog 2 D + 5 * e + 22 := by unfold K₂ q bP; ring
  have hK1 : K₁ D = Nat.clog 2 D := rfl
  have hx : Kx D e ≤ Nat.clog 2 D + 3 * e + 14 := by
    have := Kh_le_q' (D := D) (e := e)
    simp only [Kx, bF]; omega
  simp only [formX, BF.size]
  rw [hq, hk, hK1] at h0
  rw [hq] at h1
  rw [hK1] at h2
  have a0 : es.length * (8 * (Nat.clog 2 D + 2 * e + 8) + 6 * Nat.clog 2 D +
      4 * (Nat.clog 2 D + (2 * Nat.clog 2 D + 5 * e + 22)) + 13) =
      es.length * (26 * Nat.clog 2 D + 36 * e + 165) := by ring
  have a1 : es.length * (8 * (Nat.clog 2 D + 2 * e + 8) + 2 * Kx D e + 7) ≤
      es.length * (10 * Nat.clog 2 D + 22 * e + 99) := Nat.mul_le_mul_left _ (by omega)
  have a2 : es.length * (6 * Nat.clog 2 D + 2 * Kx D e + 6) ≤
      es.length * (8 * Nat.clog 2 D + 6 * e + 34) := Nat.mul_le_mul_left _ (by omega)
  have a3 : es.length * (44 * Nat.clog 2 D + 64 * e + 298) =
      es.length * (26 * Nat.clog 2 D + 36 * e + 165) +
        es.length * (10 * Nat.clog 2 D + 22 * e + 99) +
        es.length * (8 * Nat.clog 2 D + 6 * e + 34) := by ring
  omega

omit [NeZero D] in
/-- **The formula with complete records reads only the `nInX = nIn + Kx` input bits.** -/
theorem varsLt_formX (es : List (Ent D e)) (vd : Bool) :
    (formX D e es vd).VarsLt (nInX D e) := by
  have hle : nIn D e ≤ nInX D e := Nat.le_add_right _ _
  have hpar : ∀ g : Fin (Kx D e) → ZMod 2, (BF.parF (nIn D e) g).VarsLt (nInX D e) := fun g =>
    BF.varsLt_parF g le_rfl
  have heq : ∀ c, (BF.eqF (pL D e) c (K₁ D)).VarsLt (nInX D e) := fun c =>
    BF.varsLt_eqF c (by simp only [pL, nInX, nIn]; omega)
  have h0 : K₁ D + K₂ D e < nInX D e := by simp only [nInX, nIn]; omega
  have h1 : K₁ D + K₂ D e + 1 < nInX D e := by simp only [nInX, nIn]; omega
  refine ⟨BF.VarsLt.mono hle _ (varsLt_form es vd), ⟨h0, ⟨⟨h1, ?_⟩, ⟨h1, ?_⟩⟩⟩⟩
  · unfold partX₁
    split_ifs
    · refine BF.varsLt_xorL fun f hf => ?_
      obtain ⟨en, -, rfl⟩ := List.mem_map.1 hf
      exact ⟨BF.VarsLt.mono hle _ (varsLt_selF _ _), hpar _⟩
    · trivial
  · refine ⟨BF.varsLt_xorL fun f hf => ?_, ⟨BF.varsLt_xorL fun f hf => ?_, hpar _⟩⟩
    · obtain ⟨en, -, rfl⟩ := List.mem_map.1 hf
      exact ⟨heq _, hpar _⟩
    · obtain ⟨en, -, rfl⟩ := List.mem_map.1 hf
      exact heq _

/-! ### The cost -/

omit [NeZero D] in
theorem TG_le (bi : ℕ) : TG D e ≤ 58 * (Nat.clog 2 D + e + bi + 1) := by
  have := Kh_le_q' (D := D) (e := e)
  have hq : q D e = Nat.clog 2 D + 2 * e + 8 := rfl
  have hk : K₂ D e = 2 * Nat.clog 2 D + 5 * e + 22 := by unfold K₂ q bP; ring
  simp only [TG, Qn, Bn, Nat.size_pow, bF, bP]
  omega

omit [NeZero D] in
theorem gfLocalC_cost (w : Fin (K₁ D + K₂ D e) → ZMod 2) :
    (gfLocalC (K₁ D) (K₂ D e) (Bn e) (Qn D e + 1) (bF e) (Kh D e) le_rfl
      (flagPowsLocalC (bF e)).val w).cost ≤
      (cAngW 16 2 1 + 200000) * TG D e ^ 5 := by
  set T := TG D e with hTdef
  have hT1 : 1 ≤ T := by unfold T TG; omega
  have hT3 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hT5 : T ^ 3 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  set wR := splitR w
  set d := dNum (K₂ D e) (Qn D e) (Bn e) wR with hd
  have hdQ : d ≤ Qn D e := Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos _))
  have hTge : Nat.size (Qn D e) + bF e + 8 ≤ T := by unfold T TG; omega
  have hf := flagResLocalC_cost_le (b := bF e) (T := T) hdQ hTge
  have hh := flagHPowLocalC_cost_le (T := T) hdQ (by omega)
  have hlt : ∀ k, k ≤ T → 2 ^ k < 2 ^ (7 * T) := fun k hk => pow_lt_pow7 (by omega)
  have hv : bitsNat wR < 2 ^ (7 * T) :=
    lt_of_lt_of_le (bitsNat_lt wR) (Nat.pow_le_pow_right (by norm_num) (by unfold T TG; omega))
  have hB : Bn e < 2 ^ (7 * T) := lt_of_lt_of_le (Nat.lt_size_self (Bn e))
    (Nat.pow_le_pow_right (by norm_num) (by unfold T TG; omega))
  have hQ1 : Qn D e + 1 < 2 ^ (7 * T) := by
    have h1 := Nat.lt_size_self (Qn D e)
    have h2 : 2 * 2 ^ Nat.size (Qn D e) ≤ 2 ^ (7 * T) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by unfold T TG; omega)
    omega
  have h17 : 2 < 2 ^ (7 * T) := by
    have : 2 ^ 2 ≤ 2 ^ (7 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hK1_le_T : K₁ D ≤ T := by
    have hq_def : q D e = K₁ D + 2 * e + 8 := rfl
    have hk2_def : K₂ D e = 2 * q D e + bP e + 2 := rfl
    unfold T TG; omega
  have hK2_le_T : K₂ D e ≤ T := by unfold T TG; omega
  have c1 : (bitsNatRightLoopLocalC w (K₁ D) (K₂ D e) le_rfl 0 0).cost ≤ 3600 * T ^ 3 := by
    have h1 := bitsNatRightLoopLocalC_cost_le (k1Val := K₁ D) (K₂ := K₂ D e) w hT1 hK1_le_T hK2_le_T
      (K₂ D e) le_rfl le_rfl 0 0 (by simp)
    calc (bitsNatRightLoopLocalC w (K₁ D) (K₂ D e) le_rfl 0 0).cost
        ≤ 0 + K₂ D e * (3600 * T ^ 2) := h1
      _ ≤ T * (3600 * T ^ 2) := by rw [zero_add]; exact Nat.mul_le_mul_right _ hK2_le_T
      _ = 3600 * T ^ 3 := by ring
  have c2 : cN (bitsNat wR) (Bn e) ≤ 900 * T ^ 2 := cN_le_T hT1 hv hB
  have c3 : cN (bitsNat wR / Bn e) (Qn D e + 1) ≤ 900 * T ^ 2 :=
    cN_le_T hT1 (lt_of_le_of_lt (Nat.div_le_self _ _) hv) hQ1
  have c5 : natBitsCost (Kh D e) (flagH d) ≤ 2 * T * (900 * T ^ 2) := by
    unfold natBitsCost
    have hfl : flagH d < 2 ^ (7 * T) := by
      have := flagH_le (le_of_lt (lt_of_le_of_lt hdQ (Nat.lt_size_self (Qn D e))))
      exact lt_of_le_of_lt (le_trans this Nat.lt_two_pow_self.le) (hlt _ (by unfold T TG; omega))
    exact Nat.mul_le_mul (by unfold T TG; omega) (cN_le_T hT1 hfl h17)
  have c6 : natBitsCost (bF e) (flagRes (bF e) d) ≤ 2 * T * (900 * T ^ 2) := by
    unfold natBitsCost
    exact Nat.mul_le_mul (by unfold T TG; omega)
      (cN_le_T hT1 ((flagRes_lt (bF e) d).trans (hlt (bF e) (by unfold T TG; omega))) h17)
  unfold gfLocalC
  dsimp only
  rw [bitsNatRightLocalC_val, flagHPowLocalC_val, flagResLocalC_val]
  change (bitsNatRightLoopLocalC w (K₁ D) (K₂ D e) le_rfl 0 0).cost +
      cN (bitsNat wR) (Bn e) + cN (bitsNat wR / Bn e) (Qn D e + 1) +
      (flagHPowLocalC d).cost +
      (flagResLocalC (bF e) (flagPowsLocalC (bF e)).val d (2 ^ flagH d)).cost +
      natBitsCost (Kh D e) (flagH d) + natBitsCost (bF e) (flagRes (bF e) d) ≤ _
  have k' : 2 * T * (900 * T ^ 2) = 1800 * T ^ 3 := by ring
  nlinarith

omit [NeZero D] in
theorem gfC_cost (w : Fin (K₁ D + K₂ D e) → ZMod 2) : (gfC D e w).cost ≤ cGate * TG D e ^ 5 := by
  unfold gfC
  dsimp only
  generalize_proofs hk12
  generalize hL : (denseLayoutLocalC D e).val = L at hk12 ⊢
  have hLeq := hL.symm.trans (denseLayoutLocalC_val D e)
  subst hLeq
  have h1 := gfLocalC_cost (D := D) (e := e) w
  have hTge : bF e + 8 ≤ TG D e := by unfold TG; omega
  have hT1 : 1 ≤ TG D e := by omega
  have hT5 : TG D e ^ 3 ≤ TG D e ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  have h2 := flagPowsLocalC_cost_le hTge
  have h3 := denseLayoutLocalC_cost_le D e (TG D e) le_rfl
  unfold cGate
  nlinarith

/-- The constant of the generator with complete records. -/
def cGenX : ℕ := cGen + 2 * cGate * 58 ^ 5 + 13872996

/-- **The uniform construction of the dense oracle with complete records** (the oracle of
Lemma D.1's extended record, queried by `circG` and `Elem.circE`): for every supplied vector `y`
with denominators dividing `2^{bi}` and entries of modulus at most `2`, the generator emits one
Boolean formula that computes `Dense.oracleX y a` from the binary encoding `inBitsX a` of every
address, reads only the `nInX = nIn + Kx` input bits, has at most `401 D (⌈log₂ D⌉ + e + 1)`
nodes, and the generation costs at most `cGenX · D · W⁵` bit operations,
`W = ⌈log₂ D⌉ + e + bi + 1`. -/
theorem generatorX (y : Fin D → QC) (bi : ℕ) (hy : ∀ x, Bd (2 ^ bi) 2 (y x)) :
    (∀ a, (genXC D e y).val.eval (inBitsX D e a) = oracleX D e y a) ∧
      (genXC D e y).val.VarsLt (nInX D e) ∧
      (genXC D e y).val.size ≤ 401 * D * (Nat.clog 2 D + e + 1) ∧
      (genXC D e y).cost ≤ cGenX * D * (Nat.clog 2 D + e + bi + 1) ^ 5 := by
  have hD1 : 1 ≤ D := NeZero.one_le
  have hsz : (genXC D e y).val.size ≤ 401 * D * (Nat.clog 2 D + e + 1) := by
    rw [genXC_val]
    have h := size_formX (ents D e y) (valid D e y)
    have hl : (ents D e y).length = D := by simp [ents]
    rw [hl] at h
    have a2 : 8 * Nat.clog 2 D + 16 * e + 103 ≤ D * (8 * Nat.clog 2 D + 16 * e + 103) :=
      Nat.le_mul_of_pos_left _ hD1
    have a3 : D * (44 * Nat.clog 2 D + 64 * e + 298) + D * (8 * Nat.clog 2 D + 16 * e + 103) ≤
        401 * D * (Nat.clog 2 D + e + 1) := by
      have : D * (52 * Nat.clog 2 D + 80 * e + 401) ≤ D * (401 * (Nat.clog 2 D + e + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      calc _ = D * (52 * Nat.clog 2 D + 80 * e + 401) := by ring
        _ ≤ D * (401 * (Nat.clog 2 D + e + 1)) := this
        _ = _ := by ring
    omega
  refine ⟨fun a => by rw [genXC_val]; exact eval_formX y a,
    by rw [genXC_val]; exact varsLt_formX _ _, hsz, ?_⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Nat.clog 2 D + e + bi + 1 := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by omega
  have hW2 : W ^ 2 ≤ W ^ 5 := Nat.pow_le_pow_right hW1 (by norm_num)
  have hW3 : W ^ 3 ≤ W ^ 5 := Nat.pow_le_pow_right hW1 (by norm_num)
  have hW4 : W ^ 4 ≤ W ^ 5 := Nat.pow_le_pow_right hW1 (by norm_num)
  have hg := (generator (e := e) y bi hy).2.2.2
  have hT : TG D e ≤ 58 * W := hW ▸ TG_le bi
  rw [← hW] at hg ⊢
  -- Extra per-entry phase-search charge of `angleIdxLocalC` over `phC`
  have hextraPh : ∀ x : Fin D,
      (angleIdxLocalC (prec e) (bP e) (y x)).cost ≤ (phC D e y x).cost + 200000 * W ^ 4 := by
    intro x
    have hloc := angleIdxLocalC_cost_le (prec e) (bP e) (by unfold prec; omega) (y x)
    have hcq : 2 * cQ (y x).re (y x).im ≤ 648 * W ^ 2 := by
      have hbd := hy x
      have hre : szQ (y x).re ≤ 2 * bi + 4 :=
        szQ_le_of_bd_d hbd.1.1 ((Complex.abs_re_le_norm (QC.toC (y x))).trans hbd.2)
      have him : szQ (y x).im ≤ 2 * bi + 4 :=
        szQ_le_of_bd_d hbd.1.2 ((Complex.abs_im_le_norm (QC.toC (y x))).trans hbd.2)
      unfold cQ
      have hle : szQ (y x).re + szQ (y x).im + 1 ≤ 9 * W := by omega
      calc 2 * (4 * (szQ (y x).re + szQ (y x).im + 1) ^ 2)
          ≤ 2 * (4 * (9 * W) ^ 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2))
        _ = 648 * W ^ 2 := by ring
    have hbP : bP e = e + 4 := rfl
    have hpr : prec e = 2 * e + 18 := rfl
    have hex1 : (8 * bP e + 13) * cN (2 ^ (bP e + 3)) (2 ^ (bP e + 3)) ≤ 52020 * W ^ 3 := by
      have h1 : 8 * bP e + 13 ≤ 45 * W := by omega
      have h2 : cN (2 ^ (bP e + 3)) (2 ^ (bP e + 3)) ≤ 1156 * W ^ 2 := by
        unfold cN; rw [size_two_pow]
        have hle : bP e + 3 + 1 + (bP e + 3 + 1) + 1 ≤ 17 * W := by omega
        calc 4 * (bP e + 3 + 1 + (bP e + 3 + 1) + 1) ^ 2
            ≤ 4 * (17 * W) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
          _ = 1156 * W ^ 2 := by ring
      calc _ ≤ (45 * W) * (1156 * W ^ 2) := Nat.mul_le_mul h1 h2
        _ = 52020 * W ^ 3 := by ring
    have hex2 : (bP e + 1) * ((bP e + 4) * cN (max (bP e + 1) 2) 2 + 16 * (prec e + 4) ^ 2) ≤
        56320 * W ^ 4 := by
      have hm_le : max (bP e + 1) 2 ≤ 5 * W := by omega
      have hcmax : cN (max (bP e + 1) 2) 2 ≤ 256 * W ^ 2 := by
        unfold cN
        have hszm : (max (bP e + 1) 2).size ≤ 5 * W :=
          le_trans (size_le_self_d _) hm_le
        have hsz2 : (2 : ℕ).size = 2 := by decide
        have hle : (max (bP e + 1) 2).size + (2 : ℕ).size + 1 ≤ 8 * W := by omega
        calc 4 * ((max (bP e + 1) 2).size + (2 : ℕ).size + 1) ^ 2
            ≤ 4 * (8 * W) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
          _ = 256 * W ^ 2 := by ring
      have ha : (bP e + 1) * ((bP e + 4) * cN (max (bP e + 1) 2) 2) ≤ 10240 * W ^ 4 := by
        calc _ ≤ (5 * W) * ((8 * W) * (256 * W ^ 2)) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hcmax)
          _ = 10240 * W ^ 4 := by ring
      have hb : (bP e + 1) * (16 * (prec e + 4) ^ 2) ≤ 46080 * W ^ 3 := by
        calc _ ≤ (5 * W) * (16 * (24 * W) ^ 2) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
          _ = 46080 * W ^ 3 := by ring
      have hdist : (bP e + 1) * ((bP e + 4) * cN (max (bP e + 1) 2) 2 + 16 * (prec e + 4) ^ 2) =
          (bP e + 1) * ((bP e + 4) * cN (max (bP e + 1) 2) 2) +
            (bP e + 1) * (16 * (prec e + 4) ^ 2) := Nat.mul_add _ _ _
      have hW34 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right hW1 (by norm_num)
      omega
    have hW24 : W ^ 2 ≤ W ^ 4 := Nat.pow_le_pow_right hW1 (by norm_num)
    have hW34 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right hW1 (by norm_num)
    change (angleIdxLocalC (prec e) (bP e) (y x)).cost ≤ (angleIdxC (prec e) (bP e) (y x)).cost + 200000 * W ^ 4
    nlinarith
  -- Index-control overhead `cN D D` and `cN D 1`
  have hDsz : D.size ≤ W := by
    apply Nat.size_le.2
    have h1 : D ≤ 2 ^ Nat.clog 2 D := Nat.le_pow_clog (by norm_num) D
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hcDD : cN D D ≤ 36 * W ^ 2 := by
    unfold cN
    have hle : D.size + D.size + 1 ≤ 3 * W := by omega
    calc 4 * (D.size + D.size + 1) ^ 2 ≤ 4 * (3 * W) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
      _ = 36 * W ^ 2 := by ring
  have hcD1 : cN D 1 ≤ 36 * W ^ 2 := by
    have : cN D 1 ≤ cN D D := cN_mono le_rfl hD1
    omega
  -- Compare the base pipeline of `genXC` against `(genC D e y).cost`
  set lay := denseLayoutLocalC D e
  set L := lay.val
  have hL : L =
      { k1 := K₁ D, qVal := q D e, qn := Qn D e, qn1 := Qn D e + 1,
        bPVal := bP e, bnHalf := 2 ^ (bP e + 1 - 2), bn := Bn e, precVal := prec e, bFVal := bF e,
        khVal := Kh D e, k2Val := K₂ D e, kxVal := Kx D e,
        pTVal := pT D e, pT1Val := pT D e + 1, pLVal := pL D e, pOVal := pO D e,
        nInVal := nIn D e, nInKhVal := nIn D e + Kh D e, nInXVal := nInX D e } :=
    denseLayoutLocalC_val D e
  have hL_qn : L.qn = Qn D e := by rw [hL]
  have hL_bF : L.bFVal = bF e := by rw [hL]
  set ns := buildListLocalC D fun x => nsqC (y x)
  set S := sumQC ns.val 0
  set ms := massListLocalC S.val ns.val
  set ls := lensLocalC L.qn ms.val 0 0
  set tl := sumNC ls.val 0
  set vd := decide (tl.val = L.qn)
  set fp := flagPowsLocalC L.bFVal
  set rows := denseRowScanLocalC D L fp.val y 0 ls.val 0
  set emitted := emitFormXLocalC L rows.val vd
  set Z := Zd D e bi with hZdef
  have hZ_eq : Z = 64 * W := by rw [hZdef, Zd, hW]
  have huZ : uN Z ≤ 66564 * W ^ 2 := by
    unfold uN
    have h1 : 2 * Z + 1 ≤ 129 * W := by omega
    calc 4 * (2 * Z + 1) ^ 2 ≤ 4 * (129 * W) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
      _ = 66564 * W ^ 2 := by ring
  have hKh_le : Kh D e ≤ q D e := Kh_le_q' (D := D) (e := e)
  have hq_eq : q D e = Nat.clog 2 D + 2 * e + 8 := rfl
  have hk2_eq : K₂ D e = 2 * Nat.clog 2 D + 5 * e + 22 := by unfold K₂ q bP; ring
  have hK1_eq : K₁ D = Nat.clog 2 D := rfl
  have hKx_le : Kx D e ≤ 17 * W := by simp only [Kx, bF]; omega
  have hK2Z : K₂ D e ≤ Z := by omega
  have hns_val : ns.val = (Enum.labels (Fin D)).map fun x => (nsqC (y x)).val := by
    rw [buildListLocalC_val, labels_fin]
  have hS_val : S.val = (totC D y).val := by
    dsimp only [S]; rw [hns_val]; rfl
  have hS_cost : S.cost = (sumQC ((Enum.labels (Fin D)).map fun x => (nsqC (y x)).val) 0).cost := by
    dsimp only [S]; rw [hns_val]
  have hns_cost : ns.cost ≤ ((Enum.labels (Fin D)).map fun x => (nsqC (y x)).cost).sum + D * cN D 1 := by
    dsimp only [ns]
    rw [buildListLocalC_cost, labels_fin]
    have haux : ∀ l : List (Fin D),
        (l.map fun i => (nsqC (y i)).cost + cN (i.val + 1) 1).sum ≤
          (l.map fun i => (nsqC (y i)).cost).sum + l.length * cN D 1 := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hi : cN (i.val + 1) 1 ≤ cN D 1 := cN_mono i.isLt le_rfl
          have hr : (l.length + 1) * cN D 1 = cN D 1 + l.length * cN D 1 := by ring
          omega
    have h := haux (List.finRange D)
    simpa only [List.length_finRange] using h
  have hms_cost : ms.cost ≤ (((Enum.labels (Fin D)).map fun x => massC D y (totC D y).val x).map Cnt.cost).sum := by
    dsimp only [ms]
    rw [massListLocalC_cost, hns_val, hS_val, List.map_map, List.map_map]
    have haux : ∀ l : List (Fin D),
        (l.map fun x => cQ (nsqC (y x)).val (totC D y).val).sum ≤
          (l.map fun x => (massC D y (totC D y).val x).cost).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (by unfold massC; exact Nat.le_add_left _ _) ih
    exact haux (Enum.labels (Fin D))
  have hms_eq : ms.val = ((Enum.labels (Fin D)).map fun x => massC D y (totC D y).val x).map Cnt.val :=
    genXC_ms_eq y
  have hls_val : ls.val = (lensC (Qn D e)
      (((Enum.labels (Fin D)).map fun x => massC D y (totC D y).val x).map Cnt.val) 0).val := by
    dsimp only [ls]
    rw [hL_qn, hms_eq]
    have h0 : (0 : ℕ) = ⌊((Qn D e : ℚ) * (0 : ℚ))⌋₊ := by simp
    conv_lhs => rw [h0]
    exact lensLocalC_val (Qn D e) _ 0
  have hls_cost : ls.cost ≤ (lensC (Qn D e)
      (((Enum.labels (Fin D)).map fun x => massC D y (totC D y).val x).map Cnt.val) 0).cost := by
    dsimp only [ls]
    rw [hL_qn, hms_eq]
    have h0 : (0 : ℕ) = ⌊((Qn D e : ℚ) * (0 : ℚ))⌋₊ := by simp
    conv_lhs => rw [h0]
    exact lensLocalC_cost_le (Qn D e) _ 0
  have hls_len : ls.val.length = D := by
    rw [hls_val, lensC_length, List.length_map, List.length_map, labels_length]; rfl
  have hrows_cost : rows.cost ≤ (entsC D e y (Enum.labels (Fin D)) ls.val 0).cost +
      D * (200000 * W ^ 4 + cN D D + cN D 1 + 4 * uN Z + (cAngW 16 2 1 + 161000) * (58 * W) ^ 5) := by
    dsimp only [rows, fp]
    rw [hL_bF]
    have h := denseRowScanLocalC_cost_le (D := D) (e := e) y hextraPh hK2Z hT ls.val 0 0 (by omega)
    rw [List.drop_zero, ← labels_fin, hls_len] at h
    exact h
  have hbase_le : ns.cost + S.cost + ms.cost + ls.cost + tl.cost + cN tl.val L.qn + rows.cost ≤
      (genC D e y).cost +
      D * (200000 * W ^ 4 + cN D D + 2 * cN D 1 + 4 * uN Z) +
      D * (2 * ((cAngW 16 2 1 + 200000) * (58 * W) ^ 5)) := by
    have hgenC_eq : (genC D e y).cost =
        ((Enum.labels (Fin D)).map fun x => (nsqC (y x)).cost).sum +
        (sumQC ((Enum.labels (Fin D)).map fun x => (nsqC (y x)).val) 0).cost +
        (((Enum.labels (Fin D)).map fun x => massC D y (totC D y).val x).map Cnt.cost).sum +
        (lensC (Qn D e) (((Enum.labels (Fin D)).map fun x => massC D y (totC D y).val x).map Cnt.val) 0).cost +
        tl.cost + cN tl.val (Qn D e) +
        (entsC D e y (Enum.labels (Fin D)) ls.val 0).cost +
        emitCost D e (entsC D e y (Enum.labels (Fin D)) ls.val 0).val
          (form D e (entsC D e y (Enum.labels (Fin D)) ls.val 0).val (decide (tl.val = Qn D e))) := by
      unfold genC
      dsimp only
      rw [← hls_val]
      simp only [totC, Cnt.cost_mk]
      have : (Enum.labels (Fin D)).map (fun x => (nsqC (y x)).val) =
          (Enum.labels (Fin D)).map (fun x => QC.normSq (y x)) := rfl
      rw [this]
    have hgf1 : (cAngW 16 2 1 + 161000) * (58 * W) ^ 5 ≤ 2 * ((cAngW 16 2 1 + 200000) * (58 * W) ^ 5) := by
      have h1 : cAngW 16 2 1 + 161000 ≤ 2 * (cAngW 16 2 1 + 200000) := by omega
      calc (cAngW 16 2 1 + 161000) * (58 * W) ^ 5
          ≤ (2 * (cAngW 16 2 1 + 200000)) * (58 * W) ^ 5 := Nat.mul_le_mul_right _ h1
        _ = 2 * ((cAngW 16 2 1 + 200000) * (58 * W) ^ 5) := by ring
    have hgfD := Nat.mul_le_mul_left D hgf1
    have h0emit : 0 ≤ emitCost D e (entsC D e y (Enum.labels (Fin D)) ls.val 0).val
        (form D e (entsC D e y (Enum.labels (Fin D)) ls.val 0).val (decide (tl.val = Qn D e))) :=
      Nat.zero_le _
    have hr : D * cN D 1 + D * (200000 * W ^ 4 + cN D D + cN D 1 + 4 * uN Z + (cAngW 16 2 1 + 161000) * (58 * W) ^ 5) =
        D * (200000 * W ^ 4 + cN D D + 2 * cN D 1 + 4 * uN Z) +
        D * ((cAngW 16 2 1 + 161000) * (58 * W) ^ 5) := by ring
    rw [hgenC_eq, ← hS_cost, hL_qn]
    linarith only [hns_cost, hms_cost, hls_cost, hrows_cost, hgfD, h0emit, hr]
  -- Layout cost (`≤ 2000 * (58 * W)^3`)
  have hlay_cost : lay.cost ≤ 2000 * (58 * W) ^ 3 :=
    denseLayoutLocalC_cost_le D e (58 * W) hT
  -- Flag powers cost (`≤ 5000 * (14 * W)^3`)
  have hfp_cost : fp.cost ≤ 5000 * (14 * W) ^ 3 := by
    dsimp only [fp]; rw [hL_bF]
    have h1 : bF e + 8 ≤ 14 * W := by unfold bF; omega
    exact flagPowsLocalC_cost_le h1
  -- Single-pass counted emission of `formX` (`≤ 60107292 * (D * W^5)`)
  have hem_cost : emitted.cost ≤ 60107292 * (D * W ^ 5) := by
    obtain ⟨Dm, -, -, hmd, hma, -, -, -, -, -, hZ2, -, -, h2Z⟩ := cost_facts (e := e) y bi hy
    set X0 := Enum.card (Fin D) * (Qn D e * (Enum.card (Fin D) * 1 + 1)) + Qn D e + Bn e +
      Enum.card (Fin D) + 2 with hX0def
    have hcard : Enum.card (Fin D) = D := rfl
    obtain ⟨-, hls_abs⟩ := map_labels_facts (X := Fin D) (massC := massC D y (tot D y)) hmd hma
    have hlenM : ((Enum.labels (Fin D)).map fun x => (massC D y (tot D y) x).val).length = D := by
      rw [List.length_map, labels_length]; rfl
    have hbM : |(0 : ℚ)| + ((((Enum.labels (Fin D)).map fun x => (massC D y (tot D y) x).val).map
        fun x => |x|).sum) ≤ ((Enum.card (Fin D) * 1 + 1 : ℕ) : ℚ) := by
      simp only [abs_zero, zero_add]; push_cast at hls_abs ⊢; linarith
    have hlsum := lensC_sum_le (Qn D e) (Enum.card (Fin D) * 1 + 1) _ 0 hbM
    rw [hlenM] at hlsum
    have hls_eq_tot : ls.val = (lensC (Qn D e)
        ((Enum.labels (Fin D)).map fun x => (massC D y (tot D y) x).val) 0).val := by
      rw [hls_val, totC_val, List.map_map]; rfl
    have hlsX : 0 + ls.val.sum ≤ X0 := by
      rw [hls_eq_tot, hX0def, hcard]; rw [hcard] at hlsum; omega
    have hmem_es : ∀ en ∈ (entsC D e y (Enum.labels (Fin D)) ls.val 0).val,
        en.1 < D ∧ en.2.1 ≤ X0 ∧ en.2.2.1 ≤ X0 :=
      entsC_mem (e := e) y (Enum.labels (Fin D)) ls.val 0 hlsX
    have hmatches : List.Forall₂ (RowMatchesEnt D e) rows.val
        (entsC D e y (Enum.labels (Fin D)) ls.val 0).val := by
      dsimp only [rows, fp]; rw [hL_bF]
      have hm := denseRowScanLocalC_matches (D := D) (e := e) y ls.val 0 0
      rwa [List.drop_zero, ← labels_fin] at hm
    have hlen_rows : rows.val.length ≤ D := by
      rw [hmatches.length_eq]
      exact (entsC_length_le y _ ls.val 0).trans (by rw [labels_fin, List.length_finRange])
    have hmem_rows : ∀ r ∈ rows.val, r.k < D ∧ r.lo ≤ X0 ∧ r.hi ≤ X0 ∧
        r.rIdx.size ≤ Z ∧ r.hVal.size ≤ Z ∧ r.fResVal.size ≤ Z := by
      intro r hr
      have forall₂_mem_left : ∀ {xs : List DenseRow} {ys : List (Ent D e)},
          List.Forall₂ (RowMatchesEnt D e) xs ys → ∀ x ∈ xs, ∃ y ∈ ys, RowMatchesEnt D e x y := by
        intro xs ys hF
        induction hF with
        | nil => intro _ hx; nomatch hx
        | cons hr _ ih =>
            intro x hx
            cases hx with
            | head => exact ⟨_, .head _, hr⟩
            | tail _ hx' =>
                obtain ⟨y, hy, hxy⟩ := ih _ hx'
                exact ⟨y, .tail _ hy, hxy⟩
      obtain ⟨en, hen, hrm⟩ := forall₂_mem_left hmatches r hr
      obtain ⟨hk_eq, hlo_eq, hhi_eq, -, hr_lt, hh_lt, hf_lt, -, -, -, -⟩ := hrm
      obtain ⟨h1, h2, h3⟩ := hmem_es en hen
      exact ⟨hk_eq ▸ h1, hlo_eq ▸ h2, hhi_eq ▸ h3,
        (Nat.size_le.2 hr_lt).trans hK2Z,
        (Nat.size_le.2 hh_lt).trans (by omega),
        (Nat.size_le.2 hf_lt).trans (by unfold bF; omega)⟩
    have hnX_le : nInX D e ≤ 46 * W := by simp only [nInX, nIn_eq, Kx, bF]; omega
    have hszZ : ∀ x, x ≤ Z → x.size ≤ Z := fun x hx => le_trans (size_le_self_d x) hx
    have hem0 := emitFormXLocalC_cost_le (D := D) (e := e) (X0 := X0) (Z := Z)
      h2Z hZ2 (by rw [hX0def, hcard]; omega) (by rw [hX0def]; omega)
      (hszZ _ (by omega)) (hszZ _ (by omega)) (hszZ _ (by omega))
      (hszZ _ (by omega)) (hszZ _ (by omega)) (hszZ _ (by unfold bF; omega))
      (hszZ _ (by simp only [pT]; omega)) (hszZ _ (by omega))
      (hszZ _ (by simp only [pL]; omega))
      (hszZ _ (by rw [show pO D e + q D e = nIn D e from rfl, nIn_eq]; omega))
      (hszZ _ (by rw [nIn_eq]; omega))
      rows.val vd hmem_rows
    have hcoef1 : 27 * K₁ D + 9 * K₂ D e + 26 * q D e + 9 * Kx D e + 30 ≤ 731 * W := by omega
    have hcoef2 : 3 * (K₁ D + K₂ D e) + 3 * Kx D e + 31 ≤ D * (172 * W) := by
      have h1 : 3 * (K₁ D + K₂ D e) + 3 * Kx D e + 31 ≤ 172 * W := by omega
      exact h1.trans (Nat.le_mul_of_pos_left _ hD1)
    have hcoef : rows.val.length * (27 * K₁ D + 9 * K₂ D e + 26 * q D e + 9 * Kx D e + 30) +
        3 * (K₁ D + K₂ D e) + 3 * Kx D e + 31 ≤ 903 * (D * W) := by
      have h1 := Nat.mul_le_mul hlen_rows hcoef1
      have hr : 903 * (D * W) = D * (731 * W) + D * (172 * W) := by ring
      omega
    calc emitted.cost
        ≤ (903 * (D * W)) * (66564 * W ^ 2) := hem0.trans (Nat.mul_le_mul hcoef huZ)
      _ = 60107292 * (D * W ^ 3) := by ring
      _ ≤ 60107292 * (D * W ^ 5) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW3)
  -- Absorb all local-wrapper, layout, flag-power, multiply-add, and emission costs into `200000 * 58^5 * D * W^5`
  have hover : lay.cost + D * (200000 * W ^ 4 + cN D D + 2 * cN D 1 + 4 * uN Z) + fp.cost + emitted.cost ≤
      200000 * 58 ^ 5 * (D * W ^ 5) := by
    have hDW3 : W ^ 3 ≤ D * W ^ 5 := le_trans hW3 (Nat.le_mul_of_pos_left _ hD1)
    have h0 : lay.cost ≤ 390224000 * (D * W ^ 5) := by
      have e0 : 2000 * (58 * W) ^ 3 = 390224000 * W ^ 3 := by ring
      rw [e0] at hlay_cost
      exact hlay_cost.trans (Nat.mul_le_mul_left _ hDW3)
    have h1 : 200000 * W ^ 4 + cN D D + 2 * cN D 1 + 4 * uN Z ≤ 466364 * W ^ 5 := by nlinarith
    have h2' : D * (200000 * W ^ 4 + cN D D + 2 * cN D 1 + 4 * uN Z) ≤ 466364 * (D * W ^ 5) := by
      calc _ ≤ D * (466364 * W ^ 5) := Nat.mul_le_mul_left D h1
        _ = 466364 * (D * W ^ 5) := by ring
    have h3 : fp.cost ≤ 13720000 * (D * W ^ 5) := by
      have e1 : 5000 * (14 * W) ^ 3 = 13720000 * W ^ 3 := by ring
      rw [e1] at hfp_cost
      exact hfp_cost.trans (Nat.mul_le_mul_left _ hDW3)
    have h4 : 390224000 + 466364 + 13720000 + 60107292 ≤ 200000 * 58 ^ 5 := by norm_num
    calc lay.cost + D * (200000 * W ^ 4 + cN D D + 2 * cN D 1 + 4 * uN Z) + fp.cost + emitted.cost
        ≤ 390224000 * (D * W ^ 5) + 466364 * (D * W ^ 5) + 13720000 * (D * W ^ 5) +
            60107292 * (D * W ^ 5) := by omega
      _ = (390224000 + 466364 + 13720000 + 60107292) * (D * W ^ 5) := by ring
      _ ≤ 200000 * 58 ^ 5 * (D * W ^ 5) := Nat.mul_le_mul_right _ h4
  have e1 : D * (2 * ((cAngW 16 2 1 + 200000) * (58 * W) ^ 5)) + 200000 * 58 ^ 5 * (D * W ^ 5) =
      2 * cGate * 58 ^ 5 * (D * W ^ 5) := by
    unfold cGate; ring
  have e2 : cGenX * D * W ^ 5 =
      cGen * D * W ^ 5 + 2 * cGate * 58 ^ 5 * (D * W ^ 5) + 13872996 * (D * W ^ 5) := by
    unfold cGenX; ring
  have hcost_eq : (genXC D e y).cost =
      lay.cost + ns.cost + S.cost + ms.cost + ls.cost + tl.cost + cN tl.val L.qn +
      fp.cost + rows.cost + emitted.cost := rfl
  have hrem0 : 0 ≤ 13872996 * (D * W ^ 5) := Nat.zero_le _
  rw [hcost_eq, e2]
  linarith only [hbase_le, hg, hover, e1, hrem0]

/-- **`Dense.generator` from `generatorX`**: at the addresses whose mask does not read the gate
fields (`addrX`), the formula with complete records computes the original oracle. -/
theorem generator_of_generatorX (y : Fin D → QC) (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    (genXC D e y).val.eval (inBitsX D e (addrX D e a)) = oracle D e y a := by
  rw [genXC_val, eval_formX, oracle_eq_oracleX]

/-- **The generator for the rounded unit vector of Corollary D.2**, complete records. -/
theorem generatorX_round (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1) :
    (∀ a, (genXC D e fun x => roundC (bIn D e) (v x)).val.eval (inBitsX D e a) =
        oracleX D e (fun x => roundC (bIn D e) (v x)) a) ∧
      (genXC D e fun x => roundC (bIn D e) (v x)).val.VarsLt (nInX D e) ∧
      (genXC D e fun x => roundC (bIn D e) (v x)).val.size ≤ 401 * D * (Nat.clog 2 D + e + 1) ∧
      (genXC D e fun x => roundC (bIn D e) (v x)).cost ≤
        cGenX * D * (2 * Nat.clog 2 D + 2 * e + 5) ^ 5 := by
  obtain ⟨hbd, -⟩ := round_input D e v hv
  have h := generatorX (e := e) _ (bIn D e) hbd
  rwa [show Nat.clog 2 D + e + bIn D e + 1 = 2 * Nat.clog 2 D + 2 * e + 5 by unfold bIn; ring]
    at h

/-- **The generator of the oracle of the explicit-gate circuit `circG`** (`oracleG`; its words do
not read the flag qubit, `projG`). -/
theorem generatorG (y : Fin D → QC) (bi : ℕ) (hy : ∀ x, Bd (2 ^ bi) 2 (y x)) :
    (∀ a : CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegG D e),
        (genXC D e y).val.eval (inBitsX D e (a.1, (a.2.1, projG D e a.2.2))) = oracleG D e y a) ∧
      (genXC D e y).val.VarsLt (nInX D e) ∧
      (genXC D e y).val.size ≤ 401 * D * (Nat.clog 2 D + e + 1) ∧
      (genXC D e y).cost ≤ cGenX * D * (Nat.clog 2 D + e + bi + 1) ^ 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := generatorX (e := e) y bi hy
  refine ⟨fun a => ?_, h2, h3, h4⟩
  rw [h1]
  obtain ⟨m, ot, r⟩ := a
  cases ot <;> rfl

end Dense

namespace Elem

open Matrix SLC

open _root_.LinearQuerySynthesis.Dense Exec

variable {D e : ℕ} [NeZero D]

/-- **The input bits of the Boolean oracle of `circE`**: the encoding `inBitsX` of the mask (the
word buffer), the tag on the address wire and the register decoded from its wires. -/
noncomputable def inBitsE (p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WD D e))) : ℕ → ZMod 2 :=
  inBitsX D e (p.1, (some (decide (p.2.1 () = 1)),
    projG D e ((dgEnc D e (PoolD D e)).dec p.2.2)))

/-- **The generator of the Boolean oracle `wordFn (gD y)` of the elementary circuit `circE`.** -/
theorem generatorE (y : Fin D → QC) (bi : ℕ) (hy : ∀ x, Bd (2 ^ bi) 2 (y x)) :
    (∀ p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WD D e)),
        (genXC D e y).val.eval (inBitsE p) = wordFn (gD y) p) ∧
      (genXC D e y).val.VarsLt (nInX D e) ∧
      (genXC D e y).val.size ≤ 401 * D * (Nat.clog 2 D + e + 1) ∧
      (genXC D e y).cost ≤ cGenX * D * (Nat.clog 2 D + e + bi + 1) ^ 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := generatorX (e := e) y bi hy
  refine ⟨fun p => ?_, h2, h3, h4⟩
  rw [inBitsE, h1]
  rfl

/-- **Corollary D.2 with H, T, T† and CNOT, with the classical cost of its own oracle**: the
statement of `cor42_elementary` and, for every unit vector `v` rounded to
`bIn = ⌈log₂ D⌉ + e + 4` bits per real coordinate, the error `2^{-e}` of the two-query circuit
with the Boolean oracle of the rounded vector together with a formula for that same oracle of at
most `401 D (⌈log₂ D⌉ + e + 1)` nodes, generated in at most `cGenX · D · (2⌈log₂ D⌉ + 2e + 5)⁵` bit
operations. -/
theorem cor42_elementary_gen (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), ∀ (D e : ℕ) [NeZero D],
    ∃ wd : ℝ → List OG,
      EOps.looks (circE D e wd) = 2 ∧
      EOps.gates (circE D e wd) ≤
        10 ^ 7 * (K₂ D e + ⌈c * (Real.logb 2 (10 * (8 * e + 44) * 2 ^ e) + 1) ^ k⌉₊) ^ 4 ∧
      Fintype.card (CW (WD D e) (KD D e) Unit) ≤ 4000 * K₂ D e ^ 3 ∧
      ∀ (v : Fin D → ℂ), ∑ x, ‖v x‖ ^ 2 = 1 →
        ‖EOps.eval (qWord (wordFn (gD fun x => roundC (bIn D e) (v x)))) (circE D e wd) *
            ket (clE (D := D) (e := e) 0) -
          ∑ x, v x • ket (clE (D := D) (e := e) x)‖ ≤ (1 / 2 : ℝ) ^ e ∧
        (∀ p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WD D e)),
          (genXC D e fun x => roundC (bIn D e) (v x)).val.eval (inBitsE p) =
            wordFn (gD fun x => roundC (bIn D e) (v x)) p) ∧
        (genXC D e fun x => roundC (bIn D e) (v x)).val.VarsLt (nInX D e) ∧
        (genXC D e fun x => roundC (bIn D e) (v x)).val.size ≤
          401 * D * (Nat.clog 2 D + e + 1) ∧
        (genXC D e fun x => roundC (bIn D e) (v x)).cost ≤
          cGenX * D * (2 * Nat.clog 2 D + 2 * e + 5) ^ 5 := by
  obtain ⟨c, k, h⟩ := cor42_elementary hRz
  refine ⟨c, k, fun D e _ => ?_⟩
  obtain ⟨wd, h1, h2, h3, h4⟩ := h D e
  refine ⟨wd, h1, h2, h3, fun v hv => ?_⟩
  obtain ⟨hbd, hcl⟩ := round_input D e v hv
  have hg := generatorE (e := e) _ (bIn D e) hbd
  rw [show Nat.clog 2 D + e + bIn D e + 1 = 2 * Nat.clog 2 D + 2 * e + 5 by unfold bIn; ring]
    at hg
  exact ⟨h4 v hv _ hcl, hg⟩

end Elem

end LinearQuerySynthesis
