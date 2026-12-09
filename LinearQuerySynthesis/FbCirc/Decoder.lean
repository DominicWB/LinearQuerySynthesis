/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.DecSpec

/-!
# The address decoder as a let-program

The input words are the bits of an address of `Prm.oracleBitX` (`Prm.widthX` words of value `0`
or `1`): the mask (`K₁ + K₂ + K_x` bits), then the binary address number. The block `Prm.Dec`
computes, by sums, divisions by public constants (`divE`) and shifts:

* the number `v` of the address bits, the tag number `τ = ⌊v / (2^n c_R)⌋`, the test `τ < 8(J+1)`,
  its two fields `⌊τ/8⌋`, `τ mod 8`, and the register number `r = v mod c_R`;
* for every transition `c < J` (independently): `q_c = ⌊r / c_R(c)⌋ mod c_E(c)` (the encoder register
  number that `pathC` decodes at level `c + 1`, since there `v = r mod c_R(c+1)` and
  `c_R(c+1) = c_E(c) c_R(c)`), `Q_c = ⌊q_c / c_low⌋`, the padded index `ρ_c = ⌊Q_c / M^{L+1}⌋`,
  `G_c = Q_c mod M^{L+1}` and the grid digits `z₀ = ⌊G_c / M^L⌋`, `z_l = ⌊G_c / M^l⌋ mod M`.

The size depends on the bit length of the address number, not on the number of addresses.
-/

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec FbC

variable (n p : ℕ)

/-- The width of the mask field. -/
abbrev Km : ℕ := K₁ n p + (K₂ n p + Kx n p)

/-- The width of the address number. -/
abbrev Aw : ℕ := addrW (J n) (2 ^ n) (cRTop n p)

/-- The bits of the multipliers of the divisions. -/
abbrev tD : ℕ := 2 * Aw n p + 2

/-- The words of one level of the decoder. -/
abbrev LW : ℕ := L n p + 7

/-- The positions of the decoder (after the `widthX` input words). -/
abbrev dNum : ℕ := widthX n p
abbrev dT : ℕ := widthX n p + 1
abbrev dV : ℕ := widthX n p + 2
abbrev dT1 : ℕ := widthX n p + 3
abbrev dT2 : ℕ := widthX n p + 4
abbrev dRq : ℕ := widthX n p + 5
abbrev dR : ℕ := widthX n p + 6

/-- Word `k` of level `c`: `0` the quotient by `c_R`, `1` by `c_E`, `2` the register number `q`,
`3` `Q`, `4` the padded index, `5` `G`, `6` `z₀`, `7 + l` `z_l`. -/
abbrev dL (c k : ℕ) : ℕ := widthX n p + 7 + (c * LW n p + k)

/-- The words of level `c`. -/
def levE (c k : ℕ) : WExp :=
  if k = 0 then divE (var (dR n p)) (cR n p c) 0 (tD n p)
  else if k = 1 then divE (var (dL n p c 0)) (cE n p c) 0 (tD n p)
  else if k = 2 then sub (var (dL n p c 0)) (mul (cst (cE n p c : ℤ)) (var (dL n p c 1)))
  else if k = 3 then divE (var (dL n p c 2)) (cLow n p c) 0 (tD n p)
  else if k = 4 then sar (var (dL n p c 3)) (KM n p * (L n p + 1))
  else if k = 5 then
    sub (var (dL n p c 3)) (mul (cst (2 ^ (KM n p * (L n p + 1)))) (var (dL n p c 4)))
  else if k = 6 then sar (var (dL n p c 5)) (KM n p * L n p)
  else sub (sar (var (dL n p c 5)) (KM n p * (k - 7)))
    (mul (cst (2 ^ KM n p)) (sar (var (dL n p c 5)) (KM n p * (k - 7 + 1))))

/-- The words of the decoder. -/
def decE (W u : ℕ) : WExp :=
  if u = 0 then sumE ((List.range (Aw n p)).map fun l => mul (cst (2 ^ l)) (var (Km n p + l)))
  else if u = 1 then divE (var (dNum n p)) (2 ^ n * cRTop n p) 0 (tD n p)
  else if u = 2 then geZ W (sub (cst ((8 * (J n + 1) - 1 : ℕ) : ℤ)) (var (dT n p)))
  else if u = 3 then sar (var (dT n p)) 3
  else if u = 4 then sub (var (dT n p)) (mul (cst 8) (var (dT1 n p)))
  else if u = 5 then divE (var (dNum n p)) (cRTop n p) 0 (tD n p)
  else if u = 6 then sub (var (dNum n p)) (mul (cst (cRTop n p : ℤ)) (var (dRq n p)))
  else levE n p ((u - 7) / LW n p) ((u - 7) % LW n p)

/-- The number of decoder words. -/
abbrev nDec : ℕ := 7 + J n * LW n p

/-- **The address decoder.** -/
def Dec (W : ℕ) : List WExp := List.ofFn fun u : Fin (nDec n p) => decE n p W u

/-! ### Facts on the constants -/

theorem cR_succ (c : ℕ) : cR n p (c + 1) = cE n p c * cR n p c := rfl

theorem cR_pos (c : ℕ) : 0 < cR n p c := cRB_pos n p c

theorem cE_pos (c : ℕ) : 0 < cE n p c := by
  have h := cR_pos n p (c + 1)
  rw [cR_succ] at h
  exact Nat.pos_of_mul_pos_right h

theorem cLow_pos (c : ℕ) : 0 < cLow n p c := by
  have h := cE_pos n p c
  have e : cE n p c = Enum.card (TgR (L n p) (s n (c + 1)) (Fin (dimL n c))) *
      (cGrid n p * cLow n p c) := by
    simp only [cE, cGrid, cLow, ERg, EncReg, Enum.card_prod]; ring
  rw [e] at h
  exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left h)

theorem cLow_le (c : ℕ) : cLow n p c ≤ cE n p c := by
  have e : cE n p c = Enum.card (TgR (L n p) (s n (c + 1)) (Fin (dimL n c))) *
      (cGrid n p * cLow n p c) := by
    simp only [cE, cGrid, cLow, ERg, EncReg, Enum.card_prod]; ring
  rw [e]
  have h := cE_pos n p c
  rw [e] at h
  have h1 := Nat.pos_of_mul_pos_right h
  have h2 : 0 < cGrid n p := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left h)
  calc cLow n p c = 1 * (1 * cLow n p c) := by ring
    _ ≤ _ := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 le_rfl)

theorem top_le_Aw : 2 ^ n * cRTop n p ≤ 2 ^ Aw n p := by
  have h1 := Nat.le_pow_clog (show 1 < 2 by norm_num)
    (((J n + 1) * 8 + 1) * (2 ^ n * cRTop n p))
  exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) h1

theorem cRTop_le_Aw : cRTop n p ≤ 2 ^ Aw n p :=
  le_trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow) (top_le_Aw n p)

theorem cR_le_Aw {c : ℕ} (hc : c ≤ J n) : cR n p c ≤ 2 ^ Aw n p :=
  (cRB_mono n p hc).trans (cRTop_le_Aw n p)

theorem cE_le_Aw {c : ℕ} (hc : c < J n) : cE n p c ≤ 2 ^ Aw n p := by
  have := cR_le_Aw n p (c := c + 1) hc
  rw [cR_succ] at this
  exact le_trans (Nat.le_mul_of_pos_right _ (cR_pos n p c)) this

theorem tD_ok {m : ℕ} (hm : m ≤ 2 ^ Aw n p) : m * 2 ^ Aw n p ≤ 2 ^ tD n p := by
  have : 2 ^ tD n p = 2 ^ Aw n p * 2 ^ Aw n p * 4 := by
    rw [show tD n p = Aw n p + Aw n p + 2 by unfold tD; ring, pow_add, pow_add]; norm_num
  rw [this]
  calc m * 2 ^ Aw n p ≤ 2 ^ Aw n p * 2 ^ Aw n p := Nat.mul_le_mul_right _ hm
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by norm_num)

theorem J8_lt : 8 * (J n + 1) < 2 ^ Aw n p := by
  have h1 := Nat.le_pow_clog (show 1 < 2 by norm_num)
    (((J n + 1) * 8 + 1) * (2 ^ n * cRTop n p))
  have h2 : 1 ≤ 2 ^ n * cRTop n p := Nat.mul_pos (Nat.two_pow_pos n) (cR_pos n p (J n))
  have h3 : (J n + 1) * 8 + 1 ≤ ((J n + 1) * 8 + 1) * (2 ^ n * cRTop n p) :=
    Nat.le_mul_of_pos_right _ h2
  show 8 * (J n + 1) < 2 ^ addrW (J n) (2 ^ n) (cRTop n p)
  unfold addrW
  omega

theorem hW_of {W : ℕ} (hW : 3 * Aw n p + 2 < W - 1) : 2 ^ Aw n p + 8 * (J n + 1) < 2 ^ (W - 1) := by
  have h1 := J8_lt n p
  have h2 : 2 ^ (Aw n p + 1) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h2
  omega

/-! ### The values -/

/-- A division by a constant of a word holding a natural number below `2^A`. -/
theorem divE_nat {G : ℕ → ℤ} {u N m : ℕ} (hG : G u = (N : ℤ)) (hN : N < 2 ^ Aw n p) (hm : 0 < m)
    (hmA : m ≤ 2 ^ Aw n p) : (divE (var u) m 0 (tD n p)).eval G = ((N / m : ℕ) : ℤ) := by
  rw [eval_divE G (var u) (Q := Aw n p) hm (by simp [eval, hG]) (by simp [eval, hG]; exact_mod_cast hN)
    (tD_ok n p hmA)]
  simp only [eval, hG]
  push_cast; rfl

/-- The number of the address bits. -/
def vN (b : ℕ → ℕ) : ℕ := ∑ l ∈ Finset.range (Aw n p), 2 ^ l * b l

theorem vN_lt {b : ℕ → ℕ} (hb : ∀ l < Aw n p, b l ≤ 1) : vN n p b < 2 ^ Aw n p := by
  unfold vN
  have : ∀ m ≤ Aw n p, ∑ l ∈ Finset.range m, 2 ^ l * b l < 2 ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have := ih (by omega)
      have hbm := hb m (by omega)
      have : 2 ^ m * b m ≤ 2 ^ m :=
        calc 2 ^ m * b m ≤ 2 ^ m * 1 := Nat.mul_le_mul_left _ hbm
          _ = 2 ^ m := mul_one _
      omega
  exact this _ le_rfl

/-- The register number seen by the evaluator at level `c` along the path. -/
def qOf (b : ℕ → ℕ) (c : ℕ) : ℕ := vN n p b % cRTop n p / cR n p c % cE n p c

theorem cast_div_pow (x e : ℕ) : ((x : ℕ) : ℤ) / (2 : ℤ) ^ e = ((x / 2 ^ e : ℕ) : ℤ) := by
  push_cast; rfl

theorem M_eq : M n p = 2 ^ KM n p := rfl

theorem cGrid_pow : cGrid n p = 2 ^ (KM n p * (L n p + 1)) := by
  rw [cGrid_eq, M_eq, ← pow_mul]

theorem sub_mul_div (x m : ℕ) :
    ((x : ℕ) : ℤ) - (m : ℤ) * ((x / m : ℕ) : ℤ) = ((x % m : ℕ) : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod x m)
  simp only [Nat.cast_add, Nat.cast_mul] at h
  linarith

/-- **The decoder's inputs**: a fixed point of the decoder whose address-number words hold bits. -/
structure DecIn (W : ℕ) (G : ℕ → ℤ) (b : ℕ → ℕ) : Prop where
  fix : IsFix (Dec n p W) G (widthX n p)
  inp : ∀ l < Aw n p, G (Km n p + l) = (b l : ℤ)
  bit : ∀ l < Aw n p, b l ≤ 1
  hW : 3 * Aw n p + 2 < W - 1

variable {n p}

namespace DecIn

variable {W : ℕ} {G : ℕ → ℤ} {b : ℕ → ℕ} (D : DecIn n p W G b)
include D

theorem at_ {u : ℕ} (hu : u < nDec n p) : G (widthX n p + u) = (decE n p W u).eval G := by
  have := D.fix.ofFn ⟨u, hu⟩
  simpa using this

theorem num : G (dNum n p) = (vN n p b : ℤ) := by
  have := D.at_ (u := 0) (by unfold nDec; omega)
  show G (widthX n p + 0) = _
  rw [this, decE, ite_eq_left rfl, eval_sumE, List.map_map,
    SelC.listSum_range]
  unfold vN
  push_cast
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [Function.comp_apply, eval]
  rw [D.inp l (Finset.mem_range.1 hl)]

theorem tau : G (dT n p) = ((vN n p b / (2 ^ n * cRTop n p) : ℕ) : ℤ) := by
  have := D.at_ (u := 1) (by unfold nDec; omega)
  show G (widthX n p + 1) = _
  rw [this, decE, ite_eq_right (by omega), ite_eq_left rfl]
  exact divE_nat n p D.num (vN_lt n p D.bit) (Nat.mul_pos (Nat.two_pow_pos n) (cR_pos n p (J n)))
    (top_le_Aw n p)

theorem vld : G (dV n p) =
    if vN n p b / (2 ^ n * cRTop n p) < 8 * (J n + 1) then 1 else 0 := by
  have := D.at_ (u := 2) (by unfold nDec; omega)
  show G (widthX n p + 2) = _
  rw [this, decE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have htau := D.tau
  set τ := vN n p b / (2 ^ n * cRTop n p) with hτdef
  have hv : vN n p b < 2 ^ Aw n p := vN_lt n p D.bit
  have hτ : τ ≤ vN n p b := Nat.div_le_self _ _
  clear_value τ
  have hW := hW_of n p D.hW
  have e1 : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (W - 1) := by push_cast; rfl
  have h8 : 1 ≤ 8 * (J n + 1) := by omega
  rw [eval_geZ]
  · simp only [eval]
    split_ifs <;> omega
  · simp only [eval]
    constructor <;> omega

theorem tag1 : G (dT1 n p) = ((vN n p b / (2 ^ n * cRTop n p) / 8 : ℕ) : ℤ) := by
  have := D.at_ (u := 3) (by unfold nDec; omega)
  show G (widthX n p + 3) = _
  rw [this, decE, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  simp only [eval, D.tau]
  push_cast; rfl

theorem tag2 : G (dT2 n p) = ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) := by
  have := D.at_ (u := 4) (by unfold nDec; omega)
  show G (widthX n p + 4) = _
  rw [this, decE, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  simp only [eval, D.tau, D.tag1]
  have := Nat.div_add_mod (vN n p b / (2 ^ n * cRTop n p)) 8
  omega

theorem rq : G (dRq n p) = ((vN n p b / cRTop n p : ℕ) : ℤ) := by
  have h5 := D.at_ (u := 5) (by unfold nDec; omega)
  show G (widthX n p + 5) = _
  rw [h5, decE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  exact divE_nat n p (m := cRTop n p) D.num (vN_lt n p D.bit) (cR_pos n p (J n))
    (cRTop_le_Aw n p)

theorem reg : G (dR n p) = ((vN n p b % cRTop n p : ℕ) : ℤ) := by
  have := D.at_ (u := 6) (by unfold nDec; omega)
  show G (widthX n p + 6) = _
  rw [this, decE, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  simp only [eval, D.num, D.rq]
  exact Prm.sub_mul_div _ _

theorem rlt : vN n p b % cRTop n p < 2 ^ Aw n p :=
  lt_of_le_of_lt (Nat.mod_le _ _) (vN_lt n p D.bit)

/-- The words of level `c` are its expressions. -/
theorem lev {c k : ℕ} (hc : c < J n) (hk : k < LW n p) :
    G (dL n p c k) = (levE n p c k).eval G := by
  have hLW : 0 < LW n p := by unfold LW; omega
  have h1 : c * LW n p + k < J n * LW n p := by
    have : (c + 1) * LW n p ≤ J n * LW n p := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, one_mul] at this; omega
  have := D.at_ (u := 7 + (c * LW n p + k)) (by unfold nDec; omega)
  rw [show dL n p c k = widthX n p + (7 + (c * LW n p + k)) by unfold dL; omega, this, decE,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  have e1 : (7 + (c * LW n p + k) - 7) / LW n p = c := by
    rw [show 7 + (c * LW n p + k) - 7 = k + c * LW n p by omega, Nat.add_mul_div_right _ _ hLW,
      Nat.div_eq_of_lt hk, zero_add]
  have e2 : (7 + (c * LW n p + k) - 7) % LW n p = k := by
    rw [show 7 + (c * LW n p + k) - 7 = k + c * LW n p by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hk]
  rw [e1, e2]

theorem L0 {c : ℕ} (hc : c < J n) :
    G (dL n p c 0) = ((vN n p b % cRTop n p / cR n p c : ℕ) : ℤ) := by
  rw [D.lev hc (by unfold LW; omega), levE, ite_eq_left rfl]
  exact divE_nat n p D.reg D.rlt (cR_pos n p c) (cR_le_Aw n p hc.le)

theorem L1 {c : ℕ} (hc : c < J n) :
    G (dL n p c 1) = ((vN n p b % cRTop n p / cR n p c / cE n p c : ℕ) : ℤ) := by
  rw [D.lev hc (by unfold LW; omega), levE, ite_eq_right (by omega), ite_eq_left rfl]
  exact divE_nat n p (D.L0 hc) (lt_of_le_of_lt (Nat.div_le_self _ _) D.rlt) (cE_pos n p c)
    (cE_le_Aw n p hc)

theorem L2 {c : ℕ} (hc : c < J n) : G (dL n p c 2) = ((qOf n p b c : ℕ) : ℤ) := by
  rw [D.lev hc (by unfold LW; omega), levE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  simp only [eval, D.L0 hc, D.L1 hc]
  exact Prm.sub_mul_div _ _

theorem qOf_lt (c : ℕ) : qOf n p b c < 2 ^ Aw n p :=
  lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) D.rlt)

theorem L3 {c : ℕ} (hc : c < J n) : G (dL n p c 3) = ((qOf n p b c / cLow n p c : ℕ) : ℤ) := by
  rw [D.lev hc (by unfold LW; omega), levE, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  exact divE_nat n p (D.L2 hc) (D.qOf_lt c) (cLow_pos n p c)
    ((cLow_le n p c).trans (cE_le_Aw n p hc))

theorem L4 {c : ℕ} (hc : c < J n) :
    G (dL n p c 4) = ((qOf n p b c / cLow n p c / cGrid n p : ℕ) : ℤ) := by
  rw [D.lev hc (by unfold LW; omega), levE, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  simp only [eval, D.L3 hc]
  rw [cGrid_pow, cast_div_pow]

theorem L5 {c : ℕ} (hc : c < J n) :
    G (dL n p c 5) = ((qOf n p b c / cLow n p c % cGrid n p : ℕ) : ℤ) := by
  rw [D.lev hc (by unfold LW; omega), levE, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  simp only [eval, D.L3 hc, D.L4 hc]
  rw [cGrid_pow, ← Prm.sub_mul_div]
  push_cast; rfl

theorem L6 {c : ℕ} (hc : c < J n) :
    G (dL n p c 6) = ((qOf n p b c / cLow n p c % cGrid n p / M n p ^ L n p : ℕ) : ℤ) := by
  rw [D.lev hc (by unfold LW; omega), levE, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  simp only [eval, D.L5 hc]
  rw [M_eq, ← pow_mul, cast_div_pow]

theorem L7 {c l : ℕ} (hc : c < J n) (hl : l < L n p) :
    G (dL n p c (7 + l)) =
      ((qOf n p b c / cLow n p c % cGrid n p / M n p ^ l % M n p : ℕ) : ℤ) := by
  rw [D.lev hc (by unfold LW; omega), levE, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [eval, D.L5 hc]
  rw [show 7 + l - 7 = l by omega]
  generalize qOf n p b c / cLow n p c % cGrid n p = X
  rw [M_eq, ← pow_mul, cast_div_pow, cast_div_pow,
    show KM n p * (l + 1) = KM n p * l + KM n p by ring, pow_add, ← Nat.div_div_eq_div_mul,
    show ((2 : ℤ) ^ KM n p) = ((2 ^ KM n p : ℕ) : ℤ) by push_cast; rfl, Prm.sub_mul_div]

/-- Every word of the decoder and every address bit is at most `2^{A_w}` in absolute value. -/
theorem bd {v : ℕ} (h1 : Km n p ≤ v) (h2 : v < widthX n p + nDec n p) :
    (G v).natAbs ≤ 2 ^ Aw n p := by
  have hT : vN n p b < 2 ^ Aw n p := vN_lt n p D.bit
  have key : ∀ x : ℕ, x ≤ vN n p b → ((x : ℤ)).natAbs ≤ 2 ^ Aw n p := fun x hx => by
    rw [Int.natAbs_natCast]; omega
  have hr : vN n p b % cRTop n p ≤ vN n p b := Nat.mod_le _ _
  have hwX : widthX n p = Km n p + Aw n p := rfl
  by_cases hv : v < widthX n p
  · have hl : v - Km n p < Aw n p := by omega
    have e := D.inp (v - Km n p) hl
    rw [show Km n p + (v - Km n p) = v by omega] at e
    rw [e, Int.natAbs_natCast]
    have := D.bit _ hl
    have : 1 ≤ 2 ^ Aw n p := Nat.one_le_two_pow
    omega
  obtain ⟨u, rfl⟩ : ∃ u, v = widthX n p + u := ⟨v - widthX n p, by omega⟩
  have hu : u < nDec n p := by omega
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ 7 ≤ u by omega)
    with h | h | h | h | h | h | h | h
  · subst h; rw [show widthX n p + 0 = dNum n p from rfl, D.num]; exact key _ le_rfl
  · subst h; rw [show widthX n p + 1 = dT n p from rfl, D.tau]; exact key _ (Nat.div_le_self _ _)
  · subst h; rw [show widthX n p + 2 = dV n p from rfl, D.vld]
    have : 1 ≤ 2 ^ Aw n p := Nat.one_le_two_pow
    split_ifs <;> simp
    omega
  · subst h; rw [show widthX n p + 3 = dT1 n p from rfl, D.tag1]
    exact key _ ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
  · subst h; rw [show widthX n p + 4 = dT2 n p from rfl, D.tag2]
    exact key _ ((Nat.mod_le _ _).trans (Nat.div_le_self _ _))
  · subst h; rw [show widthX n p + 5 = dRq n p from rfl, D.rq]; exact key _ (Nat.div_le_self _ _)
  · subst h; rw [show widthX n p + 6 = dR n p from rfl, D.reg]; exact key _ hr
  have hLW : 0 < LW n p := by unfold LW; omega
  have hk : (u - 7) % LW n p < LW n p := Nat.mod_lt _ hLW
  have hc : (u - 7) / LW n p < J n := by
    rw [Nat.div_lt_iff_lt_mul hLW]; unfold nDec at hu; omega
  have hu' : widthX n p + u = dL n p ((u - 7) / LW n p) ((u - 7) % LW n p) := by
    have := Nat.div_add_mod' (u - 7) (LW n p); unfold dL; omega
  rw [hu']
  generalize (u - 7) / LW n p = c at hc ⊢
  generalize (u - 7) % LW n p = k at hk ⊢
  have h0 : vN n p b % cRTop n p / cR n p c ≤ vN n p b := (Nat.div_le_self _ _).trans hr
  have hq : qOf n p b c ≤ vN n p b := (Nat.mod_le _ _).trans h0
  have hQ : qOf n p b c / cLow n p c ≤ vN n p b := (Nat.div_le_self _ _).trans hq
  have hG : qOf n p b c / cLow n p c % cGrid n p ≤ vN n p b := (Nat.mod_le _ _).trans hQ
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ 7 ≤ k by omega)
    with h | h | h | h | h | h | h | h
  · subst h; rw [D.L0 hc]; exact key _ h0
  · subst h; rw [D.L1 hc]; exact key _ ((Nat.div_le_self _ _).trans h0)
  · subst h; rw [D.L2 hc]; exact key _ hq
  · subst h; rw [D.L3 hc]; exact key _ hQ
  · subst h; rw [D.L4 hc]; exact key _ ((Nat.div_le_self _ _).trans hQ)
  · subst h; rw [D.L5 hc]; exact key _ hG
  · subst h; rw [D.L6 hc]; exact key _ ((Nat.div_le_self _ _).trans hG)
  · obtain ⟨l, rfl⟩ : ∃ l, k = 7 + l := ⟨k - 7, by omega⟩
    have hl : l < L n p := by unfold LW at hk; omega
    rw [D.L7 hc hl]
    exact key _ ((Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hG))

end DecIn

/-! ### Well-formedness, size and ranges -/

variable (n p)

theorem levE_vars {c k : ℕ} :
    (levE n p c k).VarsLt (widthX n p + (7 + (c * LW n p + k))) := by
  unfold levE
  split_ifs <;> simp only [VarsLt, divE, dL, dR, and_true, true_and] <;>
    omega

theorem decE_vars (W : ℕ) {u : ℕ} (hu : u < nDec n p) :
    (decE n p W u).VarsLt (widthX n p + u) := by
  have hwX : widthX n p = Km n p + Aw n p := rfl
  unfold decE
  split_ifs with h0 h1 h2 h3 h4 h5 h6
  · subst h0
    apply varsLt_sumE
    intro e he
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
    have := List.mem_range.1 hl
    simp only [VarsLt, true_and]
    omega
  all_goals try (simp only [VarsLt, divE, geZ, dNum, dT, dT1, dRq, and_true, true_and]; omega)
  have hLW : 0 < LW n p := by unfold LW; omega
  have := levE_vars n p (c := (u - 7) / LW n p) (k := (u - 7) % LW n p)
  rwa [show 7 + ((u - 7) / LW n p * LW n p + (u - 7) % LW n p) = u by
    have := Nat.div_add_mod' (u - 7) (LW n p); omega] at this

theorem Dec_ok (W : ℕ) : LetsOK (Dec n p W) (widthX n p) :=
  letsOK_ofFn fun u => decE_vars n p W u.2

theorem Dec_length (W : ℕ) : (Dec n p W).length = nDec n p := by simp [Dec]

theorem size_decE (W u : ℕ) : (decE n p W u).size ≤ 3 * Aw n p + 8 := by
  unfold decE
  split_ifs
  · rw [size_sumE, List.map_map]
    have : ((List.range (Aw n p)).map ((fun e => e.size + 1) ∘
        fun l => mul (cst (2 ^ l)) (var (Km n p + l)))).sum = 3 * Aw n p := by
      simp [Function.comp_def, size]
      ring
    omega
  all_goals try (simp only [size, size_divE, size_geZ]; omega)
  unfold levE
  split_ifs <;> simp only [size, size_divE] <;> omega

theorem letsSize_Dec (W : ℕ) : letsSize (Dec n p W) ≤ nDec n p * (3 * Aw n p + 8) := by
  unfold letsSize
  have := list_sum_map_le (Dec n p W) WExp.size (3 * Aw n p + 8) fun e he => by
    obtain ⟨u, rfl⟩ := List.mem_ofFn.1 he
    exact size_decE n p W u
  rwa [Dec_length] at this

theorem cGrid_le_cE (c : ℕ) : cGrid n p ≤ cE n p c := by
  have e : cE n p c = Enum.card (TgR (L n p) (s n (c + 1)) (Fin (dimL n c))) *
      (cGrid n p * cLow n p c) := by
    simp only [cE, cGrid, cLow, ERg, EncReg, Enum.card_prod]; ring
  have h := cE_pos n p c
  rw [e] at h ⊢
  have h1 := Nat.pos_of_mul_pos_right h
  have h2 : 0 < cLow n p c := cLow_pos n p c
  calc cGrid n p = 1 * (cGrid n p * 1) := by ring
    _ ≤ _ := Nat.mul_le_mul h1 (Nat.mul_le_mul le_rfl h2)

theorem M_le_cGrid : M n p ≤ cGrid n p := by
  rw [cGrid_eq]
  calc M n p = M n p ^ 1 := (pow_one _).symm
    _ ≤ M n p ^ (L n p + 1) :=
      Nat.pow_le_pow_right (by rw [M_eq]; exact Nat.two_pow_pos _) (by omega)

/-- **The static bounds of the decoder**: with the variables at most `2^{A_w}` (bits and decoded
numbers), every expression has static bound `2^{3A_w+2}`, below `2^{W-1}`. -/
theorem MO_dec {W : ℕ} {B : ℕ → ℕ} (hW : 3 * Aw n p + 2 < W - 1)
    (hB : ∀ v, Km n p ≤ v → v < widthX n p + nDec n p → B v ≤ 2 ^ Aw n p)
    {u : ℕ} (hu : u < nDec n p) : MO B W (decE n p W u) (2 ^ (3 * Aw n p + 2)) := by
  have hwX : widthX n p = Km n p + Aw n p := rfl
  set T := 2 ^ Aw n p with hT
  set Z := 2 ^ (3 * Aw n p + 2) with hZ
  have hZS : Z < 2 ^ (W - 1) := Nat.pow_lt_pow_right (by norm_num) hW
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hTT : T * T * 4 ≤ Z := by
    have : T * T * 4 = 2 ^ (Aw n p + Aw n p + 2) := by rw [hT, pow_add, pow_add]; norm_num
    rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTT' : T ≤ T * T := Nat.le_mul_of_pos_left _ hT1
  have hAw : Aw n p * (T * T) ≤ Z := by
    have : Aw n p < T := Nat.lt_two_pow_self
    calc Aw n p * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ this.le
      _ = 2 ^ (Aw n p + (Aw n p + Aw n p)) := by rw [hT, pow_add, pow_add]
      _ ≤ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hJ8 := J8_lt n p
  have hS : ∀ {N : ℕ}, N ≤ Z → N < 2 ^ (W - 1) := fun h => lt_of_le_of_lt h hZS
  have hv : ∀ {v : ℕ}, Km n p ≤ v → v < widthX n p + u → MO B W (var v) T := fun h1 h2 =>
    MO.var' (hB _ h1 (by omega)) (hS (by omega))
  have hc : ∀ {c : ℤ}, c.natAbs ≤ T → MO B W (cst c) T := fun h => MO.cst' h (hS (by omega))
  have hsm : ∀ {v w : ℕ} {c : ℤ}, Km n p ≤ v → v < widthX n p + u → Km n p ≤ w →
      w < widthX n p + u → c.natAbs ≤ T → MO B W (sub (var v) (mul (cst c) (var w))) Z :=
    fun h1 h2 h3 h4 h5 => MO.mono (MO.sub' (hv h1 h2) (MO.mul' (hc h5) (hv h3 h4) (hS (by omega)))
      (hS (by omega))) (by omega)
  have hTD : T * 2 ^ tD n p = Z := by
    rw [hT, hZ, ← pow_add]; congr 1; unfold tD; ring
  have hTDZ : 2 ^ tD n p ≤ Z := by rw [← hTD]; exact Nat.le_mul_of_pos_left _ hT1
  have hdiv : ∀ {v m : ℕ}, Km n p ≤ v → v < widthX n p + u → 0 < m →
      MO B W (divE (var v) m 0 (tD n p)) Z := by
    intro v m h1 h2 hm
    have hg : (2 ^ tD n p + m - 1) / m ≤ 2 ^ tD n p := by
      apply Nat.div_le_of_le_mul
      have hX : 1 ≤ 2 ^ tD n p := Nat.one_le_two_pow
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have e1 : (k + 1) * 2 ^ tD n p = 2 ^ tD n p + k * 2 ^ tD n p := by ring
      have e2 : k * 1 ≤ k * 2 ^ tD n p := Nat.mul_le_mul_left _ hX
      omega
    unfold divE
    have h0 : MO B W (cst ((0 * m : ℕ) : ℤ)) 0 := MO.cst' (by simp) (hS (by omega))
    have hgM : MO B W (cst (((2 ^ tD n p + m - 1) / m : ℕ) : ℤ)) (2 ^ tD n p) :=
      MO.cst' (by rw [Int.natAbs_natCast]; exact hg) (hS hTDZ)
    have hadd := MO.add' (hv h1 h2) h0 (hS (by omega))
    have hmul := MO.mul' hadd hgM (hS (by rw [Nat.add_zero, hTD]))
    have hz : MO B W (cst ((0 : ℕ) : ℤ)) 0 := MO.cst' (by simp) (hS (by omega))
    have := MO.sub' (MO.sar' hmul (tD n p)) hz (hS (by rw [Nat.add_zero, Nat.add_zero, hTD]))
    exact MO.mono this (by rw [Nat.add_zero, Nat.add_zero, hTD])
  unfold decE
  split_ifs with h0 h1 h2 h3 h4 h5 h6
  · subst h0
    have := MO.sumE_range (B := B) (W := W) (n := Aw n p) (N := T * T)
      (f := fun l => mul (cst (2 ^ l)) (var (Km n p + l))) (fun l hl => MO.mul'
        (hc (by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_right (by norm_num) hl.le))
        (hv (by omega) (by omega)) (hS (by omega))) (hS hAw)
    exact MO.mono this hAw
  · exact hdiv (by unfold dNum; omega) (by unfold dNum; omega) (Nat.mul_pos (Nat.two_pow_pos n)
      (cR_pos n p (J n)))
  · unfold geZ
    have := MO.add' (MO.cst' (N := 1) (c := 1) (by simp) (hS (by omega)))
      (MO.sar' (MO.sub' (hc (c := ((8 * (J n + 1) - 1 : ℕ) : ℤ)) (by rw [Int.natAbs_natCast]; omega))
        (hv (v := dT n p) (by unfold dT; omega) (by unfold dT; omega)) (hS (by omega))) (W - 1))
      (hS (by omega))
    exact MO.mono this (by omega)
  · exact MO.mono (MO.sar' (hv (v := dT n p) (by unfold dT; omega) (by unfold dT; omega)) 3)
      (by omega)
  · exact hsm (by unfold dT; omega) (by unfold dT; omega) (by unfold dT1; omega)
      (by unfold dT1; omega) (by simp; omega)
  · exact hdiv (by unfold dNum; omega) (by unfold dNum; omega) (cR_pos n p (J n))
  · exact hsm (by unfold dNum; omega) (by unfold dNum; omega) (by unfold dRq; omega)
      (by unfold dRq; omega) (by rw [Int.natAbs_natCast]; exact cRTop_le_Aw n p)
  have hLW : 0 < LW n p := by unfold LW; omega
  have hk : (u - 7) % LW n p < LW n p := Nat.mod_lt _ hLW
  have hc' : (u - 7) / LW n p < J n := by
    rw [Nat.div_lt_iff_lt_mul hLW]; unfold nDec at hu; omega
  have hu' : u = 7 + ((u - 7) / LW n p * LW n p + (u - 7) % LW n p) := by
    have := Nat.div_add_mod' (u - 7) (LW n p); omega
  generalize (u - 7) / LW n p = c at hc' hu' ⊢
  generalize (u - 7) % LW n p = k at hk hu' ⊢
  have hdL : ∀ j, j < k → Km n p ≤ dL n p c j ∧ dL n p c j < widthX n p + u := fun j hj => by
    unfold dL; constructor <;> omega
  have hE := cE_le_Aw n p hc'
  have hG := cGrid_le_cE n p c
  have hM := M_le_cGrid n p
  unfold levE
  split_ifs with g0 g1 g2 g3 g4 g5 g6
  · exact hdiv (by unfold dR; omega) (by unfold dR; omega) (cR_pos n p c)
  · exact hdiv (hdL 0 (by omega)).1 (hdL 0 (by omega)).2 (cE_pos n p c)
  · exact hsm (hdL 0 (by omega)).1 (hdL 0 (by omega)).2 (hdL 1 (by omega)).1
      (hdL 1 (by omega)).2 (by rw [Int.natAbs_natCast]; exact hE)
  · exact hdiv (hdL 2 (by omega)).1 (hdL 2 (by omega)).2 (cLow_pos n p c)
  · exact MO.mono (MO.sar' (hv (hdL 3 (by omega)).1 (hdL 3 (by omega)).2) _) (by omega)
  · have hcg : ((2 : ℤ) ^ (KM n p * (L n p + 1))).natAbs ≤ T := by
      rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl, ← cGrid_pow]; omega
    exact hsm (hdL 3 (by omega)).1 (hdL 3 (by omega)).2 (hdL 4 (by omega)).1
      (hdL 4 (by omega)).2 hcg
  · exact MO.mono (MO.sar' (hv (hdL 5 (by omega)).1 (hdL 5 (by omega)).2) _) (by omega)
  · have h5 := hdL 5 (by omega)
    have hcm : ((2 : ℤ) ^ KM n p).natAbs ≤ T := by
      rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl, ← M_eq]; omega
    have h1 := MO.sar' (hv h5.1 h5.2) (KM n p * (k - 7))
    have h2 := MO.mul' (hc hcm) (MO.sar' (hv h5.1 h5.2) (KM n p * (k - 7 + 1))) (hS (by omega))
    exact MO.mono (MO.sub' h1 h2 (hS (by omega))) (by omega)

/-- **The decoder is in range** at the inputs of `DecIn`. -/
theorem Dec_allIn {W : ℕ} {G : ℕ → ℤ} {b : ℕ → ℕ} (D : DecIn n p W G b) :
    ∀ ex ∈ Dec n p W, ex.AllIn W G := by
  intro ex he
  obtain ⟨u, rfl⟩ := List.mem_ofFn.1 he
  exact allIn_of_MO (MO_dec n p D.hW (fun v h1 h2 => D.bd h1 h2) u.2)

end Prm

end LinearQuerySynthesis
