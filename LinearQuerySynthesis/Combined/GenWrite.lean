/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Combined.BitEvaluation
import LinearQuerySynthesis.Refined.GenSepAll

set_option autoImplicit false

/-!
# Generating the written gate list from the input

`Gen.PrmC.genR` computes the gate list of the refined oracle circuit from the input matrix. Here the list is also
written, as the fixed-width bit string `SerialEval.bits` that `BitEval.refinedEval` reads, in the cost model of
`Gen.Basic`: an operation on numbers below `2^Z` costs `4 (2 Z + 1)²` (schoolbook arithmetic charged by operand
size), while reads, writes and list cells are free.

* `GenWrite.bitsH`: the `v` little-endian bits of a number, by halving (one quotient and one remainder by a power of
  two per split), at most `512 (v + 1)²` (`bitsH_cost`), where the bit-by-bit divisions of `ProductSerial.bitsC`
  cost `Θ(v³)`;
* `GenWrite.emitH`: the serialisation with `bitsH`, equal to `ProductSerial.emit` (`emitH_val`), at most
  `1024 (v + 1)² + 1185` per gate (`emitH_cost`);
* **`Gen.PrmC.genBits`**: from `n`, `p` and the input matrix, the gate list (`genR`), the address width, the number
  of gates, the field width `v = 3 + ⌈log₂(A + G + 1)⌉`, the powers `2^0, …, 2^v` and the bits.
  **`genBits_val`**: its value is `SerialEval.bits n p U_in`; **`genBits_cost_le`**: for every admissible input it
  costs at most `2⁷¹ N³ T⁴ + 2²³⁸ N² T¹⁷`, `T = 2000 (n + p + 1)`; **`genBits_cost_fixed`**: at fixed `p`,
  `O(N³ (n + 1)⁴)`; `genBits_eval`: evaluating the generated bits with `BitEval.evalBits` returns the oracle bit.

The memory traffic of the generator (reads, writes, list cells) is not charged in this model.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenWrite

open SLC Gen Exec RandomSubcubic

/-! ### The bits of a number, by halving -/

theorem bitsC_split (k : ℕ) : ∀ (h x : ℕ) (tail : List Bool),
    (ProductSerial.bitsC (h + k) x tail).val =
      (ProductSerial.bitsC h (x % 2 ^ h) (ProductSerial.bitsC k (x / 2 ^ h) tail).val).val
  | 0, x, tail => by simp [ProductSerial.bitsC]
  | h + 1, x, tail => by
    have ih := bitsC_split k h (x / 2) tail
    rw [show h + 1 + k = (h + k) + 1 by omega]
    simp only [ProductSerial.bitsC, val_bind, modN_val, divN_val, ProductSerial.bitsC.pureB]
    rw [ih]
    have e1 : x % 2 ^ (h + 1) % 2 = x % 2 := Nat.mod_mod_of_dvd x (dvd_pow_self 2 (by omega))
    have e2 : x % 2 ^ (h + 1) / 2 = x / 2 % 2 ^ h := by rw [pow_succ', Nat.mod_mul_right_div_self]
    have e3 : x / 2 ^ (h + 1) = x / 2 / 2 ^ h := by rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [e2, e3]
    congr 1
    simp only [e1]
    rfl

/-- **The `v` little-endian bits of `x`, by halving**: the low `⌊v/2⌋` bits are split off with one quotient and
one remainder by the power `2^{⌊v/2⌋}`, read from the table `pw`. -/
def bitsH (pw : List ℕ) (v x : ℕ) (tail : List Bool) : Cnt (List Bool) :=
  if hv : v ≤ 1 then ProductSerial.bitsC v x tail
  else do
    let q ← divN x (pw.getD (v / 2) 0)
    let r ← modN x (pw.getD (v / 2) 0)
    let t ← bitsH pw (v - v / 2) q tail
    bitsH pw (v / 2) r t
termination_by v
decreasing_by all_goals omega

theorem bitsH_val {pw : List ℕ} {V : ℕ} (hpw : ∀ h ≤ V, pw.getD h 0 = 2 ^ h) :
    ∀ v ≤ V, ∀ (x : ℕ) (tail : List Bool), (bitsH pw v x tail).val = (ProductSerial.bitsC v x tail).val := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hvV x tail
    rw [bitsH]
    split_ifs with hv
    · rfl
    · have hp := hpw (v / 2) (by omega)
      simp only [val_bind, divN_val, modN_val, hp]
      rw [ih (v - v / 2) (by omega) (by omega), ih (v / 2) (by omega) (by omega)]
      have := bitsC_split (v - v / 2) (v / 2) x tail
      rw [show v / 2 + (v - v / 2) = v by omega] at this
      rw [this]

theorem split_ineq (v : ℕ) (hv : ¬ v ≤ 1) :
    2 * cB v + 512 * (v - v / 2 + 1) ^ 2 + 512 * (v / 2 + 1) ^ 2 ≤ 512 * (v + 1) ^ 2 := by
  unfold cB
  rcases Nat.even_or_odd' v with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show 2 * m - 2 * m / 2 = m by omega, show 2 * m / 2 = m by omega]
    nlinarith
  · have hm : 1 ≤ m := by omega
    rw [show 2 * m + 1 - (2 * m + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega]
    nlinarith

/-- **The cost of the bits by halving**: at most `512 (v + 1)²` for `x < 2^v`. -/
theorem bitsH_cost {pw : List ℕ} {V : ℕ} (hpw : ∀ h ≤ V, pw.getD h 0 = 2 ^ h) :
    ∀ v ≤ V, ∀ (x : ℕ) (tail : List Bool), x < 2 ^ v → (bitsH pw v x tail).cost ≤ 512 * (v + 1) ^ 2 := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hvV x tail hx
    rw [bitsH]
    split_ifs with hv
    · have h2 : x < 2 ^ 2 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hc := ProductSerial.bits_cost v x 2 tail h2 (by norm_num)
      have e : cB 2 = 100 := by unfold cB; norm_num
      rw [e] at hc
      have : v * (2 * 100 + 3) ≤ 512 * (v + 1) ^ 2 := by nlinarith
      exact hc.trans this
    · have hp := hpw (v / 2) (by omega)
      simp only [cost_bind, divN_cost, modN_cost, divN_val, modN_val, hp]
      have hlt : 2 ^ (v / 2) < 2 ^ v := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have c1 := cN_le_cB hx hlt
      have hq : x / 2 ^ (v / 2) < 2 ^ (v - v / 2) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show v - v / 2 + v / 2 = v by omega]
        exact hx
      have hr : x % 2 ^ (v / 2) < 2 ^ (v / 2) := Nat.mod_lt _ (by positivity)
      have i1 := ih (v - v / 2) (by omega) (by omega) (x / 2 ^ (v / 2)) tail hq
      have i2 := ih (v / 2) (by omega) (by omega) (x % 2 ^ (v / 2))
        (bitsH pw (v - v / 2) (x / 2 ^ (v / 2)) tail).val hr
      have key := split_ineq v hv
      omega

/-! ### The serialisation -/

theorem fields_lt {v : ℕ} {g : Gt} (hg : g.Reads (2 ^ v)) :
    (ProductSerial.fields g).1 < 2 ^ 3 ∧ (ProductSerial.fields g).2.1 < 2 ^ v ∧
      (ProductSerial.fields g).2.2 < 2 ^ v := by
  cases g with
  | const c => exact ⟨(ZMod.val_lt c).trans (by norm_num), by positivity, by positivity⟩
  | not x => exact ⟨by norm_num [ProductSerial.fields], hg, by simp [ProductSerial.fields]⟩
  | and x y => exact ⟨by norm_num [ProductSerial.fields], hg.1, hg.2⟩
  | xor x y => exact ⟨by norm_num [ProductSerial.fields], hg.1, hg.2⟩

/-- One gate: the two wire fields by halving, then the three-bit tag. -/
def emitGateH (pw : List ℕ) (v : ℕ) (g : Gt) (tail : List Bool) : Cnt (List Bool) := do
  let t ← bitsH pw v (ProductSerial.fields g).2.2 tail
  let t ← bitsH pw v (ProductSerial.fields g).2.1 t
  ProductSerial.bitsC 3 (ProductSerial.fields g).1 t

/-- **The serialisation of a gate list**, the wire fields written by halving. -/
def emitH (pw : List ℕ) (v : ℕ) : List Gt → Cnt (List Bool)
  | [] => pure []
  | g :: gs => do
    let tail ← emitH pw v gs
    emitGateH pw v g tail

/-- The serialisation by halving writes exactly the bits of `ProductSerial.emit`. -/
theorem emitH_val {pw : List ℕ} {v : ℕ} (hpw : ∀ h ≤ v, pw.getD h 0 = 2 ^ h) :
    ∀ gs : List Gt, (emitH pw v gs).val = (ProductSerial.emit v gs).val
  | [] => rfl
  | g :: gs => by
    simp only [emitH, ProductSerial.emit, val_bind, emitH_val hpw gs, emitGateH, ProductSerial.emitGate,
      bitsH_val hpw v le_rfl]

/-- **The cost of the serialisation**: at most `1024 (v + 1)² + 1185` per gate. -/
theorem emitH_cost {pw : List ℕ} {v : ℕ} (hpw : ∀ h ≤ v, pw.getD h 0 = 2 ^ h) :
    ∀ gs : List Gt, (∀ g ∈ gs, g.Reads (2 ^ v)) →
      (emitH pw v gs).cost ≤ gs.length * (1024 * (v + 1) ^ 2 + 1185)
  | [] => fun _ => by simp [emitH]
  | g :: gs => fun hg => by
    obtain ⟨h1, h2, h3⟩ := fields_lt (hg g (by simp))
    have ih := emitH_cost hpw gs (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    have c1 := bitsH_cost hpw v le_rfl _ (emitH pw v gs).val h3
    have c2 := bitsH_cost hpw v le_rfl _ (bitsH pw v (ProductSerial.fields g).2.2 (emitH pw v gs).val).val h2
    have c3 := ProductSerial.bits_cost 3 _ 3 (bitsH pw v (ProductSerial.fields g).2.1
      (bitsH pw v (ProductSerial.fields g).2.2 (emitH pw v gs).val).val).val h1 (by norm_num)
    have e : cB 3 = 196 := by unfold cB; norm_num
    rw [e] at c3
    simp only [emitH, emitGateH, cost_bind, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-! ### The powers of two -/

/-- The list `x, 2 x, …, 2^k x`, by doubling. -/
def pwsC : ℕ → ℕ → Cnt (List ℕ)
  | 0, x => pure [x]
  | k + 1, x => do
    let y ← addN x x
    let r ← pwsC k y
    pure (x :: r)

theorem pwsC_get : ∀ (k x h : ℕ), h ≤ k → (pwsC k x).val.getD h 0 = 2 ^ h * x
  | 0, x, h, hh => by
    obtain rfl : h = 0 := by omega
    simp [pwsC]
  | k + 1, x, 0, _ => by simp [pwsC]
  | k + 1, x, h + 1, hh => by
    simp only [pwsC, val_bind, addN_val, val_pure, List.getD_cons_succ]
    rw [pwsC_get k (x + x) h (by omega), pow_succ]
    ring

theorem pwsC_cost : ∀ (k x Z : ℕ), 2 ^ k * x < 2 ^ Z → (pwsC k x).cost ≤ k * cB Z
  | 0, _, _, _ => by simp [pwsC]
  | k + 1, x, Z, h => by
    have hx : x < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left x (by positivity)) h
    have c1 := cN_le_cB hx hx
    have ih := pwsC_cost k (x + x) Z (by rw [pow_succ] at h; linarith)
    simp only [pwsC, cost_bind, addN_cost, addN_val, cost_pure]
    rw [Nat.succ_mul]
    omega

end GenWrite

end Refined

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined RandomSubcubic

variable (n p : ℕ)

/-- **The written gate list, generated from the input**: the gate list (`genR`), the address width
`K₁ + K_W + addrW` (from the schedule, the small numbers and the radices), the number of gates, the field width
`v = 3 + ⌈log₂(A + G + 1)⌉`, the powers `2^0, …, 2^v`, and the bits. -/
def genBits (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : Cnt (List Bool) := do
  let gs ← genR n p Uin
  let st ← st1C n
  let sm ← evalLC [n, p, st.1] smallE
  let rc ← radsC st.1 st.2.1 st.2.2.1 st.2.2.2 sm
  let aw ← anC st.1 (sm.getD 10 0) rc.2
  let a1 ← addN (sm.getD 2 0) (sm.getD 3 0)
  let A ← addN a1 aw
  let G ← lenC gs
  let s1 ← addN A G
  let s2 ← addN s1 1
  let c ← clogC s2
  let v ← addN 3 c
  let pw ← GenWrite.pwsC v 1
  GenWrite.emitH pw v gs

theorem sms_get2 : (sms n p).getD 2 0 = K₁ n p := by rw [sms, smallE_val]; rfl
theorem sms_get3 : (sms n p).getD 3 0 = KW n p := by rw [sms, smallE_val]; rfl
theorem sms_get10 : (sms n p).getD 10 0 = 2 ^ n := by rw [sms, smallE_val]; rfl

theorem pws_ok (v : ℕ) : ∀ h ≤ v, (GenWrite.pwsC v 1).val.getD h 0 = 2 ^ h := fun h hh => by
  rw [GenWrite.pwsC_get v 1 h hh, mul_one]

/-- **The generator writes the serialised refined oracle circuit**: the value of `genBits n p U_in` is
`SerialEval.bits n p U_in`, the bit string that `BitEval.refinedEval` evaluates. -/
theorem genBits_val (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (genBits n p Uin).val = (SerialEval.bits n p Uin).val := by
  have hsm : smallE.map (AE.eval [n, p, J n]) = sms n p := rfl
  simp only [genBits, val_bind, genR_val, st1C_val, evalLC_val, hsm, radsC_val, anC_val, addN_val, lenC_val,
    clogC_val, sms_get2, sms_get3, sms_get10]
  rw [GenWrite.emitH_val (pws_ok _)]
  rfl

/-- A polynomial bound `c N^a T^b` with `c ≤ 2^T` is at most `2^{(1 + a + b) T}`. -/
theorem pb_le_pow2 {x c a b : ℕ} (h : PB (2 ^ n) (Tb n p) c a b x) (hc : c ≤ 2 ^ Tb n p) :
    x ≤ 2 ^ ((1 + a + b) * Tb n p) := by
  have hN : (2 ^ n) ^ a ≤ 2 ^ (a * Tb n p) := by
    calc (2 ^ n) ^ a ≤ (2 ^ Tb n p) ^ a := Nat.pow_le_pow_left (N_le_T n p) a
      _ = 2 ^ (a * Tb n p) := by rw [← pow_mul, mul_comm]
  have hT : Tb n p ^ b ≤ 2 ^ (b * Tb n p) := by
    calc Tb n p ^ b ≤ (2 ^ Tb n p) ^ b := Nat.pow_le_pow_left Nat.lt_two_pow_self.le b
      _ = 2 ^ (b * Tb n p) := by rw [← pow_mul, mul_comm]
  calc x ≤ c * ((2 ^ n) ^ a * Tb n p ^ b) := h
    _ ≤ 2 ^ Tb n p * (2 ^ (a * Tb n p) * 2 ^ (b * Tb n p)) := Nat.mul_le_mul hc (Nat.mul_le_mul hN hT)
    _ = 2 ^ ((1 + a + b) * Tb n p) := by rw [← pow_add, ← pow_add]; congr 1; ring

theorem cB18_le : cB (18 * Tb n p) ≤ 2 ^ 13 * Tb n p ^ 2 := by
  have hT := Tb_ge n p
  unfold cB
  have h1 : 2 * (18 * Tb n p) + 1 ≤ 37 * Tb n p := by omega
  calc 4 * (2 * (18 * Tb n p) + 1) ^ 2 ≤ 4 * (37 * Tb n p) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
    _ = 5476 * Tb n p ^ 2 := by ring
    _ ≤ 2 ^ 13 * Tb n p ^ 2 := Nat.mul_le_mul_right _ (by norm_num)

set_option maxHeartbeats 4000000 in
/-- **The time to generate the written gate list**: at most `2⁷¹ N³ T⁴ + 2²³⁸ N² T¹⁷` for every admissible input
matrix, in the cost model of `Gen.Basic`. -/
theorem genBits_cost_le (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin) :
    (genBits n p Uin).cost ≤ 2 ^ 71 * ((2 ^ n) ^ 3 * Tb n p ^ 4) + 2 ^ 238 * ((2 ^ n) ^ 2 * Tb n p ^ 17) := by
  have hsm : smallE.map (AE.eval [n, p, J n]) = sms n p := rfl
  have hT0 := Tb_ge n p
  have hN := one_le_N n
  have hT := one_le_T n p
  simp only [genBits, cost_bind, genR_val, st1C_val, evalLC_val, hsm, radsC_val, anC_val, addN_val,
    lenC_val, clogC_val, sms_get2, sms_get3, sms_get10, addN_cost]
  -- the sizes
  set G := (AddrM.oracleCircR n p Uin).gates.length with hGd
  set A := K₁ n p + KW n p + addrW (J n) (2 ^ n) (Bin.PrmB.cRTop n p) with hAd
  have hAw : A = Bin.PrmB.width n p := rfl
  have hG := GateX.oracleCircR_gates_le hA
  have hnp : n + p + 1 ≤ Tb n p := by unfold Tb; omega
  have hG' : G ≤ 2 ^ 51 * ((2 ^ n) ^ 3 * Tb n p ^ 2) + 2 ^ 218 * ((2 ^ n) ^ 2 * Tb n p ^ 13) := by
    have a1 : (n + p + 1) ^ 2 ≤ Tb n p ^ 2 := Nat.pow_le_pow_left hnp 2
    have a2 : (n + p + 1) ^ 13 ≤ Tb n p ^ 13 := Nat.pow_le_pow_left hnp 13
    have b1 : (n + p + 1) ^ 2 * (2 ^ n) ^ 3 ≤ (2 ^ n) ^ 3 * Tb n p ^ 2 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ a1
    have b2 : (n + p + 1) ^ 13 * (2 ^ n) ^ 2 ≤ (2 ^ n) ^ 2 * Tb n p ^ 13 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ a2
    omega
  have hWA : A ≤ 26244 * Tb n p ^ 4 := by
    have h1 := GateX.width_le n p
    have h2 := U_le9 n p
    have h3 : GateX.U n p ^ 4 ≤ (9 * Tb n p) ^ 4 := Nat.pow_le_pow_left h2 4
    rw [hAw]
    calc Bin.PrmB.width n p ≤ 4 * GateX.U n p ^ 4 := h1
      _ ≤ 4 * (9 * Tb n p) ^ 4 := Nat.mul_le_mul_left _ h3
      _ = 26244 * Tb n p ^ 4 := by ring
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have hpT : ∀ {x : ℕ} (c b : ℕ), x ≤ c * Tb n p ^ b → PB (2 ^ n) (Tb n p) c 0 b x := fun c b h => by
    unfold PB; simpa using h
  have pG : PB (2 ^ n) (Tb n p) _ _ _ G :=
    pb_le (pb_add hN hT (show PB (2 ^ n) (Tb n p) (2 ^ 51) 3 2 (2 ^ 51 * ((2 ^ n) ^ 3 * Tb n p ^ 2)) from le_rfl)
      (show PB (2 ^ n) (Tb n p) (2 ^ 218) 2 13 (2 ^ 218 * ((2 ^ n) ^ 2 * Tb n p ^ 13)) from le_rfl)) hG'
  have pA : PB (2 ^ n) (Tb n p) 26244 0 4 A := hpT _ _ hWA
  have hAG : A + G + 1 ≤ 2 ^ (17 * Tb n p) := by
    have := pb_le_pow2 n p (pb_conv hN hT (pb_add hN hT (pb_add hN hT pA pG) (c 1))
      (c' := 2 ^ 219) (a' := 3) (b' := 13) (by norm_num) (by norm_num) (by norm_num))
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 219 ≤ Tb n p)))
    simpa using this
  have hcl : Nat.clog 2 (A + G + 1) ≤ 17 * Tb n p := Nat.clog_le_of_le_pow hAG
  set v := 3 + Nat.clog 2 (A + G + 1) with hvd
  have hvw : v = SerialEval.width n p Uin := rfl
  have hv18 : v + 1 ≤ 18 * Tb n p := by omega
  have hv3 : 2 < 2 ^ v := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- the parts
  have k1 := genR_cost_sep n p Uin hA
  have k2 := st1_cost n p
  have k3 := small_cost n p
  have k4 := rads_cost n p
  have k5 := p1_c5 n p
  have hZ18 : ∀ {x : ℕ}, x ≤ 2 ^ (17 * Tb n p) → x < 2 ^ (18 * Tb n p) := fun hx =>
    lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hK1 : K₁ n p ≤ 2 ^ (17 * Tb n p) := by omega
  have hKW : KW n p ≤ 2 ^ (17 * Tb n p) := by omega
  have hK1W : K₁ n p + KW n p ≤ 2 ^ (17 * Tb n p) := by omega
  have haw : addrW (J n) (2 ^ n) (Bin.PrmB.cRTop n p) ≤ 2 ^ (17 * Tb n p) := by omega
  have hA17 : A ≤ 2 ^ (17 * Tb n p) := by omega
  have hG17 : G ≤ 2 ^ (17 * Tb n p) := by omega
  have hAG17 : A + G ≤ 2 ^ (17 * Tb n p) := by omega
  have h1' : (1 : ℕ) ≤ 2 ^ (17 * Tb n p) := Nat.one_le_two_pow
  have h3' : (3 : ℕ) ≤ 2 ^ (17 * Tb n p) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ 17 * Tb n p))
  have hcl17 : Nat.clog 2 (A + G + 1) ≤ 2 ^ (17 * Tb n p) := hcl.trans Nat.lt_two_pow_self.le
  have q1 := cN_le_cB (hZ18 hK1) (hZ18 hKW)
  have q2 := cN_le_cB (hZ18 hK1W) (hZ18 haw)
  have q3 := cN_le_cB (hZ18 hA17) (hZ18 hG17)
  have q4 := cN_le_cB (hZ18 hAG17) (hZ18 h1')
  have q5 := cN_le_cB (hZ18 h3') (hZ18 hcl17)
  have k6 := lenC_cost_le (l := (AddrM.oracleCircR n p Uin).gates) (hZ18 hG17)
  have k7 := clogC_cost_le (Z := 18 * Tb n p) (v := A + G + 1) (by omega) (hZ18 hAG)
  have k8 := GenWrite.pwsC_cost v 1 (18 * Tb n p) (by
    rw [mul_one]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  have k9 := GenWrite.emitH_cost (pws_ok v) (AddrM.oracleCircR n p Uin).gates
    (by rw [hvw]; exact SerialEval.reads_fit hA)
  rw [← hGd] at k6 k9
  have hcB := cB18_le n p
  -- collect
  have hcg := cg_le n p
  have hog := og_le n p
  have hcBZr := cBZr_le n p
  have hZr : Zr n p ≤ 14016 * Tb n p ^ 4 := by
    have : 1 ≤ Tb n p ^ 4 := Nat.one_le_pow _ _ (by omega)
    unfold Zr; omega
  have hv2 : (v + 1) ^ 2 ≤ 324 * Tb n p ^ 2 := by
    calc (v + 1) ^ 2 ≤ (18 * Tb n p) ^ 2 := Nat.pow_le_pow_left hv18 2
      _ = 324 * Tb n p ^ 2 := by ring
  have pv : PB (2 ^ n) (Tb n p) 18 0 1 v := pb_T (by omega)
  have pcB : PB (2 ^ n) (Tb n p) (2 ^ 13) 0 2 (cB (18 * Tb n p)) := hpT _ _ hcB
  have pE : PB (2 ^ n) (Tb n p) _ _ _ (1024 * (v + 1) ^ 2 + 1185) :=
    pb_add hN hT (pb_mul (c 1024) (hpT 324 2 hv2)) (c 1185)
  have sG : SepB (2 ^ n) (Tb n p) (2 ^ 51) 2 (2 ^ 218) 13 G := by
    unfold SepB; omega
  have S1 : SepB (2 ^ n) (Tb n p) (2 ^ 67) 4 (2 ^ 121) 17
      (2 ^ 67 * ((2 ^ n) ^ 3 * Tb n p ^ 4) + 2 ^ 121 * ((2 ^ n) ^ 2 * Tb n p ^ 17)) := le_rfl
  have P2 := pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (hpT (2 ^ 10) 9 le_rfl)
    (pb_mul (c 341) (hpT _ _ hog)))
    (pb_add hN hT (pb_mul (hpT (2 ^ 17) 2 le_rfl) (hpT _ _ hcg)) (pb_mul (hpT 1458 3 le_rfl) (hpT _ _ hcBZr))))
    (pb_mul (pb_add hN hT (pb_mul (c 3) (hpT _ _ hZr)) (c 7)) (hpT _ _ hcBZr)))
    (pb_mul (c 5) pcB)
  have P3 := pb_add hN hT (pb_mul (pb_add hN hT (pb_mul (c 3) (pb_T (c := 18) le_rfl)) (c 2)) pcB)
    (pb_mul pv pcB)
  have S := sb_add hT (sb_add hT (sb_add hT (sb_add hT S1 (sb_sq hN P2 (by norm_num)))
    (sb_mulT sG pcB)) (sb_sq hN P3 (by norm_num))) (sb_mulT sG pE)
  refine le_trans ?_ (sb_fin hT S (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  generalize cB (18 * Tb n p) = B at *
  omega

/-- A separated bound at exponents `T⁴` and `T¹⁷` is `O(N³ (n + 1)⁴)` at fixed `p`. -/
theorem sep_fixed (c₁ c₂ : ℕ) :
    c₁ * ((2 ^ n) ^ 3 * Tb n p ^ 4) + c₂ * ((2 ^ n) ^ 2 * Tb n p ^ 17) ≤
      (c₁ * (2000 * (p + 1)) ^ 4 + 2 * c₂ * 13 ^ 13 * (2000 * (p + 1)) ^ 17) * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by
  have hT : Tb n p ≤ 2000 * (p + 1) * (n + 1) := by unfold Tb; nlinarith
  have h4 : Tb n p ^ 4 ≤ (2000 * (p + 1)) ^ 4 * (n + 1) ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hT 4
  have h17 : Tb n p ^ 17 ≤ (2000 * (p + 1)) ^ 17 * (n + 1) ^ 17 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hT 17
  have h13 := pow13_le (n + 1)
  have hq : (2 ^ n) ^ 2 * (n + 1) ^ 17 ≤ 2 * 13 ^ 13 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by
    calc (2 ^ n) ^ 2 * (n + 1) ^ 17 = (2 ^ n) ^ 2 * (n + 1) ^ 4 * (n + 1) ^ 13 := by ring
      _ ≤ (2 ^ n) ^ 2 * (n + 1) ^ 4 * (13 ^ 13 * 2 ^ (n + 1)) := Nat.mul_le_mul_left _ h13
      _ = 2 * 13 ^ 13 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by rw [pow_succ]; ring
  calc c₁ * ((2 ^ n) ^ 3 * Tb n p ^ 4) + c₂ * ((2 ^ n) ^ 2 * Tb n p ^ 17)
      ≤ c₁ * ((2 ^ n) ^ 3 * ((2000 * (p + 1)) ^ 4 * (n + 1) ^ 4)) +
          c₂ * ((2 ^ n) ^ 2 * ((2000 * (p + 1)) ^ 17 * (n + 1) ^ 17)) := by gcongr
    _ = c₁ * (2000 * (p + 1)) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) +
          c₂ * (2000 * (p + 1)) ^ 17 * ((2 ^ n) ^ 2 * (n + 1) ^ 17) := by ring
    _ ≤ c₁ * (2000 * (p + 1)) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) +
          c₂ * (2000 * (p + 1)) ^ 17 * (2 * 13 ^ 13 * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) := by gcongr
    _ = (c₁ * (2000 * (p + 1)) ^ 4 + 2 * c₂ * 13 ^ 13 * (2000 * (p + 1)) ^ 17) *
          ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by ring

/-- **The time to generate the written gate list at fixed accuracy**: for each `p` there is a constant `C` with
`cost (genBits n p U_in) ≤ C N³ (n + 1)⁴` for every `n` and every admissible input matrix, in the cost model of
`Gen.Basic`. -/
theorem genBits_cost_fixed (p : ℕ) : ∃ C : ℕ, ∀ (n : ℕ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
    AddrP.Adm n p Uin → (genBits n p Uin).cost ≤ C * ((2 ^ n) ^ 3 * (n + 1) ^ 4) :=
  ⟨2 ^ 71 * (2000 * (p + 1)) ^ 4 + 2 * 2 ^ 238 * 13 ^ 13 * (2000 * (p + 1)) ^ 17,
    fun n Uin hA => (genBits_cost_le n p Uin hA).trans (sep_fixed n p _ _)⟩

/-- **Generation, then evaluation**: evaluating the generated bits at an address in the indexed bit-cost model of
`BitEval` returns the refined oracle bit. -/
theorem genBits_eval (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin)
    (a : Fin (Bin.PrmB.width n p) → ZMod 2) :
    (BitEval.evalBits (SerialEval.width n p Uin) (AddrM.oracleCircR n p Uin).gates.length (List.ofFn a)
      (genBits n p Uin).val).val = Bin.PrmB.oracleBit n p Uin a := by
  rw [genBits_val]
  exact BitEval.refined_val hA a

end PrmC

end Gen

end LinearQuerySynthesis
