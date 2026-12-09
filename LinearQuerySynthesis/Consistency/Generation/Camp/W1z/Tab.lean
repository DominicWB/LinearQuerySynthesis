import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.Vals
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.TabW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.SchedB
import LinearQuerySynthesis.Refined.GenCostV
import LinearQuerySynthesis.Refined.LinW

set_option autoImplicit false

/-!
**`wrLoopO_spec`**: the table writer `W1jB.wrLoop` over an array that is not zero: the cells below `len` get
`f`, the others keep their value (`wrLoop_spec` with the invariant "cells from the pointer on are as
before" instead of "zero").

**`tabSpec_of`**: `ParSpec → CoefSpec → TabSpec A`, where

* **`ParSpec`**: from the atoms in registers `20, …, 30`, the nine parameters `parL n p i` of the table
 (`f = modulus n`, `f.size`, `2^(f.size - 1)`, `L`, `m = fieldDeg n`, `e_*(L)`, `nZ = 1 + L m`,
 `s_{i+1} nZ`, `s_{i+2} nZ`) into registers `32, …, 40`, keeping the registers `< 32` and `41, …, 199`;
* **`CoefSpec`**: one program that, with the parameters in registers `32, …, 40` and `k < s_{i+2} nZ` in
 register `41`, leaves entry `k` of the table (`0` beyond its length) in register `42`, keeping the other
 registers below `200`, within `K (n + 1)^5 vA2^2`.

The table of level `i + 1` has `s_{i+2} nZ ≥ s_{i+1} nZ` entries, so writing `s_{i+2} nZ` cells overwrites it.
Every entry is below `2^{e_*(L)}` (`codeCoef_lt`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1z

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### The table writer over a non-zero array -/

theorem wrLoopO_spec (A jr v cnt : ℕ) (body : Prog) (len Zi D cE : ℕ) (f : ℕ → ℤ) (J : St → Prop)
    (hcj : cnt ≠ jr) (hA : A < 2 ^ Zi) (hjr : jr < 2 ^ Zi) (hv : v < 2 ^ Zi) (hcnt : cnt < 2 ^ Zi)
    (hlen : len < 2 ^ Zi) (hZ : 1 ≤ Zi) (hf : ∀ k < len, (f k).natAbs < 2 ^ D)
    (hJa : ∀ s i x, J s → J (s.setArr A i x)) (hJr : ∀ s x, J s → J (s.setReg jr x))
    (hbody : ∀ k < len, Triple (fun s => J s ∧ s.reg jr = k) body
      (fun s s' => J s' ∧ s'.reg jr = k ∧ s'.reg v = f k ∧ s'.arr A = s.arr A) cE) :
    Triple (fun s => J s ∧ s.reg cnt = len) (W1jB.wrLoop A jr v cnt body)
      (fun s s' => J s' ∧ ∀ i, s'.arr A i = if i < len then f i else s.arr A i)
      ((3 * Zi + 4) + len * (3 * cB Zi + cE + 10 * Zi + 2 * D + 8)) := by
  intro s ⟨hJ, hc⟩
  let I : ℕ → St → Prop := fun m t => m ≤ len ∧ J t ∧ t.reg jr = ((len - m : ℕ) : ℤ) ∧
    (∀ i < len - m, t.arr A i = f i) ∧ ∀ i, len - m ≤ i → t.arr A i = s.arr A i
  have hstep : ∀ m t, I (m + 1) t → I m ((W1jB.wrStep A jr v body).run t).val ∧
      ((W1jB.wrStep A jr v body).run t).cost ≤ cE + (2 * cB Zi + 10 * Zi + 2 * D + 8) := by
    intro m t ⟨hm, hJt, hjt, hlt, hge⟩
    have hk : len - (m + 1) < len := by omega
    obtain ⟨⟨hJ1, hj1, hv1, ha1⟩, hc1⟩ := hbody (len - (m + 1)) hk t ⟨hJt, hjt⟩
    set t1 := (body.run t).val with ht1
    set k := len - (m + 1) with hkdef
    have hkZ : k < 2 ^ Zi := by omega
    have hk1Z : k + 1 < 2 ^ Zi := by omega
    have hfk := hf k hk
    have htoN : (t1.reg jr).toNat = k := by rw [hj1]; simp
    set t2 := t1.setArr A k (f k) with ht2
    set t3 := t2.setReg jr ((k : ℤ) + 1) with ht3
    have hrun : ((W1jB.wrStep A jr v body).run t).val = t3 := by
      show (Prog.run (.ins (.op .add (.reg jr) (.reg jr) (.imm 1)))
        (Prog.run (.ins (.mov (.idx A jr) (.reg v))) t1).val).val = t3
      show ((t1.setArr A (t1.reg jr).toNat (t1.reg v)).setReg jr
        ((t1.setArr A (t1.reg jr).toNat (t1.reg v)).reg jr + 1)) = t3
      rw [htoN, hv1]
      show t2.setReg jr (t2.reg jr + 1) = t3
      have : t2.reg jr = t1.reg jr := rfl
      rw [this, hj1]
    have hcost : ((W1jB.wrStep A jr v body).run t).cost =
        (body.run t).cost + ((acc v (t1.reg v) + (acc jr (t1.reg jr) + (A.size +
          acc (t1.reg jr).toNat (t1.reg v)))) +
          (acc jr (t2.reg jr) + ((1 : ℤ).natAbs.size + 1) + cI (t2.reg jr) 1 +
            acc jr (t2.reg jr + 1))) := by
      show (body.run t).cost + ((acc v (t1.reg v) + (acc jr (t1.reg jr) + (A.size +
          acc (t1.reg jr).toNat (t1.reg v)))) +
          (acc jr ((t1.setArr A (t1.reg jr).toNat (t1.reg v)).reg jr) + ((1 : ℤ).natAbs.size + 1) +
            cI ((t1.setArr A (t1.reg jr).toNat (t1.reg v)).reg jr) 1 +
            acc jr ((t1.setArr A (t1.reg jr).toNat (t1.reg v)).reg jr + 1))) = _
      rw [htoN, hv1]
    have ht2j : t2.reg jr = (k : ℤ) := hj1
    refine ⟨?_, ?_⟩
    · rw [hrun]
      refine ⟨by omega, hJr _ _ (hJa _ _ _ hJ1), ?_, ?_, ?_⟩
      · show (Function.update t2.reg jr ((k : ℤ) + 1)) jr = _
        rw [Function.update_self]
        omega
      · intro i hi
        show (Function.update t1.arr A (Function.update (t1.arr A) k (f k))) A i = f i
        rw [Function.update_self, ha1]
        by_cases hik : i = k
        · subst hik; rw [Function.update_self]
        · rw [Function.update_of_ne hik]; exact hlt i (by omega)
      · intro i hi
        show (Function.update t1.arr A (Function.update (t1.arr A) k (f k))) A i = s.arr A i
        rw [Function.update_self, ha1, Function.update_of_ne (by omega)]
        exact hge i (by omega)
    · have e1 : acc v (t1.reg v) ≤ Zi + D + 1 := by rw [hv1]; exact acc_le hv hfk
      have e2 : acc jr (t1.reg jr) ≤ Zi + Zi + 1 := by rw [hj1]; exact acc_le hjr (by simpa using hkZ)
      have e3 : A.size ≤ Zi := W1jB.size_lt hA
      have e4 : acc (t1.reg jr).toNat (t1.reg v) ≤ Zi + D + 1 := by rw [htoN, hv1]; exact acc_le hkZ hfk
      have e5 : (1 : ℤ).natAbs.size + 1 = 2 := by decide
      have e6 : cI (t2.reg jr) 1 ≤ cB Zi := by
        rw [ht2j]
        exact cI_le_cB (by simpa using hkZ)
          (by simpa using (Nat.one_lt_two_pow_iff.2 (by omega) : 1 < 2 ^ Zi))
      have e7 : acc jr (t2.reg jr) ≤ Zi + Zi + 1 := by rw [ht2j]; exact acc_le hjr (by simpa using hkZ)
      have e8 : acc jr (t2.reg jr + 1) ≤ Zi + Zi + 1 := by
        rw [ht2j, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
        exact acc_le hjr (by rw [Int.natAbs_natCast]; exact hk1Z)
      have hc0 : (body.run t).cost ≤ cE := hc1
      have := hcost
      omega
  set s1 := s.setReg jr 0 with hs1
  have hs1c : s1.reg cnt = len := by
    show Function.update s.reg jr 0 cnt = _
    rw [Function.update_of_ne hcj, hc]
  have hI : I len s1 := by
    refine ⟨le_rfl, hJr _ _ hJ, ?_, ?_, ?_⟩
    · show Function.update s.reg jr 0 jr = _
      rw [Function.update_self]; simp
    · intro i hi; omega
    · intro i _; rfl
  have hit := iter_rule (W1jB.wrStep A jr v body).run (cN len 1)
    (cE + (2 * cB Zi + 10 * Zi + 2 * D + 8)) I hstep len s1 hI
  have hcnt' : (Arg.val s1 (.reg cnt)).toNat = len := by
    show (s1.reg cnt).toNat = len
    rw [hs1c]; simp
  have hrunv : ((W1jB.wrLoop A jr v cnt body).run s).val =
      (iter (W1jB.wrStep A jr v body).run (cN len 1) len s1).val := by
    show ((Prog.rep (.reg cnt) (W1jB.wrStep A jr v body)).run s1).val = _
    rw [run_rep_val, hcnt']
  have hrunc : ((W1jB.wrLoop A jr v cnt body).run s).cost =
      ((0 : ℤ).natAbs.size + 1 + acc jr 0) +
        (acc cnt (s1.reg cnt) + 1 + (iter (W1jB.wrStep A jr v body).run (cN len 1) len s1).cost) := by
    show ((0 : ℤ).natAbs.size + 1 + acc jr 0) +
      ((Prog.rep (.reg cnt) (W1jB.wrStep A jr v body)).run s1).cost = _
    rw [run_rep_cost, hcnt']
    rfl
  obtain ⟨⟨_, hJf, _, hltf, hgef⟩, hcf⟩ := hit
  refine ⟨?_, ?_⟩
  · rw [hrunv]
    refine ⟨hJf, fun i => ?_⟩
    split_ifs with hi
    · exact hltf i (by omega)
    · exact hgef i (by omega)
  · rw [hrunc, hs1c]
    have e1 : acc jr (0 : ℤ) ≤ Zi + 0 + 1 := acc_le (x := 0) (Z := 0) hjr (by norm_num)
    have e0 : (0 : ℤ).natAbs.size + 1 = 1 := by decide
    have e2 : acc cnt (len : ℤ) ≤ Zi + Zi + 1 := acc_le hcnt (by simpa using hlen)
    have e3 : cN len 1 ≤ cB Zi := cN_le_cB hlen (Nat.one_lt_two_pow_iff.2 (by omega))
    have e4 : len * (cN len 1 + (cE + (2 * cB Zi + 10 * Zi + 2 * D + 8))) ≤
        len * (3 * cB Zi + cE + 10 * Zi + 2 * D + 8) :=
      Nat.mul_le_mul le_rfl (by omega)
    generalize len * (cN len 1 + (cE + (2 * cB Zi + 10 * Zi + 2 * D + 8))) = Q at hcf e4
    generalize len * (3 * cB Zi + cE + 10 * Zi + 2 * D + 8) = R at e4 ⊢
    omega

/-! ### The parameters and the entries -/

/-- The entries per row. -/
def nZ (n p : ℕ) : ℕ := 1 + Prm.L n p * fieldDeg n

/-- **The nine parameters of the table of level `i`.** -/
def parL (n p i : ℕ) : ℕ → ℕ
  | 0 => modulus n
  | 1 => (modulus n).size
  | 2 => 2 ^ ((modulus n).size - 1)
  | 3 => Prm.L n p
  | 4 => fieldDeg n
  | 5 => estar (Prm.L n p)
  | 6 => nZ n p
  | 7 => Prm.s n (i + 1) * nZ n p
  | _ => Prm.s n (i + 2) * nZ n p

/-- **The parameters of the table into registers `32, …, 40`.** -/
def ParSpec : Prop :=
  ∃ (P : Prog) (K : ℕ), ∀ n p i : ℕ, i < Prm.J n →
    Triple (fun s => ∀ k < 11, s.reg (20 + k) = (((PrmC.aMr n p i).getD k 0 : ℕ) : ℤ)) P
      (fun s s' => (∀ j < 9, s'.reg (32 + j) = (parL n p i j : ℤ)) ∧
        (∀ r < 200, (r < 32 ∨ 41 ≤ r) → s'.reg r = s.reg r) ∧ s'.arr = s.arr ∧ s'.out = s.out)
      (K * W1jB.BdG n p)

/-- **One entry of the table into register `42`.** -/
def CoefSpec : Prop :=
  ∃ (P : Prog) (K : ℕ), ∀ n p i k : ℕ, i < Prm.J n → k < Prm.s n (i + 2) * nZ n p →
    Triple (fun s => (∀ j < 9, s.reg (32 + j) = (parL n p i j : ℤ)) ∧ s.reg 41 = k) P
      (fun s s' => s'.reg 42 = (((cfT n p i).getD k 0 : ℕ) : ℤ) ∧ (∀ r < 200, r ≠ 42 → s'.reg r = s.reg r) ∧
        s'.arr = s.arr ∧ s'.out = s.out)
      (K * ((n + 1) ^ 5 * vA2 n p ^ 2))

/-! ### Facts on the table -/

theorem cfT_len (n p i : ℕ) : (cfT n p i).length = Prm.s n (i + 1) * nZ n p := by
  simp only [cfT, GenS.FieldC.coefTabC, val_bind, mulN_val, PrmC.mapC_val0, List.length_map, List.length_range,
    nZ]

theorem cfT_lt (n p i k : ℕ) : (cfT n p i).getD k 0 < 2 ^ estar (Prm.L n p) := by
  by_cases hk : k < (cfT n p i).length
  · rw [cfT_len] at hk
    have hnZ : 0 < nZ n p := by unfold nZ; omega
    have hj : k / nZ n p < Prm.s n (i + 1) := by
      rw [Nat.div_lt_iff_lt_mul hnZ]; exact hk
    have ht : k % nZ n p < 1 + Prm.L n p * fieldDeg n := Nat.mod_lt _ hnZ
    have e : k = k / nZ n p * (1 + Prm.L n p * fieldDeg n) + k % nZ n p := by
      unfold nZ; exact (Nat.div_add_mod' k _).symm
    unfold cfT
    rw [e, GenS.FieldC.coefTabC_get (PrmC.one_le_L n p) hj ht]
    exact PrmC.codeCoef_lt _ _ _
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.two_pow_pos _

theorem itS_anti (n : ℕ) : ∀ a d, W1jB.itS n (a + d) ≤ W1jB.itS n a
  | _, 0 => le_rfl
  | a, d + 1 => by
    show scheduleNext^[a + d + 1] (2 ^ n) ≤ _
    rw [Function.iterate_succ_apply']
    exact (_root_.LinearQuerySynthesis.scheduleNext_le _).trans (itS_anti n a d)

theorem s_mono (n i : ℕ) : Prm.s n (i + 1) ≤ Prm.s n (i + 2) := by
  unfold Prm.s Prm.dim
  apply Nat.div_le_div_right
  have := itS_anti n (Prm.J n - (i + 2)) ((Prm.J n - (i + 1)) - (Prm.J n - (i + 2)))
  rw [Nat.add_sub_cancel' (by omega)] at this
  exact this


theorem nZ_le (n p : ℕ) : nZ n p ≤ 21 * (n + 1) * (n + p + 1) := by
  have h1 := Refined.RS.L_le_clog n p
  have h2 : Nat.clog 2 (n + 2) ≤ n + 2 := Nat.clog_le_of_le_pow (by
    have := Nat.lt_two_pow_self (n := n + 2); omega)
  have h3 : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  have h4 : Prm.L n p * fieldDeg n ≤ (p + n + 20) * (n + 1) := Nat.mul_le_mul (by omega) h3
  unfold nZ
  nlinarith


theorem lenB_le (n p i : ℕ) : Prm.s n (i + 2) * nZ n p ≤ 2 ^ n * (21 * (n + 1) * (n + p + 1)) :=
  Nat.mul_le_mul (_root_.LinearQuerySynthesis.Gen.AsmT.s_le_top n _) (nZ_le n p)

theorem lenB_lt (n p i a : ℕ) : Prm.s n (i + 2) * nZ n p < 2 ^ (a + 3 * vA2 n p + 8) := by
  have h1 := lenB_le n p i
  have h2 := _root_.LinearQuerySynthesis.IBC.W12f.clog_le_v n p
  have h3 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hmono : 2 ^ (n + n + Nat.clog 2 (n + p + 3) + 11) ≤ 2 ^ (a + 3 * vA2 n p + 8) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold vA2; omega)
  have e : 2 ^ (n + n + Nat.clog 2 (n + p + 3) + 11) =
      2 ^ n * (2 ^ n * 2 ^ Nat.clog 2 (n + p + 3) * 2 ^ 11) := by
    rw [pow_add, pow_add, pow_add]; ring
  have h6 : 21 * (n + 1) * (n + p + 1) < 2 ^ n * 2 ^ Nat.clog 2 (n + p + 3) * 2 ^ 11 := by
    have : (n + 1) * (n + p + 1) ≤ 2 ^ n * 2 ^ Nat.clog 2 (n + p + 3) := Nat.mul_le_mul h3 (by omega)
    have : 2 ^ 11 = 2048 := by norm_num
    nlinarith
  have h7 : 2 ^ n * (21 * (n + 1) * (n + p + 1)) <
      2 ^ n * (2 ^ n * 2 ^ Nat.clog 2 (n + p + 3) * 2 ^ 11) := Nat.mul_lt_mul_of_pos_left h6 (Nat.two_pow_pos _)
  omega

theorem estar_le_vA2 (n p : ℕ) : estar (Prm.L n p) + 1 ≤ vA2 n p + 10 := by
  have h1 := Refined.RS.estar_le_clog (Prm.L n p)
  have h2 := Refined.RS.L_le_clog n p
  have h3 : Nat.clog 2 (n + 2) ≤ n + 2 := Nat.clog_le_of_le_pow (by
    have := Nat.lt_two_pow_self (n := n + 2); omega)
  have h4 := _root_.LinearQuerySynthesis.IBC.W12f.clog_le_v n p
  have h5 : Nat.clog 2 (Prm.L n p + 1) ≤ Nat.clog 2 (n + p + 3) + 3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]; omega
  unfold vA2; omega

theorem vA2_le_BdG (n p : ℕ) : vA2 n p ≤ W1jB.BdG n p := by
  have h1 : 1 ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : vA2 n p ≤ vA2 n p ^ 2 := Nat.le_self_pow (by norm_num) _
  have := term3_le n p
  nlinarith

theorem term2_le (n p : ℕ) : 2 ^ n * (n + 1) ^ 6 * (n + p + 1) * vA2 n p ^ 2 ≤ W1jB.BdG n p := by
  have hv : 1 ≤ vA2 n p := by unfold vA2; omega
  have h1 : (n + 1) ^ 6 ≤ (n + 1) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : n + p + 1 ≤ (n + p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : vA2 n p ^ 2 ≤ vA2 n p ^ 6 := Nat.pow_le_pow_right hv (by norm_num)
  have h4 : 2 ^ n * (n + 1) ^ 6 * (n + p + 1) * vA2 n p ^ 2 ≤
      2 ^ n * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 6 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3
  unfold W1jB.BdG; omega

/-- The time of the table. -/
theorem tab_cost {cP cW KP KC a n p B lenB Zi D : ℕ} (hP : cP ≤ KP * B)
    (hZi : Zi = a + 3 * vA2 n p + 8) (hD : D = vA2 n p + 10)
    (hW : cW ≤ (3 * Zi + 4) + lenB * (3 * cB Zi + KC * ((n + 1) ^ 5 * vA2 n p ^ 2) + 10 * Zi + 2 * D + 8))
    (hlen : lenB ≤ 2 ^ n * (21 * (n + 1) * (n + p + 1))) (hB2 : 2 ^ n * (n + 1) ^ 6 * (n + p + 1) * vA2 n p ^ 2 ≤ B)
    (hBv : vA2 n p ≤ B) :
    cP + cW ≤ (KP + 21 * (6500 * (a + 1) ^ 2 + KC) + 37 * (a + 1)) * B := by
  have hv1 : 1 ≤ vA2 n p := by unfold vA2; omega
  generalize vA2 n p = v at hv1 hZi hD hW hB2 hBv
  subst hZi hD
  have hX1 : 1 ≤ (a + 1) * v := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hvX : v ≤ (a + 1) * v := Nat.le_mul_of_pos_left _ (by omega)
  have hZX : a + 3 * v + 8 ≤ 11 * ((a + 1) * v) := by nlinarith
  have hXB : (a + 1) * v ≤ (a + 1) * B := Nat.mul_le_mul_left _ hBv
  have hX2 : ((a + 1) * v) ^ 2 ≤ (a + 1) ^ 2 * ((n + 1) ^ 5 * v ^ 2) := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
  have hprod0 : (2 ^ n * (21 * (n + 1) * (n + p + 1))) * ((6500 * (a + 1) ^ 2 + KC) * ((n + 1) ^ 5 * v ^ 2)) =
      21 * (6500 * (a + 1) ^ 2 + KC) * (2 ^ n * (n + 1) ^ 6 * (n + p + 1) * v ^ 2) := by ring
  have hsplit : (6500 * (a + 1) ^ 2 + KC) * ((n + 1) ^ 5 * v ^ 2) =
      6500 * ((a + 1) ^ 2 * ((n + 1) ^ 5 * v ^ 2)) + KC * ((n + 1) ^ 5 * v ^ 2) := by ring
  have e : (KP + 21 * (6500 * (a + 1) ^ 2 + KC) + 37 * (a + 1)) * B =
      KP * B + 21 * (6500 * (a + 1) ^ 2 + KC) * B + 37 * ((a + 1) * B) := by ring
  have hB3 : 21 * (6500 * (a + 1) ^ 2 + KC) * (2 ^ n * (n + 1) ^ 6 * (n + p + 1) * v ^ 2) ≤
      21 * (6500 * (a + 1) ^ 2 + KC) * B := Nat.mul_le_mul_left _ hB2
  generalize (a + 1) * v = X at hX1 hvX hZX hXB hX2
  have hcB : cB (a + 3 * v + 8) ≤ 2116 * X ^ 2 := by
    unfold cB
    have h1 : 2 * (a + 3 * v + 8) + 1 ≤ 23 * X := by omega
    calc 4 * (2 * (a + 3 * v + 8) + 1) ^ 2 ≤ 4 * (23 * X) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = 2116 * X ^ 2 := by ring
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) _
  have hent : 3 * cB (a + 3 * v + 8) + KC * ((n + 1) ^ 5 * v ^ 2) + 10 * (a + 3 * v + 8) + 2 * (v + 10) + 8 ≤
      (6500 * (a + 1) ^ 2 + KC) * ((n + 1) ^ 5 * v ^ 2) := by
    rw [hsplit]; omega
  have hprod : lenB * (3 * cB (a + 3 * v + 8) + KC * ((n + 1) ^ 5 * v ^ 2) + 10 * (a + 3 * v + 8) +
      2 * (v + 10) + 8) ≤ 21 * (6500 * (a + 1) ^ 2 + KC) * B := by
    calc _ ≤ (2 ^ n * (21 * (n + 1) * (n + p + 1))) * ((6500 * (a + 1) ^ 2 + KC) * ((n + 1) ^ 5 * v ^ 2)) :=
          Nat.mul_le_mul hlen hent
      _ = _ := hprod0
      _ ≤ _ := hB3
  rw [e]
  omega

/-! ### The composition -/

/-- **The coefficient table from its parameters and one entry.** -/
theorem tabSpec_of (hP : ParSpec) (hC : CoefSpec) (A : ℕ) : TabSpec A := by
  obtain ⟨PP, KP, hP⟩ := hP
  obtain ⟨PC, KC, hC⟩ := hC
  refine ⟨.seq PP (W1jB.wrLoop A 41 42 40 PC), KP + 21 * (6500 * (A.size + 1) ^ 2 + KC) + 37 * (A.size + 1), ?_⟩
  intro n p i hi s ⟨hat, hV, hcase⟩
  obtain ⟨⟨p1, p2, p3, p4⟩, pc⟩ := hP n p i hi s hat
  set s1 := (PP.run s).val with hs1
  set lenB := Prm.s n (i + 2) * nZ n p with hlenB
  set Zi := A.size + 3 * vA2 n p + 8 with hZi
  set D := vA2 n p + 10 with hD
  -- the invariant of the loop
  let J : St → Prop := fun t => (∀ r < 200, r ≠ 41 → r ≠ 42 → t.reg r = s1.reg r) ∧
    (∀ B, B ≠ A → t.arr B = s1.arr B) ∧ t.out = s1.out
  have hJa : ∀ t j x, J t → J (t.setArr A j x) := by
    intro t j x ⟨h1, h2, h3⟩
    refine ⟨fun r hr h41 h42 => h1 r hr h41 h42, fun B hB => ?_, h3⟩
    show Function.update t.arr A (Function.update (t.arr A) j x) B = _
    rw [Function.update_of_ne hB]; exact h2 B hB
  have hJr : ∀ t x, J t → J (t.setReg 41 x) := by
    intro t x ⟨h1, h2, h3⟩
    refine ⟨fun r hr h41 h42 => ?_, h2, h3⟩
    show Function.update t.reg 41 x r = _
    rw [Function.update_of_ne h41]; exact h1 r hr h41 h42
  have hf : ∀ k < lenB, ((((cfT n p i).getD k 0 : ℕ) : ℤ)).natAbs < 2 ^ D := by
    intro k _
    rw [Int.natAbs_natCast]
    exact (cfT_lt n p i k).trans_le (Nat.pow_le_pow_right (by norm_num) (by have := estar_le_vA2 n p; omega))
  have hbody : ∀ k < lenB, Triple (fun t => J t ∧ t.reg 41 = k) PC
      (fun t t' => J t' ∧ t'.reg 41 = k ∧ t'.reg 42 = (((cfT n p i).getD k 0 : ℕ) : ℤ) ∧ t'.arr A = t.arr A)
      (KC * ((n + 1) ^ 5 * vA2 n p ^ 2)) := by
    intro k hk t ⟨⟨h1, h2, h3⟩, h41⟩
    have hpar : ∀ j < 9, t.reg (32 + j) = (parL n p i j : ℤ) := fun j hj => by
      rw [h1 _ (by omega) (by omega) (by omega), p1 j hj]
    obtain ⟨⟨c1, c2, c3, c4⟩, cc⟩ := hC n p i k hi hk t ⟨hpar, h41⟩
    refine ⟨⟨⟨fun r hr r41 r42 => by rw [c2 r hr r42, h1 r hr r41 r42], fun B hB => by rw [c3, h2 B hB],
      by rw [c4, h3]⟩, by rw [c2 41 (by omega) (by omega), h41], c1, by rw [c3]⟩, cc⟩
  have hZ8 : 256 ≤ 2 ^ Zi := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ Zi := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAZ : A < 2 ^ Zi := (Nat.lt_size_self A).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hW := wrLoopO_spec A 41 42 40 PC lenB Zi D (KC * ((n + 1) ^ 5 * vA2 n p ^ 2))
    (fun k => (((cfT n p i).getD k 0 : ℕ) : ℤ)) J (by omega) hAZ (by omega) (by omega) (by omega)
    (lenB_lt n p i A.size) (by omega) hf hJa hJr hbody
  have hJ1 : J s1 := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  have hc1 : s1.reg 40 = lenB := by rw [p1 8 (by omega)]; rfl
  obtain ⟨⟨⟨w1, w2, w3⟩, w4⟩, wc⟩ := hW s1 ⟨hJ1, hc1⟩
  rw [run_seq_cost, run_seq_val, ← hs1]
  refine ⟨⟨fun j => ?_, fun r h1 h2 => ?_, fun B hB => ?_, ?_⟩, ?_⟩
  · rw [w4 j]
    split_ifs with hj
    · rfl
    · have hl1 : (cfT n p i).length ≤ j := by
        rw [cfT_len]; have := s_mono n i
        have : Prm.s n (i + 1) * nZ n p ≤ lenB := Nat.mul_le_mul_right _ this
        omega
      rw [List.getD_eq_default _ _ hl1, hs1, p3]
      rcases hcase with hz | ⟨hJ, hE⟩
      · rw [hz j]; rfl
      · rw [hE j]
        have hl2 : (cfT n p (i + 1)).length ≤ j := by rw [cfT_len, show i + 1 + 1 = i + 2 from rfl]; omega
        rw [List.getD_eq_default _ _ hl2]
  · rw [w1 r (by omega) (by omega) (by omega), p2 r (by omega) (by omega)]
  · rw [w2 B hB, p3]
  · rw [w3, p4]
  · exact tab_cost pc rfl rfl wc (lenB_le n p i) (term2_le n p) (vA2_le_BdG n p)

/-- **The level loader from its five parts.** -/
theorem genLv_of_parts3 (hA : AtomSpec) (hR : RootSpec) (hP : ParSpec) (hC : CoefSpec) (hB : RootBd) :
    W1jB.GenLv :=
  genLv_of_parts2 hA hR (tabSpec_of hP hC) hB

end W1z

end IBC

end LinearQuerySynthesis

