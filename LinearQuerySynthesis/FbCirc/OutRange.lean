/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.OracleVal

/-!
# The ranges of the output block and of the transition blocks

* `MO_out`: with the variables bounded (`2^{A_w}` for decoded numbers and destination words, `1` for
  the comparison and bit words, `3·4^{A_w}` for the words of the transitions, …), every expression of
  the output block has static bound `2^{6A_w + K₁ + 9}`.
* `OutIn.bounds`: at the inputs of the output block, its words obey these bounds — on **every**
  address (the words of the transitions are non-negative, so the bit words are bits).
* `blocks_allIn`: along `ChainOK`, every expression of the transition blocks is in range.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

theorem MO_eqW {B : ℕ → ℕ} {W : ℕ} {x y : WExp} {Nx Ny : ℕ} (hx : MO B W x Nx) (hy : MO B W y Ny)
    (h : (1 + (Nx + Ny)) * (1 + (Ny + Nx)) < 2 ^ (W - 1)) :
    MO B W (eqW W x y) ((1 + (Nx + Ny)) * (1 + (Ny + Nx))) := by
  have h1 : 1 + (Nx + Ny) ≤ (1 + (Nx + Ny)) * (1 + (Ny + Nx)) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 1 + (Ny + Nx) ≤ (1 + (Nx + Ny)) * (1 + (Ny + Nx)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold eqW geZ
  exact MO.mul' (MO.add' (MO.cst' (N := 1) (by simp) (by omega))
      (MO.sar' (MO.sub' hx hy (by omega)) _) (by omega))
    (MO.add' (MO.cst' (N := 1) (by simp) (by omega)) (MO.sar' (MO.sub' hy hx (by omega)) _)
      (by omega)) h

/-- The variable bounds of the output block. -/
structure OutB (W E1 oO : ℕ) (bpos : ℕ → ℕ) (B : ℕ → ℕ) : Prop where
  t1 : B (dT1 n p) ≤ 2 ^ Aw n p
  t2 : B (dT2 n p) ≤ 2 ^ Aw n p
  v : B (dV n p) ≤ 1
  rho : ∀ c < J n, B (dL n p c 4) ≤ 2 ^ Aw n p
  dst : ∀ c < J n, ∀ r < dimL n (c + 1), B (dP n p W E1 bpos c r) ≤ 2 ^ Aw n p
  e6 : B oO ≤ 1
  e7 : B (oO + 1) ≤ 1
  w : ∀ c < J n, B (oO + 2 + c) ≤ 3 * (2 ^ Aw n p) ^ 2
  om : B (oO + 2 + J n) ≤ 3 * (2 ^ Aw n p) ^ 3
  bit : ∀ m < K₁ n p, B (oO + 3 + J n + m) ≤ 1
  ps : B (oO + 3 + J n + K₁ n p) ≤ K₁ n p
  msk : ∀ m < K₁ n p, B m ≤ 1

/-- **The static bounds of the output block.** -/
theorem MO_out {W E1 oO : ℕ} {bpos : ℕ → ℕ} {B : ℕ → ℕ} (hWo : 6 * Aw n p + K₁ n p + 9 < W - 1)
    (hB : OutB n p W E1 oO bpos B) {u : ℕ} (hu : u < nOut n p) :
    MO B W (outE n p W E1 oO bpos u) (2 ^ (6 * Aw n p + K₁ n p + 9)) := by
  have _ := hu  -- not needed by this proof; kept in the statement
  set T := 2 ^ Aw n p with hT
  set Z := 2 ^ (6 * Aw n p + K₁ n p + 9) with hZ
  have hZS : Z < 2 ^ (W - 1) := Nat.pow_lt_pow_right (by norm_num) hWo
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hJ8 : 8 * (J n + 1) < T := J8_lt n p
  have p23 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by norm_num)
  have p12 : T ≤ T ^ 2 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 2 := Nat.pow_le_pow_right hT1 (by norm_num)
  have p24 : T ^ 2 ≤ T ^ 4 := Nat.pow_le_pow_right hT1 (by norm_num)
  have p34 : T ^ 3 ≤ T ^ 4 := Nat.pow_le_pow_right hT1 (by norm_num)
  have p46 : T ^ 4 ≤ T ^ 6 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hT6 : 256 * T ^ 6 ≤ Z := by
    have : 256 * T ^ 6 = 2 ^ (6 * Aw n p + 8) := by
      rw [hT, ← pow_mul, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]; ring_nf
    rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK : 4 * K₁ n p ≤ Z := by
    have h1 : K₁ n p < 2 ^ K₁ n p := Nat.lt_two_pow_self
    have h2 : 4 * 2 ^ K₁ n p = 2 ^ (K₁ n p + 2) := by rw [pow_add]; ring
    have h3 : 2 ^ (K₁ n p + 2) ≤ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hS : ∀ {N : ℕ}, N ≤ Z → N < 2 ^ (W - 1) := fun h => lt_of_le_of_lt h hZS
  have hq : (1 + (T + T)) * (1 + (T + T)) ≤ 9 * T ^ 2 := by nlinarith
  have hq' : 9 * T ^ 2 ≤ Z := by omega
  have hvT : ∀ {v : ℕ}, B v ≤ T → MO B W (var v) T := fun h => MO.var' h (hS (by omega))
  have hcT : ∀ {c : ℤ}, c.natAbs ≤ T → MO B W (cst c) T := fun h => MO.cst' h (hS (by omega))
  have heq : ∀ {x y : WExp}, MO B W x T → MO B W y T → MO B W (eqW W x y) (9 * T ^ 2) :=
    fun hx hy => MO.mono (MO_eqW hx hy (hS (by omega))) hq
  unfold outE
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact MO.mono (heq (hvT hB.t2) (hcT (by simp; omega))) (by omega)
  · exact MO.mono (heq (hvT hB.t2) (hcT (by simp; omega))) (by omega)
  · -- the word of transition `c`
    have hc : u - 2 < J n := by omega
    have hd : dimL n (u - 2 + 1) ≤ T := (dimL_le_top n (c := u - 2 + 1) hc).trans (top_le_T n p)
    have hρ := hB.rho _ hc
    have hdst := hB.dst _ hc
    have e3 : T * (9 * T ^ 2) = 9 * T ^ 3 := by ring
    have e4 : T * (9 * T ^ 3) = 9 * T ^ 4 := by ring
    have h6 : MO B W (w6E n p W E1 bpos (u - 2)) (9 * T ^ 4) := by
      unfold w6E
      refine MO.mono (MO.sumE_range (N := T * (9 * T ^ 2)) (fun r hr => MO.mul'
        (hcT (by simp; omega)) (heq (hvT (hdst r hr)) (hvT hρ)) (hS (by omega))) ?_) ?_
      · have := Nat.mul_le_mul_right (T * (9 * T ^ 2)) hd; rw [e3] at this ⊢; omega
      · have := Nat.mul_le_mul_right (T * (9 * T ^ 2)) hd; rw [e3] at this ⊢; omega
    have h7 : MO B W (w7E n p W E1 bpos (u - 2)) (9 * T ^ 4) := by
      unfold w7E
      have e3' : 9 * T ^ 2 * T = 9 * T ^ 3 := by ring
      refine MO.mono (MO.sumE_range (N := 9 * T ^ 2 * T) (fun r hr => MO.mul'
        (heq (hcT (by simp; omega)) (hvT hρ)) (hvT (hdst r hr)) (hS (by omega))) ?_) ?_
      · have := Nat.mul_le_mul_right (9 * T ^ 2 * T) hd; rw [e3'] at this ⊢; omega
      · have := Nat.mul_le_mul_right (9 * T ^ 2 * T) hd; rw [e3'] at this ⊢; omega
    have hA := MO.mul' (MO.var' (N := 1) hB.e6 (hS (by omega))) h6 (hS (by omega))
    have hBt := MO.mul' (MO.var' (N := 1) hB.e7 (hS (by omega))) h7 (hS (by omega))
    have hg : MO B W (geZ W (sub (var (dL n p (u - 2) 4)) (cst (dimL n (u - 2 + 1) : ℤ))))
        (3 * T) := by
      unfold geZ
      exact MO.mono (MO.add' (MO.cst' (N := 1) (by simp) (hS (by omega)))
        (MO.sar' (MO.sub' (hvT hρ) (hcT (by simp; omega)) (hS (by omega))) _) (hS (by omega)))
        (by omega)
    have e2 : 3 * T * T = 3 * T ^ 2 := by ring
    have e44 : 9 * T ^ 2 * (21 * T ^ 4) = 189 * T ^ 6 := by ring
    have hC := MO.mul' hg (hvT hρ) (hS (by omega))
    have hsum := MO.add' (MO.add' hA hBt (hS (by omega))) hC (hS (by omega))
    have hsum' : MO B W _ (21 * T ^ 4) := MO.mono hsum (by omega)
    have hlev := heq (hvT hB.t1) (hcT (c := ((u - 2 + 1 : ℕ) : ℤ)) (by simp; omega))
    exact MO.mono (MO.mul' hlev hsum' (hS (by omega))) (by omega)
  · -- `ω`
    have hJT : J n ≤ T := by omega
    have e3 : T * (3 * T ^ 2) = 3 * T ^ 3 := by ring
    have hJ3 : J n * (3 * T ^ 2) ≤ 3 * T ^ 3 := by
      rw [← e3]; exact Nat.mul_le_mul_right _ hJT
    have p36 : T ^ 3 ≤ T ^ 6 := Nat.pow_le_pow_right hT1 (by norm_num)
    refine MO.mono (MO.sumE_range (B := B) (W := W) (n := J n) (N := 3 * T ^ 2)
      (f := fun c => var (oO + 2 + c)) (fun c hc => MO.var' (hB.w c hc) (hS (by omega)))
      (hS (by omega))) (by omega)
  · -- a bit of `ω`
    have p36 : T ^ 3 ≤ T ^ 6 := Nat.pow_le_pow_right hT1 (by norm_num)
    have hom : B (oO + 2 + J n) ≤ 3 * T ^ 3 := hB.om
    have hv : MO B W (var (oO + 2 + J n)) (3 * T ^ 3) := MO.var' hom (hS (by omega))
    refine MO.mono (MO.sub' (MO.sar' hv _) (MO.mul' (MO.cst' (N := 2) (c := 2) (by simp)
      (hS (by omega))) (MO.sar' hv _) (hS (by omega))) (hS (by omega))) (by omega)
  · -- the masked sum
    refine MO.mono (MO.sumE_range (B := B) (W := W) (n := K₁ n p) (N := 1 * 1)
      (f := fun m => mul (var (oO + 3 + J n + m)) (var m))
      (fun m hm => MO.mul' (MO.var' (hB.bit m hm) (hS (by omega)))
        (MO.var' (hB.msk m hm) (hS (by omega))) (hS (by omega))) (hS (by omega))) (by omega)
  · -- the output
    have hv : MO B W (var (oO + 3 + J n + K₁ n p)) (K₁ n p) := MO.var' hB.ps (hS (by omega))
    refine MO.mono (MO.mul' (MO.var' (N := 1) hB.v (hS (by omega))) (MO.sub' hv
      (MO.mul' (MO.cst' (N := 2) (c := 2) (by simp) (hS (by omega))) (MO.sar' hv _) (hS (by omega)))
      (hS (by omega))) (hS (by omega))) (by omega)

variable {n p}

namespace OutIn

variable {W E1 oO : ℕ} {bpos : ℕ → ℕ} {G : ℕ → ℤ} {b : ℕ → ℕ}
  (O : OutIn n p W E1 oO bpos G b)
include O

theorem W6v_bd {c : ℕ} (hc : c < J n) (ρ : ℤ) :
    0 ≤ W6v n p G W E1 bpos c ρ ∧ W6v n p G W E1 bpos c ρ ≤ dimL n (c + 1) * dimL n (c + 1) := by
  have _ := hc  -- not needed by this proof; kept in the statement
  unfold W6v
  constructor
  · exact Finset.sum_nonneg fun r _ => by split_ifs <;> positivity
  · calc _ ≤ ∑ _r ∈ Finset.range (dimL n (c + 1)), ((dimL n (c + 1) : ℕ) : ℤ) :=
          Finset.sum_le_sum fun r hr => by
            have := Finset.mem_range.1 hr
            split_ifs <;> omega
      _ = _ := by simp

theorem W7v_bd {c : ℕ} (hc : c < J n) (ρ : ℤ) :
    0 ≤ W7v n p G W E1 bpos c ρ ∧ W7v n p G W E1 bpos c ρ ≤ dimL n (c + 1) * dimL n (c + 1) := by
  unfold W7v
  constructor
  · exact Finset.sum_nonneg fun r hr => by
      have := O.dst c hc r (Finset.mem_range.1 hr)
      split_ifs <;> omega
  · calc _ ≤ ∑ _r ∈ Finset.range (dimL n (c + 1)), ((dimL n (c + 1) : ℕ) : ℤ) :=
          Finset.sum_le_sum fun r hr => by
            have := O.dst c hc r (Finset.mem_range.1 hr)
            split_ifs <;> omega
      _ = _ := by simp

omit O in
theorem ite01 (P : Prop) [Decidable P] : 0 ≤ (if P then (1 : ℤ) else 0) ∧ (if P then (1 : ℤ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

omit O in
theorem bd_combo {l e6 e7 bg W6 W7 ρ X Y : ℤ} (hl : 0 ≤ l ∧ l ≤ 1) (h6 : 0 ≤ e6 ∧ e6 ≤ 1)
    (h7 : 0 ≤ e7 ∧ e7 ≤ 1) (hbg : 0 ≤ bg ∧ bg ≤ 1) (hW6 : 0 ≤ W6 ∧ W6 ≤ X) (hW7 : 0 ≤ W7 ∧ W7 ≤ X)
    (hρ : 0 ≤ ρ ∧ ρ ≤ Y) :
    0 ≤ l * (e6 * W6 + e7 * W7 + bg * ρ) ∧ l * (e6 * W6 + e7 * W7 + bg * ρ) ≤ X + X + Y := by
  have a1 : 0 ≤ e6 * W6 := mul_nonneg h6.1 hW6.1
  have a2 : e6 * W6 ≤ X := by nlinarith
  have b1 : 0 ≤ e7 * W7 := mul_nonneg h7.1 hW7.1
  have b2 : e7 * W7 ≤ X := by nlinarith
  have c1 : 0 ≤ bg * ρ := mul_nonneg hbg.1 hρ.1
  have c2 : bg * ρ ≤ Y := by nlinarith
  have s0 : 0 ≤ e6 * W6 + e7 * W7 + bg * ρ := by linarith
  have s1 : e6 * W6 + e7 * W7 + bg * ρ ≤ X + X + Y := by linarith
  exact ⟨mul_nonneg hl.1 s0, by nlinarith⟩

/-- The words of the transitions are in `[0, 3·4^{A_w}]`. -/
theorem wd_bd {c : ℕ} (hc : c < J n) :
    0 ≤ G (oO + 2 + c) ∧ G (oO + 2 + c) ≤ 3 * ((2 ^ Aw n p : ℕ) : ℤ) ^ 2 := by
  have hd := (dimL_le_top n (c := c + 1) hc).trans (top_le_T n p)
  have hd' : ((dimL n (c + 1) : ℕ) : ℤ) ≤ ((2 ^ Aw n p : ℕ) : ℤ) := by exact_mod_cast hd
  have hρ := (O.rho_le hc).2
  have hρ' : ((rhoOf n p b c : ℕ) : ℤ) ≤ ((2 ^ Aw n p : ℕ) : ℤ) := by exact_mod_cast hρ.le
  obtain ⟨a0, a1⟩ := O.W6v_bd hc (rhoOf n p b c)
  obtain ⟨b0, b1⟩ := O.W7v_bd hc (rhoOf n p b c)
  have hdd : ((dimL n (c + 1) : ℕ) : ℤ) * dimL n (c + 1) ≤ ((2 ^ Aw n p : ℕ) : ℤ) ^ 2 := by
    rw [sq]; exact mul_le_mul hd' hd' (by positivity) (by positivity)
  have hT1 : (1 : ℤ) ≤ ((2 ^ Aw n p : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hTT : ((2 ^ Aw n p : ℕ) : ℤ) ≤ ((2 ^ Aw n p : ℕ) : ℤ) ^ 2 := by nlinarith
  rw [O.wd hc, O.e6, O.e7]
  have hρ0 : (0 : ℤ) ≤ (rhoOf n p b c : ℤ) := by positivity
  obtain ⟨h0, h1⟩ := bd_combo (ite01 (tauOf n p b / 8 = c + 1)) (ite01 (tauOf n p b % 8 = 6))
    (ite01 (tauOf n p b % 8 = 7)) (ite01 (dimL n (c + 1) ≤ rhoOf n p b c)) ⟨a0, a1.trans hdd⟩
    ⟨b0, b1.trans hdd⟩ ⟨hρ0, hρ'⟩
  exact ⟨h0, by linarith⟩

theorem om_bd : 0 ≤ G (oO + 2 + J n) ∧ G (oO + 2 + J n) ≤ 3 * ((2 ^ Aw n p : ℕ) : ℤ) ^ 3 := by
  rw [O.om]
  have hJ : ((J n : ℕ) : ℤ) ≤ ((2 ^ Aw n p : ℕ) : ℤ) := by
    have := J8_lt n p; exact_mod_cast (by omega : J n ≤ 2 ^ Aw n p)
  constructor
  · exact Finset.sum_nonneg fun c hc => (O.wd_bd (Finset.mem_range.1 hc)).1
  · calc _ ≤ ∑ _c ∈ Finset.range (J n), 3 * ((2 ^ Aw n p : ℕ) : ℤ) ^ 2 :=
          Finset.sum_le_sum fun c hc => (O.wd_bd (Finset.mem_range.1 hc)).2
      _ = (J n : ℤ) * (3 * ((2 ^ Aw n p : ℕ) : ℤ) ^ 2) := by simp
      _ ≤ _ := by
          have : (0 : ℤ) ≤ 3 * ((2 ^ Aw n p : ℕ) : ℤ) ^ 2 := by positivity
          nlinarith

theorem bit_bd {m : ℕ} (hm : m < K₁ n p) :
    0 ≤ G (oO + 3 + J n + m) ∧ G (oO + 3 + J n + m) ≤ 1 := by
  obtain ⟨h0, -⟩ := O.om_bd
  obtain ⟨Ω, hΩ⟩ := Int.eq_ofNat_of_zero_le h0
  rw [O.bit hΩ hm]
  have := Nat.mod_lt (Ω / 2 ^ m) (show 0 < 2 by norm_num)
  constructor <;> omega

theorem ps_bd : 0 ≤ G (oO + 3 + J n + K₁ n p) ∧ G (oO + 3 + J n + K₁ n p) ≤ K₁ n p := by
  rw [O.ps]
  have hk : ∀ m ∈ Finset.range (K₁ n p), 0 ≤ G (oO + 3 + J n + m) * G m ∧
      G (oO + 3 + J n + m) * G m ≤ 1 := fun m hm => by
    have h1 := O.bit_bd (Finset.mem_range.1 hm)
    have h2 := O.msk m (Finset.mem_range.1 hm)
    constructor <;> nlinarith
  constructor
  · exact Finset.sum_nonneg fun m hm => (hk m hm).1
  · calc _ ≤ ∑ _m ∈ Finset.range (K₁ n p), (1 : ℤ) := Finset.sum_le_sum fun m hm => (hk m hm).2
      _ = _ := by simp

/-- **The variable bounds of the output block hold at its inputs.** -/
theorem outB : OutB n p W E1 oO bpos fun u => (G u).natAbs := by
  have hT : ∀ {v : ℕ}, Km n p ≤ v → v < widthX n p + nDec n p →
      (G v).natAbs ≤ 2 ^ Aw n p := fun h1 h2 => O.dec.bd h1 h2
  have hwX : widthX n p = Km n p + Aw n p := rfl
  have hdec : ∀ k, k < nDec n p → (G (widthX n p + k)).natAbs ≤ 2 ^ Aw n p := fun k hk =>
    hT (by omega) (by omega)
  have nat01 : ∀ {x : ℤ}, 0 ≤ x → x ≤ 1 → x.natAbs ≤ 1 := fun h0 h1 => by omega
  refine ⟨hdec 3 (by unfold nDec; omega), hdec 4 (by unfold nDec; omega), ?_, fun c hc => ?_,
    fun c hc r hr => ?_, ?_, ?_, fun c hc => ?_, ?_, fun m hm => ?_, ?_, fun m hm => ?_⟩
  · show (G (dV n p)).natAbs ≤ 1
    rw [O.dec.vld]; split_ifs <;> simp
  · have h1 : c * LW n p + 4 < J n * LW n p := by
      have : (c + 1) * LW n p ≤ J n * LW n p := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, one_mul] at this; unfold LW at this ⊢; omega
    have := hdec (7 + (c * LW n p + 4)) (by unfold nDec; omega)
    rwa [show widthX n p + (7 + (c * LW n p + 4)) = dL n p c 4 by unfold dL; omega] at this
  · have := O.dst c hc r hr
    have hd := (dimL_le_top n (c := c + 1) hc).trans (top_le_T n p)
    omega
  · show (G oO).natAbs ≤ 1
    rw [O.e6]; split_ifs <;> simp
  · show (G (oO + 1)).natAbs ≤ 1
    rw [O.e7]; split_ifs <;> simp
  · obtain ⟨h0, h1⟩ := O.wd_bd hc
    show (G (oO + 2 + c)).natAbs ≤ 3 * (2 ^ Aw n p) ^ 2
    have : ((3 * (2 ^ Aw n p) ^ 2 : ℕ) : ℤ) = 3 * ((2 ^ Aw n p : ℕ) : ℤ) ^ 2 := by push_cast; ring
    omega
  · obtain ⟨h0, h1⟩ := O.om_bd
    show (G (oO + 2 + J n)).natAbs ≤ 3 * (2 ^ Aw n p) ^ 3
    have : ((3 * (2 ^ Aw n p) ^ 3 : ℕ) : ℤ) = 3 * ((2 ^ Aw n p : ℕ) : ℤ) ^ 3 := by push_cast; ring
    omega
  · obtain ⟨h0, h1⟩ := O.bit_bd hm
    exact nat01 h0 h1
  · obtain ⟨h0, h1⟩ := O.ps_bd
    show (G (oO + 3 + J n + K₁ n p)).natAbs ≤ K₁ n p
    omega
  · obtain ⟨h0, h1⟩ := O.msk m hm
    exact nat01 h0 h1

/-- **The output block is in range** at its inputs, on every address. -/
theorem out_allIn (hWo : 6 * Aw n p + K₁ n p + 9 < W - 1) :
    ∀ ex ∈ Out n p W E1 oO bpos, ex.AllIn W G := by
  intro ex he
  obtain ⟨u, rfl⟩ := List.mem_ofFn.1 he
  exact allIn_of_MO (MO_out n p hWo O.outB u.2)

end OutIn

/-! ### The transition blocks -/

/-- **Along the chain, every expression of the transition blocks is in range.** -/
theorem blocks_allIn {W E1 : ℕ} (zsrc : ℕ → ℕ → WExp) {zs : ℕ → Grid (M n p) (L n p)}
    {G : ℕ → ℤ} (hQ : ∀ i < J n, (trF n p W E1 i).QB < 2 ^ (W - 1))
    (hzv : ∀ i u, ∃ v, zsrc i u = var v) :
    ∀ c ≤ J n, ∀ (b : ℕ) (vsrc : ℕ → WExp) (Uq : Matrix (Fin (dimL n c)) (Fin (dimL n c)) QC),
      ChainOK n p W E1 zs G c b Uq → IsFix (blocks n p W E1 zsrc c b vsrc) G b →
      (∀ u, (∃ v, vsrc u = var v) ∨ ∃ k, vsrc u = cst k) →
      ∀ ex ∈ blocks n p W E1 zsrc c b vsrc, ex.AllIn W G := by
  intro c
  induction c with
  | zero => intro _ _ _ _ _ _ _ ex he; simp [blocks] at he
  | succ c ih =>
    intro hc b vsrc Uq hch hfix hv ex he
    obtain ⟨⟨U, e, S⟩, hch'⟩ := hch
    have hfix1 : IsFix ((trF n p W E1 c).tblock b (srcOf n p W E1 c vsrc zsrc)) G b := by
      unfold blocks at hfix; exact hfix.left
    have hfix2 : IsFix (blocks n p W E1 zsrc c (b + (trF n p W E1 c).o2)
        (fun u => var (b + (trF n p W E1 c).oF + u))) G (b + (trF n p W E1 c).o2) := by
      unfold blocks at hfix
      have := IsFix.right hfix
      rwa [FPar.tblock_length] at this
    obtain ⟨-, hin⟩ := (trF n p W E1 c).tblock_fix hfix1
    unfold blocks at he
    rw [List.mem_append] at he
    rcases he with h | h
    · refine (trF n p W E1 c).tblock_allIn S (hQ c (by omega)) (fun u hu => ?_) ex h
      have hr := S.input_in (hQ c (by omega)) hu
      rw [hin u hu] at hr
      have hsrc : (∃ v, srcOf n p W E1 c vsrc zsrc u = var v) ∨
          ∃ k, srcOf n p W E1 c vsrc zsrc u = cst k := by
        unfold srcOf
        split_ifs
        · exact hv u
        · exact Or.inl (hzv c _)
      rcases hsrc with ⟨v, hv'⟩ | ⟨k, hk'⟩
      · rw [hv'] at hr ⊢; exact hr
      · rw [hk'] at hr ⊢; exact hr
    · exact ih (by omega) _ _ _ hch' hfix2 (fun u => Or.inl ⟨_, rfl⟩) ex h

end Prm

end LinearQuerySynthesis
