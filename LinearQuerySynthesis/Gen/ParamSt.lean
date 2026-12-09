/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.ParamAE
import LinearQuerySynthesis.Gen.ParamBnd
import LinearQuerySynthesis.Gen.LenBound

/-!
# Counted generation: the static bounds of the parameters

The bounds of the atoms of every stage (`ca0`, `caR`, `caM`, `caE`, `caN`, `caV`), with `T = Tb n p = 2000 (n + p + 1)`:
`n`, `p`, `J` and the level are at most `T`; the prime is below `2^T`; the terminal dimension is below `256`; the
dimensions are at most `2^{2T}`; the numbers of register values at most `2^{T³}`; the word sizes at most `141 T⁴`;
the positions at most `2^{5T}`; the sum of the static bounds meets the bound of a sum.

* `atoms0`, `atomsR`, `atomsM`, `atomsE`, `atomsN`, `atomsV`: the atoms meet their bounds (`AtomsOK`).
* The static checks of every expression and list (`_wf`, `_mx`): well formed at degree `4`, coefficients at most
  `KA = 20000` (the word-size stage: at most `KE = 3 · 10⁷`). Closed by `decide`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm HelpT GenD AE AsmT

namespace PrmC

/-! ### Meeting a bound -/

section Meets

variable {T : ℕ}

theorem atomsOK_nil : AtomsOK T [] [] := fun _ => ⟨fun h => by simp [AE.nb] at h, fun h => by simp [AE.nb] at h⟩

theorem atomsOK_cons {v : ℕ} {x : SB} {as : List ℕ} {ca : List SB} (h : Meets T v x) (ht : AtomsOK T as ca) :
    AtomsOK T (v :: as) (x :: ca) := fun i => by
  cases i with
  | zero => exact h
  | succ i => exact ht i

theorem meets_T {v : ℕ} (h : v ≤ T) : Meets T v (1, 1, 1, 1) :=
  ⟨fun _ => by simpa using h, fun _ => by simpa using h.trans Nat.lt_two_pow_self.le⟩

theorem meets_exp {v c d : ℕ} (h : v ≤ 2 ^ (c * T ^ d)) : Meets T v (0, dInf, c, d) :=
  ⟨fun hd => by simp at hd, fun _ => h⟩

theorem meets_255 {v : ℕ} (h : v ≤ 255) : Meets T v (255, 0, 8, 0) :=
  ⟨fun _ => by simpa using h, fun _ => by simp; omega⟩

theorem meets_W {v : ℕ} (hT : 8 ≤ T) (h : v ≤ 141 * T ^ 4) : Meets T v (141, 4, 5, 1) := by
  refine ⟨fun _ => h, fun _ => ?_⟩
  have h1 : T ^ 4 ≤ 2 ^ (4 * T) := pow_le_two_pow T 4
  rw [pow_one]
  calc v ≤ 141 * T ^ 4 := h
    _ ≤ 2 ^ 8 * 2 ^ (4 * T) := Nat.mul_le_mul (by norm_num) h1
    _ = 2 ^ (8 + 4 * T) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (5 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The bound of a sum.** -/
theorem meets_sum (hT : 1 ≤ T) {m : ℕ} {f : ℕ → ℕ} {x y : SB} (hm : Meets T m y) (hf : ∀ i < m, Meets T (f i) x) :
    Meets T (∑ i ∈ Finset.range m, f i) (mulB y x) := by
  obtain ⟨m1, m2⟩ := hm
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · simp only [mulB] at hd ⊢
    have hm' := m1 (by omega)
    have hs : ∑ i ∈ Finset.range m, f i ≤ m * (x.1 * T ^ x.2.1) := by
      have := Finset.sum_le_card_nsmul (Finset.range m) f (x.1 * T ^ x.2.1)
        (fun i hi => (hf i (Finset.mem_range.1 hi)).1 (by omega))
      simpa using this
    calc ∑ i ∈ Finset.range m, f i ≤ m * (x.1 * T ^ x.2.1) := hs
      _ ≤ (y.1 * T ^ y.2.1) * (x.1 * T ^ x.2.1) := Nat.mul_le_mul_right _ hm'
      _ = y.1 * x.1 * T ^ (y.2.1 + x.2.1) := by rw [pow_add]; ring
  · simp only [mulB] at hd ⊢
    have hm' := m2 (lt_of_le_of_lt (le_max_left _ _) hd)
    have hs : ∑ i ∈ Finset.range m, f i ≤ m * 2 ^ (x.2.2.1 * T ^ x.2.2.2) := by
      have := Finset.sum_le_card_nsmul (Finset.range m) f (2 ^ (x.2.2.1 * T ^ x.2.2.2))
        (fun i hi => (hf i (Finset.mem_range.1 hi)).2 (lt_of_le_of_lt (le_max_right _ _) hd))
      simpa using this
    calc ∑ i ∈ Finset.range m, f i ≤ m * 2 ^ (x.2.2.1 * T ^ x.2.2.2) := hs
      _ ≤ 2 ^ (y.2.2.1 * T ^ y.2.2.2) * 2 ^ (x.2.2.1 * T ^ x.2.2.2) := Nat.mul_le_mul_right _ hm'
      _ = 2 ^ (y.2.2.1 * T ^ y.2.2.2 + x.2.2.1 * T ^ x.2.2.2) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
          rw [Nat.add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (tpow_mono hT (le_max_left _ _)))
            (Nat.mul_le_mul_left _ (tpow_mono hT (le_max_right _ _))))

end Meets

/-! ### The bounds of the atoms -/

section Atoms

variable (n p : ℕ)

theorem d0_lt : d₀ n < 256 := by
  show scheduleNext^[J n - 0] (2 ^ n) < 256
  rw [Nat.sub_zero]; exact Nat.find_spec (schedule_exists n)

theorem dimL_le' : ∀ k, dimL n k ≤ 255 + k * 2 ^ n
  | 0 => by have := d0_lt n; show d₀ n ≤ _; omega
  | k + 1 => by
    have ih := dimL_le' k
    have hs := s_le_top n (k + 1)
    show dimL n k + s n (k + 1) ≤ _
    rw [Nat.succ_mul]; omega

theorem two_pow_n_le : 2 ^ n ≤ 2 ^ Tb n p := Nat.pow_le_pow_right (by norm_num) (by unfold Tb; omega)

theorem dimL_meets {k : ℕ} (hk : k ≤ Tb n p + 1) : Meets (Tb n p) (dimL n k) (0, dInf, 3, 1) := by
  refine meets_exp ?_
  have h1 := dimL_le' n k
  have h2 := two_pow_n_le n p
  have hT := Tb_ge n p
  set T := Tb n p
  have h3 : k * 2 ^ n ≤ (T + 1) * 2 ^ T := Nat.mul_le_mul hk h2
  have h4 : T + 1 ≤ 2 ^ T := Nat.lt_two_pow_self
  have h5 : 256 ≤ 2 ^ T := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 8 ≤ T by omega))
  rw [pow_one]
  calc dimL n k ≤ 255 + k * 2 ^ n := h1
    _ ≤ 2 ^ T + 2 ^ T * 2 ^ T := Nat.add_le_add (by omega) (h3.trans (Nat.mul_le_mul_right _ h4))
    _ ≤ 2 ^ T * 2 ^ T + 2 ^ T * 2 ^ T := Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) le_rfl
    _ = 2 ^ (2 * T + 1) := by rw [pow_succ, two_mul, pow_add]; ring
    _ ≤ 2 ^ (3 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem P_meets : Meets (Tb n p) (P n p) (0, dInf, 1, 1) := by
  obtain ⟨-, -, -, -, -, -, hP, -⟩ := Tb_facts n p
  refine meets_exp ?_
  rw [one_mul, pow_one]
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by norm_num) hP)

theorem s_meets (k : ℕ) : Meets (Tb n p) (s n k) (0, dInf, 1, 1) := by
  refine meets_exp ?_
  rw [one_mul, pow_one]
  exact (s_le_top n k).trans (two_pow_n_le n p)

theorem Aw_le' : Aw n p ≤ Tb n p ^ 3 := le_trans (by
  show addrW (J n) (2 ^ n) (cRTop n p) ≤ width n p; unfold width; omega) (width_le n p)

theorem cR_meets {k : ℕ} (hk : k ≤ J n) : Meets (Tb n p) (cR n p k) (0, dInf, 1, 3) := by
  refine meets_exp ?_
  rw [one_mul]
  exact (cR_le_Aw n p hk).trans (Nat.pow_le_pow_right (by norm_num) (Aw_le' n p))

theorem cRTop_meets : Meets (Tb n p) (cRTop n p) (0, dInf, 1, 3) := cR_meets n p le_rfl

theorem pos_meets {x : ℕ} (h : x ≤ 4459 * ((2 ^ n) ^ 3 * Tb n p ^ 3)) : Meets (Tb n p) x (0, dInf, 5, 1) := by
  refine meets_exp ?_
  have hT := Tb_ge n p
  have hn : 3 * n + 13 ≤ 2 * Tb n p := by unfold Tb; omega
  set T := Tb n p
  have h1 : T ^ 3 ≤ 2 ^ (3 * T) := pow_le_two_pow T 3
  rw [pow_one]
  calc x ≤ 4459 * ((2 ^ n) ^ 3 * T ^ 3) := h
    _ ≤ 2 ^ 13 * (2 ^ (3 * n) * 2 ^ (3 * T)) := by rw [← pow_mul, mul_comm n 3]; gcongr; norm_num
    _ = 2 ^ (13 + 3 * n + 3 * T) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
    _ ≤ 2 ^ (5 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem oLv_meets {i : ℕ} (hi : i ≤ J n) : Meets (Tb n p) (oLv n p i) (0, dInf, 5, 1) := by
  refine pos_meets n p ?_
  obtain ⟨-, hJ, -⟩ := Tb_facts n p
  have h1 := oLv_le n p i hi
  have h2 : i * (195 * (2 ^ n * Tb n p ^ 2)) ≤ Tb n p * (195 * (2 ^ n * Tb n p ^ 2)) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : 2 ^ n ≤ (2 ^ n) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h4 : Tb n p * (195 * (2 ^ n * Tb n p ^ 2)) ≤ 4459 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by
    have : Tb n p * (195 * (2 ^ n * Tb n p ^ 2)) = 195 * (2 ^ n * Tb n p ^ 3) := by ring
    rw [this]; gcongr; omega
  omega

theorem oCl_meets {c : ℕ} (hc : c ≤ J n) : Meets (Tb n p) (oCl n p c) (0, dInf, 5, 1) := by
  refine pos_meets n p ?_
  obtain ⟨-, hJ, -⟩ := Tb_facts n p
  have h1 := oCl_le n p c hc
  have h2 : c * (224 * ((2 ^ n) ^ 2 * Tb n p)) ≤ Tb n p * (224 * ((2 ^ n) ^ 2 * Tb n p)) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : (2 ^ n) ^ 2 ≤ (2 ^ n) ^ 3 := Nat.pow_le_pow_right Nat.one_le_two_pow (by norm_num)
  have h3' : Tb n p ^ 2 ≤ Tb n p ^ 3 := Nat.pow_le_pow_right (by have := Tb_ge n p; omega) (by norm_num)
  have h4 : Tb n p * (224 * ((2 ^ n) ^ 2 * Tb n p)) ≤ 4459 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by
    have : Tb n p * (224 * ((2 ^ n) ^ 2 * Tb n p)) = 224 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by ring
    rw [this]; gcongr; omega
  omega

theorem bLen_meets (W E1 : ℕ) : Meets (Tb n p) (bLen n p W E1 (J n)) (0, dInf, 5, 1) := by
  refine pos_meets n p ?_
  obtain ⟨-, hJ, -⟩ := Tb_facts n p
  have h1 := bLen_le n p W E1 (J n) le_rfl
  have h2 : J n * (1799 * ((2 ^ n) ^ 3 * Tb n p)) ≤ Tb n p * (1799 * ((2 ^ n) ^ 3 * Tb n p)) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3' : Tb n p ^ 2 ≤ Tb n p ^ 3 := Nat.pow_le_pow_right (by have := Tb_ge n p; omega) (by norm_num)
  have h4 : Tb n p * (1799 * ((2 ^ n) ^ 3 * Tb n p)) ≤ 4459 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by
    have : Tb n p * (1799 * ((2 ^ n) ^ 3 * Tb n p)) = 1799 * ((2 ^ n) ^ 3 * Tb n p ^ 2) := by ring
    rw [this]; gcongr; omega
  omega

theorem bpos_meets (W E1 i : ℕ) : Meets (Tb n p) (bposF n p W E1 i) (0, dInf, 5, 1) := by
  refine pos_meets n p ?_
  have h1 := bpos_le' n p W E1 i
  have h2 := oOf_le n p W E1
  have h3 := oT2_le n p W E1
  have h4 := outPos4_le n p W E1
  omega

theorem T_ge' : 8 ≤ Tb n p := le_trans (by norm_num) (Tb_ge n p)

end Atoms

/-! ### The bounds of the atoms of the stages -/

/-- The bounds of `[n, p, J]`. -/
def ca0 : List SB := [(1, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1)]

/-- The bounds of the atoms of the numbers of register values. -/
def caR : List SB := ca0 ++ [(0, dInf, 1, 1), (255, 0, 8, 0), (1, 1, 1, 1), (0, dInf, 3, 1), (0, dInf, 1, 1)]

/-- The bounds of the atoms of the static bounds. -/
def caM : List SB := caR ++ [(0, dInf, 3, 1), (0, dInf, 1, 1), (0, dInf, 1, 3)]

/-- The bounds of the atoms of the word-size parameter. -/
def caE : List SB :=
  ca0 ++ [(0, dInf, 1, 1), (255, 0, 8, 0), (0, dInf, 1, 1), (0, dInf, 3, 1), (0, dInf, 1, 1), (0, dInf, 1, 3),
    mulB (1, 1, 1, 1) (mbE.st caM)]

/-- The bounds of the atoms of the lengths of the blocks. -/
def caN : List SB := caM ++ [(141, 4, 5, 1), (141, 4, 5, 1)]

/-- The bounds of the atoms of the data. -/
def caV : List SB :=
  caN ++ [(0, dInf, 1, 3), (0, dInf, 5, 1), (0, dInf, 5, 1), (0, dInf, 5, 1), (0, dInf, 5, 1), (0, dInf, 5, 1),
    (0, dInf, 5, 1)]

section Stage

variable (n p : ℕ)

theorem atoms0 : AtomsOK (Tb n p) (a0 n p) ca0 := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hp : p ≤ Tb n p := by unfold Tb; omega
  exact atomsOK_cons (meets_T (by omega)) (atomsOK_cons (meets_T hp) (atomsOK_cons (meets_T (by omega))
    atomsOK_nil))

theorem atomsR {i : ℕ} (hi : i ≤ J n) : AtomsOK (Tb n p) (aR n p i) caR := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hp : p ≤ Tb n p := by unfold Tb; omega
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (meets_T hp) (atomsOK_cons (meets_T (by omega)) ?_))
  refine atomsOK_cons (P_meets n p) (atomsOK_cons (meets_255 (by have := d0_lt n; omega)) ?_)
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (dimL_meets n p (by omega)) ?_)
  exact atomsOK_cons (s_meets n p _) atomsOK_nil

theorem atomsM {i : ℕ} (hi : i ≤ J n) : AtomsOK (Tb n p) (aM n p i) caM := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hp : p ≤ Tb n p := by unfold Tb; omega
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (meets_T hp) (atomsOK_cons (meets_T (by omega)) ?_))
  refine atomsOK_cons (P_meets n p) (atomsOK_cons (meets_255 (by have := d0_lt n; omega)) ?_)
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (dimL_meets n p (by omega)) ?_)
  refine atomsOK_cons (s_meets n p _) (atomsOK_cons (dimL_meets n p (by omega)) ?_)
  exact atomsOK_cons (s_meets n p _) (atomsOK_cons (cRTop_meets n p) atomsOK_nil)

theorem mbS_meets : Meets (Tb n p) (mbS n p) (mulB (1, 1, 1, 1) (mbE.st caM)) := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  refine meets_sum (by have := Tb_ge n p; omega) (meets_T (by omega)) (fun i hi => ?_)
  have := sound (by have := Tb_ge n p; omega) (atomsM n p hi.le) mbE
  rwa [mbE_val] at this

theorem atomsE : AtomsOK (Tb n p) (aE n p) caE := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hp : p ≤ Tb n p := by unfold Tb; omega
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (meets_T hp) (atomsOK_cons (meets_T (by omega)) ?_))
  refine atomsOK_cons (P_meets n p) (atomsOK_cons (meets_255 (by have := d0_lt n; omega)) ?_)
  refine atomsOK_cons (s_meets n p _) (atomsOK_cons (dimL_meets n p (by omega)) ?_)
  refine atomsOK_cons (s_meets n p _) (atomsOK_cons (cRTop_meets n p) ?_)
  exact atomsOK_cons (mbS_meets n p) atomsOK_nil

theorem W_meets : Meets (Tb n p) (wJ4 n p) (141, 4, 5, 1) := meets_W (T_ge' n p) (wJ4_le n p)

theorem E1_meets : Meets (Tb n p) (eJ4 n p) (141, 4, 5, 1) :=
  meets_W (T_ge' n p) (by have := wJ4_le n p; have : wJ4 n p = 5 * eJ4 n p + 4 := rfl; omega)

theorem atomsN {i : ℕ} (hi : i ≤ J n) : AtomsOK (Tb n p) (aN n p (wJ4 n p) (eJ4 n p) i) caN := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hp : p ≤ Tb n p := by unfold Tb; omega
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (meets_T hp) (atomsOK_cons (meets_T (by omega)) ?_))
  refine atomsOK_cons (P_meets n p) (atomsOK_cons (meets_255 (by have := d0_lt n; omega)) ?_)
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (dimL_meets n p (by omega)) ?_)
  refine atomsOK_cons (s_meets n p _) (atomsOK_cons (dimL_meets n p (by omega)) ?_)
  refine atomsOK_cons (s_meets n p _) (atomsOK_cons (cRTop_meets n p) ?_)
  exact atomsOK_cons (W_meets n p) (atomsOK_cons (E1_meets n p) atomsOK_nil)

theorem atomsV {i : ℕ} (hi : i ≤ J n) : AtomsOK (Tb n p) (aV n p (wJ4 n p) (eJ4 n p) i) caV := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hp : p ≤ Tb n p := by unfold Tb; omega
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (meets_T hp) (atomsOK_cons (meets_T (by omega)) ?_))
  refine atomsOK_cons (P_meets n p) (atomsOK_cons (meets_255 (by have := d0_lt n; omega)) ?_)
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (dimL_meets n p (by omega)) ?_)
  refine atomsOK_cons (s_meets n p _) (atomsOK_cons (dimL_meets n p (by omega)) ?_)
  refine atomsOK_cons (s_meets n p _) (atomsOK_cons (cRTop_meets n p) ?_)
  refine atomsOK_cons (W_meets n p) (atomsOK_cons (E1_meets n p) ?_)
  refine atomsOK_cons (cR_meets n p hi) (atomsOK_cons (oLv_meets n p hi) (atomsOK_cons (oCl_meets n p hi) ?_))
  refine atomsOK_cons (bpos_meets n p _ _ _) (atomsOK_cons (bLen_meets n p _ _) ?_)
  exact atomsOK_cons (oLv_meets n p le_rfl) (atomsOK_cons (oCl_meets n p le_rfl) atomsOK_nil)

end Stage

/-! ### The static checks -/

set_option maxRecDepth 200000

/-- The degree of the static checks. -/
abbrev DA : ℕ := 4

/-- The largest coefficient of the stages but the word-size parameter. -/
abbrev KA : ℕ := 20000

/-- The largest coefficient of the word-size parameter. -/
abbrev KE : ℕ := 30000000

theorem mE_wf : mE.wf DA ca0 = true := by decide
theorem mE_mx : mE.mx ca0 ≤ KA := by decide
theorem c0E_wf : c0E.wf DA caR = true := by decide
theorem c0E_mx : c0E.mx caR ≤ KA := by decide
theorem fE_wf : fE.wf DA caR = true := by decide
theorem fE_mx : fE.mx caR ≤ KA := by decide
theorem mbE_wf : mbE.wf DA caM = true := by decide
theorem mbE_mx : mbE.mx caM ≤ KA := by decide
theorem bSE_wf : bSE.wf DA caM = true := by decide
theorem bSE_mx : bSE.mx caM ≤ KA := by decide
theorem e4E_wf : e4E.wf DA caE = true := by decide
theorem e4E_mx : e4E.mx caE ≤ KE := by decide
theorem lenE_wf : wfL DA caN lenE = true := by decide
theorem lenE_mx : mxL caN lenE ≤ KA := by decide
theorem fqE_wf : wfL DA caV fqE = true := by decide
theorem fqE_mx : mxL caV fqE ≤ KA := by decide
theorem rowE_wf : wfL DA caV rowE = true := by decide
theorem rowE_mx : mxL caV rowE ≤ KA := by decide
theorem selE_wf : wfL DA caV selE = true := by decide
theorem selE_mx : mxL caV selE ≤ KA := by decide
theorem colE_wf : wfL DA caV colE = true := by decide
theorem colE_mx : mxL caV colE ≤ KA := by decide
theorem selCE_wf : wfL DA caV selCE = true := by decide
theorem selCE_mx : mxL caV selCE ≤ KA := by decide
theorem chE_wf : wfL DA caV chE = true := by decide
theorem chE_mx : mxL caV chE ≤ KA := by decide
theorem fpE_wf : wfL DA caV fpE = true := by decide
theorem fpE_mx : mxL caV fpE ≤ KA := by decide
theorem slE_wf : wfL DA caV slE = true := by decide
theorem slE_mx : mxL caV slE ≤ KA := by decide
theorem tbE_wf : wfL DA caV tbE = true := by decide
theorem tbE_mx : mxL caV tbE ≤ KA := by decide
theorem zFE_wf : wfL DA caV zFE = true := by decide
theorem zFE_mx : mxL caV zFE ≤ KA := by decide
theorem zCE_wf : wfL DA caV zCE = true := by decide
theorem zCE_mx : mxL caV zCE ≤ KA := by decide
theorem decE_wf : wfL DA caV decE = true := by decide
theorem decE_mx : mxL caV decE ≤ KA := by decide
theorem outE_wf : wfL DA caV outE = true := by decide
theorem outE_mx : mxL caV outE ≤ KA := by decide
theorem termE_wf : wfL DA caV termE = true := by decide
theorem termE_mx : mxL caV termE ≤ KA := by decide
theorem finE_wf : wfL DA caV finE = true := by decide
theorem finE_mx : mxL caV finE ≤ KA := by decide
theorem gE_wf : wfL DA caV gE = true := by decide
theorem gE_mx : mxL caV gE ≤ KA := by decide

end PrmC

end Gen

end LinearQuerySynthesis
