import LinearQuerySynthesis.Consistency.PromiseCircW
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Gen.ParamBnd
import LinearQuerySynthesis.Elem.MainE

/-! # Input promise: the leaves of the elementary and generator endpoints at the operator tolerance `tolW` -/

/-!
* `Gen.AsmT.Uin_le_w`: the numerators of an input within `tolW` of a unitary are at most `2^{E+1}`
 (the package's `Gen.AsmT.Uin_le`, used by the cost of the counted compiler);
* `Elem.levelSpecE_top_w`: the top level of the exact-arithmetic elementary construction
 (`Elem/MainE.lean`) at the input tolerance `tolW`: the package's chain `levelSpecE_chain` run with
 the terminal tolerance `capW = aW + τ₀/16` in place of `τ₀` (`capW 16^{-J} ≥ tolW`), its accuracy
 budget `Prm.acc_capW` (the package's `hacc` with `capW`);
* the promise conversions for the other carriers of the input: a Gaussian-rational matrix
 (`Prm.tolW_of_entryQ`, `Prm.tolW_of_coordQ`) and a complex matrix (`Prm.tolW_of_entryC`,
 `Prm.tolW_of_coordC`).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option autoImplicit false

namespace LinearQuerySynthesis

open Matrix Exec

namespace Prm

variable (n p : ℕ)

theorem tolW_le_one : tolW n p ≤ 1 := (sT_le_sixteenth n p (J n)).trans (by norm_num)

/-- `tolW ≤ capW 16^{-J}`: the input tolerance is within the level-`J` tolerance of the exact
chain started at `capW`. -/
theorem tolW_le_capW16 : tolW n p ≤ capW n p * (1 / 16) ^ J n := by
  have h0 := (ok n p).hτ₀
  have h1 : ((1 : ℝ) / 32) ^ J n ≤ (1 / 16) ^ J n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 := mul_le_mul_of_nonneg_left h1 h0
  unfold tolW sT capW
  nlinarith

/-- **The accuracy budget at the terminal tolerance `capW`**: the package's `hacc` (`Prm.OK`) with
`ν = δ + capW/2` in place of `δ + τ₀/2`. -/
theorem acc_capW : ampLip 26 * (δ n p + capW n p / 2) +
    J n * (16 * ((1 / 2 : ℝ) ^ (2 * L n p) + η n p)) ≤ (1 / 2 : ℝ) ^ (p + 1) / 8 := by
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hcJ2 : J n + 1 ≤ 2 ^ cJ n := Nat.le_pow_clog (by norm_num) _
  have hηdef : η n p = (1 / 2 : ℝ) ^ (p + 1) / (256 * ((J n : ℝ) + 1)) := rfl
  have hη := (ok n p).hη
  have hηb : ((1 : ℝ) / 2) ^ (p + 9 + cJ n) ≤ η n p := by rw [hηdef]; exact eta_lower hcJ2
  have hLdef : L n p = (p + 10 + cJ n) / 2 := rfl
  have hhalf : ((1 : ℝ) / 2) ^ (2 * L n p) ≤ η n p :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hηb
  have e : (1 / 2 : ℝ) ^ (p + 1) / 8 = 32 * ((J n : ℝ) + 1) * η n p := by
    rw [hηdef]; field_simp; ring
  rw [e]
  have hδL' : ampLip 26 * (δ n p + capW n p / 2) ≤ 16 * η n p := by
    have h1 : δ n p ≤ 8 * η n p / (ampLip 26 + 1) := min_le_right _ _
    have hA1 : (0 : ℝ) < ampLip 26 + 1 := by linarith
    have h3 : δ n p * (ampLip 26 + 1) ≤ 8 * η n p := (le_div_iff₀ hA1).1 h1
    have h2 := capW_le_δ n p
    have hδ := (ok n p).hδ
    have hc := capW_nonneg n p
    nlinarith
  exact acc_arith hη hδL' hhalf

/-- The operator promise `tolW` from the package's entrywise promise, for any complex matrix. -/
theorem tolW_of_entryM {X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : ∀ i j, ‖X i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1))) : ‖X‖ ≤ tolW n p :=
  (entry_tol h).trans (pow_le_tolW n p)

/-- The operator promise `tolW` from the manuscript's coordinate promise `τ/(2N)`, for any complex
matrix. -/
theorem tolW_of_coordM {X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : ∀ i j, |(X i j).re| ≤ tauMs n p / (2 * 2 ^ n) ∧ |(X i j).im| ≤ tauMs n p / (2 * 2 ^ n)) :
    ‖X‖ ≤ tolW n p :=
  (norm_le_of_coord_le (tauMs_pos n p).le fun i j => by
    have := h i j
    push_cast
    exact this).trans (tauMs_le_tolW n p)

/-- The entrywise promise for a supplied Gaussian-rational matrix `Uq` gives `‖Uq - U‖ ≤ tolW`. -/
theorem tolW_of_entryQ (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (hU : ∀ i j, ‖QC.toC (Uq i j) - U i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    ‖cm Uq - U‖ ≤ tolW n p :=
  tolW_of_entryM n p fun i j => by rw [Matrix.sub_apply]; exact hU i j

/-- The manuscript's coordinate promise for a supplied Gaussian-rational matrix `Uq` gives
`‖Uq - U‖ ≤ tolW`. -/
theorem tolW_of_coordQ (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (hU : ∀ i j, |(QC.toC (Uq i j) - U i j).re| ≤ tauMs n p / (2 * 2 ^ n) ∧
      |(QC.toC (Uq i j) - U i j).im| ≤ tauMs n p / (2 * 2 ^ n)) :
    ‖cm Uq - U‖ ≤ tolW n p :=
  tolW_of_coordM n p fun i j => by rw [Matrix.sub_apply]; exact hU i j

/-- The entrywise promise for a complex matrix `U'` gives `‖U' - U‖ ≤ tolW`. -/
theorem tolW_of_entryC (U U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖U' i j - U i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    ‖U' - U‖ ≤ tolW n p :=
  tolW_of_entryM n p fun i j => by rw [Matrix.sub_apply]; exact hU i j

/-- The manuscript's coordinate promise for a complex matrix `U'` gives `‖U' - U‖ ≤ tolW`. -/
theorem tolW_of_coordC (U U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |(U' i j - U i j).re| ≤ tauMs n p / (2 * 2 ^ n) ∧
      |(U' i j - U i j).im| ≤ tauMs n p / (2 * 2 ^ n)) :
    ‖U' - U‖ ≤ tolW n p :=
  tolW_of_coordM n p fun i j => by rw [Matrix.sub_apply]; exact hU i j

end Prm

namespace Gen

namespace AsmT

open Exec SLC SLC.WExp FbC SelC Prm

/-- `Gen.AsmT.Uin_le` (Gen/ParamBnd.lean) at the operator-norm promise `tolW`: the numerators of an
input within `tolW ≤ 1` of a unitary are at most `2^{E+1}`. -/
theorem Uin_le_w (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (i j : Fin (2 ^ n)) :
    (Uin i j).re.natAbs ≤ 2 ^ (inExp n p + 1) ∧ (Uin i j).im.natAbs ≤ 2 ^ (inExp n p + 1) := by
  have hUij : ‖(U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ 1 := entry_norm_bound_of_unitary U.2 i j
  have hij : ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ 1 :=
    (norm_apply_le_norm (Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
      i j).trans (hU.trans (Prm.tolW_le_one n p))
  have h1 : ‖(Uin i j).toC‖ ≤ 2 := by
    calc ‖(Uin i j).toC‖ ≤ ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ +
          ‖(U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + 1 := add_le_add hij hUij
      _ = 2 := by norm_num
  have hE : (0 : ℝ) < 2 ^ inExp n p := by positivity
  have key : ∀ z : ℤ, |(z : ℝ) / 2 ^ inExp n p| ≤ 2 → z.natAbs ≤ 2 ^ (inExp n p + 1) := by
    intro z hz
    rw [abs_div, abs_of_pos hE, div_le_iff₀ hE] at hz
    have : ((z.natAbs : ℕ) : ℝ) ≤ ((2 ^ (inExp n p + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rw [pow_succ]; linarith
    exact_mod_cast this
  refine ⟨key _ ?_, key _ ?_⟩
  · rw [← DyC.toC_re]; exact (Complex.abs_re_le_norm _).trans h1
  · rw [← DyC.toC_im]; exact (Complex.abs_im_le_norm _).trans h1

end AsmT

end Gen

namespace Elem

open Matrix SLC

/-- **`Elem.levelSpecE_top` (Elem/MainE.lean) at the input tolerance `tolW`**: the level-`J` circuit
of the exact-arithmetic elementary construction, error `2^{-(p+1)}/8` for every input within `tolW`
of a unitary. The package's proof with the chain `levelSpecE_chain` started at the terminal
tolerance `capW` (`Prm.capW_nonneg`, `Prm.capW_le`, `Prm.capW_3`, `Prm.capW_δτ`), whose level-`J`
tolerance `capW 16^{-J}` contains `tolW` (`Prm.tolW_le_capW16`), with the accuracy budget
`Prm.acc_capW`. -/
theorem levelSpecE_top_w (n p : ℕ) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    LevelSpecE (Prm.J n) (Prm.L n p) (ppT n p).K₁ (ppT n p).KW (Prm.J n) (2 ^ n)
      ((1 / 2 : ℝ) ^ (p + 1) / 8) (Prm.wF n p) (Prm.tolW n p) (εE n p η)
      (nRE n p) (nPE n p) (gE n p Lw) := by
  have hok := Prm.ok n p
  have hmb : Prm.L n p + 1 ≤ 2 ^ mbT n p := Nat.le_pow_clog (by norm_num) _
  have hmbK : mbT n p ≤ (ppT n p).K₁ := by
    refine Nat.clog_le_of_le_pow ?_
    have := hok.hK'
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    show Prm.L n p + 1 ≤ 2 ^ Prm.K₁ n p
    omega
  have hchain := levelSpecE_chain (J := Prm.J n) (L := Prm.L n p) (ppT n p) (ppT_ok n p)
    (ppT_hKh n p) (ppT_hb n p) (ppT_hK n p) hwd hwL (k := Prm.KM n p) hmb hmbK
    (D := dimR (Prm.d₀ n) (Prm.s n)) (Nmax := 2 ^ n) hok.hd0 hok.hd0'
    (fun i hi => ⟨(hok.hstep i hi).1, by
      show dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) = _
      rw [← (hok.hstep i hi).2]⟩)
    hok.hDmax (P := Prm.P n p) hok.hP hok.hNP hok.hLP hok.hM hok.hL1 hok.hLM hok.hη
    hok.hδ (Prm.capW_nonneg n p) (Prm.capW_le n p) (Prm.capW_3 n p) (Prm.capW_δτ n p)
    hok.hK hok.hK' (Prm.two_Q_le n p) hok.hQ hok.hBB (Prm.J n) le_rfl
  rw [Prm.dimR_top] at hchain
  exact hchain.mono (Prm.acc_capW n p) (Prm.tolW_le_capW16 n p) le_rfl le_rfl le_rfl

end Elem

end LinearQuerySynthesis
