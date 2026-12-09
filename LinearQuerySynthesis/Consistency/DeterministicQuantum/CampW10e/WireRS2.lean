import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.WireRS1
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements

/- Supporting definitions and lemmas (`jW_sqRS`, `GRS_finv`, `K1_W`, `FN_W`, `x2N_W`, `valid_W`, ...). -/


/-!
## The corrected row stage on wire addresses: the output, the ranges and the circuit

* This module proves the range and inversion lemmas (`GRS_finv`, `preN_allInS`, `preM_allInS`, `preA_allInS`,
 `vr_allInS`) supporting the row-stage output equality `GRS_out_w` (in `CampW10e/RowW.lean` under the
 operator promise) and the compiled circuit theorem `stage_circuitRB` (in `CampW10e/RB.lean`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireRS

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC WireR

/-! ### The selection words and the output -/

section Output

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem jW_sqRS : ((2 ^ OW.jW n : ℕ) : ℤ) * ((2 ^ OW.jW n : ℕ) : ℤ) < 2 ^ (WWrS n p r - 1) := by
  have hW := WWrS_ge n p r
  have h3 : 2 ^ OW.jW n * 2 ^ OW.jW n < 2 ^ (WWrS n p r - 1) := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact_mod_cast h3


/-- **The output word**: the validity bit times the sum of the selection words. -/
theorem GRS_finv : GRS n p r Uin a (outR n p r) =
    GRS n p r Uin a (KMr n p r) * ∑ i ∈ Finset.range (Prm.J n), GRS n p r Uin a (pSel n p r i) := by
  rw [GRS_fin a]
  simp only [finE, WExp.eval, sumF_eval]

end Output

/-! ### The output word is that of the existing row stage -/

section WFree

/-! The fields read by the floors, the labels and the records of a row-word block do not depend on
the word length (stated for two free word lengths, so that the definitional checks never compare
`WWr` with `WWrS`). -/


theorem K1_W (n p r W i : ℕ) : (rP n p r W i).K₁ = Prm.K₁ n p := rfl

theorem FN_W (n p r W W' i qn m₀ okN : ℕ) (uN : ℕ → ℕ) (x : ℕ) :
    RwC.RPar.FN (rP n p r W i) qn m₀ okN uN x = RwC.RPar.FN (rP n p r W' i) qn m₀ okN uN x := rfl

theorem x2N_W (n p r W W' i qn : ℕ) :
    RwC.RPar.x2N (rP n p r W i) qn = RwC.RPar.x2N (rP n p r W' i) qn := rfl

theorem valid_W {n p r W W' i qn m₀ Aq okN x₁ : ℕ} {uN : ℕ → ℕ}
    (V : (rP n p r W i).Valid qn m₀ Aq uN okN x₁) : (rP n p r W' i).Valid qn m₀ Aq uN okN x₁ :=
  ⟨V.hx₁, V.hsel, V.hFQ, V.hm2, V.hBQ⟩

end WFree

section Out

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}


end Out

/-! ### The input words -/

section Inputs

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem inRWrS {x : ℤ} {k : ℕ} (h : x.natAbs ≤ 2 ^ k) (hk : k < WWrS n p r - 1) :
    InRange (WWrS n p r) x :=
  CfB.inR2 (by rw [Int.abs_eq_natAbs]; exact_mod_cast h) hk

theorem inRWpS {x : ℤ} {k : ℕ} (h0 : 0 ≤ x) (h1 : x < 2 ^ k) (hk : k < WWrS n p r - 1) :
    InRange (WWrS n p r) x :=
  AddrP.inRange_of h0 h1.le (pow_lt_pow_right₀ (by norm_num) hk)

theorem bitWS (z : ZMod 2) : InRange (WWrS n p r) ((z.val : ℕ) : ℤ) := by
  have h := WWrS_big n p r
  have hz := ZMod.val_lt z
  exact inRWpS (k := 1) (by positivity) (by exact_mod_cast (show z.val < 2 ^ 1 by omega))
    (by omega)


end Inputs

/-! ### The ranges of the entries -/

section Ranges

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem preN_allInS : (preN n p r).AllIn (WWrS n p r) (GRS n p r Uin a) :=
  WireP.fldE_allIn (o := pLb n p r) (K := Prm.K₁ n p) (K1_ltS (n := n) (p := p) (r := r))
    fun b hb => by rw [GRS_lab a hb]; exact WireT.bit01 _

theorem preM_allInS : (preM n p r).AllIn (WWrS n p r) (GRS n p r Uin a) :=
  WireP.fldE_allIn (o := pMb n p r) (K := Prm.K₁ n p) (K1_ltS (n := n) (p := p) (r := r))
    fun b hb => by rw [GRS_mbit a hb]; exact WireT.bit01 _

theorem preA_allInS : (preA n p r).AllIn (WWrS n p r) (GRS n p r Uin a) :=
  WireP.fldE_allIn (o := pAb n p r) (K := Prm.K₁ n p) (K1_ltS (n := n) (p := p) (r := r))
    fun b hb => by rw [GRS_abit a hb]; exact WireT.bit01 _

theorem M_absS : |GRS n p r Uin a (pmV n p r)| ≤ 2 ^ Prm.K₁ n p := by
  rw [GRS_M a, abs_of_nonneg (by positivity)]; exact_mod_cast (OW.fieldV_lt a _ _).le

theorem A_absS : |GRS n p r Uin a (paV n p r)| ≤ 2 ^ Prm.K₁ n p := by
  rw [GRS_A a, abs_of_nonneg (by positivity)]; exact_mod_cast (OW.fieldV_lt a _ _).le

/-- The bit of the target of a level is in range. -/
theorem vr_allInS {i : ℕ} (hi : i < Prm.J n) :
    (vrE n p r (WWrS n p r) i).AllIn (WWrS n p r) (GRS n p r Uin a) := by
  have hW := WWrS_big n p r
  have hK : Prm.K₁ n p ≤ Aqw n p r := by unfold Aqw; omega
  have hX := AddrR.X_le n p hi
  have hks : AddrR.kL n i = AddrC.kL n i := rfl
  have c1 : |((Prm.L n p : ℕ) : ℤ)| ≤ 2 ^ Prm.K₁ n p := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (show Prm.L n p ≤ 2 ^ Prm.K₁ n p by omega)
  have c2 : |((AddrC.kL n i - 1 : ℕ) : ℤ)| ≤ 2 ^ Prm.K₁ n p := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (show AddrC.kL n i - 1 ≤ 2 ^ Prm.K₁ n p by omega)
  exact (CfB.BV.ml (CfB.BV.gz (CfB.BV.sb (CfB.BV.ct c1) (CfB.BV.vr (M_absS a))))
    (CfB.BV.gz (CfB.BV.sb (CfB.BV.ct c2) (CfB.BV.vr (A_absS a))))).allIn (by omega)

theorem v01S {i : ℕ} (hi : i < Prm.J n) :
    GRS n p r Uin a (pv n p r i) = 0 ∨ GRS n p r Uin a (pv n p r i) = 1 := by
  rw [GRS_v (Uin := Uin) a hi]; split_ifs <;> simp

theorem v_absS {i k : ℕ} (hi : i < Prm.J n) : |GRS n p r Uin a (pv n p r i)| ≤ 2 ^ k := by
  have h1 : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rcases v01S a hi with h | h
  · rw [h, abs_zero]; positivity
  · rw [h, abs_one]; exact h1

/-- The clamped target of a level is in range. -/
theorem mr_allInS {i : ℕ} (hi : i < Prm.J n) : (mrE n p r i).AllIn (WWrS n p r) (GRS n p r Uin a) := by
  have hW := WWrS_big n p r
  have hK : Prm.K₁ n p ≤ Aqw n p r := by unfold Aqw; omega
  exact (CfB.BV.ml (CfB.BV.vr (v_absS a hi)) (CfB.BV.vr (M_absS a))).allIn (by omega)

theorem ar_allInS {i : ℕ} (hi : i < Prm.J n) : (arE n p r i).AllIn (WWrS n p r) (GRS n p r Uin a) := by
  have hW := WWrS_big n p r
  have hK : Prm.K₁ n p ≤ Aqw n p r := by unfold Aqw; omega
  exact (CfB.BV.ml (CfB.BV.vr (v_absS a hi)) (CfB.BV.vr (A_absS a))).allIn (by omega)


theorem htARS : Aqw n p r + 1 ≤ (rP n p r (WWrS n p r) 0).tD := by
  show Aqw n p r + 1 ≤ tDw n p r; unfold tDw; omega

/-- The word-length condition of the row-word blocks with one product per floor. -/
theorem hWrRS (i : ℕ) :
    (rP n p r (WWrS n p r) i).tD * 32 < (rP n p r (WWrS n p r) i).W - 1 := by
  show tDw n p r * 32 < WWrS n p r - 1
  have := WWrS_ge n p r; omega

theorem hmaskRS (i : ℕ) : ∀ m < (rP n p r (WWrS n p r) i).K₁ + (rP n p r (WWrS n p r) i).K₂ +
    (rP n p r (WWrS n p r) i).Kh + (rP n p r (WWrS n p r) i).bF, (GRS n p r Uin a m).natAbs ≤ 1 :=
  fun m hm => by
    have hmk := mask_eq n p r
    have hm' : m < KMr n p r := by
      have : m < Prm.K₁ n p + K2r n p r + Prm.Kh n p + 1 := hm
      omega
    rw [GRS_mask a hm']
    have := ZMod.val_lt (OW.bitAt a m)
    omega


end Ranges


section Circuit

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

end Circuit

end WireRS

end Refined

end LinearQuerySynthesis
