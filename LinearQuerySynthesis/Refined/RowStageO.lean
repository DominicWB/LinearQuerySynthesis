/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.RowStageS

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The erasure stage of the raw-address circuit: the output

* `row_par`: the two parity words of the block of level `i + 1` are the parities of the complete
  first and second record words of the erasure records `rowRecsB` of the encoder register, with the
  mask;
* `GR_selv`, `GR_finv`: the selection words and the output word;
* `row_zero`: away from the erasure sites the output word is `0`;
* **`row_bit`**: at the erasure sites `(i + 1, 2)`, `(i + 1, 3)` the output word is the refined
  oracle bit modulo `2`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrR

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Output

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem J8_sq : ((Prm.J n + 8 : ℕ) : ℤ) * ((Prm.J n + 8 : ℕ) : ℤ) < 2 ^ (WR n p - 1) := by
  have h1 : Prm.J n + 8 < 2 ^ (Prm.J n + 8) := Nat.lt_two_pow_self
  have h2 : (Prm.J n + 8) * (Prm.J n + 8) < 2 ^ (Prm.J n + 8) * 2 ^ (Prm.J n + 8) :=
    Nat.mul_lt_mul'' h1 h1
  have h3 : 2 ^ (Prm.J n + 8) * 2 ^ (Prm.J n + 8) ≤ 2 ^ (WR n p - 1) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by unfold WR; omega)
  exact_mod_cast lt_of_lt_of_le h2 h3

theorem mask_eq : ∀ (m : ℕ) (hm : m < Prm.K₁ n p + (Prm.K₂ n p + (Prm.Kh n p + Prm.bF n p))),
    GR n p Uin a m = ((AddrS.maskOf n p a ⟨m, hm⟩).val : ℤ) := by
  intro m hm
  rw [GR_mask a (show m < KMr n p by unfold KMr Prm.KW; omega)]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The two parity words of the block of level `i + 1`.** -/
theorem row_par (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) [NeZero (kL n i)] :
    GR n p Uin a ((rP n p (WR n p) i).oP (oRw n p i)) % 2 =
        ((dot (gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p)
          (wordR₁ (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p)
            (codeRow (L := Prm.L n p) (s := sL n i) (K₁ := Prm.K₁ n p) (0 : Fin (kL n i)))
            (rowRecsB (PrmB.Kf n (sL n i)) (Prm.Q n p) (tR a i)) id
            (AddrC.yE n p a i).2.2.1.2.1)) (AddrS.maskOf n p a)).val : ℤ) ∧
      GR n p Uin a ((rP n p (WR n p) i).oP (oRw n p i) + 1) % 2 =
        ((dot (gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p)
          (wordR₂ (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p)
            (decRow (L := Prm.L n p) (s := sL n i) (K₁ := Prm.K₁ n p) (0 : Fin (kL n i)))
            (rowRecsB (PrmB.Kf n (sL n i)) (Prm.Q n p) (tR a i))
            (AddrC.yE n p a i).2.2.1.1.1)) (AddrS.maskOf n p a)).val : ℤ) := by
  have : NeZero (rP n p (WR n p) i).B := ⟨NeZero.ne (Prm.B n p)⟩
  have S := row_RIn a hA hi
  obtain ⟨x₁, V⟩ := row_valid a i (WR n p)
  obtain ⟨-, -, hoff, hlb⟩ := qR_fields a (WR n p) i
  have hrec : ((rP n p (WR n p) i).Q + 1) * ((rP n p (WR n p) i).Q + 1) * (rP n p (WR n p) i).B ≤
      2 ^ (rP n p (WR n p) i).K₂ := (Prm.ok n p).hrec
  have r1 := RowSB.par1_gen (PrmB.Kf n (sL n i)) S V (tR a i) (row_FN a i (WR n p)) rfl
    (AddrC.yE n p a i).2.2.1.2.1 hoff.symm (AddrS.maskOf n p a) (mask_eq a) hrec
  have r2 := RowSB.par2_gen (PrmB.Kf n (sL n i)) S V (tR a i) (row_FN a i (WR n p)) rfl
    (AddrC.yE n p a i).2.2.1.1.1 hlb.symm (AddrS.maskOf n p a) (mask_eq a) hrec
  exact ⟨r1, r2⟩

/-- **The selection word of level `i + 1`.** -/
theorem GR_selv (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GR n p Uin a (pSel n p i) =
      (if (AddrP.jdv n p a : ℤ) = ((i + 1 : ℕ) : ℤ) then 1 else 0) *
        ((if (AddrP.kdv n p a : ℤ) = 2 then 1 else 0) *
            GR n p Uin a ((rP n p (WR n p) i).oP (oRw n p i)) +
          (if (AddrP.kdv n p a : ℤ) = 3 then 1 else 0) *
            GR n p Uin a ((rP n p (WR n p) i).oP (oRw n p i) + 1)) := by
  have hJ := J8_sq (n := n) (p := p)
  have hj := AddrC.jdv_le (n := n) (p := p) a
  have hk := AddrC.kdv_lt (n := n) (p := p) a
  have hl := GR_level a hA
  have hκ := GR_kind a hA
  have hX1 : (1 : ℤ) ≤ ((Prm.J n + 8 : ℕ) : ℤ) := by push_cast; omega
  have l0 : 0 ≤ GR n p Uin a (KMr n p + 1) := by rw [hl]; positivity
  have l1 : GR n p Uin a (KMr n p + 1) ≤ ((Prm.J n + 8 : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast (show AddrP.jdv n p a ≤ Prm.J n + 8 by omega)
  have k0 : 0 ≤ GR n p Uin a (KMr n p + 2) := by rw [hκ]; positivity
  have k1 : GR n p Uin a (KMr n p + 2) ≤ ((Prm.J n + 8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast (show AddrP.kdv n p a ≤ Prm.J n + 8 by omega)
  have hJ8 : ((Prm.J n + 8 : ℕ) : ℤ) = (Prm.J n : ℤ) + 8 := by push_cast; ring
  obtain ⟨e1, -⟩ := AddrC.eqE_vc (W := WR n p) (c := ((i + 1 : ℕ) : ℤ)) l0 l1 (by positivity)
    (by exact_mod_cast (show i + 1 ≤ Prm.J n + 8 by omega)) hX1 hJ
  obtain ⟨e2, -⟩ := AddrC.eqE_vc (W := WR n p) (c := 2) k0 k1 (by norm_num) (by rw [hJ8]; omega)
    hX1 hJ
  obtain ⟨e3, -⟩ := AddrC.eqE_vc (W := WR n p) (c := 3) k0 k1 (by norm_num) (by rw [hJ8]; omega)
    hX1 hJ
  rw [GR_sel a hi]
  simp only [selR, kd2, kd3, WExp.eval]
  rw [e1, e2, e3, hl, hκ]

/-- **The output word**: the validity bit times the sum of the selection words. -/
theorem GR_finv : GR n p Uin a (outR n p) =
    GR n p Uin a (KMr n p) * ∑ i ∈ Finset.range (Prm.J n), GR n p Uin a (pSel n p i) := by
  rw [GR_fin a]
  simp only [finR, WExp.eval, sumF_eval]

/-- **Away from the erasure sites** the output word of the stage is `0`. -/
theorem row_zero (hA : AddrP.Adm n p Uin)
    (h : ¬ (AddrP.τv n p a < (Prm.J n + 1) * 8 ∧ 1 ≤ AddrP.jdv n p a ∧
      (AddrP.kdv n p a = 2 ∨ AddrP.kdv n p a = 3))) :
    GR n p Uin a (outR n p) = 0 := by
  rw [GR_finv a, GR_valid a hA]
  by_cases hv : AddrP.τv n p a < (Prm.J n + 1) * 8
  · rw [ite_eq_left hv, one_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [GR_selv a hA (Finset.mem_range.1 hi)]
    by_cases hj : (AddrP.jdv n p a : ℤ) = ((i + 1 : ℕ) : ℤ)
    · have hj' : 1 ≤ AddrP.jdv n p a := by
        have : AddrP.jdv n p a = i + 1 := by exact_mod_cast hj
        omega
      have hk : ¬ (AddrP.kdv n p a = 2 ∨ AddrP.kdv n p a = 3) := fun hk => h ⟨hv, hj', hk⟩
      rw [ite_eq_right (show ¬ ((AddrP.kdv n p a : ℤ) = 2) by omega),
        ite_eq_right (show ¬ ((AddrP.kdv n p a : ℤ) = 3) by omega)]
      ring
    · rw [ite_eq_right hj, zero_mul]
  · rw [ite_eq_right hv, zero_mul]

set_option maxHeartbeats 1000000 in
/-- **At the erasure sites `(i + 1, c)`, `c ∈ {2, 3}`,** the output word of the stage is the
refined oracle bit modulo `2`. -/
theorem row_bit (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) {c : Fin 8}
    (hc : c = 2 ∨ c = 3) (htag : AddrP.τv n p a = 8 * (i + 1) + c) :
    PrmB.oracleBit n p Uin a = ((GR n p Uin a (outR n p) : ℤ) : ZMod 2) := by
  have : NeZero (kL n i) := ⟨by have := kL_pos n i; omega⟩
  have hlt : AddrP.τv n p a < (Prm.J n + 1) * 8 := by rw [htag]; have := c.2; omega
  obtain ⟨hj, hk⟩ := AddrP.digits_of_tag a hlt
  have hji : AddrP.jdv n p a = i + 1 := by rw [hj, htag]; have := c.2; omega
  have hkc : AddrP.kdv n p a = c := by rw [hk, htag]; have := c.2; omega
  -- the circuit side
  have hout : GR n p Uin a (outR n p) =
      (if (AddrP.kdv n p a : ℤ) = 2 then 1 else 0) *
          GR n p Uin a ((rP n p (WR n p) i).oP (oRw n p i)) +
        (if (AddrP.kdv n p a : ℤ) = 3 then 1 else 0) *
          GR n p Uin a ((rP n p (WR n p) i).oP (oRw n p i) + 1) := by
    rw [GR_finv a, GR_valid a hA, ite_eq_left hlt, one_mul, Finset.sum_eq_single i]
    · rw [GR_selv a hA hi, hji, ite_eq_left rfl, one_mul]
    · intro j hj' hne
      rw [GR_selv a hA (Finset.mem_range.1 hj'), hji, ite_eq_right (by push_cast; omega), zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 hi) h
  obtain ⟨P1, P2⟩ := row_par a hA hi
  -- the oracle side
  have ht : ((⟨i + 1, by omega⟩ : Fin (Prm.J n + 1)), c) = tgAt (Prm.J n) i c :=
    Prod.ext (Fin.ext (AddrS.tgAt_val (by omega) c).symm) rfl
  rw [AddrS.oracle_site n p Uin a (j := i + 1) (by omega) htag, ht,
    AddrS.WB_row (Prm.famF n p) (Prm.ok n p).hd0 (PrmB.RR n p) (PrmB.Kf n) (Prm.Q n p)
      (Prm.prec n p) (Prm.bB n p) (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (AddrS.numOf n p a)
      (AddrS.cRB_pos' n p (i + 1))]
  have hF : Prm.famF n p = prepFamE (Prm.qQ n p) (Prm.K₂ n p) (Prm.Kh n p) (Prm.bF n p) (Prm.B n p)
      (Prm.ok n p).hrec (Prm.hKh n p) (Prm.hbF n p) := rfl
  rw [hF]
  rcases hc with rfl | rfl
  · have hout' : GR n p Uin a (outR n p) = GR n p Uin a ((rP n p (WR n p) i).oP (oRw n p i)) := by
      rw [hout, hkc]; simp
    rw [hout', ← AddrT.cast_mod2, P1, Int.cast_natCast, ZMod.natCast_zmod_val, ite_eq_left rfl]
    exact congrArg (fun w => dot w (AddrS.maskOf n p a)) (wordF₁_prepFamE (Prm.qQ n p) (Prm.K₂ n p)
      (Prm.Kh n p) (Prm.bF n p) (Prm.B n p) (Prm.ok n p).hrec (Prm.hKh n p) (Prm.hbF n p) _ _ _ _)
  · have hout' : GR n p Uin a (outR n p) =
        GR n p Uin a ((rP n p (WR n p) i).oP (oRw n p i) + 1) := by
      rw [hout, hkc]; simp
    rw [hout', ← AddrT.cast_mod2, P2, Int.cast_natCast, ZMod.natCast_zmod_val,
      ite_eq_right (by decide), ite_eq_left rfl]
    exact congrArg (fun w => dot w (AddrS.maskOf n p a)) (wordF₂_prepFamE (Prm.qQ n p) (Prm.K₂ n p)
      (Prm.Kh n p) (Prm.bF n p) (Prm.B n p) (Prm.ok n p).hrec (Prm.hKh n p) (Prm.hbF n p) _ _ _)

end Output

end AddrR

end Refined

end LinearQuerySynthesis
