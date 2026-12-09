/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ColStageT

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The column stage of the raw-address circuit: the output

* `col_par`: the two parity words of the block of level `i + 1` are the parities of the mask with
  the two column words of the encoder register of the level, for the selected matrix `W` or `W†`;
* `GC_selv`, `GC_finv`: the selection words and the output;
* **`col_bit`**: at the column sites `(i + 1, c)`, `c ∈ {0, 1, 4, 5}`, the output word of the stage
  is the refined oracle bit modulo `2`;
* **`col_zero`**: away from the column sites the output word is `0`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrC

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

/-- The value and the ranges of the indicator `[v u = c]`. -/
theorem eqE_vc {W : ℕ} {v : ℕ → ℤ} {u : ℕ} {c X : ℤ} (h0 : 0 ≤ v u) (h1 : v u ≤ X)
    (hc0 : 0 ≤ c) (hc1 : c ≤ X) (hX1 : 1 ≤ X) (hXW : X * X < 2 ^ (W - 1)) :
    (eqE W (var u) (cst c)).eval v = (if v u = c then 1 else 0) ∧
      (eqE W (var u) (cst c)).AllIn W v := by
  have hX : X ≤ X * X := by nlinarith
  have hx : (var u).AllIn W v := ⟨by linarith, by linarith⟩
  have hy : (cst c).AllIn W v := ⟨by show -(2 : ℤ) ^ (W - 1) ≤ c; linarith,
    by show c < 2 ^ (W - 1); linarith⟩
  exact eqE_spec hx hy h0 h1 hc0 hc1 hX1 hXW

section Output

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The bound of the tag digits. -/
theorem J8_sq : ((Prm.J n + 8 : ℕ) : ℤ) * ((Prm.J n + 8 : ℕ) : ℤ) < 2 ^ (WC n p - 1) := by
  have h1 : Prm.J n + 8 < 2 ^ (Prm.J n + 8) := Nat.lt_two_pow_self
  have h2 : (Prm.J n + 8) * (Prm.J n + 8) < 2 ^ (Prm.J n + 8) * 2 ^ (Prm.J n + 8) :=
    Nat.mul_lt_mul'' h1 h1
  have h3 : 2 ^ (Prm.J n + 8) * 2 ^ (Prm.J n + 8) ≤ 2 ^ (WC n p - 1) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by unfold WC; omega)
  exact_mod_cast lt_of_lt_of_le h2 h3

theorem jdv_le : AddrP.jdv n p a ≤ Prm.J n := Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos _))

theorem kdv_lt : AddrP.kdv n p a < 8 := Nat.mod_lt _ (by norm_num)

/-- **The selection word of level `i + 1`.** -/
theorem GC_selv (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GC n p Uin a (pSel n p i) =
      (if (AddrP.jdv n p a : ℤ) = ((i + 1 : ℕ) : ℤ) then 1 else 0) *
        (((if (AddrP.kdv n p a : ℤ) = 0 then 1 else 0) + (if (AddrP.kdv n p a : ℤ) = 4 then 1 else 0)) *
            GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i)) +
          ((if (AddrP.kdv n p a : ℤ) = 1 then 1 else 0) +
            (if (AddrP.kdv n p a : ℤ) = 5 then 1 else 0)) *
            GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i) + 1)) := by
  have hJ := J8_sq (n := n) (p := p)
  have hj := jdv_le (n := n) (p := p) a
  have hk := kdv_lt (n := n) (p := p) a
  have hl := GC_level a hA
  have hκ := GC_kind a hA
  have hX1 : (1 : ℤ) ≤ ((Prm.J n + 8 : ℕ) : ℤ) := by push_cast; omega
  have l0 : 0 ≤ GC n p Uin a (KMc n p + 1) := by rw [hl]; positivity
  have l1 : GC n p Uin a (KMc n p + 1) ≤ ((Prm.J n + 8 : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast (show AddrP.jdv n p a ≤ Prm.J n + 8 by omega)
  have k0 : 0 ≤ GC n p Uin a (KMc n p + 2) := by rw [hκ]; positivity
  have k1 : GC n p Uin a (KMc n p + 2) ≤ ((Prm.J n + 8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast (show AddrP.kdv n p a ≤ Prm.J n + 8 by omega)
  have hJ8 : ((Prm.J n + 8 : ℕ) : ℤ) = (Prm.J n : ℤ) + 8 := by push_cast; ring
  obtain ⟨e1, -⟩ := eqE_vc (W := WC n p) (c := ((i + 1 : ℕ) : ℤ)) l0 l1 (by positivity)
    (by exact_mod_cast (show i + 1 ≤ Prm.J n + 8 by omega)) hX1 hJ
  obtain ⟨e0, -⟩ := eqE_vc (W := WC n p) (c := 0) k0 k1 le_rfl (by rw [hJ8]; omega) hX1 hJ
  obtain ⟨e4, -⟩ := eqE_vc (W := WC n p) (c := 4) k0 k1 (by norm_num) (by rw [hJ8]; omega) hX1 hJ
  obtain ⟨e1', -⟩ := eqE_vc (W := WC n p) (c := 1) k0 k1 (by norm_num) (by rw [hJ8]; omega) hX1 hJ
  obtain ⟨e5, -⟩ := eqE_vc (W := WC n p) (c := 5) k0 k1 (by norm_num) (by rw [hJ8]; omega) hX1 hJ
  rw [GC_sel a hi]
  simp only [selE, kd1, kd2, WExp.eval]
  rw [e1, e0, e4, e1', e5, hl, hκ]

/-- **The output word**: the validity bit times the sum of the selection words. -/
theorem GC_finv : GC n p Uin a (outC n p) =
    GC n p Uin a (KMc n p) * ∑ i ∈ Finset.range (Prm.J n), GC n p Uin a (pSel n p i) := by
  rw [GC_fin a]
  simp only [finE, WExp.eval, sumF_eval]

set_option maxHeartbeats 1000000 in
/-- **The two parity words of the block of level `i + 1`.** -/
theorem col_par (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) [NeZero (kL n i)] :
    GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i)) % 2 =
        ((dot (gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p)
          (wordR₁ (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p)
            (codeCol (L := Prm.L n p) (K₁ := Prm.K₁ n p) (0 : Fin (kL n i)))
            (ColZ.colRecsZ (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (Prm.bR n p) (ZtL a i)
              ((cP n p (WC n p) i).Vsel (AddrP.kdv n p a) (WpL n p Uin a i)) (yE n p a i).1)
            (lgC (0 : Fin (kL n i))) (yE n p a i).2.1.2.2.2.1)) (AddrS.maskOf n p a)).val : ℤ) ∧
      GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i) + 1) % 2 =
        ((dot (gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p)
          (wordR₂ (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p)
            (decCol (L := Prm.L n p) (K₁ := Prm.K₁ n p) (0 : Fin (kL n i)))
            (ColZ.colRecsZ (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (Prm.bR n p) (ZtL a i)
              ((cP n p (WC n p) i).Vsel (AddrP.kdv n p a) (WpL n p Uin a i)) (yE n p a i).1)
            (yE n p a i).2.1.2.2.1.1)) (AddrS.maskOf n p a)).val : ℤ) := by
  have : NeZero (cP n p (WC n p) i).k := ‹NeZero (kL n i)›
  obtain ⟨S2, T, hsum, -⟩ := col_setup a hA hi
  have hmask : ∀ (m : ℕ) (hm : m < Prm.K₁ n p + (Prm.K₂ n p + (Prm.Kh n p + Prm.bF n p))),
      GC n p Uin a m = ((AddrS.maskOf n p a ⟨m, hm⟩).val : ℤ) := by
    intro m hm
    rw [GC_mask a (show m < KMc n p by unfold KMc Prm.KW; omega)]
    rfl
  obtain ⟨ht, hlb⟩ := qL_fields a i
  have hrec : ((cP n p (WC n p) i).Q + 1) * ((cP n p (WC n p) i).Q + 1) *
      2 ^ (cP n p (WC n p) i).bB ≤ 2 ^ (cP n p (WC n p) i).K₂ := (Prm.ok n p).hrec
  have r1 := ClC.CPar.CIn2.col_par1Z S2 T hsum hrec (mk := AddrS.maskOf n p a) hmask
      (yE n p a i).2.1.2.2.2.1 ht.symm
  have r2 := ClC.CPar.CIn2.col_par2Z S2 T hsum hrec (mk := AddrS.maskOf n p a) hmask
      (yE n p a i).2.1.2.2.1.1 hlb.symm
  constructor
  · convert r1 using 4
    rfl
  · convert r2 using 4
    rfl

/-- **Away from the column sites** the output word of the stage is `0`. -/
theorem col_zero (hA : AddrP.Adm n p Uin)
    (h : ¬ (AddrP.τv n p a < (Prm.J n + 1) * 8 ∧ 1 ≤ AddrP.jdv n p a ∧
      (AddrP.kdv n p a = 0 ∨ AddrP.kdv n p a = 1 ∨ AddrP.kdv n p a = 4 ∨ AddrP.kdv n p a = 5))) :
    GC n p Uin a (outC n p) = 0 := by
  rw [GC_finv a, GC_valid a hA]
  by_cases hv : AddrP.τv n p a < (Prm.J n + 1) * 8
  · rw [ite_eq_left hv, one_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [GC_selv a hA (Finset.mem_range.1 hi)]
    by_cases hj : (AddrP.jdv n p a : ℤ) = ((i + 1 : ℕ) : ℤ)
    · have hj' : 1 ≤ AddrP.jdv n p a := by
        have : AddrP.jdv n p a = i + 1 := by exact_mod_cast hj
        omega
      have hk : ¬ (AddrP.kdv n p a = 0 ∨ AddrP.kdv n p a = 1 ∨ AddrP.kdv n p a = 4 ∨
          AddrP.kdv n p a = 5) := fun hk => h ⟨hv, hj', hk⟩
      rw [ite_eq_right (show ¬ ((AddrP.kdv n p a : ℤ) = 0) by omega),
        ite_eq_right (show ¬ ((AddrP.kdv n p a : ℤ) = 4) by omega),
        ite_eq_right (show ¬ ((AddrP.kdv n p a : ℤ) = 1) by omega),
        ite_eq_right (show ¬ ((AddrP.kdv n p a : ℤ) = 5) by omega)]
      ring
    · rw [ite_eq_right hj, zero_mul]
  · rw [ite_eq_right hv, zero_mul]

set_option maxHeartbeats 1000000 in
/-- **At the column sites `(i + 1, c)`, `c ∈ {0, 1, 4, 5}`,** the output word of the stage is the
refined oracle bit modulo `2`. -/
theorem col_bit (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) {c : Fin 8}
    (hc : c = 0 ∨ c = 1 ∨ c = 4 ∨ c = 5) (htag : AddrP.τv n p a = 8 * (i + 1) + c) :
    PrmB.oracleBit n p Uin a = ((GC n p Uin a (outC n p) : ℤ) : ZMod 2) := by
  have : NeZero (kL n i) := ⟨by have := dimR_pos (Prm.s n) (Prm.ok n p).hd0 i; unfold kL; omega⟩
  have hlt : AddrP.τv n p a < (Prm.J n + 1) * 8 := by rw [htag]; have := c.2; omega
  obtain ⟨hj, hk⟩ := AddrP.digits_of_tag a hlt
  have hji : AddrP.jdv n p a = i + 1 := by rw [hj, htag]; have := c.2; omega
  have hkc : AddrP.kdv n p a = c := by rw [hk, htag]; have := c.2; omega
  -- the circuit side
  have hout : GC n p Uin a (outC n p) =
      ((if (AddrP.kdv n p a : ℤ) = 0 then 1 else 0) + (if (AddrP.kdv n p a : ℤ) = 4 then 1 else 0)) *
          GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i)) +
        ((if (AddrP.kdv n p a : ℤ) = 1 then 1 else 0) + (if (AddrP.kdv n p a : ℤ) = 5 then 1 else 0)) *
          GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i) + 1) := by
    rw [GC_finv a, GC_valid a hA, ite_eq_left hlt, one_mul, Finset.sum_eq_single i]
    · rw [GC_selv a hA hi, hji, ite_eq_left rfl, one_mul]
    · intro j hj' hne
      rw [GC_selv a hA (Finset.mem_range.1 hj'), hji, ite_eq_right (by push_cast; omega), zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 hi) h
  obtain ⟨P1, P2⟩ := col_par a hA hi
  have e2 : ZtL a i = phaseQB (PrmB.bZ n p) (KcL n i) (yE n p a i).2.1.1.1 := by
    show phaseQB (PrmB.bZ n p) (KcL n i) (AddrS.zOf (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)
      (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n) (Prm.s n) (AddrP.Nv n p a) (i + 1)) = _
    rw [AddrP.zOf_eq]
  rw [e2] at P1 P2
  -- the oracle side
  have ht : ((⟨i + 1, by omega⟩ : Fin (Prm.J n + 1)), c) = tgAt (Prm.J n) i c :=
    Prod.ext (Fin.ext (AddrS.tgAt_val (by omega) c).symm) rfl
  rw [AddrS.oracle_site n p Uin a (j := i + 1) (by omega) htag, ht,
    AddrS.WB_col (Prm.famF n p) (Prm.ok n p).hd0 (PrmB.RR n p) (PrmB.Kf n) (Prm.Q n p)
      (Prm.prec n p) (Prm.bB n p) (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (AddrS.numOf n p a)
      (AddrS.cRB_pos' n p (i + 1))]
  have hF : Prm.famF n p = prepFamE (Prm.qQ n p) (Prm.K₂ n p) (Prm.Kh n p) (Prm.bF n p) (Prm.B n p)
      (Prm.ok n p).hrec (Prm.hKh n p) (Prm.hbF n p) := rfl
  rw [hF]
  rcases hc with rfl | rfl | rfl | rfl
  · have hV : (cP n p (WC n p) i).Vsel (AddrP.kdv n p a) (WpL n p Uin a i) = WpL n p Uin a i := by
      rw [hkc]; exact ite_eq_left (by decide)
    rw [hV] at P1
    have hout' : GC n p Uin a (outC n p) = GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i)) := by
      rw [hout, hkc]; simp
    rw [hout', ← AddrT.cast_mod2, P1, Int.cast_natCast, ZMod.natCast_zmod_val, ite_eq_left rfl,
      ColB.colRecsQB_eq]
    exact congrArg (fun w => dot w (AddrS.maskOf n p a)) (wordF₁_prepFamE (Prm.qQ n p) (Prm.K₂ n p)
      (Prm.Kh n p) (Prm.bF n p) (Prm.B n p) (Prm.ok n p).hrec (Prm.hKh n p) (Prm.hbF n p) _ _ _ _)
  · have hV : (cP n p (WC n p) i).Vsel (AddrP.kdv n p a) (WpL n p Uin a i) = WpL n p Uin a i := by
      rw [hkc]; exact ite_eq_left (by decide)
    rw [hV] at P2
    have hout' : GC n p Uin a (outC n p) =
        GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i) + 1) := by
      rw [hout, hkc]; simp
    rw [hout', ← AddrT.cast_mod2, P2, Int.cast_natCast, ZMod.natCast_zmod_val,
      ite_eq_right (by decide), ite_eq_left rfl, ColB.colRecsQB_eq]
    exact congrArg (fun w => dot w (AddrS.maskOf n p a)) (wordF₂_prepFamE (Prm.qQ n p) (Prm.K₂ n p)
      (Prm.Kh n p) (Prm.bF n p) (Prm.B n p) (Prm.ok n p).hrec (Prm.hKh n p) (Prm.hbF n p) _ _ _)
  · have hV : (cP n p (WC n p) i).Vsel (AddrP.kdv n p a) (WpL n p Uin a i) = (WpL n p Uin a i)ᴴ := by
      rw [hkc]; exact ite_eq_right (by decide)
    rw [hV] at P1
    have hout' : GC n p Uin a (outC n p) = GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i)) := by
      rw [hout, hkc]; simp
    rw [hout', ← AddrT.cast_mod2, P1, Int.cast_natCast, ZMod.natCast_zmod_val,
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
      ColB.colRecsQB_eq]
    exact congrArg (fun w => dot w (AddrS.maskOf n p a)) (wordF₁_prepFamE (Prm.qQ n p) (Prm.K₂ n p)
      (Prm.Kh n p) (Prm.bF n p) (Prm.B n p) (Prm.ok n p).hrec (Prm.hKh n p) (Prm.hbF n p) _ _ _ _)
  · have hV : (cP n p (WC n p) i).Vsel (AddrP.kdv n p a) (WpL n p Uin a i) = (WpL n p Uin a i)ᴴ := by
      rw [hkc]; exact ite_eq_right (by decide)
    rw [hV] at P2
    have hout' : GC n p Uin a (outC n p) =
        GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i) + 1) := by
      rw [hout, hkc]; simp
    rw [hout', ← AddrT.cast_mod2, P2, Int.cast_natCast, ZMod.natCast_zmod_val,
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
      ColB.colRecsQB_eq]
    exact congrArg (fun w => dot w (AddrS.maskOf n p a)) (wordF₂_prepFamE (Prm.qQ n p) (Prm.K₂ n p)
      (Prm.Kh n p) (Prm.bF n p) (Prm.B n p) (Prm.ok n p).hrec (Prm.hKh n p) (Prm.hbF n p) _ _ _)

end Output

end AddrC

end Refined

end LinearQuerySynthesis
