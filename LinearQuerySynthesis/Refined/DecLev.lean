/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.DecRnd

set_option autoImplicit false

/-!
# The decoder program of one grid point: its values

For a fixed point of `Lev pg o` whose input words hold the registers of a grid point `z` (`LIn`):

* `wv_val`: the words `w_{u,h}` of the frequency `w = -z`;
* `pd_val`: after `j` rounds the multiplicities are those of the first `j` bits of
  `Decoder.decodeCounts`;
* **`ok_val`**: the acceptance word is `[decodeB (-z) ≠ none]`; **`u_val`**: the membership words are
  `[d_i ≠ 0]`; **`sd_val`**: the size word is `∑ d_i`, for the multiplicities `d` of
  `Decoder.decodeCounts (-z)`; `decodeB_some`: an accepted `w` decodes to the multiset of `d`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC Gauss GaussO Decoder

theorem count_countsMS {s : ℕ} (d : Fin s → ℕ) (i : Fin s) : (countsMS d).count i = d i := by
  classical
  unfold countsMS
  rw [Multiset.count_sum']
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Multiset.count_replicate, ite_eq_right hj])
    (by simp)]
  simp

theorem card_countsMS {s : ℕ} (d : Fin s → ℕ) : Multiset.card (countsMS d) = ∑ i, d i := by
  unfold countsMS
  simp [Multiset.card_sum]

theorem mem_countsMS {s : ℕ} (d : Fin s → ℕ) (i : Fin s) : i ∈ countsMS d ↔ d i ≠ 0 := by
  rw [← Multiset.count_ne_zero, count_countsMS]

namespace DPar

variable {D : DPar} {n : ℕ}

section Sem

variable (D) (n)

/-- The multiplicities after `j` rounds. -/
def Dj (w : BGrid D.L (fieldDeg n)) (j : ℕ) : VArr D.s :=
  (List.range j).foldl (decodeBit (bits n) (ofBits n) (label n D.s) D.L w) (VArr.ofFn fun _ => 0)

theorem Dj_succ (w : BGrid D.L (fieldDeg n)) (j : ℕ) :
    D.Dj n w (j + 1) = decodeBit (bits n) (ofBits n) (label n D.s) D.L w (D.Dj n w j) j := by
  unfold Dj
  rw [List.range_succ, List.foldl_append]
  rfl

theorem decodeCounts_eq' (w : BGrid D.L (fieldDeg n)) :
    decodeCounts (bits n) (ofBits n) (label n D.s) D.L w = (D.Dj n w (D.L + 1)).get := rfl

theorem bfh_le {t : ℕ} (H : Fin t → Fin (t + 1) → Fld n) (d : VArr D.s) (j : ℕ) (i : Fin D.s) :
    (bitFromHankel H (label n D.s) d j).get i ≤ d.get i + 2 ^ j := by
  unfold bitFromHankel
  simp only
  split
  · exact Nat.le_add_right _ _
  · rw [VArr.get_ofFn]; split_ifs
    · exact le_rfl
    · exact Nat.le_add_right _ _

theorem Dj_lt (w : BGrid D.L (fieldDeg n)) : ∀ j, ∀ i, (D.Dj n w j).get i < 2 ^ j
  | 0, i => by simp [Dj]
  | j + 1, i => by
    rw [Dj_succ, decodeBit]
    refine lt_of_le_of_lt (bfh_le D n _ _ _ _) ?_
    have := Dj_lt w j i
    rw [pow_succ]; omega

/-- The multiplicities of the decoder. -/
abbrev dF (z : BGrid D.L (fieldDeg n)) : VArr D.s := D.Dj n (-z) (D.L + 1)

end Sem

/-- The bound on the words of the decoder. -/
def XL (D : DPar) : ℕ := D.s * 2 ^ (D.L + 1) + 2 ^ D.es + D.L * D.m + D.L + D.m + 4

/-- The inputs of the decoder of one grid point. -/
structure LIn (D : DPar) (n : ℕ) (pg o : ℕ) (G : ℕ → ℤ) (z : BGrid D.L (fieldDeg n)) : Prop where
  lok : D.LOK n
  fix : IsFix (D.Lev pg o) G o
  hz0 : G pg = (z.1.val : ℤ)
  hz : ∀ (u : Fin D.L) (h : Fin (fieldDeg n)), G (pg + 1 + (u * D.m + h)) = ((z.2 u h).val : ℤ)
  heu : ∀ u, D.eu u = Refined.eu D.L (u + 1)
  hes : D.es = estar D.L
  hEu : ∀ u < D.L, D.eu u ≤ D.es
  hW : (D.XL : ℤ) * D.XL < 2 ^ (D.W - 1)

namespace LIn

variable {pg o : ℕ} {G : ℕ → ℤ} {z : BGrid D.L (fieldDeg n)} (S : D.LIn n pg o G z)
include S

theorem hmn : D.m = fieldDeg n := S.lok.fok.hm

/-! #### The parts of the fixed point -/

theorem fWv : IsFix (D.wvB pg) G o := S.fix.left.left.left
theorem fD0 : IsFix D.d0B G (o + D.nW) := fixBase S.fix.left.left.right (by simp [wvB])
theorem fRds : IsFix (D.rdsB o (D.L + 1)) G (D.oR0 o) :=
  fixBase S.fix.left.right (by simp [wvB, d0B]; ring)
theorem fFin : IsFix (D.finB pg o) G (D.oFi o) :=
  fixBase S.fix.right (by simp [wvB, d0B, rdsB_length]; ring)

omit S in
theorem rdsB_fix {base : ℕ} : ∀ j', IsFix (D.rdsB o j') G base → ∀ j < j',
    IsFix (D.rdB j o (D.pdR o j) (D.oR0 o + D.oRd j)) G (base + D.oRd j)
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | j' + 1, h, j, hj => by
    rw [rdsB] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
    · exact rdsB_fix j' h.left j hj'
    · subst hj'
      exact fixBase h.right (by rw [rdsB_length])

theorem fRd {j : ℕ} (hj : j < D.L + 1) :
    IsFix (D.rdB j o (D.pdR o j) (D.oR0 o + D.oRd j)) G (D.oR0 o + D.oRd j) :=
  rdsB_fix (D.L + 1) S.fRds j hj

/-! #### Bounds -/

omit S in
theorem XL_ge : D.s * 2 ^ (D.L + 1) + 2 ^ D.es + D.L * D.m + D.L + D.m + 4 ≤ D.XL := le_rfl

omit S in
theorem XL_L : D.L + D.m + 4 ≤ D.XL := by
  unfold XL; generalize D.s * 2 ^ (D.L + 1) = A; generalize 2 ^ D.es = B; omega

omit S in
theorem XL_s : D.s * 2 ^ (D.L + 1) ≤ D.XL := by
  unfold XL; generalize D.s * 2 ^ (D.L + 1) = A; generalize 2 ^ D.es = B; omega

omit S in
theorem XL_es : 2 ^ D.es ≤ D.XL := by
  unfold XL; generalize D.s * 2 ^ (D.L + 1) = A; generalize 2 ^ D.es = B; omega

omit S in
theorem XL_Lm : D.L * D.m + 2 ≤ D.XL := by
  unfold XL; generalize D.s * 2 ^ (D.L + 1) = A; generalize 2 ^ D.es = B; omega

theorem sq_le {X : ℕ} (hX : X ≤ D.XL) : (X : ℤ) * X < 2 ^ (D.W - 1) := by
  have : (X : ℤ) * X ≤ D.XL * D.XL := by
    have h := Nat.mul_le_mul hX hX
    exact_mod_cast h
  exact lt_of_le_of_lt this S.hW

/-! #### The registers of the frequency -/

theorem wv_val (u : Fin D.L) (h : Fin (fieldDeg n)) :
    G (o + (u * D.m + h)) = (wv (-z) u h : ℤ) := by
  have hh : (h : ℕ) < D.m := by rw [S.hmn]; exact h.2
  have hidx : (u : ℕ) * D.m + h < D.nW := by
    have : ((u : ℕ) + 1) * D.m ≤ D.L * D.m := Nat.mul_le_mul_right _ u.2
    rw [Nat.succ_mul] at this; unfold nW; omega
  rw [S.fWv.ofFn ⟨_, hidx⟩]
  obtain ⟨d1, -⟩ := dec2 (y := (u : ℕ)) hh
  simp only [d1, WExp.eval]
  have hZ : (var (pg + 1 + ((u : ℕ) * D.m + h))).eval G = ((z.2 u h).val : ℤ) := by
    simp only [WExp.eval]; exact S.hz u h
  have hlt := ZMod.val_lt (z.2 u h)
  have hpow : (2 : ℕ) ^ Refined.eu D.L (u + 1) ≤ 2 ^ D.es := by
    rw [← S.heu]; exact Nat.pow_le_pow_right (by norm_num) (S.hEu u u.2)
  have hxl := XL_es (D := D)
  rw [eqE_val (X := (D.XL : ℤ)) (by rw [hZ]; positivity)
    (by rw [hZ]; exact_mod_cast (show (z.2 u h).val ≤ D.XL from
      le_of_lt (lt_of_lt_of_le hlt (hpow.trans hxl))))
    (by simp [WExp.eval]) (by simp [WExp.eval]) S.hW]
  simp only [WExp.eval, S.hz u h, S.heu]
  unfold wv
  rw [dite_eq_left u.2, Prod.snd_neg, Pi.neg_apply, Pi.neg_apply, ZMod.neg_val]
  by_cases h0 : z.2 u h = 0
  · rw [h0]; simp
  · have hv : (z.2 u h).val ≠ 0 := fun hv => h0 ((ZMod.val_eq_zero _).1 hv)
    rw [ite_eq_right h0, ite_eq_right (show ¬ (((z.2 u h).val : ℤ) = 0) by exact_mod_cast hv)]
    rw [Nat.cast_sub hlt.le]
    push_cast
    ring

/-! #### The rounds -/

theorem pd_val : ∀ j, j ≤ D.L + 1 → ∀ i (hi : i < D.s),
    G (D.pdR o j + i) = ((D.Dj n (-z) j).get ⟨i, hi⟩ : ℤ)
  | 0, _, i, hi => by
    have := S.fD0.ofFn ⟨i, hi⟩
    simp only [WExp.eval] at this
    simp [pdR, this, Dj]
  | j + 1, hj, i, hi => by
    have R : D.RIn n j o (D.pdR o j) (D.oR0 o + D.oRd j) G (-z) (D.Dj n (-z) j) :=
      { lok := S.lok
        fix := S.fRd (by omega)
        hw := fun u hu h => by
          rw [Nat.add_assoc]; exact S.wv_val ⟨u, hu⟩ h
        hd := pd_val j (by omega)
        hW := S.sq_le (by
          have h1 : D.tt j ≤ D.L := (min_le_right _ _).trans (Nat.div_le_self _ _)
          have h2 : D.L + 1 + D.m ≤ D.XL := by have := XL_L (D := D); omega
          exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1 1) _) h2) }
    rw [pdR, R.d_val hi, ← Dj_succ]

/-! #### The final block -/


theorem fF0 : IsFix [sumF D.s fun i => var (D.pdR o (D.L + 1) + i),
    sumF (D.L + 1) fun v => eqE D.W (var (D.pSd o)) (cst (v : ℕ)),
    D.dvE (add (var pg) (var (D.pSd o))) D.es] G (D.oFi o) :=
  S.fFin.left.left.left
theorem fCu : IsFix (D.cuB pg o) G (D.oCu o) := fixBase S.fFin.left.left.right (by simp)
theorem fOk : IsFix [eqE D.W (add (add (sub (cst 1) (var (D.pLe o))) (sub (cst 1) (var (D.pC0 o))))
    (sumF D.nW fun w => sub (cst 1) (var (D.oCu o + w)))) (cst 0)] G (D.pOk o) :=
  fixBase S.fFin.left.right (by simp [cuB]; ring)
theorem fU : IsFix (List.ofFn fun i : Fin D.s =>
    sub (cst 1) (eqE D.W (var (D.pdR o (D.L + 1) + i)) (cst 0))) G (D.oU o) :=
  fixBase S.fFin.right (by simp [cuB]; ring)

omit S in
theorem d_lt (i : Fin D.s) : ((D.dF n z).get i : ℤ) < 2 ^ (D.L + 1) := by
  exact_mod_cast Dj_lt (D := D) n (-z) (D.L + 1) i

/-- **The size word.** -/
theorem sd_val : G (D.pSd o) = ∑ i : Fin D.s, ((D.dF n z).get i : ℤ) := by
  have := S.fF0 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero, sumF_eval, WExp.eval] at this
  rw [this, ← Fin.sum_univ_eq_sum_range (fun i => G (D.pdR o (D.L + 1) + i))]
  exact Finset.sum_congr rfl fun i _ => S.pd_val (D.L + 1) le_rfl i i.2

omit S in
theorem sd_le : ∑ i : Fin D.s, ((D.dF n z).get i : ℤ) ≤ D.s * 2 ^ (D.L + 1) := by
  calc ∑ i : Fin D.s, ((D.dF n z).get i : ℤ) ≤ ∑ _i : Fin D.s, (2 ^ (D.L + 1) : ℤ) :=
        Finset.sum_le_sum fun i _ => (d_lt (D := D) (n := n) (z := z) i).le
    _ = D.s * 2 ^ (D.L + 1) := by simp

omit S in
theorem sd_nonneg : 0 ≤ ∑ i : Fin D.s, ((D.dF n z).get i : ℤ) :=
  Finset.sum_nonneg fun i _ => by positivity

theorem le_val : G (D.pLe o) = if ∑ i : Fin D.s, (D.dF n z).get i ≤ D.L then 1 else 0 := by
  have := S.fF0 1 (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, sumF_eval] at this
  rw [show D.oFi o + 1 = D.pLe o from rfl] at this
  rw [this]
  have hX : ∀ v ∈ Finset.range (D.L + 1), (eqE D.W (var (D.pSd o)) (cst (v : ℕ))).eval G =
      if (∑ i : Fin D.s, (D.dF n z).get i) = v then 1 else 0 := fun v hv => by
    have hv' := Finset.mem_range.1 hv
    rw [eqE_val (X := (D.XL : ℤ)) (by simp only [WExp.eval]; rw [S.sd_val]; exact (sd_nonneg (D := D) (n := n) (z := z)))
      (by simp only [WExp.eval]; rw [S.sd_val]; exact (sd_le (D := D) (n := n) (z := z)).trans (by
        exact_mod_cast (XL_s (D := D))))
      (by simp [WExp.eval]) (by
        simp only [WExp.eval]; exact_mod_cast (show v ≤ D.XL by have := XL_L (D := D); omega)) S.hW]
    have e : (∑ i : Fin D.s, ((D.dF n z).get i : ℤ)) = ((∑ i, (D.dF n z).get i : ℕ) : ℤ) := by
      push_cast; rfl
    simp only [WExp.eval, S.sd_val, e, Nat.cast_inj]
  rw [Finset.sum_congr rfl hX, Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  by_cases h : ∑ i : Fin D.s, (D.dF n z).get i ≤ D.L
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

theorem c0_val : G (D.pC0 o) =
    if ((z.1.val + ∑ i : Fin D.s, (D.dF n z).get i : ℕ) : ℤ) % 2 ^ D.es = 0 then 1 else 0 := by
  have := S.fF0 2 (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [show D.oFi o + 2 = D.pC0 o from rfl] at this
  rw [this, dvE_val D (by simp only [WExp.eval]; rw [S.hz0, S.sd_val]; positivity)
    (by have := S.sq_le (X := 2 ^ D.es) (XL_es (D := D)); push_cast at this; exact this)]
  have e : (z.1.val : ℤ) + ∑ i : Fin D.s, ((D.dF n z).get i : ℤ) =
      ((z.1.val + ∑ i, (D.dF n z).get i : ℕ) : ℤ) := by push_cast; rfl
  simp only [WExp.eval, S.hz0, S.sd_val, e]

theorem cu_val (u : Fin D.L) (h : Fin (fieldDeg n)) :
    G (D.oCu o + (u * D.m + h)) =
      if (((z.2 u h).val + ∑ i : Fin D.s, (D.dF n z).get i *
        bitB (L := D.L) (bits n) (label n D.s) i u h : ℕ) : ℤ) % 2 ^ Refined.eu D.L (u + 1) = 0
        then 1 else 0 := by
  have hh : (h : ℕ) < D.m := by rw [S.hmn]; exact h.2
  have hidx : (u : ℕ) * D.m + h < D.nW := by
    have : ((u : ℕ) + 1) * D.m ≤ D.L * D.m := Nat.mul_le_mul_right _ u.2
    rw [Nat.succ_mul] at this; unfold nW; omega
  rw [S.fCu.ofFn ⟨_, hidx⟩]
  obtain ⟨d1, d2⟩ := dec2 (y := (u : ℕ)) hh
  simp only [d1, d2]
  have hsum : (add (var (pg + 1 + (u * D.m + h))) (sumF D.s fun i =>
      mul (cst (D.bn u h i)) (var (D.pdR o (D.L + 1) + i)))).eval G =
      (((z.2 u h).val + ∑ i : Fin D.s, (D.dF n z).get i *
        bitB (L := D.L) (bits n) (label n D.s) i u h : ℕ) : ℤ) := by
    simp only [WExp.eval, sumF_eval]
    rw [S.hz u h, ← Fin.sum_univ_eq_sum_range (fun i => D.bn u h i * G (D.pdR o (D.L + 1) + i))]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S.pd_val (D.L + 1) le_rfl i i.2, S.lok.hbn, bitB, GFB.bits_val, label_eq]
    simp only [Fin.eta]
    rw [show 2 * ((u : ℕ) + 1) - 1 = 2 * u + 1 by omega]
    ring
  rw [dvE_val D (by rw [hsum]; positivity)
    (by have := S.sq_le (X := 2 ^ D.eu u) (by
          have h1 : 2 ^ D.eu u ≤ 2 ^ D.es := Nat.pow_le_pow_right (by norm_num) (S.hEu u u.2)
          exact h1.trans (XL_es (D := D)))
        push_cast at this; exact this), hsum, S.heu]

/-! #### The acceptance and the memberships -/

omit S in
theorem zmod_eq_neg {N : ℕ} [NeZero N] (a : ℕ) (b : ZMod N) :
    (a : ZMod N) = -b ↔ (b.val + a) % N = 0 := by
  rw [eq_neg_iff_add_eq_zero]
  conv_lhs => rw [← ZMod.natCast_zmod_val b, ← Nat.cast_add]
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, add_comm]

omit S in
/-- **The frequency check**: the multiset of `d` has frequency `-z` exactly when the degree
register and every register `(u, h)` of `z` plus the frequency vanish. -/
theorem freq_iff (d : Fin D.s → ℕ) :
    msFreqB (L := D.L) (bits n) (label n D.s) (countsMS d) = -z ↔
      (z.1.val + ∑ i, d i) % 2 ^ estar D.L = 0 ∧
      ∀ (u : Fin D.L) (h : Fin (fieldDeg n)),
        ((z.2 u h).val + ∑ i, d i * bitB (L := D.L) (bits n) (label n D.s) i u h) %
          2 ^ Refined.eu D.L (u + 1) = 0 := by
  rw [Prod.ext_iff]
  simp only [Prod.fst_neg, Prod.snd_neg, msFreqB_fst, card_countsMS]
  rw [show ((∑ i, d i : ℕ) : ZMod (2 ^ estar D.L)) = -z.1 ↔ _ from zmod_eq_neg _ _]
  apply and_congr Iff.rfl
  rw [funext_iff]
  apply forall_congr'
  intro u
  rw [funext_iff]
  apply forall_congr'
  intro h
  rw [Pi.neg_apply, Pi.neg_apply, msFreqB_snd, msFreqB_snd_count]
  simp only [count_countsMS]
  have : NeZero (2 ^ Refined.eu D.L ((u : ℕ) + 1)) := ⟨by positivity⟩
  exact zmod_eq_neg _ _

theorem cu01 (w : ℕ) (hw : w < D.nW) : G (D.oCu o + w) = 0 ∨ G (D.oCu o + w) = 1 := by
  have hm : 0 < D.m := by rw [S.hmn]; exact one_le_fieldDeg n
  have hu : w / D.m < D.L := by unfold nW at hw; exact Nat.div_lt_of_lt_mul (by linarith)
  have hh : w % D.m < fieldDeg n := by rw [← S.hmn]; exact Nat.mod_lt _ hm
  have := S.cu_val ⟨w / D.m, hu⟩ ⟨w % D.m, hh⟩
  simp only [Fin.val_mk] at this
  rw [show w / D.m * D.m + w % D.m = w from Nat.div_add_mod' w D.m] at this
  rw [this]; exact ite01 _

/-- **The acceptance word**: `[decodeB (-z) ≠ none]`. -/
theorem ok_val : G (D.pOk o) =
    if (decodeB (bits n) (ofBits n) (label n D.s) D.L (-z)).isSome then 1 else 0 := by
  have := S.fOk 0 (by simp)
  simp only [Nat.add_zero, List.getElem_singleton] at this
  rw [this]
  have hle01 := S.le_val
  have hc001 := S.c0_val
  have hle : 0 ≤ 1 - G (D.pLe o) ∧ 1 - G (D.pLe o) ≤ 1 := by rw [hle01]; split_ifs <;> norm_num
  have hc0 : 0 ≤ 1 - G (D.pC0 o) ∧ 1 - G (D.pC0 o) ≤ 1 := by rw [hc001]; split_ifs <;> norm_num
  have hcu : ∀ w ∈ Finset.range D.nW, 0 ≤ 1 - G (D.oCu o + w) ∧ 1 - G (D.oCu o + w) ≤ 1 :=
    fun w hw => by rcases S.cu01 w (Finset.mem_range.1 hw) with h | h <;> rw [h] <;> norm_num
  have hsum0 : 0 ≤ ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) :=
    Finset.sum_nonneg fun w hw => (hcu w hw).1
  have hsum1 : ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) ≤ D.nW := by
    calc ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) ≤ ∑ _w ∈ Finset.range D.nW, (1 : ℤ) :=
          Finset.sum_le_sum fun w hw => (hcu w hw).2
      _ = D.nW := by simp
  have hbad : (add (add (sub (cst 1) (var (D.pLe o))) (sub (cst 1) (var (D.pC0 o))))
      (sumF D.nW fun w => sub (cst 1) (var (D.oCu o + w)))).eval G =
      (1 - G (D.pLe o)) + (1 - G (D.pC0 o)) + ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) := by
    simp only [WExp.eval, sumF_eval]
  have hX : (D.nW : ℤ) + 2 ≤ D.XL := by
    exact_mod_cast (show D.nW + 2 ≤ D.XL from XL_Lm (D := D))
  rw [eqE_val (X := (D.XL : ℤ)) (by rw [hbad]; linarith [hle.1, hc0.1])
    (by rw [hbad]; linarith [hle.2, hc0.2]) (by simp [WExp.eval])
    (by simp [WExp.eval]) S.hW, hbad]
  simp only [WExp.eval]
  -- the decoder side
  unfold decodeB
  simp only
  rw [decodeCounts_eq']
  have hiff : (1 - G (D.pLe o)) + (1 - G (D.pC0 o)) +
      ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) = 0 ↔
      (Multiset.card (countsMS (D.dF n z).get) ≤ D.L ∧
        msFreqB (L := D.L) (bits n) (label n D.s) (countsMS (D.dF n z).get) = -z) := by
    rw [freq_iff, card_countsMS]
    have e1 : 1 - G (D.pLe o) = 0 ↔ ∑ i, (D.dF n z).get i ≤ D.L := by
      rw [hle01]; split_ifs with h <;> simp [h]
    have e2 : 1 - G (D.pC0 o) = 0 ↔ (z.1.val + ∑ i, (D.dF n z).get i) % 2 ^ estar D.L = 0 := by
      rw [hc001, S.hes]; split_ifs with h
      · simp only [sub_self, true_iff]; exact_mod_cast h
      · simp only [sub_zero, one_ne_zero, false_iff]; intro h'; exact h (by exact_mod_cast h')
    have e3 : ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) = 0 ↔
        ∀ (u : Fin D.L) (h : Fin (fieldDeg n)), ((z.2 u h).val + ∑ i, (D.dF n z).get i *
          bitB (L := D.L) (bits n) (label n D.s) i u h) % 2 ^ Refined.eu D.L (u + 1) = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun w hw => (hcu w hw).1)]
      constructor
      · intro H u h
        have hidx : (u : ℕ) * D.m + h < D.nW := by
          have hh : (h : ℕ) < D.m := by rw [S.hmn]; exact h.2
          have : ((u : ℕ) + 1) * D.m ≤ D.L * D.m := Nat.mul_le_mul_right _ u.2
          rw [Nat.succ_mul] at this; unfold nW; omega
        have := H _ (Finset.mem_range.2 hidx)
        rw [S.cu_val u h] at this
        by_contra hc
        rw [ite_eq_right (fun h' => hc (by exact_mod_cast h'))] at this
        simp at this
      · intro H w hw
        have hm : 0 < D.m := by rw [S.hmn]; exact one_le_fieldDeg n
        have hw' := Finset.mem_range.1 hw
        have hu : w / D.m < D.L := by unfold nW at hw'; exact Nat.div_lt_of_lt_mul (by linarith)
        have hh : w % D.m < fieldDeg n := by rw [← S.hmn]; exact Nat.mod_lt _ hm
        have := S.cu_val ⟨w / D.m, hu⟩ ⟨w % D.m, hh⟩
        simp only [Fin.val_mk] at this
        rw [show w / D.m * D.m + w % D.m = w from Nat.div_add_mod' w D.m] at this
        rw [this, ite_eq_left (by exact_mod_cast H ⟨w / D.m, hu⟩ ⟨w % D.m, hh⟩)]
        simp
    constructor
    · intro h0
      have a1 : 1 - G (D.pLe o) = 0 := by linarith [hle.1, hc0.1]
      have a2 : 1 - G (D.pC0 o) = 0 := by linarith [hle.1, hc0.1]
      have a3 : ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) = 0 := by linarith [hle.1, hc0.1]
      exact ⟨e1.1 a1, e2.1 a2, e3.1 a3⟩
    · rintro ⟨a1, a2, a3⟩
      rw [e1.2 a1, e2.2 a2, e3.2 a3]; ring
  by_cases hc : Multiset.card (countsMS (D.dF n z).get) ≤ D.L ∧
      msFreqB (L := D.L) (bits n) (label n D.s) (countsMS (D.dF n z).get) = -z
  · have h0 := hiff.2 hc
    simp only [dF] at hc
    rw [ite_eq_left hc]
    simp only [h0, Option.isSome_some, ite_true]
  · have h0 : ¬ ((1 - G (D.pLe o)) + (1 - G (D.pC0 o)) +
        ∑ w ∈ Finset.range D.nW, (1 - G (D.oCu o + w)) = 0) := fun h => hc (hiff.1 h)
    simp only [dF] at hc
    rw [ite_eq_right hc]
    simp only [h0, Option.isSome_none, ite_false]
    rfl

/-- **The membership words**: `[d_i ≠ 0]`. -/
theorem u_val {i : ℕ} (hi : i < D.s) :
    G (D.oU o + i) = if (D.dF n z).get ⟨i, hi⟩ = 0 then 0 else 1 := by
  rw [S.fU.ofFn ⟨i, hi⟩]
  simp only [WExp.eval]
  have hd := S.pd_val (D.L + 1) le_rfl i hi
  rw [eqE_val (X := (D.XL : ℤ)) (by simp only [WExp.eval]; rw [hd]; positivity)
    (by simp only [WExp.eval]; rw [hd]
        exact (d_lt (D := D) (n := n) (z := z) ⟨i, hi⟩).le.trans (by
          exact_mod_cast (show 2 ^ (D.L + 1) ≤ D.XL from
            le_trans (Nat.le_mul_of_pos_left _ (by omega)) (XL_s (D := D)))))
    (by simp [WExp.eval]) (by simp [WExp.eval]) S.hW]
  simp only [WExp.eval, hd, Nat.cast_eq_zero]
  split_ifs <;> norm_num

omit S in
/-- An accepted grid point decodes to the multiset of the multiplicities. -/
theorem decodeB_some {μ : Multiset (Fin D.s)}
    (h : decodeB (bits n) (ofBits n) (label n D.s) D.L (-z) = some μ) :
    μ = countsMS (D.dF n z).get := by
  unfold decodeB at h
  simp only at h
  rw [decodeCounts_eq'] at h
  split_ifs at h
  exact (Option.some_injective _ h).symm

end LIn

end DPar

end DecC

end Refined

end LinearQuerySynthesis
