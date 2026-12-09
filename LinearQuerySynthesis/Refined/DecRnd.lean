/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.DecCol
import LinearQuerySynthesis.Refined.Decoder
import LinearQuerySynthesis.Refined.DecoderGF

set_option autoImplicit false

/-!
# A round of the decoder program: its values

For a fixed point of `rdB j pw pd o` whose inputs hold the registers of a frequency `w` and the
multiplicities `d` (`RIn`):

* `s_val`: the power-sum words hold the bits of `psum so k` (`k = 1, …, 2t`), `so` the field
  elements of the parities of round `j` of `Decoder.decodeBit`;
* `col_val`: the matrix and pivot count after the column blocks `0, …, c - 1` are those of
  `GaussO.stc H c` for the Hankel matrix `H` of the power sums; `fd_val`: the flag of column `k` is
  `[k is a pivot column of rref H]`;
* **`d_val`**: the new multiplicities are those of `Decoder.decodeBit`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC Gauss GaussO Decoder

/-- The label `α_i = i + 1` of `𝔽_{2^m}`, for every `i`. -/
def lab (n i : ℕ) : Fld n := GF2.GF.ofNat' (i + 1)

theorem label_eq (n s : ℕ) (i : Fin s) : label n s i = lab n i := rfl

/-- `(X mod 2^{j+1}) / 2^j` is bit `j` of `X`. -/
theorem emod_div_two_pow (X : ℤ) (j : ℕ) : X % 2 ^ (j + 1) / 2 ^ j = X / 2 ^ j % 2 := by
  have hp : (0 : ℤ) < 2 ^ j := by positivity
  have h1 : X / 2 ^ (j + 1) = X / 2 ^ j / 2 := by
    rw [pow_succ, Int.ediv_ediv_of_nonneg hp.le]
  have h2 : X % 2 ^ (j + 1) = X + (-2 * (X / 2 ^ j / 2)) * 2 ^ j := by
    have := Int.emod_add_ediv_mul X (2 ^ (j + 1))
    rw [h1] at this
    rw [pow_succ] at this ⊢
    linarith
  rw [h2, Int.add_mul_ediv_right _ _ hp.ne']
  have := Int.emod_add_ediv_mul (X / 2 ^ j) 2
  linarith

namespace DPar

variable {D : DPar} {n : ℕ}

/-- The constants of `D` are the bits of the labels of `𝔽_{2^m}`. -/
structure LOK (D : DPar) (n : ℕ) : Prop where
  fok : D.FOK n
  hbn : ∀ u h i, D.bn u h i = GFB.bz n (lab n i ^ (2 * u + 1)) h
  hca : ∀ i k h, D.ca i k h = GFB.bz n (lab n i ^ k) h
  hcm : ∀ i b v h, D.cm i b v h = GFB.bz n (lab n i ^ b * GFB.e n v) h

section Sem

variable (D) (n)

/-- The field elements of the parities of round `j`. -/
def soR (w : BGrid D.L (fieldDeg n)) (d : VArr D.s) (j : ℕ) : ℕ → Fld n :=
  fun u => ofBits n fun h => parity (bits n) (label n D.s) w d.get j u h

/-- The Hankel matrix of round `j`. -/
def HR (w : BGrid D.L (fieldDeg n)) (d : VArr D.s) (j : ℕ) :
    Fin (D.tt j) → Fin (D.tt j + 1) → Fld n :=
  hankel (fun k => (Array.ofFn (n := 2 * D.tt j + 2) fun k => psum (D.soR n w d j) k).getD k 0)
    (D.tt j)

theorem decodeBit_eq (w : BGrid D.L (fieldDeg n)) (d : VArr D.s) (j : ℕ) :
    decodeBit (bits n) (ofBits n) (label n D.s) D.L w d j =
      bitFromHankel (D.HR n w d j) (label n D.s) d j := rfl

theorem HR_apply (w : BGrid D.L (fieldDeg n)) (d : VArr D.s) (j : ℕ) (x : Fin (D.tt j))
    (y : Fin (D.tt j + 1)) : D.HR n w d j x y = psum (D.soR n w d j) (x + y + 1) := by
  unfold HR hankel
  have : (x : ℕ) + y + 1 < 2 * D.tt j + 2 := by have := x.2; have := y.2; omega
  simp [Array.getD, this]

end Sem

/-- The inputs of a round. -/
structure RIn (D : DPar) (n : ℕ) (j pw pd o : ℕ) (G : ℕ → ℤ) (w : BGrid D.L (fieldDeg n))
    (d : VArr D.s) : Prop where
  lok : D.LOK n
  fix : IsFix (D.rdB j pw pd o) G o
  hw : ∀ u < D.L, ∀ h : Fin (fieldDeg n), G (pw + u * D.m + h) = (wv w u h : ℤ)
  hd : ∀ i (hi : i < D.s), G (pd + i) = (d.get ⟨i, hi⟩ : ℤ)
  hW : ((D.tt j + 1 + D.m : ℕ) : ℤ) * ((D.tt j + 1 + D.m : ℕ) : ℤ) < 2 ^ (D.W - 1)

namespace RIn

variable {j pw pd o : ℕ} {G : ℕ → ℤ} {w : BGrid D.L (fieldDeg n)} {d : VArr D.s}
  (S : D.RIn n j pw pd o G w d)
include S

theorem hmn : D.m = fieldDeg n := S.lok.fok.hm

/-! #### The parts of the fixed point -/

theorem fS : IsFix (D.sB j pw pd o) G o := S.fix.left.left.left.left.left.left.left.left
theorem f0 : IsFix [cst 0] G (o + D.nS j) :=
  fixBase S.fix.left.left.left.left.left.left.left.right (by simp [sB])
theorem fCols : IsFix (D.colsB j o (D.tt j + 1)) G (o + D.nS j + 1) :=
  fixBase S.fix.left.left.left.left.left.left.right (by simp [sB]; ring)
theorem fAp : IsFix (D.apB j o) G (D.oT j o) :=
  fixBase S.fix.left.left.left.left.left.right (by simp [sB, colsB_length]; ring)
theorem fFn : IsFix (D.fnB j o) G (D.oFn j o) :=
  fixBase S.fix.left.left.left.left.right (by simp [sB, colsB_length, apB]; ring)
theorem fE2 : IsFix (D.e2B j o) G (D.oE2 j o) :=
  fixBase S.fix.left.left.left.right (by simp [sB, colsB_length, apB, fnB]; ring)
theorem fZ : IsFix (D.zB j o) G (D.oZ j o) :=
  fixBase S.fix.left.left.right (by simp [sB, colsB_length, apB, fnB, e2B]; ring)
theorem fH : IsFix (D.hB j o) G (D.oH j o) :=
  fixBase S.fix.left.right (by simp [sB, colsB_length, apB, fnB, e2B, zB]; ring)
theorem fD : IsFix (D.dB j pd o) G (D.oD j o) :=
  fixBase S.fix.right (by simp [sB, colsB_length, apB, fnB, e2B, zB, hB]; ring)

omit S in
theorem colsB_fix {base : ℕ} : ∀ c', IsFix (D.colsB j o c') G base → ∀ c < c',
    IsFix (D.colB (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c)) G (base + c * D.nCol (D.tt j))
  | 0, _, c, hc => absurd hc (Nat.not_lt_zero _)
  | c' + 1, h, c, hc => by
    rw [colsB] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc' | hc'
    · exact colsB_fix c' h.left c hc'
    · subst hc'
      exact fixBase h.right (by rw [colsB_length])

theorem fCol {c : ℕ} (hc : c < D.tt j + 1) :
    IsFix (D.colB (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c)) G (D.oCl j o c) :=
  fixBase (colsB_fix (D.tt j + 1) S.fCols c hc) (by unfold oCl; ring)

/-! #### The power sums -/

omit S in
theorem tt_le_L : D.tt j ≤ D.L := (min_le_right _ _).trans (Nat.div_le_self _ _)

theorem parity_bz (u : ℕ) (hu : u < D.L) (h : Fin (fieldDeg n)) :
    GFB.bz n (D.soR n w d j u) h =
      ((wv w u h : ℤ) - ∑ i ∈ Finset.range D.s, D.bn u h i * G (pd + i)) / 2 ^ j % 2 := by
  have _ := hu  -- not needed by this proof; kept in the statement
  unfold soR
  rw [GFB.bz_ofBits _ h.2]
  unfold parity
  rw [ZMod.val_intCast, emod_div_two_pow]
  simp only [Fin.eta, Nat.cast_ofNat]
  rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
  congr 3
  rw [← Fin.sum_univ_eq_sum_range (fun i => D.bn u h i * G (pd + i)) D.s]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.hd i i.2, S.lok.hbn, bitN, GFB.bits_val, label_eq]
  simp only [Fin.eta]
  ring

theorem s_val : ∀ (k : ℕ), 1 ≤ k → k ≤ 2 * D.tt j → ∀ (h : ℕ), h < D.m →
    G (o + ((k - 1) * D.m + h)) = GFB.bz n (psum (D.soR n w d j) k) h := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hk h hh
    have hidx : (k - 1) * D.m + h < D.nS j := by
      have : (k - 1 + 1) * D.m ≤ (2 * D.tt j) * D.m := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; unfold nS; omega
    rw [S.fS.ofFn ⟨_, hidx⟩]
    obtain ⟨d1, d2⟩ := dec2 (y := k - 1) hh
    simp only [d1, d2]
    rw [psum]
    rw [dite_eq_right (by omega)]
    by_cases hodd : (k - 1) % 2 = 0
    · rw [ite_eq_left hodd, ite_eq_left (by omega)]
      rw [bitE_val]
      simp only [WExp.eval, sumF_eval]
      have hu : (k - 1) / 2 < D.L := by have := tt_le_L (D := D) (j := j); omega
      have hhn : h < fieldDeg n := by rw [← S.hmn]; exact hh
      have := S.parity_bz ((k - 1) / 2) hu ⟨h, hhn⟩
      simp only at this
      rw [show k / 2 = (k - 1) / 2 by omega, this, S.hw _ hu ⟨h, hhn⟩]
    · rw [ite_eq_right hodd, ite_eq_right (by omega)]
      have hk2 : 1 ≤ k / 2 := by omega
      have hp : ∀ v < D.m, G (o + ((k - 1 + 1) / 2 - 1) * D.m + v) =
          GFB.bz n (psum (D.soR n w d j) (k / 2)) v := fun v hv => by
        rw [show (k - 1 + 1) / 2 - 1 = k / 2 - 1 by omega, Nat.add_assoc]
        exact ih (k / 2) (by omega) hk2 (by omega) v hv
      rw [mulE_val S.lok.fok hp hp, sq]

/-! #### The column sweep -/

/-- **The matrix and pivot count before column `c`.** -/
theorem col_val : ∀ c, c ≤ D.tt j + 1 →
    (∀ (x : Fin (D.tt j)) (y : Fin (D.tt j + 1)) (h : ℕ), h < D.m →
      G (D.pMc j o c x y h) = GFB.bz n ((stc (D.HR n w d j) c).M x y) h) ∧
    G (D.prc j o c) = (stc (D.HR n w d j) c).piv.length
  | 0, _ => by
    refine ⟨fun x y h hh => ?_, ?_⟩
    · simp only [pMc, ite_true, stc_zero]
      rw [D.HR_apply n w d j x y]
      have := S.s_val ((x : ℕ) + y + 1) (by omega) (by have := x.2; have := y.2; omega) h hh
      rw [show (x : ℕ) + y + 1 - 1 = x + y by omega] at this
      rw [Nat.add_assoc]; exact this
    · simp only [prc, ite_true, stc_zero, List.length_nil, Nat.cast_zero]
      have := S.f0 0 (by simp)
      simpa [WExp.eval] using this
  | c + 1, hc => by
    obtain ⟨hM, hr⟩ := col_val c (by omega)
    have C : D.CIn n (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c) G (stc (D.HR n w d j) c) :=
      { fok := S.lok.fok
        fix := S.fCol (by omega)
        hc := by omega
        hM := hM
        hr := hr
        hrt := stc_len _ c
        hW := S.hW }
    have hs := stc_succ (D.HR n w d j) (show c < D.tt j + 1 by omega)
    refine ⟨fun x y h hh => ?_, ?_⟩
    · simp only [pMc, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hs, ← C.nw_val x y hh]
      congr 1; ring
    · simp only [prc, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hs, C.ro_val]

/-- The flag of column `k`: `[k is a pivot column of rref H]`. -/
theorem fd_val {k : ℕ} (hk : k < D.tt j + 1) :
    G (oFd (D.tt j) (D.oCl j o k)) =
      if (⟨k, hk⟩ : Fin (D.tt j + 1)) ∈ (rref (D.HR n w d j)).piv then 1 else 0 := by
  obtain ⟨hM, hr⟩ := S.col_val k (by omega)
  have C : D.CIn n (D.tt j) (D.pMc j o k) (D.prc j o k) k (D.oCl j o k) G (stc (D.HR n w d j) k) :=
    { fok := S.lok.fok
      fix := S.fCol hk
      hc := hk
      hM := hM
      hr := hr
      hrt := stc_len _ k
      hW := S.hW }
  rw [C.fd_val]
  have := mem_rref_piv (D.HR n w d j) ⟨k, hk⟩
  simp only at this
  by_cases hf : Fnd (stc (D.HR n w d j) k) ⟨k, hk⟩
  · rw [ite_eq_left hf, ite_eq_left (this.2 hf)]
  · rw [ite_eq_right hf, ite_eq_right (fun h => hf (this.1 h))]

/-! #### The first column without a pivot -/

theorem ap_val : ∀ k, k ≤ D.tt j + 1 → G (D.oT j o + k) =
    if ∀ k' : Fin (D.tt j + 1), (k' : ℕ) < k → k' ∈ (rref (D.HR n w d j)).piv then 1 else 0
  | 0, _ => by
    have := S.fAp.ofFn ⟨0, by omega⟩
    simp only [ite_true, WExp.eval, Nat.add_zero] at this
    rw [Nat.add_zero, this, ite_eq_left (fun k' h => absurd h (Nat.not_lt_zero _))]
  | k + 1, hk => by
    have := S.fAp.ofFn ⟨k + 1, by omega⟩
    simp only [Nat.add_one_ne_zero, ite_false, WExp.eval, Nat.add_sub_cancel] at this
    rw [this, show D.oT j o + (k + 1) - 1 = D.oT j o + k by omega, ap_val k (by omega),
      S.fd_val (show k < D.tt j + 1 by omega)]
    by_cases hb : ∀ k' : Fin (D.tt j + 1), (k' : ℕ) < k → k' ∈ (rref (D.HR n w d j)).piv
    · rw [ite_eq_left hb]
      by_cases hk' : (⟨k, by omega⟩ : Fin (D.tt j + 1)) ∈ (rref (D.HR n w d j)).piv
      · rw [ite_eq_left hk', ite_eq_left (show ∀ k' : Fin (D.tt j + 1), (k' : ℕ) < k + 1 →
          k' ∈ (rref (D.HR n w d j)).piv from fun k' h => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
          · exact hb k' h'
          · have : k' = ⟨k, by omega⟩ := Fin.ext h'
            rw [this]; exact hk')]; ring
      · rw [ite_eq_right hk', ite_eq_right (show ¬ ∀ k' : Fin (D.tt j + 1), (k' : ℕ) < k + 1 →
          k' ∈ (rref (D.HR n w d j)).piv from fun h => hk' (h ⟨k, by omega⟩ (by simp)))]; ring
    · rw [ite_eq_right hb, ite_eq_right (show ¬ ∀ k' : Fin (D.tt j + 1), (k' : ℕ) < k + 1 →
        k' ∈ (rref (D.HR n w d j)).piv from fun h => hb fun k' h' => h k' (by omega))]; ring

omit S in
theorem find_iff {q : ℕ} (p : Fin q → Bool) (k : Fin q) :
    (List.finRange q).find? p = some k ↔ p k = true ∧ ∀ k' : Fin q, k' < k → p k' = false := by
  constructor
  · intro h
    obtain ⟨h1, i, hi, hik, hb⟩ := List.find?_eq_some_iff_getElem.1 h
    rw [List.getElem_finRange] at hik
    have hi' : i = k := by rw [← hik]; rfl
    refine ⟨h1, fun k' hk' => ?_⟩
    have := hb k' (by rw [hi']; exact hk')
    rw [List.getElem_finRange] at this
    simpa using this
  · rintro ⟨h1, h2⟩
    exact find_finRange_some p k h1 h2

/-- The first column without a pivot. -/
def kf (w : BGrid D.L (fieldDeg n)) (d : VArr D.s) (j : ℕ) : Option (Fin (D.tt j + 1)) :=
  (List.finRange (D.tt j + 1)).find? (fun c => decide (c ∉ (rref (D.HR n w d j)).piv))

omit S in
theorem kf_iff (k : Fin (D.tt j + 1)) : kf (n := n) w d j = some k ↔
    (∀ k' : Fin (D.tt j + 1), k' < k → k' ∈ (rref (D.HR n w d j)).piv) ∧
      k ∉ (rref (D.HR n w d j)).piv := by
  unfold kf
  rw [find_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k' hk' => by have := h2 k' hk'; simpa using this, by simpa using h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa using h2, fun k' hk' => by simp [h1 k' hk']⟩

theorem fn_val (k : Fin (D.tt j + 1)) :
    G (D.oFn j o + k) = if kf (n := n) w d j = some k then 1 else 0 := by
  rw [S.fFn.ofFn k]
  simp only [WExp.eval]
  rw [S.ap_val k (by omega), S.fd_val k.2]
  simp only [Fin.eta]
  have hiff := kf_iff (D := D) (n := n) (j := j) (w := w) (d := d) k
  by_cases h1 : ∀ k' : Fin (D.tt j + 1), (k' : ℕ) < k → k' ∈ (rref (D.HR n w d j)).piv
  · rw [ite_eq_left h1]
    by_cases h2 : k ∈ (rref (D.HR n w d j)).piv
    · rw [ite_eq_left h2, ite_eq_right (fun h => (hiff.1 h).2 h2)]; ring
    · rw [ite_eq_right h2, ite_eq_left (hiff.2 ⟨fun k' hk' => h1 k' hk', h2⟩)]; ring
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 fun k' hk' => (hiff.1 h).1 k' hk')]; ring

/-! #### The locator values -/

omit S in
theorem neg_two (x : Fld n) : -x = x := CharTwo.neg_eq x

omit S in
theorem add_sum_emod {ι : Type*} (A : ℤ) (s : Finset ι) (f : ι → ℤ) :
    (A + ∑ i ∈ s, f i % 2) % 2 = (A + ∑ i ∈ s, f i) % 2 := by
  rw [Int.add_emod, ← Finset.sum_int_mod, ← Int.add_emod]

theorem e2_val {i : ℕ} (hi : i < D.s) (k : Fin (D.tt j + 1)) {h : ℕ} (hh : h < D.m) :
    G (D.oE2 j o + (i * D.nM (D.tt j) + k * D.m + h)) =
      GFB.bz n (locEval (rref (D.HR n w d j)).M k (label n D.s ⟨i, hi⟩)) h := by
  have hidx : i * D.nM (D.tt j) + k * D.m + h < D.s * D.nM (D.tt j) := by
    have h1 : (k : ℕ) * D.m + h < D.nM (D.tt j) := by
      have : ((k : ℕ) + 1) * D.m ≤ (D.tt j + 1) * D.m := Nat.mul_le_mul_right _ k.2
      rw [Nat.succ_mul] at this; unfold nM; omega
    have h2 : (i + 1) * D.nM (D.tt j) ≤ D.s * D.nM (D.tt j) := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at h2; omega
  rw [S.fE2.ofFn ⟨_, hidx⟩]
  obtain ⟨d1, d2, d3, -⟩ := dec3 (x := i) k.2 hh
  simp only
  unfold nM
  rw [d1, d2, d3, bitE_val]
  simp only [WExp.eval, sumF_eval, pow_zero, Int.ediv_one]
  obtain ⟨hM, -⟩ := S.col_val (D.tt j + 1) le_rfl
  rw [stc_q] at hM
  unfold locEval
  rw [GFB.bz_add, GFB.bz_sum, Int.add_emod_emod, label_eq, S.lok.hca]
  have hR : ∀ b ∈ Finset.range (k : ℕ), GFB.bz n (-getRow (rref (D.HR n w d j)).M b k *
      lab n i ^ b) h = (∑ v ∈ Finset.range (fieldDeg n),
        GFB.bz n (getRow (rref (D.HR n w d j)).M b k) v * GFB.bz n (lab n i ^ b * GFB.e n v) h) % 2 :=
    fun b _ => by rw [neg_mul, neg_two, mul_comm, GFB.bz_cmul]
  simp only
  rw [Finset.sum_congr rfl hR, add_sum_emod]
  congr 2
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbk : b < D.tt j := by have := Finset.mem_range.1 hb; have := k.2; omega
  rw [S.hmn]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [S.lok.hcm, hM ⟨b, hbk⟩ k v (by rw [S.hmn]; exact Finset.mem_range.1 hv), getRow, dite_eq_left hbk]
  ring

theorem z_val {i : ℕ} (hi : i < D.s) (k : Fin (D.tt j + 1)) :
    G (D.oZ j o + (i * (D.tt j + 1) + k)) =
      if locEval (rref (D.HR n w d j)).M k (label n D.s ⟨i, hi⟩) = 0 then 1 else 0 := by
  have hidx : i * (D.tt j + 1) + k < D.s * (D.tt j + 1) := by
    have h2 : (i + 1) * (D.tt j + 1) ≤ D.s * (D.tt j + 1) := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at h2; have := k.2; omega
  rw [S.fZ.ofFn ⟨_, hidx⟩]
  simp only
  have hsum : (sumF D.m fun h => var (D.oE2 j o + (i * (D.tt j + 1) + k) * D.m + h)).eval G =
      ∑ h ∈ Finset.range (fieldDeg n),
        GFB.bz n (locEval (rref (D.HR n w d j)).M k (label n D.s ⟨i, hi⟩)) h := by
    rw [sumF_eval, ← S.hmn]
    refine Finset.sum_congr rfl fun h hh => ?_
    simp only [WExp.eval]
    rw [← S.e2_val hi k (Finset.mem_range.1 hh)]
    congr 1; unfold nM; ring
  have hle := sum_bz_le (locEval (rref (D.HR n w d j)).M k (label n D.s ⟨i, hi⟩))
  have hm := S.hmn
  rw [eqE_val (X := ((D.tt j + 1 + D.m : ℕ) : ℤ))
    (by rw [hsum]; exact Finset.sum_nonneg fun h _ => GFB.bz_nonneg _ h)
    (by rw [hsum]; exact hle.trans (by exact_mod_cast (show fieldDeg n ≤ D.tt j + 1 + D.m by
      rw [hm]; exact Nat.le_add_left _ _))) (by simp [WExp.eval]) (by simp [WExp.eval]; positivity)
    S.hW, hsum]
  have hz := sum_bz_eq_zero (locEval (rref (D.HR n w d j)).M k (label n D.s ⟨i, hi⟩))
  by_cases h0 : locEval (rref (D.HR n w d j)).M k (label n D.s ⟨i, hi⟩) = 0
  · simp [h0, GFB.bz_zero, WExp.eval]
  · have hnz : ¬ (∑ h ∈ Finset.range (fieldDeg n),
        GFB.bz n (locEval (rref (D.HR n w d j)).M k (label n D.s ⟨i, hi⟩)) h = 0) :=
      fun h => h0 (hz.1 h)
    simp [WExp.eval, hnz, h0]

/-- The labels hit in round `j`. -/
theorem h_val {i : ℕ} (hi : i < D.s) :
    G (D.oH j o + i) = match kf (n := n) w d j with
      | none => 0
      | some k => if locEval (rref (D.HR n w d j)).M k (label n D.s ⟨i, hi⟩) = 0 then 1 else 0 := by
  rw [S.fH.ofFn ⟨i, hi⟩]
  simp only [sumF_eval, WExp.eval]
  rw [← Fin.sum_univ_eq_sum_range (fun k => G (D.oFn j o + k) * G (D.oZ j o + i * (D.tt j + 1) + k))]
  rw [Finset.sum_congr rfl fun k _ => by rw [S.fn_val k, Nat.add_assoc, S.z_val hi k]]
  rcases hk : kf (n := n) w d j with _ | k0
  · simp
  · rw [Finset.sum_eq_single k0 (fun k _ hk' => by rw [ite_eq_right (fun h => hk' (Option.some_injective _ h).symm)]; ring) (by simp)]
    simp

/-- **The new multiplicities of the round** are those of `Decoder.decodeBit`. -/
theorem d_val {i : ℕ} (hi : i < D.s) :
    G (D.oD j o + i) = ((decodeBit (bits n) (ofBits n) (label n D.s) D.L w d j).get ⟨i, hi⟩ : ℤ) := by
  rw [S.fD.ofFn ⟨i, hi⟩]
  simp only [WExp.eval]
  rw [S.hd i hi, S.h_val hi, decodeBit_eq]
  unfold bitFromHankel
  simp only
  rw [show (List.finRange (D.tt j + 1)).find? (fun c => decide (c ∉ (rref (D.HR n w d j)).piv)) =
    kf (n := n) w d j from rfl]
  rcases hk : kf (n := n) w d j with _ | k0
  · simp
  · simp only [VArr.get_ofFn]
    push_cast
    split_ifs <;> simp

end RIn

end DPar

end DecC

end Refined

end LinearQuerySynthesis
