/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.DecGad
import LinearQuerySynthesis.Refined.GaussObl

set_option autoImplicit false

/-!
# The column block of the decoder: its values

For a fixed point of `colB t pM pr c o` whose matrix inputs hold the bits of the matrix of a
sweep state `st` and whose pivot-count input holds `|st.piv|` (`CIn`), the words of the block are
the quantities of `GaussO` (candidates, first candidate, pivot row, inverse, normalised row,
source and eliminated rows), and **`nw_val`**, **`ro_val`**: its new matrix and new pivot count are
those of `rstep st c`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC Gauss GaussO

theorem fixBase {l : List WExp} {G : ℕ → ℤ} {t t' : ℕ} (h : IsFix l G t) (e : t = t') :
    IsFix l G t' := e ▸ h

/-- Decoding a three-level index. -/
theorem dec3 {x y h T m : ℕ} (hy : y < T) (hh : h < m) :
    (x * (T * m) + y * m + h) / (T * m) = x ∧ (x * (T * m) + y * m + h) / m % T = y ∧
      (x * (T * m) + y * m + h) % m = h ∧ (x * (T * m) + y * m + h) % (T * m) = y * m + h := by
  have hm : 0 < m := by omega
  have hT : 0 < T := by omega
  have hym : y * m + h < T * m := by
    have : (y + 1) * m ≤ T * m := Nat.mul_le_mul_right _ hy
    rw [Nat.succ_mul] at this; omega
  have e1 : (x * (T * m) + y * m + h) = (y * m + h) + x * (T * m) := by ring
  have e2 : (x * (T * m) + y * m + h) = h + (x * T + y) * m := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hym, zero_add]
  · rw [e2, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hh, zero_add, Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  · rw [e2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh]
  · rw [e1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hym]

theorem dec2 {y h m : ℕ} (hh : h < m) : (y * m + h) / m = y ∧ (y * m + h) % m = h := by
  have hm : 0 < m := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hh, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh]

namespace DPar

variable {D : DPar} {n : ℕ}

section Lengths

variable (D) (t : ℕ) (pM : ℕ → ℕ → ℕ → ℕ) (pr c o : ℕ)

@[simp] theorem isrB_length : (D.isrB t pr).length = t := by simp [isrB]
@[simp] theorem geB_length : (geB t o).length = t := by simp [geB]
@[simp] theorem candB_length : (D.candB t pM c o).length = t := by simp [candB]
@[simp] theorem npB_length : (npB t o).length = t + 1 := by simp [npB]
@[simp] theorem fsB_length : (fsB t o).length = t := by simp [fsB]
@[simp] theorem prB_length : (D.prB t pM o).length = D.nM t := by simp [prB]
@[simp] theorem rrB_length : (D.rrB t pM o).length = D.nM t := by simp [rrB]
@[simp] theorem ivB_length : (D.ivB t c o).length = 2 * (D.m * D.m) := by simp [ivB]
@[simp] theorem nrB_length : (D.nrB t o).length = D.nM t := by simp [nrB]
@[simp] theorem srB_length : (D.srB t pM o).length = D.nX t := by simp [srB]
@[simp] theorem elB_length : (D.elB t c o).length = D.nX t := by simp [elB]
@[simp] theorem nwB_length : (D.nwB t pM o).length = D.nX t := by simp [nwB]

end Lengths

/-- The constant `1` of the field has the bits of `1`. -/
theorem bz_one (h : ℕ) : GFB.bz n 1 h = if h = 0 then 1 else 0 := by
  unfold GFB.bz
  have h1 : (1 : Fld n).val = 1 := by
    show (GF2.GF.ofNat' 1 : Fld n).val = 1
    apply GF2.GF.ofNat'_val_of_lt
    rw [deg_modulus]
    exact Nat.one_lt_two_pow (by have := one_le_fieldDeg n; omega)
  rw [h1]
  cases h with
  | zero => rfl
  | succ k => simp [Nat.testBit_succ]

/-- The element is zero exactly when its bits sum to zero. -/
theorem sum_bz_eq_zero (x : Fld n) :
    ∑ h ∈ Finset.range (fieldDeg n), GFB.bz n x h = 0 ↔ x = 0 := by
  constructor
  · intro hs
    apply GFB.ext_bz
    intro h hh
    rw [GFB.bz_zero]
    have hn : ∀ h' ∈ Finset.range (fieldDeg n), 0 ≤ GFB.bz n x h' :=
      fun h' _ => GFB.bz_nonneg x h'
    exact (Finset.sum_eq_zero_iff_of_nonneg hn).1 hs h (Finset.mem_range.2 hh)
  · rintro rfl
    simp [GFB.bz_zero]

theorem sum_bz_le (x : Fld n) : ∑ h ∈ Finset.range (fieldDeg n), GFB.bz n x h ≤ fieldDeg n := by
  calc ∑ h ∈ Finset.range (fieldDeg n), GFB.bz n x h ≤ ∑ _h ∈ Finset.range (fieldDeg n), (1 : ℤ) :=
        Finset.sum_le_sum fun h _ => GFB.bz_le_one x h
    _ = fieldDeg n := by simp

/-- The inverse chain: `A_0 = 1`, `A_{2k+1} = A_{2k}²`, `A_{2k+2} = A_{2k+1} pv`. -/
def ivS (pv : Fld n) : ℕ → Fld n
  | 0 => 1
  | w + 1 => if (w + 1) % 2 = 1 then ivS pv w * ivS pv w else ivS pv w * pv

theorem ivS_spec (pv : Fld n) : ∀ k, ivS pv (2 * k) = pv ^ (2 ^ k - 1) ∧
    ivS pv (2 * k + 1) = pv ^ (2 ^ (k + 1) - 2)
  | 0 => by simp [ivS]
  | k + 1 => by
    obtain ⟨_, h2⟩ := ivS_spec pv k
    have hk : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have e1 : ivS pv (2 * (k + 1)) = pv ^ (2 ^ (k + 1) - 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, ivS, ite_eq_right (by omega), h2, ← pow_succ]
      congr 1; omega
    refine ⟨e1, ?_⟩
    rw [show 2 * (k + 1) + 1 = 2 * (k + 1) + 1 from rfl, ivS, ite_eq_left (by omega), e1, ← pow_add]
    congr 1
    rw [pow_succ 2 (k + 1)]
    omega

/-- The power `x^{2^m - 2}`, the inverse of nonzero elements. -/
def ivF (n : ℕ) (x : Fld n) : Fld n := x ^ (2 ^ fieldDeg n - 2)

theorem ivS_last (pv : Fld n) : ivS pv (2 * fieldDeg n - 1) = ivF n pv := by
  have := (ivS_spec pv (fieldDeg n - 1)).2
  have hm := one_le_fieldDeg n
  rw [show 2 * (fieldDeg n - 1) + 1 = 2 * fieldDeg n - 1 by omega,
    show fieldDeg n - 1 + 1 = fieldDeg n by omega] at this
  exact this

theorem ivF_inv (z : Fld n) (hz : z ≠ 0) : ivF n z = z⁻¹ := (GFB.inv_eq_pow hz).symm

/-- The inputs of the column block. -/
structure CIn (D : DPar) (n t : ℕ) (pM : ℕ → ℕ → ℕ → ℕ) (pr c o : ℕ) (G : ℕ → ℤ)
    (st : RState t (t + 1) (Fld n)) : Prop where
  fok : D.FOK n
  fix : IsFix (D.colB t pM pr c o) G o
  hc : c < t + 1
  hM : ∀ (x : Fin t) (y : Fin (t + 1)) (h : ℕ), h < D.m → G (pM x y h) = GFB.bz n (st.M x y) h
  hr : G pr = st.piv.length
  hrt : st.piv.length ≤ t
  hW : ((t + 1 + D.m : ℕ) : ℤ) * ((t + 1 + D.m : ℕ) : ℤ) < 2 ^ (D.W - 1)

namespace CIn

variable {t : ℕ} {pM : ℕ → ℕ → ℕ → ℕ} {pr c o : ℕ} {G : ℕ → ℤ} {st : RState t (t + 1) (Fld n)}
  (S : D.CIn n t pM pr c o G st)
include S

/-! #### The parts of the fixed point -/

theorem fIs : IsFix (D.isrB t pr) G o :=
  S.fix.left.left.left.left.left.left.left.left.left.left.left.left.left
theorem fGe : IsFix (geB t o) G (oGe t o) :=
  fixBase (S.fix.left.left.left.left.left.left.left.left.left.left.left.left.right) (by simp)
theorem fCa : IsFix (D.candB t pM c o) G (oCa t o) :=
  fixBase (S.fix.left.left.left.left.left.left.left.left.left.left.left.right) (by simp; ring)
theorem fNp : IsFix (npB t o) G (oNp t o) :=
  fixBase (S.fix.left.left.left.left.left.left.left.left.left.left.right) (by simp; ring)
theorem fFs : IsFix (fsB t o) G (oFs t o) :=
  fixBase (S.fix.left.left.left.left.left.left.left.left.left.right) (by simp; ring)
theorem fFd : IsFix [fdE t o] G (oFd t o) :=
  fixBase (S.fix.left.left.left.left.left.left.left.left.right) (by simp; ring)
theorem fPR : IsFix (D.prB t pM o) G (oPR t o) :=
  fixBase (S.fix.left.left.left.left.left.left.left.right) (by simp; ring)
theorem fRR : IsFix (D.rrB t pM o) G (D.oRR t o) :=
  fixBase (S.fix.left.left.left.left.left.left.right) (by simp; ring)
theorem fIv : IsFix (D.ivB t c o) G (D.oIv t o) :=
  fixBase (S.fix.left.left.left.left.left.right) (by simp; ring)
theorem fNR : IsFix (D.nrB t o) G (D.oNR t o) :=
  fixBase (S.fix.left.left.left.left.right) (by simp; ring)
theorem fSr : IsFix (D.srB t pM o) G (D.oSr t o) :=
  fixBase (S.fix.left.left.left.right) (by simp; ring)
theorem fEl : IsFix (D.elB t c o) G (D.oEl t o) :=
  fixBase (S.fix.left.left.right) (by simp; ring)
theorem fNw : IsFix (D.nwB t pM o) G (D.oNw t o) :=
  fixBase (S.fix.left.right) (by simp; ring)
theorem fRo : IsFix [add (var pr) (var (oFd t o))] G (D.oRo t o) :=
  fixBase S.fix.right (by simp; ring)

/-! #### Candidates -/

theorem hmn : D.m = fieldDeg n := S.fok.hm

theorem isr_val (x : Fin t) : G (o + x) = if (x : ℕ) = st.piv.length then 1 else 0 := by
  rw [S.fIs.ofFn x]
  rw [eqE_val (X := ((t + 1 + D.m : ℕ) : ℤ)) (by simp [WExp.eval, S.hr]) (by
      simp only [WExp.eval, S.hr]; have := S.hrt; push_cast; omega)
    (by simp [WExp.eval]) (by simp only [WExp.eval]; have := x.2; push_cast; omega) S.hW]
  simp only [WExp.eval, S.hr]
  by_cases h : (x : ℕ) = st.piv.length
  · rw [ite_eq_left (by rw [h]), ite_eq_left h]
  · rw [ite_eq_right (by intro h'; exact h (by exact_mod_cast h'.symm)), ite_eq_right h]

theorem isr01 (x : Fin t) : G (o + x) = 0 ∨ G (o + x) = 1 := by rw [S.isr_val]; exact ite01 _

theorem ge_val (x : Fin t) : G (oGe t o + x) = if st.piv.length ≤ (x : ℕ) then 1 else 0 := by
  rw [S.fGe.ofFn x]
  simp only [sumF_eval, WExp.eval]
  rw [Finset.sum_congr rfl (g := fun x' => if x' = st.piv.length then (1 : ℤ) else 0)
    fun x' hx' => S.isr_val ⟨x', by have := Finset.mem_range.1 hx'; have := x.2; omega⟩]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases h : st.piv.length ≤ (x : ℕ)
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

theorem sumM_val (x : Fin t) (y : Fin (t + 1)) :
    (sumF D.m fun h => var (pM x y h)).eval G =
      ∑ h ∈ Finset.range (fieldDeg n), GFB.bz n (st.M x y) h := by
  rw [sumF_eval, ← S.hmn]
  exact Finset.sum_congr rfl fun h hh => S.hM x y h (Finset.mem_range.1 hh)

theorem cand_val (x : Fin t) : G (oCa t o + x) = if Cand st ⟨c, S.hc⟩ x then 1 else 0 := by
  rw [S.fCa.ofFn x]
  simp only [WExp.eval]
  have e := S.sumM_val x ⟨c, S.hc⟩
  simp only at e
  have hle := sum_bz_le (st.M x ⟨c, S.hc⟩)
  have hm := S.hmn
  rw [eqE_val (X := ((t + 1 + D.m : ℕ) : ℤ)) (by
      rw [e]; exact Finset.sum_nonneg fun h _ => GFB.bz_nonneg _ h)
    (by rw [e]; push_cast; rw [hm]; omega)
    (by simp [WExp.eval]) (by simp [WExp.eval]; positivity) S.hW, e, S.ge_val]
  simp only [WExp.eval]
  unfold Cand
  have hz := sum_bz_eq_zero (st.M x ⟨c, S.hc⟩)
  by_cases h0 : st.M x ⟨c, S.hc⟩ = 0
  · simp [h0, GFB.bz_zero]
  · have hnz : ¬ (∑ h ∈ Finset.range (fieldDeg n), GFB.bz n (st.M x ⟨c, S.hc⟩) h = 0) :=
      fun h => h0 (hz.1 h)
    simp only [hnz, ite_false, sub_zero, one_mul, h0, ne_eq, not_false_eq_true, and_true]

theorem np_val (x : ℕ) (hx : x ≤ t) : G (oNp t o + x) =
    if ∀ x' : Fin t, (x' : ℕ) < x → ¬ Cand st ⟨c, S.hc⟩ x' then 1 else 0 := by
  induction x with
  | zero =>
    have := S.fNp.ofFn ⟨0, by omega⟩
    simp only [ite_true, WExp.eval, Nat.add_zero] at this
    rw [Nat.add_zero, this, ite_eq_left (fun x' h => absurd h (Nat.not_lt_zero _))]
  | succ x ih =>
    have := S.fNp.ofFn ⟨x + 1, by omega⟩
    simp only [Nat.add_one_ne_zero, ite_false, WExp.eval] at this
    have hc := S.cand_val ⟨x, by omega⟩
    simp only at hc
    rw [this, show oNp t o + (x + 1) - 1 = oNp t o + x by omega, ih (by omega),
      show oCa t o + (x + 1) - 1 = oCa t o + x by omega, hc]
    by_cases hb : ∀ x' : Fin t, (x' : ℕ) < x → ¬ Cand st ⟨c, S.hc⟩ x'
    · rw [ite_eq_left hb]
      by_cases hx' : Cand st ⟨c, S.hc⟩ ⟨x, by omega⟩
      · rw [ite_eq_left hx', ite_eq_right (show ¬ ∀ x' : Fin t, (x' : ℕ) < x + 1 →
          ¬ Cand st ⟨c, S.hc⟩ x' from fun h => h ⟨x, by omega⟩ (by simp) hx')]; ring
      · rw [ite_eq_right hx', ite_eq_left (show ∀ x' : Fin t, (x' : ℕ) < x + 1 →
          ¬ Cand st ⟨c, S.hc⟩ x' from fun x' h => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
          · exact hb x' h'
          · have : x' = ⟨x, by omega⟩ := Fin.ext h'
            rw [this]; exact hx')]; ring
    · rw [ite_eq_right hb, ite_eq_right (show ¬ ∀ x' : Fin t, (x' : ℕ) < x + 1 →
        ¬ Cand st ⟨c, S.hc⟩ x' from fun h => hb fun x' h' => h x' (by omega))]; ring

theorem fs_val (x : Fin t) : G (oFs t o + x) = if Fst st ⟨c, S.hc⟩ x then 1 else 0 := by
  rw [S.fFs.ofFn x]
  simp only [WExp.eval]
  rw [S.cand_val, S.np_val x (by omega)]
  by_cases h1 : Cand st ⟨c, S.hc⟩ x
  · by_cases h2 : ∀ x' : Fin t, (x' : ℕ) < x → ¬ Cand st ⟨c, S.hc⟩ x'
    · rw [ite_eq_left h1, ite_eq_left h2,
        ite_eq_left (show Fst st ⟨c, S.hc⟩ x from ⟨h1, fun x' h => h2 x' h⟩)]; ring
    · rw [ite_eq_left h1, ite_eq_right h2,
        ite_eq_right (show ¬ Fst st ⟨c, S.hc⟩ x from fun h => h2 fun x' h' => h.2 x' h')]; ring
  · rw [ite_eq_right h1, zero_mul, ite_eq_right (show ¬ Fst st ⟨c, S.hc⟩ x from fun h => h1 h.1)]

theorem fs01 (x : Fin t) : G (oFs t o + x) = 0 ∨ G (oFs t o + x) = 1 := by
  rw [S.fs_val]; exact ite01 _

theorem fd_val : G (oFd t o) = if Fnd st ⟨c, S.hc⟩ then 1 else 0 := by
  have := S.fFd 0 (by simp)
  simp only [Nat.add_zero, List.getElem_singleton, fdE, WExp.eval] at this
  rw [this, S.np_val t le_rfl]
  unfold Fnd
  by_cases h : ∃ x : Fin t, Cand st ⟨c, S.hc⟩ x
  · rw [ite_eq_right (show ¬ ∀ x' : Fin t, (x' : ℕ) < t → ¬ Cand st ⟨c, S.hc⟩ x' from
      fun h' => by obtain ⟨x, hx⟩ := h; exact h' x x.2 hx), ite_eq_left h]; ring
  · rw [ite_eq_left (show ∀ x' : Fin t, (x' : ℕ) < t → ¬ Cand st ⟨c, S.hc⟩ x' from
      fun x _ hx => h ⟨x, hx⟩), ite_eq_right h]; ring

theorem fd01 : G (oFd t o) = 0 ∨ G (oFd t o) = 1 := by rw [S.fd_val]; exact ite01 _

/-! #### The rows -/

omit S in
theorem sum_one_hot {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (hP : ∀ a b, P a → P b → a = b) (b : ι → ℤ) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1) :
    (∑ x, (if P x then 1 else 0) * b x) % 2 = ∑ x, (if P x then 1 else 0) * b x := by
  have h0 : 0 ≤ ∑ x, (if P x then (1 : ℤ) else 0) * b x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (by split_ifs <;> norm_num) (hb x).1
  have hc : (Finset.univ.filter P).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b' hb' => hP a b' (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb').2
  have h1 : ∑ x, (if P x then (1 : ℤ) else 0) * b x ≤ 1 := by
    calc ∑ x, (if P x then (1 : ℤ) else 0) * b x ≤ ∑ x, (if P x then (1 : ℤ) else 0) :=
          Finset.sum_le_sum fun x _ => by
            split_ifs
            · simpa using (hb x).2
            · simp
      _ = ((Finset.univ.filter P).card : ℤ) := by rw [Finset.sum_boole]
      _ ≤ 1 := by exact_mod_cast hc
  exact Int.emod_eq_of_lt h0 (by omega)

omit S in
/-- The bits of a one-hot sum of field elements. -/
theorem bz_one_hot {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P]
    (hP : ∀ a b, P a → P b → a = b) (f : ι → Fld n) (h : ℕ) :
    GFB.bz n (∑ x, if P x then f x else 0) h = ∑ x, (if P x then 1 else 0) * GFB.bz n (f x) h := by
  rw [GFB.bz_sum]
  rw [Finset.sum_congr rfl fun x _ => GFB.bz_ite (f x) h]
  exact sum_one_hot P hP _ fun x => ⟨GFB.bz_nonneg _ _, GFB.bz_le_one _ _⟩

theorem pr_val (y : Fin (t + 1)) {h : ℕ} (hh : h < D.m) :
    G (oPR t o + (y * D.m + h)) = GFB.bz n (PR st ⟨c, S.hc⟩ y) h := by
  have hw : (y : ℕ) * D.m + h < D.nM t := by
    have : ((y : ℕ) + 1) * D.m ≤ (t + 1) * D.m := Nat.mul_le_mul_right _ y.2
    rw [Nat.succ_mul] at this; unfold nM; omega
  rw [S.fPR.ofFn ⟨_, hw⟩]
  simp only [sumF_eval, WExp.eval]
  obtain ⟨d1, d2⟩ := dec2 (y := (y : ℕ)) hh
  rw [d1, d2, PR, bz_one_hot (Fst st ⟨c, S.hc⟩) (fun a b ha hb => fst_unique st ⟨c, S.hc⟩ hb ha)]
  rw [← Fin.sum_univ_eq_sum_range (fun x => G (oFs t o + x) * G (pM x y h)) t]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [S.fs_val, S.hM x y h hh]

theorem rr_val (y : Fin (t + 1)) {h : ℕ} (hh : h < D.m) :
    G (D.oRR t o + (y * D.m + h)) = GFB.bz n (RR st y) h := by
  have hw : (y : ℕ) * D.m + h < D.nM t := by
    have : ((y : ℕ) + 1) * D.m ≤ (t + 1) * D.m := Nat.mul_le_mul_right _ y.2
    rw [Nat.succ_mul] at this; unfold nM; omega
  rw [S.fRR.ofFn ⟨_, hw⟩]
  simp only [sumF_eval, WExp.eval]
  obtain ⟨d1, d2⟩ := dec2 (y := (y : ℕ)) hh
  rw [d1, d2, RR, bz_one_hot (fun x : Fin t => (x : ℕ) = st.piv.length)
    (fun a b ha hb => Fin.ext (ha.trans hb.symm))]
  rw [← Fin.sum_univ_eq_sum_range (fun x => G (o + x) * G (pM x y h)) t]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [S.isr_val, S.hM x y h hh]

/-- The pivot of the column. -/
abbrev pv : Fld n := PR st ⟨c, S.hc⟩ ⟨c, S.hc⟩

theorem iv_val : ∀ (w : ℕ), w < 2 * D.m → ∀ {h : ℕ}, h < D.m →
    G (D.oIv t o + (w * D.m + h)) = GFB.bz n (ivS (S.pv) w) h := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw h hh
    have hidx : w * D.m + h < 2 * (D.m * D.m) := by
      have : (w + 1) * D.m ≤ (2 * D.m) * D.m := Nat.mul_le_mul_right _ hw
      rw [Nat.succ_mul] at this; nlinarith
    rw [S.fIv.ofFn ⟨_, hidx⟩]
    obtain ⟨d1, d2⟩ := dec2 (y := w) hh
    simp only [d1, d2]
    rcases Nat.eq_zero_or_pos w with hw0 | hw0
    · subst hw0
      simp only [ite_true, WExp.eval, ivS, bz_one]
    · rw [ite_eq_right (by omega)]
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have hprev : ∀ v < D.m, G (D.oIv t o + (w' + 1 - 1) * D.m + v) = GFB.bz n (ivS (S.pv) w') v :=
        fun v hv => by
          rw [show D.oIv t o + (w' + 1 - 1) * D.m + v = D.oIv t o + (w' * D.m + v) by
            rw [Nat.add_sub_cancel]; ring]
          exact ih w' (by omega) (by omega) hv
      by_cases hodd : (w' + 1) % 2 = 1
      · rw [ite_eq_left hodd, mulE_val S.fok hprev hprev, ivS, ite_eq_left hodd]
      · rw [ite_eq_right hodd, mulE_val S.fok hprev (b := S.pv) (fun v hv => by
          have := S.pr_val ⟨c, S.hc⟩ hv
          simp only at this
          rw [show oPR t o + c * D.m + v = oPR t o + (c * D.m + v) by ring]
          exact this), ivS, ite_eq_right hodd]

theorem inv_val {h : ℕ} (hh : h < D.m) :
    G (D.oIv t o + (2 * D.m - 1) * D.m + h) = GFB.bz n (ivF n S.pv) h := by
  have hm1 : 1 ≤ D.m := by rw [S.hmn]; exact one_le_fieldDeg n
  rw [Nat.add_assoc, S.iv_val _ (by omega) hh, S.hmn, ivS_last]

theorem nr_val (y : Fin (t + 1)) {h : ℕ} (hh : h < D.m) :
    G (D.oNR t o + (y * D.m + h)) = GFB.bz n (NR st ⟨c, S.hc⟩ (ivF n) y) h := by
  have hw : (y : ℕ) * D.m + h < D.nM t := by
    have : ((y : ℕ) + 1) * D.m ≤ (t + 1) * D.m := Nat.mul_le_mul_right _ y.2
    rw [Nat.succ_mul] at this; unfold nM; omega
  rw [S.fNR.ofFn ⟨_, hw⟩]
  obtain ⟨d1, d2⟩ := dec2 (y := (y : ℕ)) hh
  simp only [d1, d2]
  rw [mulE_val S.fok (a := PR st ⟨c, S.hc⟩ y) (b := ivF n S.pv) (fun v hv => by
      rw [show oPR t o + y * D.m + v = oPR t o + (y * D.m + v) by ring]; exact S.pr_val y hv)
    (fun v hv => S.inv_val hv)]
  rfl

omit S in
theorem idx3 (x : Fin t) (y : Fin (t + 1)) {h : ℕ} (hh : h < D.m) :
    (x : ℕ) * D.nM t + y * D.m + h < D.nX t := by
  have h1 : (y : ℕ) * D.m + h < D.nM t := by
    have : ((y : ℕ) + 1) * D.m ≤ (t + 1) * D.m := Nat.mul_le_mul_right _ y.2
    rw [Nat.succ_mul] at this; unfold nM; omega
  have h2 : ((x : ℕ) + 1) * D.nM t ≤ t * D.nM t := Nat.mul_le_mul_right _ x.2
  rw [Nat.succ_mul] at h2
  unfold nX; omega

theorem sr_val (x : Fin t) (y : Fin (t + 1)) {h : ℕ} (hh : h < D.m) :
    G (D.oSr t o + (x * D.nM t + y * D.m + h)) = GFB.bz n (SRC st ⟨c, S.hc⟩ x y) h := by
  rw [S.fSr.ofFn ⟨_, idx3 x y hh⟩]
  obtain ⟨d1, d2, d3, d4⟩ := dec3 (x := (x : ℕ)) y.2 hh
  simp only
  unfold nM
  rw [d1, d2, d3, d4, selX_ite (P := Fst st ⟨c, S.hc⟩ x) (by simp only [WExp.eval]; exact S.fs_val x)]
  simp only [WExp.eval]
  rw [SRC]
  by_cases hf : Fst st ⟨c, S.hc⟩ x
  · rw [ite_eq_left hf, ite_eq_left hf]
    exact S.rr_val y hh
  · rw [ite_eq_right hf, ite_eq_right hf, S.hM x y h hh]

theorem el_val (x : Fin t) (y : Fin (t + 1)) {h : ℕ} (hh : h < D.m) :
    G (D.oEl t o + (x * D.nM t + y * D.m + h)) = GFB.bz n (E st ⟨c, S.hc⟩ (ivF n) x y) h := by
  rw [S.fEl.ofFn ⟨_, idx3 x y hh⟩]
  obtain ⟨d1, d2, d3, d4⟩ := dec3 (x := (x : ℕ)) y.2 hh
  simp only
  unfold nM
  rw [d1, d2, d3]
  exact addMulE_val S.fok (S.sr_val x y hh)
    (fun u hu => by
      have := S.sr_val x ⟨c, S.hc⟩ hu
      simp only at this
      rw [show D.oSr t o + x * ((t + 1) * D.m) + c * D.m + u =
        D.oSr t o + (x * D.nM t + c * D.m + u) by ring]
      exact this)
    (fun v hv => by
      rw [show D.oNR t o + y * D.m + v = D.oNR t o + (y * D.m + v) by ring]
      exact S.nr_val y hv)

/-- **The new matrix of the column block** is that of the column step. -/
theorem nw_val (x : Fin t) (y : Fin (t + 1)) {h : ℕ} (hh : h < D.m) :
    G (D.oNw t o + (x * D.nM t + y * D.m + h)) = GFB.bz n ((rstep st ⟨c, S.hc⟩).M x y) h := by
  rw [S.fNw.ofFn ⟨_, idx3 x y hh⟩]
  obtain ⟨d1, d2, d3, d4⟩ := dec3 (x := (x : ℕ)) y.2 hh
  simp only
  unfold nM
  rw [d1, d2, d3, d4, selX_ite (P := Fnd st ⟨c, S.hc⟩) (by simp only [WExp.eval]; exact S.fd_val)]
  rw [new_eq st ⟨c, S.hc⟩ (ivF n) ivF_inv, New]
  by_cases hf : Fnd st ⟨c, S.hc⟩
  · rw [ite_eq_left hf, ite_eq_left hf,
      selX_ite (P := (x : ℕ) = st.piv.length) (by simp only [WExp.eval]; exact S.isr_val x)]
    simp only [WExp.eval]
    by_cases hx : (x : ℕ) = st.piv.length
    · rw [ite_eq_left hx, ite_eq_left hx]
      exact S.nr_val y hh
    · rw [ite_eq_right hx, ite_eq_right hx]
      exact S.el_val x y hh
  · rw [ite_eq_right hf, ite_eq_right hf]
    simp only [WExp.eval]
    rw [S.hM x y h hh]

/-- **The new pivot count of the column block.** -/
theorem ro_val : G (D.oRo t o) = (rstep st ⟨c, S.hc⟩).piv.length := by
  have := S.fRo 0 (by simp)
  simp only [Nat.add_zero, List.getElem_singleton, WExp.eval] at this
  rw [this, S.hr, S.fd_val, piv_step]
  split_ifs <;> simp

end CIn

end DPar

end DecC

end Refined

end LinearQuerySynthesis
