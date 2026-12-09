/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.DecLev

set_option autoImplicit false

/-!
# The decoder program is a let-program

Every word of the column blocks, the rounds and the decoder of a grid point reads only earlier
words (`colB_ok`, `rdB_ok`, **`Lev_ok`**), given that the inputs precede the block.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC FbC

theorem okBase {l : List WExp} {t t' : ℕ} (h : LetsOK l t) (e : t = t') : LetsOK l t' := e ▸ h

theorem vlt {u t : ℕ} (h : u < t) : (var u : WExp).VarsLt t := h

theorem idx2 {y v T m : ℕ} (hy : y < T) (hv : v < m) : y * m + v < T * m := idx_lt hy hv

theorem prev_lt {w m v : ℕ} (hk : 1 ≤ w / m) (hv : v < m) : (w / m - 1) * m + v < w := by
  have h1 := Nat.div_mul_le_self w m
  have h2 : (w / m - 1) * m + m = w / m * m := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  omega

theorem half_prev_lt {w m v : ℕ} (hk : 1 ≤ w / m) (hv : v < m) :
    ((w / m + 1) / 2 - 1) * m + v < w := by
  have h1 := prev_lt hk hv
  have h2 : (w / m + 1) / 2 - 1 ≤ w / m - 1 := by
    generalize w / m = k at hk ⊢; omega
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right m h2) v) h1

namespace DPar

variable (D : DPar)

theorem mulE_varsLt {pa pb : ℕ → ℕ} {h t : ℕ} (ha : ∀ u < D.m, pa u < t)
    (hb : ∀ v < D.m, pb v < t) : (D.mulE pa pb h).VarsLt t := by
  unfold mulE
  refine bitE_varsLt (sumF_varsLt _ _ fun u hu => sumF_varsLt _ _ fun v hv => ?_) 0
  exact ⟨⟨trivial, vlt (ha u hu)⟩, vlt (hb v hv)⟩

theorem addMulE_varsLt {pa : ℕ} {pb pc : ℕ → ℕ} {h t : ℕ} (hpa : pa < t)
    (hb : ∀ u < D.m, pb u < t) (hc : ∀ v < D.m, pc v < t) : (D.addMulE pa pb pc h).VarsLt t := by
  unfold addMulE
  apply bitE_varsLt
  refine ⟨vlt hpa, sumF_varsLt _ _ fun u hu => sumF_varsLt _ _ fun v hv => ?_⟩
  exact ⟨⟨trivial, vlt (hb u hu)⟩, vlt (hc v hv)⟩

theorem selX_varsLt {f a b : WExp} {t : ℕ} (hf : f.VarsLt t) (ha : a.VarsLt t) (hb : b.VarsLt t) :
    (selX f a b).VarsLt t := ⟨⟨hf, ha⟩, ⟨⟨trivial, hf⟩, hb⟩⟩

theorem dvE_varsLt {x : WExp} {e t : ℕ} (hx : x.VarsLt t) : (D.dvE x e).VarsLt t :=
  eqE_varsLt ⟨hx, ⟨trivial, hx⟩⟩ trivial

/-! ### The column block -/

section Col

variable {D} {t : ℕ} {pM : ℕ → ℕ → ℕ → ℕ} {pr c o : ℕ}

/-- **The column block is a let-program.** -/
theorem colB_ok (hc : c < t + 1) (hpM : ∀ x y h, x < t → y < t + 1 → h < D.m → pM x y h < o)
    (hpr : pr < o) : LetsOK (D.colB t pM pr c o) o := by
  have hnM : D.nM t = (t + 1) * D.m := rfl
  have hnX : D.nX t = t * ((t + 1) * D.m) := rfl
  have p1 : LetsOK (D.isrB t pr) o := letsOK_ofFn fun x => eqE_varsLt (vlt (by omega)) trivial
  have p2 : LetsOK (geB t o) (o + t) := letsOK_ofFn fun x =>
    sumF_varsLt _ _ fun x' hx' => vlt (by have := x.2; omega)
  have p3 : LetsOK (D.candB t pM c o) (o + 2 * t) := letsOK_ofFn fun x => by
    simp only [oGe]
    exact ⟨⟨trivial, eqE_varsLt (sumF_varsLt _ _ fun h hh => vlt
      (by have := hpM x c h x.2 hc hh; omega)) trivial⟩, vlt (by have := x.2; omega)⟩
  have p4 : LetsOK (npB t o) (o + 3 * t) := letsOK_ofFn fun x => by
    simp only [oNp, oCa]
    split_ifs with h0
    · trivial
    · exact ⟨vlt (by omega), ⟨trivial, vlt (by omega)⟩⟩
  have p5 : LetsOK (fsB t o) (o + 4 * t + 1) := letsOK_ofFn fun x => by
    simp only [oNp, oCa]
    exact ⟨vlt (by have := x.2; omega), vlt (by have := x.2; omega)⟩
  have p6 : LetsOK [fdE t o] (o + 5 * t + 1) := fun j hj => by
    simp at hj; subst hj
    simp only [List.getElem_singleton, fdE, oNp]
    exact ⟨trivial, vlt (by omega)⟩
  have p7 : LetsOK (D.prB t pM o) (o + 5 * t + 2) := letsOK_ofFn fun w => by
    simp only [oFs]
    have hw : (w : ℕ) < (t + 1) * D.m := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have h1 : (w : ℕ) / D.m < t + 1 := Nat.div_lt_of_lt_mul (by linarith)
    have h2 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    exact sumF_varsLt _ _ fun x hx => ⟨vlt (by omega), vlt (by
      have := hpM x _ _ hx h1 h2; omega)⟩
  have p8 : LetsOK (D.rrB t pM o) (o + 5 * t + 2 + D.nM t) := letsOK_ofFn fun w => by
    have hw : (w : ℕ) < (t + 1) * D.m := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have h1 : (w : ℕ) / D.m < t + 1 := Nat.div_lt_of_lt_mul (by linarith)
    have h2 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    exact sumF_varsLt _ _ fun x hx => ⟨vlt (by omega), vlt (by
      have := hpM x _ _ hx h1 h2; omega)⟩
  have p9 : LetsOK (D.ivB t c o) (o + 5 * t + 2 + D.nM t + D.nM t) := letsOK_ofFn fun w => by
    simp only [oIv, oRR, oPR]
    by_cases h0 : (w : ℕ) / D.m = 0
    · rw [ite_eq_left h0]; trivial
    · rw [ite_eq_right h0]
      have hk : 1 ≤ (w : ℕ) / D.m := Nat.pos_of_ne_zero h0
      by_cases h1 : (w : ℕ) / D.m % 2 = 1
      · rw [ite_eq_left h1]
        exact D.mulE_varsLt (fun v hv => by have := prev_lt hk hv; omega)
          (fun v hv => by have := prev_lt hk hv; omega)
      · rw [ite_eq_right h1]
        exact D.mulE_varsLt (fun v hv => by have := prev_lt hk hv; omega)
          (fun v hv => by have := idx2 hc hv; omega)
  have p10 : LetsOK (D.nrB t o) (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m)) :=
      letsOK_ofFn fun w => by
    simp only [oIv, oRR, oPR]
    have hw : (w : ℕ) < (t + 1) * D.m := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have h1 : (w : ℕ) / D.m < t + 1 := Nat.div_lt_of_lt_mul (by linarith)
    refine D.mulE_varsLt (fun v hv => by have := idx2 h1 hv; omega) (fun v hv => ?_)
    have : (2 * D.m - 1) * D.m + v < 2 * D.m * D.m := idx2 (show 2 * D.m - 1 < 2 * D.m by omega) hv
    have e : 2 * D.m * D.m = 2 * (D.m * D.m) := by ring
    omega
  have p11 : LetsOK (D.srB t pM o)
      (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m) + D.nM t) := letsOK_ofFn fun w => by
    simp only [oFs, oRR, oPR]
    have hw : (w : ℕ) < t * ((t + 1) * D.m) := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have h1 : (w : ℕ) / D.nM t < t := Nat.div_lt_of_lt_mul (by rw [hnM]; linarith)
    have h2 : (w : ℕ) / D.m % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
    have h3 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    have h4 : (w : ℕ) % D.nM t < D.nM t := Nat.mod_lt _ (by rw [hnM]; positivity)
    exact selX_varsLt (vlt (by omega)) (vlt (by omega))
      (vlt (by have := hpM _ _ _ h1 h2 h3; omega))
  have p12 : LetsOK (D.elB t c o)
      (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m) + D.nM t + D.nX t) :=
      letsOK_ofFn fun w => by
    simp only [oSr, oNR, oIv, oRR, oPR]
    have hw : (w : ℕ) < t * ((t + 1) * D.m) := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have h1 : (w : ℕ) / D.nM t < t := Nat.div_lt_of_lt_mul (by rw [hnM]; linarith)
    have h2 : (w : ℕ) / D.m % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
    refine D.addMulE_varsLt (vlt (by omega)) (fun u hu => ?_) (fun v hv => ?_)
    · have e1 : c * D.m + u < D.nM t := idx2 hc hu
      have e2 := idx2 h1 e1
      have e3 : t * D.nM t = D.nX t := rfl
      omega
    · have := idx2 h2 hv; omega
  have p13 : LetsOK (D.nwB t pM o)
      (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m) + D.nM t + D.nX t + D.nX t) :=
      letsOK_ofFn fun w => by
    simp only [oEl, oSr, oNR, oIv, oRR, oPR, oFd]
    have hw : (w : ℕ) < t * ((t + 1) * D.m) := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have h1 : (w : ℕ) / D.nM t < t := Nat.div_lt_of_lt_mul (by rw [hnM]; linarith)
    have h2 : (w : ℕ) / D.m % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
    have h3 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    have h4 : (w : ℕ) % D.nM t < D.nM t := Nat.mod_lt _ (by rw [hnM]; positivity)
    exact selX_varsLt (vlt (by omega))
      (selX_varsLt (vlt (by omega)) (vlt (by omega)) (vlt (by omega)))
      (vlt (by have := hpM _ _ _ h1 h2 h3; omega))
  have p14 : LetsOK [add (var pr) (var (oFd t o))]
      (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m) + D.nM t + D.nX t + D.nX t + D.nX t) :=
      fun j hj => by
    simp at hj; subst hj
    simp only [List.getElem_singleton, oFd]
    exact ⟨vlt (by omega), vlt (by omega)⟩
  unfold colB
  refine LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append
    (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append
    (LetsOK_append (LetsOK_append p1 (okBase p2 (by simp))) (okBase p3 (by simp; ring)))
    (okBase p4 (by simp; ring))) (okBase p5 (by simp; ring))) (okBase p6 (by simp; ring)))
    (okBase p7 (by simp; ring))) (okBase p8 (by simp; ring))) (okBase p9 (by simp; ring)))
    (okBase p10 (by simp; ring))) (okBase p11 (by simp; ring))) (okBase p12 (by simp; ring)))
    (okBase p13 (by simp; ring))) (okBase p14 (by simp; ring))

end Col

/-! ### A round -/

section Round

variable {D} (j : ℕ)

theorem oD_add (o : ℕ) : D.oD j o + D.s = o + D.nRd j := by
  simp only [oD, oH, oZ, oE2, oFn, oT, oCl, nRd]; ring

theorem pMc_lt {o c x y h : ℕ} (hx : x < D.tt j) (hy : y < D.tt j + 1)
    (hh : h < D.m) : D.pMc j o c x y h < D.oCl j o c := by
  unfold pMc
  split_ifs with h0
  · subst h0
    have : (x + y) * D.m + h < 2 * D.tt j * D.m := idx2 (show x + y < 2 * D.tt j by omega) hh
    simp only [oCl, nS]; omega
  · have e1 : y * D.m + h < D.nM (D.tt j) := idx2 hy hh
    have e2 : x * D.nM (D.tt j) + (y * D.m + h) < D.nX (D.tt j) := idx2 hx e1
    have e3 : D.oCl j o c = D.oCl j o (c - 1) + D.nCol (D.tt j) := by
      simp only [oCl]
      rw [show c * D.nCol (D.tt j) = (c - 1) * D.nCol (D.tt j) + D.nCol (D.tt j) by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]]
      ring
    rw [e3]
    simp only [oNw, oEl, oSr, oNR, oIv, oRR, oPR, nCol]
    omega

theorem prc_lt {o c : ℕ} : D.prc j o c < D.oCl j o c := by
  unfold prc
  split_ifs with h0
  · subst h0; simp only [oCl]; omega
  · have e3 : D.oCl j o c = D.oCl j o (c - 1) + D.nCol (D.tt j) := by
      simp only [oCl]
      rw [show c * D.nCol (D.tt j) = (c - 1) * D.nCol (D.tt j) + D.nCol (D.tt j) by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]]
      ring
    rw [e3]
    simp only [oRo, oNw, oEl, oSr, oNR, oIv, oRR, oPR, nCol]
    omega

theorem colsB_ok (o : ℕ) : ∀ c, c ≤ D.tt j + 1 → LetsOK (D.colsB j o c) (o + D.nS j + 1)
  | 0, _ => fun k hk => by simp [colsB] at hk
  | c + 1, hc => by
    rw [colsB]
    refine LetsOK_append (colsB_ok o c (by omega)) (okBase (colB_ok (by omega)
      (fun x y h hx hy hh => pMc_lt j hx hy hh) (prc_lt j)) ?_)
    rw [colsB_length]

/-- **A round is a let-program.** -/
theorem rdB_ok {pw pd o : ℕ} (hm : 0 < D.m)
    (hpw : ∀ u h, u < D.L → h < D.m → pw + u * D.m + h < o) (hpd : ∀ i < D.s, pd + i < o) :
    LetsOK (D.rdB j pw pd o) o := by
  have htL : D.tt j ≤ D.L := (min_le_right _ _).trans (Nat.div_le_self _ _)
  have p1 : LetsOK (D.sB j pw pd o) o := letsOK_ofFn fun w => by
    have hw : (w : ℕ) < 2 * D.tt j * D.m := w.2
    have h1 : (w : ℕ) / D.m < 2 * D.tt j := Nat.div_lt_of_lt_mul (by linarith)
    have h3 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    by_cases h0 : (w : ℕ) / D.m % 2 = 0
    · rw [ite_eq_left h0]
      apply bitE_varsLt
      refine ⟨vlt ?_, sumF_varsLt _ _ fun i hi => ⟨trivial, vlt ?_⟩⟩
      · have hu : (w : ℕ) / D.m / 2 < D.tt j := Nat.div_lt_of_lt_mul (by linarith)
        have := hpw ((w : ℕ) / D.m / 2) ((w : ℕ) % D.m) (lt_of_lt_of_le hu htL) h3
        exact lt_of_lt_of_le this (Nat.le_add_right _ _)
      · have := hpd i hi; omega
    · rw [ite_eq_right h0]
      have hk : 1 ≤ (w : ℕ) / D.m := Nat.pos_of_ne_zero (fun h => h0 (by rw [h]))
      refine D.mulE_varsLt (fun v hv => ?_) (fun v hv => ?_) <;>
      · have := half_prev_lt hk hv
        omega
  have p2 : LetsOK [cst 0] (o + D.nS j) := fun k hk => by simp at hk; subst hk; trivial
  have p3 := colsB_ok j o (D.tt j + 1) le_rfl
  have hcl : ∀ k ≤ D.tt j, oFd (D.tt j) (D.oCl j o k) < D.oT j o := fun k hk => by
    have : k * D.nCol (D.tt j) + D.nCol (D.tt j) ≤ (D.tt j + 1) * D.nCol (D.tt j) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    simp only [oFd, oT, oCl] at this ⊢
    simp only [nCol] at this ⊢
    omega
  have p4 : LetsOK (D.apB j o) (D.oT j o) := letsOK_ofFn fun k => by
    split_ifs with h0
    · trivial
    · exact ⟨vlt (by omega), vlt (by have := hcl ((k : ℕ) - 1) (by have := k.2; omega); omega)⟩
  have p5 : LetsOK (D.fnB j o) (D.oFn j o) := letsOK_ofFn fun k =>
    ⟨vlt (by simp only [oFn]; omega), ⟨trivial, vlt (by
      have := hcl k (by have := k.2; omega); simp only [oFn]; omega)⟩⟩
  have hfin : ∀ b k v, b < D.tt j → k < D.tt j + 1 → v < D.m →
      D.pMc j o (D.tt j + 1) b k v < D.oT j o := fun b k v hb hk hv => by
    have := pMc_lt (D := D) j (o := o) (c := D.tt j + 1) hb hk hv
    simp only [oT]; omega
  have p6 : LetsOK (D.e2B j o) (D.oE2 j o) := letsOK_ofFn fun w => by
    have hw : (w : ℕ) < D.s * ((D.tt j + 1) * D.m) := w.2
    have h2 : (w : ℕ) / D.m % (D.tt j + 1) < D.tt j + 1 := Nat.mod_lt _ (by omega)
    apply bitE_varsLt
    refine ⟨trivial, sumF_varsLt _ _ fun b hb => sumF_varsLt _ _ fun v hv => ⟨trivial, vlt ?_⟩⟩
    have := hfin b _ v (by omega) h2 hv
    simp only [oE2, oFn]; omega
  have p7 : LetsOK (D.zB j o) (D.oZ j o) := letsOK_ofFn fun w => by
    have hw : (w : ℕ) < D.s * (D.tt j + 1) := w.2
    refine eqE_varsLt (sumF_varsLt _ _ fun h hh => vlt ?_) trivial
    have e1 := idx2 hw hh
    have e2 : D.s * (D.tt j + 1) * D.m = D.s * D.nM (D.tt j) := by simp only [nM]; ring
    simp only [oZ]; omega
  have p8 : LetsOK (D.hB j o) (D.oH j o) := letsOK_ofFn fun i =>
    sumF_varsLt _ _ fun k hk => ⟨vlt (by simp only [oH, oZ, oE2]; omega), vlt (by
      have := idx2 i.2 hk; simp only [oH]; omega)⟩
  have p9 : LetsOK (D.dB j pd o) (D.oD j o) := letsOK_ofFn fun i =>
    ⟨vlt (by have := hpd i i.2; simp only [oD, oH, oZ, oE2, oFn, oT, oCl]; omega),
      ⟨trivial, vlt (by simp only [oD]; omega)⟩⟩
  unfold rdB
  refine LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append
    (LetsOK_append (LetsOK_append (LetsOK_append p1 (okBase p2 (by simp [sB])))
    (okBase p3 (by simp [sB]; ring))) (okBase p4 (by simp [sB, colsB_length]; ring)))
    (okBase p5 (by simp [sB, colsB_length, apB]; ring)))
    (okBase p6 (by simp [sB, colsB_length, apB, fnB]; ring)))
    (okBase p7 (by simp [sB, colsB_length, apB, fnB, e2B]; ring)))
    (okBase p8 (by simp [sB, colsB_length, apB, fnB, e2B, zB]; ring)))
    (okBase p9 (by simp [sB, colsB_length, apB, fnB, e2B, zB, hB]; ring))

end Round

/-! ### The decoder of a grid point -/

section Lev

variable {D}

theorem pdR_lt (o : ℕ) : ∀ j, ∀ i < D.s, D.pdR o j + i < D.oR0 o + D.oRd j
  | 0, i, hi => by simp only [pdR, oRd, oR0]; omega
  | j + 1, i, hi => by
    simp only [pdR, oRd]
    have := oD_add (D := D) j (D.oR0 o + D.oRd j)
    omega

theorem rdsB_ok (o : ℕ) (hm : 0 < D.m) : ∀ j, LetsOK (D.rdsB o j) (D.oR0 o)
  | 0 => fun k hk => by simp [rdsB] at hk
  | j + 1 => by
    rw [rdsB]
    refine LetsOK_append (rdsB_ok o hm j)
      (okBase (rdB_ok j hm (fun u h hu hh => ?_) (fun i hi => ?_)) ?_)
    · have := idx2 hu hh; simp only [oR0, nW]; omega
    · have := pdR_lt o j i hi; omega
    · rw [rdsB_length]

/-- **The decoder of a grid point is a let-program.** -/
theorem Lev_ok {pg o : ℕ} (hm : 0 < D.m) (hpg : pg + 1 + D.nW ≤ o) : LetsOK (D.Lev pg o) o := by
  have hd : ∀ i < D.s, D.pdR o (D.L + 1) + i < D.oFi o := fun i hi => pdR_lt o (D.L + 1) i hi
  have hoF : o + D.nW + D.s ≤ D.oFi o := by simp only [oFi, oR0]; omega
  have p1 : LetsOK (D.wvB pg) o := letsOK_ofFn fun w =>
    ⟨⟨trivial, eqE_varsLt (vlt (by have := w.2; omega)) trivial⟩,
      ⟨trivial, vlt (by have := w.2; omega)⟩⟩
  have p2 : LetsOK D.d0B (o + D.nW) := letsOK_ofFn fun _ => trivial
  have p3 := rdsB_ok o hm (D.L + 1)
  have q1 : LetsOK [sumF D.s fun i => var (D.pdR o (D.L + 1) + i),
      sumF (D.L + 1) fun v => eqE D.W (var (D.pSd o)) (cst (v : ℕ)),
      D.dvE (add (var pg) (var (D.pSd o))) D.es] (D.oFi o) := by
    intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · exact sumF_varsLt _ _ fun i hi => vlt (by have := hd i hi; omega)
    · exact sumF_varsLt _ _ fun v hv => eqE_varsLt (vlt (by simp only [pSd]; omega)) trivial
    · exact D.dvE_varsLt ⟨vlt (by omega), vlt (by simp only [pSd]; omega)⟩
  have q2 : LetsOK (D.cuB pg o) (D.oCu o) := letsOK_ofFn fun w =>
    D.dvE_varsLt ⟨vlt (by have := w.2; simp only [oCu]; omega),
      sumF_varsLt _ _ fun i hi => ⟨trivial, vlt (by have := hd i hi; simp only [oCu]; omega)⟩⟩
  have q3 : LetsOK [eqE D.W (add (add (sub (cst 1) (var (D.pLe o))) (sub (cst 1) (var (D.pC0 o))))
      (sumF D.nW fun w => sub (cst 1) (var (D.oCu o + w)))) (cst 0)] (D.pOk o) := by
    intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    exact eqE_varsLt ⟨⟨⟨trivial, vlt (by simp only [pLe, pOk, oCu]; omega)⟩,
      ⟨trivial, vlt (by simp only [pC0, pOk, oCu]; omega)⟩⟩,
      sumF_varsLt _ _ fun w hw => ⟨trivial, vlt (by simp only [pOk]; omega)⟩⟩ trivial
  have q4 : LetsOK (List.ofFn fun i : Fin D.s =>
      sub (cst 1) (eqE D.W (var (D.pdR o (D.L + 1) + i)) (cst 0))) (D.oU o) := letsOK_ofFn fun i =>
    ⟨trivial, eqE_varsLt (vlt (by have := hd i i.2; simp only [oU, pOk, oCu]; omega)) trivial⟩
  have p4 : LetsOK (D.finB pg o) (D.oFi o) := by
    unfold finB
    exact LetsOK_append (LetsOK_append (LetsOK_append q1 (okBase q2 (by simp)))
      (okBase q3 (by simp [cuB]; ring))) (okBase q4 (by simp [cuB]; ring))
  unfold Lev
  exact LetsOK_append (LetsOK_append (LetsOK_append p1 (okBase p2 (by simp [wvB])))
    (okBase p3 (by simp [wvB, d0B]; ring))) (okBase p4 (by simp [wvB, d0B, rdsB_length]; ring))

end Lev

end DPar

end DecC

end Refined

end LinearQuerySynthesis
