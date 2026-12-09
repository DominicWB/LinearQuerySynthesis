/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.PhaseProg

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# One stage of the evaluator as one program: the phases and the feedback update

The program `stProg` reads the numerators of the (permuted) stored matrix `V`, in the input
layout of the feedback program, followed by the words of a point of the grid. It runs the phase
program on the grid words, lays out the inputs of the feedback program (the matrix words and the
diagonal phase matrix, zero off the diagonal) in an adapter block, and runs the feedback program
on them.

* `stProg`, `stProg_ok`; `stV`: the values; `stProg_fix`, `stProg_allIn`.
* `phMat`: the phase matrix `diag(qpow_q(w, c_j))`; `znum_phMat`.
* **`stage_circuit`**: the outputs are the numerators of `CholE.feedbackC b f V (phMat …)`.
* `stProg_size`, **`stage_circuit_gates`**: at most `2 + 32w²(38 s (nZ + K + 1) + 404 (k+s+1)³)`
  gates.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace StageC

open SLC XC Exec CholC CholE

/-! ### Two facts about let-programs -/

theorem varsLt_of_mem {xs : List XE} {t : ℕ} (h : XLetsOK xs t) {x : XE} (hx : x ∈ xs) :
    x.VarsLt (t + xs.length) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact XE.VarsLt.mono (by omega) (h j hj)

/-- The entries of a shifted block are in range when those of the block are. -/
theorem allIn_pre_shift {xs : List XE} {t c W : ℕ} (hok : XLetsOK xs t) {v G : ℕ → ℤ}
    (hv : ∀ u < t + xs.length, v u = G (u + c)) (h : ∀ x ∈ xs, x.AllIn W v ∧ x.Pre v) :
    ∀ y ∈ xs.map (XE.shift c), y.AllIn W G ∧ y.Pre G := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have hl := varsLt_of_mem hok hx
  exact ⟨XE.allIn_shift (XE.allIn_congr hl hv (h x hx).1),
    XE.pre_shift (XE.pre_congr hl hv (h x hx).2)⟩

theorem numQ_div (b : ℕ) (n : ℤ) : numQ b ((n : ℚ) / 2 ^ b) = n := by
  unfold numQ
  rw [div_mul_cancel₀ _ (by positivity)]
  exact Int.floor_intCast n

/-! ### The layout -/

section Layout

variable (k s nZ K : ℕ)

/-- The number of matrix words. -/
def nW : ℕ := 2 * ((k + s) * (k + s))

/-- The number of inputs: the matrix words, then the grid words. -/
def nIn0 : ℕ := nW k s + nZ

/-- The start of the adapter block. -/
def oA : ℕ := nW k s + nZ + PhaseC.nPh s K

theorem nI_eq : ChildC.nI k s = nW k s + 2 * (s * s) := by
  unfold ChildC.nI nW; ring

end Layout

/-! ### The program -/

section Program

variable (k s nZ K q : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) (e f b w : ℕ)

/-- The adapter entry `p`: the matrix words, then the diagonal phases (zero elsewhere). -/
def adEnt (p : ℕ) : XE :=
  if p < nW k s then .e (.var p)
  else if p < nW k s + s * s then
    (if (p - nW k s) / s = (p - nW k s) % s then
      .e (.var (nW k s + PhaseC.xI nZ s K ((p - nW k s) / s) K 0)) else .e (.cst 0))
  else
    (if (p - nW k s - s * s) / s = (p - nW k s - s * s) % s then
      .e (.var (nW k s + PhaseC.xI nZ s K ((p - nW k s - s * s) / s) K 1)) else .e (.cst 0))

/-- **The program of one stage**: the phases, the adapter, and the feedback update. -/
def stProg : List XE :=
  (PhaseC.phProg nZ s K q a wr wi).map (XE.shift (nW k s)) ++
    (List.ofFn (fun p : Fin (ChildC.nI k s) => adEnt k s nZ K p) ++
      (ChildC.childProg k s e q f b w).map (XE.shift (oA k s nZ K)))

theorem stProg_length :
    (stProg k s nZ K q a wr wi e f b w).length =
      PhaseC.nPh s K + ChildC.nI k s + (ChildC.childProg k s e q f b w).length := by
  simp [stProg, PhaseC.phProg_length, Nat.add_assoc]

end Program

section OK

variable {k s nZ K q : ℕ} {a : ℕ → ℕ → ℕ} {wr wi : ℤ} {e f b w : ℕ}

theorem adEnt_varsLt {p : ℕ} (hp : p < ChildC.nI k s) :
    (adEnt k s nZ K p).VarsLt (oA k s nZ K) := by
  rw [nI_eq] at hp
  unfold adEnt
  split_ifs with h1 h2 h3 h4
  · show p < oA k s nZ K
    unfold oA; omega
  · show nW k s + PhaseC.xI nZ s K ((p - nW k s) / s) K 0 < oA k s nZ K
    have hl : (p - nW k s) / s < s := Nat.div_lt_of_lt_mul (by omega)
    have := PhaseC.xI_lt (nZ := nZ) hl (le_refl K) (by norm_num : 0 < 2)
    unfold oA; omega
  · trivial
  · show nW k s + PhaseC.xI nZ s K ((p - nW k s - s * s) / s) K 1 < oA k s nZ K
    have hl : (p - nW k s - s * s) / s < s := Nat.div_lt_of_lt_mul (by omega)
    have := PhaseC.xI_lt (nZ := nZ) hl (le_refl K) (by norm_num : 1 < 2)
    unfold oA; omega
  · trivial

theorem stProg_ok : XLetsOK (stProg k s nZ K q a wr wi e f b w) (nIn0 k s nZ) := by
  unfold stProg
  refine xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩
  · have := xLetsOK_map_shift (b := nW k s)
      (PhaseC.phProg_ok (nZ := nZ) (s := s) (K := K) (b := q) (a := a) (wr := wr) (wi := wi))
    rwa [show nZ + nW k s = nIn0 k s nZ by unfold nIn0; omega] at this
  · refine xLetsOK_ofFn_of_lt fun p => ?_
    rw [List.length_map, PhaseC.phProg_length,
      show nIn0 k s nZ + PhaseC.nPh s K = oA k s nZ K by unfold nIn0 oA; rfl]
    exact adEnt_varsLt p.2
  · have := xLetsOK_map_shift (b := oA k s nZ K) (ChildC.childProg_ok (k := k) (s := s) e q f b w)
    rw [List.length_map, PhaseC.phProg_length, List.length_ofFn]
    rwa [show ChildC.nI k s + oA k s nZ K = nIn0 k s nZ + PhaseC.nPh s K + ChildC.nI k s by
      unfold nIn0 oA; omega] at this

end OK

/-! ### The values -/

section Values

variable (k s nZ K q e f b w : ℕ) (a : ℕ → ℕ → ℕ) (wq : QC) (zv : ℕ → ℤ) (vr vi : ℕ → ℕ → ℤ)

/-- The numerators of the phase matrix, as the feedback program reads them. -/
def zrP (l m : ℕ) : ℤ := if l = m then PhaseC.xV nZ K q a wq zv l K 0 else 0
def ziP (l m : ℕ) : ℤ := if l = m then PhaseC.xV nZ K q a wq zv l K 1 else 0

/-- **The values of the stage program.** -/
noncomputable def stV (u : ℕ) : ℤ :=
  if u < nW k s then ChildC.inpC k s vr vi (zrP nZ K q a wq zv) (ziP nZ K q a wq zv) u
  else if u < oA k s nZ K then PhaseC.phV nZ s K q a wq zv (u - nW k s)
  else ChildC.cv k s e q f b w vr vi (zrP nZ K q a wq zv) (ziP nZ K q a wq zv) (u - oA k s nZ K)

end Values

/-- The input words: the matrix numerators, then the grid words. -/
def stIn (k s : ℕ) (vr vi : ℕ → ℕ → ℤ) (zv : ℕ → ℤ) (u : ℕ) : ℤ :=
  if u < nW k s then ChildC.inpC k s vr vi (fun _ _ => 0) (fun _ _ => 0) u else zv (u - nW k s)

/-- The phase matrix `diag(qpow_q(w, c_j))`. -/
def phMat (nZ s K q : ℕ) (a : ℕ → ℕ → ℕ) (wq : QC) (zv : ℕ → ℤ) : QArr s s :=
  QArr.ofMat (Matrix.diagonal fun j : Fin s => qpow q wq (PhaseC.cV nZ K a zv j).toNat)

section Lookup

variable {k s nZ K q e f b w : ℕ} {a : ℕ → ℕ → ℕ} {wq : QC} {zv : ℕ → ℤ} {vr vi : ℕ → ℕ → ℤ}

theorem nW_le_oA : nW k s ≤ oA k s nZ K := by unfold oA; omega

theorem stV_lt_nW {u : ℕ} (hu : u < nW k s) :
    stV k s nZ K q e f b w a wq zv vr vi u =
      ChildC.inpC k s vr vi (zrP nZ K q a wq zv) (ziP nZ K q a wq zv) u := by
  rw [stV, ite_eq_left hu]

theorem stV_ph {u : ℕ} (hu : u < nZ + PhaseC.nPh s K) :
    stV k s nZ K q e f b w a wq zv vr vi (u + nW k s) = PhaseC.phV nZ s K q a wq zv u := by
  rw [stV, ite_eq_right (by omega), ite_eq_left (by unfold oA; omega), Nat.add_sub_cancel]

theorem stV_ch (u : ℕ) :
    stV k s nZ K q e f b w a wq zv vr vi (u + oA k s nZ K) =
      ChildC.cv k s e q f b w vr vi (zrP nZ K q a wq zv) (ziP nZ K q a wq zv) u := by
  have := nW_le_oA (k := k) (s := s) (nZ := nZ) (K := K)
  rw [stV, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

theorem inpC_indep {zr zi zr' zi' : ℕ → ℕ → ℤ} {u : ℕ} (hu : u < nW k s) :
    ChildC.inpC k s vr vi zr zi u = ChildC.inpC k s vr vi zr' zi' u := by
  unfold nW at hu
  unfold ChildC.inpC
  split_ifs <;> rfl

theorem inpC_zr {zr zi : ℕ → ℕ → ℤ} {p : ℕ} (h1 : nW k s ≤ p) (h2 : p < nW k s + s * s) :
    ChildC.inpC k s vr vi zr zi p = zr ((p - nW k s) / s) ((p - nW k s) % s) := by
  unfold nW at h1 h2 ⊢
  rw [ChildC.inpC, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem inpC_zi {zr zi : ℕ → ℕ → ℤ} {p : ℕ} (h1 : nW k s + s * s ≤ p) :
    ChildC.inpC k s vr vi zr zi p = zi ((p - nW k s - s * s) / s) ((p - nW k s - s * s) % s) := by
  unfold nW at h1 ⊢
  rw [ChildC.inpC, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end Lookup

/-! ### The fixed point -/

section Fix

variable {k s nZ K q e f b w : ℕ} {a : ℕ → ℕ → ℕ} {wq : QC} {zv : ℕ → ℤ} {vr vi : ℕ → ℕ → ℤ}
  {wr wi : ℤ}

theorem adEnt_fix {p : ℕ} (hp : p < ChildC.nI k s) :
    stV k s nZ K q e f b w a wq zv vr vi (oA k s nZ K + p) =
      (adEnt k s nZ K p).eval (stV k s nZ K q e f b w a wq zv vr vi) := by
  rw [show oA k s nZ K + p = p + oA k s nZ K from Nat.add_comm _ _, stV_ch, ChildC.cv,
    ite_eq_left hp]
  have hp' := hp
  rw [nI_eq] at hp'
  unfold adEnt
  split_ifs with h1 h2 h3 h4
  · show _ = stV k s nZ K q e f b w a wq zv vr vi p
    rw [stV_lt_nW h1]
  · have hl : (p - nW k s) / s < s := Nat.div_lt_of_lt_mul (by omega)
    rw [inpC_zr (not_lt.1 h1) h2, zrP, ite_eq_left h3]
    show _ = stV k s nZ K q e f b w a wq zv vr vi
      (nW k s + PhaseC.xI nZ s K ((p - nW k s) / s) K 0)
    rw [Nat.add_comm (nW k s), stV_ph (PhaseC.xI_lt hl le_rfl (by norm_num)),
      PhaseC.phV_x hl le_rfl (by norm_num)]
  · rw [inpC_zr (not_lt.1 h1) h2, zrP, ite_eq_right h3]
    rfl
  · have hl : (p - nW k s - s * s) / s < s := Nat.div_lt_of_lt_mul (by omega)
    rw [inpC_zi (not_lt.1 h2), ziP, ite_eq_left h4]
    show _ = stV k s nZ K q e f b w a wq zv vr vi
      (nW k s + PhaseC.xI nZ s K ((p - nW k s - s * s) / s) K 1)
    rw [Nat.add_comm (nW k s), stV_ph (PhaseC.xI_lt hl le_rfl (by norm_num)),
      PhaseC.phV_x hl le_rfl (by norm_num)]
  · rw [inpC_zi (not_lt.1 h2), ziP, ite_eq_right h4]
    rfl

/-- **The values are a fixed point of the stage program**, given that the values of the feedback
program are a fixed point of it. -/
theorem stProg_fix (hw : wq = ⟨(wr : ℚ) / 2 ^ q, (wi : ℚ) / 2 ^ q⟩)
    (hch : XIsFix (ChildC.childProg k s e q f b w)
      (ChildC.cv k s e q f b w vr vi (zrP nZ K q a wq zv) (ziP nZ K q a wq zv)) (ChildC.nI k s)) :
    XIsFix (stProg k s nZ K q a wr wi e f b w) (stV k s nZ K q e f b w a wq zv vr vi)
      (nIn0 k s nZ) := by
  unfold stProg
  refine xIsFix_append.2 ⟨?_, xIsFix_append.2 ⟨?_, ?_⟩⟩
  · have h1 : XIsFix (PhaseC.phProg nZ s K q a wr wi)
        (fun u => stV k s nZ K q e f b w a wq zv vr vi (u + nW k s)) nZ :=
      xIsFix_congr PhaseC.phProg_ok
        (fun u hu => (stV_ph (by rwa [PhaseC.phProg_length] at hu)).symm) (PhaseC.phProg_fix hw)
    have := xIsFix_map_shift h1
    rwa [show nZ + nW k s = nIn0 k s nZ by unfold nIn0; omega] at this
  · rw [List.length_map, PhaseC.phProg_length]
    refine xIsFix_ofFn.2 fun p => ?_
    rw [show nIn0 k s nZ + PhaseC.nPh s K = oA k s nZ K by unfold nIn0 oA; rfl]
    exact adEnt_fix p.2
  · rw [List.length_map, PhaseC.phProg_length, List.length_ofFn]
    have h1 : XIsFix (ChildC.childProg k s e q f b w)
        (fun u => stV k s nZ K q e f b w a wq zv vr vi (u + oA k s nZ K)) (ChildC.nI k s) :=
      xIsFix_congr (ChildC.childProg_ok e q f b w) (fun u _ => (stV_ch u).symm) hch
    have := xIsFix_map_shift h1
    rwa [show ChildC.nI k s + oA k s nZ K = nIn0 k s nZ + PhaseC.nPh s K + ChildC.nI k s by
      unfold nIn0 oA; omega] at this

end Fix

/-! ### The ranges -/

section Ranges

variable {k s nZ K q e f b w : ℕ} {a : ℕ → ℕ → ℕ} {wq : QC} {zv : ℕ → ℤ} {vr vi : ℕ → ℕ → ℤ}
  {wr wi : ℤ}

/-- **Every entry of the stage program is in range**, given the ranges of the matrix words and of
the entries of the feedback program. -/
theorem stProg_allIn (R : PhaseC.RootOK K q wq) (hw : wq = ⟨(wr : ℚ) / 2 ^ q, (wi : ℚ) / 2 ^ q⟩)
    (hq3 : 3 ≤ q) (hz : ∀ t < nZ, 0 ≤ zv t ∧ zv t < 2 ^ K) (ha : ∀ j t, a j t < 2 ^ K)
    (hTW : PhaseC.Tph nZ K q < 2 ^ (w - 1))
    (hin : ∀ u < nW k s,
      InRange w (ChildC.inpC k s vr vi (zrP nZ K q a wq zv) (ziP nZ K q a wq zv) u))
    (hch : ∀ y ∈ ChildC.childProg k s e q f b w,
      y.AllIn w (ChildC.cv k s e q f b w vr vi (zrP nZ K q a wq zv) (ziP nZ K q a wq zv)) ∧
        y.Pre (ChildC.cv k s e q f b w vr vi (zrP nZ K q a wq zv) (ziP nZ K q a wq zv))) :
    ∀ y ∈ stProg k s nZ K q a wr wi e f b w, y.AllIn w (stV k s nZ K q e f b w a wq zv vr vi) ∧
      y.Pre (stV k s nZ K q e f b w a wq zv vr vi) := by
  intro y hy
  simp only [stProg, List.mem_append] at hy
  rcases hy with hy | hy | hy
  · exact allIn_pre_shift PhaseC.phProg_ok
      (fun u hu => (stV_ph (by rwa [PhaseC.phProg_length] at hu)).symm)
      (PhaseC.phProg_allIn (s := s) R hw hq3 hz ha hTW) y hy
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    have hp : (p : ℕ) < nW k s + 2 * (s * s) := lt_of_lt_of_eq p.2 (nI_eq k s)
    refine ⟨?_, ?_⟩
    · unfold adEnt
      split_ifs with h1 h2 h3 h4
      · show InRange w (stV k s nZ K q e f b w a wq zv vr vi p)
        rw [stV_lt_nW h1]; exact hin p h1
      · have hl : ((p : ℕ) - nW k s) / s < s := Nat.div_lt_of_lt_mul (by omega)
        show InRange w (stV k s nZ K q e f b w a wq zv vr vi
          (nW k s + PhaseC.xI nZ s K (((p : ℕ) - nW k s) / s) K 0))
        rw [Nat.add_comm (nW k s), stV_ph (PhaseC.xI_lt hl le_rfl (by norm_num)),
          PhaseC.phV_x hl le_rfl (by norm_num)]
        exact PhaseC.RT hTW (PhaseC.xV_le R hq3 le_rfl) (by omega)
      · exact PhaseC.RT hTW (show |(0 : ℤ)| ≤ 2 ^ 0 by norm_num) (by omega)
      · have hl : ((p : ℕ) - nW k s - s * s) / s < s := Nat.div_lt_of_lt_mul (by omega)
        show InRange w (stV k s nZ K q e f b w a wq zv vr vi
          (nW k s + PhaseC.xI nZ s K (((p : ℕ) - nW k s - s * s) / s) K 1))
        rw [Nat.add_comm (nW k s), stV_ph (PhaseC.xI_lt hl le_rfl (by norm_num)),
          PhaseC.phV_x hl le_rfl (by norm_num)]
        exact PhaseC.RT hTW (PhaseC.xV_le R hq3 le_rfl) (by omega)
      · exact PhaseC.RT hTW (show |(0 : ℤ)| ≤ 2 ^ 0 by norm_num) (by omega)
    · unfold adEnt
      split_ifs <;> trivial
  · exact allIn_pre_shift (ChildC.childProg_ok e q f b w) (fun u _ => (stV_ch u).symm) hch y hy

end Ranges

/-! ### The phase matrix -/

section PhMat

variable {nZ s K q : ℕ} {a : ℕ → ℕ → ℕ} {wq : QC} {zv : ℕ → ℤ}

theorem xV_top0 (l : ℕ) :
    PhaseC.xV nZ K q a wq zv l K 0 = numQ q (qpow q wq (PhaseC.cV nZ K a zv l).toNat).re := by
  rw [PhaseC.xV, ite_eq_left rfl, Nat.sub_self, pow_zero, Nat.div_one,
    ← qpow_eq_top q wq K _ (PhaseC.cV_toNat_lt l)]

theorem xV_top1 (l : ℕ) :
    PhaseC.xV nZ K q a wq zv l K 1 = numQ q (qpow q wq (PhaseC.cV nZ K a zv l).toNat).im := by
  rw [PhaseC.xV, ite_eq_right one_ne_zero, Nat.sub_self, pow_zero, Nat.div_one,
    ← qpow_eq_top q wq K _ (PhaseC.cV_toNat_lt l)]

/-- The phase matrix has the numerators `zrP`, `ziP` at scale `2^q`. -/
theorem znum_phMat :
    ChildC.ZNum q (phMat nZ s K q a wq zv) (zrP nZ K q a wq zv) (ziP nZ K q a wq zv) := by
  intro l m
  rw [phMat, QArr.get_ofMat_apply]
  by_cases hlm : l = m
  · subst hlm
    rw [Matrix.diagonal_apply_eq, zrP, ziP, ite_eq_left rfl, ite_eq_left rfl, xV_top0, xV_top1]
    have hd := qpow_den q wq (PhaseC.cV nZ K a zv l).toNat
    have hp : (2 : ℚ) ^ q ≠ 0 := by positivity
    apply QC.ext
    · show _ = ((numQ q _ : ℤ) : ℚ) / 2 ^ q
      rw [numQ_eq hd.1, mul_div_cancel_right₀ _ hp]
    · show _ = ((numQ q _ : ℤ) : ℚ) / 2 ^ q
      rw [numQ_eq hd.2, mul_div_cancel_right₀ _ hp]
  · rw [Matrix.diagonal_apply_ne _ hlm, zrP, ziP, ite_eq_right (fun h => hlm (Fin.ext h)),
      ite_eq_right (fun h => hlm (Fin.ext h))]
    apply QC.ext <;> simp

end PhMat

/-! ### The circuit -/

/-- The circuit of one stage. -/
def stCirc (k s nZ K q : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) (e f b w : ℕ) : List Gt :=
  xwcirc w (nIn0 k s nZ) (xletsProg (nIn0 k s nZ) (stProg k s nZ K q a wr wi e f b w))

/-- The output word of variable `u`. -/
def stOut (k s nZ K q : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) (e f b w u : ℕ) : List ℕ :=
  xwout w (nIn0 k s nZ) (xletsProg (nIn0 k s nZ) (stProg k s nZ K q a wr wi e f b w))
    (xletsReg (nIn0 k s nZ) (stProg k s nZ K q a wr wi e f b w) u)

section Circuit

variable {k s nZ K q e f b w : ℕ} {a : ℕ → ℕ → ℕ} {wq : QC} {zv : ℕ → ℤ} {vr vi : ℕ → ℕ → ℤ}
  {wr wi : ℤ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}

theorem fRI_lt {i c : ℕ} (hi : i < k) (hc : c < k) :
    ChildC.fRI k s i c < ChildC.nI k s + (ChildC.childProg k s e q f b w).length := by
  have h1 := lt_block hi hc
  rw [ChildC.childProg_length]; unfold ChildC.fRI
  have := le_trans ChildC.nI_le_oC (le_trans ChildC.oC_le_oG
    (le_trans ChildC.oG_le_oZ (ChildC.oZ_le_oF (k := k) (s := s))))
  omega

theorem fII_lt {i c : ℕ} (hi : i < k) (hc : c < k) :
    ChildC.fII k s i c < ChildC.nI k s + (ChildC.childProg k s e q f b w).length := by
  have h1 := lt_block hi hc
  rw [ChildC.childProg_length]; unfold ChildC.fII
  have := le_trans ChildC.nI_le_oC (le_trans ChildC.oC_le_oG
    (le_trans ChildC.oG_le_oZ (ChildC.oZ_le_oF (k := k) (s := s))))
  omega

/-- **The Boolean circuit of one stage.** On the numerators of a matrix `V` (scale `2^e`, in the
input layout of the feedback program) followed by the words `z_t ∈ [0, 2^K)` of a grid point, with
coefficients `a_{jt} < 2^K` and a root `w` with numerators `wr`, `wi` at scale `2^q ≥ 8` satisfying
the hypotheses of `qpow_err`, under the norm hypotheses of `CholE.feedbackC_err` for `V` and the
phase matrix `phMat`, and for a word length with `(k+s+1)⁴2^{e+q+2f+b+16} < 2^{w-1}` and
`(nZ+1)2^{2K+3q+8} < 2^{w-1}`, the circuit `stCirc` is well formed, has at most `2 + 32w²·size`
gates, and its output words hold the numerators of `CholE.feedbackC b f V (phMat …)` at scale
`2^b`. -/
theorem stage_circuit (R : PhaseC.RootOK K q wq)
    (hw : wq = ⟨(wr : ℚ) / 2 ^ q, (wi : ℚ) / 2 ^ q⟩) (hq3 : 3 ≤ q)
    (hz : ∀ t < nZ, 0 ≤ zv t ∧ zv t < 2 ^ K) (ha : ∀ j t, a j t < 2 ^ K)
    (N : ChildC.Norms V (phMat nZ s K q a wq zv) f) (hV : ChildC.VNum (k := k) e V vr vi)
    (hB : ChildC.Bd k s e q f b < 2 ^ (w - 1)) (hTW : PhaseC.Tph nZ K q < 2 ^ (w - 1)) :
    WF (nIn0 k s nZ * w) (stCirc k s nZ K q a wr wi e f b w) ∧
      (stCirc k s nZ K q a wr wi e f b w).length ≤
        2 + 32 * w ^ 2 * xletsSize (stProg k s nZ K q a wr wi e f b w) ∧
      ∀ i c : Fin k,
        Holds (run (inBits w (nIn0 k s nZ) (stIn k s vr vi zv)) (nIn0 k s nZ * w)
            (stCirc k s nZ K q a wr wi e f b w))
          (stOut k s nZ K q a wr wi e f b w (oA k s nZ K + ChildC.fRI k s i c)) w
          (numQ b ((feedbackC b f V (phMat nZ s K q a wq zv)).get i c).re) ∧
        Holds (run (inBits w (nIn0 k s nZ) (stIn k s vr vi zv)) (nIn0 k s nZ * w)
            (stCirc k s nZ K q a wr wi e f b w))
          (stOut k s nZ K q a wr wi e f b w (oA k s nZ K + ChildC.fII k s i c)) w
          (numQ b ((feedbackC b f V (phMat nZ s K q a wq zv)).get i c).im) := by
  have hZ := znum_phMat (nZ := nZ) (s := s) (K := K) (q := q) (a := a) (wq := wq) (zv := zv)
  obtain ⟨hfix, hall⟩ := ChildC.child_fix_ranges (b := b) (w := w) N hV hZ hB
  have hin : ∀ u < nW k s,
      InRange w (ChildC.inpC k s vr vi (zrP nZ K q a wq zv) (ziP nZ K q a wq zv) u) :=
    fun u hu => ChildC.inpC_in N hV hZ hB (by rw [nI_eq]; omega)
  have hfixS := stProg_fix (nZ := nZ) (K := K) (a := a) (zv := zv) hw hfix
  have hallS := stProg_allIn R hw hq3 hz ha hTW hin hall
  have hxin : ∀ u < nIn0 k s nZ,
      stIn k s vr vi zv u = stV k s nZ K q e f b w a wq zv vr vi u := by
    intro u hu
    by_cases h : u < nW k s
    · rw [stIn, ite_eq_left h, stV_lt_nW h]; exact inpC_indep h
    · obtain ⟨t, rfl⟩ : ∃ t, u = t + nW k s := ⟨u - nW k s, by omega⟩
      have ht : t < nZ := by unfold nIn0 at hu; omega
      rw [stIn, ite_eq_right h, Nat.add_sub_cancel, stV_ph (by omega), PhaseC.phV_z ht]
  have hrange : ∀ u < nIn0 k s nZ, InRange w (stV k s nZ K q e f b w a wq zv vr vi u) := by
    intro u hu
    by_cases h : u < nW k s
    · rw [stV_lt_nW h]; exact hin u h
    · obtain ⟨t, rfl⟩ : ∃ t, u = t + nW k s := ⟨u - nW k s, by omega⟩
      have ht : t < nZ := by unfold nIn0 at hu; omega
      rw [stV_ph (by omega), PhaseC.phV_z ht]
      exact PhaseC.RT hTW
        (show |zv t| ≤ 2 ^ K by rw [abs_of_nonneg (hz t ht).1]; exact (hz t ht).2.le) (by omega)
  have hw1 : 1 ≤ w := by have := ChildC.w_three hB; omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hw1 stProg_ok hxin hrange hfixS hallS
  refine ⟨c1, c3, fun i c => ⟨?_, ?_⟩⟩
  · have hlt : oA k s nZ K + ChildC.fRI k s i c <
        nIn0 k s nZ + (stProg k s nZ K q a wr wi e f b w).length := by
      have := fRI_lt (s := s) (e := e) (q := q) (f := f) (b := b) (w := w) i.2 c.2
      rw [stProg_length]; unfold oA nIn0; omega
    have hval : stV k s nZ K q e f b w a wq zv vr vi (oA k s nZ K + ChildC.fRI k s i c) =
        numQ b ((feedbackC b f V (phMat nZ s K q a wq zv)).get i c).re := by
      rw [Nat.add_comm (oA k s nZ K), stV_ch, ChildC.cv_fR i.2 c.2,
        (ChildC.feedbackC_num f b hV hZ i c).1, numQ_div]
    have := c2 _ hlt
    rwa [hval] at this
  · have hlt : oA k s nZ K + ChildC.fII k s i c <
        nIn0 k s nZ + (stProg k s nZ K q a wr wi e f b w).length := by
      have := fII_lt (s := s) (e := e) (q := q) (f := f) (b := b) (w := w) i.2 c.2
      rw [stProg_length]; unfold oA nIn0; omega
    have hval : stV k s nZ K q e f b w a wq zv vr vi (oA k s nZ K + ChildC.fII k s i c) =
        numQ b ((feedbackC b f V (phMat nZ s K q a wq zv)).get i c).im := by
      rw [Nat.add_comm (oA k s nZ K), stV_ch, ChildC.cv_fI i.2 c.2,
        (ChildC.feedbackC_num f b hV hZ i c).2, numQ_div]
    have := c2 _ hlt
    rwa [hval] at this

/-- The fixed point, the ranges and the output values of the stage program, under the hypotheses
of `stage_circuit` (for composing it with other programs). -/
theorem stage_parts (R : PhaseC.RootOK K q wq)
    (hw : wq = ⟨(wr : ℚ) / 2 ^ q, (wi : ℚ) / 2 ^ q⟩) (hq3 : 3 ≤ q)
    (hz : ∀ t < nZ, 0 ≤ zv t ∧ zv t < 2 ^ K) (ha : ∀ j t, a j t < 2 ^ K)
    (N : ChildC.Norms V (phMat nZ s K q a wq zv) f) (hV : ChildC.VNum (k := k) e V vr vi)
    (hB : ChildC.Bd k s e q f b < 2 ^ (w - 1)) (hTW : PhaseC.Tph nZ K q < 2 ^ (w - 1)) :
    XIsFix (stProg k s nZ K q a wr wi e f b w) (stV k s nZ K q e f b w a wq zv vr vi)
        (nIn0 k s nZ) ∧
      (∀ y ∈ stProg k s nZ K q a wr wi e f b w, y.AllIn w (stV k s nZ K q e f b w a wq zv vr vi) ∧
        y.Pre (stV k s nZ K q e f b w a wq zv vr vi)) ∧
      (∀ u < nIn0 k s nZ, InRange w (stV k s nZ K q e f b w a wq zv vr vi u)) ∧
      ∀ i c : Fin k,
        stV k s nZ K q e f b w a wq zv vr vi (oA k s nZ K + ChildC.fRI k s i c) =
          numQ b ((feedbackC b f V (phMat nZ s K q a wq zv)).get i c).re ∧
        stV k s nZ K q e f b w a wq zv vr vi (oA k s nZ K + ChildC.fII k s i c) =
          numQ b ((feedbackC b f V (phMat nZ s K q a wq zv)).get i c).im := by
  have hZ := znum_phMat (nZ := nZ) (s := s) (K := K) (q := q) (a := a) (wq := wq) (zv := zv)
  obtain ⟨hfix, hall⟩ := ChildC.child_fix_ranges (b := b) (w := w) N hV hZ hB
  have hin : ∀ u < nW k s,
      InRange w (ChildC.inpC k s vr vi (zrP nZ K q a wq zv) (ziP nZ K q a wq zv) u) :=
    fun u hu => ChildC.inpC_in N hV hZ hB (by rw [nI_eq]; omega)
  refine ⟨stProg_fix (nZ := nZ) (K := K) (a := a) (zv := zv) hw hfix,
    stProg_allIn R hw hq3 hz ha hTW hin hall, fun u hu => ?_, fun i c => ⟨?_, ?_⟩⟩
  · by_cases h : u < nW k s
    · rw [stV_lt_nW h]; exact hin u h
    · obtain ⟨t, rfl⟩ : ∃ t, u = t + nW k s := ⟨u - nW k s, by omega⟩
      have ht : t < nZ := by unfold nIn0 at hu; omega
      rw [stV_ph (by omega), PhaseC.phV_z ht]
      exact PhaseC.RT hTW
        (show |zv t| ≤ 2 ^ K by rw [abs_of_nonneg (hz t ht).1]; exact (hz t ht).2.le) (by omega)
  · rw [Nat.add_comm (oA k s nZ K), stV_ch, ChildC.cv_fR i.2 c.2,
      (ChildC.feedbackC_num f b hV hZ i c).1, numQ_div]
  · rw [Nat.add_comm (oA k s nZ K), stV_ch, ChildC.cv_fI i.2 c.2,
      (ChildC.feedbackC_num f b hV hZ i c).2, numQ_div]

end Circuit

/-! ### The size of the program -/

section Size

variable {k s nZ K q e f b w : ℕ} {a : ℕ → ℕ → ℕ} {wr wi : ℤ}

theorem size_stepE (j t r : ℕ) : (PhaseC.stepE nZ s K q wr wi j t r).size = 16 := by
  unfold PhaseC.stepE; split_ifs <;> rfl

theorem size_xEnt_le (p : ℕ) : (PhaseC.xEnt nZ s K q wr wi p).size ≤ 16 := by
  unfold PhaseC.xEnt
  split_ifs
  · simp [WExp.size]
  · simp [WExp.size]
  · rw [size_stepE]

theorem size_sumA (j : ℕ) : (PhaseC.sumA nZ a j).size = 3 * nZ + 1 := by
  unfold PhaseC.sumA
  rw [ChildC.size_sumE]
  simp only [WExp.size, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- The phase program has at most `38 s (nZ + K + 1)` instructions. -/
theorem phProg_size : xletsSize (PhaseC.phProg nZ s K q a wr wi) ≤ 38 * s * (nZ + K + 1) := by
  unfold PhaseC.phProg
  rw [xletsSize_append, xletsSize_append, xletsSize_ofFn, xletsSize_ofFn, xletsSize_ofFn]
  have h1 : ∀ j : Fin s, (XE.e (PhaseC.expE nZ K a j)).size = 6 * nZ + 6 := fun j => by
    show WExp.size _ = _
    unfold PhaseC.expE
    simp only [WExp.size, size_sumA]
    ring
  have h2 : ∀ p : Fin (s * K), (XE.e (PhaseC.bitE nZ (p / K) (p % K))).size = 5 := fun p => rfl
  have h4 : ∑ p : Fin (s * (2 * (K + 1))), (XE.e (PhaseC.xEnt nZ s K q wr wi p)).size ≤
      s * (2 * (K + 1)) * 16 := by
    calc ∑ p : Fin (s * (2 * (K + 1))), (XE.e (PhaseC.xEnt nZ s K q wr wi p)).size
        ≤ ∑ _p : Fin (s * (2 * (K + 1))), 16 :=
          Finset.sum_le_sum fun p _ => size_xEnt_le (nZ := nZ) (s := s) (K := K) (q := q) p
      _ = s * (2 * (K + 1)) * 16 := by simp
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have e : 38 * s * (nZ + K + 1) =
      s * (6 * nZ + 6) + s * K * 5 + s * (2 * (K + 1)) * 16 + (32 * (s * nZ) + s * K) := by ring
  omega

theorem adEnt_size_le (p : ℕ) : (adEnt k s nZ K p).size ≤ 1 := by
  unfold adEnt
  split_ifs <;> simp [XE.size, WExp.size]

/-- **The stage program has `O(s (nZ + K) + (k+s)³)` instructions.** -/
theorem stProg_size :
    xletsSize (stProg k s nZ K q a wr wi e f b w) ≤
      38 * s * (nZ + K + 1) + 404 * (k + s + 1) ^ 3 := by
  unfold stProg
  rw [xletsSize_append, xletsSize_append, xletsSize_map_shift, xletsSize_map_shift,
    xletsSize_ofFn]
  have h1 := phProg_size (nZ := nZ) (s := s) (K := K) (q := q) (a := a) (wr := wr) (wi := wi)
  have h2 := ChildC.childProg_size (k := k) (s := s) (e := e) (q := q) (f := f) (b := b) (w := w)
  have h3 : ∑ p : Fin (ChildC.nI k s), (adEnt k s nZ K p).size ≤ ChildC.nI k s := by
    calc ∑ p : Fin (ChildC.nI k s), (adEnt k s nZ K p).size ≤ ∑ _p : Fin (ChildC.nI k s), 1 :=
          Finset.sum_le_sum fun p _ => adEnt_size_le (k := k) (s := s) (nZ := nZ) (K := K) p
      _ = ChildC.nI k s := by simp
  have h4 : ChildC.nI k s ≤ 4 * (k + s + 1) ^ 3 := by
    unfold ChildC.nI
    have hs : s ≤ k + s + 1 := by omega
    have hks : k + s ≤ k + s + 1 := by omega
    calc 2 * ((k + s) * (k + s)) + 2 * (s * s) ≤
        2 * ((k + s + 1) * (k + s + 1)) + 2 * ((k + s + 1) * (k + s + 1)) := by gcongr
      _ = 4 * ((k + s + 1) ^ 2 * 1) := by ring
      _ ≤ 4 * ((k + s + 1) ^ 2 * (k + s + 1)) := by gcongr; omega
      _ = 4 * (k + s + 1) ^ 3 := by ring
  omega

end Size

/-- **The Boolean circuit of one stage, with its gate count**: the statement of `stage_circuit`
with at most `2 + 32w²(38 s (nZ + K + 1) + 404 (k + s + 1)³)` gates. -/
theorem stage_circuit_gates {k s nZ K q e f b w : ℕ} {a : ℕ → ℕ → ℕ} {wq : QC} {zv : ℕ → ℤ}
    {vr vi : ℕ → ℕ → ℤ} {wr wi : ℤ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (R : PhaseC.RootOK K q wq) (hw : wq = ⟨(wr : ℚ) / 2 ^ q, (wi : ℚ) / 2 ^ q⟩) (hq3 : 3 ≤ q)
    (hz : ∀ t < nZ, 0 ≤ zv t ∧ zv t < 2 ^ K) (ha : ∀ j t, a j t < 2 ^ K)
    (N : ChildC.Norms V (phMat nZ s K q a wq zv) f) (hV : ChildC.VNum (k := k) e V vr vi)
    (hB : ChildC.Bd k s e q f b < 2 ^ (w - 1)) (hTW : PhaseC.Tph nZ K q < 2 ^ (w - 1)) :
    WF (nIn0 k s nZ * w) (stCirc k s nZ K q a wr wi e f b w) ∧
      (stCirc k s nZ K q a wr wi e f b w).length ≤
        2 + 32 * w ^ 2 * (38 * s * (nZ + K + 1) + 404 * (k + s + 1) ^ 3) ∧
      ∀ i c : Fin k,
        Holds (run (inBits w (nIn0 k s nZ) (stIn k s vr vi zv)) (nIn0 k s nZ * w)
            (stCirc k s nZ K q a wr wi e f b w))
          (stOut k s nZ K q a wr wi e f b w (oA k s nZ K + ChildC.fRI k s i c)) w
          (numQ b ((feedbackC b f V (phMat nZ s K q a wq zv)).get i c).re) ∧
        Holds (run (inBits w (nIn0 k s nZ) (stIn k s vr vi zv)) (nIn0 k s nZ * w)
            (stCirc k s nZ K q a wr wi e f b w))
          (stOut k s nZ K q a wr wi e f b w (oA k s nZ K + ChildC.fII k s i c)) w
          (numQ b ((feedbackC b f V (phMat nZ s K q a wq zv)).get i c).im) := by
  obtain ⟨c1, c2, c3⟩ := stage_circuit R hw hq3 hz ha N hV hB hTW
  refine ⟨c1, c2.trans ?_, c3⟩
  have := stProg_size (k := k) (s := s) (nZ := nZ) (K := K) (q := q) (a := a) (wr := wr)
    (wi := wi) (e := e) (f := f) (b := b) (w := w)
  have h := Nat.mul_le_mul_left (32 * w ^ 2) this
  omega

/-! ### The evaluator's child matrix -/

section Evaluator

variable {k s L m : ℕ} {𝔽 : Type*} [Field 𝔽]

theorem cV_code (Kc : Bin.Code 𝔽 s m) (z : BGrid L m) (j : Fin s) :
    (PhaseC.cV (1 + L * m) (estar L) (PhaseC.codeCoef (L := L) Kc) (PhaseC.gridWord z) j).toNat =
      (Bin.pairB (freqB (L := L) Kc.coord Kc.α j) z).val := by
  have e : PhaseC.cV (1 + L * m) (estar L) (PhaseC.codeCoef (L := L) Kc) (PhaseC.gridWord z) j =
      PhaseC.cV (1 + L * m) (estar L) (fun _ t => PhaseC.gridCoef (freqB (L := L) Kc.coord Kc.α j) t)
        (PhaseC.gridWord z) j := by
    simp only [PhaseC.cV, PhaseC.codeCoef, dite_eq_left j.2, Fin.eta]
  rw [e, PhaseC.cV_grid, Int.toNat_natCast]

/-- The phase matrix of the binary grid is the evaluator's. -/
theorem phMat_grid (q : ℕ) (Kc : Bin.Code 𝔽 s m) (z : BGrid L m) :
    phMat (1 + L * m) s (estar L) q (PhaseC.codeCoef (L := L) Kc) (rootQ q (estar L))
      (PhaseC.gridWord z) = Bin.phaseQB q Kc z := by
  simp only [phMat, Bin.phaseQB, cV_code]

/-- The numerators of a dyadic matrix at scale `2^e`, by position. -/
def vrOf (e : ℕ) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (x y : ℕ) : ℤ :=
  if h : x < k + s ∧ y < k + s then numQ e (V (ChildC.toIx x h.1) (ChildC.toIx y h.2)).re else 0

def viOf (e : ℕ) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (x y : ℕ) : ℤ :=
  if h : x < k + s ∧ y < k + s then numQ e (V (ChildC.toIx x h.1) (ChildC.toIx y h.2)).im else 0

theorem ix_lt (x : Fin k ⊕ Fin s) : ChildC.ix x < k + s := by
  cases x with
  | inl i => simp only [ChildC.ix, Sum.elim_inl]; omega
  | inr j => simp only [ChildC.ix, Sum.elim_inr]; omega

theorem toIx_ix (x : Fin k ⊕ Fin s) (h : ChildC.ix x < k + s) :
    ChildC.toIx (ChildC.ix x) h = x := by
  cases x with
  | inl i => simp [ChildC.toIx, ChildC.ix]
  | inr j => simp [ChildC.toIx, ChildC.ix]

/-- A matrix with entries at scale `2^e` has the numerators `vrOf`, `viOf`. -/
theorem vnum_of_den {e : ℕ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (hd : ∀ x y, DenC (2 ^ e) (V x y)) : ChildC.VNum (k := k) e V (vrOf e V) (viOf e V) := by
  intro x y
  have hxy : ChildC.ix x < k + s ∧ ChildC.ix y < k + s := ⟨ix_lt x, ix_lt y⟩
  have hp : (2 : ℚ) ^ e ≠ 0 := by positivity
  rw [vrOf, viOf, dite_eq_left hxy, dite_eq_left hxy]
  simp only [toIx_ix]
  apply QC.ext
  · show _ = ((numQ e _ : ℤ) : ℚ) / 2 ^ e
    rw [numQ_eq (hd x y).1, mul_div_cancel_right₀ _ hp]
  · show _ = ((numQ e _ : ℤ) : ℚ) / 2 ^ e
    rw [numQ_eq (hd x y).2, mul_div_cancel_right₀ _ hp]

/-- **The norm hypotheses of a step of the evaluator** follow from those of
`reduceStepB_of_blkD`. -/
theorem norms_of_step (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s)) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin k ⊕ Fin s) ℂ) {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε)
    (he1 : ε ≤ 1 / 16) (hD : ‖blkD (permMat π⁻¹ * U)‖ ≤ 1 / 2) (hs : 1 ≤ s)
    (Kc : Bin.Code 𝔽 s m) (t : ℕ) (z : BGrid L m) :
    ChildC.Norms (permRowsQ π V') (Bin.phaseQB (phaseBits s (estar L) t) Kc z)
      (cholBits k s t) := by
  set W := permMat π⁻¹ * U
  have hW : W ∈ Matrix.unitaryGroup (Fin k ⊕ Fin s) ℂ :=
    Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hU
  have hWe : ‖cm (permRowsQ π V') - W‖ ≤ ε := by
    rw [cm_permRowsQ, ← Matrix.mul_sub]
    exact norm_mul_le_of_norm_le_one
      (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) hUe
  have hW1 : ‖W‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hW
  obtain ⟨hpb, hph1, hfc, -, hph16⟩ := CholE.stepC_params k s (estar L) t
  have hZt := Bin.phaseQB_err hpb hph1 Kc z
  have hZ1 : ‖Refined.binPhase Kc.coord Kc.α z‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (Bin.binPhase_mem_unitaryGroup Kc z)
  refine ⟨?_, ?_, ?_, hs, hfc⟩
  · have := norm_sub_norm_le (cm (permRowsQ π V')) W; linarith
  · have h1 : ‖blkD (cm (permRowsQ π V')) - blkD W‖ ≤ ε := by
      have : blkD (cm (permRowsQ π V')) - blkD W = (cm (permRowsQ π V') - W).toBlocks₂₂ := by
        ext i j; rfl
      rw [this]; exact (norm_toBlocks₂₂_le _).trans hWe
    have h2 : ‖blkD W‖ ≤ 1 := (norm_toBlocks₂₂_le _).trans hW1
    have := norm_sub_norm_le (blkD (cm (permRowsQ π V'))) (blkD W)
    linarith
  · have := norm_sub_norm_le (cm (Bin.phaseQB (phaseBits s (estar L) t) Kc z).get)
      (Refined.binPhase Kc.coord Kc.α z)
    linarith

/-- The stage circuit at the bit parameters of the evaluator for accuracy `2^{-t}`. -/
def chCirc (k s L m t e w : ℕ) (Kc : Bin.Code 𝔽 s m) : List Gt :=
  stCirc k s (1 + L * m) (estar L) (phaseBits s (estar L) t) (PhaseC.codeCoef (L := L) Kc)
    (PhaseC.rootRe (phaseBits s (estar L) t) (estar L))
    (PhaseC.rootIm (phaseBits s (estar L) t) (estar L)) e (cholBits k s t) (stepBits k s t) w

/-- The output word of variable `u`. -/
def chOut (k s L m t e w : ℕ) (Kc : Bin.Code 𝔽 s m) (u : ℕ) : List ℕ :=
  stOut k s (1 + L * m) (estar L) (phaseBits s (estar L) t) (PhaseC.codeCoef (L := L) Kc)
    (PhaseC.rootRe (phaseBits s (estar L) t) (estar L))
    (PhaseC.rootIm (phaseBits s (estar L) t) (estar L)) e (cholBits k s t) (stepBits k s t) w u

/-- The input words of the stage circuit for the supplied matrix `V'`, the permutation `π` and the
grid point `z`: the numerators of `P_π⁻¹ V'` at scale `2^e`, then the words of `z`. -/
def chIn (e : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (π : Equiv.Perm (Fin k ⊕ Fin s))
    (z : BGrid L m) : ℕ → ℤ :=
  stIn k s (vrOf e (permRowsQ π V')) (viOf e (permRowsQ π V')) (PhaseC.gridWord z)

theorem codeCoef_lt (Kc : Bin.Code 𝔽 s m) (j t : ℕ) :
    PhaseC.codeCoef (L := L) Kc j t < 2 ^ estar L := by
  unfold PhaseC.codeCoef
  split_ifs
  · exact PhaseC.gridCoef_lt _ t
  · positivity

/-- **The Boolean circuit of the evaluator's child matrix.** For the supplied matrix `V'` of a
stage, with entries at scale `2^e`, a row permutation `π` and a point `z` of the binary grid, under
the hypotheses of `reduceStepB_of_blkD` (with `s ≥ 1`) and for a word length `w` with
`(k+s+1)⁴2^{e+q+2f+b+16} < 2^{w-1}` and `(nZ+1)2^{2e_*+3q+8} < 2^{w-1}` at the evaluator's bit
parameters `q = phaseBits`, `f = cholBits`, `b = stepBits`, the stage circuit is well formed, has at
most `2 + 32w²(38 s (1 + Lm + e_* + 1) + 404 (k+s+1)³)` gates, and on the numerators of `P_π⁻¹ V'`
and the words of `z` its output words hold the numerators of the evaluator's child matrix
`childQB V' π Kc t z` at scale `2^b`. -/
theorem childQB_circuit (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s)) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin k ⊕ Fin s) ℂ) {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε)
    (he1 : ε ≤ 1 / 16) (hD : ‖blkD (permMat π⁻¹ * U)‖ ≤ 1 / 2) (hs : 1 ≤ s)
    (Kc : Bin.Code 𝔽 s m) (t : ℕ) (z : BGrid L m) {e w : ℕ}
    (hden : ∀ x y, DenC (2 ^ e) (V' x y))
    (hB : ChildC.Bd k s e (phaseBits s (estar L) t) (cholBits k s t) (stepBits k s t) <
      2 ^ (w - 1))
    (hTW : PhaseC.Tph (1 + L * m) (estar L) (phaseBits s (estar L) t) < 2 ^ (w - 1)) :
    WF (nIn0 k s (1 + L * m) * w) (chCirc k s L m t e w Kc) ∧
      (chCirc k s L m t e w Kc).length ≤
        2 + 32 * w ^ 2 * (38 * s * (1 + L * m + estar L + 1) + 404 * (k + s + 1) ^ 3) ∧
      ∀ i c : Fin k,
        Holds (run (inBits w (nIn0 k s (1 + L * m)) (chIn e V' π z)) (nIn0 k s (1 + L * m) * w)
            (chCirc k s L m t e w Kc))
          (chOut k s L m t e w Kc (oA k s (1 + L * m) (estar L) + ChildC.fRI k s i c)) w
          (numQ (stepBits k s t) ((Bin.childQB V' π Kc t z).get i c).re) ∧
        Holds (run (inBits w (nIn0 k s (1 + L * m)) (chIn e V' π z)) (nIn0 k s (1 + L * m) * w)
            (chCirc k s L m t e w Kc))
          (chOut k s L m t e w Kc (oA k s (1 + L * m) (estar L) + ChildC.fII k s i c)) w
          (numQ (stepBits k s t) ((Bin.childQB V' π Kc t z).get i c).im) := by
  obtain ⟨hpb, hph1, -, -, -⟩ := CholE.stepC_params k s (estar L) t
  have hden' : ∀ x y, DenC (2 ^ e) (permRowsQ π V' x y) := fun x y => hden (π x) y
  have N := norms_of_step V' π hU hUe he1 hD hs Kc t z
  rw [← phMat_grid (phaseBits s (estar L) t) Kc z] at N
  obtain ⟨c1, c2, c3⟩ := stage_circuit_gates (PhaseC.rootOK hpb hph1)
    (PhaseC.rootQ_num (phaseBits s (estar L) t) (estar L)) (by omega)
    (fun _ _ => PhaseC.gridWord_bound z) (codeCoef_lt Kc) N (vnum_of_den hden') hB hTW
  have hchild : Bin.childQB V' π Kc t z = feedbackC (stepBits k s t) (cholBits k s t)
      (permRowsQ π V') (Bin.phaseQB (phaseBits s (estar L) t) Kc z) := by
    simp only [Bin.childQB, sumView_sumArr]
  refine ⟨c1, c2, fun i c => ?_⟩
  rw [hchild, ← phMat_grid (phaseBits s (estar L) t) Kc z]
  exact c3 i c

end Evaluator

end StageC

end Refined

end LinearQuerySynthesis
