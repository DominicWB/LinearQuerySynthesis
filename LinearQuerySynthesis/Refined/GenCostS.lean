/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenSmall

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the entries of the stage programs are small

Under the bounds of the cost theorems of the stage generators (every number of every environment at most `M`) and
`431 M⁶ < 2^Z`, every entry of the four counted stage programs is small (`XSmall Z`), so the instructions of their
word programs meet the size condition of the gate compiler (`xletsProg_small`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

open Gen SLC XC RT Exec

theorem bdS {M Z c d : ℕ} (hM : 1 ≤ M) (h : 431 * M ^ 6 < 2 ^ Z) (hc : c ≤ 431) (hd : d ≤ 6) :
    bd M (c, d) < 2 ^ Z := by
  have h1 : M ^ d ≤ M ^ 6 := Nat.pow_le_pow_right hM hd
  have h2 : c * M ^ d ≤ 431 * M ^ 6 := Nat.mul_le_mul hc h1
  show c * M ^ d < 2 ^ Z
  omega

theorem wsmall_e {Z : ℕ} {l : List WExp} (h : ∀ e ∈ l, WSmall Z e) : ∀ x ∈ l.map XE.e, XSmall Z x := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact h e he

/-! ### The first stage -/

theorem childC_small {E Ec : Env} {M Z oG c : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hEc : EnvB Ec M)
    (h : 431 * M ^ 6 < 2 ^ Z) : ∀ x ∈ (ChT.childC E Ec oG c).val, XSmall Z x := by
  simp only [ChT.childC, val_bind, val_pure, List.mem_append]
  rintro x (hx | hx | hx)
  · exact XP.small_of_cdA _ _ hM hE (by rw [ChT.childAX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx
  · exact XP.small_of_cdA _ _ hM hEc (by rw [CholT.cholX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx
  · exact XP.small_of_cdA _ _ hM hE (by rw [ChT.childBX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx

theorem stC_small {S : LvT.StEnvs} {c M Z : ℕ} (hM : 1 ≤ M) (hf : LvT.StFit S c M Z)
    (h : 431 * M ^ 6 < 2 ^ Z) : ∀ x ∈ (LvT.stC S c).val, XSmall Z x := by
  simp only [LvT.stC, val_bind, val_pure, List.mem_append]
  rintro x (hx | hx | hx)
  · exact XP.small_of_cdA _ _ hM hf.bph (by rw [PhT.phX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx
  · exact XP.small_of_cdA _ _ hM hf.bad (by rw [LvT.stAdX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx
  · exact childC_small hM hf.bch hf.bcl h x hx

theorem lvC_small {V : LvT.LvEnvs} {c M Z : ℕ} (hM : 1 ≤ M) (hf : LvT.LvFit V c M Z)
    (h : 431 * M ^ 6 < 2 ^ Z) : ∀ x ∈ (LvT.lvC V c).val, XSmall Z x := by
  simp only [LvT.lvC, val_bind, val_pure, List.mem_append]
  rintro x (hx | hx | hx)
  · exact XP.small_of_cdA _ _ hM hf.bsel (by rw [SelT.selX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx
  · exact XP.small_of_cdA _ _ hM hf.bad (by rw [LvT.lvAdX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx
  · exact stC_small hM hf.st h x hx

theorem chC_small {C : LvT.ChEnvs} {M Z : ℕ} (hM : 1 ≤ M) (h : 431 * M ^ 6 < 2 ^ Z) :
    ∀ i c, LvT.ChFit C M Z i c → ∀ x ∈ (LvT.chC C i c).val, XSmall Z x
  | 0, c, _ => by simp [LvT.chC]
  | i + 1, c, hf => by
    obtain ⟨hl, hb, -, -, -, hrest⟩ := hf
    simp only [LvT.chC, val_bind, val_pure, List.mem_append, addN_val]
    rintro x (hx | hx | hx)
    · exact lvC_small hM hl h x hx
    · exact XP.small_of_cdA _ _ hM hb (by rw [LvT.chAdX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx
    · exact chC_small hM h i _ hrest x hx

/-- **The entries of the counted first stage are small.** -/
theorem prog1C_small {P : FirstT.P1Envs} {M Z : ℕ} (hM : 1 ≤ M) (hdec : EnvB P.Edec M) (hval : EnvB P.Eval M)
    (had : EnvB P.Ead M) (hperm : EnvB P.Eperm M) (hfin : EnvB P.Efin M) (hch : LvT.ChFit P.ch M Z P.J P.oA)
    (h : 431 * M ^ 6 < 2 ^ Z) : ∀ x ∈ (FirstT.prog1C P).val, XSmall Z x := by
  simp only [FirstT.prog1C, val_bind, val_pure, List.mem_append]
  rintro x (hx | hx | hx | hx | hx | hx)
  · exact XP.small_of_cdA _ _ hM hdec (by rw [FirstT.decX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx
  · exact XP.small_of_cdA _ _ hM hval (by rw [FirstT.valX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx
  · exact XP.small_of_cdA _ _ hM had (by rw [FirstT.adX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx
  · exact chC_small hM h _ _ hch x hx
  · exact XP.small_of_cdA _ _ hM hperm (by rw [FirstT.permX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx
  · exact XP.small_of_cdA _ _ hM hfin (by rw [FirstT.finX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx

/-! ### The appended stages -/

/-- **The entries of the counted terminal stage are small.** -/
theorem progTC_small {lp lt : List ℕ} {tzP tabs : ℕ → ℕ → ℤ} {M Z : ℕ} (hM : 1 ≤ M)
    (hEp : EnvB (envL lp tzP) M) (hEt : EnvB (envL lt tabs) M) (h : 431 * M ^ 6 < 2 ^ Z) :
    ∀ x ∈ (progTC lp lt tzP tabs).val, XSmall Z x := by
  simp only [progTC, val_bind, val_pure, List.mem_append]
  rintro x (hx | hx | hx)
  · exact XP.small_of_cdA _ _ hM hEp (by rw [preTX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx
  · exact wsmall_e (PE.small_of_cdA _ _ hM hEt (by rw [termRT_cdA]; exact bdS hM h (by norm_num) (by norm_num)))
      x hx
  · exact XP.small_of_cdA _ _ hM hEp (by rw [finTX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx

theorem flatRC_small {Z : ℕ} {f : ℕ → Cnt (List XE)} (hf : ∀ r, ∀ x ∈ (f r).val, XSmall Z x) (u k : ℕ) :
    ∀ x ∈ (XP.flatRC f u k).val, XSmall Z x := by
  rw [XP.flatRC_val]
  intro x hx
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hl
  exact hf r x hxl

/-- **The entries of the counted column stage are small.** -/
theorem progCC_small {J : ℕ} {lps lcs : List (List ℕ)} {lzs : List (List ℤ)} {lf tl : List ℕ}
    {tzP tabs : ℕ → ℕ → ℤ} {M Z : ℕ} (hM : 1 ≤ M)
    (hEp : ∀ i, EnvB (envL (lps.getD i []) tzP) M)
    (hEc : ∀ i, EnvB (envLZ (lcs.getD i []) (lzs.getD i []) tabs) M)
    (hEf : EnvB (envLT lf tzP tl) M) (h : 431 * M ^ 6 < 2 ^ Z) :
    ∀ x ∈ (progCC J lps lcs lzs lf tl tzP tabs).val, XSmall Z x := by
  simp only [progCC, val_bind, val_pure, List.mem_append]
  rintro x (hx | hx)
  · refine flatRC_small (fun i y hy => ?_) 0 J x hx
    simp only [blkCC, val_bind, val_pure, List.mem_append] at hy
    rcases hy with hy | hy | hy
    · exact XP.small_of_cdA _ _ hM (hEp i) (by rw [preCX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) y hy
    · exact wsmall_e (PE.small_of_cdA _ _ hM (hEc i)
        (by rw [ColT.colT_cdA]; exact bdS hM h (by norm_num) (by norm_num))) y hy
    · exact XP.small_of_cdA _ _ hM (hEp i) (by rw [selCX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) y hy
  · exact XP.small_of_cdA _ _ hM hEf (by rw [finCX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx

/-- **The entries of the counted erasure stage are small.** -/
theorem progRC_small {J : ℕ} {lps lds : List (List ℕ)} {tzls : List (List (List ℤ))}
    {tnls : List (List (List ℕ))} {lrs mgs : List (List ℕ)} {tbs lf tl : List ℕ}
    {tzP tabs : ℕ → ℕ → ℤ} {M Z : ℕ} (hM : 1 ≤ M)
    (hEp : ∀ i, EnvB (envL (lps.getD i []) tzP) M)
    (hEd : ∀ i, EnvB (envDL (lds.getD i []) (tzls.getD i []) (tnls.getD i [])) M)
    (hEr : ∀ i, EnvB (envR (lrs.getD i []) tabs (mgs.getD i []) (tbs.getD i 0)) M)
    (hEf : EnvB (envLT lf tzP tl) M) (h : 431 * M ^ 6 < 2 ^ Z) :
    ∀ x ∈ (progRC J lps lds tzls tnls lrs mgs tbs lf tl tzP tabs).val, XSmall Z x := by
  simp only [progRC, val_bind, val_pure, List.mem_append]
  rintro x (hx | hx)
  · refine flatRC_small (fun i y hy => ?_) 0 J x hx
    simp only [blkRC, val_bind, val_pure, List.mem_append] at hy
    rcases hy with hy | hy | hy | hy
    · exact XP.small_of_cdA _ _ hM (hEp i) (by rw [preRX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) y hy
    · exact XP.small_of_cdA _ _ hM (hEd i) (by rw [DecT.levX_cdA]; exact bdS hM h (by norm_num) (by norm_num))
        y hy
    · exact wsmall_e (PE.small_of_cdA _ _ hM (hEr i)
        (by rw [RowT.rowT_cdA]; exact bdS hM h (by norm_num) (by norm_num))) y hy
    · exact XP.small_of_cdA _ _ hM (hEp i) (by rw [selRX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) y hy
  · exact XP.small_of_cdA _ _ hM hEf (by rw [finCX_cdA]; exact bdS hM h (by norm_num) (by norm_num)) x hx

end GenS

end Refined

end LinearQuerySynthesis
