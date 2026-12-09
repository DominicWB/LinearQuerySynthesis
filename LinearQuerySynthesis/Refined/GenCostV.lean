/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostG

set_option autoImplicit false

/-!
# The cost of counted generation: the bounds of the environments of the first stage

Every number and every table entry of the environments of the first stage and of its chain of levels is at most
`Mg = 2^{2000 T}` in absolute value (for an admissible input): the numbers of the stage and of the levels are values
of statically bounded expressions; the radices are at most `2^{28 T}`; the matrix words are the numerators of the
input entries, at most `2^{inExp + 1}`; the roots of the phases are at most `2^{q + 1}`; the code coefficients are
below `2^{e_*}`.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

/-! ### Lists and environments bounded by a constant -/

theorem getD_le_of {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) (i : ℕ) : l.getD i 0 ≤ M := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; exact Nat.zero_le _

theorem getDz_le_of {l : List ℤ} {M : ℕ} (h : ∀ x ∈ l, x.natAbs ≤ M) (i : ℕ) : (l.getD i 0).natAbs ≤ M := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; exact Nat.zero_le _

theorem mem_le_of_getD {l : List ℕ} {M : ℕ} (h : ∀ i, l.getD i 0 ≤ M) : ∀ x ∈ l, x ≤ M := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i
  rwa [List.getD_eq_getElem _ _ hi] at this

theorem envG_B {lp : List ℕ} {lz : List ℤ} {tns : List (List ℕ)} {tzs : List (List ℤ)} {M : ℕ}
    (h1 : ∀ x ∈ lp, x ≤ M) (h2 : ∀ x ∈ lz, x.natAbs ≤ M) (h3 : ∀ l ∈ tns, ∀ x ∈ l, x ≤ M)
    (h4 : ∀ l ∈ tzs, ∀ x ∈ l, x.natAbs ≤ M) : EnvB (GenS.envG lp lz tns tzs) M := by
  refine ⟨⟨fun i => getD_le_of h1 i, fun t i => ?_⟩, fun i => getDz_le_of h2 i, fun t i => ?_⟩
  · show (tns.getD t []).getD i 0 ≤ M
    rcases Nat.lt_or_ge t tns.length with ht | ht
    · rw [List.getD_eq_getElem _ _ ht]; exact getD_le_of (h3 _ (List.getElem_mem ht)) i
    · rw [List.getD_eq_default _ _ ht]; simp
  · show ((tzs.getD t []).getD i 0).natAbs ≤ M
    rcases Nat.lt_or_ge t tzs.length with ht | ht
    · rw [List.getD_eq_getElem _ _ ht]; exact getDz_le_of (h4 _ (List.getElem_mem ht)) i
    · rw [List.getD_eq_default _ _ ht]; simp

theorem envLZ_B {lp : List ℕ} {lz : List ℤ} {tz : ℕ → ℕ → ℤ} {M : ℕ} (h1 : ∀ x ∈ lp, x ≤ M)
    (h2 : ∀ x ∈ lz, x.natAbs ≤ M) (h3 : ∀ t i, (tz t i).natAbs ≤ M) : EnvB (GenS.envLZ lp lz tz) M :=
  ⟨⟨fun i => getD_le_of h1 i, fun _ _ => Nat.zero_le _⟩, fun i => getDz_le_of h2 i, h3⟩

theorem envLT_B {lp : List ℕ} {tz : ℕ → ℕ → ℤ} {tl : List ℕ} {M : ℕ} (h1 : ∀ x ∈ lp, x ≤ M)
    (h2 : ∀ t i, (tz t i).natAbs ≤ M) (h3 : ∀ x ∈ tl, x ≤ M) : EnvB (GenS.envLT lp tz tl) M :=
  ⟨⟨fun i => getD_le_of h1 i, fun _ i => getD_le_of h3 i⟩, fun _ => Nat.zero_le _, h2⟩

theorem envR_B {lp : List ℕ} {tz : ℕ → ℕ → ℤ} {mg : List ℕ} {tb M : ℕ} (h1 : ∀ x ∈ lp, x ≤ M)
    (h2 : ∀ t i, (tz t i).natAbs ≤ M) (h3 : ∀ x ∈ mg, x ≤ M) : EnvB (GenS.envR lp tz mg tb) M :=
  ⟨⟨fun i => getD_le_of h1 i, fun _ i => getD_le_of h3 i⟩, fun _ => Nat.zero_le _, h2⟩

theorem envD_B {lp : List ℕ} {tz : ℕ → ℕ → ℤ} {tls : List (List ℕ)} {M : ℕ} (h1 : ∀ x ∈ lp, x ≤ M)
    (h2 : ∀ t i, (tz t i).natAbs ≤ M) (h3 : ∀ l ∈ tls, ∀ x ∈ l, x ≤ M) : EnvB (GenS.DecT.envD lp tz tls) M := by
  refine ⟨⟨fun i => getD_le_of h1 i, fun t i => ?_⟩, fun _ => Nat.zero_le _, h2⟩
  show (tls.getD t []).getD i 0 ≤ M
  rcases Nat.lt_or_ge t tls.length with ht | ht
  · rw [List.getD_eq_getElem _ _ ht]; exact getD_le_of (h3 _ (List.getElem_mem ht)) i
  · rw [List.getD_eq_default _ _ ht]; simp

variable (n p : ℕ)

/-! ### Bounds of the scales -/

theorem pow_le_Mg {k : ℕ} (hk : k ≤ 2000 * Tb n p) : 2 ^ k ≤ Mg n p := Nat.pow_le_pow_right (by norm_num) hk

theorem N_le_T : 2 ^ n ≤ 2 ^ Tb n p := two_pow_n_le n p

theorem T_small : 16 * Tb n p + 256 ≤ 2 ^ Tb n p := by
  have hT := Tb_ge n p
  have h1 : Tb n p - 12 < 2 ^ (Tb n p - 12) := Nat.lt_two_pow_self
  have h2 : 2 ^ Tb n p = 2 ^ (Tb n p - 12) * 4096 := by
    rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]; congr 1
  omega

theorem lin_le_Mg {x c : ℕ} (h : x ≤ c * Tb n p) (hc : c ≤ 2 ^ 20) : x ≤ Mg n p := by
  have hT := Tb_ge n p
  calc x ≤ c * Tb n p := h
    _ ≤ 2 ^ 20 * 2 ^ Tb n p := Nat.mul_le_mul hc Nat.lt_two_pow_self.le
    _ = 2 ^ (20 + Tb n p) := by rw [← pow_add]
    _ ≤ Mg n p := pow_le_Mg n p (by omega)

/-! ### The numbers of the first stage and of the levels -/

theorem gls_leM (k : ℕ) : (gls n p).getD k 0 ≤ Mg n p := le_Mg n p (by norm_num) (gls_le n p k)

theorem lvRE_leM {i : ℕ} (hi : i ≤ J n) (k : ℕ) : (lvRE.map (AE.eval (aMr n p i))).getD k 0 ≤ Mg n p :=
  aeG_le n p (atomsMr n p hi) (lvRE_KG) k

/-! ### The radices -/

theorem rads_le : ∀ x ∈ AddrP.rads n p, x ≤ 2 ^ (28 * Tb n p) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ := GateX.env n p
  have hU := U_le_Tb n p
  have hT := Tb_ge n p
  have hKW := AddrP.KW_le_Wh n p
  have hd0 := d0_lt n
  have hN := N_le_T n p
  have hP : ∀ k ≤ 28 * Tb n p, 2 ^ k ≤ 2 ^ (28 * Tb n p) := fun k hk => Nat.pow_le_pow_right (by norm_num) hk
  have hT2 : Tb n p ≤ 2 ^ Tb n p := Nat.lt_two_pow_self.le
  have hT4 : 8 * 2 ^ Tb n p ≤ 2 ^ (28 * Tb n p) := by
    have := hP (Tb n p + 3) (by omega)
    rw [pow_add] at this; omega
  have hTs := T_small n p
  have h256 : 256 ≤ 2 ^ Tb n p := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 8 ≤ Tb n p by omega))
  have hQ : Prm.Q n p ≤ 2 ^ (28 * Tb n p) := by unfold Prm.Q; exact hP _ (by omega)
  have hK1 : 2 ^ Prm.K₁ n p ≤ 2 ^ (28 * Tb n p) := hP _ (by omega)
  have hKW' : 2 ^ Prm.KW n p ≤ 2 ^ (28 * Tb n p) := hP _ (by omega)
  have hes' : 2 ^ estar (L n p) ≤ 2 ^ (28 * Tb n p) := hP _ (by omega)
  have hNB : 2 ^ n ≤ 2 ^ (28 * Tb n p) := hP _ (by have := (Tb_facts n p).1; omega)
  have hdim : ∀ i ≤ J n, dimR (d₀ n) (s n) i ≤ 2 ^ Tb n p := fun i hi =>
    (AddrP.dimR_le_Nm n hi).trans hN
  have hsz : ∀ i, s n i ≤ 2 ^ Tb n p := fun i => (AsmT.s_le_top n i).trans hN
  intro x hx
  simp only [AddrP.rads, AddrP.regR, Dig.regRads_eq, Dig.termD_rads, Dig.encD_rads, Dig.gridD_rads,
    List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hx
  rcases hx with ((hx | ⟨l, ⟨i, hi, rfl⟩, hx⟩) | hx)
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map, List.mem_range,
      List.mem_reverse, List.not_mem_nil, or_false] at hx
    have hdi := hdim i hi.le
    have hsi := hsz (i + 1)
    rcases hx with ((hx | (⟨l, ⟨u, hu, rfl⟩, hx⟩ | hx)) | hx)
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [List.mem_replicate] at hx
      obtain ⟨-, rfl⟩ := hx
      exact hP _ (by have := Bin.eu_le_estar (L := L n p) (u := u + 1) (by omega) (by omega); omega)
    · rcases hx with rfl
      exact hes'
    · rcases hx with rfl
      omega
  · rcases hx with rfl | rfl | rfl <;> omega

theorem rads_leM : ∀ x ∈ AddrP.rads n p, x ≤ Mg n p := fun x hx =>
  le_Mg n p (by norm_num) (rads_le n p x hx)

/-! ### The tables of the permutation blocks -/

/-- The numbers of rows of the levels. -/
abbrev tn1R : List ℕ := (List.range (J n)).map fun i => dimR (d₀ n) (s n) i + s n (i + 1)

/-- The positions of the labels of the levels. -/
abbrev tn2R : List ℕ := (List.range (J n)).map fun i => AddrP.pρ n p (i + 1)

/-- The positions of the selections of the levels. -/
abbrev tn4R : List ℕ := (List.range (J n)).map fun i => SelC.oC (dimR (d₀ n) (s n) i) (s n (i + 1))

theorem tn1R_le : ∀ x ∈ tn1R n, x ≤ Mg n p := by
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have h1 := (AddrP.dimR_le_Nm n (i := i) (by omega)).trans (N_le_T n p)
  have h2 := (AsmT.s_le_top n (i + 1)).trans (N_le_T n p)
  have h3 : 2 ^ Tb n p + 2 ^ Tb n p = 2 ^ (Tb n p + 1) := by rw [pow_succ]; ring
  have h4 := pow_le_Mg n p (k := Tb n p + 1) (by have := Tb_ge n p; omega)
  omega

theorem pρ_lt {i : ℕ} (hi : i < J n) : AddrP.pρ n p (i + 1) < AddrP.oV n p := by
  unfold AddrP.pρ AddrP.lbase
  apply AddrP.dg_lt
  rw [AddrP.FD_eq']
  have : i * (L n p * fieldDeg n + 16) + (L n p * fieldDeg n + 16) ≤ J n * (L n p * fieldDeg n + 16) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  simp only [Nat.add_sub_cancel]
  omega

theorem oV_eq : AddrP.oV n p = (gls n p).getD 6 0 := by rw [gls_eq]; rfl

theorem tn2R_le : ∀ x ∈ tn2R n p, x ≤ Mg n p := by
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have h := pρ_lt n p hi
  have h2 := gls_leM n p 6
  rw [← oV_eq] at h2
  omega

theorem tn4R_le : ∀ x ∈ tn4R n, x ≤ Mg n p := by
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have h := lvRE_leM n p (i := i) hi.le 10
  rw [lvRE_val] at h
  exact h

/-! ### The bases of the levels in the chain -/

theorem bL_le_sum : ∀ k l, AddrS.bL (L n p) (fieldDeg n) (d₀ n) (Bin.PrmB.Wh n p) (Prm.Dτ n p) (s n)
    (Bin.PrmB.Kf n) (Bin.PrmB.eS n p) k l ≤
      ∑ t ∈ Finset.range k, (ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) (t + 1) + lvLen n p t)
  | 0, l => by simp [AddrS.bL]
  | k + 1, l => by
    rw [AddrS.bL, Finset.sum_range_succ]
    split_ifs
    · exact Nat.zero_le _
    · have := bL_le_sum k l
      rw [PL_length]
      omega

/-- The static bound of the bases of the levels. -/
abbrev sbBL : SB := mulB (1, 1, 1, 1) (addB ((stL caM lvRE).getD 45 nb) ((stL caM lvRE).getD 57 nb))

theorem sumBL_meets : Meets (Tb n p)
    (∑ t ∈ Finset.range (J n), (ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) (t + 1) + lvLen n p t)) sbBL := by
  have hT := one_le_T n p
  refine meets_sum hT (meets_T (J_le_T n p)) (fun t ht => ?_)
  have hA := atomsOK_map hT (atomsMr n p (le_of_lt ht)) lvRE
  have h45 := hA 45
  have h57 := hA 57
  rw [lvRE_val] at h45 h57
  exact meets_addB hT h45 h57

/-- A value meeting a static bound with an exponential bound of degree `1` and coefficient at most `2000`. -/
theorem le_Mg_of_meets {v : ℕ} {x : SB} (h : Meets (Tb n p) v x) (h1 : x.2.2.2 = 1) (h2 : x.2.2.1 ≤ 2000) :
    v ≤ Mg n p := by
  have := h.2 (by rw [h1]; decide)
  rw [h1, pow_one] at this
  exact le_Mg n p h2 this

theorem tn3V_le : ∀ x ∈ tn3V n p, x ≤ Mg n p := by
  intro x hx
  simp only [tn3V, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact (bL_le_sum n p _ _).trans (le_Mg_of_meets n p (sumBL_meets n p) (by decide) (by decide))

/-! ### The matrix words -/

theorem mwC_natAbs {E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) {X : ℕ}
    (hX : ∀ a b, (inEnt n Uin a b).re.natAbs ≤ X ∧ (inEnt n Uin a b).im.natAbs ≤ X) (d d2 q : ℕ) :
    ((mwC n Uin d d2 q).val).natAbs ≤ X := by
  unfold mwC
  by_cases h : q < d2
  · simp only [val_bind, ltN_val, h, decide_true, ↓reduceIte, divN_val, modN_val, val_pure]
    exact (hX _ _).1
  · simp only [val_bind, ltN_val, h, decide_false, Bool.false_eq_true, ↓reduceIte, subN_val, divN_val,
      modN_val, val_pure]
    exact (hX _ _).2

theorem inEnt_natAbs (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin)
    (a b : ℕ) : (inEnt n Uin a b).re.natAbs ≤ 2 ^ (Prm.inExp n p + 1) ∧
      (inEnt n Uin a b).im.natAbs ≤ 2 ^ (Prm.inExp n p + 1) := by
  obtain ⟨U, hU⟩ := hA
  unfold inEnt
  split_ifs with h
  · exact AsmT.Uin_le n p Uin U hU _ _
  · simp

theorem mw_le (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (hA : AddrP.Adm n p Uin) :
    ∀ x ∈ (mwsC n Uin (dimR (d₀ n) (s n) (J n))).val, x.natAbs ≤ Mg n p := by
  intro x hx
  simp only [mwsC, val_bind, mulN_val, addN_val, mapC_val0, List.mem_map, List.mem_range] at hx
  obtain ⟨q, -, rfl⟩ := hx
  refine (mwC_natAbs n Uin (inEnt_natAbs n p Uin hA) _ _ q).trans (pow_le_Mg n p ?_)
  unfold Prm.inExp Tb; omega

/-! ### The roots and the code coefficients of the levels -/

theorem rootQ_norm {b K : ℕ} (hb : 8 ≤ b) : ‖QC.toC (Exec.rootQ b K)‖ ≤ 9 / 8 := by
  have h := Exec.rootQ_err (b := b) (by omega) K
  have hz : ‖Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)‖ = 1 := by
    rw [show (2 * Real.pi * Complex.I / 2 ^ K : ℂ) = ((2 * Real.pi / 2 ^ K : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hb' : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 8 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
  have := norm_le_insert' (QC.toC (Exec.rootQ b K)) (Complex.exp (2 * Real.pi * Complex.I / 2 ^ K))
  have h3 : ‖QC.toC (Exec.rootQ b K)‖ ≤ ‖Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)‖ +
      ‖QC.toC (Exec.rootQ b K) - Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)‖ := by
    have := norm_sub_norm_le (QC.toC (Exec.rootQ b K)) (Complex.exp (2 * Real.pi * Complex.I / 2 ^ K))
    linarith
  rw [hz] at h3
  norm_num at hb'
  linarith

theorem natAbs_numQ_le {b : ℕ} {q : ℚ} (hq : |(q : ℝ)| ≤ 9 / 8) (hb : 3 ≤ b) :
    (numQ b q).natAbs ≤ 2 ^ (b + 1) := by
  have h := PhaseC.numQ_le hq hb
  have h2 : ((numQ b q).natAbs : ℤ) ≤ 2 ^ (b + 1) := by rw [Int.natCast_natAbs]; exact h
  exact_mod_cast h2

theorem rootRe_le {b K : ℕ} (hb : 8 ≤ b) : (PhaseC.rootRe b K).natAbs ≤ 2 ^ (b + 1) := by
  refine natAbs_numQ_le (le_trans ?_ (rootQ_norm (K := K) hb)) (by omega)
  have := Complex.abs_re_le_norm (QC.toC (Exec.rootQ b K))
  simpa using this

theorem rootIm_le {b K : ℕ} (hb : 8 ≤ b) : (PhaseC.rootIm b K).natAbs ≤ 2 ^ (b + 1) := by
  refine natAbs_numQ_le (le_trans ?_ (rootQ_norm (K := K) hb)) (by omega)
  have := Complex.abs_im_le_norm (QC.toC (Exec.rootQ b K))
  simpa using this

theorem q_le {l : ℕ} (hl : l < J n) :
    Exec.phaseBits (s n (l + 1)) (estar (L n p)) (Prm.Dτ n p + 5 * (l + 1)) ≤ 30 * Tb n p := by
  obtain ⟨hn, hJ, -, -, -, hD, -⟩ := Tb_facts n p
  have hes := (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU := U_le_Tb n p
  have hc : Nat.clog 2 (s n (l + 1)) ≤ n := Nat.clog_le_of_le_pow (AsmT.s_le_top n (l + 1))
  unfold Exec.phaseBits
  omega

theorem q_ge (l : ℕ) : 8 ≤ Exec.phaseBits (s n (l + 1)) (estar (L n p)) (Prm.Dτ n p + 5 * (l + 1)) := by
  unfold Exec.phaseBits; omega

theorem gridCoef_lt {Lc m : ℕ} (w : BGrid Lc m) (t : ℕ) : PhaseC.gridCoef w t < 2 ^ estar Lc := by
  unfold PhaseC.gridCoef
  split_ifs with h0 h1
  · exact ZMod.val_lt _
  · have hu : (t - 1) / m < Lc := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    have he := Bin.eu_le_estar (L := Lc) (u := (t - 1) / m + 1) (Nat.le_add_left _ _) (Nat.succ_le_of_lt hu)
    have h2 := ZMod.val_lt (w.2 ⟨(t - 1) / m, PhaseC.dec_lt h1⟩ ⟨(t - 1) % m, PhaseC.dec_mod h1⟩)
    calc _ < 2 ^ eu Lc ((t - 1) / m + 1) * 2 ^ (estar Lc - eu Lc ((t - 1) / m + 1)) :=
          Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = 2 ^ estar Lc := by rw [← pow_add]; congr 1; omega
  · positivity

theorem codeCoef_lt {Lc m s : ℕ} {𝔽 : Type*} [Field 𝔽] (Kc : Bin.Code 𝔽 s m) (j t : ℕ) :
    PhaseC.codeCoef (L := Lc) Kc j t < 2 ^ estar Lc := by
  unfold PhaseC.codeCoef
  split_ifs
  · exact gridCoef_lt _ t
  · positivity

theorem coefTab_lt (sz : ℕ) : ∀ x ∈ (GenS.FieldC.coefTabC (modulus n) (modulus n).size (2 ^ ((modulus n).size - 1))
    (L n p) (fieldDeg n) (estar (L n p)) sz (1 + L n p * fieldDeg n)).val, x < 2 ^ estar (L n p) := by
  intro x hx
  simp only [GenS.FieldC.coefTabC, val_bind, mulN_val, mapC_val0, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hnZ : 0 < 1 + L n p * fieldDeg n := by omega
  have hj : i / (1 + L n p * fieldDeg n) < sz := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have ht : i % (1 + L n p * fieldDeg n) < 1 + L n p * fieldDeg n := Nat.mod_lt _ hnZ
  simp only [divN_val, modN_val]
  rw [GenS.FieldC.coefC_val hj (one_le_L n p) ht]
  exact codeCoef_lt _ _ _

/-! ### The environments of the levels and the fit of the chain -/

set_option maxRecDepth 100000 in
theorem lvRE_K400 : expK caM lvRE ≤ 400 := by decide

theorem lvRE_le400 {i : ℕ} (hi : i ≤ J n) (k : ℕ) :
    (lvRE.map (AE.eval (aMr n p i))).getD k 0 ≤ 2 ^ (400 * Tb n p) :=
  le_of_expK (one_le_T n p) (atomsMr n p hi) (lvRE_K400) (by norm_num) k

theorem mem_getDs {l : List ℕ} {M : ℕ} (hl : ∀ k, l.getD k 0 ≤ M) (ks : List ℕ) :
    ∀ x ∈ ks.map (fun k => l.getD k 0), x ≤ M := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  exact hl k

theorem mem_getDz {l : List ℕ} {M : ℕ} (hl : ∀ k, l.getD k 0 ≤ M) (ks : List ℕ) :
    ∀ x ∈ ks.map (fun k => ((l.getD k 0 : ℕ) : ℤ)), x.natAbs ≤ M := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  rw [Int.natAbs_natCast]; exact hl k

theorem lvEnvsOf_B {l : List ℕ} {wr wi : ℤ} {cf : List ℕ} {M : ℕ} (hl : ∀ k, l.getD k 0 ≤ M)
    (hwr : (wr - (l.getD 52 0 : ℤ)).natAbs ≤ M) (hwi : wi.natAbs ≤ M) (hcf : ∀ x ∈ cf, x ≤ M) :
    EnvB (lvEnvsOf l wr wi cf).Esel M ∧ EnvB (lvEnvsOf l wr wi cf).Elad M ∧
      EnvB (lvEnvsOf l wr wi cf).st.Eph M ∧ EnvB (lvEnvsOf l wr wi cf).st.Ead M ∧
      EnvB (lvEnvsOf l wr wi cf).st.Ech M ∧ EnvB (lvEnvsOf l wr wi cf).st.Ecl M := by
  have hz : ∀ k, ((l.getD k 0 : ℕ) : ℤ).natAbs ≤ M := fun k => by rw [Int.natAbs_natCast]; exact hl k
  have h0 : ∀ t i, ((fun _ _ => 0 : ℕ → ℕ → ℤ) t i).natAbs ≤ M := fun _ _ => Nat.zero_le _
  simp only [lvEnvsOf]
  refine ⟨envLZ_B (mem_getDs hl [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (mem_getDz hl [46, 47, 48, 49, 50]) h0,
    envLZ_B (mem_getDs hl [12, 13, 14]) (by simp) h0, envLZ_B (mem_getDs hl [15, 16, 17, 18]) ?_ ?_,
    envLZ_B (mem_getDs hl [19, 20, 21, 22, 23]) (by simp) h0,
    envLZ_B (mem_getDs hl [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) (mem_getDz hl [53, 54, 55]) h0,
    envLZ_B (mem_getDs hl [36, 37, 38, 39, 40]) (mem_getDz hl [53]) h0⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl)
    · exact hz _
    · exact hz _
    · exact hwr
    · exact hwi
  · intro t i; rw [Int.natAbs_natCast]; exact getD_le_of hcf i

theorem chAd_B {l : List ℕ} {M : ℕ} (hl : ∀ k, l.getD k 0 ≤ M) :
    EnvB (GenS.envLZ [l.getD 43 0, l.getD 44 0, l.getD 42 0, l.getD 41 0, l.getD 33 0] [] fun _ _ => 0) M := by
  refine envLZ_B ?_ (by simp) (fun _ _ => Nat.zero_le _)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hl _, hl _, hl _, hl _, hl _⟩

/-- **The environments of a level of the chain are bounded by `Mg`.** -/
theorem lvDs_B {l : ℕ} (hl : l < J n) :
    let d := (lvDs n p).getD l ([], (0, 0), [])
    EnvB (lvEnvsOf d.1 d.2.1.1 d.2.1.2 d.2.2).Esel (Mg n p) ∧ EnvB (lvEnvsOf d.1 d.2.1.1 d.2.1.2 d.2.2).Elad (Mg n p) ∧
      EnvB (lvEnvsOf d.1 d.2.1.1 d.2.1.2 d.2.2).st.Eph (Mg n p) ∧
      EnvB (lvEnvsOf d.1 d.2.1.1 d.2.1.2 d.2.2).st.Ead (Mg n p) ∧
      EnvB (lvEnvsOf d.1 d.2.1.1 d.2.1.2 d.2.2).st.Ech (Mg n p) ∧
      EnvB (lvEnvsOf d.1 d.2.1.1 d.2.1.2 d.2.2).st.Ecl (Mg n p) := by
  intro d
  have hd : d = _ := lvDs_get n p hl
  rw [hd]
  have hq := q_le n p hl
  have hq8 := q_ge n p l
  set q := Exec.phaseBits (s n (l + 1)) (estar (L n p)) (Prm.Dτ n p + 5 * (l + 1)) with hqd
  have h52 : (lvRE.map (AE.eval (aMr n p l))).getD 52 0 = 2 ^ q := by
    rw [lvRE_val]; rfl
  refine lvEnvsOf_B (lvRE_leM n p hl.le) ?_ ?_ ?_
  · rw [h52]
    have h1 := rootRe_le (K := estar (L n p)) hq8
    have h2 : ((2 ^ q : ℕ) : ℤ).natAbs = 2 ^ q := Int.natAbs_natCast _
    have h3 : (PhaseC.rootRe q (estar (L n p)) - ((2 ^ q : ℕ) : ℤ)).natAbs ≤ 2 ^ (q + 1) + 2 ^ q :=
      (Int.natAbs_sub_le _ _).trans (by rw [h2]; omega)
    refine h3.trans ?_
    have h4 : 2 ^ (q + 1) + 2 ^ q ≤ 2 ^ (q + 2) := by rw [pow_succ, pow_succ, pow_succ]; omega
    exact h4.trans (pow_le_Mg n p (by omega))
  · exact (rootIm_le hq8).trans (pow_le_Mg n p (by omega))
  · intro x hx
    have := coefTab_lt n p _ x hx
    have hes := (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hU := U_le_Tb n p
    exact this.le.trans (pow_le_Mg n p (by omega))

/-- **The fit of the chain**: the environments of the levels below `i` are bounded by `Mg`, and the offsets of the
chain from `c` (with room for `8 (i + 1)` numbers of the levels) are below `2^{Zg}`. -/
theorem chFit_lvDs : ∀ i ≤ J n, ∀ c, c + 8 * 2 ^ (400 * Tb n p) * (i + 1) < 2 ^ Zg n p →
    GenS.LvT.ChFit (chEnvsOf (lvDs n p)) (Mg n p) (Zg n p) i c
  | 0, _, _, _ => trivial
  | i + 1, hi, c, hc => by
    have hl : i < J n := by omega
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := lvDs_B n p hl
    have hx : ∀ k, ((lvDs n p).getD i ([], (0, 0), [])).1.getD k 0 ≤ 2 ^ (400 * Tb n p) := by
      intro k; rw [lvDs_get n p hl]; exact lvRE_le400 n p hl.le k
    have hM : ∀ k, ((lvDs n p).getD i ([], (0, 0), [])).1.getD k 0 ≤ Mg n p := fun k =>
      (hx k).trans (pow_le_Mg n p (by omega))
    have h13 := hx 13
    have h12 := hx 12
    have h31 := hx 31
    have h41 := hx 41
    have h42 := hx 42
    have h44 := hx 44
    have h45 := hx 45
    have h57 := hx 57
    have hB : 8 * 2 ^ (400 * Tb n p) * (i + 1 + 1) = 8 * 2 ^ (400 * Tb n p) * (i + 1) + 8 * 2 ^ (400 * Tb n p) := by
      ring
    have h8 : 8 * 2 ^ (400 * Tb n p) ≤ 8 * 2 ^ (400 * Tb n p) * (i + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hB] at hc
    refine ⟨⟨b1, b2, GenS.envLZ_tabOK _ _ _, GenS.envLZ_tabOK _ _ _, ?_, ?_,
      ⟨b3, b4, b5, b6, GenS.envLZ_tabOK _ _ _, GenS.envLZ_tabOK _ _ _, GenS.envLZ_tabOK _ _ _,
        GenS.envLZ_tabOK _ _ _, ?_, ?_⟩⟩, chAd_B hM, GenS.envLZ_tabOK _ _ _, ?_, ?_,
      chFit_lvDs i (by omega) _ ?_⟩
    all_goals simp only [chEnvsOf, lvEnvsOf, Nat.add_sub_cancel]
    all_goals omega

/-! ### The environments of the first stage -/

theorem p1_envB {g rads tn1 tn2 tn3 tn4 : List ℕ} {mw : List ℤ} {ds : List LvData} {M : ℕ}
    (hg : ∀ k, g.getD k 0 ≤ M) (hr : ∀ x ∈ rads, x ≤ M) (h1 : ∀ x ∈ tn1, x ≤ M) (h2 : ∀ x ∈ tn2, x ≤ M)
    (h3 : ∀ x ∈ tn3, x ≤ M) (h4 : ∀ x ∈ tn4, x ≤ M) (hw : ∀ x ∈ mw, x.natAbs ≤ M) :
    EnvB (p1EnvsOf g rads tn1 tn2 tn3 tn4 mw ds).Edec M ∧ EnvB (p1EnvsOf g rads tn1 tn2 tn3 tn4 mw ds).Eval M ∧
      EnvB (p1EnvsOf g rads tn1 tn2 tn3 tn4 mw ds).Ead M ∧ EnvB (p1EnvsOf g rads tn1 tn2 tn3 tn4 mw ds).Eperm M ∧
      EnvB (p1EnvsOf g rads tn1 tn2 tn3 tn4 mw ds).Efin M := by
  refine ⟨envG_B (mem_getDs hg [0, 1, 2, 3, 4]) (by simp) ?_ (by simp),
    envG_B (mem_getDs hg [1, 2, 5, 6]) (by simp) (by simp) (by simp),
    envG_B (mem_getDs hg [1, 2, 7, 8, 9, 10, 11]) (by simp) (by simp) ?_,
    envG_B (mem_getDs hg [0, 12, 13, 14, 15, 16, 7, 17]) (by simp) ?_ (by simp),
    envG_B (mem_getDs hg [0, 22, 18, 19, 20, 21, 12, 13, 14]) (by simp) (by simp) (by simp)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro l rfl; exact hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro l rfl; exact hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl | rfl | rfl | rfl)
    · simp
    · exact h1
    · exact h2
    · exact h3
    · exact h4

end PrmC

end Gen

end LinearQuerySynthesis
