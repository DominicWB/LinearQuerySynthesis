import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WireProg
import LinearQuerySynthesis.Consistency.PromiseA2AddrCirc

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WireProg.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WireProg` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireP

open SLC SLC.WExp XC Exec Bin ChainC

section Prog

variable (n p r : ℕ)

end Prog

section Values

variable (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (OW.width n p r) → ZMod 2)

variable {n p r Uin}

theorem prog_ok'_w (hA : AddrP.AdmW n p Uin) :
    XLetsOK (prog n p r (AddrP.Mtop n p Uin)) (nIn n p r) := by
  obtain ⟨U, hU⟩ := hA
  exact prog_ok n p r _ (AddrP.chain_at_w n p U Uin hU (fun _ => 0)).1

theorem G_fix_w (hA : AddrP.AdmW n p Uin) :
    XIsFix (prog n p r (AddrP.Mtop n p Uin)) (G n p r Uin a) (nIn n p r) :=
  fix_xletsEval _ _ _ (prog_ok'_w hA)

theorem fix_parts_w (hA : AddrP.AdmW n p Uin) :
    XIsFix (decP n p r) (G n p r Uin a) (nIn n p r) ∧
      XIsFix (adP n p r (AddrP.Mtop n p Uin)) (G n p r Uin a) (nIn n p r + 5) ∧
      XIsFix ((AddrP.chainP n p).map (XE.shift (oA n p r))) (G n p r Uin a)
        (oA n p r + AddrP.nCh n p) := by
  have h := G_fix_w a hA
  unfold prog at h
  obtain ⟨h1, h⟩ := xIsFix_append.1 h
  rw [decP_length] at h
  obtain ⟨h2, h3⟩ := xIsFix_append.1 h
  rw [adP_length] at h3
  exact ⟨h1, h2, h3⟩

theorem G_decE_w (hA : AddrP.AdmW n p Uin) {u : ℕ} (hu : u < 5) :
    G n p r Uin a (nIn n p r + u) = (decEnt n p r u).eval (G n p r Uin a) :=
  ((fix_parts_w a hA).1).ofFn ⟨u, hu⟩

/-- The depth word. -/
theorem G_depth_w (hA : AddrP.AdmW n p Uin) : G n p r Uin a (nIn n p r) = (OW.depthW a : ℤ) := by
  have := G_decE_w a hA (u := 0) (by norm_num)
  rw [add_zero] at this
  rw [this, decEnt, ite_eq_left rfl]
  exact fldE_eval a fit_pJ

/-- The kind word. -/
theorem G_kind_w (hA : AddrP.AdmW n p Uin) :
    G n p r Uin a (nIn n p r + 1) = ((OW.kindW a : ℕ) : ℤ) := by
  rw [G_decE_w a hA (by norm_num), decEnt, ite_eq_right (by norm_num), ite_eq_left rfl]
  exact fldE_eval a fit_pC

/-- The column index word. -/
theorem G_X_w (hA : AddrP.AdmW n p Uin) :
    G n p r Uin a (nIn n p r + 2) = (OW.fieldV a (OW.pX n p r) (Prm.K₁ n p) : ℤ) := by
  rw [G_decE_w a hA (by norm_num), decEnt, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
  exact fldE_eval a fit_pX

/-- The offset word. -/
theorem G_off_w (hA : AddrP.AdmW n p Uin) :
    G n p r Uin a (nIn n p r + 3) = ((OW.offW a : ℕ) : ℤ) := by
  rw [G_decE_w a hA (by norm_num), decEnt, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_left rfl]
  exact fldE_eval a fit_pO

/-- The validity word `[depth ≤ J]`. -/
theorem G_valid_w (hA : AddrP.AdmW n p Uin) :
    G n p r Uin a (nIn n p r + 4) = if OW.depthW a ≤ Prm.J n then 1 else 0 := by
  rw [G_decE_w a hA (by norm_num), decEnt, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  have hd := depth_lt a
  have hJ := J_lt_jW (n := n)
  have hjw := jW_le (n := n)
  have hW := AddrP.K₁_le_Wh n p
  have hev : (WExp.sub (.cst (Prm.J n)) (.var (nIn n p r))).eval (G n p r Uin a) =
      (Prm.J n : ℤ) - OW.depthW a := by
    simp only [WExp.eval, G_depth_w a hA]
  have hR : InRange (PrmB.Wh n p) ((WExp.sub (.cst (Prm.J n)) (.var (nIn n p r))).eval
      (G n p r Uin a)) := by
    rw [hev]
    refine CfB.inR2 (K := OW.jW n) ?_ (by omega)
    have h1 : (OW.depthW a : ℤ) < 2 ^ OW.jW n := by exact_mod_cast hd
    have h2 : (Prm.J n : ℤ) < 2 ^ OW.jW n := by exact_mod_cast hJ
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (OW.depthW a),
      Nat.cast_nonneg (α := ℤ) (Prm.J n)]
  by_cases h : OW.depthW a ≤ Prm.J n
  · rw [ite_eq_left h]
    have : (OW.depthW a : ℤ) ≤ Prm.J n := by exact_mod_cast h
    exact AngC.geZ_one hR (by rw [hev]; linarith)
  · rw [ite_eq_right h]
    have : (Prm.J n : ℤ) < OW.depthW a := by exact_mod_cast (not_le.1 h)
    exact AngC.geZ_zero hR (by rw [hev]; linarith)

/-- **The inputs of the chain** are those of the chain along the history of the address. -/
theorem G_adP_w (hA : AddrP.AdmW n p Uin) {q : ℕ} (hq : q < AddrP.nCh n p) :
    G n p r Uin a (oA n p r + q) =
      chIn (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (PrmB.eS n p) (Prm.J n)
        (AddrP.Mtop n p Uin) (OW.zAt a) q := by
  have h := ((fix_parts_w a hA).2.1).ofFn ⟨q, hq⟩
  simp only at h
  rw [show oA n p r + q = nIn n p r + 5 + q from rfl, h, adEnt, chIn]
  by_cases hJ : q < Prm.J n * nZ n p
  · have hz := nZ_pos n p
    have hl : q / nZ n p < Prm.J n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hJ)
    rw [ite_eq_left hJ, ite_eq_left (show q < Prm.J n * (1 + Prm.L n p * fieldDeg n) from hJ)]
    show (gwE n p r (q / nZ n p + 1) (q % nZ n p)).eval (G n p r Uin a) = _
    rw [gwE_eval a (Nat.le_add_left 1 _) (Nat.succ_le_of_lt hl) (Nat.mod_lt _ hz)]
    rfl
  · rw [ite_eq_right hJ, ite_eq_right (show ¬ q < Prm.J n * (1 + Prm.L n p * fieldDeg n) from hJ)]
    rfl

/-- **The chain block holds the values of the chain along the history of the address.** -/
theorem G_chain_w (hA : AddrP.AdmW n p Uin) :
    ∀ t < AddrP.nCh n p + (AddrP.chainP n p).length,
      G n p r Uin a (oA n p r + t) = CV n p r Uin a t := by
  obtain ⟨U, hU⟩ := hA
  obtain ⟨c1, c2, -, c4, -⟩ := AddrP.chain_at_w n p U Uin hU (OW.zAt a)
  have hA' : AddrP.AdmW n p Uin := ⟨U, hU⟩
  set H : ℕ → ℤ := fun t => if t < oA n p r then G n p r Uin a t
    else CV n p r Uin a (t - oA n p r) with hH
  have hHs : (fun u => H (u + oA n p r)) = CV n p r Uin a := by
    funext u
    simp only [hH, show ¬ (u + oA n p r < oA n p r) by omega, ite_false, Nat.add_sub_cancel]
  have hfixH : XIsFix ((AddrP.chainP n p).map (XE.shift (oA n p r))) H
      (oA n p r + AddrP.nCh n p) := by
    have := xIsFix_map_shift (F := H) (t := AddrP.nCh n p) (b := oA n p r) (by rw [hHs]; exact c2)
    rwa [Nat.add_comm] at this
  have hok : XLetsOK ((AddrP.chainP n p).map (XE.shift (oA n p r))) (oA n p r + AddrP.nCh n p) := by
    have := xLetsOK_map_shift (b := oA n p r) c1
    rwa [Nat.add_comm] at this
  have hagree : ∀ u < oA n p r + AddrP.nCh n p, H u = G n p r Uin a u := by
    intro u hu
    by_cases h : u < oA n p r
    · simp only [hH, h, ite_true]
    · simp only [hH, h, ite_false]
      obtain ⟨q, rfl⟩ : ∃ q, u = oA n p r + q := ⟨u - oA n p r, by omega⟩
      rw [Nat.add_sub_cancel_left]
      exact (c4 q (by omega)).symm.trans (G_adP_w a hA' (by omega)).symm
  have huniq := fix_unique hok hfixH (fix_parts_w a hA').2.2 hagree
  intro t ht
  have := huniq (oA n p r + t) (by rw [List.length_map]; omega)
  rw [← this]
  simp only [hH, show ¬ (oA n p r + t < oA n p r) by omega, ite_false, Nat.add_sub_cancel_left]

end Values

section Ranges

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem dec_allIn_w (hA : AddrP.AdmW n p Uin) :
    ∀ y ∈ decP n p r, y.AllIn (PrmB.Wh n p) (G n p r Uin a) ∧ y.Pre (G n p r Uin a) := by
  have hW := AddrP.K₁_le_Wh n p
  have hQ := AddrP.qQ_le_Wh n p
  have hjw := jW_le (n := n)
  intro y hy
  obtain ⟨u, rfl⟩ := List.mem_ofFn.1 hy
  have hu := u.2
  refine ⟨?_, by unfold decEnt; split_ifs <;> trivial⟩
  unfold decEnt
  split_ifs with h0 h1 h2 h3
  · exact fldE_allIn (by omega) fun i hi => G_bit01 a (by have := fit_pJ (n := n) (p := p) (r := r); omega)
  · exact fldE_allIn (by omega) fun i hi => G_bit01 a (by have := fit_pC (n := n) (p := p) (r := r); omega)
  · exact fldE_allIn (by omega) fun i hi => G_bit01 a (by have := fit_pX (n := n) (p := p) (r := r); omega)
  · exact fldE_allIn (by omega) fun i hi => G_bit01 a (by have := fit_pO (n := n) (p := p) (r := r); omega)
  · show (geZ (PrmB.Wh n p) (.sub (.cst (Prm.J n)) (.var (nIn n p r)))).AllIn _ _
    have hd := depth_lt a
    have hJ := J_lt_jW (n := n)
    have hdv : |G n p r Uin a (nIn n p r)| ≤ 2 ^ OW.jW n := by
      rw [G_depth_w a hA, abs_of_nonneg (by positivity)]
      exact_mod_cast hd.le
    exact (CfB.BV.gz (CfB.BV.sb (CfB.BV.ct (k := OW.jW n)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hJ.le)) (CfB.BV.vr hdv))).allIn
      (by omega)

theorem ad_allIn_w (hA : AddrP.AdmW n p Uin) :
    ∀ y ∈ adP n p r (AddrP.Mtop n p Uin), y.AllIn (PrmB.Wh n p) (G n p r Uin a) ∧
      y.Pre (G n p r Uin a) := by
  intro y hy
  obtain ⟨q, rfl⟩ := List.mem_ofFn.1 hy
  refine ⟨?_, by unfold adEnt; split_ifs <;> trivial⟩
  unfold adEnt
  split_ifs with h
  · have hz := nZ_pos n p
    have hl : (q : ℕ) / nZ n p < Prm.J n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
    have hf := gw_fits n p r (l := q / nZ n p + 1) (Nat.le_add_left 1 _) (Nat.succ_le_of_lt hl)
      (Nat.mod_lt (q : ℕ) hz)
    have hes := estar_le (n := n) (p := p)
    show (gwE n p r (q / nZ n p + 1) (q % nZ n p)).AllIn _ _
    unfold gwE
    split_ifs with h0
    · rw [ite_eq_left h0] at hf
      exact fldE_allIn (by omega) fun i hi => G_bit01 a (by omega)
    · rw [ite_eq_right h0] at hf
      have hmod := Nat.mod_lt (q : ℕ) hz
      have hnz : nZ n p = 1 + Prm.L n p * fieldDeg n := rfl
      have hu : ((q : ℕ) % nZ n p - 1) / fieldDeg n < Prm.L n p := by
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm]; omega
      have he := eu_le_estar (L := Prm.L n p) (u := ((q : ℕ) % nZ n p - 1) / fieldDeg n + 1)
        (Nat.le_add_left 1 _) (Nat.succ_le_of_lt hu)
      exact fldE_allIn (by omega) fun i hi => G_bit01 a (by omega)
  · exact AddrP.matIn_range_w hA _

theorem chain_allIn_w (hA : AddrP.AdmW n p Uin) :
    ∀ y ∈ (AddrP.chainP n p).map (XE.shift (oA n p r)),
      y.AllIn (PrmB.Wh n p) (G n p r Uin a) ∧ y.Pre (G n p r Uin a) := by
  obtain ⟨U, hU⟩ := hA
  obtain ⟨c1, -, c3, -, -⟩ := AddrP.chain_at_w n p U Uin hU (OW.zAt a)
  have hA' : AddrP.AdmW n p Uin := ⟨U, hU⟩
  have hG := G_chain_w a hA'
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hv := c1 j hj
  have hu : ∀ u < AddrP.nCh n p + j, CV n p r Uin a u = G n p r Uin a (u + oA n p r) := fun u hu => by
    rw [Nat.add_comm, hG u (by omega)]
  exact ⟨XE.allIn_shift (XE.allIn_congr hv hu (c3 _ hx).1),
    XE.pre_shift (XE.pre_congr hv hu (c3 _ hx).2)⟩

theorem prog_allIn_w (hA : AddrP.AdmW n p Uin) :
    ∀ y ∈ prog n p r (AddrP.Mtop n p Uin), y.AllIn (PrmB.Wh n p) (G n p r Uin a) ∧
      y.Pre (G n p r Uin a) := by
  intro y hy
  simp only [prog, List.mem_append] at hy
  rcases hy with h | h | h
  · exact dec_allIn_w a hA y h
  · exact ad_allIn_w a hA y h
  · exact chain_allIn_w a hA y h

/-- **The Boolean circuit of the first stage**, on the address bits as words: well formed, at
most `2 + 32 W_h² · size` gates, and every word holds the value of the run. -/
theorem prog_circuit_w (hA : AddrP.AdmW n p Uin) :
    WF (nIn n p r * PrmB.Wh n p)
        (xwcirc (PrmB.Wh n p) (nIn n p r) (xletsProg (nIn n p r) (prog n p r (AddrP.Mtop n p Uin)))) ∧
      (∀ u < nIn n p r + (prog n p r (AddrP.Mtop n p Uin)).length,
        Holds (run (inBits (PrmB.Wh n p) (nIn n p r) (inp n p r a)) (nIn n p r * PrmB.Wh n p)
            (xwcirc (PrmB.Wh n p) (nIn n p r)
              (xletsProg (nIn n p r) (prog n p r (AddrP.Mtop n p Uin)))))
          (xwout (PrmB.Wh n p) (nIn n p r) (xletsProg (nIn n p r) (prog n p r (AddrP.Mtop n p Uin)))
            (xletsReg (nIn n p r) (prog n p r (AddrP.Mtop n p Uin)) u)) (PrmB.Wh n p)
          (G n p r Uin a u)) ∧
      (xwcirc (PrmB.Wh n p) (nIn n p r)
          (xletsProg (nIn n p r) (prog n p r (AddrP.Mtop n p Uin)))).length ≤
        2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (prog n p r (AddrP.Mtop n p Uin)) := by
  have hW1 : 1 ≤ PrmB.Wh n p := by have := AddrP.Wh_ge n p; omega
  exact xletCirc_of_fix hW1 (prog_ok'_w hA) (fun u hu => (G_inp a hu).symm)
    (fun u hu => by rw [G_inp a hu]; exact inp_range a u) (G_fix_w a hA) (prog_allIn_w a hA)

end Ranges

end WireP

end Refined

end LinearQuerySynthesis
