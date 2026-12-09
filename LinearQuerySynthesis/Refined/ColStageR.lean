/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ColStageO

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The column stage of the raw-address circuit: ranges and circuit

* `srcC_lt`: every input word of the column stage reads a variable of the first stage;
* `allIn_C`: every entry of the program is in range for the word length `WC`, on every address;
* **`stage_circuitC`**: the compiled column stage computes its values.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrC

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Sources

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-- The stage block of a level lies in the chain of the first stage. -/
theorem stage_lt {i v : ℕ} (hi : i < Prm.J n)
    (hv : v < StageC.nIn0 (kL n i) (sL n i) (nZL n p) + PhaseC.nPh (sL n i) (eK n p)) :
    sB n p i + v < AddrP.oA n p + (AddrP.nCh n p + (AddrP.chainP n p).length) := by
  have h2 := AddrP.bL_frame (L := Prm.L n p) (m := fieldDeg n) (d₀ := Prm.d₀ n) (W := PrmB.Wh n p)
    (Dτ := Prm.Dτ n p) (s := Prm.s n) (Kf := PrmB.Kf n) (eS := PrmB.eS n p) (Prm.J n) (i + 1)
    (by omega)
  have h3 := AddrP.chP_succ_length (L := Prm.L n p) (m := fieldDeg n) (d₀ := Prm.d₀ n)
    (W := PrmB.Wh n p) (Dτ := Prm.Dτ n p) (s := Prm.s n) (Kf := PrmB.Kf n) (eS := PrmB.eS n p) i
  have hPL : (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
      (PrmB.Kf n) (PrmB.eS n p) i).length =
      (LevelC.selPL (kL n i) (sL n i) (PrmB.eS n p (i + 1)) (PrmB.Wh n p)).length +
        (StageC.nIn0 (kL n i) (sL n i) (nZL n p) +
        (LevelC.stPL (kL n i) (sL n i) (Prm.L n p) (fieldDeg n) (Prm.Dτ n p + 5 * (i + 1))
          (PrmB.eS n p (i + 1)) (PrmB.Wh n p) (PrmB.Kf n (sL n i))).length) := by
    show (LevelC.lvP (kL n i) (sL n i) (Prm.L n p) (fieldDeg n) (Prm.Dτ n p + 5 * (i + 1))
      (PrmB.eS n p (i + 1)) (PrmB.Wh n p) (PrmB.Kf n (sL n i))).length = _
    simp [LevelC.lvP, LevelC.lvProg]
  have hsel := SelC.selProg_length (k := kL n i) (s := sL n i) (e := PrmB.eS n p (i + 1))
    (bs := onePassSelBits (kL n i + sL n i))
    (b := onePassMeshBits (kL n i + sL n i) (sL n i)) (W := PrmB.Wh n p)
    (B := SelC.selB (kL n i) (sL n i))
  have hst := StageC.stProg_length (k := kL n i) (s := sL n i) (nZ := nZL n p) (K := eK n p)
    (q := phaseBits (sL n i) (eK n p) (Prm.Dτ n p + 5 * (i + 1)))
    (a := PhaseC.codeCoef (L := Prm.L n p) (PrmB.Kf n (sL n i)))
    (wr := PhaseC.rootRe (phaseBits (sL n i) (eK n p) (Prm.Dτ n p + 5 * (i + 1))) (eK n p))
    (wi := PhaseC.rootIm (phaseBits (sL n i) (eK n p) (Prm.Dτ n p + 5 * (i + 1))) (eK n p))
    (e := PrmB.eS n p (i + 1)) (f := cholBits (kL n i) (sL n i) (Prm.Dτ n p + 5 * (i + 1)))
    (b := stepBits (kL n i) (sL n i) (Prm.Dτ n p + 5 * (i + 1))) (w := PrmB.Wh n p)
  have hstL : (LevelC.stPL (kL n i) (sL n i) (Prm.L n p) (fieldDeg n) (Prm.Dτ n p + 5 * (i + 1))
      (PrmB.eS n p (i + 1)) (PrmB.Wh n p) (PrmB.Kf n (sL n i))).length =
      PhaseC.nPh (sL n i) (eK n p) + ChildC.nI (kL n i) (sL n i) +
        (ChildC.childProg (kL n i) (sL n i) (PrmB.eS n p (i + 1))
          (phaseBits (sL n i) (eK n p) (Prm.Dτ n p + 5 * (i + 1)))
          (cholBits (kL n i) (sL n i) (Prm.Dτ n p + 5 * (i + 1)))
          (stepBits (kL n i) (sL n i) (Prm.Dτ n p + 5 * (i + 1))) (PrmB.Wh n p)).length := hst
  have hselL : (LevelC.selPL (kL n i) (sL n i) (PrmB.eS n p (i + 1)) (PrmB.Wh n p)).length =
      SelC.oO (kL n i) (sL n i) + 2 * ((kL n i + sL n i) * (kL n i + sL n i)) -
        StageC.nW (kL n i) (sL n i) := hsel
  have hnW : StageC.nW (kL n i) (sL n i) = 2 * ((kL n i + sL n i) * (kL n i + sL n i)) := rfl
  have hin : inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) =
      (i + 1) * nZL n p + 2 * ((kL n i + sL n i) * (kL n i + sL n i)) := rfl
  have hoB : LevelC.oB (kL n i) (sL n i) (nZL n p) =
      nZL n p + (SelC.oO (kL n i) (sL n i) + 2 * ((kL n i + sL n i) * (kL n i + sL n i))) := rfl
  have hnIn : StageC.nIn0 (kL n i) (sL n i) (nZL n p) = StageC.nW (kL n i) (sL n i) + nZL n p := rfl
  have hlen : (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
      (PrmB.Kf n) (PrmB.eS n p) i).length =
      (SelC.oO (kL n i) (sL n i) + 2 * ((kL n i + sL n i) * (kL n i + sL n i)) -
        StageC.nW (kL n i) (sL n i)) + (StageC.nIn0 (kL n i) (sL n i) (nZL n p) +
        (PhaseC.nPh (sL n i) (eK n p) + ChildC.nI (kL n i) (sL n i) +
          (ChildC.childProg (kL n i) (sL n i) (PrmB.eS n p (i + 1))
            (phaseBits (sL n i) (eK n p) (Prm.Dτ n p + 5 * (i + 1)))
            (cholBits (kL n i) (sL n i) (Prm.Dτ n p + 5 * (i + 1)))
            (stepBits (kL n i) (sL n i) (Prm.Dτ n p + 5 * (i + 1))) (PrmB.Wh n p)).length)) := by
    rw [hPL, hselL, hstL]
  have hq : (i + 1) * nZL n p = i * nZL n p + nZL n p := Nat.succ_mul _ _
  have hx : i * nZL n p + (LevelC.oB (kL n i) (sL n i) (nZL n p) + v) <
      inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) +
        (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
          (PrmB.eS n p) i).length := by
    rw [hnIn] at hv
    omega
  have h4 : (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
      (PrmB.Kf n) (PrmB.eS n p) i).length ≤ (chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p)
      (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (i + 1)).length := by
    rw [h3]; exact Nat.le_add_right _ _
  have h5 : AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
      (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
        (i * nZL n p + (LevelC.oB (kL n i) (sL n i) (nZL n p) + v)) <
      AddrP.nCh n p + (AddrP.chainP n p).length := by
    calc _ < AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
          (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
          (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) +
            (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
              (PrmB.Kf n) (PrmB.eS n p) i).length) := Nat.add_lt_add_left hx _
      _ ≤ AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
          (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
          (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) +
            (chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
              (PrmB.Kf n) (PrmB.eS n p) (i + 1)).length) := by
          have := Nat.add_le_add_left h4 (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1))
          exact Nat.add_le_add_left this _
      _ ≤ _ := h2
  have e : sB n p i + v = AddrP.oA n p + (AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n)
      (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
        (i * nZL n p + (LevelC.oB (kL n i) (sL n i) (nZL n p) + v))) := by
    unfold sB fB; ring
  rw [e]
  omega

theorem chain_le : AddrP.oA n p + (AddrP.nCh n p + (AddrP.chainP n p).length) ≤ AddrP.outPos n p := by
  unfold AddrP.outPos AddrP.oR AddrP.oP; omega

theorem srcL_lt {i r : ℕ} (hi : i < Prm.J n) (hr : r < nB n p i) :
    srcL n p i r < AddrP.nIn n p + (AddrP.prog n p (AddrP.Mtop n p Uin)).length := by
  rw [AddrM.prog_len]
  have hc := chain_le (n := n) (p := p)
  have hoV : AddrP.oV n p < AddrP.oA n p := by unfold AddrP.oA; omega
  have hnIn : StageC.nIn0 (kL n i) (sL n i) (nZL n p) = StageC.nW (kL n i) (sL n i) + nZL n p := rfl
  have hnW : StageC.nW (kL n i) (sL n i) = 2 * ((kL n i + sL n i) * (kL n i + sL n i)) := rfl
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ (3 ≤ r ∧ r < 3 + nWL n i) ∨ 3 + nWL n i ≤ r by omega) with
    h | h | h | h | h
  · subst h
    rw [srcL, ite_eq_left rfl]
    have := AddrP.dg_lt n p (dg_enc (n := n) (p := p) hi (j := Prm.L n p * fieldDeg n + 15) (by omega))
    unfold AddrP.pρ; omega
  · subst h
    rw [srcL, ite_eq_right (by omega), ite_eq_left rfl]
    have := AddrP.dg_lt n p (dg_enc (n := n) (p := p) hi (j := 7) (by omega)); omega
  · subst h
    rw [srcL, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have := AddrP.dg_lt n p (dg_enc (n := n) (p := p) hi (j := 10) (by omega)); omega
  · rw [srcL, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left h.2]
    have hv : (if (r - 3) % 2 = 0 then (r - 3) / 2 else dL n i * dL n i + (r - 3) / 2) <
        StageC.nIn0 (kL n i) (sL n i) (nZL n p) + PhaseC.nPh (sL n i) (eK n p) := by
      have h2 := h.2
      rw [hnIn, hnW]; unfold nWL dL at h2; unfold dL; split_ifs <;> omega
    have := stage_lt (n := n) (p := p) hi hv
    omega
  · rw [srcL, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    have hj : (r - 3 - nWL n i) / eK n p < sL n i := by
      unfold nB at hr
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hb : (r - 3 - nWL n i) % eK n p < eK n p := Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos (eK n p) with h' | h'
      · unfold nB at hr; rw [h', Nat.mul_zero] at hr; omega
      · exact h')
    have hbI := CholC.lt_block hj hb
    have hv : StageC.nW (kL n i) (sL n i) + PhaseC.bI (nZL n p) (sL n i) (eK n p)
        ((r - 3 - nWL n i) / eK n p) ((r - 3 - nWL n i) % eK n p) <
        StageC.nIn0 (kL n i) (sL n i) (nZL n p) + PhaseC.nPh (sL n i) (eK n p) := by
      rw [hnIn]; unfold PhaseC.bI PhaseC.nPh; omega
    have := stage_lt (n := n) (p := p) hi hv
    omega

theorem srcB_lt : ∀ j ≤ Prm.J n, ∀ q, KMc n p + 3 ≤ q → q < iB n p j →
    srcB n p j q < AddrP.nIn n p + (AddrP.prog n p (AddrP.Mtop n p Uin)).length
  | 0, _, q, h1, h2 => by simp only [iB] at h2; omega
  | j + 1, hj, q, h1, h2 => by
    rw [srcB]
    split_ifs with h
    · simp only [iB] at h2
      exact srcL_lt (Uin := Uin) (by omega) (by omega)
    · exact srcB_lt j (by omega) q h1 (by omega)

/-- **Every input word of the column stage reads a variable of the first stage.** -/
theorem srcC_lt {q : ℕ} (hq : q < nC n p) :
    srcC n p q < AddrP.nIn n p + (AddrP.prog n p (AddrP.Mtop n p Uin)).length := by
  have hc := chain_le (n := n) (p := p)
  have hoV : AddrP.oV n p + AddrP.AN n p < AddrP.oA n p := by unfold AddrP.oA; omega
  have hKM : KMc n p ≤ AddrP.nIn n p := by
    show Prm.K₁ n p + Prm.KW n p ≤ AddrP.KM n p + AddrP.AN n p; unfold AddrP.KM; omega
  have hFD := AddrP.FD_eq n p
  have hdg : ∀ f, f < AddrP.FD n p → AddrP.dg n p f < AddrP.oV n p := fun f hf => AddrP.dg_lt n p hf
  have hlen := AddrM.prog_len n p Uin
  unfold srcC
  split_ifs with h1 h2 h3 h4
  · omega
  · omega
  · have := hdg (AddrP.fU n p + 2) (by omega); omega
  · have := hdg (AddrP.fU n p + 1) (by omega); omega
  · exact srcB_lt (Uin := Uin) (Prm.J n) le_rfl q (by omega) hq

end Sources

/-! ### The ranges -/

section Ranges

variable (n p : ℕ)

theorem WC_ge : PrmB.Wh n p + 20 * VC n p + 2 * Prm.J n + 64 ≤ WC n p := by unfold WC; omega

theorem VC_ge : AC n p + Prm.qQ n p + eScC n p + 2 * Prm.K₁ n p + 10 ≤ VC n p := by
  unfold VC; omega

variable {n p}

theorem inRC {x : ℤ} {k : ℕ} (h0 : 0 ≤ x) (h1 : x < 2 ^ k) (hk : k ≤ 20 * VC n p) :
    InRange (WC n p) x :=
  AddrP.inRange_of h0 h1.le (pow_lt_pow_right₀ (by norm_num) (by have := WC_ge n p; omega))

theorem inRCa {x : ℤ} {k : ℕ} (h : x.natAbs ≤ 2 ^ k) (hk : k ≤ 20 * VC n p + 2 * Prm.J n) :
    InRange (WC n p) x := by
  apply CholC.inRange_of_abs
  have h1 : |x| ≤ 2 ^ k := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  exact lt_of_le_of_lt h1 (pow_lt_pow_right₀ (by norm_num) (by have := WC_ge n p; omega))

theorem inRange_mono {W W' : ℕ} {x : ℤ} (h : InRange W x) (hW : W ≤ W') : InRange W' x := by
  obtain ⟨h1, h2⟩ := h
  have : (2 : ℤ) ^ (W - 1) ≤ 2 ^ (W' - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨by linarith, by linarith⟩

variable {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- **The inputs of the stage are in range.** -/
theorem inp_rangeC (hA : AddrP.Adm n p Uin) {q : ℕ} (hq : q < nC n p) :
    InRange (WC n p) (GC n p Uin a q) := by
  rw [GC_inp a hq]
  exact inRange_mono (AddrM.G_range a hA (srcC_lt hq)) (by have := WC_ge n p; omega)

theorem GC_lab_lt (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    0 ≤ GC n p Uin a (iB n p i + 2) ∧ GC n p Uin a (iB n p i + 2) < 2 ^ Prm.K₁ n p := by
  rw [GC_lab a hA hi]
  have h := (Enum.equiv (yE n p a i).2.1.2.2.1.1).2
  have hc : Enum.card (Fin (Prm.K₁ n p) → ZMod 2) = 2 ^ Prm.K₁ n p := by
    show ∏ u : Fin (Prm.K₁ n p), Enum.card (ZMod 2) = 2 ^ Prm.K₁ n p
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  have h' := lt_of_lt_of_eq h hc
  exact ⟨by positivity, by exact_mod_cast h'⟩

theorem GC_bit01 (hA : AddrP.Adm n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < Prm.K₁ n p) :
    0 ≤ GC n p Uin a (oc n p i + u) ∧ GC n p Uin a (oc n p i + u) ≤ 1 := by
  rw [GC_bits a hA hi hu]
  constructor
  · exact Int.emod_nonneg _ (by norm_num)
  · have := Int.emod_lt_of_pos ((((Enum.equiv (yE n p a i).2.1.2.2.1.1 : Fin _) : ℕ) : ℤ) /
      2 ^ (Prm.K₁ n p - 1 - u)) (by norm_num : (0 : ℤ) < 2)
    omega

/-- **The words before the block are in range.** -/
theorem pre_allInC (hA : AddrP.Adm n p Uin) {i u : ℕ} (hi : i < Prm.J n)
    (hu : u < Prm.K₁ n p + 2) : (preC n p i u).AllIn (WC n p) (GC n p Uin a) := by
  have hV := VC_ge n p
  have h2 : (2 : ℤ) < 2 ^ (WC n p - 1) := by
    calc (2 : ℤ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (WC n p - 1) := pow_le_pow_right₀ (by norm_num) (by have := WC_ge n p; omega)
  obtain ⟨hl0, hl1⟩ := GC_lab_lt a hA hi
  unfold preC
  split_ifs with h1 h3
  · exact (XC.bitE_spec (x := var (iB n p i + 2)) (inRC hl0 hl1 (by omega)) hl0
      (lt_of_lt_of_le hl1 (pow_le_pow_right₀ (by norm_num) (by have := WC_ge n p; omega))) h2 _).2
  · subst h3
    refine sumF_allIn _ _ (fun b hb => ?_) (fun j hj => ?_)
    · obtain ⟨b0, b1⟩ := GC_bit01 a hA hi hb
      have hpi : (2 : ℤ) ^ b < 2 ^ (b + 1) := pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self b)
      have hb1 : GC n p Uin a (oc n p i + b) < 2 ^ 1 := by norm_num; omega
      refine ⟨inRC (by positivity) hpi (by omega), inRC b0 hb1 (by omega), ?_⟩
      show InRange _ (2 ^ b * GC n p Uin a (oc n p i + b))
      exact inRC (by positivity) (by
        calc (2 : ℤ) ^ b * GC n p Uin a (oc n p i + b) ≤ 2 ^ b * 1 :=
              mul_le_mul_of_nonneg_left b1 (by positivity)
          _ < 2 ^ (b + 1) := by rw [pow_succ]; linarith [(by positivity : (0 : ℤ) < 2 ^ b)])
        (show b + 1 ≤ _ by omega)
    · have hb : ∀ b ∈ Finset.range j, 0 ≤ (mul (cst (2 ^ b)) (var (oc n p i + b))).eval
          (GC n p Uin a) ∧ (mul (cst (2 ^ b)) (var (oc n p i + b))).eval (GC n p Uin a) ≤ 2 ^ b :=
        fun b hb => by
          have hb' := Finset.mem_range.1 hb
          obtain ⟨b0, b1⟩ := GC_bit01 a hA hi (show b < Prm.K₁ n p by omega)
          simp only [WExp.eval]
          exact ⟨by positivity, by nlinarith [(by positivity : (0 : ℤ) < 2 ^ b)]⟩
      have hs0 : 0 ≤ ∑ b ∈ Finset.range j, (mul (cst (2 ^ b)) (var (oc n p i + b))).eval
          (GC n p Uin a) := Finset.sum_nonneg fun b hb' => (hb b hb').1
      have hs1 : ∑ b ∈ Finset.range j, (mul (cst (2 ^ b)) (var (oc n p i + b))).eval
          (GC n p Uin a) < 2 ^ j := by
        calc _ ≤ ∑ b ∈ Finset.range j, (2 : ℤ) ^ b := Finset.sum_le_sum fun b hb' => (hb b hb').2
          _ < 2 ^ j := by
            have := geom_sum_mul_of_one_le (x := (2 : ℤ)) (by norm_num) j
            norm_num at this
            linarith
      exact inRC hs0 hs1 (by omega)
  · -- the register number
    have hu' : u = Prm.K₁ n p + 1 := by omega
    subst hu'
    have ho := GC_off a hA hi
    have hn := GC_NN a hA hi
    have hoff := off_lt (n := n) (p := p) a i
    have hNN := bitsNat_lt (yE n p a i).2.1.2.2.1.1
    have hscr := scr_lt (n := n) (p := p) a i
    have hql := qL_lt (n := n) (p := p) a i
    have hE : (2 : ℤ) ^ (eScC n p + 1) = ((2 ^ (eScC n p + 1) : ℕ) : ℤ) := by push_cast; rfl
    have hQ : (2 : ℤ) ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) =
        ((2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) : ℕ) : ℤ) := by push_cast; rfl
    have hesc : 2 ^ eScC n p ≤ 2 ^ AC n p := Nat.pow_le_pow_right (by norm_num) (by unfold AC; omega)
    have hsc2 : 2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) * bitsNat (yE n p a i).2.1.2.2.1.1 <
        2 ^ AC n p := by omega
    have hoff2 : ((yE n p a i).2.1.2.2.2.1 : ℕ) < 2 ^ AC n p := by omega
    have hNa : bitsNat (yE n p a i).2.1.2.2.1.1 < 2 ^ AC n p := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show Prm.K₁ n p ≤ AC n p by
        unfold AC eScC; omega); omega
    have hlast : ((yE n p a i).2.1.2.2.2.1 : ℕ) + 2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) *
        bitsNat (yE n p a i).2.1.2.2.1.1 < 2 ^ AC n p := lt_of_lt_of_le hscr hesc
    refine ⟨?_, ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · show InRange _ ((2 : ℤ) ^ (eScC n p + 1))
      exact inRC (by positivity) (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)) (by omega)
    · show InRange _ (GC n p Uin a (iB n p i + 1))
      rw [ho]; exact inRC (by positivity) (by exact_mod_cast hoff2) (by omega)
    · show InRange _ ((2 : ℤ) ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p))
      exact inRC (by positivity) (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _))
        (by unfold eScC at hV; omega)
    · show InRange _ (GC n p Uin a (oc n p i + Prm.K₁ n p))
      rw [hn]; exact inRC (by positivity) (by exact_mod_cast hNa) (by omega)
    · show InRange _ (2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) * GC n p Uin a (oc n p i + Prm.K₁ n p))
      rw [hn, hQ]; exact inRC (by positivity) (by exact_mod_cast hsc2) (by omega)
    · show InRange _ (GC n p Uin a (iB n p i + 1) +
        2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) * GC n p Uin a (oc n p i + Prm.K₁ n p))
      rw [ho, hn, hQ]; exact inRC (by positivity) (by exact_mod_cast hlast) (by omega)
    · show InRange _ (2 ^ (eScC n p + 1) * (GC n p Uin a (iB n p i + 1) +
        2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) * GC n p Uin a (oc n p i + Prm.K₁ n p)))
      rw [ho, hn, hQ, hE]
      exact inRC (k := AC n p) (by positivity) (by exact_mod_cast hql) (by omega)

/-- The parity words of the block of level `i + 1`. -/
theorem par_bd (hA : AddrP.Adm n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < 2) :
    (GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i) + u)).natAbs ≤ 2 ^ (VC n p * 8) := by
  obtain ⟨S2, T, -, R⟩ := col_setup a hA hi
  exact ClC.CPar.CIn2.CRgZ.tE_bd R hu

/-- The selection word of level `i + 1` is at most `2^{8V + 2}`. -/
theorem sel_bd (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (GC n p Uin a (pSel n p i)).natAbs ≤ 2 ^ (VC n p * 8 + 2) := by
  have h0 := par_bd a hA hi (u := 0) (by norm_num)
  have h1 := par_bd a hA hi (u := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  rw [GC_selv a hA hi]
  have i01 : ∀ (c : Prop) [Decidable c], ((if c then (1 : ℤ) else 0)).natAbs ≤ 1 := by
    intro c _; split_ifs <;> simp
  have i02 : ∀ (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂],
      ((if c₁ then (1 : ℤ) else 0) + (if c₂ then 1 else 0)).natAbs ≤ 2 := by
    intro c₁ c₂ _ _; split_ifs <;> simp
  have mb : ∀ (x y : ℤ) (k : ℕ), x.natAbs ≤ 2 → y.natAbs ≤ 2 ^ k → (x * y).natAbs ≤ 2 ^ (k + 1) := by
    intro x y k hx hy
    rw [Int.natAbs_mul, pow_succ]
    calc x.natAbs * y.natAbs ≤ 2 * 2 ^ k := Nat.mul_le_mul hx hy
      _ = 2 ^ k * 2 := by ring
  rw [Int.natAbs_mul]
  refine (Nat.mul_le_mul (i01 _) ((Int.natAbs_add_le _ _).trans (Nat.add_le_add
    (mb _ _ _ (i02 _ _) h0) (mb _ _ _ (i02 _ _) h1)))).trans ?_
  rw [pow_succ 2 (VC n p * 8 + 1)]; omega

set_option maxHeartbeats 2000000 in
/-- **The selection word of level `i + 1` is in range.** -/
theorem sel_allInC (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (selE n p (WC n p) i).AllIn (WC n p) (GC n p Uin a) := by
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
  obtain ⟨e1, a1⟩ := eqE_vc (W := WC n p) (c := ((i + 1 : ℕ) : ℤ)) l0 l1 (by positivity)
    (by exact_mod_cast (show i + 1 ≤ Prm.J n + 8 by omega)) hX1 hJ
  obtain ⟨e0, a0⟩ := eqE_vc (W := WC n p) (c := 0) k0 k1 le_rfl (by rw [hJ8]; omega) hX1 hJ
  obtain ⟨e4, a4⟩ := eqE_vc (W := WC n p) (c := 4) k0 k1 (by norm_num) (by rw [hJ8]; omega) hX1 hJ
  obtain ⟨e1', a1'⟩ := eqE_vc (W := WC n p) (c := 1) k0 k1 (by norm_num) (by rw [hJ8]; omega) hX1 hJ
  obtain ⟨e5, a5⟩ := eqE_vc (W := WC n p) (c := 5) k0 k1 (by norm_num) (by rw [hJ8]; omega) hX1 hJ
  have h0 := par_bd a hA hi (u := 0) (by norm_num)
  have h1 := par_bd a hA hi (u := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  set P1 := GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i)) with hP1
  set P2 := GC n p Uin a ((cP n p (WC n p) i).oT (oCo n p i) + 1) with hP2
  have hV := VC_ge n p
  have r : ∀ (x : ℤ) (k : ℕ), x.natAbs ≤ 2 ^ k → k ≤ VC n p * 8 + 3 → InRange (WC n p) x :=
    fun x k hx hk => inRCa hx (by omega)
  have i01 : ∀ (c : Prop) [Decidable c], ((if c then (1 : ℤ) else 0)).natAbs ≤ 1 := by
    intro c _; split_ifs <;> simp
  have i02 : ∀ (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂],
      ((if c₁ then (1 : ℤ) else 0) + (if c₂ then 1 else 0)).natAbs ≤ 2 := by
    intro c₁ c₂ _ _; split_ifs <;> simp
  have hp : (1 : ℕ) ≤ 2 ^ (VC n p * 8) := Nat.one_le_two_pow
  have mb : ∀ (x y : ℤ) (k : ℕ), x.natAbs ≤ 2 → y.natAbs ≤ 2 ^ k → (x * y).natAbs ≤ 2 ^ (k + 1) := by
    intro x y k hx hy
    rw [Int.natAbs_mul, pow_succ]
    calc x.natAbs * y.natAbs ≤ 2 * 2 ^ k := Nat.mul_le_mul hx hy
      _ = 2 ^ k * 2 := by ring
  simp only [selE, kd1, kd2, WExp.AllIn, WExp.eval]
  rw [e1, e0, e4, e1', e5]
  refine ⟨a1, ⟨⟨⟨a0, a4, r _ 1 ((i02 _ _).trans (by norm_num)) (by omega)⟩,
      r _ (VC n p * 8) h0 (by omega), r _ (VC n p * 8 + 1) (mb _ _ _ (i02 _ _) h0) (by omega)⟩,
    ⟨⟨a1', a5, r _ 1 ((i02 _ _).trans (by norm_num)) (by omega)⟩,
      r _ (VC n p * 8) h1 (by omega), r _ (VC n p * 8 + 1) (mb _ _ _ (i02 _ _) h1) (by omega)⟩,
    r _ (VC n p * 8 + 2) ?_ (by omega)⟩, r _ (VC n p * 8 + 2) ?_ (by omega)⟩
  · refine (Int.natAbs_add_le _ _).trans ?_
    refine (Nat.add_le_add (mb _ _ _ (i02 _ _) h0) (mb _ _ _ (i02 _ _) h1)).trans ?_
    rw [pow_succ 2 (VC n p * 8 + 1)]; omega
  · rw [Int.natAbs_mul]
    refine (Nat.mul_le_mul (i01 _) ((Int.natAbs_add_le _ _).trans (Nat.add_le_add
      (mb _ _ _ (i02 _ _) h0) (mb _ _ _ (i02 _ _) h1)))).trans ?_
    rw [pow_succ 2 (VC n p * 8 + 1)]; omega

set_option maxHeartbeats 2000000 in
/-- **The output word is in range.** -/
theorem fin_allInC (hA : AddrP.Adm n p Uin) : (finE n p).AllIn (WC n p) (GC n p Uin a) := by
  have hV := VC_ge n p
  have hWg := WC_ge n p
  have hJp : Prm.J n < 2 ^ Prm.J n := Nat.lt_two_pow_self
  have hval : GC n p Uin a (KMc n p) = 0 ∨ GC n p Uin a (KMc n p) = 1 := by
    rw [GC_valid a hA]; split_ifs <;> simp
  have hs : ∀ j ≤ Prm.J n, (∑ i ∈ Finset.range j, GC n p Uin a (pSel n p i)).natAbs ≤
      j * 2 ^ (VC n p * 8 + 2) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      refine (Int.natAbs_add_le _ _).trans ?_
      have := ih (by omega)
      have := sel_bd a hA (i := j) (by omega)
      rw [Nat.succ_mul]; omega
  have hJb : Prm.J n * 2 ^ (VC n p * 8 + 2) ≤ 2 ^ (Prm.J n + (VC n p * 8 + 2)) := by
    have := Nat.mul_le_mul_right (2 ^ (VC n p * 8 + 2)) hJp.le
    rwa [← pow_add] at this
  have hr : ∀ j ≤ Prm.J n, InRange (WC n p) (∑ i ∈ Finset.range j, GC n p Uin a (pSel n p i)) :=
    fun j hj => inRCa ((hs j hj).trans ((Nat.mul_le_mul_right _ hj).trans hJb)) (by omega)
  have hr' : ∀ j ≤ Prm.J n, InRange (WC n p)
      (∑ i ∈ Finset.range j, (var (pSel n p i)).eval (GC n p Uin a)) := hr
  refine ⟨inp_rangeC a hA (by have := nC_ge (n := n) (p := p); omega),
    sumF_allIn _ _ (fun i hi => inRCa (sel_bd a hA hi) (by omega)) hr', ?_⟩
  rw [sumF_eval]
  show InRange _ (GC n p Uin a (KMc n p) * ∑ i ∈ Finset.range (Prm.J n), GC n p Uin a (pSel n p i))
  rcases hval with h0 | h1
  · rw [h0, zero_mul]; exact XC.inRange_zero
  · rw [h1, one_mul]; exact hr _ le_rfl

theorem mem_blksW {W : ℕ} {e : WExp} : ∀ j, e ∈ blksW n p W j → ∃ i < j, e ∈ blkW n p W i
  | 0, h => by simp [blksW] at h
  | j + 1, h => by
    simp only [blksW, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, hi, hm⟩ := mem_blksW j h
      exact ⟨i, by omega, hm⟩
    · exact ⟨j, by omega, h⟩

/-- **Every entry of the column stage is in range.** -/
theorem allIn_C (hA : AddrP.Adm n p Uin) :
    ∀ y ∈ progC n p, y.AllIn (WC n p) (GC n p Uin a) ∧ y.Pre (GC n p Uin a) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  refine ⟨?_, trivial⟩
  show x.AllIn (WC n p) (GC n p Uin a)
  simp only [progW, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · obtain ⟨i, hi, hm⟩ := mem_blksW (n := n) (p := p) _ hx
    simp only [blkW, List.mem_append, List.mem_ofFn, List.mem_singleton] at hm
    rcases hm with ⟨u, rfl⟩ | hm | rfl
    · exact pre_allInC a hA hi u.2
    · obtain ⟨S2, T, -, R⟩ := col_setup a hA hi
      exact ClC.CPar.CIn2.CRgZ.Col_allIn R x hm
    · exact sel_allInC a hA hi
  · exact fin_allInC a hA

end Ranges

/-! ### The circuit of the stage -/

section Circuit

variable (n p : ℕ)

/-- **The circuit of the column stage** (independent of the input matrix). -/
def circC : List Gt := xwcirc (WC n p) (nC n p) (xletsProg (nC n p) (progC n p))

/-- The output word of variable `u`. -/
def outWC (u : ℕ) : List ℕ :=
  xwout (WC n p) (nC n p) (xletsProg (nC n p) (progC n p)) (xletsReg (nC n p) (progC n p) u)

variable {n p} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- **The circuit of the column stage computes its values.** -/
theorem stage_circuitC (hA : AddrP.Adm n p Uin) :
    WF (nC n p * WC n p) (circC n p) ∧
      (∀ u < nC n p + (progC n p).length,
        Holds (run (inBits (WC n p) (nC n p) (GC n p Uin a)) (nC n p * WC n p) (circC n p))
          (outWC n p u) (WC n p) (GC n p Uin a u)) ∧
      (∀ u < nC n p + (progC n p).length,
        Below (nC n p * WC n p + (circC n p).length) (outWC n p u)) ∧
      (circC n p).length ≤ 2 + 32 * WC n p ^ 2 * xletsSize (progC n p) := by
  have hW : 1 ≤ WC n p := by have := WC_ge n p; omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW (progC_ok n p) (x := GC n p Uin a) (fun _ _ => rfl)
    (fun u hu => inp_rangeC a hA hu) (GC_fix a) (allIn_C a hA)
  exact ⟨c1, c2, xletCirc_below hW (progC_ok n p) (fun u hu => inp_rangeC a hA hu) (GC_fix a)
    (allIn_C a hA), c3⟩

end Circuit

end AddrC

end Refined

end LinearQuerySynthesis
