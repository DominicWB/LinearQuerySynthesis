/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.ParamC

/-!
# Counted generation: the cost of the data

The cost of `pdC n p`, stage by stage, with `T = Tb n p = 2000 (n + p + 1)` and `N = 2^n`: an operation of the
expressions costs at most `opA = opC (20000 T⁴ + 2) ≤ 2^51 T^12` (the word-size stage `opE ≤ 2^81 T^12`), an
operation on the other numbers (all below `2^{T⁴}`) at most `cb = cB (T⁴) ≤ 2^6 T^8`.

* **`pdC_cost_le`**: `(pdC n p).cost ≤ 2^100 N² T^15`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm HelpT GenD AE AsmT

namespace PrmC

variable (n p : ℕ)

/-! ### The costs of the operations -/

/-- The cost of one operation of the expressions. -/
abbrev opA : ℕ := opC (KA * Tb n p ^ 4 + 2)

/-- The cost of one operation of the word-size stage. -/
abbrev opE : ℕ := opC (KE * Tb n p ^ 4 + 2)

/-- The width of the other numbers. -/
abbrev Z0 : ℕ := Tb n p ^ 4

/-- The cost of one operation on the other numbers. -/
abbrev cb : ℕ := cB (Z0 n p)

theorem opC_le {Z c X : ℕ} (h1 : Z + 2 ≤ c * X) (h2 : 2 * Z + 3 ≤ 2 * c * X) : opC Z ≤ 64 * c ^ 3 * X ^ 3 := by
  unfold opC cB
  have e : 2 * (Z + 1) + 1 = 2 * Z + 3 := by ring
  rw [e]
  calc 4 * (Z + 2) * (4 * (2 * Z + 3) ^ 2) ≤ 4 * (c * X) * (4 * (2 * c * X) ^ 2) := by gcongr
    _ = 64 * c ^ 3 * X ^ 3 := by ring

theorem T4_pos : 1 ≤ Tb n p ^ 4 := Nat.one_le_pow _ _ (by have := Tb_ge n p; omega)

theorem opA_le : opA n p ≤ 2 ^ 51 * Tb n p ^ 12 := by
  have h := T4_pos n p
  have := opC_le (Z := KA * Tb n p ^ 4 + 2) (c := 2 ^ 15) (X := Tb n p ^ 4) (by unfold KA; omega)
    (by unfold KA; omega)
  calc opA n p ≤ 64 * (2 ^ 15) ^ 3 * (Tb n p ^ 4) ^ 3 := this
    _ = 2 ^ 51 * Tb n p ^ 12 := by ring

theorem opE_le : opE n p ≤ 2 ^ 81 * Tb n p ^ 12 := by
  have h := T4_pos n p
  have := opC_le (Z := KE * Tb n p ^ 4 + 2) (c := 2 ^ 25) (X := Tb n p ^ 4) (by unfold KE; omega)
    (by unfold KE; omega)
  calc opE n p ≤ 64 * (2 ^ 25) ^ 3 * (Tb n p ^ 4) ^ 3 := this
    _ = 2 ^ 81 * Tb n p ^ 12 := by ring

theorem cb_le : cb n p ≤ 2 ^ 6 * Tb n p ^ 8 := by
  have h := T4_pos n p
  unfold cb cB Z0
  calc 4 * (2 * Tb n p ^ 4 + 1) ^ 2 ≤ 4 * (3 * Tb n p ^ 4) ^ 2 := by gcongr; omega
    _ ≤ 2 ^ 6 * Tb n p ^ 8 := by ring_nf; omega

theorem cb_le_opA : cb n p ≤ opA n p := by
  unfold cb opA opC
  have h1 : cB (Z0 n p) ≤ cB (KA * Tb n p ^ 4 + 2 + 1) := cB_mono (by unfold Z0 KA; omega)
  exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem Z0_ge : 9 ≤ Z0 n p := le_trans (by norm_num) (le_trans (Tb_ge n p) (Nat.le_self_pow (by norm_num) _))

theorem T_le_Z0 : Tb n p ≤ Z0 n p := Nat.le_self_pow (by norm_num) _

/-- A number below `2^{5T}` is below `2^{Z₀}`. -/
theorem lt_Z0 {x : ℕ} (h : x ≤ 2 ^ (5 * Tb n p)) : x < 2 ^ Z0 n p := by
  have hT := Tb_ge n p
  have : 5 * Tb n p < Tb n p ^ 4 := by
    have : Tb n p ^ 4 = Tb n p * Tb n p ^ 3 := by ring
    rw [this]
    have : 5 < Tb n p ^ 3 := lt_of_lt_of_le (by norm_num) (le_trans hT (Nat.le_self_pow (by norm_num) _))
    nlinarith
  exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) this)

theorem T_lt_Z0' {x : ℕ} (h : x ≤ Tb n p) : x < 2 ^ Z0 n p :=
  lt_Z0 n p (h.trans (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) (by omega))))

/-- The cost of a statically checked expression. -/
theorem aeC_le {as : List ℕ} {ca : List SB} (hA : AtomsOK (Tb n p) as ca) {e : AE} (hw : e.wf DA ca = true)
    (hm : e.mx ca ≤ KA) : (e.evalC as).cost ≤ e.ops * opA n p :=
  cost_le_of_static (by have := Tb_ge n p; omega) hA (by decide) e hw hm

/-- The cost of a statically checked list. -/
theorem aeLC_le {as : List ℕ} {ca : List SB} (hA : AtomsOK (Tb n p) as ca) {es : List AE}
    (hw : wfL DA ca es = true) (hm : mxL ca es ≤ KA) : (evalLC as es).cost ≤ opsL es * opA n p :=
  evalLC_cost_le (by have := Tb_ge n p; omega) hA (by decide) es hw hm

/-! ### Stage 1 -/

theorem st1C_cost : (st1C n).cost ≤ 11 * (Tb n p * cb n p) := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hT := Tb_ge n p
  have hJ3 : J n + 3 ≤ Tb n p := by have := J_le n; unfold Tb; omega
  have hf : 180 * n + 1 ≤ Tb n p := by unfold Tb; omega
  have hx : (schedC (180 * n + 1) (2 ^ n)).val = (List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n) := by
    rw [schedC_val, sched_eq]
  have hxl : ((List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n)).length - 1 = J n := by simp
  have hxs : ∀ j, ((List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n)).getD j 0 ≤ 2 ^ n := by
    intro j
    rcases Nat.lt_or_ge j (J n + 1) with h | h
    · rw [getD_map_range _ _ h]; exact AsmT.iter_sched_le _ _
    · rw [List.getD_eq_default _ _ (by simpa using h)]; exact Nat.zero_le _
  have hN : 2 ^ n < 2 ^ Z0 n p := lt_Z0 n p (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbig : 256 < 2 ^ Z0 n p := lt_Z0 n p (le_trans (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (show 8 ≤ 5 * Tb n p by omega)))
  have hs : (mapC (fun k => do
      let j ← subN (J n) k
      divN (((List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n)).getD j 0) 128) 0 (J n + 3)).val =
        sLs n := by
    rw [mapC_val0]; unfold sLs; refine List.map_congr_left fun k _ => ?_
    simp only [val_bind, subN_val, divN_val]
    rw [getD_map_range _ _ (by omega)]; rfl
  have hd0 : ((List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n)).getD (J n) 0 = dimL n 0 := by
    rw [getD_map_range _ _ (by omega)]; rfl
  simp only [st1C, cost_bind, cost_pure, pw2C_val, hx, lenC_val, subN_val, addN_val, hs, hd0, subN_cost,
    addN_cost, List.length_map, List.length_range, Nat.add_sub_cancel]
  -- the pieces
  have c1 : (pw2C n).cost ≤ Tb n p * cb n p :=
    (pw2C_cost_le n).trans (Nat.mul_le_mul (by omega) (cB_mono (by have := T_le_Z0 n p; omega)))
  have c2 : (schedC (180 * n + 1) (2 ^ n)).cost ≤ 3 * (Tb n p * cb n p) := by
    have := schedC_cost_le (Z0_ge n p) (180 * n + 1) (2 ^ n) hN
    calc _ ≤ (180 * n + 1) * (3 * cb n p) := this
      _ ≤ Tb n p * (3 * cb n p) := Nat.mul_le_mul_right _ hf
      _ = 3 * (Tb n p * cb n p) := by ring
  have c3 : (lenC ((List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n))).cost ≤ Tb n p * cb n p := by
    have := lenC_cost_le (Z := Z0 n p) (l := (List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n))
      (by simpa using T_lt_Z0' n p (by omega))
    simp only [List.length_map, List.length_range] at this
    exact this.trans (Nat.mul_le_mul_right _ (by omega))
  have hJZ : J n + 3 < 2 ^ Z0 n p := T_lt_Z0' n p hJ3
  have c4 : cN (J n + 1) 1 + cN (J n) 3 + cN (J n) 1 ≤ 3 * cb n p := by
    have h1 : cN (J n + 1) 1 ≤ cb n p := cN_le_cB (by omega) (by omega)
    have h2 : cN (J n) 3 ≤ cb n p := cN_le_cB (by omega) (by omega)
    have h3 : cN (J n) 1 ≤ cb n p := cN_le_cB (by omega) (by omega)
    omega
  have c5 : (mapC (fun k => do
      let j ← subN (J n) k
      divN (((List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n)).getD j 0) 128) 0 (J n + 3)).cost ≤
      (J n + 3) * (2 * cb n p + cb n p) := mapC_cost_le (c := 2 * cb n p) (Z := Z0 n p) (fun k => do
      let j ← subN (J n) k
      divN (((List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n)).getD j 0) 128) (by have := Z0_ge n p; omega)
    0 (J n + 3) (by omega) (fun j _ hj => by
      simp only [cost_bind, subN_cost, subN_val, divN_cost]
      have h1 : cN (J n) j ≤ cb n p := cN_le_cB (by omega) (by omega)
      have h2 : cN (((List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n)).getD (J n - j) 0) 128 ≤ cb n p :=
        cN_le_cB (lt_of_le_of_lt (hxs _) hN) (by omega)
      omega)
  have c6 : (recC (fun k x => addN x ((sLs n).getD (k + 1) 0)) 0 (dimL n 0) (J n + 1)).cost ≤
      (J n + 1) * (cb n p + cb n p) :=
    recC_cost_le' (c := cb n p) (Z := Z0 n p) (fun k x => addN x ((sLs n).getD (k + 1) 0)) (dimL n)
    (by have := Z0_ge n p; omega) 0 (J n + 1) (by omega)
    (fun j _ hj => by simp only [addN_val]; rw [sLs, getD_map_range _ _ (by omega)]; rfl)
    (fun j _ hj => by
      simp only [addN_cost]
      rw [sLs, getD_map_range _ _ (by omega)]
      exact cN_le_cB (lt_Z0 n p (by
          have := (dimL_meets n p (k := j) (by omega)).2 (by decide)
          dsimp only at this
          rw [pow_one] at this
          exact this.trans (Nat.pow_le_pow_right (by norm_num) (by omega))))
        (lt_Z0 n p ((s_le_top n _).trans (Nat.pow_le_pow_right (by norm_num) (by unfold Tb; omega)))))
  have e5 : (J n + 3) * (2 * cb n p + cb n p) ≤ 3 * (Tb n p * cb n p) := by nlinarith
  have e6 : (J n + 1) * (cb n p + cb n p) ≤ 2 * (Tb n p * cb n p) := by nlinarith
  have e4 : 3 * cb n p ≤ Tb n p * cb n p := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### Stage 2 -/

theorem NT_le : 6 * (2 ^ n * Tb n p) ≤ 2 ^ (2 * Tb n p) := by
  have hT := Tb_ge n p
  have hn : 3 + n ≤ Tb n p := by unfold Tb; omega
  have h1 : Tb n p ≤ 2 ^ Tb n p := Nat.lt_two_pow_self.le
  have h2 : 2 ^ n * 2 ^ 3 ≤ 2 ^ Tb n p := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 6 * (2 ^ n * Tb n p) ≤ (2 ^ n * 2 ^ 3) * Tb n p := by
        have : (6 : ℕ) ≤ 2 ^ 3 := by norm_num
        nlinarith [Nat.one_le_two_pow (n := n)]
    _ ≤ 2 ^ Tb n p * 2 ^ Tb n p := Nat.mul_le_mul h2 h1
    _ = 2 ^ (2 * Tb n p) := by rw [← pow_add, two_mul]

theorem sq_lt_Z0 {x : ℕ} (h : x ≤ 2 ^ (2 * Tb n p)) : x * x < 2 ^ Z0 n p := by
  refine lt_Z0 n p ?_
  calc x * x ≤ 2 ^ (2 * Tb n p) * 2 ^ (2 * Tb n p) := Nat.mul_le_mul h h
    _ = 2 ^ (4 * Tb n p) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (5 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem st2C_cost : (st2C n p (J n)).cost ≤ 7 * opA n p + cb n p + 72 * ((2 ^ n) ^ 2 * Tb n p ^ 2) * cb n p := by
  obtain ⟨hn, hJ, hL, -⟩ := Tb_facts n p
  have hT := Tb_ge n p
  have hm : (mE.evalC [n, p, J n]).val = 2 ^ n + L n p := by
    rw [evalC_val]; exact mE_val n p
  simp only [st2C, cost_bind, hm, addN_cost, addN_val]
  have c1 : (mE.evalC [n, p, J n]).cost ≤ 7 * opA n p := by
    have := aeC_le n p (atoms0 n p) mE_wf mE_mx
    have h7 : mE.ops = 7 := by decide
    rw [h7] at this; exact this
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hNT : 2 ^ n + L n p + 1 + (2 ^ n + L n p) + 1 ≤ 6 * (2 ^ n * Tb n p) := by nlinarith
  have hb := NT_le n p
  have hZ : 6 * (2 ^ n * Tb n p) < 2 ^ Z0 n p := by
    have := sq_lt_Z0 n p hb
    nlinarith
  have c2 : cN (2 ^ n + L n p) 1 ≤ cb n p := cN_le_cB (by omega) (by omega)
  have c3 : (nextPrimeC (2 ^ n + L n p) (2 ^ n + L n p + 1)).cost ≤
      (2 ^ n + L n p) * ((2 ^ n + L n p + 1 + (2 ^ n + L n p) + 1) * (6 * cb n p)) :=
    nextPrimeC_cost_le (Z := Z0 n p) (by have := Z0_ge n p; omega) (2 ^ n + L n p) (2 ^ n + L n p + 1)
      (lt_of_le_of_lt (Nat.mul_le_mul hNT hNT) (sq_lt_Z0 n p hb))
  have e3 : (2 ^ n + L n p) * ((2 ^ n + L n p + 1 + (2 ^ n + L n p) + 1) * (6 * cb n p)) ≤
      72 * ((2 ^ n) ^ 2 * Tb n p ^ 2) * cb n p := by
    have h1 : 2 ^ n + L n p ≤ 2 * (2 ^ n * Tb n p) := by nlinarith
    calc (2 ^ n + L n p) * ((2 ^ n + L n p + 1 + (2 ^ n + L n p) + 1) * (6 * cb n p))
        ≤ (2 * (2 ^ n * Tb n p)) * ((6 * (2 ^ n * Tb n p)) * (6 * cb n p)) := by gcongr
      _ = 72 * ((2 ^ n) ^ 2 * Tb n p ^ 2) * cb n p := by ring
  omega

/-! ### Stage 3 -/

theorem cR_lt_Z0 {k : ℕ} (hk : k ≤ J n) : cR n p k < 2 ^ Z0 n p := by
  have h1 := (cR_meets n p hk).2 (by decide)
  dsimp only at h1
  rw [one_mul] at h1
  refine lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) ?_)
  have hT := Tb_ge n p
  show Tb n p ^ 3 < Tb n p ^ 4
  exact Nat.pow_lt_pow_right (by omega) (by norm_num)

theorem st3C_cost : (st3C n p (J n) (P n p) (d₀ n) (sLs n) (dLs n)).cost ≤ 340 * (Tb n p * opA n p) := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hT := Tb_ge n p
  have hfs : (mapC (fun i => fE.evalC (aRo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) i)) 0 (J n)).val =
      (List.range (J n)).map (fun i => fE.eval (aR n p i)) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [evalC_val, aRo_eq n p (by have := List.mem_range.1 hi; omega)]
  have h0 : (c0E.evalC (aRo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) 0)).val = cR n p 0 := by
    rw [evalC_val, aRo_eq n p (Nat.zero_le _), c0E_val]
  simp only [st3C, cost_bind, hfs, h0]
  have c1 : (c0E.evalC (aRo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) 0)).cost ≤ 135 * opA n p := by
    rw [aRo_eq n p (Nat.zero_le _)]
    have := aeC_le n p (atomsR n p (Nat.zero_le _)) c0E_wf c0E_mx
    have h7 : c0E.ops = 135 := by decide
    rw [h7] at this; exact this
  have c2 : (mapC (fun i => fE.evalC (aRo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) i)) 0 (J n)).cost ≤
      J n * (331 * opA n p + cb n p) :=
    mapC_cost_le _ (by have := Z0_ge n p; omega) 0 (J n) (T_lt_Z0' n p (by omega)) (fun j _ hj => by
      rw [aRo_eq n p (by omega)]
      have := aeC_le n p (atomsR n p (show j ≤ J n by omega)) fE_wf fE_mx
      have h7 : fE.ops = 331 := by decide
      rw [h7] at this; exact this)
  have c3 : (recC (fun i x => mulN (((List.range (J n)).map (fun i => fE.eval (aR n p i))).getD i 0) x) 0
      (cR n p 0) (J n)).cost ≤ J n * (cb n p + cb n p) :=
    recC_cost_le' _ (cR n p) (by have := Z0_ge n p; omega) 0 (J n) (T_lt_Z0' n p (by omega))
      (fun j _ hj => by simp only [mulN_val]; rw [getD_map_range _ _ (by omega), cR_succ_eq])
      (fun j _ hj => by
        simp only [mulN_cost]
        rw [getD_map_range _ _ (by omega)]
        have hpos := cR_pos n p j
        have hf : fE.eval (aR n p j) ≤ cR n p (j + 1) := by
          rw [cR_succ_eq]; exact Nat.le_mul_of_pos_right _ hpos
        exact cN_le_cB (lt_of_le_of_lt hf (cR_lt_Z0 n p (by omega))) (cR_lt_Z0 n p (by omega)))
  have hc := cb_le_opA n p
  have e2 : J n * (331 * opA n p + cb n p) ≤ 332 * (Tb n p * opA n p) := by nlinarith
  have e3 : J n * (cb n p + cb n p) ≤ 2 * (Tb n p * opA n p) := by nlinarith
  have e1 : 135 * opA n p ≤ 2 * (Tb n p * opA n p) := by nlinarith
  omega

/-! ### Stage 4 -/

theorem mbS_lt_Z0 : mbS n p < 2 ^ Z0 n p := by
  have h1 := (mbS_meets n p).2 (by decide)
  have e : mulB (1, 1, 1, 1) (mbE.st caM) = (256, 20001, 15090, 1) := by decide
  rw [e] at h1
  dsimp only at h1
  rw [pow_one] at h1
  refine lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) ?_)
  have hT := Tb_ge n p
  show 15090 * Tb n p < Tb n p ^ 4
  have : Tb n p ^ 4 = Tb n p * Tb n p ^ 3 := by ring
  rw [this]
  have : 15090 < Tb n p ^ 3 := lt_of_lt_of_le (by norm_num) (le_trans (show 2000 ^ 3 ≤ Tb n p ^ 3 from
    Nat.pow_le_pow_left hT 3) le_rfl)
  nlinarith

theorem W_lt_Z0 : wJ4 n p < 2 ^ Z0 n p := lt_Z0 n p (by
  have := (W_meets n p).2 (by decide); dsimp only at this; rwa [pow_one] at this)

theorem st4C_cost : (st4C n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) (cRs n p)).cost ≤
    2100 * (Tb n p * opA n p) + 1800 * opE n p := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hT := Tb_ge n p
  have hms : (mapC (fun i => mbE.evalC (aMo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) (cRs n p) i)) 0 (J n)).val =
      (List.range (J n)).map (fun i => (trF n p 0 0 i).P1.Mb + (trF n p 0 0 i).QB) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [evalC_val, aMo_eq n p (by have := List.mem_range.1 hi; omega), mbE_val]
  have hmb : ((List.range (J n)).map (fun i => (trF n p 0 0 i).P1.Mb + (trF n p 0 0 i).QB)).sum = mbS n p := by
    rw [mbS, sum_range_eq]
  have he : (e4E.evalC (aEo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) (cRs n p) (mbS n p))).val = eSum4 n p := by
    rw [evalC_val, aEo_eq, e4E_val]
  have hE1 : (eSum4 n p).size = eJ4 n p := (eJ4_eq n p).symm
  simp only [st4C, cost_bind, cost_pure, hms, sumC_val, hmb, he, sizeC_val, hE1, mulN_cost, mulN_val, addN_cost]
  have c1 : (mapC (fun i => mbE.evalC (aMo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) (cRs n p) i)) 0 (J n)).cost ≤
      J n * (1927 * opA n p + cb n p) :=
    mapC_cost_le _ (by have := Z0_ge n p; omega) 0 (J n) (T_lt_Z0' n p (by omega)) (fun j _ hj => by
      rw [aMo_eq n p (by omega)]
      have := aeC_le n p (atomsM n p (show j ≤ J n by omega)) mbE_wf mbE_mx
      have h7 : mbE.ops = 1927 := by decide
      rw [h7] at this; exact this)
  have c2 : (sumC ((List.range (J n)).map (fun i => (trF n p 0 0 i).P1.Mb + (trF n p 0 0 i).QB))).cost ≤
      J n * cb n p := by
    have := sumC_cost_le (Z := Z0 n p) ((List.range (J n)).map (fun i => (trF n p 0 0 i).P1.Mb + (trF n p 0 0 i).QB))
      (by rw [hmb]; exact mbS_lt_Z0 n p)
    simpa using this
  have hTE : 1 ≤ Tb n p := by omega
  have c3 : (e4E.evalC (aEo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) (cRs n p) (mbS n p))).cost ≤
      1769 * opE n p := by
    rw [aEo_eq]
    have := cost_le_of_static hTE (atomsE n p) (D := DA) (K := KE) (by decide) e4E e4E_wf e4E_mx
    have h7 : e4E.ops = 1769 := by decide
    rw [h7] at this; exact this
  have c4 : (sizeC (eSum4 n p)).cost ≤ opE n p := by
    have hlt : eSum4 n p < 2 ^ (KE * Tb n p ^ 4 + 2) := by
      have := lt_of_Lt (by omega) e4E (lt_of_static hTE (atomsE n p) (D := DA) (K := KE) (by decide) e4E e4E_wf
        e4E_mx)
      rwa [e4E_val] at this
    have h1 := sizeC_cost_le (Z := KE * Tb n p ^ 4 + 2) (by omega) hlt
    have h2 : cB (KE * Tb n p ^ 4 + 2) ≤ cB (KE * Tb n p ^ 4 + 2 + 1) := cB_mono (by omega)
    have h3 : 3 * (KE * Tb n p ^ 4 + 2) + 1 ≤ 4 * (KE * Tb n p ^ 4 + 2 + 2) := by omega
    calc _ ≤ _ := h1
      _ ≤ 4 * (KE * Tb n p ^ 4 + 2 + 2) * cB (KE * Tb n p ^ 4 + 2 + 1) := Nat.mul_le_mul h3 h2
  have hW := W_lt_Z0 n p
  have hW' : wJ4 n p = 5 * eJ4 n p + 4 := rfl
  have hbig : 256 < 2 ^ Z0 n p := lt_Z0 n p (le_trans (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (show 8 ≤ 5 * Tb n p by omega)))
  have hE : eJ4 n p < 2 ^ Z0 n p := by omega
  have h5E : 5 * eJ4 n p < 2 ^ Z0 n p := by omega
  have c5 : cN 5 (eJ4 n p) + cN (5 * eJ4 n p) 4 ≤ 2 * cb n p := by
    have h1 : cN 5 (eJ4 n p) ≤ cb n p := cN_le_cB (by omega) hE
    have h2 : cN (5 * eJ4 n p) 4 ≤ cb n p := cN_le_cB h5E (by omega)
    omega
  have hc := cb_le_opA n p
  have e1 : J n * (1927 * opA n p + cb n p) ≤ 1928 * (Tb n p * opA n p) := by nlinarith
  have e2 : J n * cb n p ≤ Tb n p * opA n p := by nlinarith
  have e5 : 2 * cb n p ≤ Tb n p * opA n p := by nlinarith
  omega

/-! ### Stage 5 -/

theorem pos_lt_Z0 {x : ℕ} (h : Meets (Tb n p) x (0, dInf, 5, 1)) : x < 2 ^ Z0 n p :=
  lt_Z0 n p (by have := h.2 (by decide); dsimp only at this; rwa [pow_one] at this)

theorem st5C_cost : (st5C n p (J n) (P n p) (d₀ n) (wJ4 n p) (eJ4 n p) (sLs n) (dLs n) (cRs n p)).cost ≤
    650 * (Tb n p * opA n p) := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hT := Tb_ge n p
  set W := wJ4 n p with hWd
  set E1 := eJ4 n p with hE1d
  have hls : (mapC (fun i => evalLC (aNo n p (J n) (P n p) (d₀ n) W E1 (sLs n) (dLs n) (cRs n p) i) lenE) 0
      (J n)).val = (List.range (J n)).map (fun i => [nLv n p i, nCB n p i, (trF n p W E1 i).o2]) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [evalLC_val, aNo_eq n p W E1 (by have := List.mem_range.1 hi; omega), lenE_val]
  have h2 : ((List.range (J n)).map (fun i => [nLv n p i, nCB n p i, (trF n p W E1 i).o2])).map
      (fun l => l.getD 2 0) = (List.range (J n)).map (fun i => (trF n p W E1 i).o2) := by
    rw [List.map_map]; rfl
  have hbL : ((List.range (J n)).map (fun i => (trF n p W E1 i).o2)).sum = bLen n p W E1 (J n) := by
    rw [bLen, sum_range_eq]
  have hbS : (bSE.evalC (aMo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) (cRs n p) 0)).val = bStart n p := by
    rw [evalC_val, aMo_eq n p (Nat.zero_le _), bSE_val]
  have hoL : (recC (fun i x => addN x ((((List.range (J n)).map (fun i =>
      [nLv n p i, nCB n p i, (trF n p W E1 i).o2])).getD i []).getD 0 0)) 0 0 (J n)).val = oLs n p :=
    recC_val0 _ (oLv n p) (J n) (fun j hj => by simp only [addN_val]; rw [getD_map_range _ _ hj]; rfl)
  have hoC : (recC (fun i x => addN x ((((List.range (J n)).map (fun i =>
      [nLv n p i, nCB n p i, (trF n p W E1 i).o2])).getD i []).getD 1 0)) 0 0 (J n)).val = oCs n p :=
    recC_val0 _ (oCl n p) (J n) (fun j hj => by simp only [addN_val]; rw [getD_map_range _ _ hj]; rfl)
  simp only [st5C, cost_bind, cost_pure, hls, hoL, hoC, h2, sumC_val, hbL, hbS]
  have c1 : (mapC (fun i => evalLC (aNo n p (J n) (P n p) (d₀ n) W E1 (sLs n) (dLs n) (cRs n p) i) lenE) 0
      (J n)).cost ≤ J n * (467 * opA n p + cb n p) :=
    mapC_cost_le _ (by have := Z0_ge n p; omega) 0 (J n) (T_lt_Z0' n p (by omega)) (fun j _ hj => by
      rw [aNo_eq n p W E1 (by omega)]
      have := aeLC_le n p (atomsN n p (show j ≤ J n by omega)) lenE_wf lenE_mx
      have h7 : opsL lenE = 467 := by decide
      rw [h7] at this; exact this)
  have c2 : (recC (fun i x => addN x ((((List.range (J n)).map (fun i =>
      [nLv n p i, nCB n p i, (trF n p W E1 i).o2])).getD i []).getD 0 0)) 0 0 (J n)).cost ≤
      J n * (cb n p + cb n p) :=
    recC_cost_le' _ (oLv n p) (by have := Z0_ge n p; omega) 0 (J n) (T_lt_Z0' n p (by omega))
      (fun j _ hj => by simp only [addN_val]; rw [getD_map_range _ _ (by omega)]; rfl)
      (fun j _ hj => by
        simp only [addN_cost]
        rw [getD_map_range _ _ (by omega)]
        simp only [List.getD_cons_zero]
        have h1 : oLv n p j + nLv n p j = oLv n p (j + 1) := rfl
        have h3 := pos_lt_Z0 n p (oLv_meets n p (show j + 1 ≤ J n by omega))
        exact cN_le_cB (by omega) (by omega))
  have c3 : (recC (fun i x => addN x ((((List.range (J n)).map (fun i =>
      [nLv n p i, nCB n p i, (trF n p W E1 i).o2])).getD i []).getD 1 0)) 0 0 (J n)).cost ≤
      J n * (cb n p + cb n p) :=
    recC_cost_le' _ (oCl n p) (by have := Z0_ge n p; omega) 0 (J n) (T_lt_Z0' n p (by omega))
      (fun j _ hj => by simp only [addN_val]; rw [getD_map_range _ _ (by omega)]; rfl)
      (fun j _ hj => by
        simp only [addN_cost]
        rw [getD_map_range _ _ (by omega)]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        have h1 : oCl n p j + nCB n p j = oCl n p (j + 1) := rfl
        have h3 := pos_lt_Z0 n p (oCl_meets n p (show j + 1 ≤ J n by omega))
        exact cN_le_cB (by omega) (by omega))
  have hbLt := pos_lt_Z0 n p (bLen_meets n p W E1)
  have c4 : (sumC ((List.range (J n)).map (fun i => (trF n p W E1 i).o2))).cost ≤ J n * cb n p := by
    have := sumC_cost_le (Z := Z0 n p) ((List.range (J n)).map (fun i => (trF n p W E1 i).o2)) (by rw [hbL]; exact hbLt)
    simpa using this
  have c5 : (bSE.evalC (aMo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) (cRs n p) 0)).cost ≤ 130 * opA n p := by
    rw [aMo_eq n p (Nat.zero_le _)]
    have := aeC_le n p (atomsM n p (Nat.zero_le _)) bSE_wf bSE_mx
    have h7 : bSE.ops = 130 := by decide
    rw [h7] at this; exact this
  have c6 : (bposC ((List.range (J n)).map (fun i => (trF n p W E1 i).o2)) (J n) (bStart n p)).cost ≤ J n * cb n p :=
    bposC_cost_le _ (J n) _ (by
      rw [List.take_of_length_le (by simp), hbL]
      have h1 := outPos4_exp n p W E1
      have h2 := pos_lt_Z0 n p (pos_meets n p (outPos4_le n p W E1))
      have h3 : bStart n p = widthX n p + nDec n p := rfl
      omega)
  have hc := cb_le_opA n p
  have e1 : J n * (467 * opA n p + cb n p) ≤ 468 * (Tb n p * opA n p) := by nlinarith
  have e2 : J n * (cb n p + cb n p) ≤ 2 * (Tb n p * opA n p) := by nlinarith
  have e4 : J n * cb n p ≤ Tb n p * opA n p := by nlinarith
  have e5 : 130 * opA n p ≤ 130 * (Tb n p * opA n p) := by nlinarith
  omega

/-! ### The global numbers and the numbers of the levels -/

theorem gL_meets (k : ℕ) :
    Meets (Tb n p) ((gL n p (wJ4 n p) (eJ4 n p)).getD k 0) ((stL caV gE).getD k AE.nb) := by
  have := atomsOK_map (by have := Tb_ge n p; omega) (atomsV n p (Nat.zero_le _)) gE k
  rwa [gE_val] at this

theorem zFL_meets {i : ℕ} (hi : i ≤ J n) (k : ℕ) :
    Meets (Tb n p) ((zFL n p (wJ4 n p) (eJ4 n p) i).getD k 0) ((stL caV zFE).getD k AE.nb) := by
  have := atomsOK_map (by have := Tb_ge n p; omega) (atomsV n p hi) zFE k
  rwa [zFE_val] at this

theorem zCL_meets {i : ℕ} (hi : i ≤ J n) (k : ℕ) :
    Meets (Tb n p) ((zCL n p (wJ4 n p) i).getD k 0) ((stL caV zCE).getD k AE.nb) := by
  have := atomsOK_map (by have := Tb_ge n p; omega) (atomsV n p hi) zCE k
  rwa [zCE_val n p (wJ4 n p) (eJ4 n p) i] at this

theorem poly_of_meets {x c d e f : ℕ} (h : Meets (Tb n p) x (c, d, e, f)) (hd : d < dInf) : x ≤ c * Tb n p ^ d :=
  h.1 hd

theorem T_pow_le {d : ℕ} (hd : d ≤ 3) : Tb n p ^ d ≤ Tb n p ^ 3 :=
  Nat.pow_le_pow_right (by have := Tb_ge n p; omega) hd

/-- `cHA b ≤ 2 opA` for the precisions of the tables. -/
theorem cHA_le {b : ℕ} (hb : 11 * b + 22 ≤ KA * Tb n p ^ 4 + 2) : cHA b ≤ 2 * opA n p := by
  unfold cHA opA opC cB
  set Z := KA * Tb n p ^ 4 + 2
  have h1 : (11 * b + 22) ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left hb 3
  have h2 : Z ^ 3 = Z * Z ^ 2 := by ring
  have h3 : Z ^ 2 ≤ (2 * (Z + 1) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : Z ≤ Z + 2 := by omega
  have h5 : Z * Z ^ 2 ≤ (Z + 2) * (2 * (Z + 1) + 1) ^ 2 := Nat.mul_le_mul h4 h3
  nlinarith

theorem lin_lt_Z0 {x : ℕ} (h : x ≤ 2000 * Tb n p) : x < 2 ^ Z0 n p := by
  refine lt_Z0 n p (h.trans ?_)
  have h1 : Tb n p ≤ 2 ^ Tb n p := Nat.lt_two_pow_self.le
  calc 2000 * Tb n p ≤ 2 ^ 11 * 2 ^ Tb n p := Nat.mul_le_mul (by norm_num) h1
    _ = 2 ^ (11 + Tb n p) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (5 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by have := Tb_ge n p; omega)

theorem T_cube_ge : 2000 * Tb n p ≤ Tb n p ^ 3 := by
  have hT := Tb_ge n p
  have : Tb n p ^ 3 = Tb n p * (Tb n p * Tb n p) := by ring
  rw [this]
  have : 2000 ≤ Tb n p * Tb n p := by nlinarith
  nlinarith

/-! ### Stage 6 -/

theorem powLC_cost {m : ℕ} (hm : m < Z0 n p) : (powLC m).cost ≤ m * (2 * cb n p) := by
  have hZ := Z0_ge n p
  simp only [powLC, cost_bind, cost_pure, powsC]
  have := recC_cost_le' (c := cb n p) (Z := Z0 n p) (fun _ x => addN x x) (fun i => 2 ^ i) (by omega) 0 m
    (by have := lt_of_lt_of_le hm Nat.lt_two_pow_self.le; omega)
    (fun j _ hj => by simp [pow_succ]; ring)
    (fun j _ hj => by
      simp only [addN_cost]
      exact cN_le_cB (Nat.pow_lt_pow_right (by norm_num) (by omega)) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  simpa [two_mul] using this

theorem mgLC_cost {t L : ℕ} (ht : t + 1 ≤ Z0 n p) (h : 2 ^ t + L < 2 ^ Z0 n p) :
    (mgLC t L).cost ≤ t * cb n p + L * (3 * cb n p + cb n p) := by
  have hZ := Z0_ge n p
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hL : L < 2 ^ Z0 n p := by omega
  have h2t : 2 ^ t < 2 ^ Z0 n p := by omega
  simp only [mgLC, cost_bind, pw2C_val]
  have c1 : (pw2C t).cost ≤ t * cb n p := (pw2C_cost_le t).trans (Nat.mul_le_mul_left _ (cB_mono ht))
  have c2 : (mapC (fun j => do
      let x ← addN (2 ^ t) j
      let y ← addN j 1
      divN x y) 0 L).cost ≤ L * (3 * cb n p + cb n p) := mapC_cost_le (c := 3 * cb n p) (Z := Z0 n p) (fun j => do
      let x ← addN (2 ^ t) j
      let y ← addN j 1
      divN x y) (by omega) 0 L (by omega) (fun j _ hj => by
    simp only [cost_bind, addN_cost, addN_val, divN_cost]
    have h1 : cN (2 ^ t) j ≤ cb n p := cN_le_cB (by omega) (by omega)
    have h2 : cN j 1 ≤ cb n p := cN_le_cB (by omega) (by omega)
    have h3 : cN (2 ^ t + j) (j + 1) ≤ cb n p := cN_le_cB (by omega) (by omega)
    omega)
  omega

theorem st6_cost : (shC (gL n p (wJ4 n p) (eJ4 n p))).cost ≤ 2 ^ 20 * (Tb n p ^ 3 * opA n p) := by
  have hT := Tb_ge n p
  have hT3 : 1 ≤ Tb n p ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hTT : Tb n p ≤ Tb n p ^ 3 := Nat.le_self_pow (by norm_num) _
  have hT34 : Tb n p ^ 3 < Z0 n p := Nat.pow_lt_pow_right (by omega) (by norm_num)
  have hTc := T_cube_ge n p
  have hZT : 2000 * Tb n p ^ 3 ≤ Z0 n p := by
    show _ ≤ Tb n p ^ 4
    rw [pow_succ]; nlinarith
  have hc := cb_le_opA n p
  -- the numbers
  have g3 : (gL n p (wJ4 n p) (eJ4 n p)).getD 3 0 ≤ 10 * Tb n p ^ 3 := by
    have := (gL_meets n p 3).1 (by decide); rwa [show (stL caV gE).getD 3 AE.nb = (10, 3, 10, 3) by decide] at this
  have g4 : (gL n p (wJ4 n p) (eJ4 n p)).getD 4 0 ≤ 425 * Tb n p := by
    have := (gL_meets n p 4).1 (by decide)
    rw [show (stL caV gE).getD 4 AE.nb = (425, 1, 16, 1) by decide] at this; simpa using this
  have g5 : (gL n p (wJ4 n p) (eJ4 n p)).getD 5 0 ≤ 425 * Tb n p := by
    have := (gL_meets n p 5).1 (by decide)
    rw [show (stL caV gE).getD 5 AE.nb = (425, 1, 16, 1) by decide] at this; simpa using this
  have g6 : (gL n p (wJ4 n p) (eJ4 n p)).getD 6 0 ≤ 216 * Tb n p := by
    have := (gL_meets n p 6).1 (by decide)
    rw [show (stL caV gE).getD 6 AE.nb = (216, 1, 12, 1) by decide] at this; simpa using this
  have g7 : (gL n p (wJ4 n p) (eJ4 n p)).getD 7 0 ≤ 102 * Tb n p := by
    have := (gL_meets n p 7).1 (by decide)
    rw [show (stL caV gE).getD 7 AE.nb = (102, 1, 9, 1) by decide] at this; simpa using this
  have g8 : (gL n p (wJ4 n p) (eJ4 n p)).getD 8 0 ≤ 214 * Tb n p := by
    have := (gL_meets n p 8).1 (by decide)
    rw [show (stL caV gE).getD 8 AE.nb = (214, 1, 11, 1) by decide] at this; simpa using this
  have g9 : (gL n p (wJ4 n p) (eJ4 n p)).getD 9 0 ≤ 100 * Tb n p := by
    have := (gL_meets n p 9).1 (by decide)
    rw [show (stL caV gE).getD 9 AE.nb = (100, 1, 9, 1) by decide] at this; simpa using this
  have g10 : (gL n p (wJ4 n p) (eJ4 n p)).getD 10 0 ≤ 1712 * Tb n p ^ 3 := by
    have := (gL_meets n p 10).1 (by decide)
    rwa [show (stL caV gE).getD 10 AE.nb = (1712, 3, 527, 3) by decide] at this
  have g11 : (gL n p (wJ4 n p) (eJ4 n p)).getD 11 0 ≤ 13 * Tb n p := by
    have := (gL_meets n p 11).1 (by decide)
    rw [show (stL caV gE).getD 11 AE.nb = (13, 1, 6, 1) by decide] at this; simpa using this
  have h6' : 7 ≤ (gL n p (wJ4 n p) (eJ4 n p)).getD 6 0 := by show 7 ≤ GtC.pF (bF n p); unfold GtC.pF; omega
  have h8' : 7 ≤ (gL n p (wJ4 n p) (eJ4 n p)).getD 8 0 := by show 7 ≤ prec n p; unfold prec; omega
  set g := gL n p (wJ4 n p) (eJ4 n p) with hg
  simp only [shC, cost_bind, cost_pure]
  have c1 := powLC_cost n p (m := g.getD 4 0) (by omega)
  have c2 := powLC_cost n p (m := g.getD 5 0) (by omega)
  have c3 := powLC_cost n p (m := g.getD 3 0) (by omega)
  have hZ1 : 1 ≤ Z0 n p := by have := Z0_ge n p; omega
  have hKA : 20000 * Tb n p ≤ KA * Tb n p ^ 4 := by
    have : Tb n p ≤ Tb n p ^ 4 := Nat.le_self_pow (by norm_num) _
    unfold KA; omega
  have c4 : (rootsC (g.getD 6 0) (g.getD 7 0)).cost ≤ 102 * Tb n p * (2000 * Tb n p * opA n p) := by
    refine (rootsC_cost_le h6' hZ1 (lin_lt_Z0 n p (by omega))).trans ?_
    have hcHA : cHA (g.getD 6 0) ≤ 2 * opA n p := cHA_le n p (by omega)
    have hcB : cB (2 * g.getD 6 0 + 5) ≤ opA n p := (cB_mono (by omega)).trans hc
    calc g.getD 7 0 * ((g.getD 7 0 + 3) * cHA (g.getD 6 0) + 2 * ((g.getD 6 0 + 2) * cB (2 * g.getD 6 0 + 5)) +
          cb n p) ≤ (102 * Tb n p) * ((102 * Tb n p + 3) * (2 * opA n p) + 2 * ((216 * Tb n p + 2) * opA n p) +
            opA n p) := by gcongr
      _ ≤ 102 * Tb n p * (2000 * Tb n p * opA n p) := by
          apply Nat.mul_le_mul_left
          have e : (102 * Tb n p + 3) * (2 * opA n p) + 2 * ((216 * Tb n p + 2) * opA n p) + opA n p =
              (636 * Tb n p + 11) * opA n p := by ring
          rw [e]; exact Nat.mul_le_mul_right _ (by omega)
  have c5 : (rootsC (g.getD 8 0) (g.getD 9 0)).cost ≤ 100 * Tb n p * (2000 * Tb n p * opA n p) := by
    refine (rootsC_cost_le h8' hZ1 (lin_lt_Z0 n p (by omega))).trans ?_
    have hcHA : cHA (g.getD 8 0) ≤ 2 * opA n p := cHA_le n p (by omega)
    have hcB : cB (2 * g.getD 8 0 + 5) ≤ opA n p := (cB_mono (by omega)).trans hc
    calc g.getD 9 0 * ((g.getD 9 0 + 3) * cHA (g.getD 8 0) + 2 * ((g.getD 8 0 + 2) * cB (2 * g.getD 8 0 + 5)) +
          cb n p) ≤ (100 * Tb n p) * ((100 * Tb n p + 3) * (2 * opA n p) + 2 * ((214 * Tb n p + 2) * opA n p) +
            opA n p) := by gcongr
      _ ≤ 100 * Tb n p * (2000 * Tb n p * opA n p) := by
          apply Nat.mul_le_mul_left
          have e : (100 * Tb n p + 3) * (2 * opA n p) + 2 * ((214 * Tb n p + 2) * opA n p) + opA n p =
              (628 * Tb n p + 11) * opA n p := by ring
          rw [e]; exact Nat.mul_le_mul_right _ (by omega)
  have htR : 2 ^ g.getD 10 0 + g.getD 11 0 < 2 ^ Z0 n p := by
    have h1 : 2 ^ g.getD 10 0 ≤ 2 ^ (Z0 n p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : g.getD 11 0 < 2 ^ (Z0 n p - 1) := lt_of_le_of_lt (by omega : g.getD 11 0 ≤ 13 * Tb n p)
      (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h3 : 2 ^ Z0 n p = 2 * 2 ^ (Z0 n p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have c6 := mgLC_cost n p (t := g.getD 10 0) (L := g.getD 11 0) (by omega) htR
  -- the sum
  have hA := Nat.zero_le (opA n p)
  have e1 : g.getD 4 0 * (2 * cb n p) ≤ 850 * (Tb n p * opA n p) := by
    calc g.getD 4 0 * (2 * cb n p) ≤ (425 * Tb n p) * (2 * opA n p) := by gcongr
      _ = 850 * (Tb n p * opA n p) := by ring
  have e2 : g.getD 5 0 * (2 * cb n p) ≤ 850 * (Tb n p * opA n p) := by
    calc g.getD 5 0 * (2 * cb n p) ≤ (425 * Tb n p) * (2 * opA n p) := by gcongr
      _ = 850 * (Tb n p * opA n p) := by ring
  have e3 : g.getD 3 0 * (2 * cb n p) ≤ 20 * (Tb n p ^ 3 * opA n p) := by
    calc g.getD 3 0 * (2 * cb n p) ≤ (10 * Tb n p ^ 3) * (2 * opA n p) := by gcongr
      _ = 20 * (Tb n p ^ 3 * opA n p) := by ring
  have e6 : g.getD 10 0 * cb n p + g.getD 11 0 * (3 * cb n p + cb n p) ≤
      1712 * (Tb n p ^ 3 * opA n p) + 52 * (Tb n p * opA n p) := by
    have h1 : g.getD 10 0 * cb n p ≤ (1712 * Tb n p ^ 3) * opA n p := Nat.mul_le_mul g10 hc
    have h2 : g.getD 11 0 * (3 * cb n p + cb n p) ≤ (13 * Tb n p) * (4 * opA n p) :=
      Nat.mul_le_mul g11 (by omega)
    have h3 : (1712 * Tb n p ^ 3) * opA n p = 1712 * (Tb n p ^ 3 * opA n p) := by ring
    have h4 : (13 * Tb n p) * (4 * opA n p) = 52 * (Tb n p * opA n p) := by ring
    omega
  have e45 : 102 * Tb n p * (2000 * Tb n p * opA n p) + 100 * Tb n p * (2000 * Tb n p * opA n p) ≤
      404000 * (Tb n p ^ 3 * opA n p) := by
    have h1 : 102 * Tb n p * (2000 * Tb n p * opA n p) + 100 * Tb n p * (2000 * Tb n p * opA n p) =
        404000 * (Tb n p ^ 2 * opA n p) := by ring
    have h2 : Tb n p ^ 2 * opA n p ≤ Tb n p ^ 3 * opA n p :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
    omega
  have eT : Tb n p * opA n p ≤ Tb n p ^ 3 * opA n p := Nat.mul_le_mul_right _ hTT
  have hc1 : (powLC (g.getD 4 0)).cost ≤ g.getD 4 0 * (2 * cb n p) := c1
  omega

/-! ### Stage 7 -/

/-- The arithmetic of the sum of the costs of one level. -/
private theorem lvd_arith {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 c7 d1 d2 d3 d4 c8 A X : ℕ}
    (h1 : a1 ≤ 662 * A) (h2 : a2 ≤ 5708 * A) (h3 : a3 ≤ 931 * A) (h4 : a4 ≤ 7164 * A) (h5 : a5 ≤ 992 * A)
    (h6 : a6 ≤ 147 * A) (h7 : a7 ≤ 1056 * A) (h8 : a8 ≤ 1243 * A) (h9 : a9 ≤ 199 * A) (h10 : a10 ≤ 312 * A)
    (hb1 : b1 ≤ 3 * X) (hb2 : b2 ≤ X) (hb3 : b3 ≤ 3 * X) (hb45 : b4 + b5 ≤ 2 * X) (hb6 : b6 ≤ 8 * X)
    (hc1 : c1 ≤ 38 * X) (hc2 : c2 ≤ 183 * X) (hc3 : c3 ≤ 183 * X) (hc4 : c4 ≤ X) (hc5 : c5 ≤ 38 * X)
    (hc6 : c6 ≤ 168 * X) (hc7 : c7 ≤ 168 * X) (hd : d1 + d2 + d3 + d4 ≤ 4 * X) (hc8 : c8 ≤ X) (hA : A ≤ X) :
    a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + (b1 + (b2 + (b3 + (b4 + (b5 + (b6 + (c1 + (c2 +
      (c3 + (c4 + (c5 + (c6 + (c7 + (d1 + (d2 + (d3 + (d4 + (c8 + 0))))))))))))))))))))))))))) ≤ 2 ^ 15 * X := by
  have hA' : 18414 * A ≤ 18414 * X := Nat.mul_le_mul_left _ hA
  rw [show (2 : ℕ) ^ 15 = 32768 by norm_num]
  linarith

set_option maxHeartbeats 4000000 in
theorem lvdC_cost {i : ℕ} (hi : i < J n) :
    (lvdC (aV n p (wJ4 n p) (eJ4 n p) i) (shV n p (wJ4 n p))).cost ≤ 2 ^ 15 * (2 ^ n * Tb n p ^ 2 * opA n p) := by
  simp only [lvdC, cost_bind, cost_pure, evalLC_val, fqE_val, rowE_val, selE_val, colE_val, selCE_val, chE_val,
    fpE_val, slE_val, zFE_val, zCE_val, mapC_val0, mulN_val, addN_val, subN_val, mpowC_val,
    rootQC_val, subI_val, mulI_val, List.map_map, Function.comp_def, zFL, zCL, List.getD_cons_succ,
    List.getD_cons_zero, mulN_cost, addN_cost, subN_cost, subI_cost, mulI_cost]
  obtain ⟨hn, hJ, hL, -⟩ := Tb_facts n p
  have hT := Tb_ge n p
  have hZ := Z0_ge n p
  have hc := cb_le_opA n p
  have hTc := T_cube_ge n p
  have hZT : 2000 * Tb n p ^ 3 ≤ Z0 n p := by
    show _ ≤ Tb n p ^ 4
    rw [pow_succ]; nlinarith
  have hA := atomsV n p (show i ≤ J n by omega)
  -- the expressions
  have f1 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) i) fqE).cost ≤ 662 * opA n p := by
    have := aeLC_le n p hA fqE_wf fqE_mx; rwa [show opsL fqE = 662 by decide] at this
  have f2 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) i) rowE).cost ≤ 5708 * opA n p := by
    have := aeLC_le n p hA rowE_wf rowE_mx; rwa [show opsL rowE = 5708 by decide] at this
  have f3 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) i) selE).cost ≤ 931 * opA n p := by
    have := aeLC_le n p hA selE_wf selE_mx; rwa [show opsL selE = 931 by decide] at this
  have f4 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) i) colE).cost ≤ 7164 * opA n p := by
    have := aeLC_le n p hA colE_wf colE_mx; rwa [show opsL colE = 7164 by decide] at this
  have f5 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) i) selCE).cost ≤ 992 * opA n p := by
    have := aeLC_le n p hA selCE_wf selCE_mx; rwa [show opsL selCE = 992 by decide] at this
  have f6 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) i) chE).cost ≤ 147 * opA n p := by
    have := aeLC_le n p hA chE_wf chE_mx; rwa [show opsL chE = 147 by decide] at this
  have f7 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) i) fpE).cost ≤ 1056 * opA n p := by
    have := aeLC_le n p hA fpE_wf fpE_mx; rwa [show opsL fpE = 1056 by decide] at this
  have f8 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) i) slE).cost ≤ 1243 * opA n p := by
    have := aeLC_le n p hA slE_wf slE_mx; rwa [show opsL slE = 1243 by decide] at this
  have f9 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) i) zFE).cost ≤ 199 * opA n p := by
    have := aeLC_le n p hA zFE_wf zFE_mx; rwa [show opsL zFE = 199 by decide] at this
  have f10 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) i) zCE).cost ≤ 312 * opA n p := by
    have := aeLC_le n p hA zCE_wf zCE_mx; rwa [show opsL zCE = 312 by decide] at this
  -- the numbers
  have hs : s n (i + 1) ≤ 2 ^ n := s_le_top n _
  have hP2 : P n p ≤ 2 * (2 ^ n + L n p) := (Nat.find_spec (prime_exists n p)).2.1
  have hP3 := three_le_P n p
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hNT := NT_le n p
  have hsZ : s n (i + 1) < 2 ^ Z0 n p := lt_Z0 n p (by
    have := hNT; have : 2 ^ n ≤ 6 * (2 ^ n * Tb n p) := by nlinarith
    exact le_trans (by omega) (le_trans hNT (Nat.pow_le_pow_right (by norm_num) (by omega))))
  have hPZ : P n p * (2 ^ n + Tb n p) < 2 ^ Z0 n p := by
    have h1 : P n p ≤ 6 * (2 ^ n * Tb n p) := by nlinarith
    have h2 : 2 ^ n + Tb n p ≤ 6 * (2 ^ n * Tb n p) := by nlinarith
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (sq_lt_Z0 n p hNT)
  have hPZ' : P n p < 2 ^ Z0 n p := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hPZ
  have hNTZ : 2 ^ n * Tb n p < 2 ^ Z0 n p :=
    lt_Z0 n p (le_trans (by omega) (le_trans hNT (Nat.pow_le_pow_right (by norm_num) (by omega))))
  have hLZ : L n p < 2 ^ Z0 n p := T_lt_Z0' n p (by omega)
  have hbig : 256 < 2 ^ Z0 n p := lt_Z0 n p (le_trans (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (show 8 ≤ 5 * Tb n p by omega)))
  -- the tables
  have t1 : (mapC (fun a => do
      let x ← addN a 1
      modN x (P n p)) 0 (s n (i + 1))).cost ≤ s n (i + 1) * (2 * cb n p + cb n p) :=
    mapC_cost_le _ (by omega) 0 _ (by omega) (fun a _ ha => by
      simp only [cost_bind, addN_cost, addN_val, modN_cost]
      have h1 : cN a 1 ≤ cb n p := cN_le_cB (by omega) (by omega)
      have h2 : cN (a + 1) (P n p) ≤ cb n p := cN_le_cB (by omega) hPZ'
      omega)
  have t2 : cN (s n (i + 1)) (L n p) ≤ cb n p := cN_le_cB hsZ hLZ
  have hL0 : 0 < L n p := by unfold L; omega
  have t3 : (mapC (fun j => do
      let q ← divN j (L n p)
      let r ← modN j (L n p)
      let a ← addN q 1
      let e ← addN r 1
      mpowC a (P n p) e) 0 (s n (i + 1) * L n p)).cost ≤
      s n (i + 1) * L n p * ((2 * L n p + 5) * cb n p + cb n p) := by
    have hsL : s n (i + 1) * L n p ≤ 2 ^ n * Tb n p := Nat.mul_le_mul hs (by omega)
    refine mapC_cost_le _ (by omega) 0 _ (lt_of_le_of_lt (by omega) (lt_of_le_of_lt hsL hNTZ)) (fun j _ hj => ?_)
    simp only [cost_bind, divN_cost, divN_val, modN_cost, modN_val, addN_cost, addN_val]
    have hjL : j / L n p < s n (i + 1) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hjZ : j < 2 ^ Z0 n p := lt_of_lt_of_le (by omega : j < s n (i + 1) * L n p) (le_trans hsL hNTZ.le)
    have hm : j % L n p < L n p := Nat.mod_lt _ hL0
    have h1 : cN j (L n p) ≤ cb n p := cN_le_cB hjZ hLZ
    have h3 : cN (j / L n p) 1 ≤ cb n p := cN_le_cB (by omega) (by omega)
    have h4 : cN (j % L n p) 1 ≤ cb n p := cN_le_cB (by omega) (by omega)
    have h5 : (mpowC (j / L n p + 1) (P n p) (j % L n p + 1)).cost ≤ (2 * (j % L n p + 1) + 1) * cb n p :=
      mpowC_cost_le (by omega) (by omega) (by omega) hPZ'
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hPZ) _
    have h6 : (2 * (j % L n p + 1) + 1) * cb n p ≤ (2 * L n p + 1) * cb n p := Nat.mul_le_mul_right _ (by omega)
    have e : (2 * L n p + 5) * cb n p = (2 * L n p + 1) * cb n p + 4 * cb n p := by ring
    omega
  have t4 : cN (L n p) 1 + cN (P n p) 2 ≤ 2 * cb n p := by
    have h1 : cN (L n p) 1 ≤ cb n p := cN_le_cB hLZ (by omega)
    have h2 : cN (P n p) 2 ≤ cb n p := cN_le_cB hPZ' (by omega)
    omega
  have t5 : (mapC (fun j => mpowC j (P n p) (P n p - 2)) 0 (L n p + 1)).cost ≤
      (L n p + 1) * ((2 * (P n p - 2) + 1) * cb n p + cb n p) :=
    mapC_cost_le _ (by omega) 0 _ (T_lt_Z0' n p (by omega)) (fun j _ hj =>
      mpowC_cost_le (by omega) (by omega) (by omega) hPZ'
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hPZ) _)
  -- the roots
  have hKA : 20000 * Tb n p ≤ KA * Tb n p ^ 4 := by
    have : Tb n p ≤ Tb n p ^ 4 := Nat.le_self_pow (by norm_num) _
    unfold KA; omega
  have hiJ : i ≤ J n := by omega
  have hbph : (trF n p (wJ4 n p) (eJ4 n p) i).bph ≤ 181 * Tb n p := by
    have := (zFL_meets n p hiJ 0).1 (by decide)
    rw [show (stL caV zFE).getD 0 AE.nb = (181, 1, 24, 1) by decide] at this; simpa [zFL] using this
  have hK : (trF n p (wJ4 n p) (eJ4 n p) i).K ≤ 19 * Tb n p := by
    have := (zFL_meets n p hiJ 1).1 (by decide)
    rw [show (stL caV zFE).getD 1 AE.nb = (19, 1, 19, 1) by decide] at this; simpa [zFL] using this
  have hbZ : (cP n p (wJ4 n p) i).bZ ≤ 166 * Tb n p := by
    have := (zCL_meets n p hiJ 6).1 (by decide)
    rw [show (stL caV zCE).getD 6 AE.nb = (166, 1, 24, 1) by decide] at this; simpa [zCL] using this
  have hCK : (cP n p (wJ4 n p) i).K ≤ 19 * Tb n p := by
    have := (zCL_meets n p hiJ 7).1 (by decide)
    rw [show (stL caV zCE).getD 7 AE.nb = (19, 1, 19, 1) by decide] at this; simpa [zCL] using this
  have hk : (cP n p (wJ4 n p) i).k < 2 ^ Z0 n p := by
    have := (zCL_meets n p hiJ 2).2 (by decide)
    rw [show (stL caV zCE).getD 2 AE.nb = (0, 1000, 3, 1) by decide] at this
    simp only [zCL, List.getD_cons_succ, List.getD_cons_zero, pow_one] at this
    exact lt_Z0 n p (this.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hd : (cP n p (wJ4 n p) i).d < 2 ^ Z0 n p := by
    have := (zCL_meets n p hiJ 3).2 (by decide)
    rw [show (stL caV zCE).getD 3 AE.nb = (0, 1000, 4, 1) by decide] at this
    simp only [zCL, List.getD_cons_succ, List.getD_cons_zero, pow_one] at this
    exact lt_Z0 n p (this.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hD : 2 * (cP n p (wJ4 n p) i).D < 2 ^ Z0 n p := by
    have := (zCL_meets n p hiJ 4).2 (by decide)
    rw [show (stL caV zCE).getD 4 AE.nb = (0, 1001, 10, 1) by decide] at this
    simp only [zCL, List.getD_cons_succ, List.getD_cons_zero, pow_one] at this
    have h1 : 2 * (cP n p (wJ4 n p) i).D ≤ 2 ^ (10 * Tb n p + 1) := by rw [pow_succ]; omega
    refine lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) ?_)
    have : Tb n p ≤ Tb n p ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have hb7 : 7 ≤ (trF n p (wJ4 n p) (eJ4 n p) i).bph := by
    show 7 ≤ phaseBits _ _ _; unfold phaseBits; omega
  have hz7 : 7 ≤ (cP n p (wJ4 n p) i).bZ := by show 7 ≤ bZ n p; unfold bZ; omega
  have r1 : (rootQC (trF n p (wJ4 n p) (eJ4 n p) i).bph (trF n p (wJ4 n p) (eJ4 n p) i).K).cost ≤
      19 * Tb n p * (2 * opA n p) :=
    (rootQC_cost hb7 _).trans (Nat.mul_le_mul hK (cHA_le n p (by omega)))
  have r5 : (rootQC (cP n p (wJ4 n p) i).bZ (cP n p (wJ4 n p) i).K).cost ≤ 19 * Tb n p * (2 * opA n p) :=
    (rootQC_cost hz7 _).trans (Nat.mul_le_mul hCK (cHA_le n p (by omega)))
  have hcBb : cB (2 * (trF n p (wJ4 n p) (eJ4 n p) i).bph + 5) ≤ cb n p := cB_mono (by omega)
  have hcBz : cB (2 * (cP n p (wJ4 n p) i).bZ + 5) ≤ cb n p := cB_mono (by omega)
  obtain ⟨s1, s2⟩ := rootQ_sz hb7 (trF n p (wJ4 n p) (eJ4 n p) i).K
  obtain ⟨s3, s4⟩ := rootQ_sz hz7 (cP n p (wJ4 n p) i).K
  have r2 := numQC_cost_le (rootQ_den _ _).1 s1
  have r3 := numQC_cost_le (rootQ_den _ _).2 s2
  have r6 := numQC_cost_le (rootQ_den _ _).1 s3
  have r7 := numQC_cost_le (rootQ_den _ _).2 s4
  have hr2 : ((trF n p (wJ4 n p) (eJ4 n p) i).bph + 2) * cB (2 * (trF n p (wJ4 n p) (eJ4 n p) i).bph + 5) ≤
      (181 * Tb n p + 2) * cb n p := Nat.mul_le_mul (by omega) hcBb
  have hr6 : ((cP n p (wJ4 n p) i).bZ + 2) * cB (2 * (cP n p (wJ4 n p) i).bZ + 5) ≤ (166 * Tb n p + 2) * cb n p :=
    Nat.mul_le_mul (by omega) hcBz
  have r4 : cI (numQC (trF n p (wJ4 n p) (eJ4 n p) i).bph (rootQ (trF n p (wJ4 n p) (eJ4 n p) i).bph
      (trF n p (wJ4 n p) (eJ4 n p) i).K).re).val ((2 ^ (trF n p (wJ4 n p) (eJ4 n p) i).bph : ℕ) : ℤ) ≤
      cb n p := by
    rw [numQC_val (rootQ_den _ _).1]
    have h1 : (AngC.rre (trF n p (wJ4 n p) (eJ4 n p) i).bph (trF n p (wJ4 n p) (eJ4 n p) i).K).natAbs ≤
        2 ^ ((trF n p (wJ4 n p) (eJ4 n p) i).bph + 1) := AngC.rre_bd _ hb7
    have h2 : 2 ^ ((trF n p (wJ4 n p) (eJ4 n p) i).bph + 1) < 2 ^ Z0 n p :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (trF n p (wJ4 n p) (eJ4 n p) i).bph < 2 ^ Z0 n p :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) h2
    exact cI_le_cB (lt_of_le_of_lt h1 h2) (by rw [Int.natAbs_natCast]; exact h3)
  have r8 : cI (numQC (cP n p (wJ4 n p) i).bZ (rootQ (cP n p (wJ4 n p) i).bZ (cP n p (wJ4 n p) i).K).re).val
      ((2 ^ (cP n p (wJ4 n p) i).bZ : ℕ) : ℤ) ≤ cb n p := by
    rw [numQC_val (rootQ_den _ _).1]
    have h1 : (AngC.rre (cP n p (wJ4 n p) i).bZ (cP n p (wJ4 n p) i).K).natAbs ≤
        2 ^ ((cP n p (wJ4 n p) i).bZ + 1) := AngC.rre_bd _ hz7
    have h2 : 2 ^ ((cP n p (wJ4 n p) i).bZ + 1) < 2 ^ Z0 n p := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (cP n p (wJ4 n p) i).bZ < 2 ^ Z0 n p :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) h2
    exact cI_le_cB (lt_of_le_of_lt h1 h2) (by rw [Int.natAbs_natCast]; exact h3)
  have r9 : cI (↑(cP n p (wJ4 n p) i).k) 1 + cI (↑(cP n p (wJ4 n p) i).d) 1 + cI 2 ↑(cP n p (wJ4 n p) i).D +
      cI (2 * ↑(cP n p (wJ4 n p) i).D) 1 ≤ 4 * cb n p := by
    have h9 : (9 : ℕ) ≤ 2 ^ Z0 n p := by
      have := Z0_ge n p
      calc (9 : ℕ) ≤ Z0 n p := this
        _ ≤ 2 ^ Z0 n p := (Nat.lt_two_pow_self).le
    have h1 : cI (↑(cP n p (wJ4 n p) i).k) 1 ≤ cb n p :=
      cI_le_cB (by rw [Int.natAbs_natCast]; exact hk) (by simp only [Int.natAbs_one]; omega)
    have h2 : cI (↑(cP n p (wJ4 n p) i).d) 1 ≤ cb n p :=
      cI_le_cB (by rw [Int.natAbs_natCast]; exact hd) (by simp only [Int.natAbs_one]; omega)
    have h3 : cI 2 ↑(cP n p (wJ4 n p) i).D ≤ cb n p :=
      cI_le_cB (by show 2 < 2 ^ Z0 n p; omega) (by rw [Int.natAbs_natCast]; omega)
    have h4 : cI (2 * ↑(cP n p (wJ4 n p) i).D) 1 ≤ cb n p := by
      have : (2 * ((cP n p (wJ4 n p) i).D : ℤ)).natAbs = 2 * (cP n p (wJ4 n p) i).D := by omega
      exact cI_le_cB (by rw [this]; exact hD) (by simp only [Int.natAbs_one]; omega)
    omega
  -- the sum
  set X := 2 ^ n * Tb n p ^ 2 * opA n p with hX
  have hX1 : opA n p ≤ X := by
    have : 1 ≤ 2 ^ n * Tb n p ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc opA n p = 1 * opA n p := (one_mul _).symm
      _ ≤ X := Nat.mul_le_mul_right _ this
  have hXT : Tb n p * opA n p ≤ X := by
    have : Tb n p ≤ 2 ^ n * Tb n p ^ 2 := by
      calc Tb n p ≤ Tb n p ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ 2 ^ n * Tb n p ^ 2 := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos n)
    exact Nat.mul_le_mul_right _ this
  have e1 : s n (i + 1) * (2 * cb n p + cb n p) ≤ 3 * X := by
    have h1 : s n (i + 1) * (2 * cb n p + cb n p) ≤ 2 ^ n * (3 * opA n p) := Nat.mul_le_mul hs (by omega)
    have h2 : 2 ^ n * opA n p ≤ X := by
      calc 2 ^ n * opA n p = 2 ^ n * 1 * opA n p := by ring
        _ ≤ X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega)))
    calc s n (i + 1) * (2 * cb n p + cb n p) ≤ 2 ^ n * (3 * opA n p) := h1
      _ = 3 * (2 ^ n * opA n p) := by ring
      _ ≤ 3 * X := Nat.mul_le_mul_left _ h2
  have e3 : s n (i + 1) * L n p * ((2 * L n p + 5) * cb n p + cb n p) ≤ 3 * X := by
    have h1 : s n (i + 1) * L n p ≤ 2 ^ n * Tb n p := Nat.mul_le_mul hs (by omega)
    have h2 : (2 * L n p + 5) * cb n p + cb n p ≤ 3 * Tb n p * opA n p := by
      have : (2 * L n p + 5) * cb n p + cb n p = (2 * L n p + 6) * cb n p := by ring
      rw [this]; exact Nat.mul_le_mul (by omega) hc
    calc s n (i + 1) * L n p * ((2 * L n p + 5) * cb n p + cb n p) ≤ (2 ^ n * Tb n p) * (3 * Tb n p * opA n p) :=
          Nat.mul_le_mul h1 h2
      _ = 3 * X := by rw [hX]; ring
  have e5 : (L n p + 1) * ((2 * (P n p - 2) + 1) * cb n p + cb n p) ≤ 8 * X := by
    have h1 : (2 * (P n p - 2) + 1) * cb n p + cb n p ≤ (4 * 2 ^ n + 4 * Tb n p) * opA n p := by
      have : (2 * (P n p - 2) + 1) * cb n p + cb n p = (2 * (P n p - 2) + 2) * cb n p := by ring
      rw [this]; exact Nat.mul_le_mul (by omega) hc
    calc (L n p + 1) * ((2 * (P n p - 2) + 1) * cb n p + cb n p) ≤ Tb n p * ((4 * 2 ^ n + 4 * Tb n p) * opA n p) :=
          Nat.mul_le_mul hL h1
      _ = 4 * (2 ^ n * Tb n p * opA n p) + 4 * (Tb n p ^ 2 * opA n p) := by ring
      _ ≤ 8 * X := by
          have h2 : 2 ^ n * Tb n p * opA n p ≤ X := by
            rw [hX]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _))
          have h3 : Tb n p ^ 2 * opA n p ≤ X := by
            rw [hX]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos n))
          omega
  have er : 19 * Tb n p * (2 * opA n p) = 38 * (Tb n p * opA n p) := by ring
  have er2 : (181 * Tb n p + 2) * cb n p ≤ 183 * (Tb n p * opA n p) := by
    calc (181 * Tb n p + 2) * cb n p ≤ (183 * Tb n p) * opA n p := Nat.mul_le_mul (by omega) hc
      _ = 183 * (Tb n p * opA n p) := by ring
  have er6 : (166 * Tb n p + 2) * cb n p ≤ 168 * (Tb n p * opA n p) := by
    calc (166 * Tb n p + 2) * cb n p ≤ (168 * Tb n p) * opA n p := Nat.mul_le_mul (by omega) hc
      _ = 168 * (Tb n p * opA n p) := by ring
  have hcX : cb n p ≤ X := hc.trans hX1
  have hTX : 38 * (Tb n p * opA n p) ≤ 38 * X := Nat.mul_le_mul_left 38 hXT
  exact lvd_arith f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 (t1.trans e1) (t2.trans hcX) (t3.trans e3)
    (t4.trans (Nat.mul_le_mul_left 2 hcX)) (t5.trans e5) (r1.trans ((le_of_eq er).trans hTX))
    (r2.trans (hr2.trans (er2.trans (Nat.mul_le_mul_left 183 hXT))))
    (r3.trans (hr2.trans (er2.trans (Nat.mul_le_mul_left 183 hXT)))) (r4.trans hcX) (r5.trans ((le_of_eq er).trans hTX))
    (r6.trans (hr6.trans (er6.trans (Nat.mul_le_mul_left 168 hXT))))
    (r7.trans (hr6.trans (er6.trans (Nat.mul_le_mul_left 168 hXT))))
    (r9.trans (Nat.mul_le_mul_left 4 hcX)) (r8.trans hcX) hX1

/-! ### The total -/

/-- The arithmetic of the total. -/
private theorem pd_arith {b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 TA A Q T3A NT3A E Y : ℕ}
    (h1 : b1 ≤ 11 * TA) (h2 : b2 ≤ 8 * A + 72 * Q) (h3 : b3 ≤ 340 * TA) (h4 : b4 ≤ 2100 * TA + 1800 * E)
    (h5 : b5 ≤ 650 * TA) (h6 : b6 ≤ 735 * A) (h7 : b7 ≤ 2 ^ 20 * T3A) (h8 : b8 ≤ 2 ^ 15 * NT3A + TA)
    (h9 : b9 ≤ 2434 * TA) (h10 : b10 ≤ 449 * A) (h11 : b11 ≤ 292 * A) (h12 : b12 ≤ 4404 * A) (h13 : b13 ≤ 994 * A)
    (hTA : TA ≤ 2 ^ 51 * Y) (hA : A ≤ 2 ^ 51 * Y) (hQ : Q ≤ 2 ^ 51 * Y) (hT3 : T3A ≤ 2 ^ 51 * Y)
    (hNT3 : NT3A ≤ 2 ^ 51 * Y) (hE : E ≤ 2 ^ 81 * Y) :
    b1 + (b2 + (b3 + (b4 + (b5 + (b6 + (b7 + (b8 + (b9 + (b10 + (b11 + (b12 + (b13 + 0)))))))))))) ≤
      2 ^ 100 * Y := by
  norm_num at *
  linarith

/-- **The cost of the data**: `(pdC n p).cost ≤ 2^100 N² T^15`. -/
theorem pdC_cost_le : (pdC n p).cost ≤ 2 ^ 100 * ((2 ^ n) ^ 2 * Tb n p ^ 15) := by
  have h5 := st5C_val n p (wJ4 n p) (eJ4 n p)
  simp only [pdC, cost_bind, cost_pure, st1C_val, st2C_val, st3C_val, st4C_val, h5]
  have hav := fun i (hi : i < J n ∨ i = 0) => aVo_eq n p (wJ4 n p) (eJ4 n p) hi
  rw [hav 0 (Or.inr rfl)]
  simp only [evalLC_val, gE_val, shC_val]
  obtain ⟨-, hJ, -⟩ := Tb_facts n p
  have hT := Tb_ge n p
  have hZ := Z0_ge n p
  have hcA := cb_le_opA n p
  have hJT : J n ≤ Tb n p := by omega
  have hA0 := atomsV n p (Nat.zero_le (J n))
  -- the stages
  have d1 : (st1C n).cost ≤ 11 * (Tb n p * opA n p) :=
    (st1C_cost n p).trans (Nat.mul_le_mul_left 11 (Nat.mul_le_mul_left _ hcA))
  have d2 : (st2C n p (J n)).cost ≤ 8 * opA n p + 72 * ((2 ^ n) ^ 2 * Tb n p ^ 2 * opA n p) := by
    have h := st2C_cost n p
    have h' : 72 * ((2 ^ n) ^ 2 * Tb n p ^ 2) * cb n p ≤ 72 * ((2 ^ n) ^ 2 * Tb n p ^ 2 * opA n p) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 72 (Nat.mul_le_mul_left _ hcA)
    omega
  have d6 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) 0) gE).cost ≤ 735 * opA n p := by
    have := aeLC_le n p hA0 gE_wf gE_mx; rwa [show opsL gE = 735 by decide] at this
  have d10 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) 0) decE).cost ≤ 449 * opA n p := by
    have := aeLC_le n p hA0 decE_wf decE_mx; rwa [show opsL decE = 449 by decide] at this
  have d11 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) 0) outE).cost ≤ 292 * opA n p := by
    have := aeLC_le n p hA0 outE_wf outE_mx; rwa [show opsL outE = 292 by decide] at this
  have d12 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) 0) termE).cost ≤ 4404 * opA n p := by
    have := aeLC_le n p hA0 termE_wf termE_mx; rwa [show opsL termE = 4404 by decide] at this
  have d13 : (evalLC (aV n p (wJ4 n p) (eJ4 n p) 0) finE).cost ≤ 994 * opA n p := by
    have := aeLC_le n p hA0 finE_wf finE_mx; rwa [show opsL finE = 994 by decide] at this
  -- the loops over the levels
  have hJZ : 0 + J n < 2 ^ Z0 n p := T_lt_Z0' n p (by omega)
  have m8 : ∀ f : ℕ → Cnt LvD, (∀ j, j < J n → (f j).cost ≤ 2 ^ 15 * (2 ^ n * Tb n p ^ 2 * opA n p)) →
      (mapC f 0 (J n)).cost ≤ 2 ^ 15 * (2 ^ n * Tb n p ^ 3 * opA n p) + Tb n p * opA n p := by
    intro f hf
    have h := mapC_cost_le f (c := 2 ^ 15 * (2 ^ n * Tb n p ^ 2 * opA n p)) (Z := Z0 n p) (by omega) 0 (J n) hJZ
      (fun j _ hj => hf j (by omega))
    calc (mapC f 0 (J n)).cost ≤ J n * (2 ^ 15 * (2 ^ n * Tb n p ^ 2 * opA n p) + cB (Z0 n p)) := h
      _ ≤ Tb n p * (2 ^ 15 * (2 ^ n * Tb n p ^ 2 * opA n p) + opA n p) :=
          Nat.mul_le_mul hJT (Nat.add_le_add_left hcA _)
      _ = 2 ^ 15 * (2 ^ n * Tb n p ^ 3 * opA n p) + Tb n p * opA n p := by ring
  have m9 : ∀ f : ℕ → Cnt (List ℕ), (∀ j, j < J n → (f j).cost ≤ 2433 * opA n p) →
      (mapC f 0 (J n)).cost ≤ 2434 * (Tb n p * opA n p) := by
    intro f hf
    have h := mapC_cost_le f (c := 2433 * opA n p) (Z := Z0 n p) (by omega) 0 (J n) hJZ
      (fun j _ hj => hf j (by omega))
    calc (mapC f 0 (J n)).cost ≤ J n * (2433 * opA n p + cB (Z0 n p)) := h
      _ ≤ Tb n p * (2433 * opA n p + opA n p) := Nat.mul_le_mul hJT (Nat.add_le_add_left hcA _)
      _ = 2434 * (Tb n p * opA n p) := by ring
  -- the units
  have hY1 : Tb n p ^ 15 ≤ (2 ^ n) ^ 2 * Tb n p ^ 15 := Nat.le_mul_of_pos_left _ (by positivity)
  have hTk : ∀ k, k ≤ 15 → Tb n p ^ k ≤ Tb n p ^ 15 := fun k hk => Nat.pow_le_pow_right (by omega) hk
  have hoA := opA_le n p
  have hA : opA n p ≤ 2 ^ 51 * ((2 ^ n) ^ 2 * Tb n p ^ 15) :=
    hoA.trans (Nat.mul_le_mul_left _ ((hTk 12 (by norm_num)).trans hY1))
  have hE : opE n p ≤ 2 ^ 81 * ((2 ^ n) ^ 2 * Tb n p ^ 15) :=
    (opE_le n p).trans (Nat.mul_le_mul_left _ ((hTk 12 (by norm_num)).trans hY1))
  have hTA : Tb n p * opA n p ≤ 2 ^ 51 * ((2 ^ n) ^ 2 * Tb n p ^ 15) :=
    calc Tb n p * opA n p ≤ Tb n p * (2 ^ 51 * Tb n p ^ 12) := Nat.mul_le_mul_left _ hoA
      _ = 2 ^ 51 * Tb n p ^ 13 := by ring
      _ ≤ 2 ^ 51 * ((2 ^ n) ^ 2 * Tb n p ^ 15) := Nat.mul_le_mul_left _ ((hTk 13 (by norm_num)).trans hY1)
  have hQ : (2 ^ n) ^ 2 * Tb n p ^ 2 * opA n p ≤ 2 ^ 51 * ((2 ^ n) ^ 2 * Tb n p ^ 15) :=
    calc (2 ^ n) ^ 2 * Tb n p ^ 2 * opA n p ≤ (2 ^ n) ^ 2 * Tb n p ^ 2 * (2 ^ 51 * Tb n p ^ 12) :=
          Nat.mul_le_mul_left _ hoA
      _ = 2 ^ 51 * ((2 ^ n) ^ 2 * Tb n p ^ 14) := by ring
      _ ≤ 2 ^ 51 * ((2 ^ n) ^ 2 * Tb n p ^ 15) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hTk 14 (by norm_num)))
  have hT3 : Tb n p ^ 3 * opA n p ≤ 2 ^ 51 * ((2 ^ n) ^ 2 * Tb n p ^ 15) :=
    calc Tb n p ^ 3 * opA n p ≤ Tb n p ^ 3 * (2 ^ 51 * Tb n p ^ 12) := Nat.mul_le_mul_left _ hoA
      _ = 2 ^ 51 * Tb n p ^ 15 := by ring
      _ ≤ 2 ^ 51 * ((2 ^ n) ^ 2 * Tb n p ^ 15) := Nat.mul_le_mul_left _ hY1
  have hNT3 : 2 ^ n * Tb n p ^ 3 * opA n p ≤ 2 ^ 51 * ((2 ^ n) ^ 2 * Tb n p ^ 15) :=
    calc 2 ^ n * Tb n p ^ 3 * opA n p ≤ 2 ^ n * Tb n p ^ 3 * (2 ^ 51 * Tb n p ^ 12) := Nat.mul_le_mul_left _ hoA
      _ = 2 ^ 51 * (2 ^ n * Tb n p ^ 15) := by ring
      _ ≤ 2 ^ 51 * ((2 ^ n) ^ 2 * Tb n p ^ 15) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _))
  refine pd_arith d1 d2 (st3C_cost n p) (st4C_cost n p) (st5C_cost n p) d6 (st6_cost n p)
    (m8 _ fun j hj => ?_) (m9 _ fun j hj => ?_) d10 d11 d12 d13 hTA hA hQ hT3 hNT3 hE
  · show (lvdC _ _).cost ≤ _
    rw [hav j (Or.inl hj)]
    exact lvdC_cost n p hj
  · show (evalLC _ tbE).cost ≤ _
    rw [hav j (Or.inl hj)]
    have := aeLC_le n p (atomsV n p (show j ≤ J n by omega)) tbE_wf tbE_mx
    rwa [show opsL tbE = 2433 by decide] at this

end PrmC

end Gen

end LinearQuerySynthesis
