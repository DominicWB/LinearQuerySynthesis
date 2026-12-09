/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostA2

set_option autoImplicit false

/-!
# The cost of the assembly: the sizes of the four stages

The lengths of the programs of the appended stages (`2³² T²`, `2³² N³ T³`, `2²⁴ N T⁸` entries), the numbers of their
input words, and the bounds of the numbers of their source maps.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

theorem flat_len_le {f : ℕ → Cnt (List XC.XE)} {k c : ℕ} (h : ∀ r < k, (f r).val.length ≤ c) :
    (RT.XP.flatRC f 0 k).val.length ≤ k * c := by
  rw [RT.XP.flatRC_val, List.length_flatten, List.map_map]
  have hs := List.sum_le_length_nsmul ((List.range' 0 k).map (List.length ∘ fun r => (f r).val)) c (by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range'_1] at hr
    exact h r (by omega))
  rwa [List.length_map, List.length_range', smul_eq_mul] at hs

theorem K1_le : K₁ n p ≤ 9 * Tb n p := (GateX.env n p).2.2.2.2.2.1.trans (U_le9 n p)

theorem K1sq_le : 3 * K₁ n p ^ 2 ≤ 243 * Tb n p ^ 2 := by
  have h := Nat.pow_le_pow_left (K1_le n p) 2
  have e : (9 * Tb n p) ^ 2 = 81 * Tb n p ^ 2 := by ring
  omega

theorem pmul {T x y a b c : ℕ} (hx : x ≤ 2 ^ (a * T)) (hy : y ≤ 2 ^ (b * T)) (h : a + b ≤ c) :
    x * y ≤ 2 ^ (c * T) :=
  calc x * y ≤ 2 ^ (a * T) * 2 ^ (b * T) := Nat.mul_le_mul hx hy
    _ = 2 ^ ((a + b) * T) := by rw [← pow_add, Nat.add_mul]
    _ ≤ 2 ^ (c * T) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h)

theorem padd {T x y a b c : ℕ} (hT : 1 ≤ T) (hx : x ≤ 2 ^ (a * T)) (hy : y ≤ 2 ^ (b * T)) (ha : a ≤ c)
    (hb : b ≤ c) : x + y ≤ 2 ^ ((c + 1) * T) := by
  have h1 : x ≤ 2 ^ (c * T) := hx.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ ha))
  have h2 : y ≤ 2 ^ (c * T) := hy.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hb))
  have h3 : 2 ^ (c * T) + 2 ^ (c * T) ≤ 2 ^ ((c + 1) * T) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.add_mul, one_mul]; omega)
  omega

/-! ### The lengths of the programs -/

theorem nl_preTX : GenS.preTX.nl = 1 := by decide
theorem nl_termT : (TermT.termT GenS.msR).nl = 13 := by decide
theorem nl_finTX : GenS.finTX.nl = 1 := by decide
theorem nl_preCX : GenS.preCX.nl = 1 := by decide
theorem nl_colT : ColT.colT.nl = 13 := by decide
theorem nl_selCX : GenS.selCX.nl = 1 := by decide
theorem nl_finCX : GenS.finCX.nl = 1 := by decide
theorem nl_preRX : GenS.preRX.nl = 1 := by decide
theorem nl_levX : GenS.DecT.levX.nl = 30 := by decide
theorem nl_rowT : RowT.rowT.nl = 10 := by decide
theorem nl_selRX : GenS.selRX.nl = 1 := by decide

/-- **The length of the program of the terminal stage.** -/
theorem progT_len_le : (AddrT.progT n p).length ≤ 2 ^ 32 * Tb n p ^ 2 := by
  have hT := Tb_ge n p
  rw [progT_eq n p]
  simp only [GenS.progTC, val_bind, val_pure, RT.XP.evalC_val, PE.evalC_val, List.length_append, List.length_map]
  have h1 := RT.XP.length_eval_le (GenS.envL_tabOK (GenS.prmTP n p) (fun _ i => (shVR n p).pw.getD i 0))
    GenS.preTX Bnd.nil
  have h2 := PE.length_eval_le (GenS.envL_tabOK (GenS.prmTB n p) (tabTC (shVR n p))) (TermT.termT GenS.msR) Bnd.nil
  have h3 := RT.XP.length_eval_le (GenS.envL_tabOK (GenS.prmTP n p) (fun _ i => (shVR n p).pw.getD i 0))
    GenS.finTX Bnd.nil
  have hob : PE.ob (GenS.envL (GenS.prmTB n p) (tabTC (shVR n p))) [] (TermT.termT GenS.msR) =
      GenS.termOpsR (AddrT.T n p) := by rw [GenS.envL_prmTB, GenS.termRT_ob]
  rw [GenS.preTX_ob, nl_preTX] at h1
  rw [hob, nl_termT] at h2
  rw [GenS.finTX_ob, nl_finTX] at h3
  have hK0 : (GenS.envL (GenS.prmTP n p) (fun _ i => (shVR n p).pw.getD i 0)).en 0 = K₁ n p := rfl
  rw [hK0] at h1
  have hK := K1_le n p
  have hK2 := K1sq_le n p
  have hop := termOps_le n p
  have hT2 : Tb n p ≤ Tb n p ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

/-- The length of a block of the column stage. -/
theorem blkC_len_le {i : ℕ} (hi : i < J n) :
    (GenS.blkCC (GenS.prmCP n p (AddrC.WC n p) i) (GenS.prmCB n p (AddrC.WC n p) i)
      (GenS.zprmCB n p (AddrC.WC n p) i) (fun _ i => (shVR n p).pw.getD i 0) (tabTC (shVR n p))).val.length ≤
      2 ^ 31 * ((2 ^ n) ^ 3 * Tb n p ^ 2) := by
  have hT := Tb_ge n p
  simp only [GenS.blkCC, val_bind, val_pure, RT.XP.evalC_val, PE.evalC_val, List.length_append, List.length_map]
  have h1 := RT.XP.length_eval_le (GenS.envL_tabOK (GenS.prmCP n p (AddrC.WC n p) i)
    (fun _ i => (shVR n p).pw.getD i 0)) GenS.preCX Bnd.nil
  have h2 := PE.length_eval_le (GenS.envLZ_tabOK (GenS.prmCB n p (AddrC.WC n p) i)
    (GenS.zprmCB n p (AddrC.WC n p) i) (tabTC (shVR n p))) ColT.colT Bnd.nil
  have h3 := RT.XP.length_eval_le (GenS.envL_tabOK (GenS.prmCP n p (AddrC.WC n p) i)
    (fun _ i => (shVR n p).pw.getD i 0)) GenS.selCX Bnd.nil
  have hob : PE.ob (GenS.envLZ (GenS.prmCB n p (AddrC.WC n p) i) (GenS.zprmCB n p (AddrC.WC n p) i)
      (tabTC (shVR n p))) [] ColT.colT = ColT.colOps (AddrC.cP n p (AddrC.WC n p) i) := by
    rw [GenS.envLZ_prmCB, ColT.colT_ob]
  rw [GenS.preCX_ob, nl_preCX] at h1
  rw [hob, nl_colT] at h2
  rw [GenS.selCX_ob, nl_selCX] at h3
  have hK0 : (GenS.envL (GenS.prmCP n p (AddrC.WC n p) i) (fun _ i => (shVR n p).pw.getD i 0)).en 0 = K₁ n p := rfl
  rw [hK0] at h1
  have hK := K1_le n p
  have hK2 := K1sq_le n p
  have hop := colOps_le n p (AddrC.WC n p) i hi
  have hT2 : Tb n p ≤ Tb n p ^ 2 := Nat.le_self_pow (by norm_num) _
  have hX : Tb n p ^ 2 ≤ (2 ^ n) ^ 3 * Tb n p ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- **The length of the program of the column stage.** -/
theorem progC_len_le : (AddrC.progC n p).length ≤ 2 ^ 32 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by
  have hT := Tb_ge n p
  have hJ := J_le_T n p
  rw [progC_eq n p]
  simp only [GenS.progCC, val_bind, val_pure, List.length_append]
  have h1 := flat_len_le (k := J n) (c := 2 ^ 31 * ((2 ^ n) ^ 3 * Tb n p ^ 2))
    (f := fun i => GenS.blkCC (((List.range (J n)).map (GenS.prmCP n p (AddrC.WC n p))).getD i [])
      (((List.range (J n)).map (GenS.prmCB n p (AddrC.WC n p))).getD i [])
      (((List.range (J n)).map (GenS.zprmCB n p (AddrC.WC n p))).getD i [])
      (fun _ i => (shVR n p).pw.getD i 0) (tabTC (shVR n p))) (fun r hr => by
        rw [getD_map_range _ _ hr, getD_map_range _ _ hr, getD_map_range _ _ hr]
        exact blkC_len_le n p hr)
  have h2 := RT.XP.length_eval_le (GenS.envLT_tabOK (GenS.prmCF n p) (fun _ i => (shVR n p).pw.getD i 0)
    (GenS.tabCF n p)) GenS.finCX Bnd.nil
  rw [GenS.finCX_ob, nl_finCX] at h2
  have hJ1 : (GenS.envLT (GenS.prmCF n p) (fun _ i => (shVR n p).pw.getD i 0) (GenS.tabCF n p)).en 1 = J n := rfl
  rw [hJ1] at h2
  rw [RT.XP.evalC_val, List.length_map]
  have e : J n * (2 ^ 31 * ((2 ^ n) ^ 3 * Tb n p ^ 2)) ≤ 2 ^ 31 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by
    calc J n * (2 ^ 31 * ((2 ^ n) ^ 3 * Tb n p ^ 2)) ≤ Tb n p * (2 ^ 31 * ((2 ^ n) ^ 3 * Tb n p ^ 2)) :=
          Nat.mul_le_mul_right _ hJ
      _ = 2 ^ 31 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by ring
  have hX : Tb n p ≤ (2 ^ n) ^ 3 * Tb n p ^ 3 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  omega

/-- The length of a block of the erasure stage, the operations of its decoder bounded. -/
theorem blkR_len_le {i : ℕ} (hi : i < J n) (ld : List ℕ) (tzl : List (List ℤ)) (tnl : List (List ℕ))
    (hdec : GenS.DecT.levX.ob (GenS.envDL ld tzl tnl) [] ≤ 7876 * ((2 ^ n + 1) * Tb n p ^ 7)) :
    (GenS.blkRC (GenS.prmRP n p (AddrR.WR n p) i) ld tzl tnl
      (GenS.prmRB n p (AddrR.WR n p) i) (RowT.mgL (AddrR.rP n p (AddrR.WR n p) i))
      (2 ^ (AddrR.rP n p (AddrR.WR n p) i).tD) (fun _ i => (shVR n p).pw.getD i 0) (tabRC (shVR n p))).val.length ≤
      2 ^ 22 * ((2 ^ n) ^ 2 * Tb n p ^ 7) := by
  have hT := Tb_ge n p
  simp only [GenS.blkRC, val_bind, val_pure, RT.XP.evalC_val, PE.evalC_val, List.length_append, List.length_map]
  have h1 := RT.XP.length_eval_le (GenS.envL_tabOK (GenS.prmRP n p (AddrR.WR n p) i)
    (fun _ i => (shVR n p).pw.getD i 0)) GenS.preRX Bnd.nil
  have h2 := RT.XP.length_eval_le (E := GenS.envDL ld tzl tnl) (GenS.DecT.envD_tabOK _ _ _) GenS.DecT.levX Bnd.nil
  have hTR : (GenS.envR (GenS.prmRB n p (AddrR.WR n p) i) (tabRC (shVR n p))
      (RowT.mgL (AddrR.rP n p (AddrR.WR n p) i)) (2 ^ (AddrR.rP n p (AddrR.WR n p) i).tD)).TabOK := by
    rw [GenS.envR_prmRB]; exact RowT.tabOK _ _ _ _ _ _ _
  have h3 := PE.length_eval_le hTR RowT.rowT Bnd.nil
  have h4 := RT.XP.length_eval_le (GenS.envL_tabOK (GenS.prmRP n p (AddrR.WR n p) i)
    (fun _ i => (shVR n p).pw.getD i 0)) GenS.selRX Bnd.nil
  have hob : PE.ob (GenS.envR (GenS.prmRB n p (AddrR.WR n p) i) (tabRC (shVR n p))
      (RowT.mgL (AddrR.rP n p (AddrR.WR n p) i)) (2 ^ (AddrR.rP n p (AddrR.WR n p) i).tD)) [] RowT.rowT =
      RowT.rowOps (AddrR.rP n p (AddrR.WR n p) i) := by
    rw [GenS.envR_prmRB, RowT.rowT_ob]
  rw [GenS.preRX_ob, nl_preRX] at h1
  rw [nl_levX] at h2
  rw [hob, nl_rowT] at h3
  rw [GenS.selRX_ob, nl_selRX] at h4
  have hK0 : (GenS.envL (GenS.prmRP n p (AddrR.WR n p) i) (fun _ i => (shVR n p).pw.getD i 0)).en 0 = K₁ n p := rfl
  rw [hK0] at h1
  have hK := K1_le n p
  have hK2 := K1sq_le n p
  have hop := rowOps_leR n p (AddrR.WR n p) i hi
  have hN := one_le_N n
  have hN2 : 2 ^ n + 1 ≤ 2 * 2 ^ n := by omega
  have hA : 7876 * ((2 ^ n + 1) * Tb n p ^ 7) ≤ 15752 * ((2 ^ n) ^ 2 * Tb n p ^ 7) := by
    calc 7876 * ((2 ^ n + 1) * Tb n p ^ 7) ≤ 7876 * ((2 * 2 ^ n) * Tb n p ^ 7) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN2)
      _ = 15752 * (2 ^ n * Tb n p ^ 7) := by ring
      _ ≤ 15752 * ((2 ^ n) ^ 2 * Tb n p ^ 7) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _))
  have hB : (2 ^ n) ^ 2 * Tb n p ^ 2 ≤ (2 ^ n) ^ 2 * Tb n p ^ 7 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hC : Tb n p ^ 2 ≤ (2 ^ n) ^ 2 * Tb n p ^ 7 :=
    (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hT2 : Tb n p ≤ Tb n p ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

/-- **The length of the program of the erasure stage.** -/
theorem progR_len_le : (AddrR.progR n p).length ≤ 2 ^ 23 * ((2 ^ n) ^ 2 * Tb n p ^ 8) := by
  have hT := Tb_ge n p
  have hJ := J_le_T n p
  rw [progR_eq n p]
  simp only [GenS.progRC, val_bind, val_pure, List.length_append]
  have h1 := flat_len_le (k := J n) (c := 2 ^ 22 * ((2 ^ n) ^ 2 * Tb n p ^ 7))
    (f := fun i => GenS.blkRC (((List.range (J n)).map (GenS.prmRP n p (AddrR.WR n p))).getD i [])
      (((lvsR n p).map RowLv.ld).getD i []) (((lvsR n p).map RowLv.tz).getD i []) (((lvsR n p).map RowLv.tn).getD i [])
      (((List.range (J n)).map (GenS.prmRB n p (AddrR.WR n p))).getD i [])
      (((List.range (J n)).map fun i => RowT.mgL (AddrR.rP n p (AddrR.WR n p) i)).getD i [])
      (((List.range (J n)).map fun i => 2 ^ (AddrR.rP n p (AddrR.WR n p) i).tD).getD i 0)
      (fun _ i => (shVR n p).pw.getD i 0) (tabRC (shVR n p))) (fun r hr => by
        simp only [lvsR, List.map_map]
        rw [getD_map_range _ _ hr, getD_map_range _ _ hr, getD_map_range _ _ hr, getD_map_range _ _ hr,
          getD_map_range _ _ hr, getD_map_range _ _ hr, getD_map_range _ _ hr]
        exact blkR_len_le n p hr _ _ _ (rowLv_ob n p hr))
  have h2 := RT.XP.length_eval_le (GenS.envLT_tabOK (GenS.prmRF n p) (fun _ i => (shVR n p).pw.getD i 0)
    (GenS.tabRF n p)) GenS.finCX Bnd.nil
  rw [GenS.finCX_ob, nl_finCX] at h2
  have hJ1 : (GenS.envLT (GenS.prmRF n p) (fun _ i => (shVR n p).pw.getD i 0) (GenS.tabRF n p)).en 1 = J n := rfl
  rw [hJ1] at h2
  rw [RT.XP.evalC_val, List.length_map]
  have e : J n * (2 ^ 22 * ((2 ^ n) ^ 2 * Tb n p ^ 7)) ≤ 2 ^ 22 * ((2 ^ n) ^ 2 * Tb n p ^ 8) := by
    calc J n * (2 ^ 22 * ((2 ^ n) ^ 2 * Tb n p ^ 7)) ≤ Tb n p * (2 ^ 22 * ((2 ^ n) ^ 2 * Tb n p ^ 7)) :=
          Nat.mul_le_mul_right _ hJ
      _ = 2 ^ 22 * ((2 ^ n) ^ 2 * Tb n p ^ 8) := by ring
  have hX : Tb n p ≤ (2 ^ n) ^ 2 * Tb n p ^ 8 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  omega

/-! ### The numbers of input words -/

theorem nIn1_le : AddrP.nIn n p ≤ 26244 * Tb n p ^ 4 := by
  have h := GateX.width_le n p
  rw [AddrM.width_eq] at h
  have hU := Nat.pow_le_pow_left (U_le9 n p) 4
  have e : (9 * Tb n p) ^ 4 = 6561 * Tb n p ^ 4 := by ring
  omega

theorem nT_le : AddrT.nT n p ≤ 85 * Tb n p := by
  have h1 := KMc_le n p
  have h2 := d0_lt n
  have hT := Tb_ge n p
  have h3 : d₀ n * d₀ n ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  show K₁ n p + KW n p + 6 + 2 * (d₀ n * d₀ n) ≤ 85 * Tb n p
  unfold AddrC.KMc at h1
  omega

theorem nC_le : AddrC.nC n p ≤ 31 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by
  have hT := Tb_ge n p
  have hJ := J_le_T n p
  have hN := one_le_N n
  have h1 := KMc_le n p
  have hb : ∀ l ∈ Finset.range (J n), AddrC.nB n p l ≤ 12 * ((2 ^ n) ^ 2 * Tb n p) := by
    intro l hl
    rw [Finset.mem_range] at hl
    have hk := dimR_le_N n hl.le
    have hs := s_le_N n (l + 1)
    have hK : estar (L n p) ≤ Tb n p := by have := estar_le (L n p); have := L_le_T n p; omega
    show 3 + 2 * ((dimR (d₀ n) (s n) l + s n (l + 1)) * (dimR (d₀ n) (s n) l + s n (l + 1))) +
      s n (l + 1) * estar (L n p) ≤ 12 * ((2 ^ n) ^ 2 * Tb n p)
    have a1 : (dimR (d₀ n) (s n) l + s n (l + 1)) * (dimR (d₀ n) (s n) l + s n (l + 1)) ≤ (2 * 2 ^ n) * (2 * 2 ^ n) :=
      Nat.mul_le_mul (by omega) (by omega)
    have a2 : s n (l + 1) * estar (L n p) ≤ 2 ^ n * Tb n p := Nat.mul_le_mul hs hK
    have a3 : 2 ^ n * Tb n p ≤ (2 ^ n) ^ 2 * Tb n p :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
    have a4 : (2 * 2 ^ n) * (2 * 2 ^ n) = 4 * (2 ^ n) ^ 2 := by ring
    have a5 : (2 ^ n) ^ 2 ≤ (2 ^ n) ^ 2 * Tb n p := Nat.le_mul_of_pos_right _ (by omega)
    have a6 : 1 ≤ (2 ^ n) ^ 2 * Tb n p := le_trans (Nat.one_le_pow _ _ (by omega)) a5
    omega
  have hs := Finset.sum_le_card_nsmul (Finset.range (J n)) (fun l => AddrC.nB n p l) (12 * ((2 ^ n) ^ 2 * Tb n p)) hb
  rw [Finset.card_range, smul_eq_mul] at hs
  show AddrC.iB n p (J n) ≤ _
  rw [iBC_sum n p (J n)]
  have e : J n * (12 * ((2 ^ n) ^ 2 * Tb n p)) ≤ 12 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by
    calc J n * (12 * ((2 ^ n) ^ 2 * Tb n p)) ≤ Tb n p * (12 * ((2 ^ n) ^ 2 * Tb n p)) := Nat.mul_le_mul_right _ hJ
      _ = 12 * ((2 ^ n) ^ 2 * Tb n p ^ 2) := by ring
  have hX : Tb n p ≤ (2 ^ n) ^ 2 * Tb n p ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  omega

theorem nR_le : AddrR.nIn n p ≤ 25 * Tb n p ^ 3 := by
  have hT := Tb_ge n p
  have hJ := J_le_T n p
  have h1 := KMr_le n p
  have hL := L_le_T n p
  have hm := m_le_T n p
  show AddrR.KMr n p + 3 + J n * (4 + (1 + L n p * fieldDeg n)) ≤ 25 * Tb n p ^ 3
  have a1 : L n p * fieldDeg n ≤ Tb n p * Tb n p := Nat.mul_le_mul (by omega) hm
  have a2 : J n * (4 + (1 + L n p * fieldDeg n)) ≤ Tb n p * (5 + Tb n p * Tb n p) :=
    Nat.mul_le_mul hJ (by omega)
  have a3 : Tb n p * (5 + Tb n p * Tb n p) = 5 * Tb n p + Tb n p ^ 3 := by ring
  have a4 : Tb n p ≤ Tb n p ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

/-! ### The numbers of the source maps -/

theorem gls_leM' (k : ℕ) : (gls n p).getD k 0 ≤ Mg n p := gls_leM n p k

theorem b0_leM : AddrT.b0 n p ≤ Mg n p :=
  (bL_le_sum n p _ _).trans (le_Mg_of_meets n p (sumBL_meets n p) (by decide) (by decide))

set_option maxRecDepth 100000 in
theorem prmTS_eq : GenS.prmTS n p = [(gls n p).getD 3 0, (gls n p).getD 20 0, (gls n p).getD 18 0,
    (gls n p).getD 19 0, (gls n p).getD 23 0, (gls n p).getD 24 0, (gls n p).getD 25 0, (gls n p).getD 16 0,
    AddrT.b0 n p] := by
  rw [gls_eq]; rfl

theorem prmTS_le : ∀ x ∈ GenS.prmTS n p, x ≤ Mg n p := by
  rw [prmTS_eq]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact gls_leM n p _ | exact b0_leM n p

set_option maxRecDepth 100000 in
theorem prmCH_eq : GenS.prmCH n p = [(gls n p).getD 3 0, (gls n p).getD 20 0, (gls n p).getD 18 0,
    (gls n p).getD 19 0] := by
  rw [gls_eq]; rfl

theorem prmCH_le : ∀ x ∈ GenS.prmCH n p, x ≤ Mg n p := by
  rw [prmCH_eq]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact gls_leM n p _

theorem tabCB_le : ∀ x ∈ GenS.tabCB n p, x ≤ Mg n p := by
  intro x hx
  simp only [GenS.tabCB, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact iB_leM n p hi.le

theorem prmCL_le {i : ℕ} (hi : i < J n) : ∀ x ∈ GenS.prmCL n p i, x ≤ Mg n p := by
  have hT := Tb_ge n p
  have hT1 : 1 ≤ Tb n p := by omega
  rw [← prmCLC_val hi]
  simp only [prmCLC, val_bind, val_pure, prC_val, mulN_val, addN_val]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  have hg : ∀ k, (gls n p).getD k 0 ≤ 2 ^ (600 * Tb n p) := fun k =>
    (gls_le n p k).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hi1 : i ≤ 2 ^ (1 * Tb n p) := pw_one (show i ≤ Tb n p by have := J_le_T n p; omega)
  have h16 : 16 ≤ 2 ^ (1 * Tb n p) := pw_one (show 16 ≤ Tb n p by omega)
  have h19 : 19 ≤ 2 ^ (1 * Tb n p) := pw_one (show 19 ≤ Tb n p by omega)
  have hdL : (dLs n).getD i 0 ≤ 2 ^ (1 * Tb n p) := by
    rw [dLs, getD_map_range _ _ (by omega)]
    exact ((dimR_le_N n hi.le).trans (N_le_T n p)).trans (by rw [one_mul])
  have hsL : (sLs n).getD (i + 1) 0 ≤ 2 ^ (1 * Tb n p) := by
    rw [sLs, getD_map_range _ _ (by omega)]
    exact ((s_le_N n _).trans (N_le_T n p)).trans (by rw [one_mul])
  have hds : ∀ k, ((lvDs n p).getD i dflt).1.getD k 0 ≤ 2 ^ (600 * Tb n p) := fun k =>
    (lvDs_le n p i k).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have htn3 : (tn3V n p).getD i 0 ≤ 2 ^ (600 * Tb n p) := by
    rw [getD_map_range _ _ hi, ← bLC_val n p (J n) le_rfl (i + 1)]
    have h := bLC_val_le n p (J n) (i + 1)
    rw [_root_.min_self] at h
    have hJ : J n ≤ 2 ^ Tb n p := (J_le_T n p).trans Nat.lt_two_pow_self.le
    calc _ ≤ J n * (2 * 2 ^ (400 * Tb n p)) := h
      _ ≤ 2 ^ Tb n p * (2 * 2 ^ (400 * Tb n p)) := Nat.mul_le_mul_right _ hJ
      _ = 2 ^ (Tb n p + 1 + 400 * Tb n p) := by rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ (600 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM : ∀ {y : ℕ}, y ≤ 2 ^ (1999 * Tb n p) → y ≤ Mg n p := fun h =>
    h.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hK : estar (L n p) ≤ Tb n p := by have := estar_le (L n p); have := L_le_T n p; omega
  have hp : AddrP.pρ n p (i + 1) ≤ Mg n p := tn2R_le n p _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have hX : ∀ {y c : ℕ}, y ≤ 2 ^ (c * Tb n p) → c ≤ 1999 → y ≤ Mg n p := fun h hc =>
    hM (h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hc)))
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp
  · have e1 := pmul hi1 (hg 27) (c := 601) (by norm_num)
    have e2 := padd hT1 e1 h16 (c := 601) le_rfl (by norm_num)
    have e3 := pmul (hg 29) e2 (c := 1202) (by norm_num)
    have e4 := padd hT1 (hg 2) e3 (c := 1202) (by norm_num) le_rfl
    have e5 := padd hT1 e4 (hg 30) (c := 1203) (by norm_num) (by norm_num)
    exact hX e5 (by norm_num)
  · have e1 := pmul hi1 (hg 27) (c := 601) (by norm_num)
    have e2 := padd hT1 e1 h19 (c := 601) le_rfl (by norm_num)
    have e3 := pmul (hg 29) e2 (c := 1202) (by norm_num)
    have e4 := padd hT1 (hg 2) e3 (c := 1202) (by norm_num) le_rfl
    have e5 := padd hT1 e4 (hg 30) (c := 1203) (by norm_num) (by norm_num)
    exact hX e5 (by norm_num)
  · have hd := padd hT1 hdL hsL (c := 1) le_rfl le_rfl
    have e1 := pmul hd hd (c := 4) (by norm_num)
    exact hX (padd hT1 e1 e1 (c := 4) le_rfl le_rfl) (by norm_num)
  · have e1 := pmul hi1 (hg 7) (c := 601) (by norm_num)
    have e2 := padd hT1 htn3 e1 (c := 601) (by norm_num) le_rfl
    have e3 := padd hT1 (hg 16) e2 (c := 602) (by norm_num) (by norm_num)
    have e4 := padd hT1 e3 (hds 42) (c := 603) (by norm_num) (by norm_num)
    exact hX e4 (by norm_num)
  · exact hX (padd hT1 hdL hsL (c := 1) le_rfl le_rfl) (by norm_num)
  · exact hX (hds 12) (by norm_num)
  · exact hX (hg 7) (by norm_num)
  · exact hX hsL (by norm_num)
  · exact hX (pw_one hK) (by norm_num)

set_option maxRecDepth 100000 in
theorem prmRS_eq : GenS.prmRS n p = [AddrR.KMr n p, (gls n p).getD 20 0, (gls n p).getD 18 0,
    (gls n p).getD 19 0, AddrR.nB n p, (gls n p).getD 2 0, (gls n p).getD 1 0, L n p * fieldDeg n, L n p,
    fieldDeg n] := by
  rw [gls_eq]; rfl

theorem prmRS_le : ∀ x ∈ GenS.prmRS n p, x ≤ Mg n p := by
  rw [prmRS_eq]
  have hT := Tb_ge n p
  have hL := L_le_T n p
  have hm := m_le_T n p
  have hLm : L n p * fieldDeg n ≤ 2 ^ (2 * Tb n p) := by
    have := Nat.mul_le_mul (show L n p ≤ 2 ^ Tb n p from (show L n p ≤ Tb n p by omega).trans
      Nat.lt_two_pow_self.le) (hm.trans Nat.lt_two_pow_self.le)
    rwa [← pow_add, ← two_mul] at this
  have h5 : 5 ≤ 2 ^ (2 * Tb n p) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ 2 * Tb n p by omega))
  have hM2 : 2 ^ (2 * Tb n p) + 2 ^ (2 * Tb n p) ≤ Mg n p := by
    rw [← two_mul, ← pow_succ']; exact pow_le_Mg n p (by omega)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lin_le_Mg n p (c := 19) (by have := KMr_le n p; omega) (by norm_num)
  · exact gls_leM n p _
  · exact gls_leM n p _
  · exact gls_leM n p _
  · show 4 + (1 + L n p * fieldDeg n) ≤ Mg n p
    omega
  · exact gls_leM n p _
  · exact gls_leM n p _
  · omega
  · exact T_le_Mg n p (by omega)
  · exact T_le_Mg n p hm

end PrmC

end Gen

end LinearQuerySynthesis
