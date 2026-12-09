import LinearQuerySynthesis.Consistency.UniformQGen.TW20.CrChain
import LinearQuerySynthesis.Consistency.UniformQGen.TW20.PhChain

set_option autoImplicit false
set_option synthInstance.maxSize 262144
set_option synthInstance.maxHeartbeats 1000000

/-!
**`partsCr`**: `partsOf prtCr`; **`partsPh`**: `partsOf prtPh` (`PrepParts.lean`). Each
is `cr_part` (`ph_part`), generic in the wire type `WT` and the numbering `ν`, at the column (`MixW K₁ K₁`,
`νc`) and the row (`Fin K₁`, `νr`) numbering: `cr_chainG` (`ph_chainG`) at `q = qQ n p`, `r = rCh n p`,
with TwinNum's `prmV_twin`, `pw2e_twin`, the tables of TwinNum Iface4 (`ptCrD`, `ptCrP`, `ptCrW`,
`ptPhD`, `ptPhP`, `ptPhW`, `ptPo`, `ptScal`, `ptRwC`, `ptRwG`) and its `TW11.inj_twin`, TwinLX IfaceC's
`lwordBen_twin` and TwinRC's `roundW_twin`. **`part_work`**: the work bound `C (n + p + 1)^j`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW20

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW NatW CopyW

theorem qQ_le_lin' (n p : ℕ) : Prm.qQ n p ≤ 1000 * (n + p + 1) := by
  have h1 := Elem.K₁_le_lin n p
  have h2 := Elem.D_le_lin n p
  have h3 := Elem.L_le_lin n p
  unfold Prm.qQ
  omega

theorem rCh_le_lin (n p : ℕ) : rCh n p + 1 ≤ 128 * (n + p + 1) := by
  have := rCh_le n p
  omega

theorem pow_le_of {N a j : ℕ} (hN : 1 ≤ N) (h : a ≤ j) : N ^ a ≤ N ^ j := Nat.pow_le_pow_right hN h

/-- A power of a value at most `K N`. -/
theorem powK_le {N x K a j : ℕ} (hN : 1 ≤ N) (hx : x ≤ K * N) (h : a ≤ j) : x ^ a ≤ K ^ a * N ^ j := by
  calc x ^ a ≤ (K * N) ^ a := Nat.pow_le_pow_left hx a
    _ = K ^ a * N ^ a := mul_pow K N a
    _ ≤ K ^ a * N ^ j := Nat.mul_le_mul_left _ (pow_le_of hN h)

/-- **The work bound of a part**, from the chain's bound. -/
theorem part_work {N j Cp jp Cw jw CD jD CP jP CW jW CO jO CS jS CC jC CG jG CB jB CR r x C Wch : ℕ}
    (hN : 1 ≤ N) (hj : jp + jw + jD + jP + jW + jO + jS + jC + jG + jB + 1 ≤ j)
    (hr : r + 1 ≤ 128 * N) (hx : x ≤ 400000 * N)
    (hC : 8 * (Cp + Cw * 128 ^ jw + CD + CP + CW + CO + CS + CC + CG) + 2 * (CB * 400000 ^ jB) + 128 * CR +
      20000000 ≤ C)
    (hW : Wch ≤ 8 * (Cp * N ^ jp + Cw * (r + 1) ^ jw + CD * N ^ jD + CP * N ^ jP + CW * N ^ jW + CO * N ^ jO +
      CS * N ^ jS + CC * N ^ jC + CG * N ^ jG) + 2 * (CB * x ^ jB) + CR * (r + 1) + 100 * r + 20000) :
    Wch ≤ C * N ^ j := by
  have hNj : N ≤ N ^ j := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ j := pow_le_of hN (by omega)
  have h1 : Cp * N ^ jp ≤ Cp * N ^ j := Nat.mul_le_mul_left _ (pow_le_of hN (by omega))
  have h2 : Cw * (r + 1) ^ jw ≤ Cw * 128 ^ jw * N ^ j := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (powK_le hN hr (by omega))
  have h3 : CD * N ^ jD ≤ CD * N ^ j := Nat.mul_le_mul_left _ (pow_le_of hN (by omega))
  have h4 : CP * N ^ jP ≤ CP * N ^ j := Nat.mul_le_mul_left _ (pow_le_of hN (by omega))
  have h5 : CW * N ^ jW ≤ CW * N ^ j := Nat.mul_le_mul_left _ (pow_le_of hN (by omega))
  have h6 : CO * N ^ jO ≤ CO * N ^ j := Nat.mul_le_mul_left _ (pow_le_of hN (by omega))
  have h7 : CS * N ^ jS ≤ CS * N ^ j := Nat.mul_le_mul_left _ (pow_le_of hN (by omega))
  have h8 : CC * N ^ jC ≤ CC * N ^ j := Nat.mul_le_mul_left _ (pow_le_of hN (by omega))
  have h9 : CG * N ^ jG ≤ CG * N ^ j := Nat.mul_le_mul_left _ (pow_le_of hN (by omega))
  have h10 : CB * x ^ jB ≤ CB * 400000 ^ jB * N ^ j := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (powK_le hN hx (by omega))
  have h11 : CR * (r + 1) ≤ 128 * CR * N ^ j := by
    calc CR * (r + 1) ≤ CR * (128 * N ^ j) := Nat.mul_le_mul_left _ (by omega)
      _ = 128 * CR * N ^ j := by ring
  have key : (8 * (Cp + Cw * 128 ^ jw + CD + CP + CW + CO + CS + CC + CG) + 2 * (CB * 400000 ^ jB) +
      128 * CR + 20000000) * N ^ j = 8 * (Cp * N ^ j) + 8 * (Cw * 128 ^ jw * N ^ j) + 8 * (CD * N ^ j) +
      8 * (CP * N ^ j) + 8 * (CW * N ^ j) + 8 * (CO * N ^ j) + 8 * (CS * N ^ j) + 8 * (CC * N ^ j) +
      8 * (CG * N ^ j) + 2 * (CB * 400000 ^ jB * N ^ j) + 128 * CR * N ^ j + 20000000 * N ^ j := by ring
  have hCN := Nat.mul_le_mul_right (N ^ j) hC
  rw [key] at hCN
  omega

/-! ### The flag rotation -/

theorem cr_part (WTf : ℕ → ℕ → Type) [∀ n p, Fintype (WTf n p)] [∀ n p, DecidableEq (WTf n p)]
    (νf : ∀ n p (_ : ℕ), XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p)
      (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) → ℕ)
    (hD : NPITwin fun n p i _ =>
      ptCrD (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hP : NPITwin fun n p i _ =>
      ptCrP (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hW : NPITwin fun n p i _ =>
      ptCrW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hO : NPITwin fun n p i _ =>
      ptPo (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hS : NPITwin fun n p i _ =>
      ptScal (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hC : NPITwin fun n p i _ =>
      ptRwC (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hG : NPITwin fun n p i _ =>
      ptRwG (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hinj : ∀ n p i, i ≤ Prm.J n → Function.Injective (νf n p i)) :
    PartTwin fun n p i =>
      prtCr (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i) := by
  obtain ⟨Tp, Cp, jp, hPv⟩ := prmV_twin
  obtain ⟨Tw, Cw, jw, hWv⟩ := pw2e_twin
  obtain ⟨TD, CD, jD, hD⟩ := hD
  obtain ⟨TP, CP, jP, hP⟩ := hP
  obtain ⟨TW, CW, jW, hW⟩ := hW
  obtain ⟨TO, CO, jO, hO⟩ := hO
  obtain ⟨TS, CS, jS, hS⟩ := hS
  obtain ⟨TC, CC, jC, hC⟩ := hC
  obtain ⟨TG, CG, jG, hG⟩ := hG
  obtain ⟨TB, CB, jB, hBn⟩ := lwordBen_twin'
  obtain ⟨TR, CR, hRn⟩ := roundW_twin'
  refine ⟨crP Tp Tw TD TP TW TO TS TC TG TB TR,
    8 * (Cp + Cw * 128 ^ jw + CD + CP + CW + CO + CS + CC + CG) + 2 * (CB * 400000 ^ jB) + 128 * CR +
      128 * Cw + 20000000,
    jp + jw + jD + jP + jW + jO + jS + jC + jG + jB + 1, fun n p i => ?_⟩
  set C := 8 * (Cp + Cw * 128 ^ jw + CD + CP + CW + CO + CS + CC + CG) + 2 * (CB * 400000 ^ jB) + 128 * CR +
      128 * Cw + 20000000 with hCdef
  have hN1 : 1 ≤ n + p + 1 := by omega
  have hq := qQ_le_lin' n p
  have hr := rCh_le_lin n p
  have hB : ∀ X, X ≤ C → X * (n + p + 1) ≤ C * (n + p + 1) := fun X hX => Nat.mul_le_mul_right _ hX
  have hpowB : 1 ≤ 400000 ^ jB := Nat.one_le_pow _ _ (by norm_num)
  have hCB : CB ≤ C * (n + p + 1) := by
    have : CB ≤ CB * 400000 ^ jB := Nat.le_mul_of_pos_right _ hpowB
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hN1)
  have hCR : CR ≤ C * (n + p + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ hN1)
  have hBv : 1000 * (Prm.qQ n p + rCh n p + 1) ≤ C * (n + p + 1) := by
    have : 20000000 * (n + p + 1) ≤ C * (n + p + 1) := hB _ (by omega)
    omega
  have hwB : Cw * (rCh n p + 1) ≤ C * (n + p + 1) := by
    calc Cw * (rCh n p + 1) ≤ Cw * (128 * (n + p + 1)) := Nat.mul_le_mul_left _ hr
      _ = (128 * Cw) * (n + p + 1) := by ring
      _ ≤ C * (n + p + 1) := hB _ (by omega)
  obtain ⟨W, hWle, hT⟩ := cr_chainG (νf n p i) n p i (Prm.J n) (prmV n p) rfl rfl
    (by have := prmV_len n p; omega)
    (mono_K (np_and (hPv n p)) le_rfl (hB _ (by omega)))
    (mono_K (np_and (hWv (rCh n p))) le_rfl hwB)
    (tab_mono (by omega) (hD n p i) (hD 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hP n p i) (hP 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hW n p i) (hW 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hO n p i) (hO 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hS n p i) (hS 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hC n p i) (hC 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hG n p i) (hG 0 0 0 (Nat.zero_le _)).ws)
    (fun h => hinj n p i (by omega)) hBn hRn hCB hCR hBv
  refine mono_K hT (part_work hN1 le_rfl hr ?_ (by omega) hWle) le_rfl
  rw [encLEs_cr_len]
  have : crWd (Prm.qQ n p) (rCh n p) = 2 * Prm.qQ n p + 2 * rCh n p + 7 := rfl
  have : gCr (Prm.qQ n p) (rCh n p) = 2 + 100 * crWd (Prm.qQ n p) (rCh n p) := rfl
  omega

/-! ### The phase gate -/

theorem ph_part (WTf : ℕ → ℕ → Type) [∀ n p, Fintype (WTf n p)] [∀ n p, DecidableEq (WTf n p)]
    (νf : ∀ n p (_ : ℕ), XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p)
      (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) → ℕ)
    (hD : NPITwin fun n p i _ =>
      ptPhD (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hP : NPITwin fun n p i _ =>
      ptPhP (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hW : NPITwin fun n p i _ =>
      ptPhW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hO : NPITwin fun n p i _ =>
      ptPo (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hS : NPITwin fun n p i _ =>
      ptScal (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hC : NPITwin fun n p i _ =>
      ptRwC (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hG : NPITwin fun n p i _ =>
      ptRwG (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (hinj : ∀ n p i, i ≤ Prm.J n → Function.Injective (νf n p i)) :
    PartTwin fun n p i =>
      prtPh (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i) := by
  obtain ⟨Tp, Cp, jp, hPv⟩ := prmV_twin
  obtain ⟨TD, CD, jD, hD⟩ := hD
  obtain ⟨TP, CP, jP, hP⟩ := hP
  obtain ⟨TW, CW, jW, hW⟩ := hW
  obtain ⟨TO, CO, jO, hO⟩ := hO
  obtain ⟨TS, CS, jS, hS⟩ := hS
  obtain ⟨TC, CC, jC, hC⟩ := hC
  obtain ⟨TG, CG, jG, hG⟩ := hG
  obtain ⟨TB, CB, jB, hBn⟩ := lwordBen_twin'
  obtain ⟨TR, CR, hRn⟩ := roundW_twin'
  refine ⟨phP Tp TD TP TW TO TS TC TG TB TR,
    8 * (Cp + 0 * 128 ^ 0 + CD + CP + CW + CO + CS + CC + CG) + 2 * (CB * 400000 ^ jB) + 128 * CR + 20000000,
    jp + 0 + jD + jP + jW + jO + jS + jC + jG + jB + 1, fun n p i => ?_⟩
  set C := 8 * (Cp + 0 * 128 ^ 0 + CD + CP + CW + CO + CS + CC + CG) + 2 * (CB * 400000 ^ jB) + 128 * CR +
    20000000 with hCdef
  have hN1 : 1 ≤ n + p + 1 := by omega
  have hr := rCh_le_lin n p
  have hB : ∀ X, X ≤ C → X * (n + p + 1) ≤ C * (n + p + 1) := fun X hX => Nat.mul_le_mul_right _ hX
  have hpowB : 1 ≤ 400000 ^ jB := Nat.one_le_pow _ _ (by norm_num)
  have hCB : CB ≤ C * (n + p + 1) := by
    have : CB ≤ CB * 400000 ^ jB := Nat.le_mul_of_pos_right _ hpowB
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hN1)
  have hCR : CR ≤ C * (n + p + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ hN1)
  have hBv : 1000 * (rCh n p + 1) ≤ C * (n + p + 1) := by
    have : 20000000 * (n + p + 1) ≤ C * (n + p + 1) := hB _ (by omega)
    omega
  obtain ⟨W, hWle, hT⟩ := ph_chainG (νf n p i) n p i (Prm.J n) (prmV n p) rfl
    (by have := prmV_len n p; omega)
    (mono_K (np_and (hPv n p)) le_rfl (hB _ (by omega)))
    (tab_mono (by omega) (hD n p i) (hD 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hP n p i) (hP 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hW n p i) (hW 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hO n p i) (hO 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hS n p i) (hS 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hC n p i) (hC 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hG n p i) (hG 0 0 0 (Nat.zero_le _)).ws)
    (fun h => hinj n p i (by omega)) hBn hRn hCB hCR hBv
  refine mono_K hT (part_work (Cw := 0) (jw := 0) (Cp := Cp) (CD := CD) (CP := CP) (CW := CW) (CO := CO)
    (CS := CS) (CC := CC) (CG := CG) (CB := CB) (CR := CR)
    (x := 2 * (rCh n p + 4) + (rCh n p + 4) + (2 * rCh n p + 4) + gPh (rCh n p) +
      (encLEs (PrepGW.phProg (rCh n p))).length + 1) hN1 le_rfl hr ?hx ?hC ?hW) le_rfl
  case hW =>
    simp only [Nat.zero_mul, Nat.add_zero]
    exact hWle
  case hx =>
    rw [encLEs_ph_len]
    have : gPh (rCh n p) = 2 + 48 * (rCh n p + 4) := rfl
    omega
  case hC => omega

/-! ### The two statements of `PrepParts` -/

/--  **`partsOf prtCr`** (`PrepParts.lean`). -/
theorem partsCr : partsOf prtCr :=
  ⟨cr_part (fun n p => MixW (Prm.K₁ n p) (Prm.K₁ n p)) νc TW11.ptCrD_twin.1 TW11.ptCrP_twin.1 TW11.ptCrW_twin.1 TW11.ptPo_twin.1
      TW11.ptScal_twin.1 TW11.ptRwC_twin.1 TW11.ptRwG_twin.1 TW11.inj_twin.1,
    cr_part (fun n p => Fin (Prm.K₁ n p)) νr TW11.ptCrD_twin.2 TW11.ptCrP_twin.2 TW11.ptCrW_twin.2 TW11.ptPo_twin.2
      TW11.ptScal_twin.2 TW11.ptRwC_twin.2 TW11.ptRwG_twin.2 TW11.inj_twin.2⟩

/--  **`partsOf prtPh`** (`PrepParts.lean`). -/
theorem partsPh : partsOf prtPh :=
  ⟨ph_part (fun n p => MixW (Prm.K₁ n p) (Prm.K₁ n p)) νc TW11.ptPhD_twin.1 TW11.ptPhP_twin.1 TW11.ptPhW_twin.1 TW11.ptPo_twin.1
      TW11.ptScal_twin.1 TW11.ptRwC_twin.1 TW11.ptRwG_twin.1 TW11.inj_twin.1,
    ph_part (fun n p => Fin (Prm.K₁ n p)) νr TW11.ptPhD_twin.2 TW11.ptPhP_twin.2 TW11.ptPhW_twin.2 TW11.ptPo_twin.2
      TW11.ptScal_twin.2 TW11.ptRwC_twin.2 TW11.ptRwG_twin.2 TW11.inj_twin.2⟩

end TW20

end GenA2

end RS

end Refined

end LinearQuerySynthesis

