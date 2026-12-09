import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.EnvBd
import LinearQuerySynthesis.Consistency.Generation.Camp.W12j.GenStmtsJ
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EnvOKCopy
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Refined.GenCostA3
import LinearQuerySynthesis.Refined.GenCostC

set_option autoImplicit false

/-! Supporting definitions and lemmas (`envB_mono`, `pow_Mg_le`, `envOKA_of`, `width_le`, `KM_K1_le`, `pO_le'`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12j

open Exec Gen Gen.PrmC Refined Refined.GenS Refined.Bin

/-! ### Bounds -/

theorem envB_mono {E : Env} {M M' : ℕ} (h : EnvB E M) (hM : M ≤ M') : EnvB E M' :=
  ⟨⟨fun i => (h.1.1 i).trans hM, fun t i => (h.1.2 t i).trans hM⟩, fun i => (h.2.1 i).trans hM,
    fun t i => (h.2.2 t i).trans hM⟩

/-- `2^k · Mg ≤ 2^{(4·10⁶ + k)(n + p + 1)}`. -/
theorem pow_Mg_le (k n p : ℕ) : 2 ^ k * Mg n p ≤ 2 ^ ((4000000 + k) * (n + p + 1)) := by
  rw [_root_.LinearQuerySynthesis.IBC.W12fE.Mg_eq, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- **`EnvOKA` from bounds by `2^k · Mg`.** -/
theorem envOKA_of {E : (n p : ℕ) → UM n p → Env} {T : ℕ} (k : ℕ)
    (hB : ∀ n p Uin, AddrP.AdmW n p Uin → EnvB (E n p Uin) (2 ^ k * Mg n p))
    (hT : ∀ n p Uin, AddrP.AdmW n p Uin → (E n p Uin).TabOK)
    (hZ : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ t, T ≤ t → ∀ i, (E n p Uin).tz t i = 0 ∧ (E n p Uin).tn t i = 0) :
    W1jB.EnvOKA E T :=
  ⟨4000000 + k, fun n p Uin hA => ⟨envB_mono (hB n p Uin hA) (pow_Mg_le k n p), hT n p Uin hA, hZ n p Uin hA⟩⟩

section Bounds

variable (n p : ℕ)

theorem width_le : OW.width n p (RS.rCh n p) + 5 ≤ Mg n p :=
  W12bOK.width_le_Mg n p (RS.rCh n p) (_root_.LinearQuerySynthesis.IBC.W12fE.rCh_le n p)

theorem KM_K1_le : OW.KM n p (RS.rCh n p) + Prm.K₁ n p ≤ OW.width n p (RS.rCh n p) := by
  unfold OW.width OW.locW; omega

theorem pO_le' : OW.pO n p (RS.rCh n p) + Prm.qQ n p + Prm.K₁ n p ≤ OW.width n p (RS.rCh n p) :=
  _root_.LinearQuerySynthesis.IBC.W12fE.pO_le n p (RS.rCh n p)

theorem two_Mg : Mg n p + Mg n p ≤ 2 ^ 2 * Mg n p := by omega

end Bounds

/-! ### The terminal stage -/

theorem envSrc1_B (n p : ℕ) : EnvB (W1kSrc.envSrc1 n p (RS.rCh n p)) (2 ^ 2 * Mg n p) := by
  have hw := width_le n p
  have hK := KM_K1_le n p
  have hO := pO_le' n p
  have hb := b0_leM n p
  refine envG_B ?_ (by simp) (by simp) (by simp)
  simp only [W1kSrc.prmSrc1, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl)
  · omega
  · show OW.width n p (RS.rCh n p) ≤ _; omega
  · show OW.KM n p (RS.rCh n p) + 5 + Prm.K₁ n p ≤ _; omega
  · show OW.pO n p (RS.rCh n p) + Prm.qQ n p ≤ _; omega
  · show OW.width n p (RS.rCh n p) + 5 + AddrT.b0 n p ≤ _; omega

/-- **The bounds of the terminal source environment**, at every table count. -/
theorem envOKA_envSrc1 (T : ℕ) : W1jB.EnvOKA (fun n p _ => W1kSrc.envSrc1 n p (RS.rCh n p)) T :=
  envOKA_of 2 (fun n p _ _ => envSrc1_B n p) (fun _ _ _ _ => envG_tabOK _ _ _ _)
    (fun _ _ _ _ => _root_.LinearQuerySynthesis.IBC.W12fE.envG_beyond (by simp) (by simp))

/-- **The source of the terminal stage at every budget**, from the generator at that budget. -/
theorem src1_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenSrc1 Bd) (T : ℕ) :
    W1jB.SrcInGB Bd (fun n p _ => WireT.src1 n p (RS.rCh n p)) (fun n p _ => WireT.nT n p (RS.rCh n p)) T :=
  ⟨W1kSrc.src1N, fun n p _ => W1kSrc.envSrc1 n p (RS.rCh n p),
    fun n p _ _ q _ => W1kSrc.src1N_eval (W1kSrc.src1OK_envSrc1 n p (RS.rCh n p)) q,
    fun g hg => h T g hg, envOKA_envSrc1 T⟩

/-! ### The row stage -/

theorem envSrcR_B (n p : ℕ) : EnvB (W1kSrc.envSrcR n p (RS.rCh n p)) (2 ^ 2 * Mg n p) := by
  have hw := width_le n p
  have hK := KM_K1_le n p
  have hO := pO_le' n p
  refine envG_B ?_ (by simp) (by simp) (by simp)
  simp only [W1kSrc.prmSrcR, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · omega
  · show OW.width n p (RS.rCh n p) ≤ _; omega
  · omega
  · show OW.pO n p (RS.rCh n p) + Prm.qQ n p ≤ _; omega
  · simp only [OW.pO, OW.pA, OW.pM] at hO ⊢; omega
  · simp only [OW.pO, OW.pA] at hO ⊢; omega
  · show OW.width n p (RS.rCh n p) + 5 ≤ _; omega

/-- **The bounds of the row source environment**, at every table count. -/
theorem envOKA_envSrcR (T : ℕ) : W1jB.EnvOKA (fun n p _ => W1kSrc.envSrcR n p (RS.rCh n p)) T :=
  envOKA_of 2 (fun n p _ _ => envSrcR_B n p) (fun _ _ _ _ => envG_tabOK _ _ _ _)
    (fun _ _ _ _ => _root_.LinearQuerySynthesis.IBC.W12fE.envG_beyond (by simp) (by simp))

/-- **The source of the row stage at every budget**, from the generator at that budget. -/
theorem srcR_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenSrcR Bd) (T : ℕ) :
    W1jB.SrcInGB Bd (fun n p _ => WireR.srcR n p (RS.rCh n p)) (fun n p _ => WireR.nIn n p (RS.rCh n p)) T :=
  ⟨W1kSrc.srcRWN, fun n p _ => W1kSrc.envSrcR n p (RS.rCh n p),
    fun n p _ _ q _ => W1kSrc.srcRWN_eval (W1kSrc.srcROK_envSrcR n p (RS.rCh n p)) q,
    fun g hg => h T g hg, envOKA_envSrcR T⟩

/-! ### The column stage -/

/-- The level table holds levels below `j`. -/
theorem levL_lt (n p : ℕ) : ∀ j, ∀ x ∈ W1kSrcC.levL n p j, x < j
  | 0 => by simp [W1kSrcC.levL]
  | j + 1 => by
    intro x hx
    simp only [W1kSrcC.levL, List.mem_append, List.mem_replicate] at hx
    rcases hx with h | ⟨-, rfl⟩
    · have := levL_lt n p j x h; omega
    · omega

/-- The wire column bases are at most the old bases plus the first one. -/
theorem iBW_le (n p r : ℕ) : ∀ i, WireC.iB n p r i ≤ WireC.iB n p r 0 + AddrC.iB n p i
  | 0 => by omega
  | i + 1 => by
    have ih := iBW_le n p r i
    show WireC.iB n p r i + WireC.nB n p i ≤ _ + (AddrC.iB n p i + AddrC.nB n p i)
    simp only [WireC.nB, WireC.nWL, AddrC.nB]
    omega

theorem prmCL_mem (n p : ℕ) {i x : ℕ} (hi : i < Prm.J n) (hx : x ∈ GenS.prmCL n p i) : x ≤ Mg n p :=
  prmCL_le n p hi x hx

theorem envSrcC_B (n p : ℕ) : EnvB (W1kSrcC.envSrcC n p (RS.rCh n p)) (2 ^ 2 * Mg n p) := by
  have hw := width_le n p
  have hK := KM_K1_le n p
  have hO := pO_le' n p
  have hJ := _root_.LinearQuerySynthesis.IBC.W12fE.J_leM n p
  refine envG_B ?_ (by simp) ?_ (by simp)
  · simp only [W1kSrcC.prmSrcC, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl)
    · omega
    · show OW.width n p (RS.rCh n p) ≤ _; omega
    · show OW.KM n p (RS.rCh n p) + 5 + Prm.K₁ n p ≤ _; omega
    · show OW.pO n p (RS.rCh n p) + Prm.qQ n p ≤ _; omega
  · simp only [W1kSrcC.tabSrcC, List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl | rfl | rfl | rfl | rfl) x hx
    · have := levL_lt n p (Prm.J n) x hx; omega
    all_goals
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
    · have h1 := iBW_le n p (RS.rCh n p) i
      have h2 := iB_leM n p (i := i) hi.le
      show WireC.iB n p (RS.rCh n p) i ≤ _
      have e : WireC.iB n p (RS.rCh n p) 0 = OW.KM n p (RS.rCh n p) + 5 + Prm.K₁ n p := rfl
      omega
    · have h1 := prmCL_mem n p (x := AddrC.sB n p i) hi (by simp [GenS.prmCL])
      have e : WireC.sB n p (RS.rCh n p) i + AddrP.oA n p = AddrC.sB n p i + WireP.oA n p (RS.rCh n p) := by
        simp only [WireC.sB, AddrC.sB, AddrC.fB]; omega
      have e2 : WireP.oA n p (RS.rCh n p) = OW.width n p (RS.rCh n p) + 5 := rfl
      omega
    · have h1 := prmCL_mem n p (x := AddrC.nWL n i) hi (by simp [GenS.prmCL])
      show AddrC.nWL n i ≤ _; omega
    · have h1 := prmCL_mem n p (x := AddrC.nWL n i) hi (by simp [GenS.prmCL])
      show AddrC.dL n i * AddrC.dL n i ≤ _
      simp only [AddrC.nWL] at h1; omega
    · have h1 := prmCL_mem n p (x := StageC.nW (AddrC.kL n i) (AddrC.sL n i)) hi (by simp [GenS.prmCL])
      have h2 := prmCL_mem n p (x := AddrC.nZL n p) hi (by simp [GenS.prmCL])
      have h3 := prmCL_mem n p (x := AddrC.sL n i) hi (by simp [GenS.prmCL])
      show W1kSrcC.phC n p i ≤ _
      simp only [W1kSrcC.phC]; omega

/-- **The bounds of the column source environment**, at every table count `T ≥ 6`. -/
theorem envOKA_envSrcC (T : ℕ) (hT : 6 ≤ T) :
    W1jB.EnvOKA (fun n p _ => W1kSrcC.envSrcC n p (RS.rCh n p)) T :=
  envOKA_of 2 (fun n p _ _ => envSrcC_B n p) (fun _ _ _ _ => envG_tabOK _ _ _ _)
    (fun _ _ _ _ => _root_.LinearQuerySynthesis.IBC.W12fE.envG_beyond (by simp [W1kSrcC.tabSrcC]; omega) (by simp))

/-- **The source of the column stage at every budget**, from the generator at that budget (`T ≥ 6`). -/
theorem srcC_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenSrcC Bd) (T : ℕ) (hT : 6 ≤ T) :
    W1jB.SrcInGB Bd (fun n p _ => WireC.srcC n p (RS.rCh n p)) (fun n p _ => WireC.nC n p (RS.rCh n p)) T :=
  ⟨W1kSrcC.srcCN, fun n p _ => W1kSrcC.envSrcC n p (RS.rCh n p),
    fun n p _ _ _ hq => W1kSrcC.srcCN_eval (W1kSrcC.srcCOK_envSrcC n p (RS.rCh n p)) hq,
    fun g hg => h T hT g hg, envOKA_envSrcC T hT⟩

/-! ## Section definitions (`src1_A2`, `srcR_A2`, `srcC_A2`) -/

theorem src1_A2 (h : W12jG.GenSrc1 D12.BdA2) (T : ℕ) :
    W1jB.SrcInGB D12.BdA2 (fun n p _ => WireT.src1 n p (RS.rCh n p)) (fun n p _ => WireT.nT n p (RS.rCh n p)) T :=
  src1_of h T

theorem srcR_A2 (h : W12jG.GenSrcR D12.BdA2) (T : ℕ) :
    W1jB.SrcInGB D12.BdA2 (fun n p _ => WireR.srcR n p (RS.rCh n p)) (fun n p _ => WireR.nIn n p (RS.rCh n p)) T :=
  srcR_of h T

theorem srcC_A2 (h : W12jG.GenSrcC D12.BdA2) (T : ℕ) (hT : 6 ≤ T) :
    W1jB.SrcInGB D12.BdA2 (fun n p _ => WireC.srcC n p (RS.rCh n p)) (fun n p _ => WireC.nC n p (RS.rCh n p)) T :=
  srcC_of h T hT

end W12j

end IBC

end LinearQuerySynthesis

