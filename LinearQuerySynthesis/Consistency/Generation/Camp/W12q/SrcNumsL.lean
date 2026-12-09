import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.CampW9a.ColSize
import LinearQuerySynthesis.Consistency.Generation.Camp.W12q.PolyA2

set_option autoImplicit false

/-!
# The source and number templates of the later stages within the index width (`SrcInL`, `NumsInL`)

**Theorem A.2, `Zw = vA2`**:

**Stronger: every wider index width.** `srcL_widen`, `numsL_widen`: `SrcInL`/`NumsInL` at `Zw` give them at
every `Zw'` with `Zw ≤ k · Zw'`.

**Theorem A.1, `Zw = Tb`** (`ZwA1 n p = Prm.Tb n p`): stronger, `envA1_allV` gives the `src` and `nums`
fields of `ST`, `SC`, `SR`, `SQ` at `BdA1 k` already within `vA2` (`numsTL_v`, …: `W_T, W_C, W_R ≤ 256 V²`,
`o_T < n_T + |progT| ≤ 5140 V⁶`, `o_C`, `o_q` polynomial), and `envA1_allL` the fields at `Tb` by widening
(`vA2 ≤ Tb`).

**The first stage** (`CoreInV2L.nums`): `coreNumsL_v` within `vA2` from a generator of the environment
`envG [W_h, n_in, J, o_A, A_w] [] [] []` (`numsFirst` templates); `coreNumsL_lin` at every linear width
(A.1's `Tb`) from any `NumsInB` (`numsL_of_lin`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12q

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin Gen.PrmC W12l

/-! ### Widening -/

/-- **A source template within `Zw` is within every wider width.** -/
theorem srcL_widen {Bd Zw Zw' : ℕ → ℕ → ℕ} {src : (n p : ℕ) → UM n p → ℕ → ℕ} {nIn₂ : (n p : ℕ) → UM n p → ℕ}
    {T : ℕ} (hZ : ∃ k : ℕ, ∀ n p, Zw n p ≤ k * Zw' n p) (h : SrcInL Bd Zw src nIn₂ T) : SrcInL Bd Zw' src nIn₂ T := by
  obtain ⟨k, hk⟩ := hZ
  obtain ⟨t, E, h1, h2, h3, c, hc⟩ := h
  refine ⟨t, E, h1, h2, h3, c * k, fun n p Uin hA q hq => NE.lt_mono ?_ (hc n p Uin hA q hq)⟩
  calc c * Zw n p ≤ c * (k * Zw' n p) := Nat.mul_le_mul_left _ (hk n p)
    _ = c * k * Zw' n p := by ring

/-- **Number templates within `Zw` are within every wider width.** -/
theorem numsL_widen {Bd Zw Zw' : ℕ → ℕ → ℕ} {m : ℕ} {f : (n p : ℕ) → UM n p → ℕ → ℕ} {T : ℕ}
    (hZ : ∃ k : ℕ, ∀ n p, Zw n p ≤ k * Zw' n p) (h : NumsInL Bd Zw m f T) : NumsInL Bd Zw' m f T := by
  obtain ⟨k, hk⟩ := hZ
  obtain ⟨t, E, h1, h2, h3, c, hc⟩ := h
  refine ⟨t, E, h1, h2, h3, c * k, fun n p Uin hA j hj => NE.lt_mono ?_ (hc n p Uin hA j hj)⟩
  calc c * Zw n p ≤ c * (k * Zw' n p) := Nat.mul_le_mul_left _ (hk n p)
    _ = c * k * Zw' n p := by ring

theorem vA2_le_Tb' : ∃ k : ℕ, ∀ n p, vA2 n p ≤ k * Prm.Tb n p := ⟨1, fun n p => by rw [one_mul]; exact W12f.v_le_Tb n p⟩

theorem lin_Tb : ∃ k : ℕ, ∀ n p, n + p + 1 ≤ k * Prm.Tb n p := ⟨1, fun n p => by unfold Prm.Tb; omega⟩

/-- `Mv ≤ 2^{440000 (n + p + 1)}` (`vA2 ≤ Tb = 2000 (n + p + 1)`). -/
theorem Mv_le_lin (n p : ℕ) : Mv n p ≤ 2 ^ (440000 * (n + p + 1)) := by
  unfold Mv
  exact Nat.pow_le_pow_right (by norm_num) (by have := W12f.v_le_Tb n p; unfold Prm.Tb at this; omega)

/-! ### Sources and numbers at `vA2`, generic -/

/-- **A source template over an environment bounded by `Mv`, the input words below `Mv`, is within `vA2`.** -/
theorem srcL_of_v {Bd : ℕ → ℕ → ℕ} {src : (n p : ℕ) → UM n p → ℕ → ℕ} {nIn₂ : (n p : ℕ) → UM n p → ℕ} {T : ℕ}
    (t : NE) (E : (n p : ℕ) → UM n p → Env)
    (h1 : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ q < nIn₂ n p Uin, t.eval (E n p Uin) [q] = src n p Uin q)
    (h2 : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) (h3 : W1jB.EnvOKA E T)
    (hE : ∀ n p Uin, AddrP.AdmW n p Uin → W12f.NatB (E n p Uin) (Mv n p))
    (hq : ∀ n p Uin, AddrP.AdmW n p Uin → nIn₂ n p Uin ≤ Mv n p) :
    SrcInL Bd vA2 src nIn₂ T :=
  srcL_mk t E h1 h2 h3 ⟨(t.cdA [(1, 1)]).1 + 220 * (t.cdA [(1, 1)]).2, fun n p Uin hA _ hq' =>
    NE.lt_of_pow (a := 220) (Z := vA2 n p) (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p) (hE n p Uin hA)
      (bndCD_one ((le_of_lt hq').trans (hq n p Uin hA))) t⟩

/--  The bounds `EnvOKA` of `envN3 S` from bounds of its three numbers by `2^{c(n+p+1)}` (`nums_of`). -/
theorem envOKA_envN3 {S : W1k.TStage} {c : ℕ}
    (hb : ∀ n p Uin, AddrP.AdmW n p Uin → S.W n p Uin ≤ 2 ^ (c * (n + p + 1)) ∧
      S.nIn n p Uin ≤ 2 ^ (c * (n + p + 1)) ∧ S.uo n p Uin ≤ 2 ^ (c * (n + p + 1))) (T : ℕ) :
    W1jB.EnvOKA (W12jG.envN3 S) T := by
  refine ⟨c, fun n p Uin hA => ⟨?_, envG_tabOK _ _ _ _, _root_.LinearQuerySynthesis.IBC.W12fE.envG_beyond (by simp) (by simp)⟩⟩
  obtain ⟨h1, h2, h3⟩ := hb n p Uin hA
  refine envG_B ?_ (by simp) (by simp) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl)
  · exact h1
  · exact h2
  · exact h3

/-- **The numbers of a stage within `vA2`** from the target generator `GenNums3 Bd S` and bounds by `Mv`
(template `.prm j` over `envN3 S`, width `c = 221`). -/
theorem numsL3_of_v {Bd : ℕ → ℕ → ℕ} {S : W1k.TStage} (h : W12jG.GenNums3 Bd S)
    (hb : ∀ n p Uin, AddrP.AdmW n p Uin → S.W n p Uin ≤ Mv n p ∧ S.nIn n p Uin ≤ Mv n p ∧ S.uo n p Uin ≤ Mv n p)
    (T : ℕ) :
    NumsInL Bd vA2 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T := by
  refine numsL_mk (fun j => .prm j) (W12jG.envN3 S) (fun n p Uin _ j _ => rfl) (fun g hg => h T g hg)
    (envOKA_envN3 (c := 440000) (fun n p Uin hA => ?_) T) ⟨221, fun n p Uin hA j _ => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hb n p Uin hA
    have := Mv_le_lin n p
    exact ⟨h1.trans this, h2.trans this, h3.trans this⟩
  · have hE : W12f.NatB (W12jG.envN3 S n p Uin) (Mv n p) := by
      obtain ⟨h1, h2, h3⟩ := hb n p Uin hA
      refine W12f.natB_envG ?_ (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl)
      · exact h1
      · exact h2
      · exact h3
    exact NE.lt_of_pow (a := 220) (Z := vA2 n p) (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p) hE (BndCD.nil _) (.prm j)

/-- **Numbers listed in an environment of numbers only, within `vA2`** (templates `.prm j` over
`envG (l n p) [] [] []`, width `c = 221`), from a generator of that environment and bounds by `Mv`. -/
theorem numsL_list_v {Bd : ℕ → ℕ → ℕ} {m T : ℕ} (l : ℕ → ℕ → List ℕ)
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (fun n p _ => envG (l n p) [] [] []) g T)
    (hb : ∀ n p, ∀ x ∈ l n p, x ≤ Mv n p) :
    NumsInL Bd vA2 m (fun n p _ j => (l n p).getD j 0) T :=
  numsL_mk (fun j => .prm j) (fun n p _ => envG (l n p) [] [] []) (fun _ _ _ _ _ _ => rfl) hgen
    ⟨440000, fun n p _ _ => ⟨envG_B (fun x hx => (hb n p x hx).trans (Mv_le_lin n p)) (by simp) (by simp) (by simp),
      envG_tabOK _ _ _ _, _root_.LinearQuerySynthesis.IBC.W12fE.envG_beyond (by simp) (by simp)⟩⟩
    ⟨221, fun n p _ _ j _ =>
      NE.lt_of_pow (a := 220) (Z := vA2 n p) (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p) (W12f.natB_envG (hb n p) (by simp)) (BndCD.nil _) (.prm j)⟩

/--
 **The first stage's numbers within `vA2`** (`CoreInV2L.nums`: the templates `.prm j` over
`envG [W_h, n_in, J, o_A, A_w] [] [] []`, the environment of `numsFirst`), at every budget with a generator
of that environment (`genNums firstE …`, moved to `BdA2` by `envGen_A2`).
-/
theorem coreNumsL_v {Bd : ℕ → ℕ → ℕ} {T : ℕ}
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (fun n p _ => envG [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p] [] [] []) g T) :
    NumsInL Bd vA2 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T := by
  refine numsL_list_v (fun n p => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p]) hgen fun n p => ?_
  obtain ⟨-, hJ, -, -, -, -, -, hWh, -, -⟩ := W1k.envV n p (RS.rCh n p)
  have hw := le_Mv (w5_le n p) (by norm_num)
  have hJ' := le_Mv (V_v' n p hJ) (by norm_num)
  have hW' := le_Mv (V_v' n p hWh) (by norm_num)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl)
  · exact hW'
  · show OW.width n p (RS.rCh n p) ≤ _; omega
  · exact hJ'
  · show OW.width n p (RS.rCh n p) + 5 ≤ _; omega
  · show OW.width n p (RS.rCh n p) ≤ _; omega

/-! ### The numbers `W, nIn, uo` of the A.2 stages -/

section Nums

variable (n p : ℕ)

/-- `W_TA ≤ W_T + 4 (r + e_T + 4) ≤ 300 V² ≤ 2^{64 vA2}`. -/
theorem WTA_v : WireTA.WTA n p (RS.rCh n p) ≤ 2 ^ (64 * vA2 n p) := by
  have hle : WireTA.WTA n p (RS.rCh n p) ≤ WireT.WT n p (RS.rCh n p) + 4 * (RS.rCh n p + WireT.eT n p + 4) := by
    unfold WireTA.WTA WireT.WT; omega
  have hW := WireM.WTW_le n p (RS.rCh n p)
  obtain ⟨-, -, -, -, -, hr, heT, -, h1⟩ := envV' n p
  have eT : WireT.eT n p = PrmB.eS n p 0 := rfl
  set V := WireM.V n p (RS.rCh n p)
  have hVV : V ≤ V * V := Nat.le_mul_of_pos_left V (by omega)
  have h : WireTA.WTA n p (RS.rCh n p) ≤ 300 * (V ^ 2 * (2 ^ n) ^ 0) := by
    rw [pow_zero, mul_one, pow_two]; omega
  exact h.trans (poly_v n p (a := 2) (b := 0) (c := 300) (by norm_num))

/-- `o_TA = n_T + 4 + n_TW ≤ 2^{217 vA2}`. -/
theorem outTA_v : WireTA.outTA n p (RS.rCh n p) ≤ 2 ^ (217 * vA2 n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hd : Prm.d₀ n < 256 := (Prm.ok n p).hd0'
  have hq := V_v' n p (envV' n p).2.2.2.2.1
  have hc : 25 + 8 * Prm.d₀ n + 2 * (Prm.qQ n p + 13 + 13 + 8 + 1) + 3 + 4 ≤ 2 ^ (19 * vA2 n p) := by
    have h17 : 131072 ≤ 2 ^ (17 * vA2 n p) := pw_const hv (by norm_num)
    have h4 : 2 ^ (17 * vA2 n p) * 4 ≤ 2 ^ (19 * vA2 n p) :=
      pw_mul (le_refl (2 ^ (17 * vA2 n p))) (pw_const hv (show 4 ≤ 2 ^ 2 by norm_num)) (by norm_num)
    omega
  have := pw_add hv (nT_v n p) hc (c := 216) (d := 217) le_rfl (by norm_num) (by norm_num)
  have e : WireTA.outTA n p (RS.rCh n p) =
      WireT.nT n p (RS.rCh n p) + (25 + 8 * Prm.d₀ n + 2 * (Prm.qQ n p + 13 + 13 + 8 + 1) + 3 + 4) := by
    simp only [WireTA.outTA, WireT.oTm, TmA.nTW, CfA.nB, CfA.nF, WireTA.T, WireT.tP, TmC.TPar.nPre, WireT.dT]
    omega
  rw [e]; exact this


theorem WWA_v : WireCA.WWA n p (RS.rCh n p) ≤ 2 ^ (47 * vA2 n p) := by
  have h := _root_.LinearQuerySynthesis.Refined.WireCA.WWA_le n p (RS.rCh n p)
  have h2 : 1000 * WireM.V n p (RS.rCh n p) = 1000 * (WireM.V n p (RS.rCh n p) ^ 1 * (2 ^ n) ^ 0) := by ring
  exact (h.trans h2.le).trans (poly_v n p (a := 1) (b := 0) (c := 1000) (by norm_num))

/--  `o_CA = oc J ≤ n_C + 2 + J · 300 V N²` (`ocCA_le`). -/
theorem outCA_v : WireCA.outCA n p (RS.rCh n p) ≤ 2 ^ (218 * vA2 n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have h := W12j.ocCA_le n p (RS.rCh n p) (Prm.J n) le_rfl
  have hJ := (envV' n p).2.1
  set V := WireM.V n p (RS.rCh n p)
  have h2 : Prm.J n * (300 * (V * (2 ^ n) ^ 2)) ≤ 300 * (V ^ 2 * (2 ^ n) ^ 2) := by
    calc Prm.J n * (300 * (V * (2 ^ n) ^ 2)) ≤ V * (300 * (V * (2 ^ n) ^ 2)) := Nat.mul_le_mul_right _ hJ
      _ = 300 * (V ^ 2 * (2 ^ n) ^ 2) := by ring
  have h3 := h2.trans (poly_v n p (a := 2) (b := 2) (c := 300) (by norm_num))
  have h4 : WireC.nC n p (RS.rCh n p) + 2 ≤ 2 ^ (217 * vA2 n p) :=
    pw_add hv (nC_v n p) (pw_const hv (show 2 ≤ 2 ^ 1 by norm_num)) (c := 216) (d := 217) le_rfl (by norm_num)
      (by norm_num)
  have := pw_add hv h4 h3 (c := 217) (d := 218) le_rfl (by norm_num) (by norm_num)
  show WireCA.oc n p (RS.rCh n p) (Prm.J n) ≤ _
  omega

/--  `W_rS ≤ 4400000 (n + p + 1) + 300 r ≤ 4400300 V` (`WWrS_le_lin`). -/
theorem WWrS_v : WireRS.WWrS n p (RS.rCh n p) ≤ 2 ^ (47 * vA2 n p) := by
  have h := D12.W12d.WWrS_le_lin n p (RS.rCh n p)
  obtain ⟨-, -, -, -, -, hr, -, hl, -⟩ := envV' n p
  have h2 : WireRS.WWrS n p (RS.rCh n p) ≤ 4400300 * (WireM.V n p (RS.rCh n p) ^ 1 * (2 ^ n) ^ 0) := by
    rw [pow_one, pow_zero, mul_one]; omega
  exact h2.trans (poly_v n p (a := 1) (b := 0) (c := 4400300) (by norm_num))

/--  `o_R = oc J ≤ n_in + 3 + J · 330 V⁵ N` (`ocR_le`). -/
theorem outR_v : WireR.outR n p (RS.rCh n p) ≤ 2 ^ (219 * vA2 n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have h := W1k.ocR_le n p (RS.rCh n p) (Prm.J n) le_rfl
  have hJ := (envV' n p).2.1
  set V := WireM.V n p (RS.rCh n p)
  have h2 : Prm.J n * (330 * (V ^ 5 * 2 ^ n)) ≤ 330 * (V ^ 6 * (2 ^ n) ^ 1) := by
    calc Prm.J n * (330 * (V ^ 5 * 2 ^ n)) ≤ V * (330 * (V ^ 5 * 2 ^ n)) := Nat.mul_le_mul_right _ hJ
      _ = 330 * (V ^ 6 * (2 ^ n) ^ 1) := by ring
  have h3 := h2.trans (poly_v n p (a := 6) (b := 1) (c := 330) (by norm_num))
  have h4 : WireR.nIn n p (RS.rCh n p) + 3 ≤ 2 ^ (218 * vA2 n p) :=
    pw_add hv (nInR_v n p) (pw_const hv (show 3 ≤ 2 ^ 2 by norm_num)) (c := 217) (d := 218) le_rfl (by norm_num)
      (by norm_num)
  have := pw_add hv h4 h3 (c := 218) (d := 219) le_rfl (by norm_num) (by norm_num)
  show WireR.oc n p (RS.rCh n p) (Prm.J n) ≤ _
  omega

end Nums

/-! ### Theorem A.2 at `Zw = vA2`, every budget -/

theorem nT_Mv (n p : ℕ) : WireT.nT n p (RS.rCh n p) ≤ Mv n p := le_Mv (nT_v n p) (by norm_num)
theorem nInR_Mv (n p : ℕ) : WireR.nIn n p (RS.rCh n p) ≤ Mv n p := le_Mv (nInR_v n p) (by norm_num)
theorem nC_Mv (n p : ℕ) : WireC.nC n p (RS.rCh n p) ≤ Mv n p := le_Mv (nC_v n p) (by norm_num)
theorem nInq_Mv (n p : ℕ) : WireQ.nInq n p ≤ Mv n p := le_Mv (nInq_v n p) (by norm_num)

/-- **The terminal source within `vA2`** (template `src1N`, `c = 226`), at every budget. -/
theorem src1L_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenSrc1 Bd) (T : ℕ) :
    SrcInL Bd vA2 (fun n p _ => WireT.src1 n p (RS.rCh n p)) (fun n p _ => WireT.nT n p (RS.rCh n p)) T :=
  srcL_of_v W1kSrc.src1N (fun n p _ => W1kSrc.envSrc1 n p (RS.rCh n p))
    (fun n p _ _ q _ => W1kSrc.src1N_eval (W1kSrc.src1OK_envSrc1 n p (RS.rCh n p)) q) (fun g hg => h T g hg)
    (W12j.envOKA_envSrc1 T) (fun n p _ _ => envSrc1_v n p) (fun n p _ _ => nT_Mv n p)

/-- **The row source within `vA2`** (template `srcRWN`, `c = 228`), at every budget. -/
theorem srcRL_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenSrcR Bd) (T : ℕ) :
    SrcInL Bd vA2 (fun n p _ => WireR.srcR n p (RS.rCh n p)) (fun n p _ => WireR.nIn n p (RS.rCh n p)) T :=
  srcL_of_v W1kSrc.srcRWN (fun n p _ => W1kSrc.envSrcR n p (RS.rCh n p))
    (fun n p _ _ q _ => W1kSrc.srcRWN_eval (W1kSrc.srcROK_envSrcR n p (RS.rCh n p)) q) (fun g hg => h T g hg)
    (W12j.envOKA_envSrcR T) (fun n p _ _ => envSrcR_v n p) (fun n p _ _ => nInR_Mv n p)

/-- **The column source within `vA2`** (template `srcCN`, `c = 226`), at every budget, `T ≥ 6`. -/
theorem srcCL_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenSrcC Bd) (T : ℕ) (hT : 6 ≤ T) :
    SrcInL Bd vA2 (fun n p _ => WireC.srcC n p (RS.rCh n p)) (fun n p _ => WireC.nC n p (RS.rCh n p)) T :=
  srcL_of_v W1kSrcC.srcCN (fun n p _ => W1kSrcC.envSrcC n p (RS.rCh n p))
    (fun n p _ _ _ hq => W1kSrcC.srcCN_eval (W1kSrcC.srcCOK_envSrcC n p (RS.rCh n p)) hq)
    (fun g hg => h T hT g hg) (W12j.envOKA_envSrcC T hT) (fun n p _ _ => envSrcC_v n p) (fun n p _ _ => nC_Mv n p)

/-- **The permutation source within `vA2`** (template `srcQN`, `c = 454`), at every budget with a generator of
`envSrcQ`, `T ≥ 3`. -/
theorem srcQL_of {Bd : ℕ → ℕ → ℕ} {T : ℕ} (hT : 3 ≤ T)
    (h : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (fun n p _ => PermQT.envSrcQ n p (RS.rCh n p)) g T) :
    SrcInL Bd vA2 (fun n p _ => WireQ.srcQ n p (RS.rCh n p)) (fun n p _ => WireQ.nInq n p) T :=
  srcL_of_v PermQT.srcQN (fun n p _ => PermQT.envSrcQ n p (RS.rCh n p))
    (fun n p _ _ _ hq => PermQT.srcQN_eval (PermQT.srcOK_envSrcQ n p (RS.rCh n p)) hq) h
    (W12bOK.envOKA_envSrcQ' T hT) (fun n p _ _ => envSrcQ_v n p) (fun n p _ _ => nInq_Mv n p)

/-- **The numbers of the terminal slot `STA` within `vA2`** (`c = 221`), at every budget. -/
theorem numsTAL_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1m.STA) (T : ℕ) :
    NumsInL Bd vA2 3 (fun n p Uin j => [W1m.STA.W n p Uin, W1m.STA.nIn n p Uin, W1m.STA.uo n p Uin].getD j 0) T :=
  numsL3_of_v h (fun n p _ _ => ⟨le_Mv (WTA_v n p) (by norm_num), nT_Mv n p, le_Mv (outTA_v n p) (by norm_num)⟩) T

/-- **The numbers of the column slot `SCA` within `vA2`** (`c = 221`), at every budget. -/
theorem numsCAL_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1m.SCA) (T : ℕ) :
    NumsInL Bd vA2 3 (fun n p Uin j => [W1m.SCA.W n p Uin, W1m.SCA.nIn n p Uin, W1m.SCA.uo n p Uin].getD j 0) T :=
  numsL3_of_v h (fun n p _ _ => ⟨le_Mv (WWA_v n p) (by norm_num), nC_Mv n p, le_Mv (outCA_v n p) (by norm_num)⟩) T

/-- **The numbers of the row stage `SRB` within `vA2`** (`c = 221`), at every budget. -/
theorem numsRBL_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1m.SRB) (T : ℕ) :
    NumsInL Bd vA2 3 (fun n p Uin j => [W1m.SRB.W n p Uin, W1m.SRB.nIn n p Uin, W1m.SRB.uo n p Uin].getD j 0) T :=
  numsL3_of_v h (fun n p _ _ => ⟨le_Mv (WWrS_v n p) (by norm_num), nInR_Mv n p, le_Mv (outR_v n p) (by norm_num)⟩) T

theorem tQ_cdA (j : ℕ) (hj : j < 3) : ((W12j.tQ j).cdA []).1 + 16 * ((W12j.tQ j).cdA []).2 ≤ 34 := by
  interval_cases j <;> decide

/--
 **The numbers of the permutation stage within `vA2`** (`tQ` over `envQ`, `c = 34`;
`envQ_v`), at every budget with a generator of `envQ`, `T ≥ 2`.
-/
theorem numsQL_envQ {Bd : ℕ → ℕ → ℕ} {T : ℕ} (hT : 2 ≤ T)
    (h : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (fun n p _ => PermQT.envQ n p) g T) :
    NumsInL Bd vA2 3 (fun n p Uin j => [W1m.SQ.W n p Uin, W1m.SQ.nIn n p Uin, W1m.SQ.uo n p Uin].getD j 0) T :=
  numsL_mk W12j.tQ (fun n p _ => PermQT.envQ n p) (fun n p _ _ j hj => W12j.tQ_eval n p j hj) h
    (W12bOK.envOKA_envQ' T hT) ⟨34, fun n p _ _ j hj =>
      NE.lt_mono (Nat.mul_le_mul_right _ (tQ_cdA j hj))
        (NE.lt_of_pow (a := 16) (Z := vA2 n p) (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p) (W12f.envQ_v n p).1 (BndCD.nil _) (W12j.tQ j))⟩

/--
 **The source and number fields of `TStageInV2L` for the four later stages of Theorem A.2 at `BdA2`,
`Zw = vA2`**, at one table count `T ≥ 6`, from the target generator statements at `BdA2` (`envA2_all`
with the index-width bound).
-/
theorem envA2_allL (hfit : W1jB.BdG_fit) (hQ : W1jB.GenQ) (hSQ : W1jB.GenSrcQ)
    (h1 : W12jG.GenSrc1 D12.BdA2) (hR : W12jG.GenSrcR D12.BdA2) (hC : W12jG.GenSrcC D12.BdA2)
    (nTA : W12jG.GenNums3 D12.BdA2 W1m.STA) (nCA : W12jG.GenNums3 D12.BdA2 W1m.SCA)
    (nRB : W12jG.GenNums3 D12.BdA2 W1m.SRB) (T : ℕ) (hT : 6 ≤ T) :
    SrcInL D12.BdA2 vA2 W1m.STA.src W1m.STA.nIn T ∧ SrcInL D12.BdA2 vA2 W1m.SCA.src W1m.SCA.nIn T ∧
    SrcInL D12.BdA2 vA2 W1m.SRB.src W1m.SRB.nIn T ∧ SrcInL D12.BdA2 vA2 W1m.SQ.src W1m.SQ.nIn T ∧
    NumsInL D12.BdA2 vA2 3
      (fun n p Uin j => [W1m.STA.W n p Uin, W1m.STA.nIn n p Uin, W1m.STA.uo n p Uin].getD j 0) T ∧
    NumsInL D12.BdA2 vA2 3
      (fun n p Uin j => [W1m.SCA.W n p Uin, W1m.SCA.nIn n p Uin, W1m.SCA.uo n p Uin].getD j 0) T ∧
    NumsInL D12.BdA2 vA2 3
      (fun n p Uin j => [W1m.SRB.W n p Uin, W1m.SRB.nIn n p Uin, W1m.SRB.uo n p Uin].getD j 0) T ∧
    NumsInL D12.BdA2 vA2 3
      (fun n p Uin j => [W1m.SQ.W n p Uin, W1m.SQ.nIn n p Uin, W1m.SQ.uo n p Uin].getD j 0) T :=
  ⟨src1L_of h1 T, srcCL_of hC T hT, srcRL_of hR T,
    srcQL_of (by omega) (fun g hg => D12.W12b.genSrcQ_A2 hfit hSQ T (by omega) g hg),
    numsTAL_of nTA T, numsCAL_of nCA T, numsRBL_of nRB T,
    numsQL_envQ (by omega) (fun g hg => D12.W12b.genQ_A2 hfit hQ T (by omega) g hg)⟩

/-!  ### Theorem A.1: the stages within `vA2` (stronger than A.1 width `Tb`) -/

section NumsA1

variable (n p : ℕ)

theorem V2_v {x : ℕ} (h : x ≤ 256 * (WireM.V n p (RS.rCh n p) * WireM.V n p (RS.rCh n p))) :
    x ≤ 2 ^ (64 * vA2 n p) := by
  have e : 256 * (WireM.V n p (RS.rCh n p) * WireM.V n p (RS.rCh n p)) =
      256 * (WireM.V n p (RS.rCh n p) ^ 2 * (2 ^ n) ^ 0) := by ring
  exact (h.trans e.le).trans (poly_v n p (a := 2) (b := 0) (c := 256) (by norm_num))

theorem WT_v : WireT.WT n p (RS.rCh n p) ≤ 2 ^ (64 * vA2 n p) := V2_v n p (WireM.WTW_le n p _)
theorem WW_v : WireC.WW n p (RS.rCh n p) ≤ 2 ^ (64 * vA2 n p) := V2_v n p (WireC.WWW_le n p _)
theorem WWr_v : WireR.WWr n p (RS.rCh n p) ≤ 2 ^ (64 * vA2 n p) := V2_v n p (WireR.WWr_le n p _)

/--  `o_T < n_T + |progT| ≤ stH ≤ 5140 V⁶` (the package's `outT_lt`, `stT_le`, `stH_ge'`). -/
theorem outT_v : WireT.outT n p (RS.rCh n p) ≤ 2 ^ (132 * vA2 n p) := by
  have h1 := WireT.outT_lt n p (RS.rCh n p)
  have h2 := W12f.stH_ge' (WireT.WT n p (RS.rCh n p)) (WireT.nT n p (RS.rCh n p)) (WireT.progT n p (RS.rCh n p))
  have h3 := W1k.stT_le n p (RS.rCh n p)
  have e : 5140 * WireM.V n p (RS.rCh n p) ^ 6 = 5140 * (WireM.V n p (RS.rCh n p) ^ 6 * (2 ^ n) ^ 0) := by ring
  have h4 : 5140 * (WireM.V n p (RS.rCh n p) ^ 6 * (2 ^ n) ^ 0) ≤ 2 ^ (132 * vA2 n p) :=
    poly_v n p (a := 6) (b := 0) (c := 5140) (by norm_num)
  omega

/--  `o_C = oc J ≤ n_C + 2 + J · 243 V N²` (`ocC_le`). -/
theorem outC_v : WireC.outC n p (RS.rCh n p) ≤ 2 ^ (218 * vA2 n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have h := W1k.ocC_le n p (RS.rCh n p) (Prm.J n) le_rfl
  have hJ := (envV' n p).2.1
  set V := WireM.V n p (RS.rCh n p)
  have h2 : Prm.J n * (243 * (V * (2 ^ n) ^ 2)) ≤ 243 * (V ^ 2 * (2 ^ n) ^ 2) := by
    calc Prm.J n * (243 * (V * (2 ^ n) ^ 2)) ≤ V * (243 * (V * (2 ^ n) ^ 2)) := Nat.mul_le_mul_right _ hJ
      _ = 243 * (V ^ 2 * (2 ^ n) ^ 2) := by ring
  have h3 := h2.trans (poly_v n p (a := 2) (b := 2) (c := 243) (by norm_num))
  have h4 : WireC.nC n p (RS.rCh n p) + 2 ≤ 2 ^ (217 * vA2 n p) :=
    pw_add hv (nC_v n p) (pw_const hv (show 2 ≤ 2 ^ 1 by norm_num)) (c := 216) (d := 217) le_rfl (by norm_num)
      (by norm_num)
  have := pw_add hv h4 h3 (c := 217) (d := 218) le_rfl (by norm_num) (by norm_num)
  show WireC.oc n p (RS.rCh n p) (Prm.J n) ≤ _
  omega

/-- `o_q = n_in + J B_q ≤ 2^{51 vA2}`. -/
theorem outq_v : WireQ.outq n p ≤ 2 ^ (51 * vA2 n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  obtain ⟨-, hJ, -, -, -, -, -, -, h1⟩ := envV' n p
  set V := WireM.V n p (RS.rCh n p)
  have e : WireQ.outq n p = WireQ.nInq n p + Prm.J n * (2 * 2 ^ n + 7) := rfl
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : Prm.J n * (2 * 2 ^ n + 7) ≤ 9 * (V ^ 1 * (2 ^ n) ^ 1) := by
    rw [pow_one, pow_one]
    calc Prm.J n * (2 * 2 ^ n + 7) ≤ V * (9 * 2 ^ n) := Nat.mul_le_mul hJ (by omega)
      _ = 9 * (V * 2 ^ n) := by ring
  have h3 := h2.trans (poly_v n p (a := 1) (b := 1) (c := 9) (by norm_num))
  have := pw_add hv (nInq_v n p) h3 (c := 50) (d := 51) le_rfl (by norm_num) (by norm_num)
  rw [e]; exact this

theorem Wq_v : WireQ.Wq n p ≤ 2 ^ (17 * vA2 n p) := by
  obtain ⟨-, -, -, -, -, -, -, hWh, -, -⟩ := W1k.envV n p (RS.rCh n p)
  exact V_v' n p hWh

end NumsA1

/-- **The numbers of A.1's terminal stage `ST` within `vA2`** (`c = 221`), at every budget. -/
theorem numsTL_v {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1k.ST) (T : ℕ) :
    NumsInL Bd vA2 3 (fun n p Uin j => [W1k.ST.W n p Uin, W1k.ST.nIn n p Uin, W1k.ST.uo n p Uin].getD j 0) T :=
  numsL3_of_v h (fun n p _ _ => ⟨le_Mv (WT_v n p) (by norm_num), nT_Mv n p, le_Mv (outT_v n p) (by norm_num)⟩) T

/-- **The numbers of A.1's column stage `SC` within `vA2`**, at every budget. -/
theorem numsCL_v {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1k.SC) (T : ℕ) :
    NumsInL Bd vA2 3 (fun n p Uin j => [W1k.SC.W n p Uin, W1k.SC.nIn n p Uin, W1k.SC.uo n p Uin].getD j 0) T :=
  numsL3_of_v h (fun n p _ _ => ⟨le_Mv (WW_v n p) (by norm_num), nC_Mv n p, le_Mv (outC_v n p) (by norm_num)⟩) T

/-- **The numbers of A.1's row stage `SR` within `vA2`**, at every budget. -/
theorem numsRL_v {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1k.SR) (T : ℕ) :
    NumsInL Bd vA2 3 (fun n p Uin j => [W1k.SR.W n p Uin, W1k.SR.nIn n p Uin, W1k.SR.uo n p Uin].getD j 0) T :=
  numsL3_of_v h (fun n p _ _ => ⟨le_Mv (WWr_v n p) (by norm_num), nInR_Mv n p, le_Mv (outR_v n p) (by norm_num)⟩) T

/-- **The numbers of A.1's permutation stage `SQ` within `vA2`** (from `envN3 SQ`), at every budget. -/
theorem numsQ1L_v {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1k.SQ) (T : ℕ) :
    NumsInL Bd vA2 3 (fun n p Uin j => [W1k.SQ.W n p Uin, W1k.SQ.nIn n p Uin, W1k.SQ.uo n p Uin].getD j 0) T :=
  numsL3_of_v h (fun n p _ _ => ⟨le_Mv (Wq_v n p) (by norm_num), nInq_Mv n p, le_Mv (outq_v n p) (by norm_num)⟩) T

/-- **The source and number fields of the four later stages of Theorem A.1 at `BdA1 k`, index width `vA2`**
(stronger than A.1's `Tb`), at one table count `T ≥ 6`, from the target generator statements at `BdA1 k`. -/
theorem envA1_allV (k : ℕ)
    (h1 : W12jG.GenSrc1 (W1k.BdA1 k)) (hR : W12jG.GenSrcR (W1k.BdA1 k)) (hC : W12jG.GenSrcC (W1k.BdA1 k))
    (hSQ : ∀ T, 3 ≤ T → ∀ g, 4 ≤ g →
      W1jB.EnvGenZAB (W1k.BdA1 k) (fun n p _ => PermQT.envSrcQ n p (RS.rCh n p)) g T)
    (nT : W12jG.GenNums3 (W1k.BdA1 k) W1k.ST) (nC : W12jG.GenNums3 (W1k.BdA1 k) W1k.SC)
    (nR : W12jG.GenNums3 (W1k.BdA1 k) W1k.SR) (nQ : W12jG.GenNums3 (W1k.BdA1 k) W1k.SQ) (T : ℕ) (hT : 6 ≤ T) :
    SrcInL (W1k.BdA1 k) vA2 W1k.ST.src W1k.ST.nIn T ∧ SrcInL (W1k.BdA1 k) vA2 W1k.SC.src W1k.SC.nIn T ∧
    SrcInL (W1k.BdA1 k) vA2 W1k.SR.src W1k.SR.nIn T ∧ SrcInL (W1k.BdA1 k) vA2 W1k.SQ.src W1k.SQ.nIn T ∧
    NumsInL (W1k.BdA1 k) vA2 3
      (fun n p Uin j => [W1k.ST.W n p Uin, W1k.ST.nIn n p Uin, W1k.ST.uo n p Uin].getD j 0) T ∧
    NumsInL (W1k.BdA1 k) vA2 3
      (fun n p Uin j => [W1k.SC.W n p Uin, W1k.SC.nIn n p Uin, W1k.SC.uo n p Uin].getD j 0) T ∧
    NumsInL (W1k.BdA1 k) vA2 3
      (fun n p Uin j => [W1k.SR.W n p Uin, W1k.SR.nIn n p Uin, W1k.SR.uo n p Uin].getD j 0) T ∧
    NumsInL (W1k.BdA1 k) vA2 3
      (fun n p Uin j => [W1k.SQ.W n p Uin, W1k.SQ.nIn n p Uin, W1k.SQ.uo n p Uin].getD j 0) T :=
  ⟨src1L_of h1 T, srcCL_of hC T hT, srcRL_of hR T, srcQL_of (by omega) (hSQ T (by omega)),
    numsTL_v nT T, numsCL_v nC T, numsRL_v nR T, numsQ1L_v nQ T⟩

/-!  ### Theorem A.1 at `Zw = Tb` (`ZwA1`) -/

/--
 **The first stage's numbers at every linear width** (`CoreInV2L.nums` at A.1's `Tb` from `NumsInB`;
an instance of `numsL_of_lin`).
-/
theorem coreNumsL_lin {Bd Zw : ℕ → ℕ → ℕ} {T : ℕ} (hZ : ∃ k : ℕ, ∀ n p, n + p + 1 ≤ k * Zw n p)
    (h : W1jB.NumsInB Bd 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T) :
    NumsInL Bd Zw 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T :=
  numsL_of_lin hZ h

/--  **The source and number fields of the four later stages of Theorem A.1 at `BdA1 k`, `Zw = Tb`** (`ZwA1`), at one table count `T ≥ 6`: `envA1_allV` widened (`vA2 ≤ Tb`). -/
theorem envA1_allL (k : ℕ)
    (h1 : W12jG.GenSrc1 (W1k.BdA1 k)) (hR : W12jG.GenSrcR (W1k.BdA1 k)) (hC : W12jG.GenSrcC (W1k.BdA1 k))
    (hSQ : ∀ T, 3 ≤ T → ∀ g, 4 ≤ g →
      W1jB.EnvGenZAB (W1k.BdA1 k) (fun n p _ => PermQT.envSrcQ n p (RS.rCh n p)) g T)
    (nT : W12jG.GenNums3 (W1k.BdA1 k) W1k.ST) (nC : W12jG.GenNums3 (W1k.BdA1 k) W1k.SC)
    (nR : W12jG.GenNums3 (W1k.BdA1 k) W1k.SR) (nQ : W12jG.GenNums3 (W1k.BdA1 k) W1k.SQ) (T : ℕ) (hT : 6 ≤ T) :
    SrcInL (W1k.BdA1 k) (fun n p => Prm.Tb n p) W1k.ST.src W1k.ST.nIn T ∧
    SrcInL (W1k.BdA1 k) (fun n p => Prm.Tb n p) W1k.SC.src W1k.SC.nIn T ∧
    SrcInL (W1k.BdA1 k) (fun n p => Prm.Tb n p) W1k.SR.src W1k.SR.nIn T ∧
    SrcInL (W1k.BdA1 k) (fun n p => Prm.Tb n p) W1k.SQ.src W1k.SQ.nIn T ∧
    NumsInL (W1k.BdA1 k) (fun n p => Prm.Tb n p) 3
      (fun n p Uin j => [W1k.ST.W n p Uin, W1k.ST.nIn n p Uin, W1k.ST.uo n p Uin].getD j 0) T ∧
    NumsInL (W1k.BdA1 k) (fun n p => Prm.Tb n p) 3
      (fun n p Uin j => [W1k.SC.W n p Uin, W1k.SC.nIn n p Uin, W1k.SC.uo n p Uin].getD j 0) T ∧
    NumsInL (W1k.BdA1 k) (fun n p => Prm.Tb n p) 3
      (fun n p Uin j => [W1k.SR.W n p Uin, W1k.SR.nIn n p Uin, W1k.SR.uo n p Uin].getD j 0) T ∧
    NumsInL (W1k.BdA1 k) (fun n p => Prm.Tb n p) 3
      (fun n p Uin j => [W1k.SQ.W n p Uin, W1k.SQ.nIn n p Uin, W1k.SQ.uo n p Uin].getD j 0) T := by
  obtain ⟨s1, sC, sR, sQ, n1, n2, n3, n4⟩ := envA1_allV k h1 hR hC hSQ nT nC nR nQ T hT
  exact ⟨srcL_widen vA2_le_Tb' s1, srcL_widen vA2_le_Tb' sC, srcL_widen vA2_le_Tb' sR, srcL_widen vA2_le_Tb' sQ,
    numsL_widen vA2_le_Tb' n1, numsL_widen vA2_le_Tb' n2, numsL_widen vA2_le_Tb' n3, numsL_widen vA2_le_Tb' n4⟩

end W12q

end IBC

end LinearQuerySynthesis

