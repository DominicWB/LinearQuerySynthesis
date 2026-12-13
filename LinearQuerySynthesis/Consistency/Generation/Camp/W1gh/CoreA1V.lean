import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1VStages
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1V
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.FirstA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W1u.Setup

set_option autoImplicit false

/-!
The fields and their sources:

`first_cost_Tb` proves the first-stage cost bound at index width `c · Tb` and budget `BdA1 k` via `QB_cB_le`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gh

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 W12l

/-! ### The numbers at the index width -/

/-- **`NumsInB` gives `NumsInL` at every index width `Zw` with `Tb ≤ d · Zw`** (stronger than needed: any `Bd`,
any `m`, any such `Zw`). -/
theorem numsInL_of_B {Bd Zw : ℕ → ℕ → ℕ} {m : ℕ} {f : (n p : ℕ) → UM n p → ℕ → ℕ} {T : ℕ}
    (hZ : ∃ d : ℕ, ∀ n p, Prm.Tb n p ≤ d * Zw n p) (h : W1jB.NumsInB Bd m f T) : NumsInL Bd Zw m f T := by
  obtain ⟨d, hd⟩ := hZ
  obtain ⟨t, E, h1, h2, h3⟩ := h
  obtain ⟨c, hc⟩ := W1u.uniform_c (Q := fun j c => ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
      ∀ Z, c * Prm.Tb n p ≤ Z → (t j).Lt (E n p Uin) [] Z)
    (fun _ c c' hcc' hQ n p Uin hA Z hZ => hQ n p Uin hA Z (le_trans (Nat.mul_le_mul_right _ hcc') hZ))
    m (fun j _ => W1u.lt_of_okA h3 (t j))
  refine ⟨t, E, h1, h2, h3, c * d, fun n p Uin hA j hj => hc j hj n p Uin hA _ ?_⟩
  calc c * Prm.Tb n p ≤ c * (d * Zw n p) := Nat.mul_le_mul_left _ (hd n p)
    _ = c * d * Zw n p := by ring

/-- `NumsInL` at `A1`'s index width `ZwA1 = Tb`. -/
theorem numsInL_A1_of_B : type_of% @_root_.LinearQuerySynthesis.IBC.W1k.numsInL_of :=
  @_root_.LinearQuerySynthesis.IBC.W1k.numsInL_of

/-! ### The two-width bound of the first stage at `Tb` -/

/-- A step with its numbers below `2^(200 vA2)`, everything below `Mg` and crude bound at most `(431, 3)` has the
two-width bound at `(6009 Tb, 6009 Tb)`. -/
theorem ltvT_of {E : Env} {q : RT.XP} (n p : ℕ) (hs : W12f.NatB E (2 ^ (200 * vA2 n p))) (hb : EnvB E (PrmC.Mg n p))
    (hq : (q.cdA []).1 ≤ 431 ∧ (q.cdA []).2 ≤ 3) : xpLtV E (6009 * Prm.Tb n p) (6009 * Prm.Tb n p) [] q := by
  have hv := W12f.v_le_Tb n p
  have hT : 1 ≤ Prm.Tb n p := by show 1 ≤ 2000 * (n + p + 1); omega
  refine W12f.xpLtV_of_cdA_nil Nat.one_le_two_pow (W12f.Mg_ge n p (by norm_num)) hs hb q ?_ ?_
  · exact lt_of_le_of_lt (bd_mono Nat.one_le_two_pow hq.1 hq.2)
      (W12f.bd431_lt hT (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · exact lt_of_le_of_lt (bd_mono Nat.one_le_two_pow hq.1 hq.2) (W12f.bd431_lt hT le_rfl)

/-- **The two-width bound of every first-stage step at `(6009 Tb, 6009 Tb)`.** -/
theorem first_ltv_Tb (n p : ℕ) (Uin : UM n p) (hA : AddrP.AdmW n p Uin) :
    ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 (6009 * Prm.Tb n p) (6009 * Prm.Tb n p) [] st.1 := by
  intro st hst
  rw [W12f.firstSteps_eq] at hst
  rcases List.mem_cons.1 hst with rfl | hst
  · exact ltvT_of n p (W12f.decW_nat n p) (W12fE.envDecW_ok n p _ (W12fE.rCh_le n p)).1
      (W12f.cdA_ok FirstWT.decWX_cdA (by norm_num) (by norm_num))
  rcases List.mem_cons.1 hst with rfl | hst
  · exact ltvT_of n p (W12f.adW_nat n p _) (W12fE.envAdW_ok n p _ (W12fE.rCh_le n p) Uin hA).1
      (W12f.cdA_ok FirstWT.adWX_cdA (by norm_num) (by norm_num))
  have hok := W12f.chSteps_ok _ _ (W12f.chFit_cut n p _ _ (W12fE.chFit_wire_rCh n p)) st hst
  have hnat := W12f.chSteps_nat _ _ (fun l hl => W12f.chCut_nat n p hl) st hst
  exact ltvT_of n p hnat hok.1 hok.2.2.2

/-! ### The cost of the first stage at index width `c · Tb` within `BdA1 k` -/

/-- The constant of the template terms (opaque). -/
irreducible_def KfT (c : ℕ) : ℕ := W12f.Ksf * 10 ^ 14 * (36 * (12016 + c) ^ 2 * 2000 ^ 4)

/-- The constant of the first stage's cost at index width `c · Tb` (opaque). -/
irreducible_def CfT (c : ℕ) : ℕ := 65025 + KfT c

/-- **The cost of the first stage, its stage cost at every index width `c · Tb`, within `BdA1 k` for every
`k ≥ 5`.** -/
theorem first_cost_Tb (c k : ℕ) (hk : 5 ≤ k) (n p : ℕ) (Uin : UM n p) (hA : AddrP.AdmW n p Uin) :
    stepsCostV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (c * Prm.Tb n p) (Prm.Tb n p) (firstSteps n p Uin)
        (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
      CfT c * (((WireM.gates1 n p (RS.rCh n p) Uin).length +
        stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))) *
          cB (Prm.Tb n p) + BdA1 k n p) := by
  have hrun := W12f.first_run n p Uin
  have hst := W12f.stH_ge' (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))
    (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))
  have hHw := W12f.stP_le_Hw n p Uin
  have hlt := W12f.Hw_lt_v n p Uin
  have hv := W12f.v_pos n p
  have hvT := W12f.v_le_Tb n p
  have hT1 : 1 ≤ Prm.Tb n p := by show 1 ≤ 2000 * (n + p + 1); omega
  -- the let-compile
  have h1 := W12f.stepsCostV_le (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
    (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (c * Prm.Tb n p) (Prm.Tb n p) (254 * vA2 n p)
    (firstSteps n p Uin) (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))
    (by rw [hrun]; show WireP.nIn n p (RS.rCh n p) + _ < _; omega)
    (by rw [hrun]; show WireP.nIn n p (RS.rCh n p) + _ < _; omega)
  rw [hrun] at h1
  -- the template terms at `Z₁ = Zg + c Tb`
  have hZg : PrmC.Zg n p = 12000 * Prm.Tb n p + 16 := rfl
  have hbd : bd (PrmC.Mg n p) (431, 3) < 2 ^ (PrmC.Zg n p + c * Prm.Tb n p) := by
    have := W12f.bd431_lt hT1 (le_refl (PrmC.Mg n p))
    have h2 : 2 ^ (6009 * Prm.Tb n p) ≤ 2 ^ (PrmC.Zg n p + c * Prm.Tb n p) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hok : ∀ st ∈ firstSteps n p Uin, W12f.StepOK (PrmC.Mg n p) (PrmC.Zg n p + c * Prm.Tb n p) st ∧
      (szXP st.1 + 1) ^ 2 ≤ W12f.Ksf :=
    fun st hs => ⟨W12f.stepOK_mono (by omega) (W12f.first_ok n p Uin hA st hs).1,
      (W12f.first_ok n p Uin hA st hs).2⟩
  have h2 := W12f.sum_stT_le (W := PrmB.Wh n p) (Zs := c * Prm.Tb n p) (Zb := Prm.Tb n p) (K := W12f.Ksf)
    Nat.one_le_two_pow (by omega) (by omega) (by omega) hbd (firstSteps n p Uin) hok
  have h3 := W12f.first_ops_le n p Uin
  have hcB : cB (PrmC.Zg n p + c * Prm.Tb n p) ≤ cB ((12016 + c) * Prm.Tb n p) := W12f.cB_mono (by nlinarith)
  have hQB := W1k.QB_cB_le n p (12016 + c) (by omega)
  have hBd : (p + 1) ^ 5 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) ≤ BdA1 k n p := by
    unfold BdA1; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk)
  obtain ⟨O, hO⟩ : ∃ O, O = ((firstSteps n p Uin).map W12f.obS).sum +
      (firstSteps n p Uin).length * (PrmB.Wh n p + 1) := ⟨_, rfl⟩
  rw [← hO] at h2 h3
  have h4 : W12f.Ksf * O * cB (PrmC.Zg n p + c * Prm.Tb n p) ≤ KfT c * BdA1 k n p := by
    calc W12f.Ksf * O * cB (PrmC.Zg n p + c * Prm.Tb n p)
        ≤ W12f.Ksf * (10 ^ 14 * W12f.QB n p) * cB ((12016 + c) * Prm.Tb n p) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) hcB
      _ = W12f.Ksf * 10 ^ 14 * (W12f.QB n p * cB ((12016 + c) * Prm.Tb n p)) := by ring
      _ ≤ W12f.Ksf * 10 ^ 14 * (36 * (12016 + c) ^ 2 * 2000 ^ 4 * ((p + 1) ^ 5 * ((2 ^ n) ^ 3 * (n + 1) ^ 4))) :=
          Nat.mul_le_mul_left _ hQB
      _ ≤ W12f.Ksf * 10 ^ 14 * (36 * (12016 + c) ^ 2 * 2000 ^ 4 * BdA1 k n p) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBd)
      _ = KfT c * BdA1 k n p := by rw [KfT_def]; ring
  -- the let-compile within `65025 stH cB Tb`
  have h6 : (xletsSize (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) +
      (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length) * cB (254 * vA2 n p) ≤
      65025 * (stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) *
        cB (Prm.Tb n p)) := by
    have h := W12f.cB_mul_le' 254 (vA2 n p)
    have h' : cB (vA2 n p) ≤ cB (Prm.Tb n p) := W12f.cB_mono hvT
    calc _ ≤ stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) *
          ((254 + 1) ^ 2 * cB (Prm.Tb n p)) := Nat.mul_le_mul (by omega) (h.trans (Nat.mul_le_mul_left _ h'))
      _ = _ := by ring
  have hC : CfT c = 65025 + KfT c := CfT_def c
  generalize stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) = S
    at h6 ⊢
  have hX : S * cB (Prm.Tb n p) ≤ ((WireM.gates1 n p (RS.rCh n p) Uin).length + S) * cB (Prm.Tb n p) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  generalize ((WireM.gates1 n p (RS.rCh n p) Uin).length + S) * cB (Prm.Tb n p) = X at hX ⊢
  have f1 : 65025 * X ≤ CfT c * X := Nat.mul_le_mul_right _ (by omega)
  have f2 : KfT c * BdA1 k n p ≤ CfT c * BdA1 k n p := Nat.mul_le_mul_right _ (by omega)
  have h7 : 65025 * (S * cB (Prm.Tb n p)) ≤ 65025 * X := Nat.mul_le_mul_left _ hX
  rw [Nat.mul_add]
  exact le_trans h1 (by omega)

/-! ### The first stage's inputs of `A1` on the V path -/

/-- **`CoreInV2L (BdA1 k) ZwA1 T` for every `k ≥ 5`** from the fields of the other units (stronger form:
the target is `k = 12`). -/
theorem coreInV2L_A1_of {k T : ℕ} (hk : 5 ≤ k) (hT : 1 ≤ T) (f1b : F1bV) (f1a : F1aNETmpl)
    (dec : (∀ g, 4 ≤ g → W1jB.EnvGenZAB (BdA1 k) (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T) ∧
      W1jB.EnvOKA (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) T)
    (ad : (∀ g, 4 ≤ g →
        W1jB.EnvGenZAB (BdA1 k) (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T) ∧
      W1jB.EnvOKA (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) T)
    (lv : ∃ BdL : ℕ → ℕ → ℕ, (∀ g, 4 ≤ g → EnvGenLvB BdL g T) ∧
      ∃ C : ℕ, ∀ n p, Prm.J n * BdL n p ≤ C * BdA1 k n p)
    (nums : W1jB.NumsInB (BdA1 k) 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T) :
    CoreInV2L (BdA1 k) ZwA1 T :=
  ⟨hT, f1b, f1a, dec, ad, lv, fun n p => W12fE.chFit_wire_rCh n p, _root_.LinearQuerySynthesis.IBC.W1k.numsInL_of nums,
    ⟨6009, first_ltv_Tb⟩, ⟨1, CfT 1, le_rfl, fun n p Uin hA => first_cost_Tb 1 k hk n p Uin hA⟩⟩

/-- Auxiliary specification `coreInV2L_A1`. -/
theorem coreInV2L_A1 {T : ℕ} (hT : 1 ≤ T) (f1b : F1bV) (f1a : F1aNETmpl)
    (dec : (∀ g, 4 ≤ g → W1jB.EnvGenZAB (BdA1 12) (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T) ∧
      W1jB.EnvOKA (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) T)
    (ad : (∀ g, 4 ≤ g →
        W1jB.EnvGenZAB (BdA1 12) (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T) ∧
      W1jB.EnvOKA (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) T)
    (lv : ∃ BdL : ℕ → ℕ → ℕ, (∀ g, 4 ≤ g → EnvGenLvB BdL g T) ∧
      ∃ C : ℕ, ∀ n p, Prm.J n * BdL n p ≤ C * BdA1 12 n p)
    (nums : W1jB.NumsInB (BdA1 12) 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T) :
    CoreInV2L (BdA1 12) ZwA1 T :=
  coreInV2L_A1_of (by norm_num) hT f1b f1a dec ad lv nums

/-!  ### The `EnvOKA` halves of `dec` and `ad` (`envOKA_envDecW'`, `envOKA_envAdW'` on the copy) -/

theorem envOKA_decW : type_of% @_root_.LinearQuerySynthesis.IBC.W12bOK.envOKA_envDecW' :=
  @_root_.LinearQuerySynthesis.IBC.W12bOK.envOKA_envDecW'

theorem envOKA_adW : type_of% @_root_.LinearQuerySynthesis.IBC.W12bOK.envOKA_envAdW' :=
  @_root_.LinearQuerySynthesis.IBC.W12bOK.envOKA_envAdW'

/-- **Variant with fewer inputs**: at `T ≥ 2` the `EnvOKA` halves of `dec` and `ad` are proved, so only their
generators remain inputs (every `k ≥ 5`). -/
theorem coreInV2L_A1_gen {k T : ℕ} (hk : 5 ≤ k) (hT : 2 ≤ T) (f1b : F1bV) (f1a : F1aNETmpl)
    (dec : ∀ g, 4 ≤ g → W1jB.EnvGenZAB (BdA1 k) (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T)
    (ad : ∀ g, 4 ≤ g →
      W1jB.EnvGenZAB (BdA1 k) (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T)
    (lv : ∃ BdL : ℕ → ℕ → ℕ, (∀ g, 4 ≤ g → EnvGenLvB BdL g T) ∧
      ∃ C : ℕ, ∀ n p, Prm.J n * BdL n p ≤ C * BdA1 k n p)
    (nums : W1jB.NumsInB (BdA1 k) 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T) :
    CoreInV2L (BdA1 k) ZwA1 T :=
  coreInV2L_A1_of hk (by omega) f1b f1a ⟨dec, _root_.LinearQuerySynthesis.IBC.W12bOK.envOKA_envDecW' T (by omega)⟩ ⟨ad, _root_.LinearQuerySynthesis.IBC.W12bOK.envOKA_envAdW' T hT⟩ lv nums

/--  Type check: the core plugs into the target `A1InputsV 12 T`. -/
theorem a1InputsV_of {T : ℕ} (hC : CoreInV2L (BdA1 12) ZwA1 T) (sT : W1k.TStageInV2W (BdA1 12) ZwA1 ST T)
    (sC : W1k.TStageInV2W (BdA1 12) ZwA1 SC T) (sR : W1k.TStageInV2W (BdA1 12) ZwA1 SR T)
    (sQ : W1k.TStageInV2W (BdA1 12) ZwA1 SQ T) : A1InputsV 12 T :=
  ⟨hC, sT, sC, sR, sQ⟩

end W1gh

end IBC

end LinearQuerySynthesis

