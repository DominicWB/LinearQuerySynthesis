import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EnvOKCopy
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.PermV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.GenV2

set_option autoImplicit false

/-! # The cost of the permutation stage and its `TStageInV` -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12f

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 Gen.PrmC

/-- The constant of the permutation stage's template terms (opaque: `szXP progQX` is not to be evaluated). -/
irreducible_def Ksq (c : ℕ) : ℕ := (szXP PermQT.progQX + 1) ^ 2 * 10 ^ 7 * (4 * (4000 * (4004 + c) + 1) ^ 2)

/-- The constant of the permutation stage's cost at index width `c · vA2`. -/
irreducible_def Csq (c : ℕ) : ℕ := 65025 + Ksq c

theorem runSteps_one (q : RT.XP) (E : Env) : runSteps [(q, E, 0)] = (q.eval E []).map (XE.shift 0) := by
  simp [runSteps, Step.xs]

theorem xletsSize_shift (b : ℕ) (xs : List XE) : xletsSize (xs.map (XE.shift b)) = xletsSize xs := by
  simp only [xletsSize, List.map_map]
  congr 1
  exact List.map_congr_left (fun x _ => XE.size_shift b x)

theorem stQ_le_Hw (n p : ℕ) (Uin : UM n p) :
    stH (WireQ.Wq n p) (WireQ.nInq n p) (WireQ.progQ n p) ≤ Hw n p Uin := by
  unfold Hw; omega

/-- **One step from the initial state** (generic in the step, so nothing is evaluated). -/
theorem stepsCostV_single (W Zs Zb Z nIn : ℕ) (st : Step) (h1 : nIn + xletsSize st.xs < 2 ^ Z)
    (h2 : nIn + st.xs.length < 2 ^ Z) :
    stepsCostV W (nIn * W) (nIn * W + 1) Zs Zb [st] (initS W nIn) ≤
      stT W Zs Zb st + (xletsSize st.xs + st.xs.length) * cB Z := by
  have hr : runSteps [st] = st.xs := by simp [runSteps]
  have h := stepsCostV_le W (nIn * W) (nIn * W + 1) Zs Zb Z [st] (initS W nIn)
    (by rw [hr]; exact h1) (by rw [hr]; exact h2)
  rw [hr] at h
  have e : ([st].map (stT W Zs Zb)).sum = stT W Zs Zb st := by simp
  rw [e] at h
  exact h

theorem sq_xs (n p : ℕ) : Step.xs (PermQT.progQX, PermQT.envQ n p, 0) = (WireQ.progQ n p).map (XE.shift 0) := by
  show (PermQT.progQX.eval (PermQT.envQ n p) []).map (XE.shift 0) = _
  rw [PermQT.progQX_eval_envQ]

/-- The let-compile at `254 vA2` (the template traffic at `c · vA2`). -/
theorem sq_a (c n p : ℕ) (Uin : UM n p) :
    stepsCostV (WireQ.Wq n p) (WireQ.nInq n p * WireQ.Wq n p) (WireQ.nInq n p * WireQ.Wq n p + 1) (c * vA2 n p)
        (Prm.Tb n p) [(PermQT.progQX, PermQT.envQ n p, 0)] (initS (WireQ.Wq n p) (WireQ.nInq n p)) ≤
      stT (WireQ.Wq n p) (c * vA2 n p) (Prm.Tb n p) (PermQT.progQX, PermQT.envQ n p, 0) +
        (xletsSize (WireQ.progQ n p) + (WireQ.progQ n p).length) * cB (254 * vA2 n p) := by
  have hxs := sq_xs n p
  have hsz := xletsSize_shift 0 (WireQ.progQ n p)
  have hln : ((WireQ.progQ n p).map (XE.shift 0)).length = (WireQ.progQ n p).length := List.length_map _
  have hst := stH_ge' (WireQ.Wq n p) (WireQ.nInq n p) (WireQ.progQ n p)
  have hHw := stQ_le_Hw n p Uin
  have hlt := Hw_lt_v n p Uin
  have h := stepsCostV_single (WireQ.Wq n p) (c * vA2 n p) (Prm.Tb n p) (254 * vA2 n p) (WireQ.nInq n p)
    (PermQT.progQX, PermQT.envQ n p, 0) (by rw [hxs, hsz]; omega) (by rw [hxs, hln]; omega)
  rw [hxs, hsz, hln] at h
  exact h

/-- The template terms at `(4004 + c) Tb`, the template traffic at `c · vA2`. -/
theorem sq_b (c n p : ℕ) :
    stT (WireQ.Wq n p) (c * vA2 n p) (Prm.Tb n p) (PermQT.progQX, PermQT.envQ n p, 0) ≤
      (szXP PermQT.progQX + 1) ^ 2 * (RT.XP.ob (PermQT.envQ n p) [] PermQT.progQX + WireQ.Wq n p + 1) *
        cB ((4004 + c) * Prm.Tb n p) := by
  have hvT := v_le_Tb n p
  have hT1 : 1 ≤ Prm.Tb n p := by show 1 ≤ 2000 * (n + p + 1); omega
  have hE := W12fE.envQ_ok n p
  have hcv : c * vA2 n p ≤ (4004 + c) * Prm.Tb n p := by
    have : c * vA2 n p ≤ c * Prm.Tb n p := Nat.mul_le_mul_left _ hvT
    nlinarith
  have hbd : bd (Mg n p) (PermQT.progQX.cdA []) < 2 ^ ((4004 + c) * Prm.Tb n p) := by
    rw [PermQT.progQX_cdA]
    exact lt_of_lt_of_le (bd10_lt hT1 le_rfl) (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  exact stT_le (W := WireQ.Wq n p) (Zs := c * vA2 n p) (Zb := Prm.Tb n p) (Z₁ := (4004 + c) * Prm.Tb n p)
    (M := Mg n p) (st := (PermQT.progQX, PermQT.envQ n p, 0)) Nat.one_le_two_pow hE.1 hE.2.1
    (by nlinarith) (Nat.two_pow_pos _) hbd hcv (by nlinarith)

/-- The template terms within `Ksq c · BdA2`. -/
theorem sq_c (c n p : ℕ) :
    (szXP PermQT.progQX + 1) ^ 2 * (RT.XP.ob (PermQT.envQ n p) [] PermQT.progQX + WireQ.Wq n p + 1) *
        cB ((4004 + c) * Prm.Tb n p) ≤ Ksq c * BdA2 n p := by
  have h4 := budget (c := 4004 + c) (K := (szXP PermQT.progQX + 1) ^ 2 * 10 ^ 7) n p
    (x := (szXP PermQT.progQX + 1) ^ 2 * (RT.XP.ob (PermQT.envQ n p) [] PermQT.progQX + WireQ.Wq n p + 1))
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (sq_ob_le n p))
  rw [Ksq_def]
  exact h4

/-- The let-compile within `65025 · sz · cB vA2`. -/
theorem sq_d (n p : ℕ) :
    (xletsSize (WireQ.progQ n p) + (WireQ.progQ n p).length) * cB (254 * vA2 n p) ≤
      65025 * (stH (WireQ.Wq n p) (WireQ.nInq n p) (WireQ.progQ n p) * cB (vA2 n p)) := by
  have hst := stH_ge' (WireQ.Wq n p) (WireQ.nInq n p) (WireQ.progQ n p)
  have h5 := cB_mul_le' 254 (vA2 n p)
  calc (xletsSize (WireQ.progQ n p) + (WireQ.progQ n p).length) * cB (254 * vA2 n p)
      ≤ stH (WireQ.Wq n p) (WireQ.nInq n p) (WireQ.progQ n p) * ((254 + 1) ^ 2 * cB (vA2 n p)) :=
        Nat.mul_le_mul (by omega) h5
    _ = 65025 * (stH (WireQ.Wq n p) (WireQ.nInq n p) (WireQ.progQ n p) * cB (vA2 n p)) := by ring

/-- **The cost of the permutation stage, its stage cost at every index width `c · vA2`.** -/
theorem sq_cost_c (c n p : ℕ) (Uin : UM n p) :
    stepsCostV (SQv.W n p Uin) (SQv.nIn n p Uin * SQv.W n p Uin) (SQv.nIn n p Uin * SQv.W n p Uin + 1)
        (c * vA2 n p) (Prm.Tb n p) [(PermQT.progQX, PermQT.envQ n p, 0)] (initS (SQv.W n p Uin) (SQv.nIn n p Uin)) ≤
      Csq c * (((SQv.circ n p Uin).length + SQv.sz n p Uin) * cB (vA2 n p) + BdA2 n p) := by
  have ha := sq_a c n p Uin
  have hb := sq_b c n p
  have hc := sq_c c n p
  have hd := sq_d n p
  have hX : stH (WireQ.Wq n p) (WireQ.nInq n p) (WireQ.progQ n p) * cB (vA2 n p) ≤
      ((SQv.circ n p Uin).length + SQv.sz n p Uin) * cB (vA2 n p) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hC : Csq c = 65025 + Ksq c := Csq_def c
  generalize ((SQv.circ n p Uin).length + SQv.sz n p Uin) * cB (vA2 n p) = X at hX ⊢
  have f1 : 65025 * X ≤ Csq c * X := Nat.mul_le_mul_right _ (by omega)
  have f2 : Ksq c * BdA2 n p ≤ Csq c * BdA2 n p := Nat.mul_le_mul_right _ (by omega)
  have h7 : 65025 * (stH (WireQ.Wq n p) (WireQ.nInq n p) (WireQ.progQ n p) * cB (vA2 n p)) ≤ 65025 * X :=
    Nat.mul_le_mul_left _ hX
  rw [Nat.mul_add]
  exact le_trans ha (by omega)

/--  The cost at `vA2` itself. -/
theorem sq_cost (n p : ℕ) (Uin : UM n p) :
    stepsCostV (SQv.W n p Uin) (SQv.nIn n p Uin * SQv.W n p Uin) (SQv.nIn n p Uin * SQv.W n p Uin + 1) (vA2 n p)
        (Prm.Tb n p) [(PermQT.progQX, PermQT.envQ n p, 0)] (initS (SQv.W n p Uin) (SQv.nIn n p Uin)) ≤
      Csq 1 * (((SQv.circ n p Uin).length + SQv.sz n p Uin) * cB (vA2 n p) + BdA2 n p) := by
  have h := sq_cost_c 1 n p Uin
  rw [one_mul] at h
  exact h

/--  `EnvOKA` of the permutation stage's environment (`envQ_ok`, `c = 4·10⁶`). -/
theorem envQ_okA : type_of% @_root_.LinearQuerySynthesis.IBC.W12bOK.envOKA_envQ' :=
  @_root_.LinearQuerySynthesis.IBC.W12bOK.envOKA_envQ'

/-- Auxiliary specification `sq_tStageInV`. -/
theorem sq_tStageInV (T : ℕ) (hT : 2 ≤ T)
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => PermQT.envQ n p) g T)
    (hsrc : W1jB.SrcInGB BdA2 SQv.src SQv.nIn T)
    (hnums : W1jB.NumsInB BdA2 3 (fun n p Uin j => [SQv.W n p Uin, SQv.nIn n p Uin, SQv.uo n p Uin].getD j 0) T) :
    TStageInV BdA2 vA2 SQv T where
  tmpl := ⟨PermQT.progQX, fun n p _ => PermQT.envQ n p, fun n p _ _ => PermQT.progQX_eval_envQ n p, hgen,
    _root_.LinearQuerySynthesis.IBC.W12bOK.envOKA_envQ' T hT,
    ⟨4004, fun n p _ _ => sq_ltv n p⟩, ⟨Csq 1, fun n p Uin _ => sq_cost n p Uin⟩⟩
  src := hsrc
  nums := hnums
  ok := fun n p _ _ => WireQ.progQ_ok n p
  srcLt := fun _ _ _ _ _ hk => WireQ.srcQ_lt hk
  uoLt := fun n p _ _ => by
    show WireQ.outq n p < WireQ.nInq n p + (WireQ.progQ n p).length
    rw [WireQ.progQ_length]; unfold WireQ.outq; omega
  W := ⟨11182, fun n p _ _ => ⟨by show 1 ≤ PrmB.Wh n p; unfold PrmB.Wh; omega, GateX.Wh_le n p⟩⟩


/-- Auxiliary specification `sq_tStageInV2`. -/
theorem sq_tStageInV2 (T : ℕ) (hT : 2 ≤ T)
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => PermQT.envQ n p) g T)
    (hsrc : W1jB.SrcInGB BdA2 SQv.src SQv.nIn T)
    (hnums : W1jB.NumsInB BdA2 3 (fun n p Uin j => [SQv.W n p Uin, SQv.nIn n p Uin, SQv.uo n p Uin].getD j 0) T) :
    TStageInV2 BdA2 vA2 SQv T :=
  have h := sq_tStageInV T hT hgen hsrc hnums
  { tmpl := ⟨PermQT.progQX, fun n p _ => PermQT.envQ n p, fun n p _ _ => PermQT.progQX_eval_envQ n p, hgen,
      _root_.LinearQuerySynthesis.IBC.W12bOK.envOKA_envQ' T hT, ⟨4004, fun n p _ _ => sq_ltv n p⟩, ⟨4004, Csq 4004, fun n p Uin _ => sq_cost_c 4004 n p Uin⟩⟩
    src := h.src
    nums := h.nums
    ok := fun n p Uin hA => h.ok n p Uin hA.admW
    srcLt := fun n p Uin hA => h.srcLt n p Uin hA.admW
    uoLt := fun n p Uin hA => h.uoLt n p Uin hA.admW
    W := by
      obtain ⟨c,hc⟩ := h.W
      exact ⟨c,fun n p Uin hA => hc n p Uin hA.admW⟩ }

end W12f

end IBC

end LinearQuerySynthesis

