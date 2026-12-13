import LinearQuerySynthesis.Consistency.Generation.Camp.W12j.SrcJ
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.F1bZSide
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1V
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.HstA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.FirstCost
import LinearQuerySynthesis.Consistency.Generation.Camp.W1n.ObA1

set_option autoImplicit false

/-!
# `A1` four later stages in `TStageInV2W` form

The two-width bound is `xpLtV_of_cdA_nil`; the cost input is `stepsCostV_le` (template terms
`stT_le`, let-compile at `cs · Tb`).

Instances at `(BdA1 12, ZwA1)`: `tStageInV2W_ST`, `_SC`, `_SR`, `_SQ`, each from the remaining inputs
`gen`, `okE`, `src`, `nums` (`StageRestV`); `srcLt` is the package's.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i D12 W12l


/-- `C · (2^(a m))^D < 2^((a D + C) m)` for `m ≥ 1`. -/
theorem bd_pow_lt {a m C D Z : ℕ} (hm : 1 ≤ m) (hZ : (a * D + C) * m ≤ Z) : bd (2 ^ (a * m)) (C, D) < 2 ^ Z := by
  show C * (2 ^ (a * m)) ^ D < 2 ^ Z
  rw [← pow_mul]
  have hC : C < 2 ^ C := Nat.lt_two_pow_self
  have hle : C + a * m * D ≤ Z := by
    have : C ≤ C * m := Nat.le_mul_of_pos_right C hm
    nlinarith
  calc C * 2 ^ (a * m * D) < 2 ^ C * 2 ^ (a * m * D) := Nat.mul_lt_mul_of_pos_right hC (Nat.two_pow_pos _)
    _ = 2 ^ (C + a * m * D) := by rw [pow_add]
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hle

private theorem adm_exists (n p : ℕ) : ∃ U0 : UM n p, AddrP.Adm n p U0 := by
  let e := Prm.inExp n p
  refine ⟨fun i j => if i = j then ⟨(2 ^ e : ℕ), 0⟩ else ⟨0, 0⟩, 1, fun i j => ?_⟩
  have h0 : (⟨(2 ^ e : ℕ), 0⟩ : DyC e).toC = 1 := by
    apply Complex.ext
    · rw [DyC.toC_re, Complex.one_re, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
      exact div_self (pow_ne_zero e (by norm_num))
    · rw [DyC.toC_im, Complex.one_im, Int.cast_zero, zero_div]
  have h1 : (⟨0, 0⟩ : DyC e).toC = 0 := by
    apply Complex.ext
    · rw [DyC.toC_re, Complex.zero_re, Int.cast_zero, zero_div]
    · rw [DyC.toC_im, Complex.zero_im, Int.cast_zero, zero_div]
  change ‖(if i = j then (⟨(2 ^ e : ℕ), 0⟩ : DyC e) else ⟨0, 0⟩).toC -
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ _
  by_cases hij : i = j
  · rw [ite_eq_left hij, h0, hij, Matrix.one_apply_eq, sub_self, norm_zero]
    positivity
  · rw [ite_eq_right hij, h1, Matrix.one_apply_ne hij, sub_self, norm_zero]
    positivity

/--  **A source template at the index width `Tb`**, from `SrcInGB` and a size bound on `n_in`. -/
theorem srcInL_of {Bd : ℕ → ℕ → ℕ} {src : (n p : ℕ) → UM n p → ℕ → ℕ} {nIn₂ : (n p : ℕ) → UM n p → ℕ} {T : ℕ}
    (h : W1jB.SrcInGB Bd src nIn₂ T)
    (hn : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → nIn₂ n p Uin < 2 ^ (c * Prm.Tb n p)) :
    SrcInL Bd ZwA1 src nIn₂ T := by
  obtain ⟨t, E, h1, h2, ⟨cE, hcE⟩⟩ := h
  obtain ⟨cn, hcn⟩ := hn
  obtain ⟨a, ha⟩ : ∃ a, a = cE + 2000 * cn := ⟨_, rfl⟩
  obtain ⟨C, D, hCD⟩ : ∃ C D, t.cdA [(1, 1)] = (C, D) := ⟨_, _, rfl⟩
  refine ⟨t, E, h1, h2, ⟨cE, hcE⟩, a * D + C, fun n p Uin hA q hq => ?_⟩
  obtain ⟨hEB, -, -⟩ := hcE n p Uin hA
  have hm : 1 ≤ n + p + 1 := by omega
  have hTb : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  have hM : 2 ^ (cE * (n + p + 1)) ≤ 2 ^ (a * (n + p + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have hEB' := _root_.LinearQuerySynthesis.IBC.W12j.envB_mono hEB hM
  have hq' : q ≤ 2 ^ (a * (n + p + 1)) := by
    have := hcn n p Uin hA
    have : 2 ^ (cn * Prm.Tb n p) ≤ 2 ^ (a * (n + p + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [hTb, ha]; nlinarith)
    omega
  have hB : BndCD (2 ^ (a * (n + p + 1))) [q] [(1, 1)] := by
    refine ⟨rfl, fun i => ?_⟩
    rcases i with _ | i
    · simpa [bd] using hq'
    · simp [bd]
  apply NE.lt_of_cdA Nat.one_le_two_pow hEB'.1 hB t
  rw [hCD]
  exact bd_pow_lt hm (by
    show (a * D + C) * (n + p + 1) ≤ (a * D + C) * Prm.Tb n p
    rw [hTb]; exact Nat.mul_le_mul_left _ (by omega))

/--  **Number templates at the index width `Tb`**, from `NumsInB`. -/
theorem numsInL_of {Bd : ℕ → ℕ → ℕ} {m : ℕ} {f : (n p : ℕ) → UM n p → ℕ → ℕ} {T : ℕ}
    (h : W1jB.NumsInB Bd m f T) : NumsInL Bd ZwA1 m f T := by
  obtain ⟨t, E, h1, h2, ⟨cE, hcE⟩⟩ := h
  obtain ⟨c, hc⟩ : ∃ c, ∀ j < m, cE * ((t j).cdA []).2 + ((t j).cdA []).1 ≤ c := by
    refine ⟨((List.range m).map fun j => cE * ((t j).cdA []).2 + ((t j).cdA []).1).sum, fun j hj => ?_⟩
    exact List.le_sum_of_mem (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  refine ⟨t, E, h1, h2, ⟨cE, hcE⟩, c, fun n p Uin hA j hj => ?_⟩
  obtain ⟨hEB, -, -⟩ := hcE n p Uin hA
  have hm : 1 ≤ n + p + 1 := by omega
  have hTb : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  apply NE.lt_of_cdA Nat.one_le_two_pow hEB.1 (BndCD.nil _) (t j)
  have hcj := hc j hj
  generalize (t j).cdA [] = cd at hcj ⊢
  obtain ⟨C, D⟩ := cd
  exact bd_pow_lt hm (by
    have : (cE * D + C) * (n + p + 1) ≤ c * (n + p + 1) := Nat.mul_le_mul_right _ hcj
    show _ ≤ c * Prm.Tb n p
    rw [hTb]
    have : c * (n + p + 1) ≤ c * (2000 * (n + p + 1)) := Nat.mul_le_mul_left _ (by omega)
    omega)

set_option maxHeartbeats 1000000 in
/-- **The cost input of a one-template stage** at `(c · Tb, Tb)`. -/
theorem stageCostV_le {Bd : ℕ → ℕ → ℕ} {S : TStage} {T : ℕ} {q : RT.XP} {E : (n p : ℕ) → UM n p → Env}
    {K₁ cE cs c : ℕ}
    (heval : ∀ n p Uin, AddrP.AdmW n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin)
    (hcE : ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
      EnvB (E n p Uin) (2 ^ (cE * (n + p + 1))) ∧ (E n p Uin).TabOK ∧
        ∀ t, T ≤ t → ∀ i, (E n p Uin).tz t i = 0 ∧ (E n p Uin).tn t i = 0)
    (hK₁ : ∀ n p Uin, AddrP.AdmW n p Uin →
      (q.ob (E n p Uin) [] + S.W n p Uin + 1) * cB (Prm.Tb n p) ≤
        K₁ * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p))
    (hcs : ∀ n p Uin, AddrP.AdmW n p Uin → (S.circ n p Uin).length + S.sz n p Uin < 2 ^ (cs * Prm.Tb n p))
    (hc : c = cE * (q.cdA []).2 + (q.cdA []).1 + cs + 1)
    (hbd : ∀ n p Uin, AddrP.AdmW n p Uin → bd (2 ^ (cE * (n + p + 1))) (q.cdA []) < 2 ^ (c * Prm.Tb n p)) :
    ∀ n p Uin, AddrP.AdmW n p Uin →
      stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1)
          (c * ZwA1 n p) (Prm.Tb n p) [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        ((szXP q + 1) ^ 2 * c ^ 2 * K₁ + (cs + 1) ^ 2) *
          (((S.circ n p Uin).length + S.sz n p Uin) * cB (ZwA1 n p) + Bd n p) := by
  intro n p Uin hA
  obtain ⟨hEB, hT, -⟩ := hcE n p Uin hA
  have hTb : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  have hZw : ZwA1 n p = Prm.Tb n p := rfl
  have hS := hcs n p Uin hA
  have hxs : Step.xs (q, E n p Uin, 0) = S.prog n p Uin := by
    simp only [Step.xs, map_xshift_zero, heval n p Uin hA]
  have hrun : runSteps [(q, E n p Uin, 0)] = S.prog n p Uin := by
    rw [runSteps_cons]; simp [runSteps, hxs]
  have hsz' : (S.nIn n p Uin + xletsSize (S.prog n p Uin) + (S.prog n p Uin).length + 1) *
      (S.W n p Uin + 1) = S.sz n p Uin := by
    show _ = stH _ _ _; unfold stH; rw [GenX.xletsProg_length]
  have hL : S.nIn n p Uin + xletsSize (S.prog n p Uin) + (S.prog n p Uin).length + 1 ≤ S.sz n p Uin := by
    rw [← hsz']; exact Nat.le_mul_of_pos_right _ (by omega)
  have hsZ : 2 ^ (cs * Prm.Tb n p) ≤ 2 ^ ((cs + 1) * Prm.Tb n p) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have h1 := W12f.stepsCostV_le (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1)
    (c * Prm.Tb n p) (Prm.Tb n p) ((cs + 1) * Prm.Tb n p) [(q, E n p Uin, 0)]
    (initS (S.W n p Uin) (S.nIn n p Uin))
    (by rw [hrun]; show S.nIn n p Uin + _ < _; omega) (by rw [hrun]; show S.nIn n p Uin + _ < _; omega)
  rw [hrun] at h1
  have hcT : Prm.Tb n p ≤ c * Prm.Tb n p := Nat.le_mul_of_pos_left _ (by omega)
  have h2 := W12f.stT_le (W := S.W n p Uin) (Zs := c * Prm.Tb n p) (Zb := Prm.Tb n p) (Z₁ := c * Prm.Tb n p)
    (st := (q, E n p Uin, 0)) Nat.one_le_two_pow hEB hT (by rw [hTb]; nlinarith) (Nat.two_pow_pos _)
    (hbd n p Uin hA) le_rfl hcT
  -- rewrite with the equations rather than by unfolding: the kernel check of the unfolding needs
  -- more than 6 GB of memory
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
  have hc1 : 1 ≤ c := by omega
  have hcB : cB (c * Prm.Tb n p) ≤ c ^ 2 * cB (Prm.Tb n p) := cB_mul_le hc1
  have hcs1 : cB ((cs + 1) * Prm.Tb n p) ≤ (cs + 1) ^ 2 * cB (Prm.Tb n p) := cB_mul_le (by omega)
  have htr' := hK₁ n p Uin hA
  show stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1)
      (c * Prm.Tb n p) (Prm.Tb n p) [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
    ((szXP q + 1) ^ 2 * c ^ 2 * K₁ + (cs + 1) ^ 2) *
      (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p)
  obtain ⟨X, hX⟩ : ∃ X, X = ((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p := ⟨_, rfl⟩
  rw [← hX] at htr' ⊢
  have t1 : (szXP q + 1) ^ 2 * (RT.XP.ob (E n p Uin) [] q + S.W n p Uin + 1) * cB (c * Prm.Tb n p) ≤
      (szXP q + 1) ^ 2 * c ^ 2 * K₁ * X := by
    calc (szXP q + 1) ^ 2 * (RT.XP.ob (E n p Uin) [] q + S.W n p Uin + 1) * cB (c * Prm.Tb n p)
        ≤ (szXP q + 1) ^ 2 * (RT.XP.ob (E n p Uin) [] q + S.W n p Uin + 1) * (c ^ 2 * cB (Prm.Tb n p)) :=
          Nat.mul_le_mul_left _ hcB
      _ = (szXP q + 1) ^ 2 * c ^ 2 * ((RT.XP.ob (E n p Uin) [] q + S.W n p Uin + 1) * cB (Prm.Tb n p)) := by
          ring
      _ ≤ (szXP q + 1) ^ 2 * c ^ 2 * (K₁ * X) := Nat.mul_le_mul_left _ htr'
      _ = (szXP q + 1) ^ 2 * c ^ 2 * K₁ * X := by ring
  have t2 : (xletsSize (S.prog n p Uin) + (S.prog n p Uin).length) * cB ((cs + 1) * Prm.Tb n p) ≤
      (cs + 1) ^ 2 * X := by
    have hsX : S.sz n p Uin * cB (Prm.Tb n p) ≤ X := by
      rw [hX]
      have : S.sz n p Uin * cB (Prm.Tb n p) ≤ ((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    calc (xletsSize (S.prog n p Uin) + (S.prog n p Uin).length) * cB ((cs + 1) * Prm.Tb n p)
        ≤ S.sz n p Uin * ((cs + 1) ^ 2 * cB (Prm.Tb n p)) := Nat.mul_le_mul (by omega) hcs1
      _ = (cs + 1) ^ 2 * (S.sz n p Uin * cB (Prm.Tb n p)) := by ring
      _ ≤ (cs + 1) ^ 2 * X := Nat.mul_le_mul_left _ hsX
  have e : ((szXP q + 1) ^ 2 * c ^ 2 * K₁ + (cs + 1) ^ 2) * X =
      (szXP q + 1) ^ 2 * c ^ 2 * K₁ * X + (cs + 1) ^ 2 * X := by ring
  have h2' : W12f.stT (S.W n p Uin) (c * Prm.Tb n p) (Prm.Tb n p) (q, E n p Uin, 0) ≤
      (szXP q + 1) ^ 2 * (RT.XP.ob (E n p Uin) [] q + S.W n p Uin + 1) * cB (c * Prm.Tb n p) := h2
  omega


/-- **A one-template stage in `TStageInV2W` form.** -/
theorem tStageInV2W_of {Bd : ℕ → ℕ → ℕ} {S : TStage} {T : ℕ} (q : RT.XP) (E : (n p : ℕ) → UM n p → Env)
    (heval : ∀ n p Uin, AddrP.AdmW n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin)
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) (hokE : W1jB.EnvOKA E T)
    (htr : ∃ K₁ : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin →
      (q.ob (E n p Uin) [] + S.W n p Uin + 1) * cB (Prm.Tb n p) ≤
        K₁ * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p))
    (hsrc : W1jB.SrcInGB Bd S.src S.nIn T)
    (hnums : W1jB.NumsInB Bd 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T)
    (hok : ∀ n p Uin, AddrP.AdmW n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin))
    (hsrcLt : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ k < S.nIn n p Uin,
      S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length)
    (huoLt : ∀ n p Uin, AddrP.AdmW n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length)
    (hW : ∀ n p Uin, AddrP.AdmW n p Uin → 1 ≤ S.W n p Uin)
    (hsz : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin →
      (S.circ n p Uin).length + S.sz n p Uin < 2 ^ (c * Prm.Tb n p)) :
    TStageInV2W Bd ZwA1 S T := by
  obtain ⟨K₁, hK₁⟩ := htr
  obtain ⟨cE, hcE⟩ := hokE
  obtain ⟨cs, hcs⟩ := hsz
  -- the template width
  obtain ⟨c, hc⟩ : ∃ c, c = cE * (q.cdA []).2 + (q.cdA []).1 + cs + 1 := ⟨_, rfl⟩
  have hbd : ∀ n p Uin, AddrP.AdmW n p Uin → bd (2 ^ (cE * (n + p + 1))) (q.cdA []) < 2 ^ (c * Prm.Tb n p) := by
    intro n p Uin hA
    have hTb : Prm.Tb n p = 2000 * (n + p + 1) := rfl
    generalize hq : q.cdA [] = cd at hc ⊢
    obtain ⟨C, D⟩ := cd
    exact bd_pow_lt (by omega) (by dsimp only at hc; rw [hTb, hc]; nlinarith)
  have hnIn : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → S.nIn n p Uin < 2 ^ (c * Prm.Tb n p) := by
    refine ⟨cs, fun n p Uin hA => ?_⟩
    have h1 := hcs n p Uin hA
    have h2 : S.nIn n p Uin + (S.prog n p Uin).length ≤ S.sz n p Uin := _root_.LinearQuerySynthesis.IBC.W1k.stH_ge _ _ _
    omega
  refine ⟨⟨q, E, heval, hgen, ⟨cE, hcE⟩, ⟨c, fun n p Uin hA => ?_⟩, c,
      (szXP q + 1) ^ 2 * c ^ 2 * K₁ + (cs + 1) ^ 2, by omega, fun n p Uin hA => ?_⟩,
    srcInL_of hsrc hnIn, numsInL_of hnums, hok, hsrcLt, huoLt, hW⟩
  · -- the two-width bound
    obtain ⟨hEB, -, -⟩ := hcE n p Uin hA
    exact W12f.xpLtV_of_cdA_nil Nat.one_le_two_pow le_rfl hEB.1 hEB q (hbd n p Uin hA) (hbd n p Uin hA)
  · exact stageCostV_le heval hcE hK₁ hcs hc hbd n p Uin hA

/-! ### The four stages of `A1` at `(BdA1 12, ZwA1)` -/

/-- (`srcLt` is the package's `src1_lt`, `srcC_lt`, `srcR_lt`, `srcQ_lt`.) -/
structure StageRestV (Bd : ℕ → ℕ → ℕ) (S : TStage) (E : (n p : ℕ) → UM n p → Env) (T : ℕ) : Prop where
  gen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T
  okE : W1jB.EnvOKA E T
  src : W1jB.SrcInGB Bd S.src S.nIn T
  nums : W1jB.NumsInB Bd 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T

theorem tStageInV2W_ST {T : ℕ} (h : StageRestV (BdA1 12) ST (fun n p _ => WTermT.envWTb n p (RS.rCh n p)) T) :
    TStageInV2W (BdA1 12) ZwA1 ST T := by
  obtain ⟨cs, hcs⟩ := stages_size_A1
  exact tStageInV2W_of WTermT.progTX _ (fun n p _ _ => WTermT.progTX_eval_envWTb n p (RS.rCh n p)) h.gen h.okE
    ⟨_, fun n p Uin _ => W1n.ST_traffic 12 (by norm_num) n p Uin⟩ h.src h.nums
    (fun n p _ _ => WireT.progT_ok n p (RS.rCh n p)) (fun n p Uin _ k hk => WireM.src1_lt (Uin := Uin) hk)
    (fun n p _ _ => let ⟨U0, hU0⟩ := adm_exists n p; W1n.ST_uoLt n p U0 hU0) (fun n p Uin _ => ST_W_pos n p Uin)
    ⟨cs, fun n p _ _ => let ⟨U0, hU0⟩ := adm_exists n p; (hcs n p U0 hU0).1⟩

theorem tStageInV2W_SC {T : ℕ} (h : StageRestV (BdA1 12) SC (fun n p _ => WCT.envCb n p (RS.rCh n p)) T) :
    TStageInV2W (BdA1 12) ZwA1 SC T := by
  obtain ⟨cs, hcs⟩ := stages_size_A1
  exact tStageInV2W_of WCT.progCT _ (fun n p _ _ => WCT.progCTb_eval n p (RS.rCh n p)) h.gen h.okE
    ⟨_, fun n p Uin _ => W1n.SC_traffic 12 (by norm_num) n p Uin⟩ h.src h.nums
    (fun n p _ _ => WireC.progC_ok n p (RS.rCh n p)) (fun n p Uin _ q hq => WireC.srcC_lt (Uin := Uin) hq)
    (fun n p _ _ => let ⟨U0, hU0⟩ := adm_exists n p; W1n.SC_uoLt n p U0 hU0) (fun n p Uin _ => SC_W_pos n p Uin)
    ⟨cs, fun n p _ _ => let ⟨U0, hU0⟩ := adm_exists n p; (hcs n p U0 hU0).2.1⟩

theorem tStageInV2W_SR {T : ℕ} (h : StageRestV (BdA1 12) SR (fun n p _ => WRowT.envWRb n p (RS.rCh n p)) T) :
    TStageInV2W (BdA1 12) ZwA1 SR T := by
  obtain ⟨cs, hcs⟩ := stages_size_A1
  exact tStageInV2W_of WRowT.progRX _ (fun n p _ _ => WRowT.progRX_eval_envWRb n p (RS.rCh n p)) h.gen h.okE
    ⟨_, fun n p Uin _ => W1n.SR_traffic 12 le_rfl n p Uin⟩ h.src h.nums
    (fun n p _ _ => WireR.progR_ok n p (RS.rCh n p)) (fun n p Uin _ q hq => WireR.srcR_lt (Uin := Uin) hq)
    W1n.SR_uoLt (fun n p Uin _ => SR_W_pos n p Uin)
    ⟨cs, fun n p _ _ => let ⟨U0, hU0⟩ := adm_exists n p; (hcs n p U0 hU0).2.2.1⟩

theorem tStageInV2W_SQ {T : ℕ} (h : StageRestV (BdA1 12) SQ (fun n p _ => PermQT.envQ n p) T) :
    TStageInV2W (BdA1 12) ZwA1 SQ T := by
  obtain ⟨cs, hcs⟩ := stages_size_A1
  exact tStageInV2W_of PermQT.progQX _ (fun n p _ _ => PermQT.progQX_eval_envQ n p) h.gen h.okE
    ⟨_, fun n p Uin _ => W1n.SQ_traffic 12 (by norm_num) n p Uin⟩ h.src h.nums
    (fun n p _ _ => WireQ.progQ_ok n p) (fun n p Uin _ q hq => WireQ.srcQ_lt (Uin := Uin) hq)
    (fun n p _ _ => let ⟨U0, hU0⟩ := adm_exists n p; W1n.SQ_uoLt n p U0 hU0) (fun n p Uin _ => SQ_W_pos n p Uin)
    ⟨cs, fun n p _ _ => let ⟨U0, hU0⟩ := adm_exists n p; (hcs n p U0 hU0).2.2.2⟩

/-- **`A1_gen` from `GenOfV2W`, `A1`'s core inputs and the four stages' remaining inputs** (at `k = 12`). -/
theorem A1_of_genOfV2W_rest (hV : GenOfV2W) {T : ℕ} (hcore : CoreInV2L (BdA1 12) ZwA1 T)
    (rT : StageRestV (BdA1 12) ST (fun n p _ => WTermT.envWTb n p (RS.rCh n p)) T)
    (rC : StageRestV (BdA1 12) SC (fun n p _ => WCT.envCb n p (RS.rCh n p)) T)
    (rR : StageRestV (BdA1 12) SR (fun n p _ => WRowT.envWRb n p (RS.rCh n p)) T)
    (rQ : StageRestV (BdA1 12) SQ (fun n p _ => PermQT.envQ n p) T) : A1Stmt :=
  A1_of_genOfV2W hV 12 T ⟨hcore, tStageInV2W_ST rT, tStageInV2W_SC rC, tStageInV2W_SR rR, tStageInV2W_SQ rQ⟩

end W1k

end IBC

end LinearQuerySynthesis

