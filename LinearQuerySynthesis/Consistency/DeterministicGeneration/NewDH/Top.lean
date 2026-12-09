import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD4
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.YMono
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ah.StmtYwH
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.PassVD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.ShadowY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.StageYW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.TopVD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.Pass
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.Stage
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.KillAddW
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EVC2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.BlocksV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.DefsVH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.GenV2L
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.GenVWH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.HintVH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.PassV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.TopVH
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1V
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Blocks
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.F1bZSide
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Fill
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Fold
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Pass
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Reloc
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.StageB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Top
import LinearQuerySynthesis.Consistency.Generation.Camp.W1u.Setup

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.W11z

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 D11G W12l

set_option maxHeartbeats 600000 in
theorem genOfVD4H_closed : GenOfVD4H := by
  intro Bd Zw T S₁ S₂ S₃ S₄ hFY hC h₁ h₂ h₃ h₄ ⟨csz, hsz⟩ ⟨co, hco⟩ ⟨PZ, KZ, hPZ⟩
  have hM : YMonoY ycm := W11ag.ycm_mono
  have hcH : CoreInV2LH Bd Zw T :=
    ⟨hC.hT, hC.f1b, hC.f1a, hC.dec, hC.ad, hC.lv, hC.chFit, hC.nums, hC.ltv, hC.cost⟩
  obtain ⟨Dc, hDc, hWc⟩ := COKVH.of_in hcH
  obtain ⟨D₁, hD₁, hW₁⟩ := SOKV.of_in h₁
  obtain ⟨D₂, hD₂, hW₂⟩ := SOKV.of_in h₂
  obtain ⟨D₄, hD₄, hW₄⟩ := SOKV.of_in h₄
  -- the third stage and its shadow
  obtain ⟨⟨q₃, E₃, he₃, hg₃, hk₃, ⟨l₃, hl₃⟩, ⟨cs₃, C₃, hcs₃, hC₃⟩⟩, ⟨tS₃, ES₃, hse₃, hsg₃, hso₃, ⟨r₃, hr₃⟩⟩,
    ⟨tN₃, EN₃, hne₃, hng₃, hno₃, ⟨n₃, hn₃⟩⟩, hok₃, hsrc₃, huo₃, hW3, hbc₃⟩ := h₃
  obtain ⟨S₃', hS₃'⟩ : ∃ S, S = shadowS S₃ q₃ E₃ := ⟨_, rfl⟩
  obtain ⟨D₃, hD₃def⟩ : ∃ D : SData, D = ⟨lowY q₃, E₃, tS₃, ES₃, tN₃, EN₃⟩ := ⟨_, rfl⟩
  have hD₃ : SOKV Bd S₃' T D₃ := by
    rw [hS₃', hD₃def]
    exact shadow_sokv he₃ hg₃ hk₃ hse₃ hsg₃ hso₃ hne₃ hng₃ hno₃ hsrc₃ huo₃ hW3
  have hS : ∀ j < 4, SOKV Bd ((sel4 S₁ S₂ S₃' S₄) j) T ((sel4 D₁ D₂ D₃ D₄) j) := by
    intro j hj
    interval_cases j
    exacts [hD₁, hD₂, hD₃, hD₄]
  have hyps : HypsVH Bd T (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) Dc := ⟨hDc, hS⟩
  have hY : ∀ e, StageStmtVYH T (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) S₃ q₃ e 2 := fun e => by
    subst hS₃' hD₃def
    exact stageVYH_holds hFY (by decide) (fun _ _ _ => ⟨rfl, rfl, rfl⟩) he₃ hk₃ hok₃ huo₃ hW3 hbc₃ e
  obtain ⟨hB1, hB2, hB3, hB4, hB5w, hB5x⟩ := blocksHoldVH
  obtain ⟨P1, K1, c1, hP1⟩ := hB1 Bd T (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps
  obtain ⟨Pa, Ka, ca, hPa⟩ := pass_holdsVDH (gL := Lay.gB T Lay.kL0) (gB_mono (by unfold Lay.kL0; omega)) hS
    (first_wrap (hB2 Bd T (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps false))
    (hB3 Bd T (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps)
    (fun j hj _ => stage_wrap (hB4 Bd T (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps false j hj)) (stageY_wrap (hY false))
  obtain ⟨Pb, Kb, cb, hPb⟩ := pass_holdsVDH (gL := Lay.gB T Lay.kL1) (gB_mono (by unfold Lay.kL1; omega)) hS
    (first_wrap (hB2 Bd T (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps true))
    (hB3 Bd T (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps)
    (fun j hj _ => stage_wrap (hB4 Bd T (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps true j hj)) (stageY_wrap (hY true))
  obtain ⟨Pw, Kw, hPw⟩ := hB5w
  obtain ⟨Px, Kx, hPx⟩ := hB5x
  obtain ⟨cf, Cf, hcf1, hCf⟩ := hWc.cost
  obtain ⟨CL, hCL⟩ := hDc.lvB
  obtain ⟨cs₁, C₁, hcs₁, hC₁⟩ := hW₁.cost
  obtain ⟨cs₂, C₂, hcs₂, hC₂⟩ := hW₂.cost
  obtain ⟨cs₄, C₄, hcs₄, hC₄⟩ := hW₄.cost
  obtain ⟨lf, hlf⟩ := hWc.ltv
  obtain ⟨l₁, hl₁⟩ := hW₁.ltv
  obtain ⟨l₂, hl₂⟩ := hW₂.ltv
  obtain ⟨l₄, hl₄⟩ := hW₄.ltv
  obtain ⟨nf, hnf⟩ := hWc.numL
  obtain ⟨n₁, hn₁⟩ := hW₁.numL
  obtain ⟨n₂, hn₂⟩ := hW₂.numL
  obtain ⟨n₄, hn₄⟩ := hW₄.numL
  obtain ⟨r₁, hr₁⟩ := hW₁.srcL
  obtain ⟨r₂, hr₂⟩ := hW₂.srcL
  obtain ⟨r₄, hr₄⟩ := hW₄.srcL
  -- the constants
  obtain ⟨cL, hcL⟩ : ∃ c, c = lf + l₁ + l₂ + l₃ + l₄ := ⟨_, rfl⟩
  obtain ⟨cN, hcN⟩ : ∃ c, c = nf + n₁ + n₂ + n₃ + n₄ + r₁ + r₂ + r₃ + r₄ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (64 + 2 * cL) * (Lay.aL T + 65) := ⟨_, rfl⟩
  have hd64 : 64 ≤ d := by rw [hd]; exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨cz, hcz⟩ : ∃ cz, cz = csz + d + 2 + c1 + ca + cb + cL + cN + cf + cs₁ + cs₂ + cs₃ + cs₄ + co + 2000 * cL + 1 :=
    ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (Ka + Kb + 1) * (cz ^ 2 + cL ^ 2) := ⟨_, rfl⟩
  obtain ⟨cY, hcY⟩ : ∃ c, c = (K1 + KZ + 13) + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 +
      (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx := ⟨_, rfl⟩
  obtain ⟨cD, hcD⟩ : ∃ c, c = (K1 + KZ + 13) * cB (Lay.Zlay T) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ +
      Ka * CL * cB (Lay.Zlay T)) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cB (Lay.Zlay T)) :=
    ⟨_, rfl⟩
  obtain ⟨P1', hP1'⟩ : ∃ P, P = Prog.seq P1 (.seq PZ (tailP cz cL)) := ⟨_, rfl⟩
  refine ⟨genP P1' Pa Pw Pb Px, 3 * (cY + cD), cz, ?_⟩
  intro n p Uin hA
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = cz * Zw n p := ⟨_, rfl⟩
  rw [← hZ]
  have hcz1 : 1 ≤ cz := by omega
  -- the sizes
  obtain ⟨X₀, hX₀⟩ : ∃ X, X = (GwGD S₁ S₂ S₃ S₄ n p Uin).length + HwGD S₁ S₂ S₃ S₄ n p Uin := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 3 * X₀ := ⟨_, rfl⟩
  have hXlt' : X₀ + n + p < 2 ^ (csz * Zw n p) := by rw [hX₀]; exact hsz n p Uin hA
  have hGl := GwGD_length S₁ S₂ S₃ S₄ n p Uin
  have hHw : HwGD S₁ S₂ S₃ S₄ n p Uin = (2 ^ n) ^ 2 + Aw n p + stH₁ n p Uin + S₁.sz n p Uin + S₂.sz n p Uin +
      S₃.sz n p Uin + S₄.sz n p Uin := rfl
  have hb2 : WireM.base2 n p (RS.rCh n p) Uin = Aw n p + (WireM.gates1 n p (RS.rCh n p) Uin).length := rfl
  have hsh : S₃'.sz n p Uin ≤ 2 * S₃.sz n p Uin := by rw [hS₃']; exact shadow_sz_le (he₃ n p Uin hA)
  have hNs : NszD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin = WireM.base2 n p (RS.rCh n p) Uin + stH₁ n p Uin +
      ((S₁.circ n p Uin).length + S₁.sz n p Uin) + ((S₂.circ n p Uin).length + S₂.sz n p Uin) +
      ((S₃.circ n p Uin).length + S₃.sz n p Uin + S₃'.sz n p Uin) +
      ((S₄.circ n p Uin).length + S₄.sz n p Uin) := rfl
  have hb4 : bseD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin 4 = WireM.base2 n p (RS.rCh n p) Uin + (S₁.circ n p Uin).length +
      (S₂.circ n p Uin).length + (S₃.circ n p Uin).length + (S₄.circ n p Uin).length := rfl
  have hNX : NszD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  -- the index width is positive; the machine width and the inputs at it
  have hZw : 1 ≤ Zw n p := by
    rcases Nat.eq_zero_or_pos (Zw n p) with h | h
    · rw [h, Nat.mul_zero, pow_zero] at hXlt'; omega
    · exact h
  have hZwZ : Zw n p ≤ Z := by rw [hZ]; exact Nat.le_mul_of_pos_left _ hcz1
  have hc : ∀ c, c ≤ cz → c ≤ Z := fun c h => le_trans h (by rw [hZ]; exact Nat.le_mul_of_pos_right _ hZw)
  have hcw : ∀ c, c ≤ cz → c * Zw n p ≤ Z := fun c h => by rw [hZ]; exact Nat.mul_le_mul_right _ h
  have hZ7 : 7 ≤ Z := hc 7 (by omega)
  have hnp : n + p < 2 ^ Z := lt_of_lt_of_le (by omega) (pow_mono' (hcw csz (by omega)))
  obtain ⟨Zb, hZbdef⟩ : ∃ Zb, Zb = max Z (cL * Prm.Tb n p) := ⟨_, rfl⟩
  have hZZb : Z ≤ Zb := by rw [hZbdef]; exact le_max_left _ _
  have hLtZ : ∀ c, c ≤ cL → ∀ (E : Env) (q : RT.XP), xpLtV E (c * Zw n p) (c * Prm.Tb n p) [] q →
      xpLtV E Z Zb [] q := fun c hc' E q h =>
    xpLtV_mono (le_trans (Nat.mul_le_mul_right _ hc') (hcw cL (by omega)))
      (le_trans (Nat.mul_le_mul_right _ hc') (by rw [hZbdef]; exact le_max_right _ _)) [] q h
  have hltF : ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 (cL * Zw n p) (cL * Prm.Tb n p) [] st.1 :=
    fun st h => xpLtV_mono (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)) [] st.1
      (hlf n p Uin hA st h)
  have m : ∀ c, c ≤ cL → ∀ (E : Env) (q : RT.XP), xpLtV E (c * Zw n p) (c * Prm.Tb n p) [] q →
      xpLtV E (cL * Zw n p) (cL * Prm.Tb n p) [] q := fun c hc' E q h =>
    xpLtV_mono (Nat.mul_le_mul_right _ hc') (Nat.mul_le_mul_right _ hc') [] q h
  have hlt1 := m l₁ (by omega) _ _ (hl₁ n p Uin hA)
  have hlt2 := m l₂ (by omega) _ _ (hl₂ n p Uin hA)
  have hlt4 := m l₄ (by omega) _ _ (hl₄ n p Uin hA)
  have hltY : ycm.LtY (E₃ n p Uin) (cL * Zw n p) (cL * Prm.Tb n p) q₃ :=
    hM.lt_mono _ _ (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)) (hl₃ n p Uin hA)
  have hF1 : ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 Z Zb [] st.1 :=
    fun st h => hLtZ cL le_rfl _ _ (hltF st h)
  have hQ : ∀ j < 4, j ≠ 2 → xpLtV (((sel4 D₁ D₂ D₃ D₄) j).E n p Uin) Z Zb [] ((sel4 D₁ D₂ D₃ D₄) j).q := by
    intro j hj hj2
    interval_cases j
    · exact hLtZ cL le_rfl _ _ hlt1
    · exact hLtZ cL le_rfl _ _ hlt2
    · exact absurd rfl hj2
    · exact hLtZ cL le_rfl _ _ hlt4
  have hQY : ycm.LtY (((sel4 D₁ D₂ D₃ D₄) 2).E n p Uin) Z Zb q₃ := by
    rw [hD₃def]
    exact hM.lt_mono _ _ (hcw cL (by omega)) (by rw [hZbdef]; exact le_max_right _ _) hltY
  have hNe : ∀ c, c ≤ cz → ∀ (E : Env) (ctx : List ℕ) (t : NE), t.Lt E ctx (c * Zw n p) → t.Lt E ctx Z :=
    fun c hc' E ctx t h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' (hcw c hc')) h
  have hSrc : ∀ j < 4, ∀ q < ((sel4 S₁ S₂ S₃' S₄) j).nIn n p Uin,
      ((sel4 D₁ D₂ D₃ D₄) j).tS.Lt (((sel4 D₁ D₂ D₃ D₄) j).ES n p Uin) [q] Z := by
    intro j hj
    interval_cases j
    · exact fun q hq => hNe r₁ (by omega) _ _ _ (hr₁ n p Uin hA q hq)
    · exact fun q hq => hNe r₂ (by omega) _ _ _ (hr₂ n p Uin hA q hq)
    · rw [hS₃', hD₃def]; exact fun q hq => hNe r₃ (by omega) _ _ _ (hr₃ n p Uin hA q hq)
    · exact fun q hq => hNe r₄ (by omega) _ _ _ (hr₄ n p Uin hA q hq)
  have hNumC : ∀ j < 5, (Dc.tC j).Lt (Dc.EC n p Uin) [] Z :=
    fun j hj => hNe nf (by omega) _ _ _ (hnf n p Uin hA j hj)
  have hNumS : ∀ j < 4, ∀ r < 3, (((sel4 D₁ D₂ D₃ D₄) j).tN r).Lt (((sel4 D₁ D₂ D₃ D₄) j).EN n p Uin) [] Z := by
    intro j hj
    interval_cases j
    · exact fun r hr => hNe n₁ (by omega) _ _ _ (hn₁ n p Uin hA r hr)
    · exact fun r hr => hNe n₂ (by omega) _ _ _ (hn₂ n p Uin hA r hr)
    · rw [hD₃def]; exact fun r hr => hNe n₃ (by omega) _ _ _ (hn₃ n p Uin hA r hr)
    · exact fun r hr => hNe n₄ (by omega) _ _ _ (hn₄ n p Uin hA r hr)
  have hOff : ChOff (chCut n p) Z (Prm.J n) (WireP.oA n p (RS.rCh n p)) :=
    chOff_mono (hcw co (by omega)) _ _ (hco n p)
  have hBig2 : (64 + 2 * cL) * (NszD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin + Lay.aL T + 64) < 2 ^ Z := by
    have h1 : NszD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin + Lay.aL T + 64 ≤ (Lay.aL T + 65) * (X + 1) := by
      have : (Lay.aL T + 65) * (X + 1) = Lay.aL T * X + Lay.aL T + 65 * X + 65 := by ring
      omega
    have h2 : d < 2 ^ d := Nat.lt_two_pow_self
    have h3 : X + 1 ≤ 2 ^ (2 + csz * Zw n p) := by rw [pow_add]; omega
    have h4 : d + (2 + csz * Zw n p) ≤ Z := by
      have e : (csz + d + 2 + c1 + ca + cb + cL + cN + cf + cs₁ + cs₂ + cs₃ + cs₄ + co + 2000 * cL + 1) * Zw n p =
          csz * Zw n p + (d + 2) * Zw n p +
            (c1 + ca + cb + cL + cN + cf + cs₁ + cs₂ + cs₃ + cs₄ + co + 2000 * cL + 1) * Zw n p := by ring
      have : d + 2 ≤ (d + 2) * Zw n p := Nat.le_mul_of_pos_right _ hZw
      rw [hZ, hcz, e]; omega
    have h5 : (64 + 2 * cL) * (NszD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin + Lay.aL T + 64) ≤ d * (X + 1) := by
      rw [hd, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
    calc (64 + 2 * cL) * (NszD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin + Lay.aL T + 64) ≤ d * (X + 1) := h5
      _ < 2 ^ d * (X + 1) := Nat.mul_lt_mul_of_pos_right h2 (by omega)
      _ ≤ 2 ^ d * 2 ^ (2 + csz * Zw n p) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ (d + (2 + csz * Zw n p)) := (pow_add 2 d _).symm
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) h4
  have hBig : 64 * (NszD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin + Lay.aL T + 64) < 2 ^ Z :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hBig2
  -- the width hints: `Zb < 2^Z`, `cL · Tb < 2^Z`
  have hWge := AddrP.Wh_ge n p
  have hst1 : PrmB.Wh n p + 1 ≤ stH₁ n p Uin := by
    unfold stH₁ stH; exact Nat.le_mul_of_pos_left _ (by omega)
  have hTbN : Prm.Tb n p ≤ 2 * NszD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin := by
    show 2000 * (n + p + 1) ≤ _; omega
  have hdT : cL * Prm.Tb n p < 2 ^ Z :=
    lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hTbN) (hb_aux cL _ (Lay.aL T))) hBig2
  have hZbl : Zb < 2 ^ Z := by rw [hZbdef]; exact max_lt Nat.lt_two_pow_self hdT
  have hnpX : n + p + 1 ≤ X := by omega
  have hBZ : bseD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin 4 + 8 ≤ X + 8 := by omega
  have hbX : 4 * (bseD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin 4 + 64) < 2 ^ Z := by omega
  -- 1. the setup
  obtain ⟨⟨u1B, u1z, u1L, u1o, u142, u143⟩, k1⟩ := setupH_spec hP1 hPZ cz cL hcz1 n p Uin hA Z
    (hc (c1 + 64) (by omega)) (lt_of_lt_of_le (by omega) (pow_mono' (hcw csz (by omega)))) (by omega)
    (by rw [← hZ]; exact Nat.lt_two_pow_self) hdT
    (lt_of_le_of_lt (hc cz le_rfl) Nat.lt_two_pow_self) (lt_of_le_of_lt (hc (2000 * cL) (by omega)) Nat.lt_two_pow_self)
    hNumC hNumS (St.init (inU n p Uin)) rfl
  rw [← hP1'] at k1 u1B u1z u1L u1o u142 u143
  set s1 := (P1'.run (St.init (inU n p Uin))).val with hs1
  have u1Z : s1.reg 42 = (Z : ℤ) := by rw [u142, hZ]
  have u1Zb : s1.reg 43 = (Zb : ℤ) := by rw [u143, hZbdef, ← hZ]
  -- 2. v := 0, mode := 0
  obtain ⟨e2, k2⟩ := i0P_spec hZ7 s1
  set s2 := (i0P.run s1).val with hs2
  have hB2' : Base T (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin s2 :=
    Base_congr u1B (fun r hr => by
      rw [e2, setReg_reg_of_ne _ _ (by unfold BReg at hr; omega), setReg_reg_of_ne _ _ (by unfold BReg at hr; omega)])
      (fun A _ _ => by rw [e2]; rfl)
  -- 3. the count pass
  obtain ⟨⟨pa_42, pa_43, pa_out, pa_rB, -, pa_t, pa_z, pa_B, pa_fr, pa_hd⟩, k3⟩ := hPa n p Uin hA Z Zb 0 (hc ca (by omega)) hZZb hZbl
    (Nat.two_pow_pos Z) hBig hF1 hQ hQY hSrc hOff s2
    ⟨by rw [e2, setReg_reg_of_ne _ _ (by decide), setReg_reg_of_ne _ _ (by decide)]; exact u1Z,
      by rw [e2, setReg_reg_of_ne _ _ (by decide), setReg_reg_of_ne _ _ (by decide)]; exact u1Zb,
      by rw [e2, setReg_reg_of_ne _ _ (by decide), setReg_reg_self]; rfl, by rw [e2, setReg_reg_self]; rfl, hB2',
      fun i => by rw [e2]; exact u1z i, fun A h1 h2 i => by
        rw [e2]; exact u1L A h1 (by unfold Lay.aL Lay.gB at *; unfold Lay.kL0 at *; omega) i⟩
  set s3 := (Pa.run s2).val with hs3
  -- 4. clear array 2
  have htE : tEnd (sel4 S₁ S₂ S₃' S₄) n p Uin ≤ S₄.sz n p Uin := _root_.LinearQuerySynthesis.IBC.W1k.stH_ge _ _ _
  obtain ⟨⟨c4z, c4A, c4r, c4o⟩, k4⟩ := clrP_spec (tp := tEnd (sel4 S₁ S₂ S₃' S₄) n p Uin) hZ7 (by omega) s3 pa_t pa_z s3 rfl
  set s4 := (clrP.run s3).val with hs4
  -- 5. the width
  obtain ⟨⟨w5V, w5o, w5r, w5a⟩, k5⟩ := hPw Z (bseD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin 4) hbX s4
    (by show s4.reg Lay.rB = _; rw [c4r _ (by unfold Lay.rB; omega) (by unfold Lay.rB; omega)]; exact pa_rB)
  set s5 := (Pw.run s4).val with hs5
  obtain ⟨v₁, hv₁⟩ : ∃ v, v = 3 + Nat.clog 2 (bseD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin 4 + 4) := ⟨_, rfl⟩
  have hv1a : v₁ ≤ bseD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin 4 + 7 := by
    have := clog_le_self (bseD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin 4 + 4); omega
  have hv1b : v₁ ≤ Z + 3 := by
    have : Nat.clog 2 (bseD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin 4 + 4) ≤ Z := Nat.clog_le_of_le_pow (by omega)
    omega
  have hcB := cB_ge Z
  have hv1c : v₁ ≤ cB Z := by omega
  have hv1 : v₁ < 2 ^ Z := by omega
  -- 6. v := reg rV, mode := 1
  obtain ⟨e6, k6⟩ := i1P_spec hZ7 hv1 s5 (by rw [w5V, hv₁])
  set s6 := (i1P.run s5).val with hs6
  have r6 : ∀ r, r ≠ 0 → r ≠ 3 → r ≠ 8 → r ≠ 9 → r ≠ Lay.rV → (16 ≤ r ∧ r < 44) → s6.reg r = s3.reg r :=
    fun r h0 h3 h8 h9 hV hr => by
      rw [e6, setReg_reg_of_ne _ _ h3, setReg_reg_of_ne _ _ h0, w5r r (Or.inr (Or.inr hr)) hV, c4r r h8 h9]
  have a6 : ∀ A, A ≠ 2 → s6.arr A = s3.arr A := fun A h => by rw [e6]; show s5.arr A = _; rw [w5a, c4A A h]
  have hB6 : Base T (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin s6 :=
    Base_congr pa_B (fun r hr => r6 r (by unfold BReg at hr; omega) (by unfold BReg at hr; omega)
      (by unfold BReg at hr; omega) (by unfold BReg at hr; omega) (by unfold BReg Lay.rV at *; omega)
      (by unfold BReg at hr; omega)) (fun A h8 _ => a6 A (by omega))
  -- 7. the emit pass
  obtain ⟨⟨-, -, pb_out, pb_rB, pb_rO, -, -, -, pb_fr, -⟩, k7⟩ := hPb n p Uin hA Z Zb v₁ (hc cb (by omega)) hZZb hZbl hv1 hBig
    hF1 hQ hQY hSrc hOff s6
    ⟨by rw [r6 42 (by omega) (by omega) (by omega) (by omega) (by unfold Lay.rV; omega) (by omega), pa_42, e2,
        setReg_reg_of_ne _ _ (by decide), setReg_reg_of_ne _ _ (by decide)]; exact u1Z,
      by rw [r6 43 (by omega) (by omega) (by omega) (by omega) (by unfold Lay.rV; omega) (by omega), pa_43, e2,
        setReg_reg_of_ne _ _ (by decide), setReg_reg_of_ne _ _ (by decide)]; exact u1Zb,
      by rw [e6, setReg_reg_of_ne _ _ (by decide), setReg_reg_self], by rw [e6, setReg_reg_self]; rfl, hB6,
      fun i => by rw [e6]; show s5.arr 2 i = _; rw [w5a]; exact c4z i, fun A h1 h2 i => by
        have hA8 : 8 ≤ A := le_trans (_root_.LinearQuerySynthesis.IBC.W1u.eight_le_gB T _) h1
        rw [a6 A (by omega), pa_fr.2 A (by unfold Lay.aL Lay.gB at *; unfold Lay.kL1 at *; omega) hA8
          (by unfold Lay.gB at *; unfold Lay.kL0 Lay.kL1 at *; omega), e2]
        exact u1L A (by unfold Lay.gB at *; unfold Lay.kL0 Lay.kL1 at *; omega)
          (by unfold Lay.aL Lay.gB at *; unfold Lay.kL1 at *; omega) i⟩
  set s7 := (Pb.run s6).val with hs7
  -- 8. the three gates
  have ho : ∀ j < 4, oJD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin j < bseD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin 4 := fun j hj => by
    by_cases hj2 : j = 2
    · subst hj2
      have := oJD_lt_two (hS 2 (by decide)) hA pa_hd
      simp only [bseD] at this ⊢; omega
    · have := oJD_lt (Y := S₃) (hS j hj) hA hj2
      interval_cases j <;> simp only [bseD] at this ⊢ <;> omega
  obtain ⟨x8o, k8⟩ := hPx Z v₁ (bseD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin 4)
    (fun j => oJD (sel4 S₁ S₂ S₃' S₄) S₃ n p Uin j)
    (by have := ho 0 (by decide); have := ho 1 (by decide); have := ho 2 (by decide); have := ho 3 (by decide)
        omega) s7
    ⟨by rw [pb_fr.1 0 (Or.inl rfl), e6, setReg_reg_of_ne _ _ (by decide), setReg_reg_self], pb_rB, pb_rO⟩
  set s8 := (Px.run s7).val with hs8
  -- the run
  have hrun : (genP P1' Pa Pw Pb Px).run (St.init (inU n p Uin)) =
      ⟨s8, (P1'.run (St.init (inU n p Uin))).cost + ((i0P.run s1).cost + ((Pa.run s2).cost + ((clrP.run s3).cost +
        ((Pw.run s4).cost + ((i1P.run s5).cost + ((Pb.run s6).cost + (Px.run s7).cost))))))⟩ := rfl
  rw [hrun]
  refine ⟨?_, ?_⟩
  · -- the tape
    dsimp only
    rw [x8o, pb_out, e6]
    show s5.out ++ _ ++ _ = _
    rw [w5o, c4o, pa_out, e2]
    show s1.out ++ _ ++ _ ++ _ = _
    rw [u1o, width_GwGD S₁ S₂ S₃ S₄ q₃ E₃, serial_GwGD S₁ S₂ S₃ S₄ q₃ E₃, ← hS₃', ← hv₁]
    simp only [tape1, tapeJD, tapeOf, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append,
      List.append_assoc]
  · -- the cost
    have hZwc : cB (Zw n p) ≤ cB Z := cB_mono hZwZ
    have ha1 : 1 ≤ a := by rw [ha]; exact (a_facts hcz1 (Nat.zero_le (Ka + Kb))).1
    have ha2 : ∀ K', K' ≤ Ka + Kb → 2 * (K' * cz ^ 2) ≤ a := fun K' hK => by
      rw [ha]; exact (a_facts hcz1 hK).2.1
    have haL : ∀ K', K' ≤ Ka + Kb → K' * cL ^ 2 ≤ a := fun K' hK => by
      rw [ha]; exact (a_facts hcz1 hK).2.2
    have hsY : ∀ x, x ≤ X → x * cB (Zw n p) ≤ X * cB Z := fun x hx => Nat.mul_le_mul hx hZwc
    have hF : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z →
        fCostV n p Uin (K' * (w + cB Z)) Z (K' * cB Zb) ≤ a * Cf * (X * cB Z) + a * Cf * Bd n p :=
      fun K' w hK hw =>
      conv_le (steps_conv hcf1 (by omega) (by omega) hZ hZbdef hw (ha2 K' hK) (haL K' hK) ha1 hltF)
        (hCf n p Uin hA) (hsY _ (by omega))
    have hG1 : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z →
        gCostV (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin (K' * (w + cB Z)) Z (K' * cB Zb) 0 ≤
        a * C₁ * (X * cB Z) + a * C₁ * Bd n p := fun K' w hK hw =>
      conv_le (steps_conv hcs₁ (by omega) (by omega) hZ hZbdef hw (ha2 K' hK) (haL K' hK) ha1
          (fun st hst => by rw [List.mem_singleton.1 hst]; exact hlt1))
        (hC₁ n p Uin hA) (hsY _ (by omega))
    have hG2 : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z →
        gCostV (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin (K' * (w + cB Z)) Z (K' * cB Zb) 1 ≤
        a * C₂ * (X * cB Z) + a * C₂ * Bd n p := fun K' w hK hw =>
      conv_le (steps_conv hcs₂ (by omega) (by omega) hZ hZbdef hw (ha2 K' hK) (haL K' hK) ha1
          (fun st hst => by rw [List.mem_singleton.1 hst]; exact hlt2))
        (hC₂ n p Uin hA) (hsY _ (by omega))
    have hG3 : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z →
        yCostV q₃ (((sel4 D₁ D₂ D₃ D₄) 2).E n p Uin) (K' * (w + cB Z)) Z (K' * cB Zb) ≤
        a * C₃ * (X * cB Z) + a * C₃ * Bd n p := fun K' w hK hw => by
      rw [hD₃def]
      exact conv_le (stepsY_conv (W := S₃.W n p Uin) hM hcs₃ (by omega) hZ hZbdef hw (ha2 K' hK) (haL K' hK) hltY)
        (hC₃ n p Uin hA) (hsY _ (by omega))
    have hG4 : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z →
        gCostV (sel4 S₁ S₂ S₃' S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin (K' * (w + cB Z)) Z (K' * cB Zb) 3 ≤
        a * C₄ * (X * cB Z) + a * C₄ * Bd n p := fun K' w hK hw =>
      conv_le (steps_conv hcs₄ (by omega) (by omega) hZ hZbdef hw (ha2 K' hK) (haL K' hK) ha1
          (fun st hst => by rw [List.mem_singleton.1 hst]; exact hlt4))
        (hC₄ n p Uin hA) (hsY _ (by omega))
    have k1' : (P1'.run (St.init (inU n p Uin))).cost ≤
        (K1 + KZ + 13) * Bd n p * cB (Lay.Zlay T) + (K1 + KZ + 13) * (X * cB Z) := by
      have : (K1 + KZ + 13) * (n + p + 1) * cB Z ≤ (K1 + KZ + 13) * (X * cB Z) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hnpX)
      omega
    have hmain := top_cost_arithH k1' k2 k3 k4 k5 k6 k7 k8
      (hF Ka 0 (by omega) (by omega)) (hG1 Ka 0 (by omega) (by omega)) (hG2 Ka 0 (by omega) (by omega))
      (hG3 Ka 0 (by omega) (by omega)) (hG4 Ka 0 (by omega) (by omega))
      (hF Kb v₁ (by omega) hv1c) (hG1 Kb v₁ (by omega) hv1c) (hG2 Kb v₁ (by omega) hv1c)
      (hG3 Kb v₁ (by omega) hv1c) (hG4 Kb v₁ (by omega) hv1c)
      (hCL n p) hX1 hNX (by omega) (by omega) hv1c hv1a
    rw [← hcY, ← hcD] at hmain
    show _ ≤ 3 * (cY + cD) * ((GwGD S₁ S₂ S₃ S₄ n p Uin).length + HwGD S₁ S₂ S₃ S₄ n p Uin) * cB Z +
      3 * (cY + cD) * Bd n p
    rw [← hX₀]
    have e1 : (cY + cD) * X * cB Z = 3 * (cY + cD) * X₀ * cB Z := by rw [hX]; ring
    have e2 : (cY + cD) * Bd n p ≤ 3 * (cY + cD) * Bd n p :=
      Nat.mul_le_mul_right _ (by omega)
    refine le_trans hmain ?_
    rw [e1]
    omega

end LinearQuerySynthesis.IBC.W11z
