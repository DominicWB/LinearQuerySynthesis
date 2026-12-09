import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Vals
import LinearQuerySynthesis.Consistency.Generation.Camp.W1u.Setup
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EVC2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12h.C2All
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.PassVH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.TopV

set_option autoImplicit false

/-!
`genOfV2WCH_of_blocks: BlocksHoldVH → GenOfV2WCH`: `genOfV2WC_of_blocks` with the H blocks (B2, B4 in
their loading forms), the setup followed by the index-width program and `tailP cz cL` (the hints
`Z = cz · Zw`, `Zb = max Z (cL · Tb)` in registers `42, 43`; `setupH_spec`), and the setup's charge
`K (n + p + 1) cB Z ≤ K X cB Z` (`top_cost_arithH`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/-- `c (2 N) ≤ (64 + 2 c)(N + A + 64)`. -/
theorem hb_aux (c N A : ℕ) : c * (2 * N) ≤ (64 + 2 * c) * (N + A + 64) := by nlinarith

/--  **The arithmetic of the top cost** (`top_cost_arith` with the setup charged `K1 · X · cB Z`). -/
theorem top_cost_arithH {k1 k2 k3 k4 k5 k6 k7 k8 fa ga1 ga2 ga3 ga4 fb gb1 gb2 gb3 gb4 : ℕ}
    {K1 Ka Kb Kw Kx a Cf C₁ C₂ C₃ C₄ CL cZL X cBZ Bd JB N tE bX v₁ : ℕ}
    (h1 : k1 ≤ K1 * Bd * cZL + K1 * (X * cBZ)) (h2 : k2 ≤ 2 * cBZ)
    (h3 : k3 ≤ fa + (ga1 + (ga2 + (ga3 + ga4))) + Ka * JB * cZL + Ka * (N + 1) * (0 + cBZ))
    (h4 : k4 ≤ 3 * cBZ + tE * (6 * cBZ)) (h5 : k5 ≤ Kw * (bX + 1) * cBZ) (h6 : k6 ≤ 3 * cBZ)
    (h7 : k7 ≤ fb + (gb1 + (gb2 + (gb3 + gb4))) + Kb * JB * cZL + Kb * (N + 1) * (v₁ + cBZ))
    (h8 : k8 ≤ Kx * (v₁ + 1) * cBZ)
    (hfa : fa ≤ a * Cf * (X * cBZ) + a * Cf * Bd) (hga1 : ga1 ≤ a * C₁ * (X * cBZ) + a * C₁ * Bd)
    (hga2 : ga2 ≤ a * C₂ * (X * cBZ) + a * C₂ * Bd) (hga3 : ga3 ≤ a * C₃ * (X * cBZ) + a * C₃ * Bd)
    (hga4 : ga4 ≤ a * C₄ * (X * cBZ) + a * C₄ * Bd)
    (hfb : fb ≤ a * Cf * (X * cBZ) + a * Cf * Bd) (hgb1 : gb1 ≤ a * C₁ * (X * cBZ) + a * C₁ * Bd)
    (hgb2 : gb2 ≤ a * C₂ * (X * cBZ) + a * C₂ * Bd) (hgb3 : gb3 ≤ a * C₃ * (X * cBZ) + a * C₃ * Bd)
    (hgb4 : gb4 ≤ a * C₄ * (X * cBZ) + a * C₄ * Bd)
    (hJ : JB ≤ CL * Bd) (hX1 : 1 ≤ X) (hN : N ≤ X) (htE : tE ≤ X) (hbX : bX ≤ X) (hv : v₁ ≤ cBZ)
    (hv' : v₁ ≤ bX + 7) :
    k1 + (k2 + (k3 + (k4 + (k5 + (k6 + (k7 + k8)))))) ≤
      ((K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 +
        (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) +
        (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) +
          (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL))) * X * cBZ +
      ((K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 +
        (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) +
        (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) +
          (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL))) * Bd := by
  have hY : cBZ ≤ X * cBZ := Nat.le_mul_of_pos_left _ hX1
  have la : Ka * JB * cZL ≤ Ka * CL * cZL * Bd := by
    calc Ka * JB * cZL ≤ Ka * (CL * Bd) * cZL := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hJ)
      _ = Ka * CL * cZL * Bd := by ring
  have lb : Kb * JB * cZL ≤ Kb * CL * cZL * Bd := by
    calc Kb * JB * cZL ≤ Kb * (CL * Bd) * cZL := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hJ)
      _ = Kb * CL * cZL * Bd := by ring
  have na : Ka * (N + 1) * (0 + cBZ) ≤ 2 * Ka * (X * cBZ) := by
    calc Ka * (N + 1) * (0 + cBZ) ≤ Ka * (2 * X) * cBZ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = 2 * Ka * (X * cBZ) := by ring
  have nb : Kb * (N + 1) * (v₁ + cBZ) ≤ 4 * Kb * (X * cBZ) := by
    calc Kb * (N + 1) * (v₁ + cBZ) ≤ Kb * (2 * X) * (2 * cBZ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = 4 * Kb * (X * cBZ) := by ring
  have t1 : K1 * Bd * cZL + K1 * (X * cBZ) ≤ K1 * (X * cBZ) + K1 * cZL * Bd := by
    have e : K1 * Bd * cZL = K1 * cZL * Bd := by ring
    omega
  have t4 : 3 * cBZ + tE * (6 * cBZ) ≤ 9 * (X * cBZ) := by
    have : tE * (6 * cBZ) ≤ 6 * (X * cBZ) := by
      calc tE * (6 * cBZ) ≤ X * (6 * cBZ) := Nat.mul_le_mul_right _ htE
        _ = 6 * (X * cBZ) := by ring
    omega
  have t5 : Kw * (bX + 1) * cBZ ≤ 2 * Kw * (X * cBZ) := by
    calc Kw * (bX + 1) * cBZ ≤ Kw * (2 * X) * cBZ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2 * Kw * (X * cBZ) := by ring
  have t8 : Kx * (v₁ + 1) * cBZ ≤ 9 * Kx * (X * cBZ) := by
    calc Kx * (v₁ + 1) * cBZ ≤ Kx * (9 * X) * cBZ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 9 * Kx * (X * cBZ) := by ring
  have eP : (K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) * (X * cBZ) = K1 * (X * cBZ) + 2 * (X * cBZ) + (a * Cf * (X * cBZ) + a * C₁ * (X * cBZ) + a * C₂ * (X * cBZ) + a * C₃ * (X * cBZ) +
      a * C₄ * (X * cBZ) + 2 * Ka * (X * cBZ)) + 9 * (X * cBZ) + 2 * Kw * (X * cBZ) + 3 * (X * cBZ) + (a * Cf * (X * cBZ) + a * C₁ * (X * cBZ) +
      a * C₂ * (X * cBZ) + a * C₃ * (X * cBZ) + a * C₄ * (X * cBZ) + 4 * Kb * (X * cBZ)) + 9 * Kx * (X * cBZ) := by ring
  have eQ : (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL)) * Bd = K1 * cZL * Bd + (a * Cf * Bd + a * C₁ * Bd + a * C₂ * Bd + a * C₃ * Bd + a * C₄ * Bd +
      Ka * CL * cZL * Bd) + (a * Cf * Bd + a * C₁ * Bd + a * C₂ * Bd + a * C₃ * Bd + a * C₄ * Bd +
      Kb * CL * cZL * Bd) := by ring
  have h2' : k2 ≤ 2 * (X * cBZ) := by omega
  have h6' : k6 ≤ 3 * (X * cBZ) := by omega
  have hmain : k1 + (k2 + (k3 + (k4 + (k5 + (k6 + (k7 + k8)))))) ≤ (K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) * (X * cBZ) + (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL)) * Bd := by
    rw [eP, eQ]; omega
  have eR : ((K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) + (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL))) * X * cBZ + ((K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) + (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL))) * Bd = (K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) * (X * cBZ) + (K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL)) * Bd + ((K1 * cZL + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Ka * CL * cZL) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cZL)) * (X * cBZ) + (K1 + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx) * Bd) := by ring
  rw [eR]
  omega

/--  **`BlocksHoldVH → GenOfV2WCH`** (the composition through `F1bVH`). -/
theorem genOfV2WCH_of_blocks (hB : BlocksHoldVH) : GenOfV2WCH := by
  intro Bd Zw T S₁ S₂ S₃ S₄ hC h₁ h₂ h₃ h₄ ⟨csz, hsz⟩ ⟨co, hco⟩ hzp
  obtain ⟨Dc, hDc, hWc⟩ := COKVH.of_in hC
  obtain ⟨D₁, hD₁, hW₁⟩ := SOKV.of_in h₁
  obtain ⟨D₂, hD₂, hW₂⟩ := SOKV.of_in h₂
  obtain ⟨D₃, hD₃, hW₃⟩ := SOKV.of_in h₃
  obtain ⟨D₄, hD₄, hW₄⟩ := SOKV.of_in h₄
  have hS : ∀ j < 4, SOKV Bd ((sel4 S₁ S₂ S₃ S₄) j) T ((sel4 D₁ D₂ D₃ D₄) j) := by
    intro j hj
    interval_cases j
    exacts [hD₁, hD₂, hD₃, hD₄]
  have hyps : HypsVH Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc := ⟨hDc, hS⟩
  obtain ⟨PZ, KZ, hPZ⟩ := hzp
  obtain ⟨hB1, hB2, hB3, hB4, hB5w, hB5x⟩ := hB
  obtain ⟨P1, K1, c1, hP1⟩ := hB1 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps
  obtain ⟨Pa, Ka, ca, hPa⟩ := pass_holdsVH (gL := Lay.gB T Lay.kL0) (gB_mono (by unfold Lay.kL0; omega)) hS
    (first_wrap (hB2 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps false))
    (hB3 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps)
    (fun j hj => stage_wrap (hB4 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps false j hj))
  obtain ⟨Pb, Kb, cb, hPb⟩ := pass_holdsVH (gL := Lay.gB T Lay.kL1) (gB_mono (by unfold Lay.kL1; omega)) hS
    (first_wrap (hB2 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps true))
    (hB3 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps)
    (fun j hj => stage_wrap (hB4 Bd T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) Dc hyps true j hj))
  obtain ⟨Pw, Kw, hPw⟩ := hB5w
  obtain ⟨Px, Kx, hPx⟩ := hB5x
  obtain ⟨cf, Cf, hcf1, hCf⟩ := hWc.cost
  obtain ⟨CL, hCL⟩ := hDc.lvB
  obtain ⟨cs₁, C₁, hcs₁, hC₁⟩ := hW₁.cost
  obtain ⟨cs₂, C₂, hcs₂, hC₂⟩ := hW₂.cost
  obtain ⟨cs₃, C₃, hcs₃, hC₃⟩ := hW₃.cost
  obtain ⟨cs₄, C₄, hcs₄, hC₄⟩ := hW₄.cost
  obtain ⟨lf, hlf⟩ := hWc.ltv
  obtain ⟨l₁, hl₁⟩ := hW₁.ltv
  obtain ⟨l₂, hl₂⟩ := hW₂.ltv
  obtain ⟨l₃, hl₃⟩ := hW₃.ltv
  obtain ⟨l₄, hl₄⟩ := hW₄.ltv
  obtain ⟨nf, hnf⟩ := hWc.numL
  obtain ⟨n₁, hn₁⟩ := hW₁.numL
  obtain ⟨n₂, hn₂⟩ := hW₂.numL
  obtain ⟨n₃, hn₃⟩ := hW₃.numL
  obtain ⟨n₄, hn₄⟩ := hW₄.numL
  obtain ⟨r₁, hr₁⟩ := hW₁.srcL
  obtain ⟨r₂, hr₂⟩ := hW₂.srcL
  obtain ⟨r₃, hr₃⟩ := hW₃.srcL
  obtain ⟨r₄, hr₄⟩ := hW₄.srcL
  -- the constants
  obtain ⟨cL, hcL⟩ : ∃ c, c = lf + l₁ + l₂ + l₃ + l₄ := ⟨_, rfl⟩
  obtain ⟨cN, hcN⟩ : ∃ c, c = nf + n₁ + n₂ + n₃ + n₄ + r₁ + r₂ + r₃ + r₄ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (64 + 2 * cL) * (Lay.aL T + 65) := ⟨_, rfl⟩
  have hd64 : 64 ≤ d := by rw [hd]; exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨cz, hcz⟩ : ∃ cz, cz = csz + d + c1 + ca + cb + cL + cN + cf + cs₁ + cs₂ + cs₃ + cs₄ + co + 2000 * cL + 1 :=
    ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (Ka + Kb + 1) * (cz ^ 2 + cL ^ 2) := ⟨_, rfl⟩
  obtain ⟨cY, hcY⟩ : ∃ c, c = (K1 + KZ + 13) + 2 + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 2 * Ka) + 9 + 2 * Kw + 3 +
      (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + 4 * Kb) + 9 * Kx := ⟨_, rfl⟩
  obtain ⟨cD, hcD⟩ : ∃ c, c = (K1 + KZ + 13) * cB (Lay.Zlay T) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ +
      Ka * CL * cB (Lay.Zlay T)) + (a * Cf + a * C₁ + a * C₂ + a * C₃ + a * C₄ + Kb * CL * cB (Lay.Zlay T)) :=
    ⟨_, rfl⟩
  obtain ⟨P1', hP1'⟩ : ∃ P, P = Prog.seq P1 (.seq PZ (tailP cz cL)) := ⟨_, rfl⟩
  refine ⟨genP P1' Pa Pw Pb Px, cY + cD, cz, ?_⟩
  intro n p Uin hA
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = cz * Zw n p := ⟨_, rfl⟩
  rw [← hZ]
  have hcz1 : 1 ≤ cz := by omega
  -- the sizes
  obtain ⟨X, hX⟩ : ∃ X, X = (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin := ⟨_, rfl⟩
  have hXlt' : X + n + p < 2 ^ (csz * Zw n p) := by rw [hX]; exact hsz n p Uin hA
  have hXlt : X < 2 ^ (csz * Zw n p) := by omega
  have hGl := _root_.LinearQuerySynthesis.IBC.W12h.gwG_length S₁ S₂ S₃ S₄ n p Uin
  have hHw : HwG S₁ S₂ S₃ S₄ n p Uin = (2 ^ n) ^ 2 + Aw n p + stH₁ n p Uin + S₁.sz n p Uin + S₂.sz n p Uin +
      S₃.sz n p Uin + S₄.sz n p Uin := rfl
  have hb2 : WireM.base2 n p (RS.rCh n p) Uin = Aw n p + (WireM.gates1 n p (RS.rCh n p) Uin).length := rfl
  have hNs : Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin = WireM.base2 n p (RS.rCh n p) Uin + stH₁ n p Uin +
      ((S₁.circ n p Uin).length + S₁.sz n p Uin) + ((S₂.circ n p Uin).length + S₂.sz n p Uin) +
      ((S₃.circ n p Uin).length + S₃.sz n p Uin) + ((S₄.circ n p Uin).length + S₄.sz n p Uin) := rfl
  have hb4 : bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 = WireM.base2 n p (RS.rCh n p) Uin + (S₁.circ n p Uin).length +
      (S₂.circ n p Uin).length + (S₃.circ n p Uin).length + (S₄.circ n p Uin).length := rfl
  have hNX : Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  -- the index width is positive; the machine width and the inputs at it
  have hZw : 1 ≤ Zw n p := by
    rcases Nat.eq_zero_or_pos (Zw n p) with h | h
    · rw [h, Nat.mul_zero, pow_zero] at hXlt; omega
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
      (hlf n p Uin hA.admW st h)
  have hltS : ∀ j < 4, xpLtV (((sel4 D₁ D₂ D₃ D₄) j).E n p Uin) (cL * Zw n p) (cL * Prm.Tb n p) []
      ((sel4 D₁ D₂ D₃ D₄) j).q := by
    intro j hj
    have m : ∀ c, c ≤ cL → ∀ (E : Env) (q : RT.XP), xpLtV E (c * Zw n p) (c * Prm.Tb n p) [] q →
        xpLtV E (cL * Zw n p) (cL * Prm.Tb n p) [] q := fun c hc' E q h =>
      xpLtV_mono (Nat.mul_le_mul_right _ hc') (Nat.mul_le_mul_right _ hc') [] q h
    interval_cases j
    exacts [m l₁ (by omega) _ _ (hl₁ n p Uin hA.admW), m l₂ (by omega) _ _ (hl₂ n p Uin hA.admW),
      m l₃ (by omega) _ _ (hl₃ n p Uin hA.admW), m l₄ (by omega) _ _ (hl₄ n p Uin hA.admW)]
  have hF1 : ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 Z Zb [] st.1 :=
    fun st h => hLtZ cL le_rfl _ _ (hltF st h)
  have hQ : ∀ j < 4, xpLtV (((sel4 D₁ D₂ D₃ D₄) j).E n p Uin) Z Zb [] ((sel4 D₁ D₂ D₃ D₄) j).q :=
    fun j hj => hLtZ cL le_rfl _ _ (hltS j hj)
  have hNe : ∀ c, c ≤ cz → ∀ (E : Env) (ctx : List ℕ) (t : NE), t.Lt E ctx (c * Zw n p) → t.Lt E ctx Z :=
    fun c hc' E ctx t h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' (hcw c hc')) h
  have hSrc : ∀ j < 4, ∀ q < ((sel4 S₁ S₂ S₃ S₄) j).nIn n p Uin,
      ((sel4 D₁ D₂ D₃ D₄) j).tS.Lt (((sel4 D₁ D₂ D₃ D₄) j).ES n p Uin) [q] Z := by
    intro j hj
    interval_cases j
    exacts [fun q hq => hNe r₁ (by omega) _ _ _ (hr₁ n p Uin hA.admW q hq),
      fun q hq => hNe r₂ (by omega) _ _ _ (hr₂ n p Uin hA.admW q hq),
      fun q hq => hNe r₃ (by omega) _ _ _ (hr₃ n p Uin hA.admW q hq),
      fun q hq => hNe r₄ (by omega) _ _ _ (hr₄ n p Uin hA.admW q hq)]
  have hNumC : ∀ j < 5, (Dc.tC j).Lt (Dc.EC n p Uin) [] Z :=
    fun j hj => hNe nf (by omega) _ _ _ (hnf n p Uin hA.admW j hj)
  have hNumS : ∀ j < 4, ∀ r < 3, (((sel4 D₁ D₂ D₃ D₄) j).tN r).Lt (((sel4 D₁ D₂ D₃ D₄) j).EN n p Uin) [] Z := by
    intro j hj
    interval_cases j
    exacts [fun r hr => hNe n₁ (by omega) _ _ _ (hn₁ n p Uin hA.admW r hr),
      fun r hr => hNe n₂ (by omega) _ _ _ (hn₂ n p Uin hA.admW r hr),
      fun r hr => hNe n₃ (by omega) _ _ _ (hn₃ n p Uin hA.admW r hr),
      fun r hr => hNe n₄ (by omega) _ _ _ (hn₄ n p Uin hA.admW r hr)]
  have hOff : ChOff (chCut n p) Z (Prm.J n) (WireP.oA n p (RS.rCh n p)) :=
    chOff_mono (hcw co (by omega)) _ _ (hco n p)
  have hBig2 : (64 + 2 * cL) * (Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin + Lay.aL T + 64) < 2 ^ Z := by
    have h1 : Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin + Lay.aL T + 64 ≤ (Lay.aL T + 65) * (X + 1) := by
      have : (Lay.aL T + 65) * (X + 1) = Lay.aL T * X + Lay.aL T + 65 * X + 65 := by ring
      omega
    have h2 : d < 2 ^ d := Nat.lt_two_pow_self
    have h3 : X + 1 ≤ 2 ^ (csz * Zw n p) := hXlt
    have h4 : d + csz * Zw n p ≤ Z := by
      have e : (csz + d + c1 + ca + cb + cL + cN + cf + cs₁ + cs₂ + cs₃ + cs₄ + co + 2000 * cL + 1) * Zw n p =
          csz * Zw n p + d * Zw n p +
            (c1 + ca + cb + cL + cN + cf + cs₁ + cs₂ + cs₃ + cs₄ + co + 2000 * cL + 1) * Zw n p := by
        ring
      have : d ≤ d * Zw n p := Nat.le_mul_of_pos_right _ hZw
      rw [hZ, hcz, e]; omega
    have h5 : (64 + 2 * cL) * (Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin + Lay.aL T + 64) ≤ d * (X + 1) := by
      rw [hd, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
    calc (64 + 2 * cL) * (Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin + Lay.aL T + 64) ≤ d * (X + 1) := h5
      _ < 2 ^ d * (X + 1) := Nat.mul_lt_mul_of_pos_right h2 (by omega)
      _ ≤ 2 ^ d * 2 ^ (csz * Zw n p) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ (d + csz * Zw n p) := by rw [pow_add]
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) h4
  have hBig : 64 * (Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin + Lay.aL T + 64) < 2 ^ Z :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hBig2
  -- the width hints: `Zb < 2^Z`, `cL · Tb < 2^Z`
  have hWge := AddrP.Wh_ge n p
  have hst1 : PrmB.Wh n p + 1 ≤ stH₁ n p Uin := by
    unfold stH₁ stH; exact Nat.le_mul_of_pos_left _ (by omega)
  have hTbN : Prm.Tb n p ≤ 2 * Nsz (sel4 S₁ S₂ S₃ S₄) n p Uin := by
    show 2000 * (n + p + 1) ≤ _; omega
  have hdT : cL * Prm.Tb n p < 2 ^ Z :=
    lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hTbN) (hb_aux cL _ (Lay.aL T))) hBig2
  have hZbl : Zb < 2 ^ Z := by rw [hZbdef]; exact max_lt Nat.lt_two_pow_self hdT
  have hnpX : n + p + 1 ≤ X := by omega
  have hBZ : bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 8 ≤ X + 8 := by omega
  have hbX : 4 * (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 64) < 2 ^ Z := by omega
  -- 1. the setup
  obtain ⟨⟨u1B, u1z, u1L, u1o, u142, u143⟩, k1⟩ := setupH_spec hP1 hPZ cz cL hcz1 n p Uin hA.admW Z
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
  have hB2' : Base T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin s2 :=
    Base_congr u1B (fun r hr => by
      rw [e2, setReg_reg_of_ne _ _ (by unfold BReg at hr; omega), setReg_reg_of_ne _ _ (by unfold BReg at hr; omega)])
      (fun A _ _ => by rw [e2]; rfl)
  -- 3. the count pass
  obtain ⟨⟨pa_42, pa_43, pa_out, pa_rB, -, pa_t, pa_z, pa_B, pa_fr⟩, k3⟩ := hPa n p Uin hA Z Zb 0 (hc ca (by omega)) hZZb hZbl
    (Nat.two_pow_pos Z) hBig hF1 hQ hSrc hOff s2
    ⟨by rw [e2, setReg_reg_of_ne _ _ (by decide), setReg_reg_of_ne _ _ (by decide)]; exact u1Z,
      by rw [e2, setReg_reg_of_ne _ _ (by decide), setReg_reg_of_ne _ _ (by decide)]; exact u1Zb,
      by rw [e2, setReg_reg_of_ne _ _ (by decide), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl, by rw [e2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl, hB2',
      fun i => by rw [e2]; exact u1z i, fun A h1 h2 i => by
        rw [e2]; exact u1L A h1 (by unfold Lay.aL Lay.gB at *; unfold Lay.kL0 at *; omega) i⟩
  set s3 := (Pa.run s2).val with hs3
  -- 4. clear array 2
  have htE : tEnd (sel4 S₁ S₂ S₃ S₄) n p Uin ≤ S₄.sz n p Uin := _root_.LinearQuerySynthesis.IBC.W1k.stH_ge _ _ _
  obtain ⟨⟨c4z, c4A, c4r, c4o⟩, k4⟩ := clrP_spec (tp := tEnd (sel4 S₁ S₂ S₃ S₄) n p Uin) hZ7 (by omega) s3 pa_t pa_z s3 rfl
  set s4 := (clrP.run s3).val with hs4
  -- 5. the width
  obtain ⟨⟨w5V, w5o, w5r, w5a⟩, k5⟩ := hPw Z (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4) hbX s4
    (by show s4.reg Lay.rB = _; rw [c4r _ (by unfold Lay.rB; omega) (by unfold Lay.rB; omega)]; exact pa_rB)
  set s5 := (Pw.run s4).val with hs5
  obtain ⟨v₁, hv₁⟩ : ∃ v, v = 3 + Nat.clog 2 (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 4) := ⟨_, rfl⟩
  have hv1a : v₁ ≤ bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 7 := by have := _root_.LinearQuerySynthesis.IBC.W1gb.clog_le_self (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 4); omega
  have hv1b : v₁ ≤ Z + 3 := by
    have : Nat.clog 2 (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 + 4) ≤ Z := Nat.clog_le_of_le_pow (by omega)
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
  have hB6 : Base T (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin s6 :=
    Base_congr pa_B (fun r hr => r6 r (by unfold BReg at hr; omega) (by unfold BReg at hr; omega)
      (by unfold BReg at hr; omega) (by unfold BReg at hr; omega) (by unfold BReg Lay.rV at *; omega)
      (by unfold BReg at hr; omega)) (fun A h8 _ => a6 A (by omega))
  -- 7. the emit pass
  obtain ⟨⟨-, -, pb_out, pb_rB, pb_rO, -, -, -, pb_fr⟩, k7⟩ := hPb n p Uin hA Z Zb v₁ (hc cb (by omega)) hZZb hZbl hv1
    hBig hF1 hQ hSrc hOff s6
    ⟨by rw [r6 42 (by omega) (by omega) (by omega) (by omega) (by unfold Lay.rV; omega) (by omega), pa_42, e2,
        setReg_reg_of_ne _ _ (by decide), setReg_reg_of_ne _ _ (by decide)]; exact u1Z,
      by rw [r6 43 (by omega) (by omega) (by omega) (by omega) (by unfold Lay.rV; omega) (by omega), pa_43, e2,
        setReg_reg_of_ne _ _ (by decide), setReg_reg_of_ne _ _ (by decide)]; exact u1Zb,
      by rw [e6, setReg_reg_of_ne _ _ (by decide), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same], by rw [e6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl, hB6,
      fun i => by rw [e6]; show s5.arr 2 i = _; rw [w5a]; exact c4z i, fun A h1 h2 i => by
        have hA8 : 8 ≤ A := le_trans (_root_.LinearQuerySynthesis.IBC.W1u.eight_le_gB T _) h1
        rw [a6 A (by omega), pa_fr.2 A (by unfold Lay.aL Lay.gB at *; unfold Lay.kL1 at *; omega) hA8
          (by unfold Lay.gB at *; unfold Lay.kL0 Lay.kL1 at *; omega), e2]
        exact u1L A (by unfold Lay.gB at *; unfold Lay.kL0 Lay.kL1 at *; omega)
          (by unfold Lay.aL Lay.gB at *; unfold Lay.kL1 at *; omega) i⟩
  set s7 := (Pb.run s6).val with hs7
  -- 8. the three gates
  have ho : ∀ j < 4, oJ (sel4 S₁ S₂ S₃ S₄) n p Uin j < bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4 := fun j hj => by
    have := oJ_ltV (hS j hj) hA
    interval_cases j <;> simp only [bse] at this ⊢ <;> omega
  obtain ⟨x8o, k8⟩ := hPx Z v₁ (bse (sel4 S₁ S₂ S₃ S₄) n p Uin 4) (fun j => oJ (sel4 S₁ S₂ S₃ S₄) n p Uin j)
    (by have := ho 0 (by decide); have := ho 1 (by decide); have := ho 2 (by decide); have := ho 3 (by decide)
        omega) s7
    ⟨by rw [pb_fr.1 0 (Or.inl rfl), e6, setReg_reg_of_ne _ _ (by decide), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same], pb_rB, pb_rO⟩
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
    rw [u1o, width_GwG, serial_GwG, ← hv₁]
    simp only [tape1, tapeJ, tapeOf, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append,
      List.append_assoc]
  · -- the cost
    obtain ⟨cBZ, hcBZ⟩ : ∃ c, c = cB Z := ⟨_, rfl⟩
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
        (hCf n p Uin hA.admW) (hsY _ (by omega))
    have hG1 : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z →
        gCostV (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin (K' * (w + cB Z)) Z (K' * cB Zb) 0 ≤
        a * C₁ * (X * cB Z) + a * C₁ * Bd n p := fun K' w hK hw =>
      conv_le (steps_conv hcs₁ (by omega) (by omega) hZ hZbdef hw (ha2 K' hK) (haL K' hK) ha1
          (fun st hst => by rw [List.mem_singleton.1 hst]; exact hltS 0 (by decide)))
        (hC₁ n p Uin hA.admW) (hsY _ (by omega))
    have hG2 : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z →
        gCostV (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin (K' * (w + cB Z)) Z (K' * cB Zb) 1 ≤
        a * C₂ * (X * cB Z) + a * C₂ * Bd n p := fun K' w hK hw =>
      conv_le (steps_conv hcs₂ (by omega) (by omega) hZ hZbdef hw (ha2 K' hK) (haL K' hK) ha1
          (fun st hst => by rw [List.mem_singleton.1 hst]; exact hltS 1 (by decide)))
        (hC₂ n p Uin hA.admW) (hsY _ (by omega))
    have hG3 : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z →
        gCostV (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin (K' * (w + cB Z)) Z (K' * cB Zb) 2 ≤
        a * C₃ * (X * cB Z) + a * C₃ * Bd n p := fun K' w hK hw =>
      conv_le (steps_conv hcs₃ (by omega) (by omega) hZ hZbdef hw (ha2 K' hK) (haL K' hK) ha1
          (fun st hst => by rw [List.mem_singleton.1 hst]; exact hltS 2 (by decide)))
        (hC₃ n p Uin hA.admW) (hsY _ (by omega))
    have hG4 : ∀ K' w, K' ≤ Ka + Kb → w ≤ cB Z →
        gCostV (sel4 S₁ S₂ S₃ S₄) (sel4 D₁ D₂ D₃ D₄) n p Uin (K' * (w + cB Z)) Z (K' * cB Zb) 3 ≤
        a * C₄ * (X * cB Z) + a * C₄ * Bd n p := fun K' w hK hw =>
      conv_le (steps_conv hcs₄ (by omega) (by omega) hZ hZbdef hw (ha2 K' hK) (haL K' hK) ha1
          (fun st hst => by rw [List.mem_singleton.1 hst]; exact hltS 3 (by decide)))
        (hC₄ n p Uin hA.admW) (hsY _ (by omega))
    show _ ≤ (cY + cD) * ((GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin) * cB Z + (cY + cD) * Bd n p
    rw [← hX, hcY, hcD]
    have k1' : (P1'.run (St.init (inU n p Uin))).cost ≤
        (K1 + KZ + 13) * Bd n p * cB (Lay.Zlay T) + (K1 + KZ + 13) * (X * cB Z) := by
      have : (K1 + KZ + 13) * (n + p + 1) * cB Z ≤ (K1 + KZ + 13) * (X * cB Z) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hnpX)
      omega
    exact top_cost_arithH k1' k2 k3 k4 k5 k6 k7 k8
      (hF Ka 0 (by omega) (by omega)) (hG1 Ka 0 (by omega) (by omega)) (hG2 Ka 0 (by omega) (by omega))
      (hG3 Ka 0 (by omega) (by omega)) (hG4 Ka 0 (by omega) (by omega))
      (hF Kb v₁ (by omega) hv1c) (hG1 Kb v₁ (by omega) hv1c) (hG2 Kb v₁ (by omega) hv1c)
      (hG3 Kb v₁ (by omega) hv1c) (hG4 Kb v₁ (by omega) hv1c)
      (hCL n p) hX1 hNX (by omega) (by omega) hv1c hv1a


end W12l

end IBC

end LinearQuerySynthesis

