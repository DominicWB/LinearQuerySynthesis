import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.Generation.Camp.W1t.ObSA2
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.LevDOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDX
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.EnvRB
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowSX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.CoefX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb
import LinearQuerySynthesis.Consistency.Generation.Camp.W1t.ObEnv
import LinearQuerySynthesis.Consistency.Generation.Camp.W1t.ObRBX

set_option autoImplicit false

/-!
# The traffic of the row-stage template, `obY progRDY ≤ C · S_{A.2}`

* `envWRD_tnB_eq`: the bounds of every table other than `5`, `6` are `envWRBb`'s; `envWRD_tnB5`
 (`bR ≤ min (2^n) L + 1`), `envWRD_tnB6` (`bS ≤ N + L + 2`), `envWRD_tnB1`, `envWRD_tnB14` (`≤ L + 1`);
* `dec_arithD`: the decoder part `J · obDY ≤ 3700 c N³ (L+1)²` from `J (m+1)⁴ ≤ c N` (`dec_arith` shape);
* **`progRDY_ob_SA2`**: `ob progRDY (envWRD n p (rCh n p)) [] ≤ 9246469086026815186 · S_{A.2}`, the constant of
 `progRBX_ob_SA2` (`final_arith`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

namespace RowDY

open SLC Gen RT XC WRowBT DecY

section Env

variable (n p r : ℕ)

theorem envWRD_tnB_eq {t : ℕ} (h5 : t ≠ 5) (h6 : t ≠ 6) : (envWRD n p r).tnB t = (envWRBb n p r).tnB t := by
  show lmax ((List.range (tnRngD n p r t)).map (tnRDb n p r t)) =
    lmax ((List.range (tnRng n p r t)).map (tnRb n p r t))
  have e1 : tnRngD n p r t = tnRng n p r t := by unfold tnRngD; rw [ite_eq_right h5, ite_eq_right h6]
  have e2 : tnRDb n p r t = tnRb n p r t := funext fun y => tnRDb_of n p r h5 h6 y
  rw [e1, e2]

/-- The pivot-count widths: `bR (t_j) = size (t_j + 1) ≤ t_j + 1 ≤ min (2^n) L + 1`. -/
theorem envWRD_tnB5 : (envWRD n p r).tnB 5 ≤ min (2 ^ n) (Prm.L n p) + 1 := by
  show lmax ((List.range (tnRngD n p r 5)).map (tnRDb n p r 5)) ≤ _
  apply lmax_le
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
  unfold tnRDb
  rw [ite_eq_left rfl]
  split_ifs
  · have h1 : Nat.size ((Dl n p r (y / (Prm.L n p + 2))).tt (y % (Prm.L n p + 2)) + 1) ≤
        (Dl n p r (y / (Prm.L n p + 2))).tt (y % (Prm.L n p + 2)) + 1 :=
      Nat.size_le.2 Nat.lt_two_pow_self
    have h2 : (Dl n p r (y / (Prm.L n p + 2))).tt (y % (Prm.L n p + 2)) ≤ min (2 ^ n) (Prm.L n p) :=
      min_le_min (AsmT.s_le_top n _) (Nat.div_le_self _ _)
    exact h1.trans (by omega)
  · exact Nat.zero_le _

/-- The size widths: `bS = size (s 2^(L+1) + L) ≤ n + L + 2`. -/
theorem envWRD_tnB6 : (envWRD n p r).tnB 6 ≤ n + Prm.L n p + 2 := by
  show lmax ((List.range (tnRngD n p r 6)).map (tnRDb n p r 6)) ≤ _
  apply lmax_le
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
  unfold tnRDb
  rw [ite_eq_right (show (6 : ℕ) ≠ 5 by decide), ite_eq_left rfl]
  split_ifs
  · show Nat.size (Prm.s n (y + 1) * 2 ^ (Prm.L n p + 1) + Prm.L n p) ≤ n + Prm.L n p + 2
    apply Nat.size_le.2
    have hs := AsmT.s_le_top n (y + 1)
    have hL : Prm.L n p < 2 ^ (Prm.L n p + 1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num)
      (by omega))
    have h1 : Prm.s n (y + 1) * 2 ^ (Prm.L n p + 1) ≤ 2 ^ n * 2 ^ (Prm.L n p + 1) := Nat.mul_le_mul_right _ hs
    have h2 : 2 ^ (Prm.L n p + 1) ≤ 2 ^ n * 2 ^ (Prm.L n p + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos n)
    have e : 2 ^ (n + Prm.L n p + 2) = 2 ^ n * 2 ^ (Prm.L n p + 1) + 2 ^ n * 2 ^ (Prm.L n p + 1) := by
      rw [show n + Prm.L n p + 2 = (n + (Prm.L n p + 1)) + 1 by omega, pow_succ, pow_add]; ring
    omega
  · exact Nat.zero_le _

/-- The register widths: `e_{u+1} = 1 + log₂ (L / (u+1)) ≤ L + 1`. -/
theorem envWRD_tnB1 : (envWRD n p r).tnB 1 ≤ Prm.L n p + 1 := by
  rw [envWRD_tnB_eq n p r (by decide) (by decide)]
  apply envWRBb_tnB_le
  intro y _
  show Refined.eu (Prm.L n p) (y + 1) ≤ Prm.L n p + 1
  unfold Refined.eu
  have := Nat.log_le_self 2 (Prm.L n p / (y + 1))
  have := Nat.div_le_self (Prm.L n p) (y + 1)
  omega

/-- `e_* ≤ L + 1`. -/
theorem envWRD_tnB14 : (envWRD n p r).tnB 14 ≤ Prm.L n p + 1 := by
  rw [envWRD_tnB_eq n p r (by decide) (by decide)]
  exact envWRBb_lv_le n p r (by norm_num) (by norm_num) fun _ _ => estar_le _

end Env

/-! ### The decoder part -/

/--  **The decoder part of the count over the `J` levels**, `dec_arith` shape. -/
theorem dec_arithD {N L m s A B R e X J c : ℕ} (hN : 1 ≤ N) (hAN : A ≤ N) (hAL : A ≤ L) (hs : s ≤ N)
    (hR : R ≤ A + 1) (he : e ≤ L + 1) (hB : B ≤ N + L + 2) (hX : X ≤ L + 1)
    (hJ : J * (m + 1) ^ 4 ≤ c * N) :
    J * obDY s L m A B R e X ≤ 3700 * (c * (N ^ 3 * (L + 1) ^ 2)) := by
  have hm1 : m + 1 ≤ (m + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hm2 : (m + 1) ^ 2 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hQ : 1 ≤ (m + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hJ1 : J * (m + 1) ≤ c * N := (Nat.mul_le_mul_left J hm1).trans hJ
  have hJ2 : J * (m + 1) ^ 2 ≤ c * N := (Nat.mul_le_mul_left J hm2).trans hJ
  have hJ0 : J ≤ c * N := (Nat.le_mul_of_pos_right J (by omega)).trans hJ
  have a1 : A + 1 ≤ 2 * N := by omega
  have a2 : A + 1 ≤ L + 1 := by omega
  have s1 : s + 1 ≤ 2 * N := by omega
  have e3 : (A + 1) ^ 3 ≤ 4 * N ^ 2 * (L + 1) := by
    calc (A + 1) ^ 3 = (A + 1) * (A + 1) * (A + 1) := by ring
      _ ≤ (2 * N) * (2 * N) * (L + 1) := Nat.mul_le_mul (Nat.mul_le_mul a1 a1) a2
      _ = 4 * N ^ 2 * (L + 1) := by ring
  have e2 : (s + 1) * (A + 1) ^ 2 ≤ 4 * N ^ 2 * (L + 1) := by
    calc (s + 1) * (A + 1) ^ 2 = (s + 1) * (A + 1) * (A + 1) := by ring
      _ ≤ (2 * N) * (2 * N) * (L + 1) := Nat.mul_le_mul (Nat.mul_le_mul s1 a1) a2
      _ = 4 * N ^ 2 * (L + 1) := by ring
  have e1 : (s + 1) * (A + 1) ≤ 4 * N ^ 2 := by
    calc (s + 1) * (A + 1) ≤ (2 * N) * (2 * N) := Nat.mul_le_mul s1 a1
      _ = 4 * N ^ 2 := by ring
  have hN23 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN (by norm_num)
  have hL12 : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hN13 : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num) _
  set Y := c * (N ^ 3 * (L + 1) ^ 2) with hY
  have t1 : J * ((L + 1) * ((A + 1) ^ 3 * (m + 1) ^ 4)) ≤ 4 * Y :=
    calc J * ((L + 1) * ((A + 1) ^ 3 * (m + 1) ^ 4)) = (L + 1) * (A + 1) ^ 3 * (J * (m + 1) ^ 4) := by ring
      _ ≤ (L + 1) * (4 * N ^ 2 * (L + 1)) * (c * N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ e3) hJ
      _ = 4 * Y := by rw [hY]; ring
  have t2 : J * ((L + 1) * ((s + 1) * (A + 1) ^ 2 * (m + 1) ^ 2)) ≤ 4 * Y :=
    calc J * ((L + 1) * ((s + 1) * (A + 1) ^ 2 * (m + 1) ^ 2)) =
          (L + 1) * ((s + 1) * (A + 1) ^ 2) * (J * (m + 1) ^ 2) := by ring
      _ ≤ (L + 1) * (4 * N ^ 2 * (L + 1)) * (c * N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ e2) hJ2
      _ = 4 * Y := by rw [hY]; ring
  have t3 : J * ((L + 1) * ((L + 1) * (s + 1) * (A + 1) * (m + 1))) ≤ 4 * Y :=
    calc J * ((L + 1) * ((L + 1) * (s + 1) * (A + 1) * (m + 1))) =
          (L + 1) * (L + 1) * ((s + 1) * (A + 1)) * (J * (m + 1)) := by ring
      _ ≤ (L + 1) * (L + 1) * (4 * N ^ 2) * (c * N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ e1) hJ1
      _ = 4 * Y := by rw [hY]; ring
  have t4 : J * ((L + 1) * ((m + 1) * (s + 1) * (e + 1))) ≤ 4 * Y :=
    calc J * ((L + 1) * ((m + 1) * (s + 1) * (e + 1))) = (L + 1) * (s + 1) * (e + 1) * (J * (m + 1)) := by ring
      _ ≤ (L + 1) * (2 * N) * (2 * (L + 1)) * (c * N) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ s1) (by omega)) hJ1
      _ = 4 * (c * (N ^ 2 * (L + 1) ^ 2)) := by ring
      _ ≤ 4 * Y := by rw [hY]; gcongr
  have t5 : J * ((L + 1) * ((A + 1) ^ 2 * (R + 1))) ≤ 8 * Y :=
    calc J * ((L + 1) * ((A + 1) ^ 2 * (R + 1))) ≤ J * ((L + 1) * ((A + 1) ^ 2 * (2 * (A + 1)))) := by
          gcongr; omega
      _ = (L + 1) * (2 * (A + 1) ^ 3) * J := by ring
      _ ≤ (L + 1) * (2 * (4 * N ^ 2 * (L + 1))) * (c * N) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e3)) hJ0
      _ = 8 * Y := by rw [hY]; ring
  have t6 : J * ((s + 1) * (B + 1)) ≤ 8 * Y := by
    have hb : B + 1 ≤ 4 * N * (L + 1) := by nlinarith
    calc J * ((s + 1) * (B + 1)) ≤ (c * N) * ((2 * N) * (4 * N * (L + 1))) :=
          Nat.mul_le_mul hJ0 (Nat.mul_le_mul s1 hb)
      _ = 8 * (c * (N ^ 3 * (L + 1))) := by ring
      _ ≤ 8 * Y := by rw [hY]; gcongr
  have t7 : J * (X + 1) ≤ 2 * Y := by
    calc J * (X + 1) ≤ (c * N) * (2 * (L + 1)) := Nat.mul_le_mul hJ0 (by omega)
      _ = 2 * (c * (N * (L + 1))) := by ring
      _ ≤ 2 * Y := by rw [hY]; gcongr
  have e : J * obDY s L m A B R e X =
      600 * (J * ((L + 1) * ((A + 1) ^ 3 * (m + 1) ^ 4))) +
      200 * (J * ((L + 1) * ((s + 1) * (A + 1) ^ 2 * (m + 1) ^ 2))) +
      30 * (J * ((L + 1) * ((L + 1) * (s + 1) * (A + 1) * (m + 1)))) +
      25 * (J * ((L + 1) * ((m + 1) * (s + 1) * (e + 1)))) +
      12 * (J * ((L + 1) * ((A + 1) ^ 2 * (R + 1)))) + 20 * (J * ((s + 1) * (B + 1))) +
      12 * (J * (X + 1)) := by
    unfold obDY; ring
  rw [e]
  omega

/-! ### The count of the row stage against `S_{A.2}` -/

theorem rEnvB_envWRD (n p r : ℕ) : rEnvB (envWRD n p r) = rEnvB (envWRBb n p r) := by
  unfold rEnvB
  congr 1
  · funext j
    split_ifs with h
    · exact envWRD_tnB_eq n p r (by omega) (by omega)
    · rfl

theorem cEnvB_envWRD (n p r b : ℕ) (hb : 7 ≤ b) : cEnvB (envWRD n p r) b = cEnvB (envWRBb n p r) b := by
  unfold cEnvB
  congr 1
  funext j
  split_ifs with h
  · exact envWRD_tnB_eq n p r (by omega) (by omega)
  · rfl

/-- The bound of `progRDY_ob_le` with the decoder count `dec`, the row count `R` and the coefficient counts. -/
def obExD (J K1 q dec R c1 c2 : ℕ) : ℕ :=
  15 * K1 + 1 + 2 * J + J * (17 + (6799 * dec + 6798) + (R + c1 + c2 + (112 + K1 * 12 + q * 72) + 18) + 1)

theorem obExD_le (J K1 q dec R c1 c2 : ℕ) : obExD J K1 q dec R c1 c2 ≤ obEx J K1 q dec R c1 c2 := by
  unfold obExD obEx
  have : 17 + (6799 * dec + 6798) + (R + c1 + c2 + (112 + K1 * 12 + q * 72) + 18) + 1 ≤
      35 + (11782 * dec + 11781) + (R + c1 + c2 + (112 + K1 * 12 + q * 72)) + 1 := by omega
  have := Nat.mul_le_mul_left J this
  omega

/--  **`ob progRDY ≤ C · S_{A.2}`** in the environment of the row stage, the constant. -/
theorem progRDY_ob_SA2 (n p : ℕ) :
    progRDY.ob (envWRD n p (RS.rCh n p)) [] ≤ 9246469086026815186 * IBC.SA2 n p := by
  have b11 : (envWRD n p (RS.rCh n p)).tnB 11 ≤ 2 ^ n := by
    rw [envWRD_tnB_eq n p _ (by decide) (by decide)]; exact tnB11 n p _
  have b12 : (envWRD n p (RS.rCh n p)).tnB 12 ≤ Prm.L n p := by
    rw [envWRD_tnB_eq n p _ (by decide) (by decide)]; exact tnB12 n p _
  have b13 : (envWRD n p (RS.rCh n p)).tnB 13 ≤ fieldDeg n := by
    rw [envWRD_tnB_eq n p _ (by decide) (by decide)]; exact tnB13 n p _
  have b17 : (envWRD n p (RS.rCh n p)).tnB 17 ≤ Prm.L n p * fieldDeg n := by
    rw [envWRD_tnB_eq n p _ (by decide) (by decide)]; exact tnB17 n p _
  have b3 : (envWRD n p (RS.rCh n p)).tnB 3 ≤ min (2 ^ n) (Prm.L n p) := by
    rw [envWRD_tnB_eq n p _ (by decide) (by decide)]; exact tnB3 n p _
  have h := progRDY_ob_le (envWRD n p (RS.rCh n p)) b11 b12 b13 b17 b3 (envWRD_tnB6 n p _)
    (envWRD_tnB5 n p _) (envWRD_tnB1 n p _) (envWRD_tnB14 n p _)
  unfold blkBD at h
  rw [rEnvB_envWRD, cEnvB_envWRD n p _ 70 (by norm_num), cEnvB_envWRD n p _ 80 (by norm_num), rowST_ob,
    coefX_ob, coefX_ob] at h
  set E := envWRBb n p (RS.rCh n p) with hE
  set dec := obDY (2 ^ n) (Prm.L n p) (fieldDeg n) (min (2 ^ n) (Prm.L n p)) (n + Prm.L n p + 2)
    (min (2 ^ n) (Prm.L n p) + 1) (Prm.L n p + 1) (Prm.L n p + 1) with hdec
  have h' : progRDY.ob (envWRD n p (RS.rCh n p)) [] ≤ obExD (Prm.J n) (Prm.K₁ n p) (Prm.qQ n p) dec
      (rowPoly (E.tnB 22) (E.tnB 23) (E.tnB 24) (E.tnB 26) (E.tnB 27) (E.tnB 28) (E.tnB 29) (E.tnB 35)
        (E.tnB 40))
      (coefPoly (E.tnB 71) (E.tnB 72) (E.tnB 73) (E.tnB 74))
      (coefPoly (E.tnB 81) (E.tnB 82) (E.tnB 83) (E.tnB 84)) := h
  refine h'.trans ((obExD_le _ _ _ _ _ _ _).trans ?_)
  have hL := GateX.L_le n p
  have hNP : n + p + 1 ≤ 2 ^ n + p := by have := Nat.lt_two_pow_self (n := n); omega
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hNB : 2 ^ n ≤ 2 ^ n * (n + p + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hB : 1 ≤ 2 ^ n * (n + p + 1) := hN.trans hNB
  have hPB : n + p + 1 ≤ 2 ^ n * (n + p + 1) := Nat.le_mul_of_pos_left _ hN
  have hR := row_arith hB hNB hPB (tnB22 n p (RS.rCh n p))
    ((tnB23 n p (RS.rCh n p)).trans hL) ((tnB24 n p (RS.rCh n p)).trans (GateX.qQ_le n p))
    ((tnB26 n p (RS.rCh n p)).trans (GateX.K₁_le n p)) ((tnB27 n p (RS.rCh n p)).trans (K2w_leP n p))
    ((tnB28 n p (RS.rCh n p)).trans (GateX.Kh_le n p)) (tnB29 n p (RS.rCh n p))
    ((tnB35 n p (RS.rCh n p)).trans (by omega)) ((tnB40 n p (RS.rCh n p)).trans (by omega))
  have hc1 := coef_arith hB hPB ((tnB71 n p (RS.rCh n p)).trans (GateX.qQ_le n p))
    ((tnB72 n p (RS.rCh n p)).trans (rCh_leP n p)) ((tnB73 n p (RS.rCh n p)).trans (GateX.bB_le n p))
    ((tnB74 n p (RS.rCh n p)).trans (GateX.Kh_le n p))
  have hc2 := coef_arith hB hPB ((tnB81 n p (RS.rCh n p)).trans (GateX.qQ_le n p))
    ((tnB82 n p (RS.rCh n p)).trans (rCh_leP n p)) ((tnB83 n p (RS.rCh n p)).trans (GateX.bB_le n p))
    ((tnB84 n p (RS.rCh n p)).trans (GateX.Kh_le n p))
  have hn : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
  have hd := dec_arithD (N := 2 ^ n) (L := Prm.L n p) (m := fieldDeg n) (s := 2 ^ n)
    (A := min (2 ^ n) (Prm.L n p)) (B := n + Prm.L n p + 2) (R := min (2 ^ n) (Prm.L n p) + 1)
    (e := Prm.L n p + 1) (X := Prm.L n p + 1) hN (min_le_left _ _) (min_le_right _ _) le_rfl le_rfl le_rfl
    (by omega) le_rfl (J_m4_le n)
  have hdec' : Prm.J n * dec ≤ 15400 * 1382400 * ((2 ^ n) ^ 3 * (Prm.L n p + 1) ^ 2) := by
    refine hd.trans ?_
    generalize (2 ^ n) ^ 3 * (Prm.L n p + 1) ^ 2 = X
    omega
  unfold IBC.SA2
  exact final_arith hN (by omega) (by omega) hNP (GateX.J_le n p) (GateX.K₁_le n p) (GateX.qQ_le n p) hL
    hdec' hR hc1 hc2

/--
 **The traffic of the row-stage template at `c · v_{A.2}`** (the first term of `stepCostVY` for the
template `progRDY` in `envWRD`, the model's `szY = szYP`, `obY = ob`): `(szY (obY + 1) + W + 1) · cB (c v) ≤
C · BdA2`.
-/
theorem progRDY_trafficOb (c : ℕ) : ∃ C : ℕ, ∀ n p : ℕ,
    (szYP progRDY * (progRDY.ob (envWRD n p (RS.rCh n p)) [] + 1) + WireRS.WWrS n p (RS.rCh n p) + 1) *
      Gen.cB (c * IBC.vA2 n p) ≤ C * IBC.D12.BdA2 n p := by
  refine ⟨(24358 * (9246469086026815186 + 1) + 69793283584 + 1) * (36 * (c + 1) ^ 2), fun n p => ?_⟩
  have h1 := progRDY_ob_SA2 n p
  have hP := P2_le_SA2 n p
  have hW : WireRS.WWrS n p (RS.rCh n p) ≤ 69793283584 * IBC.SA2 n p :=
    (WWrS_leP n p).trans (Nat.mul_le_mul_left _ hP)
  have hS1 : 1 ≤ IBC.SA2 n p := le_trans (Nat.one_le_pow _ _ (by omega)) hP
  have hv : 1 ≤ IBC.vA2 n p := by unfold IBC.vA2; omega
  have hcB := IBC.D12.cB_mul_le c (IBC.vA2 n p) hv
  rw [szYP_progRDY]
  have hs : 24358 * (progRDY.ob (envWRD n p (RS.rCh n p)) [] + 1) + WireRS.WWrS n p (RS.rCh n p) + 1 ≤
      (24358 * (9246469086026815186 + 1) + 69793283584 + 1) * IBC.SA2 n p := by
    have e : (24358 * (9246469086026815186 + 1) + 69793283584 + 1) * IBC.SA2 n p =
        24358 * (9246469086026815186 * IBC.SA2 n p) + 24358 * IBC.SA2 n p + 69793283584 * IBC.SA2 n p +
          IBC.SA2 n p := by ring
    omega
  calc _ ≤ ((24358 * (9246469086026815186 + 1) + 69793283584 + 1) * IBC.SA2 n p) *
        (36 * (c + 1) ^ 2 * IBC.vA2 n p ^ 2) := Nat.mul_le_mul hs hcB
    _ = _ := by unfold IBC.D12.BdA2; ring

end RowDY

end YGen

end Refined

end LinearQuerySynthesis
