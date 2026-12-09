import LinearQuerySynthesis.Consistency.Generation.Camp.W1t.ObEnv
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter
import LinearQuerySynthesis.Refined.WireRowZ

set_option autoImplicit false

/-!
# `ob progRBX ≤ C · S_{A.2}` and the traffic term of the row stage at the budget

For the cut environment `envWRBb n p (rCh n p)` (the row-stage `SRB` environment used in
`W12h.genA2_time_oracleCircB_of` / `W12k.genA2_time_oracleCircB_of_RB`), with `N = 2^n`, `P = n + p + 1`, `S_{A.2} = N² (N + p) P²`:

* `dec_arith`: the decoder part, `J · (L+1)(3000 (A+1)³(m+1)³ + 400 (A+1)(m+1)⁴ + 1300 s (A+1)²(m+1)²)
 ≤ 15400 c N³ (L+1)²` from `A ≤ min(N, L)`, `s ≤ N`, `J (m+1)⁴ ≤ c N` (`levBX_ob_le4` form);
* `row_arith`, `coef_arith`: the row template and the coefficient blocks are `O((N P)²)` per level;
* **`progRBX_ob_SA2`**: `ob progRBX (envWRBb n p (rCh n p)) [] ≤ 9246469086026815186 · S_{A.2}` (explicit constant);
* `WWrS_leP`: the word length of the stage is `O(P²)`;
* **`progRBX_traffic_le`**: `(ob + W + 1) · cB T_b ≤ C · (S_{A.2} P²)` with `W = WWrS n p (rCh n p)` (the
 traffic term of `stepsCost` for the row stage `SRB`), i.e. at most `C · Bd` for the budget
 `Bd = S_{A.2} (n + p + 1)²`; `progRBX_ob_cB_le`: the same for `ob · cB T_b` alone.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WRowBT

open SLC SLC.WExp Gen RT XC Exec

/-! ### Arithmetic -/

/-- **The decoder part** of the count over the `J` levels. -/
theorem dec_arith {N L m s A J c : ℕ} (hN : 1 ≤ N) (hAN : A ≤ N) (hAL : A ≤ L) (hs : s ≤ N)
    (hJ : J * (m + 1) ^ 4 ≤ c * N) :
    J * ((L + 1) * (3000 * ((A + 1) ^ 3 * (m + 1) ^ 3) + 400 * ((A + 1) * (m + 1) ^ 4) +
      1300 * (s * (A + 1) ^ 2 * (m + 1) ^ 2))) ≤ 15400 * c * (N ^ 3 * (L + 1) ^ 2) := by
  have hA1 : A + 1 ≤ 2 * N := by omega
  have hA2 : A + 1 ≤ L + 1 := by omega
  have hm3 : (m + 1) ^ 3 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hm2 : (m + 1) ^ 2 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e3 : (A + 1) ^ 3 ≤ 4 * N ^ 2 * (L + 1) := by
    calc (A + 1) ^ 3 = (A + 1) * (A + 1) * (A + 1) := by ring
      _ ≤ (2 * N) * (2 * N) * (L + 1) := Nat.mul_le_mul (Nat.mul_le_mul hA1 hA1) hA2
      _ = 4 * N ^ 2 * (L + 1) := by ring
  have e2 : s * (A + 1) ^ 2 ≤ 2 * N ^ 2 * (L + 1) := by
    calc s * (A + 1) ^ 2 = s * (A + 1) * (A + 1) := by ring
      _ ≤ N * (2 * N) * (L + 1) := Nat.mul_le_mul (Nat.mul_le_mul hs hA1) hA2
      _ = 2 * N ^ 2 * (L + 1) := by ring
  have e1 : A + 1 ≤ 2 * N ^ 2 * (L + 1) := by
    calc A + 1 ≤ 2 * N * 1 * 1 := by omega
      _ ≤ 2 * N * N * (L + 1) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hN) (by omega)
      _ = 2 * N ^ 2 * (L + 1) := by ring
  have hX : 3000 * ((A + 1) ^ 3 * (m + 1) ^ 3) + 400 * ((A + 1) * (m + 1) ^ 4) +
      1300 * (s * (A + 1) ^ 2 * (m + 1) ^ 2) ≤ (m + 1) ^ 4 * (15400 * (N ^ 2 * (L + 1))) := by
    calc _ ≤ 3000 * ((4 * N ^ 2 * (L + 1)) * (m + 1) ^ 4) + 400 * ((2 * N ^ 2 * (L + 1)) * (m + 1) ^ 4) +
          1300 * ((2 * N ^ 2 * (L + 1)) * (m + 1) ^ 4) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3000 (Nat.mul_le_mul e3 hm3))
          (Nat.mul_le_mul_left 400 (Nat.mul_le_mul e1 le_rfl)))
          (Nat.mul_le_mul_left 1300 (Nat.mul_le_mul e2 hm2))
      _ = (m + 1) ^ 4 * (15400 * (N ^ 2 * (L + 1))) := by ring
  calc _ ≤ J * ((L + 1) * ((m + 1) ^ 4 * (15400 * (N ^ 2 * (L + 1))))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX)
    _ = (J * (m + 1) ^ 4) * (15400 * (N ^ 2 * (L + 1) ^ 2)) := by ring
    _ ≤ (c * N) * (15400 * (N ^ 2 * (L + 1) ^ 2)) := Nat.mul_le_mul_right _ hJ
    _ = 15400 * c * (N ^ 3 * (L + 1) ^ 2) := by ring

theorem mulB {x y a b B : ℕ} (hx : x ≤ a * B) (hy : y ≤ b * B) : x * y ≤ a * b * B ^ 2 :=
  calc x * y ≤ (a * B) * (b * B) := Nat.mul_le_mul hx hy
    _ = a * b * B ^ 2 := by ring

theorem sqB {x a B : ℕ} (hx : x ≤ a * B) : x ^ 2 ≤ a * a * B ^ 2 := by
  rw [sq]; exact mulB hx hx

/-- The operations of the row template, `rowST_ob` with the numbers as arguments. -/
def rowPoly (t22 t23 t24 t26 t27 t28 t29 t35 t40 : ℕ) : ℕ :=
  9042 + t40 * 198 + t40 * t22 * 3 + t40 * t23 * 9 + t40 * t35 * 49 + t24 * 284 + t24 ^ 2 * 12 + t29 * 3136 +
    t29 ^ 2 * 96 + t26 * 12 + t27 * 32 + t28 * 24

/-- The operations of a coefficient block, `coefX_ob` with `q, r, β, K_h` as arguments. -/
def coefPoly (q r b kh : ℕ) : ℕ := 2468 + q * 162 + q ^ 2 * 6 + b * 1064 + kh * 10 + r * 104

/-- The bound of `progRBX_ob_le` with the decoder count `dec`, the row count `R` and the coefficient counts. -/
def obEx (J K1 q dec R c1 c2 : ℕ) : ℕ :=
  15 * K1 + 1 + 2 * J + J * (35 + (11782 * dec + 11781) + (R + c1 + c2 + (112 + K1 * 12 + q * 72)) + 1)

theorem row_arith {N P B t22 t23 t24 t26 t27 t28 t29 t35 t40 : ℕ} (hB : 1 ≤ B) (hNB : N ≤ B) (hPB : P ≤ B)
    (h22 : t22 ≤ N) (h23 : t23 ≤ 191 * P) (h24 : t24 ≤ 748 * P) (h26 : t26 ≤ 195 * P) (h27 : t27 ≤ 66044 * P)
    (h28 : t28 ≤ 748 * P) (h29 : t29 ≤ 1) (h35 : t35 ≤ N + 191 * P) (h40 : t40 ≤ 26 + 191 * P + 4 * (N + 191 * P)) :
    rowPoly t22 t23 t24 t26 t27 t28 t29 t35 t40 ≤ 20230534 * B ^ 2 := by
  have hB2 : B ≤ B ^ 2 := Nat.le_self_pow (by norm_num) B
  have q22 : t22 ≤ 1 * B := by omega
  have q23 : t23 ≤ 191 * B := by omega
  have q24 : t24 ≤ 748 * B := by omega
  have q35 : t35 ≤ 192 * B := by omega
  have q40 : t40 ≤ 985 * B := by omega
  have m1 := mulB q40 q22
  have m2 := mulB q40 q23
  have m3 := mulB q40 q35
  have m4 := sqB q24
  have m5 : t29 ^ 2 ≤ 1 := by simpa using Nat.pow_le_pow_left h29 2
  unfold rowPoly
  omega

theorem coef_arith {P B q r b kh : ℕ} (hB : 1 ≤ B) (hPB : P ≤ B) (hq : q ≤ 748 * P) (hr : r ≤ 127 * P)
    (hb : b ≤ 278 * P) (hkh : kh ≤ 748 * P) : coefPoly q r b kh ≤ 3797148 * B ^ 2 := by
  have hB2 : B ≤ B ^ 2 := Nat.le_self_pow (by norm_num) B
  have q1 : q ≤ 748 * B := by omega
  have m1 := sqB q1
  unfold coefPoly
  omega

/-- **The arithmetic of the whole count** against `N² Q P²`. -/
theorem final_arith {N P Q J K1 q dec L R c1 c2 : ℕ} (hN : 1 ≤ N) (hP : 1 ≤ P) (hNQ : N ≤ Q) (hPQ : P ≤ Q)
    (hJ : J ≤ 180 * P) (hK1 : K1 ≤ 195 * P) (hq : q ≤ 748 * P) (hL : L ≤ 191 * P)
    (hdec : J * dec ≤ 15400 * 1382400 * (N ^ 3 * (L + 1) ^ 2))
    (hR : R ≤ 20230534 * (N * P) ^ 2) (hc1 : c1 ≤ 3797148 * (N * P) ^ 2) (hc2 : c2 ≤ 3797148 * (N * P) ^ 2) :
    obEx J K1 q dec R c1 c2 ≤ 9246469086026815186 * (N ^ 2 * Q * P ^ 2) := by
  have e : obEx J K1 q dec R c1 c2 = 15 * K1 + 1 + 2 * J + 11782 * (J * dec) +
      J * (11929 + R + c1 + c2 + K1 * 12 + q * 72) := by unfold obEx; ring
  have hNP : 1 ≤ N * P := Nat.mul_le_mul hN hP
  have hP2 : P ≤ (N * P) ^ 2 := by
    calc P = 1 * P := (one_mul P).symm
      _ ≤ N * P := Nat.mul_le_mul_right _ hN
      _ ≤ (N * P) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hX : 11929 + R + c1 + c2 + K1 * 12 + q * 72 ≤ 27892955 * (N * P) ^ 2 := by
    have : 1 ≤ (N * P) ^ 2 := Nat.one_le_pow _ _ hNP
    omega
  have hQ : 1 ≤ Q := le_trans hN hNQ
  have hM : P ≤ N ^ 2 * Q * P ^ 2 := by
    calc P = 1 * 1 * P := by ring
      _ ≤ N ^ 2 * Q * P ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hN) hQ)
        (Nat.le_self_pow (by norm_num) P)
  have hJX : J * (11929 + R + c1 + c2 + K1 * 12 + q * 72) ≤ 180 * 27892955 * (N ^ 2 * Q * P ^ 2) :=
    calc _ ≤ (180 * P) * (27892955 * (N * P) ^ 2) := Nat.mul_le_mul hJ hX
      _ = 180 * 27892955 * (N ^ 2 * P * P ^ 2) := by ring
      _ ≤ 180 * 27892955 * (N ^ 2 * Q * P ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPQ))
  have hD : J * dec ≤ 15400 * 1382400 * 36864 * (N ^ 2 * Q * P ^ 2) :=
    calc J * dec ≤ 15400 * 1382400 * (N ^ 3 * (L + 1) ^ 2) := hdec
      _ ≤ 15400 * 1382400 * (N ^ 3 * (192 * P) ^ 2) := by gcongr; omega
      _ = 15400 * 1382400 * 36864 * (N ^ 2 * N * P ^ 2) := by ring
      _ ≤ 15400 * 1382400 * 36864 * (N ^ 2 * Q * P ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNQ))
  rw [e]
  omega

/-! ### The count of the row stage against `S_{A.2}` -/

/--  **`ob progRBX ≤ C · S_{A.2}`** in the environment of the row stage, with an explicit constant. -/
theorem progRBX_ob_SA2 (n p : ℕ) :
    progRBX.ob (envWRBb n p (RS.rCh n p)) [] ≤ 9246469086026815186 * IBC.SA2 n p := by
  have h := progRBX_ob_le (envWRBb n p (RS.rCh n p)) (tnB11 n p (RS.rCh n p)) (tnB12 n p (RS.rCh n p))
    (tnB13 n p (RS.rCh n p)) (tnB17 n p (RS.rCh n p)) (tnB3 n p (RS.rCh n p))
  unfold blkB at h
  rw [rowST_ob, coefX_ob, coefX_ob] at h
  set E := envWRBb n p (RS.rCh n p) with hE
  have h' : progRBX.ob E [] ≤ obEx (Prm.J n) (Prm.K₁ n p) (Prm.qQ n p)
      ((Prm.L n p + 1) * (3000 * ((min (2 ^ n) (Prm.L n p) + 1) ^ 3 * (fieldDeg n + 1) ^ 3) +
        400 * ((min (2 ^ n) (Prm.L n p) + 1) * (fieldDeg n + 1) ^ 4) +
        1300 * (2 ^ n * (min (2 ^ n) (Prm.L n p) + 1) ^ 2 * (fieldDeg n + 1) ^ 2)))
      (rowPoly (E.tnB 22) (E.tnB 23) (E.tnB 24) (E.tnB 26) (E.tnB 27) (E.tnB 28) (E.tnB 29) (E.tnB 35)
        (E.tnB 40))
      (coefPoly (E.tnB 71) (E.tnB 72) (E.tnB 73) (E.tnB 74))
      (coefPoly (E.tnB 81) (E.tnB 82) (E.tnB 83) (E.tnB 84)) := h
  refine h'.trans ?_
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
  have hdec := dec_arith (N := 2 ^ n) (L := Prm.L n p) (m := fieldDeg n) (s := 2 ^ n)
    (A := min (2 ^ n) (Prm.L n p)) hN (min_le_left _ _) (min_le_right _ _) le_rfl (J_m4_le n)
  unfold IBC.SA2
  exact final_arith hN (by omega) (by omega) hNP (GateX.J_le n p) (GateX.K₁_le n p) (GateX.qQ_le n p) hL
    hdec hR hc1 hc2

/-!  ### The traffic term at the budget -/

/-- The word length of the row stage is `O((n + p + 1)²)`. -/
theorem WWrS_leP (n p : ℕ) : WireRS.WWrS n p (RS.rCh n p) ≤ 69793283584 * (n + p + 1) ^ 2 := by
  have h1 := WireR.WWr_le n p (RS.rCh n p)
  have hV : WireM.V n p (RS.rCh n p) = GateX.U n p + RS.rCh n p := rfl
  have hr := rCh_leP n p
  have hV' : WireM.V n p (RS.rCh n p) ≤ 16511 * (n + p + 1) := by rw [hV]; unfold GateX.U; omega
  have hVV : WireM.V n p (RS.rCh n p) * WireM.V n p (RS.rCh n p) ≤ 16511 * 16511 * (n + p + 1) ^ 2 :=
    mulB hV' hV'
  have htD : WireR.tDw n p (RS.rCh n p) ≤ 135144 * (n + p + 1) := by
    have := K2w_leP n p
    have := GateX.qQ_le n p
    have := GateX.K₁_le n p
    have := GateX.L_le n p
    have := GateX.m_le n p
    unfold WireR.tDw WireR.Aqw WireR.K2r
    omega
  have hP : n + p + 1 ≤ (n + p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold WireRS.WWrS
  omega

/-- `S_{A.2} ≥ (n + p + 1)²`. -/
theorem P2_le_SA2 (n p : ℕ) : (n + p + 1) ^ 2 ≤ IBC.SA2 n p := by
  unfold IBC.SA2
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  calc (n + p + 1) ^ 2 = 1 * 1 * (n + p + 1) ^ 2 := by ring
    _ ≤ (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.one_le_pow _ _ hN) (by omega))

/--  **The traffic term of the row stage at the budget**: `ob · cB T_b ≤ C · S_{A.2} (n + p + 1)²`. -/
theorem progRBX_ob_cB_le (n p : ℕ) :
    progRBX.ob (envWRBb n p (RS.rCh n p)) [] * cB (Prm.Tb n p) ≤
      (9246469086026815186 * (4 * (4000 * 1 + 1) ^ 2)) * (IBC.SA2 n p * (n + p + 1) ^ 2) := by
  have h1 := progRBX_ob_SA2 n p
  have h2 := IBC.W1m.cB_Tb_le 1 n p
  rw [one_mul] at h2
  calc _ ≤ (9246469086026815186 * IBC.SA2 n p) * (4 * (4000 * 1 + 1) ^ 2 * (n + p + 1) ^ 2) :=
        Nat.mul_le_mul h1 h2
    _ = _ := by ring

/--
 **The traffic term of `stepsCost` for the row stage `SRB`** (template `progRBX`, the environment):
`(ob + W + 1) · cB T_b ≤ C · S_{A.2} (n + p + 1)²`, i.e. `≤ C · Bd` at the budget `Bd = S_{A.2} (n + p + 1)²`.
-/
theorem progRBX_traffic_le (n p : ℕ) {Uin} :
    (progRBX.ob (envWRBb n p (RS.rCh n p)) [] + IBC.W1m.SRB.W n p Uin + 1) * cB (Prm.Tb n p) ≤
      ((9246469086026815186 + 69793283584 + 1) * (4 * (4000 * 1 + 1) ^ 2)) *
        (IBC.SA2 n p * (n + p + 1) ^ 2) := by
  have h1 := progRBX_ob_SA2 n p
  have hW : IBC.W1m.SRB.W n p Uin ≤ 69793283584 * IBC.SA2 n p :=
    (WWrS_leP n p).trans (Nat.mul_le_mul_left _ (P2_le_SA2 n p))
  have h1' : 1 ≤ IBC.SA2 n p := le_trans (Nat.one_le_pow _ _ (by omega)) (P2_le_SA2 n p)
  have h2 := IBC.W1m.cB_Tb_le 1 n p
  rw [one_mul] at h2
  have hs : progRBX.ob (envWRBb n p (RS.rCh n p)) [] + IBC.W1m.SRB.W n p Uin + 1 ≤
      (9246469086026815186 + 69793283584 + 1) * IBC.SA2 n p := by omega
  calc _ ≤ ((9246469086026815186 + 69793283584 + 1) * IBC.SA2 n p) *
        (4 * (4000 * 1 + 1) ^ 2 * (n + p + 1) ^ 2) := Nat.mul_le_mul hs h2
    _ = _ := by ring

/-- The existential form: `∃ C, ob · cB T_b ≤ C · Bd` for `Bd = S_{A.2} (n + p + 1)²`, with the word length. -/
theorem progRBX_traffic_Bd : ∃ C : ℕ, ∀ (n p : ℕ) Uin,
    (progRBX.ob (envWRBb n p (RS.rCh n p)) [] + IBC.W1m.SRB.W n p Uin + 1) * cB (Prm.Tb n p) ≤
      C * (IBC.SA2 n p * (n + p + 1) ^ 2) :=
  ⟨_, fun n p Uin => progRBX_traffic_le n p (Uin := Uin)⟩

end WRowBT

end Refined

end LinearQuerySynthesis

