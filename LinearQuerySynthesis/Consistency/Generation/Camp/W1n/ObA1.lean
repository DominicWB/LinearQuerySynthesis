import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.RowBnd
import LinearQuerySynthesis.Consistency.Generation.Camp.W1n.ObT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1n.ObR
import LinearQuerySynthesis.Consistency.Generation.Camp.W1d.PermQ
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1Skel

set_option autoImplicit false

/-!
The templates and environments are those whose evaluation is proved by (`progTX_eval_envWTb`,
`progCTb_eval`, `progRX_eval_envWRb`, `progQX_eval_envQ`), at `r = RS.rCh n p`:

| stage | template | environment | count `ob` (here) |
| --- | --- | --- | --- |
| `ST` | `WTermT.progTX` | `envWTb n p r` | `≤ 28860 U²` |
| `SC` | `WCT.progCT` | `envCb n p r` | `≤ 103954 (U² N³ + U³ N²)` |
| `SR` | `WRowT.progRX` | `envWRb n p r` | `≤ 38968 (U² N³ + U⁸ N²)` |
| `SQ` | `PermQT.progQX` | `envQ n p` | `≤ 1314 U² N²` (from `progQX_ob_envQ`) |

with `U = 16384 (n + p + 1)`, `N = 2^n`. From these (see `BdA1_mono`, `U_le`, `U_shape`, `cB_Tb_le`, `mul_cB_le`, `obT_bd`, ...).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace W1n

open Gen RT XC SLC SLC.WExp IBC IBC.W1k

/-! ### Arithmetic -/


theorem BdA1_mono {k k' : ℕ} (h : k ≤ k') (n p : ℕ) : BdA1 k n p ≤ BdA1 k' n p :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem U_le (n p : ℕ) : GateX.U n p ≤ 16384 * ((n + 1) * (p + 1)) := by
  have : GateX.U n p = 16384 * (n + p + 1) := rfl
  rw [this]
  exact Nat.mul_le_mul_left _ (by nlinarith)

/-- The two shapes of the counts against `(p + 1)^{d+2} N³ (n + 1)²`, at `U = 16384 (n + p + 1)`. -/
theorem U_shape (n p d : ℕ) (hd : 1 ≤ d) :
    GateX.U n p ^ 2 * (2 ^ n) ^ 3 + GateX.U n p ^ d * (2 ^ n) ^ 2 ≤
      (16384 ^ 2 + 16384 ^ d * d ^ d) * ((p + 1) ^ (d + 2) * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) := by
  have h := shape_le 16384 d n p hd
  have hU := U_le n p
  have a1 : GateX.U n p ^ 2 ≤ (16384 * ((n + 1) * (p + 1))) ^ 2 := Nat.pow_le_pow_left hU 2
  have a2 : GateX.U n p ^ d ≤ (16384 * ((n + 1) * (p + 1))) ^ d := Nat.pow_le_pow_left hU d
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ a1) (Nat.mul_le_mul_right _ a2)).trans h

theorem cB_Tb_le (n p : ℕ) : cB (Prm.Tb n p) ≤ 64032004 * ((n + 1) ^ 2 * (p + 1) ^ 2) := by
  have hT : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  have h1 : 2 * Prm.Tb n p + 1 ≤ 4001 * ((n + 1) * (p + 1)) := by rw [hT]; nlinarith
  have h2 := Nat.pow_le_pow_left h1 2
  unfold cB
  calc 4 * (2 * Prm.Tb n p + 1) ^ 2 ≤ 4 * (4001 * ((n + 1) * (p + 1))) ^ 2 := Nat.mul_le_mul_left _ h2
    _ = 64032004 * ((n + 1) ^ 2 * (p + 1) ^ 2) := by ring

/-- A count `≤ K (p + 1)^k N³ (n + 1)²` times `cB(T_b)` is at most `64032004 K BdA1 (k + 2)`. -/
theorem mul_cB_le {x K k n p : ℕ} (h : x ≤ K * ((p + 1) ^ k * ((2 ^ n) ^ 3 * (n + 1) ^ 2))) :
    x * cB (Prm.Tb n p) ≤ 64032004 * K * BdA1 (k + 2) n p := by
  calc x * cB (Prm.Tb n p) ≤ K * ((p + 1) ^ k * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) *
        (64032004 * ((n + 1) ^ 2 * (p + 1) ^ 2)) := Nat.mul_le_mul h (cB_Tb_le n p)
    _ = 64032004 * K * BdA1 (k + 2) n p := by unfold BdA1; ring

/-! ### The counts against `(p + 1)^k N³ (n + 1)²` -/

theorem obT_bd (n p : ℕ) :
    WTermT.progTX.ob (WTermT.envWTb n p (RS.rCh n p)) [] ≤
      28860 * (16384 ^ 2 + 16384 ^ 2 * 2 ^ 2) * ((p + 1) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) := by
  have h := progTX_ob_envWTb n p (RS.rCh n p) (_root_.LinearQuerySynthesis.Refined.WRowBT.rCh_leT n p)
  have hs := U_shape n p 2 (by norm_num)
  have hN : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  have a : GateX.U n p ^ 2 ≤ GateX.U n p ^ 2 * (2 ^ n) ^ 3 + GateX.U n p ^ 2 * (2 ^ n) ^ 2 :=
    le_add_left (Nat.le_mul_of_pos_right _ hN)
  calc _ ≤ 28860 * GateX.U n p ^ 2 := h
    _ ≤ 28860 * ((16384 ^ 2 + 16384 ^ 2 * 2 ^ 2) * ((p + 1) ^ (2 + 2) * ((2 ^ n) ^ 3 * (n + 1) ^ 2))) :=
      Nat.mul_le_mul_left _ (a.trans hs)
    _ = _ := by ring

theorem obC_bd (n p : ℕ) :
    WCT.progCT.ob (WCT.envCb n p (RS.rCh n p)) [] ≤
      103954 * (16384 ^ 2 + 16384 ^ 3 * 3 ^ 3) * ((p + 1) ^ 5 * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) := by
  have h := progCT_ob_envCb n p (RS.rCh n p) (_root_.LinearQuerySynthesis.Refined.WRowBT.rCh_leT n p)
  have hs := U_shape n p 3 (by norm_num)
  calc _ ≤ _ := h
    _ ≤ 103954 * ((16384 ^ 2 + 16384 ^ 3 * 3 ^ 3) * ((p + 1) ^ (3 + 2) * ((2 ^ n) ^ 3 * (n + 1) ^ 2))) :=
      Nat.mul_le_mul_left _ hs
    _ = _ := by ring

theorem obR_bd (n p : ℕ) :
    WRowT.progRX.ob (WRowT.envWRb n p (RS.rCh n p)) [] ≤
      38968 * (16384 ^ 2 + 16384 ^ 8 * 8 ^ 8) * ((p + 1) ^ 10 * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) := by
  have h := progRX_ob_envWRb n p (RS.rCh n p) (_root_.LinearQuerySynthesis.Refined.WRowBT.rCh_leT n p)
  have hs := U_shape n p 8 (by norm_num)
  calc _ ≤ _ := h
    _ ≤ 38968 * ((16384 ^ 2 + 16384 ^ 8 * 8 ^ 8) * ((p + 1) ^ (8 + 2) * ((2 ^ n) ^ 3 * (n + 1) ^ 2))) :=
      Nat.mul_le_mul_left _ hs
    _ = _ := by ring

/--  the count of the permutation-stage template, against `U² N²`. -/
theorem progQX_ob_envQ_le (n p : ℕ) :
    GenS.PermQT.progQX.ob (GenS.PermQT.envQ n p) [] ≤ 1314 * (GateX.U n p ^ 2 * (2 ^ n) ^ 2) := by
  have h := GenS.PermQT.progQX_ob_envQ n p
  obtain ⟨-, -, -, hJ, -, hK₁, -⟩ := GateX.env n p
  have hX : 1 ≤ GateX.U n p := GateX.one_le_U n p
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hNm : AddrP.Nm n = 2 ^ n := rfl
  have hB : WireQ.Bq n ≤ 9 * 2 ^ n := by
    show 2 * AddrP.Nm n + 7 ≤ _; rw [hNm]; omega
  set U := GateX.U n p
  set N := 2 ^ n
  have a1 : Prm.J n * WireQ.Bq n ≤ U * (9 * N) := Nat.mul_le_mul hJ hB
  have a2 : Prm.J n * WireQ.Bq n * AddrP.Nm n ≤ U * (9 * N) * N := Nat.mul_le_mul a1 hNm.le
  have a3 : Prm.J n * WireQ.Bq n * Prm.K₁ n p ≤ U * (9 * N) * U := Nat.mul_le_mul a1 hK₁
  have hUU : U ≤ U ^ 2 := by nlinarith
  have hNN : N ≤ N ^ 2 := by nlinarith
  have m0 : 1 ≤ U ^ 2 * N ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have m1 : U ≤ U ^ 2 * N ^ 2 := hUU.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have m2 : U * (9 * N) ≤ 9 * (U ^ 2 * N ^ 2) := by
    have := Nat.mul_le_mul hUU hNN
    nlinarith
  have m3 : U * (9 * N) * N ≤ 9 * (U ^ 2 * N ^ 2) := by
    have := Nat.mul_le_mul_right (N ^ 2) hUU
    nlinarith
  have m4 : U * (9 * N) * U ≤ 9 * (U ^ 2 * N ^ 2) := by
    have := Nat.mul_le_mul_left (U ^ 2) hNN
    nlinarith
  omega

theorem obQ_bd (n p : ℕ) :
    GenS.PermQT.progQX.ob (GenS.PermQT.envQ n p) [] ≤
      1314 * (16384 ^ 2 + 16384 ^ 2 * 2 ^ 2) * ((p + 1) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) := by
  have h := progQX_ob_envQ_le n p
  have hs := U_shape n p 2 (by norm_num)
  have a : GateX.U n p ^ 2 * (2 ^ n) ^ 2 ≤ GateX.U n p ^ 2 * (2 ^ n) ^ 3 + GateX.U n p ^ 2 * (2 ^ n) ^ 2 :=
    le_add_left le_rfl
  calc _ ≤ 1314 * (GateX.U n p ^ 2 * (2 ^ n) ^ 2) := h
    _ ≤ 1314 * ((16384 ^ 2 + 16384 ^ 2 * 2 ^ 2) * ((p + 1) ^ (2 + 2) * ((2 ^ n) ^ 3 * (n + 1) ^ 2))) :=
      Nat.mul_le_mul_left _ (a.trans hs)
    _ = _ := by ring

/-! ### The traffic term of a stage step, in the shape of `TStageInB` -/

theorem W_succ_le_sz (S : TStage) (n p : ℕ) (Uin : UM n p) : S.W n p Uin + 1 ≤ S.sz n p Uin := by
  unfold TStage.sz stH
  exact Nat.le_mul_of_pos_left _ (by omega)

/-- **The traffic term of the step of a stage** from a count `≤ K (p + 1)^k N³ (n + 1)²`. -/
theorem traffic_of (S : TStage) (q : XP) (E : (n p : ℕ) → UM n p → Env) {K k₀ : ℕ}
    (hob : ∀ n p Uin, q.ob (E n p Uin) [] ≤ K * ((p + 1) ^ k₀ * ((2 ^ n) ^ 3 * (n + 1) ^ 2)))
    (k : ℕ) (hk : k₀ + 2 ≤ k) (n p : ℕ) (Uin : UM n p) :
    (q.ob (E n p Uin) [] + S.W n p Uin + 1) * cB (Prm.Tb n p) ≤
      (64032004 * K + 1) * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + BdA1 k n p) := by
  have h1 := mul_cB_le (hob n p Uin)
  have h2 := BdA1_mono hk n p
  have h3 := Nat.mul_le_mul_right (cB (Prm.Tb n p)) (W_succ_le_sz S n p Uin)
  have h4 : S.sz n p Uin * cB (Prm.Tb n p) ≤
      ((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have h5 : 64032004 * K * BdA1 (k₀ + 2) n p ≤ 64032004 * K * BdA1 k n p := Nat.mul_le_mul_left _ h2
  have e : (q.ob (E n p Uin) [] + S.W n p Uin + 1) * cB (Prm.Tb n p) =
      q.ob (E n p Uin) [] * cB (Prm.Tb n p) + (S.W n p Uin + 1) * cB (Prm.Tb n p) := by ring
  rw [e]
  generalize ((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) = A at *
  generalize BdA1 k n p = B at *
  nlinarith

/-- The constant of the terminal stage. -/
abbrev KT : ℕ := 64032004 * (28860 * (16384 ^ 2 + 16384 ^ 2 * 2 ^ 2)) + 1
/-- The constant of the column stage. -/
abbrev KC : ℕ := 64032004 * (103954 * (16384 ^ 2 + 16384 ^ 3 * 3 ^ 3)) + 1
/-- The constant of the row stage. -/
abbrev KR : ℕ := 64032004 * (38968 * (16384 ^ 2 + 16384 ^ 8 * 8 ^ 8)) + 1
/-- The constant of the permutation stage. -/
abbrev KQ : ℕ := 64032004 * (1314 * (16384 ^ 2 + 16384 ^ 2 * 2 ^ 2)) + 1

/-- **The traffic of the terminal stage** (`k ≥ 6`). -/
theorem ST_traffic (k : ℕ) (hk : 6 ≤ k) (n p : ℕ) (Uin : UM n p) :
    (WTermT.progTX.ob (WTermT.envWTb n p (RS.rCh n p)) [] + ST.W n p Uin + 1) * cB (Prm.Tb n p) ≤
      KT * (((ST.circ n p Uin).length + ST.sz n p Uin) * cB (Prm.Tb n p) + BdA1 k n p) :=
  traffic_of ST WTermT.progTX (fun n p _ => WTermT.envWTb n p (RS.rCh n p)) (fun n p _ => obT_bd n p) k hk n p Uin

/-- **The traffic of the column stage** (`k ≥ 7`). -/
theorem SC_traffic (k : ℕ) (hk : 7 ≤ k) (n p : ℕ) (Uin : UM n p) :
    (WCT.progCT.ob (WCT.envCb n p (RS.rCh n p)) [] + SC.W n p Uin + 1) * cB (Prm.Tb n p) ≤
      KC * (((SC.circ n p Uin).length + SC.sz n p Uin) * cB (Prm.Tb n p) + BdA1 k n p) :=
  traffic_of SC WCT.progCT (fun n p _ => WCT.envCb n p (RS.rCh n p)) (fun n p _ => obC_bd n p) k hk n p Uin

/-- **The traffic of the row stage** (`k ≥ 12`). -/
theorem SR_traffic (k : ℕ) (hk : 12 ≤ k) (n p : ℕ) (Uin : UM n p) :
    (WRowT.progRX.ob (WRowT.envWRb n p (RS.rCh n p)) [] + SR.W n p Uin + 1) * cB (Prm.Tb n p) ≤
      KR * (((SR.circ n p Uin).length + SR.sz n p Uin) * cB (Prm.Tb n p) + BdA1 k n p) :=
  traffic_of SR WRowT.progRX (fun n p _ => WRowT.envWRb n p (RS.rCh n p)) (fun n p _ => obR_bd n p) k hk n p Uin

/-- **The traffic of the permutation stage** (`k ≥ 6`). -/
theorem SQ_traffic (k : ℕ) (hk : 6 ≤ k) (n p : ℕ) (Uin : UM n p) :
    (GenS.PermQT.progQX.ob (GenS.PermQT.envQ n p) [] + SQ.W n p Uin + 1) * cB (Prm.Tb n p) ≤
      KQ * (((SQ.circ n p Uin).length + SQ.sz n p Uin) * cB (Prm.Tb n p) + BdA1 k n p) :=
  traffic_of SQ GenS.PermQT.progQX (fun n p _ => GenS.PermQT.envQ n p) (fun n p _ => obQ_bd n p) k hk n p Uin

/-! ### The cost clause of `TStageInB.tmpl` -/

/-- The cost of the one step of a stage: the counted cost of `stepC` and the traffic term. -/
theorem stepsCost_one (W z0 z1 Zt : ℕ) (q : XP) (E : Env) (σ : CSt) :
    stepsCost W z0 z1 Zt [(q, E, 0)] σ =
      (stepC E 0 q W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost +
        (q.ob E [] + W + 1) * cB Zt := by
  simp only [stepsCost, add_zero]

/-- **The cost clause of `TStageInB.tmpl`** from the traffic bound (`ST_traffic`, …) and a bound on the
counted cost of `stepC` from the initial compile state. -/
theorem tStage_cost_of (Bd : ℕ → ℕ → ℕ) (S : TStage) (q : XP) (E : (n p : ℕ) → UM n p → Env) {K₁ K₂ : ℕ}
    (htr : ∀ n p Uin, AddrP.Adm n p Uin →
      (q.ob (E n p Uin) [] + S.W n p Uin + 1) * cB (Prm.Tb n p) ≤
        K₁ * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p))
    (hst : ∀ n p Uin, AddrP.Adm n p Uin →
      (stepC (E n p Uin) 0 q (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1)
        (2 ^ S.W n p Uin) (initS (S.W n p Uin) (S.nIn n p Uin)).1 (initS (S.W n p Uin) (S.nIn n p Uin)).2.1
        (initS (S.W n p Uin) (S.nIn n p Uin)).2.2.1 (initS (S.W n p Uin) (S.nIn n p Uin)).2.2.2.1
        (initS (S.W n p Uin) (S.nIn n p Uin)).2.2.2.2).cost ≤
        K₂ * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p)) :
    ∀ n p Uin, AddrP.Adm n p Uin →
      stepsCost (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (Prm.Tb n p)
          [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        (K₁ + K₂) * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p) := by
  intro n p Uin hA
  rw [stepsCost_one]
  have h := Nat.add_le_add (hst n p Uin hA) (htr n p Uin hA)
  rw [Nat.add_mul K₁ K₂]
  omega

/-! ### `uoLt` -/

theorem ST_uoLt : ∀ n p Uin, AddrP.Adm n p Uin → ST.uo n p Uin < ST.nIn n p Uin + (ST.prog n p Uin).length :=
  fun n p _ _ => WireT.outT_lt n p (RS.rCh n p)

theorem SC_uoLt : ∀ n p Uin, AddrP.Adm n p Uin → SC.uo n p Uin < SC.nIn n p Uin + (SC.prog n p Uin).length :=
  fun n p _ _ => by
    have := WireC.progC_length n p (RS.rCh n p)
    show WireC.outC n p (RS.rCh n p) < WireC.nC n p (RS.rCh n p) + (WireC.progC n p (RS.rCh n p)).length
    omega

theorem SR_uoLt : ∀ n p Uin, AddrP.AdmW n p Uin → SR.uo n p Uin < SR.nIn n p Uin + (SR.prog n p Uin).length :=
  fun n p _ _ => by
    have := WireR.progR_length n p (RS.rCh n p)
    show WireR.outR n p (RS.rCh n p) < WireR.nIn n p (RS.rCh n p) + (WireR.progR n p (RS.rCh n p)).length
    omega

theorem SQ_uoLt : ∀ n p Uin, AddrP.Adm n p Uin → SQ.uo n p Uin < SQ.nIn n p Uin + (SQ.prog n p Uin).length :=
  fun n p _ _ => by
    have := WireQ.progQ_length n p
    show WireQ.nInq n p + Prm.J n * WireQ.Bq n < WireQ.nInq n p + (WireQ.progQ n p).length
    omega

end W1n

end Refined

end LinearQuerySynthesis

