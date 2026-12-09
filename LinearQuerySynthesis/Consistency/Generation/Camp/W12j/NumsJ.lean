import LinearQuerySynthesis.Consistency.Generation.CampW9a.ColSize
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.EnvBd
import LinearQuerySynthesis.Consistency.Generation.Camp.W12j.SrcJ
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EnvA2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.HwBound
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1Skel
import LinearQuerySynthesis.Refined.GenCostG

set_option autoImplicit false

/-! Supporting definitions and lemmas (`Mb`, `Mg_le_Mb`, `four_Mb_le`, `nums_of`, `toMb`, `toMb1`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12j

open Exec Gen Gen.PrmC Refined Refined.GenS Refined.Bin

/-! ### The numbers from a generator and bounds -/

/-- The common bound of the numbers: `Mb = 2^{50000 Tb}` (the package's static analysis of the closed forms
gives `2^{49191 Tb}`; `Mg = 2^{2000 Tb} ≤ Mb`). -/
def Mb (n p : ℕ) : ℕ := 2 ^ (50000 * Prm.Tb n p)

theorem Mg_le_Mb (n p : ℕ) : Mg n p ≤ Mb n p := by
  rw [_root_.LinearQuerySynthesis.IBC.W12fE.Mg_eq]; unfold Mb Prm.Tb; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `4 · Mb ≤ 2^{(10⁸ + 2)(n + p + 1)}`. -/
theorem four_Mb_le (n p : ℕ) : 4 * Mb n p ≤ 2 ^ (100000002 * (n + p + 1)) := by
  unfold Mb
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by unfold Prm.Tb; omega)

/-- **The numbers of a stage at every budget**, from the generator `GenNums3 Bd S` and bounds by
`4 · Mb`. -/
theorem nums_of {Bd : ℕ → ℕ → ℕ} {S : W1k.TStage} (h : W12jG.GenNums3 Bd S)
    (hb : ∀ n p Uin, AddrP.AdmW n p Uin → S.W n p Uin ≤ 4 * Mb n p ∧ S.nIn n p Uin ≤ 4 * Mb n p ∧
      S.uo n p Uin ≤ 4 * Mb n p) (T : ℕ) :
    W1jB.NumsInB Bd 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T := by
  refine ⟨fun j => .prm j, W12jG.envN3 S, fun n p Uin _ j _ => rfl, fun g hg => h T g hg,
    ⟨100000002, fun n p Uin hA => ⟨?_, envG_tabOK _ _ _ _, _root_.LinearQuerySynthesis.IBC.W12fE.envG_beyond (by simp) (by simp)⟩⟩⟩
  obtain ⟨h1, h2, h3⟩ := hb n p Uin hA
  refine envB_mono (M := 4 * Mb n p) (envG_B ?_ (by simp) (by simp) (by simp)) (four_Mb_le n p)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl)
  · exact h1
  · exact h2
  · exact h3

/-- From a bound by `c · Mg`, `c ≤ 4`. -/
theorem toMb {x c : ℕ} (n p : ℕ) (h : x ≤ c * Mg n p) (hc : c ≤ 4) : x ≤ 4 * Mb n p := by
  have := Mg_le_Mb n p
  have : c * Mg n p ≤ 4 * Mg n p := Nat.mul_le_mul_right _ hc
  omega

theorem toMb1 {x : ℕ} (n p : ℕ) (h : x ≤ Mg n p) : x ≤ 4 * Mb n p := toMb n p (c := 1) (by omega) (by norm_num)

theorem toMbB {x : ℕ} (n p : ℕ) (h : x ≤ Mb n p) : x ≤ 4 * Mb n p := by omega

/-! ### Polynomials in the envelope -/

section Poly

variable (n p : ℕ)

theorem V_le_pow : WireM.V n p (RS.rCh n p) ≤ 2 ^ (2 * Prm.Tb n p) := by
  have h := _root_.LinearQuerySynthesis.Refined.WireCA.V_ch_le n p
  have hT : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  have h1 : Prm.Tb n p < 2 ^ Prm.Tb n p := Nat.lt_two_pow_self
  have h32 : 32 ≤ 2 ^ Prm.Tb n p :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 5 ≤ Prm.Tb n p by omega))
  have e : 2 ^ (2 * Prm.Tb n p) = 2 ^ Prm.Tb n p * 2 ^ Prm.Tb n p := by rw [two_mul, pow_add]
  have h3 : 32 * 2 ^ Prm.Tb n p ≤ 2 ^ Prm.Tb n p * 2 ^ Prm.Tb n p := Nat.mul_le_mul_right _ h32
  omega

/-- **A polynomial in `V` and `N = 2^n` is below `Mg`.** -/
theorem poly_le_Mg {a b c : ℕ} (hab : 2 * a + b + 1 ≤ 2000) (hc : c ≤ 2 ^ 20) :
    c * (WireM.V n p (RS.rCh n p) ^ a * (2 ^ n) ^ b) ≤ Mg n p := by
  have hT : 2000 ≤ Prm.Tb n p := by unfold Prm.Tb; omega
  have h1 : c ≤ 2 ^ (1 * Prm.Tb n p) := hc.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : WireM.V n p (RS.rCh n p) ^ a ≤ 2 ^ ((2 * a) * Prm.Tb n p) := by
    calc _ ≤ (2 ^ (2 * Prm.Tb n p)) ^ a := Nat.pow_le_pow_left (V_le_pow n p) a
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have h3 : (2 ^ n) ^ b ≤ 2 ^ (b * Prm.Tb n p) := by
    calc _ ≤ (2 ^ Prm.Tb n p) ^ b := Nat.pow_le_pow_left (N_le_T n p) b
      _ = _ := by rw [← pow_mul]; congr 1; ring
  exact (pmul h1 (pmul h2 h3 le_rfl) (c := 2000) (by omega)).trans (pow_le_Mg n p le_rfl)

theorem two_le_Mg : 2 ≤ Mg n p := by
  have := pow_le_Mg n p (k := 1) (by unfold Prm.Tb; omega)
  simpa using this

end Poly

/-! ### The closed forms, by reflection -/

/-- The closed-form numbers of the stages over the package's atoms `aG`. -/
aeL_def numsE (n p : ℕ) : (aG n p) ↦
  [WireT.nT n p (RS.rCh n p), WireT.outT n p (RS.rCh n p), WireC.WW n p (RS.rCh n p),
    WireR.WWr n p (RS.rCh n p), WireR.nIn n p (RS.rCh n p), WireTA.outTA n p (RS.rCh n p),
    WireCA.WWA n p (RS.rCh n p), WireRS.WWrS n p (RS.rCh n p), WireQ.outq n p]

theorem numsE_expK : expK caG numsE ≤ 50000 := by decide

section Closed

variable (n p : ℕ)

theorem numsE_le (k : ℕ) : (numsE.map (AE.eval (aG n p))).getD k 0 ≤ Mb n p :=
  le_of_expK (by unfold Prm.Tb; omega) (atomsG n p) numsE_expK (by norm_num) k

theorem nT_le : WireT.nT n p (RS.rCh n p) ≤ Mb n p := by
  have := numsE_le n p 0; rwa [numsE_val] at this
theorem outT_le : WireT.outT n p (RS.rCh n p) ≤ Mb n p := by
  have := numsE_le n p 1; rwa [numsE_val] at this
theorem WW_le : WireC.WW n p (RS.rCh n p) ≤ Mb n p := by
  have := numsE_le n p 2; rwa [numsE_val] at this
theorem WWr_le : WireR.WWr n p (RS.rCh n p) ≤ Mb n p := by
  have := numsE_le n p 3; rwa [numsE_val] at this
theorem nInR_le : WireR.nIn n p (RS.rCh n p) ≤ Mb n p := by
  have := numsE_le n p 4; rwa [numsE_val] at this
theorem outTA_le : WireTA.outTA n p (RS.rCh n p) ≤ Mb n p := by
  have := numsE_le n p 5; rwa [numsE_val] at this
theorem WWA_le : WireCA.WWA n p (RS.rCh n p) ≤ Mb n p := by
  have := numsE_le n p 6; rwa [numsE_val] at this
theorem WWrS_le : WireRS.WWrS n p (RS.rCh n p) ≤ Mb n p := by
  have := numsE_le n p 7; rwa [numsE_val] at this
theorem outq_le : WireQ.outq n p ≤ Mb n p := by
  have := numsE_le n p 8; rwa [numsE_val] at this

/-! ### The word lengths of the terminal stages -/

theorem WT_le : WireT.WT n p (RS.rCh n p) ≤ Mg n p := by
  have h := WireM.WTW_le n p (RS.rCh n p)
  have hP := poly_le_Mg n p (a := 2) (b := 0) (c := 256) (by norm_num) (by norm_num)
  have e : 256 * (WireM.V n p (RS.rCh n p) ^ 2 * (2 ^ n) ^ 0) =
      256 * (WireM.V n p (RS.rCh n p) * WireM.V n p (RS.rCh n p)) := by ring
  omega

theorem WTA_le : WireTA.WTA n p (RS.rCh n p) ≤ Mg n p := by
  have h := WireM.WTW_le n p (RS.rCh n p)
  have hle : WireTA.WTA n p (RS.rCh n p) ≤
      WireT.WT n p (RS.rCh n p) + 4 * (RS.rCh n p + WireT.eT n p + 4) := by
    unfold WireTA.WTA WireT.WT; omega
  have heS : PrmB.eS n p 0 ≤ GateX.U n p := (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0
  have hV : WireM.V n p (RS.rCh n p) = GateX.U n p + RS.rCh n p := rfl
  have hX := WireM.V_big n p (RS.rCh n p)
  have hP := poly_le_Mg n p (a := 2) (b := 0) (c := 300) (by norm_num) (by norm_num)
  have e : 300 * (WireM.V n p (RS.rCh n p) ^ 2 * (2 ^ n) ^ 0) =
      300 * (WireM.V n p (RS.rCh n p) * WireM.V n p (RS.rCh n p)) := by ring
  have hVV : 16384 * WireM.V n p (RS.rCh n p) ≤ WireM.V n p (RS.rCh n p) * WireM.V n p (RS.rCh n p) :=
    Nat.mul_le_mul_right _ hX
  have eT : WireT.eT n p = PrmB.eS n p 0 := rfl
  omega

/-! ### The recursive offsets -/

theorem J_le_V : Prm.J n ≤ WireM.V n p (RS.rCh n p) := (W1k.envV n p (RS.rCh n p)).2.1

/-- `J · (c · V^a N^b) ≤ c · V^{a+1} N^b`. -/
theorem J_mul_le (c a b : ℕ) :
    Prm.J n * (c * (WireM.V n p (RS.rCh n p) ^ a * (2 ^ n) ^ b)) ≤
      c * (WireM.V n p (RS.rCh n p) ^ (a + 1) * (2 ^ n) ^ b) := by
  calc _ ≤ WireM.V n p (RS.rCh n p) * (c * (WireM.V n p (RS.rCh n p) ^ a * (2 ^ n) ^ b)) :=
        Nat.mul_le_mul_right _ (J_le_V n p)
    _ = _ := by ring

theorem iB0_le : WireC.iB n p (RS.rCh n p) 0 ≤ Mg n p := by
  have hw := width_le n p
  have hK := KM_K1_le n p
  show OW.KM n p (RS.rCh n p) + 5 + Prm.K₁ n p ≤ _
  omega

theorem nC_le : WireC.nC n p (RS.rCh n p) ≤ 2 * Mg n p := by
  have h := W1k.iB_le n p (RS.rCh n p) (Prm.J n) le_rfl
  have h0 := iB0_le n p
  have hJ := J_mul_le n p 3 1 2
  have hP := poly_le_Mg n p (a := 2) (b := 2) (c := 3) (by norm_num) (by norm_num)
  simp only [pow_one, Nat.reduceAdd] at hJ
  show WireC.iB n p (RS.rCh n p) (Prm.J n) ≤ _
  omega

theorem outC_le : WireC.outC n p (RS.rCh n p) ≤ 4 * Mg n p := by
  have h := W1k.ocC_le n p (RS.rCh n p) (Prm.J n) le_rfl
  have h0 := nC_le n p
  have hJ := J_mul_le n p 243 1 2
  have hP := poly_le_Mg n p (a := 2) (b := 2) (c := 243) (by norm_num) (by norm_num)
  have h2 := two_le_Mg n p
  simp only [pow_one, Nat.reduceAdd] at hJ
  show WireC.oc n p (RS.rCh n p) (Prm.J n) ≤ _
  omega

theorem outR_le : WireR.outR n p (RS.rCh n p) ≤ 4 * Mb n p := by
  have h := W1k.ocR_le n p (RS.rCh n p) (Prm.J n) le_rfl
  have h0 := nInR_le n p
  have hM := Mg_le_Mb n p
  have hJ := J_mul_le n p 330 5 1
  have hP := poly_le_Mg n p (a := 6) (b := 1) (c := 330) (by norm_num) (by norm_num)
  have h2 := two_le_Mg n p
  simp only [pow_one, Nat.reduceAdd] at hJ hP
  show WireR.oc n p (RS.rCh n p) (Prm.J n) ≤ _
  omega

end Closed

section ColA

variable (n p r : ℕ)

/-- The entries of a level of the new column stage. -/
theorem nEA_le {i : ℕ} (hi : i < Prm.J n) :
    WireCA.nE n p r i ≤ 300 * (WireM.V n p r * (2 ^ n) ^ 2) := by
  obtain ⟨hL, hJ, hm, hK1, hq, hbB, hes, hWh, hU, hX⟩ := W1k.envV n p r
  have hk := _root_.LinearQuerySynthesis.Gen.PrmC.dimR_le_N n (i := i) hi.le
  have hs := _root_.LinearQuerySynthesis.Prm.s_le_N n hi
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have eq : (WireC.cP n p r 0 i).qQ = Prm.qQ n p := rfl
  have eb : (WireC.cP n p r 0 i).bB = Prm.bB n p := rfl
  have ef : (WireC.cP n p r 0 i).bF = 1 := rfl
  have hq' : (WireC.cP n p r 0 i).qQ ≤ 3 * WireM.V n p r + 3 := by rw [eq]; omega
  have hb' : (WireC.cP n p r 0 i).bB - 1 ≤ WireM.V n p r := by rw [eb]; omega
  have hf' : (WireC.cP n p r 0 i).bF ≤ WireM.V n p r + 5 := by rw [ef]; omega
  have hf1' : (WireC.cP n p r 0 i).bF - 1 ≤ WireM.V n p r + 5 := by rw [ef]; omega
  have hC := AsmT.nColC_le (WireC.cP n p r 0 i) (N := 2 ^ n) (T := WireM.V n p r) hN (by omega) hL hk hs
    hes hq' hf' hb' hf1'
  have hpre : (WireC.cP n p r 0 i).nPre ≤ (WireC.cP n p r 0 i).nCol := by
    simp only [ClC.CPar.nCol]; omega
  have q : WireM.V n p r ≤ WireM.V n p r * (2 ^ n) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have e : (2 ^ n) ^ 2 * WireM.V n p r = WireM.V n p r * (2 ^ n) ^ 2 := by ring
  show 2 + ((WireC.cP n p r 0 i).nPre + 2 * (Prm.qQ n p + 13 + 13 + 8 + 1) + 2) + 1 ≤ _
  omega

/--  **The offsets of the new column stage** (as `ocC_le`). -/
theorem ocCA_le : ∀ i ≤ Prm.J n,
    WireCA.oc n p r i ≤ WireC.nC n p r + 2 + i * (300 * (WireM.V n p r * (2 ^ n) ^ 2))
  | 0, _ => by show WireC.nC n p r + 2 ≤ _; simp
  | i + 1, hi => by
    have ih := ocCA_le i (by omega)
    have h := nEA_le n p r (i := i) (by omega)
    show WireCA.oc n p r i + WireCA.nE n p r i ≤ _
    rw [Nat.succ_mul]
    omega

end ColA

theorem outCA_le (n p : ℕ) : WireCA.outCA n p (RS.rCh n p) ≤ 4 * Mg n p := by
  have h := ocCA_le n p (RS.rCh n p) (Prm.J n) le_rfl
  have h0 := nC_le n p
  have hJ := J_mul_le n p 300 1 2
  have hP := poly_le_Mg n p (a := 2) (b := 2) (c := 300) (by norm_num) (by norm_num)
  have h2 := two_le_Mg n p
  simp only [pow_one, Nat.reduceAdd] at hJ
  show WireCA.oc n p (RS.rCh n p) (Prm.J n) ≤ _
  omega

/-!  ### Theorem A.2: the stages (`STA`, `SCA`, `SRB`, `SQ`) -/

theorem numsTA_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1m.STA) (T : ℕ) :
    W1jB.NumsInB Bd 3 (fun n p Uin j => [W1m.STA.W n p Uin, W1m.STA.nIn n p Uin, W1m.STA.uo n p Uin].getD j 0)
      T :=
  nums_of h (fun n p _ _ => ⟨toMb1 n p (WTA_le n p), toMbB n p (nT_le n p), toMbB n p (outTA_le n p)⟩) T

theorem numsCA_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1m.SCA) (T : ℕ) :
    W1jB.NumsInB Bd 3 (fun n p Uin j => [W1m.SCA.W n p Uin, W1m.SCA.nIn n p Uin, W1m.SCA.uo n p Uin].getD j 0)
      T :=
  nums_of h (fun n p _ _ => ⟨toMbB n p (WWA_le n p), toMb n p (nC_le n p) (by norm_num),
    toMb n p (outCA_le n p) (by norm_num)⟩) T

theorem numsRB_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1m.SRB) (T : ℕ) :
    W1jB.NumsInB Bd 3 (fun n p Uin j => [W1m.SRB.W n p Uin, W1m.SRB.nIn n p Uin, W1m.SRB.uo n p Uin].getD j 0)
      T :=
  nums_of h (fun n p _ _ => ⟨toMbB n p (WWrS_le n p), toMbB n p (nInR_le n p), outR_le n p⟩) T

theorem Wq_le (n p : ℕ) : WireQ.Wq n p ≤ Mg n p := _root_.LinearQuerySynthesis.IBC.W12fE.Wh_leM n p

theorem numsQ_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1m.SQ) (T : ℕ) :
    W1jB.NumsInB Bd 3 (fun n p Uin j => [W1m.SQ.W n p Uin, W1m.SQ.nIn n p Uin, W1m.SQ.uo n p Uin].getD j 0) T :=
  nums_of h (fun n p _ _ => ⟨toMb1 n p (Wq_le n p), toMb1 n p (_root_.LinearQuerySynthesis.IBC.W12fE.nInq_leM n p), toMbB n p (outq_le n p)⟩) T

/--
 The templates of the permutation stage's numbers in `envQ` (`[W_q - 1, K₁, N, n_in, B_q, J, L]`):
`W_q = (W_q - 1) + 1`, `n_in`, `o_q = n_in + J B_q`.
-/
def tQ (j : ℕ) : NE :=
  [NE.add (.prm 0) (.lit 1), .prm 3, .add (.prm 3) (.mul (.prm 5) (.prm 4))].getD j (.lit 0)

theorem tQ_eval (n p j : ℕ) (hj : j < 3) :
    (tQ j).eval (PermQT.envQ n p) [] = [WireQ.Wq n p, WireQ.nInq n p, WireQ.outq n p].getD j 0 := by
  have hW : 1 ≤ WireQ.Wq n p := by show 1 ≤ PrmB.Wh n p; unfold PrmB.Wh; omega
  interval_cases j
  · show WireQ.Wq n p - 1 + 1 = WireQ.Wq n p; omega
  · rfl
  · rfl

/--
 **The numbers of the permutation stage from `envQ`** (no new statement): at every budget at which
`envQ` has a generator, `T ≥ 2`.
-/
theorem numsQ_envQ {Bd : ℕ → ℕ → ℕ} {T : ℕ} (hT : 2 ≤ T)
    (h : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (fun n p _ => PermQT.envQ n p) g T) :
    W1jB.NumsInB Bd 3 (fun n p Uin j => [W1m.SQ.W n p Uin, W1m.SQ.nIn n p Uin, W1m.SQ.uo n p Uin].getD j 0) T :=
  ⟨tQ, fun n p _ => PermQT.envQ n p, fun n p _ _ j hj => tQ_eval n p j hj, h, W12bOK.envOKA_envQ' T hT⟩

/--  **The permutation stage's numbers at `BdA2`** from the target `GenQ` and `BdG_fit`. -/
theorem numsQ_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenQ) (T : ℕ) (hT : 2 ≤ T) :
    W1jB.NumsInB D12.BdA2 3
      (fun n p Uin j => [W1m.SQ.W n p Uin, W1m.SQ.nIn n p Uin, W1m.SQ.uo n p Uin].getD j 0) T :=
  numsQ_envQ hT (fun g hg => D12.W12b.genQ_A2 hfit hgen T hT g hg)

/--
 **The environment fields of the four later stages of Theorem A.2 at `BdA2`** (`TStageInV.src`,
`TStageInV.nums` of `STA`, `SCA`, `SRB`, `SQ`; the permutation stage's source is `srcQ_A2`),
at one table count `T ≥ 6`, from the target generator statements at `BdA2`.
-/
theorem envA2_all (hfit : W1jB.BdG_fit) (hQ : W1jB.GenQ) (hSQ : W1jB.GenSrcQ)
    (h1 : W12jG.GenSrc1 D12.BdA2) (hR : W12jG.GenSrcR D12.BdA2) (hC : W12jG.GenSrcC D12.BdA2)
    (nTA : W12jG.GenNums3 D12.BdA2 W1m.STA) (nCA : W12jG.GenNums3 D12.BdA2 W1m.SCA)
    (nRB : W12jG.GenNums3 D12.BdA2 W1m.SRB) (T : ℕ) (hT : 6 ≤ T) :
    W1jB.SrcInGB D12.BdA2 W1m.STA.src W1m.STA.nIn T ∧ W1jB.SrcInGB D12.BdA2 W1m.SCA.src W1m.SCA.nIn T ∧
    W1jB.SrcInGB D12.BdA2 W1m.SRB.src W1m.SRB.nIn T ∧ W1jB.SrcInGB D12.BdA2 W1m.SQ.src W1m.SQ.nIn T ∧
    W1jB.NumsInB D12.BdA2 3
      (fun n p Uin j => [W1m.STA.W n p Uin, W1m.STA.nIn n p Uin, W1m.STA.uo n p Uin].getD j 0) T ∧
    W1jB.NumsInB D12.BdA2 3
      (fun n p Uin j => [W1m.SCA.W n p Uin, W1m.SCA.nIn n p Uin, W1m.SCA.uo n p Uin].getD j 0) T ∧
    W1jB.NumsInB D12.BdA2 3
      (fun n p Uin j => [W1m.SRB.W n p Uin, W1m.SRB.nIn n p Uin, W1m.SRB.uo n p Uin].getD j 0) T ∧
    W1jB.NumsInB D12.BdA2 3
      (fun n p Uin j => [W1m.SQ.W n p Uin, W1m.SQ.nIn n p Uin, W1m.SQ.uo n p Uin].getD j 0) T :=
  ⟨src1_of h1 T, srcC_of hC T hT, srcR_of hR T, D12.W12b.srcQ_A2 hfit hSQ T (by omega), numsTA_of nTA T,
    numsCA_of nCA T, numsRB_of nRB T, numsQ_A2 hfit hQ T (by omega)⟩

/-!  ### Theorem A.1: the stages (`ST`, `SC`, `SR`, `SQ`) at `BdA1 k` -/

theorem numsT_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1k.ST) (T : ℕ) :
    W1jB.NumsInB Bd 3 (fun n p Uin j => [W1k.ST.W n p Uin, W1k.ST.nIn n p Uin, W1k.ST.uo n p Uin].getD j 0) T :=
  nums_of h (fun n p _ _ => ⟨toMb1 n p (WT_le n p), toMbB n p (nT_le n p), toMbB n p (outT_le n p)⟩) T

theorem numsC_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1k.SC) (T : ℕ) :
    W1jB.NumsInB Bd 3 (fun n p Uin j => [W1k.SC.W n p Uin, W1k.SC.nIn n p Uin, W1k.SC.uo n p Uin].getD j 0) T :=
  nums_of h (fun n p _ _ => ⟨toMbB n p (WW_le n p), toMb n p (nC_le n p) (by norm_num),
    toMb n p (outC_le n p) (by norm_num)⟩) T

theorem numsR_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1k.SR) (T : ℕ) :
    W1jB.NumsInB Bd 3 (fun n p Uin j => [W1k.SR.W n p Uin, W1k.SR.nIn n p Uin, W1k.SR.uo n p Uin].getD j 0) T :=
  nums_of h (fun n p _ _ => ⟨toMbB n p (WWr_le n p), toMbB n p (nInR_le n p), outR_le n p⟩) T

theorem numsQ1_of {Bd : ℕ → ℕ → ℕ} (h : W12jG.GenNums3 Bd W1k.SQ) (T : ℕ) :
    W1jB.NumsInB Bd 3 (fun n p Uin j => [W1k.SQ.W n p Uin, W1k.SQ.nIn n p Uin, W1k.SQ.uo n p Uin].getD j 0) T :=
  nums_of h (fun n p _ _ => ⟨toMb1 n p (Wq_le n p), toMb1 n p (_root_.LinearQuerySynthesis.IBC.W12fE.nInq_leM n p), toMbB n p (outq_le n p)⟩) T

/--
 **The environment fields of the four later stages of Theorem A.1 at `BdA1 k`** (`TStageInB.src`,
`TStageInB.nums` of `ST`, `SC`, `SR`, `SQ`), at one table count `T ≥ 6`, from the target generator
statements at `BdA1 k` (the permutation stage's source: `GenSrcQ`-type generator at `BdA1 k`).
-/
theorem envA1_all (k : ℕ)
    (h1 : W12jG.GenSrc1 (W1k.BdA1 k)) (hR : W12jG.GenSrcR (W1k.BdA1 k)) (hC : W12jG.GenSrcC (W1k.BdA1 k))
    (hSQ : ∀ T, 3 ≤ T → ∀ g, 4 ≤ g →
      W1jB.EnvGenZAB (W1k.BdA1 k) (fun n p _ => PermQT.envSrcQ n p (RS.rCh n p)) g T)
    (nT : W12jG.GenNums3 (W1k.BdA1 k) W1k.ST) (nC : W12jG.GenNums3 (W1k.BdA1 k) W1k.SC)
    (nR : W12jG.GenNums3 (W1k.BdA1 k) W1k.SR) (nQ : W12jG.GenNums3 (W1k.BdA1 k) W1k.SQ) (T : ℕ) (hT : 6 ≤ T) :
    W1jB.SrcInGB (W1k.BdA1 k) W1k.ST.src W1k.ST.nIn T ∧ W1jB.SrcInGB (W1k.BdA1 k) W1k.SC.src W1k.SC.nIn T ∧
    W1jB.SrcInGB (W1k.BdA1 k) W1k.SR.src W1k.SR.nIn T ∧ W1jB.SrcInGB (W1k.BdA1 k) W1k.SQ.src W1k.SQ.nIn T ∧
    W1jB.NumsInB (W1k.BdA1 k) 3
      (fun n p Uin j => [W1k.ST.W n p Uin, W1k.ST.nIn n p Uin, W1k.ST.uo n p Uin].getD j 0) T ∧
    W1jB.NumsInB (W1k.BdA1 k) 3
      (fun n p Uin j => [W1k.SC.W n p Uin, W1k.SC.nIn n p Uin, W1k.SC.uo n p Uin].getD j 0) T ∧
    W1jB.NumsInB (W1k.BdA1 k) 3
      (fun n p Uin j => [W1k.SR.W n p Uin, W1k.SR.nIn n p Uin, W1k.SR.uo n p Uin].getD j 0) T ∧
    W1jB.NumsInB (W1k.BdA1 k) 3
      (fun n p Uin j => [W1k.SQ.W n p Uin, W1k.SQ.nIn n p Uin, W1k.SQ.uo n p Uin].getD j 0) T :=
  ⟨src1_of h1 T, srcC_of hC T hT, srcR_of hR T,
    ⟨PermQT.srcQN, fun n p _ => PermQT.envSrcQ n p (RS.rCh n p),
      fun n p _ _ _ hq => PermQT.srcQN_eval (PermQT.srcOK_envSrcQ n p (RS.rCh n p)) hq,
      fun g hg => hSQ T (by omega) g hg, W12bOK.envOKA_envSrcQ' T (by omega)⟩,
    numsT_of nT T, numsC_of nC T, numsR_of nR T, numsQ1_of nQ T⟩

end W12j

end IBC

end LinearQuerySynthesis

