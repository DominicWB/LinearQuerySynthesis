import LinearQuerySynthesis.Consistency.ElemJ1V5Num
import LinearQuerySynthesis.Consistency.ElemJ1TopRE
import LinearQuerySynthesis.Consistency.ElemJ1V6

/-! # Theorem J.1 in elementary gates: the top-level product `TopSpecT` at the public schedule -/

/-!
* the preparation parameters `ppOf C₀ n p b` with `q = 2·bits a`, `Kh = q + 1` and
 `b = S + t + 8` stored-angle bits, `S = size C cutoff g`; the family `famOf` (`PPar.famE`);
* `mb = ⌈log₂ (L + 1)⌉`, `Nmax = 2^n` (`final_dim_le`, `final_cap1`, `final_cap2`);
* one wrap count for every level: `nA = 1300000 Z⁹ ≥ nAW`, `gA = 300000000 Z⁹ ≥ gAW` with
 `Z = S + t + 9` (`nAW_poly`, `gAW_poly`; the level walk length is at most `S`);
* the counts at most `cWT (S + t + 1)^10` (times `Lw + 1` for the gates), and the error at most
 `η_r · 256 Z⁴ + 2^{-(t+1)} ≤ 2^{-t}` (`err_le`, `Ceta_le`, `Cb_le`).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
noncomputable section
open Matrix OracleRecords RecursiveSchedule RecordPrecision RecursiveCircuit
attribute [local instance] RecursiveCircuit.nzDim nzQ_final
set_option synthInstance.maxSize 8192

/--  **The top-level product at one point**, with the size `S` of the configuration named. -/
theorem top_core (C₀ n p t S : ℕ)
    (hS : size (final C₀ n p) PublicDepth.cutoff (ScheduledBank.steps (scheduled C₀ n p) C₀) = S)
    {wd : ℝ → List Elem.OG} {ηr : ℝ} (hwd : Elem.WordsOK wd ηr) (hη0 : 0 < ηr) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw)
    (hε : ηr * ((cWT * (S + t + 1) ^ 10 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ t) :
    ∃ (Kh bF nR nP gc : ℕ) (ε : ℝ)
      (F : PrepFam ((final C₀ n p).K₂ + (Kh + bF)) (final C₀ n p).Q (2 ^ (final C₀ n p).Bbits)),
      RecursiveCircuitF.CompleteWords F ∧ ε ≤ (1 / 2 : ℝ) ^ t ∧
      Kh + bF + nR + nP ≤ cWT * (S + t + 1) ^ 10 ∧
      gc ≤ cWT * (S + t + 1) ^ 10 * (Lw + 1) ∧
      TopSpecRE (final C₀ n p) F PublicDepth.cutoff (ScheduledBank.steps (scheduled C₀ n p) C₀)
        ε nR nP gc := by
  obtain ⟨hJS, hdS, hLS, hKS, hK₁S, hK₂S, hBS, hQS, hrS, hgS⟩ :=
    le_size (final C₀ n p) PublicDepth.cutoff (ScheduledBank.steps (scheduled C₀ n p) C₀)
  rw [hS] at hJS hdS hLS hKS hK₁S hK₂S hBS hQS hrS hgS
  rw [final_Q, Nat.clog_pow 2 _ (by norm_num)] at hQS
  have eK₁ := final_K₁ C₀ n p
  have eL := final_L C₀ n p
  obtain ⟨Z, hZ⟩ : ∃ Z, S + t + 9 = Z := ⟨_, rfl⟩
  have hZ1 : 1 ≤ Z := by omega
  have hZ9 : 9 ≤ Z := by omega
  have hb2 : 2 ≤ S + t + 8 := by omega
  have hP : Elem.PLe (ppOf C₀ n p (S + t + 8)) Z :=
    ppOf_le C₀ n p _ Z (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmb := Nat.le_pow_clog (b := 2) (by norm_num) ((final C₀ n p).L + 1)
  have hmbL : Nat.clog 2 ((final C₀ n p).L + 1) ≤ (final C₀ n p).L := Elem.clog_two_le _
  have hmbK : Nat.clog 2 ((final C₀ n p).L + 1) ≤ (ppOf C₀ n p (S + t + 8)).K₁ := by
    show _ ≤ (final C₀ n p).K₁
    omega
  have hJZ : (final C₀ n p).J ≤ Z := by omega
  have hKZ : (final C₀ n p).K ≤ Z := by omega
  have hLZ : (final C₀ n p).L ≤ Z := by omega
  have hmZ : Nat.clog 2 ((final C₀ n p).L + 1) ≤ Z := by omega
  have hnR := nR_le36 (C := final C₀ n p) hP hZ1 hJZ hKZ hLZ hmZ
  have hW : ∀ i < (final C₀ n p).J, RecursiveCircuitF.WrapImpl (famOf C₀ n p (S + t + 8) hb2)
      (ScheduledBank.steps (scheduled C₀ n p) C₀) i
      (RecursiveCircuitF.nRmaxR (final C₀ n p) (ppOf C₀ n p (S + t + 8))
        (Nat.clog 2 ((final C₀ n p).L + 1)))
      (1300000 * Z ^ 9) (300000000 * Z ^ 9) 0 := by
    intro i hi
    have hw := final_wires_le C₀ n p i hi
    have hl := hgS i hi
    exact wrapImpl_of_le _ _ i _ _ _
      (nAW_poly _ i _ Z hZ1 hnR (by omega) (by omega) (by omega))
      (gAW_poly _ _ i _ Z hZ1 hnR (by omega) (by omega) (by omega) (by omega))
  have hT := RecursiveCircuitF.topSpecRE_of_levels (final C₀ n p) (ppOf C₀ n p (S + t + 8)) rfl rfl
    (final_Q C₀ n p) (final_Bbits C₀ n p) (ppOf_ok C₀ n p _) (ppOf_kh C₀ n p _) hb2
    (famOf C₀ n p (S + t + 8) hb2) (famOf_heq C₀ n p _ hb2)
    (show 0 < (final C₀ n p).K₁ by omega) hwd hwL hmb hmbK
    (fun i hi => final_dim_le C₀ n p i hi) (final_cap1 C₀ n p) (final_cap2 C₀ n p)
    PublicDepth.cutoff (ScheduledBank.steps (scheduled C₀ n p) C₀) hW
  refine ⟨(ppOf C₀ n p (S + t + 8)).Kh, (ppOf C₀ n p (S + t + 8)).b, _, _, _, _,
    famOf C₀ n p (S + t + 8) hb2,
    RecursiveCircuitF.completeWords_of_heq (final C₀ n p) (ppOf C₀ n p (S + t + 8)) rfl
      (final_Q C₀ n p) (final_Bbits C₀ n p) (ppOf_ok C₀ n p _) (ppOf_kh C₀ n p _) hb2
      (famOf C₀ n p (S + t + 8) hb2) (famOf_heq C₀ n p _ hb2), ?_, ?_, ?_, hT⟩
  · -- the error
    have h1 := err_le (ppOf C₀ n p (S + t + 8)) (final C₀ n p).d₀
      (FixedTerminal.rounds PublicDepth.cutoff) (final C₀ n p).J (final C₀ n p).L (final C₀ n p).K
      hη0.le
    refine h1.trans ?_
    have h2 := Ceta_le hZ1 hP.b hP.bB (show (final C₀ n p).d₀ ≤ Z by omega)
      (show FixedTerminal.rounds PublicDepth.cutoff ≤ Z by omega) hJZ hLZ hKZ
    have h3 : (((2 * FixedTerminal.rounds PublicDepth.cutoff + 1 : ℕ) : ℝ) + 12 * (final C₀ n p).J) *
        (3 / 2 * ((Real.pi + 1 / 8) / 2 ^ (ppOf C₀ n p (S + t + 8)).b)) ≤ (1 / 2 : ℝ) ^ (t + 1) :=
      Cb_le hrS hJS
    have hc := cW_err (X := S + t + 1) (by omega) (show Z ≤ 9 * (S + t + 1) by omega)
    have hc' : ((512 * Z ^ 4 : ℕ) : ℝ) ≤ ((cWT * (S + t + 1) ^ 10 : ℕ) : ℝ) := by exact_mod_cast hc
    have h5 : ηr * ((512 * Z ^ 4 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ t :=
      (mul_le_mul_of_nonneg_left hc' hη0.le).trans hε
    have h4 : ((Ceta (ppOf C₀ n p (S + t + 8)).b (ppOf C₀ n p (S + t + 8)).bB (final C₀ n p).d₀
        (FixedTerminal.rounds PublicDepth.cutoff) (final C₀ n p).J (final C₀ n p).L
        (final C₀ n p).K : ℕ) : ℝ) ≤ ((256 * Z ^ 4 : ℕ) : ℝ) := by exact_mod_cast h2
    have h6 := mul_le_mul_of_nonneg_left h4 hη0.le
    have e1 : (1 / 2 : ℝ) ^ (t + 1) = (1 / 2 : ℝ) ^ t / 2 := by rw [pow_succ]; ring
    push_cast at h5 h6
    linarith
  · -- the wires
    have a1 := hP.Kh
    have a2 := hP.b
    have a4 := TPool_le' hP hZ1
    have a5 := poolB_le' (C := final C₀ n p) hP hZ9 hJZ hKZ hLZ hmZ
    have a6 : (final C₀ n p).J * (Elem.poolB (ppOf C₀ n p (S + t + 8)) (final C₀ n p).K
        (final C₀ n p).L (Nat.clog 2 ((final C₀ n p).L + 1))
        (RecursiveCircuitF.nRmaxR (final C₀ n p) (ppOf C₀ n p (S + t + 8))
          (Nat.clog 2 ((final C₀ n p).L + 1))) + 1300000 * Z ^ 9) ≤
        Z * (400000 * Z ^ 5 + 1300000 * Z ^ 9) := Nat.mul_le_mul hJZ (by omega)
    have a7 := width_poly hZ1
    have a8 := cW_width (X := S + t + 1) (show Z ≤ 9 * (S + t + 1) by omega)
    omega
  · -- the gates
    have g1 := trmB_le' hP hZ1 (show (final C₀ n p).d₀ ≤ Z by omega) Lw
    rw [← rounds_cutoff] at g1
    have g2 := stGB_le' (C := final C₀ n p) hP hZ9 hJZ hKZ hLZ hmZ Lw
    have g3 : (final C₀ n p).J * (Elem.stGB (ppOf C₀ n p (S + t + 8)) (final C₀ n p).K
        (final C₀ n p).L (Nat.clog 2 ((final C₀ n p).L + 1)) Lw
        (RecursiveCircuitF.nRmaxR (final C₀ n p) (ppOf C₀ n p (S + t + 8))
          (Nat.clog 2 ((final C₀ n p).L + 1))) + 300000000 * Z ^ 9) ≤
        Z * (250000000 * Z ^ 5 * (Lw + 1) + 300000000 * Z ^ 9) := Nat.mul_le_mul hJZ (by omega)
    have g4 := gate_poly hZ1 Lw
    have g5 := cW_gate (X := S + t + 1) (show Z ≤ 9 * (S + t + 1) by omega) Lw
    omega

/--
 **The top-level product holds** at the public schedule, for every walk constant `C₀`: the top level of
the flagged randomised recursion in elementary gates (the level induction with the wrap), with
counts at most `cWT (size + t + 1)^10` and error at most `2^{-t}`.
-/
theorem topSpecT (C₀ : ℕ) : TopSpecT C₀ := by
  refine ⟨cWT, 10, ?_⟩
  intro n p t wd ηr hwd hη0 _ Lw hwL
  exact top_core C₀ n p t _ rfl hwd hη0 hwL

end
end LinearQuerySynthesis.RandomSubcubic.ElemJ1
