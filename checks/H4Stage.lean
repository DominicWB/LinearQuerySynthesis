import LinearQuerySynthesis.Refined.StageLoc
import LinearQuerySynthesis.Refined.CoefGen
import LinearQuerySynthesis.CheckAudit

open scoped Matrix

/-! One amplified stage of the refined construction with coefficient records (Appendix H.4).

`Refined.PrepX`: Lemma D.1 with a flag register `F` (the flag and a rotation workspace), interval
unitaries `U_w` and phase gates `Φ_w` read from the record word, each unitary for every word. If at the
record word of every nonempty label `U_w|0, f₀⟩` is within `ε_U` of the uniform interval state with
clean `F` and `Φ_w|0, f₀⟩` within `ε_Φ` of the phase, the preparation is within `ε_U + ε_Φ` of the target
on the clean scratch. The workspace is not reset exactly; its leakage is part of the two errors.

`Refined.CoefR`: the coefficient records. The record code of `(l, d, k)` and the width `h_d` are kept;
the binary flag residue is replaced by the flag numerators `flagCN r d = ⌊2^r √((4d - 2^h)/(4d))⌋` and
`flagSN r d = ⌊2^r √(2^h/(4d))⌋` (one quotient and one integer square root each, `Coeffs.sqrtRatio`)
and the phase numerators `phCN r β k`, `phSN r β k` (the evaluator's root of unity raised to `k` at
`r + 2β + 10` bits, rounded and clamped). Each is within `2^{-r}` of its target after division by `2^r`.

`Refined.IvC`: the interval unitary and the phase with one amplification round of the coefficient
gadget each, on the flag register `Unif r × Fin 2 × Bool`. `oaaRound_clean`: an amplification round
uses the preparation forward, reversed and forward; the reversed use is bounded by unitarity, so the
round is within `3δ` of the ideal on the clean workspace. `famX`: `ε_U = 24·2^{-r}`, `ε_Φ = 8·2^{-r}`.

`Refined.Bin.stageCX_boundR` (with `CoefS.stageCoef_bound`): the stage with these preparations and an
abstract child is within `α' + 16(4^{-L} + η + 256·2^{-r})` of `π V` on its data port; the reversed
stage has the same bound against `(π V)†`; both directions make `26` parity queries plus the child's.

`Refined.Bin.CoefO.PrmC.oracleBitC`: the Boolean oracle with coefficient records; at the interval-flag
site of the input column preparation of level `i + 1` its bit is the parity of the mask with the
coefficient record word of the label owning the decoded offset (`oracleC_flagSite`, `wordF₁_famCE`).
The stage reads exactly these words (`stageWordRX_famX`); the rotation workspace is never part of an
address.

`Refined.Bin.stageCL` (`StageLoc.lean`): the same stage with **local reflections**. The amplification
rounds of `stageCX` reflect about ports that also hold the whole child register at its clean value;
`stageCL` reflects on the encoder registers of the stage only (`liftR reflInL`, `liftR reflOutL`) and
never refers to the child register's clean value. The unamplified encoders act as the identity on the
child register, so on the clean-child slice the two reflections give the same amplified encoder; the
compressed block of the stage is unchanged (`stageCL_block`, `stageCL_block_adj`), and the bounds hold
as before (`stageCL_boundR`, `stageCL_boundR_adj`, `stageCoefL_bound`, `stageCoefL_bound_adj`).
`gate₆_mul_gate₅`: the output encoder's Fourier transform followed by `z ↦ -z` is the inverse transform.

This file checks the logical stage. The direct-wire elementary assembly is checked separately;
see `Refined.RS.EnvL.stGOX_le` and `Refined.RS.refined_wire_sharp_channel`. -/

open LinearQuerySynthesis Refined in
example (r : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    |(CoefR.flagCN r d : ℝ) / 2 ^ r - Real.cos (flagAngle d / 2)| ≤ 1 / 2 ^ r ∧
    |(CoefR.flagSN r d : ℝ) / 2 ^ r - Real.sin (flagAngle d / 2)| ≤ 1 / 2 ^ r ∧
    CoefR.flagCN r d ≤ 2 ^ r ∧ CoefR.flagSN r d ≤ 2 ^ r :=
  ⟨CoefR.flagCN_err r hd, CoefR.flagSN_err r hd, CoefR.flagCN_le r d, CoefR.flagSN_le r d⟩

open LinearQuerySynthesis Refined in
example (r β : ℕ) {k : ℕ} (hk : k < 2 ^ β) :
    |(CoefR.phCN r β k : ℝ) / 2 ^ r - Real.cos (2 * Real.pi * (k : ℤ) / (2 ^ β : ℕ))| ≤ 1 / 2 ^ r ∧
    |(CoefR.phSN r β k : ℝ) / 2 ^ r - -Real.sin (2 * Real.pi * (k : ℤ) / (2 ^ β : ℕ))| ≤ 1 / 2 ^ r :=
  ⟨CoefR.phCN_err r β hk, CoefR.phSN_err r β hk⟩

open LinearQuerySynthesis Refined in
example {K₂ Q B Kh r β : ℕ} [NeZero B] (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (ρ : RecT Q B) :
    (CoefR.cRecC K₂ Q B Kh r β (recCode K₂ Q B ρ)).val = CoefR.cwC K₂ Q B Kh r β ρ := by
  rw [CoefR.cRecC_val, CoefR.cRec_recCode hrec]

#lqs_detail
#check @LinearQuerySynthesis.Refined.PrepX.prepCircX_approx
#lqs_detail
#check @LinearQuerySynthesis.Refined.PrepX.stdPrepS_cleanR
#lqs_detail
#check @LinearQuerySynthesis.Refined.IvC.oaaRound_clean
#lqs_detail
#check @LinearQuerySynthesis.Refined.IvC.ivW_col
#lqs_detail
#check @LinearQuerySynthesis.Refined.IvC.phW_col
#lqs_detail
#check @LinearQuerySynthesis.Refined.IvC.famX
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.stageCX_boundR
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.stageCX_boundR_adj
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.queries_stageCX
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.queries_stageCX_adj
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.CoefS.stageCoef_bound
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.CoefS.stageCoef_bound_adj
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.CoefS.stageCoef_queries
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.CoefS.stageCoef_words
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.CoefS.card_encRegX_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.CoefO.wordF₁_famCE
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.CoefO.wordF₂_famCE
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.CoefO.coefFields_empty
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.CoefO.PrmC.oracleBitC_apply
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.CoefO.PrmC.oracleC_site
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.CoefO.PrmC.oracleC_flagSite
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.stageCL
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.stageCL_block
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.stageCL_boundR
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.stageCL_boundR_adj
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.stageCoefL_bound
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.stageCoefL_bound_adj
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.stageCoefL_queries
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.gate₆_mul_gate₅

set_option maxHeartbeats 0 in
#audit_axioms [
  LinearQuerySynthesis.Refined.PrepX.prepCircX_approx,
  LinearQuerySynthesis.Refined.PrepX.stdPrepS_cleanR,
  LinearQuerySynthesis.Refined.CoefR.flagSN_err,
  LinearQuerySynthesis.Refined.CoefR.flagCN_err,
  LinearQuerySynthesis.Refined.CoefR.phCN_err,
  LinearQuerySynthesis.Refined.CoefR.phSN_err,
  LinearQuerySynthesis.Refined.CoefR.famCE,
  LinearQuerySynthesis.Refined.CoefR.cRecC_val,
  LinearQuerySynthesis.Refined.CoefR.cRec_recCode,
  LinearQuerySynthesis.Refined.IvC.oaaRound_clean,
  LinearQuerySynthesis.Refined.IvC.ivW_clean,
  LinearQuerySynthesis.Refined.IvC.ivW_col,
  LinearQuerySynthesis.Refined.IvC.phW_col,
  LinearQuerySynthesis.Refined.IvC.famX,
  LinearQuerySynthesis.Refined.Bin.stageCX_boundR,
  LinearQuerySynthesis.Refined.Bin.stageCX_boundR_adj,
  LinearQuerySynthesis.Refined.Bin.queries_stageCX_adj,
  LinearQuerySynthesis.Refined.Bin.CoefS.stageCoef_bound,
  LinearQuerySynthesis.Refined.Bin.CoefS.stageCoef_bound_adj,
  LinearQuerySynthesis.Refined.Bin.CoefS.stageCoef_queries,
  LinearQuerySynthesis.Refined.Bin.CoefS.card_encRegX_le,
  LinearQuerySynthesis.Refined.Bin.CoefO.wordF₁_famCE,
  LinearQuerySynthesis.Refined.Bin.CoefO.wordF₂_famCE,
  LinearQuerySynthesis.Refined.Bin.CoefO.stageWordRX_famX,
  LinearQuerySynthesis.Refined.Bin.CoefO.PrmC.oracleC_site,
  LinearQuerySynthesis.Refined.Bin.CoefO.PrmC.oracleC_flagSite,
  LinearQuerySynthesis.Refined.Bin.oaa_withZero,
  LinearQuerySynthesis.Refined.Bin.oaa_liftR,
  LinearQuerySynthesis.Refined.Bin.isUnitary_stageCL,
  LinearQuerySynthesis.Refined.Bin.queries_stageCL,
  LinearQuerySynthesis.Refined.Bin.queries_stageCL_adj,
  LinearQuerySynthesis.Refined.Bin.stageCL_block,
  LinearQuerySynthesis.Refined.Bin.stageCL_block_adj,
  LinearQuerySynthesis.Refined.Bin.stageCL_boundR,
  LinearQuerySynthesis.Refined.Bin.stageCL_boundR_adj,
  LinearQuerySynthesis.Refined.Bin.stageCoefL_bound,
  LinearQuerySynthesis.Refined.Bin.stageCoefL_bound_adj,
  LinearQuerySynthesis.Refined.Bin.stageCoefL_queries,
  LinearQuerySynthesis.Refined.Bin.negFourier_eq,
  LinearQuerySynthesis.Refined.Bin.gate₆_mul_gate₅
]
