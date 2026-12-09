import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10h.A3
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.Camp.D9.OracleA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9a.ErrA
import LinearQuerySynthesis.Consistency.Generation.CampW9a.ColSize
import LinearQuerySynthesis.Consistency.Generation.CampW9b.TermSizeA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9g.StageA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9g.TermA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9i.SlotsBitA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.ColZeroA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.ParA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.SetupA
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.Statements
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.Generation.CampW9i.TermGlueA

-- Assembles the amplitude-coefficient slot specifications (`termSlotA_specW`, `colSlotA_specW`, `termSlotA_size`, `colSlotA_table`, `col_bitA`, `slotsA_bit`, `classicalA2F_oracleCircBA`) and precision error bound.

/-!
# Frozen interfaces of the amplitude-coefficient route inside assembly

Manuscript H.4 (`oracle_synthesis_10-12-26.tex:2588`: "Instead of an angle, store signed dyadics
$\widehat c_{\rm rot},\widehat s_{\rm rot}$ with $b_{\rm rot}$ fractional bits, errors at most $2^{-b_{\rm rot}}$ […] for the phase of a nonzero dyadic amplitude
they are its real and imaginary parts divided by its modulus"; l.2675; l.679: "We use a fixed default
phase when $a_x=0$"): the coefficient words of a record carry the phase coefficients of its amplitude
(`Coeffs.phaseCoeffs`); no binary angle, no angle bisection. The package's oracle
(`OW.oracleBitWire`) carries a residue `angleIdx` (an exact bisection, word length `Θ(b_B · prec)`),
which makes Eq. (A.9) fail for `WireM.oracleCircW` already from its terminal stage (`WireM.oracleCircW_not_table_one`, via `WireT.circT_length_ge`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker


namespace LinearQuerySynthesis

namespace Refined

/-! ## The slots -/

namespace WireBA

open SLC SLC.WExp XC Exec Bin WireB

variable (n p r : ℕ)


/--
 **The terminal slot meets the slot interface** at the operator tolerance
(the analog of `WireT.stage_circuit` for `progTA` at `WTA`: every word of the run fits in `WTA` bits).
Extra hypotheses: none.
-/
theorem termSlotA_specW : (termSlotA n p r).SpecW n p r (vTA n p r) := by
  exact WireTAv.termSlotA_specW' n p r

/--  **The column slot meets the slot interface** at the operator tolerance. -/
theorem colSlotA_specW : (colSlotA n p r).SpecW n p r (vCA n p r) := by
  exact WireCA.colSlotA_specW_w n p r


/-- **Explicit polynomial terminal-slot gate bound (`termSlotA_size_le`)**: at `r = rCh n p` the
terminal slot has at most `10²⁷ (n + p + 1)³` gates for every `n` and `p` (`WireTA.circTA_rCh_le`). -/
theorem termSlotA_size_le (n p : ℕ) :
    (termSlotA n p (RS.rCh n p)).circ.length ≤ 10 ^ 27 * (n + p + 1) ^ 3 :=
  WireTA.circTA_rCh_le n p

/-- **Polynomial terminal-stage size (`termSlotA_size`)**:
`O((n + p + 1)^3)` gates at `r = rCh n p` for every `n` (both `WTA` and the number of products
are linear in `n + p`, with `d₀ ≤ 255`). Eq. (A.9)'s table form
(`oracle_synthesis_10-12-26.tex:875-878`, "$S=\mathcal{O}(N^2[N+\log(1/\eps)]\log^2(N/\eps))$") follows
(`termSlotA_table`). -/
theorem termSlotA_size :
    ∃ K : ℕ, ∀ n p : ℕ, (termSlotA n p (RS.rCh n p)).circ.length ≤ K * (n + p + 1) ^ 3 := by
  exact ⟨10 ^ 27, termSlotA_size_le⟩

/-- **Eq. (A.9) table bound for the terminal slot (`termSlotA_table`)**: follows from `termSlotA_size`. -/
theorem termSlotA_table :
    ∃ K : ℕ, ∀ n p : ℕ, 1 ≤ n → (termSlotA n p (RS.rCh n p)).circ.length ≤ K * IBC.SA2 n p := by
  obtain ⟨K, hK⟩ := termSlotA_size
  exact ⟨K, fun n p _ => (hK n p).trans (Nat.mul_le_mul_left K (cube_le_SA2 n p))⟩

/--
 **Eq. (A.9) for the column slot**
(`oracle_synthesis_10-12-26.tex:875-878`): `WWA` is linear in `n + p`, the program has
`O(2^{2n}(2^n + p))` products.
-/
theorem colSlotA_table :
    ∃ K : ℕ, ∀ n p : ℕ, 1 ≤ n → (colSlotA n p (RS.rCh n p)).circ.length ≤ K * IBC.SA2 n p :=
  ⟨WireCA.KC, fun n p _ => WireCA.circCA_length_le_ch n p⟩

variable {n p r}


/--
 **The column slot computes the new oracle on the column kinds** at the
depths `1, …, J`.
-/
theorem col_bitA {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (hA : AddrP.AdmW n p Uin) {a : Fin (OW.width n p r) → ZMod 2} (h1 : 1 ≤ OW.depthW a)
    (hk : (OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨
      (OW.kindW a : ℕ) = 5) :
    OWA.oracleBitWireA n p r Uin a = ((vCA n p r Uin a : ℤ) : ZMod 2) := by
  exact WireCA.col_bitA_w a hA h1 hk

/-- **Four-stage parity identity (`slotsA_bit`)**: the four stage values sum to `OWA.oracleBitWireA`
under `AddrP.AdmW` (discharging `hf` of `classicalA2F_oracleCircB` from `WireTAv.term_bitA'`, `col_bitA`,
`OWA.oracleBitWireA_rowperm`, and the row/permutation stage values, each slot vanishing off its kinds and depths). -/
theorem slotsA_bit {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    ((vTA n p r Uin a : ℤ) : ZMod 2) + ((vCA n p r Uin a : ℤ) : ZMod 2) +
        ((WireRS.GRS n p r Uin a (WireR.outR n p r) : ℤ) : ZMod 2) +
        ((WireQ.GQ n p r Uin a (WireQ.outq n p) : ℤ) : ZMod 2) =
      OWA.oracleBitWireA n p r Uin a := by
  exact WireTAv.slotsA_bit_of hA a (fun h1 _ hk => col_bitA hA h1 hk)
    (WireCAz.col_zeroA_iface hA a) (OWA.oracleBitWireA_rowperm n p r Uin a)

/--
 **Theorem A.2's classical clauses for assembly with the slots**
(`oracle_synthesis_10-12-26.tex:875-880`) at the queried bit `oracleBitWireA`. PROVED from the target interfaces above and `classicalA2F_oracleCircB`, at the operator tolerance `AddrP.AdmW`.
-/
theorem classicalA2F_oracleCircBA :
    BitEval.ClassicalA2F (fun n p => AddrP.AdmW n p)
      (fun n p Uin => OWA.oracleBitWireA n p (RS.rCh n p) Uin)
      (fun n p Uin => WireB.oracleCircB n p (RS.rCh n p) Uin (termSlotA n p (RS.rCh n p))
        (colSlotA n p (RS.rCh n p))) :=
  BitEval.classicalA2F_oracleCircB (fun n p => termSlotA n p (RS.rCh n p))
    (fun n p => colSlotA n p (RS.rCh n p)) (fun n p => vTA n p (RS.rCh n p))
    (fun n p => vCA n p (RS.rCh n p)) (fun n p => termSlotA_specW n p _)
    (fun n p => colSlotA_specW n p _) termSlotA_table colSlotA_table _
    (fun _ _ _ hA a => slotsA_bit hA a)


end WireBA

/-! ## The quantum side -/

namespace Bin

open Matrix PrepX Exec

section SpecA

variable (J L nR K₁ KW : ℕ) {Q B : ℕ} [NeZero Q] [NeZero B]
  (cw : RecT Q B → QC → Fin KW → ZMod 2) (d₀ : ℕ) (hd0 : 1 ≤ d₀)
  (s : ℕ → ℕ) (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))


end SpecA

-- Chain-level amplitude-oracle sections

section ChainA

-- the instance options of `ChainX.lean` (scoped to this section)
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

variable {J L nR K₁ KW : ℕ} {Q B : ℕ} [NeZero Q] [NeZero B] {F' : Type} [Fintype F']
  [DecidableEq F'] (P : CoefA.PrepFamXA KW Q B F') {cw : RecT Q B → QC → Fin KW → ZMod 2}
  {d₀ : ℕ} {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}


end ChainA

section TopChainA

variable (n p r : ℕ)


end TopChainA

-- End of chain-level amplitude-oracle sections

section TopA

variable (n p r : ℕ)


/--
 **The block error at `rCh` stays below `2^{-p}/8` with the residue term**
(`err_le_ch` plus `(L₂₆ + 128 J) θ_B ≤ (L₂₆ + 128 J) δ/2 ≤ 4 (J + 1) η = ε/64`, inside the slack
`3·2^{-p}/64` of `err_le_ch`'s proof). So the sharp channel error stays `2^{-p}`.
-/
theorem err_le_chA (hr : RS.rCh n p ≤ r) :
    (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
        (ampLip 26 + 128 * Prm.J n) * PrmB.thetaB n p +
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ≤
      (1 / 2 : ℝ) ^ p / 8 :=
  err_le_chA_of n p r hr (PrmB.thetaB_le n p)

end TopA

end Bin

end Refined

end LinearQuerySynthesis
