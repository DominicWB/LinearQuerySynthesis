import LinearQuerySynthesis.Consistency.SubcubicCounts.ZPhase
import LinearQuerySynthesis.RandomSubcubic.RecordRootFront

/-!
The front's phase array (`WiredPhaseAddress`) is at the Horner precision
`phaseBits (drop (i+1)) K (tolerance i + 1)`, which differs from `zBits = bits a + 2K` of the
scheduled configuration; so the block is rebuilt at `zBits` (`ZPhase`, generated from
the package's construction) and its precision condition is discharged here (`zbits_good`).
-/
namespace LinearQuerySynthesis.RandomSubcubic.ZPhase
noncomputable section
open SLC Exec WiredProduct ComplexFeedbackInput RecursiveSchedule
set_option synthInstance.maxSize 8192

/-- `4^K 30 2^{-(b+2K)} = 30 2^{-b}` (the package's private `RecordPrecision.scaledPhase`). -/
theorem scaled (b K : ℕ) : (4:ℝ)^K*(30*(1/2:ℝ)^(b+2*K)) = 30*(1/2:ℝ)^b := by
  rw [pow_add,pow_mul]
  have hh : ((1/2:ℝ)^2)^K=(4^K : ℝ)⁻¹ := by
    rw [←inv_pow]; norm_num
  rw [hh]
  field_simp

/-- The record precision fields of the scheduled configuration. -/
theorem final_values (C₀ n p : ℕ) : RecordPrecision.Values (final C₀ n p) (precision n p) :=
  RecordPrecision.configured (RecordPrecision.scheduled (RecordPrecision.fields _ _) C₀ n) _ _ _

/-- **The record phase precision of the schedule is good**: `9 ≤ zBits` and
`4^K 30 2^{-zBits} ≤ 1/8`. -/
theorem zbits_good (C₀ n p : ℕ) :
    9 ≤ (final C₀ n p).zBits ∧ (4:ℝ)^(final C₀ n p).K*(30*(1/2:ℝ)^(final C₀ n p).zBits) ≤ 1/8 := by
  have v := (final_values C₀ n p).zbits
  rw [v,scaled]
  refine ⟨by unfold RecordPrecision.bits; omega,?_⟩
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    (show 8≤RecordPrecision.bits (precision n p) by unfold RecordPrecision.bits; omega)
  have e : (1/2:ℝ)^8 = 1/256 := by norm_num
  linarith

/-- The phase block at record precision for a live register `reg` of width `U` at `base`. -/
def record (C : OracleRecords.Config) (i base z₀ U : ℕ) (reg : List ℕ) : Source C :=
  ⟨i,base,z₀,U,reg,C.zBits⟩

/-- **P3 (generic).** For every configuration whose record precision is good: from the live
numbered register, one gate list leaves the array pins of `phaseQ C.zBits C.K C.prime z` for the
grid point `z` of the register. -/
theorem record_phase (C : OracleRecords.Config) [NeZero C.Q]
    (good : 9 ≤ C.zBits ∧ (4:ℝ)^C.K*(30*(1/2:ℝ)^C.zBits) ≤ 1/8)
    {i base z₀ U : ℕ} {reg : List ℕ} (v : ℕ)
    (valid : v/OracleRecords.card C i < WiredPhaseAddressIndex.count C i)
    (mem : Mem) (hz : mem z₀=0) (hb : z₀<base) (hU : 0<U)
    (holds : Holds mem reg U (v:ℤ)) (bd : Below base reg) (hr : InRange U (v:ℤ)) :
    let S := record C i base z₀ U reg
    WF base S.full ∧ S.full.length≤S.cap ∧
      ArrayAtPins S.phase.W (base+S.full.length) C.zBits 1
        (phaseQ (s:=C.drop (i+1)) C.zBits C.K C.prime (WiredPhaseAddressIndex.point C i v valid))
        S.phase.refs (run mem base S.full) :=
  (record C i base z₀ U reg).from_register good v valid mem hz hb hU holds bd hr

/-- The phase block at a payload site of level `i`: after the gates `pre` (the level front and any
earlier payload blocks) on the canonical state pins of level `i+1`. -/
def site (C : OracleRecords.Config) (es : ℕ → ℕ) (i : ℕ) (pre : List Gt) : Source C :=
  let d := OracleRecords.dim C (i+1)
  let W := AssembledBit.W C
  record C i (RecordRoot.cap d W (es (i+1))+pre.length) (RecordRoot.num (RecordRoot.z d W (es (i+1))))
    W (RecordRoot.word (@RecordRoot.reg d W (es (i+1))))

/--
 **P3 at the payload site.** On every admissible state of level `i+1` (any array, any tape),
after any gate list `pre` appended at the level's base, the block `site C es i pre` leaves live
array pins of the diagonal phase array `phaseQ zBits K prime z`, `z` the grid field of the
decoded register (by `point_local` in `ZPhasePoint`, the `z` of `RecordLevelBody.PayloadWords`).
-/
theorem site_phase (C : OracleRecords.Config) [NeZero C.Q]
    (good : 9 ≤ C.zBits ∧ (4:ℝ)^C.K*(30*(1/2:ℝ)^C.zBits) ≤ 1/8)
    (es : ℕ → ℕ) {i : ℕ} (hi : i<C.J) (s : WiredChainOracle.State C (i+1))
    (hs : RecordRoot.admissible C es (i+1) s) (pre : List Gt) :
    let base := RecordRoot.cap (OracleRecords.dim C (i+1)) (AssembledBit.W C) (es (i+1))
    let x := run (RecordRoot.state C es (i+1) s) base pre
    let S := site C es i pre
    let valid : s.2.2/OracleRecords.card C i < WiredPhaseAddressIndex.count C i :=
      (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr hs.2
    WF (base+pre.length) S.full ∧ S.full.length≤S.cap ∧
      ArrayAtPins S.phase.W (base+pre.length+S.full.length) C.zBits 1
        (phaseQ (s:=C.drop (i+1)) C.zBits C.K C.prime (WiredPhaseAddressIndex.point C i s.2.2 valid))
        S.phase.refs (run x (base+pre.length) S.full) := by
  obtain ⟨zval,_,_,_,_,rv,rb,rr,_⟩ := RecordRoot.request C es (i+1) (by omega) s hs
  have zlo := (Enum.equiv (RecordRoot.z (OracleRecords.dim C (i+1)) (AssembledBit.W C) (es (i+1)))).isLt
  have hU : 0<AssembledBit.W C := by unfold AssembledBit.W SignedDivision.width; omega
  exact record_phase C good s.2.2 _ _ ((run_lt _ _ _ zlo).trans zval)
    (zlo.trans_le (Nat.le_add_right ..)) hU (rv.run rb pre) (rb.mono (Nat.le_add_right ..)) rr

/-- The same for the scheduled configuration (`zbits_good` discharges the precision). -/
theorem final_phase {C₀ n p i : ℕ} (hi : i<(final C₀ n p).J)
    (s : WiredChainOracle.State (final C₀ n p) (i+1))
    (hs : RecordRoot.admissible (final C₀ n p) (RecordRoot.exponent C₀ n p) (i+1) s) (pre : List Gt) :
    letI : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)
    let C := final C₀ n p
    let es := RecordRoot.exponent C₀ n p
    let base := RecordRoot.cap (OracleRecords.dim C (i+1)) (AssembledBit.W C) (es (i+1))
    let x := run (RecordRoot.state C es (i+1) s) base pre
    let S := site C es i pre
    let valid : s.2.2/OracleRecords.card C i < WiredPhaseAddressIndex.count C i :=
      (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr hs.2
    WF (base+pre.length) S.full ∧ S.full.length≤S.cap ∧
      ArrayAtPins S.phase.W (base+pre.length+S.full.length) C.zBits 1
        (phaseQ (s:=C.drop (i+1)) C.zBits C.K C.prime (WiredPhaseAddressIndex.point C i s.2.2 valid))
        S.phase.refs (run x (base+pre.length) S.full) :=
  letI : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)
  site_phase (final C₀ n p) (zbits_good C₀ n p) (RecordRoot.exponent C₀ n p) hi s hs pre

end
end LinearQuerySynthesis.RandomSubcubic.ZPhase
