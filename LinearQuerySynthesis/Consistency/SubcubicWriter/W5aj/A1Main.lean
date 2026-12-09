import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseRefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseGates
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.CompGates
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aj.A1Arith

set_option autoImplicit false

/-! Supporting definitions and lemmas (`cU`, `cM`, `fitB`, `partArgs_eq`, `level_core`, `phase_twin_of`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

namespace A1

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecordRoot RecursiveSchedule ColumnKinds
open BodyTwin

attribute [-instance] Refined.instEnumPiFin

/-- The work unit constant. -/
def cU (Cq Cqr : ℕ) : ℕ := 200 + 26 * Cq + 125 * Cqr

/-- The constant `c` of the twins. -/
def cM (Cq Cqr Cph : ℕ) : ℕ := 271 * cU Cq Cqr + 662 + 27436 * Cph + Cq + Cqr + 30

/--  The fit width of the twins at a layout. -/
def fitB (A : WiredPhase.Layout) (Cph : ℕ) : ℕ :=
  (A.base + A.z₀ + A.P + A.t + Cph * FrontTwin.phWork A).size + Cph

theorem partArgs_eq (C₀ n p i b : ℕ) :
    partArgs C₀ n p i b =
      L0 (i : ℤ) ((final C₀ n p).J : ℤ) ((final C₀ n p).d₀ : ℤ) ((final C₀ n p).Bbits : ℤ)
        ((final C₀ n p).prime : ℤ) ((final C₀ n p).prec : ℤ) ((final C₀ n p).rowBits : ℤ)
        ((final C₀ n p).mixBits i : ℤ) (dim (final C₀ n p) (i + 1) : ℤ) (exponent C₀ n p i : ℤ)
        (exponent C₀ n p (i + 1) : ℤ) (AssembledBit.K (final C₀ n p) : ℤ) (card (final C₀ n p) (i + 1) : ℤ)
        ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ) (SubcubicFile.rowQ n p : ℤ)
        (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q
        (final C₀ n p).zBits ((final C₀ n p).drop (i + 1)) (dim (final C₀ n p) i)
        (AssembledBit.W (final C₀ n p)) (AssembledBit.D (final C₀ n p)) (card (final C₀ n p) i) b := by
  simp only [partArgs, pubArgs, L0, List.cons_append, List.nil_append]

/--
 **One level, any body.** From the target quotient twins and a body twin at the environment that
`preP` leaves (with the work and fit shape), the twin of `preP Tq Tqr body` at the 27 parameters
of a level below the top, with work `tailWork C₀ n p i (cM Cq Cqr Cph) 8` and the target fit width.
-/
theorem level_core {Tq Tqr body : LProg} {Cq Cqr Cph : ℕ}
    (hq : ∀ (base d m : ℕ) (ws : List ℕ) (a : ℕ),
      IsTwin Tq 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)] ∧
          HeapAt mm a (encL ws))
        (fun _ _ => encGtL (WiredPhaseQuot.gates base d m ws))
        (fun _ => Cq * (ws.length + (d + 1) ^ 2))
        (fun _ => (base + 4 * m + ws.length + Cq * (d + 1) ^ 2).size + Cq))
    (hqr : ∀ (base d m B : ℕ) (ws : List ℕ),
      IsTwin Tqr 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (B : ℤ)])
        (fun _ _ => encL (WiredPhaseQuot.refs base d m B ws))
        (fun _ => Cqr * (d + 1) ^ 3)
        (fun _ => (base + 4 * m + B + Cqr * (d + 1) ^ 3).size + Cqr))
    (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) {o : List ℤ} {Wb : ℕ}
    (hWb : Wb ≤ 7 * (encGtL (gQ (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂
        (final C₀ n p).Q (dim (final C₀ n p) i) (AssembledBit.W (final C₀ n p)) (card (final C₀ n p) i) b)).length +
      2 + Cph * FrontTwin.phWork (lay (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂
        (final C₀ n p).Q (final C₀ n p).zBits ((final C₀ n p).drop (i + 1)) (dim (final C₀ n p) i)
        (AssembledBit.W (final C₀ n p)) (card (final C₀ n p) i) b (final C₀ n p).prime))
    (hbody : ∀ Bf : ℕ,
      fitB (lay (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q
          (final C₀ n p).zBits ((final C₀ n p).drop (i + 1)) (dim (final C₀ n p) i)
          (AssembledBit.W (final C₀ n p)) (card (final C₀ n p) i) b (final C₀ n p).prime) Cph ≤ Bf →
      ∀ a1 a2 a3 aR aG aQ : ℕ,
      PT body
        (envF (i : ℤ) ((final C₀ n p).J : ℤ) ((final C₀ n p).d₀ : ℤ) ((final C₀ n p).Bbits : ℤ)
          ((final C₀ n p).prec : ℤ) ((final C₀ n p).rowBits : ℤ)
          ((final C₀ n p).mixBits i : ℤ) (dim (final C₀ n p) (i + 1) : ℤ) (exponent C₀ n p i : ℤ)
          (exponent C₀ n p (i + 1) : ℤ) (AssembledBit.K (final C₀ n p) : ℤ) (card (final C₀ n p) (i + 1) : ℤ)
          ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ) (SubcubicFile.rowQ n p : ℤ)
          (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q
          (final C₀ n p).zBits ((final C₀ n p).drop (i + 1)) (dim (final C₀ n p) i)
          (AssembledBit.W (final C₀ n p)) (AssembledBit.D (final C₀ n p)) (card (final C₀ n p) i) b
          (final C₀ n p).prime a1 a2 a3 aR aG aQ)
        (fun mm => HeapAt mm aG (encGtL (gQ (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁
            (final C₀ n p).K₂ (final C₀ n p).Q (dim (final C₀ n p) i) (AssembledBit.W (final C₀ n p))
            (card (final C₀ n p) i) b)) ∧
          HeapAt mm aQ (encL (rQ (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂
            (final C₀ n p).Q (dim (final C₀ n p) i) (AssembledBit.W (final C₀ n p)) (card (final C₀ n p) i) b)))
        o Wb Bf) :
    IsTwin (preP Tq Tqr body) 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => o)
      (fun _ => tailWork C₀ n p i (cM Cq Cqr Cph) 8)
      (fun _ => (b + tailWork C₀ n p i (cM Cq Cqr Cph) 8).size + cM Cq Cqr Cph * (tailSmall C₀ n p i + 1)) := by
  -- facts about the level
  have : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)
  have hQ : 1 ≤ (final C₀ n p).Q := NeZero.pos (final C₀ n p).Q
  have hdI : 1 ≤ dim (final C₀ n p) i := dimR_pos _ (final C₀ n p).positive i
  have hcI : 1 ≤ card (final C₀ n p) i := AssembledBit.card_pos _ i
  have htv := phaseBits_tval hi
  have hcl := clog_le_zbits hi
  have hmD : mval (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q (final C₀ n p).L (dim (final C₀ n p) i)
      (card (final C₀ n p) i) ≤ 2 ^ AssembledBit.D (final C₀ n p) := by
    rw [← divisor_eq]; exact divisor_final_le hi
  have hsd := drop_le_dim (final C₀ n p) i
  have hts : (final C₀ n p).K + (final C₀ n p).L + (final C₀ n p).K₁ + (final C₀ n p).K₂ + (final C₀ n p).zBits +
      AssembledBit.W (final C₀ n p) + AssembledBit.D (final C₀ n p) + (final C₀ n p).prime.size ≤
      tailSmall C₀ n p i := by
    simp only [tailSmall]; omega
  have hP : (final C₀ n p).prime < 2 ^ (final C₀ n p).prime.size := Nat.lt_size_self _
  have hle : (lay (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q
      (final C₀ n p).zBits ((final C₀ n p).drop (i + 1)) (dim (final C₀ n p) i)
      (AssembledBit.W (final C₀ n p)) (card (final C₀ n p) i) b (final C₀ n p).prime).e = (final C₀ n p).zBits :=
    htv
  have hl5 := out_le_work (hq b (dval (AssembledBit.W (final C₀ n p)) (final C₀ n p).K (final C₀ n p).L
      (mval (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q (final C₀ n p).L (dim (final C₀ n p) i)
        (card (final C₀ n p) i)))
      (mval (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q (final C₀ n p).L (dim (final C₀ n p) i)
        (card (final C₀ n p) i)) (regL (AssembledBit.W (final C₀ n p))) 0)
    (xs := [_, _, _, ((0 : ℕ) : ℤ), _]) (m := ⟨[], encL (regL (AssembledBit.W (final C₀ n p)))⟩) rfl
    ⟨rfl, by simp [HeapAt]⟩
  have hrl : (regL (AssembledBit.W (final C₀ n p))).length = AssembledBit.W (final C₀ n p) := by simp [regL]
  rw [hrl] at hl5
  -- the bound of the phase circuit
  have hph := phWork_le (lay (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂
      (final C₀ n p).Q (final C₀ n p).zBits ((final C₀ n p).drop (i + 1)) (dim (final C₀ n p) i)
      (AssembledBit.W (final C₀ n p)) (card (final C₀ n p) i) b (final C₀ n p).prime)
    (E := tailSmall C₀ n p i + 1) (by simp only [lay, phLay]; omega) (by simp only [lay, phLay]; omega)
    (by rw [hle]; omega)
  have hsX : ((lay (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂
      (final C₀ n p).Q (final C₀ n p).zBits ((final C₀ n p).drop (i + 1)) (dim (final C₀ n p) i)
      (AssembledBit.W (final C₀ n p)) (card (final C₀ n p) i) b (final C₀ n p).prime).s + 1) ^ 2 ≤
      (dim (final C₀ n p) (i + 1) + 1) ^ 2 := Nat.pow_le_pow_left (by simp only [lay, phLay]; omega) 2
  generalize hpw : FrontTwin.phWork (lay (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂
      (final C₀ n p).Q (final C₀ n p).zBits ((final C₀ n p).drop (i + 1)) (dim (final C₀ n p) i)
      (AssembledBit.W (final C₀ n p)) (card (final C₀ n p) i) b (final C₀ n p).prime) = PW at hph hWb
  -- the quotient width
  have hsz : (mval (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q (final C₀ n p).L (dim (final C₀ n p) i)
      (card (final C₀ n p) i)).size ≤ AssembledBit.D (final C₀ n p) + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt hmD (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
  have hdv := dval_le (W := AssembledBit.W (final C₀ n p)) (K := (final C₀ n p).K) (L := (final C₀ n p).L)
    (m := mval (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q (final C₀ n p).L (dim (final C₀ n p) i)
      (card (final C₀ n p) i)) (E := tailSmall C₀ n p i + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize hdd : dval (AssembledBit.W (final C₀ n p)) (final C₀ n p).K (final C₀ n p).L
    (mval (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q (final C₀ n p).L (dim (final C₀ n p) i)
      (card (final C₀ n p) i)) = d at hl5 hdv
  -- name the numbers
  have hl5' : (encGtL (gQ (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂
      (final C₀ n p).Q (dim (final C₀ n p) i) (AssembledBit.W (final C₀ n p)) (card (final C₀ n p) i) b)).length ≤
      Cq * (AssembledBit.W (final C₀ n p) + (d + 1) ^ 2) := by
    unfold gQ; rw [hdd]; exact hl5
  unfold tailWork
  have hX1 : 1 ≤ (dim (final C₀ n p) (i + 1) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hpD : 2 ^ AssembledBit.D (final C₀ n p) ≤ 2 ^ tailSmall C₀ n p i :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpP : 2 ^ (final C₀ n p).prime.size ≤ 2 ^ tailSmall C₀ n p i :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hKL : (final C₀ n p).K * ((final C₀ n p).L + 1) ≤ (tailSmall C₀ n p i + 1) ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have htv' : tval (final C₀ n p).K (final C₀ n p).zBits ((final C₀ n p).drop (i + 1)) ≤ (final C₀ n p).zBits := by
    unfold tval; omega
  generalize (dim (final C₀ n p) (i + 1) + 1) ^ 2 = X at *
  generalize tailSmall C₀ n p i = ts at *
  -- powers of `E = ts + 1` below `T = X E^8`
  have hT : ∀ k ≤ 8, (ts + 1) ^ k ≤ X * (ts + 1) ^ 8 := fun k hk => by
    simpa using le_XE 1 k hX1 (by omega) hk
  have hE1 := hT 1 (by norm_num)
  have hE2 := hT 2 (by norm_num)
  have hE4 := hT 4 (by norm_num)
  have hE6 := hT 6 (by norm_num)
  rw [pow_one] at hE1
  have hd2 : (d + 1) ^ 2 ≤ 25 * (ts + 1) ^ 4 := by
    calc (d + 1) ^ 2 ≤ (5 * (ts + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hdv 2
      _ = 25 * (ts + 1) ^ 4 := by ring
  have hd3 : (d + 1) ^ 3 ≤ 125 * (ts + 1) ^ 6 := by
    calc (d + 1) ^ 3 ≤ (5 * (ts + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left hdv 3
      _ = 125 * (ts + 1) ^ 6 := by ring
  have hpw4 : PW ≤ 27436 * (X * (ts + 1) ^ 8) := by
    calc PW ≤ 27436 * ((lay (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂
          (final C₀ n p).Q (final C₀ n p).zBits ((final C₀ n p).drop (i + 1)) (dim (final C₀ n p) i)
          (AssembledBit.W (final C₀ n p)) (card (final C₀ n p) i) b (final C₀ n p).prime).s + 1) ^ 2 *
          (ts + 1) ^ 4 := hph
      _ ≤ 27436 * X * (ts + 1) ^ 8 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hsX) (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ = 27436 * (X * (ts + 1) ^ 8) := by ring
  have hq1 : Cq * (AssembledBit.W (final C₀ n p) + (d + 1) ^ 2) ≤ 26 * (Cq * (X * (ts + 1) ^ 8)) := by
    calc Cq * (AssembledBit.W (final C₀ n p) + (d + 1) ^ 2) ≤ Cq * (26 * (X * (ts + 1) ^ 8)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 26 * (Cq * (X * (ts + 1) ^ 8)) := by ring
  have hq1' : Cq * (d + 1) ^ 2 ≤ Cq * (AssembledBit.W (final C₀ n p) + (d + 1) ^ 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hq2 : Cqr * (d + 1) ^ 3 ≤ 125 * (Cqr * (X * (ts + 1) ^ 8)) := by
    calc Cqr * (d + 1) ^ 3 ≤ Cqr * (125 * (X * (ts + 1) ^ 8)) := Nat.mul_le_mul_left _ (by omega)
      _ = 125 * (Cqr * (X * (ts + 1) ^ 8)) := by ring
  have hq3 : Cph * PW ≤ 27436 * (Cph * (X * (ts + 1) ^ 8)) := by
    calc Cph * PW ≤ Cph * (27436 * (X * (ts + 1) ^ 8)) := Nat.mul_le_mul_left _ hpw4
      _ = 27436 * (Cph * (X * (ts + 1) ^ 8)) := by ring
  have hcUT : cU Cq Cqr * (X * (ts + 1) ^ 8) =
      200 * (X * (ts + 1) ^ 8) + 26 * (Cq * (X * (ts + 1) ^ 8)) + 125 * (Cqr * (X * (ts + 1) ^ 8)) := by
    unfold cU; ring
  have hcMT : cM Cq Cqr Cph * X * (ts + 1) ^ 8 = 271 * (cU Cq Cqr * (X * (ts + 1) ^ 8)) +
      662 * (X * (ts + 1) ^ 8) + 27436 * (Cph * (X * (ts + 1) ^ 8)) + Cq * (X * (ts + 1) ^ 8) +
      Cqr * (X * (ts + 1) ^ 8) + 30 * (X * (ts + 1) ^ 8) := by
    unfold cM; ring
  have hcME : cM Cq Cqr Cph * (ts + 1) = 271 * (cU Cq Cqr * (ts + 1)) + 662 * (ts + 1) +
      27436 * (Cph * (ts + 1)) + Cq * (ts + 1) + Cqr * (ts + 1) + 30 * (ts + 1) := by
    unfold cM; ring
  have hCqE : Cq ≤ Cq * (ts + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hCqrE : Cqr ≤ Cqr * (ts + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hCphE : Cph ≤ Cph * (ts + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2E : 2 ^ (ts + 1) = 2 * 2 ^ ts := by ring
  have h4E : 2 ^ (ts + 1 + 1) = 4 * 2 ^ ts := by ring
  have hpos : 1 ≤ 2 ^ ts := Nat.one_le_two_pow
  generalize X * (ts + 1) ^ 8 = T at *
  -- the twin of the prefix and the body
  have key := pre_pt hq hqr (i : ℤ) ((final C₀ n p).J : ℤ) ((final C₀ n p).d₀ : ℤ) ((final C₀ n p).Bbits : ℤ)
    ((final C₀ n p).prime : ℤ) ((final C₀ n p).prec : ℤ) ((final C₀ n p).rowBits : ℤ)
    ((final C₀ n p).mixBits i : ℤ) (dim (final C₀ n p) (i + 1) : ℤ) (exponent C₀ n p i : ℤ)
    (exponent C₀ n p (i + 1) : ℤ) (AssembledBit.K (final C₀ n p) : ℤ) (card (final C₀ n p) (i + 1) : ℤ)
    ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ) (SubcubicFile.rowQ n p : ℤ)
    (final C₀ n p).L (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q
    (final C₀ n p).zBits ((final C₀ n p).drop (i + 1)) (dim (final C₀ n p) i)
    (AssembledBit.W (final C₀ n p)) (AssembledBit.D (final C₀ n p)) (card (final C₀ n p) i) b
    (cU Cq Cqr * T) (b + cM Cq Cqr Cph * X * (ts + 1) ^ 8 + 2 ^ (ts + 1))
    ((b + cM Cq Cqr Cph * X * (ts + 1) ^ 8).size + cM Cq Cqr Cph * (ts + 1)) Wb (o := o)
    hQ hdI hcI hsz hcl
    (by unfold CfP.powW; omega) (by unfold CfP.clogW; omega) (by unfold CfP.clogW; omega) (by omega)
    (by rw [hdd]; omega) (by rw [hdd]; omega)
    (by omega) (by omega) (by omega)
    (vbound (A := b + cM Cq Cqr Cph * X * (ts + 1) ^ 8) (k := ts + 1) le_rfl (by omega))
    (by omega) (by omega) (by omega)
    (by rw [hdd]; exact fit_of_le (k := ts + 1 + 1) (by omega) (by omega))
    (by rw [hdd]; exact fit_of_le (k := ts + 1 + 1) (by omega) (by omega))
    (fun a1 a2 a3 aR aG aQ => hbody _ (by
      unfold fitB
      rw [hpw]
      simp only [lay, phLay]
      exact fit_of_le (k := ts + 1) (by omega) (by omega)) a1 a2 a3 aR aG aQ)
  refine IsTwin.mono key (fun xs _ _ hx => ⟨hx.trans (partArgs_eq C₀ n p i b), trivial⟩)
    (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => le_rfl)
  omega

/-!  ## Column phase and reference twin theorems for levels `i < J` -/

theorem phase_twin_of (hQ : FrontTwin.quot_twin_stmt) (hR : FrontTwin.quotRefs_twin_stmt)
    (hP : FrontTwin.phaseGates_twin_stmt) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨Tq, Cq, hq⟩ := hQ
  obtain ⟨Tqr, Cqr, hqr⟩ := hR
  obtain ⟨Tph, Cph, hph⟩ := hP
  refine ⟨preP Tq Tqr (bodyG Tph), cM Cq Cqr Cph, 8, fun C₀ n p i b hi => ?_⟩
  rw [full_eq _ _ i b (phaseBits_tval hi)]
  exact level_core hq hqr C₀ n p i b hi le_rfl (fun Bf hB a1 a2 a3 aR aG aQ =>
    bodyG_pt hph _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a1 a2 a3 aR aG aQ Bf hB)

theorem refs_twin_of (hQ : FrontTwin.quot_twin_stmt) (hR : FrontTwin.quotRefs_twin_stmt)
    (hP : FrontTwin.phaseRefs_twin_stmt) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encAP (phS (final C₀ n p) (exponent C₀ n p) i b).phase.refs)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨Tq, Cq, hq⟩ := hQ
  obtain ⟨Tqr, Cqr, hqr⟩ := hR
  obtain ⟨Tphr, Cphr, hphr⟩ := hP
  refine ⟨preP Tq Tqr (bodyR Tphr), cM Cq Cqr Cphr, 8, fun C₀ n p i b hi => ?_⟩
  rw [refs_eq _ _ i b (phaseBits_tval hi)]
  exact level_core hq hqr C₀ n p i b hi (Nat.le_add_left _ _) (fun Bf hB a1 a2 a3 aR aG aQ =>
    bodyR_pt hphr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a1 a2 a3 aR aG aQ Bf hB)

/-- **Unconditional `phase_twin`** via `phase_twin_of`. -/
theorem phase_twin : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) :=
  phase_twin_of FrontTwin.quot_twin_pf FrontTwin.quotRefs_twin_pf FrontTwin.PhT.phase_gates_checked

/-- **Unconditional `refs_twin`** via `refs_twin_of`. -/
theorem refs_twin : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encAP (phS (final C₀ n p) (exponent C₀ n p) i b).phase.refs)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) :=
  refs_twin_of FrontTwin.quot_twin_pf FrontTwin.quotRefs_twin_pf FrontTwin.PhT.phase_refs_checked

end A1

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis

