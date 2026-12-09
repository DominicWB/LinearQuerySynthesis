import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.CompGates
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ag.Main
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ag.PayDefs

set_option autoImplicit false

/-! Supporting definitions and lemmas (`divr_pos`, `dd_eq`, `caps_dd`, `gates_eq`, `pins_eq`, `small_le`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload
open IBC.LP.TW5

attribute [-instance] Refined.instEnumPiFin

/-! ## The values below the top level -/

section Values

variable (C : Config) [NeZero C.Q] (es : ℕ → ℕ) (i : ℕ)

/-- The divisor of both reads, as the twin computes it. -/
theorem divr_pos : 0 < card C (i + 1) / (dim C (i + 1) + C.L) := by
  rw [← W5ag.divr_eq]
  have h := W5ag.divr_mul C i
  have hc := AssembledBit.card_pos C (i + 1)
  rcases Nat.eq_zero_or_pos (RecordWordPermAddress.divr C i) with h0 | h0
  · rw [h0, Nat.zero_mul] at h; omega
  · exact h0

theorem dd_eq {i : ℕ} (hi : i + 1 ≤ C.J) (base : ℕ) (inv : Bool) :
    (PermKinds.layout C es i base inv).d = AssembledBit.W C + (C.K₁ - AssembledBit.W C) + 1 := by
  rw [W5ag.layout_d C es hi]; omega

theorem caps_dd {i : ℕ} (hi : i + 1 ≤ C.J) :
    card C (i + 1) / (dim C (i + 1) + C.L) ≤ 2 ^ (AssembledBit.W C + (C.K₁ - AssembledBit.W C) + 1) ∧
      dim C i + C.drop (i + 1) ≤ 2 ^ (AssembledBit.W C + (C.K₁ - AssembledBit.W C) + 1) := by
  obtain ⟨h1, h2⟩ := W5ag.caps_level C hi
  have hW : AssembledBit.W C = 11 * AssembledBit.D C + 1 := rfl
  have hp : 2 ^ AssembledBit.D C ≤ 2 ^ (AssembledBit.W C + (C.K₁ - AssembledBit.W C) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [W5ag.divr_eq] at h1
  exact ⟨h1.trans hp, (show dim C i + C.drop (i + 1) = dim C (i + 1) from rfl) ▸ h2.trans hp⟩

/-- **The gates of the permutation part** in the twin's form. -/
theorem gates_eq {i : ℕ} (hi : i + 1 ≤ C.J) (b : ℕ) :
    (p1 C es i).gates b =
      W5ag.layG b (AssembledBit.W C + (C.K₁ - AssembledBit.W C) + 1) (card C (i + 1) / (dim C (i + 1) + C.L))
          (W5ag.regL (AssembledBit.W C)) (dim C i) (C.drop (i + 1)) ++
        W5ag.layG (b + (W5ag.layG b (AssembledBit.W C + (C.K₁ - AssembledBit.W C) + 1)
            (card C (i + 1) / (dim C (i + 1) + C.L)) (W5ag.regL (AssembledBit.W C)) (dim C i)
            (C.drop (i + 1))).length)
          (AssembledBit.W C + (C.K₁ - AssembledBit.W C) + 1) (card C (i + 1) / (dim C (i + 1) + C.L))
          (W5ag.regL (AssembledBit.W C)) (C.drop (i + 1)) (dim C i) := by
  have e1 : (p1 C es i).gates b = (PermKinds.layout C es i b false).gates ++
      (PermKinds.layout C es i (b + (PermKinds.layout C es i b false).gates.length) true).gates := by
    show PermKinds.gates C es i b = _
    unfold PermKinds.gates PermKinds.base7
    rfl
  rw [e1, W5ag.layout_gates, W5ag.layout_gates, dd_eq C es hi, dd_eq C es hi, ← W5ag.divr_eq,
    W5ag.regPins_eq]
  rfl

/-- **The pins of the permutation part** in the twin's form. -/
theorem pins_eq {i : ℕ} (hi : i + 1 ≤ C.J) (b : ℕ) (k : Fin 8) :
    (p1 C es i).pins b k =
      if (k : ℕ) = 6 then
        W5ag.layPins b (AssembledBit.W C + (C.K₁ - AssembledBit.W C) + 1)
          (card C (i + 1) / (dim C (i + 1) + C.L)) (W5ag.regL (AssembledBit.W C)) (dim C i)
          (C.drop (i + 1)) C.K₁ C.K₂
      else
        W5ag.layPins (b + (W5ag.layG b (AssembledBit.W C + (C.K₁ - AssembledBit.W C) + 1)
            (card C (i + 1) / (dim C (i + 1) + C.L)) (W5ag.regL (AssembledBit.W C)) (dim C i)
            (C.drop (i + 1))).length)
          (AssembledBit.W C + (C.K₁ - AssembledBit.W C) + 1) (card C (i + 1) / (dim C (i + 1) + C.L))
          (W5ag.regL (AssembledBit.W C)) (C.drop (i + 1)) (dim C i) C.K₁ C.K₂ := by
  have hk : ((k : ℕ) = 6) ↔ k = 6 := by
    constructor
    · intro h; exact Fin.ext h
    · intro h; rw [h]; rfl
  have e6 : PermKinds.pins6 C es i b = (PermKinds.layout C es i b false).pins := by
    unfold PermKinds.pins6; rfl
  have e7 : PermKinds.pins7 C es i b =
      (PermKinds.layout C es i (b + (PermKinds.layout C es i b false).gates.length) true).pins := by
    unfold PermKinds.pins7 PermKinds.base7; rfl
  show (if k = 6 then PermKinds.pins6 C es i b else PermKinds.pins7 C es i b) = _
  rw [e6, e7, W5ag.layout_pins, W5ag.layout_pins, W5ag.layout_gates, dd_eq C es hi, dd_eq C es hi,
    ← W5ag.divr_eq, W5ag.regPins_eq]
  by_cases h6 : k = 6
  · rw [ite_eq_left h6, ite_eq_left (hk.mpr h6)]; rfl
  · rw [ite_eq_right h6, ite_eq_right (fun h => h6 (hk.mp h))]; rfl

end Values

/-! ## Sizes of the scheduled configuration -/

theorem small_le (C₀ n p i : ℕ) :
    AssembledBit.W (final C₀ n p) ≤ tailSmall C₀ n p i ∧ (final C₀ n p).K₁ ≤ tailSmall C₀ n p i ∧
      (final C₀ n p).K₂ ≤ tailSmall C₀ n p i ∧ (final C₀ n p).L ≤ tailSmall C₀ n p i ∧
      AssembledBit.D (final C₀ n p) ≤ tailSmall C₀ n p i := by
  simp only [tailSmall]
  omega

theorem size_succ_le (T : ℕ) : (T + 1).size ≤ T.size + 1 := by
  apply Nat.size_le.mpr
  have := Nat.lt_size_self T
  rw [pow_succ]; omega

/-- The fit of a twin whose numbers are at most `b + t + E 2^D`, `E ≤ 8`, with `t ≤ tailWork`. -/
theorem fit_le {b tW t D E S K c T : ℕ} (hS : S ≤ b + t + E * 2 ^ D) (ht : t ≤ tW) (hE : E ≤ 7)
    (hD : D ≤ T) (hc : K + 4 ≤ c) :
    S.size + K ≤ (b + tW).size + c * (T + 1) := by
  have h1 : S ≤ (b + tW + 1) * 2 ^ (D + 3) := by
    have hp : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    have e : (b + tW + 1) * 2 ^ (D + 3) = 8 * ((b + tW) * 2 ^ D) + 8 * 2 ^ D := by ring
    have hm : b + tW ≤ (b + tW) * 2 ^ D := Nat.le_mul_of_pos_right _ hp
    rw [e]
    have : E * 2 ^ D ≤ 7 * 2 ^ D := Nat.mul_le_mul_right _ hE
    omega
  have h2 := W5ag.size_le_mul_pow h1
  have h3 := size_succ_le (b + tW)
  have h4 : K + D + 4 ≤ c * (T + 1) := by
    have : c * (T + 1) = c * T + c := by ring
    have : T ≤ c * T := Nat.le_mul_of_pos_left _ (by omega)
    omega
  omega

/-- The cube of the read's width bound, by the small sizes. -/
theorem cube_le {W K1 T : ℕ} (hW : W ≤ T) (hK : K1 ≤ T) :
    (W + (W + (K1 - W) + 1) + 9) ^ 3 ≤ 1000 * (T + 1) ^ 3 := by
  have hX : W + (W + (K1 - W) + 1) + 9 ≤ 10 * (T + 1) := by omega
  calc (W + (W + (K1 - W) + 1) + 9) ^ 3 ≤ (10 * (T + 1)) ^ 3 := Nat.pow_le_pow_left hX 3
    _ = 1000 * (T + 1) ^ 3 := by ring

theorem gates_work {KL W K1 T dn : ℕ} (hW : W ≤ T) (hK : K1 ≤ T) :
    4 * (KL * (W + (W + (K1 - W) + 1) + 9) ^ 3) ≤ 5000 * KL * (dn + 1) ^ 2 * (T + 1) ^ 3 := by
  have h3 := cube_le hW hK
  have hd : 1 ≤ (dn + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have e : 5000 * KL * (dn + 1) ^ 2 * (T + 1) ^ 3 = (dn + 1) ^ 2 * (5000 * (KL * (T + 1) ^ 3)) := by ring
  rw [e]
  have h4 : 4 * (KL * (W + (W + (K1 - W) + 1) + 9) ^ 3) ≤ 5000 * (KL * (T + 1) ^ 3) := by
    have := Nat.mul_le_mul_left KL h3
    have e2 : KL * (1000 * (T + 1) ^ 3) = 1000 * (KL * (T + 1) ^ 3) := by ring
    omega
  exact h4.trans (Nat.le_mul_of_pos_left _ hd)

theorem pins_work {KL KP W K1 K2 T dn : ℕ} (hW : W ≤ T) (hK : K1 ≤ T) (hK2 : K2 ≤ T) (hKL : 20000 ≤ KL) :
    2 * (KL * (W + (W + (K1 - W) + 1) + 9) ^ 3) + KP * (W + (W + (K1 - W) + 1) + 9) ^ 3 + 4 * K2 ≤
      5000 * (KL + KP) * (dn + 1) ^ 2 * (T + 1) ^ 3 := by
  have h3 := cube_le hW hK
  have hd : 1 ≤ (dn + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hT : T + 1 ≤ (T + 1) ^ 3 := by
    calc T + 1 = (T + 1) ^ 1 := (pow_one _).symm
      _ ≤ (T + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : 5000 * (KL + KP) * (dn + 1) ^ 2 * (T + 1) ^ 3 =
      (dn + 1) ^ 2 * (5000 * (KL * (T + 1) ^ 3) + 5000 * (KP * (T + 1) ^ 3)) := by ring
  rw [e]
  have a1 := Nat.mul_le_mul_left KL h3
  have a2 := Nat.mul_le_mul_left KP h3
  have e1 : KL * (1000 * (T + 1) ^ 3) = 1000 * (KL * (T + 1) ^ 3) := by ring
  have e2 : KP * (1000 * (T + 1) ^ 3) = 1000 * (KP * (T + 1) ^ 3) := by ring
  have a3 : 20000 * (T + 1) ^ 3 ≤ KL * (T + 1) ^ 3 := Nat.mul_le_mul_right _ hKL
  have h4 : 2 * (KL * (W + (W + (K1 - W) + 1) + 9) ^ 3) + KP * (W + (W + (K1 - W) + 1) + 9) ^ 3 + 4 * K2 ≤
      5000 * (KL * (T + 1) ^ 3) + 5000 * (KP * (T + 1) ^ 3) := by omega
  exact h4.trans (Nat.le_mul_of_pos_left _ hd)

/-- The extra numbers of a twin (beyond `b` and the public powers `2^D`) are at most its work bound. -/
theorem extra_le {KL KP W K1 L T dn : ℕ} (hW : W ≤ T) (hK : K1 ≤ T) (hL : L ≤ T) (hKL : 20000 ≤ KL) :
    K1 + L + 3 * W + 2 + 2 * (KL * (W + (W + (K1 - W) + 1) + 9) ^ 3) + KP * (W + (W + (K1 - W) + 1) + 9) ^ 3 ≤
      5000 * (KL + KP) * (dn + 1) ^ 2 * (T + 1) ^ 3 := by
  have h3 := cube_le hW hK
  have hd : 1 ≤ (dn + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hT : T + 1 ≤ (T + 1) ^ 3 := by
    calc T + 1 = (T + 1) ^ 1 := (pow_one _).symm
      _ ≤ (T + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : 5000 * (KL + KP) * (dn + 1) ^ 2 * (T + 1) ^ 3 =
      (dn + 1) ^ 2 * (5000 * (KL * (T + 1) ^ 3) + 5000 * (KP * (T + 1) ^ 3)) := by ring
  rw [e]
  have a1 := Nat.mul_le_mul_left KL h3
  have a2 := Nat.mul_le_mul_left KP h3
  have e1 : KL * (1000 * (T + 1) ^ 3) = 1000 * (KL * (T + 1) ^ 3) := by ring
  have e2 : KP * (1000 * (T + 1) ^ 3) = 1000 * (KP * (T + 1) ^ 3) := by ring
  have a3 : 20000 * (T + 1) ^ 3 ≤ KL * (T + 1) ^ 3 := Nat.mul_le_mul_right _ hKL
  have h4 : K1 + L + 3 * W + 2 + 2 * (KL * (W + (W + (K1 - W) + 1) + 9) ^ 3) +
      KP * (W + (W + (K1 - W) + 1) + 9) ^ 3 ≤ 5000 * (KL * (T + 1) ^ 3) + 5000 * (KP * (T + 1) ^ 3) := by omega
  exact h4.trans (Nat.le_mul_of_pos_left _ hd)

/-! ## The twins -/

/-
The live level-scoped twin theorems below (`permGates_twin_lt` and `permPins_twin_lt`) emit the
permutation-part gates and kind-`k` output pins at every schedule level `i < (final C₀ n p).J`.
-/

/-- **The gates of the permutation part** placed at `b` (`PermKinds.gates`), at every level of the
schedule. -/
theorem permGates_twin_lt_of (Hq : FrontTwin.quot_twin_stmt) (Hr : FrontTwin.quotRefs_twin_stmt)
    (Hw : type_of% @GateTwin.wcircLets_twin) (Hl : type_of% @GateTwin.link_twin) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL ((p1 (final C₀ n p) (exponent C₀ n p) i).gates b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨Tq, Cq, hq⟩ := Hq
  obtain ⟨Tr, Cr, hr⟩ := Hr
  obtain ⟨Tw, Cw, hw⟩ := Hw
  obtain ⟨Tl, Cl, hl⟩ := Hl
  refine ⟨W5ag.gatesP Tq Tr Tw Tl, 5000 * W5ag.KL Cq Cr Cw Cl, 3, fun C₀ n p i b hi => ?_⟩
  have : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)
  have hiJ : i + 1 ≤ (final C₀ n p).J := hi
  obtain ⟨hmd, hks⟩ := caps_dd (final C₀ n p) hiJ
  have hPT := W5ag.gatesP_pt hq hr hw hl i (final C₀ n p).J (final C₀ n p).d₀ (final C₀ n p).L
    (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q (final C₀ n p).Bbits
    (final C₀ n p).prime (final C₀ n p).prec (final C₀ n p).rowBits (final C₀ n p).zBits
    ((final C₀ n p).drop (i + 1)) ((final C₀ n p).mixBits i) (dim (final C₀ n p) i)
    (dim (final C₀ n p) (i + 1)) (exponent C₀ n p i) (exponent C₀ n p (i + 1))
    (AssembledBit.W (final C₀ n p)) (AssembledBit.D (final C₀ n p)) (AssembledBit.K (final C₀ n p))
    (card (final C₀ n p) i) (card (final C₀ n p) (i + 1)) ((ComplexStageSchedule.shape C₀ n p i).vSlot)
    (SubcubicFile.rowQ n p) b (divr_pos _ i) hmd hks
  have hL : partArgs C₀ n p i b = W5ag.G0 i (final C₀ n p).J (final C₀ n p).d₀ (final C₀ n p).L
      (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q (final C₀ n p).Bbits
      (final C₀ n p).prime (final C₀ n p).prec (final C₀ n p).rowBits (final C₀ n p).zBits
      ((final C₀ n p).drop (i + 1)) ((final C₀ n p).mixBits i) (dim (final C₀ n p) i)
      (dim (final C₀ n p) (i + 1)) (exponent C₀ n p i) (exponent C₀ n p (i + 1))
      (AssembledBit.W (final C₀ n p)) (AssembledBit.D (final C₀ n p)) (AssembledBit.K (final C₀ n p))
      (card (final C₀ n p) i) (card (final C₀ n p) (i + 1)) ((ComplexStageSchedule.shape C₀ n p i).vSlot)
      (SubcubicFile.rowQ n p) b := by
    simp only [partArgs, pubArgs, W5ag.G0, W5ag.GA, List.cons_append, List.nil_append]
  have hO := congrArg encGtL (gates_eq (final C₀ n p) (exponent C₀ n p) hiJ b)
  have h := W5ag.of_pt_true (W' := tailWork C₀ n p i (5000 * W5ag.KL Cq Cr Cw Cl) 3)
    (B' := (b + tailWork C₀ n p i (5000 * W5ag.KL Cq Cr Cw Cl) 3).size +
      5000 * W5ag.KL Cq Cr Cw Cl * (tailSmall C₀ n p i + 1)) (pt_eq hPT hO.symm) ?_ ?_
  · rw [W5ag.G0_length, ← hL] at h
    exact h
  · obtain ⟨hW, hK, -, -, -⟩ := small_le C₀ n p i
    exact gates_work hW hK
  · obtain ⟨hW, hK, -, hLs, hDs⟩ := small_le C₀ n p i
    obtain ⟨h1, h2⟩ := W5ag.caps_level (final C₀ n p) hiJ
    rw [W5ag.divr_eq] at h1
    have hks' : dim (final C₀ n p) i + (final C₀ n p).drop (i + 1) = dim (final C₀ n p) (i + 1) := rfl
    have hKL : 20000 ≤ W5ag.KL Cq Cr Cw Cl := by unfold W5ag.KL; omega
    have hx := extra_le (KP := 0) (dn := dim (final C₀ n p) (i + 1)) hW hK hLs hKL
    unfold W5ag.BG
    refine fit_le (b := b) (t := (final C₀ n p).K₁ + (final C₀ n p).L + 3 * AssembledBit.W (final C₀ n p) + 2 +
        2 * (W5ag.KL Cq Cr Cw Cl * (AssembledBit.W (final C₀ n p) + (AssembledBit.W (final C₀ n p) +
          ((final C₀ n p).K₁ - AssembledBit.W (final C₀ n p)) + 1) + 9) ^ 3)) (E := 6) ?_ ?_ (by norm_num) hDs
      (by omega)
    · unfold W5ag.SG; omega
    · unfold tailWork
      simp only [Nat.add_zero, Nat.zero_mul] at hx
      exact hx

/-- **The output pins of kind `k`** of the permutation part placed at `b` (`pins6` at `k = 6`, else
`pins7`), at every level of the schedule. -/
theorem permPins_twin_lt_of (Hq : FrontTwin.quot_twin_stmt) (Hr : FrontTwin.quotRefs_twin_stmt)
    (Hw : type_of% @GateTwin.wcircLets_twin) (Hl : type_of% @GateTwin.link_twin)
    (Ho : type_of% @GateTwin.compLetsOut_twin) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ) (k : Fin 8), i < (final C₀ n p).J →
    IsTwin T 28 (fun xs _ => xs = partArgs C₀ n p i b ++ [((k : ℕ) : ℤ)])
      (fun _ _ => encL ((p1 (final C₀ n p) (exponent C₀ n p) i).pins b k))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨Tq, Cq, hq⟩ := Hq
  obtain ⟨Tr, Cr, hr⟩ := Hr
  obtain ⟨Tw, Cw, hw⟩ := Hw
  obtain ⟨Tl, Cl, hl⟩ := Hl
  obtain ⟨To, Co, ho⟩ := Ho
  refine ⟨W5ag.pinsMainP Tq Tr Tw Tl To, 5000 * (W5ag.KL Cq Cr Cw Cl + W5ag.KP Cq Cw Co), 3,
    fun C₀ n p i b k hi => ?_⟩
  have : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)
  have hiJ : i + 1 ≤ (final C₀ n p).J := hi
  obtain ⟨hmd, hks⟩ := caps_dd (final C₀ n p) hiJ
  have hPT := W5ag.pinsMainP_pt hq hr hw hl ho i (final C₀ n p).J (final C₀ n p).d₀ (final C₀ n p).L
    (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q (final C₀ n p).Bbits
    (final C₀ n p).prime (final C₀ n p).prec (final C₀ n p).rowBits (final C₀ n p).zBits
    ((final C₀ n p).drop (i + 1)) ((final C₀ n p).mixBits i) (dim (final C₀ n p) i)
    (dim (final C₀ n p) (i + 1)) (exponent C₀ n p i) (exponent C₀ n p (i + 1))
    (AssembledBit.W (final C₀ n p)) (AssembledBit.D (final C₀ n p)) (AssembledBit.K (final C₀ n p))
    (card (final C₀ n p) i) (card (final C₀ n p) (i + 1)) ((ComplexStageSchedule.shape C₀ n p i).vSlot)
    (SubcubicFile.rowQ n p) b (k : ℕ) (divr_pos _ i) hmd hks
  have hL : partArgs C₀ n p i b ++ [((k : ℕ) : ℤ)] = W5ag.H0 i (final C₀ n p).J (final C₀ n p).d₀ (final C₀ n p).L
    (final C₀ n p).K (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q (final C₀ n p).Bbits
    (final C₀ n p).prime (final C₀ n p).prec (final C₀ n p).rowBits (final C₀ n p).zBits
    ((final C₀ n p).drop (i + 1)) ((final C₀ n p).mixBits i) (dim (final C₀ n p) i)
    (dim (final C₀ n p) (i + 1)) (exponent C₀ n p i) (exponent C₀ n p (i + 1))
    (AssembledBit.W (final C₀ n p)) (AssembledBit.D (final C₀ n p)) (AssembledBit.K (final C₀ n p))
    (card (final C₀ n p) i) (card (final C₀ n p) (i + 1)) ((ComplexStageSchedule.shape C₀ n p i).vSlot)
    (SubcubicFile.rowQ n p) b (k : ℕ) := by
    simp only [partArgs, pubArgs, W5ag.H0, W5ag.GA, List.cons_append, List.nil_append]
  have hO := congrArg encL (pins_eq (final C₀ n p) (exponent C₀ n p) hiJ b k)
  rw [apply_ite encL] at hO
  have h := W5ag.of_pt_true (W' := tailWork C₀ n p i (5000 * (W5ag.KL Cq Cr Cw Cl + W5ag.KP Cq Cw Co)) 3)
    (B' := (b + tailWork C₀ n p i (5000 * (W5ag.KL Cq Cr Cw Cl + W5ag.KP Cq Cw Co)) 3).size +
      5000 * (W5ag.KL Cq Cr Cw Cl + W5ag.KP Cq Cw Co) * (tailSmall C₀ n p i + 1)) (pt_eq hPT hO.symm) ?_ ?_
  · rw [W5ag.H0_length, ← hL] at h
    exact h
  · obtain ⟨hW, hK, hK2, -, -⟩ := small_le C₀ n p i
    have hKL : 20000 ≤ W5ag.KL Cq Cr Cw Cl := by unfold W5ag.KL; omega
    exact pins_work hW hK hK2 hKL
  · obtain ⟨hW, hK, -, hLs, hDs⟩ := small_le C₀ n p i
    obtain ⟨h1, h2⟩ := W5ag.caps_level (final C₀ n p) hiJ
    rw [W5ag.divr_eq] at h1
    have hks' : dim (final C₀ n p) i + (final C₀ n p).drop (i + 1) = dim (final C₀ n p) (i + 1) := rfl
    have hKL : 20000 ≤ W5ag.KL Cq Cr Cw Cl := by unfold W5ag.KL; omega
    have hx := extra_le (KP := W5ag.KP Cq Cw Co) (dn := dim (final C₀ n p) (i + 1)) hW hK hLs hKL
    unfold W5ag.BH
    refine fit_le (b := b) (t := (final C₀ n p).K₁ + (final C₀ n p).L + 3 * AssembledBit.W (final C₀ n p) + 2 +
        2 * (W5ag.KL Cq Cr Cw Cl * (AssembledBit.W (final C₀ n p) + (AssembledBit.W (final C₀ n p) +
          ((final C₀ n p).K₁ - AssembledBit.W (final C₀ n p)) + 1) + 9) ^ 3) +
        W5ag.KP Cq Cw Co * (AssembledBit.W (final C₀ n p) + (AssembledBit.W (final C₀ n p) +
          ((final C₀ n p).K₁ - AssembledBit.W (final C₀ n p)) + 1) + 9) ^ 3) (E := 6) ?_ ?_ (by norm_num) hDs
      (by omega)
    · unfold W5ag.SH; omega
    · unfold tailWork
      exact hx

/-- **The gates of the permutation part** placed at `b` (`PermKinds.gates`), at every level
`i < (final C₀ n p).J` of the schedule (`permGates_twin_lt`, instantiated from `FrontTwin` and `GateTwin`). -/
theorem permGates_twin_lt : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL ((p1 (final C₀ n p) (exponent C₀ n p) i).gates b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) :=
  permGates_twin_lt_of FrontTwin.quot_twin_pf FrontTwin.quotRefs_twin_pf GateTwin.wcircLets_twin GateTwin.link_twin

/-- **The output pins of kind `k`** of the permutation part placed at `b`, at every level
`i < (final C₀ n p).J` of the schedule (`permPins_twin_lt`, instantiated from `FrontTwin` and `GateTwin`). -/
theorem permPins_twin_lt : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ) (k : Fin 8), i < (final C₀ n p).J →
    IsTwin T 28 (fun xs _ => xs = partArgs C₀ n p i b ++ [((k : ℕ) : ℤ)])
      (fun _ _ => encL ((p1 (final C₀ n p) (exponent C₀ n p) i).pins b k))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) :=
  permPins_twin_lt_of FrontTwin.quot_twin_pf FrontTwin.quotRefs_twin_pf GateTwin.wcircLets_twin GateTwin.link_twin
    GateTwin.compLetsOut_twin

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis

