import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColSubDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aj.A1Body

set_option autoImplicit false

/-!
* `cZ_eq`, `cRegP_eq`: the constant-zero wire is `0`, the register word is `regL W`;
* `divisor_eq`: the divisor of the address quotient is `mval` of the public numbers;
* `divisor_le`: below the top level it is at most `2^D` (it divides the record count of level `i+1`,
 which is at most the root count `R ≤ 2^D`);
* `clog_le_zbits`, `phaseBits_tval`: `2K + 11 + clog 2 s ≤ zBits` below the top level, so the phase layout
 at record precision is the package's `WiredPhase.Layout` at the offset `t = tval K zBits s`;
* `phase_eq`, `full_eq`: the block as the layout (`zgates`, `zrefs`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

namespace A1

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecordRoot RecursiveSchedule ColumnKinds

attribute [-instance] Refined.instEnumPiFin

/-! ## Wires of the state -/

theorem enum_inl_val {α β : Type} [Enum α] [Enum β] (a : α) :
    ((Enum.equiv (Sum.inl a : α ⊕ β) : Fin (Enum.card (α ⊕ β))) : ℕ) = (Enum.equiv a : ℕ) := rfl

theorem enum_inr_val {α β : Type} [Enum α] [Enum β] (b : β) :
    ((Enum.equiv (Sum.inr b : α ⊕ β) : Fin (Enum.card (α ⊕ β))) : ℕ) = Enum.card α + (Enum.equiv b : ℕ) :=
  rfl

theorem enum_fin_val {n : ℕ} (a : Fin n) : ((Enum.equiv a : Fin (Enum.card (Fin n))) : ℕ) = a := rfl

theorem cZ_eq (C : Config) (es : ℕ → ℕ) (i : ℕ) : cZ C es i = 0 := rfl

/-- The register word of level `i + 1` (analogous to `FrontTwin.regW_eq_pf` in `W5u/Pure.lean:71`). -/
theorem cRegP_eq (C : Config) (es : ℕ → ℕ) (i : ℕ) : cRegP C es i = regL (AssembledBit.W C) := by
  unfold regL
  show WiredScreen.wordPins (AssembledBit.W C)
    (idx (@reg (dim C (i + 1)) (AssembledBit.W C) (es (i + 1)))) = _
  rw [WiredScreen.wordPins, List.range_eq_range']
  refine List.map_congr_left (fun t ht => ?_)
  have h : t < AssembledBit.W C := by simpa using (List.mem_range'_1.mp ht).2
  simp only [idx, dite_eq_left h, num]
  rw [enum_inr_val, enum_inr_val, enum_inl_val, enum_fin_val, Enum.card_bool, Enum.card_fin]
  have e : ((⟨t, h⟩ : Fin (AssembledBit.W C)) : ℕ) = t := rfl
  omega

/-! ## The divisor -/

theorem divisor_eq (C : Config) (i : ℕ) :
    WiredPhaseAddressIndex.divisor C i = mval C.K₁ C.K₂ C.Q C.L (dim C i) (card C i) := by
  show card C i * ((2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q * 2) * (2 * (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q)) *
    ((C.L + 1) * dim C i)) = _
  unfold mval
  rw [pow_add, pow_mul]
  ring

theorem count_eq (C : Config) (i : ℕ) :
    WiredPhaseAddressIndex.count C i = (dim C i + C.drop (i + 1) + C.L) *
      (2 ^ C.K * (2 ^ C.K) ^ C.L * ((C.L + 1) * dim C i) *
        (2 * (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q)) * (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q * 2)) := rfl

theorem card_succ (C : Config) (i : ℕ) : card C (i + 1) = WiredPhaseAddressIndex.count C i * card C i := rfl

theorem count_pos (C : Config) [NeZero C.Q] (i : ℕ) : 0 < WiredPhaseAddressIndex.count C i := by
  rw [count_eq]
  have hd := dimR_pos C.drop C.positive i
  have hQ := NeZero.pos C.Q
  change 0 < (dimR C.d₀ C.drop i + _ + _) * (_ * ((C.L + 1) * dimR C.d₀ C.drop i) * _ * _)
  obtain ⟨a, ha⟩ : ∃ a, dimR C.d₀ C.drop i = a + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hd).symm⟩
  obtain ⟨q, hq⟩ : ∃ q, C.Q = q + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hQ).symm⟩
  rw [ha, hq]
  positivity

theorem divisor_le_card (C : Config) [NeZero C.Q] (i : ℕ) :
    WiredPhaseAddressIndex.divisor C i ≤ card C (i + 1) := by
  have hd := dimR_pos C.drop C.positive i
  rw [divisor_eq, card_succ, Nat.mul_comm (WiredPhaseAddressIndex.count C i), count_eq, mval, pow_add, pow_mul]
  apply Nat.mul_le_mul_left
  have h1 : 1 ≤ dim C i + C.drop (i + 1) + C.L := by change 1 ≤ dimR C.d₀ C.drop i + _ + _; omega
  have h2 : 1 ≤ 2 ^ C.K * (2 ^ C.K) ^ C.L := Nat.one_le_iff_ne_zero.2 (by positivity)
  calc (2 ^ C.K₁) ^ 2 * 2 ^ C.K₂ * C.Q * 2 * ((2 ^ C.K₁) ^ 2 * 2 ^ C.K₂ * C.Q * 2) * ((C.L + 1) * dim C i)
      = 1 * 1 * ((C.L + 1) * dim C i * (2 * (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q)) *
          (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q * 2)) := by ring
    _ ≤ (dim C i + C.drop (i + 1) + C.L) * (2 ^ C.K * (2 ^ C.K) ^ C.L) *
          ((C.L + 1) * dim C i * (2 * (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q)) *
            (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q * 2)) := by gcongr
    _ = _ := by ring

theorem card_mono (C : Config) [NeZero C.Q] {i j : ℕ} (h : i ≤ j) : card C i ≤ card C j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [card_succ]
    exact ih.trans (Nat.le_mul_of_pos_left _ (count_pos C j))

/-- **Below the top level the divisor is at most `2^D`.** -/
theorem divisor_le (C : Config) [NeZero C.Q] {i : ℕ} (hi : i < C.J) :
    WiredPhaseAddressIndex.divisor C i ≤ 2 ^ AssembledBit.D C :=
  (divisor_le_card C i).trans ((card_mono C hi).trans (AssembledBit.caps C).2.2.2.1)

/-! ## The scheduled configuration below the top level -/

section Final

variable {C₀ n p i : ℕ}

theorem dim_final_le (hi : i < (final C₀ n p).J) : dim (final C₀ n p) (i + 1) ≤ 2 ^ n :=
  (PublicDepth.stage (ScheduledBank.pad (config n p) C₀ n) n i hi).1

theorem drop_le_dim (C : Config) (i : ℕ) : C.drop (i + 1) ≤ dim C (i + 1) := by
  show _ ≤ dimR C.d₀ C.drop i + C.drop (i + 1)
  omega

theorem dim_le_dim (C : Config) (i : ℕ) : dim C i ≤ dim C (i + 1) := by
  show dimR C.d₀ C.drop i ≤ dimR C.d₀ C.drop i + C.drop (i + 1)
  omega

/-- **The record precision covers the Horner precision of the drop**: `2K + 11 + clog₂ s ≤ zBits`
(`zBits = 4 a + 16 + 2K`, `a = n + trunc ≥ n ≥ clog₂ s` since `s ≤ dim (i+1) ≤ 2^n`). -/
theorem clog_le_zbits (hi : i < (final C₀ n p).J) :
    (final C₀ n p).K * 2 + 11 + Nat.clog 2 ((final C₀ n p).drop (i + 1)) ≤ (final C₀ n p).zBits := by
  have hz := (ZPhase.final_values C₀ n p).zbits
  have hs := (drop_le_dim (final C₀ n p) i).trans (dim_final_le hi)
  have hc : Nat.clog 2 ((final C₀ n p).drop (i + 1)) ≤ n := Nat.clog_le_of_le_pow hs
  have ha : n ≤ precision n p := by unfold precision; omega
  rw [hz]
  unfold RecordPrecision.bits
  omega

theorem phaseBits_tval (hi : i < (final C₀ n p).J) :
    Exec.phaseBits ((final C₀ n p).drop (i + 1)) (final C₀ n p).K
      (tval (final C₀ n p).K (final C₀ n p).zBits ((final C₀ n p).drop (i + 1))) = (final C₀ n p).zBits := by
  have := clog_le_zbits hi
  unfold Exec.phaseBits tval
  omega

theorem divisor_final_le (hi : i < (final C₀ n p).J) :
    WiredPhaseAddressIndex.divisor (final C₀ n p) i ≤ 2 ^ AssembledBit.D (final C₀ n p) :=
  haveI : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)
  divisor_le _ hi

end Final

/-!  ## The block as the layout -/

theorem encGtL_len (gs : List Gt) : (encGtL gs).length = 3 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [encGtL, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]; cases g <;> simp [encGt] <;> ring

theorem encGtL_append (a b : List Gt) : encGtL (a ++ b) = encGtL a ++ encGtL b := by
  simp [encGtL]

/-- The phase layout at a free precision `e = phaseBits s K t` is the package's layout at `t`. -/
theorem zgates (A : WiredPhase.Layout) :
    (⟨A.K, A.L, A.s, A.P, Exec.phaseBits A.s A.K A.t, A.base, A.z₀, A.pin⟩ : ZPhase.Layout).gates = A.gates :=
  rfl

theorem zrefs (A : WiredPhase.Layout) :
    encAP (⟨A.K, A.L, A.s, A.P, Exec.phaseBits A.s A.K A.t, A.base, A.z₀, A.pin⟩ : ZPhase.Layout).refs =
      encAP (fun i j a => A.refs i j a) :=
  rfl

section Block

variable (C : Config) (es : ℕ → ℕ) (i b : ℕ)

theorem qG_eq : (phS C es i b).qG =
    gQ C.L C.K C.K₁ C.K₂ C.Q (dim C i) (AssembledBit.W C) (card C i) b := by
  show WiredPhaseQuot.gates b (dval (AssembledBit.W C) C.K C.L (WiredPhaseAddressIndex.divisor C i))
    (WiredPhaseAddressIndex.divisor C i) (cRegP C es i) = _
  rw [divisor_eq, cRegP_eq]
  rfl

theorem qr_eq : (phS C es i b).qr =
    rQ C.L C.K C.K₁ C.K₂ C.Q (dim C i) (AssembledBit.W C) (card C i) b := by
  show WiredPhaseQuot.refs b (dval (AssembledBit.W C) C.K C.L (WiredPhaseAddressIndex.divisor C i))
    (WiredPhaseAddressIndex.divisor C i) (C.K * (C.L + 1)) (cRegP C es i) = _
  rw [divisor_eq, cRegP_eq]
  rfl

theorem phase_eq
    (ht : Exec.phaseBits (C.drop (i + 1)) C.K (tval C.K C.zBits (C.drop (i + 1))) = C.zBits) :
    (phS C es i b).phase =
      ⟨C.K, C.L, C.drop (i + 1), C.prime, Exec.phaseBits (C.drop (i + 1)) C.K (tval C.K C.zBits (C.drop (i + 1))),
        b + (encGtL (gQ C.L C.K C.K₁ C.K₂ C.Q (dim C i) (AssembledBit.W C) (card C i) b)).length / 3, 0,
        WiredPhase.Layout.numberPin C.K C.L (rQ C.L C.K C.K₁ C.K₂ C.Q (dim C i) (AssembledBit.W C) (card C i) b)⟩ := by
  show (⟨C.K, C.L, C.drop (i + 1), C.prime, C.zBits, b + (phS C es i b).qG.length, cZ C es i,
    WiredPhase.Layout.numberPin C.K C.L (phS C es i b).qr⟩ : ZPhase.Layout) = _
  rw [qG_eq, qr_eq, ht, encGtL_len, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3), cZ_eq]

/--  **The phase block as the quotient and the phase circuit.** -/
theorem full_eq
    (ht : Exec.phaseBits (C.drop (i + 1)) C.K (tval C.K C.zBits (C.drop (i + 1))) = C.zBits) :
    encGtL (phS C es i b).full =
      encGtL (gQ C.L C.K C.K₁ C.K₂ C.Q (dim C i) (AssembledBit.W C) (card C i) b) ++
        encGtL ((lay C.L C.K C.K₁ C.K₂ C.Q C.zBits (C.drop (i + 1)) (dim C i) (AssembledBit.W C) (card C i) b
          C.prime).numbered (rQ C.L C.K C.K₁ C.K₂ C.Q (dim C i) (AssembledBit.W C) (card C i) b)).gates := by
  rw [show (phS C es i b).full = (phS C es i b).qG ++ (phS C es i b).phase.gates from rfl, encGtL_append,
    phase_eq C es i b ht, qG_eq]
  rfl

/--  **The phase output words as the base.** -/
theorem refs_eq
    (ht : Exec.phaseBits (C.drop (i + 1)) C.K (tval C.K C.zBits (C.drop (i + 1))) = C.zBits) :
    encAP (phS C es i b).phase.refs =
      encAP (fun i' j a => ((lay C.L C.K C.K₁ C.K₂ C.Q C.zBits (C.drop (i + 1)) (dim C i) (AssembledBit.W C)
        (card C i) b C.prime).numbered (rQ C.L C.K C.K₁ C.K₂ C.Q (dim C i) (AssembledBit.W C) (card C i) b)).refs
          i' j a) := by
  rw [phase_eq C es i b ht]
  rfl

end Block

end A1

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
