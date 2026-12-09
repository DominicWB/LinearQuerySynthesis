import LinearQuerySynthesis.Consistency.TerminalRows.W5be.ReadsChecked
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.LayoutGsClean
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.PinClean
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.NumsClean
import LinearQuerySynthesis.Consistency.RowLayout.W5bh.GlueP
import LinearQuerySynthesis.Consistency.RowLayout.W5ba.PortMap
set_option autoImplicit false

/-!
* gates (`RowTwin.gates_eq`, `RowLayout/W5af/RowTopEq.lean:17`): `rowReads b ++ link (b + |rowReads b|) inPins lay.gs`: the pieces 2b and 2c
 copied to the heap (`matP`), 2a written and counted, `b + |reads|` and `|lay.gs|` bound, then
 `link_twin` (its hypothesis `Reads (|inPins| + |lay.gs|)` from `lay_wf`, the package's
 `RecordWordRowJoined.Layout.joined` at the scheduled configuration);
* pins (`RowTwin.pins_eq`, `RowLayout/W5af/RowTopEq.lean:22`): the pieces 2d and 2e copied to the heap, 2a, 2b, 2c counted, the two
 ports' numbers bound or read from the heap, then `RowTwin.portMap_twin_W5ba`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload

attribute [-instance] Refined.instEnumPiFin

/-! ## `tailWork`: sums and monotonicity -/

theorem tailWork_le {C₀ n p i c c' j j' : ℕ} (hc : c ≤ c') (hj : j ≤ j') :
    tailWork C₀ n p i c j ≤ tailWork C₀ n p i c' j' := by
  unfold tailWork
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (Nat.pow_le_pow_right (by omega) hj)

theorem tailWork_add (C₀ n p i c c' j : ℕ) :
    tailWork C₀ n p i c j + tailWork C₀ n p i c' j = tailWork C₀ n p i (c + c') j := by
  unfold tailWork; ring

theorem tailWork_mul (C₀ n p i k c j : ℕ) :
    k * tailWork C₀ n p i c j = tailWork C₀ n p i (k * c) j := by
  unfold tailWork; ring

theorem one_le_tailWork (C₀ n p i j : ℕ) : 1 ≤ tailWork C₀ n p i 1 j := by
  unfold tailWork
  exact Nat.mul_pos (Nat.mul_pos Nat.one_pos (pow_pos (by omega) _)) (pow_pos (by omega) _)

/-- A piece's fit width is below a larger one. -/
theorem fit_mono {C₀ n p i b c c' j j' : ℕ} (hc : c ≤ c') (hj : j ≤ j') :
    (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1) ≤
      (b + tailWork C₀ n p i c' j').size + c' * (tailSmall C₀ n p i + 1) :=
  Nat.add_le_add (Nat.size_le_size (Nat.add_le_add_left (tailWork_le hc hj) _))
    (Nat.mul_le_mul_right _ hc)

theorem partArgs_length (C₀ n p i b : ℕ) : (partArgs C₀ n p i b).length = 27 := by
  have hP : (pubArgs C₀ n p i).length = 26 := by unfold pubArgs; rfl
  unfold partArgs; rw [List.length_append, hP]; rfl

theorem partArgs_getD (C₀ n p i b : ℕ) : (partArgs C₀ n p i b).getD 26 0 = (b : ℤ) := by
  have hP : (pubArgs C₀ n p i).length = 26 := by unfold pubArgs; rfl
  unfold partArgs
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hP]
  rfl

/-! ## The gates -/

/--  **The gates of the row part**, from the target pieces 2a, 2b, 2c (RowAsmJ) and `link_twin`. -/
theorem rowGates_twin_lt_of (Ha : RowTwin.reads_twinJ_statement) (Hb : RowTwin.inPins_twinJ_statement)
    (Hc : RowTwin.layGs_twinJ_statement) (Hl : type_of% @GateTwin.link_twin) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL ((p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).gates b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨Ta, ca, ja, ha⟩ := Ha
  obtain ⟨Tb, cb, jb, hb⟩ := Hb
  obtain ⟨Tc, cc, jc, hc⟩ := Hc
  obtain ⟨Tl, Cl, hl⟩ := Hl
  refine ⟨W5bh.gatesP Ta Tb Tc Tl, (Cl + 40) * (ca + cb + cc + 1), ja + jb + jc,
    fun C₀ n p i b hi => ?_⟩
  have h := W5bh.gatesP_pt (partArgs_length C₀ n p i b) (partArgs_getD C₀ n p i b)
    (ha C₀ n p i b hi) (hb C₀ n p i b hi) (hc C₀ n p i b hi) hl (RowTwin.lay_reads C₀ n p i b hi)
  rw [RowTwin.gates_eq]
  have hX : ca + cb + cc + 1 ≤ (Cl + 40) * (ca + cb + cc + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hCl : Cl ≤ (Cl + 40) * (ca + cb + cc + 1) :=
    le_trans (Nat.le_add_right Cl 40) (Nat.le_mul_of_pos_right _ (by omega))
  have hsum : tailWork C₀ n p i ca ja + tailWork C₀ n p i cb jb + tailWork C₀ n p i cc jc + 1 ≤
      tailWork C₀ n p i (ca + cb + cc + 1) (ja + jb + jc) := by
    have e1 := tailWork_le (C₀ := C₀) (n := n) (p := p) (i := i) (le_refl ca) (show ja ≤ ja + jb + jc by omega)
    have e2 := tailWork_le (C₀ := C₀) (n := n) (p := p) (i := i) (le_refl cb) (show jb ≤ ja + jb + jc by omega)
    have e3 := tailWork_le (C₀ := C₀) (n := n) (p := p) (i := i) (le_refl cc) (show jc ≤ ja + jb + jc by omega)
    have e4 := one_le_tailWork C₀ n p i (ja + jb + jc)
    rw [← tailWork_add, ← tailWork_add, ← tailWork_add]
    omega
  have h' := IBC.LP.W5ag.of_pt_true (W' := tailWork C₀ n p i ((Cl + 40) * (ca + cb + cc + 1)) (ja + jb + jc))
    (B' := (b + tailWork C₀ n p i ((Cl + 40) * (ca + cb + cc + 1)) (ja + jb + jc)).size +
      (Cl + 40) * (ca + cb + cc + 1) * (tailSmall C₀ n p i + 1)) h ?_ ?_
  · rw [partArgs_length] at h'
    exact h'
  · rw [← tailWork_mul]
    exact Nat.mul_le_mul_left _ hsum
  · unfold W5bh.BG
    refine max_le (max_le ?_ (max_le ?_ ?_)) ?_
    · exact fit_mono (by omega) (by omega)
    · exact fit_mono (by omega) (by omega)
    · exact fit_mono (by omega) (by omega)
    · refine Nat.add_le_add (Nat.size_le_size ?_) (le_trans hCl (Nat.le_mul_of_pos_right _ (by omega)))
      have e5 := tailWork_le (C₀ := C₀) (n := n) (p := p) (i := i) hX (le_refl (ja + jb + jc))
      omega

/-! ## The pins -/

/-- **The output pins of kind `k`** of the row part (`rowPins_twin_lt_of`), from the five `RowAsmJ`
statement propositions and `RowTwin.portMap_twin_W5ba`. -/
theorem rowPins_twin_lt_of (Ha : RowTwin.reads_twinJ_statement) (Hb : RowTwin.inPins_twinJ_statement)
    (Hc : RowTwin.layGs_twinJ_statement) (Hd : RowTwin.prefixPins_twinJ_statement)
    (He : RowTwin.layNums_twinJ_statement) (Hq : type_of% @RowTwin.portMap_twin_W5ba) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ) (k : Fin 8), i < (final C₀ n p).J →
    IsTwin T 28 (fun xs _ => xs = partArgs C₀ n p i b ++ [((k : ℕ) : ℤ)])
      (fun _ _ => encL ((p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).pins b k))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨Ta, ca, ja, ha⟩ := Ha
  obtain ⟨Tb, cb, jb, hb⟩ := Hb
  obtain ⟨Tc, cc, jc, hc⟩ := Hc
  obtain ⟨Td, cd, jd, hd⟩ := Hd
  obtain ⟨Te, ce, je, he⟩ := He
  obtain ⟨Tp, Cp, hq⟩ := Hq
  refine ⟨W5bh.pinsP Ta Tb Tc Td Te Tp, (Cp + 60) * (ca + cb + cc + cd + ce + 1), ja + jb + jc + jd + je,
    fun C₀ n p i b k hi => ?_⟩
  have h := W5bh.pinsP_pt (partArgs_length C₀ n p i b) (partArgs_getD C₀ n p i b)
    (ha C₀ n p i b hi) (hb C₀ n p i b hi) (hc C₀ n p i b hi) (hd C₀ n p i b k hi) (he C₀ n p i b hi) hq
    (RowTwin.freqEnd_le C₀ n p i b) (RowTwin.outN_le C₀ n p i)
  rw [RowTwin.pins_eq]
  have hX : ca + cb + cc + cd + ce + 1 ≤ (Cp + 60) * (ca + cb + cc + cd + ce + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hX2 : 2 * (ca + cb + cc + cd + ce) + 1 ≤ (Cp + 60) * (ca + cb + cc + cd + ce + 1) := by
    have e : (Cp + 60) * (ca + cb + cc + cd + ce + 1) =
        Cp * (ca + cb + cc + cd + ce + 1) + 60 * (ca + cb + cc + cd + ce + 1) := Nat.add_mul _ _ _
    omega
  have hCp : Cp ≤ (Cp + 60) * (ca + cb + cc + cd + ce + 1) :=
    le_trans (Nat.le_add_right Cp 60) (Nat.le_mul_of_pos_right _ (by omega))
  have hJ : ∀ x, x ≤ ja + jb + jc + jd + je → ∀ c, tailWork C₀ n p i c x ≤
      tailWork C₀ n p i c (ja + jb + jc + jd + je) := fun x hx c => tailWork_le (le_refl c) hx
  have e1 := hJ ja (by omega) ca
  have e2 := hJ jb (by omega) cb
  have e3 := hJ jc (by omega) cc
  have e4 := hJ jd (by omega) cd
  have e5 := hJ je (by omega) ce
  have e6 := one_le_tailWork C₀ n p i (ja + jb + jc + jd + je)
  have hsum : tailWork C₀ n p i ca ja + tailWork C₀ n p i cb jb + tailWork C₀ n p i cc jc +
      tailWork C₀ n p i cd jd + tailWork C₀ n p i ce je + 1 ≤
      tailWork C₀ n p i (ca + cb + cc + cd + ce + 1) (ja + jb + jc + jd + je) := by
    rw [← tailWork_add, ← tailWork_add, ← tailWork_add, ← tailWork_add, ← tailWork_add]
    omega
  have hsum2 : 2 * (tailWork C₀ n p i ca ja + tailWork C₀ n p i cb jb + tailWork C₀ n p i cc jc +
      tailWork C₀ n p i cd jd + tailWork C₀ n p i ce je) + 1 ≤
      tailWork C₀ n p i (2 * (ca + cb + cc + cd + ce) + 1) (ja + jb + jc + jd + je) := by
    rw [← tailWork_add, ← tailWork_mul, ← tailWork_add, ← tailWork_add, ← tailWork_add, ← tailWork_add]
    omega
  have h' := IBC.LP.W5ag.of_pt_true
    (W' := tailWork C₀ n p i ((Cp + 60) * (ca + cb + cc + cd + ce + 1)) (ja + jb + jc + jd + je))
    (B' := (b + tailWork C₀ n p i ((Cp + 60) * (ca + cb + cc + cd + ce + 1)) (ja + jb + jc + jd + je)).size +
      (Cp + 60) * (ca + cb + cc + cd + ce + 1) * (tailSmall C₀ n p i + 1)) h ?_ ?_
  · have hL : (partArgs C₀ n p i b ++ [((k : ℕ) : ℤ)]).length = 28 := by
      rw [List.length_append, partArgs_length]; rfl
    rw [hL] at h'
    exact h'
  · rw [← tailWork_mul]
    exact Nat.mul_le_mul_left _ hsum
  · unfold W5bh.BP
    refine max_le (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))) ?_
    · exact fit_mono (by omega) (by omega)
    · exact fit_mono (by omega) (by omega)
    · exact fit_mono (by omega) (by omega)
    · exact fit_mono (by omega) (by omega)
    · exact fit_mono (by omega) (by omega)
    · refine Nat.add_le_add (Nat.size_le_size ?_) (le_trans hCp (Nat.le_mul_of_pos_right _ (by omega)))
      have e7 := tailWork_le (C₀ := C₀) (n := n) (p := p) (i := i) hX2 (le_refl (ja + jb + jc + jd + je))
      omega

/-! ## Section definitions (`rowGates_twin_lt`, `rowPins_twin_lt`) -/

/-- **The gates of the row part** placed at `b` (`RecordRowKinds.block`, row precision `rowQ n p`). -/
theorem rowGates_twin_lt : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL ((p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).gates b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) :=
  rowGates_twin_lt_of RowTwin.row_reads_and_input_pins.1 RowTwin.row_reads_and_input_pins.2 W5bgF.layGs_checked GateTwin.link_twin

/-- **The output pins of kind `k`** of the row part placed at `b` (`pins2` at `k = 2`, else `pins3`). -/
theorem rowPins_twin_lt : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ) (k : Fin 8), i < (final C₀ n p).J →
    IsTwin T 28 (fun xs _ => xs = partArgs C₀ n p i b ++ [((k : ℕ) : ℤ)])
      (fun _ _ => encL ((p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).pins b k))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) :=
  rowPins_twin_lt_of RowTwin.row_reads_and_input_pins.1 RowTwin.row_reads_and_input_pins.2 W5bgF.layGs_checked W5bgF.prefixPins_checked
    W5bgF.layNums_checked RowTwin.portMap_twin_W5ba

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis

