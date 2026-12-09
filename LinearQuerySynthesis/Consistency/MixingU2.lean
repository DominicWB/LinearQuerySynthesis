import LinearQuerySynthesis.Consistency.MixingU1

/-!
# Diagnostic analysis of the eleven-slot gate set and the printed Corollary 7 obstruction

Records the printed `U(4)`-density vacuity obstruction for BHH Corollary 7 and the `SU(4)` density
proof for `G11` used by the historical `BHHSU` diagnostic route.
-/

/-!
## 1. Obstruction in the printed statement of BHH Corollary 7 (diagnostic)

Brandão, Harrow and Horodecki Corollary 7, as printed (`Published.GateSet`, `Published.Corollary7`),
requires each gate `g_i ∈ SU(d²)` while defining universality as density in `U(d²)`. No gate set
satisfies both: products of determinant-one matrices have determinant one, whereas `ω·1 ∈ U(4)` has
determinant `-1` (`gateSet_false`). Consequently `corollary7_holds` is a deliberately vacuous
diagnostic theorem, `bhh_iff_lemma3` shows `BHH ↔ Lemma3`, and `g11_gateSet_iff` records that the U(4)-density reading is incompatible with `CliffordTUniversal`.

The live manuscript derivation of `ScheduledBank.Mixing C₀` does not use Corollary 7 at all; it
derives mixing directly from `Cited.Boykin_Sec3`, `Published.BourgainGamburd_Theorem1`, and
`Published.BHH_Theorem5_Item1` in `LinearQuerySynthesis/Consistency/MixingBridge/MixingClosure.lean`.

## 2. Density of the eleven-slot set in `SU(4)`

`g11_universalSU` derives density of the eleven determinant-one slots `G11` in `SU(4)` from
`Published.CliffordTUniversal`, and `g11_gateSetSU` collects the resulting `GateSetSU` properties
(eleven distinct slots, `g11_injective`; special; inverse-closed; algebraic; dense in `SU(4)`).
Proof: every letter `H, T, T†, CNOT` is a unit phase times a slot (`mat_eq_smul_G11`); if a slot
word `P` and a phase `z` give `‖V - z P‖` small for `V ∈ SU(4)`, continuity of the determinant at
`V` makes `z⁴` close to `1`, so `z` is close to a power `iᵏ`; and `(G11 6)² = i·1` supplies `iᵏ`
as a slot word. Neither connectedness nor a closed-subgroup argument
is used.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.Published
noncomputable section
open Matrix Elem

/-- Auxiliary specification `GateSetSU`. -/
structure GateSetSU {m : ℕ} (G : Fin m → Matrix Two Two ℂ) : Prop where
  /-- "a set of gates `G := {g_i}_{i=1}^m`": the `m` gates are distinct -/
  injective : Function.Injective G
  /-- "each `g_i ∈ SU(d²)`" -/
  special : ∀ i, G i ∈ Matrix.specialUnitaryGroup Two ℂ
  /-- "containing inverses": `g⁻¹ ∈ G` whenever `g ∈ G` -/
  inverses : ∀ i, ∃ j, G j = (G i)ᴴ
  /-- "composed of algebraic entries" -/
  algebraic : ∀ i x y, IsAlgebraic ℚ (G i x y)
  /-- "for every `g` and for every `ε > 0` we can find a sequence `(i_1, ..., i_L) ∈ [m]^L` such
  that `‖g - g_{i_1} ... g_{i_L}‖ ≤ ε`", for `g ∈ SU(4)` -/
  universal : ∀ V ∈ Matrix.specialUnitaryGroup Two ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ w : List (Fin m), ‖V - (w.map G).prod‖ ≤ ε

/-! ### Determinants of words and continuity -/

theorem continuous_det_two : Continuous (fun A : Matrix Two Two ℂ => A.det) :=
  continuous_id.matrix_det

theorem prod_mem_special {m : ℕ} {G : Fin m → Matrix Two Two ℂ}
    (hG : ∀ i, G i ∈ Matrix.specialUnitaryGroup Two ℂ) (w : List (Fin m)) :
    (w.map G).prod ∈ Matrix.specialUnitaryGroup Two ℂ := by
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact hG i

/-- For every target `V` and tolerance `η > 0` there is `δ > 0` such that every `z • P` within `δ`
of `V`, with `P` special, has `‖z⁴ - det V‖ < η`. -/
theorem det_near {V : Matrix Two Two ℂ} {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (z : ℂ) (P : Matrix Two Two ℂ), P ∈ Matrix.specialUnitaryGroup Two ℂ →
      ‖V - z • P‖ < δ → ‖z ^ 4 - V.det‖ < η := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 continuous_det_two V η hη
  refine ⟨δ, hδ, fun z P hP hzP => ?_⟩
  have hd := h (z • P) (by rw [dist_eq_norm, norm_sub_rev]; exact hzP)
  rwa [dist_eq_norm, det_smul, card_two, (mem_specialUnitaryGroup_iff.1 hP).2, mul_one] at hd

/-! ### The obstruction: the printed hypotheses exclude each other -/

theorem omega_one_mem : (ω • (1 : Matrix Two Two ℂ)) ∈ unitaryGroup Two ℂ :=
  smul_mem_unitaryGroup CnotLifts.omega_unit (Submonoid.one_mem _)

theorem det_omega_one : (ω • (1 : Matrix Two Two ℂ)).det = -1 := by
  rw [det_smul, card_two, det_one, mul_one, ω_pow_four]

/-- **Obstruction.** As printed, no gate set satisfies the hypotheses of bhh Corollary 7: products
of determinant-one gates have determinant one, so they stay away from `ω·1 ∈ U(4)`, of determinant
`-1`. -/
theorem gateSet_false {m : ℕ} (G : Fin m → Matrix Two Two ℂ) : ¬ GateSet G := by
  intro hG
  obtain ⟨δ, hδ, hnear⟩ := det_near (V := ω • (1 : Matrix Two Two ℂ)) (η := 1) one_pos
  obtain ⟨w, hw⟩ := hG.universal _ omega_one_mem (δ / 2) (by positivity)
  have h := hnear 1 _ (prod_mem_special hG.special w) (by rw [one_smul]; linarith)
  rw [one_pow, det_omega_one] at h
  norm_num at h

/-- **Diagnostic vacuity theorem**: the printed `U(4)`-density formulation of BHH Corollary 7
holds vacuously because `GateSet` is uninhabited (`gateSet_false`). The live Theorem J.1 mixing
derivation in `MixingBridge/MixingClosure.lean` does not use Corollary 7. -/
theorem corollary7_holds : Corollary7 := fun _ _ G hG => absurd hG (gateSet_false G)

/-- Diagnostic consequence: `BHH` (printed `Corollary7` + `Lemma3`) is equivalent to `Lemma3`. -/
theorem bhh_iff_lemma3 : BHH ↔ Lemma3 :=
  ⟨fun h => h.lemma3, fun h => ⟨corollary7_holds, h⟩⟩

/-- The eleven slots do not satisfy the verbatim `U(4)`-density hypothesis `GateSet`. -/
theorem not_g11_gateSet : ¬ GateSet G11 := gateSet_false G11

/-- Diagnostic equivalence: under the verbatim `U(4)`-density `GateSet`, `CliffordTUniversal →
GateSet G11` is equivalent to `¬ CliffordTUniversal`. The `SU(4)` statement is `g11_gateSetSU`. -/
theorem g11_gateSet_iff : (CliffordTUniversal → GateSet G11) ↔ ¬ CliffordTUniversal :=
  ⟨fun h hU => gateSet_false G11 (h hU), fun h hU => absurd hU h⟩

/-! ### Every Clifford+T letter is a phase times a slot -/

/-- The slot of an elementary gate on two wires (`CNOT c c` is the identity: the idle slot 8). -/
def slotOf : EG (Fin 2) → Fin 11
  | .H i => if i = 0 then 0 else 1
  | .T i => if i = 0 then 2 else 3
  | .Tdg i => if i = 0 then 4 else 5
  | .CNOT c t => if c = t then 8 else if c = 0 then 6 else 7

theorem slotMat_slotOf (e : EG (Fin 2)) : slotMat (slotOf e) = e.mat := by
  have hid (c : Fin 2) : (EG.CNOT c c).mat = (1 : Matrix Two Two ℂ) := by
    show permMat (cnotPerm c c) = 1
    rw [show cnotPerm c c = 1 from dite_eq_left rfl, permMat_one]
  rcases e with i | i | i | ⟨c, t⟩
  · fin_cases i <;> (rw [slotMat_eq]; rfl)
  · fin_cases i <;> (rw [slotMat_eq]; rfl)
  · fin_cases i <;> (rw [slotMat_eq]; rfl)
  · fin_cases c <;> fin_cases t
    · rw [hid, slotMat_eq]; rfl
    · rw [slotMat_eq]; rfl
    · rw [slotMat_eq]; rfl
    · rw [hid, slotMat_eq]; rfl

theorem mat_eq_smul_G11 (e : EG (Fin 2)) :
    e.mat = star (SlotTwirl.phaseSlot (slotOf e)) • G11 (slotOf e) := by
  rw [G11, smul_smul, mul_comm, SlotTwirl.phaseSlot_unit, one_smul, slotMat_slotOf]

/-- A Clifford+T word is a phase times a word of slots (the first letter acts first in
`UndoBasis.eval`; the slot word is read right to left as a product). -/
theorem eval_eq_smul (w : List (EG (Fin 2))) :
    ∃ c : ℂ, UndoBasis.eval EG.mat w = c • ((w.reverse.map slotOf).map G11).prod := by
  induction w with
  | nil => exact ⟨1, by simp [UndoBasis.eval]⟩
  | cons e w ih =>
    obtain ⟨c, h⟩ := ih
    refine ⟨c * star (SlotTwirl.phaseSlot (slotOf e)), ?_⟩
    simp only [UndoBasis.eval, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [h, mat_eq_smul_G11 e, smul_mul_smul_comm]

/-! ### The centre: `(G11 6)² = i·1` -/

theorem omega_sq : ω ^ 2 = Complex.I := by
  rw [ω, ← Complex.exp_nat_mul]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

theorem G11_six : G11 6 = ω • permMat (cnotPerm (0 : Fin 2) 1 : Equiv.Perm Two) := by
  rw [G11, slotMat_eq]
  rfl

theorem G11_six_sq : G11 6 ^ 2 = Complex.I • (1 : Matrix Two Two ℂ) := by
  rw [G11_six, sq, smul_mul_smul_comm, permMat_mul, EG.cnotPerm_mul_self, permMat_one, ← sq,
    omega_sq]

theorem centre_word (k : ℕ) :
    ((List.replicate (2 * k) (6 : Fin 11)).map G11).prod = Complex.I ^ k • (1 : Matrix Two Two ℂ) := by
  rw [List.map_replicate, List.prod_replicate, pow_mul, G11_six_sq, smul_pow, one_pow]

/-! ### A phase whose fourth power is near one is near a power of `i` -/

theorem near_power_I {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ‖z ^ 4 - 1‖ < r ^ 4) :
    ∃ k : ℕ, ‖z - Complex.I ^ k‖ < r := by
  by_contra hne
  simp only [not_exists, not_lt] at hne
  have hfac : z ^ 4 - 1 = (z - Complex.I ^ 0) * (z - Complex.I ^ 1) * (z - Complex.I ^ 2) *
      (z - Complex.I ^ 3) := by
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]; ring
    rw [pow_zero, pow_one, Complex.I_sq, hI3]
    linear_combination (z ^ 2 - 1) * Complex.I_sq
  rw [hfac, norm_mul, norm_mul, norm_mul] at h
  have h4 : r ^ 4 ≤ ‖z - Complex.I ^ 0‖ * ‖z - Complex.I ^ 1‖ * ‖z - Complex.I ^ 2‖ *
      ‖z - Complex.I ^ 3‖ := by
    rw [show r ^ 4 = r * r * r * r by ring]
    gcongr
    · exact hne 0
    · exact hne 1
    · exact hne 2
    · exact hne 3
  linarith

/-! ### Universality in `SU(4)` -/

/-- **Density of `G11` in `SU(4)` (`g11_universalSU`)**: from the universality of Clifford+T up to
global phase (`CliffordTUniversal`), every `V ∈ SU(4)` is approximated arbitrarily closely by a word
in the eleven determinant-one slots `G11`. -/
theorem g11_universalSU (hU : CliffordTUniversal) :
    ∀ V ∈ Matrix.specialUnitaryGroup Two ℂ, ∀ ε : ℝ, 0 < ε →
      ∃ w : List (Fin 11), ‖V - (w.map G11).prod‖ ≤ ε := by
  intro V hV ε hε
  have hr : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, hnear⟩ := det_near (V := V) (η := (ε / 2) ^ 4) (by positivity)
  obtain ⟨w, θ, hw⟩ := hU V (specialUnitaryGroup_le_unitaryGroup hV) (min (δ / 2) (ε / 2))
    (by positivity)
  obtain ⟨c, hc⟩ := eval_eq_smul w
  set P := ((w.reverse.map slotOf).map G11).prod with hPdef
  have hP : P ∈ Matrix.specialUnitaryGroup Two ℂ := prod_mem_special g11_special _
  set z := Complex.exp ((θ : ℂ) * Complex.I) * c with hz
  have hzP : ‖V - z • P‖ ≤ min (δ / 2) (ε / 2) := by
    rw [hz, ← smul_smul, ← hc]; exact hw
  have h4 : ‖z ^ 4 - 1‖ < (ε / 2) ^ 4 := by
    have := hnear z P hP (by linarith [min_le_left (δ / 2) (ε / 2)])
    rwa [(mem_specialUnitaryGroup_iff.1 hV).2] at this
  obtain ⟨k, hk⟩ := near_power_I hr.le h4
  refine ⟨List.replicate (2 * k) 6 ++ w.reverse.map slotOf, ?_⟩
  rw [List.map_append, List.prod_append, centre_word, smul_mul_assoc, one_mul, ← hPdef]
  have hsplit : V - Complex.I ^ k • P = (V - z • P) + (z - Complex.I ^ k) • P := by
    rw [sub_smul]; abel
  have hPn : ‖P‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup (specialUnitaryGroup_le_unitaryGroup hP)
  calc ‖V - Complex.I ^ k • P‖ ≤ ‖V - z • P‖ + ‖z - Complex.I ^ k‖ * ‖P‖ := by
        rw [hsplit, ← norm_smul]; exact norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 * 1 :=
        add_le_add (hzP.trans (min_le_right _ _)) (mul_le_mul hk.le hPn (norm_nonneg _) hr.le)
    _ = ε := by ring

/-! ### The eleven slots are distinct -/

/-- The entry of a one-qubit matrix on one of two wires. -/
theorem onWire_two_apply (i : Fin 2) (g : Matrix (ZMod 2) (ZMod 2) ℂ) (x y : Two) :
    (onWire i g : Matrix Two Two ℂ) x y =
      if (fun w : {w : Fin 2 // w ≠ i} => x w.1) = (fun w => y w.1) then g (x i) (y i) else 0 := by
  simp only [onWire, ctrlW, submatrix_apply, ctrl_apply]
  rfl

/-- Four entries of each of the eleven slots (`1/√2`, `η = e^{-iπ/8}`, `ω = e^{iπ/4}`). -/
theorem g11_entries (j : Fin 11) :
    G11 j ![0, 0] ![0, 0] = ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, CnotLifts.eta,
      CnotLifts.eta, star CnotLifts.eta, star CnotLifts.eta, ω, ω, 1, star ω, star ω] j ∧
    G11 j ![1, 0] ![0, 0] = ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j ∧
    G11 j ![0, 1] ![0, 0] = ![0, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0, 0, 0, 0, 0, 0, 0, 0, 0] j ∧
    G11 j ![0, 1] ![0, 1] = ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹, CnotLifts.eta,
      CnotLifts.eta * ω, star CnotLifts.eta, star CnotLifts.eta * star ω, ω, 0, 1, star ω, 0] j := by
  have hv : (1 : ZMod 2).val = 1 := rfl
  fin_cases j <;>
    simp (config := { decide := true }) [hv, G11, slotMat_eq, slotEG, SlotTwirl.phaseSlot, EG.mat,
      onWire_two_apply, matH, sgn, matT, matTdg, tph, permMat]

/-- Distinct angles less than one turn apart give distinct points of the unit circle. -/
theorem exp_mul_I_ne {a b : ℝ} (hab : a ≠ b) (h : |a - b| < 2 * Real.pi) :
    Complex.exp (a * Complex.I) ≠ Complex.exp (b * Complex.I) := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_zero, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    Complex.mul_re, sub_zero, mul_one, Complex.re_ofNat, Complex.im_ofNat] at him
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at him
    exact hab (by linarith)
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  have hab' : a - b = n * (2 * Real.pi) := by linarith
  rw [hab', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
  nlinarith [Real.pi_pos]

theorem eta_eq_exp : CnotLifts.eta = Complex.exp ((-(Real.pi / 8) : ℝ) * Complex.I) := by
  rw [CnotLifts.eta]; congr 1; push_cast; ring

theorem star_eta_eq_exp : star CnotLifts.eta = Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) := by
  rw [eta_eq_exp, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem ω_eq_exp : ω = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
  rw [ω]; congr 1; push_cast; ring

theorem star_ω_eq_exp : star ω = Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) := by
  rw [ω_eq_exp, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem one_eq_exp : (1 : ℂ) = Complex.exp ((0 : ℝ) * Complex.I) := by simp

theorem eta_ne_zero : CnotLifts.eta ≠ 0 := by rw [CnotLifts.eta]; exact Complex.exp_ne_zero _

theorem ω_ne_zero' : ω ≠ 0 := by rw [ω]; exact Complex.exp_ne_zero _

/-- **The eleven slots are distinct** (the gate set `G = {g_i}_{i=1}^m` in [bhh], arXiv:1208.0692v2–v4, Sec. II.C, is a set of distinct gates): four
entries tell them apart, as `η = e^{-iπ/8}`, `η̄`, `ω = e^{iπ/4}`, `ω̄` and `1` are distinct points of
the circle. -/
theorem g11_injective : Function.Injective G11 := by
  have hpi := Real.pi_pos
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']; norm_num
  have hr : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero hs2
  have hne : ∀ {a b : ℝ}, a < b → b - a < 2 * Real.pi →
      Complex.exp (a * Complex.I) ≠ Complex.exp (b * Complex.I) := fun hab h2 =>
    exp_mul_I_ne hab.ne (by rw [abs_sub_comm, abs_of_pos (by linarith)]; exact h2)
  -- the five values of the entry `(00, 00)` of the nine monomial slots
  have f1 : star ω ≠ CnotLifts.eta := by
    rw [star_ω_eq_exp, eta_eq_exp]; exact hne (by linarith) (by linarith)
  have f2 : star ω ≠ 1 := by rw [star_ω_eq_exp, one_eq_exp]; exact hne (by linarith) (by linarith)
  have f3 : star ω ≠ star CnotLifts.eta := by
    rw [star_ω_eq_exp, star_eta_eq_exp]; exact hne (by linarith) (by linarith)
  have f4 : star ω ≠ ω := by rw [star_ω_eq_exp, ω_eq_exp]; exact hne (by linarith) (by linarith)
  have f5 : CnotLifts.eta ≠ 1 := by rw [eta_eq_exp, one_eq_exp]; exact hne (by linarith) (by linarith)
  have f6 : CnotLifts.eta ≠ star CnotLifts.eta := by
    rw [star_eta_eq_exp, eta_eq_exp]; exact hne (by linarith) (by linarith)
  have f7 : CnotLifts.eta ≠ ω := by rw [eta_eq_exp, ω_eq_exp]; exact hne (by linarith) (by linarith)
  have f8 : (1 : ℂ) ≠ star CnotLifts.eta := by
    rw [one_eq_exp, star_eta_eq_exp]; exact hne (by linarith) (by linarith)
  have f9 : (1 : ℂ) ≠ ω := by rw [one_eq_exp, ω_eq_exp]; exact hne (by linarith) (by linarith)
  have f10 : star CnotLifts.eta ≠ ω := by
    rw [star_eta_eq_exp, ω_eq_exp]; exact hne (by linarith) (by linarith)
  -- the entry `(01, 01)` within the pairs of equal entry `(00, 00)`
  have hω0 : ω ≠ 0 := ω_ne_zero'
  have hsω0 : star ω ≠ 0 := star_ne_zero.2 hω0
  have hη0 : CnotLifts.eta ≠ 0 := eta_ne_zero
  have hsη0 : star CnotLifts.eta ≠ 0 := star_ne_zero.2 hη0
  have g1 : CnotLifts.eta ≠ CnotLifts.eta * ω := fun h =>
    f9 (mul_left_cancel₀ hη0 (by rw [mul_one]; exact h))
  have g2 : star CnotLifts.eta ≠ star CnotLifts.eta * star ω := fun h =>
    f2 (mul_left_cancel₀ hsη0 (by rw [mul_one]; exact h)).symm
  simp only [Complex.star_def] at f1 f2 f3 f4 f6 f8 f10 hsω0 hsη0 g2
  intro i j h
  obtain ⟨hA, hB, hC, hD⟩ := g11_entries i
  obtain ⟨hA', hB', hC', hD'⟩ := g11_entries j
  rw [h] at hA hB hC hD
  rw [hA'] at hA
  rw [hB'] at hB
  rw [hC'] at hC
  rw [hD'] at hD
  fin_cases i <;> fin_cases j <;>
    simp [hr, hs2.symm, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f1.symm, f2.symm, f3.symm,
      f4.symm, f5.symm, f6.symm, f7.symm, f8.symm, f9.symm, f10.symm, hω0, hsω0, hω0.symm,
      hsω0.symm, g1, g2, g1.symm, g2.symm] at hA hB hC hD ⊢

/-- **Modified `SU(4)` gate-set properties for `G11` (`GateSetSU G11`) under `CliffordTUniversal`.**
Proves the modified `SU(4)` premise `GateSetSU G11` (eleven distinct gates `g11_injective`;
determinant 1; inverse-closed; algebraic; dense in `SU(4)`). By contrast, the printed `U(4)`-density
premise of [bhh] Corollary 7 (`GateSet G11`) fails (`not_g11_gateSet`, `g11_gateSet_iff`). -/
theorem g11_gateSetSU (hU : CliffordTUniversal) : GateSetSU G11 :=
  ⟨g11_injective, g11_special, g11_inverses, g11_algebraic, g11_universalSU hU⟩

end
end LinearQuerySynthesis.RandomSubcubic.Published
