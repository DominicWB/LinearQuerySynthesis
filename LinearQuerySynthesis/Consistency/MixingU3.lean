import LinearQuerySynthesis.Consistency.MixingPublished
import LinearQuerySynthesis.Elem.Wires

/-! # Theorem J.1: the published local embedding of a slot is the package's physical letter -/

/-!
Proves `siteGate_g11` in this module (Appendix J.2, construction of the eleven-slot local gate set): for every in-range
slot `j < 11 * (a - 1)`, the `G11`-local site gate of letter `j` (bhh Sec. II.C, the generator `j mod 11` on the edge
`(j / 11, j / 11 + 1)`) is the determinant-one multiple `phaseSlot (j mod 11)` of the package's
one-letter physical matrix `PhysicalDesign.raw a [SampledCodes.slot j]`, the form consumed by
`BHHLift.walkInput`.

Pieces: `pairGate_mat` (a two-qubit elementary gate placed on the pair `(l, r)` is the same gate
relabelled to the wires `l, r`), `localGate_pair` (the package's code `9 e + c` is the code `c` of
two qubits relabelled to the edge `(e, e + 1)`).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.Published
noncomputable section
open Matrix

/-! ## Entries -/

theorem two_eq_iff (u v : Two) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1

theorem st_eq_iff_pair {a : ℕ} {l r : Fin a} (x z : Elem.St (Fin a)) :
    x = z ↔ (∀ k, k ≠ l → k ≠ r → x k = z k) ∧ x l = z l ∧ x r = z r := by
  constructor
  · rintro rfl
    exact ⟨fun _ _ _ => rfl, rfl, rfl⟩
  · rintro ⟨h, hl, hr⟩
    funext k
    by_cases hkl : k = l
    · subst hkl
      exact hl
    · by_cases hkr : k = r
      · subst hkr
        exact hr
      · exact h k hkl hkr

theorem pairGate_smul {a : ℕ} (l r : Fin a) (c : ℂ) (M : Matrix Two Two ℂ) :
    pairGate l r (c • M) = c • pairGate l r M := by
  ext x y
  simp only [pairGate, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_ite, mul_zero]

theorem pairGate_one {a : ℕ} (l r : Fin a) : pairGate l r (1 : Matrix Two Two ℂ) = 1 := by
  ext x y
  simp only [pairGate, Matrix.of_apply, Matrix.one_apply]
  have key : x = y ↔ (∀ k, k ≠ l → k ≠ r → x k = y k) ∧ (![x l, x r] : Two) = ![y l, y r] := by
    rw [st_eq_iff_pair (l := l) (r := r), two_eq_iff]
    exact Iff.rfl
  by_cases hA : ∀ k, k ≠ l → k ≠ r → x k = y k
  · rw [ite_eq_left hA]
    by_cases hB : (![x l, x r] : Two) = ![y l, y r]
    · rw [ite_eq_left hB, ite_eq_left (key.2 ⟨hA, hB⟩)]
    · rw [ite_eq_right hB, ite_eq_right (fun h => hB (key.1 h).2)]
  · rw [ite_eq_right hA, ite_eq_right (fun h => hA (key.1 h).1)]

/-! ## The elementary gates on a pair -/

theorem pairGate_onWire_zero {a : ℕ} {l r : Fin a} (hlr : l ≠ r)
    (g : Matrix (ZMod 2) (ZMod 2) ℂ) :
    pairGate l r (Elem.onWire (0 : Fin 2) g) = Elem.onWire l g := by
  ext x y
  simp only [pairGate, Matrix.of_apply, Elem.onWire_apply]
  have key : (∀ w, w ≠ l → x w = y w) ↔ (∀ k, k ≠ l → k ≠ r → x k = y k) ∧
      ∀ w : Fin 2, w ≠ 0 → (![x l, x r] : Two) w = (![y l, y r] : Two) w := by
    constructor
    · intro h
      refine ⟨fun k hk _ => h k hk, fun w hw => ?_⟩
      fin_cases w
      · exact absurd rfl hw
      · simpa using h r (Ne.symm hlr)
    · rintro ⟨h1, h2⟩ w hw
      by_cases hwr : w = r
      · subst hwr
        simpa using h2 1 (by decide)
      · exact h1 w hw hwr
  by_cases hC : ∀ w, w ≠ l → x w = y w
  · rw [ite_eq_left (key.1 hC).1, ite_eq_left (key.1 hC).2, ite_eq_left hC]
    rfl
  · rw [ite_eq_right hC]
    by_cases hA : ∀ k, k ≠ l → k ≠ r → x k = y k
    · rw [ite_eq_left hA, ite_eq_right (fun hB => hC (key.2 ⟨hA, hB⟩))]
    · rw [ite_eq_right hA]

theorem pairGate_onWire_one {a : ℕ} {l r : Fin a} (hlr : l ≠ r)
    (g : Matrix (ZMod 2) (ZMod 2) ℂ) :
    pairGate l r (Elem.onWire (1 : Fin 2) g) = Elem.onWire r g := by
  ext x y
  simp only [pairGate, Matrix.of_apply, Elem.onWire_apply]
  have key : (∀ w, w ≠ r → x w = y w) ↔ (∀ k, k ≠ l → k ≠ r → x k = y k) ∧
      ∀ w : Fin 2, w ≠ 1 → (![x l, x r] : Two) w = (![y l, y r] : Two) w := by
    constructor
    · intro h
      refine ⟨fun k _ hk => h k hk, fun w hw => ?_⟩
      fin_cases w
      · simpa using h l hlr
      · exact absurd rfl hw
    · rintro ⟨h1, h2⟩ w hw
      by_cases hwl : w = l
      · subst hwl
        simpa using h2 0 (by decide)
      · exact h1 w hwl hw
  by_cases hC : ∀ w, w ≠ r → x w = y w
  · rw [ite_eq_left (key.1 hC).1, ite_eq_left (key.1 hC).2, ite_eq_left hC]
    rfl
  · rw [ite_eq_right hC]
    by_cases hA : ∀ k, k ≠ l → k ≠ r → x k = y k
    · rw [ite_eq_left hA, ite_eq_right (fun hB => hC (key.2 ⟨hA, hB⟩))]
    · rw [ite_eq_right hA]

theorem pairGate_cnot_zero_one {a : ℕ} {l r : Fin a} (hlr : l ≠ r) :
    pairGate l r (permMat (Elem.cnotPerm (0 : Fin 2) 1)) = permMat (Elem.cnotPerm l r) := by
  ext x y
  simp only [pairGate, Matrix.of_apply, Elem.permMat_apply]
  have kL : (![x l, x r] : Two) = Elem.cnotPerm (0 : Fin 2) 1 ![y l, y r] ↔
      x l = y l ∧ x r = y r + y l := by
    rw [Elem.cnotPerm_apply (show (0 : Fin 2) ≠ 1 by decide), two_eq_iff,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Function.update_self]
    exact Iff.rfl
  have e1 : ∀ k, k ≠ r → Function.update y r (y r + y l) k = y k :=
    fun k hk => Function.update_of_ne hk _ _
  have kR : x = Elem.cnotPerm l r y ↔
      (∀ k, k ≠ l → k ≠ r → x k = y k) ∧ x l = y l ∧ x r = y r + y l := by
    rw [Elem.cnotPerm_apply hlr, st_eq_iff_pair (l := l) (r := r), e1 l hlr, Function.update_self]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun k hl hr => (h1 k hl hr).trans (e1 k hr), h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun k hl hr => (h1 k hl hr).trans (e1 k hr).symm, h2, h3⟩
  by_cases hA : ∀ k, k ≠ l → k ≠ r → x k = y k
  · rw [ite_eq_left hA]
    by_cases hB : x l = y l ∧ x r = y r + y l
    · rw [ite_eq_left (kL.2 hB), ite_eq_left (kR.2 ⟨hA, hB⟩)]
    · rw [ite_eq_right (fun h => hB (kL.1 h)), ite_eq_right (fun h => hB (kR.1 h).2)]
  · rw [ite_eq_right hA, ite_eq_right (fun h => hA (kR.1 h).1)]

theorem pairGate_cnot_one_zero {a : ℕ} {l r : Fin a} (hlr : l ≠ r) :
    pairGate l r (permMat (Elem.cnotPerm (1 : Fin 2) 0)) = permMat (Elem.cnotPerm r l) := by
  ext x y
  simp only [pairGate, Matrix.of_apply, Elem.permMat_apply]
  have kL : (![x l, x r] : Two) = Elem.cnotPerm (1 : Fin 2) 0 ![y l, y r] ↔
      x l = y l + y r ∧ x r = y r := by
    rw [Elem.cnotPerm_apply (show (1 : Fin 2) ≠ 0 by decide), two_eq_iff, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    exact Iff.rfl
  have e1 : ∀ k, k ≠ l → Function.update y l (y l + y r) k = y k :=
    fun k hk => Function.update_of_ne hk _ _
  have kR : x = Elem.cnotPerm r l y ↔
      (∀ k, k ≠ l → k ≠ r → x k = y k) ∧ x l = y l + y r ∧ x r = y r := by
    rw [Elem.cnotPerm_apply (Ne.symm hlr), st_eq_iff_pair (l := l) (r := r), Function.update_self,
      e1 r (Ne.symm hlr)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun k hl hr => (h1 k hl hr).trans (e1 k hl), h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun k hl hr => (h1 k hl hr).trans (e1 k hl).symm, h2, h3⟩
  by_cases hA : ∀ k, k ≠ l → k ≠ r → x k = y k
  · rw [ite_eq_left hA]
    by_cases hB : x l = y l + y r ∧ x r = y r
    · rw [ite_eq_left (kL.2 hB), ite_eq_left (kR.2 ⟨hA, hB⟩)]
    · rw [ite_eq_right (fun h => hB (kL.1 h)), ite_eq_right (fun h => hB (kR.1 h).2)]
  · rw [ite_eq_right hA, ite_eq_right (fun h => hA (kR.1 h).1)]

theorem mat_cnot_self {W : Type} [DecidableEq W] [Fintype W] (c : W) :
    Elem.EG.mat (Elem.EG.CNOT c c) = 1 := by
  show permMat (Elem.cnotPerm c c) = 1
  have h : Elem.cnotPerm c c = 1 := by
    unfold Elem.cnotPerm
    exact dite_eq_left rfl
  rw [h]
  ext x y
  rw [Elem.permMat_apply, Equiv.Perm.one_apply, Matrix.one_apply]

/-- A two-qubit elementary gate placed on the pair `(l, r)` is the same gate on the wires `l, r`. -/
theorem pairGate_mat {a : ℕ} {l r : Fin a} (hlr : l ≠ r) (e2 : Elem.EG (Fin 2)) :
    pairGate l r (Elem.EG.mat e2) = Elem.EG.mat (e2.map ![l, r]) := by
  cases e2 with
  | H i =>
    fin_cases i
    · exact pairGate_onWire_zero hlr _
    · exact pairGate_onWire_one hlr _
  | T i =>
    fin_cases i
    · exact pairGate_onWire_zero hlr _
    · exact pairGate_onWire_one hlr _
  | Tdg i =>
    fin_cases i
    · exact pairGate_onWire_zero hlr _
    · exact pairGate_onWire_one hlr _
  | CNOT c t =>
    fin_cases c <;> fin_cases t
    · exact (congrArg (pairGate l r) (mat_cnot_self (0 : Fin 2))).trans
        ((pairGate_one l r).trans (mat_cnot_self l).symm)
    · exact pairGate_cnot_zero_one hlr
    · exact pairGate_cnot_one_zero hlr
    · exact (congrArg (pairGate l r) (mat_cnot_self (1 : Fin 2))).trans
        ((pairGate_one l r).trans (mat_cnot_self r).symm)

/-! ## The codes -/

/-- The package's code `9 e + c` on `a` qubits is the two-qubit code `c` relabelled to the edge
`(e, e + 1)`. -/
theorem localGate_pair (a e c : ℕ) (hc : c < 9) (h : e + 1 < a) :
    GateFields.localGate a (9 * e + c) =
      (GateFields.localGate 2 c).map (Elem.EG.map ![(⟨e, by omega⟩ : Fin a), ⟨e + 1, h⟩]) := by
  have hd : (9 * e + c) / 9 + 1 < a := by omega
  have hd' : (9 * e + c) / 9 = e := by omega
  have hm : (9 * e + c) % 9 = c := by omega
  have hc2 : c / 9 + 1 < 2 := by omega
  have hc' : c / 9 = 0 := by omega
  have hcm : c % 9 = c := by omega
  unfold GateFields.localGate
  rw [dite_eq_left hd, dite_eq_left hc2]
  simp only [hm, hd', hcm, hc']
  interval_cases c <;> rfl

/-- The site gate of the eleven slots with ANY scalar phases `φ` (not only the determinant-one ones
of `G11`) is `φ (j mod 11)` times the package's physical one-letter matrix. -/
theorem siteGate_phase (φ : Fin 11 → ℂ) (a j : ℕ) (hj : j < 11 * (a - 1)) :
    siteGate (fun k => φ k • slotMat k) a j =
      φ (Fin.ofNat 11 j) • PhysicalDesign.raw a [SampledCodes.slot j] := by
  have h : j / 11 + 1 < a := by omega
  have hl : (⟨j / 11, by omega⟩ : Fin a) ≠ ⟨j / 11 + 1, h⟩ := by
    intro he
    rw [Fin.mk.injEq] at he
    omega
  obtain ⟨c, hc, hslotj, hslotk⟩ : ∃ c, c < 9 ∧ SampledCodes.slot j = 9 * (j / 11) + c ∧
      SampledCodes.slot (Fin.ofNat 11 j : ℕ) = c := by
    refine ⟨if j % 11 < 9 then j % 11 else j % 11 - 3, ?_, rfl, ?_⟩
    · split_ifs <;> omega
    · show 9 * ((j % 11) / 11) +
          (if (j % 11) % 11 < 9 then (j % 11) % 11 else (j % 11) % 11 - 3) = _
      split_ifs <;> omega
  have hx : [SampledCodes.slot j].filterMap (GateFields.localGate a) =
      ((GateFields.localGate 2 c).map
        (Elem.EG.map ![(⟨j / 11, by omega⟩ : Fin a), ⟨j / 11 + 1, h⟩])).toList := by
    rw [hslotj, List.filterMap_cons, List.filterMap_nil, localGate_pair a (j / 11) c hc h]
    cases (GateFields.localGate 2 c).map
      (Elem.EG.map ![(⟨j / 11, by omega⟩ : Fin a), ⟨j / 11 + 1, h⟩]) <;> rfl
  have core : pairGate (⟨j / 11, by omega⟩ : Fin a) ⟨j / 11 + 1, h⟩
        ((fun k => φ k • slotMat k) (Fin.ofNat 11 j)) =
      φ (Fin.ofNat 11 j) •
        UndoBasis.eval Elem.EG.mat ([SampledCodes.slot j].filterMap (GateFields.localGate a)) := by
    change pairGate _ _ (φ (Fin.ofNat 11 j) • slotMat (Fin.ofNat 11 j)) = _
    rw [pairGate_smul, hx]
    congr 1
    unfold slotMat
    rw [hslotk]
    cases hg : GateFields.localGate 2 c with
    | none => exact pairGate_one _ _
    | some e2 =>
      rw [pairGate_mat hl e2]
      exact (Matrix.one_mul _).symm
  unfold siteGate PhysicalDesign.raw
  rw [dite_eq_left h, core]
  rfl

/-- **Local two-qubit embedding of `G11`.** The published local embedding of slot `j` on its
edge is the package's determinant-one multiple of the physical one-letter matrix, the form consumed
by `BHHLift.walkInput`. -/
theorem siteGate_g11 (a j : ℕ) (hj : j < 11 * (a - 1)) :
    siteGate G11 a j =
      SlotTwirl.phaseSlot (Fin.ofNat 11 j) • PhysicalDesign.raw a [SampledCodes.slot j] := by
  exact siteGate_phase SlotTwirl.phaseSlot a j hj

end
end LinearQuerySynthesis.RandomSubcubic.Published
