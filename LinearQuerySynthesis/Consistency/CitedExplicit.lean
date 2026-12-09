import LinearQuerySynthesis.Consistency.CitedStatements

/-! # Theorem F.1: the three primitives with explicit constants (rotation synthesis: the exponent `4`, the coefficient existential) -/

/-!
The three hypotheses of the six Theorem F.1 endpoints (`MulAddCircuits`,
`FlagRotProof.FlagAngleArith`, `FlagRotProof.RzSynthesis`) are `∃ c e`-statements. The units proved
them with explicit constants; here each body is named with its two constants and the constants are stated.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Gates

/-- **`MulAddCircuits` with its two constants named**: the body of `MulAddCircuits` for a given
constant `c` and exponent `e` (`MulAddCircuits ↔ ∃ c e, MulAddCircuitsWith c e`, by definition). -/
def MulAddCircuitsWith (c : ℝ) (e : ℕ) : Prop :=
  ∀ n P : ℕ, ∃ (w : ℕ) (C : Circ (CWord n ⊕ CWord n ⊕ CWord n ⊕ Fin w))
      (g : (CWord n → Bool) → (CWord n → Bool) → ℤ × ℤ),
    C.WF ∧ (C.nonClifford : ℝ) ≤ c * ((n : ℝ) + 1) ^ e ∧ (w : ℝ) ≤ c * ((n : ℝ) + 1) ^ e ∧
    (∀ x y, ‖(⟨((g x y).1 : ℝ) / 2 ^ P, ((g x y).2 : ℝ) / 2 ^ P⟩ : ℂ) -
        cwVal n P x * cwVal n P y‖ ≤ 2 / 2 ^ P) ∧
    ∀ x y acc : CWord n → Bool,
      C.eval * ket (Sum.elim x (Sum.elim y (Sum.elim acc (zeros (Fin w))))) =
        ket (Sum.elim x (Sum.elim y (Sum.elim (cwAdd n acc (g x y)) (zeros (Fin w)))))

theorem mulAddCircuits_iff_with :
    MulAddCircuits ↔ ∃ (c : ℝ) (e : ℕ), MulAddCircuitsWith c e := Iff.rfl

/-- Auxiliary specification `mulAddCircuitsWith_1000_2`. -/
theorem mulAddCircuitsWith_1000_2 : MulAddCircuitsWith 1000 2 := by
  intro n P
  obtain ⟨w, C, hwf, hnc, hw, hsem⟩ := MulAddProof.exists_mulAdd n P
  have h0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  refine ⟨w, C, MulAddProof.g n P, hwf, ?_, ?_, MulAddProof.g_err n P, hsem⟩
  · calc (C.nonClifford : ℝ) ≤ ((1000 * (n + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnc
      _ = 1000 * ((n : ℝ) + 1) ^ 2 := by push_cast; ring
  · calc (w : ℝ) ≤ ((600 * (n + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hw
      _ = 600 * ((n : ℝ) + 1) ^ 2 := by push_cast; ring
      _ ≤ 1000 * ((n : ℝ) + 1) ^ 2 := by nlinarith

namespace FlagRotProof

open FlagAngleProof

/-- **`FlagAngleArith` with its two constants named**: the body of `FlagAngleArith` for a given
constant `c` and exponent `e` (`FlagAngleArith ↔ ∃ c e, FlagAngleArithWith c e`, by definition). -/
def FlagAngleArithWith (c : ℝ) (e : ℕ) : Prop :=
  ∀ (P m : ℕ), ∃ (w : ℕ)
      (A : Circ (CWord (P + 2) ⊕ (((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Fin w)))
      (al th : (CWord (P + 2) → Bool) → Fin m → Bool),
    A.WF ∧ (A.nonClifford : ℝ) ≤ c * ((P : ℝ) + m + 1) ^ e ∧
    (w : ℝ) ≤ c * ((P : ℝ) + m + 1) ^ e ∧
    (∀ x, |angW m (al x) - acuteAngle (cwVal (P + 2) P x)| ≤ 1 / 2 ^ m) ∧
    (∀ x, |angW m (th x) - clipAngle (cwVal (P + 2) P x)| ≤ 1 / 2 ^ m) ∧
    ∀ x, A.eval * ket (Sum.elim x (zeros _)) =
      ket (Sum.elim x (Sum.elim (Sum.elim (Sum.elim (al x) (th x))
        fun _ => decide (|(cwInt x).1| < |(cwInt x).2|)) (zeros (Fin w))))

theorem flagAngleArith_iff_with :
    FlagAngleArith ↔ ∃ (c : ℝ) (e : ℕ), FlagAngleArithWith c e := Iff.rfl

/-- **`FlagAngleArith` with `c = 4·10⁹`, `e = 6`**. -/
theorem flagAngleArithWith_4e9_6 : FlagAngleArithWith 4000000000 6 := by
  intro P m
  obtain ⟨w, A, hwf, hnc, hw, hsem⟩ := FAC.angle_circ_nat P m
  refine ⟨w, A, fun x => binCode m (alNum m (cwInt x).1 (cwInt x).2),
    fun x => binCode m (thNum P m (cwInt x).1 (cwInt x).2), hwf, ?_, ?_, fun x => ?_, fun x => ?_,
    hsem⟩
  · exact_mod_cast hnc
  · exact_mod_cast hw
  · have hlt : alNum m (cwInt x).1 (cwInt x).2 < 2 ^ m := by
      unfold alNum
      split_ifs
      · exact Nat.two_pow_pos m
      · exact angOut_lt m _
    rw [angW_binCode hlt]
    exact acute_err P m _ _
  · have hlt : thNum P m (cwInt x).1 (cwInt x).2 < 2 ^ m := angOut_lt m _
    show |angW m (binCode m (thNum P m (cwInt x).1 (cwInt x).2)) - _| ≤ _
    rw [angW_binCode hlt]
    exact clip_err P m _ _

/-- **`RzSynthesis` with its two constants named**: the body of `RzSynthesis` for a given constant
`c` and exponent `e` (`RzSynthesis ↔ ∃ c e, RzSynthesisWith c e`, by definition). -/
def RzSynthesisWith (c : ℝ) (e : ℕ) : Prop :=
  ∀ (β η : ℝ), 0 < η → η ≤ 1 →
    ∃ (V : Circ Unit) (γ : ℝ), V.WF ∧
      (V.nonClifford : ℝ) ≤ c * (Real.logb 2 (1 / η) + 1) ^ e ∧
      ‖V.eval - Complex.exp ((γ : ℂ) * Complex.I) • Gate.onWire () (rzMat β)‖ ≤ η

theorem rzSynthesis_iff_with : RzSynthesis ↔ ∃ (c : ℝ) (e : ℕ), RzSynthesisWith c e := Iff.rfl

/-- Auxiliary specification `rzSynthesisWith_of_rzSynthWith`. -/
theorem rzSynthesisWith_of_rzSynthWith {c : ℝ} {e : ℕ} (h : Elem.RzSynthWith c e) :
    RzSynthesisWith c e := by
  intro β η hη hη1
  obtain ⟨V, γ, hlen, herr⟩ := h β η hη hη1
  refine ⟨V.map ogGate, γ, wf_map_ogGate V, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast nonClifford_map_ogGate V) hlen
  · rw [eval_map_ogGate, onWire_rzMat]
    have hE : (Elem.owEval V).submatrix unitZ unitZ -
        Complex.exp ((γ : ℂ) * Complex.I) • (Elem.rz β).submatrix unitZ unitZ =
        (Elem.owEval V - Complex.exp ((γ : ℂ) * Complex.I) • Elem.rz β).submatrix unitZ unitZ := by
      ext x y; simp
    rw [hE]
    exact (Elem.norm_submatrix_le _ unitZ.injective unitZ.injective).trans herr

/-- Auxiliary specification `rzSynthesisWith_four_of_published`. -/
theorem rzSynthesisWith_four_of_published (hD : Cited.DawsonNielsen_Sec3)
    (hB : Cited.Boykin_Sec3) : ∃ c : ℝ, 0 ≤ c ∧ RzSynthesisWith c 4 := by
  obtain ⟨c, hc, h⟩ := Cited.rzSynthWith_four_of_published' hD hB
  exact ⟨c, hc, rzSynthesisWith_of_rzSynthWith h⟩

/-- **`RzSynthesis` (gate model of Appendix F) from the published statements** [vmw, Theorem 4.3]
and [boykin, Sec. 3]: `Cited.rzSynth_of_published` and `rzSynthesis_of_rzSynth`. -/
theorem rzSynthesis_of_published (hV : Cited.VMW_Theorem_4_3) (hB : Cited.Boykin_Sec3) :
    RzSynthesis :=
  rzSynthesis_of_rzSynth (Cited.rzSynth_of_published hV hB)

/-- **`RzSynthesis` from [sk, Sec. 3] and [boykin, Sec. 3]**, with exponent `4`
(`rzSynthesisWith_four_of_published`). -/
theorem rzSynthesis_of_published_four (hD : Cited.DawsonNielsen_Sec3) (hB : Cited.Boykin_Sec3) :
    RzSynthesis := by
  obtain ⟨c, -, h⟩ := rzSynthesisWith_four_of_published hD hB
  exact rzSynthesis_iff_with.2 ⟨c, 4, h⟩

/-- **`FlagRotCircuits` (hypothesis of Theorem F.1) from `RzSynthesis` alone**:
`flagRotCircuits_of_primitives` with `FlagAngleArith` at `c = 4·10⁹`, `e = 6`
(`flagAngleArithWith_4e9_6`). -/
theorem flagRotCircuits_of_rzSynthesis (hR : RzSynthesis) : FlagRotCircuits :=
  flagRotCircuits_of_primitives
    (flagAngleArith_iff_with.2 ⟨4000000000, 6, flagAngleArithWith_4e9_6⟩) hR

/-- **`FlagRotCircuits` from the published statements** [vmw, Theorem 4.3] and
[boykin, Sec. 3]. -/
theorem flagRotCircuits_of_published (hV : Cited.VMW_Theorem_4_3) (hB : Cited.Boykin_Sec3) :
    FlagRotCircuits :=
  flagRotCircuits_of_rzSynthesis (rzSynthesis_of_published hV hB)

/-- **The three primitives of Theorem F.1 with their constants**, from [sk, Sec. 3] and
[boykin, Sec. 3]: multiply–accumulate at `c = 1000`, `e = 2`; angle arithmetic at `c = 4·10⁹`,
`e = 6`; rotation synthesis with exponent `4`. -/
theorem primitives_explicit_of_published (hD : Cited.DawsonNielsen_Sec3)
    (hB : Cited.Boykin_Sec3) :
    MulAddCircuitsWith 1000 2 ∧ FlagAngleArithWith 4000000000 6 ∧
      ∃ c : ℝ, 0 ≤ c ∧ RzSynthesisWith c 4 :=
  ⟨mulAddCircuitsWith_1000_2, flagAngleArithWith_4e9_6, rzSynthesisWith_four_of_published hD hB⟩

end FlagRotProof

end Sec6

end LinearQuerySynthesis
