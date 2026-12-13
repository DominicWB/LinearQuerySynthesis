import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Elem.MainE

/-! # Input promise: `Elem.MainE` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section Params

variable (n p : ℕ)

end Params

section Counts

variable (n p : ℕ)

end Counts

section Conv

variable {W : Type*} [DecidableEq W] [Fintype W] {K : ℕ} {T : Type*} [Fintype T] [DecidableEq T]

variable [Inhabited T]

end Conv

/--
 **Equal-register synthesis in elementary gates** (queries and accuracy). For every `n`, `p` and rotation
words `wd` within `η` there is one elementary circuit `ops` (gates `H`, `T`, `T†`, `CNOT` and
Boolean queries) on the wires `CW Wr K A`, an injection `cl` of the data into its clean basis
states, and a map `F` from supplied matrices to Boolean functions of the query address, such that
the circuit makes `26 J + 106 ≤ 4680 n + 106` queries and, for every unitary `U` on `n` qubits and
every `U'` satisfying the whole-matrix operator-norm bound `‖U' - U‖ ≤ Prm.tolW n p` (for any complex matrix `U'`), its block on the data codes with
the oracle `F U'` is within `2^{-(p+1)}/8 + εE n p η` of `U`. The circuit does not depend on `U`.
-/
theorem thm11_elementary_w (n p : ℕ) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr A : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (_ : Fintype A) (_ : DecidableEq A)
      (K : ℕ) (ops : List (EOp Unit 1 (CW Wr K A))) (cl : Fin (2 ^ n) → St (CW Wr K A))
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → (Fin K → ZMod 2) × (St A × St Wr) → ZMod 2),
      Function.Injective cl ∧ EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr K A) ≤ widthE n p ∧ EOps.gates ops ≤ gatesE n p Lw ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        ‖(Matrix.of fun u' u => EOps.eval (qWord (F U')) ops (cl u') (cl u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  obtain ⟨V, R, RW, WR, WP, iV, jV, nV, eV, iR, jR, nR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀,
    a₀, c, wdT, NE, ci, e, hcard, -, hcU, -, hcq, hcb, -, -, hce, hnR, hnP, hg⟩ :=
    levelSpecE_top_w n p hwd hwL
  have hcE : Enum.card V = 2 ^ n := by rw [enum_card_eq, hcard]
  set eqN : Fin (2 ^ n) ≃ V := (Enum.equiv.trans (finCongr hcE)).symm with heqN
  set port : Fin (2 ^ n) → R := fun u => idxEq.symm (Sum.inl (eqN u), rw₀) with hport
  have hportI : Function.Injective port := fun u u' h => by
    have := idxEq.symm.injective h
    simp only [Prod.mk.injEq, Sum.inl.injEq, and_true] at this
    exact eqN.injective this
  set E' := ((NE.addClean WP).E.clean : Enc R (CW (WR ⊕ WP) ((ppT n p).K₁ + (ppT n p).KW)
    (Fin (Prm.J n + 1) × Fin 8))) with hE'
  set g : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → St (Fin (Prm.J n + 1) × Fin 8) × St (WR ⊕ WP) →
      Fin ((ppT n p).K₁ + (ppT n p).KW) → ZMod 2 :=
    fun U' ax => wdT (U'.submatrix eqN.symm eqN.symm) (tagOf ax.1) ((NE.addClean WP).E.dec ax.2)
    with hg
  refine ⟨WR ⊕ WP, Fin (Prm.J n + 1) × Fin 8, inferInstance, inferInstance, inferInstance,
    inferInstance,
    (ppT n p).K₁ + (ppT n p).KW, ecompile convT e,
    fun u => E'.enc (port u), fun U' => wordFn (g U'),
    fun u u' h => hportI (E'.enc_injective h), ?_, (Prm.ok n p).hJ, ?_, ?_, fun U U' hU' => ?_⟩
  · rw [looks_ecompile, hce.looks_eq, hcq]
  · simp only [CW, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    unfold widthE
    omega
  · have h := gates_ecompile_le (conv := convT (W := WR ⊕ WP)
      (K := (ppT n p).K₁ + (ppT n p).KW) (T := Fin (Prm.J n + 1) × Fin 8)) (c := 1)
      (fun t => by simp [convT]) e
    rw [hce.looks_eq, hcq] at h
    unfold gatesE
    omega
  have hI := ecompile_impl hce hcU (conv := convT (W := WR ⊕ WP)
    (K := (ppT n p).K₁ + (ppT n p).KW)) (fun t => convT_spec t)
    (g U') (wdT (U'.submatrix eqN.symm eqN.symm)) (fun t y => by
      show wdT _ (tagOf (oneHot t)) ((NE.addClean WP).E.dec ((NE.addClean WP).E.enc y)) = _
      rw [tagOf_oneHot, (NE.addClean WP).E.dec_enc])
  have hb1 := block_of_impl hI port hportI
  set UV : Matrix V V ℂ := (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix eqN.symm eqN.symm
  have hUV : UV ∈ unitaryGroup V ℂ := WCirc.submatrix_equiv_mem_unitaryGroup U.2 eqN.symm
  have hUe : ‖U'.submatrix eqN.symm eqN.symm - UV‖ ≤ Prm.tolW n p := by
    have e1 : U'.submatrix eqN.symm eqN.symm - UV =
        (U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix eqN.symm eqN.symm := by
      ext a b; simp [UV]
    rw [e1]
    exact (norm_submatrix_le _ eqN.symm.injective eqN.symm.injective).trans hU'
  have hb2 := hcb UV hUV _ hUe
  have e2 : (Matrix.of fun u' u =>
      c.evalW (wdT (U'.submatrix eqN.symm eqN.symm)) (port u') (port u)) -
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      ((Matrix.of fun a a' => c.evalW (wdT (U'.submatrix eqN.symm eqN.symm))
        (idxEq.symm (Sum.inl a, rw₀)) (idxEq.symm (Sum.inl a', rw₀))) - UV).submatrix eqN eqN := by
    ext u' u; simp [UV, port]
  have hb3 : ‖(Matrix.of fun u' u =>
      c.evalW (wdT (U'.submatrix eqN.symm eqN.symm)) (port u') (port u)) -
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ (p + 1) / 8 := by
    rw [e2]; exact (norm_submatrix_le _ eqN.injective eqN.injective).trans hb2
  calc ‖(Matrix.of fun u' u => EOps.eval (qWord (wordFn (g U'))) (ecompile convT e)
        (E'.enc (port u')) (E'.enc (port u))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖
      ≤ ‖(Matrix.of fun u' u => EOps.eval (qWord (wordFn (g U'))) (ecompile convT e)
          (E'.enc (port u')) (E'.enc (port u))) - Matrix.of fun u' u =>
            c.evalW (wdT (U'.submatrix eqN.symm eqN.symm)) (port u') (port u)‖ +
        ‖(Matrix.of fun u' u => c.evalW (wdT (U'.submatrix eqN.symm eqN.symm)) (port u')
          (port u)) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ εE n p η + (1 / 2 : ℝ) ^ (p + 1) / 8 := add_le_add hb1 hb3
    _ = (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := add_comm _ _

section ErrBound

variable (n p : ℕ)

end ErrBound

end Elem

end LinearQuerySynthesis
