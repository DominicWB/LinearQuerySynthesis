import LinearQuerySynthesis.CircuitSynthesis

/-!
# Equal-register synthesis: designated data and work registers

* `oracle_synthesis_circuit_reg`, `oracle_synthesis_circuit_disc_reg`: the two logical endpoints of
  the equal-register construction for every given bijection `e₀` of the register basis with data × work and every given
  work basis state `w₁` (Appendix A: "work registers, initially in |0⟩"), same query counts and errors;
  the package statements are the `..._of_reg` corollaries. No particular qubit-wise `e₀` is named.
-/

/-!
`oracle_synthesis_circuit` and `oracle_synthesis_circuit_disc` assert the existence of SOME
bijection `e_R` of the register basis with `data × work` and SOME work basis state `w₀`. Here the
splitting and the initial work state are GIVEN: for EVERY bijection `e₀` of the register basis with
`Fin 2^n × Fin 2^(width - n)` (in particular every splitting of the register qubits into `n`
designated data qubits and the work qubits) and EVERY work basis state `w₁` (in particular the
all-zero state `|0⟩_W`) there is a circuit with the same query count and the same error.

The circuit is the old one conjugated by one fixed basis permutation gate (no query):
`RegPerm.conjCirc`.

* **`oracle_synthesis_circuit_reg`**, **`oracle_synthesis_circuit_disc_reg`**: the two endpoints
  for a given `e₀`, `w₁`.
* `oracle_synthesis_circuit_of_reg`, `oracle_synthesis_circuit_disc_of_reg`: the two existing
  statements, derived from the new ones (a bijection exists by counting, `n ≤ K₁`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix SLC

namespace RegPerm

variable {S T D W : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [Fintype D]
  [DecidableEq D] [Fintype W] [DecidableEq W]

/-- **The basis permutation matrix** of `π`: `(pm π) s t = 1` iff `π s = t`. -/
def pm (π : S ≃ S) : Matrix S S ℂ := (1 : Matrix S S ℂ).submatrix π (Equiv.refl S)

omit [Fintype T] [DecidableEq T] in
theorem pm_mul (π : S ≃ S) (X : Matrix S T ℂ) : pm π * X = X.submatrix π id := by
  unfold pm
  rw [Matrix.one_submatrix_mul]
  rfl

omit [Fintype S] in
theorem pm_conjTranspose (π : S ≃ S) :
    (pm π)ᴴ = (1 : Matrix S S ℂ).submatrix (Equiv.refl S) π := by
  unfold pm
  rw [conjTranspose_submatrix, conjTranspose_one]

omit [Fintype T] [DecidableEq T] in
theorem mul_pm_conjTranspose (π : S ≃ S) (X : Matrix T S ℂ) :
    X * (pm π)ᴴ = X.submatrix id π := by
  rw [pm_conjTranspose, Matrix.mul_submatrix_one]
  rfl

theorem pm_mul_conj (π : S ≃ S) : pm π * (pm π)ᴴ = 1 := by
  rw [pm_mul, pm_conjTranspose, submatrix_submatrix]
  exact Matrix.submatrix_one_equiv π

theorem pm_conj_mul (π : S ≃ S) : (pm π)ᴴ * pm π = 1 := by
  rw [pm_conjTranspose]
  unfold pm
  rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]
  exact Matrix.submatrix_one_equiv (Equiv.refl S)

theorem pm_mem (π : S ≃ S) : pm π ∈ unitaryGroup S ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact pm_mul_conj π

theorem pm_conj_mem (π : S ≃ S) : (pm π)ᴴ ∈ unitaryGroup S ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact pm_conj_mul π

theorem norm_pm_le (π : S ≃ S) : ‖pm π‖ ≤ 1 :=
  (Channels.isIsometry_toOp_of_conjTranspose_mul_self (pm_conj_mul π)).norm_le_one

/-- A row permutation does not increase the operator norm of a difference. -/
theorem norm_pm_sub_le (π : S ≃ S) (A B : Matrix S T ℂ) : ‖pm π * A - pm π * B‖ ≤ ‖A - B‖ := by
  rw [← Matrix.mul_sub]
  calc ‖pm π * (A - B)‖ ≤ ‖pm π‖ * ‖A - B‖ := norm_mul_le' _ _
    _ ≤ 1 * ‖A - B‖ := mul_le_mul_of_nonneg_right (norm_pm_le π) (norm_nonneg _)
    _ = ‖A - B‖ := one_mul _

/-- Conjugation by a basis permutation has diamond-norm bound `1`. -/
theorem diamond_pm (π : S ≃ S) : Channels.DiamondNormLE (Channels.conjMap (pm π)) 1 :=
  fun R _ _ M => by
    rw [Channels.ampliation_conjMap_ci1]
    have h1 : ‖Channels.toOp (pm π ⊗ₖ (1 : Matrix R R ℂ))‖ ≤ 1 :=
      (Channels.norm_toOp_kronecker_one_le (R := R) (pm π)).trans (norm_pm_le π)
    have h2 : ‖Channels.toOp (pm π ⊗ₖ (1 : Matrix R R ℂ))ᴴ‖ ≤ 1 := by
      rw [Channels.norm_toOp_conjTranspose_ci1]
      exact h1
    calc _ ≤ 1 * Channels.traceNorm M * 1 := Channels.traceNorm_mul_mul_le_of_le M h1 h2
      _ = _ := by ring

omit [DecidableEq T] in
theorem conjMap_pm_mul (π : S ≃ S) (Y : Matrix S T ℂ) :
    Channels.conjMap (pm π * Y) = Channels.conjMap (pm π) ∘ₗ Channels.conjMap Y := by
  refine LinearMap.ext fun ρ => ?_
  show pm π * Y * ρ * (pm π * Y)ᴴ = pm π * (Y * ρ * Yᴴ) * (pm π)ᴴ
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A row permutation of both isometries keeps a diamond-norm bound on the difference of their
channels. -/
theorem diamond_pm_mul (π : S ≃ S) (A B : Matrix S T ℂ) {ε : ℝ}
    (h : Channels.DiamondNormLE (Channels.conjMap A - Channels.conjMap B) ε) :
    Channels.DiamondNormLE (Channels.conjMap (pm π * A) - Channels.conjMap (pm π * B)) ε := by
  rw [conjMap_pm_mul, conjMap_pm_mul, ← LinearMap.comp_sub]
  have := (diamond_pm π).comp zero_le_one h
  rwa [one_mul] at this

/-- The exchange of two work basis states, on `data × work`. -/
def sw (w w' : W) : D × W ≃ D × W := Equiv.prodCongr (Equiv.refl D) (Equiv.swap w w')

/-- The data embedding with work state `w₁` is the one with `w₀`, permuted. -/
theorem basisEmb_sw (w₀ w₁ : W) :
    (basisEmb fun u : D => (u, w₁)) = pm (sw w₁ w₀) * basisEmb fun u : D => (u, w₀) := by
  rw [pm_mul]
  ext y x
  obtain ⟨d, w⟩ := y
  simp only [basisEmb, Matrix.of_apply, submatrix_apply, id]
  refine if_congr ?_ rfl rfl
  simp only [sw, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Prod.mk.injEq]
  refine and_congr Iff.rfl ?_
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

omit [DecidableEq T] in
/-- A permutation of the work basis is invisible after discarding the workspace. -/
theorem discard_pm_mul (w w' : W) (V : Matrix (D × W) T ℂ) :
    Channels.discardChannel (pm (sw (D := D) w w') * V) = Channels.discardChannel V := by
  refine LinearMap.ext fun ρ => ?_
  rw [pm_mul]
  show Channels.partialTraceRight
      (V.submatrix (sw w w') id * ρ * (V.submatrix (sw w w') id)ᴴ) =
    Channels.partialTraceRight (V * ρ * Vᴴ)
  have h : V.submatrix (sw w w') id * ρ * (V.submatrix (sw w w') id)ᴴ =
      (V * ρ * Vᴴ).submatrix (sw w w') (sw w w') := by
    ext a b
    rfl
  rw [h]
  ext x x'
  show ∑ v, (V * ρ * Vᴴ) (x, Equiv.swap w w' v) (x', Equiv.swap w w' v) =
    ∑ v, (V * ρ * Vᴴ) (x, v) (x', v)
  exact Equiv.sum_comp (Equiv.swap w w') fun v => (V * ρ * Vᴴ) (x, v) (x', v)

/-- **The register permutation** taking the splitting `e₀` with work state `w₁` to the splitting
`e_R` with work state `w₀`. -/
def regPerm (eR e₀ : S ≃ D × W) (w₀ w₁ : W) : S ≃ S := e₀.trans ((sw w₁ w₀).trans eR.symm)

/-- **Conjugating by the register permutation moves the splitting and the work state**: the
conjugated matrix, read in the splitting `e₀` on the data with work state `w₁`, is the original
one, read in `e_R` with `w₀`, up to a row permutation of the work basis. -/
theorem conj_reg (E : Matrix S S ℂ) (eR e₀ : S ≃ D × W) (w₀ w₁ : W) :
    (pm (regPerm eR e₀ w₀ w₁) * E * (pm (regPerm eR e₀ w₀ w₁))ᴴ).submatrix e₀.symm e₀.symm *
        (basisEmb fun u : D => (u, w₁)) =
      pm (sw w₁ w₀) * (E.submatrix eR.symm eR.symm * basisEmb fun u : D => (u, w₀)) := by
  have h1 : (pm (regPerm eR e₀ w₀ w₁) * E * (pm (regPerm eR e₀ w₀ w₁))ᴴ).submatrix
      e₀.symm e₀.symm =
      pm (sw w₁ w₀) * E.submatrix eR.symm eR.symm * (pm (sw (D := D) w₁ w₀))ᴴ := by
    rw [pm_mul, mul_pm_conjTranspose, pm_mul, mul_pm_conjTranspose]
    ext a b
    simp [regPerm]
  rw [h1, basisEmb_sw w₀ w₁]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (pm (sw (D := D) w₁ w₀))ᴴ, pm_conj_mul, Matrix.one_mul]

theorem basisEmb_sw_mul (w₀ w₁ : W) (U : Matrix D D ℂ) :
    (basisEmb fun u : D => (u, w₁)) * U = pm (sw w₁ w₀) * ((basisEmb fun u : D => (u, w₀)) * U) := by
  rw [basisEmb_sw w₀ w₁, Matrix.mul_assoc]

section Circ

variable {A R : Type*} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]

/-- **The circuit conjugated by a basis permutation gate** (two fixed gates, no query). -/
def conjCirc (π : (A × ZMod 2) × R ≃ (A × ZMod 2) × R) (C : OCirc A R) : OCirc A R :=
  .seq (.gate (pm π)ᴴ) (.seq C (.gate (pm π)))

theorem eval_conjCirc (π : (A × ZMod 2) × R ≃ (A × ZMod 2) × R) (C : OCirc A R)
    (f : A → ZMod 2) : (conjCirc π C).eval f = pm π * C.eval f * (pm π)ᴴ := rfl

omit [Fintype A] [Fintype R] in
theorem queries_conjCirc (π : (A × ZMod 2) × R ≃ (A × ZMod 2) × R) (C : OCirc A R) :
    (conjCirc π C).queries = C.queries := by
  simp [conjCirc]

theorem isUnitary_conjCirc (π : (A × ZMod 2) × R ≃ (A × ZMod 2) × R) {C : OCirc A R}
    (hC : C.IsUnitary) : (conjCirc π C).IsUnitary :=
  ⟨pm_conj_mem π, hC, pm_mem π⟩

end Circ

omit [DecidableEq S] in
/-- A set with `2^n 2^m` elements is in bijection with `Fin 2^n × Fin 2^m`. -/
theorem exists_split {n m : ℕ} (hc : Fintype.card S = 2 ^ n * 2 ^ m) :
    Nonempty (S ≃ Fin (2 ^ n) × Fin (2 ^ m)) :=
  ⟨Fintype.equivOfCardEq (by simp [hc])⟩

end RegPerm

open RegPerm

/-- **Equal-register synthesis with its oracle as one Boolean circuit, clean workspace, for a designated data
register and work state.** For EVERY splitting `e₀` of the register basis into data and work and
EVERY work basis state `w₁` (in particular the all-zero state): one quantum circuit `C` with at
most `3(4680 n + 106)` queries such that, with every query answered by running the Boolean circuit
`Prm.bitCirc U_in`, `C` maps `ψ ⊗ |w₁⟩` to `(U ψ) ⊗ |w₁⟩` within `2^{-p}` in operator norm, and its
joint channel is within diamond norm `2^{-p}` of `ρ ↦ (U ρ U†) ⊗ |w₁⟩⟨w₁|`. -/
theorem oracle_synthesis_circuit_reg (n p : ℕ)
    (e₀ : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
      Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
    (w₁ : Fin (2 ^ (Prm.widthX n p + 3 - n))) :
    ∃ C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix e₀.symm e₀.symm *
              basisEmb (fun u => (u, w₁)) -
            basisEmb (fun u => (u, w₁)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix e₀.symm e₀.symm *
              basisEmb fun u => (u, w₁)) -
            Channels.conjMap (basisEmb (fun u => (u, w₁)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit n p
  refine ⟨conjCirc (regPerm eR e₀ w₀ w₁) C, isUnitary_conjCirc _ hCU,
    by rw [queries_conjCirc]; exact hCq, hW, fun U Uin hU => ?_⟩
  obtain ⟨hb, hn, hd⟩ := hC U Uin hU
  refine ⟨hb, ?_, ?_⟩
  · rw [eval_conjCirc, conj_reg, basisEmb_sw_mul w₀ w₁]
    exact (norm_pm_sub_le _ _ _).trans hn
  · rw [eval_conjCirc, conj_reg, basisEmb_sw_mul w₀ w₁]
    exact diamond_pm_mul _ _ _ hd

/-- **Equal-register synthesis with its oracle as one Boolean circuit, discarded workspace, for a designated
data register and work state.** For EVERY splitting `e₀` of the register basis into data and work
and EVERY work basis state `w₁` (in particular the all-zero state): one quantum circuit with at
most `4680 n + 106` queries such that, with every query answered by running the Boolean circuit
`Prm.bitCirc U_in`, its channel on the data register (work started in `|w₁⟩` and discarded) is
within diamond norm `2^{-p}` of `ρ ↦ U ρ U†`. -/
theorem oracle_synthesis_circuit_disc_reg (n p : ℕ)
    (e₀ : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
      Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
    (w₁ : Fin (2 ^ (Prm.widthX n p + 1 - n))) :
    ∃ C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit,
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix e₀.symm e₀.symm *
            basisEmb fun u => (u, w₁))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit_disc n p
  refine ⟨conjCirc (regPerm eR e₀ w₀ w₁) C, isUnitary_conjCirc _ hCU,
    by rw [queries_conjCirc]; exact hCq, hW, fun U Uin hU => ?_⟩
  obtain ⟨hb, hd⟩ := hC U Uin hU
  refine ⟨hb, ?_⟩
  rw [eval_conjCirc, conj_reg]
  unfold Channels.HasDiscardedWorkspaceError at hd ⊢
  rw [discard_pm_mul]
  exact hd

/-- The number of data qubits is at most the number of address bits. -/
theorem n_le_widthX (n p : ℕ) : n ≤ Prm.widthX n p := by
  have h := Prm.ok n p
  have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) h.hK'
  have hnK : n ≤ Prm.K₁ n p := (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  show n ≤ Prm.K₁ n p + (Prm.K₂ n p + Prm.Kx n p) + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p)
  omega

/-- **The existing clean endpoint follows from the designated one** (`oracle_synthesis_circuit`,
re-derived: a splitting exists by counting). -/
theorem oracle_synthesis_circuit_of_reg (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  have hn := n_le_widthX n p
  obtain ⟨e₀⟩ := exists_split (n := n) (m := Prm.widthX n p + 3 - n)
    (S := ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool)) (by
      rw [← pow_add, show n + (Prm.widthX n p + 3 - n) = Prm.widthX n p + 3 by omega]
      simp [ZMod.card]
      ring)
  obtain ⟨C, hC⟩ := oracle_synthesis_circuit_reg n p e₀ ⟨0, Nat.two_pow_pos _⟩
  exact ⟨_, e₀, C, hC⟩

/-- **The existing discarded-workspace endpoint follows from the designated one**
(`oracle_synthesis_circuit_disc`, re-derived). -/
theorem oracle_synthesis_circuit_disc_of_reg (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  have hn := n_le_widthX n p
  obtain ⟨e₀⟩ := exists_split (n := n) (m := Prm.widthX n p + 1 - n)
    (S := ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit) (by
      rw [← pow_add, show n + (Prm.widthX n p + 1 - n) = Prm.widthX n p + 1 by omega]
      simp [ZMod.card]
      ring)
  obtain ⟨C, hC⟩ := oracle_synthesis_circuit_disc_reg n p e₀ ⟨0, Nat.two_pow_pos _⟩
  exact ⟨_, e₀, C, hC⟩

end LinearQuerySynthesis
