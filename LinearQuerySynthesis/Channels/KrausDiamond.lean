import LinearQuerySynthesis.Channels.Diamond2

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
noncomputable section
namespace LinearQuerySynthesis.Channels
open Matrix
variable {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] [DecidableEq X] [DecidableEq Y]

private theorem norm_trace_le_traceNorm {Z : Type*} [Fintype Z] [DecidableEq Z]
    (M : Matrix Z Z ℂ) : ‖M.trace‖ ≤ traceNorm M := by
  have h : ‖toOp (1 : Matrix Z Z ℂ)‖ ≤ 1 := by
    rw [toOp_one]
    exact ContinuousLinearMap.norm_id_le
  simpa using (norm_trace_mul_le (1 : Matrix Z Z ℂ) M).trans
    (mul_le_mul_of_nonneg_right h (traceNorm_nonneg M))

/-- The trace norm of a positive matrix is its real trace. -/
theorem traceNorm_of_posSemidef (P : Matrix X X ℂ) (hp : P.PosSemidef) :
    traceNorm P = P.trace.re := by
  have h := MiscDefs.sum_sqrt_eigenvalues_le_of_forall P hp hp
    (MiscDefs.PosSemidef.norm_dotProduct_mulVec_le hp)
  refine le_antisymm (h.trans_eq (Real.mul_self_sqrt (Complex.nonneg_iff.mp hp.trace_nonneg).1)) ?_
  exact (Complex.re_le_norm _).trans (norm_trace_le_traceNorm _)

/-- A positive trace-one test input attains at least the absolute trace of its output. -/
private theorem lower_of_state (F : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    (P : Matrix X X ℂ) (hp : P.PosSemidef) (htr : P.trace=1) :
    ENNReal.ofReal ‖(F P).trace‖ ≤ diamondNorm F := by
  let ex := Equiv.prodUnique X (Fin 1)
  let ey := Equiv.prodUnique Y (Fin 1)
  let M := P.submatrix ex ex
  have hp' : traceNorm P = 1 := by
    simp [traceNorm_of_posSemidef P hp,htr]
  have hin : M.submatrix ex.symm ex.symm = P := by ext i j; rfl
  have hn : traceNorm M = 1 := by
    apply le_antisymm
    · exact (traceNorm_submatrix_le P ex ex).trans hp'.le
    · rw [← hp', ← hin]
      exact traceNorm_submatrix_le M ex.symm ex.symm
  have hm : M ≠ 0 := by
    intro hz
    have hpz : P=0 := by rw [← hin, hz]; rfl
    simp [hpz] at htr
  have hout : (ampliation F (Fin 1) M).submatrix ey.symm ey.symm = F P := by ext i j; rfl
  have ht : ‖(F P).trace‖ ≤ traceNorm (ampliation F (Fin 1) M) := by
    refine (norm_trace_le_traceNorm _).trans ?_
    rw [← hout]
    exact traceNorm_submatrix_le _ ey.symm ey.symm
  have b : ENNReal.ofReal (traceNorm (ampliation F (Fin 1) M) / traceNorm M) ≤ diamondNorm F := by
    exact le_iSup_of_le 1 (le_iSup_of_le M (le_iSup_of_le hm le_rfl))
  rw [hn,div_one] at b
  exact (ENNReal.ofReal_le_ofReal ht).trans b

/-- For a finite family, the full diamond norm of its completely positive map equals
the spectral norm of its Kraus Gram operator. This includes empty finite spaces. -/
theorem diamondNorm_krausMap (K : A → Matrix Y X ℂ) :
    diamondNorm (krausMap K) = ENNReal.ofReal ‖toOp (∑ a, (K a)ᴴ * K a)‖ := by
  classical
  let G := ∑ a, (K a)ᴴ * K a
  have hG : G.PosSemidef := by
    dsimp only [G]
    rw [← stackedKraus_conjTranspose_mul]
    exact posSemidef_conjTranspose_mul_self _
  have upper := diamondNorm_le_ofReal (norm_nonneg _) (diamondNormLE_krausMap K)
  refine le_antisymm upper ?_
  have finite : diamondNorm (krausMap K) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal finite)
  change ‖G‖ ≤ _
  have hg : ‖G‖ = ‖(RCLike.ofReal ∘ hG.1.eigenvalues : X → ℂ)‖ := by
    conv_lhs => rw [hG.1.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rw [hg]
  refine (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).2 fun i => ?_
  let U := (hG.1.eigenvectorUnitary : Matrix X X ℂ)
  let D := Matrix.single i i (1 : ℂ)
  let P := U * D * Uᴴ
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hd : D * Dᴴ = D := by simp [D]
  have hp : P.PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose (U*D)
    rwa [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U D Dᴴ, hd] at h
  have htr : P.trace=1 := by
    change (U*D*Uᴴ).trace=1
    rw [trace_mul_cycle,hU,one_mul]
    exact trace_single_eq_same i 1
  have eig : Uᴴ * G * U = diagonal (fun j => (hG.1.eigenvalues j : ℂ)) := by
    have h := hG.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  have val : (krausMap K P).trace = (hG.1.eigenvalues i : ℂ) := by
    calc
      _ = (G * P).trace := by
        simp only [krausMap,LinearMap.sum_apply,G,Finset.sum_mul,trace_sum]
        exact Finset.sum_congr rfl fun a _ => trace_mul_cycle _ _ _
      _ = ((Uᴴ * G * U) * D).trace := by
        change (G * (U * D * Uᴴ)).trace = _
        rw [← Matrix.mul_assoc, trace_mul_comm (G * (U * D))]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [eig,trace_mul_comm]; simp [D,trace_single_mul]
  have lo := lower_of_state (krausMap K) P hp htr
  rw [val] at lo
  have hb := ENNReal.toReal_mono finite lo
  simpa [Function.comp_apply, ENNReal.toReal_ofReal (norm_nonneg _)] using hb
end LinearQuerySynthesis.Channels
