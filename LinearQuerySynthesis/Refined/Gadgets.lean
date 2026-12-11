/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Amplification
import LinearQuerySynthesis.Assembly
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The rotation and amplification gadgets of the shorter-register circuit (Appendix H.4)

The shorter-register circuit specifies each coherent rotation `D = cI - isP` (`P = σ_y`, `σ_z`, or
`P = I` for a scalar phase) by two signed dyadic coefficients `ĉ = a/2^r`, `ŝ = b/2^r` with
`|a|, |b| ≤ 2^r`, instead of an angle.

* `oaaRound_mul_port` (**Eq. (H.28)**): for a unitary `V` and an isometry `J₀`, one amplification
  round `W = -V(I - 2P₀)V†(I - 2P₀)V` satisfies `W J₀ = V J₀ (I - 4F†F) + 2 J₀ F`, `F = J₀† V J₀`.
* `oaaRound_clean_error_le`: for a unitary `D`, `‖W J₀ - J₀ D‖ ≤ 8 ‖F - D/2‖`;
  `clean_error_adjoint`: the inverse has the same clean-input error against `D†`.
* The gadget `coefV r Q a b P` on the uniform register (a branch bit and an `r`-bit integer), a
  failure bit and the target: prepare the uniform register (`Q`), apply the sign of `ĉ` in branch
  zero and `-iP` times the sign of `ŝ` in branch one (`selM`), flip the failure bit when the integer
  reaches the branch's threshold `|a|` or `|b|` (`flipM`), and undo the preparation.
  **`coefV_block`** (Eq. (H.27)): its zero-to-zero block is `F = (ĉ I - i ŝ P)/2`, including the
  endpoint magnitude `2^r`. `coefV_mem_unitaryGroup`: it is unitary.
* **`coefRot_clean_error`**: if `|ĉ - c|, |ŝ - s| ≤ 2^{-r}`, `c² + s² = 1` and `P` is a Hermitian
  unitary, one amplification round has clean-input error at most `8·2^{-r}` against `D`.
* `exists_uniformPrep`: a unitary with uniform zero column exists (the relabelled discrete Fourier
  transform), so the preparation hypothesis is satisfiable.
* `ctrl_clean_error`: selecting the gadget by a classical record, or controlling it by a bit with the
  identity on the inactive branch, keeps the largest error of its members on every coherent
  superposition of records.
* `clean_error_mul`: clean-input errors of contractions add; `prep_telescope`: a reference
  prepared with clean-input error `γ` and returned exactly by the circuit on the ideal reference
  costs `2γ` in all, however many operations use it.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace Gadget

open Matrix

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]

/-! ### One amplification round on a clean port -/

/-- **Eq. (H.28).** For a unitary `V` and an isometry `J₀`, one amplification round
`W = -V(I - 2P₀)V†(I - 2P₀)V`, `P₀ = J₀J₀†`, satisfies `W J₀ = V J₀ (I - 4F†F) + 2 J₀ F` with
`F = J₀† V J₀`. -/
theorem oaaRound_mul_port {V : Matrix X X ℂ} (hV : V ∈ unitaryGroup X ℂ) {J : Matrix X A ℂ}
    (hJ : Jᴴ * J = 1) :
    oaaRound V J J * J =
      V * J * (1 - (4 : ℂ) • ((Jᴴ * V * J)ᴴ * (Jᴴ * V * J))) + (2 : ℂ) • (J * (Jᴴ * V * J)) := by
  have hVV : Vᴴ * V = 1 := by simpa [star_eq_conjTranspose] using hV.1
  have hVV' : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using hV.2
  have h1 : ∀ M : Matrix X A ℂ, Vᴴ * (V * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have h2 : ∀ M : Matrix X A ℂ, V * (Vᴴ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hVV', Matrix.one_mul]
  unfold oaaRound
  simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, conjTranspose_mul,
    conjTranspose_conjTranspose, h1, h2, hJ]
  module

/-- **The clean-input error of one round** (H.4): if `D` is unitary and `δ = ‖F - D/2‖`, then
`‖W J₀ - J₀ D‖ ≤ 8δ`. -/
theorem oaaRound_clean_error_le {V : Matrix X X ℂ} (hV : V ∈ unitaryGroup X ℂ) {J : Matrix X A ℂ}
    (hJ : Jᴴ * J = 1) {D : Matrix A A ℂ} (hD : D ∈ unitaryGroup A ℂ) :
    ‖oaaRound V J J * J - J * D‖ ≤ 8 * ‖Jᴴ * V * J - (1 / 2 : ℂ) • D‖ := by
  set F := Jᴴ * V * J with hF
  set δ := ‖F - (1 / 2 : ℂ) • D‖ with hδ
  have hDD : Dᴴ * D = 1 := by simpa [star_eq_conjTranspose] using hD.1
  have hJn : ‖J‖ ≤ 1 := norm_le_one_of_isometry hJ
  have hVn : ‖V‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hV
  have hFn : ‖F‖ ≤ 1 := by
    calc ‖F‖ ≤ ‖Jᴴ * V‖ * ‖J‖ := norm_mul_le' _ _
      _ ≤ ‖Jᴴ‖ * ‖V‖ * ‖J‖ := by gcongr; exact norm_mul_le' _ _
      _ ≤ 1 * 1 * 1 := by
          rw [norm_conjTranspose']
          gcongr
      _ = 1 := by ring
  have hhalf : ‖(1 / 2 : ℂ) • D‖ ≤ 1 / 2 := by
    rw [norm_smul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    have := norm_le_one_of_mem_unitaryGroup hD
    linarith
  have hδ0 : 0 ≤ δ := norm_nonneg _
  -- the leakage `I - 4F†F`
  have hstar : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hlk_eq : 1 - (4 : ℂ) • (Fᴴ * F) = (4 : ℂ) • (((1 / 2 : ℂ) • D)ᴴ *
      ((1 / 2 : ℂ) • D - F) + ((1 / 2 : ℂ) • D - F)ᴴ * F) := by
    simp only [conjTranspose_smul, conjTranspose_sub, hstar, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, hDD]
    module
  have hlk : ‖1 - (4 : ℂ) • (Fᴴ * F)‖ ≤ 6 * δ := by
    rw [hlk_eq, norm_smul]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]
    have hsub : ‖(1 / 2 : ℂ) • D - F‖ = δ := by rw [hδ, ← norm_neg, neg_sub]
    calc 4 * ‖((1 / 2 : ℂ) • D)ᴴ * ((1 / 2 : ℂ) • D - F) + ((1 / 2 : ℂ) • D - F)ᴴ * F‖
        ≤ 4 * (‖((1 / 2 : ℂ) • D)ᴴ‖ * ‖(1 / 2 : ℂ) • D - F‖ +
            ‖((1 / 2 : ℂ) • D - F)ᴴ‖ * ‖F‖) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _))
      _ ≤ 4 * (1 / 2 * δ + δ * 1) := by
          rw [norm_conjTranspose', norm_conjTranspose', hsub]
          gcongr
      _ = 6 * δ := by ring
  have hmain : oaaRound V J J * J - J * D =
      V * J * (1 - (4 : ℂ) • (Fᴴ * F)) + (2 : ℂ) • (J * (F - (1 / 2 : ℂ) • D)) := by
    rw [oaaRound_mul_port hV hJ, ← hF]
    simp only [Matrix.mul_sub, Matrix.mul_smul]
    module
  rw [hmain]
  have hVJ : ‖V * J‖ ≤ 1 := by
    rw [norm_unitary_mul hV]; exact hJn
  calc ‖V * J * (1 - (4 : ℂ) • (Fᴴ * F)) + (2 : ℂ) • (J * (F - (1 / 2 : ℂ) • D))‖
      ≤ ‖V * J‖ * ‖1 - (4 : ℂ) • (Fᴴ * F)‖ + ‖(2 : ℂ)‖ * (‖J‖ * δ) := by
        refine (norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) ?_)
        rw [norm_smul]
        gcongr
        exact norm_mul_le' _ _
    _ ≤ 1 * (6 * δ) + 2 * (1 * δ) := by
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2]
        gcongr
    _ = 8 * δ := by ring

/-- **The inverse.** For unitaries `W`, `D` the clean-input error of `W†` against `D†` equals that
of `W` against `D`. -/
theorem clean_error_adjoint {W : Matrix X X ℂ} (hW : W ∈ unitaryGroup X ℂ) (J : Matrix X A ℂ)
    {D : Matrix A A ℂ} (hD : D ∈ unitaryGroup A ℂ) :
    ‖Wᴴ * J - J * Dᴴ‖ = ‖W * J - J * D‖ := by
  have hWW : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using hW.1
  have hDD : D * Dᴴ = 1 := by simpa [star_eq_conjTranspose] using hD.2
  have e : Wᴴ * (J * D - W * J) * Dᴴ = Wᴴ * J - J * Dᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [show Wᴴ * (J * D) * Dᴴ = Wᴴ * J by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hDD, Matrix.mul_one]]
    rw [show Wᴴ * (W * J) * Dᴴ = J * Dᴴ by rw [← Matrix.mul_assoc Wᴴ W J, hWW, Matrix.one_mul]]
  have hWh : Wᴴ ∈ unitaryGroup X ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hW
  have hDh : Dᴴ ∈ unitaryGroup A ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hD
  rw [← e, norm_mul_unitary hDh, norm_unitary_mul hWh, ← norm_neg, neg_sub]

/-! ### Composing clean-input errors -/

/-- **Telescoping on a clean port.** Errors of contractions against a common port add. -/
theorem clean_error_mul {U₁ U₂ : Matrix X X ℂ} (hU₂ : ‖U₂‖ ≤ 1) (J : Matrix X A ℂ)
    {V₁ V₂ : Matrix A A ℂ} (hV₁ : ‖V₁‖ ≤ 1) :
    ‖U₂ * U₁ * J - J * (V₂ * V₁)‖ ≤ ‖U₂ * J - J * V₂‖ + ‖U₁ * J - J * V₁‖ := by
  have e : U₂ * U₁ * J - J * (V₂ * V₁) = U₂ * (U₁ * J - J * V₁) + (U₂ * J - J * V₂) * V₁ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [e]
  calc ‖U₂ * (U₁ * J - J * V₁) + (U₂ * J - J * V₂) * V₁‖
      ≤ ‖U₂‖ * ‖U₁ * J - J * V₁‖ + ‖U₂ * J - J * V₂‖ * ‖V₁‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _))
    _ ≤ 1 * ‖U₁ * J - J * V₁‖ + ‖U₂ * J - J * V₂‖ * 1 := by gcongr
    _ = _ := by ring

/-- **The shared reference is paid for twice.** Let a unitary `P` prepare the reference with
clean-input error `γ` (`‖P J₀ - J_g‖ ≤ γ`), and let a contraction `C` act on the ideal reference
exactly as `C'` (`C J_g = J_g C'`), however many transforms it contains. Then preparing, running `C`
and unpreparing has clean-input error at most `2γ`. -/
theorem prep_telescope {P C : Matrix X X ℂ} (hP : P ∈ unitaryGroup X ℂ) (hC : ‖C‖ ≤ 1)
    {J₀ Jg : Matrix X A ℂ} {C' : Matrix A A ℂ} (hC' : ‖C'‖ ≤ 1) (hkick : C * Jg = Jg * C')
    {γ : ℝ} (hprep : ‖P * J₀ - Jg‖ ≤ γ) :
    ‖Pᴴ * C * P * J₀ - J₀ * C'‖ ≤ 2 * γ := by
  have hPP : Pᴴ * P = 1 := by simpa [star_eq_conjTranspose] using hP.1
  have hPh : Pᴴ ∈ unitaryGroup X ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hP
  have e : Pᴴ * C * P * J₀ - J₀ * C' =
      Pᴴ * (C * (P * J₀ - Jg)) + Pᴴ * (Jg - P * J₀) * C' := by
    have h1 : Pᴴ * (P * J₀) = J₀ := by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hkick, h1]
    abel
  rw [e]
  calc ‖Pᴴ * (C * (P * J₀ - Jg)) + Pᴴ * (Jg - P * J₀) * C'‖
      ≤ ‖C * (P * J₀ - Jg)‖ + ‖Jg - P * J₀‖ * ‖C'‖ := by
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_unitary_mul hPh _)) ?_)
        rw [Matrix.mul_assoc, norm_unitary_mul hPh]
        exact norm_mul_le' _ _
    _ ≤ ‖C‖ * ‖P * J₀ - Jg‖ + ‖Jg - P * J₀‖ * 1 := by
        gcongr
        exact norm_mul_le' _ _
    _ ≤ 1 * γ + γ * 1 := by
        rw [← norm_neg (Jg - P * J₀), neg_sub]
        have := norm_nonneg (P * J₀ - Jg)
        gcongr
    _ = 2 * γ := by ring

/-! ### Controls and records -/

section Ctrl

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

theorem norm_ctrl_le_of_rect {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] {F : Γ → Matrix κ κ' ℂ} {c : ℝ} (hc : 0 ≤ c) (hF : ∀ z, ‖F z‖ ≤ c) :
    ‖ctrl F‖ ≤ c := by
  have h := norm_conjTranspose_mul_self' (ctrl F)
  rw [ctrl_conjTranspose, ctrl_mul_ctrl] at h
  have h2 : ‖ctrl fun z => (F z)ᴴ * F z‖ ≤ c ^ 2 :=
    norm_ctrl_le (sq_nonneg c) fun z => by
      rw [norm_conjTranspose_mul_self']
      exact pow_le_pow_left₀ (norm_nonneg _) (hF z) 2
  rw [h] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc two_ne_zero).1 h2

/-- **Records and controls.** A family of gadgets selected by a classical record (or by a control
bit, with the identity on the inactive branch) has the largest clean-input error of its members, on
every coherent superposition of the records. -/
theorem ctrl_clean_error (W : Γ → Matrix X X ℂ) (J : Matrix X A ℂ) (D : Γ → Matrix A A ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ z, ‖W z * J - J * D z‖ ≤ ε) :
    ‖ctrl W * ctrl (fun _ : Γ => J) - ctrl (fun _ : Γ => J) * ctrl D‖ ≤ ε := by
  have e : ctrl W * ctrl (fun _ : Γ => J) - ctrl (fun _ : Γ => J) * ctrl D =
      ctrl fun z => W z * J - J * D z := by
    rw [ctrl_mul_ctrl, ctrl_mul_ctrl]
    ext p q
    simp only [Matrix.sub_apply, ctrl_apply]
    split_ifs <;> simp
  rw [e]
  exact norm_ctrl_le_of_rect hε h

end Ctrl

section CoefRot

variable {T : Type*} [Fintype T] [DecidableEq T] (r : ℕ)

/-- The uniform register: a branch bit and an `r`-bit integer. -/
abbrev Unif (r : ℕ) := Fin 2 × Fin (2 ^ r)

/-- The space of the gadget: the uniform register, a failure bit and the target. -/
abbrev Sp (r : ℕ) (T : Type*) := Unif r × Fin 2 × T

/-- Zero of the uniform register. -/
def u0 (r : ℕ) : Unif r := (0, ⟨0, Nat.two_pow_pos r⟩)

/-- The sign `-1` of a negative coefficient, `1` otherwise. -/
def sgnZ (a : ℤ) : ℂ := if a < 0 then -1 else 1

theorem natAbs_mul_sgnZ (a : ℤ) : (a.natAbs : ℂ) * sgnZ a = a := by
  have e : (a.natAbs : ℂ) = ((a.natAbs : ℤ) : ℂ) := (Int.cast_natCast _).symm
  unfold sgnZ
  rw [e]
  split_ifs with h
  · rw [show (a.natAbs : ℤ) = -a by omega]
    push_cast
    ring
  · rw [show (a.natAbs : ℤ) = a by omega]
    ring

/-- The operation of a branch: the sign of `ĉ` in branch zero, `-iP` times the sign of `ŝ` in
branch one. -/
noncomputable def branchOp (a b : ℤ) (P : Matrix T T ℂ) (β : Fin 2) : Matrix T T ℂ :=
  if β = 0 then sgnZ a • 1 else (-Complex.I * sgnZ b) • P

/-- The threshold of a branch: the integer magnitude `2^r |ĉ|` or `2^r |ŝ|`. -/
def thrB (a b : ℤ) (β : Fin 2) : ℕ := if β = 0 then a.natAbs else b.natAbs

/-- The failure bit is flipped when the integer reaches the threshold of its branch. -/
def failB (a b : ℤ) (u : Unif r) : Fin 2 := if thrB a b u.1 ≤ (u.2 : ℕ) then 1 else 0

/-- The preparation `Q` on the uniform register. -/
def prepM (Q : Matrix (Unif r) (Unif r) ℂ) : Matrix (Sp r T) (Sp r T) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then Q p.1 q.1 else 0

/-- The branch operations, controlled by the branch bit. -/
noncomputable def selM (a b : ℤ) (P : Matrix T T ℂ) : Matrix (Sp r T) (Sp r T) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2.1 = q.2.1 then branchOp a b P p.1.1 p.2.2 q.2.2 else 0

/-- The comparison: flip the failure bit when the integer reaches the threshold. -/
def flipM (a b : ℤ) : Matrix (Sp r T) (Sp r T) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2.2 = q.2.2 ∧ p.2.1 = q.2.1 + failB r a b q.1 then 1 else 0

/-- **The coefficient-selected rotation** `V = Q† · flip · select · Q`. -/
noncomputable def coefV (Q : Matrix (Unif r) (Unif r) ℂ) (a b : ℤ) (P : Matrix T T ℂ) :
    Matrix (Sp r T) (Sp r T) ℂ :=
  (prepM r Q)ᴴ * (flipM r a b * (selM r a b P * prepM r Q))

/-- The clean port `J₀`: zero workspace. -/
def port : Matrix (Sp r T) T ℂ :=
  Matrix.of fun p t => if p.1 = u0 r ∧ p.2.1 = 0 ∧ p.2.2 = t then 1 else 0

variable {r}

theorem prepM_mul_port (Q : Matrix (Unif r) (Unif r) ℂ) :
    prepM (T := T) r Q * port r =
      Matrix.of fun (p : Sp r T) (t : T) => if p.2.1 = 0 ∧ p.2.2 = t then Q p.1 (u0 r) else 0 := by
  ext p t
  rw [Matrix.mul_apply, Finset.sum_eq_single ((u0 r, 0, t) : Sp r T)]
  · simp only [prepM, port, Matrix.of_apply, Prod.ext_iff, and_self, ite_true, mul_one]
  · intro q _ hq
    have : ¬ (q.1 = u0 r ∧ q.2.1 = 0 ∧ q.2.2 = t) := fun h =>
      hq (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
    simp only [port, Matrix.of_apply, this, ite_false, mul_zero]
  · simp

theorem selM_mul (a b : ℤ) (P : Matrix T T ℂ) (Q : Matrix (Unif r) (Unif r) ℂ) :
    selM r a b P * (Matrix.of fun (p : Sp r T) (t : T) =>
      if p.2.1 = 0 ∧ p.2.2 = t then Q p.1 (u0 r) else 0) =
      Matrix.of fun p t => if p.2.1 = 0 then branchOp a b P p.1.1 p.2.2 t * Q p.1 (u0 r) else 0 := by
  ext p t
  rw [Matrix.mul_apply, Finset.sum_eq_single ((p.1, p.2.1, t) : Sp r T)]
  · by_cases h : p.2.1 = 0
    · simp [selM, h]
    · simp [selM, h]
  · intro q _ hq
    by_cases h1 : p.1 = q.1 ∧ p.2.1 = q.2.1
    · have h2 : ¬ (q.2.1 = 0 ∧ q.2.2 = t) := by
        rintro ⟨_, h3⟩
        exact hq (Prod.ext h1.1.symm (Prod.ext h1.2.symm h3))
      simp only [Matrix.of_apply, h2, ite_false, mul_zero]
    · simp only [selM, Matrix.of_apply, h1, ite_false, zero_mul]
  · simp

theorem flipM_mul (a b : ℤ) (Z : Sp r T → T → ℂ) :
    flipM (T := T) r a b * (Matrix.of fun p t => if p.2.1 = 0 then Z p t else 0) =
      Matrix.of fun p t => if p.2.1 = failB r a b p.1 then Z (p.1, 0, p.2.2) t else 0 := by
  ext p t
  rw [Matrix.mul_apply, Finset.sum_eq_single ((p.1, 0, p.2.2) : Sp r T)]
  · by_cases h : p.2.1 = failB r a b p.1
    · simp [flipM, h]
    · simp [flipM, h]
  · intro q _ hq
    by_cases h1 : q.2.1 = 0
    · have h2 : ¬ (p.1 = q.1 ∧ p.2.2 = q.2.2 ∧ p.2.1 = q.2.1 + failB r a b q.1) := by
        rintro ⟨h3, h4, -⟩
        exact hq (Prod.ext h3.symm (Prod.ext h1 h4.symm))
      simp only [flipM, Matrix.of_apply, h2, ite_false, zero_mul]
    · simp only [Matrix.of_apply, h1, ite_false, mul_zero]
  · simp

theorem card_lt_fin {N k : ℕ} (hk : k ≤ N) :
    ∑ x : Fin N, (if k ≤ (x : ℕ) then (0 : ℂ) else 1) = k := by
  have : (Finset.range N).filter (fun x => ¬ k ≤ x) = Finset.range k := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, not_le]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun x => if k ≤ x then (0 : ℂ) else 1) N, Finset.sum_ite, this]
  simp

/-- **The block of the coefficient-selected rotation, Eq. (H.27).** If the preparation `Q` sends
zero to the uniform superposition, the zero-to-zero block of `V` is `F = (ĉ I - i ŝ P)/2` with
`ĉ = a/2^r`, `ŝ = b/2^r`. -/
theorem coefV_block (Q : Matrix (Unif r) (Unif r) ℂ)
    (hQ : ∀ u, star (Q u (u0 r)) * Q u (u0 r) = 1 / 2 ^ (r + 1)) {a b : ℤ}
    (ha : a.natAbs ≤ 2 ^ r) (hb : b.natAbs ≤ 2 ^ r) (P : Matrix T T ℂ) :
    (port r)ᴴ * coefV r Q a b P * port r =
      (1 / 2 : ℂ) • (((a : ℂ) / 2 ^ r) • (1 : Matrix T T ℂ) - (Complex.I * ((b : ℂ) / 2 ^ r)) • P) := by
  have hassoc : (port (T := T) r)ᴴ * coefV r Q a b P * port (T := T) r =
      (prepM (T := T) r Q * port (T := T) r)ᴴ *
        (flipM (T := T) r a b * (selM r a b P * (prepM (T := T) r Q * port (T := T) r))) := by
    simp only [coefV, conjTranspose_mul, Matrix.mul_assoc]
  rw [hassoc, prepM_mul_port, selM_mul, flipM_mul]
  ext t' t
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hin : ∀ u : Unif r, ∑ y : Fin 2 × T,
      (Matrix.of fun (p : Sp r T) (t : T) => if p.2.1 = 0 ∧ p.2.2 = t then Q p.1 (u0 r) else 0)ᴴ
        t' (u, y) *
      (Matrix.of fun (p : Sp r T) (t : T) => if p.2.1 = failB r a b p.1 then
        branchOp a b P (p.1, 0, p.2.2).1.1 (p.1, 0, p.2.2).2.2 t * Q (p.1, 0, p.2.2).1 (u0 r)
        else 0) (u, y) t =
      if failB r a b u = 0 then (1 / 2 ^ (r + 1) : ℂ) * branchOp a b P u.1 t' t else 0 := by
    intro u
    rw [Finset.sum_eq_single ((0, t') : Fin 2 × T)]
    · simp only [conjTranspose_apply, Matrix.of_apply, and_self, ite_true]
      by_cases hf : (0 : Fin 2) = failB r a b u
      · rw [ite_eq_left hf, ite_eq_left hf.symm]
        rw [← hQ u]
        ring
      · rw [ite_eq_right hf, ite_eq_right (Ne.symm hf), mul_zero]
    · intro y _ hy
      have : ¬ (y.1 = 0 ∧ y.2 = t') := fun h => hy (Prod.ext h.1 h.2)
      simp only [conjTranspose_apply, Matrix.of_apply, this, ite_false, star_zero, zero_mul]
    · simp
  simp only [hin]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hcnt : ∀ β : Fin 2, ∑ x : Fin (2 ^ r), (if failB r a b (β, x) = 0 then
      (1 / 2 ^ (r + 1) : ℂ) * branchOp a b P β t' t else 0) =
      (thrB a b β : ℂ) * ((1 / 2 ^ (r + 1) : ℂ) * branchOp a b P β t' t) := by
    intro β
    have hthr : thrB a b β ≤ 2 ^ r := by
      unfold thrB; split_ifs <;> assumption
    rw [← card_lt_fin hthr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold failB
    by_cases h : thrB a b β ≤ (x : ℕ)
    · simp [h]
    · simp [h]
  rw [hcnt 0, hcnt 1]
  simp only [thrB, branchOp, Fin.isValue, ite_true, show ((1 : Fin 2) = 0) = False by decide,
    ite_false, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have e1 := natAbs_mul_sgnZ a
  have e2 := natAbs_mul_sgnZ b
  rw [pow_succ]
  field_simp
  linear_combination ((1 : Matrix T T ℂ) t' t) * e1 - (Complex.I * P t' t) * e2

/-! ### Unitarity -/

theorem smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] {z : ℂ}
    (hz : star z * z = 1) {M : Matrix n n ℂ} (hM : M ∈ unitaryGroup n ℂ) :
    z • M ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hM, hz, one_smul]

theorem submatrix_equiv_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {M : Matrix β β ℂ} (hM : M ∈ unitaryGroup β ℂ) (e : α ≃ β) :
    M.submatrix e e ∈ unitaryGroup α ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hM, submatrix_one_equiv]

theorem star_sgnZ_mul (a : ℤ) : star (sgnZ a) * sgnZ a = 1 := by
  unfold sgnZ; split_ifs <;> simp

theorem branchOp_mem_unitaryGroup (a b : ℤ) {P : Matrix T T ℂ} (hP : P ∈ unitaryGroup T ℂ)
    (β : Fin 2) : branchOp a b P β ∈ unitaryGroup T ℂ := by
  unfold branchOp
  split_ifs
  · exact smul_mem_unitaryGroup (star_sgnZ_mul a) (one_mem _)
  · refine smul_mem_unitaryGroup ?_ hP
    have h := star_sgnZ_mul b
    rw [star_mul', star_neg, Complex.star_def, Complex.conj_I]
    calc -(-Complex.I) * star (sgnZ b) * (-Complex.I * sgnZ b)
        = -(Complex.I * Complex.I) * (star (sgnZ b) * sgnZ b) := by ring
      _ = 1 := by rw [h, ← sq, Complex.I_sq]; ring

omit [Fintype T] in
theorem prepM_eq (Q : Matrix (Unif r) (Unif r) ℂ) :
    prepM (T := T) r Q = Matrix.kroneckerMap (· * ·) Q (1 : Matrix (Fin 2 × T) (Fin 2 × T) ℂ) := by
  ext p q
  rw [Matrix.kronecker_apply, prepM, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem prepM_mem_unitaryGroup {Q : Matrix (Unif r) (Unif r) ℂ} (hQ : Q ∈ unitaryGroup (Unif r) ℂ) :
    prepM (T := T) r Q ∈ unitaryGroup (Sp r T) ℂ := by
  rw [prepM_eq, mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hQ,
    conjTranspose_one, Matrix.one_mul, one_kronecker_one]

omit [Fintype T] in
/-- The selection as a phase-controlled map on the reassociated space. -/
theorem selM_eq (a b : ℤ) (P : Matrix T T ℂ) :
    selM r a b P = (ctrl fun γ : Unif r × Fin 2 => branchOp a b P γ.1.1).submatrix
      (Equiv.prodAssoc (Unif r) (Fin 2) T).symm (Equiv.prodAssoc (Unif r) (Fin 2) T).symm := by
  ext p q
  simp only [selM, Matrix.of_apply, Matrix.submatrix_apply, ctrl_apply, Equiv.prodAssoc_symm_apply,
    Prod.mk.injEq]

theorem selM_mem_unitaryGroup (a b : ℤ) {P : Matrix T T ℂ} (hP : P ∈ unitaryGroup T ℂ) :
    selM r a b P ∈ unitaryGroup (Sp r T) ℂ := by
  have hc : (ctrl fun γ : Unif r × Fin 2 => branchOp a b P γ.1.1) ∈
      unitaryGroup ((Unif r × Fin 2) × T) ℂ :=
    ctrl_mem_unitaryGroup fun γ => branchOp_mem_unitaryGroup a b hP γ.1.1
  have h2 := submatrix_equiv_mem_unitaryGroup hc (Equiv.prodAssoc (Unif r) (Fin 2) T).symm
  rw [selM_eq]
  exact h2

/-- The basis permutation of the comparison. -/
def flipFun (a b : ℤ) (q : Sp r T) : Sp r T := (q.1, q.2.1 + failB r a b q.1, q.2.2)

omit [Fintype T] [DecidableEq T] in
theorem flipFun_flipFun (a b : ℤ) (q : Sp r T) : flipFun a b (flipFun a b q) = q := by
  obtain ⟨u, f, t⟩ := q
  simp only [flipFun, Prod.mk.injEq, true_and, and_true]
  have : ∀ x y : Fin 2, x + y + y = x := by decide
  exact this f _

omit [Fintype T] in
theorem flipM_apply (a b : ℤ) (p q : Sp r T) :
    flipM (T := T) r a b p q = if p = flipFun a b q then 1 else 0 := by
  simp only [flipM, Matrix.of_apply, flipFun, Prod.ext_iff]
  congr 1
  apply propext
  tauto

theorem flipM_mem_unitaryGroup (a b : ℤ) : flipM (T := T) r a b ∈ unitaryGroup (Sp r T) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, flipM_apply]
  rw [Finset.sum_eq_single (flipFun a b p)]
  · simp only [ite_true, star_one, one_mul]
    by_cases h : p = q
    · simp [h]
    · have : ¬ flipFun a b p = flipFun a b q := fun h' => h (by
        rw [← flipFun_flipFun a b p, h', flipFun_flipFun])
      simp [h, this]
  · intro x _ hx
    simp [hx]
  · simp

theorem coefV_mem_unitaryGroup {Q : Matrix (Unif r) (Unif r) ℂ} (hQ : Q ∈ unitaryGroup (Unif r) ℂ)
    (a b : ℤ) {P : Matrix T T ℂ} (hP : P ∈ unitaryGroup T ℂ) :
    coefV r Q a b P ∈ unitaryGroup (Sp r T) ℂ := by
  have hQ' := prepM_mem_unitaryGroup (T := T) hQ
  have hQh : (prepM (T := T) r Q)ᴴ ∈ unitaryGroup (Sp r T) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hQ'
  exact Submonoid.mul_mem _ hQh (Submonoid.mul_mem _ (flipM_mem_unitaryGroup a b)
    (Submonoid.mul_mem _ (selM_mem_unitaryGroup a b hP) hQ'))

theorem port_isometry : (port (T := T) r)ᴴ * port (T := T) r = 1 := by
  ext t t'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ((u0 r, 0, t) : Sp r T)]
  · simp only [conjTranspose_apply, port, Matrix.of_apply, and_self, ite_true, star_one, one_mul]
    by_cases h : t = t'
    · simp [h]
    · simp [h]
  · intro q _ hq
    have : ¬ (q.1 = u0 r ∧ q.2.1 = 0 ∧ q.2.2 = t) := fun h =>
      hq (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
    simp [conjTranspose_apply, port, this]
  · simp

/-! ### The error of one amplification round -/

/-- The target rotation `D = cI - isP`. -/
noncomputable def rotD (c s : ℝ) (P : Matrix T T ℂ) : Matrix T T ℂ :=
  (c : ℂ) • (1 : Matrix T T ℂ) - (Complex.I * s) • P

theorem rotD_mem_unitaryGroup {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {P : Matrix T T ℂ}
    (hP : P ∈ unitaryGroup T ℂ) (hPh : Pᴴ = P) : rotD c s P ∈ unitaryGroup T ℂ := by
  have hPP : P * P = 1 := by
    have := mem_unitaryGroup_iff'.1 hP
    rwa [star_eq_conjTranspose, hPh] at this
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, rotD]
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hPh, star_mul',
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hPP]
  have hI : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  match_scalars
  · linear_combination hcs' - (s : ℂ) ^ 2 * hI
  · ring

/-- **The coefficient-selected rotation after one amplification round** (H.4). If the stored
dyadics `ĉ = a/2^r`, `ŝ = b/2^r` (with `|a|, |b| ≤ 2^r`) are within `2^{-r}` of the cosine and sine
`c, s` of the target rotation `D = cI - isP` (`P` a Hermitian unitary, for instance `σ_y`, `σ_z` or
`I`), then `‖W J₀ - J₀ D‖ ≤ 8·2^{-r}` for one amplification round `W` of the gadget. -/
theorem coefRot_clean_error {Q : Matrix (Unif r) (Unif r) ℂ} (hQu : Q ∈ unitaryGroup (Unif r) ℂ)
    (hQ : ∀ u, star (Q u (u0 r)) * Q u (u0 r) = 1 / 2 ^ (r + 1)) {a b : ℤ}
    (ha : a.natAbs ≤ 2 ^ r) (hb : b.natAbs ≤ 2 ^ r) {P : Matrix T T ℂ}
    (hP : P ∈ unitaryGroup T ℂ) (hPh : Pᴴ = P) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hc : |(a : ℝ) / 2 ^ r - c| ≤ 1 / 2 ^ r) (hs : |(b : ℝ) / 2 ^ r - s| ≤ 1 / 2 ^ r) :
    ‖oaaRound (coefV r Q a b P) (port r) (port r) * port r - port r * rotD c s P‖ ≤
      8 * (1 / 2 ^ r) := by
  refine (oaaRound_clean_error_le (coefV_mem_unitaryGroup hQu a b hP) port_isometry
    (rotD_mem_unitaryGroup hcs hP hPh)).trans ?_
  gcongr
  rw [coefV_block Q hQ ha hb P]
  have e : (1 / 2 : ℂ) • (((a : ℂ) / 2 ^ r) • (1 : Matrix T T ℂ) -
      (Complex.I * ((b : ℂ) / 2 ^ r)) • P) - (1 / 2 : ℂ) • rotD c s P =
      (1 / 2 : ℂ) • (((((a : ℝ) / 2 ^ r - c : ℝ)) : ℂ) • (1 : Matrix T T ℂ) -
        (Complex.I * (((b : ℝ) / 2 ^ r - s : ℝ) : ℂ)) • P) := by
    simp only [rotD]
    push_cast
    module
  rw [e, norm_smul]
  have h1 : ‖(1 : Matrix T T ℂ)‖ ≤ 1 := norm_one_le'
  have h2 : ‖P‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hP
  calc ‖(1 / 2 : ℂ)‖ * ‖((((a : ℝ) / 2 ^ r - c : ℝ)) : ℂ) • (1 : Matrix T T ℂ) -
        (Complex.I * (((b : ℝ) / 2 ^ r - s : ℝ) : ℂ)) • P‖
      ≤ 1 / 2 * (|(a : ℝ) / 2 ^ r - c| * 1 + |(b : ℝ) / 2 ^ r - s| * 1) := by
        have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hn]
        gcongr
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
        · rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
    _ ≤ 1 / 2 * (1 / 2 ^ r * 1 + 1 / 2 ^ r * 1) := by gcongr
    _ = 1 / 2 ^ r := by ring

/-- **A uniform preparation exists.** The discrete Fourier transform on `ℤ/2^{r+1}`, relabelled so
that the zero of the uniform register goes to `0`, is unitary with a uniform zero column. (On wires
the Hadamard layer `H^{⊗(r+1)}` serves.) So the preparation hypothesis of `coefRot_clean_error` is
satisfiable. -/
theorem exists_uniformPrep (r : ℕ) : ∃ Q : Matrix (Unif r) (Unif r) ℂ,
    Q ∈ unitaryGroup (Unif r) ℂ ∧ ∀ u, star (Q u (u0 r)) * Q u (u0 r) = 1 / 2 ^ (r + 1) := by
  classical
  set N := 2 ^ (r + 1) with hN
  have : NeZero N := ⟨by positivity⟩
  have hcard : Fintype.card (Unif r) = Fintype.card (ZMod N) := by
    rw [ZMod.card]
    simp [Unif, hN, pow_succ, mul_comm]
  let e0 : Unif r ≃ ZMod N := Fintype.equivOfCardEq hcard
  let e : Unif r ≃ ZMod N := e0.trans (Equiv.subRight (e0 (u0 r)))
  have he0 : e (u0 r) = 0 := by simp [e]
  set c : ℂ := ((Real.sqrt N : ℝ) : ℂ)⁻¹ with hc
  have hcc : star c * c = 1 / 2 ^ (r + 1) := by
    rw [hc, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    push_cast [hN]
    ring
  let Q : Matrix (Unif r) (Unif r) ℂ := Matrix.of fun u v => c * ZMod.stdAddChar (e u * e v)
  refine ⟨Q, ?_, fun u => ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext v v'
    simp only [Matrix.mul_apply, conjTranspose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ u, star (c * ZMod.stdAddChar (e u * e v)) * (c * ZMod.stdAddChar (e u * e v')) =
        star c * c * ZMod.stdAddChar (e u * (e v' - e v)) := by
      intro u
      have h1 : star (ZMod.stdAddChar (e u * e v)) = ZMod.stdAddChar (-(e u * e v)) := by
        rw [AddChar.map_neg_eq_conj, Complex.star_def]
      rw [star_mul', h1, mul_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun u _ => hterm u, ← Finset.mul_sum,
      Fintype.sum_equiv e (fun u => ZMod.stdAddChar (e u * (e v' - e v)))
        (fun x => ZMod.stdAddChar (x * (e v' - e v))) (fun _ => rfl),
      AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), hcc]
    by_cases h : v = v'
    · subst h
      simp [ZMod.card, hN]
    · have : e v' - e v ≠ 0 := sub_ne_zero.2 fun h' => h (e.injective h'.symm)
      simp [this, h]
  · simp only [Q, Matrix.of_apply, he0, mul_zero, AddChar.map_zero_eq_one, mul_one]
    exact hcc

end CoefRot

end Gadget

end Refined

end LinearQuerySynthesis
