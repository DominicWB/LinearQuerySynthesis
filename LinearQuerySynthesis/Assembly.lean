/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FieldMaps
import LinearQuerySynthesis.Amplification
import LinearQuerySynthesis.Channels.Diamond3
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Assembling the circuit: composition and output accuracy (Appendix E)

* `norm_ctrl_le`: a phase-controlled map has norm at most the largest of its blocks; so a
  smaller circuit whose compressed block is within `α` of `F(Z(z))` for every inherited phase
  point is within `α` of `F̃`.
* `stage_error`: **one reduction**. If the two physical encoders approximate the field maps on
  clean input to `δ_in`, `δ_out`, and the smaller circuit's compressed block is within `α'` of
  `F̃`, the compressed block of the stage is within
  `δ_out + δ_in + α' + ‖𝓡† F̃ 𝓔 - V‖` of `V` (Appendix E, "Composition and output accuracy").
* `encoder_clean_error`: an encoder whose block before amplification satisfies
  `‖2K₀ - T‖ ≤ η`, for a field map `T` with `‖T‖ ≤ 1` and `‖I - T†T‖ ≤ ε`, approximates `T` after
  one round of amplification to `2(ε + 4η)` on clean input (Appendix D.2).
* `recursion_bound`: `α_j ≤ α_{j+1} + c` for `j < J` (Eq. (E.20)) gives `α₀ ≤ α_J + J c` (Eq. (E.21)).
* `channel_error_le_four_mul`: `‖A₀ - U‖ ≤ α` gives full diamond-norm error at most `4α` for the
  channel that discards the workspace (Appendix E).
* `clean_isometry_error`: attenuation by `½` and one amplification round give clean operator
  error at most `2√2 α` (Appendix E).
* `truncation_choice`: `L = max(1, ⌈log₂ x / 2⌉)` gives `4^{-L} ≤ 1/x` (Appendix E, choice of
  `L`).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

/-! ### Phase-controlled maps -/

section Ctrl

variable {Γ κ : Type*} [Fintype Γ] [Fintype κ] [DecidableEq Γ] [DecidableEq κ]

/-- The embedding `|a⟩ ↦ |z⟩ ⊗ |a⟩` of the phase point `z`. -/
def phaseEmb (z : Γ) : Matrix (Γ × κ) κ ℂ := Matrix.of fun p a => if p.1 = z ∧ p.2 = a then 1 else 0

theorem phaseEmb_mul_apply (z : Γ) (X : Matrix κ κ ℂ) (p : Γ × κ) (b : κ) :
    (phaseEmb (κ := κ) z * X) p b = if p.1 = z then X p.2 b else 0 := by
  rw [mul_apply, Finset.sum_eq_single p.2]
  · by_cases h : p.1 = z <;> simp [phaseEmb, h]
  · intro a _ ha; simp [phaseEmb, Ne.symm ha]
  · simp

theorem mul_phaseEmb_conjTranspose_apply (z : Γ) (X : Matrix (Γ × κ) κ ℂ) (p q : Γ × κ) :
    (X * (phaseEmb (κ := κ) z)ᴴ) p q = if q.1 = z then X p q.2 else 0 := by
  rw [mul_apply, Finset.sum_eq_single q.2]
  · by_cases h : q.1 = z <;> simp [phaseEmb, h, conjTranspose_apply]
  · intro a _ ha; simp [phaseEmb, conjTranspose_apply, Ne.symm ha]
  · simp

theorem ctrl_eq_sum (F : Γ → Matrix κ κ ℂ) :
    ctrl F = ∑ z, phaseEmb z * F z * (phaseEmb z)ᴴ := by
  ext p q
  rw [ctrl_apply, Matrix.sum_apply, Finset.sum_eq_single q.1]
  · rw [mul_phaseEmb_conjTranspose_apply, ite_eq_left rfl, phaseEmb_mul_apply]
    by_cases h : p.1 = q.1
    · rw [ite_eq_left h, ite_eq_left h, h]
    · rw [ite_eq_right h, ite_eq_right h]
  · intro z _ hz
    rw [mul_phaseEmb_conjTranspose_apply, ite_eq_right (Ne.symm hz)]
  · simp

theorem ctrl_nonneg {F : Γ → Matrix κ κ ℂ} (hF : ∀ z, 0 ≤ F z) : 0 ≤ ctrl F := by
  rw [ctrl_eq_sum]
  refine Finset.sum_nonneg fun z _ => ?_
  have := conj_nonneg (hF z) ((phaseEmb z)ᴴ)
  rwa [conjTranspose_conjTranspose] at this

theorem ctrl_sub (F G : Γ → Matrix κ κ ℂ) : ctrl (fun z => F z - G z) = ctrl F - ctrl G := by
  ext p q
  rw [Matrix.sub_apply, ctrl_apply, ctrl_apply, ctrl_apply]
  split_ifs <;> simp

theorem ctrl_smul_one (c : ℝ) : ctrl (fun _ : Γ => c • (1 : Matrix κ κ ℂ)) = c • 1 := by
  ext p q
  rw [ctrl_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
  by_cases h : p.1 = q.1
  · rw [ite_eq_left h]
    by_cases h2 : p.2 = q.2
    · rw [ite_eq_left h2, ite_eq_left (Prod.ext h h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun hpq => h2 (by rw [hpq]))]
  · rw [ite_eq_right h, ite_eq_right (fun hpq => h (by rw [hpq])), smul_zero]

/-- A phase-controlled map has norm at most the largest norm of its blocks. -/
theorem norm_ctrl_le {F : Γ → Matrix κ κ ℂ} {c : ℝ} (hc : 0 ≤ c) (hF : ∀ z, ‖F z‖ ≤ c) :
    ‖ctrl F‖ ≤ c := by
  rw [norm_le_iff_conjTranspose_mul_self_le _ hc, ctrl_conjTranspose, ctrl_mul_ctrl]
  have h : ∀ z, 0 ≤ (c ^ 2) • (1 : Matrix κ κ ℂ) - (F z)ᴴ * F z := fun z =>
    sub_nonneg.2 ((norm_le_iff_conjTranspose_mul_self_le _ hc).1 (hF z))
  have := ctrl_nonneg h
  rw [ctrl_sub, ctrl_smul_one] at this
  exact sub_nonneg.1 this

end Ctrl

/-! ### One reduction -/

section Stage

variable {D G Y : Type*} [Fintype D] [Fintype G] [Fintype Y]
  [DecidableEq D] [DecidableEq G] [DecidableEq Y]

/-- **One reduction** (Appendix E, "Composition and output accuracy"). The data port `ιD` and the
port `ιG` of the smaller register (phase register and retained coordinates, clean scratch) are
isometries into the full register. The stage applies the input encoder `W_in`, the smaller
circuit `C`, and the inverse output encoder `W_out†`. If the encoders approximate the field maps on
clean input, `‖W_in ιD - ιG 𝓔‖ ≤ δ_in`, `‖W_out ιD - ιG 𝓡‖ ≤ δ_out`, and the smaller circuit's
compressed block is within `α'` of `F̃`, then the compressed block of the stage is within
`δ_out + δ_in + α' + ‖𝓡† F̃ 𝓔 - V‖` of `V`. -/
theorem stage_error {V : Matrix D D ℂ} {Ein Rout : Matrix G D ℂ} (hEin : ‖Ein‖ ≤ 1)
    (hRout : ‖Rout‖ ≤ 1) {F : Matrix G G ℂ} {ιD : Matrix Y D ℂ} (hιD : ιDᴴ * ιD = 1)
    {ιG : Matrix Y G ℂ} (hιG : ιGᴴ * ιG = 1) {Win Wout C : Matrix Y Y ℂ}
    (hWin : Win ∈ unitaryGroup Y ℂ) (hC : ‖C‖ ≤ 1) {δin δout α' : ℝ}
    (hin : ‖Win * ιD - ιG * Ein‖ ≤ δin) (hout : ‖Wout * ιD - ιG * Rout‖ ≤ δout)
    (hsmall : ‖ιGᴴ * C * ιG - F‖ ≤ α') :
    ‖ιDᴴ * (Woutᴴ * C * Win) * ιD - V‖ ≤ δout + δin + α' + ‖Routᴴ * F * Ein - V‖ := by
  set Pin := Win * ιD
  set Pout := Wout * ιD
  have hPin : ‖Pin‖ ≤ 1 := by
    rw [norm_unitary_mul hWin]; exact norm_le_one_of_isometry hιD
  have hιG1 : ‖ιG‖ ≤ 1 := norm_le_one_of_isometry hιG
  have e : ιDᴴ * (Woutᴴ * C * Win) * ιD - V =
      (Pout - ιG * Rout)ᴴ * C * Pin + (ιG * Rout)ᴴ * C * (Pin - ιG * Ein) +
        Routᴴ * (ιGᴴ * C * ιG - F) * Ein + (Routᴴ * F * Ein - V) := by
    simp only [Pin, Pout, conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  rw [e]
  have key3 : ∀ {a b c x : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ x → b ≤ 1 → c ≤ 1 →
      a * b * c ≤ x := by
    intro a b c x ha hb hc hax hb1 hc1
    have : a * b ≤ a := by nlinarith
    nlinarith [mul_nonneg ha hb]
  have b1 : ‖(Pout - ιG * Rout)ᴴ * C * Pin‖ ≤ δout := by
    calc ‖(Pout - ιG * Rout)ᴴ * C * Pin‖ ≤ ‖(Pout - ιG * Rout)ᴴ‖ * ‖C‖ * ‖Pin‖ :=
          (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _))
      _ ≤ δout := by
          rw [norm_conjTranspose']
          exact key3 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hout hC hPin
  have hιR : ‖ιG * Rout‖ ≤ 1 :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg ιG, norm_nonneg Rout])
  have b2 : ‖(ιG * Rout)ᴴ * C * (Pin - ιG * Ein)‖ ≤ δin := by
    calc ‖(ιG * Rout)ᴴ * C * (Pin - ιG * Ein)‖ ≤ ‖(ιG * Rout)ᴴ‖ * ‖C‖ * ‖Pin - ιG * Ein‖ :=
          (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _))
      _ ≤ δin := by
          rw [norm_conjTranspose']
          have := key3 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hin hC hιR
          linarith [show ‖ιG * Rout‖ * ‖C‖ * ‖Pin - ιG * Ein‖ =
            ‖Pin - ιG * Ein‖ * ‖C‖ * ‖ιG * Rout‖ by ring]
  have b3 : ‖Routᴴ * (ιGᴴ * C * ιG - F) * Ein‖ ≤ α' := by
    calc ‖Routᴴ * (ιGᴴ * C * ιG - F) * Ein‖ ≤ ‖Routᴴ‖ * ‖ιGᴴ * C * ιG - F‖ * ‖Ein‖ :=
          (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _))
      _ ≤ α' := by
          rw [norm_conjTranspose']
          have := key3 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hsmall hRout hEin
          linarith [show ‖Rout‖ * ‖ιGᴴ * C * ιG - F‖ * ‖Ein‖ =
            ‖ιGᴴ * C * ιG - F‖ * ‖Rout‖ * ‖Ein‖ by ring]
  calc ‖(Pout - ιG * Rout)ᴴ * C * Pin + (ιG * Rout)ᴴ * C * (Pin - ιG * Ein) +
        Routᴴ * (ιGᴴ * C * ιG - F) * Ein + (Routᴴ * F * Ein - V)‖
      ≤ ‖(Pout - ιG * Rout)ᴴ * C * Pin‖ + ‖(ιG * Rout)ᴴ * C * (Pin - ιG * Ein)‖ +
          ‖Routᴴ * (ιGᴴ * C * ιG - F) * Ein‖ + ‖Routᴴ * F * Ein - V‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ δout + δin + α' + ‖Routᴴ * F * Ein - V‖ := by linarith

/-- Iterating `α_j ≤ α_{j+1} + c` for `j < J` (Eq. (E.20)) gives `α₀ ≤ α_J + J c` (Eq. (E.21)). -/
theorem recursion_bound (α : ℕ → ℝ) (c : ℝ) (J : ℕ) (h : ∀ j < J, α j ≤ α (j + 1) + c) :
    α 0 ≤ α J + J * c := by
  have key : ∀ k ≤ J, α (J - k) ≤ α J + k * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h1 := h (J - (k + 1)) (by omega)
      rw [show J - (k + 1) + 1 = J - k by omega] at h1
      have := ih (by omega)
      push_cast
      linarith
  simpa using key J le_rfl

end Stage

/-! ### The encoder after amplification -/

section Encoder

variable {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq A] [DecidableEq B]

theorem norm_one_sub_gram_le {S T : Matrix B A ℂ} (hT : ‖T‖ ≤ 1) (hS : ‖S‖ ≤ 2) :
    ‖1 - Sᴴ * S‖ ≤ ‖1 - Tᴴ * T‖ + 3 * ‖S - T‖ := by
  have e : 1 - Sᴴ * S = (1 - Tᴴ * T) - (Tᴴ * (S - T) + (S - T)ᴴ * S) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_sub]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have : ‖Tᴴ * (S - T) + (S - T)ᴴ * S‖ ≤ 3 * ‖S - T‖ := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖Tᴴ * (S - T)‖ ≤ ‖S - T‖ := by
      refine (norm_mul_le' _ _).trans ?_; rw [norm_conjTranspose']
      nlinarith [norm_nonneg (S - T)]
    have h2 : ‖(S - T)ᴴ * S‖ ≤ 2 * ‖S - T‖ := by
      refine (norm_mul_le' _ _).trans ?_; rw [norm_conjTranspose']
      nlinarith [norm_nonneg (S - T)]
    linarith
  linarith

/-- **The physical encoder** (Appendix D.2: "each physical encoder approximates its desired field
map, on clean input and including all workspace, to `O(r^{2L} + η)`"). If the selected block
`K₀` of the encoder before amplification satisfies `‖2K₀ - T‖ ≤ η`, where `‖T‖ ≤ 1` and
`‖I - T†T‖ ≤ ε`, then after one round of amplification `‖Wι - υT‖ ≤ 2(ε + 4η)`. -/
theorem encoder_clean_error {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ : Matrix X B ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) {T : Matrix B A ℂ} (hT : ‖T‖ ≤ 1)
    {ε η : ℝ} (hε : ‖1 - Tᴴ * T‖ ≤ ε) (hη : ‖(2 : ℂ) • (υᴴ * U * ι) - T‖ ≤ η) :
    ‖oaaRound U ι υ * ι - υ * T‖ ≤ 2 * (ε + 4 * η) := by
  set S := (2 : ℂ) • (υᴴ * U * ι)
  have hS : ‖S‖ ≤ 2 := by
    rw [norm_smul]; simpa using norm_selectedBlock_le hU hι hυ
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hgram : ‖1 - Sᴴ * S‖ ≤ ε + 3 * η := by
    have := norm_one_sub_gram_le hT hS; linarith
  have h := oaaRound_clean_error hU hι hυ T
  have hsq : ‖oaaRound U ι υ * ι - υ * T‖ ^ 2 ≤ (2 * (ε + 4 * η)) ^ 2 := by
    refine h.trans ?_
    have a1 : ‖S - T‖ + ‖1 - Sᴴ * S‖ ≤ ε + 4 * η := by linarith
    have a2 : ‖1 - Sᴴ * S‖ ≤ ε + 4 * η := by linarith
    have a0 : 0 ≤ ‖S - T‖ + ‖1 - Sᴴ * S‖ := by positivity
    nlinarith [norm_nonneg (1 - Sᴴ * S)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end Encoder

/-! ### From the compressed block to the channel and the clean isometry -/

section Output

variable {X W : Type*} [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq W]

/-- **The channel bound** (Appendix E): if the circuit's isometry `V : ℓ₂(X) → ℓ₂(X × W)` (the
unitary applied to clean workspace `w₀`) has compressed block `A₀ = (I ⊗ ⟨w₀|) V` with
`‖A₀ - U‖ ≤ α`, the channel that discards the workspace is within full diamond norm `4α` of
`ρ ↦ UρU†`, for every finite reference system. This follows from
`Channels.hasDiscardedWorkspaceError_of_norm_workspaceKraus_sub_le`. -/
theorem channel_error_le_four_mul (V : Matrix (X × W) X ℂ) (hV : Vᴴ * V = 1) (w₀ : W)
    (U : Matrix.unitaryGroup X ℂ) {α : ℝ}
    (hα : ‖Channels.workspaceKraus V w₀ - (U : Matrix X X ℂ)‖ ≤ α) :
    Channels.HasDiscardedWorkspaceError V (U : Matrix X X ℂ) (4 * α) := by
  apply Channels.hasDiscardedWorkspaceError_of_norm_workspaceKraus_sub_le V _ w₀ U
  · rw [← map_sub]; exact hα
  · exact Channels.isIsometry_toOp_of_conjTranspose_mul_self hV

theorem norm_one_sub_gram_le_two_mul {A₀ U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ)
    (hA : ‖A₀‖ ≤ 1) : ‖1 - A₀ᴴ * A₀‖ ≤ 2 * ‖A₀ - U‖ := by
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  have e : 1 - A₀ᴴ * A₀ = Uᴴ * (U - A₀) + (U - A₀)ᴴ * A₀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_sub, hUU]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖Uᴴ * (U - A₀)‖ ≤ ‖A₀ - U‖ := by
    rw [← norm_neg (A₀ - U), neg_sub]
    refine (norm_mul_le' _ _).trans ?_
    rw [norm_conjTranspose']
    nlinarith [norm_le_one_of_mem_unitaryGroup hU, norm_nonneg (U - A₀)]
  have h2 : ‖(U - A₀)ᴴ * A₀‖ ≤ ‖A₀ - U‖ := by
    refine (norm_mul_le' _ _).trans ?_
    rw [norm_conjTranspose', ← norm_neg (U - A₀), neg_sub]
    nlinarith [norm_nonneg (A₀ - U)]
  linarith

end Output

/-! ### The clean isometry: attenuation by `½` and one amplification round -/

section CleanIsometry

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The two-qubit Hadamard `H ⊗ H`, whose `|00⟩⟨00|` entry is `½`. -/
noncomputable def had2 : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q => (1 / 2 : ℂ) * (if (p.1 && q.1) then -1 else 1) * (if (p.2 && q.2) then -1 else 1)

theorem had2_mem_unitaryGroup : had2 ∈ unitaryGroup (Bool × Bool) ℂ := by
  have hsa : had2ᴴ = had2 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp [had2, conjTranspose_apply]
  have hsq : had2 * had2 = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [mul_apply, Fintype.sum_prod_type, Fintype.univ_bool, had2, of_apply]
    cases a <;> cases b <;> cases c <;> cases d <;> simp [one_apply] <;> norm_num
  refine ⟨?_, ?_⟩ <;> rw [star_eq_conjTranspose, hsa, hsq]

/-- A port `ι` followed by two clean ancillas `|00⟩`. -/
def withAncillas (ι : Matrix Y X ℂ) : Matrix (Y × (Bool × Bool)) X ℂ :=
  Matrix.of fun p a => if p.2 = (false, false) then ι p.1 a else 0

theorem withAncillas_isometry {ι : Matrix Y X ℂ} (hι : ιᴴ * ι = 1) :
    (withAncillas ι)ᴴ * withAncillas ι = 1 := by
  rw [← hι]
  ext a b
  rw [mul_apply, mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (false, false)]
  · simp [withAncillas, conjTranspose_apply]
  · intro c _ hc; simp [withAncillas, conjTranspose_apply, hc]
  · simp

theorem kron_mul_withAncillas_apply (C : Matrix Y Y ℂ) (ι : Matrix Y X ℂ) (y : Y)
    (c : Bool × Bool) (b : X) :
    (Matrix.kronecker C had2 * withAncillas ι) (y, c) b = had2 c (false, false) * (C * ι) y b := by
  rw [mul_apply, Fintype.sum_prod_type, mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_eq_single (false, false)]
  · simp [withAncillas, Matrix.kronecker, Matrix.kroneckerMap_apply]; ring
  · intro c' _ hc'; simp [withAncillas, hc']
  · simp

/-- Attenuating by `½`: the block of `C ⊗ (H ⊗ H)` between the ports with clean ancillas is
`½ υ†Cι`. -/
theorem attenuated_block (C : Matrix Y Y ℂ) (ι υ : Matrix Y X ℂ) :
    (withAncillas υ)ᴴ * Matrix.kronecker C had2 * withAncillas ι =
      (1 / 2 : ℂ) • (υᴴ * C * ι) := by
  ext a b
  rw [Matrix.mul_assoc, mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.mul_assoc,
    mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (false, false)]
  · rw [kron_mul_withAncillas_apply]
    simp [withAncillas, conjTranspose_apply, had2]; ring
  · intro c _ hc; simp [withAncillas, conjTranspose_apply, hc]
  · simp

/-- **The clean isometry** (Appendix E: "For a clean isometry one may instead attenuate the full
circuit by `1/2` with two Hadamard ancillas and amplify once. … clean operator error at most
`2√2 α`"). If the compressed block of the circuit `C` satisfies `‖υ†Cι - U‖ ≤ α` for a unitary
`U`, the amplified attenuated circuit maps the clean input to `(Uψ) ⊗ |clean⟩` within `2√2 α`. -/
theorem clean_isometry_error {C : Matrix Y Y ℂ} (hC : C ∈ unitaryGroup Y ℂ) {ι υ : Matrix Y X ℂ}
    (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {α : ℝ}
    (hα : ‖υᴴ * C * ι - U‖ ≤ α) :
    ‖oaaRound (Matrix.kronecker C had2) (withAncillas ι) (withAncillas υ) * withAncillas ι -
        withAncillas υ * U‖ ≤ 2 * Real.sqrt 2 * α := by
  set A₀ := υᴴ * C * ι
  set C' := Matrix.kronecker C had2
  set ι' := withAncillas ι
  set υ' := withAncillas υ
  have hC' : C' ∈ unitaryGroup _ ℂ := Matrix.kronecker_mem_unitary hC had2_mem_unitaryGroup
  have hι' := withAncillas_isometry hι
  have hυ' := withAncillas_isometry hυ
  have hblk0 : υ'ᴴ * C' * ι' = (1 / 2 : ℂ) • A₀ := attenuated_block C ι υ
  have hA₀ : ‖A₀‖ ≤ 1 := norm_selectedBlock_le hC hι hυ
  have hα0 : 0 ≤ α := (norm_nonneg _).trans hα
  have hgram : ‖1 - A₀ᴴ * A₀‖ ≤ 2 * α :=
    (norm_one_sub_gram_le_two_mul hU hA₀).trans (by linarith)
  -- the amplified block
  have hK : υ'ᴴ * oaaRound C' ι' υ' * ι' = (3 / 2 : ℂ) • A₀ - (1 / 2 : ℂ) • (A₀ * A₀ᴴ * A₀) := by
    rw [oaaRound_block hC' hι' hυ', hblk0]
    have h2 : star (1 / 2 : ℂ) = 1 / 2 := by norm_num [Complex.ext_iff]
    simp only [conjTranspose_smul, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    module
  have hid := clean_error_sq (oaaRound_mem_unitaryGroup hC' hι' hυ') hι' hυ' U
  rw [hK] at hid
  have hKU : ‖(3 / 2 : ℂ) • A₀ - (1 / 2 : ℂ) • (A₀ * A₀ᴴ * A₀) - U‖ ≤ 2 * α := by
    have e : (3 / 2 : ℂ) • A₀ - (1 / 2 : ℂ) • (A₀ * A₀ᴴ * A₀) - U =
        (A₀ - U) + (1 / 2 : ℂ) • (A₀ * (1 - A₀ᴴ * A₀)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have : ‖(1 / 2 : ℂ)‖ * ‖A₀ * (1 - A₀ᴴ * A₀)‖ ≤ α := by
      calc ‖(1 / 2 : ℂ)‖ * ‖A₀ * (1 - A₀ᴴ * A₀)‖ ≤ (1 / 2) * (1 * (2 * α)) := by
            gcongr
            · norm_num
            · exact (norm_mul_le' _ _).trans (mul_le_mul hA₀ hgram (norm_nonneg _) zero_le_one)
        _ = α := by ring
    linarith
  have hleak := leakage_le A₀ (by linarith)
  have hsq : ‖oaaRound C' ι' υ' * ι' - υ' * U‖ ^ 2 ≤ (2 * Real.sqrt 2 * α) ^ 2 := by
    calc ‖oaaRound C' ι' υ' * ι' - υ' * U‖ ^ 2
        = ‖(oaaRound C' ι' υ' * ι' - υ' * U)ᴴ * (oaaRound C' ι' υ' * ι' - υ' * U)‖ :=
          (norm_conjTranspose_mul_self' _).symm
      _ ≤ ‖((3 / 2 : ℂ) • A₀ - (1 / 2 : ℂ) • (A₀ * A₀ᴴ * A₀) - U)ᴴ *
            ((3 / 2 : ℂ) • A₀ - (1 / 2 : ℂ) • (A₀ * A₀ᴴ * A₀) - U)‖ +
          ‖1 - ((3 / 2 : ℂ) • A₀ - (1 / 2 : ℂ) • (A₀ * A₀ᴴ * A₀))ᴴ *
            ((3 / 2 : ℂ) • A₀ - (1 / 2 : ℂ) • (A₀ * A₀ᴴ * A₀))‖ := by
          rw [hid]; exact norm_add_le _ _
      _ ≤ (2 * α) ^ 2 + (2 * α) ^ 2 := by
          rw [norm_conjTranspose_mul_self']
          gcongr
          exact hleak.trans (pow_le_pow_left₀ (norm_nonneg _) hgram 2)
      _ = (2 * Real.sqrt 2 * α) ^ 2 := by
          have h8 : (2 * Real.sqrt 2 * α) ^ 2 = 8 * α ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
          rw [h8]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end CleanIsometry

/-! ### The choice of the truncation degree -/

/-- Appendix E: with `L = max(1, ⌈log₂ x / 2⌉)` for `x ≥ 1`, `4^{-L} ≤ 1/x`, i.e. `r^{2L} ≤ 1/x` at
`r = 1/2`. -/
theorem truncation_choice (x : ℝ) (hx : 1 ≤ x) :
    ((1 / 2 : ℝ)) ^ (2 * max 1 ⌈Real.logb 2 x / 2⌉₊) ≤ 1 / x := by
  set L := max 1 ⌈Real.logb 2 x / 2⌉₊
  have hL : Real.logb 2 x ≤ 2 * L := by
    have h1 : Real.logb 2 x / 2 ≤ ⌈Real.logb 2 x / 2⌉₊ := Nat.le_ceil _
    have h2 : (⌈Real.logb 2 x / 2⌉₊ : ℝ) ≤ L := by exact_mod_cast le_max_right _ _
    linarith
  have hx0 : 0 < x := by linarith
  have hpow : x ≤ (2 : ℝ) ^ (2 * L) := by
    have := Real.rpow_le_rpow_left_iff (x := (2 : ℝ)) (by norm_num) |>.2 hL
    rw [Real.rpow_logb (by norm_num) (by norm_num) hx0] at this
    exact_mod_cast this
  rw [_root_.one_div_pow, one_div_le_one_div (by positivity) hx0]
  exact_mod_cast hpow

end LinearQuerySynthesis
