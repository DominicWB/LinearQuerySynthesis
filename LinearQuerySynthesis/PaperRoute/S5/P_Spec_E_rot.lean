/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Appendix F, Theorem F.1: the flag rotation on the data states (`Spec_E_rot`)

Block E (rotation) of the proof of Theorem F.1
(the flag rotation "can be approximated by fixed-precision rotations"), with the orthogonality ("errors for different columns occupy orthogonal subspaces").

* `ERot.norm_le_of_blocks`: a matrix whose entries are those of `D` inside blocks, with the rows
  of one block read injectively and the columns of one block read injectively, has norm at most
  `‖D‖` (sum of squares over the blocks).
* The relabelled rotation acts on the wires `rotEmb` of the low bits of the scaled entry, the flag
  and the rotation scratch (`Circ.eval_relabel`, `ERot.rotT_mul_JW_apply`), and the target
  `JW * rotBlock` acts the same way with `rotOut` (`ERot.JW_mul_rotBlock_apply`), so the error
  operator has, on the block of the wires outside the range of `rotEmb` (which carry `λ`, `j`,
  `a` and the data), the entries of `rot.eval * rotIn - rotOut` at the value word and the flag
  of the column.
* `Spec_E_rot_holds`: the blocks are distinct for distinct `(λ, j, a)` (`k ≤ 2^m`). The flag is a
  rotation wire, so the two flag values for fixed `(λ, j, a)` occupy the same block; their columns
  are distinguished within that block by the flag (the column index is the value word and the
  flag). Hence the error is at most `‖rot.eval * rotIn - rotOut‖ ≤ ξ`, also for a coherent flag
  input.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

namespace Col

open Matrix Gates

namespace ERot

/-! ### Sum-of-squares bounds for the operator norm -/

section Norms

variable {α β γ δ K : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype K]
  [DecidableEq β] [DecidableEq δ] [DecidableEq K]

/-- `∑ᵢ ‖(B x)ᵢ‖² ≤ ‖B‖² ∑ᵢ ‖xᵢ‖²`. -/
theorem sum_sq_mulVec_le (B : Matrix γ δ ℂ) (x : δ → ℂ) :
    ∑ i, ‖(B *ᵥ x) i‖ ^ 2 ≤ ‖B‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have h := ((toEuclideanLin (𝕜 := ℂ) (m := γ) (n := δ)).trans
    LinearMap.toContinuousLinearMap B).le_opNorm (WithLp.toLp 2 x)
  have h1 : _ = ∑ i, ‖(B *ᵥ x) i‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq (((toEuclideanLin (𝕜 := ℂ) (m := γ) (n := δ)).trans
      LinearMap.toContinuousLinearMap B) (WithLp.toLp 2 x))
  have h2 : _ = ∑ i, ‖x i‖ ^ 2 := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x : EuclideanSpace ℂ δ)
  rw [← Matrix.l2_opNorm_def] at h
  rw [← h1, ← h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The converse: a sum-of-squares bound on every vector bounds the operator norm. -/
theorem norm_le_of_sum_sq (B : Matrix α β ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : β → ℂ, ∑ i, ‖(B *ᵥ x) i‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖x i‖ ^ 2) : ‖B‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h (WithLp.ofLp v)

/-- **Block-diagonal norm bound** (errors for different labels lie in orthogonal
subspaces). If `E x p` vanishes unless the row `x` and the column `p` lie in the same block
(`κ x = ρ p`), and equals `D (φ x) (ψ p)` there, with `φ` injective on the rows of a block and `ψ`
injective on the columns of a block, then `‖E‖ ≤ ‖D‖`: a vector `u` splits into its blocks `u_k`,
`E u` on block `k` is a restriction of `D u_k`, and the squares add up. -/
theorem norm_le_of_blocks (E : Matrix α β ℂ) (D : Matrix γ δ ℂ) (κ : α → K) (φ : α → γ)
    (ρ : β → K) (ψ : β → δ) (hφ : ∀ x x', κ x = κ x' → φ x = φ x' → x = x')
    (hψ : ∀ p p', ρ p = ρ p' → ψ p = ψ p' → p = p')
    (hE : ∀ x p, E x p = if κ x = ρ p then D (φ x) (ψ p) else 0) :
    ‖E‖ ≤ ‖D‖ := by
  classical
  refine norm_le_of_sum_sq E (norm_nonneg D) fun u => ?_
  -- the block `k` of `u`, read through `ψ`
  set U : K → δ → ℂ := fun k d => ∑ p, if ρ p = k ∧ ψ p = d then u p else 0 with hU
  -- on block `κ x`, `E u` is `D` applied to the block of `u`
  have hEu : ∀ x, (E *ᵥ u) x = (D *ᵥ U (κ x)) (φ x) := by
    intro x
    simp only [Matrix.mulVec, dotProduct, hE, hU, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hx : κ x = ρ p
    · simp [hx]
    · simp [hx, Ne.symm hx]
  -- the squares of the blocks of `u` add up to those of `u`
  have hUq : ∀ k d, ‖U k d‖ ^ 2 = ∑ p, if ρ p = k ∧ ψ p = d then ‖u p‖ ^ 2 else 0 := by
    intro k d
    by_cases hex : ∃ p₀, ρ p₀ = k ∧ ψ p₀ = d
    · obtain ⟨p₀, h1, h2⟩ := hex
      have hs : ∀ p, (ρ p = k ∧ ψ p = d) ↔ p = p₀ := fun p =>
        ⟨fun e => hψ p p₀ (e.1.trans h1.symm) (e.2.trans h2.symm), fun e => e ▸ ⟨h1, h2⟩⟩
      simp only [hU, hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hs : ∀ p, ¬ (ρ p = k ∧ ψ p = d) := fun p e => hex ⟨p, e⟩
      simp [hU, hs]
  calc ∑ x, ‖(E *ᵥ u) x‖ ^ 2 = ∑ x, ‖(D *ᵥ U (κ x)) (φ x)‖ ^ 2 := by simp only [hEu]
    _ ≤ ∑ q : K × γ, ‖(D *ᵥ U q.1) q.2‖ ^ 2 := by
        rw [← Finset.sum_image (f := fun q : K × γ => ‖(D *ᵥ U q.1) q.2‖ ^ 2)
          (g := fun x => (κ x, φ x)) (fun x _ x' _ e => hφ x x' (congrArg Prod.fst e)
            (congrArg Prod.snd e))]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = ∑ k, ∑ c, ‖(D *ᵥ U k) c‖ ^ 2 := Fintype.sum_prod_type _
    _ ≤ ∑ k, ‖D‖ ^ 2 * ∑ d, ‖U k d‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => sum_sq_mulVec_le D (U k)
    _ = ‖D‖ ^ 2 * ∑ p, ‖u p‖ ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [hUq]
        have hk : ∀ k : K, (∑ d : δ, ∑ p : β, if ρ p = k ∧ ψ p = d then ‖u p‖ ^ 2 else 0) =
            ∑ p, if ρ p = k then ‖u p‖ ^ 2 else 0 := by
          intro k
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hpk : ρ p = k <;> simp [hpk]
        rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Norms

/-! ### Wires off the range of an injection -/

section Mask

variable {W W' : Type*}

/-- `x` agrees with `y` on the wires outside the range of `f`: the condition of `liftMat`. -/
def Agree (f : W → W') (x y : W' → Bool) : Prop := ∀ w', (∀ w, f w ≠ w') → x w' = y w'

open Classical in
/-- The wires of `x` outside the range of `f` (the wires in the range set to zero). -/
noncomputable def mask (f : W → W') (x : W' → Bool) : W' → Bool :=
  fun w' => if ∃ w, f w = w' then false else x w'

theorem mask_eq_iff (f : W → W') (x y : W' → Bool) : mask f x = mask f y ↔ Agree f x y := by
  constructor
  · intro e w' hw
    have hn : ¬ ∃ w, f w = w' := fun ⟨w, hw'⟩ => hw w hw'
    have := congrFun e w'
    simpa only [mask, hn, ite_false] using this
  · intro e
    funext w'
    by_cases hr : ∃ w, f w = w'
    · simp only [mask, hr, ite_true]
    · have hw : ∀ w, f w ≠ w' := fun w hw => hr ⟨w, hw⟩
      simp only [mask, hr, ite_false, e w' hw]

theorem eq_of_agree {f : W → W'} {x y : W' → Bool} (h : Agree f x y) (h' : x ∘ f = y ∘ f) :
    x = y := by
  funext w'
  by_cases hr : ∃ w, f w = w'
  · obtain ⟨w, rfl⟩ := hr
    exact congrFun h' w
  · exact h w' fun w hw => hr ⟨w, hw⟩

end Mask

/-! ### The rotation wires -/

section Rot

variable {b k s h m P t wM wR wP : ℕ}

theorem rotEmb_inj : Function.Injective (rotEmb : RW P wR → Wire b s h m P t wM wR wP) := by
  rintro (⟨x₁, x₂⟩ | ⟨⟩ | x) (⟨y₁, y₂⟩ | ⟨⟩ | y) e <;>
    simp_all [rotEmb, wWd, wFlag, wRotS, wk, Fin.ext_iff]

/-- The column of the data states `JW`, with the data depending on `(λ, j, a)`. -/
def st (wd : Lab b k → (Fin m → Bool) → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Lab b k → (Fin m → Bool) → Fin s → CWord (P + 2) → Bool) (p : Sm b k m) :
    Wire b s h m P t wM wR wP → Bool :=
  mkState p.1.1 (binCode m p.1.2) p.2.1 p.2.2 (wd p.1 p.2.1) (pw p.1 p.2.1)

/-- The clean input of the rotation circuit with value word `v` and flag `f`. -/
def rIn (v : CWord (P + 2) → Bool) (f : Bool) : RW P wR → Bool :=
  Sum.elim v (Sum.elim (fun _ => f) (zeros (Fin wR)))

/-- The rotation wires of a data state: the low bits of the scaled entry, the flag, zero scratch. -/
theorem st_comp_rotEmb (wd : Lab b k → (Fin m → Bool) → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Lab b k → (Fin m → Bool) → Fin s → CWord (P + 2) → Bool) (p : Sm b k m) :
    (st wd pw p : Wire b s h m P t wM wR wP → Bool) ∘ rotEmb =
      rIn (P := P) (wR := wR) (lowBits (wd p.1 p.2.1 rYs)) p.2.2 := by
  funext r
  rcases r with c | ⟨⟩ | i <;> rfl

/-- Two data states of one block (different flags) agree off the rotation wires. -/
theorem st_agree (wd : Lab b k → (Fin m → Bool) → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Lab b k → (Fin m → Bool) → Fin s → CWord (P + 2) → Bool) (l : Lab b k)
    (a : Fin m → Bool) (f f' : Bool) :
    Agree (rotEmb : RW P wR → Wire b s h m P t wM wR wP) (st wd pw (l, (a, f)))
      (st wd pw (l, (a, f'))) := by
  intro w' hw
  have hfl : w' ≠ wFlag := fun e => hw (Sum.inr (Sum.inl ())) e.symm
  rcases w' with i | i | i | ω
  · rfl
  · rfl
  · rfl
  · rcases ω with ⟨⟩ | ω
    · exact absurd rfl hfl
    · rfl

/-- `rotOut` is `rotIn` followed by the flag rotation of the value word. -/
theorem rotOut_eq_sum (z : RW P wR → Bool) (v : CWord (P + 2) → Bool) (f : Bool) :
    rotOut P wR z (v, f) =
      ∑ f' : Bool, rotIn P wR z (v, f') * flagRot (cwVal (P + 2) P v) f' f := by
  have hz : ∀ f' : Bool, (z = Sum.elim v (Sum.elim (fun _ => f') (zeros (Fin wR)))) ↔
      ((fun c => z (Sum.inl c)) = v ∧ (fun i => z (Sum.inr (Sum.inr i))) = zeros (Fin wR)) ∧
        z (Sum.inr (Sum.inl ())) = f' := by
    intro f'
    constructor
    · rintro rfl; exact ⟨⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      funext r
      rcases r with c | ⟨⟩ | i
      · exact congrFun h1 c
      · exact h3
      · exact congrFun h2 i
  simp only [rotOut, rotIn, Matrix.of_apply, hz, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs <;> simp

end Rot

/-! ### The error operator on the data states -/

section Error

variable {b k s h m P t wM wR wP : ℕ}

/-- The relabelled rotation on a data state: on the block of the wires off `rotEmb`, the rotation
circuit on its clean input with the value word of the block (`Circ.eval_relabel`). -/
theorem rotT_mul_JW_apply (rot : Circ (RW P wR))
    (wd : Lab b k → (Fin m → Bool) → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Lab b k → (Fin m → Bool) → Fin s → CWord (P + 2) → Bool)
    (x : Wire b s h m P t wM wR wP → Bool) (p : Sm b k m) :
    ((rotT rot : Circ (Wire b s h m P t wM wR wP)).eval *
        (JW (fun p => wd p.1 p.2.1) (fun p => pw p.1 p.2.1) :
          Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ)) x p =
      if mask rotEmb x = mask rotEmb (st wd pw p) then
        (rot.eval * rotIn P wR) (x ∘ rotEmb) (lowBits (wd p.1 p.2.1 rYs), p.2.2) else 0 := by
  rw [rotT, Circ.eval_relabel rotEmb_inj]
  simp only [Matrix.mul_apply, JW, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [liftMat, Matrix.of_apply]
  refine if_congr (mask_eq_iff _ _ _).symm ?_ rfl
  simp only [rotIn, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact congrArg (rot.eval (x ∘ rotEmb)) (st_comp_rotEmb wd pw p)

/-- The block rotation on a data state: on the block of the wires off `rotEmb`, the ideal output
`rotOut` with the value word of the block. -/
theorem JW_mul_rotBlock_apply
    (wd : Lab b k → (Fin m → Bool) → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Lab b k → (Fin m → Bool) → Fin s → CWord (P + 2) → Bool)
    (x : Wire b s h m P t wM wR wP → Bool) (p : Sm b k m) :
    ((JW (fun p => wd p.1 p.2.1) (fun p => pw p.1 p.2.1) :
          Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) *
        rotBlock (fun l a => cwVal (P + 2) P (lowBits (wd l a rYs)))) x p =
      if mask rotEmb x = mask rotEmb (st wd pw p) then
        rotOut P wR (x ∘ rotEmb) (lowBits (wd p.1 p.2.1 rYs), p.2.2) else 0 := by
  obtain ⟨l, a, fl⟩ := p
  set amp : Lab b k → (Fin m → Bool) → ℂ := fun l a => cwVal (P + 2) P (lowBits (wd l a rYs))
    with hamp
  -- the sum over the columns collapses to the block `(l, a)`
  have hsum : ∀ G : Sm b k m → ℂ, (∑ p', G p' * rotBlock amp p' (l, (a, fl))) =
      ∑ f' : Bool, G (l, (a, f')) * flagRot (amp l a) f' fl := by
    intro G
    rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp [rotBlock]
      · intro a' _ ha'; simp [rotBlock, ha']
      · simp
    · intro l' _ hl'; simp [rotBlock, hl']
    · simp
  rw [Matrix.mul_apply, hsum, rotOut_eq_sum]
  by_cases hA : mask rotEmb x = mask rotEmb (st wd pw (l, (a, fl)))
  · rw [ite_eq_left hA]
    refine Finset.sum_congr rfl fun f' _ => ?_
    congr 1
    simp only [JW, rotIn, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro rfl; exact st_comp_rotEmb wd pw (l, (a, f'))
    · intro e
      exact eq_of_agree (fun w' hw => ((mask_eq_iff _ _ _).1 hA w' hw).trans
        (st_agree wd pw l a fl f' w' hw)) (e.trans (st_comp_rotEmb wd pw (l, (a, f'))).symm)
  · rw [ite_eq_right hA]
    refine Finset.sum_eq_zero fun f' _ => ?_
    simp only [JW, Matrix.of_apply]
    rw [ite_eq_right, zero_mul]
    rintro rfl
    exact hA ((mask_eq_iff _ _ _).2 (st_agree wd pw l a f' fl))

end Error

end ERot

open ERot in
/-- **Block E (rotation)**, the flag rotation of Eq. (F.18) on the labelled inputs of Eq. (F.1):
the relabelled rotation circuit is within `ξ` of the block rotation on the data states. The error operator is block diagonal over the wires
off the rotation wires (which carry `λ`, `j`, `a` and the data), with the error of the rotation
circuit at the value word of each block (`rotT_mul_JW_apply`, `JW_mul_rotBlock_apply`), so its
norm is at most that of `rot.eval * rotIn - rotOut` (`norm_le_of_blocks`). The two flag values
for fixed `(λ, j, a)` lie in the same block and are distinguished within it by the column index
(the value word and the flag). -/
theorem Spec_E_rot_holds : Spec_E_rot := by
  intro b k s h m P t wM wR wP rot ξ wd pw hk hrot
  refine le_trans ?_ hrot
  refine norm_le_of_blocks _ (rot.eval * rotIn P wR - rotOut P wR) (mask rotEmb) (· ∘ rotEmb)
    (fun p => mask rotEmb (st wd pw p)) (fun p => (lowBits (wd p.1 p.2.1 rYs), p.2.2))
    ?_ ?_ ?_
  · intro x x' e1 e2
    exact eq_of_agree ((mask_eq_iff _ _ _).1 e1) e2
  · -- the label, the column code and the output index are read off the wires outside `rotEmb`
    rintro ⟨⟨l, j⟩, a, fl⟩ ⟨⟨l', j'⟩, a', fl'⟩ e1 e2
    have hA := (mask_eq_iff _ _ _).1 e1
    have hoff : ∀ w' : Wire b s h m P t wM wR wP,
        (∃ i, w' = Sum.inl i) ∨ (∃ i, w' = Sum.inr (Sum.inl i)) ∨
          (∃ i, w' = Sum.inr (Sum.inr (Sum.inl i))) → ∀ r, rotEmb r ≠ w' := by
      rintro w' (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩) (c | ⟨⟩ | r) e <;>
        simp [rotEmb, wWd, wFlag, wRotS, wk] at e
    have h1 : l = l' := funext fun i => hA (Sum.inl i) (hoff _ (Or.inl ⟨i, rfl⟩))
    have h2 : binCode m j = binCode m j' := funext fun i =>
      hA (Sum.inr (Sum.inl i)) (hoff _ (Or.inr (Or.inl ⟨i, rfl⟩)))
    have h3 : a = a' := funext fun i =>
      hA (Sum.inr (Sum.inr (Sum.inl i))) (hoff _ (Or.inr (Or.inr ⟨i, rfl⟩)))
    have h4 : fl = fl' := congrArg Prod.snd e2
    have hj : j = j' := Fin.ext (binCode_injective (j.2.trans_le hk) (j'.2.trans_le hk) h2)
    subst h1 h3 h4 hj
    rfl
  · intro x p
    rw [Matrix.sub_apply, rotT_mul_JW_apply, JW_mul_rotBlock_apply]
    by_cases hA : mask rotEmb x = mask rotEmb (st wd pw p)
    · rw [ite_eq_left hA, ite_eq_left hA, ite_eq_left hA, Matrix.sub_apply]
    · rw [ite_eq_right hA, ite_eq_right hA, ite_eq_right hA, sub_zero]

end Col

end Sec6

end LinearQuerySynthesis
