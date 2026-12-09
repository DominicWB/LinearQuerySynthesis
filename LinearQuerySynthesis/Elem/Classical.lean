/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Bennett
import LinearQuerySynthesis.Elem.QFT

/-!
# Phase oracles from Boolean circuits

A diagonal `±1` gate whose sign is a bit computed by a straight-line Boolean circuit (the reflections
about the ports, `1 - 2 P P†` for a basis embedding `P`, are of this form) is exact with elementary
gates: compute the bit onto a clean wire by Bennett's construction, apply `Z = T⁴`, and uncompute.

* `zW a`, `eval_zW`: `Z` on wire `a` as four `T` gates, the diagonal of `(-1)^{x_a}`.
* `phaseC pos k gs o a`, **`phaseC_mul_basisEmb`**: on states with clean work wires and `a` clean,
  the circuit is the diagonal of `(-1)^{f}` for `f` the output wire `o` of the circuit `gs`.
* `phaseC_impl`: the same as an exact implementation through an encoding with clean work wires.
* `length_phaseC_le`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- `Z` on wire `a`, as `T⁴`. -/
def zW (a : W) : ECirc W := [EG.T a, EG.T a, EG.T a, EG.T a]

theorem eval_zW (a : W) : (zW a).eval = diagonal fun x => sgn (x a) := by
  simp only [zW, ECirc.eval_cons, ECirc.eval_nil, Matrix.one_mul, EG.mat, onWire_mul]
  rw [show matT * matT * matT * matT = diagonal (fun c => sgn c) by
    simp only [matT, diagonal_mul_diagonal, tph_pow_four], onWire_diagonal]

@[simp] theorem length_zW (a : W) : (zW a).length = 4 := rfl

/-- **The phase oracle of a Boolean circuit**: compute the output wire `o` of `gs` onto the wire
`a`, apply `Z`, uncompute. -/
def phaseC (pos : ℕ → W) (k : ℕ) (gs : List Gt) (o : ℕ) (a : W) : ECirc W :=
  RCirc.lower (bennett pos k gs [(o, a)]) ++ zW a ++ RCirc.lower (bennett pos k gs [(o, a)])

theorem length_phaseC_le (pos : ℕ → W) (k : ℕ) (gs : List Gt) (o : ℕ) (a : W) :
    (phaseC pos k gs o a).length ≤ 2 * (19 * (4 * gs.length + 1)) + 4 := by
  have h1 := RCirc.length_lower_le (bennett pos k gs [(o, a)])
  have h2 := length_bennett_le pos k gs [(o, a)]
  simp only [List.length_singleton] at h2
  simp only [phaseC, List.length_append, length_zW]
  omega

/-- **The phase oracle on clean states**: the diagonal of `(-1)^{f(y)}`, `f(y)` the output wire `o`
of the circuit on the input wires of the state `e y`. -/
theorem phaseC_mul_basisEmb {pos : ℕ → W} {k : ℕ} {gs : List Gt} {o : ℕ} {a : W}
    (hinj : InjBelow pos (k + gs.length)) (hwf : WF k gs) (ho : o < k + gs.length)
    (ha : ∀ n, n < k + gs.length → pos n ≠ a) {Y : Type*} [Fintype Y] [DecidableEq Y]
    (e : Y → St W) (hclean : ∀ y, Clean pos k gs.length (e y)) (hea : ∀ y, e y a = 0) :
    (phaseC pos k gs o a).eval * basisEmb e =
      basisEmb e * diagonal fun y => sgn (run (fun i => e y (pos i)) k gs o) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, RCirc.perm (bennett pos k gs [(o, a)]) = σ := ⟨_, rfl⟩
  have hnd : ([(o, a)].map Prod.snd).Nodup := by simp
  have hout : ∀ p ∈ [(o, a)], p.1 < k + gs.length := by simp [ho]
  have htgt : ∀ p ∈ [(o, a)], ∀ n, n < k + gs.length → pos n ≠ p.2 := by
    simp only [List.mem_singleton, forall_eq]; exact ha
  -- one application of the Bennett permutation
  have hb : ∀ x : St W, Clean pos k gs.length x →
      σ x a = x a + run (fun i => x (pos i)) k gs o ∧ ∀ w, w ≠ a → σ x w = x w := by
    intro x hx
    obtain ⟨h1, h2⟩ := bennett_spec hinj hwf hnd hout htgt hx
    rw [hσ] at h1 h2
    exact ⟨h1 (o, a) (List.mem_singleton_self _), fun w hw => h2 w (by simp [Ne.symm hw])⟩
  -- the clean condition and the inputs survive
  have hcl : ∀ x : St W, Clean pos k gs.length x → Clean pos k gs.length (σ x) := by
    intro x hx n hn1 hn2
    rw [(hb x hx).2 _ (ha n (by omega)), hx n hn1 hn2]
  have hrun : ∀ x : St W, Clean pos k gs.length x →
      run (fun i => σ x (pos i)) k gs o = run (fun i => x (pos i)) k gs o := by
    intro x hx
    exact run_congr hwf (fun i hi => (hb x hx).2 _ (ha i (by omega))) o ho
  -- applying the Bennett permutation twice restores a clean state
  have hσσ : ∀ x : St W, Clean pos k gs.length x → x a = 0 → σ (σ x) = x := by
    intro x hx hxa
    funext w
    by_cases hw : w = a
    · subst hw
      rw [(hb (σ x) (hcl x hx)).1, hrun x hx, (hb x hx).1, hxa, zero_add, ← two_mul]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]
    · rw [(hb (σ x) (hcl x hx)).2 w hw, (hb x hx).2 w hw]
  have hval : ∀ y, σ (e y) a = run (fun i => e y (pos i)) k gs o := by
    intro y; rw [(hb (e y) (hclean y)).1, hea y, zero_add]
  rw [phaseC, ECirc.eval_append, ECirc.eval_append, RCirc.eval_lower, hσ, eval_zW,
    Matrix.mul_assoc, Matrix.mul_assoc, permMat_mul_basisEmb, diagonal_mul_basisEmb,
    ← Matrix.mul_assoc, permMat_mul_basisEmb]
  congr 1
  · congr 1; funext y; exact hσσ (e y) (hclean y) (hea y)
  · congr 1; funext y; rw [hval]

/-- **The phase oracle as an exact implementation**: through an encoding whose codes have clean work
wires and a clean wire `a`, the circuit implements the diagonal of `(-1)^{f}`. -/
theorem phaseC_impl {pos : ℕ → W} {k : ℕ} {gs : List Gt} {o : ℕ} {a : W}
    (hinj : InjBelow pos (k + gs.length)) (hwf : WF k gs) (ho : o < k + gs.length)
    (ha : ∀ n, n < k + gs.length → pos n ≠ a) {Y : Type*} [Fintype Y] [DecidableEq Y]
    (E : Enc Y W) (hclean : ∀ y, Clean pos k gs.length (E.enc y)) (hea : ∀ y, E.enc y a = 0)
    (f : Y → ZMod 2) (hf : ∀ y, run (fun i => E.enc y (pos i)) k gs o = f y) :
    Impl E (phaseC pos k gs o a).eval (diagonal fun y => sgn (f y)) 0 := by
  refine Impl.of_eq ?_
  rw [Enc.emb, phaseC_mul_basisEmb hinj hwf ho ha E.enc hclean hea]
  congr 2; funext y; rw [hf]

end Elem

end LinearQuerySynthesis
