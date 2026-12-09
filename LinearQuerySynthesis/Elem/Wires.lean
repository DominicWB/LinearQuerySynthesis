/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Rev

/-!
# Relabelling the wires of an elementary circuit

* `onWire_apply`: the entries of a one-qubit gate.
* `EG.map`, `ECirc.map`: relabel the wires along a function.
* `sumSt : St (A ⊕ B) ≃ St A × St B`. **`ECirc.eval_map_inl`**, **`ECirc.eval_map_inr`**: a circuit on
  the left (right) wires of `A ⊕ B` is the Kronecker product with the identity on the other wires.
* `stMap e : St W ≃ St V` for `e : V ≃ W`; **`ECirc.eval_map_equiv`**: relabelling along an
  equivalence conjugates the matrix.
-/

open scoped Matrix Kronecker

namespace LinearQuerySynthesis

namespace Elem

open Matrix

variable {W : Type*} [DecidableEq W] [Fintype W]

theorem ctrlW_apply (i : W) (F : Rest i → Matrix (ZMod 2) (ZMod 2) ℂ) (x y : St W) :
    ctrlW i F x y = if ∀ w, w ≠ i → x w = y w then F (fun w => x w.1) (x i) (y i) else 0 := by
  unfold ctrlW
  rw [submatrix_apply, ctrl_apply]
  have : (split i x).1 = (split i y).1 ↔ ∀ w, w ≠ i → x w = y w := by
    simp only [split_apply_fst]
    constructor
    · intro h w hw; exact congrFun h ⟨w, hw⟩
    · intro h; funext w; exact h w.1 w.2
  by_cases h : ∀ w, w ≠ i → x w = y w
  · rw [ite_eq_left (this.2 h), ite_eq_left h]; rfl
  · rw [ite_eq_right (fun h' => h (this.1 h')), ite_eq_right h]

theorem onWire_apply (i : W) (g : Matrix (ZMod 2) (ZMod 2) ℂ) (x y : St W) :
    onWire i g x y = if ∀ w, w ≠ i → x w = y w then g (x i) (y i) else 0 :=
  ctrlW_apply i _ x y

theorem permMat_apply {S : Type*} [Fintype S] [DecidableEq S] (σ : Equiv.Perm S) (x y : S) :
    permMat σ x y = if x = σ y then 1 else 0 := rfl

/-! ### Relabelling -/

namespace EG

/-- Relabel the wires of a gate. -/
def map {W' : Type*} (f : W → W') : EG W → EG W'
  | H i => H (f i)
  | T i => T (f i)
  | Tdg i => Tdg (f i)
  | CNOT c t => CNOT (f c) (f t)

end EG

/-- Relabel the wires of a circuit. -/
def ECirc.map {W' : Type*} (f : W → W') (c : ECirc W) : ECirc W' := List.map (EG.map f) c

@[simp] theorem ECirc.length_map {W' : Type*} (f : W → W') (c : ECirc W) :
    (c.map f).length = c.length := List.length_map _

variable {A B : Type*} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]

/-- The basis states of `A ⊕ B` as pairs. -/
def sumSt (A B : Type*) : St (A ⊕ B) ≃ St A × St B := Equiv.sumArrowEquivProdArrow A B (ZMod 2)

@[simp] theorem sumSt_apply_fst (x : St (A ⊕ B)) : (sumSt A B x).1 = x ∘ Sum.inl := rfl

@[simp] theorem sumSt_apply_snd (x : St (A ⊕ B)) : (sumSt A B x).2 = x ∘ Sum.inr := rfl

theorem st_sum_eq_iff (x y : St (A ⊕ B)) :
    x = y ↔ x ∘ Sum.inl = y ∘ Sum.inl ∧ x ∘ Sum.inr = y ∘ Sum.inr := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; funext w
    rcases w with a | b
    · exact congrFun h1 a
    · exact congrFun h2 b

/-- The cnot permutation on relabelled wires. -/
theorem cnotPerm_map_inl (c t : A) (y : St (A ⊕ B)) :
    cnotPerm (Sum.inl c : A ⊕ B) (Sum.inl t) y ∘ Sum.inl = cnotPerm c t (y ∘ Sum.inl) ∧
      cnotPerm (Sum.inl c : A ⊕ B) (Sum.inl t) y ∘ Sum.inr = y ∘ Sum.inr := by
  by_cases h : c = t
  · subst h; simp [cnotPerm]
  · have h' : (Sum.inl c : A ⊕ B) ≠ Sum.inl t := fun e => h (Sum.inl_injective e)
    rw [cnotPerm_apply h', cnotPerm_apply h]
    constructor
    · funext a
      simp only [Function.comp_apply, Function.update_apply, Sum.inl.injEq]
    · funext b
      simp only [Function.comp_apply, Function.update_apply, reduceCtorEq, ite_false]

theorem cnotPerm_map_inr (c t : B) (y : St (A ⊕ B)) :
    cnotPerm (Sum.inr c : A ⊕ B) (Sum.inr t) y ∘ Sum.inr = cnotPerm c t (y ∘ Sum.inr) ∧
      cnotPerm (Sum.inr c : A ⊕ B) (Sum.inr t) y ∘ Sum.inl = y ∘ Sum.inl := by
  by_cases h : c = t
  · subst h; simp [cnotPerm]
  · have h' : (Sum.inr c : A ⊕ B) ≠ Sum.inr t := fun e => h (Sum.inr_injective e)
    rw [cnotPerm_apply h', cnotPerm_apply h]
    constructor
    · funext a
      simp only [Function.comp_apply, Function.update_apply, Sum.inr.injEq]
    · funext b
      simp only [Function.comp_apply, Function.update_apply, reduceCtorEq, ite_false]

theorem onWire_map_inl (i : A) (g : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (onWire (Sum.inl i : A ⊕ B) g) =
      (onWire i g ⊗ₖ (1 : Matrix (St B) (St B) ℂ)).submatrix (sumSt A B) (sumSt A B) := by
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply, onWire_apply, sumSt_apply_fst, sumSt_apply_snd,
    Function.comp_apply, one_apply]
  have e1 : (∀ w, w ≠ (Sum.inl i : A ⊕ B) → x w = y w) ↔
      (∀ a, a ≠ i → x (Sum.inl a) = y (Sum.inl a)) ∧ x ∘ Sum.inr = y ∘ Sum.inr := by
    constructor
    · intro h
      exact ⟨fun a ha => h _ (fun e => ha (Sum.inl_injective e)),
        funext fun b => h _ (by simp)⟩
    · rintro ⟨h1, h2⟩ w hw
      rcases w with a | b
      · exact h1 a (fun e => hw (by rw [e]))
      · exact congrFun h2 b
  simp only [e1]
  by_cases h1 : ∀ a, a ≠ i → x (Sum.inl a) = y (Sum.inl a) <;>
    by_cases h2 : x ∘ Sum.inr = y ∘ Sum.inr <;> simp [h1, h2]

theorem onWire_map_inr (i : B) (g : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (onWire (Sum.inr i : A ⊕ B) g) =
      ((1 : Matrix (St A) (St A) ℂ) ⊗ₖ onWire i g).submatrix (sumSt A B) (sumSt A B) := by
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply, onWire_apply, sumSt_apply_fst, sumSt_apply_snd,
    Function.comp_apply, one_apply]
  have e1 : (∀ w, w ≠ (Sum.inr i : A ⊕ B) → x w = y w) ↔
      x ∘ Sum.inl = y ∘ Sum.inl ∧ (∀ b, b ≠ i → x (Sum.inr b) = y (Sum.inr b)) := by
    constructor
    · intro h
      exact ⟨funext fun a => h _ (by simp), fun b hb => h _ (fun e => hb (Sum.inr_injective e))⟩
    · rintro ⟨h1, h2⟩ w hw
      rcases w with a | b
      · exact congrFun h1 a
      · exact h2 b (fun e => hw (by rw [e]))
  simp only [e1]
  by_cases h1 : x ∘ Sum.inl = y ∘ Sum.inl <;>
    by_cases h2 : ∀ b, b ≠ i → x (Sum.inr b) = y (Sum.inr b) <;> simp [h1, h2]

theorem EG.mat_map_inl (g : EG A) :
    (g.map (Sum.inl : A → A ⊕ B)).mat =
      (g.mat ⊗ₖ (1 : Matrix (St B) (St B) ℂ)).submatrix (sumSt A B) (sumSt A B) := by
  cases g with
  | H i => exact onWire_map_inl i _
  | T i => exact onWire_map_inl i _
  | Tdg i => exact onWire_map_inl i _
  | CNOT c t =>
    ext x y
    simp only [EG.map, EG.mat, submatrix_apply, kroneckerMap_apply, permMat_apply, sumSt_apply_fst,
      sumSt_apply_snd, one_apply]
    obtain ⟨h1, h2⟩ := cnotPerm_map_inl (B := B) c t y
    simp only [st_sum_eq_iff x, h1, h2]
    by_cases e1 : x ∘ Sum.inl = cnotPerm c t (y ∘ Sum.inl) <;>
      by_cases e2 : x ∘ Sum.inr = y ∘ Sum.inr <;> simp [e1, e2]

theorem EG.mat_map_inr (g : EG B) :
    (g.map (Sum.inr : B → A ⊕ B)).mat =
      ((1 : Matrix (St A) (St A) ℂ) ⊗ₖ g.mat).submatrix (sumSt A B) (sumSt A B) := by
  cases g with
  | H i => exact onWire_map_inr i _
  | T i => exact onWire_map_inr i _
  | Tdg i => exact onWire_map_inr i _
  | CNOT c t =>
    ext x y
    simp only [EG.map, EG.mat, submatrix_apply, kroneckerMap_apply, permMat_apply, sumSt_apply_fst,
      sumSt_apply_snd, one_apply]
    obtain ⟨h1, h2⟩ := cnotPerm_map_inr (A := A) c t y
    simp only [st_sum_eq_iff x, h1, h2]
    by_cases e1 : x ∘ Sum.inr = cnotPerm c t (y ∘ Sum.inr) <;>
      by_cases e2 : x ∘ Sum.inl = y ∘ Sum.inl <;> simp [e1, e2]

/-- **A circuit on the left wires** is the Kronecker product with the identity. -/
theorem ECirc.eval_map_inl (c : ECirc A) :
    (c.map (Sum.inl : A → A ⊕ B)).eval =
      (c.eval ⊗ₖ (1 : Matrix (St B) (St B) ℂ)).submatrix (sumSt A B) (sumSt A B) := by
  induction c with
  | nil => simp [ECirc.map, ECirc.eval, Matrix.submatrix_one_equiv]
  | cons g c ih =>
    rw [ECirc.map, List.map_cons, ECirc.eval_cons, ← ECirc.map, ih, EG.mat_map_inl,
      Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ECirc.eval_cons]

/-- **A circuit on the right wires** is the Kronecker product with the identity. -/
theorem ECirc.eval_map_inr (c : ECirc B) :
    (c.map (Sum.inr : B → A ⊕ B)).eval =
      ((1 : Matrix (St A) (St A) ℂ) ⊗ₖ c.eval).submatrix (sumSt A B) (sumSt A B) := by
  induction c with
  | nil => simp [ECirc.map, ECirc.eval, Matrix.submatrix_one_equiv]
  | cons g c ih =>
    rw [ECirc.map, List.map_cons, ECirc.eval_cons, ← ECirc.map, ih, EG.mat_map_inr,
      Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ECirc.eval_cons]

/-! ### Relabelling along an equivalence -/

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The basis states of `W` as basis states of `V`, along `e : V ≃ W`. -/
def stMap (e : V ≃ W) : St W ≃ St V where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext w; simp
  right_inv x := by funext v; simp

theorem EG.mat_map_equiv (e : V ≃ W) (g : EG V) :
    (g.map e).mat = g.mat.submatrix (stMap e) (stMap e) := by
  cases g with
  | H i | T i | Tdg i =>
    ext x y
    simp only [EG.map, EG.mat, submatrix_apply, onWire_apply, stMap, Equiv.coe_fn_mk,
      Function.comp_apply]
    have : (∀ w, w ≠ e i → x w = y w) ↔ ∀ v, v ≠ i → x (e v) = y (e v) := by
      constructor
      · intro h v hv; exact h _ (fun h' => hv (e.injective h'))
      · intro h w hw
        have := h (e.symm w) (fun h' => hw (by rw [← h']; simp))
        simpa using this
    by_cases h : ∀ v, v ≠ i → x (e v) = y (e v)
    · rw [ite_eq_left (this.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (this.1 h')), ite_eq_right h]
  | CNOT c t =>
    ext x y
    simp only [EG.map, EG.mat, submatrix_apply, permMat_apply, stMap, Equiv.coe_fn_mk]
    by_cases h : c = t
    · subst h; simp only [cnotPerm, dite_true, Equiv.Perm.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [ite_eq_right hxy, ite_eq_right (fun h' => hxy (by
          funext w; have := congrFun h' (e.symm w); simpa using this))]
    · have h' : e c ≠ e t := fun h' => h (e.injective h')
      rw [cnotPerm_apply h', cnotPerm_apply h]
      have : (x = Function.update y (e t) (y (e t) + y (e c))) ↔
          (x ∘ e = Function.update (y ∘ e) t ((y ∘ e) t + (y ∘ e) c)) := by
        constructor
        · rintro rfl; funext v
          simp only [Function.comp_apply, Function.update_apply, e.injective.eq_iff]
        · intro hx; funext w
          have := congrFun hx (e.symm w)
          simp only [Function.comp_apply, Equiv.apply_symm_apply, Function.update_apply] at this
          simp only [Function.update_apply]
          by_cases hw : w = e t
          · subst hw; simpa using this
          · rw [ite_eq_right hw]; rw [ite_eq_right (fun h'' => hw (by rw [← h'']; simp))] at this
            exact this
      by_cases hx : x = Function.update y (e t) (y (e t) + y (e c))
      · rw [ite_eq_left hx, ite_eq_left (this.1 hx)]
      · rw [ite_eq_right hx, ite_eq_right (fun h'' => hx (this.2 h''))]

/-- **Relabelling along an equivalence** conjugates the matrix. -/
theorem ECirc.eval_map_equiv (e : V ≃ W) (c : ECirc V) :
    (c.map e).eval = c.eval.submatrix (stMap e) (stMap e) := by
  induction c with
  | nil => simp [ECirc.map, ECirc.eval, Matrix.submatrix_one_equiv]
  | cons g c ih =>
    rw [ECirc.map, List.map_cons, ECirc.eval_cons, ← ECirc.map, ih, EG.mat_map_equiv,
      Matrix.submatrix_mul_equiv, ECirc.eval_cons]

end Elem

end LinearQuerySynthesis
