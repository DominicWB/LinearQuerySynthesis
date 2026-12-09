/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Wires

/-!
# Implementing matrices and word circuits by elementary circuits

* `Enc Y W`: an encoding of the register `Y` in the basis states of the wires `W`, with a decoding;
  `Enc.emb = basisEmb enc` is an isometry.
* `Impl E M G ε`: the matrix `M` on the wires implements `G` on `Y` to error `ε`,
  `‖M ι - ι G‖ ≤ ε`. `Impl.mul` (**the errors add**, for a unitary `M₂` and `‖G₁‖ ≤ 1`),
  `Impl.of_perm` (a permutation of basis states carrying codes to codes is exact).
* `wireLens tgt`: the `K` wires `tgt` as a bit sub-register of `St W`.
* `EOp T K W`: an elementary gate or a word lookup into wires; `EOps.eval G` the semantics with the
  words `G`, `EOps.gates` the number of elementary gates, `EOps.looks` the number of lookups.
* `LensEnc E L tgt`: the lens `L` of `Y` is stored literally on the wires `tgt`.
* `WImpl E e c ε`: the elementary word circuit `e` implements the word circuit `c` gate by gate.
  **`WImpl.bound`**: for every word assignment `G`, `‖eval e (E.words G) ι - ι c.evalW G‖ ≤ ε`,
  the words of the elementary circuit read through the decoding; `WImpl.looks_eq`: the same number
  of lookups.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Elem

open Matrix

variable {W : Type*} [DecidableEq W] [Fintype W]

/-! ### Encodings and implementations -/

/-- **An encoding of the register `Y`** in the basis states of the wires `W`. -/
structure Enc (Y W : Type*) where
  /-- The code of a basis state. -/
  enc : Y → St W
  /-- The decoding of a basis state of the wires. -/
  dec : St W → Y
  dec_enc : ∀ y, dec (enc y) = y

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

namespace Enc

theorem enc_injective (E : Enc Y W) : Function.Injective E.enc :=
  Function.LeftInverse.injective E.dec_enc

/-- The isometry of the encoding. -/
def emb (E : Enc Y W) : Matrix (St W) Y ℂ := basisEmb E.enc

theorem emb_isometry (E : Enc Y W) : E.embᴴ * E.emb = 1 := basisEmb_isometry E.enc_injective

theorem norm_emb_mul (E : Enc Y W) (A : Matrix Y Y ℂ) : ‖E.emb * A‖ = ‖A‖ := by
  have h1 : ‖(E.emb * A)ᴴ * (E.emb * A)‖ = ‖Aᴴ * A‖ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E.embᴴ, emb_isometry,
      Matrix.one_mul]
  rw [norm_conjTranspose_mul_self', norm_conjTranspose_mul_self'] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- The words on the wires: the words of the decoded register. -/
def words {T : Type*} {K : ℕ} (E : Enc Y W) (G : T → Y → Fin K → ZMod 2) :
    T → St W → Fin K → ZMod 2 := fun t x => G t (E.dec x)

end Enc

/-- **`M` implements `G` through the encoding `E` to error `ε`.** -/
def Impl (E : Enc Y W) (M : Matrix (St W) (St W) ℂ) (G : Matrix Y Y ℂ) (ε : ℝ) : Prop :=
  ‖M * E.emb - E.emb * G‖ ≤ ε

namespace Impl

variable {E : Enc Y W}

theorem mono {M : Matrix (St W) (St W) ℂ} {G : Matrix Y Y ℂ} {ε ε' : ℝ} (h : Impl E M G ε)
    (hε : ε ≤ ε') : Impl E M G ε' := h.trans hε

theorem nonneg {M : Matrix (St W) (St W) ℂ} {G : Matrix Y Y ℂ} {ε : ℝ} (h : Impl E M G ε) :
    0 ≤ ε := (norm_nonneg _).trans h

/-- **The errors add.** -/
theorem mul {M₁ M₂ : Matrix (St W) (St W) ℂ} {G₁ G₂ : Matrix Y Y ℂ} {ε₁ ε₂ : ℝ}
    (h₁ : Impl E M₁ G₁ ε₁) (h₂ : Impl E M₂ G₂ ε₂) (hM₂ : M₂ ∈ unitaryGroup (St W) ℂ)
    (hG₁ : ‖G₁‖ ≤ 1) : Impl E (M₂ * M₁) (G₂ * G₁) (ε₁ + ε₂) := by
  have e : M₂ * M₁ * E.emb - E.emb * (G₂ * G₁) =
      M₂ * (M₁ * E.emb - E.emb * G₁) + (M₂ * E.emb - E.emb * G₂) * G₁ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  unfold Impl
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_unitary_mul hM₂]; exact h₁
  · refine (norm_mul_le' _ _).trans ?_
    calc ‖M₂ * E.emb - E.emb * G₂‖ * ‖G₁‖ ≤ ε₂ * 1 :=
          mul_le_mul h₂ hG₁ (norm_nonneg _) (h₂.trans' (norm_nonneg _))
      _ = ε₂ := mul_one _

theorem of_eq {M : Matrix (St W) (St W) ℂ} {G : Matrix Y Y ℂ} (h : M * E.emb = E.emb * G) :
    Impl E M G 0 := by
  unfold Impl; rw [h, sub_self, norm_zero]

theorem one : Impl E 1 1 0 := of_eq (by rw [Matrix.one_mul, Matrix.mul_one])

/-- **A permutation of basis states carrying codes to codes is exact.** -/
theorem of_perm {τ : Equiv.Perm (St W)} {σ : Equiv.Perm Y} (h : ∀ y, τ (E.enc y) = E.enc (σ y)) :
    Impl E (permMat τ) (permMat σ) 0 := by
  refine of_eq ?_
  ext x y
  simp only [Enc.emb, basisEmb, mul_apply, permMat, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (E.enc y), Finset.sum_eq_single (σ y)]
  · simp only [ite_true, h y]
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

end Impl

/-! ### Wire lenses and elementary word circuits -/

variable {K : ℕ}

/-- **The `K` wires `tgt` as a bit sub-register.** -/
def wireLens (tgt : Fin K ↪ W) : BitLens (St W) K where
  get x k := x (tgt k)
  set x v w := if h : ∃ k, tgt k = w then v (tgt.invOfMemRange ⟨w, h⟩) else x w
  get_set x v := by
    funext k
    dsimp only
    rw [dite_eq_left ⟨k, rfl⟩, Function.Embedding.right_inv_of_invOfMemRange]
  set_get x := by
    funext w
    dsimp only
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      rw [Function.Embedding.right_inv_of_invOfMemRange]
    · rfl
  set_set x v v' := by
    funext w
    dsimp only
    split_ifs <;> rfl

theorem wireLens_get (tgt : Fin K ↪ W) (x : St W) (k : Fin K) :
    (wireLens tgt).get x k = x (tgt k) := rfl

theorem wireLens_set_tgt (tgt : Fin K ↪ W) (x : St W) (v : Fin K → ZMod 2) (k : Fin K) :
    (wireLens tgt).set x v (tgt k) = v k := by
  simp only [wireLens]
  rw [dite_eq_left ⟨k, rfl⟩, Function.Embedding.right_inv_of_invOfMemRange]

theorem wireLens_set_of_not {tgt : Fin K ↪ W} {w : W} (h : ∀ k, tgt k ≠ w) (x : St W)
    (v : Fin K → ZMod 2) : (wireLens tgt).set x v w = x w := by
  simp only [wireLens]
  rw [dite_eq_right (fun ⟨k, hk⟩ => h k hk)]

/-- **An elementary operation**: an elementary gate or a word lookup into `K` wires. -/
inductive EOp (T : Type*) (K : ℕ) (W : Type*) where
  /-- An elementary gate. -/
  | g (e : EG W)
  /-- The lookup of the word of tag `t`, XORed into the wires `tgt`. -/
  | look (t : T) (tgt : Fin K ↪ W)

variable {T : Type*}

namespace EOps

/-- The semantics of a list of elementary operations, the first applied first. -/
noncomputable def eval (G : T → St W → Fin K → ZMod 2) : List (EOp T K W) → Matrix (St W) (St W) ℂ
  | [] => 1
  | .g e :: os => eval G os * e.mat
  | .look t tgt :: os => eval G os * permMat ((wireLens tgt).xorEquiv (G t))

/-- The number of elementary gates. -/
def gates : List (EOp T K W) → ℕ
  | [] => 0
  | .g _ :: os => gates os + 1
  | .look _ _ :: os => gates os

/-- The number of lookups. -/
def looks : List (EOp T K W) → ℕ
  | [] => 0
  | .g _ :: os => looks os
  | .look _ _ :: os => looks os + 1

@[simp] theorem eval_nil (G : T → St W → Fin K → ZMod 2) :
    eval G ([] : List (EOp T K W)) = 1 := rfl

theorem eval_append (G : T → St W → Fin K → ZMod 2) (o₁ o₂ : List (EOp T K W)) :
    eval G (o₁ ++ o₂) = eval G o₂ * eval G o₁ := by
  induction o₁ with
  | nil => simp
  | cons o os ih =>
    cases o with
    | g e => simp only [List.cons_append, eval, ih, Matrix.mul_assoc]
    | look t tgt => simp only [List.cons_append, eval, ih, Matrix.mul_assoc]

theorem gates_append (o₁ o₂ : List (EOp T K W)) : gates (o₁ ++ o₂) = gates o₁ + gates o₂ := by
  induction o₁ with
  | nil => simp [gates]
  | cons o os ih =>
    cases o <;> simp only [List.cons_append, gates, ih]
    omega

theorem looks_append (o₁ o₂ : List (EOp T K W)) : looks (o₁ ++ o₂) = looks o₁ + looks o₂ := by
  induction o₁ with
  | nil => simp [looks]
  | cons o os ih =>
    cases o <;> simp only [List.cons_append, looks, ih]
    omega

/-- The operations of an elementary circuit. -/
def ofCirc (c : ECirc W) : List (EOp T K W) := List.map EOp.g c

theorem eval_ofCirc (G : T → St W → Fin K → ZMod 2) (c : ECirc W) :
    eval G (ofCirc c : List (EOp T K W)) = c.eval := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    simp only [ofCirc] at ih ⊢
    simp only [List.map_cons, eval, ih, ECirc.eval_cons]

theorem gates_ofCirc (c : ECirc W) : gates (ofCirc c : List (EOp T K W)) = c.length := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    simp only [ofCirc] at ih ⊢
    simp only [List.map_cons, gates, ih, List.length_cons]

theorem looks_ofCirc (c : ECirc W) : looks (ofCirc c : List (EOp T K W)) = 0 := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    simp only [ofCirc] at ih ⊢
    simp only [List.map_cons, looks, ih]

theorem eval_mem_unitaryGroup (G : T → St W → Fin K → ZMod 2) :
    ∀ os : List (EOp T K W), eval G os ∈ unitaryGroup (St W) ℂ
  | [] => Submonoid.one_mem _
  | .g e :: os => Submonoid.mul_mem _ (eval_mem_unitaryGroup G os) e.mat_mem_unitaryGroup
  | .look _ _ :: os => Submonoid.mul_mem _ (eval_mem_unitaryGroup G os) (permMat_mem_unitaryGroup _)

end EOps

/-- **The lens `L` is stored literally on the wires `tgt`.** -/
structure LensEnc (E : Enc Y W) (L : BitLens Y K) (tgt : Fin K ↪ W) : Prop where
  get_enc : ∀ y, (wireLens tgt).get (E.enc y) = L.get y
  enc_set : ∀ y v, E.enc (L.set y v) = (wireLens tgt).set (E.enc y) v

theorem LensEnc.xor_enc {E : Enc Y W} {L : BitLens Y K} {tgt : Fin K ↪ W} (h : LensEnc E L tgt)
    (g : Y → Fin K → ZMod 2) (y : Y) :
    (wireLens tgt).xorEquiv (fun x => g (E.dec x)) (E.enc y) = E.enc (L.xorEquiv g y) := by
  show (wireLens tgt).set (E.enc y) ((wireLens tgt).get (E.enc y) +
      g (E.dec ((wireLens tgt).set (E.enc y) 0))) = E.enc (L.set y (L.get y + g (L.set y 0)))
  rw [← h.enc_set y 0, E.dec_enc, h.get_enc, h.enc_set]

/-- The XOR lookup on codes, for any words on the wires that agree with `g` on the codes. -/
theorem LensEnc.xor_enc' {E : Enc Y W} {L : BitLens Y K} {tgt : Fin K ↪ W} (h : LensEnc E L tgt)
    (g : Y → Fin K → ZMod 2) {g' : St W → Fin K → ZMod 2} (hg : ∀ y, g' (E.enc y) = g y) (y : Y) :
    (wireLens tgt).xorEquiv g' (E.enc y) = E.enc (L.xorEquiv g y) := by
  show (wireLens tgt).set (E.enc y) ((wireLens tgt).get (E.enc y) +
      g' ((wireLens tgt).set (E.enc y) 0)) = E.enc (L.set y (L.get y + g (L.set y 0)))
  rw [← h.enc_set y 0, hg, h.get_enc, h.enc_set]

/-- **The elementary word circuit `e` implements the word circuit `c` to error `ε`**, gate by
gate: every gate by an elementary circuit, every lookup by the lookup into the wires of its lens. -/
inductive WImpl (E : Enc Y W) : List (EOp T K W) → WCirc T K Y → ℝ → Prop
  | gate {c : ECirc W} {G : Matrix Y Y ℂ} {ε : ℝ} (h : Impl E c.eval G ε) :
      WImpl E (EOps.ofCirc c) (.gate G) ε
  | look {t : T} {L : BitLens Y K} {tgt : Fin K ↪ W} (h : LensEnc E L tgt) :
      WImpl E [.look t tgt] (.look t L) 0
  | seq {e₁ e₂ : List (EOp T K W)} {c₁ c₂ : WCirc T K Y} {ε₁ ε₂ : ℝ} :
      WImpl E e₁ c₁ ε₁ → WImpl E e₂ c₂ ε₂ → WImpl E (e₁ ++ e₂) (.seq c₁ c₂) (ε₁ + ε₂)

theorem WCirc.norm_evalW_le_one {c : WCirc T K Y} (hc : c.IsUnitary)
    (G : T → Y → Fin K → ZMod 2) : ‖c.evalW G‖ ≤ 1 :=
  norm_le_one_of_mem_unitaryGroup (WCirc.evalW_mem_unitaryGroup G hc)

/-- **The implementation error of a word circuit is at most the sum of the gate errors**, for every
word assignment. -/
theorem WImpl.bound {E : Enc Y W} {e : List (EOp T K W)} {c : WCirc T K Y} {ε : ℝ}
    (h : WImpl E e c ε) (hc : c.IsUnitary) (G : T → Y → Fin K → ZMod 2) :
    Impl E (EOps.eval (E.words G) e) (c.evalW G) ε := by
  induction h with
  | gate h => rw [EOps.eval_ofCirc]; exact h
  | @look t L tgt h =>
    simp only [EOps.eval, Matrix.one_mul, WCirc.evalW]
    exact Impl.of_perm fun y => h.xor_enc (G t) y
  | seq h₁ h₂ ih₁ ih₂ =>
    rw [EOps.eval_append]
    exact Impl.mul (ih₁ hc.1) (ih₂ hc.2) (EOps.eval_mem_unitaryGroup _ _)
      (WCirc.norm_evalW_le_one hc.1 G)

/-- **`WImpl.bound` for any words on the wires** that agree with `G` on the codes. -/
theorem WImpl.bound' {E : Enc Y W} {e : List (EOp T K W)} {c : WCirc T K Y} {ε : ℝ}
    (h : WImpl E e c ε) (hc : c.IsUnitary) (G : T → Y → Fin K → ZMod 2)
    {G' : T → St W → Fin K → ZMod 2} (hG : ∀ t y, G' t (E.enc y) = G t y) :
    Impl E (EOps.eval G' e) (c.evalW G) ε := by
  induction h with
  | gate h => rw [EOps.eval_ofCirc]; exact h
  | @look t L tgt h =>
    simp only [EOps.eval, Matrix.one_mul, WCirc.evalW]
    exact Impl.of_perm fun y => h.xor_enc' (G t) (hG t) y
  | seq h₁ h₂ ih₁ ih₂ =>
    rw [EOps.eval_append]
    exact Impl.mul (ih₁ hc.1) (ih₂ hc.2) (EOps.eval_mem_unitaryGroup _ _)
      (WCirc.norm_evalW_le_one hc.1 G)

theorem WImpl.looks_eq {E : Enc Y W} {e : List (EOp T K W)} {c : WCirc T K Y} {ε : ℝ}
    (h : WImpl E e c ε) : EOps.looks e = c.queries := by
  induction h with
  | gate h => rw [EOps.looks_ofCirc]; rfl
  | look h => rfl
  | seq h₁ h₂ ih₁ ih₂ => rw [EOps.looks_append, ih₁, ih₂]; rfl

theorem WImpl.nonneg {E : Enc Y W} {e : List (EOp T K W)} {c : WCirc T K Y} {ε : ℝ}
    (h : WImpl E e c ε) : 0 ≤ ε := by
  induction h with
  | gate h => exact h.nonneg
  | look h => exact le_rfl
  | seq h₁ h₂ ih₁ ih₂ => exact add_nonneg ih₁ ih₂

end Elem

end LinearQuerySynthesis
