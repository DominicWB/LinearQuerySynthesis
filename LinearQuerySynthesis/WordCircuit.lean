/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.EncoderRegisters

/-!
# Word-lookup circuits and their compilation to Boolean queries

An intermediate circuit language between the matrix-level analysis and the oracle circuits
`OCirc` of `OracleCircuit.lean`.

* `BitLens Y K`: a `K`-bit sub-register of a register `Y`.
* `WCirc T K Y`: circuits on `Y` built from fixed gates (matrices, independent of the target),
  tagged XOR lookups `look t L` into a `K`-bit sub-register `L`, and composition. The semantics
  `evalW G` takes the word assignment `G t : Y → Fin K → ZMod 2` of each tag; a lookup reads the
  register with its own target cleared and XORs the word into the target (`BitLens.xorEquiv`).
  The tags and lenses are part of the circuit; the words are the only target-dependent data.
* `WCirc.lift e c`: a circuit on a sub-register `Y'` of `Y ≃ S × Y'`, run on `Y` with the identity
  on `S`. **`evalW_lift`**: its semantics is the direct sum over `σ ∈ S` of the semantics of `c`
  with the words read at `σ`. This is how a child circuit, whose lookups read the inherited
  phase registers, is "controlled by the history" without any controlled gate.
* **`compile`**: every lookup becomes one Boolean query (copy the target into a clean
  word buffer, Hadamards on the buffer, set a type tag, a `|−⟩` response, one query of
  `f(w, (t, y)) = G t y · w`, and the inverses). **`compile_correct`**: on the clean buffer, tag and
  response, the compiled oracle circuit acts exactly as the word circuit; `queries_compile`: the
  number of Boolean queries equals the number of lookups; `isUnitary_compile`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

/-! ### Bit sub-registers -/

/-- A `K`-bit sub-register of the register `Y`, as a lens. -/
structure BitLens (Y : Type*) (K : ℕ) where
  get : Y → Fin K → ZMod 2
  set : Y → (Fin K → ZMod 2) → Y
  get_set : ∀ y v, get (set y v) = v
  set_get : ∀ y, set y (get y) = y
  set_set : ∀ y v w, set (set y v) w = set y w

attribute [simp] BitLens.get_set BitLens.set_get BitLens.set_set

theorem word_add_add_self {K : ℕ} (v w : Fin K → ZMod 2) : v + w + w = v := by
  funext i; simp only [Pi.add_apply]
  generalize v i = a; generalize w i = b; revert a b; decide

namespace BitLens

variable {Y Y' S : Type*} {K : ℕ}

/-- The XOR lookup: the word is read with the target cleared and XORed into the target. -/
def xorFun (L : BitLens Y K) (g : Y → Fin K → ZMod 2) (y : Y) : Y :=
  L.set y (L.get y + g (L.set y 0))

theorem xorFun_xorFun (L : BitLens Y K) (g : Y → Fin K → ZMod 2) (y : Y) :
    L.xorFun g (L.xorFun g y) = y := by
  simp only [xorFun, L.set_set, L.get_set, word_add_add_self, L.set_get]

/-- The XOR lookup is an involution. -/
def xorEquiv (L : BitLens Y K) (g : Y → Fin K → ZMod 2) : Equiv.Perm Y where
  toFun := L.xorFun g
  invFun := L.xorFun g
  left_inv := L.xorFun_xorFun g
  right_inv := L.xorFun_xorFun g

theorem xorEquiv_inv (L : BitLens Y K) (g : Y → Fin K → ZMod 2) :
    (L.xorEquiv g)⁻¹ = L.xorEquiv g := Equiv.ext fun _ => rfl

/-- A lens into the second component of `S × Y'` through an equivalence `Y ≃ S × Y'`. -/
def lift (e : Y ≃ S × Y') (L : BitLens Y' K) : BitLens Y K where
  get y := L.get (e y).2
  set y v := e.symm ((e y).1, L.set (e y).2 v)
  get_set y v := by simp
  set_get y := by simp
  set_set y v w := by simp

end BitLens

/-! ### Word-lookup circuits -/

/-- Circuits on `Y`: fixed gates, tagged XOR lookups into `K`-bit sub-registers, composition. -/
inductive WCirc (T : Type*) (K : ℕ) (Y : Type*) where
  | gate : Matrix Y Y ℂ → WCirc T K Y
  | look : T → BitLens Y K → WCirc T K Y
  | seq : WCirc T K Y → WCirc T K Y → WCirc T K Y

namespace WCirc

variable {T : Type*} {K : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The semantics for the word assignment `G`; `seq c₁ c₂` applies `c₁` first. -/
noncomputable def evalW (G : T → Y → Fin K → ZMod 2) : WCirc T K Y → Matrix Y Y ℂ
  | gate M => M
  | look t L => permMat (L.xorEquiv (G t))
  | seq c₁ c₂ => evalW G c₂ * evalW G c₁

/-- The number of lookups. -/
def queries : WCirc T K Y → ℕ
  | gate _ => 0
  | look _ _ => 1
  | seq c₁ c₂ => queries c₁ + queries c₂

/-- The reversed circuit: a lookup is its own inverse. -/
def adj : WCirc T K Y → WCirc T K Y
  | gate M => gate Mᴴ
  | look t L => look t L
  | seq c₁ c₂ => seq (adj c₂) (adj c₁)

/-- All fixed gates are unitary. -/
def IsUnitary : WCirc T K Y → Prop
  | gate M => M ∈ unitaryGroup Y ℂ
  | look _ _ => True
  | seq c₁ c₂ => IsUnitary c₁ ∧ IsUnitary c₂

/-- All lookup tags satisfy `P`. -/
def TagsIn (P : T → Prop) : WCirc T K Y → Prop
  | gate _ => True
  | look t _ => P t
  | seq c₁ c₂ => TagsIn P c₁ ∧ TagsIn P c₂

@[simp] theorem queries_gate (M : Matrix Y Y ℂ) : (gate M : WCirc T K Y).queries = 0 := rfl
@[simp] theorem queries_look (t : T) (L : BitLens Y K) : (look t L : WCirc T K Y).queries = 1 :=
  rfl
@[simp] theorem queries_seq (c₁ c₂ : WCirc T K Y) : (seq c₁ c₂).queries = c₁.queries + c₂.queries :=
  rfl

@[simp] theorem queries_adj (c : WCirc T K Y) : c.adj.queries = c.queries := by
  induction c with
  | gate M => rfl
  | look t L => rfl
  | seq c₁ c₂ ih₁ ih₂ => simp only [adj, queries_seq, ih₁, ih₂]; ring

theorem evalW_adj (G : T → Y → Fin K → ZMod 2) (c : WCirc T K Y) :
    evalW G c.adj = (evalW G c)ᴴ := by
  induction c with
  | gate M => rfl
  | look t L => simp only [adj, evalW, permMat_conjTranspose, BitLens.xorEquiv_inv]
  | seq c₁ c₂ ih₁ ih₂ => simp only [adj, evalW, ih₁, ih₂, conjTranspose_mul]

theorem evalW_mem_unitaryGroup (G : T → Y → Fin K → ZMod 2) {c : WCirc T K Y}
    (hc : c.IsUnitary) : evalW G c ∈ unitaryGroup Y ℂ := by
  induction c with
  | gate M => exact hc
  | look t L => exact permMat_mem_unitaryGroup _
  | seq c₁ c₂ ih₁ ih₂ => exact Submonoid.mul_mem _ (ih₂ hc.2) (ih₁ hc.1)

theorem isUnitary_adj {c : WCirc T K Y} (hc : c.IsUnitary) : c.adj.IsUnitary := by
  induction c with
  | gate M =>
    show Mᴴ ∈ unitaryGroup Y ℂ
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hc
  | look t L => trivial
  | seq c₁ c₂ ih₁ ih₂ => exact ⟨ih₂ hc.2, ih₁ hc.1⟩

theorem tagsIn_adj {P : T → Prop} {c : WCirc T K Y} (hc : c.TagsIn P) : c.adj.TagsIn P := by
  induction c with
  | gate M => trivial
  | look t L => exact hc
  | seq c₁ c₂ ih₁ ih₂ => exact ⟨ih₂ hc.2, ih₁ hc.1⟩

theorem tagsIn_mono {P P' : T → Prop} (h : ∀ t, P t → P' t) {c : WCirc T K Y}
    (hc : c.TagsIn P) : c.TagsIn P' := by
  induction c with
  | gate M => trivial
  | look t L => exact h t hc
  | seq c₁ c₂ ih₁ ih₂ => exact ⟨ih₁ hc.1, ih₂ hc.2⟩

/-- The semantics depends only on the words of the tags that occur. -/
theorem evalW_congr {G G' : T → Y → Fin K → ZMod 2} {P : T → Prop} {c : WCirc T K Y}
    (hc : c.TagsIn P) (h : ∀ t, P t → G t = G' t) : evalW G c = evalW G' c := by
  induction c with
  | gate M => rfl
  | look t L => simp only [evalW, h t hc]
  | seq c₁ c₂ ih₁ ih₂ => simp only [evalW, ih₁ hc.1, ih₂ hc.2]

/-! ### Running a circuit on a sub-register -/

variable {S Y' : Type*} [Fintype S] [DecidableEq S] [Fintype Y'] [DecidableEq Y']

/-- Run a circuit on the sub-register `Y'` of `Y ≃ S × Y'`, with the identity on `S`. -/
def lift (e : Y ≃ S × Y') : WCirc T K Y' → WCirc T K Y
  | gate M => gate ((ctrl fun _ : S => M).submatrix e e)
  | look t L => look t (L.lift e)
  | seq c₁ c₂ => seq (lift e c₁) (lift e c₂)

@[simp] theorem queries_lift (e : Y ≃ S × Y') (c : WCirc T K Y') : (lift e c).queries = c.queries := by
  induction c with
  | gate M => rfl
  | look t L => rfl
  | seq c₁ c₂ ih₁ ih₂ => simp only [lift, queries_seq, ih₁, ih₂]

theorem tagsIn_lift {P : T → Prop} (e : Y ≃ S × Y') {c : WCirc T K Y'} (hc : c.TagsIn P) :
    (lift e c).TagsIn P := by
  induction c with
  | gate M => trivial
  | look t L => exact hc
  | seq c₁ c₂ ih₁ ih₂ => exact ⟨ih₁ hc.1, ih₂ hc.2⟩

theorem submatrix_equiv_mem_unitaryGroup {M : Matrix Y' Y' ℂ} (hM : M ∈ unitaryGroup Y' ℂ)
    (e : Y ≃ Y') : M.submatrix e e ∈ unitaryGroup Y ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hM ⊢
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hM, Matrix.submatrix_one_equiv]

theorem isUnitary_lift (e : Y ≃ S × Y') {c : WCirc T K Y'} (hc : c.IsUnitary) :
    (lift e c).IsUnitary := by
  induction c with
  | gate M => exact submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ => hc) e
  | look t L => trivial
  | seq c₁ c₂ ih₁ ih₂ => exact ⟨ih₁ hc.1, ih₂ hc.2⟩

theorem permMat_eq_ctrl_submatrix (e : Y ≃ S × Y') (σ : Equiv.Perm Y) (τ : S → Equiv.Perm Y')
    (h : ∀ y, e (σ y) = ((e y).1, τ (e y).1 (e y).2)) :
    permMat σ = (ctrl fun s => permMat (τ s)).submatrix e e := by
  ext y y'
  simp only [permMat, Matrix.of_apply, Matrix.submatrix_apply, ctrl_apply]
  have key : (y = σ y') ↔ ((e y).1 = (e y').1 ∧ (e y).2 = τ (e y').1 (e y').2) := by
    rw [← e.injective.eq_iff, h, Prod.ext_iff]
  by_cases h1 : (e y).1 = (e y').1
  · rw [ite_eq_left_iff.2 (fun h' => absurd h1 h'), h1]
    exact if_congr (by rw [key, h1]; simp) rfl rfl
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h1)]
    rw [ite_eq_right_iff]; intro h'; exact absurd (key.1 h').1 h1

/-- **A circuit on a sub-register**: the semantics of the lifted circuit is the direct sum over the
untouched values `σ` of the semantics with the words read at `σ`. -/
theorem evalW_lift (G : T → Y → Fin K → ZMod 2) (e : Y ≃ S × Y') (c : WCirc T K Y') :
    evalW G (lift e c) =
      (ctrl fun σ => evalW (fun t y' => G t (e.symm (σ, y'))) c).submatrix e e := by
  induction c with
  | gate M => rfl
  | look t L =>
    refine permMat_eq_ctrl_submatrix e _ _ fun y => ?_
    simp [BitLens.xorEquiv, BitLens.xorFun, BitLens.lift]
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [lift, evalW, ih₁, ih₂]
    rw [Matrix.submatrix_mul_equiv, ctrl_mul_ctrl]

end WCirc

/-! ### Compilation to Boolean queries -/

section Compile

variable {T : Type*} [Fintype T] [DecidableEq T] {K : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The oracle address: the word buffer, the type tag (`none` when idle) and the register. -/
abbrev CAddr (T : Type*) (K : ℕ) (Y : Type*) := (Fin K → ZMod 2) × (Option T × Y)

/-- The registers of the compiled circuit: address and response (no further register). -/
abbrev CReg (T : Type*) (K : ℕ) (Y : Type*) := (CAddr T K Y × ZMod 2) × Unit

set_option synthInstance.maxSize 512 in
instance instFintypeCReg : Fintype (CReg T K Y) :=
  inferInstanceAs (Fintype ((((Fin K → ZMod 2) × (Option T × Y)) × ZMod 2) × Unit))

set_option synthInstance.maxSize 512 in
instance instDecidableEqCReg : DecidableEq (CReg T K Y) :=
  inferInstanceAs (DecidableEq ((((Fin K → ZMod 2) × (Option T × Y)) × ZMod 2) × Unit))

/-- The clean buffer, idle tag and clean response. -/
def cleanPt (y : Y) : CReg T K Y := (((0, (none, y)), 0), ())

theorem cleanPt_injective : Function.Injective (cleanPt (T := T) (K := K) (Y := Y)) := by
  intro y y' h; simpa [cleanPt] using h

/-- The embedding of the register with clean buffer, tag and response. -/
def cleanEmb : Matrix (CReg T K Y) Y ℂ := basisEmb cleanPt

/-- Exchange the target sub-register with the word buffer. -/
def bufSwap (L : BitLens Y K) : Equiv.Perm (CAddr T K Y) where
  toFun a := (L.get a.2.2, (a.2.1, L.set a.2.2 a.1))
  invFun a := (L.get a.2.2, (a.2.1, L.set a.2.2 a.1))
  left_inv a := by simp
  right_inv a := by simp

/-- Set the type tag `t` (exchange it with the idle tag). -/
def tagSwap (t : T) : Equiv.Perm (CAddr T K Y) where
  toFun a := (a.1, (Equiv.swap none (some t) a.2.1, a.2.2))
  invFun a := (a.1, (Equiv.swap none (some t) a.2.1, a.2.2))
  left_inv a := by simp
  right_inv a := by simp

/-- The address preparation of a lookup site: move the target into the buffer, then set the tag. -/
def sitePerm (t : T) (L : BitLens Y K) : Equiv.Perm (CAddr T K Y) := tagSwap t * bufSwap L

/-- The word function of the tagged oracle: `g(t, y) = G t y`, zero on the idle tag. -/
def tagWord (G : T → Y → Fin K → ZMod 2) : Option T × Y → Fin K → ZMod 2
  | (none, _) => 0
  | (some t, y) => G t y

/-- **The tagged Boolean oracle** `f(w, (t, y)) = G t y · w` of a word assignment. -/
def tagOracle (G : T → Y → Fin K → ZMod 2) (a : CAddr T K Y) : ZMod 2 := wordFn (tagWord G) a

/-- A gate acting on the register, with the identity on buffer, tag and response. -/
def regEquiv : CReg T K Y ≃ Unit × (Y × (((Fin K → ZMod 2) × Option T) × ZMod 2)) where
  toFun p := ((), (p.1.1.2.2, ((p.1.1.1, p.1.1.2.1), p.1.2)))
  invFun q := (((q.2.2.1.1, (q.2.2.1.2, q.2.1)), q.2.2.2), ())
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def embedG (M : Matrix Y Y ℂ) : Matrix (CReg T K Y) (CReg T K Y) ℂ :=
  regGate regEquiv fun _ => M

theorem embedG_mul_cleanEmb (M : Matrix Y Y ℂ) :
    embedG (T := T) (K := K) M * cleanEmb = cleanEmb * M := by
  ext p y
  have h1 : (embedG (T := T) (K := K) M * cleanEmb : Matrix (CReg T K Y) Y ℂ) p y =
      embedG M p (cleanPt y) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (cleanPt y)]
    · simp [cleanEmb, basisEmb]
    · intro q _ hq; simp [cleanEmb, basisEmb, hq]
    · simp
  rw [h1]
  obtain ⟨⟨⟨w, o, y'⟩, b⟩, u⟩ := p
  rw [Matrix.mul_apply, Finset.sum_eq_single y']
  · simp only [cleanEmb, basisEmb, Matrix.of_apply, embedG, regGate_apply, regEquiv,
      Equiv.coe_fn_mk, cleanPt, Prod.mk.injEq, and_true, true_and]
    by_cases h : w = 0 ∧ o = none ∧ b = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp
    · have h' : ¬ ((w = 0 ∧ o = none) ∧ b = 0) := fun hh => h ⟨hh.1.1, hh.1.2, hh.2⟩
      have h'' : ¬ ((w, o) = (0, none) ∧ b = 0) := by
        rintro ⟨hh, hb⟩; simp only [Prod.mk.injEq] at hh; exact h ⟨hh.1, hh.2, hb⟩
      simp [h']
  · intro y'' _ hy''
    simp only [cleanEmb, basisEmb, Matrix.of_apply, cleanPt, Prod.mk.injEq]
    rw [ite_eq_right_iff.2]; · simp
    intro hh; exact absurd hh.1.1.2.2.symm hy''
  · simp

theorem embedG_mem_unitaryGroup {M : Matrix Y Y ℂ} (hM : M ∈ unitaryGroup Y ℂ) :
    embedG (T := T) (K := K) M ∈ unitaryGroup _ ℂ :=
  regGate_mem_unitaryGroup _ fun _ => hM

/-- The input gates of a lookup site: address preparation, then the mask Hadamards and the
`|−⟩` response. -/
noncomputable def siteIn (t : T) (L : BitLens Y K) : Matrix (CReg T K Y) (CReg T K Y) ℂ :=
  liftR lookupIn * liftR (liftR (permMat (sitePerm t L)))

noncomputable def siteOut (t : T) (L : BitLens Y K) : Matrix (CReg T K Y) (CReg T K Y) ℂ :=
  liftR (liftR (permMat (sitePerm t L)⁻¹)) * liftR lookupOut

/-- Compile a word-lookup circuit to an oracle circuit: one Boolean query per lookup. -/
noncomputable def compile : WCirc T K Y → OCirc (CAddr T K Y) Unit
  | .gate M => .gate (embedG M)
  | .look t L => OCirc.site (siteIn t L) (siteOut t L)
  | .seq c₁ c₂ => .seq (compile c₁) (compile c₂)

@[simp] theorem queries_compile (c : WCirc T K Y) : (compile c).queries = c.queries := by
  induction c with
  | gate M => rfl
  | look t L => rfl
  | seq c₁ c₂ ih₁ ih₂ => simp only [compile, OCirc.queries_seq, WCirc.queries_seq, ih₁, ih₂]

theorem permMat_mul_basisEmb {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (σ : Equiv.Perm Z) (e : X → Z) : permMat σ * basisEmb e = basisEmb (fun x => σ (e x)) := by
  ext p x
  simp only [Matrix.mul_apply, permMat, basisEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (e x)]
  · simp
  · intro q _ hq; simp [hq]
  · simp

theorem basisEmb_mul_permMat {X Z : Type*} [Fintype X] [DecidableEq X] [DecidableEq Z]
    (e : X → Z) (σ : Equiv.Perm X) : basisEmb e * permMat σ = basisEmb (fun x => e (σ x)) := by
  ext p x
  simp only [Matrix.mul_apply, permMat, basisEmb, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ x)]
  · simp
  · intro q _ hq; simp [hq]
  · simp

/-- The word lookup on the buffer, as a permutation of the address. -/
def bufXor (g : Option T × Y → Fin K → ZMod 2) : Equiv.Perm (CAddr T K Y) where
  toFun a := (a.1 + g a.2, a.2)
  invFun a := (a.1 + g a.2, a.2)
  left_inv a := by simp [word_add_add_self]
  right_inv a := by simp [word_add_add_self]

theorem blockDiagonal_xorPerm (g : Option T × Y → Fin K → ZMod 2) :
    (blockDiagonal fun x => xorPerm (g x)) = permMat (bufXor g) := by
  ext ⟨w, x⟩ ⟨w', x'⟩
  simp only [blockDiagonal_apply, xorPerm, permMat, bufXor, Equiv.coe_fn_mk, Matrix.of_apply,
    Prod.mk.injEq]
  by_cases h : x = x'
  · subst h; by_cases hw : w = w' + g x <;> simp [hw]
  · simp [h]

theorem withZero_basisEmb' {X Z S : Type*} [Fintype X] [DecidableEq X] [DecidableEq Z]
    [DecidableEq S] (e : X → Z) (p₀ : S) :
    withZero (basisEmb e) p₀ = basisEmb fun x => (e x, p₀) := withZero_basisEmb e p₀

theorem cleanEmb_eq : (cleanEmb : Matrix (CReg T K Y) Y ℂ) =
    withZero (withZero (basisEmb fun y : Y => ((0 : Fin K → ZMod 2), ((none : Option T), y)))
      (0 : ZMod 2)) () := by
  rw [withZero_basisEmb', withZero_basisEmb']; rfl

theorem sitePerm_inv_apply (t : T) (L : BitLens Y K) (a : CAddr T K Y) :
    (sitePerm t L)⁻¹ a = bufSwap L (tagSwap t a) := rfl

/-- **One lookup site on the clean buffer**: the compiled site acts as the XOR lookup. -/
theorem site_clean (G : T → Y → Fin K → ZMod 2) (t : T) (L : BitLens Y K) :
    siteOut t L * liftR (bitOracle (tagOracle G)) * siteIn t L * cleanEmb =
      cleanEmb * permMat (L.xorEquiv (G t)) := by
  set E : Matrix (CAddr T K Y) Y ℂ :=
    basisEmb fun y : Y => ((0 : Fin K → ZMod 2), ((none : Option T), y)) with hE
  have hrz : ∀ X : Matrix (CAddr T K Y) Y ℂ, withZero X (0 : ZMod 2) = respZero _ * X := fun X => by
    rw [respZero, withZero_mul, Matrix.one_mul]
  have hlr : ∀ B : Matrix (CAddr T K Y) (CAddr T K Y) ℂ,
      (liftR B : Matrix (CAddr T K Y × ZMod 2) _ ℂ) * respZero _ = respZero _ * B := fun B => by
    rw [respZero, liftR_mul_withZero, Matrix.mul_one, withZero_mul, Matrix.one_mul]
  have hg : ∀ X : Matrix (CAddr T K Y) Y ℂ, (lookupOut (k := K) (X := Option T × Y)) *
      (bitOracle (tagOracle G) * ((lookupIn (k := K) (X := Option T × Y)) *
        (respZero (CAddr T K Y) * X))) = respZero (CAddr T K Y) * (permMat (bufXor (tagWord G)) * X) := by
    intro X
    have h := lookup_gadget (tagWord G)
    rw [blockDiagonal_xorPerm] at h
    calc _ = (lookupOut (k := K) (X := Option T × Y)) * bitOracle (tagOracle G) *
          (lookupIn (k := K) (X := Option T × Y)) * respZero (CAddr T K Y) * X := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [show tagOracle G = wordFn (tagWord G) from rfl, h, Matrix.mul_assoc]
  have hlr' : ∀ (B : Matrix (CAddr T K Y) (CAddr T K Y) ℂ) (Z : Matrix (CAddr T K Y) Y ℂ),
      (liftR B : Matrix (CAddr T K Y × ZMod 2) _ ℂ) * (respZero (CAddr T K Y) * Z) =
        respZero (CAddr T K Y) * (B * Z) := fun B Z => by
    rw [← Matrix.mul_assoc, hlr, Matrix.mul_assoc]
  have hfun : permMat (sitePerm t L)⁻¹ * (permMat (bufXor (tagWord G)) *
      (permMat (sitePerm t L) * E)) = E * permMat (L.xorEquiv (G t)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permMat_mul, permMat_mul, hE, permMat_mul_basisEmb,
      basisEmb_mul_permMat]
    congr 1; funext y
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, sitePerm_inv_apply]
    simp [sitePerm, tagSwap, bufSwap, bufXor, tagWord, BitLens.xorEquiv, BitLens.xorFun,
      Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [cleanEmb_eq, siteOut, siteIn]
  simp only [Matrix.mul_assoc, liftR_mul_withZero]
  rw [hrz (permMat (sitePerm t L) * E), hg, hlr', hfun, ← hE,
    withZero_mul (withZero E (0 : ZMod 2)) (), withZero_mul E (0 : ZMod 2),
    hrz (E * permMat (L.xorEquiv (G t)))]

/-- **Compilation is correct on the clean buffer**: with the tagged oracle of the word
assignment `G`, the compiled circuit acts on the clean buffer, tag and response exactly as the
word circuit does on the register. -/
theorem compile_correct (G : T → Y → Fin K → ZMod 2) (c : WCirc T K Y) :
    (compile c).eval (tagOracle G) * cleanEmb (T := T) (K := K) =
      cleanEmb (T := T) (K := K) * c.evalW G := by
  induction c with
  | gate M => exact embedG_mul_cleanEmb M
  | look t L =>
    have h := site_clean G t L
    rw [← OCirc.eval_site] at h
    exact h
  | seq c₁ c₂ ih₁ ih₂ =>
    show (compile c₂).eval _ * (compile c₁).eval _ * cleanEmb (T := T) (K := K) =
      cleanEmb (T := T) (K := K) * (c₂.evalW G * c₁.evalW G)
    rw [Matrix.mul_assoc, ih₁, ← Matrix.mul_assoc, ih₂, Matrix.mul_assoc]

theorem sgn_zero' : sgn (0 : ZMod 2) = 1 := by simp [sgn]

theorem hadamard_conjTranspose (k : ℕ) : (hadamard k)ᴴ = hadamard k := by
  ext y y'
  simp only [conjTranspose_apply, hadamard, Matrix.of_apply, star_mul', star_sgn]
  rw [dot_comm, Complex.star_def, map_inv₀, Complex.conj_ofReal]

theorem hadamard_mul_self (k : ℕ) : hadamard k * hadamard k = 1 := by
  have h := hadamard_phase_hadamard (0 : Fin k → ZMod 2)
  have h1 : phaseDiag (0 : Fin k → ZMod 2) = 1 := by
    ext y y'; simp [phaseDiag, dot, diagonal_apply, Matrix.one_apply, sgn_zero']
  have h2 : xorPerm (0 : Fin k → ZMod 2) = 1 := by
    ext y y'; simp [xorPerm, Matrix.one_apply]
  rwa [h1, Matrix.mul_one, h2] at h

theorem hadamard_mem_unitaryGroup (k : ℕ) : hadamard k ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hadamard_conjTranspose, hadamard_mul_self]

theorem minusPrep_mem_unitaryGroup : minusPrep ∈ unitaryGroup (ZMod 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, minusPrep_conjTranspose_mul]

theorem blockDiagonal_mem_unitaryGroup {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [DecidableEq Z] {M : X → Matrix Z Z ℂ} (hM : ∀ x, M x ∈ unitaryGroup Z ℂ) :
    blockDiagonal M ∈ unitaryGroup (Z × X) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul]
  have : ∀ x, M x * (M x)ᴴ = 1 := fun x => by simpa [star_eq_conjTranspose] using (hM x).2
  simp only [this]; exact blockDiagonal_one

theorem lookupIn_mem_unitaryGroup {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X] :
    (lookupIn : Matrix (((Fin k → ZMod 2) × X) × ZMod 2) _ ℂ) ∈ unitaryGroup _ ℂ :=
  Submonoid.mul_mem _ (liftR_mem_unitaryGroup (blockDiagonal_mem_unitaryGroup fun _ =>
    hadamard_mem_unitaryGroup k)) (ctrl_mem_unitaryGroup fun _ => minusPrep_mem_unitaryGroup)

theorem lookupOut_mem_unitaryGroup {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X] :
    (lookupOut : Matrix (((Fin k → ZMod 2) × X) × ZMod 2) _ ℂ) ∈ unitaryGroup _ ℂ := by
  refine Submonoid.mul_mem _ (ctrl_mem_unitaryGroup fun _ => ?_) (liftR_mem_unitaryGroup
    (blockDiagonal_mem_unitaryGroup fun _ => hadamard_mem_unitaryGroup k))
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem minusPrep_mem_unitaryGroup

theorem isUnitary_compile {c : WCirc T K Y} (hc : c.IsUnitary) : (compile c).IsUnitary := by
  induction c with
  | gate M => exact embedG_mem_unitaryGroup hc
  | look t L =>
    refine ⟨Submonoid.mul_mem _ (liftR_mem_unitaryGroup lookupIn_mem_unitaryGroup)
      (liftR_mem_unitaryGroup (liftR_mem_unitaryGroup (permMat_mem_unitaryGroup _))), trivial,
      Submonoid.mul_mem _ (liftR_mem_unitaryGroup (liftR_mem_unitaryGroup
        (permMat_mem_unitaryGroup _))) (liftR_mem_unitaryGroup lookupOut_mem_unitaryGroup)⟩
  | seq c₁ c₂ ih₁ ih₂ => exact ⟨ih₁ hc.1, ih₂ hc.2⟩

end Compile

end LinearQuerySynthesis
