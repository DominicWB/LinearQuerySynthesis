/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.CleanEG

/-!
# Equal-register synthesis in elementary gates: three calls at the same precision and oracle

The one-traversal circuit `ops` of `thm11_elementary_bit_block` (wires `X`, data wires `dW`) has a
clean block `B = J†V` within `δ` of `U`. Attenuating by `½` with two Hadamard ancillas and one round
of oblivious amplitude amplification (Appendix E) gives a clean isometry within `2√2 δ`
(`clean_isometry_error`, the project's amplification lemma), at the **same** precision parameter and
with the **same** Boolean oracle: the forward call, the adjoint call and the second forward call
are the same list of elementary operations (the adjoint reversed), and every lookup of all three is
answered by the one word function, the adapted oracle read on the wires `X`.

The wrapper is on named physical wires `Y = X ⊕ S`, `S = Fin 2 ⊕ Fin (2k + 3)`: the two ancillas
`Sum.inr (Sum.inl b)`, and the work wires of the two reflections, for `k` the number of wires that
must be clean (the workspace wires of `X` and the two ancillas). The reflection `1 - 2ΠΠ†` about the
clean subspace is a phase oracle (`phaseC`) of the zero test of those `k` wires; the second
reflection, `-(1 - 2ΠΠ†)`, of its negation.

* `EOps.eval_adj`: the adjoint operations evaluate to the adjoint.
* `inlEmb`, **`EOps.eval_map_inl`**: operations relabelled into the left wires, with the words read
  on the left wires, are the Kronecker product with the identity on the right wires.
* `ztG`, `run_ztG`: the zero test of `k` bits as a straight-line Boolean circuit (`2k + 1` gates).
* `amp3Call`, `refl0`, `refl1`, `amp3Ops`: the call, the two reflections and the three-call circuit.
* **`amp3Ops_mul_e0`**: on states with clean reflection work wires, the three-call circuit is the
  amplification round `oaaRound (M ⊗ had2) ι ι` of the attenuated call.
* **`thm11_elementary_amp`**: Equal-register synthesis in elementary gates with clean isometry error `2^{-p}/2`
  and joint-channel error `2^{-p}`, at the precision parameter `p`, with the compiled oracle
  `Prm.bitCirc n p U_in` and the input `U_in` of `thm11_elementary_bit_block` (entries in
  `DyC (Prm.inExp n p)` within `2^{-800(n+p+1)}` of those of `U`), and at most `3 (4680 n + 106)`
  queries.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### Adjoints of elementary operations -/

section Adj

variable {T : Type*} {K : ℕ} {W : Type*} [DecidableEq W] [Fintype W]

/-- **The adjoint operations evaluate to the adjoint** (a lookup is an involution). -/
theorem EOps.eval_adj (G : T → St W → Fin K → ZMod 2) (os : List (EOp T K W)) :
    EOps.eval G (EOps.adj os) = (EOps.eval G os)ᴴ := by
  induction os with
  | nil => simp [EOps.adj]
  | cons o os ih =>
    rw [show o :: os = [o] ++ os from rfl, EOps.adj_append, EOps.eval_append, EOps.eval_append, ih,
      conjTranspose_mul]
    congr 1
    cases o with
    | g e => simp [EOps.adj, EOp.adj, EOps.eval, EG.mat_adj]
    | look t tgt =>
      simp [EOps.adj, EOp.adj, EOps.eval, permMat_conjTranspose, BitLens.xorEquiv_inv]

end Adj

/-! ### Relabelling into the left wires -/

section LiftL

variable {T : Type*} {K : ℕ} {A B : Type*} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]

/-- The embedding of the left wires. -/
def inlEmb : A ↪ A ⊕ B := ⟨Sum.inl, Sum.inl_injective⟩

omit [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B] in
@[simp] theorem inlEmb_apply (a : A) : (inlEmb : A ↪ A ⊕ B) a = Sum.inl a := rfl

theorem wireLens_set_inl (tgt : Fin K ↪ A) (y : St (A ⊕ B)) (v : Fin K → ZMod 2) :
    (wireLens (tgt.trans (inlEmb (B := B)))).set y v ∘ Sum.inl = (wireLens tgt).set (y ∘ Sum.inl) v ∧
      (wireLens (tgt.trans (inlEmb (B := B)))).set y v ∘ Sum.inr = y ∘ Sum.inr := by
  constructor
  · funext a
    by_cases h : ∃ k, tgt k = a
    · obtain ⟨k, rfl⟩ := h
      simp only [Function.comp_apply]
      rw [show (Sum.inl (tgt k) : A ⊕ B) = (tgt.trans (inlEmb (B := B))) k from rfl,
        wireLens_set_tgt, wireLens_set_tgt]
    · simp only [not_exists] at h
      simp only [Function.comp_apply]
      rw [wireLens_set_of_not (fun k hk => h k (Sum.inl_injective hk)), wireLens_set_of_not h]
      rfl
  · funext b
    simp only [Function.comp_apply]
    exact wireLens_set_of_not (fun k hk => Sum.inl_ne_inr hk) y v

theorem xorEquiv_inl (tgt : Fin K ↪ A) (g : St A → Fin K → ZMod 2) (y : St (A ⊕ B)) :
    (wireLens (tgt.trans (inlEmb (B := B)))).xorEquiv (fun y => g (y ∘ Sum.inl)) y ∘ Sum.inl =
        (wireLens tgt).xorEquiv g (y ∘ Sum.inl) ∧
      (wireLens (tgt.trans (inlEmb (B := B)))).xorEquiv (fun y => g (y ∘ Sum.inl)) y ∘ Sum.inr =
        y ∘ Sum.inr := by
  obtain ⟨h1, h2⟩ := wireLens_set_inl tgt y ((wireLens (tgt.trans (inlEmb (B := B)))).get y +
    g ((wireLens (tgt.trans (inlEmb (B := B)))).set y 0 ∘ Sum.inl))
  refine ⟨?_, h2⟩
  show (wireLens (tgt.trans (inlEmb (B := B)))).set y _ ∘ Sum.inl =
    (wireLens tgt).set (y ∘ Sum.inl) ((wireLens tgt).get (y ∘ Sum.inl) +
      g ((wireLens tgt).set (y ∘ Sum.inl) 0))
  rw [h1, (wireLens_set_inl tgt y 0).1]
  rfl

/-- **A lookup into the left wires**, reading the word on the left wires. -/
theorem permMat_xorEquiv_inl (tgt : Fin K ↪ A) (g : St A → Fin K → ZMod 2) :
    permMat ((wireLens (tgt.trans (inlEmb (B := B)))).xorEquiv (fun y => g (y ∘ Sum.inl))) =
      (permMat ((wireLens tgt).xorEquiv g) ⊗ₖ (1 : Matrix (St B) (St B) ℂ)).submatrix
        (sumSt A B) (sumSt A B) := by
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply, permMat_apply, sumSt_apply_fst, sumSt_apply_snd,
    one_apply]
  obtain ⟨h1, h2⟩ := xorEquiv_inl tgt g y
  simp only [st_sum_eq_iff x, h1, h2]
  by_cases e1 : x ∘ Sum.inl = (wireLens tgt).xorEquiv g (y ∘ Sum.inl) <;>
    by_cases e2 : x ∘ Sum.inr = y ∘ Sum.inr <;> simp [e1, e2]

/-- **Operations on the left wires**, with the words read on the left wires, are the Kronecker
product with the identity on the right wires. -/
theorem EOps.eval_map_inl (G : T → St A → Fin K → ZMod 2) (os : List (EOp T K A)) :
    EOps.eval (fun t y => G t (y ∘ Sum.inl)) (os.map (EOp.map (inlEmb (B := B)))) =
      (EOps.eval G os ⊗ₖ (1 : Matrix (St B) (St B) ℂ)).submatrix (sumSt A B) (sumSt A B) := by
  induction os with
  | nil => simp [Matrix.submatrix_one_equiv]
  | cons o os ih =>
    cases o with
    | g e =>
      have hm : e.map (inlEmb (B := B)) = e.map Sum.inl := rfl
      simp only [List.map_cons, EOp.map, EOps.eval, ih]
      rw [hm, EG.mat_map_inl, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one]
    | look t tgt =>
      simp only [List.map_cons, EOp.map, EOps.eval, ih]
      rw [permMat_xorEquiv_inl, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one]

theorem EOps.looks_ofCirc' (c : ECirc A) : EOps.looks (EOps.ofCirc c : List (EOp T K A)) = 0 :=
  EOps.looks_ofCirc c

end LiftL

/-! ### Basis embeddings with a left inverse -/

theorem basisEmb_mul_apply_of_leftInv {Q Z : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq Z]
    {e : Q → Z} {d : Z → Q} (hd : ∀ q, d (e q) = q) (C : Matrix Q Q ℂ) (z : Z) (q : Q) :
    (basisEmb e * C) z q = if z = e (d z) then C (d z) q else 0 := by
  rw [Matrix.mul_apply]
  by_cases hz : z = e (d z)
  · rw [ite_eq_left hz, Finset.sum_eq_single (d z)]
    · simp only [basisEmb, Matrix.of_apply, ite_eq_left hz, one_mul]
    · intro q' _ hq'
      have : z ≠ e q' := fun h => hq' (by rw [h, hd])
      simp [basisEmb, this]
    · simp
  · rw [ite_eq_right hz, Finset.sum_eq_zero]
    intro q' _
    have : z ≠ e q' := fun h => hz (by rw [h, hd])
    simp [basisEmb, this]

/-! ### The zero test -/

/-- **The zero test of the inputs `0, …, i - 1`**, written after `m` inputs: an accumulator `1` at
wire `m`, then for each input `j` its negation (wire `m + 2j + 1`) and the product with the
accumulator (wire `m + 2j + 2`). -/
def ztG (m : ℕ) : ℕ → List Gt
  | 0 => [Gt.const 1]
  | i + 1 => ztG m i ++ [Gt.not i, Gt.and (m + 2 * i) (m + 2 * i + 1)]

theorem length_ztG (m : ℕ) : ∀ i, (ztG m i).length = 2 * i + 1
  | 0 => rfl
  | i + 1 => by rw [ztG, List.length_append, length_ztG m i]; simp; ring

theorem ztG_WF (m : ℕ) : ∀ i, WF m (ztG m i)
  | 0 => fun j hj => by
    simp only [ztG, List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    trivial
  | i + 1 => by
    rw [ztG]
    refine WF_append (ztG_WF m i) ?_
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rw [length_ztG]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · show i < m + (2 * i + 1) + 0; omega
    · show m + 2 * i < m + (2 * i + 1) + 1 ∧ m + 2 * i + 1 < m + (2 * i + 1) + 1; omega

/-- **The zero test**: the accumulator after `i ≤ m` inputs is `1` exactly when the inputs
`0, …, i - 1` are `0`. -/
theorem run_ztG (w : ℕ → ZMod 2) (m : ℕ) : ∀ i, i ≤ m →
    run w m (ztG m i) (m + 2 * i) = if ∀ j < i, w j = 0 then 1 else 0
  | 0, _ => by
    simp only [ztG, mul_zero, add_zero, run_cons_self, Gt.val]
    simp
  | i + 1, hi => by
    have e1 : ztG m (i + 1) = (ztG m i ++ [Gt.not i]) ++ [Gt.and (m + 2 * i) (m + 2 * i + 1)] := by
      rw [ztG, List.append_assoc]; rfl
    have hl : (ztG m i ++ [Gt.not i]).length = 2 * i + 2 := by
      rw [List.length_append, length_ztG]; rfl
    have e2 : m + 2 * (i + 1) = m + (ztG m i ++ [Gt.not i]).length := by rw [hl]; ring
    rw [e1, e2, run_get]
    simp only [Gt.val]
    -- the accumulator and the negation
    have hacc : run w m (ztG m i ++ [Gt.not i]) (m + 2 * i) = run w m (ztG m i) (m + 2 * i) := by
      rw [run_append, run_lt _ _ _ (by rw [length_ztG]; omega)]
    have hneg : run w m (ztG m i ++ [Gt.not i]) (m + 2 * i + 1) = 1 + w i := by
      have : m + 2 * i + 1 = m + (ztG m i).length := by rw [length_ztG]; omega
      rw [this, show ztG m i ++ [Gt.not i] = ztG m i ++ Gt.not i :: [] from rfl, run_get]
      simp only [Gt.val]
      rw [run_lt _ _ _ (by omega)]
    rw [hacc, hneg, run_ztG w m i (by omega)]
    by_cases hall : ∀ j < i, w j = 0
    · rw [ite_eq_left hall]
      by_cases hw : w i = 0
      · rw [ite_eq_left (fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hall j hj
          · exact hw), hw]
        ring
      · rw [ite_eq_right (fun h => hw (h i (by omega)))]
        have : w i = 1 := by
          have := ZMod.val_lt (w i); revert hw; generalize w i = c; revert c; decide
        rw [this]; decide
    · rw [ite_eq_right hall, ite_eq_right (fun h => hall fun j hj => h j (by omega)), zero_mul]

/-! ### Algebra of the amplification round -/

section Alg

variable {Z Q : Type*} [Fintype Z] [DecidableEq Z] [Fintype Q] [DecidableEq Q]

/-- **Intertwining passes to adjoints** of unitaries. -/
theorem intertwine_adj {A : Matrix Z Z ℂ} {E : Matrix Z Q ℂ} {C : Matrix Q Q ℂ}
    (hA : A ∈ unitaryGroup Z ℂ) (hC : C ∈ unitaryGroup Q ℂ) (h : A * E = E * C) :
    Aᴴ * E = E * Cᴴ := by
  have hAA : Aᴴ * A = 1 := by simpa [star_eq_conjTranspose] using hA.1
  have hCC : C * Cᴴ = 1 := by simpa [star_eq_conjTranspose] using hC.2
  calc Aᴴ * E = Aᴴ * E * (C * Cᴴ) := by rw [hCC, Matrix.mul_one]
    _ = Aᴴ * (E * C) * Cᴴ := by simp only [Matrix.mul_assoc]
    _ = Aᴴ * (A * E) * Cᴴ := by rw [h]
    _ = E * Cᴴ := by rw [← Matrix.mul_assoc, hAA, Matrix.one_mul]

omit [DecidableEq Z] [DecidableEq Q] in
/-- **Five intertwined factors.** -/
theorem intertwine5 {A₁ A₂ A₃ A₄ A₅ : Matrix Z Z ℂ} {E : Matrix Z Q ℂ}
    {B₁ B₂ B₃ B₄ B₅ : Matrix Q Q ℂ} (h₁ : A₁ * E = E * B₁) (h₂ : A₂ * E = E * B₂)
    (h₃ : A₃ * E = E * B₃) (h₄ : A₄ * E = E * B₄) (h₅ : A₅ * E = E * B₅) :
    A₅ * (A₄ * (A₃ * (A₂ * A₁))) * E = E * (B₅ * B₄ * B₃ * B₂ * B₁) := by
  simp only [Matrix.mul_assoc]
  rw [h₁, ← Matrix.mul_assoc A₂, h₂, Matrix.mul_assoc E, ← Matrix.mul_assoc A₃, h₃,
    Matrix.mul_assoc E, ← Matrix.mul_assoc A₄, h₄, Matrix.mul_assoc E, ← Matrix.mul_assoc A₅, h₅,
    Matrix.mul_assoc E]

omit [Fintype Q] in
/-- The reflection about the basis states of `S`, as a diagonal of signs. -/
theorem diag_sgn_ind (P S : Q → Prop) [DecidablePred P] [DecidablePred S] (h : ∀ q, P q ↔ S q) :
    (diagonal fun q => sgn (if P q then 1 else 0)) = 1 - (2 : ℂ) • indMat S := by
  ext q q'
  by_cases hq : q = q'
  · subst hq
    by_cases hP : P q
    · simp [indMat, hP, (h q).1 hP, sgn]; norm_num
    · have hS : ¬ S q := fun h' => hP ((h q).2 h')
      simp [indMat, hP, hS, sgn]
  · simp [indMat, one_apply, hq]

omit [Fintype Q] in
/-- The negated reflection about the basis states of `S`, as a diagonal of signs. -/
theorem diag_sgn_ind_neg (P S : Q → Prop) [DecidablePred P] [DecidablePred S]
    (h : ∀ q, P q ↔ S q) :
    (diagonal fun q => sgn (1 + if P q then 1 else 0)) = -(1 - (2 : ℂ) • indMat S) := by
  ext q q'
  by_cases hq : q = q'
  · subst hq
    by_cases hP : P q
    · have : (1 + 1 : ZMod 2) = 0 := rfl
      simp [indMat, hP, (h q).1 hP, sgn, this]; norm_num
    · have hS : ¬ S q := fun h' => hP ((h q).2 h')
      simp [indMat, hP, hS, sgn]
  · simp [indMat, one_apply, hq]

end Alg

/-! ### The three-call circuit -/

section Amp

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (dW : Fin n ↪ X)

/-- **The wires that must be clean**: the workspace wires of `X` and the two ancillas. -/
abbrev RIn := {x : X // ∀ j, dW j ≠ x} ⊕ Fin 2

/-- The number of wires that must be clean. -/
abbrev rk : ℕ := Fintype.card (RIn dW)

/-- **The scratch wires**: the two ancillas `Sum.inl b` and the `2 rk + 3` work wires of the
reflections `Sum.inr i`. -/
abbrev Sc := Fin 2 ⊕ Fin (2 * rk dW + 3)

/-- The wire of a clean-test input. -/
def inW : RIn dW → X ⊕ Sc dW
  | .inl x => .inl x.1
  | .inr b => .inr (.inl b)

/-- **The positions of the reflection circuits**: the `rk` clean-test inputs, then the work
wires. -/
noncomputable def rPos (i : ℕ) : X ⊕ Sc dW :=
  if h : i < rk dW then inW dW ((Fintype.equivFin (RIn dW)).symm ⟨i, h⟩)
  else if h' : i - rk dW < 2 * rk dW + 3 then .inr (.inr ⟨i - rk dW, h'⟩) else .inr (.inl 0)

/-- The target wire of the reflections. -/
def rTgt : X ⊕ Sc dW := .inr (.inr ⟨2 * rk dW + 2, by omega⟩)

/-- **The reflection about the clean subspace**: the phase oracle of the zero test of the
`rk` wires that must be clean. -/
noncomputable def refl0 : ECirc (X ⊕ Sc dW) :=
  phaseC (rPos dW) (rk dW) (ztG (rk dW) (rk dW)) (rk dW + 2 * rk dW) (rTgt dW)

/-- **The negated reflection**: the phase oracle of the negated zero test. -/
noncomputable def refl1 : ECirc (X ⊕ Sc dW) :=
  phaseC (rPos dW) (rk dW) (ztG (rk dW) (rk dW) ++ [Gt.not (rk dW + 2 * rk dW)])
    (rk dW + (2 * rk dW + 1)) (rTgt dW)

/-- The Hadamards on the two ancillas. -/
def hAnc : ECirc (X ⊕ Sc dW) := [EG.H (.inr (.inl 0)), EG.H (.inr (.inl 1))]

/-- **One call**: the circuit on the wires `X`, then the Hadamards on the two ancillas. -/
def amp3Call {T : Type*} {K : ℕ} (ops : List (EOp T K X)) : List (EOp T K (X ⊕ Sc dW)) :=
  ops.map (EOp.map inlEmb) ++ EOps.ofCirc (hAnc dW)

/-- **The three-call circuit**: the call, the reflection, the adjoint call, the negated
reflection, the call. -/
noncomputable def amp3Ops {T : Type*} {K : ℕ} (ops : List (EOp T K X)) :
    List (EOp T K (X ⊕ Sc dW)) :=
  amp3Call dW ops ++ EOps.ofCirc (refl0 dW) ++ EOps.adj (amp3Call dW ops) ++ EOps.ofCirc (refl1 dW) ++
    amp3Call dW ops

/-- The data wires of the three-call circuit. -/
def dWA : Fin n ↪ X ⊕ Sc dW := dW.trans inlEmb

/-! #### Counts -/

theorem rk_le : rk dW ≤ Fintype.card X + 2 := by
  show Fintype.card ({x : X // ∀ j, dW j ≠ x} ⊕ Fin 2) ≤ _
  rw [Fintype.card_sum, Fintype.card_fin]
  have := Fintype.card_subtype_le (fun x : X => ∀ j, dW j ≠ x)
  omega

theorem card_ampW : Fintype.card (X ⊕ Sc dW) ≤ 3 * Fintype.card X + 9 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have := rk_le dW
  omega

theorem looks_amp3Ops {T : Type*} {K : ℕ} (ops : List (EOp T K X)) :
    EOps.looks (amp3Ops dW ops) = 3 * EOps.looks ops := by
  simp only [amp3Ops, amp3Call, EOps.looks_append, EOps.looks_adj, EOps.looks_map, EOps.looks_ofCirc]
  ring

theorem length_refl0_le : (refl0 dW).length ≤ 304 * rk dW + 194 := by
  have h := length_phaseC_le (rPos dW) (rk dW) (ztG (rk dW) (rk dW)) (rk dW + 2 * rk dW) (rTgt dW)
  rw [length_ztG] at h
  rw [refl0]; omega

theorem length_refl1_le : (refl1 dW).length ≤ 304 * rk dW + 346 := by
  have h := length_phaseC_le (rPos dW) (rk dW) (ztG (rk dW) (rk dW) ++ [Gt.not (rk dW + 2 * rk dW)])
    (rk dW + (2 * rk dW + 1)) (rTgt dW)
  rw [List.length_append, length_ztG, List.length_singleton] at h
  rw [refl1]; omega

theorem gates_amp3Ops {T : Type*} {K : ℕ} (ops : List (EOp T K X)) :
    EOps.gates (amp3Ops dW ops) ≤ 3 * EOps.gates ops + 608 * Fintype.card X + 1762 := by
  have h0 := length_refl0_le dW
  have h1 := length_refl1_le dW
  have h2 := rk_le dW
  simp only [amp3Ops, amp3Call, EOps.gates_append, EOps.gates_adj, EOps.gates_map, EOps.gates_ofCirc,
    hAnc, List.length_cons, List.length_nil]
  omega

/-- **Every operation of the three calls is a gate or a lookup of the circuit, relabelled**: the
forward and adjoint calls query the same words. -/
theorem mem_amp3Ops {T : Type*} {K : ℕ} (ops : List (EOp T K X)) :
    ∀ o ∈ amp3Ops dW ops, (∃ e, o = EOp.g e) ∨
      ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb) := by
  have hc : ∀ o ∈ amp3Call dW ops, (∃ e, o = EOp.g e) ∨
      ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb) := by
    intro o ho
    simp only [amp3Call, List.mem_append, List.mem_map, EOps.ofCirc] at ho
    rcases ho with ⟨o', ho', rfl⟩ | ⟨e, _, rfl⟩
    · cases o' with
      | g e => exact Or.inl ⟨_, rfl⟩
      | look t tgt => exact Or.inr ⟨t, tgt, ho', rfl⟩
    · exact Or.inl ⟨e, rfl⟩
  intro o ho
  simp only [amp3Ops, List.mem_append] at ho
  rcases ho with (((h | h) | h) | h) | h
  · exact hc o h
  · simp only [EOps.ofCirc, List.mem_map] at h
    obtain ⟨e, _, rfl⟩ := h
    exact Or.inl ⟨e, rfl⟩
  · simp only [EOps.adj, List.mem_reverse, List.mem_map] at h
    obtain ⟨o', ho', rfl⟩ := h
    rcases hc o' ho' with ⟨e, rfl⟩ | ⟨t, tgt, hm, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨t, tgt, hm, rfl⟩
  · simp only [EOps.ofCirc, List.mem_map] at h
    obtain ⟨e, _, rfl⟩ := h
    exact Or.inl ⟨e, rfl⟩
  · exact hc o h

/-! #### The states with clean reflection work wires -/

/-- A bit as `0` or `1`. -/
def boolZ (b : Bool) : ZMod 2 := if b then 1 else 0

theorem boolZ_decide (a : ZMod 2) : boolZ (decide (a = 1)) = a := by revert a; decide

theorem decide_eq_iff_boolZ (a : ZMod 2) (b : Bool) : decide (a = 1) = b ↔ a = boolZ b := by
  revert a b; decide

theorem decide_boolZ (b : Bool) : decide (boolZ b = 1) = b := by cases b <;> decide

/-- **The embedding with clean reflection work wires**: the wires `X`, the two ancillas (as two
Booleans) and the work wires `0`. -/
def e0 (q : St X × (Bool × Bool)) : St (X ⊕ Sc dW) :=
  Sum.elim q.1 (Sum.elim ![boolZ q.2.1, boolZ q.2.2] 0)

/-- The decoding of `e0`. -/
def d0 (y : St (X ⊕ Sc dW)) : St X × (Bool × Bool) :=
  (y ∘ Sum.inl, (decide (y (.inr (.inl 0)) = 1), decide (y (.inr (.inl 1)) = 1)))

theorem d0_e0 (q : St X × (Bool × Bool)) : d0 dW (e0 dW q) = q := by
  obtain ⟨x, b₀, b₁⟩ := q
  simp only [d0, e0, Sum.elim_comp_inl, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  cases b₀ <;> cases b₁ <;> rfl

theorem e0_injective : Function.Injective (e0 dW) := Function.LeftInverse.injective (d0_e0 dW)

theorem e0_eq_iff (y : St (X ⊕ Sc dW)) :
    y = e0 dW (d0 dW y) ↔ ∀ s, y (Sum.inr (Sum.inr s)) = 0 := by
  constructor
  · intro h s
    rw [h]
    rfl
  · intro h
    funext w
    rcases w with x | b | s
    · rfl
    · fin_cases b <;> simp [e0, d0, boolZ_decide]
    · simp [e0, h s]

/-- **A circuit on the wires `X`** acts on the clean states as the circuit on `X`, with the
identity on the ancillas. -/
theorem kron_inl_mul_e0 (M : Matrix (St X) (St X) ℂ) :
    (M ⊗ₖ (1 : Matrix (St (Sc dW)) (St (Sc dW)) ℂ)).submatrix (sumSt X (Sc dW)) (sumSt X (Sc dW)) *
        basisEmb (e0 dW) =
      basisEmb (e0 dW) * (M ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) := by
  ext y ⟨x, c⟩
  rw [mul_basisEmb_apply, basisEmb_mul_apply_of_leftInv (d0_e0 dW)]
  simp only [submatrix_apply, kroneckerMap_apply, one_apply, sumSt_apply_fst, sumSt_apply_snd]
  have hcond : (y ∘ Sum.inr = e0 dW (x, c) ∘ Sum.inr) ↔
      (y = e0 dW (d0 dW y) ∧ (d0 dW y).2 = c) := by
    rw [e0_eq_iff]
    constructor
    · intro h
      refine ⟨fun s => congrFun h (Sum.inr s), ?_⟩
      have h0 := congrFun h (Sum.inl 0)
      have h1 := congrFun h (Sum.inl 1)
      simp only [Function.comp_apply, e0, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      simp only [d0, h0, h1, decide_boolZ]
    · rintro ⟨hs, hc⟩
      funext w
      rcases w with b | s
      · simp only [d0, Prod.ext_iff, decide_eq_iff_boolZ] at hc
        fin_cases b
        · simp [e0, hc.1]
        · simp [e0, hc.2]
      · simp [e0, hs s]
  have hd1 : (d0 dW y).1 = y ∘ Sum.inl := rfl
  have he1 : e0 dW (x, c) ∘ Sum.inl = x := rfl
  rw [he1]
  simp only [hcond]
  by_cases hy : y = e0 dW (d0 dW y)
  · by_cases hc : (d0 dW y).2 = c
    · rw [ite_eq_left ⟨hy, hc⟩, ite_eq_left hy, ite_eq_left hc, hd1]
    · rw [ite_eq_right (fun h => hc h.2), ite_eq_left hy, ite_eq_right hc, mul_zero, mul_zero]
  · rw [ite_eq_right (fun h => hy h.1), ite_eq_right hy, mul_zero]

theorem sgn_mul_boolZ (a : ZMod 2) (c : Bool) :
    sgn (a * boolZ c) = if (decide (a = 1) && c) then -1 else 1 := by
  rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;> cases c <;> simp [sgn, boolZ]

/-- **Two Hadamards are `had2`.** -/
theorem matH_mul_matH_boolZ (a b : ZMod 2) (c d : Bool) :
    matH a (boolZ c) * matH b (boolZ d) = had2 (decide (a = 1), decide (b = 1)) (c, d) := by
  simp only [matH, Matrix.of_apply, had2, sgn_mul_boolZ]
  rw [show ∀ x y z w : ℂ, x * y * (z * w) = (x * z) * (y * w) from fun _ _ _ _ => by ring,
    sqrt_two_inv_sq]
  ring

/-- **The Hadamards on the ancillas** act on the clean states as `had2`. -/
theorem hAnc_mul_e0 :
    (hAnc dW).eval * basisEmb (e0 dW) = basisEmb (e0 dW) * ((1 : Matrix (St X) (St X) ℂ) ⊗ₖ had2) := by
  have hnd : ([.inr (.inl 0), .inr (.inl 1)] : List (X ⊕ Sc dW)).Nodup := by simp
  rw [show hAnc dW = hLayer [.inr (.inl 0), .inr (.inl 1)] from rfl, eval_hLayer]
  ext y ⟨x, c⟩
  rw [mul_basisEmb_apply, basisEmb_mul_apply_of_leftInv (d0_e0 dW), prodWires_apply _ _ hnd]
  simp only [kroneckerMap_apply, one_apply, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  have hcond : (∀ w, w ∉ ([.inr (.inl 0), .inr (.inl 1)] : List (X ⊕ Sc dW)) → y w = e0 dW (x, c) w) ↔
      (y ∘ Sum.inl = x ∧ y = e0 dW (d0 dW y)) := by
    rw [e0_eq_iff]
    constructor
    · intro h
      exact ⟨funext fun x' => h (Sum.inl x') (by simp), fun s => h (Sum.inr (Sum.inr s)) (by simp)⟩
    · rintro ⟨h1, h2⟩ w hw
      rcases w with x' | b | s
      · exact congrFun h1 x'
      · fin_cases b <;> simp at hw
      · simp [e0, h2 s]
  have hH : matH (y (.inr (.inl 0))) (e0 dW (x, c) (.inr (.inl 0))) *
      matH (y (.inr (.inl 1))) (e0 dW (x, c) (.inr (.inl 1))) = had2 (d0 dW y).2 c := by
    simp only [e0, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact matH_mul_matH_boolZ _ _ c.1 c.2
  have hd1 : (d0 dW y).1 = y ∘ Sum.inl := rfl
  simp only [hcond, hH, hd1]
  by_cases h2 : y = e0 dW (d0 dW y)
  · by_cases h1 : y ∘ Sum.inl = x
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2, ite_eq_left h1, one_mul]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_left h2, ite_eq_right h1, zero_mul]
  · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]

/-- **One call on the clean states**: the circuit `M` on `X` with `had2` on the ancillas. -/
theorem amp3Call_mul_e0 {T : Type*} {K : ℕ} (G : T → St X → Fin K → ZMod 2)
    (ops : List (EOp T K X)) :
    EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Call dW ops) * basisEmb (e0 dW) =
      basisEmb (e0 dW) * (EOps.eval G ops ⊗ₖ had2) := by
  rw [amp3Call, EOps.eval_append, EOps.eval_ofCirc, EOps.eval_map_inl, Matrix.mul_assoc,
    kron_inl_mul_e0, ← Matrix.mul_assoc, hAnc_mul_e0, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-! #### The reflections on the clean states -/

theorem rPos_lt {i : ℕ} (h : i < rk dW) :
    rPos dW i = inW dW ((Fintype.equivFin (RIn dW)).symm ⟨i, h⟩) := dite_eq_left h

theorem rPos_ge {i : ℕ} (h1 : rk dW ≤ i) (h2 : i - rk dW < 2 * rk dW + 3) :
    rPos dW i = .inr (.inr ⟨i - rk dW, h2⟩) := by
  rw [rPos, dite_eq_right (by omega), dite_eq_left h2]

theorem inW_ne_scratch (r : RIn dW) (s : Fin (2 * rk dW + 3)) : inW dW r ≠ .inr (.inr s) := by
  cases r <;> simp [inW]

theorem inW_injective : Function.Injective (inW dW) := by
  rintro (a | a) (b | b) h <;> simp only [inW, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact congrArg Sum.inr h

theorem rPos_injBelow : InjBelow (rPos dW) (rk dW + (2 * rk dW + 2)) := by
  intro i j hi hj h
  by_cases hik : i < rk dW <;> by_cases hjk : j < rk dW
  · rw [rPos_lt dW hik, rPos_lt dW hjk] at h
    have := (Fintype.equivFin (RIn dW)).symm.injective (inW_injective dW h)
    simpa using congrArg Fin.val this
  · rw [rPos_lt dW hik, rPos_ge dW (by omega) (by omega)] at h
    exact absurd h (inW_ne_scratch dW _ _)
  · rw [rPos_ge dW (by omega) (by omega), rPos_lt dW hjk] at h
    exact absurd h.symm (inW_ne_scratch dW _ _)
  · rw [rPos_ge dW (by omega) (by omega), rPos_ge dW (by omega) (by omega)] at h
    simp only [Sum.inr.injEq, Fin.mk.injEq] at h
    omega

theorem rPos_ne_rTgt {m : ℕ} (hm : m < rk dW + (2 * rk dW + 2)) : rPos dW m ≠ rTgt dW := by
  by_cases h : m < rk dW
  · rw [rPos_lt dW h]; exact inW_ne_scratch dW _ _
  · rw [rPos_ge dW (by omega) (by omega), rTgt]
    simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]
    omega

theorem e0_rPos_ge (q : St X × (Bool × Bool)) {m : ℕ} (h1 : rk dW ≤ m)
    (h2 : m - rk dW < 2 * rk dW + 3) : e0 dW q (rPos dW m) = 0 := by
  rw [rPos_ge dW h1 h2]; rfl

/-- **A phase oracle on the clean states** (`phaseC_mul_basisEmb`). -/
theorem phase_mul_e0 {gs : List Gt} {o : ℕ} (hlen : gs.length ≤ 2 * rk dW + 2)
    (hwf : WF (rk dW) gs) (ho : o < rk dW + gs.length) :
    (phaseC (rPos dW) (rk dW) gs o (rTgt dW)).eval * basisEmb (e0 dW) =
      basisEmb (e0 dW) * diagonal fun q => sgn (run (fun i => e0 dW q (rPos dW i)) (rk dW) gs o) :=
  phaseC_mul_basisEmb ((rPos_injBelow dW).mono (by omega)) hwf ho
    (fun _ hm => rPos_ne_rTgt dW (by omega)) (e0 dW)
    (fun q _ h1 h2 => e0_rPos_ge dW q h1 (by omega)) (fun _ => rfl)

/-- The clean states of the wires `X` and the ancillas: every workspace wire and both ancillas
`0`. -/
abbrev Scl (q : St X × (Bool × Bool)) : Prop :=
  (∀ x : {x : X // ∀ j, dW j ≠ x}, q.1 x.1 = 0) ∧ q.2 = (false, false)

theorem zt_iff (q : St X × (Bool × Bool)) :
    (∀ j < rk dW, e0 dW q (rPos dW j) = 0) ↔ Scl dW q := by
  have hall : (∀ j < rk dW, e0 dW q (rPos dW j) = 0) ↔ ∀ r : RIn dW, e0 dW q (inW dW r) = 0 := by
    constructor
    · intro h r
      have := h _ ((Fintype.equivFin (RIn dW)) r).2
      rwa [rPos_lt dW ((Fintype.equivFin (RIn dW)) r).2, Fin.eta, Equiv.symm_apply_apply] at this
    · intro h j hj
      rw [rPos_lt dW hj]; exact h _
  rw [hall]
  obtain ⟨z, b₀, b₁⟩ := q
  constructor
  · intro h
    refine ⟨fun x => h (.inl x), ?_⟩
    have h0 := h (.inr 0)
    have h1 := h (.inr 1)
    simp only [inW, e0, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
      at h0 h1
    cases b₀ <;> cases b₁ <;> simp_all [boolZ]
  · rintro ⟨h1, h2⟩ r
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rcases r with x | b
    · exact h1 x
    · fin_cases b <;> simp [inW, e0, boolZ]

/-- **The clean embedding of the data** into the wires `X`: the data on the data wires, every other
wire `0`. -/
noncomputable def cleanX : Matrix (St X) (Fin (2 ^ n)) ℂ :=
  basisEmb fun u => (dataSplit dW).symm (u, 0)

omit [Fintype X] in
theorem cleanX_injective :
    Function.Injective fun u : Fin (2 ^ n) => (dataSplit dW).symm (u, 0) := by
  intro u u' h
  have := congrArg (dataSplit dW) h
  simp only [Equiv.apply_symm_apply, Prod.mk.injEq, and_true] at this
  exact this

theorem cleanX_isometry : (cleanX dW)ᴴ * cleanX dW = 1 := basisEmb_isometry (cleanX_injective dW)

/-- **The projector onto the clean subspace** of `X` and the ancillas. -/
theorem ancProj_eq : withAncillas (cleanX dW) * (withAncillas (cleanX dW))ᴴ = indMat (Scl dW) := by
  rw [cleanX, withAncillas_basisEmb]
  refine basisEmb_mul_conjTranspose ?_ _ ?_
  · intro u u' h
    simp only [Prod.mk.injEq, and_true] at h
    exact cleanX_injective dW h
  · rintro ⟨z, c⟩
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(dataSplit dW z).1, ?_⟩
      have hz : (dataSplit dW z).2 = 0 := funext fun x => h1 x
      simp only [Prod.mk.injEq]
      refine ⟨?_, h2.symm⟩
      rw [← hz, Prod.mk.eta, Equiv.symm_apply_apply]
    · rintro ⟨u, hu⟩
      simp only [Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      refine ⟨fun x => ?_, rfl⟩
      have := congrFun (congrArg Prod.snd ((dataSplit dW).apply_symm_apply (u, 0))) x
      rw [dataSplit_apply] at this
      exact this

/-- **The reflection on the clean states** is `1 - 2ΠΠ†`, `Π` the clean embedding with the
ancillas. -/
theorem refl0_mul_e0 : (refl0 dW).eval * basisEmb (e0 dW) =
    basisEmb (e0 dW) * (1 - (2 : ℂ) • (withAncillas (cleanX dW) * (withAncillas (cleanX dW))ᴴ)) := by
  have hrun : ∀ q, run (fun i => e0 dW q (rPos dW i)) (rk dW) (ztG (rk dW) (rk dW))
      (rk dW + 2 * rk dW) = if (∀ j < rk dW, e0 dW q (rPos dW j) = 0) then 1 else 0 :=
    fun q => run_ztG _ _ _ le_rfl
  rw [refl0, phase_mul_e0 dW (by rw [length_ztG]; omega) (ztG_WF _ _) (by rw [length_ztG]; omega),
    ancProj_eq]
  simp only [hrun]
  rw [diag_sgn_ind _ _ (zt_iff dW)]

/-- **The negated reflection on the clean states** is `-(1 - 2ΠΠ†)`. -/
theorem refl1_mul_e0 : (refl1 dW).eval * basisEmb (e0 dW) =
    basisEmb (e0 dW) *
      -(1 - (2 : ℂ) • (withAncillas (cleanX dW) * (withAncillas (cleanX dW))ᴴ)) := by
  have hl : (ztG (rk dW) (rk dW) ++ [Gt.not (rk dW + 2 * rk dW)]).length = 2 * rk dW + 2 := by
    rw [List.length_append, length_ztG]; rfl
  have hwf : WF (rk dW) (ztG (rk dW) (rk dW) ++ [Gt.not (rk dW + 2 * rk dW)]) := by
    refine WF_append (ztG_WF _ _) ?_
    intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    show rk dW + 2 * rk dW < rk dW + (ztG (rk dW) (rk dW)).length + 0
    rw [length_ztG]; omega
  have hrun : ∀ q, run (fun i => e0 dW q (rPos dW i)) (rk dW)
      (ztG (rk dW) (rk dW) ++ [Gt.not (rk dW + 2 * rk dW)]) (rk dW + (2 * rk dW + 1)) =
      1 + if (∀ j < rk dW, e0 dW q (rPos dW j) = 0) then 1 else 0 := by
    intro q
    have e : rk dW + (2 * rk dW + 1) = rk dW + (ztG (rk dW) (rk dW)).length := by rw [length_ztG]
    rw [e, show ztG (rk dW) (rk dW) ++ [Gt.not (rk dW + 2 * rk dW)] =
      ztG (rk dW) (rk dW) ++ Gt.not (rk dW + 2 * rk dW) :: [] from rfl, run_get]
    simp only [Gt.val]
    rw [run_ztG _ _ _ le_rfl]
  rw [refl1, phase_mul_e0 dW (by rw [hl]) hwf (by rw [hl]; omega), ancProj_eq]
  simp only [hrun]
  rw [diag_sgn_ind_neg _ _ (zt_iff dW)]

/-! #### The three calls on the clean states -/

/-- **The three-call circuit on the clean states is one amplification round** of the call
attenuated by the two Hadamard ancillas: `oaaRound (M ⊗ had2) ι ι`, `ι` the data on the data wires
with the workspace and the ancillas clean. -/
theorem amp3Ops_mul_e0 {T : Type*} {K : ℕ} (G : T → St X → Fin K → ZMod 2)
    (ops : List (EOp T K X)) :
    EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW ops) * basisEmb (e0 dW) =
      basisEmb (e0 dW) * oaaRound (Matrix.kronecker (EOps.eval G ops) had2)
        (withAncillas (cleanX dW)) (withAncillas (cleanX dW)) := by
  have hA := amp3Call_mul_e0 dW G ops
  have hC : EOps.eval G ops ⊗ₖ had2 ∈ unitaryGroup (St X × (Bool × Bool)) ℂ :=
    Matrix.kronecker_mem_unitary (EOps.eval_mem_unitaryGroup G ops) had2_mem_unitaryGroup
  have hA' : EOps.eval (fun t y => G t (y ∘ Sum.inl)) (EOps.adj (amp3Call dW ops)) *
      basisEmb (e0 dW) = basisEmb (e0 dW) * (EOps.eval G ops ⊗ₖ had2)ᴴ := by
    rw [EOps.eval_adj]
    exact intertwine_adj (EOps.eval_mem_unitaryGroup _ _) hC hA
  simp only [amp3Ops, EOps.eval_append, EOps.eval_ofCirc]
  rw [intertwine5 hA (refl0_mul_e0 dW) hA' (refl1_mul_e0 dW) hA, oaaRound]
  congr 1
  simp only [Matrix.mul_neg, Matrix.neg_mul]
  rfl

theorem e0_cleanX (u : Fin (2 ^ n)) :
    e0 dW ((dataSplit dW).symm (u, 0), (false, false)) = (dataSplit (dWA dW)).symm (u, 0) := by
  funext w
  rw [dataSplit_symm_zero]
  rcases w with x | b | s
  · simp only [e0, Sum.elim_inl]
    rw [dataSplit_symm_zero]
    by_cases h : ∃ j, dW j = x
    · have h' : ∃ j, dWA dW j = Sum.inl x := by
        obtain ⟨j, hj⟩ := h
        exact ⟨j, by simp [dWA, hj]⟩
      rw [dite_eq_left h, dite_eq_left h']
      congr 1
      apply dW.injective
      have e2 : (Sum.inl (dW h'.choose) : X ⊕ Sc dW) = Sum.inl x := h'.choose_spec
      rw [h.choose_spec, Sum.inl_injective e2]
    · have h' : ¬ ∃ j, dWA dW j = Sum.inl x := by
        rintro ⟨j, hj⟩
        simp only [dWA, Function.Embedding.trans_apply, inlEmb_apply, Sum.inl.injEq] at hj
        exact h ⟨j, hj⟩
      rw [dite_eq_right h, dite_eq_right h']
  · have h' : ¬ ∃ j, dWA dW j = Sum.inr (Sum.inl b) := by
      rintro ⟨j, hj⟩; simp [dWA] at hj
    rw [dite_eq_right h']
    fin_cases b <;> simp [e0, boolZ]
  · have h' : ¬ ∃ j, dWA dW j = Sum.inr (Sum.inr s) := by
      rintro ⟨j, hj⟩; simp [dWA] at hj
    rw [dite_eq_right h']
    rfl

/-- The clean states with the clean data are the clean embedding of the three-call wires. -/
theorem e0_mul_cleanX : basisEmb (e0 dW) * withAncillas (cleanX dW) =
    basisEmb fun u => (dataSplit (dWA dW)).symm (u, 0) := by
  rw [cleanX, withAncillas_basisEmb, basisEmb_mul_basisEmb]
  congr 1
  funext u
  exact e0_cleanX dW u

/-- The clean isometry error in the basis `dataSplit` is at most the error on the wires. -/
theorem cleanV_sub_le {Z : Type*} [Fintype Z] [DecidableEq Z] (dZ : Fin n ↪ Z)
    (M : Matrix (St Z) (St Z) ℂ) (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ‖cleanV dZ M - cleanJ dZ * U‖ ≤
      ‖M * basisEmb (fun u => (dataSplit dZ).symm (u, 0)) -
        basisEmb (fun u => (dataSplit dZ).symm (u, 0)) * U‖ := by
  have hJ : cleanJ dZ = basisEmb fun u => (dataSplit dZ).symm.symm ((dataSplit dZ).symm (u, 0)) := by
    simp only [Equiv.symm_symm, Equiv.apply_symm_apply]; rfl
  have e1 : cleanV dZ M = (M * basisEmb fun u => (dataSplit dZ).symm (u, 0)).submatrix
      (dataSplit dZ).symm id := by
    rw [cleanV, hJ, submatrix_equiv_mul_basisEmb]
  have e2 : cleanJ dZ * U = (basisEmb (fun u => (dataSplit dZ).symm (u, 0)) * U).submatrix
      (dataSplit dZ).symm id := by
    rw [cleanJ, basisEmb_mul_eq_submatrix (dataSplit dZ).symm]
  rw [e1, e2, ← submatrix_sub']
  exact norm_submatrix_le _ (dataSplit dZ).symm.injective Function.injective_id

/-- **The three-call circuit is a clean isometry**: if the clean block of the circuit `ops` is
within `α` of a unitary `U`, the isometry of the three-call circuit on the clean data (with every
lookup reading the same words `G` on the wires `X`) is within `2√2 α` of `J U`
(`clean_isometry_error`). -/
theorem amp3_clean {T : Type*} {K : ℕ} (G : T → St X → Fin K → ZMod 2) (ops : List (EOp T K X))
    {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : U ∈ unitaryGroup (Fin (2 ^ n)) ℂ) {α : ℝ}
    (hα : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G ops) - U‖ ≤ α) :
    ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW ops)) -
        cleanJ (dWA dW) * U‖ ≤ 2 * Real.sqrt 2 * α := by
  have hblk : (cleanX dW)ᴴ * EOps.eval G ops * cleanX dW =
      (cleanJ dW)ᴴ * cleanV dW (EOps.eval G ops) := by
    rw [cleanJ_mul_cleanV, cleanX, basisEmb_compress]
  have h := clean_isometry_error (α := α) (EOps.eval_mem_unitaryGroup G ops) (cleanX_isometry dW)
    (cleanX_isometry dW) hU (by rw [hblk]; exact hα)
  refine (cleanV_sub_le (dWA dW) _ U).trans ?_
  rw [← e0_mul_cleanX dW, ← Matrix.mul_assoc, amp3Ops_mul_e0, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_sub]
  refine (norm_mul_le' _ _).trans ?_
  calc ‖basisEmb (e0 dW)‖ * ‖_‖ ≤ 1 * ‖_‖ :=
        mul_le_mul_of_nonneg_right (norm_basisEmb_le (e0_injective dW)) (norm_nonneg _)
    _ ≤ 2 * Real.sqrt 2 * α := by rw [one_mul]; exact h

end Amp

/-! ### Equal-register synthesis with three calls at the precision parameter `p` -/

/-- **Equal-register synthesis in elementary gates: clean isometry and joint channel with three calls, at the
precision parameter `p` and with the oracle compiled at `p`.** Under `RzSynth` there are `c ≥ 0`
and `k` such that for every `n` and `p`, with the rotation words of the parameters `(n, p)` (length
at most `ℓ = ⌈c (4n + 5p + 65)^k⌉`): the one-traversal circuit `ops`, data wires `dW` and address
adapter of `thm11_elementary_bit_block` at `(n, p)`, and the three-call circuit
`amp3Ops dW ops = call ++ R₀ ++ call† ++ R₁ ++ call` on the wires `X ⊕ Sc dW` (`X` the wires of
`ops`; `Sc dW` the two Hadamard ancillas and the reflection work wires), with

* `3 · (26 J + 106) ≤ 3 (4680 n + 106)` lookups, each one a lookup of `ops` relabelled into `X`
  (the forward and the adjoint calls query the same words);
* at most `4·10^6 Z^6` wires and `7·10^{10} Z^6 (ℓ + 1)` elementary gates, `Z = 1300 (n + p + 1)`;

for every unitary `U` on `n` qubits and every input `U_in` with entries in `DyC (Prm.inExp n p)`
within `2^{-800(n+p+1)}` of those of `U` (**the input promise of `thm11_elementary_bit_block` at
`p`**), with **every lookup of all three calls answered by the same Boolean function**, the address
adapter `adC` followed by `Prm.bitCirc n p U_in` (**the oracle compiled at `p`**, `qOracle n p`),
read on the wires `X`: the isometry `V` of the three-call circuit on the clean data satisfies
`‖V - J U‖ ≤ 2^{-p}/2` (`J` the data on the data wires `dWA dW`, every other wire `0`), and the
joint channel `ρ ↦ V ρ V†` on data and workspace is within diamond norm `2^{-p}` of
`ρ ↦ (J U) ρ (J U)†`. -/
theorem thm11_elementary_amp (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW ops) = 3 * EOps.looks ops ∧
      EOps.looks (amp3Ops dW ops) ≤ 3 * (4680 * n + 106) ∧
      (∀ o ∈ amp3Ops dW ops, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      Fintype.card (CW Wr (Kq n p) (Aq n) ⊕ Sc dW) ≤ 4000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates (amp3Ops dW ops) ≤ 70000000000 * (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      nIn ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧ Wd = awq n p + 1 ∧
      WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      (∃ cf : Aq n ⊕ Wr → ℕ, 2 ≤ Wd ∧ (∀ v, (cf v : ℤ) < 2 ^ (Wd - 1)) ∧ adC = convGs Wd eIn cf 0 ∧
        adO = fun j : Fin (awq n p) => (convOut Wd eIn cf 0).getD j 0) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨c, k, hc0, hw⟩ := rz_words hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hok, hlen⟩ := hw n p
  obtain ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, hlk, hJ, hwi, hg, hnIn, hWd, hwf, hlA, hcf,
    hb⟩ := thm11_elementary_bit_block n p hok hlen
  have hwi' : Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 :=
    hwi.trans (widthE_le n p)
  have hg' : EOps.gates ops ≤ 20000000000 * ((1300 * (n + p + 1)) ^ 6 *
      (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1)) := by
    have := hg.trans (gatesE_le n p _)
    rw [Nat.mul_assoc] at this
    exact this
  have hZ : 1 ≤ (1300 * (n + p + 1)) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hla := looks_amp3Ops dW ops
  refine ⟨wd, hlen, Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, by omega, hla, by omega,
    mem_amp3Ops dW ops, ?_, ?_, hnIn.trans (widthE_le n p), hWd, hwf, hlA, hcf, fun U Uin hU => ?_⟩
  · -- the wires
    have h1 := card_ampW dW
    generalize (1300 * (n + p + 1)) ^ 6 = A at hwi' hZ ⊢
    omega
  · -- the elementary gates
    have h1 := gates_amp3Ops dW ops
    have h4 : (1300 * (n + p + 1)) ^ 6 ≤ (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_assoc]
    generalize (1300 * (n + p + 1)) ^ 6 *
      (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) = P at hg' h4 ⊢
    generalize (1300 * (n + p + 1)) ^ 6 = A at hwi' hZ h4
    omega
  · obtain ⟨hbit, -, hB⟩ := hb U Uin hU
    refine ⟨hbit, ?_⟩
    -- the block error at `p`
    have h3 := εE_ηE n p
    have hδ : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops) -
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
      refine hB.trans ?_
      have e1 : (1 / 2 : ℝ) ^ (p + 1) = (1 / 2 : ℝ) ^ p / 2 := by rw [pow_succ]; ring
      rw [e1] at h3 ⊢
      linarith
    -- the clean isometry of the three calls
    have hcl0 := amp3_clean dW (qWord (qOracle n p Wd eIn adC adO Uin)) ops U.2 hδ
    have hs2 : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
    have hcl : ‖cleanV (dWA dW) (EOps.eval
          (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl)) (amp3Ops dW ops)) -
        cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
      refine hcl0.trans ?_
      have := mul_le_mul_of_nonneg_right hs2 hp0
      linarith
    refine ⟨hcl, ?_⟩
    -- the joint channel
    have hV := cleanV_isometry (dWA dW) (EOps.eval_mem_unitaryGroup
      (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl)) (amp3Ops dW ops))
    have hJU : (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
        (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
      have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
        simpa [star_eq_conjTranspose] using U.2.1
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ (dWA dW))ᴴ,
        cleanJ_isometry (dWA dW), Matrix.one_mul, hUU]
    have h := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl
    have e3 : 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p := by ring
    rw [e3] at h
    exact h

end Elem

end LinearQuerySynthesis
