/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.WLift

/-!
# Compute, act, uncompute

A gate controlled by classical data that a let-program computes from the code (the bits of a
record field, a comparison) is implemented by computing the data onto clean wires (Bennett's
construction), acting with a circuit that reads those wires, and uncomputing with the same
Bennett circuit.

* `Enc.mapSt`, **`Impl.conj`**, `Impl.conj_circ`: conjugation by permutations of the basis states
  that move the codes and back.
* `wordBenRC`, **`wordBenRC_spec`**: the Bennett circuit of a let-program adds its output bits to
  the wires `outW`.
* `wordActC`, **`Impl.of_wordAct`**: compute, act, uncompute; the acting circuit is judged through
  the encoding with the outputs written on `outW`.
* `Impl.of_diag`: a circuit near a diagonal of the wires implements the diagonal of the codes.
* `ctwsC`, `crzD`, **`ctwsC_err`**: controlled twirls on a list of control wires, target wires and
  half-angles, near the diagonal of their controlled `R_z`.
* `Impl.append`: the errors of consecutive circuits add.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

variable {W : Type*} [DecidableEq W] [Fintype W]
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ### Conjugation by permutations of the basis states -/

/-- **An encoding moved by a permutation of the basis states.** -/
def Enc.mapSt (E : Enc Y W) (σ : Equiv.Perm (St W)) : Enc Y W where
  enc y := σ (E.enc y)
  dec x := E.dec (σ.symm x)
  dec_enc y := by simp [E.dec_enc]

theorem Enc.mapSt_emb (E : Enc Y W) (σ : Equiv.Perm (St W)) :
    (E.mapSt σ).emb = permMat σ * E.emb := by
  rw [Enc.emb, Enc.emb, permMat_mul_basisEmb]; rfl

/-- **Conjugation by permutations**: if `σ₁` moves the codes and `σ₂` moves them back, a circuit
implementing `G` through the moved encoding, conjugated, implements `G`. -/
theorem Impl.conj {E : Enc Y W} {σ₁ σ₂ : Equiv.Perm (St W)}
    (h2 : ∀ y, σ₂ (σ₁ (E.enc y)) = E.enc y) {M : Matrix (St W) (St W) ℂ} {G : Matrix Y Y ℂ}
    {ε : ℝ} (h : Impl (E.mapSt σ₁) M G ε) : Impl E (permMat σ₂ * M * permMat σ₁) G ε := by
  have e1 : permMat σ₂ * (E.mapSt σ₁).emb = E.emb := by
    rw [Enc.emb, Enc.emb, permMat_mul_basisEmb]
    congr 1; funext y; exact h2 y
  have e : permMat σ₂ * M * permMat σ₁ * E.emb - E.emb * G =
      permMat σ₂ * (M * (E.mapSt σ₁).emb - (E.mapSt σ₁).emb * G) := by
    calc permMat σ₂ * M * permMat σ₁ * E.emb - E.emb * G =
        permMat σ₂ * M * permMat σ₁ * E.emb - permMat σ₂ * (E.mapSt σ₁).emb * G := by rw [e1]
      _ = _ := by rw [Enc.mapSt_emb, Matrix.mul_sub]; simp only [Matrix.mul_assoc]
  unfold Impl at h ⊢
  rw [e, norm_unitary_mul (permMat_mem_unitaryGroup _)]
  exact h

/-- **Conjugation by reversible circuits.** -/
theorem Impl.conj_circ {E : Enc Y W} {C₁ C₂ : RCirc W}
    (h2 : ∀ y, RCirc.perm C₂ (RCirc.perm C₁ (E.enc y)) = E.enc y) {c : ECirc W}
    {G : Matrix Y Y ℂ} {ε : ℝ} (h : Impl (E.mapSt (RCirc.perm C₁)) c.eval G ε) :
    Impl E (RCirc.lower C₁ ++ c ++ RCirc.lower C₂).eval G ε := by
  rw [ECirc.eval_append, ECirc.eval_append, RCirc.eval_lower, RCirc.eval_lower,
    ← Matrix.mul_assoc]
  exact Impl.conj h2 h

/-- **The errors of consecutive circuits add.** -/
theorem Impl.append {E : Enc Y W} {c₁ c₂ : ECirc W} {G₁ G₂ : Matrix Y Y ℂ} {ε₁ ε₂ : ℝ}
    (h₁ : Impl E c₁.eval G₁ ε₁) (h₂ : Impl E c₂.eval G₂ ε₂) (hG₁ : ‖G₁‖ ≤ 1) :
    Impl E (c₁ ++ c₂).eval (G₂ * G₁) (ε₁ + ε₂) := by
  rw [ECirc.eval_append]
  exact Impl.mul h₁ h₂ (ECirc.eval_mem_unitaryGroup c₂) hG₁

/-- **A circuit near a diagonal of the wires implements the diagonal of the codes.** -/
theorem Impl.of_diag {E : Enc Y W} {M : Matrix (St W) (St W) ℂ} {d : St W → ℂ} {ε : ℝ}
    (h : ‖M - diagonal d‖ ≤ ε) : Impl E M (diagonal fun y => d (E.enc y)) ε :=
  Impl.of_near h (diagonal_mul_basisEmb d E.enc)

/-! ### The Bennett circuit of a let-program -/

/-- The Bennett circuit adding the outputs `o` of a let-program to the wires `outW`. -/
def wordBenRC (Wd : ℕ) {n m G : ℕ} (inW : Fin n ↪ W) (outW : Fin m ↪ W)
    (pad : Fin n × Fin (Wd - 1) → W) (work : Fin G → W) (dflt : W) (es : List WExp)
    (o : Fin m → ℕ × ℕ) : RCirc W :=
  bennett (wordPos Wd (Sum.elim inW (Sum.elim pad work)) dflt) (n * Wd)
    (wcirc Wd n (letsProg n es)) (List.ofFn fun j => (progOut Wd n es o j, outW j))

theorem length_wordBenRC_le (Wd : ℕ) {n m G : ℕ} (inW : Fin n ↪ W) (outW : Fin m ↪ W)
    (pad : Fin n × Fin (Wd - 1) → W) (work : Fin G → W) (dflt : W) (es : List WExp)
    (o : Fin m → ℕ × ℕ) :
    (wordBenRC Wd inW outW pad work dflt es o).length ≤
      4 * (wcirc Wd n (letsProg n es)).length + m := by
  have := length_bennett_le (wordPos Wd (Sum.elim inW (Sum.elim pad work)) dflt) (n * Wd)
    (wcirc Wd n (letsProg n es)) (List.ofFn fun j => (progOut Wd n es o j, outW j))
  unfold wordBenRC
  simpa only [List.length_ofFn] using this

/-- **The Bennett circuit of a let-program**: on a state with clean padding and work wires whose
bits on `inW` the program maps to the bits `c`, the circuit adds `c` to the wires `outW` and
changes nothing else. -/
theorem wordBenRC_spec {Wd n m G : ℕ} (hWd : 2 ≤ Wd) {inW : Fin n ↪ W} {outW : Fin m ↪ W}
    {pad : Fin n × Fin (Wd - 1) → W} {work : Fin G → W} {dflt : W}
    (hinj : Function.Injective (Sum.elim inW (Sum.elim pad work)))
    (hout : ∀ a j, Sum.elim inW (Sum.elim pad work) a ≠ outW j)
    {es : List WExp} (hok : LetsOK es n) (hG : 2 + 6 * Wd ^ 2 * letsSize es ≤ G)
    {o : Fin m → ℕ × ℕ} {x : St W} {c : Fin m → ZMod 2}
    (hpad : ∀ p, x (pad p) = 0) (hwork : ∀ g, x (work g) = 0)
    (hP : ProgBits Wd es o (fun i => x (inW i)) c) :
    RCirc.perm (wordBenRC Wd inW outW pad work dflt es o) x =
      (wireLens outW).set x (fun j => x (outW j) + c j) := by
  set b : Fin n → ZMod 2 := fun i => x (inW i) with hb
  obtain ⟨g1, -, g3⟩ := letCirc_spec (by omega) hok (bitsZ b)
    (fun i _ => bitsZ_inRange hWd b i) hP.1
  have hl : (wcirc Wd n (letsProg n es)).length ≤ G := g3.trans hG
  have hnd : ((List.ofFn fun j => (progOut Wd n es o j, outW j)).map Prod.snd).Nodup := by
    simp only [List.map_ofFn, Function.comp_def]
    exact List.nodup_ofFn.2 outW.injective
  have ho := outs_progBits (f := Sum.elim inW (Sum.elim pad work)) (dflt := dflt) hWd hok x
    (fun p => hpad p) hP
  obtain ⟨a1, a2⟩ := bennett_spec ((wordPos_inj _ dflt hinj).mono (by omega)) g1 hnd
    (fun p hp => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp; exact progOut_lt hWd hok hP j)
    (fun p hp m hm => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
      obtain ⟨a, ha⟩ := wordPos_mem (Sum.elim inW (Sum.elim pad work)) dflt
        (show m < n * Wd + G by omega)
      rw [ha]; exact hout a j)
    (fun m hm1 hm2 => by
      rw [wordPos_work (s := m) _ dflt hm1 (by omega)]
      exact hwork _)
  unfold wordBenRC
  funext w
  by_cases hw : ∃ j, outW j = w
  · obtain ⟨j, rfl⟩ := hw
    have a1' := a1 _ (List.mem_ofFn.2 ⟨j, rfl⟩)
    simp only at a1'
    rw [wireLens_set_tgt, a1']
    exact congrArg (x (outW j) + ·) (congrFun ho j)
  · simp only [not_exists] at hw
    rw [wireLens_set_of_not hw, a2 w fun p hp => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp; exact hw j]

/-- **Compute, act, uncompute**: the Bennett circuit of the let-program, the circuit `c`, the
Bennett circuit again. -/
def wordActC (Wd : ℕ) {n m G : ℕ} (inW : Fin n ↪ W) (outW : Fin m ↪ W)
    (pad : Fin n × Fin (Wd - 1) → W) (work : Fin G → W) (dflt : W) (es : List WExp)
    (o : Fin m → ℕ × ℕ) (c : ECirc W) : ECirc W :=
  RCirc.lower (wordBenRC Wd inW outW pad work dflt es o) ++ c ++
    RCirc.lower (wordBenRC Wd inW outW pad work dflt es o)

theorem length_wordActC_le (Wd : ℕ) {n m G : ℕ} (inW : Fin n ↪ W) (outW : Fin m ↪ W)
    (pad : Fin n × Fin (Wd - 1) → W) (work : Fin G → W) (dflt : W) (es : List WExp)
    (o : Fin m → ℕ × ℕ) (c : ECirc W) :
    (wordActC Wd inW outW pad work dflt es o c).length ≤
      2 * (19 * (4 * (wcirc Wd n (letsProg n es)).length + m)) + c.length := by
  have h1 := RCirc.length_lower_le (wordBenRC Wd inW outW pad work dflt es o)
  have h2 := length_wordBenRC_le Wd inW outW pad work dflt es o
  simp only [wordActC, List.length_append]
  omega

/-- **Compute, act, uncompute, as an implementation**: when the let-program computes the bits
`c y` from the bits on `inW` of every code, with clean padding, work and output wires, and the
circuit `c` implements `G` through the encoding `E'` with `c y` written on `outW`, the conjugated
circuit implements `G` through `E` with the same error. -/
theorem Impl.of_wordAct {E : Enc Y W} {Wd n m G : ℕ} (hWd : 2 ≤ Wd) {inW : Fin n ↪ W}
    {outW : Fin m ↪ W} {pad : Fin n × Fin (Wd - 1) → W} {work : Fin G → W} {dflt : W}
    (hinj : Function.Injective (Sum.elim inW (Sum.elim pad work)))
    (hout : ∀ a j, Sum.elim inW (Sum.elim pad work) a ≠ outW j)
    {es : List WExp} (hok : LetsOK es n) (hG : 2 + 6 * Wd ^ 2 * letsSize es ≤ G)
    {o : Fin m → ℕ × ℕ}
    (hpad : ∀ y p, E.enc y (pad p) = 0) (hwork : ∀ y g, E.enc y (work g) = 0)
    (hout0 : ∀ y j, E.enc y (outW j) = 0) (cv : Y → Fin m → ZMod 2)
    (hP : ∀ y, ProgBits Wd es o (fun i => E.enc y (inW i)) (cv y))
    {E' : Enc Y W} (hE' : ∀ y, E'.enc y = (wireLens outW).set (E.enc y) (cv y))
    {c : ECirc W} {Gm : Matrix Y Y ℂ} {ε : ℝ} (hM : Impl E' c.eval Gm ε) :
    Impl E (wordActC Wd inW outW pad work dflt es o c).eval Gm ε := by
  have hne : ∀ a j, ∀ w, Sum.elim inW (Sum.elim pad work) a = w → w ≠ outW j :=
    fun a j w hw => hw ▸ hout a j
  have h1 : ∀ y, RCirc.perm (wordBenRC Wd inW outW pad work dflt es o) (E.enc y) =
      (wireLens outW).set (E.enc y) (cv y) := by
    intro y
    rw [wordBenRC_spec hWd hinj hout hok hG (hpad y) (hwork y) (hP y)]
    congr 1; funext j; rw [hout0, zero_add]
  have hset : ∀ y, ∀ a, (wireLens outW).set (E.enc y) (cv y) (Sum.elim inW (Sum.elim pad work) a) =
      E.enc y (Sum.elim inW (Sum.elim pad work) a) := fun y a =>
    wireLens_set_of_not (fun j e => hout a j e.symm) _ _
  unfold wordActC
  refine Impl.conj_circ (fun y => ?_) (Impl.congr_enc (fun y => ?_) hM)
  · show RCirc.perm _ (RCirc.perm _ (E.enc y)) = E.enc y
    rw [h1, wordBenRC_spec hWd hinj hout hok hG (c := cv y)
      (fun p => (hset y (Sum.inr (Sum.inl p))).trans (hpad y p))
      (fun g => (hset y (Sum.inr (Sum.inr g))).trans (hwork y g))
      (by
        have : (fun i => (wireLens outW).set (E.enc y) (cv y) (inW i)) =
            fun i => E.enc y (inW i) := funext fun i => hset y (Sum.inl i)
        rw [this]; exact hP y)]
    funext w
    by_cases hw : ∃ j, outW j = w
    · obtain ⟨j, rfl⟩ := hw
      rw [wireLens_set_tgt, wireLens_set_tgt, hout0]
      generalize cv y j = b
      revert b; decide
    · simp only [not_exists] at hw
      rw [wireLens_set_of_not hw, wireLens_set_of_not hw]
  · rw [hE']
    exact (h1 y).symm

/-! ### Controlled twirls on lists of wires -/

/-- **Controlled twirls** on a list of control wires, target wires and half-angles. -/
def ctwsC (wd : ℝ → List OG) : List (W × W × ℝ) → ECirc W
  | [] => []
  | p :: l => ctwW p.1 p.2.1 (wd p.2.2) ++ ctwsC wd l

theorem length_ctwsC_le (wd : ℝ → List OG) {L : ℕ} (hL : ∀ β, (wd β).length ≤ L) :
    ∀ l : List (W × W × ℝ), (ctwsC wd l).length ≤ l.length * (2 * L + 2)
  | [] => by simp [ctwsC]
  | p :: l => by
    have h1 := length_ctwsC_le wd hL l
    have h2 := hL p.2.2
    simp only [ctwsC, List.length_append, length_ctwW, List.length_cons]
    nlinarith

/-- The diagonal of the controlled rotations `R_z(2β)` on a clean state: the product over the
list of the entries `R_z(2β)_{x_t x_t}` when the control `x_c` is one. -/
noncomputable def crzD (l : List (W × W × ℝ)) (x : St W) : ℂ :=
  (l.map fun p => if x p.1 = 0 then 1 else rz (2 * p.2.2) (x p.2.1) (x p.2.1)).prod

theorem ctrlW_rz_eq_diagonal {c i : W} (h : c ≠ i) (β : ℝ) :
    ctrlW i (fun r => if r ⟨c, h⟩ = 0 then 1 else rz (2 * β)) =
      diagonal fun x => if x c = 0 then 1 else rz (2 * β) (x i) (x i) := by
  rw [diagonal_eq_ctrlW i]
  congr 1
  funext r
  simp only [split_symm_apply_ne h, split_symm_apply_self]
  split_ifs
  · exact diagonal_one.symm
  · rw [rz]
    congr 1
    funext b
    rw [diagonal_apply_eq]

theorem star_rz_mul_self (t : ℝ) (a : ZMod 2) : star (rz t a a) * rz t a a = 1 := by
  rw [rz_apply_diag]
  exact star_exp_ofReal_mul_I _

/-- **Controlled twirls near their diagonal**: each controlled twirl costs `2η`. -/
theorem ctwsC_err {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    ∀ l : List (W × W × ℝ), (∀ p ∈ l, p.1 ≠ p.2.1) →
      ‖(ctwsC wd l).eval - diagonal (crzD l)‖ ≤ 2 * η * l.length
  | [], _ => by
    have : crzD ([] : List (W × W × ℝ)) = fun _ => 1 := by funext x; simp [crzD]
    rw [this]; simp [ctwsC]
  | p :: l, hl => by
    have hp : p.1 ≠ p.2.1 := hl p (List.mem_cons_self ..)
    have ih := ctwsC_err hwd l fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨γ, hγ⟩ := hwd p.2.2
    have hη : 0 ≤ η := (norm_nonneg _).trans hγ
    have h1 := ctwW_err hp hγ
    rw [ctrlW_rz_eq_diagonal hp] at h1
    set D₁ : Matrix (St W) (St W) ℂ := diagonal fun x =>
      if x p.1 = 0 then 1 else rz (2 * p.2.2) (x p.2.1) (x p.2.1) with hD₁
    have hD : diagonal (crzD (p :: l)) = diagonal (crzD l) * D₁ := by
      rw [hD₁, diagonal_mul_diagonal]
      congr 1; funext x
      simp only [crzD, List.map_cons, List.prod_cons]
      ring
    have hD₁n : ‖D₁‖ ≤ 1 := norm_diagonal_le_one_of fun x => by
      split_ifs
      · simp
      · exact star_rz_mul_self _ _
    have e : (ctwsC wd (p :: l)).eval - diagonal (crzD (p :: l)) =
        (ctwsC wd l).eval * ((ctwW p.1 p.2.1 (wd p.2.2)).eval - D₁) +
          ((ctwsC wd l).eval - diagonal (crzD l)) * D₁ := by
      rw [ctwsC, ECirc.eval_append, hD, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_unitary_mul (ECirc.eval_mem_unitaryGroup _)]
    have h2 : ‖((ctwsC wd l).eval - diagonal (crzD l)) * D₁‖ ≤ 2 * η * l.length :=
      (norm_mul_le' _ _).trans (by
        have := mul_le_mul ih hD₁n (norm_nonneg _) (by positivity)
        simpa using this)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end Elem

end LinearQuerySynthesis
