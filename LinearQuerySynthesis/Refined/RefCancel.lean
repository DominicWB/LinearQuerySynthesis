/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.AmpEG
import LinearQuerySynthesis.Elem.WLift
import LinearQuerySynthesis.Refined.StgW1

/-!
# Cancelling the preparations of a shared reference

An elementary word circuit in which every Fourier transform prepares its phase-gradient reference,
uses it and unprepares it, `P ++ C ++ P†`, evaluates to the circuit in which only the cores `C`
remain, conjugated by `P`, when every other operation leaves the wires of `P` alone and every word
ignores them: the operations between two transforms commute with `P`, so `P† · Y · P = Y` and the
reference is prepared once (Appendix H.4, "Fourier phase from a reusable register").

* `LocalOn S M`: `M` acts on the wires `S` only; **`LocalOn.comm`**: matrices acting on
  complementary sets of wires commute.
* `EG.wires`, `localOn_mat`: an elementary gate acts on its wires; `localOn_look`: a lookup acts on
  the wires off `S` when it writes and reads no wire of `S`.
* `wiresC`, `OpAvoids`; **`RefRel P e o`**: `o` is `e` with the transforms' references removed;
  `RefRel.map`: relabelling.
* **`RefRel.eval`**: `eval e = P† · eval o · P` for every word assignment that ignores the wires
  of `P`.
* `poolInl`, `WCirc.lift_punit`, **`WImpl.extPool`**: an implementation with a clean pool is one
  with a larger clean pool.
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace Refined

namespace RefC

open Matrix Elem

variable {W : Type*} [DecidableEq W] [Fintype W]

/-! ### Matrices on a set of wires -/

/-- **`M` acts on the wires `S` only**: its entries vanish unless the two states agree off `S`, and
then depend only on their values on `S`. -/
def LocalOn (S : W → Prop) (M : Matrix (St W) (St W) ℂ) : Prop :=
  (∀ x y : St W, (∃ w, ¬ S w ∧ x w ≠ y w) → M x y = 0) ∧
  ∀ x y x' y' : St W, (∀ w, S w → x w = x' w) → (∀ w, S w → y w = y' w) →
    (∀ w, ¬ S w → x w = y w) → (∀ w, ¬ S w → x' w = y' w) → M x y = M x' y'

theorem LocalOn.mono {S S' : W → Prop} {M : Matrix (St W) (St W) ℂ} (h : LocalOn S M)
    (hS : ∀ w, S w → S' w) : LocalOn S' M := by
  refine ⟨fun x y ⟨w, hw, hxy⟩ => h.1 x y ⟨w, fun h' => hw (hS w h'), hxy⟩,
    fun x y x' y' h1 h2 h3 h4 => ?_⟩
  by_cases hA : ∀ w, ¬ S w → x w = y w
  · by_cases hB : ∀ w, ¬ S w → x' w = y' w
    · exact h.2 x y x' y' (fun w hw => h1 w (hS w hw)) (fun w hw => h2 w (hS w hw)) hA hB
    · push Not at hB
      obtain ⟨w, hw, hne⟩ := hB
      have hw' : S' w := by
        by_contra hc
        exact hne (h4 w hc)
      exact absurd (by rw [← h1 w hw', ← h2 w hw']; exact hA w hw) hne
  · push Not at hA
    obtain ⟨w, hw, hne⟩ := hA
    have hw' : S' w := by
      by_contra hc
      exact hne (h3 w hc)
    rw [h.1 x y ⟨w, hw, hne⟩, h.1 x' y' ⟨w, hw, by rw [← h1 w hw', ← h2 w hw']; exact hne⟩]

open Classical in
/-- **Matrices acting on complementary sets of wires commute.** -/
theorem LocalOn.comm {S : W → Prop} {M N : Matrix (St W) (St W) ℂ}
    (hM : LocalOn (fun w => ¬ S w) M) (hN : LocalOn S N) : M * N = N * M := by
  ext x y
  set z₀ : St W := fun w => if S w then x w else y w with hz₀
  set z₁ : St W := fun w => if S w then y w else x w with hz₁
  have e1 : (M * N) x y = M x z₀ * N z₀ y := by
    rw [mul_apply, Finset.sum_eq_single z₀]
    · intro z _ hz
      by_cases h : ∃ w, S w ∧ x w ≠ z w
      · obtain ⟨w, hw, hne⟩ := h
        rw [hM.1 x z ⟨w, by simpa using hw, hne⟩, zero_mul]
      · push Not at h
        have : ∃ w, ¬ S w ∧ z w ≠ y w := by
          by_contra hc
          push Not at hc
          refine hz (funext fun w => ?_)
          by_cases hw : S w
          · rw [hz₀]; simp only [hw, ite_true]; exact (h w hw).symm
          · rw [hz₀]; simp only [hw, ite_false]; exact hc w hw
        rw [hN.1 z y this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have e2 : (N * M) x y = N x z₁ * M z₁ y := by
    rw [mul_apply, Finset.sum_eq_single z₁]
    · intro z _ hz
      by_cases h : ∃ w, ¬ S w ∧ x w ≠ z w
      · rw [hN.1 x z h, zero_mul]
      · push Not at h
        have : ∃ w, ¬ ¬ S w ∧ z w ≠ y w := by
          by_contra hc
          push Not at hc
          refine hz (funext fun w => ?_)
          by_cases hw : S w
          · rw [hz₁]; simp only [hw, ite_true]; exact hc w (by simpa using hw)
          · rw [hz₁]; simp only [hw, ite_false]; exact (h w hw).symm
        rw [hM.1 z y this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hMe : M x z₀ = M z₁ y := by
    refine hM.2 x z₀ z₁ y (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
    · rw [hz₁]; simp [hw]
    · rw [hz₀]; simp [hw]
    · rw [hz₀]; simp only [not_not] at hw; simp [hw]
    · rw [hz₁]; simp only [not_not] at hw; simp [hw]
  have hNe : N z₀ y = N x z₁ := by
    refine hN.2 z₀ y x z₁ (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
    · rw [hz₀]; simp [hw]
    · rw [hz₁]; simp [hw]
    · rw [hz₀]; simp [hw]
    · rw [hz₁]; simp [hw]
  rw [e1, e2, hMe, hNe, mul_comm]

/-! ### Gates and lookups -/

/-- The wires of an elementary gate. -/
def EG.wires : EG W → W → Prop
  | .H i => fun w => w = i
  | .T i => fun w => w = i
  | .Tdg i => fun w => w = i
  | .CNOT c t => fun w => w = c ∨ w = t

theorem localOn_onWire (i : W) (g : Matrix (ZMod 2) (ZMod 2) ℂ) :
    LocalOn (fun w => w = i) (onWire i g) := by
  refine ⟨fun x y ⟨w, hw, hne⟩ => ?_, fun x y x' y' h1 h2 h3 h4 => ?_⟩
  · rw [onWire_apply, ite_eq_right (fun h => hne (h w hw))]
  · rw [onWire_apply, onWire_apply, ite_eq_left (fun w hw => h3 w hw),
      ite_eq_left (fun w hw => h4 w hw), h1 i rfl, h2 i rfl]

theorem localOn_cnot (c t : W) :
    LocalOn (fun w => w = c ∨ w = t) (permMat (cnotPerm c t)) := by
  by_cases hct : c = t
  · subst hct
    have h1 : cnotPerm c c = 1 := by simp [cnotPerm]
    refine ⟨fun x y ⟨w, hw, hne⟩ => ?_, fun x y x' y' h1' h2 h3 h4 => ?_⟩
    · rw [permMat_apply, h1, Equiv.Perm.one_apply, ite_eq_right (fun h => hne (by rw [h]))]
    · rw [permMat_apply, permMat_apply, h1, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
      have : x = y ↔ x' = y' := by
        constructor
        · intro h; funext w
          by_cases hw : w = c
          · subst hw; rw [← h1' w (Or.inl rfl), ← h2 w (Or.inl rfl), h]
          · exact h4 w (by tauto)
        · intro h; funext w
          by_cases hw : w = c
          · subst hw; rw [h1' w (Or.inl rfl), h2 w (Or.inl rfl), h]
          · exact h3 w (by tauto)
      by_cases hx : x = y
      · rw [ite_eq_left hx, ite_eq_left (this.1 hx)]
      · rw [ite_eq_right hx, ite_eq_right (fun h => hx (this.2 h))]
  · have hσ : ∀ y : St W, cnotPerm c t y = Function.update y t (y t + y c) :=
      fun y => cnotPerm_apply hct y
    have key : ∀ x y : St W, x = cnotPerm c t y ↔
        (∀ w, ¬ (w = c ∨ w = t) → x w = y w) ∧ x c = y c ∧ x t = y t + y c := by
      intro x y
      rw [hσ]
      constructor
      · rintro rfl
        refine ⟨fun w hw => ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (fun h => hw (Or.inr h))]
        · rw [Function.update_of_ne hct]
        · rw [Function.update_self]
      · rintro ⟨h1, h2, h3⟩
        funext w
        by_cases hwt : w = t
        · subst hwt; rw [Function.update_self, h3]
        · rw [Function.update_of_ne hwt]
          by_cases hwc : w = c
          · subst hwc; exact h2
          · exact h1 w (by tauto)
    refine ⟨fun x y ⟨w, hw, hne⟩ => ?_, fun x y x' y' h1 h2 h3 h4 => ?_⟩
    · rw [permMat_apply, ite_eq_right (fun h => hne (((key x y).1 h).1 w hw))]
    · rw [permMat_apply, permMat_apply]
      have : x = cnotPerm c t y ↔ x' = cnotPerm c t y' := by
        rw [key, key]
        rw [← h1 c (Or.inl rfl), ← h1 t (Or.inr rfl), ← h2 c (Or.inl rfl), ← h2 t (Or.inr rfl)]
        exact ⟨fun h => ⟨h4, h.2⟩, fun h => ⟨h3, h.2⟩⟩
      by_cases hx : x = cnotPerm c t y
      · rw [ite_eq_left hx, ite_eq_left (this.1 hx)]
      · rw [ite_eq_right hx, ite_eq_right (fun h => hx (this.2 h))]

/-- **An elementary gate acts on its wires.** -/
theorem localOn_mat (g : EG W) : LocalOn (EG.wires g) g.mat := by
  cases g with
  | H i => exact localOn_onWire i _
  | T i => exact localOn_onWire i _
  | Tdg i => exact localOn_onWire i _
  | CNOT c t => exact localOn_cnot c t

/-- **A lookup that writes and reads no wire of `S` acts on the wires off `S`.** -/
theorem localOn_look {K : ℕ} {S : W → Prop} (tgt : Fin K ↪ W) (hS : ∀ k, ¬ S (tgt k))
    (G : St W → Fin K → ZMod 2) (hG : ∀ x x' : St W, (∀ w, ¬ S w → x w = x' w) → G x = G x') :
    LocalOn (fun w => ¬ S w) (permMat ((wireLens tgt).xorEquiv G)) := by
  set σ := (wireLens tgt).xorEquiv G with hσdef
  -- `σ` keeps the wires of `S` and acts on the others through their values only
  have hkeep : ∀ y w, S w → σ y w = y w := fun y w hw => by
    show (wireLens tgt).set y _ w = y w
    exact wireLens_set_of_not (fun k hk => hS k (hk ▸ hw)) _ _
  have hoff : ∀ y y' : St W, (∀ w, ¬ S w → y w = y' w) → ∀ w, ¬ S w → σ y w = σ y' w := by
    intro y y' hyy w hw
    have hset : ∀ (z : St W) (v : Fin K → ZMod 2) (u : W), (wireLens tgt).set z v u =
        if h : ∃ k, tgt k = u then v (tgt.invOfMemRange ⟨u, h⟩) else z u := fun z v u => rfl
    have hg : G ((wireLens tgt).set y 0) = G ((wireLens tgt).set y' 0) := by
      refine hG _ _ fun u hu => ?_
      rw [hset, hset]
      split_ifs
      · rfl
      · exact hyy u hu
    show (wireLens tgt).set y ((wireLens tgt).get y + G ((wireLens tgt).set y 0)) w =
      (wireLens tgt).set y' ((wireLens tgt).get y' + G ((wireLens tgt).set y' 0)) w
    rw [hset, hset, hg]
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      simp only [Pi.add_apply, wireLens_get, Function.Embedding.right_inv_of_invOfMemRange]
      rw [hyy _ hw]
    · exact hyy w hw
  refine ⟨fun x y ⟨w, hw, hne⟩ => ?_, fun x y x' y' h1 h2 h3 h4 => ?_⟩
  · simp only [not_not] at hw
    rw [permMat_apply, ite_eq_right (fun h => hne (by rw [h, hkeep y w hw]))]
  · rw [permMat_apply, permMat_apply]
    have : x = σ y ↔ x' = σ y' := by
      constructor
      · intro h
        funext w
        by_cases hw : S w
        · rw [hkeep y' w hw]; exact h4 w (by simpa using hw)
        · rw [← h1 w hw, h, hoff y y' h2 w hw]
      · intro h
        funext w
        by_cases hw : S w
        · rw [hkeep y w hw]; exact h3 w (by simpa using hw)
        · rw [h1 w hw, h, hoff y' y (fun u hu => (h2 u hu).symm) w hw]
    by_cases hx : x = σ y
    · rw [ite_eq_left hx, ite_eq_left (this.1 hx)]
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx (this.2 h))]

/-! ### The wires of a circuit and operations that avoid them -/

/-- The wires of an elementary circuit. -/
def wiresC (P : ECirc W) (w : W) : Prop := ∃ g ∈ P, EG.wires g w

variable {T : Type*} {K : ℕ}

/-- An operation that touches no wire of `P`: a gate off the wires of `P`, a lookup whose target
avoids them. -/
def OpAvoids (P : ECirc W) : EOp T K W → Prop
  | .g e => ∀ w, EG.wires e w → ¬ wiresC P w
  | .look _ tgt => ∀ k, ¬ wiresC P (tgt k)

theorem localOn_circ {S : W → Prop} {M : Matrix (St W) (St W) ℂ} (hM : LocalOn (fun w => ¬ S w) M)
    (P : ECirc W) (hP : ∀ g ∈ P, ∀ w, EG.wires g w → S w) : M * P.eval = P.eval * M := by
  induction P with
  | nil => simp
  | cons g P ih =>
    rw [ECirc.eval_cons, ← Matrix.mul_assoc, ih (fun g' hg' => hP g' (List.mem_cons_of_mem _ hg')),
      Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    exact LocalOn.comm hM ((localOn_mat g).mono (hP g List.mem_cons_self))

/-- **An operation that avoids the wires of `P` commutes with `P`**, for words that ignore them. -/
theorem op_comm (P : ECirc W) (G : T → St W → Fin K → ZMod 2)
    (hG : ∀ t (x x' : St W), (∀ w, ¬ wiresC P w → x w = x' w) → G t x = G t x')
    (o : EOp T K W) (ho : OpAvoids P o) :
    EOps.eval G [o] * P.eval = P.eval * EOps.eval G [o] := by
  have hP : ∀ g ∈ P, ∀ w, EG.wires g w → wiresC P w := fun g hg w hw => ⟨g, hg, hw⟩
  cases o with
  | g e =>
    simp only [EOps.eval, Matrix.one_mul]
    exact localOn_circ ((localOn_mat e).mono fun w hw => ho w hw) P hP
  | look t tgt =>
    simp only [EOps.eval, Matrix.one_mul]
    exact localOn_circ (localOn_look tgt ho (G t) (hG t)) P hP

theorem ops_comm (P : ECirc W) (G : T → St W → Fin K → ZMod 2)
    (hG : ∀ t (x x' : St W), (∀ w, ¬ wiresC P w → x w = x' w) → G t x = G t x') :
    ∀ (e : List (EOp T K W)), (∀ o ∈ e, OpAvoids P o) →
      EOps.eval G e * P.eval = P.eval * EOps.eval G e
  | [], _ => by simp
  | o :: e, he => by
    rw [show o :: e = [o] ++ e from rfl, EOps.eval_append, Matrix.mul_assoc,
      op_comm P G hG o (he o List.mem_cons_self), ← Matrix.mul_assoc,
      ops_comm P G hG e (fun o' ho' => he o' (List.mem_cons_of_mem _ ho')), Matrix.mul_assoc]

/-! ### Removing the references -/

/-- **The circuit `o` is `e` with the references of its transforms removed**: a transform
`P ++ C ++ P†` becomes its core `C`, an operation that avoids the wires of `P` stays, and the
relation is closed under concatenation and adjoints. -/
inductive RefRel (P : ECirc W) : List (EOp T K W) → List (EOp T K W) → Prop
  | qft (C : ECirc W) : RefRel P (EOps.ofCirc (P ++ C ++ ECirc.adj P)) (EOps.ofCirc C)
  | plain {e : List (EOp T K W)} (h : ∀ o ∈ e, OpAvoids P o) : RefRel P e e
  | append {e₁ e₂ o₁ o₂ : List (EOp T K W)} :
      RefRel P e₁ o₁ → RefRel P e₂ o₂ → RefRel P (e₁ ++ e₂) (o₁ ++ o₂)
  | adj {e o : List (EOp T K W)} : RefRel P e o → RefRel P (EOps.adj e) (EOps.adj o)

/-- **The references cancel**: `eval e = P† · eval o · P` for every word assignment that ignores
the wires of `P`. -/
theorem RefRel.eval {P : ECirc W} {e o : List (EOp T K W)} (h : RefRel P e o)
    (G : T → St W → Fin K → ZMod 2)
    (hG : ∀ t (x x' : St W), (∀ w, ¬ wiresC P w → x w = x' w) → G t x = G t x') :
    EOps.eval G e = (P.eval)ᴴ * EOps.eval G o * P.eval := by
  have hU := ECirc.eval_mem_unitaryGroup P
  have hUU : (P.eval)ᴴ * P.eval = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hUU' : P.eval * (P.eval)ᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 hU
    rwa [Matrix.star_eq_conjTranspose] at this
  induction h with
  | qft C =>
    rw [EOps.eval_ofCirc, EOps.eval_ofCirc, ECirc.eval_append, ECirc.eval_append, ECirc.eval_adj,
      Matrix.mul_assoc]
  | plain he =>
    rw [Matrix.mul_assoc, ops_comm P G hG _ he, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  | append _ _ ih₁ ih₂ =>
    rw [EOps.eval_append, EOps.eval_append, ih₁, ih₂]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.eval (P.eval)ᴴ, hUU', Matrix.one_mul]
  | adj _ ih =>
    rw [EOps.eval_adj, EOps.eval_adj, ih, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]

/-! ### Relabelling -/

variable {W' : Type*} [DecidableEq W'] [Fintype W']

omit [DecidableEq W] [Fintype W] [DecidableEq W'] [Fintype W'] in
theorem EG.wires_map (ι : W ↪ W') (g : EG W) (w' : W') :
    EG.wires (g.map ι) w' ↔ ∃ w, EG.wires g w ∧ ι w = w' := by
  cases g <;> simp only [EG.map, EG.wires] <;> constructor
  all_goals first
    | (rintro rfl; exact ⟨_, rfl, rfl⟩)
    | (rintro ⟨w, rfl, rfl⟩; rfl)
    | (rintro (rfl | rfl)
       · exact ⟨_, Or.inl rfl, rfl⟩
       · exact ⟨_, Or.inr rfl, rfl⟩)
    | (rintro ⟨w, (rfl | rfl), rfl⟩
       · exact Or.inl rfl
       · exact Or.inr rfl)

omit [DecidableEq W] [Fintype W] [DecidableEq W'] [Fintype W'] in
theorem wiresC_map (ι : W ↪ W') (P : ECirc W) (w' : W') :
    wiresC (P.map ι) w' ↔ ∃ w, wiresC P w ∧ ι w = w' := by
  constructor
  · rintro ⟨g', hg', hw'⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    obtain ⟨w, hw, rfl⟩ := (EG.wires_map ι g w').1 hw'
    exact ⟨w, ⟨g, hg, hw⟩, rfl⟩
  · rintro ⟨w, ⟨g, hg, hw⟩, rfl⟩
    exact ⟨g.map ι, List.mem_map.2 ⟨g, hg, rfl⟩, (EG.wires_map ι g _).2 ⟨w, hw, rfl⟩⟩

omit [DecidableEq W] [Fintype W] [DecidableEq W'] [Fintype W'] in
theorem opAvoids_map (ι : W ↪ W') (P : ECirc W) (o : EOp T K W) (h : OpAvoids P o) :
    OpAvoids (P.map ι) (o.map ι) := by
  cases o with
  | g e =>
    intro w' hw' hP
    obtain ⟨w, hw, rfl⟩ := (EG.wires_map ι e w').1 hw'
    obtain ⟨v, hv, hvw⟩ := (wiresC_map ι P _).1 hP
    exact h w hw (by rw [← ι.injective hvw]; exact hv)
  | look t tgt =>
    intro k hP
    obtain ⟨v, hv, hvw⟩ := (wiresC_map ι P _).1 hP
    exact h k (by rw [← ι.injective hvw]; exact hv)

omit [DecidableEq W] [Fintype W] [DecidableEq W'] [Fintype W'] in
theorem ECirc.adj_map (ι : W → W') (c : ECirc W) : (c.map ι).adj = c.adj.map ι := by
  simp only [ECirc.adj, ECirc.map, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

omit [DecidableEq W] [Fintype W] [DecidableEq W'] [Fintype W'] in
theorem EOps.adj_map (ι : W ↪ W') (e : List (EOp T K W)) :
    (EOps.adj e).map (EOp.map ι) = EOps.adj (e.map (EOp.map ι)) := by
  simp only [EOps.adj, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro o _
  cases o with
  | g e => simp only [Function.comp_apply, EOp.adj, EOp.map]; congr 1; cases e <;> rfl
  | look t tgt => rfl

omit [DecidableEq W] [Fintype W] [DecidableEq W'] [Fintype W'] in
theorem EOps.ofCirc_map' (ι : W ↪ W') (c : ECirc W) :
    (EOps.ofCirc c : List (EOp T K W)).map (EOp.map ι) = EOps.ofCirc (c.map ι) := by
  simp only [EOps.ofCirc, ECirc.map, List.map_map]
  rfl

/-- **Relabelling along an embedding** keeps the relation. -/
theorem RefRel.map (ι : W ↪ W') {P : ECirc W} {e o : List (EOp T K W)} (h : RefRel P e o) :
    RefRel (P.map ι) (e.map (EOp.map ι)) (o.map (EOp.map ι)) := by
  induction h with
  | qft C =>
    rw [EOps.ofCirc_map', EOps.ofCirc_map', ECirc.map, ECirc.map, List.map_append,
      List.map_append, ← ECirc.map, ← ECirc.map, ← ECirc.map, ← ECirc.adj_map]
    exact RefRel.qft _
  | plain he =>
    refine RefRel.plain fun o' ho' => ?_
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ho'
    exact opAvoids_map ι P o (he o ho)
  | append _ _ ih₁ ih₂ =>
    rw [List.map_append, List.map_append]
    exact RefRel.append ih₁ ih₂
  | adj _ ih =>
    rw [EOps.adj_map, EOps.adj_map]
    exact RefRel.adj ih

/-- **Removing the references keeps the lookups.** -/
theorem RefRel.looks_eq {P : ECirc W} {e o : List (EOp T K W)} (h : RefRel P e o) :
    EOps.looks e = EOps.looks o := by
  induction h with
  | qft C => rw [EOps.looks_ofCirc, EOps.looks_ofCirc]
  | plain _ => rfl
  | append _ _ ih₁ ih₂ => rw [EOps.looks_append, EOps.looks_append, ih₁, ih₂]
  | adj _ ih => rw [EOps.looks_adj, EOps.looks_adj, ih]

/-- **The circuit with the reference prepared once**: `P`, then `o`, then `P†`, evaluates as `e`
for every word assignment that ignores the wires of `P`. -/
theorem RefRel.eval_once {P : ECirc W} {e o : List (EOp T K W)} (h : RefRel P e o)
    (G : T → St W → Fin K → ZMod 2)
    (hG : ∀ t (x x' : St W), (∀ w, ¬ wiresC P w → x w = x' w) → G t x = G t x') :
    EOps.eval G (EOps.ofCirc P ++ (o ++ EOps.ofCirc (ECirc.adj P))) = EOps.eval G e := by
  rw [h.eval G hG, EOps.eval_append, EOps.eval_append, EOps.eval_ofCirc, EOps.eval_ofCirc,
    ECirc.eval_adj, Matrix.mul_assoc]

end RefC

namespace RS

open Elem

/-! ### Extending a clean pool -/

section ExtPool

variable {Y W P Q : Type*} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype P]
  [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- The register and pool wires inside the register and a larger pool. -/
def poolInl : W ⊕ P ↪ W ⊕ (P ⊕ Q) :=
  ⟨Sum.elim Sum.inl (fun p => Sum.inr (Sum.inl p)), by
    rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at h ⊢ <;> exact h⟩

omit [Fintype Y] [DecidableEq Y] in
/-- **A circuit lifted along the trivial factor is the circuit.** -/
theorem WCirc.lift_punit {T : Type*} {K : ℕ} (c : WCirc T K Y) :
    WCirc.lift ((Equiv.punitProd Y).symm : Y ≃ Unit × Y) c = c := by
  induction c with
  | gate M =>
    show WCirc.gate _ = WCirc.gate M
    rfl
  | look t L =>
    show WCirc.look t (L.lift ((Equiv.punitProd Y).symm : Y ≃ Unit × Y)) = WCirc.look t L
    rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    show WCirc.seq _ _ = _
    rw [ih₁, ih₂]

/-- **An implementation with a clean pool is one with a larger clean pool.** -/
theorem WImpl.extPool {E : Enc Y W} (y₀ : Y) {T : Type*} {K : ℕ} {e : List (EOp T K (W ⊕ P))}
    {c : WCirc T K Y} {ε : ℝ} (h : WImpl (encPool E P) e c ε) :
    WImpl (encPool E (P ⊕ Q)) (e.map (EOp.map poolInl)) c ε := by
  have h' := WImpl.liftPart ((Equiv.punitProd Y).symm : Y ≃ Unit × Y)
    (poolInl (W := W) (P := P) (Q := Q)) (E := encPool E (P ⊕ Q)) y₀ () (fun y w => ?_)
    (fun y y' _ w hw => ?_) h
  · rwa [WCirc.lift_punit] at h'
  · rcases w with w | p <;> rfl
  · rcases w with w | (p | q)
    · exact absurd ⟨.inl w, rfl⟩ hw
    · exact absurd ⟨.inr p, rfl⟩ hw
    · rfl

/-- Operations on the register and a pool, among the register and a larger pool. -/
abbrev liftQ {T : Type*} {K : ℕ} (l : List (EOp T K (W ⊕ P))) : List (EOp T K (W ⊕ (P ⊕ Q))) :=
  l.map (EOp.map poolInl)

/-- **Operations off the reference stay**: operations lifted from the register and a smaller pool
avoid every circuit on the last summand. -/
theorem refRel_liftQ {T : Type*} {K : ℕ} (C : ECirc (W ⊕ (P ⊕ Q)))
    (hC : ∀ w, RefC.wiresC C w → ∃ q, w = .inr (.inr q)) (l : List (EOp T K (W ⊕ P))) :
    RefC.RefRel C (liftQ (Q := Q) l) (liftQ l) := by
  refine RefC.RefRel.plain fun o ho => ?_
  obtain ⟨o', -, rfl⟩ := List.mem_map.1 ho
  have hv : ∀ v : W ⊕ P, ¬ RefC.wiresC C (poolInl v) := by
    intro v hP
    obtain ⟨q, hq⟩ := hC _ hP
    rcases v with v | v
    · change (Sum.inl v : W ⊕ (P ⊕ Q)) = _ at hq
      exact Sum.inl_ne_inr hq
    · change (Sum.inr (Sum.inl v) : W ⊕ (P ⊕ Q)) = _ at hq
      simp at hq
  cases o' with
  | g e =>
    intro w hw hP
    obtain ⟨v, -, rfl⟩ := (RefC.EG.wires_map poolInl e w).1 hw
    exact hv v hP
  | look t tgt =>
    intro k hP
    exact hv (tgt k) hP

end ExtPool

end RS

end Refined

end LinearQuerySynthesis
