import LinearQuerySynthesis.RandomSubcubic.SampledCodes
import LinearQuerySynthesis.RandomSubcubic.WalkPhase
import LinearQuerySynthesis.RandomSubcubic.CnotLifts

/-! The ideal uniform SU(4)-generator walk and the physical proposal law
carry the same multiplicities. Two distinct generator slots can emit the
same physical instruction; their (different) scalar normalisations cannot
be indexed solely by that instruction. We rephase on slot words first,
then push the law forward by the eleven-to-nine map. -/
namespace LinearQuerySynthesis.RandomSubcubic.SlotTwirl
open Matrix TwirlChannel WalkPhase SampledCodes

theorem map_words {α β : Type} (f : α → β) (xs : List α) (g : ℕ) :
    (Walk.wordSeeds xs g).map (List.map f) = Walk.wordSeeds (xs.map f) g := by
  induction g with
  | zero => simp [Walk.wordSeeds]
  | succ g ih =>
    simp only [Walk.wordSeeds, List.map_flatMap, List.flatMap_map, ← ih, List.map_map]
    rfl

theorem map_product {α β τ : Type} [Fintype τ] [DecidableEq τ] (A : β → Matrix τ τ ℂ)
    (f : α → β) (xs : List α) :
    product A (xs.map f) = product (fun a => A (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [product, ih]

theorem map_twirl {α β τ : Type} [Fintype τ] [DecidableEq τ]
    (U : β → Matrix τ τ ℂ) (f : α → β) (xs : List α) (t : ℕ) :
    walkTwirl (fun i : Fin (xs.map f).length => U ((xs.map f).get i)) t =
      walkTwirl (fun i : Fin xs.length => U (f (xs.get i))) t := by
  unfold walkTwirl
  congr 1
  · simp
  · let e : Fin (xs.map f).length ≃ Fin xs.length := finCongr (List.length_map ..)
    exact Fintype.sum_equiv e _ _ (fun i => by simp [e])

/-- The matrix of each physical letter is A; its determinant-one lift in
slot j is c j • A (slot j). Assuming only the modulus-one phase identity,
the actual twirls are equal for every walk length and every tensor order.
Here m≥2 means there is at least one neighbouring pair. -/
theorem actual_walk {τ : Type} [Fintype τ] [DecidableEq τ]
    (A : ℕ → Matrix τ τ ℂ) (c : ℕ → ℂ) (hc : ∀ j, c j * star (c j)=1)
    {m : ℕ} (hm : 2 ≤ m) (g t : ℕ) :
    let slots := Walk.wordSeeds (List.range (11*(m-1))) g
    let physical := Walk.wordSeeds (alphabet m) g
    walkTwirl (fun i : Fin slots.length => product (fun j => c j • A (slot j)) (slots.get i)) t =
      walkTwirl (fun i : Fin physical.length => product A (physical.get i)) t := by
  dsimp only
  rw [letter_twirl (fun j => A (slot j)) c hc]
  let evalLaw := fun (words : List (List ℕ)) =>
    walkTwirl (fun i : Fin words.length => product A (words.get i)) t
  change _ = evalLaw (Walk.wordSeeds (alphabet m) g)
  have hletters : alphabet m = (List.range (11*(m-1))).map slot := by simp [alphabet, hm.not_gt]
  rw [hletters, ← map_words]
  unfold evalLaw
  rw [map_twirl]
  simp only [map_product]

/-- Concrete determinant-normalisation phases for the eleven local slots.
CNOTs in slots 6,7 use ω, and their distinct inverse slots 9,10 use ω†. -/
noncomputable def phaseSlot (j : Fin 11) : ℂ :=
  ![1,1,CnotLifts.eta,CnotLifts.eta,star CnotLifts.eta,star CnotLifts.eta,
    Elem.ω,Elem.ω,1,star Elem.ω,star Elem.ω] j

theorem phaseSlot_unit (j : Fin 11) : phaseSlot j * star (phaseSlot j) = 1 := by
  have hη : star CnotLifts.eta * star (star CnotLifts.eta)=1 := by
    rw [star_star, mul_comm, CnotLifts.eta_unit]
  have hω : star Elem.ω * star (star Elem.ω)=1 := by
    rw [star_star, mul_comm, CnotLifts.omega_unit]
  have h1 : (1:ℂ)*star 1=1 := by simp
  fin_cases j <;> first | exact h1 | exact hη | exact hω |
    exact CnotLifts.eta_unit | exact CnotLifts.omega_unit

theorem phaseSlot_inverse (j : Fin 11) : phaseSlot (inverseSlot j) = star (phaseSlot j) := by
  fin_cases j <;> simp [phaseSlot, inverseSlot]

theorem actual_bhh_walk {τ : Type} [Fintype τ] [DecidableEq τ]
    (A : ℕ → Matrix τ τ ℂ) {m : ℕ} (hm : 2 ≤ m) (g t : ℕ) :
    let slots := Walk.wordSeeds (List.range (11*(m-1))) g
    let physical := Walk.wordSeeds (alphabet m) g
    walkTwirl (fun i : Fin slots.length =>
      product (fun j => phaseSlot (Fin.ofNat 11 j) • A (slot j)) (slots.get i)) t =
    walkTwirl (fun i : Fin physical.length => product A (physical.get i)) t :=
  actual_walk A _ (fun i => phaseSlot_unit (Fin.ofNat 11 i)) hm g t

end LinearQuerySynthesis.RandomSubcubic.SlotTwirl
