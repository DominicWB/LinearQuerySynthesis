import LinearQuerySynthesis.Consistency.UniformQGen.TW8.Deps
import LinearQuerySynthesis.Consistency.UniformQGen.W3g.Amp3N

/-!
The value of the twin is `encNL (fun _ => 0) 1 ((amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num num))`.
By `amp3OpsP_num` it is the numbered circuit `amp3N` of the numbered call, at the number of
clean-test wires, the numbered positions, target and ancillas. This file computes these numbers
from the two numbers the twin reads (`numsE`): the width `W = card CTop` and the data numbers `D`.

* `qL W D`: the numbers of the clean-test wires in the order `eRE`: the numbers `k < W` not in `D`,
 ascending, then the two ancillas `W`, `W + 1` (`subList_map_num`, `num_rPosP`).
* `posF`, `amp3V`: the positions and the numbered circuit; **`amp3_val`**: the value is
 `amp3V (numsE n p).width (numsE n p).data (os.map (EOp.num num))`.
* `fwdRC_ztG`: the forward pass of the zero test, explicitly (the phase oracles of the reflections).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open SLC Elem Elem.GenQ NumL

namespace Amp3T

/-- **The numbers of the clean-test wires**: the numbers `k < W` not in `D`, ascending, then the two
ancillas `W`, `W + 1`. -/
def qL (W : ℕ) (D : List ℕ) : List ℕ := (List.range W).filter (fun k => decide (k ∉ D)) ++ [W, W + 1]

/-- **The positions of the reflections** (`rPosP` on numbers): the clean-test wires `Q`, then the
`2 |Q| + 3` work wires `W + 2, W + 3, …`. -/
def posF (W : ℕ) (Q : List ℕ) (i : ℕ) : ℕ :=
  if i < Q.length then Q.getD i 0
  else if i - Q.length < 2 * Q.length + 3 then W + (2 + (i - Q.length)) else W

/-- **The numbered three-call circuit** from the width `W` and the data numbers `D`. -/
def amp3V (W : ℕ) (D : List ℕ) (osN : List (NOp Unit)) : List (NOp Unit) :=
  amp3N osN (qL W D).length (posF W (qL W D)) (W + (2 + (2 * (qL W D).length + 2))) W (W + 1)

theorem amp3N_congr {o o' : List (NOp Unit)} {a a' : ℕ} {f f' : ℕ → ℕ} {t t' h₀ h₀' h₁ h₁' : ℕ}
    (ho : o = o') (ha : a = a') (hf : f = f') (ht : t = t') (e₀ : h₀ = h₀') (e₁ : h₁ = h₁') :
    amp3N o a f t h₀ h₁ = amp3N o' a' f' t' h₀' h₁' := by
  subst ho ha hf ht e₀ e₁; rfl

theorem labels_map_num {α : Type*} [Enum α] :
    (Enum.labels α).map (num : α → ℕ) = List.range (Enum.card α) := by
  apply List.ext_getElem
  · simp [Enum.labels]
  · intro i h1 h2
    simp [Enum.labels, num]

section Chain

variable (n p : ℕ)

theorem data_eq : (numsE n p).data = List.ofFn fun j => num (Sum.inl (dWE n p j) : XTop n p) := rfl

theorem width_eq : (numsE n p).width = Enum.card (CTop n p) := Enum.card_eq

theorem mem_data_iff (x : CTop n p) : num x ∈ (numsE n p).data ↔ ∃ j, dWE n p j = x := by
  rw [data_eq, List.mem_ofFn]
  constructor
  · rintro ⟨j, hj⟩; rw [num_inl] at hj; exact ⟨j, num_injective hj⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, num_inl _⟩

/-- **The clean-test workspace wires, numbered, are the numbers below `W` outside the data.** -/
theorem subList_map_num :
    (Explicit.subList (fun x : CTop n p => ∀ j, dWE n p j ≠ x)).map num =
      (List.range (numsE n p).width).filter (fun k => decide (k ∉ (numsE n p).data)) := by
  rw [width_eq, ← labels_map_num, List.filter_map, Explicit.subList]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [Function.comp_apply, mem_data_iff, not_exists]

/-- **The number of clean-test wires.** -/
theorem rk_eq : rk (dWE n p) = (qL (numsE n p).width (numsE n p).data).length := by
  have h1 := congrArg List.length (subList_map_num n p)
  rw [List.length_map] at h1
  show Fintype.card ({x // ∀ j, dWE n p j ≠ x} ⊕ Fin 2) = _
  rw [Fintype.card_sum, Fintype.card_fin, Explicit.card_subList, h1, qL, List.length_append]
  rfl

theorem card_sub_eq :
    Fintype.card {x : CTop n p // ∀ j, dWE n p j ≠ x} =
      ((List.range (numsE n p).width).filter (fun k => decide (k ∉ (numsE n p).data))).length := by
  rw [Explicit.card_subList, ← subList_map_num, List.length_map]

theorem num_subList_get (j : ℕ) (hj : j < (Explicit.subList (fun x : CTop n p => ∀ j, dWE n p j ≠ x)).length) :
    num ((Explicit.subList (fun x : CTop n p => ∀ j, dWE n p j ≠ x))[j]) =
      (qL (numsE n p).width (numsE n p).data).getD j 0 := by
  have hF := subList_map_num n p
  have hj' : j < ((List.range (numsE n p).width).filter (fun k => decide (k ∉ (numsE n p).data))).length := by
    rw [← hF, List.length_map]; exact hj
  rw [qL, List.getD_append _ _ _ _ hj', List.getD_eq_getElem _ _ hj']
  simp only [← hF, List.getElem_map]

/-- **The numbered positions of the reflections are `posF`.** -/
theorem num_rPosP (i : ℕ) :
    num (rPosP (dWE n p) (eRE n p) i : XTop n p) =
      posF (numsE n p).width (qL (numsE n p).width (numsE n p).data) i := by
  have hrk := rk_eq n p
  have hc := card_sub_eq n p
  have hQ : (qL (numsE n p).width (numsE n p).data).length =
      ((List.range (numsE n p).width).filter (fun k => decide (k ∉ (numsE n p).data))).length + 2 := by
    simp [qL]
  unfold rPosP posF
  by_cases h : i < rk (dWE n p)
  · rw [dite_eq_left h, ite_eq_left (by omega)]
    obtain ⟨r, hr⟩ : ∃ r, (eRE n p).symm ⟨i, h⟩ = r := ⟨_, rfl⟩
    have hv : ((eRE n p r : Fin _) : ℕ) = i := by rw [← hr, Equiv.apply_symm_apply]
    rw [hr]
    rcases r with y | b
    · have hy : ((Explicit.equivFinS (fun x : CTop n p => ∀ j, dWE n p j ≠ x) y : Fin _) : ℕ) = i := hv
      have e1 := Explicit.equivFinS_symm_apply (fun x : CTop n p => ∀ j, dWE n p j ≠ x)
        (Explicit.equivFinS (fun x : CTop n p => ∀ j, dWE n p j ≠ x) y)
      rw [Equiv.symm_apply_apply] at e1
      have hil : i < (Explicit.subList (fun x : CTop n p => ∀ j, dWE n p j ≠ x)).length := by
        rw [← Explicit.card_subList, ← hy]; exact Fin.isLt _
      show num (y : CTop n p) = _
      rw [e1, ← num_subList_get n p i hil]
      congr 2
      exact Fin.ext (by simp only [Fin.val_cast]; exact hy)
    · have hb : Fintype.card {x : CTop n p // ∀ j, dWE n p j ≠ x} + (b : ℕ) = i := hv
      show Enum.card (CTop n p) + (b : ℕ) = _
      rw [← width_eq]
      have hb2 := b.isLt
      rw [qL, List.getD_append_right _ _ _ _ (by omega)]
      rcases (show (b : ℕ) = 0 ∨ (b : ℕ) = 1 by omega) with e | e
      · rw [e] at hb ⊢; rw [show i - _ = 0 by omega]; rfl
      · rw [e] at hb ⊢; rw [show i - _ = 1 by omega]; rfl
  · rw [dite_eq_right h, ite_eq_right (by omega)]
    by_cases h' : i - rk (dWE n p) < 2 * rk (dWE n p) + 3
    · rw [dite_eq_left h', ite_eq_left (by omega)]
      show Enum.card (CTop n p) + (2 + (i - rk (dWE n p))) = _
      rw [← width_eq, hrk]
    · rw [dite_eq_right h', ite_eq_right (by omega)]
      show Enum.card (CTop n p) + 0 = _
      rw [← width_eq]; rfl

theorem num_rTgt :
    num (rTgt (dWE n p) : XTop n p) =
      (numsE n p).width + (2 + (2 * (qL (numsE n p).width (numsE n p).data).length + 2)) := by
  show Enum.card (CTop n p) + (2 + (2 * rk (dWE n p) + 2)) = _
  rw [← width_eq, rk_eq]

/-- **The value of the twin, on numbers.** -/
theorem amp3_val (os : List (EOp Unit 1 (CTop n p))) :
    (amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ)) =
      amp3V (numsE n p).width (numsE n p).data (os.map (EOp.num num)) := by
  rw [amp3OpsP_num (dWE n p) (eRE n p) num_injective os]
  apply amp3N_congr rfl (rk_eq n p) (funext (num_rPosP n p)) (num_rTgt n p)
  · show Enum.card (CTop n p) + 0 = _; rw [← width_eq]; rfl
  · show Enum.card (CTop n p) + 1 = _; rw [← width_eq]

end Chain

/-! ### The forward pass of the zero test -/

theorem fwdRC_append (pos : ℕ → ℕ) : ∀ (k : ℕ) (g₁ g₂ : List Gt),
    fwdRC pos k (g₁ ++ g₂) = fwdRC pos k g₁ ++ fwdRC pos (k + g₁.length) g₂
  | k, [], g₂ => by simp [fwdRC]
  | k, g :: g₁, g₂ => by
    simp only [List.cons_append, fwdRC, fwdRC_append pos (k + 1) g₁ g₂, List.append_assoc,
      List.length_cons]
    congr 3
    omega

/-- The three reversible gates of input `j` of the zero test (after `k` inputs). -/
def triple (pos : ℕ → ℕ) (k j : ℕ) : RCirc ℕ :=
  [RG.CNOT (pos j) (pos (k + 2 * j + 1)), RG.X (pos (k + 2 * j + 1)),
    RG.CCX (pos (k + 2 * j)) (pos (k + 2 * j + 1)) (pos (k + 2 * j + 2))]

/-- **The forward pass of the zero test of `i` inputs, explicitly.** -/
theorem fwdRC_ztG (pos : ℕ → ℕ) (k : ℕ) :
    ∀ i, fwdRC pos k (ztG k i) = RG.X (pos k) :: (List.range i).flatMap (triple pos k)
  | 0 => by simp [ztG, fwdRC, gateRC]
  | i + 1 => by
    rw [ztG, fwdRC_append, fwdRC_ztG pos k i, length_ztG, List.range_succ, List.flatMap_append,
      List.cons_append]
    congr 2
    simp only [fwdRC, gateRC, List.flatMap_cons, List.flatMap_nil, List.append_nil, triple,
      List.cons_append, List.nil_append]
    rw [ite_eq_right (by omega)]
    rw [show k + (2 * i + 1) = k + 2 * i + 1 by omega, show k + 2 * i + 1 + 1 = k + 2 * i + 2 by omega]

/-- The extra gate of the negated zero test. -/
theorem fwdRC_ztG_not (pos : ℕ → ℕ) (k : ℕ) :
    fwdRC pos k (ztG k k ++ [Gt.not (k + 2 * k)]) =
      RG.X (pos k) :: (List.range k).flatMap (triple pos k) ++
        [RG.CNOT (pos (k + 2 * k)) (pos (k + (2 * k + 1))), RG.X (pos (k + (2 * k + 1)))] := by
  rw [fwdRC_append, fwdRC_ztG, length_ztG]
  simp [fwdRC, gateRC]

end Amp3T

end GenA2

end RS

end Refined

end LinearQuerySynthesis

