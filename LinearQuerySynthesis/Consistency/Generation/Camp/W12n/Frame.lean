import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
-- Block-step combinators for the 586-array column-stage generator frame at budget `BdA2`.
-- Provides `Step`, `TabW`, and `genOf` proving tape-preserving `EnvGenZABo`.
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV

set_option autoImplicit false

/-!
# Block steps and the composition of a stage generator (`Steps.lean` at `BdA2`)

A stage generator writes the block of arrays `g, g + 1, …, g + 585` (numbers, integers, then the integer and
the natural table `t` for `t < 292`; `envCA` is zero from table `292` on). Generated from the text:

* `blk E g A i`: the content of array `A` of the block of `E` (`EnvAt`'s layout);
* **`Step g σ₁ σ₂`**: one program family (chosen before the frame `b, a` and the data) takes the block from the
 contents `σ₁ n p` to `σ₂ n p`, from `n, p` in registers `0, 1`, keeps the registers below `b`, the arrays
 below `a` outside the block and the tape, within `K · BdA2 n p · cB Zi` (`b + a < 2^Zi`); `Step.refl`,
 `Step.trans`;
* `sig E g D`: the block with the arrays of the set `D` done (their content `blk`) and the others zero;
* **`TabW F`**: a writer of one array (any array `A < a`, zero on entry) with the content `F n p`, registers
 below `b`, the other arrays below `a` and the tape kept, within `K · BdA2 n p · cB Zi`; **`TabWS F`**: the same
 with two scratch arrays that are zero on entry and on exit; `TabW.toS`;
* `Step.tab`, `Step.tabS`: one more array done;
* `EnvGenZABo`: tape-preserving environment generator predicate (coinciding with `EnvGenZAB` via
 `EnvGenZABo.toZAB`);
* **`genOf`**: a step from the zero block to `sig E g D`, with every array outside `D` of content zero and
 every table from `292` on zero, is `EnvGenZABo BdA2 E g T` for every `T ≥ 292`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12n

open Exec Gen SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB D12

/-! ### The block -/

/-- The content of array `A` of the block of `E` at `g`. -/
def blk (E : Env) (g A i : ℕ) : ℤ :=
  if A = g then (E.en i : ℤ) else if A = g + 1 then E.ez i
  else if (A - g) % 2 = 0 then E.tz ((A - g - 2) / 2) i else (E.tn ((A - g - 3) / 2) i : ℤ)

theorem blk_en (E : Env) (g i : ℕ) : blk E g g i = (E.en i : ℤ) := by
  unfold blk; rw [ite_eq_left rfl]

theorem blk_ez (E : Env) (g i : ℕ) : blk E g (g + 1) i = E.ez i := by
  unfold blk; rw [ite_eq_right (by omega), ite_eq_left rfl]

theorem blk_tz (E : Env) (g t i : ℕ) : blk E g (g + 2 + 2 * t) i = E.tz t i := by
  unfold blk
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; omega

theorem blk_tn (E : Env) (g t i : ℕ) : blk E g (g + 3 + 2 * t) i = (E.tn t i : ℤ) := by
  unfold blk
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 2; omega

/-- **A step of a block generator** from the contents `σ₁` to `σ₂`. -/
def Step (g : ℕ) (σ₁ σ₂ : ℕ → ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∃ (P : ℕ → ℕ → Prog) (K : ℕ), ∀ b a Zi, 8 ≤ b → g + 586 ≤ a → b + a < 2 ^ Zi →
    ∀ n p : ℕ, Triple
      (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ ∀ A, g ≤ A → A < g + 586 → ∀ i, s.arr A i = σ₁ n p A i)
      (P b a)
      (fun s s' => (∀ A, g ≤ A → A < g + 586 → ∀ i, s'.arr A i = σ₂ n p A i) ∧
        (∀ j < b, s'.reg j = s.reg j) ∧ (∀ A < a, (A < g ∨ g + 586 ≤ A) → s'.arr A = s.arr A) ∧
        s'.out = s.out)
      (K * BdA2 n p * cB Zi)

theorem Step.refl (g : ℕ) (σ : ℕ → ℕ → ℕ → ℕ → ℤ) : Step g σ σ := by
  refine ⟨fun _ _ => .skip, 0, fun b a Zi _ _ _ n p s hs => ?_⟩
  obtain ⟨_, _, h2⟩ := hs
  refine ⟨⟨h2, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩, ?_⟩
  show 0 ≤ _
  exact Nat.zero_le _

theorem Step.trans {g : ℕ} {σ₁ σ₂ σ₃ : ℕ → ℕ → ℕ → ℕ → ℤ} (h₁ : Step g σ₁ σ₂) (h₂ : Step g σ₂ σ₃) :
    Step g σ₁ σ₃ := by
  obtain ⟨P₁, K₁, h₁⟩ := h₁
  obtain ⟨P₂, K₂, h₂⟩ := h₂
  refine ⟨fun b a => .seq (P₁ b a) (P₂ b a), K₁ + K₂, fun b a Zi hb ha hZ n p => ?_⟩
  have e : (K₁ + K₂) * BdA2 n p * cB Zi = K₁ * BdA2 n p * cB Zi + K₂ * BdA2 n p * cB Zi := by ring
  rw [e]
  refine Triple.seq (h₁ b a Zi hb ha hZ n p) (fun s s' hs h => ?_) (h₂ b a Zi hb ha hZ n p)
    (fun s s' s'' _ h h' => ?_)
  · obtain ⟨h0, h1, _⟩ := hs
    obtain ⟨k1, k2, _, _⟩ := h
    exact ⟨(k2 0 (by omega)).trans h0, (k2 1 (by omega)).trans h1, k1⟩
  · obtain ⟨_, k2, k3, k4⟩ := h
    obtain ⟨l1, l2, l3, l4⟩ := h'
    exact ⟨l1, fun j hj => (l2 j hj).trans (k2 j hj), fun A hA hA' => (l3 A hA hA').trans (k3 A hA hA'),
      l4.trans k4⟩

/-! ### Done sets -/

open Classical in
/-- The block with the arrays of `D` done and the others zero. -/
noncomputable def sig (E : ℕ → ℕ → Env) (g : ℕ) (D : ℕ → Prop) : ℕ → ℕ → ℕ → ℕ → ℤ :=
  fun n p A i => if D A then blk (E n p) g A i else 0

theorem sig_none (E : ℕ → ℕ → Env) (g : ℕ) : sig E g (fun _ => False) = fun _ _ _ _ => 0 := by
  funext n p A i; simp [sig]

theorem Step.congrD {E : ℕ → ℕ → Env} {g : ℕ} {σ : ℕ → ℕ → ℕ → ℕ → ℤ} {D D' : ℕ → Prop}
    (hD : ∀ B, D B ↔ D' B) (h : Step g σ (sig E g D)) : Step g σ (sig E g D') := by
  have : D = D' := funext fun B => propext (hD B)
  subst this; exact h

/-! ### Writers of one array -/

/-- **A writer of one array**: from `n, p` in registers `0, 1` and array `A` zero, the content `F n p` into
array `A`; registers below `b`, the other arrays below `a` and the tape kept. -/
def TabW (F : ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∃ (P : ℕ → ℕ → ℕ → Prog) (K : ℕ), ∀ A b a Zi, 8 ≤ b → A < a → b + a < 2 ^ Zi →
    ∀ n p : ℕ, Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ ∀ i, s.arr A i = 0) (P A b a)
      (fun s s' => (∀ i, s'.arr A i = F n p i) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
        (∀ B < a, B ≠ A → s'.arr B = s.arr B) ∧ s'.out = s.out)
      (K * BdA2 n p * cB Zi)

/-- **A writer of one array with two scratch arrays** `A₁, A₂`, zero on entry and on exit. -/
def TabWS (F : ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∃ (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prog) (K : ℕ), ∀ A A₁ A₂ b a Zi, 8 ≤ b → A < a → A₁ < a → A₂ < a →
    A ≠ A₁ → A ≠ A₂ → A₁ ≠ A₂ → b + a < 2 ^ Zi →
    ∀ n p : ℕ, Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ (∀ i, s.arr A i = 0) ∧ (∀ i, s.arr A₁ i = 0) ∧
        ∀ i, s.arr A₂ i = 0) (P A A₁ A₂ b a)
      (fun s s' => (∀ i, s'.arr A i = F n p i) ∧ (∀ i, s'.arr A₁ i = 0) ∧ (∀ i, s'.arr A₂ i = 0) ∧
        (∀ j < b, s'.reg j = s.reg j) ∧ (∀ B < a, B ≠ A → B ≠ A₁ → B ≠ A₂ → s'.arr B = s.arr B) ∧
        s'.out = s.out)
      (K * BdA2 n p * cB Zi)

theorem TabW.toS {F : ℕ → ℕ → ℕ → ℤ} (h : TabW F) : TabWS F := by
  obtain ⟨P, K, hP⟩ := h
  refine ⟨fun A _ _ b a => P A b a, K, fun A A₁ A₂ b a Zi hb hA _ _ h1 h2 _ hZ n p s hs => ?_⟩
  obtain ⟨h0, hp, hA0, hA1, hA2⟩ := hs
  obtain ⟨⟨k1, k2, k3, k4⟩, kc⟩ := hP A b a Zi hb hA hZ n p s ⟨h0, hp, hA0⟩
  refine ⟨⟨k1, ?_, ?_, k2, fun B hB hB1 _ _ => k3 B hB hB1, k4⟩, kc⟩
  · intro i; rw [k3 A₁ (by omega) (Ne.symm h1)]; exact hA1 i
  · intro i; rw [k3 A₂ (by omega) (Ne.symm h2)]; exact hA2 i

/-- **One more array done**, by a writer of its content. -/
theorem Step.tab {E : ℕ → ℕ → Env} {g A : ℕ} {D : ℕ → Prop} {F : ℕ → ℕ → ℕ → ℤ} (hF : TabW F)
    (hA : g ≤ A) (hA' : A < g + 586) (hD : ¬ D A) (hE : ∀ n p i, F n p i = blk (E n p) g A i) :
    Step g (sig E g D) (sig E g (fun B => D B ∨ B = A)) := by
  classical
  obtain ⟨P, K, hP⟩ := hF
  refine ⟨fun b a => P A b a, K, fun b a Zi hb ha hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hs
  have hA0 : ∀ i, s.arr A i = 0 := fun i => by
    rw [h2 A hA hA' i]; simp [sig, hD]
  obtain ⟨⟨k1, k2, k3, k4⟩, kc⟩ := hP A b a Zi hb (by omega) hZ n p s ⟨h0, h1, hA0⟩
  refine ⟨⟨fun B hB hB' i => ?_, k2, fun B hB hB' => k3 B hB (by omega), k4⟩, kc⟩
  by_cases hBA : B = A
  · subst hBA; rw [k1 i, hE]; simp [sig]
  · rw [k3 B (by omega) hBA, h2 B hB hB' i]; simp [sig, hBA]

/-- **One more array done**, by a writer with two scratch arrays of the block that are not done. -/
theorem Step.tabS {E : ℕ → ℕ → Env} {g A A₁ A₂ : ℕ} {D : ℕ → Prop} {F : ℕ → ℕ → ℕ → ℤ} (hF : TabWS F)
    (hA : g ≤ A) (hA' : A < g + 586) (h1 : g ≤ A₁) (h1' : A₁ < g + 586) (h2 : g ≤ A₂) (h2' : A₂ < g + 586)
    (hA1 : A ≠ A₁) (hA2 : A ≠ A₂) (h12 : A₁ ≠ A₂) (hD : ¬ D A) (hD1 : ¬ D A₁) (hD2 : ¬ D A₂)
    (hE : ∀ n p i, F n p i = blk (E n p) g A i) :
    Step g (sig E g D) (sig E g (fun B => D B ∨ B = A)) := by
  classical
  obtain ⟨P, K, hP⟩ := hF
  refine ⟨fun b a => P A A₁ A₂ b a, K, fun b a Zi hb ha hZ n p s hs => ?_⟩
  obtain ⟨h0, hp, hs2⟩ := hs
  have z : ∀ B, g ≤ B → B < g + 586 → ¬ D B → ∀ i, s.arr B i = 0 := fun B hB hB' hDB i => by
    rw [hs2 B hB hB' i]; simp [sig, hDB]
  obtain ⟨⟨k1, k1', k1'', k2, k3, k4⟩, kc⟩ := hP A A₁ A₂ b a Zi hb (by omega) (by omega) (by omega)
    hA1 hA2 h12 hZ n p s ⟨h0, hp, z A hA hA' hD, z A₁ h1 h1' hD1, z A₂ h2 h2' hD2⟩
  refine ⟨⟨fun B hB hB' i => ?_, k2, fun B hB hB' => k3 B hB (by omega) (by omega) (by omega), k4⟩, kc⟩
  by_cases hBA : B = A
  · subst hBA; rw [k1 i, hE]; simp [sig]
  · by_cases hB1 : B = A₁
    · subst hB1; rw [k1' i]; simp [sig, hD1, hBA]
    · by_cases hB2 : B = A₂
      · subst hB2; rw [k1'' i]; simp [sig, hD2, hBA]
      · rw [k3 B (by omega) hBA hB1 hB2, hs2 B hB hB' i]; simp [sig, hBA]

/-! ### The final step -/

/-- Tape-preserving environment generator predicate (`s'.out = s.out`), coinciding with `EnvGenZAB`
(`EnvGenZABo.toZAB`). -/
def EnvGenZABo (Bd : ℕ → ℕ → ℕ) (E : (n p : ℕ) → UM n p → Env) (g T : ℕ) : Prop :=
  ∃ (P : ℕ → ℕ → Prog) (K : ℕ), ∀ b a Zi, 8 ≤ b → g + 2 + 2 * T ≤ a → 4 ≤ g → b + a < 2 ^ Zi →
    ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
      Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ (∀ i, s.arr 0 i = (matCells Uin).getD i 0) ∧
          ∀ A, g ≤ A → A < g + 2 + 2 * T → ∀ i, s.arr A i = 0) (P b a)
        (fun s s' => EnvAt s' g T (E n p Uin) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
          (∀ A < a, (A < g ∨ g + 2 + 2 * T ≤ A) → s'.arr A = s.arr A) ∧ s'.out = s.out)
        (K * Bd n p * cB Zi)

/-- Equivalence between `EnvGenZABo` and `EnvGenZAB`. -/
theorem EnvGenZABo.toZAB {Bd : ℕ → ℕ → ℕ} {E : (n p : ℕ) → UM n p → Env} {g T : ℕ}
    (h : EnvGenZABo Bd E g T) : EnvGenZAB Bd E g T :=
  -- `EnvGenZABo` and `EnvGenZAB` coincide definitionally.
  h


/-- **A block generator**: a step from the zero block to the done set `D`, every array outside `D` of content
zero and every table from `292` on zero, gives `EnvGenZAB BdA2 E g T` for every `T ≥ 292`. -/
theorem genOf {E : ℕ → ℕ → Env} {g T : ℕ} {D : ℕ → Prop} (hT : 292 ≤ T)
    (hS : Step g (fun _ _ _ _ => 0) (sig E g D))
    (hD : ∀ n p A, g ≤ A → A < g + 586 → ¬ D A → ∀ i, blk (E n p) g A i = 0)
    (hz : ∀ n p t, 292 ≤ t → ∀ i, (E n p).tz t i = 0 ∧ (E n p).tn t i = 0) :
    EnvGenZABo BdA2 (fun n p _ => E n p) g T := by
  classical
  obtain ⟨P, K, hP⟩ := hS
  refine ⟨P, K, fun b a Zi hb ha hg hZ n p Uin _ s hs => ?_⟩
  obtain ⟨h0, h1, _, h3⟩ := hs
  obtain ⟨⟨k1, k2, k3, k4⟩, kc⟩ := hP b a Zi hb (by omega) hZ n p s
    ⟨h0, h1, fun A hA hA' i => h3 A hA (by omega) i⟩
  have hblk : ∀ A, g ≤ A → A < g + 586 → ∀ i, ((P b a).run s).val.arr A i = blk (E n p) g A i :=
    fun A hA hA' i => by
    rw [k1 A hA hA' i]
    by_cases hDA : D A
    · simp [sig, hDA]
    · simp [sig, hDA, hD n p A hA hA' hDA i]
  have hEA : EnvAt ((P b a).run s).val g T (E n p) := by
    refine ⟨fun i => by rw [hblk g le_rfl (by omega) i, blk_en], fun i => by
      rw [hblk (g + 1) (by omega) (by omega) i, blk_ez], fun t ht i => ?_, fun t ht i => hz n p t (by omega) i⟩
    by_cases ht292 : t < 292
    · rw [hblk (g + 2 + 2 * t) (by omega) (by omega) i, blk_tz,
        hblk (g + 3 + 2 * t) (by omega) (by omega) i, blk_tn]
      exact ⟨rfl, rfl⟩
    · obtain ⟨z1, z2⟩ := hz n p t (by omega) i
      rw [k3 (g + 2 + 2 * t) (by omega) (Or.inr (by omega)), k3 (g + 3 + 2 * t) (by omega) (Or.inr (by omega)),
        h3 (g + 2 + 2 * t) (by omega) (by omega), h3 (g + 3 + 2 * t) (by omega) (by omega), z1, z2]
      simp
  exact ⟨⟨hEA, k2, fun A hA hA' => k3 A hA (by omega), k4⟩, kc⟩

end W12n

end IBC

end LinearQuerySynthesis
