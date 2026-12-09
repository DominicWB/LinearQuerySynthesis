import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonWires
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen IBC.F1bW1i YC

theorem glFoldOk_of (b : List ℕ → ℕ → Bld (List ℕ)) (P : List ℕ → ℕ → ℕ → Prop) (W : ℕ) (I : List ℕ → Prop)
    (hI : ∀ acc u k', I acc → I ((b acc u).run k').2) :
    ∀ (l acc : List ℕ) (k : ℕ), (∀ acc, I acc → ∀ u ∈ l, ∀ k', k' + ((b acc u).run k').1.length ≤ W → P acc u k') →
      I acc → k + ((l.foldlM b acc).run k).1.length ≤ W → glFoldOk b P l acc k
  | [], _, _, _, _, _ => trivial
  | u :: us, acc, k, h, hacc, hW => by
    rw [glRun_foldlM_cons, List.length_append] at hW
    exact ⟨h acc hacc u (by simp) k (by omega),
      glFoldOk_of b P W I hI us _ _ (fun a ha v hv k' hk' => h a ha v (by simp [hv]) k' hk') (hI acc u k hacc)
        (by omega)⟩

theorem xorAcc_res : ∀ (bs : List ℕ) (acc k : ℕ),
    ((xorAcc acc bs).run k).2 = acc ∨
      (k ≤ ((xorAcc acc bs).run k).2 ∧ ((xorAcc acc bs).run k).2 < k + ((xorAcc acc bs).run k).1.length)
  | [], _, _ => Or.inl rfl
  | b :: bs, acc, k => by
    rcases xorAcc_res bs k (k + 1) with h | h
    · right
      show k ≤ ((xorAcc k bs).run (k + 1)).2 ∧ ((xorAcc k bs).run (k + 1)).2 < k + (((xorAcc k bs).run (k + 1)).1.length + 1)
      rw [h]; omega
    · right
      show k ≤ ((xorAcc k bs).run (k + 1)).2 ∧ ((xorAcc k bs).run (k + 1)).2 < k + (((xorAcc k bs).run (k + 1)).1.length + 1)
      omega

theorem andAcc_res : ∀ (bs : List ℕ) (acc k : ℕ),
    ((andAcc acc bs).run k).2 = acc ∨
      (k ≤ ((andAcc acc bs).run k).2 ∧ ((andAcc acc bs).run k).2 < k + ((andAcc acc bs).run k).1.length)
  | [], _, _ => Or.inl rfl
  | b :: bs, acc, k => by
    rcases andAcc_res bs k (k + 1) with h | h
    · right
      show k ≤ ((andAcc k bs).run (k + 1)).2 ∧ ((andAcc k bs).run (k + 1)).2 < k + (((andAcc k bs).run (k + 1)).1.length + 1)
      rw [h]; omega
    · right
      show k ≤ ((andAcc k bs).run (k + 1)).2 ∧ ((andAcc k bs).run (k + 1)).2 < k + (((andAcc k bs).run (k + 1)).1.length + 1)
      omega

theorem orAcc_res : ∀ (bs : List ℕ) (acc k : ℕ),
    ((orAcc acc bs).run k).2 = acc ∨
      (k ≤ ((orAcc acc bs).run k).2 ∧ ((orAcc acc bs).run k).2 < k + ((orAcc acc bs).run k).1.length)
  | [], _, _ => Or.inl rfl
  | b :: bs, acc, k => by
    rcases orAcc_res bs (k + 2) (k + 3) with h | h
    · right
      show k ≤ ((orAcc (k + 2) bs).run (k + 3)).2 ∧
        ((orAcc (k + 2) bs).run (k + 3)).2 < k + (((orAcc (k + 2) bs).run (k + 3)).1.length + 1 + 1 + 1)
      rw [h]; omega
    · right
      show k ≤ ((orAcc (k + 2) bs).run (k + 3)).2 ∧
        ((orAcc (k + 2) bs).run (k + 3)).2 < k + (((orAcc (k + 2) bs).run (k + 3)).1.length + 1 + 1 + 1)
      omega

/-- **The result of a reduction** is an element of the list or one of its own gates' wires. -/
theorem red_res (o : GlR) (l : List ℕ) (k : ℕ) :
    ((o.den l).run k).2 ∈ l ∨ (k ≤ ((o.den l).run k).2 ∧ ((o.den l).run k).2 < k + ((o.den l).run k).1.length) := by
  cases o <;> cases l with
  | nil => right; simp [GlR.den, xorL, andL, orL, cst0, cst1, gate]
  | cons a as =>
    first
    | (rcases xorAcc_res as a k with h | h
       · left; simp only [GlR.den, xorL]; rw [h]; simp
       · right; exact h)
    | (rcases andAcc_res as a k with h | h
       · left; simp only [GlR.den, andL]; rw [h]; simp
       · right; exact h)
    | (rcases orAcc_res as a k with h | h
       · left; simp only [GlR.den, orL]; rw [h]; simp
       · right; exact h)

/-- The result of a reduction over numbers below `N`, run from `k`, is below `N + k + gates`. -/
theorem red_wires_lt (o : GlR) (l : List ℕ) (k N : ℕ) (hl : ∀ x ∈ l, x < N) :
    ((o.den l).run k).2 < N + k + ((o.den l).run k).1.length := by
  rcases red_res o l k with h | h
  · have := hl _ h; omega
  · omega

end GLM

end D11G

end IBC

end LinearQuerySynthesis
