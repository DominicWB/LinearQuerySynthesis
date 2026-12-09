/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SLExpr

/-!
# The gate count of a compiled let-program, without range conditions

`letCirc_spec` bounds the gates of `wcirc W n (letsProg n es)` by `2 + 6 W² · letsSize es` when
the program is in range at some input. The count does not depend on the input: every register
word has `W` wires, and every instruction compiles to at most `6 W²` gates.

* `compIns_len`, `comp_len`, **`length_wcirc_le`**: at most `2 + 6 W²` gates per instruction.
* `length_letsComp`, **`length_letsCirc_le`**: `(wcirc W n (letsProg n es)).length ≤
  2 + 6 W² · letsSize es`.
-/

namespace LinearQuerySynthesis

namespace SLC

theorem mulAux_len {W z0 : ℕ} {as : List ℕ} (has : as.length = W) :
    ∀ (bs : List ℕ) (k : ℕ) (acc : List ℕ) (j : ℕ), acc.length = W → j + bs.length ≤ W →
      (mulAux W z0 as k acc j bs).1.length ≤ bs.length * (6 * W) ∧
        (mulAux W z0 as k acc j bs).2.length = W
  | [], k, acc, j, hacc, _ => by simp [mulAux, hacc]
  | b :: bs, k, acc, j, hacc, hj => by
    simp only [List.length_cons] at hj
    have h1 := mulStep_length (z0 := z0) (j := j) (b := b) k has hacc (by omega)
    have h2 : (mulStep W z0 as k acc j b).2.length = W := by
      simp only [mulStep]
      rw [addSum_length _ _ _ _ (by simp [hacc]; omega), hacc]
    obtain ⟨ih1, ih2⟩ := mulAux_len has bs (k + (mulStep W z0 as k acc j b).1.length)
      (mulStep W z0 as k acc j b).2 (j + 1) h2 (by omega)
    refine ⟨?_, ih2⟩
    simp only [mulAux, List.length_append, List.length_cons]
    have : W - j ≤ W := Nat.sub_le W j
    have e : (bs.length + 1) * (6 * W) = bs.length * (6 * W) + 6 * W := by ring
    rw [e]
    linarith

theorem mulG_len {W z0 k : ℕ} {as bs : List ℕ} (has : as.length = W) (hbs : bs.length = W) :
    (mulG W z0 k as bs).1.length ≤ 6 * W ^ 2 ∧ (mulG W z0 k as bs).2.length = W := by
  obtain ⟨h1, h2⟩ := mulAux_len (z0 := z0) has bs k (List.replicate W z0) 0 (by simp)
    (by omega)
  refine ⟨?_, h2⟩
  unfold mulG
  rw [hbs] at h1
  nlinarith

/-- One instruction: at most `6 W²` gates and a result word of `W` wires. -/
theorem compIns_len {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W)
    (ins : WIns) :
    (compIns W z0 z1 k R ins).1.length ≤ 6 * W ^ 2 ∧ (compIns W z0 z1 k R ins).2.length = W := by
  have hW2 : W ≤ W ^ 2 := by nlinarith
  cases ins with
  | cst c =>
    refine ⟨?_, ?_⟩
    · simp only [compIns, natG_length]; nlinarith
    · simp [compIns]
  | add i j =>
    have hl : (R i).length = (R j).length := by rw [hR i, hR j]
    refine ⟨?_, ?_⟩
    · simp only [compIns]; rw [addW_length _ _ _ _ hl, hR i]; nlinarith
    · simp only [compIns]; rw [addSum_length _ _ _ _ hl, hR i]
  | sub i j =>
    have hl : (R i).length = (R j).length := by rw [hR i, hR j]
    refine ⟨?_, ?_⟩
    · simp only [compIns]; rw [subG_length _ _ _ _ hl, hR j]; nlinarith
    · simp only [compIns, subOut]; rw [addSum_length _ _ _ _ (by simp [hl]), hR i]
  | mul i j => exact mulG_len (hR i) (hR j)
  | sar i c =>
    refine ⟨?_, ?_⟩
    · simp [compIns]
    · simp only [compIns]; rw [sarW_length, hR i]

/-- **The compiler emits at most `6 W²` gates per instruction**, whatever the register values. -/
theorem comp_len {W z0 z1 : ℕ} : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → (comp W z0 z1 k R n prog).1.length ≤ 6 * W ^ 2 * prog.length
  | [], k, R, n, _ => by simp [comp]
  | ins :: is, k, R, n, hR => by
    obtain ⟨h1, h2⟩ := compIns_len (z0 := z0) (z1 := z1) (k := k) hR ins
    have hR' : ∀ i, (Function.update R n (compIns W z0 z1 k R ins).2 i).length = W := by
      intro i
      by_cases hi : i = n
      · subst hi; rw [Function.update_self, h2]
      · rw [Function.update_of_ne hi, hR i]
    have ih := comp_len (z0 := z0) (z1 := z1) is (k + (compIns W z0 z1 k R ins).1.length)
      (Function.update R n (compIns W z0 z1 k R ins).2) (n + 1) hR'
    simp only [comp, List.length_append, List.length_cons]
    nlinarith

/-- **The gates of a word program**, whatever its inputs. -/
theorem length_wcirc_le (W nIn : ℕ) (prog : List WIns) :
    (wcirc W nIn prog).length ≤ 2 + 6 * W ^ 2 * prog.length := by
  have h := comp_len (W := W) (z0 := nIn * W) (z1 := nIn * W + 1) prog (nIn * W + 2)
    (inWords W) nIn (fun i => by simp [inWords])
  simp only [wcirc, List.length_cons]
  omega

/-- The compiled let-program has `letsSize` instructions. -/
theorem length_letsComp : ∀ (es : List WExp) (env : ℕ → ℕ) (t n : ℕ),
    (letsComp es env t n).1.length = letsSize es
  | [], _, _, _ => by simp [letsComp, letsSize]
  | e :: es, env, t, n => by
    simp only [letsComp, List.length_append, WExp.comp_length, length_letsComp]
    simp [letsSize]

/-- **The gates of a compiled let-program**: at most `2 + 6 W² · letsSize es`, whatever its
inputs. -/
theorem length_letsCirc_le (W nIn : ℕ) (es : List WExp) :
    (wcirc W nIn (letsProg nIn es)).length ≤ 2 + 6 * W ^ 2 * letsSize es := by
  have h := length_wcirc_le W nIn (letsProg nIn es)
  rwa [letsProg, length_letsComp] at h

end SLC

end LinearQuerySynthesis
