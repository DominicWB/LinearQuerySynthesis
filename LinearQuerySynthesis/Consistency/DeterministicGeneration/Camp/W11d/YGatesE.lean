import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YGates
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

set_option autoImplicit false

/-!
# The work bounds of the model cover the emitted blocks

For an environment with `E.TabOK` and a context `ctx` below the bounds `b` (`Bnd ctx b`):

* **`G1.gates_le`**: `|gates of (g.eval E ctx).run k| ≤ G1.ob E b g` (using predicate `GCt`);
* **`GC.gates_le`**: `|gates| + |outputs| ≤ GC.ob E b g` (a word gadget);
* **`AT.length_le`**: `|a.eval E ctx| ≤ AT.ob E b a` (argument-list length estimate).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

open SLC Gen RT YC


theorem flatMap_length_le {α β : Type} (f : α → List β) (X : ℕ) :
    ∀ l : List α, (∀ u ∈ l, (f u).length ≤ X) → (l.flatMap f).length ≤ l.length * X
  | [], _ => by simp
  | a :: l, h => by
    have h1 := flatMap_length_le f X l (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have h2 := h a (by simp)
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem loop_le {k V X : ℕ} (hk : k ≤ V) : k * X ≤ V * (X + 1) :=
  Nat.mul_le_mul hk (Nat.le_succ X)

section Bounds

variable {E : Env} (hT : E.TabOK) {ctx b : List ℕ} (hB : Bnd ctx b)
include hT hB

theorem cntF_le (k : NE) (c : ZE) : cntF E ctx k c ≤ k.vb E b :=
  (List.length_filter_le _ _).trans (by simpa using NE.eval_le_vb hT hB k)

omit hT hB in
/-- The operands of `subsF` and `addsF`: `cnt` lists of `B` wires. -/
theorem ops_len (B n : ℕ) : ∀ y ∈ (List.range n).map (fun l => List.range' (B * (l + 1)) B), y.length ≤ B := by
  intro y hy
  obtain ⟨l, _, rfl⟩ := List.mem_map.1 hy
  simp

/-- **The gates of a gadget call with one output are at most its work bound.** -/
theorem G1.gates_le : ∀ (g : G1) (k : ℕ), ((g.eval E ctx).run k).1.length ≤ G1.ob E b g
  | .k0, k => ((gl_gate _) k).1
  | .k1, k => ((gl_gate _) k).1
  | .nt0, k => ((gl_gate _) k).1
  | .an01, k => ((gl_gate _) k).1
  | .anNt, k => ((gl_bind (gl_gate (.not 1)) (fun nc _ => gl_gate (.and 0 nc))) k).1
  | .mx012, k => ((gl_muxG 0 1 2) k).1
  | .mxNw, k => ((gl_bind (gl_muxG 1 2 3) (fun i _ => gl_muxG 0 i 4)) k).1
  | .eqC B x, k => by
    have h := (gl_eqConstL (List.range (B.eval E ctx)) (x.eval E ctx) k).1
    have hv := NE.eval_le_vb hT hB B
    simp only [List.length_range] at h
    simp only [G1.ob]
    exact h.trans (by omega)
  | .xorR m, k => by
    have h := (gl_xorL (List.range (m.eval E ctx)) k).1
    have hv := NE.eval_le_vb hT hB m
    simp only [List.length_range] at h
    simp only [G1.ob]
    exact h.trans (by omega)
  | .cand m, k => by
    have h := (gl_bind (gl_orL (List.range (m.eval E ctx))) (fun r _ => gl_gate (.and r (m.eval E ctx))) k).1
    have hv := NE.eval_le_vb hT hB m
    simp only [List.length_range] at h
    simp only [G1.ob]
    exact h.trans (by omega)
  | .selS t, k => by
    have h := (gl_selSum (List.range (t.eval E ctx)) (List.range' (t.eval E ctx) (t.eval E ctx)) k).1
    have hv := NE.eval_le_vb hT hB t
    simp only [List.length_range] at h
    simp only [G1.ob]
    exact h.trans (by omega)
  | .fsq m rt h, k => by
    have hg := (gl_fsqL (m.eval E ctx) (fun u v h' => rt.eval E (ctx ++ [u, v, h'])) id (h.eval E ctx) k).1
    have hv := NE.eval_le_vb hT hB m
    have h2 : m.eval E ctx + 1 ≤ (m.vb E b + 1) * (rt.ob + 2) :=
      (Nat.add_le_add_right hv 1).trans (Nat.le_mul_of_pos_right _ (by omega))
    simp only [G1.ob]
    exact hg.trans (by omega)
  | .subsF B idx m c, k => by
    have hg := (gl_bind (g := fun r => pure (r.getD (idx.eval E ctx) 0)) (gl_subsL (List.range (B.eval E ctx))
      ((List.range (cntF E ctx m c)).map fun l => List.range' (B.eval E ctx * (l + 1)) (B.eval E ctx))
      (B.eval E ctx) (by simp) (ops_len _ _)) (fun r _ => gl_pure (P := fun _ : ℕ => True) trivial) k).1
    have hvB := NE.eval_le_vb hT hB B
    have hc := cntF_le hT hB m c
    simp only [List.length_map, List.length_range] at hg
    have h2 : (6 * B.eval E ctx + 1) * cntF E ctx m c ≤ (m.vb E b + 1) * (c.ob + 7 * (B.vb E b + 1) + 1) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) (by omega)
    simp only [G1.ob]
    exact hg.trans (by omega)
  | .lin c K cond, k => by
    have hg := (gl_linL (c.eval E ctx) ((List.range (K.eval E ctx)).filter fun q =>
      decide (cond.eval E (ctx ++ [q]) = 1)) k).1
    have hl := List.length_filter_le (fun q => decide (cond.eval E (ctx ++ [q]) = 1)) (List.range (K.eval E ctx))
    have hv := NE.eval_le_vb hT hB K
    simp only [List.length_range] at hl
    have h2 : K.eval E ctx + 2 ≤ (K.vb E b + 1) * (cond.ob + 2) := by
      have : (K.vb E b + 1) * 2 ≤ (K.vb E b + 1) * (cond.ob + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
    simp only [G1.ob]
    exact hg.trans (by omega)
  | .norR m, k => by
    have h := (gl_norL (List.range (m.eval E ctx)) k).1
    have hv := NE.eval_le_vb hT hB m
    simp only [List.length_range] at h
    simp only [G1.ob]
    exact h.trans (by omega)
  | .addsF e m c, k => by
    have hg := (gl_bind (gl_addsL (List.range (e.eval E ctx))
      ((List.range (cntF E ctx m c)).map fun l => List.range' (e.eval E ctx * (l + 1)) (e.eval E ctx))
      (e.eval E ctx) (by simp)) (fun r hr => (gl_norL r).mono (n' := 3 * e.eval E ctx + 2) (by omega)
        (fun _ h => h)) k).1
    have hve := NE.eval_le_vb hT hB e
    have hc := cntF_le hT hB m c
    simp only [List.length_map, List.length_range] at hg
    have h2 : (5 * e.eval E ctx + 1) * cntF E ctx m c ≤ (m.vb E b + 1) * (c.ob + 6 * (e.vb E b + 1) + 1) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) (by omega)
    simp only [G1.ob]
    exact hg.trans (by omega)
  | .leC B x, k => by
    have h := (gl_leConstL (List.range (B.eval E ctx)) (x.eval E ctx) k).1
    have hv := NE.eval_le_vb hT hB B
    simp only [List.length_range] at h
    simp only [G1.ob]
    exact h.trans (by omega)
  | .addNor e, k => by
    have h := (gl_bind (gl_addL (List.range (e.eval E ctx)) (List.range' (e.eval E ctx) (e.eval E ctx)))
      (fun r hr => (gl_norL r).mono (n' := 3 * (List.range (e.eval E ctx)).length + 2) (by omega)
        (fun _ h => h)) k).1
    have hv := NE.eval_le_vb hT hB e
    simp only [List.length_range] at h
    simp only [G1.ob]
    exact h.trans (by omega)
  | .andR m, k => by
    have h := (gl_andL (List.range (m.eval E ctx)) k).1
    have hv := NE.eval_le_vb hT hB m
    simp only [List.length_range] at h
    simp only [G1.ob]
    exact h.trans (by omega)
  | .orR m, k => by
    have h := (gl_orL (List.range (m.eval E ctx)) k).1
    have hv := NE.eval_le_vb hT hB m
    simp only [List.length_range] at h
    simp only [G1.ob]
    exact h.trans (by omega)

/-- **The gates and the output wires of a word gadget are at most its work bound.** -/
theorem GC.gates_le : ∀ (g : GC) (k : ℕ),
    ((g.eval E ctx).run k).1.length + ((g.eval E ctx).run k).2.length ≤ GC.ob E b g
  | .nil, _ => le_refl 0
  | .fmul m rd, k => by
    obtain ⟨hg, hl⟩ := gl_fmulL (m.eval E ctx) (fun d h => rd.eval E (ctx ++ [d, h])) id (m.eval E ctx + ·) k
    have hv := NE.eval_le_vb hT hB m
    have h1 : (m.eval E ctx + 1) ^ 2 ≤ (m.vb E b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : m.eval E ctx ≤ (m.eval E ctx + 1) ^ 2 := by nlinarith
    have h3 : 4 * (m.vb E b + 1) ^ 2 * 3 ≤ 4 * (m.vb E b + 1) ^ 2 * (rd.ob + 3) := Nat.mul_le_mul_left _ (by omega)
    simp only [GC.eval, GC.ob]
    rw [hl]
    omega
  | .faddMul m rd, k => by
    obtain ⟨hg, hl⟩ := gl_faddMulL (m.eval E ctx) (fun d h => rd.eval E (ctx ++ [d, h])) id (m.eval E ctx + ·)
      (2 * m.eval E ctx + ·) k
    have hv := NE.eval_le_vb hT hB m
    have h1 : (m.eval E ctx + 1) ^ 2 ≤ (m.vb E b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : m.eval E ctx ≤ (m.eval E ctx + 1) ^ 2 := by nlinarith
    have h3 : 4 * (m.vb E b + 1) ^ 2 * 3 ≤ 4 * (m.vb E b + 1) ^ 2 * (rd.ob + 3) := Nat.mul_le_mul_left _ (by omega)
    simp only [GC.eval, GC.ob]
    rw [hl]
    omega
  | .incR B, k => by
    obtain ⟨hg, hl⟩ := gl_incL (List.range (B.eval E ctx)) (B.eval E ctx) k
    have hv := NE.eval_le_vb hT hB B
    simp only [List.length_range] at hg hl
    simp only [GC.eval, GC.ob]
    omega
  | .negR e, k => by
    obtain ⟨hg, hl⟩ := gl_negL (List.range (e.eval E ctx)) k
    have hv := NE.eval_le_vb hT hB e
    simp only [List.length_range] at hg hl
    simp only [GC.eval, GC.ob]
    omega
  | .sumExt B s l, k => by
    obtain ⟨hg, hl⟩ := gl_sumExtL (B.eval E ctx) ((List.range (s.eval E ctx)).map fun i =>
      List.range' (l.eval E ctx * i) (l.eval E ctx)) k
    have hvB := NE.eval_le_vb hT hB B
    have hvs := NE.eval_le_vb hT hB s
    simp only [List.length_map, List.length_range] at hg
    have h2 : 5 * B.eval E ctx * s.eval E ctx ≤ (s.vb E b + 1) * (7 * (B.vb E b + 1)) :=
      calc 5 * B.eval E ctx * s.eval E ctx ≤ (7 * (B.vb E b + 1)) * (s.vb E b + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = (s.vb E b + 1) * (7 * (B.vb E b + 1)) := by ring
    simp only [GC.eval, GC.ob]
    omega

end Bounds

/-! ### Argument lists, entries and programs -/

/-- **The length of an argument list is at most its count.** -/
theorem AT.length_le {E : Env} (hT : E.TabOK) : ∀ (a : AT) {ctx b : List ℕ}, Bnd ctx b →
    (a.eval E ctx).length ≤ a.ob E b
  | .nil, _, _, _ => le_refl 0
  | .one _ _, _, _, _ => by simp only [AT.eval, AT.ob, List.length_singleton]; omega
  | .app a c, _, _, hB => by
    have := AT.length_le hT a hB; have := AT.length_le hT c hB
    simp only [AT.eval, AT.ob, List.length_append]; omega
  | .ofFn k x q, ctx, b, hB => by
    have hv := NE.eval_le_vb hT hB k
    have : k.vb E b ≤ k.vb E b * (x.ob + q.ob + 1) := Nat.le_mul_of_pos_right _ (by omega)
    simp only [AT.eval, AT.ob, List.length_map, List.length_range]; omega
  | .loop k a, ctx, b, hB => by
    have hv := NE.eval_le_vb hT hB k
    have h := flatMap_length_le (fun u => a.eval E (ctx ++ [u])) (a.ob E (b ++ [k.vb E b]))
      (List.range (k.eval E ctx)) (fun u hu => AT.length_le hT a (hB.snoc ((List.mem_range.1 hu).le.trans hv)))
    simp only [List.length_range] at h
    have := loop_le (X := a.ob E (b ++ [k.vb E b])) hv
    simp only [AT.eval, AT.ob]; omega
  | .loopIf k c a, ctx, b, hB => by
    have hv := NE.eval_le_vb hT hB k
    have h := flatMap_length_le (fun u => a.eval E (ctx ++ [u])) (a.ob E (b ++ [k.vb E b]))
      ((List.range (k.eval E ctx)).filter fun u => decide (c.eval E (ctx ++ [u]) = 1))
      (fun u hu => AT.length_le hT a
        (hB.snoc ((List.mem_range.1 (List.mem_of_mem_filter hu)).le.trans hv)))
    have hl := List.length_filter_le (fun u => decide (c.eval E (ctx ++ [u]) = 1)) (List.range (k.eval E ctx))
    simp only [List.length_range] at hl
    have h2 := Nat.mul_le_mul_right (a.ob E (b ++ [k.vb E b])) (hl.trans hv)
    have h3 : k.vb E b * a.ob E (b ++ [k.vb E b]) ≤ k.vb E b * (c.ob + a.ob E (b ++ [k.vb E b]) + 1 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [AT.eval, AT.ob]; omega


end YGen

end Refined

end LinearQuerySynthesis
