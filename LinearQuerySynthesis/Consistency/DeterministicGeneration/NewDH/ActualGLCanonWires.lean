import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YGates
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YGatesE
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

namespace GLMd

open SLC Gen RT YC

/-- The number of `u < k` with `c u = 1` is at most `k`. -/
theorem cntF_le_eval (E : Env) (ctx : List ℕ) (k : NE) (c : ZE) : cntF E ctx k c ≤ k.eval E ctx :=
  (List.length_filter_le _ _).trans (by simp)

/-- A linear count in one number below `7 (pv + 2)²`. -/
theorem le7 {v P c : ℕ} (hv : v + 2 ≤ P) (hc : c ≤ 7 * v + 14) : c ≤ 7 * P ^ 2 := by
  have h1 : P ≤ P ^ 2 := Nat.le_self_pow (by norm_num) P
  omega

/-- A bilinear count in two numbers below `7 (pv + 2)²`. -/
theorem le7q {u w P c : ℕ} (hP : u + w + 2 ≤ P) (hc : c ≤ 6 * u * w + 7 * u + 7 * w + 14) : c ≤ 7 * P ^ 2 := by
  have h1 : (u + w + 2) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hP 2
  have h2 : 6 * u * w + 7 * u + 7 * w + 14 ≤ 7 * (u + w + 2) ^ 2 := by ring_nf; nlinarith
  omega

/-- **A one-output gadget call emits at most `7 (pv + 2)²` gates** (from any first free wire). -/
theorem G1.gates_pv (E : Env) (ctx : List ℕ) :
    ∀ (g : G1) (k : ℕ), ((g.eval E ctx).run k).1.length ≤ 7 * (g.pv E ctx + 2) ^ 2
  | .k0, k => ((gl_gate _) k).1.trans (by simp [G1.pv])
  | .k1, k => ((gl_gate _) k).1.trans (by simp [G1.pv])
  | .nt0, k => ((gl_gate _) k).1.trans (by simp [G1.pv])
  | .an01, k => ((gl_gate _) k).1.trans (by simp [G1.pv])
  | .anNt, k => ((gl_bind (gl_gate (.not 1)) (fun nc _ => gl_gate (.and 0 nc))) k).1.trans (by simp [G1.pv])
  | .mx012, k => ((gl_muxG 0 1 2) k).1.trans (by simp [G1.pv])
  | .mxNw, k => ((gl_bind (gl_muxG 1 2 3) (fun i _ => gl_muxG 0 i 4)) k).1.trans (by simp [G1.pv])
  | .eqC B x, k => by
    have h := (gl_eqConstL (List.range (B.eval E ctx)) (x.eval E ctx) k).1
    simp only [List.length_range] at h
    exact h.trans (le7 (v := B.eval E ctx) (by simp only [G1.pv]; omega) (by omega))
  | .xorR m, k => by
    have h := (gl_xorL (List.range (m.eval E ctx)) k).1
    simp only [List.length_range] at h
    simp only [G1.eval, G1.pv]
    nlinarith
  | .cand m, k => by
    have h := (gl_bind (gl_orL (List.range (m.eval E ctx))) (fun r _ => gl_gate (.and r (m.eval E ctx))) k).1
    simp only [List.length_range] at h
    exact h.trans (le7 (v := m.eval E ctx) (by simp only [G1.pv]; omega) (by omega))
  | .selS t, k => by
    have h := (gl_selSum (List.range (t.eval E ctx)) (List.range' (t.eval E ctx) (t.eval E ctx)) k).1
    simp only [List.length_range] at h
    simp only [G1.eval, G1.pv]
    nlinarith
  | .fsq m rt h, k => by
    have hg := (gl_fsqL (m.eval E ctx) (fun u v h' => rt.eval E (ctx ++ [u, v, h'])) id (h.eval E ctx) k).1
    exact hg.trans (le7 (v := m.eval E ctx) (by simp only [G1.pv]; omega) (by omega))
  | .subsF B idx m c, k => by
    have hg := (gl_bind (g := fun r => pure (r.getD (idx.eval E ctx) 0)) (gl_subsL (List.range (B.eval E ctx))
      ((List.range (cntF E ctx m c)).map fun l => List.range' (B.eval E ctx * (l + 1)) (B.eval E ctx))
      (B.eval E ctx) (by simp) (ops_len _ _)) (fun r _ => gl_pure (P := fun _ : ℕ => True) trivial) k).1
    have hc := cntF_le_eval E ctx m c
    simp only [List.length_map, List.length_range] at hg
    have h2 : (6 * B.eval E ctx + 1) * cntF E ctx m c ≤ (6 * B.eval E ctx + 1) * m.eval E ctx :=
      Nat.mul_le_mul_left _ hc
    have e : (6 * B.eval E ctx + 1) * m.eval E ctx = 6 * B.eval E ctx * m.eval E ctx + m.eval E ctx := by ring
    exact hg.trans (le7q (u := B.eval E ctx) (w := m.eval E ctx) (by simp only [G1.pv]; omega) (by omega))
  | .lin c K cond, k => by
    have hg := (gl_linL (c.eval E ctx) ((List.range (K.eval E ctx)).filter fun q =>
      decide (cond.eval E (ctx ++ [q]) = 1)) k).1
    have hl := List.length_filter_le (fun q => decide (cond.eval E (ctx ++ [q]) = 1)) (List.range (K.eval E ctx))
    simp only [List.length_range] at hl
    simp only [G1.eval, G1.pv]
    nlinarith
  | .norR m, k => by
    have h := (gl_norL (List.range (m.eval E ctx)) k).1
    simp only [List.length_range] at h
    simp only [G1.eval, G1.pv]
    nlinarith
  | .addsF e m c, k => by
    have hg := (gl_bind (gl_addsL (List.range (e.eval E ctx))
      ((List.range (cntF E ctx m c)).map fun l => List.range' (e.eval E ctx * (l + 1)) (e.eval E ctx))
      (e.eval E ctx) (by simp)) (fun r hr => (gl_norL r).mono (n' := 3 * e.eval E ctx + 2) (by omega)
        (fun _ h => h)) k).1
    have hc := cntF_le_eval E ctx m c
    simp only [List.length_map, List.length_range] at hg
    have h2 : (5 * e.eval E ctx + 1) * cntF E ctx m c ≤ (5 * e.eval E ctx + 1) * m.eval E ctx :=
      Nat.mul_le_mul_left _ hc
    simp only [G1.eval, G1.pv]
    nlinarith
  | .leC B x, k => by
    have h := (gl_leConstL (List.range (B.eval E ctx)) (x.eval E ctx) k).1
    simp only [List.length_range] at h
    exact h.trans (le7 (v := B.eval E ctx) (by simp only [G1.pv]; omega) (by omega))
  | .addNor e, k => by
    have h := (gl_bind (gl_addL (List.range (e.eval E ctx)) (List.range' (e.eval E ctx) (e.eval E ctx)))
      (fun r hr => (gl_norL r).mono (n' := 3 * (List.range (e.eval E ctx)).length + 2) (by omega)
        (fun _ h => h)) k).1
    simp only [List.length_range] at h
    simp only [G1.eval, G1.pv]
    nlinarith
  | .andR m, k => by
    have h := (gl_andL (List.range (m.eval E ctx)) k).1
    simp only [List.length_range] at h
    simp only [G1.eval, G1.pv]
    nlinarith
  | .orR m, k => by
    have h := (gl_orL (List.range (m.eval E ctx)) k).1
    simp only [List.length_range] at h
    simp only [G1.eval, G1.pv]
    nlinarith

/-- **A word gadget call: gates plus output wires at most `7 (pv + 2)²`** (from any first free wire). -/
theorem GC.gates_pv (E : Env) (ctx : List ℕ) : ∀ (g : GC) (k : ℕ),
    ((g.eval E ctx).run k).1.length + ((g.eval E ctx).run k).2.length ≤ 7 * (g.pv E ctx + 2) ^ 2
  | .nil, _ => Nat.zero_le _
  | .fmul m rd, k => by
    obtain ⟨hg, hl⟩ := gl_fmulL (m.eval E ctx) (fun d h => rd.eval E (ctx ++ [d, h])) id (m.eval E ctx + ·) k
    simp only [GC.eval, GC.pv]
    rw [hl]
    nlinarith
  | .faddMul m rd, k => by
    obtain ⟨hg, hl⟩ := gl_faddMulL (m.eval E ctx) (fun d h => rd.eval E (ctx ++ [d, h])) id (m.eval E ctx + ·)
      (2 * m.eval E ctx + ·) k
    simp only [GC.eval, GC.pv]
    rw [hl]
    nlinarith
  | .incR B, k => by
    obtain ⟨hg, hl⟩ := gl_incL (List.range (B.eval E ctx)) (B.eval E ctx) k
    simp only [List.length_range] at hg hl
    simp only [GC.eval, GC.pv]
    nlinarith
  | .negR e, k => by
    obtain ⟨hg, hl⟩ := gl_negL (List.range (e.eval E ctx)) k
    simp only [List.length_range] at hg hl
    simp only [GC.eval, GC.pv]
    nlinarith
  | .sumExt B s l, k => by
    obtain ⟨hg, hl⟩ := gl_sumExtL (B.eval E ctx) ((List.range (s.eval E ctx)).map fun i =>
      List.range' (l.eval E ctx * i) (l.eval E ctx)) k
    simp only [List.length_map, List.length_range] at hg
    have e : 5 * B.eval E ctx * s.eval E ctx ≤ 6 * B.eval E ctx * s.eval E ctx := Nat.mul_le_mul_right _ (by omega)
    exact Nat.add_le_add hg hl |>.trans (le7q (u := B.eval E ctx) (w := s.eval E ctx)
      (by simp only [GC.pv]; omega) (by omega))

/-- The form of `ytLtV`: `16 (pv + 2)²`. -/
theorem G1.gates_pv16 (E : Env) (ctx : List ℕ) (g : G1) (k : ℕ) :
    ((g.eval E ctx).run k).1.length ≤ 16 * (g.pv E ctx + 2) ^ 2 :=
  (G1.gates_pv E ctx g k).trans (Nat.mul_le_mul_right _ (by norm_num))

theorem GC.gates_pv16 (E : Env) (ctx : List ℕ) (g : GC) (k : ℕ) :
    ((g.eval E ctx).run k).1.length + ((g.eval E ctx).run k).2.length ≤ 16 * (g.pv E ctx + 2) ^ 2 :=
  (GC.gates_pv E ctx g k).trans (Nat.mul_le_mul_right _ (by norm_num))

/-- **A one-output block's arguments and gates are below `2^Zs`** (`YC.bc1`: the run from `|args|`). -/
theorem bc1_room {E : Env} {Zs Zb : ℕ} {ctx : List ℕ} {a : AT} {g : G1} (h : ytLtV E Zs Zb ctx (.bc1 a g))
    (k : ℕ) : (a.eval E ctx).length + ((g.eval E ctx).run k).1.length < 2 ^ Zs := by
  have h1 := G1.gates_pv16 E ctx g k
  have h2 := h.2.2
  omega

/-- **A word block's arguments, gates and outputs are below `2^Zs`.** -/
theorem bcE_room {E : Env} {Zs Zb : ℕ} {ctx : List ℕ} {a : AT} {g : GC} (h : ytLtV E Zs Zb ctx (.bcE a g))
    (k : ℕ) :
    (a.eval E ctx).length + ((g.eval E ctx).run k).1.length + ((g.eval E ctx).run k).2.length < 2 ^ Zs := by
  have h1 := GC.gates_pv16 E ctx g k
  have h2 := h.2.2
  omega

theorem bcH_room {E : Env} {Zs Zb : ℕ} {ctx : List ℕ} {a : AT} {g : GC} {i : NE}
    (h : ytLtV E Zs Zb ctx (.bcH a g i)) (k : ℕ) :
    (a.eval E ctx).length + ((g.eval E ctx).run k).1.length + ((g.eval E ctx).run k).2.length < 2 ^ Zs := by
  have h1 := GC.gates_pv16 E ctx g k
  have h2 := h.2.2.2
  omega

end GLMd

end YGen

end Refined

end LinearQuerySynthesis
