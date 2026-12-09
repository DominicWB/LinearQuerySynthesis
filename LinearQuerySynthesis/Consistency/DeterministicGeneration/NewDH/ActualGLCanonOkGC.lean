import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonOk
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonOkG1
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen IBC.F1bW1i YC

theorem gl_ok_nil (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (h : 1 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (GC.gl .nil) k := by
  simp only [glOk, GC.gl, wOk, eOk, gparF, NE.Lt, NE.eval, GlW.eval, GlE.eval, szNE, Nat.size_zero,
    List.length_replicate]
  and_intros <;> omega

/-- `incR B`, `negR B`. -/
theorem gl_ok_incR_negR (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (B : NE) (hB : B.Lt E c₀ Z) (hs : szNE B < 2 ^ Z)
    (hr : k + 16 * (B.eval E c₀ + 2) ^ 2 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (GC.gl (.incR B)) k ∧ glOk (gparF E Z) c₀ [] [] (GC.gl (.negR B)) k := by
  have hBv : B.eval E c₀ < 2 ^ Z := NE.lt_root hB
  have h4 := sq_ge (B.eval E c₀)
  simp only [glOk, GC.gl, gOk, eOk, wOk, gparF, glZeros, glSubL, NE.Lt, NE.eval, GlW.eval, GlE.eval, GlG.eval,
    Gl.den, glRun_bind, glRun_gate, glRun_pure, List.nil_append, List.cons_append, List.getD_cons_zero,
    List.getD_cons_succ, szNE, Nat.size_zero, Nat.size_one, List.length_range, List.length_replicate,
    List.length_cons, List.length_nil, YC.notL, List.length_range']
  and_intros <;> first | trivial | omega

/-- `fmul m rd`. -/
theorem gl_ok_fmul (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (m : NE) (rd : ZE) (hm : m.Lt E c₀ Z)
    (hrd : ∀ d < 2 * m.eval E c₀ - 1, ∀ h < m.eval E c₀, rd.Lt E (c₀ ++ [d, h]) Z)
    (hs : szNE m + szZE rd < 2 ^ Z) (hr : k + 16 * (m.eval E c₀ + 2) ^ 2 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (GC.gl (.fmul m rd)) k := by
  have hmv : m.eval E c₀ < 2 ^ Z := NE.lt_root hm
  have h4 := sq_ge (m.eval E c₀)
  have hsq : m.eval E c₀ * m.eval E c₀ + 2 * m.eval E c₀ + 4 ≤ (m.eval E c₀ + 2) ^ 2 := by nlinarith
  simp only [glOk, GC.gl, glFmul, gOk, eOk, wOk, bOk, gparF, NE.Lt, NE.eval, GlW.eval, GlE.eval, 
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, szNE, Nat.size_zero,
    Nat.size_one, glSize2, List.length_map, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, id]
  and_intros
  all_goals try (first | trivial | omega)
  all_goals exact glIterOk_const _ _ _ _ (fun u hu _ => by
    simp only [List.mem_range] at hu
    have hd := Nat.div_le_self u (m.eval E c₀)
    have hmo := Nat.mod_le u (m.eval E c₀)
    and_intros <;> first | trivial | omega |
      (intro u1 hu1
       have := Nat.mul_le_mul_right (m.eval E c₀) (Nat.le_of_lt hu1)
       and_intros <;> first | trivial | omega | exact hrd u1 hu1 u hu) |
      exact (filter_len_le _ _).trans_lt (by omega))

/-- `faddMul m rd`. -/
theorem gl_ok_faddMul (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (m : NE) (rd : ZE) (hm : m.Lt E c₀ Z)
    (hrd : ∀ d < 2 * m.eval E c₀ - 1, ∀ h < m.eval E c₀, rd.Lt E (c₀ ++ [d, h]) Z)
    (hs : szNE m + szZE rd < 2 ^ Z) (hr : k + 16 * (m.eval E c₀ + 2) ^ 2 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (GC.gl (.faddMul m rd)) k := by
  have hmv : m.eval E c₀ < 2 ^ Z := NE.lt_root hm
  have h4 := sq_ge (m.eval E c₀)
  have hsq : m.eval E c₀ * m.eval E c₀ + 2 * m.eval E c₀ + 4 ≤ (m.eval E c₀ + 2) ^ 2 := by nlinarith
  simp only [glOk, GC.gl, glFmul, gOk, eOk, wOk, bOk, gparF, NE.Lt, NE.eval, GlW.eval, GlE.eval, 
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, szNE, Nat.size_zero,
    Nat.size_one, glSize2, List.length_map, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals try (first | trivial | omega)
  all_goals exact glIterOk_const _ _ _ _ (fun u hu _ => by
    simp only [List.mem_range] at hu
    have hd := Nat.div_le_self u (m.eval E c₀)
    have hmo := Nat.mod_le u (m.eval E c₀)
    and_intros <;> first | trivial | omega |
      (intro u1 hu1
       have := Nat.mul_le_mul_right (m.eval E c₀) (Nat.le_of_lt hu1)
       and_intros <;> first | trivial | omega | exact hrd u1 hu1 u hu) |
      exact (filter_len_le _ _).trans_lt (by omega))

/-- `sumExt B s l`. -/
theorem gl_ok_sumExt (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (B s l : NE) (hB : B.Lt E c₀ Z) (hs' : s.Lt E c₀ Z)
    (hl : l.Lt E c₀ Z) (hs : szNE B + szNE s + szNE l < 2 ^ Z)
    (hr : k + 16 * (B.eval E c₀ + s.eval E c₀ + l.eval E c₀ + 2) ^ 2 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (GC.gl (.sumExt B s l)) k := by
  have hBv : B.eval E c₀ < 2 ^ Z := NE.lt_root hB
  have hsv : s.eval E c₀ < 2 ^ Z := NE.lt_root hs'
  have hlv : l.eval E c₀ < 2 ^ Z := NE.lt_root hl
  have h4 := sq_ge (B.eval E c₀ + s.eval E c₀ + l.eval E c₀)
  have hls : l.eval E c₀ * s.eval E c₀ + l.eval E c₀ + s.eval E c₀ + B.eval E c₀ ≤
      (B.eval E c₀ + s.eval E c₀ + l.eval E c₀ + 2) ^ 2 := by nlinarith
  simp only [glOk, GC.gl, gOk, eOk, wOk, gparF, NE.Lt, NE.eval, GlW.eval, GlE.eval, GlG.eval, Gl.den,
    glRun_gate, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, szNE,
    Nat.size_zero, Nat.size_one, glSize2, glSize3, glSize4, List.length_range',
    List.length_replicate, List.length_append, List.length_cons, List.length_nil]
  and_intros
  all_goals try (first | trivial | omega)
  refine glFoldOk_of _ _ _ (fun acc => acc.length ≤ B.eval E c₀) ?_ _ _ _ ?_ (by simp) le_rfl
  · intro acc u k' hacc
    simp only [YC.addC,
      glAddSum_length, List.length_append, List.length_range', List.length_replicate] at hacc ⊢
    omega
  · intro acc hacc u hu k' _
    simp only [List.mem_range] at hu
    have hu1 : l.eval E c₀ * (u + 1) ≤ l.eval E c₀ * s.eval E c₀ := Nat.mul_le_mul_left _ (by omega)
    have e1 : l.eval E c₀ * (u + 1) = l.eval E c₀ * u + l.eval E c₀ := by ring
    have e2 : u * l.eval E c₀ = l.eval E c₀ * u := by ring
    and_intros <;> first | trivial | omega

end GLM

end D11G

end IBC

end LinearQuerySynthesis
