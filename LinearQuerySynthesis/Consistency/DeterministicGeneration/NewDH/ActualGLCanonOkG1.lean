import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YGates
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonOk
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen IBC.F1bW1i YC

theorem sq_ge (P : ℕ) : 4 * P + 4 ≤ (P + 2) ^ 2 := by nlinarith

theorem glBit_le (x q : ℕ) : glBit x q ≤ 1 := by unfold glBit; split <;> omega

theorem glIterOk_const {α : Type} (b : ℕ → Bld α) (P : ℕ → ℕ → Prop) :
    ∀ (l : List ℕ) (k : ℕ), (∀ u ∈ l, ∀ k', P u k') → glIterOk b P l k
  | [], _, _ => trivial
  | u :: us, k, h => ⟨h u (by simp) k, glIterOk_const b P us _ (fun v hv k' => h v (by simp [hv]) k')⟩

theorem mapM_len {α : Type} (f : ℕ → Bld α) (c : ℕ) (hf : ∀ x, GCt (f x) c (fun _ => True)) (l : List ℕ) (k : ℕ) :
    ((l.mapM f).run k).2.length = l.length :=
  ((gl_mapM (l := l) (fun x _ => hf x)) k).2

/-- The small one-output gadgets. -/
theorem gl_ok_small (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (h64 : k + 64 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (G1.gl .k0) k ∧ glOk (gparF E Z) c₀ [] [] (G1.gl .k1) k ∧
    glOk (gparF E Z) c₀ [] [] (G1.gl .nt0) k ∧ glOk (gparF E Z) c₀ [] [] (G1.gl .an01) k ∧
    glOk (gparF E Z) c₀ [] [] (G1.gl .anNt) k ∧ glOk (gparF E Z) c₀ [] [] (G1.gl .mx012) k ∧
    glOk (gparF E Z) c₀ [] [] (G1.gl .mxNw) k := by
  simp only [glOk, G1.gl, gOk, eOk, gparF, glMux, NE.Lt, NE.eval, Gl.den, GlG.eval, GlE.eval, glRun_bind,
    glRun_gate, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, szNE, Nat.size_zero,
    Nat.size_one, glSize2, glSize3, glSize4, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
  and_intros <;> first | trivial | omega

/-- `xorR`, `andR`, `orR`, `norR`, `cand`, `selS`. -/
theorem gl_ok_red (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (m : NE) (hm : m.Lt E c₀ Z) (hs : szNE m < 2 ^ Z)
    (hr : k + 16 * (m.eval E c₀ + 2) ^ 2 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (G1.gl (.xorR m)) k ∧ glOk (gparF E Z) c₀ [] [] (G1.gl (.andR m)) k ∧
    glOk (gparF E Z) c₀ [] [] (G1.gl (.orR m)) k ∧ glOk (gparF E Z) c₀ [] [] (G1.gl (.norR m)) k ∧
    glOk (gparF E Z) c₀ [] [] (G1.gl (.cand m)) k ∧ glOk (gparF E Z) c₀ [] [] (G1.gl (.selS m)) k := by
  have hv : m.eval E c₀ < 2 ^ Z := NE.lt_root hm
  have h4 := sq_ge (m.eval E c₀)
  have r1 := red_wires_lt GlR.or (List.range (m.eval E c₀)) k (m.eval E c₀) (by simp)
  have r2 := glRed_length_le GlR.or (List.range (m.eval E c₀)) k
  have hl := mapM_len (fun u => gate (Gt.and u (m.eval E c₀ + u))) 1 (fun _ => gl_gate _) (List.range (m.eval E c₀)) k
  simp only [List.length_range] at r2 hl
  simp only [glOk, G1.gl, gOk, eOk, wOk, gparF, glNorL, NE.Lt, NE.eval, GlW.eval, Gl.den, GlE.eval, GlG.eval,
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, szNE, Nat.size_zero,
    Nat.size_one, List.length_range]
  and_intros <;> first | trivial | omega |
    exact glIterOk_const _ _ _ _ (fun u hu _ => by simp only [List.mem_range] at hu; and_intros <;> omega)

/-- `eqC B x`. -/
theorem gl_ok_eqC (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (B x : NE) (hB : B.Lt E c₀ Z) (hx : x.Lt E c₀ Z)
    (hs : szNE B + szNE x < 2 ^ Z) (hr : k + 64 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (G1.gl (.eqC B x)) k := by
  have hBv : B.eval E c₀ < 2 ^ Z := NE.lt_root hB
  have hxv : x.eval E c₀ < 2 ^ Z := NE.lt_root hx
  have hl := mapM_len (fun q => Gl.den E c₀ [B.eval E c₀, x.eval E c₀, q, glBit (x.eval E c₀) q]
      [List.range (B.eval E c₀)] (.ite (.cmp .eq (.lv 3) (.lit 1)) (.pw (.get 0 (.lv 2))) (.gate (.not (.get 0 (.lv 2))))))
    1 (fun q => by
      intro k'
      simp only [Gl.den]
      split
      · exact (gl_pure (P := fun _ => True) trivial).mono (by omega) (fun _ _ => trivial) k'
      · exact gl_gate _ k') (List.range (B.eval E c₀)) k
  simp only [glOk, G1.gl, gOk, eOk, wOk, bOk, gparF, NE.Lt, NE.eval, GlW.eval, Gl.den, GlE.eval, GlG.eval,
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, szNE, Nat.size_zero,
    Nat.size_one, glSize2, glSize3, List.length_range, glRun_pure, List.length_nil, Nat.add_zero] at hl ⊢
  and_intros <;> first | trivial | omega |
    exact glIterOk_const _ _ _ _ (fun u hu _ => by
      simp only [List.mem_range] at hu
      have := glBit_le (x.eval E c₀) u
      split <;> (and_intros <;> omega))

theorem filter_len_le (M : ℕ) (p : ℕ → Bool) : ((List.range M).filter p).length ≤ M :=
  (List.length_filter_le _ _).trans (by simp)

/-- `fsq m rt h`. -/
theorem gl_ok_fsq (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (m h : NE) (rt : ZE) (hm : m.Lt E c₀ Z)
    (hh : h.Lt E c₀ Z) (hrt : ∀ u < m.eval E c₀, rt.Lt E (c₀ ++ [u, u, h.eval E c₀]) Z)
    (hs : szNE m + szZE rt + szNE h < 2 ^ Z) (hr : k + 64 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (G1.gl (.fsq m rt h)) k := by
  have hmv : m.eval E c₀ < 2 ^ Z := NE.lt_root hm
  have hhv : h.eval E c₀ < 2 ^ Z := NE.lt_root hh
  simp only [glOk, G1.gl, eOk, wOk, bOk, gparF, NE.Lt, NE.eval, GlW.eval, GlE.eval, GlB.eval,
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, szNE, Nat.size_zero,
    Nat.size_one, glSize2, List.length_map, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> first | trivial | omega | exact filter_len_le _ _ |>.trans_lt hmv |
    (intro u hu; and_intros <;> first | omega | exact hrt u hu)

/-- `lin c K cond`. -/
theorem gl_ok_lin (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (c : ZE) (K : NE) (cond : ZE) (hc : c.Lt E c₀ Z)
    (hK : K.Lt E c₀ Z) (hcond : ∀ q < K.eval E c₀, cond.Lt E (c₀ ++ [q]) Z)
    (hs : szZE c + szNE K + szZE cond < 2 ^ Z) (hr : k + 16 * (K.eval E c₀ + 2) ^ 2 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (G1.gl (.lin c K cond)) k := by
  have hKv : K.eval E c₀ < 2 ^ Z := NE.lt_root hK
  have h4 := sq_ge (K.eval E c₀)
  have r1 := red_res GlR.xor (((List.range (K.eval E c₀)).filter fun u =>
    GlB.eval E c₀ [K.eval E c₀, u] (.tab cond [.lv 1])).map fun u => GlE.eval E [K.eval E c₀, u] [] (.num (.lv 1))) k
  have r2 := glRed_length_le GlR.xor (((List.range (K.eval E c₀)).filter fun u =>
    GlB.eval E c₀ [K.eval E c₀, u] (.tab cond [.lv 1])).map fun u => GlE.eval E [K.eval E c₀, u] [] (.num (.lv 1))) k
  have hfl := filter_len_le (K.eval E c₀) (fun u => GlB.eval E c₀ [K.eval E c₀, u] (.tab cond [.lv 1]))
  simp only [GlE.eval, NE.eval, List.getD_cons_zero, List.getD_cons_succ, List.map_id',
    List.mem_filter, List.mem_range] at r1 r2
  simp only [glOk, G1.gl, gOk, eOk, wOk, bOk, gparF, NE.Lt, NE.eval, GlW.eval, GlE.eval, Gl.den,
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, szNE, Nat.size_zero,
    Nat.size_one, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq, List.append_nil, List.map_id']
  and_intros <;> first | trivial | omega | (intro _ h; exact h.elim) |
    (intro u hu; and_intros <;> first | omega | exact hcond u hu) |
    (split <;> (and_intros <;> omega))

theorem addSum_lt' : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), ∀ i ∈ addSum k as bs c, k < i + 1 ∧ i < k + 5 * as.length
  | k, a :: as, b :: bs, c, i, hi => by
    simp only [addSum, List.mem_cons] at hi
    rcases hi with h | h
    · simp only [List.length_cons]; omega
    · have := addSum_lt' (k + 5) as bs (k + 4) i h
      simp only [List.length_cons]; omega
  | k, [], _, c, i, hi => by simp [addSum] at hi
  | k, _ :: _, [], c, i, hi => by simp [addSum] at hi

/-- `addNor e`. -/
theorem gl_ok_addNor (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (e : NE) (he : e.Lt E c₀ Z) (hs : szNE e < 2 ^ Z)
    (hr : k + 16 * (e.eval E c₀ + 2) ^ 2 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (G1.gl (.addNor e)) k := by
  have hev : e.eval E c₀ < 2 ^ Z := NE.lt_root he
  have h4 := sq_ge (e.eval E c₀)
  simp only [glOk, G1.gl, gOk, eOk, wOk, gparF, glAddL, glNorL, NE.Lt, NE.eval, GlW.eval, GlE.eval, GlG.eval,
    Gl.den, glRun_bind, glRun_gate, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ,
    szNE, Nat.size_zero, Nat.size_one, List.length_range, List.length_range', addC, glAddSum_length, min_self,
    List.length_singleton]
  have key : ((GlR.or.den (addSum (k + 1) (List.range (e.eval E c₀)) (List.range' (e.eval E c₀) (e.eval E c₀)) k)).run
      (k + (Gt.const 0 :: addW (k + 1) (List.range (e.eval E c₀)) (List.range' (e.eval E c₀) (e.eval E c₀)) k).length)).2 < 2 ^ Z := by
    have hW := glAddW_length (k + 1) (List.range (e.eval E c₀)) (List.range' (e.eval E c₀) (e.eval E c₀)) k
    have hG := glRed_length_le GlR.or (addSum (k + 1) (List.range (e.eval E c₀)) (List.range' (e.eval E c₀) (e.eval E c₀)) k)
      (k + (Gt.const 0 :: addW (k + 1) (List.range (e.eval E c₀)) (List.range' (e.eval E c₀) (e.eval E c₀)) k).length)
    rw [glAddSum_length] at hG
    simp only [List.length_cons, List.length_range, List.length_range', min_self] at hW hG ⊢
    rcases red_res GlR.or (addSum (k + 1) (List.range (e.eval E c₀)) (List.range' (e.eval E c₀) (e.eval E c₀)) k)
      (k + ((addW (k + 1) (List.range (e.eval E c₀)) (List.range' (e.eval E c₀) (e.eval E c₀)) k).length + 1)) with h | h
    · have := (addSum_lt' _ _ _ _ _ h).2
      simp only [List.length_range] at this
      omega
    · omega
  and_intros <;> first | trivial | omega

/-- `leC B x`. -/
theorem gl_ok_leC (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (B x : NE) (hB : B.Lt E c₀ Z) (hx : x.Lt E c₀ Z)
    (hs : szNE B + szNE x < 2 ^ Z) (hr : k + 16 * (B.eval E c₀ + x.eval E c₀ + 2) ^ 2 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (G1.gl (.leC B x)) k := by
  have hBv : B.eval E c₀ < 2 ^ Z := NE.lt_root hB
  have hxv : x.eval E c₀ < 2 ^ Z := NE.lt_root hx
  have h4 := sq_ge (B.eval E c₀ + x.eval E c₀)
  have hm := gl_mapM (c := 1) (l := List.range (B.eval E c₀ + 1))
    (f := fun q => gate (Gt.const ((glBit (x.eval E c₀) q : ℕ) : ZMod 2))) (fun _ _ => gl_gate _) k
  simp only [List.length_range, one_mul] at hm
  simp only [glOk, G1.gl, gOk, eOk, wOk, gparF, glSubL, NE.Lt, NE.eval, GlW.eval, GlE.eval, GlG.eval,
    Gl.den, glRun_gate, glRun_pure, List.nil_append, List.cons_append, List.getD_cons_zero,
    List.getD_cons_succ, szNE, Nat.size_zero, Nat.size_one, glSize2, glSize3, List.length_range,
    List.length_range', List.length_append, List.length_replicate, notL, 
    List.length_singleton, List.length_nil, Nat.add_zero]
  and_intros <;> first | trivial | omega |
    exact glIterOk_const _ _ _ _ (fun u hu _ => by
      simp only [List.mem_range] at hu
      have := glBit_le (x.eval E c₀) u
      and_intros <;> omega)

/-- `subsF B idx k c`. -/
theorem gl_ok_subsF (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (B idx m : NE) (c : ZE) (hB : B.Lt E c₀ Z)
    (hidx : idx.Lt E c₀ Z) (hm : m.Lt E c₀ Z) (hc : ∀ u < m.eval E c₀, c.Lt E (c₀ ++ [u]) Z)
    (hs : szNE B + szNE idx + szNE m + szZE c < 2 ^ Z)
    (hr : k + 16 * (B.eval E c₀ + idx.eval E c₀ + m.eval E c₀ + 2) ^ 2 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (G1.gl (.subsF B idx m c)) k := by
  have hBv : B.eval E c₀ < 2 ^ Z := NE.lt_root hB
  have hiv : idx.eval E c₀ < 2 ^ Z := NE.lt_root hidx
  have hmv : m.eval E c₀ < 2 ^ Z := NE.lt_root hm
  have h4 := sq_ge (B.eval E c₀ + idx.eval E c₀ + m.eval E c₀)
  have hcnt := GlB.cnt_le E c₀ [B.eval E c₀, idx.eval E c₀, m.eval E c₀] (m.eval E c₀) (GlB.tab c [.lv 3])
  have hBm : B.eval E c₀ * m.eval E c₀ + B.eval E c₀ + m.eval E c₀ + 1 ≤
      (B.eval E c₀ + idx.eval E c₀ + m.eval E c₀ + 2) ^ 2 := by nlinarith
  simp only [glOk, G1.gl, gOk, eOk, wOk, bOk, gparF, glSubL, NE.Lt, NE.eval, GlW.eval, 
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, szNE, Nat.size_zero,
    Nat.size_one, glSize2, glSize3, glSize4, glSize5, List.length_range, List.length_range', List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq, 
    ]
  and_intros
  all_goals try (first | trivial | omega | (intro u hu; and_intros <;> first | omega | exact hc u hu))
  have hcore : ∀ (acc : List ℕ) (u k' : ℕ),
      ((Gl.den E c₀ [B.eval E c₀, idx.eval E c₀, m.eval E c₀, GlB.cnt E c₀ [B.eval E c₀, idx.eval E c₀, m.eval E c₀] (m.eval E c₀) (GlB.tab c [.lv 3]), u] [acc]
        ((Gl.gate (GlG.cst 1)).bw ((Gl.notL (GlW.rng' ((NE.lv 0).mul ((NE.lv 4).add (NE.lit 1))) (NE.lv 0))).bl
          (Gl.addC (GlW.var 0) (GlW.var 1) (GlE.num (NE.lv 5)))))).run k').1.length =
        1 + (B.eval E c₀ + 5 * min acc.length (B.eval E c₀)) ∧
      ((Gl.den E c₀ [B.eval E c₀, idx.eval E c₀, m.eval E c₀, GlB.cnt E c₀ [B.eval E c₀, idx.eval E c₀, m.eval E c₀] (m.eval E c₀) (GlB.tab c [.lv 3]), u] [acc]
        ((Gl.gate (GlG.cst 1)).bw ((Gl.notL (GlW.rng' ((NE.lv 0).mul ((NE.lv 4).add (NE.lit 1))) (NE.lv 0))).bl
          (Gl.addC (GlW.var 0) (GlW.var 1) (GlE.num (NE.lv 5)))))).run k').2.length = min acc.length (B.eval E c₀) := by
    intro acc u k'
    simp only [Gl.den, glRun_bind, glRun_gate, GlW.eval, GlE.eval, NE.eval, List.getD_cons_zero,
      List.getD_cons_succ, List.cons_append, List.nil_append, YC.notL, YC.addC, List.length_append, notW_length,
      List.length_range', glAddW_length, glAddSum_length, List.length_cons, List.length_nil]
    and_intros <;> first | trivial | omega
  refine glFoldOk_of _ _ (k + (6 * B.eval E c₀ + 1) * m.eval E c₀) (fun acc => acc.length ≤ B.eval E c₀) ?_ _ _ _ ?_ ?_ ?_
  · intro acc u k' hacc
    have := (hcore acc u k').2
    omega
  · intro acc hacc u hu k' hk'
    have h1 := (hcore acc u k').1
    simp only [List.mem_range] at hu
    have hu1 : B.eval E c₀ * (u + 1) ≤ B.eval E c₀ * m.eval E c₀ := Nat.mul_le_mul_left _ (by omega)
    simp only [Gl.den, glRun_gate, GlW.eval, NE.eval, List.getD_cons_zero,
      List.getD_cons_succ, YC.notL, List.length_range',
      List.length_cons, List.length_nil]
    have hmul : (6 * B.eval E c₀ + 1) * m.eval E c₀ = 6 * (B.eval E c₀ * m.eval E c₀) + m.eval E c₀ := by ring
    and_intros <;> first | trivial | omega
  · simp
  · have hg := gl_foldlM (f := fun acc u => Gl.den E c₀ [B.eval E c₀, idx.eval E c₀, m.eval E c₀, GlB.cnt E c₀ [B.eval E c₀, idx.eval E c₀, m.eval E c₀] (m.eval E c₀) (GlB.tab c [.lv 3]), u] [acc]
        ((Gl.gate (GlG.cst 1)).bw ((Gl.notL (GlW.rng' ((NE.lv 0).mul ((NE.lv 4).add (NE.lit 1))) (NE.lv 0))).bl
          (Gl.addC (GlW.var 0) (GlW.var 1) (GlE.num (NE.lv 5))))))
      (c := 6 * B.eval E c₀ + 1) (I := fun acc => acc.length ≤ B.eval E c₀) (List.range (GlB.cnt E c₀ [B.eval E c₀, idx.eval E c₀, m.eval E c₀] (m.eval E c₀) (GlB.tab c [.lv 3]))) (List.range (B.eval E c₀))
      (fun y _ acc hacc k' => by
        have := hcore acc y k'
        constructor <;> omega) (by simp)
    have := (hg k).1
    simp only [List.length_range] at this
    have : (6 * B.eval E c₀ + 1) * GlB.cnt E c₀ [B.eval E c₀, idx.eval E c₀, m.eval E c₀] (m.eval E c₀) (GlB.tab c [.lv 3]) ≤ (6 * B.eval E c₀ + 1) * m.eval E c₀ := Nat.mul_le_mul_left _ hcnt
    omega

theorem addSum_lt_min : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), ∀ i ∈ addSum k as bs c,
    i < k + 5 * min as.length bs.length
  | k, a :: as, b :: bs, c, i, hi => by
    simp only [addSum, List.mem_cons] at hi
    rcases hi with h | h
    · simp only [List.length_cons]; omega
    · have := addSum_lt_min (k + 5) as bs (k + 4) i h
      simp only [List.length_cons]; omega
  | k, [], _, c, i, hi => by simp [addSum] at hi
  | k, _ :: _, [], c, i, hi => by simp [addSum] at hi

/-- The elements of a fold's result: each step's result is in its own wires or is its accumulator. -/
theorem fold_elems_lt (b : List ℕ → ℕ → Bld (List ℕ)) (N : ℕ)
    (hb : ∀ acc u k', ∀ x ∈ ((b acc u).run k').2, x < N + k' + ((b acc u).run k').1.length ∨ x ∈ acc) :
    ∀ (l acc : List ℕ) (k : ℕ), (∀ x ∈ acc, x < N + k) →
      ∀ x ∈ ((l.foldlM b acc).run k).2, x < N + k + ((l.foldlM b acc).run k).1.length
  | [], acc, k, h, x, hx => by simp only [List.foldlM, glRun_pure] at hx ⊢; have := h x hx; omega
  | u :: us, acc, k, h, x, hx => by
    rw [glRun_foldlM_cons] at hx ⊢
    rw [List.length_append]
    have ih := fold_elems_lt b N hb us ((b acc u).run k).2 (k + ((b acc u).run k).1.length) (fun y hy => by
      rcases hb acc u k y hy with h1 | h1
      · omega
      · have := h y h1; omega) x hx
    omega

/-- The result of a reduction of list `0` is in the list or one of its own wires. -/
theorem red_var_lt (E : Env) (c₀ ns : List ℕ) (S : List ℕ) (kk N : ℕ) (o : GlR) (hS : ∀ x ∈ S, x < N) :
    ((Gl.den E c₀ ns [S] (.red o (.var 0))).run kk).2 < N ∨
      ((Gl.den E c₀ ns [S] (.red o (.var 0))).run kk).2 < kk + 3 * S.length + 1 := by
  have h := red_res o S kk
  have hg := glRed_length_le o S kk
  show ((o.den S).run kk).2 < N ∨ ((o.den S).run kk).2 < kk + 3 * S.length + 1
  rcases h with h | h
  · exact Or.inl (hS _ h)
  · exact Or.inr (by omega)

theorem den_foldM_eq (E : Env) (c₀ ns : List ℕ) (ls : List (List ℕ)) (n : NE) (i : GlW) (b : Gl .l) (k : ℕ) :
    (Gl.den E c₀ ns ls (Gl.foldM n i b)).run k =
      ((List.range (n.eval E ns)).foldlM (fun (acc : List ℕ) u => Gl.den E c₀ (ns ++ [u]) (ls ++ [acc]) b)
        (i.eval E c₀ ns ls)).run k := rfl

/-- The fold body of `addsF`: `addL acc (operand)`. -/
def addsBody : Gl .l :=
  (Gl.gate (GlG.cst 0)).bw (Gl.addC (GlW.var 0) (GlW.rng' ((NE.lv 0).mul ((NE.lv 3).add (NE.lit 1))) (NE.lv 0))
    (GlE.num (NE.lv 4)))

theorem addsBody_run (E : Env) (c₀ : List ℕ) (ev mv cnt u : ℕ) (acc : List ℕ) (k' : ℕ) :
    ((Gl.den E c₀ [ev, mv, cnt, u] [acc] addsBody).run k').1.length = 1 + 5 * min acc.length ev ∧
      ((Gl.den E c₀ [ev, mv, cnt, u] [acc] addsBody).run k').2.length = min acc.length ev ∧
      ∀ x ∈ ((Gl.den E c₀ [ev, mv, cnt, u] [acc] addsBody).run k').2, x < k' + (1 + 5 * min acc.length ev) := by
  simp only [addsBody, Gl.den, glRun_bind, glRun_gate, GlW.eval, GlE.eval, NE.eval, List.getD_cons_zero,
    List.getD_cons_succ, List.cons_append, List.nil_append, YC.addC, List.length_range',
    glAddW_length, glAddSum_length, List.length_cons, List.length_nil]
  refine ⟨by omega, trivial, fun x hx => ?_⟩
  have := addSum_lt_min _ _ _ _ x hx
  simp only [List.length_range'] at this
  omega

theorem addsF_fold (E : Env) (c₀ : List ℕ) (ev mv cnt k : ℕ) :
    ((Gl.den E c₀ [ev, mv, cnt] [] (Gl.foldM (NE.lv 2) (GlW.rng (NE.lv 0)) ((Gl.gate (GlG.cst 0)).bw
        (Gl.addC (GlW.var 0) (GlW.rng' ((NE.lv 0).mul ((NE.lv 3).add (NE.lit 1))) (NE.lv 0))
          (GlE.num (NE.lv 4)))))).run k).1.length ≤ (5 * ev + 1) * cnt ∧
      ((Gl.den E c₀ [ev, mv, cnt] [] (Gl.foldM (NE.lv 2) (GlW.rng (NE.lv 0)) ((Gl.gate (GlG.cst 0)).bw
        (Gl.addC (GlW.var 0) (GlW.rng' ((NE.lv 0).mul ((NE.lv 3).add (NE.lit 1))) (NE.lv 0))
          (GlE.num (NE.lv 4)))))).run k).2.length ≤ ev ∧
      ∀ x ∈ ((Gl.den E c₀ [ev, mv, cnt] [] (Gl.foldM (NE.lv 2) (GlW.rng (NE.lv 0)) ((Gl.gate (GlG.cst 0)).bw
        (Gl.addC (GlW.var 0) (GlW.rng' ((NE.lv 0).mul ((NE.lv 3).add (NE.lit 1))) (NE.lv 0))
          (GlE.num (NE.lv 4)))))).run k).2,
        x < ev + k + ((Gl.den E c₀ [ev, mv, cnt] [] (Gl.foldM (NE.lv 2) (GlW.rng (NE.lv 0)) ((Gl.gate (GlG.cst 0)).bw
          (Gl.addC (GlW.var 0) (GlW.rng' ((NE.lv 0).mul ((NE.lv 3).add (NE.lit 1))) (NE.lv 0))
            (GlE.num (NE.lv 4)))))).run k).1.length := by
  simp only [den_foldM_eq, NE.eval, GlW.eval, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
    List.nil_append]
  have hg := gl_foldlM (f := fun acc u => Gl.den E c₀ [ev, mv, cnt, u] [acc] addsBody) (c := 5 * ev + 1)
    (I := fun acc => acc.length ≤ ev) (List.range cnt) (List.range ev) (fun y _ acc hacc k' => by
      obtain ⟨h1, h2, -⟩ := addsBody_run E c₀ ev mv cnt y acc k'
      constructor <;> omega) (by simp)
  obtain ⟨g1, g2⟩ := hg k
  simp only [List.length_range] at g1
  refine ⟨g1, g2, ?_⟩
  exact fold_elems_lt (fun acc u => Gl.den E c₀ [ev, mv, cnt, u] [acc] addsBody) ev
    (fun acc u k' x hx => Or.inl (by
      obtain ⟨h1, -, h3⟩ := addsBody_run E c₀ ev mv cnt u acc k'
      have := h3 x hx; omega)) _ _ _ (fun x hx => by simp at hx; omega)

/-- The result of a reduction of list `0` below a common bound. -/
theorem red_var_bound (E : Env) (c₀ ns : List ℕ) (S : List ℕ) (kk N B : ℕ) (o : GlR) (hS : ∀ x ∈ S, x < N)
    (hN : N ≤ B) (hk : kk + 3 * S.length + 1 ≤ B) : ((Gl.den E c₀ ns [S] (.red o (.var 0))).run kk).2 < B := by
  rcases red_var_lt E c₀ ns S kk N o hS with h | h
  · exact lt_of_lt_of_le h hN
  · exact lt_of_lt_of_le h hk

/-- `addsF e k c`. -/
theorem gl_ok_addsF (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) (e m : NE) (c : ZE) (he : e.Lt E c₀ Z)
    (hm : m.Lt E c₀ Z) (hc : ∀ u < m.eval E c₀, c.Lt E (c₀ ++ [u]) Z)
    (hs : szNE e + szNE m + szZE c < 2 ^ Z)
    (hr : k + 16 * (e.eval E c₀ + m.eval E c₀ + 2) ^ 2 < 2 ^ Z) :
    glOk (gparF E Z) c₀ [] [] (G1.gl (.addsF e m c)) k := by
  have hev : e.eval E c₀ < 2 ^ Z := NE.lt_root he
  have hmv : m.eval E c₀ < 2 ^ Z := NE.lt_root hm
  have h4 := sq_ge (e.eval E c₀ + m.eval E c₀)
  have hcnt := GlB.cnt_le E c₀ [e.eval E c₀, m.eval E c₀] (m.eval E c₀) (GlB.tab c [.lv 2])
  have hem : e.eval E c₀ * m.eval E c₀ + e.eval E c₀ + m.eval E c₀ + 1 ≤ (e.eval E c₀ + m.eval E c₀ + 2) ^ 2 := by
    nlinarith
  have hmul : (5 * e.eval E c₀ + 1) * m.eval E c₀ = 5 * (e.eval E c₀ * m.eval E c₀) + m.eval E c₀ := by ring
  have hmulc : (5 * e.eval E c₀ + 1) * GlB.cnt E c₀ [e.eval E c₀, m.eval E c₀] (m.eval E c₀) (GlB.tab c [.lv 2]) ≤
      (5 * e.eval E c₀ + 1) * m.eval E c₀ := Nat.mul_le_mul_left _ hcnt
  obtain ⟨f1, f2, f3⟩ := addsF_fold E c₀ (e.eval E c₀) (m.eval E c₀)
    (GlB.cnt E c₀ [e.eval E c₀, m.eval E c₀] (m.eval E c₀) (GlB.tab c [.lv 2])) k
  simp only [glOk, G1.gl, gOk, eOk, wOk, bOk, gparF, glAddL, glNorL, NE.Lt, NE.eval, GlW.eval, 
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, szNE, Nat.size_zero,
    Nat.size_one, glSize2, glSize3, glSize4, List.length_range, List.length_range', List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq, 
    ]
  and_intros
  all_goals try (first | trivial | omega | (intro u hu; and_intros <;> first | omega | exact hc u hu))
  · refine glFoldOk_of _ _ (k + (5 * e.eval E c₀ + 1) * m.eval E c₀) (fun acc => acc.length ≤ e.eval E c₀) ?_
      _ _ _ ?_ ?_ ?_
    · intro acc u k' hacc
      have := (addsBody_run E c₀ (e.eval E c₀) (m.eval E c₀)
        (GlB.cnt E c₀ [e.eval E c₀, m.eval E c₀] (m.eval E c₀) (GlB.tab c [.lv 2])) u acc k').2.1
      exact this.trans_le (by omega)
    · intro acc hacc u hu k' hk'
      have h1 := (addsBody_run E c₀ (e.eval E c₀) (m.eval E c₀)
        (GlB.cnt E c₀ [e.eval E c₀, m.eval E c₀] (m.eval E c₀) (GlB.tab c [.lv 2])) u acc k').1
      simp only [List.mem_range] at hu
      have hu1 : e.eval E c₀ * (u + 1) ≤ e.eval E c₀ * m.eval E c₀ := Nat.mul_le_mul_left _ (by omega)
      simp only [Gl.den, glRun_gate]
      have hk'' : k' ≤ k + (5 * e.eval E c₀ + 1) * m.eval E c₀ := by
        have : ((Gl.den E c₀ [e.eval E c₀, m.eval E c₀,
          GlB.cnt E c₀ [e.eval E c₀, m.eval E c₀] (m.eval E c₀) (GlB.tab c [.lv 2]), u] [acc] addsBody).run k').1.length =
          1 + 5 * min acc.length (e.eval E c₀) := h1
        omega
      and_intros <;> first | trivial | omega
    · simp
    · exact Nat.add_le_add_left (f1.trans hmulc) k
  · refine red_var_bound E c₀ _ _ _ (e.eval E c₀ + k + (5 * e.eval E c₀ + 1) * m.eval E c₀) _ GlR.or
      (fun x hx => (f3 x hx).trans_le (by omega)) (by omega) ?_
    omega

end GLM

end D11G

end IBC

end LinearQuerySynthesis
