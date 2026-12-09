import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

/-!
# The size and the operation count of the gadget programs against the model

The measures of the target GL programs `G1.gl`, `GC.gl` (`CampW11w.GLDefs`) are within constant factors of
the measures the template model `ycm` charges for the gadget calls (`YCM`: `szG1`, `szGC`;
`YOb`: the work bounds `G1.ob`, `GC.ob`):

* **`G1.gl_sz`**, **`GC.gl_sz`**: `Gl.sz (G1.gl g) ≤ szG1 g + 60`, `Gl.sz (GC.gl g) ≤ szGC g + 160`
 (every parameter appears once in the program; `≤ 61 · szG1 g`, `≤ 161 · szGC g`: `G1.gl_sz_le`, `GC.gl_sz_le`);
* **`G1.gl_opc`**, **`GC.gl_opc`**: for every environment with `E.TabOK`, every template context `c₀` bounded by
 `b` (`Bnd c₀ b`) and every first free wire `k`, `Gl.opc E c₀ [] [] (G1.gl g) k ≤ 8 · (G1.ob E b g + 1)` and
 `Gl.opc E c₀ [] [] (GC.gl g) k ≤ 8 · (GC.ob E b g + 1)`.

Tools: `glMapM_length`, `glIterOps_indep` (a `k`-independent loop count is a sum), `glFoldOps_len` (a fold
whose accumulator keeps its length), `glFoldlM_length`, `GlB.cnt_le`, `glSumFilt_le`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

open SLC Gen IBC.F1bW1i

/-! ## Tools -/

@[simp] theorem glMapM_length {α : Type} (f : ℕ → YC.Bld α) : ∀ (L : List ℕ) (k : ℕ),
    ((L.mapM f).run k).2.length = L.length
  | [], _ => rfl
  | u :: us, k => by rw [glRun_mapM_cons]; simp [glMapM_length f us]

/-- A loop count that does not depend on the first free wire is a sum. -/
@[simp] theorem glIterOps_indep {α : Type} (f : ℕ → YC.Bld α) (c : ℕ → ℕ) : ∀ (L : List ℕ) (k : ℕ),
    glIterOps f (fun u _ => c u) L k = (L.map fun u => c u + 1).sum
  | [], _ => rfl
  | u :: us, k => by simp only [glIterOps, List.map_cons, List.sum_cons, glIterOps_indep f c us]

/-- **A fold whose accumulator keeps its length `A`**, with a count depending on the accumulator only through
its length. -/
theorem glFoldOps_len (b : List ℕ → ℕ → YC.Bld (List ℕ)) (c : List ℕ → ℕ → ℕ) (A : ℕ)
    (hb : ∀ acc u k, acc.length = A → ((b acc u).run k).2.length = A)
    (hc : ∀ acc acc' u, acc.length = acc'.length → c acc u = c acc' u) :
    ∀ (L acc : List ℕ) (k : ℕ), acc.length = A →
      glFoldOps b (fun acc u _ => c acc u) L acc k = (L.map fun u => c (List.replicate A 0) u + 1).sum
  | [], _, _, _ => rfl
  | u :: us, acc, k, h => by
    simp only [glFoldOps, List.map_cons, List.sum_cons]
    rw [glFoldOps_len b c A hb hc us _ _ (hb acc u k h), hc acc (List.replicate A 0) u (by simp [h])]

/-- The result of such a fold has length `A`. -/
theorem glFoldlM_length (b : List ℕ → ℕ → YC.Bld (List ℕ)) (A : ℕ)
    (hb : ∀ acc u k, acc.length = A → ((b acc u).run k).2.length = A) :
    ∀ (L acc : List ℕ) (k : ℕ), acc.length = A → ((L.foldlM b acc).run k).2.length = A
  | [], _, _, h => h
  | u :: us, acc, k, h => by
    rw [glRun_foldlM_cons]
    exact glFoldlM_length b A hb us _ _ (hb acc u k h)

theorem GlB.cnt_le (E : Env) (c₀ ns : List ℕ) (n : ℕ) (c : GlB) : c.cnt E c₀ ns n ≤ n := by
  have := List.length_filter_le (fun u => c.eval E c₀ (ns ++ [u])) (List.range n)
  rwa [List.length_range] at this

/-- A sum of filter lengths over a square. -/
theorem glSumFilt_le (N M c : ℕ) (p : ℕ → ℕ → Bool) :
    ((List.range N).map fun i => c * ((List.range M).filter (p i)).length).sum ≤ N * (c * M) := by
  have h : ∀ x ∈ (List.range N).map fun i => c * ((List.range M).filter (p i)).length, x ≤ c * M := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    have := List.length_filter_le (p i) (List.range M)
    rw [List.length_range] at this
    exact Nat.mul_le_mul_left c this
  have := List.sum_le_length_nsmul _ (c * M) h
  simpa using this

/-! ## The operation count of the gadgets with one output -/

/-- **The operation count of a one-output gadget program is within `8 (G1.ob + 1)`.** -/
theorem G1.gl_opc {E : Env} (hT : E.TabOK) {c₀ b : List ℕ} (hB : Bnd c₀ b) (k : ℕ) (g : G1) :
    Gl.opc E c₀ [] [] (G1.gl g) k ≤ 8 * (G1.ob E b g + 1) := by
  have hv : ∀ e : NE, e.eval E c₀ ≤ e.vb E b := fun e => NE.eval_le_vb hT hB e
  cases g with
  | k0 => simp [G1.gl, Gl.opc, G1.ob]
  | k1 => simp [G1.gl, Gl.opc, G1.ob]
  | nt0 => simp [G1.gl, Gl.opc, G1.ob]
  | an01 => simp [G1.gl, Gl.opc, G1.ob]
  | anNt => simp [G1.gl, Gl.opc, G1.ob]
  | mx012 => simp [G1.gl, glMux, Gl.opc, G1.ob]
  | mxNw => simp [G1.gl, glMux, Gl.opc, G1.ob]
  | eqC B x =>
    have := hv B
    simp [G1.gl, Gl.opc, Gl.den, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, GlG.eval, NE.eval, G1.ob, glBit]
    omega
  | xorR k' =>
    have := hv k'
    simp [G1.gl, Gl.opc, GlW.ops, GlW.opsP, GlW.eval, NE.eval, G1.ob]
    omega
  | cand m =>
    have := hv m
    simp [G1.gl, Gl.opc, GlW.ops, GlW.opsP, GlW.eval, NE.eval, G1.ob]
    omega
  | selS t =>
    have := hv t
    simp [G1.gl, Gl.opc, Gl.den, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, GlG.eval, NE.eval, G1.ob]
    omega
  | fsq m rt h =>
    have h1 := hv m
    have h2 := List.length_filter_le
      (fun u => GlB.eval E c₀ [m.eval E c₀, h.eval E c₀, u] (.tab rt [.lv 2, .lv 2, .lv 1]))
      (List.range (m.eval E c₀))
    have h3 : (m.vb E b + 1) * 2 ≤ (m.vb E b + 1) * (rt.ob + 2) := Nat.mul_le_mul_left _ (by omega)
    rw [List.length_range] at h2
    simp [G1.gl, Gl.opc, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, NE.eval, G1.ob]
    linarith
  | subsF B idx k' c =>
    have h1 := hv B
    have h2 := hv k'
    have h3 := GlB.cnt_le E c₀ [B.eval E c₀, idx.eval E c₀, k'.eval E c₀] (k'.eval E c₀) (.tab c [.lv 3])
    simp [G1.gl, glSubL, Gl.opc, Gl.den, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, GlG.eval, NE.eval,
      G1.ob, YC.addC, YC.notL]
    rw [glFoldOps_len _ _ (B.eval E c₀) (fun acc u k h => by simp [glAddSum_length, h])
      (fun acc acc' u h => by simp [h]) _ _ _ (by simp)]
    simp
    nlinarith
  | lin c K cond =>
    have h1 := hv K
    have h2 := List.length_filter_le (fun u => GlB.eval E c₀ [K.eval E c₀, u] (.tab cond [.lv 1]))
      (List.range (K.eval E c₀))
    have h3 : (K.vb E b + 1) * 2 ≤ (K.vb E b + 1) * (cond.ob + 2) := Nat.mul_le_mul_left _ (by omega)
    rw [List.length_range] at h2
    simp [G1.gl, Gl.opc, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, NE.eval, G1.ob]
    linarith
  | norR m =>
    have := hv m
    simp [G1.gl, glNorL, Gl.opc, GlW.ops, GlW.opsP, GlW.eval, NE.eval, G1.ob]
    omega
  | addsF e k' c =>
    have h1 := hv e
    have h2 := hv k'
    have h3 := GlB.cnt_le E c₀ [e.eval E c₀, k'.eval E c₀] (k'.eval E c₀) (.tab c [.lv 2])
    simp [G1.gl, glAddL, glNorL, Gl.opc, Gl.den, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, GlG.eval,
      NE.eval, G1.ob, YC.addC]
    rw [glFoldOps_len _ _ (e.eval E c₀) (fun acc u k h => by simp [glAddSum_length, h])
      (fun acc acc' u h => by simp [h]) _ _ _ (by simp),
      glFoldlM_length _ (e.eval E c₀) (fun acc u k h => by simp [glAddSum_length, h]) _ _ _ (by simp)]
    simp
    nlinarith
  | leC B x =>
    have := hv B
    simp [G1.gl, glSubL, Gl.opc, Gl.den, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, GlG.eval, NE.eval, G1.ob,
      glBit, YC.notL]
    omega
  | addNor e =>
    have := hv e
    simp [G1.gl, glAddL, glNorL, Gl.opc, Gl.den, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, NE.eval, G1.ob,
      YC.addC, glAddSum_length]
    omega
  | andR k' =>
    have := hv k'
    simp [G1.gl, Gl.opc, GlW.ops, GlW.opsP, GlW.eval, NE.eval, G1.ob]
    omega
  | orR k' =>
    have := hv k'
    simp [G1.gl, Gl.opc, GlW.ops, GlW.opsP, GlW.eval, NE.eval, G1.ob]
    omega

/-! ## The operation count of the gadgets with an output word -/

/-- **The operation count of a word gadget program is within `8 (GC.ob + 1)`.** -/
theorem GC.gl_opc {E : Env} (hT : E.TabOK) {c₀ b : List ℕ} (hB : Bnd c₀ b) (k : ℕ) (g : GC) :
    Gl.opc E c₀ [] [] (GC.gl g) k ≤ 8 * (GC.ob E b g + 1) := by
  have hv : ∀ e : NE, e.eval E c₀ ≤ e.vb E b := fun e => NE.eval_le_vb hT hB e
  cases g with
  | nil => simp [GC.gl, Gl.opc, GlW.ops, GlW.opsP, GlW.eval, NE.eval, GC.ob]
  | fmul m rd =>
    have h1 := hv m
    simp [GC.gl, glFmul, Gl.opc, Gl.den, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, GlG.eval, NE.eval, GC.ob]
    have hS1 := glSumFilt_le (2 * m.eval E c₀ - 1) (m.eval E c₀) 4 (fun i u => GlB.eval E c₀ [m.eval E c₀, i, u]
      ((GlB.cmp Cmp.le (NE.lv 2) (NE.lv 1)).and (GlB.cmp Cmp.lt ((NE.lv 1).sub (NE.lv 2)) (NE.lv 0))))
    have hS2 := glSumFilt_le (m.eval E c₀) (2 * m.eval E c₀ - 1) 4
      (fun i u => GlB.eval E c₀ [m.eval E c₀, i, u] (GlB.tab rd [NE.lv 2, NE.lv 1]))
    beta_reduce at hS1 hS2
    have hN : 2 * m.eval E c₀ - 1 ≤ 2 * m.eval E c₀ := Nat.sub_le _ _
    have hR : 4 * (m.vb E b + 1) ^ 2 * 3 ≤ 4 * (m.vb E b + 1) ^ 2 * (rd.ob + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    generalize 2 * m.eval E c₀ - 1 = N at hS1 hS2 hN ⊢
    nlinarith [Nat.mul_le_mul h1 h1, Nat.mul_le_mul_right (m.eval E c₀) hN]
  | faddMul m rd =>
    have h1 := hv m
    simp [GC.gl, glFmul, Gl.opc, Gl.den, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, GlG.eval, NE.eval, GC.ob]
    have hS1 := glSumFilt_le (2 * m.eval E c₀ - 1) (m.eval E c₀) 4 (fun i u => GlB.eval E c₀ [m.eval E c₀, i, u]
      ((GlB.cmp Cmp.le (NE.lv 2) (NE.lv 1)).and (GlB.cmp Cmp.lt ((NE.lv 1).sub (NE.lv 2)) (NE.lv 0))))
    have hS2 := glSumFilt_le (m.eval E c₀) (2 * m.eval E c₀ - 1) 4
      (fun i u => GlB.eval E c₀ [m.eval E c₀, i, u] (GlB.tab rd [NE.lv 2, NE.lv 1]))
    beta_reduce at hS1 hS2
    have hN : 2 * m.eval E c₀ - 1 ≤ 2 * m.eval E c₀ := Nat.sub_le _ _
    have hR : 4 * (m.vb E b + 1) ^ 2 * 3 ≤ 4 * (m.vb E b + 1) ^ 2 * (rd.ob + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    generalize 2 * m.eval E c₀ - 1 = N at hS1 hS2 hN ⊢
    nlinarith [Nat.mul_le_mul h1 h1, Nat.mul_le_mul_right (m.eval E c₀) hN]
  | incR B =>
    have := hv B
    simp [GC.gl, glZeros, Gl.opc, Gl.den, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, GlG.eval, NE.eval, GC.ob]
    omega
  | negR e =>
    have := hv e
    simp [GC.gl, glZeros, glSubL, Gl.opc, Gl.den, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, GlG.eval, NE.eval,
      GC.ob, YC.notL]
    omega
  | sumExt B s l =>
    have h1 := hv B
    have h2 := hv s
    simp [GC.gl, Gl.opc, Gl.den, GlW.ops, GlW.opsP, GlW.eval, GlE.eval, GlG.eval, NE.eval, GC.ob]
    rw [glFoldOps_len _ _ (B.eval E c₀) (fun acc u k h => by simp [YC.addC, glAddSum_length, h]; omega)
      (fun acc acc' u h => by simp [h]) _ _ _ (by simp)]
    simp
    rw [show min (B.eval E c₀) (l.eval E c₀ + (B.eval E c₀ - l.eval E c₀)) = B.eval E c₀ by omega]
    have hX : min (B.eval E c₀) (l.eval E c₀) ≤ B.eval E c₀ := min_le_left _ _
    have hY : B.eval E c₀ - l.eval E c₀ ≤ B.eval E c₀ := Nat.sub_le _ _
    simp only [min_self]
    generalize min (B.eval E c₀) (l.eval E c₀) = X at hX ⊢
    generalize B.eval E c₀ - l.eval E c₀ = Y at hY ⊢
    nlinarith [Nat.mul_le_mul h2 h1, Nat.mul_le_mul_left (s.eval E c₀) hX, Nat.mul_le_mul_left (s.eval E c₀) hY]

/-! ## Sizes -/

theorem glSize2 : Nat.size 2 = 2 := by decide
theorem glSize3 : Nat.size 3 = 2 := by decide
theorem glSize4 : Nat.size 4 = 3 := by decide
theorem glSize5 : Nat.size 5 = 3 := by decide

/-- **The size of a one-output gadget program**: the parameters' sizes plus at most `60`. -/
theorem G1.gl_sz (g : G1) : Gl.sz (G1.gl g) ≤ szG1 g + 60 := by
  cases g <;> simp [Gl.sz, G1.gl, glMux, glSubL, glAddL, glNorL, GlE.sz, GlB.sz, GlG.sz, GlW.sz, szNE,
    szG1, glSize2, glSize3, glSize4, glSize5] <;> omega

/-- **The size of a word gadget program**: the parameters' sizes plus at most `160`. -/
theorem GC.gl_sz (g : GC) : Gl.sz (GC.gl g) ≤ szGC g + 160 := by
  cases g <;> simp [Gl.sz, GC.gl, glFmul, glSubL, glZeros, GlE.sz, GlB.sz, GlG.sz, GlW.sz, szNE,
    szGC, glSize2, glSize3, glSize4] <;> omega

theorem szG1_pos (g : G1) : 1 ≤ szG1 g := by cases g <;> simp [szG1]
theorem szGC_pos (g : GC) : 1 ≤ szGC g := by cases g <;> simp [szGC]

theorem G1.gl_sz_le (g : G1) : Gl.sz (G1.gl g) ≤ 61 * szG1 g := by
  have := G1.gl_sz g; have := szG1_pos g; omega

theorem GC.gl_sz_le (g : GC) : Gl.sz (GC.gl g) ≤ 161 * szGC g := by
  have := GC.gl_sz g; have := szGC_pos g; omega

end YGen

end Refined

end LinearQuerySynthesis
