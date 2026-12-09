import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

set_option autoImplicit false

/-!
# The run algebra of `Gl.den` and the operation count

For the target definitions of `CampW11w.GLDefs`:

* the builder `YC.Bld` is a lawful monad (`glLawfulBld`, the proof under a new name), the runs of `bind`,
 `List.mapM`, `List.foldlM` (`glRun_bind`, `glRun_mapM_cons`, `glRun_foldlM_cons`);
* the gate counts of the primitives at unequal lengths (`glAddW_length`, `glAddSum_length`; the reductions
 `glRed_length_le`: at most `3 |l| + 1` gates);
* `GlW.length_le_opsP`: a streamed prefix costs at least its length;
* **`Gl.run_le_opc`**: bounds the gate count and wire-list length of a `Gl.den` run by its operation count `Gl.opc`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

open SLC Gen

/-! ## The run algebra of `YC.Bld` -/

theorem glBld_ext {α : Type} {a b : YC.Bld α} (h : ∀ k, a.run k = b.run k) : a = b := by
  cases a; cases b; congr 1; funext k; exact h k

@[simp] theorem glRun_pure {α : Type} (a : α) (k : ℕ) : (pure a : YC.Bld α).run k = ([], a) := rfl

@[simp] theorem glRun_bind {α β : Type} (f : YC.Bld α) (g : α → YC.Bld β) (k : ℕ) :
    (f >>= g).run k = ((f.run k).1 ++ ((g (f.run k).2).run (k + (f.run k).1.length)).1,
      ((g (f.run k).2).run (k + (f.run k).1.length)).2) := rfl

@[simp] theorem glRun_gate (g : Gt) (k : ℕ) : (YC.gate g).run k = ([g], k) := rfl

@[simp] theorem glRun_map {α β : Type} (f : α → β) (x : YC.Bld α) (k : ℕ) :
    (f <$> x).run k = ((x.run k).1, f (x.run k).2) := by
  show ((x.run k).1 ++ [], f (x.run k).2) = _
  simp

/--  **The builder is a lawful monad** (`instLawfulMonadBld`, under a new name). -/
instance glLawfulBld : LawfulMonad YC.Bld := LawfulMonad.mk' YC.Bld
  (fun x => glBld_ext fun k => by
    show ((x.run k).1 ++ [], (x.run k).2) = x.run k
    simp)
  (fun _ _ => glBld_ext fun _ => rfl)
  (fun x f g => glBld_ext fun k => by
    simp only [glRun_bind, List.append_assoc, List.length_append, Nat.add_assoc])

theorem glRun_mapM_cons {β α : Type} (f : β → YC.Bld α) (a : β) (l : List β) (k : ℕ) :
    ((a :: l).mapM f).run k =
      (((f a).run k).1 ++ ((l.mapM f).run (k + ((f a).run k).1.length)).1,
        ((f a).run k).2 :: ((l.mapM f).run (k + ((f a).run k).1.length)).2) := by
  rw [List.mapM_cons]; simp

theorem glRun_foldlM_cons {β α : Type} (f : α → β → YC.Bld α) (a : α) (b : β) (l : List β) (k : ℕ) :
    ((b :: l).foldlM f a).run k =
      (((f a b).run k).1 ++ ((l.foldlM f ((f a b).run k).2).run (k + ((f a b).run k).1.length)).1,
        ((l.foldlM f ((f a b).run k).2).run (k + ((f a b).run k).1.length)).2) := by
  rw [List.foldlM_cons]; rfl

/-! ## Gate counts of the primitives -/

theorem glAddW_length : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ),
    (addW k as bs c).length = 5 * min as.length bs.length
  | k, a :: as, b :: bs, c => by
    simp only [addW, List.length_append, fullAdd_length, List.length_cons, glAddW_length (k + 5) as bs (k + 4)]
    omega
  | k, [], bs, c => by simp [addW]
  | k, _ :: _, [], c => by simp [addW]

theorem glAddSum_length : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ),
    (addSum k as bs c).length = min as.length bs.length
  | k, a :: as, b :: bs, c => by
    simp only [addSum, List.length_cons, glAddSum_length (k + 5) as bs (k + 4)]
    omega
  | k, [], bs, c => by simp [addSum]
  | k, _ :: _, [], c => by simp [addSum]

theorem glXorAcc_length : ∀ (bs : List ℕ) (acc k : ℕ), ((YC.xorAcc acc bs).run k).1.length = bs.length
  | [], _, _ => rfl
  | b :: bs, acc, k => by
    simp only [YC.xorAcc, YC.xorG, glRun_bind, glRun_gate, List.length_append, glXorAcc_length bs,
      List.length_cons, List.length_nil]
    omega

theorem glAndAcc_length : ∀ (bs : List ℕ) (acc k : ℕ), ((YC.andAcc acc bs).run k).1.length = bs.length
  | [], _, _ => rfl
  | b :: bs, acc, k => by
    simp only [YC.andAcc, YC.andG, glRun_bind, glRun_gate, List.length_append, glAndAcc_length bs,
      List.length_cons, List.length_nil]
    omega

theorem glOrAcc_length : ∀ (bs : List ℕ) (acc k : ℕ), ((YC.orAcc acc bs).run k).1.length = 3 * bs.length
  | [], _, _ => rfl
  | b :: bs, acc, k => by
    simp only [YC.orAcc, YC.orG, YC.andG, YC.xorG, glRun_bind, glRun_gate, List.length_append,
      glOrAcc_length bs, List.length_cons, List.length_nil]
    omega

/-- **A reduction of `l` has at most `3 |l| + 1` gates.** -/
theorem glRed_length_le (o : GlR) (l : List ℕ) (k : ℕ) : ((o.den l).run k).1.length ≤ 3 * l.length + 1 := by
  cases o <;> cases l with
  | nil => simp [GlR.den, YC.xorL, YC.andL, YC.orL, YC.cst0, YC.cst1]
  | cons a as =>
    simp only [GlR.den, YC.xorL, YC.andL, YC.orL, glXorAcc_length, glAndAcc_length, glOrAcc_length,
      List.length_cons]
    omega

/-! ## Wire-list expressions -/

/-- **A streamed prefix costs at least its length** (plus one). -/
theorem GlW.length_le_opsP (E : Env) (c₀ ns : List ℕ) (ls : List (List ℕ)) :
    ∀ (w : GlW) (m : ℕ), min m (w.eval E c₀ ns ls).length + 1 ≤ w.opsP E c₀ ns ls m
  | .var _, _ => le_rfl
  | .rng _, _ => by simp [GlW.eval, GlW.opsP]
  | .rng' _ _, _ => by simp [GlW.eval, GlW.opsP]
  | .rep _ _, _ => by simp [GlW.eval, GlW.opsP]
  | .app a b, m => by
    have ha := GlW.length_le_opsP E c₀ ns ls a m
    have hb := GlW.length_le_opsP E c₀ ns ls b (m - (a.eval E c₀ ns ls).length)
    simp only [GlW.eval, GlW.opsP, List.length_append]
    omega
  | .fmap n c e, m => by
    simp only [GlW.eval, GlW.opsP, List.length_map]
    have := List.length_filter_le (fun u => c.eval E c₀ (ns ++ [u])) (List.range (n.eval E ns))
    rw [List.length_range] at this
    omega

theorem GlW.length_le_ops (E : Env) (c₀ ns : List ℕ) (ls : List (List ℕ)) (w : GlW) :
    (w.eval E c₀ ns ls).length + 1 ≤ w.ops E c₀ ns ls := by
  have := GlW.length_le_opsP E c₀ ns ls w (w.eval E c₀ ns ls).length
  rw [min_self] at this
  exact this

/-! ## Loops -/

theorem glIterOps_le {α : Type} (f : ℕ → YC.Bld α) (o : ℕ → ℕ → ℕ)
    (h : ∀ u k, ((f u).run k).1.length ≤ o u k) :
    ∀ (L : List ℕ) (k : ℕ), ((L.mapM f).run k).1.length + ((L.mapM f).run k).2.length ≤ glIterOps f o L k
  | [], _ => by simp
  | u :: us, k => by
    have h1 := h u k
    have h2 := glIterOps_le f o h us (k + ((f u).run k).1.length)
    rw [glRun_mapM_cons]
    simp only [List.length_append, List.length_cons, glIterOps]
    omega

theorem glFoldOps_le (b : List ℕ → ℕ → YC.Bld (List ℕ)) (o : List ℕ → ℕ → ℕ → ℕ)
    (h : ∀ acc u k, ((b acc u).run k).1.length + ((b acc u).run k).2.length ≤ o acc u k) :
    ∀ (L acc : List ℕ) (k : ℕ),
      ((L.foldlM b acc).run k).1.length + ((L.foldlM b acc).run k).2.length ≤ acc.length + glFoldOps b o L acc k
  | [], _, _ => by simp [glFoldOps]
  | u :: us, acc, k => by
    have h1 := h acc u k
    have h2 := glFoldOps_le b o h us ((b acc u).run k).2 (k + ((b acc u).run k).1.length)
    rw [glRun_foldlM_cons]
    simp only [List.length_append, glFoldOps]
    omega

/-! ## The operation count bounds the run -/

/-- The length of a result: `0` for a wire, the length for a wire list. -/
def GlTy.wl : (τ : GlTy) → τ.den → ℕ
  | .w, _ => 0
  | .l, r => r.length

/-- **The gates of a run plus the length of its wire list are at most its operation count.** -/
theorem Gl.run_le_opc (E : Env) (c₀ : List ℕ) {τ : GlTy} (p : Gl τ) :
    ∀ (ns : List ℕ) (ls : List (List ℕ)) (k : ℕ),
      ((Gl.den E c₀ ns ls p).run k).1.length + τ.wl ((Gl.den E c₀ ns ls p).run k).2 ≤ Gl.opc E c₀ ns ls p k := by
  induction p with
  | gate g => intro ns ls k; simp [Gl.den, Gl.opc, GlTy.wl]
  | pw e => intro ns ls k; simp [Gl.den, Gl.opc, GlTy.wl]
  | pl w =>
    intro ns ls k
    have := GlW.length_le_ops E c₀ ns ls w
    simp only [Gl.den, Gl.opc, GlTy.wl, glRun_pure, List.length_nil]
    omega
  | bw p q ihp ihq =>
    intro ns ls k
    have h1 := ihp ns ls k
    have h2 := ihq (ns ++ [((Gl.den E c₀ ns ls p).run k).2]) ls (k + ((Gl.den E c₀ ns ls p).run k).1.length)
    simp only [GlTy.wl] at h1
    simp only [Gl.den, Gl.opc, glRun_bind, List.length_append]
    omega
  | bl p q ihp ihq =>
    intro ns ls k
    have h1 := ihp ns ls k
    have h2 := ihq ns (ls ++ [((Gl.den E c₀ ns ls p).run k).2]) (k + ((Gl.den E c₀ ns ls p).run k).1.length)
    simp only [GlTy.wl] at h1
    simp only [Gl.den, Gl.opc, glRun_bind, List.length_append]
    omega
  | imp e q ih =>
    intro ns ls k
    have := ih (ns ++ [e.eval E c₀]) ls k
    simp only [Gl.den, Gl.opc]
    omega
  | cnt n c q ih =>
    intro ns ls k
    have := ih (ns ++ [c.cnt E c₀ ns (n.eval E ns)]) ls k
    simp only [Gl.den, Gl.opc]
    omega
  | ite c p q ihp ihq =>
    intro ns ls k
    have h1 := ihp ns ls k
    have h2 := ihq ns ls k
    simp only [Gl.den, Gl.opc]
    split <;> omega
  | mapM n b ih =>
    intro ns ls k
    have := glIterOps_le (fun u => Gl.den E c₀ (ns ++ [u]) ls b) (fun u => Gl.opc E c₀ (ns ++ [u]) ls b)
      (fun u k => by simpa [GlTy.wl] using ih (ns ++ [u]) ls k) (List.range (n.eval E ns)) k
    simp only [Gl.den, Gl.opc, GlTy.wl]
    omega
  | mapB n x b ih =>
    intro ns ls k
    have := glIterOps_le (fun q => Gl.den E c₀ (ns ++ [q, glBit (x.eval E ns) q]) ls b)
      (fun q => Gl.opc E c₀ (ns ++ [q, glBit (x.eval E ns) q]) ls b)
      (fun q k => by simpa [GlTy.wl] using ih (ns ++ [q, glBit (x.eval E ns) q]) ls k)
      (List.range (n.eval E ns)) k
    simp only [Gl.den, Gl.opc, GlTy.wl]
    omega
  | foldM n i b ih =>
    intro ns ls k
    have h1 := glFoldOps_le (fun acc u => Gl.den E c₀ (ns ++ [u]) (ls ++ [acc]) b)
      (fun acc u => Gl.opc E c₀ (ns ++ [u]) (ls ++ [acc]) b)
      (fun acc u k => by simpa [GlTy.wl] using ih (ns ++ [u]) (ls ++ [acc]) k)
      (List.range (n.eval E ns)) (i.eval E c₀ ns ls) k
    have h2 := GlW.length_le_ops E c₀ ns ls i
    simp only [Gl.den, Gl.opc, GlTy.wl]
    exact h1.trans (by omega)
  | red o w =>
    intro ns ls k
    have h1 := glRed_length_le o (w.eval E c₀ ns ls) k
    simp only [Gl.den, Gl.opc, GlTy.wl]
    omega
  | addC xs ys c =>
    intro ns ls k
    simp only [Gl.den, Gl.opc, GlTy.wl, YC.addC, glAddW_length, glAddSum_length]
    omega
  | notL xs =>
    intro ns ls k
    have := GlW.length_le_ops E c₀ ns ls xs
    simp only [Gl.den, Gl.opc, GlTy.wl, YC.notL, notW_length, List.length_range']
    omega


/-- **The wire list of a run is at most its operation count long.** -/
theorem Gl.res_le_opc (E : Env) (c₀ : List ℕ) (p : Gl .l) (ns : List ℕ) (ls : List (List ℕ)) (k : ℕ) :
    ((Gl.den E c₀ ns ls p).run k).2.length ≤ Gl.opc E c₀ ns ls p k :=
  (Nat.le_add_left _ _).trans (Gl.run_le_opc E c₀ p ns ls k)

end YGen

end Refined

end LinearQuerySynthesis
