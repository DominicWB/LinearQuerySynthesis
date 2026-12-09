import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

set_option autoImplicit false

/-!
# A gadget gates are at most its work bound

For the model `ycm` (`obY E q = YP.ob E [] q`, `YOb`): the work bound of a gadget call covers its
gates (and the output wires of a word gadget), the bound of an argument list covers its length, and the
operation count of a program template covers every block it emits:

* `GCt b n P`: the builder `b` emits at most `n` gates from every first free wire, its result satisfying `P`;
  `gl_pure`, `gl_gate`, `gl_bind`, `gl_mapM`, `gl_foldlM`, and the gate counts of every gadget of `YC` that the
  templates call (`xorL`, `andL`, `orL`, `norL`, `selSum`, `linL`, `addC`, `notL`, `subL`, `addL`, `subsL`,
  `addsL`, `zerosL`, `negL`, `constL`, `eqConstL`, `incL`, `sumExtL`, `leConstL`, `fmulL`, `faddMulL`, `fsqL`);
* Companion component bounds `G1.gates_le`, `GC.gates_le`, and `AT.length_le` are proved in `YGatesE.lean`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

open SLC Gen RT YC

/-! ### Gate counts of builders -/

/-- **The builder emits at most `n` gates** from every first free wire, its result satisfying `P`. -/
def GCt {α : Type} (b : Bld α) (n : ℕ) (P : α → Prop) : Prop :=
  ∀ k, (b.run k).1.length ≤ n ∧ P (b.run k).2

theorem GCt.mono {α : Type} {b : Bld α} {n n' : ℕ} {P P' : α → Prop} (h : GCt b n P) (hn : n ≤ n')
    (hP : ∀ a, P a → P' a) : GCt b n' P' :=
  fun k => ⟨(h k).1.trans hn, hP _ (h k).2⟩

theorem gl_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : GCt (pure a) 0 P :=
  fun _ => ⟨Nat.le_refl _, h⟩

theorem gl_gate (g : Gt) : GCt (gate g) 1 (fun _ => True) :=
  fun _ => ⟨Nat.le_refl _, trivial⟩

theorem gl_bind {α β : Type} {f : Bld α} {g : α → Bld β} {n m : ℕ} {Q : α → Prop} {P : β → Prop}
    (hf : GCt f n Q) (hg : ∀ a, Q a → GCt (g a) m P) : GCt (f >>= g) (n + m) P := by
  intro k
  have h1 := hf k
  have h2 := hg _ h1.2 (k + (f.run k).1.length)
  refine ⟨?_, h2.2⟩
  show ((f.run k).1 ++ ((g (f.run k).2).run (k + (f.run k).1.length)).1).length ≤ n + m
  rw [List.length_append]
  omega

theorem gl_mapM_loop {β γ : Type} {f : β → Bld γ} {c : ℕ} :
    ∀ (l : List β) (acc : List γ), (∀ x ∈ l, GCt (f x) c (fun _ => True)) →
      GCt (List.mapM.loop f l acc) (c * l.length) (fun r => r.length = acc.length + l.length)
  | [], acc, _ => gl_pure (by simp)
  | a :: l, acc, h => by
    have := gl_bind (g := fun x => List.mapM.loop f l (x :: acc))
      (P := fun r => r.length = acc.length + 1 + l.length) (h a (by simp))
      (fun x _ => (gl_mapM_loop l (x :: acc) (fun y hy => h y (List.mem_cons_of_mem _ hy))).mono le_rfl
        (fun r hr => by rw [hr, List.length_cons]))
    refine this.mono (by rw [List.length_cons, Nat.mul_succ]; omega) (fun r hr => ?_)
    rw [hr, List.length_cons]
    omega

theorem gl_mapM {β γ : Type} {f : β → Bld γ} {c : ℕ} {l : List β} (h : ∀ x ∈ l, GCt (f x) c (fun _ => True)) :
    GCt (l.mapM f) (c * l.length) (fun r => r.length = l.length) :=
  (gl_mapM_loop l [] h).mono le_rfl (fun r hr => by simpa using hr)

theorem gl_foldlM {β : Type} {f : List ℕ → β → Bld (List ℕ)} {c : ℕ} {I : List ℕ → Prop} :
    ∀ (ys : List β) (x : List ℕ), (∀ y ∈ ys, ∀ acc, I acc → GCt (f acc y) c I) → I x →
      GCt (ys.foldlM f x) (c * ys.length) I
  | [], _, _, hx => gl_pure hx
  | y :: ys, x, hf, hx => by
    have := gl_bind (hf y (by simp) x hx) (fun acc hacc => gl_foldlM ys acc
      (fun y' hy' => hf y' (List.mem_cons_of_mem _ hy')) hacc)
    exact this.mono (by rw [List.length_cons, Nat.mul_succ]; omega) (fun _ h => h)

/-! ### The bit gadgets -/

theorem gl_xorAcc : ∀ (bs : List ℕ) (acc : ℕ), GCt (xorAcc acc bs) bs.length (fun _ => True)
  | [], _ => gl_pure trivial
  | b :: bs, acc =>
    (gl_bind (gl_gate (.xor acc b)) (fun c _ => gl_xorAcc bs c)).mono
      (by rw [List.length_cons]; omega) (fun _ h => h)

theorem gl_xorL (ws : List ℕ) : GCt (xorL ws) (ws.length + 1) (fun _ => True) := by
  cases ws with
  | nil => exact (gl_gate _).mono (by simp) (fun _ h => h)
  | cons a as => exact (gl_xorAcc as a).mono (by rw [List.length_cons]; omega) (fun _ h => h)

theorem gl_andAcc : ∀ (bs : List ℕ) (acc : ℕ), GCt (andAcc acc bs) bs.length (fun _ => True)
  | [], _ => gl_pure trivial
  | b :: bs, acc =>
    (gl_bind (gl_gate (.and acc b)) (fun c _ => gl_andAcc bs c)).mono
      (by rw [List.length_cons]; omega) (fun _ h => h)

theorem gl_andL (ws : List ℕ) : GCt (andL ws) (ws.length + 1) (fun _ => True) := by
  cases ws with
  | nil => exact (gl_gate _).mono (by simp) (fun _ h => h)
  | cons a as => exact (gl_andAcc as a).mono (by rw [List.length_cons]; omega) (fun _ h => h)

theorem gl_orG (a b : ℕ) : GCt (orG a b) 3 (fun _ => True) :=
  gl_bind (gl_gate _) (fun _ _ => gl_bind (gl_gate _) (fun _ _ => gl_gate _))

theorem gl_muxG (f a b : ℕ) : GCt (muxG f a b) 3 (fun _ => True) :=
  gl_bind (gl_gate _) (fun _ _ => gl_bind (gl_gate _) (fun _ _ => gl_gate _))

theorem gl_orAcc : ∀ (bs : List ℕ) (acc : ℕ), GCt (orAcc acc bs) (3 * bs.length) (fun _ => True)
  | [], _ => gl_pure trivial
  | b :: bs, acc =>
    (gl_bind (gl_orG acc b) (fun c _ => gl_orAcc bs c)).mono
      (by rw [List.length_cons, Nat.mul_succ]; omega) (fun _ h => h)

theorem gl_orL (ws : List ℕ) : GCt (orL ws) (3 * ws.length + 1) (fun _ => True) := by
  cases ws with
  | nil => exact (gl_gate _).mono (by simp) (fun _ h => h)
  | cons a as => exact (gl_orAcc as a).mono (by rw [List.length_cons, Nat.mul_succ]; omega) (fun _ h => h)

theorem gl_norL (ws : List ℕ) : GCt (norL ws) (3 * ws.length + 2) (fun _ => True) :=
  (gl_bind (g := fun r => notG r) (gl_orL ws) (fun r _ => gl_gate (.not r))).mono (by omega) (fun _ h => h)

theorem gl_selSum (fs ys : List ℕ) : GCt (selSum fs ys) (2 * fs.length + 1) (fun _ => True) := by
  have hz : (fs.zip ys).length ≤ fs.length := by simp
  refine (gl_bind (gl_mapM (c := 1) (f := fun q : ℕ × ℕ => andG q.1 q.2) (l := fs.zip ys)
    (fun _ _ => gl_gate _)) (fun ps hps => (gl_xorL ps).mono (n' := (fs.zip ys).length + 1)
      (by rw [hps]) (fun _ h => h))).mono (by omega) (fun _ h => h)

theorem gl_linL (c₀ : ℤ) (ws : List ℕ) : GCt (linL c₀ ws) (ws.length + 2) (fun _ => True) := by
  refine (gl_bind (m := 1) (gl_xorL ws) (fun r _ => ?_)).mono (by omega) (fun _ h => h)
  show GCt (if c₀ = 1 then notG r else pure r) 1 (fun _ => True)
  split
  · exact gl_gate _
  · exact (gl_pure trivial).mono (Nat.zero_le 1) (fun _ h => h)

/-! ### Integer arithmetic on wire lists -/

theorem addW_le : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), (addW k as bs c).length ≤ 5 * as.length
  | k, _ :: as, _ :: bs, c => by
    have := addW_le (k + 5) as bs (k + 4)
    simp only [addW, List.length_append, fullAdd_length, List.length_cons]
    omega
  | _, [], _, _ => by simp [addW]
  | _, _ :: _, [], _ => by simp [addW]

theorem addSum_le : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), (addSum k as bs c).length ≤ as.length
  | k, _ :: as, _ :: bs, c => by
    have := addSum_le (k + 5) as bs (k + 4)
    simp only [addSum, List.length_cons]
    omega
  | _, [], _, _ => by simp [addSum]
  | _, _ :: _, [], _ => by simp [addSum]

theorem gl_addC (xs ys : List ℕ) (c : ℕ) : GCt (addC xs ys c) (5 * xs.length) (fun r => r.length ≤ xs.length) :=
  fun k => ⟨addW_le k xs ys c, addSum_le k xs ys c⟩

theorem gl_notL (xs : List ℕ) : GCt (notL xs) xs.length (fun r => r.length = xs.length) :=
  fun k => ⟨(notW_length k xs).le, List.length_range'⟩

theorem gl_subL (xs ys : List ℕ) :
    GCt (subL xs ys) (1 + (ys.length + 5 * xs.length)) (fun r => r.length ≤ xs.length) :=
  gl_bind (gl_gate _) (fun o _ => gl_bind (gl_notL ys) (fun ny _ => gl_addC xs ny o))

theorem gl_addL (xs ys : List ℕ) : GCt (addL xs ys) (1 + 5 * xs.length) (fun r => r.length ≤ xs.length) :=
  gl_bind (gl_gate _) (fun z _ => gl_addC xs ys z)

theorem gl_zerosL (B : ℕ) : GCt (zerosL B) 1 (fun r => r.length = B) :=
  gl_bind (gl_gate _) (fun _ _ => gl_pure (by simp))

theorem gl_negL (xs : List ℕ) : GCt (negL xs) (2 + 6 * xs.length) (fun r => r.length ≤ xs.length) :=
  (gl_bind (gl_zerosL xs.length) (fun zs hzs => (gl_subL zs xs).mono (n' := 1 + 6 * xs.length)
    (by rw [hzs]; omega) (fun r hr => by omega))).mono (by omega) (fun _ h => h)

theorem gl_constL (B x : ℕ) : GCt (constL B x) B (fun r => r.length = B) :=
  (gl_mapM (c := 1) (fun _ _ => gl_gate _)).mono (by simp) (fun r hr => by simpa using hr)

theorem gl_eqConstL (xs : List ℕ) (x : ℕ) : GCt (eqConstL xs x) (2 * xs.length + 1) (fun _ => True) := by
  have hm : GCt ((List.range xs.length).mapM fun q =>
      if x.testBit q then pure (xs.getD q 0) else notG (xs.getD q 0)) (1 * (List.range xs.length).length)
      (fun r => r.length = (List.range xs.length).length) := by
    refine gl_mapM fun q _ => ?_
    split
    · exact (gl_pure trivial).mono (Nat.zero_le 1) (fun _ h => h)
    · exact gl_gate _
  refine (gl_bind hm (fun ls hls => (gl_andL ls).mono (n' := xs.length + 1) (by simp [hls])
    (fun _ h => h))).mono (by simp; omega) (fun _ h => h)

theorem gl_incL (xs : List ℕ) (f : ℕ) : GCt (incL xs f) (1 + 5 * xs.length) (fun r => r.length ≤ xs.length) :=
  gl_bind (gl_zerosL xs.length) (fun zs _ => gl_addC xs zs f)

theorem gl_sumExtL (B : ℕ) (ops : List (List ℕ)) :
    GCt (sumExtL B ops) (1 + 5 * B * ops.length) (fun r => r.length ≤ B) := by
  refine gl_bind (gl_gate _) (fun z _ => ?_)
  refine (gl_foldlM (I := fun acc : List ℕ => acc.length ≤ B) (c := 5 * B) ops _
    (fun op _ acc hacc => (gl_addC acc _ z).mono (Nat.mul_le_mul_left 5 hacc) (fun r hr => hr.trans hacc))
    (by simp)).mono le_rfl (fun _ h => h)

theorem gl_leConstL (xs : List ℕ) (x : ℕ) : GCt (leConstL xs x) (7 * xs.length + 10) (fun _ => True) := by
  refine (gl_bind (gl_constL (xs.length + 1) x) (fun cs hcs => gl_bind (gl_gate _) (fun z _ =>
    gl_bind ((gl_subL cs (xs ++ [z])).mono (n' := 1 + (xs.length + 1 + 5 * (xs.length + 1)))
      (by rw [hcs, List.length_append, List.length_singleton]) (fun _ h => h))
      (fun _ _ => gl_gate _)))).mono (by omega) (fun _ h => h)

theorem gl_subsL (x : List ℕ) (ys : List (List ℕ)) (B : ℕ) (hx : x.length ≤ B) (hy : ∀ y ∈ ys, y.length ≤ B) :
    GCt (subsL x ys) ((6 * B + 1) * ys.length) (fun r => r.length ≤ B) :=
  gl_foldlM (I := fun acc : List ℕ => acc.length ≤ B) ys x
    (fun y hyy acc hacc => (gl_subL acc y).mono (by have := hy y hyy; omega) (fun r hr => hr.trans hacc)) hx

theorem gl_addsL (x : List ℕ) (ys : List (List ℕ)) (B : ℕ) (hx : x.length ≤ B) :
    GCt (addsL x ys) ((5 * B + 1) * ys.length) (fun r => r.length ≤ B) :=
  gl_foldlM (I := fun acc : List ℕ => acc.length ≤ B) ys x
    (fun y _ acc hacc => (gl_addL acc y).mono (by omega) (fun r hr => hr.trans hacc)) hx

/-! ### The field gadgets -/

theorem gl_fmulL (m : ℕ) (rd : ℕ → ℕ → ℤ) (a b : ℕ → ℕ) :
    GCt (fmulL m rd a b) (5 * (m + 1) ^ 2) (fun r => r.length = m) := by
  have hP : GCt ((List.range (m * m)).mapM fun w => andG (a (w / m)) (b (w % m))) (1 * (List.range (m * m)).length)
      (fun r => r.length = (List.range (m * m)).length) := gl_mapM fun _ _ => gl_gate _
  have hC : ∀ P : List ℕ, GCt ((List.range (2 * m - 1)).mapM fun d =>
      xorL (((List.range m).filter fun u => decide (u ≤ d ∧ d - u < m)).map fun u => P.getD (u * m + (d - u)) 0))
      ((m + 1) * (List.range (2 * m - 1)).length) (fun r => r.length = (List.range (2 * m - 1)).length) :=
    fun P => gl_mapM fun d _ => (gl_xorL (((List.range m).filter fun u => decide (u ≤ d ∧ d - u < m)).map
      fun u => P.getD (u * m + (d - u)) 0)).mono (by
      have := List.length_filter_le (fun u => decide (u ≤ d ∧ d - u < m)) (List.range m)
      simp only [List.length_map, List.length_range] at this ⊢; omega) (fun _ h => h)
  have hR : ∀ C : List ℕ, GCt ((List.range m).mapM fun h =>
      xorL (((List.range (2 * m - 1)).filter fun d => decide (rd d h = 1)).map fun d => C.getD d 0))
      ((2 * m + 1) * (List.range m).length) (fun r => r.length = (List.range m).length) :=
    fun C => gl_mapM fun h _ => (gl_xorL (((List.range (2 * m - 1)).filter fun d => decide (rd d h = 1)).map
      fun d => C.getD d 0)).mono (by
      have := List.length_filter_le (fun d => decide (rd d h = 1)) (List.range (2 * m - 1))
      simp only [List.length_map, List.length_range] at this ⊢; omega) (fun _ h => h)
  refine (gl_bind hP (fun P _ => gl_bind (hC P) (fun C _ => hR C))).mono ?_ (fun r hr => by simpa using hr)
  simp only [List.length_range]
  have h1 : (m + 1) * (2 * m - 1) ≤ (m + 1) * (2 * m) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have e : 5 * (m + 1) ^ 2 = m * m + (m + 1) * (2 * m) + (2 * m + 1) * m + (5 + 7 * m) := by ring
  omega

theorem gl_faddMulL (m : ℕ) (rd : ℕ → ℕ → ℤ) (c a b : ℕ → ℕ) :
    GCt (faddMulL m rd c a b) (5 * (m + 1) ^ 2 + m) (fun r => r.length = m) := by
  refine gl_bind (gl_fmulL m rd a b) (fun P _ => ?_)
  exact (gl_mapM (c := 1) (l := List.range m) (fun _ _ => gl_gate _)).mono (by simp) (fun r hr => by simpa using hr)

theorem gl_fsqL (m : ℕ) (rt : ℕ → ℕ → ℕ → ℤ) (a : ℕ → ℕ) (h : ℕ) : GCt (fsqL m rt a h) (m + 1) (fun _ => True) :=
  (gl_xorL (((List.range m).filter fun u => decide (rt u u h = 1)).map a)).mono (by
    have := List.length_filter_le (fun u => decide (rt u u h = 1)) (List.range m)
    simp only [List.length_map, List.length_range] at this ⊢; omega) (fun _ h => h)

end YGen

end Refined

end LinearQuerySynthesis
