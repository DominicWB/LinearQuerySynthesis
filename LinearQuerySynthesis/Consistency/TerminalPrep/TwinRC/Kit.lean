import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Defs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinGlue
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinDefs
set_option autoImplicit false

/-!
* `isTwin_of`: a twin from its run, work and fits facts (the bit bound of the result from `memB_run`).
* `emit`: a constant template of atoms (`run_emit`, `work_emit`, `fits_emit`, `ws_emit`, `lmax_emit`).
* Reading lists of constant width on the heap: `getD_flatMap_w`, `HeapAt.read`.
* The encodings of the lowered gates as templates (`tH`, `tT`, `tTd`, `tCX`, `tXW`, `tCCX`).
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC

/-! ### Twins from their facts -/

theorem lt_two_pow_self' (n : ℕ) : n < 2 ^ n := Nat.lt_two_pow_self

/-- **A twin from its facts**: the bit bound of the final memory from `memB_run`. -/
theorem isTwin_of {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (hws : T.WS k)
    (hrun : ∀ xs m, xs.length = k → pre xs m → (T.run xs m).buf = m.buf ++ out xs m)
    (hwork : ∀ xs m, xs.length = k → pre xs m → T.work xs m ≤ W xs)
    (hfits : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z → T.Fits Z xs m)
    (hlit : ∀ xs, T.lmax ≤ B xs) : IsTwin T k pre out W B := by
  exact _root_.LinearQuerySynthesis.IBC.LP.TW5.ofFits hws hrun hwork hfits hlit

/-! ### Constant templates -/

/-- The output cells `as`, in order. -/
def emit : List Atom → LProg
  | [] => .skip
  | a :: as => .seq (.out a) (emit as)

@[simp] theorem run_emit : ∀ (as : List Atom) (env : List ℤ) (m : Mem),
    (emit as).run env m = ⟨m.buf ++ as.map (Atom.ev env), m.heap⟩
  | [], _, m => by simp [emit, LProg.run]
  | a :: as, env, m => by
    simp only [emit, LProg.run, run_emit as, List.map_cons, List.append_assoc, List.singleton_append]

@[simp] theorem work_emit : ∀ (as : List Atom) (env : List ℤ) (m : Mem), (emit as).work env m = 2 * as.length
  | [], _, _ => rfl
  | a :: as, env, m => by
    simp only [emit, LProg.work, work_emit as, List.length_cons]
    omega


theorem fits_emit_iff {Z : ℕ} (as : List Atom) (env : List ℤ) (m : Mem) :
    (emit as).Fits Z env m ↔ as.length = 0 ∨ m.buf.length + as.length < 2 ^ Z := by
  induction as generalizing m with
  | nil => simp [emit, LProg.Fits]
  | cons a as ih =>
    simp only [emit, LProg.Fits, LProg.run, ih, List.length_cons, List.length_append, List.length_nil]
    omega

theorem ws_emit {d : ℕ} : ∀ (as : List Atom), (∀ a ∈ as, a.WS d) → (emit as).WS d
  | [], _ => trivial
  | a :: as, h => ⟨h a (by simp), ws_emit as fun b hb => h b (by simp [hb])⟩

/-- The largest literal of a list of atoms. -/
def lmaxL : List Atom → ℕ
  | [] => 0
  | a :: as => max a.lmax (lmaxL as)

theorem lmax_emit : ∀ (as : List Atom), (emit as).lmax = lmaxL as
  | [] => rfl
  | a :: as => by simp only [emit, LProg.lmax, lmaxL, lmax_emit as]

/-! ### Reading lists of constant width -/

theorem getD_flatMap_w {α : Type*} (f : α → List ℤ) (w : ℕ) (hf : ∀ x, (f x).length = w) :
    ∀ (l : List α) (d : α) (i r : ℕ), i < l.length → r < w →
      (l.flatMap f).getD (w * i + r) 0 = (f (l.getD i d)).getD r 0
  | [], _, _, _, hi, _ => by simp at hi
  | x :: l, d, i, r, hi, hr => by
    rw [List.flatMap_cons]
    rcases i with _ | i
    · simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hf]; exact hr),
        ← List.getD_eq_getElem?_getD]
    · simp only [List.getD_cons_succ]
      have e : w * (i + 1) + r = (f x).length + (w * i + r) := by rw [hf]; ring
      rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        ← List.getD_eq_getElem?_getD]
      exact getD_flatMap_w f w hf l d i r (by simpa using hi) hr

theorem length_flatMap_w {α : Type*} (f : α → List ℤ) (w : ℕ) (hf : ∀ x, (f x).length = w) :
    ∀ (l : List α), (l.flatMap f).length = w * l.length
  | [] => by simp
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_w f w hf l, List.length_cons]
    ring

/-- **A cell of a list on the heap.** -/
theorem HeapAt.read {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) {j : ℕ} (hj : j < l.length) :
    a + j < m.heap.length ∧ m.heap.getD (a + j) 0 = l.getD j 0 :=
  ⟨by have := h.1; omega, h.2 j hj⟩

/-- **Heap facts survive a run** (the heap only grows). -/
theorem HeapAt.mono {m m' : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (h' : ∃ t, m'.heap = m.heap ++ t) :
    HeapAt m' a l := by
  obtain ⟨t, ht⟩ := h'
  refine ⟨by rw [ht, List.length_append]; have := h.1; omega, fun j hj => ?_⟩
  rw [ht, List.getD_eq_getElem?_getD, List.getElem?_append_left (by have := h.1; omega),
    ← List.getD_eq_getElem?_getD]
  exact h.2 j hj

theorem HeapAt.run : type_of% @_root_.LinearQuerySynthesis.IBC.LP.TW5.heapAt_run :=
  @_root_.LinearQuerySynthesis.IBC.LP.TW5.heapAt_run


theorem length_encGt (g : Gt) : (encGt g).length = 3 := by cases g <;> rfl

theorem length_encGtL (gs : List Gt) : (encGtL gs).length = 3 * gs.length :=
  length_flatMap_w encGt 3 length_encGt gs

theorem getD_encGtL (gs : List Gt) {j r : ℕ} (hj : j < gs.length) (hr : r < 3) :
    (encGtL gs).getD (3 * j + r) 0 = (encGt (gs.getD j (.const 0))).getD r 0 :=
  getD_flatMap_w encGt 3 length_encGt gs _ j r hj hr

theorem length_tbl (N : ℕ) (f : ℕ → ℕ) : (tbl N f).length = N := by simp [tbl, encL]

theorem getD_tbl (N : ℕ) (f : ℕ → ℕ) {x : ℕ} (hx : x < N) : (tbl N f).getD x 0 = (f x : ℤ) := by
  simp [tbl, encL, List.getD_eq_getElem?_getD, hx]

theorem length_encPr (l : List (ℕ × ℕ)) : (encPr l).length = 2 * l.length :=
  length_flatMap_w _ 2 (fun _ => rfl) l

theorem getD_encPr (l : List (ℕ × ℕ)) {j r : ℕ} (hj : j < l.length) (hr : r < 2) :
    (encPr l).getD (2 * j + r) 0 = [((l.getD j (0, 0)).1 : ℤ), ((l.getD j (0, 0)).2 : ℤ)].getD r 0 :=
  getD_flatMap_w (fun q : ℕ × ℕ => [(q.1 : ℤ), (q.2 : ℤ)]) 2 (fun _ => rfl) l _ j r hj hr


/-! ### Lowered gates as templates -/

/-- The atoms `i`, `z`. -/
abbrev V (i : ℕ) : Atom := .var i
abbrev L (z : ℤ) : Atom := .lit z

@[simp] theorem zv0 : (((0 : ZMod 2).val : ℕ) : ℤ) = 0 := rfl

@[simp] theorem zv1 : (((1 : ZMod 2).val : ℕ) : ℤ) = 1 := rfl

@[simp] theorem ev_L (env : List ℤ) (z : ℤ) : (L z).ev env = z := rfl

@[simp] theorem ev_V (env : List ℤ) (i : ℕ) : (V i).ev env = env.getD i 0 := rfl


def tH (w : Atom) : List Atom := [L 0, w, L 0]
def tT (w : Atom) : List Atom := [L 1, w, L 0]
def tTd (w : Atom) : List Atom := [L 2, w, L 0]
def tCX (c t : Atom) : List Atom := [L 3, c, t]

/-- `xW w`. -/
def tXW (w : Atom) : List Atom := tH w ++ tT w ++ tT w ++ tT w ++ tT w ++ tH w

/-- `ccxW a b t`. -/
def tCCX (a b t : Atom) : List Atom :=
  tH t ++ (tT a ++ tT b ++ tT t ++ (tCX a b ++ tTd b ++ tCX a b) ++ (tCX a t ++ tTd t ++ tCX a t) ++
    (tCX b t ++ tTd t ++ tCX b t) ++ (tCX a t ++ tCX b t ++ tT t ++ tCX b t ++ tCX a t)) ++ tH t

section Tmpl

variable {env : List ℤ} {a b t : Atom} {x y z : ℕ}


end Tmpl

theorem encC_append (c₁ c₂ : List (EG ℕ)) : encC (c₁ ++ c₂) = encC c₁ ++ encC c₂ := by
  simp [encC]

theorem lower_append (c₁ c₂ : RCirc ℕ) : RCirc.lower (c₁ ++ c₂) = RCirc.lower c₁ ++ RCirc.lower c₂ := by
  simp [RCirc.lower]

theorem encC_lower_flatMap {α : Type*} (l : List α) (f : α → RCirc ℕ) :
    encC (RCirc.lower (l.flatMap f)) = l.flatMap fun x => encC (RCirc.lower (f x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, lower_append, encC_append, ih, List.flatMap_cons]

theorem div3 (g : ℕ) : Op.div.app ((3 * g : ℕ) : ℤ) 3 = (g : ℤ) := by
  simp only [Op.app]; push_cast; omega

end TwinRC

end LinearQuerySynthesis
