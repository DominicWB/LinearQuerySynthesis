import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.Step
--

set_option autoImplicit false

/-!
* `stMovR`, `stLoad`, `stAddI`, `stSubI`, `stSubR`, `stDivI`, `stSetI`, `stStore`: one instruction on natural
  values, at the budget `U (Z + 1) v` of `Step.lean` (names below `2^(Z+1)`, values below `2^Z`).
* `Hd s A o l`: array `A` holds the list `l` from index `o` (`Word s o l` is `Hd s 1 o l`).
* `gseq`, `gseq_spec`: a sequence of two-input gate macros `gate2M` on registers.
* `iter_struct`, `rep_struct`: a counted loop against a structural recursion over a list (one element per
  iteration, invariant `R`, postcondition `Q` composed backwards).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace B1b

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### Powers -/

theorem two_le_pow {Z : ℕ} (hZ : 1 ≤ Z) : 2 ≤ 2 ^ Z :=
  calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ

/-! ### One instruction on natural values -/

section W

variable {Z v : ℕ}

theorem stMovR {d x n : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hx : x < 2 ^ (Z + 1)) (hv : s.reg x = n)
    (hn : n < 2 ^ Z) : Step (.ins (.mov (.reg d) (.reg x))) s (s.setReg d n) (U (Z + 1) v) := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  have h := Step.mov (Y := Z + 1) (W := v) (d := d) (x := .reg x) (s := s) hd
    (by have := _root_.LinearQuerySynthesis.IBC.B1a.cost_reg (Y := Z + 1) (s := s) hx (by rw [hv]; simp; omega); omega)
    (by simp only [Arg.val, hv]; simp; omega)
  simpa only [Arg.val, hv] using h

theorem stSetI {d j : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hj : j < 2 ^ Z) :
    Step (.ins (.mov (.reg d) (.imm j))) s (s.setReg d j) (U (Z + 1) v) := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  have h := Step.mov (Y := Z + 1) (W := v) (d := d) (x := .imm j) (s := s) hd
    (by have := _root_.LinearQuerySynthesis.IBC.B1a.cost_imm (Y := Z + 1) (s := s) (k := (j : ℤ)) (by simp; omega); omega)
    (by simp only [Arg.val]; simp; omega)
  simpa only [Arg.val] using h

theorem stLoad {d A r i x : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hA : A < 2 ^ (Z + 1)) (hr : r < 2 ^ (Z + 1))
    (hri : s.reg r = i) (hi : i < 2 ^ Z) (ha : s.arr A i = x) (hx : x < 2 ^ Z) :
    Step (.ins (.mov (.reg d) (.idx A r))) s (s.setReg d x) (U (Z + 1) v) := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  have ha' : s.arr A (s.reg r).toNat = x := by rw [hri, Int.toNat_natCast, ha]
  have h := Step.mov (Y := Z + 1) (W := v) (d := d) (x := .idx A r) (s := s) hd
    (_root_.LinearQuerySynthesis.IBC.B1a.cost_idx hA hr (by rw [hri]; simp; omega) (by rw [ha']; simp; omega))
    (by simp only [Arg.val]; rw [ha']; simp; omega)
  simpa only [Arg.val, ha'] using h

theorem stAddI {d x n j : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hx : x < 2 ^ (Z + 1)) (hv : s.reg x = n)
    (hn : n + j < 2 ^ Z) :
    Step (.ins (.op .add (.reg d) (.reg x) (.imm j))) s (s.setReg d ((n + j : ℕ) : ℤ)) (U (Z + 1) v) := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  have h := Step.op (Y := Z + 1) (W := v) (d := d) .add (x := .reg x) (y := .imm j) (s := s) hd
    (_root_.LinearQuerySynthesis.IBC.B1a.cost_reg hx (by rw [hv]; simp; omega)) (_root_.LinearQuerySynthesis.IBC.B1a.cost_imm (by simp; omega))
    (by simp only [Arg.val, hv]; simp; omega) (by simp only [Arg.val]; simp; omega)
    (by simp only [Arg.val, hv, Op.app]; omega)
  have e : Op.app .add ((Arg.reg x).val s) ((Arg.imm (j : ℤ)).val s) = ((n + j : ℕ) : ℤ) := by
    simp only [Arg.val, hv, Op.app]; push_cast; rfl
  rw [e] at h
  exact h

theorem stSubI {d x n j : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hx : x < 2 ^ (Z + 1)) (hv : s.reg x = n)
    (hj : j ≤ n) (hn : n < 2 ^ Z) :
    Step (.ins (.op .sub (.reg d) (.reg x) (.imm j))) s (s.setReg d ((n - j : ℕ) : ℤ)) (U (Z + 1) v) := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  have h := Step.op (Y := Z + 1) (W := v) (d := d) .sub (x := .reg x) (y := .imm j) (s := s) hd
    (_root_.LinearQuerySynthesis.IBC.B1a.cost_reg hx (by rw [hv]; simp; omega)) (_root_.LinearQuerySynthesis.IBC.B1a.cost_imm (by simp; omega))
    (by simp only [Arg.val, hv]; simp; omega) (by simp only [Arg.val]; simp; omega)
    (by simp only [Arg.val, hv, Op.app]; omega)
  have e : Op.app .sub ((Arg.reg x).val s) ((Arg.imm (j : ℤ)).val s) = ((n - j : ℕ) : ℤ) := by
    simp only [Arg.val, hv, Op.app]; push_cast [Nat.cast_sub hj]; rfl
  rw [e] at h
  exact h

theorem stAddR {d x y n m : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hx : x < 2 ^ (Z + 1)) (hy : y < 2 ^ (Z + 1))
    (hv : s.reg x = n) (hw : s.reg y = m) (hn : n + m < 2 ^ Z) :
    Step (.ins (.op .add (.reg d) (.reg x) (.reg y))) s (s.setReg d ((n + m : ℕ) : ℤ)) (U (Z + 1) v) := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  have h := Step.op (Y := Z + 1) (W := v) (d := d) .add (x := .reg x) (y := .reg y) (s := s) hd
    (_root_.LinearQuerySynthesis.IBC.B1a.cost_reg hx (by rw [hv]; simp; omega)) (_root_.LinearQuerySynthesis.IBC.B1a.cost_reg hy (by rw [hw]; simp; omega))
    (by simp only [Arg.val, hv]; simp; omega) (by simp only [Arg.val, hw]; simp; omega)
    (by simp only [Arg.val, hv, hw, Op.app]; omega)
  have e : Op.app .add ((Arg.reg x).val s) ((Arg.reg y).val s) = ((n + m : ℕ) : ℤ) := by
    simp only [Arg.val, hv, hw, Op.app]; push_cast; rfl
  rw [e] at h
  exact h

theorem stSubR {d x y n m : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hx : x < 2 ^ (Z + 1)) (hy : y < 2 ^ (Z + 1))
    (hv : s.reg x = n) (hw : s.reg y = m) (hmn : m ≤ n) (hn : n < 2 ^ Z) :
    Step (.ins (.op .sub (.reg d) (.reg x) (.reg y))) s (s.setReg d ((n - m : ℕ) : ℤ)) (U (Z + 1) v) := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  have h := Step.op (Y := Z + 1) (W := v) (d := d) .sub (x := .reg x) (y := .reg y) (s := s) hd
    (_root_.LinearQuerySynthesis.IBC.B1a.cost_reg hx (by rw [hv]; simp; omega)) (_root_.LinearQuerySynthesis.IBC.B1a.cost_reg hy (by rw [hw]; simp; omega))
    (by simp only [Arg.val, hv]; simp; omega) (by simp only [Arg.val, hw]; simp; omega)
    (by simp only [Arg.val, hv, hw, Op.app]; omega)
  have e : Op.app .sub ((Arg.reg x).val s) ((Arg.reg y).val s) = ((n - m : ℕ) : ℤ) := by
    simp only [Arg.val, hv, hw, Op.app]; push_cast [Nat.cast_sub hmn]; rfl
  rw [e] at h
  exact h

theorem stDivI {d x n j : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hx : x < 2 ^ (Z + 1)) (hv : s.reg x = n)
    (hn : n < 2 ^ Z) (hj : j < 2 ^ Z) :
    Step (.ins (.op .div (.reg d) (.reg x) (.imm j))) s (s.setReg d ((n / j : ℕ) : ℤ)) (U (Z + 1) v) := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  have hle : n / j ≤ n := Nat.div_le_self n j
  have e : Op.app .div ((Arg.reg x).val s) ((Arg.imm (j : ℤ)).val s) = ((n / j : ℕ) : ℤ) := by
    simp only [Arg.val, hv, Op.app]; rw [Int.natCast_div]
  have h := Step.op (Y := Z + 1) (W := v) (d := d) .div (x := .reg x) (y := .imm j) (s := s) hd
    (_root_.LinearQuerySynthesis.IBC.B1a.cost_reg hx (by rw [hv]; simp; omega)) (_root_.LinearQuerySynthesis.IBC.B1a.cost_imm (by simp; omega))
    (by simp only [Arg.val, hv]; simp; omega) (by simp only [Arg.val]; simp; omega)
    (by rw [e, Int.natAbs_natCast]; omega)
  rw [e] at h
  exact h

theorem stStore {A r x i n : ℕ} {s : St} (hA : A < 2 ^ (Z + 1)) (hr : r < 2 ^ (Z + 1)) (hx : x < 2 ^ (Z + 1))
    (hri : s.reg r = i) (hi : i < 2 ^ Z) (hv : s.reg x = n) (hn : n < 2 ^ Z) :
    Step (.ins (.mov (.idx A r) (.reg x))) s (s.setArr A i n) (U (Z + 1) v) := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  have h := Step.store (Y := Z + 1) (W := v) (A := A) (r := r) (x := .reg x) (s := s) hA hr
    (by rw [hri]; simp; omega) (_root_.LinearQuerySynthesis.IBC.B1a.cost_reg hx (by rw [hv]; simp; omega)) (by simp only [Arg.val, hv]; simp; omega)
  simpa only [Arg.val, hv, hri, Int.toNat_natCast] using h

end W

/-! ### Held lists -/

/-- **Array `A` holds the list `l` from index `o`.** -/
def Hd (s : St) (A o : ℕ) (l : List ℕ) : Prop := ∀ j < l.length, s.arr A (o + j) = ((l.getD j 0 : ℕ) : ℤ)

theorem word_iff {s : St} {o : ℕ} {l : List ℕ} : Word s o l ↔ Hd s 1 o l := Iff.rfl

theorem Hd.nil (s : St) (A o : ℕ) : Hd s A o [] := fun j h => absurd h (by simp)

theorem Hd.cons_iff {s : St} {A o x : ℕ} {l : List ℕ} :
    Hd s A o (x :: l) ↔ s.arr A o = x ∧ Hd s A (o + 1) l := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
    have := h (j + 1) (by simp; omega)
    rw [show o + (j + 1) = o + 1 + j by omega] at this
    simpa using this
  · rintro ⟨h0, h1⟩ j hj
    rcases j with _ | j
    · simpa using h0
    · have := h1 j (by simpa using hj)
      rw [show o + (j + 1) = o + 1 + j by omega]
      simpa using this

theorem Hd.head {s : St} {A o x : ℕ} {l : List ℕ} (h : Hd s A o (x :: l)) : s.arr A o = x :=
  (Hd.cons_iff.1 h).1

theorem Hd.tail {s : St} {A o x : ℕ} {l : List ℕ} (h : Hd s A o (x :: l)) : Hd s A (o + 1) l :=
  (Hd.cons_iff.1 h).2

theorem Hd.congr {s s' : St} {A A' o : ℕ} {l : List ℕ} (h : Hd s A o l)
    (he : ∀ t, o ≤ t → t < o + l.length → s'.arr A' t = s.arr A t) : Hd s' A' o l :=
  fun j hj => by rw [he (o + j) (by omega) (by omega)]; exact h j hj

theorem Hd.of_arr {s s' : St} {A o : ℕ} {l : List ℕ} (h : Hd s A o l) (he : s'.arr A = s.arr A) :
    Hd s' A o l := h.congr fun t _ _ => by rw [he]

theorem Hd.append_iff {s : St} {A o : ℕ} {l₁ l₂ : List ℕ} :
    Hd s A o (l₁ ++ l₂) ↔ Hd s A o l₁ ∧ Hd s A (o + l₁.length) l₂ := by
  induction l₁ generalizing o with
  | nil => simp [Hd.nil]
  | cons x l ih =>
    rw [List.cons_append, Hd.cons_iff, Hd.cons_iff, ih, List.length_cons,
      show o + 1 + l.length = o + (l.length + 1) by omega]
    tauto

theorem Hd.take {s : St} {A o : ℕ} {l : List ℕ} (h : Hd s A o l) (m : ℕ) : Hd s A o (l.take m) :=
  (Hd.append_iff.1 (by rwa [List.take_append_drop])).1

theorem Hd.get {s : St} {A o : ℕ} {l : List ℕ} (h : Hd s A o l) {j : ℕ} (hj : j < l.length) :
    s.arr A (o + j) = (l[j] : ℕ) := by
  rw [h j hj, List.getD_eq_getElem _ _ hj]

theorem Hd.replicate {s : St} {A o x : ℕ} : ∀ {m : ℕ}, (∀ j < m, s.arr A (o + j) = x) →
    Hd s A o (List.replicate m x)
  | 0, _ => Hd.nil s A o
  | m + 1, h => by
    rw [List.replicate_succ, Hd.cons_iff]
    refine ⟨by simpa using h 0 (by omega), Hd.replicate fun j hj => ?_⟩
    rw [show o + 1 + j = o + (j + 1) by omega]; exact h (j + 1) (by omega)

/-- **Writes to one array**: `A` holds `l` from `o`, its other cells and every other array unchanged. -/
def Wr (A o : ℕ) (l : List ℕ) (s s' : St) : Prop :=
  Hd s' A o l ∧ (∀ t, (t < o ∨ o + l.length ≤ t) → s'.arr A t = s.arr A t) ∧ ∀ A', A' ≠ A → s'.arr A' = s.arr A'

theorem Wr.cons {A o x : ℕ} {l : List ℕ} {s s₁ s₂ : St} (h₁ : s₁.arr = (s.setArr A o x).arr)
    (h₂ : Wr A (o + 1) l s₁ s₂) : Wr A o (x :: l) s s₂ := by
  obtain ⟨a1, a2, a3⟩ := h₂
  have e1 : ∀ t, s₁.arr A t = if t = o then (x : ℤ) else s.arr A t := by
    intro t; rw [h₁]; simp [St.setArr, Function.update_apply]
  have e2 : ∀ A', A' ≠ A → s₁.arr A' = s.arr A' := by
    intro A' h; rw [h₁]; simp [St.setArr, Function.update_of_ne h]
  refine ⟨Hd.cons_iff.2 ⟨?_, a1⟩, fun t ht => ?_, fun A' h => by rw [a3 A' h, e2 A' h]⟩
  · rw [a2 o (by omega), e1]; simp
  · simp only [List.length_cons] at ht
    rw [a2 t (by omega), e1]; simp only [show t ≠ o by omega, ↓reduceIte]

theorem Wr.nil {A o : ℕ} {s s' : St} (h : s'.arr = s.arr) : Wr A o [] s s' :=
  ⟨Hd.nil _ _ _, fun t _ => by rw [h], fun A' _ => by rw [h]⟩

/-! ### Two-input gates on registers -/

/-- A two-input gate: `and` for the tag `3`, `xor` otherwise. -/
def g2 (tg x y : ℕ) : Gt := if tg = 3 then .and x y else .xor x y

theorem g2_bits (tg x y v : ℕ) (htg : tg = 3 ∨ tg = 4) (σ : ℕ → ℕ) :
    Kill.gateBits v ((g2 tg x y).reloc σ) = bitsN 3 tg ++ (bitsN v (σ x) ++ bitsN v (σ y)) := by
  rcases htg with rfl | rfl <;> simp [g2, Gt.reloc, Kill.gateBits, ProductSerial.fields]

/-- **A sequence of two-input gates** on the wires held in registers. -/
def gseq (b : ℕ) : List (ℕ × ℕ × ℕ) → Prog
  | [] => .skip
  | (tg, x, y) :: gl => .seq (gate2M b tg x y) (gseq b gl)

/-- The registers a gate sequence reads: below `2^(Z+1)`, not the counter or the macro scratch, holding the
values `f`. -/
def GOk (Z b : ℕ) (f : ℕ → ℕ) (s : St) (g : ℕ × ℕ × ℕ) : Prop :=
  (g.1 = 3 ∨ g.1 = 4) ∧ g.2.1 < 2 ^ (Z + 1) ∧ g.2.2 < 2 ^ (Z + 1) ∧ g.2.1 ≠ b ∧ g.2.2 ≠ b ∧
    g.2.1 ≠ b + 6 ∧ g.2.1 ≠ b + 7 ∧ g.2.1 ≠ b + 8 ∧ g.2.2 ≠ b + 6 ∧ g.2.2 ≠ b + 7 ∧ g.2.2 ≠ b + 8 ∧
    s.reg g.2.1 = f g.2.1 ∧ s.reg g.2.2 = f g.2.2 ∧ f g.2.1 < 2 ^ Z ∧ f g.2.2 < 2 ^ Z

theorem gseq_spec {Z b v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} (hb8 : 8 ≤ b) (hbn : b + 16 < 2 ^ (Z + 1))
    (hZ : 3 ≤ Z) (f : ℕ → ℕ) : ∀ (gl : List (ℕ × ℕ × ℕ)) (s : St) (k : ℕ),
    ECtx Z s v kr B tab e → s.reg b = k → k + gl.length < 2 ^ Z → (∀ g ∈ gl, GOk Z b f s g) →
    ∃ s', Step (gseq b gl) s s' (gl.length * (13 * U (Z + 1) v)) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (gl.map fun g => g2 g.1 (f g.2.1) (f g.2.2)) ∧
      s'.arr = s.arr ∧ s'.reg b = ((k + gl.length : ℕ) : ℤ) ∧
      ∀ r, r ≠ b → r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → s'.reg r = s.reg r
  | [], s, k, _, hk, _, _ => ⟨s, by show Step .skip s s _; exact (Step.skip s).mono (Nat.zero_le _),
      by simp [_root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil], rfl, by simpa using hk, fun _ _ _ _ _ => rfl⟩
  | (tg, x, y) :: gl, s, k, hc, hk, hlen, hok => by
    obtain ⟨htg, hxn, hyn, hxb, hyb, hx6, hx7, hx8, hy6, hy7, hy8, hx, hy, hfx, hfy⟩ := hok _ List.mem_cons_self
    simp only [List.length_cons] at hlen
    obtain ⟨s1, st1, o1, a1, k1, f1⟩ := gate2M_spec (Z := Z) (b := b) (tg := tg) (x := x) (y := y) (v := v)
      (kr := kr) (B := B) (k := k) (tab := tab) (e := e) (s := s) (g2 tg (f x) (f y))
      (g2_bits tg (f x) (f y) v htg) hc hb8 hbn (by omega) hZ hx hy hfx hfy hxn hyn hx6 hy6 hy7 hk (by omega)
    have hc1 : ECtx Z s1 v kr B tab e :=
      _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc (fun r hr => f1 r (by omega) (by omega) (by omega) (by omega)) (by rw [a1])
    have hok1 : ∀ g ∈ gl, GOk Z b f s1 g := by
      intro g hg
      obtain ⟨a, b', c, d, e', f', g', h', i, j, k', l, m, n, o⟩ := hok g (List.mem_cons_of_mem _ hg)
      exact ⟨a, b', c, d, e', f', g', h', i, j, k', by rw [f1 _ d f' g' h', l], by rw [f1 _ e' i j k', m], n, o⟩
    obtain ⟨s2, st2, o2, a2, k2, f2⟩ := gseq_spec hb8 hbn hZ f gl s1 (k + 1) hc1 k1 (by omega) hok1
    refine ⟨s2, (st1.seq st2).mono (by simp only [List.length_cons]; ring_nf; omega), ?_, by rw [a2, a1], ?_,
      fun r h0 h6 h7 h8 => by rw [f2 r h0 h6 h7 h8, f1 r h0 h6 h7 h8]⟩
    · rw [o2, o1, List.map_cons, _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_cons (gs := List.map _ gl), List.append_assoc]
    · rw [k2]; simp only [List.length_cons]; push_cast; ring

/-! ### The structural loop rule -/

theorem iter_struct {α : Type} (f : St → Cnt St) (c T : ℕ) (R : List α → St → Prop)
    (Q : List α → St → St → Prop) (hQ0 : ∀ s, R [] s → Q [] s s)
    (hstep : ∀ x l s, R (x :: l) s →
      ∃ s', (f s).val = s' ∧ (f s).cost ≤ T ∧ R l s' ∧ ∀ s'', Q l s' s'' → Q (x :: l) s s'') :
    ∀ l s, R l s → Q l s (iter f c l.length s).val ∧ (iter f c l.length s).cost ≤ l.length * (c + T)
  | [], s, h => ⟨by simpa [iter] using hQ0 s h, by simp [iter]⟩
  | x :: l, s, h => by
    obtain ⟨s', e1, e2, h1, h2⟩ := hstep x l s h
    obtain ⟨a1, a2⟩ := iter_struct f c T R Q hQ0 hstep l s' h1
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, iter_succ_val, e1]; exact h2 _ a1
    · rw [List.length_cons, iter_succ_cost, e1, Nat.succ_mul]; omega

/-- **The structural loop rule**: `rep` on a register holding `|l|` against a recursion over `l`. -/
theorem rep_struct {α : Type} {Z v r T : ℕ} {p : Prog} (R : List α → St → Prop) (Q : List α → St → St → Prop)
    (hQ0 : ∀ s, R [] s → Q [] s s)
    (hstep : ∀ x l s, R (x :: l) s → ∃ s', Step p s s' T ∧ R l s' ∧ ∀ s'', Q l s' s'' → Q (x :: l) s s'')
    (l : List α) (s : St) (hR : R l s) (hm : s.reg r = l.length) (hr : r < 2 ^ (Z + 1))
    (hmZ : l.length < 2 ^ Z) :
    ∃ s', Step (.rep (.reg r) p) s s' ((l.length + 1) * (T + U (Z + 1) v)) ∧ Q l s s' := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  have hmv : ((Arg.reg r).val s).toNat = l.length := by simp only [Arg.val, hm]; simp
  have hc := _root_.LinearQuerySynthesis.IBC.B1a.cost_reg (Y := Z + 1) (s := s) hr (by rw [hm]; simp; omega)
  have hcN : cN l.length 1 ≤ cB (Z + 1) := cN_le_cB (by omega) (by have := two_le_pow (Z := Z + 1) (by omega); omega)
  obtain ⟨a1, a2⟩ := iter_struct p.run (cN l.length 1) T R Q hQ0
    (fun x l s h => by
      obtain ⟨s', ⟨e1, e2⟩, h1, h2⟩ := hstep x l s h
      exact ⟨s', e1, e2, h1, h2⟩) l s hR
  refine ⟨_, ⟨rfl, ?_⟩, by rw [run_rep_val, hmv]; exact a1⟩
  rw [run_rep_cost, hmv]
  have hU : cB (Z + 1) + (2 * (Z + 1) + 1) ≤ U (Z + 1) v := by simp only [U]; omega
  have hB4 := cB_ge (Z + 1)
  have : l.length * (cN l.length 1 + T) ≤ l.length * (T + U (Z + 1) v) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, Nat.one_mul]
  omega

end B1b

end IBC

end LinearQuerySynthesis
