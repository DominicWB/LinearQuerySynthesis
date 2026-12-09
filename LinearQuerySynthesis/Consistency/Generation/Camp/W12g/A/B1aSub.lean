import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aAdd
--

set_option autoImplicit false

/-! Supporting definitions and lemmas (`Step.movI`, `Step.addR`, `addSum_getD`, `twin_subGC_core`, `twin_pre_mono`, `addSumP`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace B1a

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- `d := k0`. -/
theorem Step.movI {Z W d k0 : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hk : k0 < 2 ^ Z) :
    ∃ s', Step (.ins (.mov (.reg d) (.imm k0))) s s' (U (Z + 1) W) ∧ s'.reg d = (k0 : ℤ) ∧ s'.arr = s.arr ∧
      s'.out = s.out ∧ ∀ r, r ≠ d → s'.reg r = s.reg r := by
  have hP := pow_succ' Z
  have := Step.mov (W := W) (d := d) (x := .imm k0) (s := s) hd
    ((cost_imm (natAbs_lit k0 (by omega))).trans (by omega)) (natAbs_lit k0 (by omega))
  simp only [Arg.val] at this
  exact this.setR

/-- `d := reg x + reg y` on natural values. -/
theorem Step.addR {Z W d x y x0 y0 : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hxn : x < 2 ^ (Z + 1))
    (hyn : y < 2 ^ (Z + 1)) (hx : s.reg x = x0) (hy : s.reg y = y0) (hx0 : x0 < 2 ^ Z) (hy0 : y0 < 2 ^ Z) :
    ∃ s', Step (.ins (.op .add (.reg d) (.reg x) (.reg y))) s s' (U (Z + 1) W) ∧ s'.reg d = ((x0 + y0 : ℕ) : ℤ) ∧
      s'.arr = s.arr ∧ s'.out = s.out ∧ ∀ r, r ≠ d → s'.reg r = s.reg r := by
  have hP := pow_succ' Z
  have := Step.op (W := W) (d := d) .add (x := .reg x) (y := .reg y) (s := s) hd
    (cost_reg hxn (by rw [hx]; simp; omega)) (cost_reg hyn (by rw [hy]; simp; omega))
    (by simp only [Arg.val, hx]; simp; omega) (by simp only [Arg.val, hy]; simp; omega)
    (by simp only [Arg.val, hx, hy, Op.app]; omega)
  simp only [Arg.val, hx, hy, Op.app] at this
  push_cast
  exact this.setR

theorem addSum_getD : ∀ (k : ℕ) (as bs : List ℕ) (c j : ℕ), as.length = bs.length → j < as.length →
    (addSum k as bs c).getD j 0 = k + 1 + 5 * j
  | _, _ :: _, _ :: _, _, 0, _, _ => by simp [addSum]
  | k, _ :: as, _ :: bs, _, j + 1, h, hj => by
    simp only [addSum, List.getD_cons_succ]
    rw [addSum_getD (k + 5) as bs (k + 4) j (by simpa using h) (by simpa using hj)]
    ring
  | _, [], _, _, _, _, hj => by simp at hj
  | _, _ :: _, [], _, _, h, _ => by simp at h

/-! ### The subtractor -/

theorem twin_subGC_core : ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v k z1 oa ob : ℕ) (as bs : List ℕ), as.length = bs.length → b + a < 2 ^ Z →
      k + 6 * as.length + 1 < 2 ^ Z → z1 < 2 ^ Z → oa + as.length < 2 ^ Z → ob + bs.length < 2 ^ Z →
      (∀ x ∈ as, x < 2 ^ Z) → (∀ x ∈ bs, x < 2 ^ Z) →
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = z1 ∧ s.reg (b + 2) = as.length ∧
          s.reg (b + 3) = oa ∧ s.reg (b + 4) = ob ∧ Word s oa as ∧ Word s ob bs)
        (subGP b a) (subGC k as bs z1) id 0 (fun _ => [])
        (500 * ((subGC k as bs z1).val.length + as.length + 1) * (v + cB Z)) := by
  intro b a hb8 ha2 Z v k z1 oa ob as bs hl hba hk hz1 hoa hob has hbs e kr B tab s
    ⟨hctx, h0, h1, h2, h3, h4, hwa, hwb⟩
  obtain ⟨hZ4, hbn⟩ := fourZ hb8 ha2 hba
  have hP := pow_succ' Z
  have hnb : bs.length = as.length := hl.symm
  obtain ⟨s1, t1, v1, a1, o1, f1⟩ := Step.movI (Z := Z) (W := v) (d := b + 14) (k0 := 0) (s := s) (by omega)
    (by omega)
  obtain ⟨s2, t2, v2, a2, o2, f2⟩ := Step.movR (Z := Z) (W := v) (d := b + 15) (x := b) (s := s1) (by omega)
    (by omega) (by rw [f1 _ (by omega), h0]) (by omega)
  have h22 : s2.reg (b + 2) = as.length := by rw [f2 _ (by omega), f1 _ (by omega), h2]
  obtain ⟨⟨p1, p2, p3, p4, p5, p6⟩, pc⟩ := apW_spec (Z := Z) (W := v) (A := a) (p := b + 14) (x := b + 15)
    (n := b + 2) (d := 1) (p0 := 0) (x0 := k) (m := as.length) (s := s2) (by rw [f2 _ (by omega), v1]) v2 h22
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = ((apW a (b + 14) (b + 15) (b + 2) 1).run s2).val := ⟨_, rfl⟩
  rw [← hs3] at p1 p2 p3 p4 p5 p6
  have t3 : Step (apW a (b + 14) (b + 15) (b + 2) 1) s2 s3 _ := ⟨hs3.symm, pc⟩
  have c3 : ECtx Z s3 v kr B tab e := ECtx.frame hctx (fun r hr => by
    rw [p4 r (by omega) (by omega), f2 r (by omega), f1 r (by omega)]) (by rw [p5 0 (by omega), a2, a1])
  have h32 : s3.reg (b + 2) = as.length := by rw [p4 _ (by omega) (by omega), h22]
  obtain ⟨r1, r2, r3⟩ := rep_iter (Y := Z + 1) (p := notBody b) (by omega) (by omega) h32 (by omega)
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := iter_notB (cN as.length 1) hb8 hbn (by omega) bs s3 k ob c3
    (by rw [p4 _ (by omega) (by omega), f2 _ (by omega), f1 _ (by omega), h0])
    (by rw [p4 _ (by omega) (by omega), f2 _ (by omega), f1 _ (by omega), h4])
    (fun j hj => by rw [p5 1 (by omega), a2, a1]; exact hwb j hj) (by omega) (by omega) hbs
  rw [hnb] at i1 i2 i3 i4 i5 i6
  rw [← r1] at i1 i2 i3 i4 i5
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = ((Prog.rep (.reg (b + 2)) (notBody b)).run s3).val := ⟨_, rfl⟩
  rw [← hs4] at i1 i2 i3 i4 i5
  have t4 : Step (.rep (.reg (b + 2)) (notBody b)) s3 s4 _ := ⟨hs4.symm, r2⟩
  obtain ⟨s5, t5, v5, a5, o5, f5⟩ := Step.movI (Z := Z) (W := v) (d := b + 4) (k0 := 0) (s := s4) (by omega)
    (by omega)
  have q5 : ∀ r, r ≠ b → r ≠ b + 4 → r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → r ≠ b + 9 → r ≠ b + 14 →
      r ≠ b + 15 → s5.reg r = s.reg r := fun r e0 e4 e6 e7 e8 e9 e14 e15 => by
    rw [f5 r e4, i5 r e0 e4 e6 e7 e8 e9, p4 r e14 e15, f2 r e15, f1 r e14]
  have c5 : ECtx Z s5 v kr B tab e := ECtx.frame hctx (fun r hr => q5 r (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)) (by rw [a5, i2, p5 0 (by omega), a2, a1])
  have h52 : s5.reg (b + 2) = as.length := by
    rw [q5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2]
  obtain ⟨u1, u2, u3⟩ := rep_iter (Y := Z + 1) (p := addBody b a) (by omega) (by omega) h52 (by omega)
  have hrl : as.length = (List.range' k as.length).length := by simp
  obtain ⟨j1, j2, j3, j4, j5⟩ := iter_addB (Ab := a) (cN as.length 1) hb8 hbn (by omega) (by omega) as
    (List.range' k as.length) s5 (k + as.length) z1 oa 0 hrl c5 (by rw [f5 _ (by omega), i3])
    (by rw [q5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h1])
    (by rw [q5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h3])
    (by rw [v5])
    (fun j hj => by rw [a5, i2, p5 1 (by omega), a2, a1]; exact hwa j hj)
    (fun j hj => by
      simp only [List.length_range'] at hj
      rw [a5, i2, p6, ite_eq_left (by omega), getD_range' k _ j hj]; congr 1; omega)
    (by omega) hz1 (by omega) (by simp; omega) has
    (fun x hx => by simp only [List.mem_range'] at hx; omega)
  rw [← u1] at j1 j2 j3 j4
  have t6 : Step (.rep (.reg (b + 2)) (addBody b a)) s5 _ _ := ⟨rfl, u2⟩
  have st : Step (subGP b a) s _ _ := t1.seq (t2.seq (t3.seq (t4.seq (t5.seq t6))))
  have hlen : (subGC k as bs z1).val.length = 6 * as.length := by
    rw [subGC_val, subG_length _ _ _ _ hl, hnb]
  refine ⟨⟨?_, fun j hj => absurd hj (by simp), ?_, ⟨fun r hr => ?_, fun A hA hA1 => ?_, fun t _ => ?_⟩⟩, ?_⟩
  · rw [st.1, j1, o5, i1, p3, o2, o1, id, subGC_val, subG, hnb, tapeOf_append, List.append_assoc]
  · rw [st.1, j3, h0, id, hlen]; push_cast; ring
  · rw [st.1, j4 r hr, q5 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]
  · rw [st.1, j2, a5, i2, p5 A (by omega), a2, a1]
  · rw [st.1, j2, a5, i2, p5 1 (by omega), a2, a1]
  · have hU := U_le v (Z := Z) (by omega)
    have hcB := cB_succ_le (Z := Z) (by omega)
    have hz := Z_le_cB Z
    rw [hlen]
    have c := st.2
    set D := v + cB Z
    set n := as.length
    have m1 : n * (cB (Z + 1) + 3 * U (Z + 1) v) ≤ n * (19 * D) := Nat.mul_le_mul_left _ (by omega)
    have m2 : n * (cN n 1 + 11 * U (Z + 1) v) ≤ n * (59 * D) := Nat.mul_le_mul_left _ (by omega)
    have m3 : n * (cN n 1 + 80 * U (Z + 1) v) ≤ n * (404 * D) := Nat.mul_le_mul_left _ (by omega)
    have e1 : n * (19 * D) = 19 * (n * D) := by ring
    have e2 : n * (59 * D) = 59 * (n * D) := by ring
    have e3 : n * (404 * D) = 404 * (n * D) := by ring
    have e4 : 500 * (6 * n + n + 1) * D = 3500 * (n * D) + 500 * D := by ring
    show _ ≤ _ + 500 * (6 * n + n + 1) * D
    omega

/-! ### The sum wires and the difference wires -/

/-- A twin under a stronger precondition. -/
theorem twin_pre_mono {α : Type} {Z b a v : ℕ} {pre pre' : St → Prop} {P : Prog} {c : Cnt α}
    {gs : α → List Gt} {o : ℕ} {ws : α → List ℕ} {X : ℕ} (h : Twin Z b a v pre P c gs o ws X)
    (hp : ∀ s, pre' s → pre s) : Twin Z b a v pre' P c gs o ws X :=
  fun e kr B tab s hs => h e kr B tab s ⟨hs.1, hp s hs.2⟩

/-- **The sum wires** `k + 1 + 5 i`, written at register `b + 5`. -/
def addSumP (b : ℕ) : Prog :=
  .seq (.seq (.ins (.op .add (.reg (b + 15)) (.reg b) (.imm 1))) (.ins (.mov (.reg (b + 14)) (.reg (b + 5)))))
    (apW 1 (b + 14) (b + 15) (b + 2) 5)

/-- **The difference wires** `k + len + 1 + 5 i`, written at register `b + 5`. -/
def subOutP (b : ℕ) : Prog :=
  .seq (.seq (.ins (.op .add (.reg (b + 15)) (.reg b) (.reg (b + 2))))
      (.seq (.ins (.op .add (.reg (b + 15)) (.reg (b + 15)) (.imm 1))) (.ins (.mov (.reg (b + 14)) (.reg (b + 5))))))
    (apW 1 (b + 14) (b + 15) (b + 2) 5)

/-- The common end: a progression of step `5` from `x0` written at `o`. -/
theorem prog5_twin {Z b a v x0 o n : ℕ} {s s2 : St} {T : ℕ} {P : Prog} (ws : List ℕ) (hb8 : 8 ≤ b)
    (hbn : b + 16 < 2 ^ (Z + 1))
    (hst : Step P s s2 T) (hfr : ∀ r, r ≠ b + 14 → r ≠ b + 15 → s2.reg r = s.reg r) (ha : s2.arr = s.arr)
    (ho : s2.out = s.out) (h14 : s2.reg (b + 14) = o) (h15 : s2.reg (b + 15) = x0) (h2 : s2.reg (b + 2) = n)
    (hon : o + n < 2 ^ Z) (hx : x0 + 5 * n + 5 < 2 ^ (Z + 1)) (hwl : ws.length = n)
    (hw : ∀ j < n, ws.getD j 0 = x0 + 5 * j) :
    ((Prog.seq P (apW 1 (b + 14) (b + 15) (b + 2) 5)).run s).val.out = s.out ∧
      Word ((Prog.seq P (apW 1 (b + 14) (b + 15) (b + 2) 5)).run s).val o ws ∧
      ((Prog.seq P (apW 1 (b + 14) (b + 15) (b + 2) 5)).run s).val.reg b = s.reg b ∧
      Keeps b a o ws.length s ((Prog.seq P (apW 1 (b + 14) (b + 15) (b + 2) 5)).run s).val ∧
      ((Prog.seq P (apW 1 (b + 14) (b + 15) (b + 2) 5)).run s).cost ≤
        T + (2 * (Z + 1) + 2 + n * (cB (Z + 1) + 3 * U (Z + 1) v)) := by
  obtain ⟨⟨p1, p2, p3, p4, p5, p6⟩, pc⟩ := apW_spec (Z := Z) (W := v) (A := 1) (p := b + 14) (x := b + 15)
    (n := b + 2) (d := 5) (p0 := o) (x0 := x0) (m := n) (s := s2) h14 h15 h2 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have st := hst.seq (⟨rfl, pc⟩ : Step (apW 1 (b + 14) (b + 15) (b + 2) 5) s2 _ _)
  refine ⟨by rw [st.1, p3, ho], fun j hj => ?_, ?_, ⟨fun r hr => ?_, fun A _ hA1 => ?_, fun t ht => ?_⟩,
    st.2⟩
  · rw [hwl] at hj
    rw [st.1, p6, ite_eq_left (by omega), hw j hj, Nat.add_sub_cancel_left]
  · rw [st.1, p4 _ (by omega) (by omega), hfr _ (by omega) (by omega)]
  · rw [st.1, p4 _ (by omega) (by omega), hfr _ (by omega) (by omega)]
  · rw [st.1, p5 A hA1, ha]
  · rw [hwl] at ht
    rw [st.1, p6, ite_eq_right (by omega), ha]

/-- **Core addition-sum twin (`twin_addSumC_core`)**: because the sum wires depend only on `k`, `as.length`,
and `o`, no hypotheses on `c`, `oa`, `ob`, or word entries are needed, `o + as.length < 2 ^ Z` suffices,
and the constant is `500`. -/
theorem twin_addSumC_core : ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v k c o : ℕ) (as bs : List ℕ), as.length = bs.length → b + a < 2 ^ Z →
      k + 5 * as.length < 2 ^ Z → o + as.length < 2 ^ Z →
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 2) = as.length ∧ s.reg (b + 5) = o)
        (addSumP b) (addSumC k as bs c) (fun _ => []) o id
        (500 * (as.length + 1) * (v + cB Z)) := by
  intro b a hb8 ha2 Z v k c o as bs hl hba hk hon e kr B tab s ⟨_, h0, h2, h5⟩
  obtain ⟨hZ4, hbn⟩ := fourZ hb8 ha2 hba
  have hP := pow_succ' Z
  obtain ⟨s1, t1, v1, a1, o1, f1⟩ := Step.addI (Z := Z) (W := v) (d := b + 15) (x := b) (k := 1) (s := s) (by omega)
    (by omega) h0 (by omega)
  obtain ⟨s2, t2, v2, a2, o2, f2⟩ := Step.movR (Z := Z) (W := v) (d := b + 14) (x := b + 5) (s := s1) (by omega)
    (by omega) (by rw [f1 _ (by omega), h5]) (by omega)
  obtain ⟨q1, q2, q3, q4, q5⟩ := prog5_twin (Z := Z) (a := a) (v := v) (x0 := k + 1) (o := o) (n := as.length)
    (s := s) (s2 := s2) (P := .seq (.ins (.op .add (.reg (b + 15)) (.reg b) (.imm 1)))
      (.ins (.mov (.reg (b + 14)) (.reg (b + 5))))) (addSum k as bs c) hb8 hbn (t1.seq t2)
    (fun r e14 e15 => by rw [f2 r e14, f1 r e15]) (by rw [a2, a1]) (by rw [o2, o1]) v2
    (by rw [f2 _ (by omega), v1]) (by rw [f2 _ (by omega), f1 _ (by omega), h2]) hon (by omega)
    (addSum_length _ _ _ _ hl) (fun j hj => by rw [addSum_getD _ _ _ _ _ hl hj])
  refine ⟨⟨by rw [addSumP, q1, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil, List.append_nil], by rw [addSumP, id, addSumC_val]; exact q2,
    by rw [addSumP, q3]; simp, by rw [addSumP, id, addSumC_val]; exact q4⟩, ?_⟩
  have hU := U_le v (Z := Z) (by omega)
  have hcB := cB_succ_le (Z := Z) (by omega)
  have hz := Z_le_cB Z
  set D := v + cB Z
  set n := as.length
  have m1 : n * (cB (Z + 1) + 3 * U (Z + 1) v) ≤ n * (19 * D) := Nat.mul_le_mul_left _ (by omega)
  have e1 : n * (19 * D) = 19 * (n * D) := by ring
  have e4 : 500 * (n + 1) * D = 500 * (n * D) + 500 * D := by ring
  rw [addSumP]
  show _ ≤ _ + 500 * (n + 1) * D
  omega

/-- **Core subtraction-output twin (`twin_subOutC_core`)**: as for `twin_addSumC_core`, without hypotheses on
`z1`, `oa`, `ob`, or word entries, with `o + as.length < 2 ^ Z` and constant `500`. -/
theorem twin_subOutC_core : ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v k z1 o : ℕ) (as bs : List ℕ), as.length = bs.length → b + a < 2 ^ Z →
      k + 6 * as.length + 1 < 2 ^ Z → o + as.length < 2 ^ Z →
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 2) = as.length ∧ s.reg (b + 5) = o)
        (subOutP b) (subOutC k as bs z1) (fun _ => []) o id
        (500 * (as.length + 1) * (v + cB Z)) := by
  intro b a hb8 ha2 Z v k z1 o as bs hl hba hk hon e kr B tab s ⟨_, h0, h2, h5⟩
  obtain ⟨hZ4, hbn⟩ := fourZ hb8 ha2 hba
  have hP := pow_succ' Z
  obtain ⟨s1, t1, v1, a1, o1, f1⟩ := Step.addR (Z := Z) (W := v) (d := b + 15) (x := b) (y := b + 2) (s := s)
    (by omega) (by omega) (by omega) h0 h2 (by omega) (by omega)
  obtain ⟨s2, t2, v2, a2, o2, f2⟩ := Step.addI (Z := Z) (W := v) (d := b + 15) (x := b + 15) (k := 1) (s := s1)
    (by omega) (by omega) v1 (by omega)
  obtain ⟨s3, t3, v3, a3, o3, f3⟩ := Step.movR (Z := Z) (W := v) (d := b + 14) (x := b + 5) (s := s2) (by omega)
    (by omega) (by rw [f2 _ (by omega), f1 _ (by omega), h5]) (by omega)
  have hrl : as.length = (List.range' k bs.length).length := by simp [hl]
  obtain ⟨q1, q2, q3, q4, q5⟩ := prog5_twin (Z := Z) (a := a) (v := v) (x0 := k + as.length + 1) (o := o)
    (n := as.length) (s := s) (s2 := s3) (P := .seq (.ins (.op .add (.reg (b + 15)) (.reg b) (.reg (b + 2))))
      (.seq (.ins (.op .add (.reg (b + 15)) (.reg (b + 15)) (.imm 1))) (.ins (.mov (.reg (b + 14)) (.reg (b + 5))))))
    (subOut k as bs z1) hb8 hbn (t1.seq (t2.seq t3))
    (fun r e14 e15 => by rw [f3 r e14, f2 r e15, f1 r e15]) (by rw [a3, a2, a1]) (by rw [o3, o2, o1]) v3
    (by rw [f3 _ (by omega), v2]) (by rw [f3 _ (by omega), f2 _ (by omega), f1 _ (by omega), h2]) hon (by omega)
    (by rw [subOut, addSum_length _ _ _ _ hrl])
    (fun j hj => by rw [subOut, addSum_getD _ _ _ _ _ hrl hj, ← hl])
  refine ⟨⟨by rw [subOutP, q1, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil, List.append_nil], by rw [subOutP, id, subOutC_val]; exact q2,
    by rw [subOutP, q3]; simp, by rw [subOutP, id, subOutC_val]; exact q4⟩, ?_⟩
  have hU := U_le v (Z := Z) (by omega)
  have hcB := cB_succ_le (Z := Z) (by omega)
  have hz := Z_le_cB Z
  set D := v + cB Z
  set n := as.length
  have m1 : n * (cB (Z + 1) + 3 * U (Z + 1) v) ≤ n * (19 * D) := Nat.mul_le_mul_left _ (by omega)
  have e1 : n * (19 * D) = 19 * (n * D) := by ring
  have e4 : 500 * (n + 1) * D = 500 * (n * D) + 500 * D := by ring
  rw [subOutP]
  show _ ≤ _ + 500 * (n + 1) * D
  omega

end B1a

end IBC

end LinearQuerySynthesis
