import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aLoop
--

set_option autoImplicit false

/-!
* `addBody b Ab`: one position of `SLC.addW` (`fullAdd`): the wire `a` from array `1` at register `b + 3`, the
  wire `b` from array `Ab` at register `b + 4`, the first free wire `k` in register `b` (the gate counter), the
  carry in register `b + 1`; five gates; `addBody_spec`, `iter_addB` (the whole word, by induction).
* `notBody b`: one `not` gate on the wire in array `1` at register `b + 4`; `iter_notB`.
* `addWP b`, `subGP b a`: the machine twins of `Gen.addWC` and `Gen.subGC` (the subtractor writes the wires
  `k, …, k + len - 1` into the scratch array `a` and reuses the adder with `Ab = a`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace B1a

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- One position of the ripple-carry adder. -/
def addBody (b Ab : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 9)) (.idx 1 (b + 3))))
  (.seq (.ins (.mov (.reg (b + 10)) (.idx Ab (b + 4))))
  (.seq (.ins (.mov (.reg (b + 11)) (.reg b)))
  (.seq (gate2M b 4 (b + 9) (b + 10))
  (.seq (gate2M b 4 (b + 11) (b + 1))
  (.seq (gate2M b 3 (b + 9) (b + 10))
  (.seq (gate2M b 3 (b + 11) (b + 1))
  (.seq (.ins (.op .add (.reg (b + 12)) (.reg (b + 11)) (.imm 2)))
  (.seq (.ins (.op .add (.reg (b + 13)) (.reg (b + 11)) (.imm 3)))
  (.seq (gate2M b 4 (b + 12) (b + 13))
  (.seq (.ins (.op .add (.reg (b + 1)) (.reg (b + 11)) (.imm 4)))
  (.seq (.ins (.op .add (.reg (b + 3)) (.reg (b + 3)) (.imm 1)))
        (.ins (.op .add (.reg (b + 4)) (.reg (b + 4)) (.imm 1))))))))))))))

theorem fullAdd_split (k a b c : ℕ) :
    fullAdd k a b c = [.xor a b] ++ ([.xor k c] ++ ([.and a b] ++ ([.and k c] ++ [.xor (k + 2) (k + 3)]))) := rfl

theorem addBody_spec {Z b Ab v kr B k c pa pb a bw : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St}
    (hc : ECtx Z s v kr B tab e) (hb8 : 8 ≤ b) (hbn : b + 16 < 2 ^ (Z + 1)) (hZ : 3 ≤ Z) (hAb : Ab < 2 ^ (Z + 1))
    (h0 : s.reg b = k) (h1 : s.reg (b + 1) = c) (h3 : s.reg (b + 3) = pa) (h4 : s.reg (b + 4) = pb)
    (ha : s.arr 1 pa = a) (hbw : s.arr Ab pb = bw) (hk : k + 5 < 2 ^ Z) (hcZ : c < 2 ^ Z) (haZ : a < 2 ^ Z)
    (hbZ : bw < 2 ^ Z) (hpa : pa + 1 < 2 ^ Z) (hpb : pb + 1 < 2 ^ Z) :
    ∃ s', Step (addBody b Ab) s s' (80 * U (Z + 1) v) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (fullAdd k a bw c) ∧ s'.arr = s.arr ∧ s'.reg b = (k + 5 : ℕ) ∧
      s'.reg (b + 1) = (k + 4 : ℕ) ∧ s'.reg (b + 3) = (pa + 1 : ℕ) ∧ s'.reg (b + 4) = (pb + 1 : ℕ) ∧
      ∀ r < b, s'.reg r = s.reg r := by
  have hP := pow_succ' Z
  obtain ⟨s1, t1, v1, a1, o1, f1⟩ := Step.load (Z := Z) (W := v) (d := b + 9) (A := 1) (p := b + 3) (s := s) (by omega)
    (by omega) (by omega) h3 (by omega) ha haZ
  obtain ⟨s2, t2, v2, a2, o2, f2⟩ := Step.load (Z := Z) (W := v) (d := b + 10) (A := Ab) (p := b + 4) (s := s1) (by omega)
    hAb (by omega) (by rw [f1 _ (by omega)]; exact h4) (by omega) (by rw [a1]; exact hbw) hbZ
  obtain ⟨s3, t3, v3, a3, o3, f3⟩ := Step.movR (Z := Z) (W := v) (d := b + 11) (x := b) (s := s2) (by omega) (by omega)
    (by rw [f2 _ (by omega), f1 _ (by omega)]; exact h0) (by omega)
  have c3 : ECtx Z s3 v kr B tab e := ECtx.frame hc (fun r hr => by
    rw [f3 r (by omega), f2 r (by omega), f1 r (by omega)]) (by rw [a3, a2, a1])
  obtain ⟨s4, t4, o4, a4, g4, f4⟩ := gate2M_spec (Z := Z) (b := b) (tg := 4) (x := b + 9) (y := b + 10) (k := k)
    (tx := a) (ty := bw) (s := s3) (.xor a bw) (fun _ => rfl) c3 hb8 hbn (by norm_num) hZ
    (by rw [f3 _ (by omega), f2 _ (by omega), v1]) (by rw [f3 _ (by omega), v2]) haZ hbZ (by omega) (by omega)
    (by omega) (by omega) (by omega) (by rw [f3 _ (by omega), f2 _ (by omega), f1 _ (by omega), h0]) (by omega)
  have c4 : ECtx Z s4 v kr B tab e := ECtx.frame c3 (fun r hr => f4 r (by omega) (by omega) (by omega) (by omega))
    (by rw [a4])
  obtain ⟨s5, t5, o5, a5, g5, f5⟩ := gate2M_spec (Z := Z) (b := b) (tg := 4) (x := b + 11) (y := b + 1)
    (k := k + 1) (tx := k) (ty := c) (s := s4) (.xor k c) (fun _ => rfl) c4 hb8 hbn (by norm_num) hZ
    (by rw [f4 _ (by omega) (by omega) (by omega) (by omega), v3])
    (by rw [f4 _ (by omega) (by omega) (by omega) (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega), h1])
    (by omega) hcZ (by omega) (by omega) (by omega) (by omega) (by omega) g4 (by omega)
  have c5 : ECtx Z s5 v kr B tab e := ECtx.frame c4 (fun r hr => f5 r (by omega) (by omega) (by omega) (by omega))
    (by rw [a5])
  have k5 : ∀ r, r ≠ b → r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → s5.reg r = s3.reg r := fun r h1 h2 h3 h4 => by
    rw [f5 r h1 h2 h3 h4, f4 r h1 h2 h3 h4]
  obtain ⟨s6, t6, o6, a6, g6, f6⟩ := gate2M_spec (Z := Z) (b := b) (tg := 3) (x := b + 9) (y := b + 10)
    (k := k + 1 + 1) (tx := a) (ty := bw) (s := s5) (.and a bw) (fun _ => rfl) c5 hb8 hbn (by norm_num) hZ
    (by rw [k5 _ (by omega) (by omega) (by omega) (by omega), f3 _ (by omega), f2 _ (by omega), v1])
    (by rw [k5 _ (by omega) (by omega) (by omega) (by omega), f3 _ (by omega), v2]) haZ hbZ (by omega) (by omega)
    (by omega) (by omega) (by omega) g5 (by omega)
  have c6 : ECtx Z s6 v kr B tab e := ECtx.frame c5 (fun r hr => f6 r (by omega) (by omega) (by omega) (by omega))
    (by rw [a6])
  have k6 : ∀ r, r ≠ b → r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → s6.reg r = s3.reg r := fun r h1 h2 h3 h4 => by
    rw [f6 r h1 h2 h3 h4, k5 r h1 h2 h3 h4]
  obtain ⟨s7, t7, o7, a7, g7, f7⟩ := gate2M_spec (Z := Z) (b := b) (tg := 3) (x := b + 11) (y := b + 1)
    (k := k + 1 + 1 + 1) (tx := k) (ty := c) (s := s6) (.and k c) (fun _ => rfl) c6 hb8 hbn (by norm_num) hZ
    (by rw [k6 _ (by omega) (by omega) (by omega) (by omega), v3])
    (by rw [k6 _ (by omega) (by omega) (by omega) (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega), h1])
    (by omega) hcZ (by omega) (by omega) (by omega) (by omega) (by omega) g6 (by omega)
  have k7 : ∀ r, r ≠ b → r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → s7.reg r = s3.reg r := fun r h1 h2 h3 h4 => by
    rw [f7 r h1 h2 h3 h4, k6 r h1 h2 h3 h4]
  obtain ⟨s8, t8, v8, a8, o8, f8⟩ := Step.addI (Z := Z) (W := v) (d := b + 12) (x := b + 11) (k := 2) (s := s7) (by omega)
    (by omega) (by rw [k7 _ (by omega) (by omega) (by omega) (by omega), v3]) (by omega)
  obtain ⟨s9, t9, v9, a9, o9, f9⟩ := Step.addI (Z := Z) (W := v) (d := b + 13) (x := b + 11) (k := 3) (s := s8) (by omega)
    (by omega) (by rw [f8 _ (by omega), k7 _ (by omega) (by omega) (by omega) (by omega), v3]) (by omega)
  have c9 : ECtx Z s9 v kr B tab e := ECtx.frame c6 (fun r hr => by
    rw [f9 r (by omega), f8 r (by omega), f7 r (by omega) (by omega) (by omega) (by omega)]) (by rw [a9, a8, a7])
  obtain ⟨s10, t10, o10, a10, g10, f10⟩ := gate2M_spec (Z := Z) (b := b) (tg := 4) (x := b + 12) (y := b + 13)
    (k := k + 1 + 1 + 1 + 1) (tx := k + 2) (ty := k + 3) (s := s9) (.xor (k + 2) (k + 3)) (fun _ => rfl) c9 hb8 hbn
    (by norm_num) hZ (by rw [f9 _ (by omega), v8]) v9 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [f9 _ (by omega), f8 _ (by omega), g7]) (by omega)
  have k10 : s10.reg (b + 11) = (k : ℤ) := by
    rw [f10 _ (by omega) (by omega) (by omega) (by omega), f9 _ (by omega), f8 _ (by omega),
      k7 _ (by omega) (by omega) (by omega) (by omega), v3]
  obtain ⟨s11, t11, v11, a11, o11, f11⟩ := Step.addI (Z := Z) (W := v) (d := b + 1) (x := b + 11) (k := 4) (s := s10)
    (by omega) (by omega) k10 (by omega)
  have q11 : s11.reg (b + 3) = (pa : ℤ) := by
    rw [f11 _ (by omega), f10 _ (by omega) (by omega) (by omega) (by omega), f9 _ (by omega), f8 _ (by omega),
      k7 _ (by omega) (by omega) (by omega) (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega), h3]
  obtain ⟨s12, t12, v12, a12, o12, f12⟩ := Step.addI (Z := Z) (W := v) (d := b + 3) (x := b + 3) (k := 1) (s := s11)
    (by omega) (by omega) q11 (by omega)
  have q12 : s12.reg (b + 4) = (pb : ℤ) := by
    rw [f12 _ (by omega), f11 _ (by omega), f10 _ (by omega) (by omega) (by omega) (by omega), f9 _ (by omega),
      f8 _ (by omega), k7 _ (by omega) (by omega) (by omega) (by omega), f3 _ (by omega), f2 _ (by omega),
      f1 _ (by omega), h4]
  obtain ⟨s13, t13, v13, a13, o13, f13⟩ := Step.addI (Z := Z) (W := v) (d := b + 4) (x := b + 4) (k := 1) (s := s12)
    (by omega) (by omega) q12 (by omega)
  have st : Step (addBody b Ab) s s13 _ :=
    t1.seq (t2.seq (t3.seq (t4.seq (t5.seq (t6.seq (t7.seq (t8.seq (t9.seq (t10.seq (t11.seq (t12.seq t13)))))))))))
  refine ⟨s13, st.mono (by omega), ?_, ?_, ?_, ?_, ?_, v13, fun r hr => ?_⟩
  · rw [o13, o12, o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1, fullAdd_split, tapeOf_append, tapeOf_append,
      tapeOf_append, tapeOf_append]
    simp only [List.append_assoc]
  · rw [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
  · rw [f13 _ (by omega), f12 _ (by omega), f11 _ (by omega), g10]
  · rw [f13 _ (by omega), f12 _ (by omega), v11]
  · rw [f13 _ (by omega), v12]
  · rw [f13 r (by omega), f12 r (by omega), f11 r (by omega), f10 r (by omega) (by omega) (by omega) (by omega),
      f9 r (by omega), f8 r (by omega), k7 r (by omega) (by omega) (by omega) (by omega), f3 r (by omega),
      f2 r (by omega), f1 r (by omega)]

/-- **The adder loop**: the whole word, by induction on the two words. -/
theorem iter_addB {Z b Ab v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} (cst : ℕ) (hb8 : 8 ≤ b) (hbn : b + 16 < 2 ^ (Z + 1))
    (hZ : 3 ≤ Z) (hAb : Ab < 2 ^ (Z + 1)) :
    ∀ (as bs : List ℕ) (s : St) (k c pa pb : ℕ), as.length = bs.length → ECtx Z s v kr B tab e →
      s.reg b = k → s.reg (b + 1) = c → s.reg (b + 3) = pa → s.reg (b + 4) = pb →
      (∀ j < as.length, s.arr 1 (pa + j) = ((as.getD j 0 : ℕ) : ℤ)) →
      (∀ j < bs.length, s.arr Ab (pb + j) = ((bs.getD j 0 : ℕ) : ℤ)) →
      k + 5 * as.length < 2 ^ Z → c < 2 ^ Z → pa + as.length < 2 ^ Z → pb + bs.length < 2 ^ Z →
      (∀ x ∈ as, x < 2 ^ Z) → (∀ x ∈ bs, x < 2 ^ Z) →
      (iter (addBody b Ab).run cst as.length s).val.out = s.out ++ tapeOf e v kr B tab (addW k as bs c) ∧
      (iter (addBody b Ab).run cst as.length s).val.arr = s.arr ∧
      (iter (addBody b Ab).run cst as.length s).val.reg b = ((k + 5 * as.length : ℕ) : ℤ) ∧
      (∀ r < b, (iter (addBody b Ab).run cst as.length s).val.reg r = s.reg r) ∧
      (iter (addBody b Ab).run cst as.length s).cost ≤ as.length * (cst + 80 * U (Z + 1) v)
  | [], [], s, k, _, _, _, _, _, h0, _, _, _, _, _, _, _, _, _, _, _ => by
    refine ⟨by simp [iter, addW, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil], by simp [iter], by simp [iter, h0], fun r _ => by simp [iter],
      by simp [iter]⟩
  | [], _ :: _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at h
  | a :: as, bw :: bs, s, k, c, pa, pb, hl, hc, h0, h1, h3, h4, hwa, hwb, hk, hcZ, hpa, hpb, has, hbs => by
    have hl' : as.length = bs.length := by simpa using hl
    simp only [List.length_cons] at hk hpa hpb
    have ha0 : s.arr 1 pa = a := by simpa using hwa 0 (by simp)
    have hb0 : s.arr Ab pb = bw := by simpa using hwb 0 (by simp)
    obtain ⟨s', st, o', a', g', c', p3', p4', fr'⟩ := addBody_spec (v := v) (kr := kr) (B := B) (tab := tab) (e := e)
      hc hb8 hbn hZ hAb h0 h1 h3 h4 ha0 hb0 (by omega) hcZ (has a (by simp)) (hbs bw (by simp)) (by omega)
      (by omega)
    have hc' : ECtx Z s' v kr B tab e := ECtx.frame hc (fun r hr => fr' r (by omega)) (by rw [a'])
    obtain ⟨i1, i2, i3, i4, i5⟩ := iter_addB cst hb8 hbn hZ hAb as bs s' (k + 5) (k + 4) (pa + 1) (pb + 1) hl' hc'
      g' c' p3' p4'
      (fun j hj => by rw [a', show pa + 1 + j = pa + (j + 1) by omega, hwa (j + 1) (by simp; omega)]; simp)
      (fun j hj => by rw [a', show pb + 1 + j = pb + (j + 1) by omega, hwb (j + 1) (by simp; omega)]; simp)
      (by omega) (by omega) (by omega) (by omega) (fun x hx => has x (by simp [hx])) (fun x hx => hbs x (by simp [hx]))
    refine ⟨?_, ?_, ?_, fun r hr => ?_, ?_⟩
    · rw [List.length_cons, iter_succ_val, st.1, i1, o', addW, tapeOf_append, List.append_assoc]
    · rw [List.length_cons, iter_succ_val, st.1, i2, a']
    · rw [List.length_cons, iter_succ_val, st.1, i3]; congr 1; omega
    · rw [List.length_cons, iter_succ_val, st.1, i4 r hr, fr' r hr]
    · rw [List.length_cons, iter_succ_cost, Nat.succ_mul, st.1]
      have := st.2
      omega

/-- A loop on a register count, as `iter`. -/
theorem rep_iter {Y r m : ℕ} {p : Prog} {s : St} (hY : 1 ≤ Y) (hr : r < 2 ^ Y) (hm : s.reg r = m)
    (hmY : m < 2 ^ Y) :
    ((Prog.rep (.reg r) p).run s).val = (iter p.run (cN m 1) m s).val ∧
      ((Prog.rep (.reg r) p).run s).cost ≤ 2 * Y + 2 + (iter p.run (cN m 1) m s).cost ∧ cN m 1 ≤ cB Y := by
  have hmv : ((Arg.reg r).val s).toNat = m := by simp only [Arg.val, hm]; simp
  have hc := cost_reg (s := s) hr (by rw [hm]; simp; omega)
  have h1 : (1 : ℕ) < 2 ^ Y :=
    calc (1 : ℕ) < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) hY
  refine ⟨by rw [run_rep_val, hmv], by rw [run_rep_cost, hmv]; omega, cN_le_cB hmY h1⟩

theorem fourZ {Z b a : ℕ} (hb : 8 ≤ b) (ha : 2 ≤ a) (h : b + a < 2 ^ Z) : 4 ≤ Z ∧ b + 16 < 2 ^ (Z + 1) := by
  have h4 : 4 ≤ Z := by
    by_contra hz
    have : 2 ^ Z ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have : 2 ^ 4 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) h4
  have hP := pow_succ' Z
  exact ⟨h4, by omega⟩

/-- **The adder program.** -/
def addWP (b : ℕ) : Prog := .rep (.reg (b + 2)) (addBody b 1)

theorem twin_addWC_core : ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v k c oa ob : ℕ) (as bs : List ℕ), as.length = bs.length → b + a < 2 ^ Z →
      k + 5 * as.length < 2 ^ Z → c < 2 ^ Z → oa + as.length < 2 ^ Z → ob + bs.length < 2 ^ Z →
      (∀ x ∈ as, x < 2 ^ Z) → (∀ x ∈ bs, x < 2 ^ Z) →
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = c ∧ s.reg (b + 2) = as.length ∧
          s.reg (b + 3) = oa ∧ s.reg (b + 4) = ob ∧ Word s oa as ∧ Word s ob bs)
        (addWP b) (addWC k as bs c) id 0 (fun _ => [])
        (500 * ((addWC k as bs c).val.length + as.length + 1) * (v + cB Z)) := by
  intro b a hb8 ha2 Z v k c oa ob as bs hl hba hk hc hoa hob has hbs e kr B tab s ⟨hctx, h0, h1, h2, h3, h4, hwa, hwb⟩
  obtain ⟨hZ4, hbn⟩ := fourZ hb8 ha2 hba
  have hP := pow_succ' Z
  obtain ⟨r1, r2, r3⟩ := rep_iter (Y := Z + 1) (p := addBody b 1) (by omega) (by omega) h2 (by omega)
  obtain ⟨i1, i2, i3, i4, i5⟩ := iter_addB (cN as.length 1) hb8 hbn (by omega) (by omega) as bs s k c oa ob hl hctx
    h0 h1 h3 h4 hwa hwb hk hc hoa hob has hbs
  have hv := (hctx.2.2.2.2.2.1)
  refine ⟨⟨?_, fun j hj => absurd hj (by simp), ?_, ⟨fun r hr => ?_, fun A _ _ => ?_, fun t _ => ?_⟩⟩, ?_⟩
  · rw [addWP, r1, i1, id, addWC_val]
  · rw [addWP, r1, i3, h0, id, addWC_val, addW_length _ _ _ _ hl]; push_cast; ring
  · rw [addWP, r1, i4 r hr]
  · rw [addWP, r1, i2]
  · rw [addWP, r1, i2]
  · have hU := U_le v (Z := Z) (by omega)
    have hcB := cB_succ_le (Z := Z) (by omega)
    have hz := Z_le_cB Z
    have hlen : (addWC k as bs c).val.length = 5 * as.length := by rw [addWC_val, addW_length _ _ _ _ hl]
    rw [hlen]
    set D := v + cB Z
    set n := as.length
    have m1 : n * (cN n 1 + 80 * U (Z + 1) v) ≤ n * (405 * D) := Nat.mul_le_mul_left _ (by omega)
    have e1 : n * (405 * D) = 405 * (n * D) := by ring
    have e2 : 500 * (5 * n + n + 1) * D = 3000 * (n * D) + 500 * D := by ring
    rw [addWP]
    show _ ≤ _ + 500 * (5 * n + n + 1) * D
    omega

/-! ### The subtractor -/

/-- One `not` gate on the wire in array `1` at register `b + 4`. -/
def notBody (b : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 9)) (.idx 1 (b + 4))))
    (.seq (gate1M b (b + 9)) (.ins (.op .add (.reg (b + 4)) (.reg (b + 4)) (.imm 1))))

theorem iter_notB {Z b v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} (cst : ℕ) (hb8 : 8 ≤ b) (hbn : b + 16 < 2 ^ (Z + 1))
    (hZ : 3 ≤ Z) :
    ∀ (bs : List ℕ) (s : St) (k pb : ℕ), ECtx Z s v kr B tab e → s.reg b = k → s.reg (b + 4) = pb →
      (∀ j < bs.length, s.arr 1 (pb + j) = ((bs.getD j 0 : ℕ) : ℤ)) →
      k + bs.length < 2 ^ Z → pb + bs.length < 2 ^ Z → (∀ x ∈ bs, x < 2 ^ Z) →
      (iter (notBody b).run cst bs.length s).val.out = s.out ++ tapeOf e v kr B tab (notW k bs) ∧
      (iter (notBody b).run cst bs.length s).val.arr = s.arr ∧
      (iter (notBody b).run cst bs.length s).val.reg b = ((k + bs.length : ℕ) : ℤ) ∧
      (iter (notBody b).run cst bs.length s).val.reg (b + 4) = ((pb + bs.length : ℕ) : ℤ) ∧
      (∀ r, r ≠ b → r ≠ b + 4 → r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → r ≠ b + 9 →
        (iter (notBody b).run cst bs.length s).val.reg r = s.reg r) ∧
      (iter (notBody b).run cst bs.length s).cost ≤ bs.length * (cst + 11 * U (Z + 1) v)
  | [], s, k, pb, _, h0, h4, _, _, _, _ => by
    refine ⟨by simp [iter, notW, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil], by simp [iter], by simp [iter, h0], by simp [iter, h4],
      fun r _ _ _ _ _ _ => by simp [iter], by simp [iter]⟩
  | x :: bs, s, k, pb, hc, h0, h4, hw, hk, hpb, hbs => by
    have hP := pow_succ' Z
    simp only [List.length_cons] at hk hpb
    have hx0 : s.arr 1 pb = x := by simpa using hw 0 (by simp)
    have hxZ := hbs x (by simp)
    obtain ⟨s1, t1, v1, a1, o1, f1⟩ := Step.load (Z := Z) (W := v) (d := b + 9) (A := 1) (p := b + 4) (s := s) (by omega)
      (by omega) (by omega) h4 (by omega) hx0 hxZ
    have c1 : ECtx Z s1 v kr B tab e := ECtx.frame hc (fun r hr => f1 r (by omega)) (by rw [a1])
    obtain ⟨s2, t2, o2, a2, g2, f2⟩ := gate1M_spec (b := b) (x := b + 9) (k := k) (tx := x) c1 hb8 hbn hZ v1 hxZ
      (by omega) (by omega) (by rw [f1 _ (by omega), h0]) (by omega)
    obtain ⟨s3, t3, v3, a3, o3, f3⟩ := Step.addI (Z := Z) (W := v) (d := b + 4) (x := b + 4) (k := 1) (s := s2) (by omega)
      (by omega) (by rw [f2 _ (by omega) (by omega) (by omega) (by omega), f1 _ (by omega), h4]) (by omega)
    have st : Step (notBody b) s s3 _ := t1.seq (t2.seq t3)
    have c3 : ECtx Z s3 v kr B tab e := ECtx.frame c1 (fun r hr => by
      rw [f3 r (by omega), f2 r (by omega) (by omega) (by omega) (by omega)]) (by rw [a3, a2])
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := iter_notB cst hb8 hbn hZ bs s3 (k + 1) (pb + 1) c3
      (by rw [f3 _ (by omega), g2]) v3
      (fun j hj => by rw [a3, a2, a1, show pb + 1 + j = pb + (j + 1) by omega, hw (j + 1) (by simp; omega)]; simp)
      (by omega) (by omega) (fun y hy => hbs y (by simp [hy]))
    refine ⟨?_, ?_, ?_, ?_, fun r h1 h2 h3 h4 h5 h6 => ?_, ?_⟩
    · rw [List.length_cons, iter_succ_val, st.1, i1, o3, o2, o1, notW, tapeOf_cons e v kr B tab (Gt.not x) (notW (k + 1) bs), List.append_assoc]
    · rw [List.length_cons, iter_succ_val, st.1, i2, a3, a2, a1]
    · rw [List.length_cons, iter_succ_val, st.1, i3]; congr 1; omega
    · rw [List.length_cons, iter_succ_val, st.1, i4]; congr 1; omega
    · rw [List.length_cons, iter_succ_val, st.1, i5 r h1 h2 h3 h4 h5 h6, f3 r h2, f2 r h1 h3 h4 h5, f1 r h6]
    · rw [List.length_cons, iter_succ_cost, Nat.succ_mul, st.1]
      have := st.2
      omega

/-- **The subtractor program**: the wires `k + i` into array `a`, the `not` gates, the adder. -/
def subGP (b a : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 14)) (.imm 0)))
  (.seq (.ins (.mov (.reg (b + 15)) (.reg b)))
  (.seq (apW a (b + 14) (b + 15) (b + 2) 1)
  (.seq (.rep (.reg (b + 2)) (notBody b))
  (.seq (.ins (.mov (.reg (b + 4)) (.imm 0)))
        (.rep (.reg (b + 2)) (addBody b a))))))

theorem getD_range' (k n j : ℕ) (h : j < n) : (List.range' k n).getD j 0 = k + j := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_range']; ring

end B1a

end IBC

end LinearQuerySynthesis
