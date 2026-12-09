import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.Div
import LinearQuerySynthesis.Refined.GenXCost
--

set_option autoImplicit false

/-! Supporting definitions and lemmas (`loopQ_acc`, `dloop_iter`, `dblk1`, `dpre2`, `divP`, `dpre2_wr`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace B1b

open Exec Gen SLC Refined Refined.XC RandomSubcubic

local infixr:60 " ⨾ " => Prog.seq

theorem loopQ_acc {one : ℕ} {nbs : List ℕ} : ∀ (l : List ℕ) (k : ℕ) (rs qs : List ℕ),
    loopQ k one nbs rs qs l = loopQ k one nbs rs [] l ++ qs
  | [], _, _, _ => by simp [loopQ]
  | x :: l, k, rs, qs => by
    simp only [loopQ]
    rw [loopQ_acc l _ _ (XC.stepC k x one rs nbs :: qs), loopQ_acc l _ _ [XC.stepC k x one rs nbs]]
    simp

/-- **The division loop**: `i` steps from the top dividend wire `as[i - 1]` down. -/
theorem dloop_iter {Y v kr B b a n oa o k0 : ℕ} {tab : ℕ → ℕ} {e : Bool} {as : List ℕ} (c0 : ℕ)
    (hb8 : 8 ≤ b) (ha2 : 2 ≤ a) (hbn : b + 40 < 2 ^ (Y + 1)) (han : a + 4 < 2 ^ (Y + 1)) (hY : 3 ≤ Y)
    (hn : as.length = n) (has : ∀ x ∈ as, x < 2 ^ Y) (hk0 : k0 + n < 2 ^ Y) (hoa : oa + n ≤ o)
    (ho : o + n < 2 ^ Y) :
    ∀ (i : ℕ) (s : St) (kc : ℕ) (rs : List ℕ), i ≤ n → ECtx Y s v kr B tab e → s.reg (b + 1) = n →
      s.reg (b + 2) = oa → s.reg (b + 4) = o → s.reg (b + 19) = k0 → s.reg (b + 20) = i → s.reg b = kc →
      Hd s 1 oa as → Hd s a 1 rs → rs.length = n → Hd s (a + 1) 0 (List.range' k0 n ++ [k0 + n]) →
      (∀ x ∈ rs, x < 2 ^ Y) → kc + i * (8 * n + 5) < 2 ^ Y →
      ∃ s', Iter (dstep b a) c0 i s s' (i * (c0 + (n + 1) * (230 * U (Y + 1) v))) ∧
        s'.out = s.out ++ tapeOf e v kr B tab (loopG kc (k0 + n) (List.range' k0 n) rs (as.take i).reverse) ∧
        s'.reg b = ((kc + i * (8 * n + 5) : ℕ) : ℤ) ∧
        Hd s' 1 o (loopQ kc (k0 + n) (List.range' k0 n) rs [] (as.take i).reverse) ∧
        (∀ t, (t < o ∨ o + i ≤ t) → s'.arr 1 t = s.arr 1 t)
  | 0, s, kc, rs, _, _, _, _, _, _, _, hk, _, _, _, _, _, _ =>
    ⟨s, (Iter.zero _ _ _).mono (by simp), by simp [loopG, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil], by simpa using hk,
      by simp only [List.take_zero, List.reverse_nil, loopQ]; exact Hd.nil _ _ _, fun _ _ => rfl⟩
  | i + 1, s, kc, rs, hi, hc, h1, h2, h4, h19, h20, hk, hA, hR, hrs, hO, hrv, hkn => by
    have e2 : (i + 1) * (8 * n + 5) = i * (8 * n + 5) + (8 * n + 5) := by ring
    obtain ⟨s1, st1, o1, k1, i1, R1, c1, a1, hc1⟩ := dstep_spec (i := i) hc hb8 ha2 hbn han hY hn hrs (by omega)
      h1 h2 h4 h19 h20 hk hA hR hO has hrv hk0 (by omega) (by omega) (by omega)
    have F : ∀ r, ((r < b + 6 ∧ r ≠ b) ∨ r = b + 19) → s1.reg r = s.reg r :=
      fun r hr => Step.reg_fr st1 (dstep_wr hr)
    have FA : s1.arr (a + 1) = s.arr (a + 1) :=
      Step.arr_fr st1 (dstep_warr (by omega) (by omega) (by omega) (by omega))
    have hRl : (stepR kc (as.getD i 0) (k0 + n) rs (List.range' k0 n)).length = n := by
      rw [stepR_length (by simp [hrs])]; exact hrs
    obtain ⟨s2, it2, o2, k2, Q2, A2⟩ := dloop_iter c0 hb8 ha2 hbn han hY hn has hk0 hoa ho i s1
      (kc + (8 * rs.length + 5)) (stepR kc (as.getD i 0) (k0 + n) rs (List.range' k0 n)) (by omega) hc1
      (by rw [F _ (by omega)]; exact h1) (by rw [F _ (by omega)]; exact h2) (by rw [F _ (by omega)]; exact h4)
      (by rw [F _ (by omega)]; exact h19) i1 (by rw [k1, hrs])
      (hA.congr (fun t _ _ => by rw [a1 t (by omega)])) R1 hRl (hO.congr (fun t _ _ => by rw [FA]))
      (by
        intro y hy
        have h := (muxOut_bound _ _ _ y hy).2
        rw [List.length_take] at h
        omega)
      (by rw [hrs]; omega)
    have hQl : (loopQ (kc + (8 * rs.length + 5)) (k0 + n) (List.range' k0 n)
        (stepR kc (as.getD i 0) (k0 + n) rs (List.range' k0 n)) [] (as.take i).reverse).length = i := by
      rw [GenX.loopQ_length _ _ _ _ (by rw [hRl, List.length_range'])]; simp [hn]; omega
    refine ⟨s2, Iter.succ' st1 it2, ?_, ?_, ?_, ?_⟩
    · rw [o2, o1, List.append_assoc, ← _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append, take_succ_rev (by omega)]; rfl
    · rw [k2, hrs]; push_cast; ring
    · rw [take_succ_rev (by omega)]
      simp only [loopQ]
      rw [loopQ_acc]
      refine Hd.append_iff.2 ⟨Q2, Hd.cons_iff.2 ⟨?_, Hd.nil _ _ _⟩⟩
      rw [hQl, A2 (o + i) (by omega)]; exact c1
    · intro t ht; rw [A2 t (by omega), a1 t (by omega)]

/-! ### The division program -/

def dblk1 (b : ℕ) : Prog :=
  .ins (.mov (.reg (b + 19)) (.reg b)) ⨾ .ins (.mov (.reg (b + 10)) (.reg (b + 3))) ⨾
    .ins (.mov (.reg (b + 9)) (.reg (b + 1)))

def dpre2 (b a : ℕ) : Prog :=
  notL b 1 ⨾
  .ins (.mov (.reg (b + 13)) (.imm 1)) ⨾ gate0M b (b + 13) ⨾
  .ins (.mov (.reg (b + 13)) (.imm 0)) ⨾ gate0M b (b + 13) ⨾
  (.ins (.op .add (.reg (b + 9)) (.reg (b + 1)) (.imm 1)) ⨾ .ins (.mov (.reg (b + 12)) (.imm 0)) ⨾
    .ins (.mov (.reg (b + 13)) (.reg (b + 19)))) ⨾
  fillL b (a + 1) 1 ⨾
  (.ins (.mov (.reg (b + 12)) (.imm 1)) ⨾ .ins (.op .add (.reg (b + 13)) (.reg (b + 19)) (.reg (b + 1))) ⨾
    .ins (.op .add (.reg (b + 13)) (.reg (b + 13)) (.imm 1)) ⨾ .ins (.mov (.reg (b + 9)) (.reg (b + 1)))) ⨾
  fillL b a 0 ⨾
  (.ins (.mov (.reg (b + 20)) (.reg (b + 1))) ⨾ .ins (.mov (.reg (b + 22)) (.reg (b + 1))))

/-- **The machine twin of `udivC`**: registers `b` (gate counter `k`), `b + 1 = |as|`, `b + 2 = oa`, `b + 3 = ob`,
`b + 4 = o`; scratch registers `b + 6 … b + 22`, scratch arrays `a … a + 3`. -/
def divP (b a : ℕ) : Prog := dblk1 b ⨾ dpre2 b a ⨾ .rep (.reg (b + 22)) (dstep b a)

theorem dpre2_wr {b a r : ℕ} (hr : r < b ∨ (b < r ∧ r < b + 6) ∨ r = b + 19) : r ∉ (dpre2 b a).wregs := by
  simp [dpre2, notL, notB, gate1M, gate0M, fillL, fillB, relM, incM, emitG, Prog.block, Prog.wregs, Ins.wregs,
    Dst.wregs]
  omega

theorem dpre2_warr {b a : ℕ} (ha : 2 ≤ a) : 1 ∉ (dpre2 b a).warrs := by
  simp [dpre2, notL, notB, gate1M, gate0M, fillL, fillB, relM, incM, emitG, Prog.block, Prog.warrs, Ins.warrs,
    Dst.arrs]
  omega

theorem divP_wr {b a r : ℕ} (hr : r < b) : r ∉ (divP b a).wregs := by
  simp only [divP, Prog.wregs, List.mem_append, not_or]
  refine ⟨by simp [dblk1, Prog.wregs, Ins.wregs, Dst.wregs]; omega, dpre2_wr (Or.inl hr),
    dstep_wr (Or.inl ⟨by omega, by omega⟩)⟩

theorem divP_warr {b a A : ℕ} (hA : A < a) (h1 : A ≠ 1) : A ∉ (divP b a).warrs := by
  simp only [divP, Prog.warrs, List.mem_append, not_or]
  refine ⟨by simp [dblk1, Prog.warrs, Ins.warrs, Dst.arrs], ?_, dstep_warr h1 (by omega) (by omega) (by omega)⟩
  simp [dpre2, notL, notB, gate1M, gate0M, fillL, fillB, relM, incM, emitG, Prog.block, Prog.warrs, Ins.warrs,
    Dst.arrs]
  omega

/-- **The division program, exactly**: the tape of `udivG`, the quotient word at `o`, the counter, the frame; cost
at most `(n + 1)² · 300 · U (Y + 1) v`. -/
theorem divP_spec {Y v kr B b a k oa ob o : ℕ} {tab : ℕ → ℕ} {e : Bool} {as bs : List ℕ} {s : St}
    (hc : ECtx Y s v kr B tab e) (hb8 : 8 ≤ b) (ha2 : 2 ≤ a) (hbn : b + 40 < 2 ^ (Y + 1))
    (han : a + 4 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hl : as.length = bs.length)
    (h0 : s.reg b = k) (h1 : s.reg (b + 1) = as.length) (h2 : s.reg (b + 2) = oa) (h3 : s.reg (b + 3) = ob)
    (h4 : s.reg (b + 4) = o) (hA : Word s oa as) (hB : Word s ob bs) (has : ∀ x ∈ as, x < 2 ^ Y)
    (hbs : ∀ x ∈ bs, x < 2 ^ Y) (hkG : k + (udivG k as bs).length < 2 ^ Y) (hoa : oa + as.length ≤ o)
    (hob : ob + bs.length < 2 ^ Y) (ho : o + as.length < 2 ^ Y) :
    ∃ s', Step (divP b a) s s' ((as.length + 1) * ((as.length + 1) * (300 * U (Y + 1) v))) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (udivG k as bs) ∧ Word s' o (udivQ k as bs) ∧
      s'.reg b = s.reg b + (udivG k as bs).length ∧ Keeps b a o (udivQ k as bs).length s s' := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Y
  obtain ⟨n, hn⟩ : ∃ n, as.length = n := ⟨_, rfl⟩
  rw [hn]
  have hbl : bs.length = n := by rw [← hl, hn]
  have hG : (udivG k as bs).length = n + 2 + n * (8 * n + 5) := by rw [GenX.udivG_length, hbl, hn]
  have hnn : n ≤ n * (8 * n + 5) := Nat.le_mul_of_pos_right _ (by omega)
  rw [hG] at hkG
  rw [hn] at h1 hoa ho
  rw [hbl] at hob
  -- the first block
  obtain ⟨s3, st3, hs3⟩ := Step.ex
    ((stMovR (Z := Y) (v := v) (d := b + 19) (x := b) (n := k) (s := s) (by omega) (by omega) h0 (by omega)).seq
    ((stMovR (Z := Y) (v := v) (d := b + 10) (x := b + 3) (n := ob) (by omega) (by omega) (by ags; exact h3)
      (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 1) (n := n) (by omega) (by omega) (by ags; exact h1)
      (by omega))))
  have hc3 : ECtx Y s3 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc (fun r hr => by rw [hs3]; ags) (by rw [hs3]; ags)
  -- the negated divisor
  obtain ⟨s4, st4, o4, a4, k4, hc4⟩ := notL_spec (Y := Y) (v := v) (b := b) (A := 1) (p := ob) (k := k) (l := bs)
    (s := s3) hc3 hb8 hbn hY (by omega) (by rw [hs3, hbl]; ags) (by rw [hs3]; ags)
    ((word_iff.1 hB).congr (fun t _ _ => by rw [hs3]; ags)) hbs (by omega) (by rw [hs3]; ags; exact h0)
    (by omega)
  rw [hbl] at k4 st4
  -- the constants one and zero
  have st5 := stSetI (Z := Y) (v := v) (d := b + 13) (j := 1) (s := s4) (by omega) (by omega)
  obtain ⟨s6, st6, o6, a6, k6, f6⟩ := gate0M_spec (Z := Y) (b := b) (x := b + 13) (c := 1) (k := k + n)
    (ECtx.setReg hc4 (by omega) _) (by omega) hY (_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _) (by norm_num) (by omega)
    (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact k4) (by omega)
  have st7 := stSetI (Z := Y) (v := v) (d := b + 13) (j := 0) (s := s6) (by omega) (by omega)
  have hc6 : ECtx Y s6 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc4
    (fun r hr => by rw [f6 r (by omega) (by omega) (by omega) (by omega), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)])
    (by rw [a6]; rfl)
  obtain ⟨s8, st8, o8, a8, k8, f8⟩ := gate0M_spec (Z := Y) (b := b) (x := b + 13) (c := 0) (k := k + n + 1)
    (ECtx.setReg hc6 (by omega) _) (by omega) hY (_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _) (by norm_num) (by omega)
    (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact k6) (by omega)
  -- the frame of the gates
  have G8 : ∀ r, r ≠ b → r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → r ≠ b + 13 → s8.reg r = s4.reg r := by
    intro r h0' h6 h7 h8 h13
    rw [f8 r h0' h6 h7 h8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h13, f6 r h0' h6 h7 h8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h13]
  have hc8 : ECtx Y s8 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc4 (fun r hr => G8 r (by omega) (by omega) (by omega)
    (by omega) (by omega)) (by rw [a8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, a6]; rfl)
  have F4 : ∀ r, r ≠ b → (r < b + 6 ∨ b + 19 ≤ r) → s4.reg r = s3.reg r :=
    fun r h0' hr => Step.reg_fr st4 (notL_wr h0' hr)
  have v8_1 : s8.reg (b + 1) = n := by
    rw [G8 _ (by omega) (by omega) (by omega) (by omega) (by omega), F4 _ (by omega) (by omega), hs3]; ags
    exact h1
  have v8_19 : s8.reg (b + 19) = k := by
    rw [G8 _ (by omega) (by omega) (by omega) (by omega) (by omega), F4 _ (by omega) (by omega), hs3]; ags
  -- the word `nbs ++ [one]` into array `a + 1`
  obtain ⟨s11, st11, hs11⟩ := Step.ex
    ((stAddI (Z := Y) (v := v) (d := b + 9) (x := b + 1) (n := n) (j := 1) (s := s8) (by omega) (by omega) v8_1
      (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 0) (by omega) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 13) (x := b + 19) (n := k) (by omega) (by omega) (by ags; exact v8_19)
      (by omega))))
  obtain ⟨s12, st12, w12, o12⟩ := fillL_spec (Y := Y) (v := v) (b := b) (A := a + 1) (d := 1) (n := n + 1)
    (p := 0) (x := k) (s := s11) (by omega) hbn le_rfl (by rw [hs11]; ags) (by rw [hs11]; ags)
    (by rw [hs11]; ags) (by omega) (by omega)
  have F12 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s12.reg r = s11.reg r := fun r hr => Step.reg_fr st12 (fillL_wr hr)
  -- the remainder `replicate n zr` into array `a` from `1`
  obtain ⟨s16, st16, hs16⟩ := Step.ex
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 1) (s := s12) (by omega) (by omega)).seq
    ((stAddR (Z := Y) (v := v) (d := b + 13) (x := b + 19) (y := b + 1) (n := k) (m := n) (by omega) (by omega)
      (by omega) (by ags; rw [F12 _ (by omega), hs11]; ags; exact v8_19)
      (by ags; rw [F12 _ (by omega), hs11]; ags; exact v8_1) (by omega)).seq
    ((stAddI (Z := Y) (v := v) (d := b + 13) (x := b + 13) (n := k + n) (j := 1) (by omega) (by omega) (by ags)
      (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 1) (n := n) (by omega) (by omega)
      (by ags; rw [F12 _ (by omega), hs11]; ags; exact v8_1) (by omega)))))
  obtain ⟨s17, st17, w17, o17⟩ := fillL_spec (Y := Y) (v := v) (b := b) (A := a) (d := 0) (n := n)
    (p := 1) (x := k + n + 1) (s := s16) (by omega) hbn (by omega) (by rw [hs16]; ags) (by rw [hs16]; ags)
    (by rw [hs16]; ags) (by omega) (by omega)
  have F17 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s17.reg r = s16.reg r := fun r hr => Step.reg_fr st17 (fillL_wr hr)
  -- the loop count
  obtain ⟨s19, st19, hs19⟩ := Step.ex
    ((stMovR (Z := Y) (v := v) (d := b + 20) (x := b + 1) (n := n) (s := s17) (by omega) (by omega)
      (by rw [F17 _ (by omega), hs16]; ags; rw [F12 _ (by omega), hs11]; ags; exact v8_1) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 22) (x := b + 1) (n := n) (by omega) (by omega)
      (by ags; rw [F17 _ (by omega), hs16]; ags; rw [F12 _ (by omega), hs11]; ags; exact v8_1) (by omega)))
  -- the pre-loop part as one step
  have stpre := st4.seq (st5.seq (st6.seq (st7.seq (st8.seq (st11.seq (st12.seq (st16.seq (st17.seq st19))))))))
  have Fp : ∀ r, (r < b ∨ (b < r ∧ r < b + 6) ∨ r = b + 19) → s19.reg r = s3.reg r :=
    fun r hr => Step.reg_fr (P := dpre2 b a) stpre (dpre2_wr hr)
  have Ap : s19.arr 1 = s3.arr 1 := Step.arr_fr (P := dpre2 b a) stpre (dpre2_warr ha2)
  have hc19 : ECtx Y s19 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc3 (fun r hr => Fp r (by omega))
    (by
      rw [hs19]; ags
      rw [w17.2.2 0 (by omega), hs16]; ags
      rw [w12.2.2 0 (by omega), hs11]; ags
      rw [a8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, a6]; simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; rw [a4])
  have hO19 : Hd s19 (a + 1) 0 (List.range' k n ++ [k + n]) := by
    rw [← range'_one_concat]
    exact w12.1.congr (fun t _ _ => by rw [hs19]; ags; rw [w17.2.2 (a + 1) (by omega), hs16]; ags)
  have hR19 : Hd s19 a 1 (List.replicate n (k + n + 1)) := by
    rw [← range'_zero_step]
    exact w17.1.congr (fun t _ _ => by rw [hs19]; ags)
  have hk19 : s19.reg b = ((k + n + 2 : ℕ) : ℤ) := by
    rw [hs19]; ags; rw [F17 _ (by omega), hs16]; ags; rw [F12 _ (by omega), hs11]; ags; rw [k8]
  -- the loop
  obtain ⟨s20, it20, o20, k20, Q20, A20⟩ := dloop_iter (Y := Y) (v := v) (b := b) (a := a) (n := n) (oa := oa)
    (o := o) (k0 := k) (as := as) (cN n 1) hb8 ha2 hbn han hY hn has (by omega) hoa (by omega) n s19
    (k + n + 2) (List.replicate n (k + n + 1)) le_rfl hc19
    (by rw [Fp _ (by omega), hs3]; ags; exact h1) (by rw [Fp _ (by omega), hs3]; ags; exact h2)
    (by rw [Fp _ (by omega), hs3]; ags; exact h4) (by rw [Fp _ (by omega), hs3]; ags)
    (by rw [hs19]; ags) hk19 ((word_iff.1 hA).congr (fun t _ _ => by rw [Ap, hs3]; ags)) hR19
    (by simp) hO19 (by intro y hy; rw [List.eq_of_mem_replicate hy]; omega) (by omega)
  have st20 := rep_iter (Y := Y) (W := v) (r := b + 22) (by omega) (by rw [hs19]; ags) (by omega) it20
  have hta : as.take n = as := List.take_of_length_le (by omega)
  rw [hta] at o20 Q20
  refine ⟨s20, (st3.seq (stpre.seq st20)).mono ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [Nat.zero_le (n * n * U (Y + 1) v), Nat.zero_le (n * U (Y + 1) v), Nat.zero_le (U (Y + 1) v)]
  · rw [o20, hs19]; ags
    rw [o17, hs16]; ags
    rw [o12, hs11]; ags
    rw [o8]; simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]; rw [o6]; simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]; rw [o4, hs3]; ags
    simp only [udivG, hbl, List.append_assoc, _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append]
    rw [_root_.LinearQuerySynthesis.IBC.B1a.tapeOf_cons e v kr B tab (.const 1)]
    simp only [Nat.cast_one, Nat.cast_zero, List.append_assoc]
  · simp only [udivQ, hbl]; exact Q20
  · rw [k20, h0, hG]; push_cast; ring
  · refine ⟨fun j hj => Step.reg_fr (st3.seq (stpre.seq st20)) (divP_wr hj),
      fun A hA h1' => Step.arr_fr (st3.seq (stpre.seq st20)) (divP_warr hA h1'), fun t ht => ?_⟩
    rw [GenX.udivQ_length, hn] at ht
    rw [A20 t ht, Ap, hs3]; ags

/-- **Explicit division twin (`twin_udivC_explicit`)**: uses `divP` with constant `9000`, wire/word/offset
bounds directly below `2^(Z + 1)` (no extra `4 |as| + 4` slack), and permits the divisor word to overlap
the output (read before the first write). -/
theorem twin_udivC_explicit (b a : ℕ) (hb : 8 ≤ b) (ha : 2 ≤ a) (Z v k oa ob o : ℕ) (as bs : List ℕ)
    (hl : as.length = bs.length) (hba : b + a < 2 ^ Z)
    (hk : k + (GenX.udivC k as bs).val.1.length < 2 ^ (Z + 1)) (hoa : oa + as.length ≤ o)
    (hob : ob + bs.length < 2 ^ (Z + 1)) (ho : o + as.length < 2 ^ (Z + 1)) (has : ∀ x ∈ as, x < 2 ^ (Z + 1))
    (hbs : ∀ x ∈ bs, x < 2 ^ (Z + 1)) :
    Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = as.length ∧ s.reg (b + 2) = oa ∧
        s.reg (b + 3) = ob ∧ s.reg (b + 4) = o ∧ Word s oa as ∧ Word s ob bs)
      (divP b a) (GenX.udivC k as bs) Prod.fst o Prod.snd
      (9000 * ((GenX.udivC k as bs).val.1.length + as.length + 1) * (v + cB Z)) := by
  apply twin_of
  intro e kr B tab s hc hpre
  obtain ⟨h0, h1, h2, h3, h4, hA, hB⟩ := hpre
  obtain ⟨hbn, han, hY⟩ := names_ok hb ha hba
  rw [GenX.udivC_val] at hk ⊢
  obtain ⟨s', st, p1, p2, p3, p4⟩ := divP_spec (Y := Z + 1) (ECtx.up hc) hb ha hbn han hY hl h0 h1 h2 h3 h4 hA hB
    has hbs hk hoa hob ho
  refine ⟨s', st.mono ?_, p1, p2, p3, p4⟩
  have hu := U_le Z v
  have hG : (udivG k as bs).length = bs.length + 2 + as.length * (8 * bs.length + 5) := GenX.udivG_length k as bs
  rw [← hl] at hG
  simp only
  rw [hG]
  generalize as.length = n
  generalize U (Z + 1 + 1) v = u at hu ⊢
  generalize v + cB Z = w at hu ⊢
  have hsq : (n + 1) * (n + 1) ≤ n + 2 + n * (8 * n + 5) + n + 1 := by nlinarith
  calc (n + 1) * ((n + 1) * (300 * u)) ≤ (n + 1) * ((n + 1) * (300 * (30 * w))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
    _ = 9000 * ((n + 1) * (n + 1)) * w := by ring
    _ ≤ 9000 * (n + 2 + n * (8 * n + 5) + n + 1) * w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq)

end B1b

end IBC

end LinearQuerySynthesis
