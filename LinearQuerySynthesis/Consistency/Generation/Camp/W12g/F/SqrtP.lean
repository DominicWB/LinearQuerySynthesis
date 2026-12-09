import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.Sqrt
--

set_option autoImplicit false

/-! Supporting definitions and lemmas (`take_succ_rev'`, `pairsOf_getD`, `sloop_iter`, `sblk1`, `spre2`, `spost`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace B1b

open Exec Gen SLC Refined Refined.XC RandomSubcubic

local infixr:60 " ⨾ " => Prog.seq

theorem take_succ_rev' {α : Type} (d : α) {l : List α} {i : ℕ} (h : i < l.length) :
    (l.take (i + 1)).reverse = l.getD i d :: (l.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]; simp

/-- The `j`-th pair of `pairsOf z as` is the pair of wires `2j`, `2j + 1` of `as ++ [z]`. -/
theorem pairsOf_getD (z : ℕ) : ∀ (as : List ℕ) (j : ℕ), j < (as.length + 1) / 2 →
    (pairsOf z as).getD j (0, 0) = ((as ++ [z]).getD (2 * j) 0, (as ++ [z]).getD (2 * j + 1) 0)
  | [], j, h => by simp at h
  | [x], j, h => by
    have : j = 0 := by simp at h; omega
    subst this; simp [pairsOf]
  | x :: y :: as, 0, _ => by simp [pairsOf]
  | x :: y :: as, j + 1, h => by
    have ih := pairsOf_getD z as j (by simp at h; omega)
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    simp only [pairsOf, List.cons_append, List.getD_cons_succ]
    exact ih

/-- **The square-root loop**: `i` steps from the pair `ps[i - 1]` down. -/
theorem sloop_iter {Y v kr B b a m one zr : ℕ} {tab : ℕ → ℕ} {e : Bool} {P : List ℕ} {ps : List (ℕ × ℕ)}
    (c0 : ℕ) (hb8 : 8 ≤ b) (ha2 : 2 ≤ a) (hbn : b + 40 < 2 ^ (Y + 1)) (han : a + 8 < 2 ^ (Y + 1))
    (hY : 3 ≤ Y) (hps : ps.length = m)
    (hpair : ∀ j < m, ps.getD j (0, 0) = (P.getD (2 * j) 0, P.getD (2 * j + 1) 0)) (hPl : 2 * m ≤ P.length)
    (hPv : ∀ x ∈ P, x < 2 ^ Y) (hone : one < 2 ^ Y) (hzr : zr < 2 ^ Y) (hmY : 2 * m + 4 < 2 ^ Y) :
    ∀ (i : ℕ) (s : St) (kc : ℕ) (rs qs : List ℕ), i ≤ m → ECtx Y s v kr B tab e →
      s.reg (b + 19) = one → s.reg (b + 20) = i → s.reg (b + 23) = m → s.reg (b + 24) = zr →
      s.reg b = kc → Hd s (a + 4) 0 P → Hd s a 2 rs → rs.length = m + 1 → qs.length = m →
      Hd s (a + 5) i (sqT one zr rs qs) → (∀ x ∈ rs, x < 2 ^ Y) → (∀ x ∈ qs, x < 2 ^ Y) →
      kc + i * (9 * m + 21) < 2 ^ Y →
      ∃ s', Iter (sstep b a) c0 i s s' (i * (c0 + (m + 1) * (700 * U (Y + 1) v))) ∧
        s'.out = s.out ++ tapeOf e v kr B tab (sqLoopG kc one zr rs qs (ps.take i).reverse) ∧
        s'.reg b = ((kc + i * (9 * m + 21) : ℕ) : ℤ) ∧
        Hd s' (a + 5) 2 (sqLoopQ kc one zr rs qs (ps.take i).reverse) ∧
        (∀ x ∈ sqLoopQ kc one zr rs qs (ps.take i).reverse, x < 2 ^ Y) ∧ s'.arr 1 = s.arr 1
  | 0, s, kc, rs, qs, _, _, _, _, _, _, hk, _, _, _, _, hQ, _, hqv, _ => by
    refine ⟨s, (Iter.zero _ _ _).mono (by simp), by simp [sqLoopG, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil], by simpa using hk, ?_,
      by simpa [sqLoopQ] using hqv, rfl⟩
    simp only [List.take_zero, List.reverse_nil, sqLoopQ]
    simp only [sqT] at hQ
    exact (Hd.append_iff.1 hQ.tail.tail).1
  | i + 1, s, kc, rs, qs, hi, hc, h19, h20, h23, h24, hk, hP, hR, hrs, hqs, hQ, hrv, hqv, hkn => by
    have hm : i < m := by omega
    have e2 : (i + 1) * (9 * m + 21) = i * (9 * m + 21) + (9 * m + 21) := by ring
    have hlo := hP (2 * i) (by omega)
    have hhi := hP (2 * i + 1) (by omega)
    rw [Nat.zero_add] at hlo hhi
    obtain ⟨s1, st1, o1, k1, i1, R1, Q1, rv1, qv1, hc1⟩ := sstep_spec (i := i) (m := m) hc hb8 ha2 hbn han hY hrs
      hqs hm h19 h20 h23 h24 hk hlo hhi hR hQ (getD_lt hPv (pos_pow Y) _) (getD_lt hPv (pos_pow Y) _) hone hzr
      hrv hqv (by omega) hmY
    have F : ∀ r, ((r < b + 6 ∧ r ≠ b) ∨ r = b + 19 ∨ r = b + 22 ∨ r = b + 23 ∨ r = b + 24) →
        s1.reg r = s.reg r := fun r hr => Step.reg_fr st1 (sstep_wr hr)
    have FA : ∀ A, A ≠ a → A ≠ a + 1 → A ≠ a + 2 → A ≠ a + 3 → A ≠ a + 5 → s1.arr A = s.arr A :=
      fun A h0 h1 h2 h3 h5 => Step.arr_fr st1 (sstep_warr h0 h1 h2 h3 h5)
    obtain ⟨s2, it2, o2, k2, Q2, V2, A2⟩ := sloop_iter c0 hb8 ha2 hbn han hY hps hpair hPl hPv hone hzr hmY i s1
      (kc + (9 * rs.length + 12)) _ _ (by omega) hc1 (by rw [F _ (by omega)]; exact h19) i1
      (by rw [F _ (by omega)]; exact h23) (by rw [F _ (by omega)]; exact h24) k1
      (hP.of_arr (FA _ (by omega) (by omega) (by omega) (by omega) (by omega))) R1
      (by rw [GenX.sqStepR_length, hrs]) (by simp only [sqStepQ, List.length_cons, List.length_dropLast]; omega)
      Q1 rv1 qv1 (by rw [hrs]; omega)
    have ht := take_succ_rev' ((0 : ℕ), (0 : ℕ)) (l := ps) (i := i) (by omega)
    rw [hpair i hm] at ht
    refine ⟨s2, Iter.succ' st1 it2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [o2, o1, List.append_assoc, ← _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append, ht]; rfl
    · rw [k2, hrs]; push_cast; ring
    · rw [ht]; exact Q2
    · rw [ht]; exact V2
    · rw [A2, FA 1 (by omega) (by omega) (by omega) (by omega) (by omega)]

/-! ### The square-root program -/

def sblk1 (b : ℕ) : Prog :=
  .ins (.mov (.reg (b + 19)) (.reg b)) ⨾
  .ins (.op .add (.reg (b + 24)) (.reg b) (.imm 1)) ⨾
  .ins (.op .add (.reg (b + 21)) (.reg (b + 1)) (.imm 1)) ⨾
  .ins (.op .div (.reg (b + 23)) (.reg (b + 21)) (.imm 2))

def spre2 (b a : ℕ) : Prog :=
  .ins (.mov (.reg (b + 13)) (.imm 1)) ⨾ gate0M b (b + 13) ⨾
  .ins (.mov (.reg (b + 13)) (.imm 0)) ⨾ gate0M b (b + 13) ⨾
  (.ins (.mov (.reg (b + 9)) (.reg (b + 1))) ⨾ .ins (.mov (.reg (b + 10)) (.reg (b + 2))) ⨾
    .ins (.mov (.reg (b + 12)) (.imm 0))) ⨾
  cpyL b 1 (a + 4) ⨾
  (.ins (.mov (.idx (a + 4) (b + 1)) (.reg (b + 24))) ⨾
    .ins (.op .add (.reg (b + 9)) (.reg (b + 23)) (.imm 1)) ⨾ .ins (.mov (.reg (b + 12)) (.imm 2)) ⨾
    .ins (.mov (.reg (b + 13)) (.reg (b + 24)))) ⨾
  fillL b a 0 ⨾
  (.ins (.mov (.idx (a + 5) (b + 23)) (.reg (b + 19))) ⨾
    .ins (.op .add (.reg (b + 12)) (.reg (b + 23)) (.imm 1)) ⨾
    .ins (.op .add (.reg (b + 9)) (.reg (b + 23)) (.imm 2)) ⨾
    .ins (.mov (.reg (b + 13)) (.reg (b + 24)))) ⨾
  fillL b (a + 5) 0 ⨾
  (.ins (.mov (.reg (b + 20)) (.reg (b + 23))) ⨾ .ins (.mov (.reg (b + 22)) (.reg (b + 23))))

def spost (b a : ℕ) : Prog :=
  (.ins (.mov (.reg (b + 9)) (.reg (b + 23))) ⨾ .ins (.mov (.reg (b + 10)) (.imm 2)) ⨾
    .ins (.mov (.reg (b + 12)) (.reg (b + 3)))) ⨾ cpyL b (a + 5) 1

/-- **The machine twin of `usqrtC`**: registers `b` (gate counter `k`), `b + 1 = |as|`, `b + 2 = oa`, `b + 3 = o`;
scratch registers `b + 6 … b + 24`, scratch arrays `a … a + 5`. -/
def sqrtP (b a : ℕ) : Prog := sblk1 b ⨾ spre2 b a ⨾ .rep (.reg (b + 22)) (sstep b a) ⨾ spost b a

theorem spre2_wr {b a r : ℕ} (hr : r < b ∨ (b < r ∧ r < b + 6) ∨ r = b + 19 ∨ r = b + 23 ∨ r = b + 24) :
    r ∉ (spre2 b a).wregs := by
  simp [spre2, gate0M, cpyL, cpyB, fillL, fillB, incM, emitG, Prog.block, Prog.wregs, Ins.wregs, Dst.wregs]
  omega

theorem spre2_warr {b a : ℕ} (ha : 2 ≤ a) : 1 ∉ (spre2 b a).warrs := by
  simp [spre2, gate0M, cpyL, cpyB, fillL, fillB, incM, emitG, Prog.block, Prog.warrs, Ins.warrs, Dst.arrs]
  omega

theorem sqrtP_wr {b a r : ℕ} (hr : r < b) : r ∉ (sqrtP b a).wregs := by
  simp only [sqrtP, Prog.wregs, List.mem_append, not_or]
  refine ⟨by simp [sblk1, Prog.wregs, Ins.wregs, Dst.wregs]; omega, spre2_wr (Or.inl hr),
    sstep_wr (Or.inl ⟨by omega, by omega⟩), ?_⟩
  simp [spost, cpyL, cpyB, Prog.wregs, Ins.wregs, Dst.wregs]
  omega

theorem sqrtP_warr {b a A : ℕ} (hA : A < a) (h1 : A ≠ 1) : A ∉ (sqrtP b a).warrs := by
  simp only [sqrtP, Prog.warrs, List.mem_append, not_or]
  refine ⟨by simp [sblk1, Prog.warrs, Ins.warrs, Dst.arrs], ?_,
    sstep_warr (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  · simp [spre2, gate0M, cpyL, cpyB, fillL, fillB, incM, emitG, Prog.block, Prog.warrs, Ins.warrs,
      Dst.arrs]
    omega
  · simp [spost, cpyL, cpyB, Prog.warrs, Ins.warrs, Dst.arrs]
    omega

theorem replicate_two (x m : ℕ) : x :: (List.replicate m x ++ [x]) = List.replicate (m + 2) x := by
  rw [show m + 2 = m + 1 + 1 from rfl, List.replicate_succ, List.replicate_succ']

/-- **The square-root program, exactly**: the tape of `usqrtG`, the root word at `o`, the counter, the frame; with
`m = ⌈|as|/2⌉`, cost at most `(m + 1)² · 800 · U (Y + 1) v`. The input word may overlap the output. -/
theorem sqrtP_spec {Y v kr B b a k oa o : ℕ} {tab : ℕ → ℕ} {e : Bool} {as : List ℕ} {s : St}
    (hc : ECtx Y s v kr B tab e) (hb8 : 8 ≤ b) (ha2 : 2 ≤ a) (hbn : b + 40 < 2 ^ (Y + 1))
    (han : a + 8 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (h0 : s.reg b = k) (h1 : s.reg (b + 1) = as.length)
    (h2 : s.reg (b + 2) = oa) (h3 : s.reg (b + 3) = o) (hA : Word s oa as) (has : ∀ x ∈ as, x < 2 ^ Y)
    (hkG : k + (usqrtG k as).length + 1 < 2 ^ Y) (hoa : oa + as.length < 2 ^ Y)
    (ho : o + (as.length + 1) / 2 < 2 ^ Y) :
    ∃ s', Step (sqrtP b a) s s'
        (((as.length + 1) / 2 + 1) * (((as.length + 1) / 2 + 1) * (800 * U (Y + 1) v))) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (usqrtG k as) ∧ Word s' o (usqrtQ k as) ∧
      s'.reg b = s.reg b + (usqrtG k as).length ∧ Keeps b a o (usqrtQ k as).length s s' := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Y
  have h8 : 8 ≤ 2 ^ Y := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hY : 2 ^ 3 ≤ 2 ^ Y)
  obtain ⟨n, hn⟩ : ∃ n, as.length = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, (n + 1) / 2 = m := ⟨_, rfl⟩
  rw [hn, hm]
  have hG : (usqrtG k as).length = 2 + m * (9 * m + 21) := by
    rw [GenX.usqrtG_length, hn, hm]; ring
  have hQl : (usqrtQ k as).length = m := by rw [GenX.usqrtQ_length, hn, hm]
  rw [hG] at hkG
  rw [hn] at h1 hoa
  rw [hn, hm] at ho
  have hn2m : n ≤ 2 * m := by omega
  have h21 : 21 * m ≤ m * (9 * m + 21) := by nlinarith
  have hmY : 2 * m + 4 < 2 ^ Y := by omega
  -- the first block: `one = k`, `zr = k + 1`, `m = (n + 1) / 2`
  obtain ⟨s4, st4, hs4⟩ := Step.ex
    ((stMovR (Z := Y) (v := v) (d := b + 19) (x := b) (n := k) (s := s) (by omega) (by omega) h0 (by omega)).seq
    ((stAddI (Z := Y) (v := v) (d := b + 24) (x := b) (n := k) (j := 1) (by omega) (by omega) (by ags; exact h0)
      (by omega)).seq
    ((stAddI (Z := Y) (v := v) (d := b + 21) (x := b + 1) (n := n) (j := 1) (by omega) (by omega)
      (by ags; exact h1) (by omega)).seq
    (stDivI (Z := Y) (v := v) (d := b + 23) (x := b + 21) (n := n + 1) (j := 2) (by omega) (by omega) (by ags)
      (by omega) (by omega)))))
  have hc4 : ECtx Y s4 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc (fun r hr => by rw [hs4]; ags) (by rw [hs4]; ags)
  -- the constants one and zero
  have st5 := stSetI (Z := Y) (v := v) (d := b + 13) (j := 1) (s := s4) (by omega) (by omega)
  obtain ⟨s6, st6, o6, a6, k6, f6⟩ := gate0M_spec (Z := Y) (b := b) (x := b + 13) (c := 1) (k := k)
    (ECtx.setReg hc4 (by omega) _) (by omega) hY (_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _) (by norm_num) (by omega)
    (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4]; ags; exact h0) (by omega)
  have st7 := stSetI (Z := Y) (v := v) (d := b + 13) (j := 0) (s := s6) (by omega) (by omega)
  have hc6 : ECtx Y s6 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc4
    (fun r hr => by rw [f6 r (by omega) (by omega) (by omega) (by omega), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)])
    (by rw [a6]; rfl)
  obtain ⟨s8, st8, o8, a8, k8, f8⟩ := gate0M_spec (Z := Y) (b := b) (x := b + 13) (c := 0) (k := k + 1)
    (ECtx.setReg hc6 (by omega) _) (by omega) hY (_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _) (by norm_num) (by omega)
    (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact k6) (by omega)
  have G8 : ∀ r, r ≠ b → r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → r ≠ b + 13 → s8.reg r = s4.reg r := by
    intro r h0' h6 h7 h8' h13
    rw [f8 r h0' h6 h7 h8', _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h13, f6 r h0' h6 h7 h8', _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h13]
  have hA84 : s8.arr = s4.arr := by rw [a8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, a6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  have hc8 : ECtx Y s8 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc4 (fun r hr => G8 r (by omega) (by omega) (by omega)
    (by omega) (by omega)) (by rw [hA84])
  -- the copy of `as` into `a + 4`
  obtain ⟨s11, st11, hs11⟩ := Step.ex
    ((stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 1) (n := n) (s := s8) (by omega) (by omega)
      (by rw [G8 _ (by omega) (by omega) (by omega) (by omega) (by omega), hs4]; ags; exact h1) (by omega)).seq
    ((stMovR (Z := Y) (v := v) (d := b + 10) (x := b + 2) (n := oa) (by omega) (by omega)
      (by ags; rw [G8 _ (by omega) (by omega) (by omega) (by omega) (by omega), hs4]; ags; exact h2)
      (by omega)).seq
    (stSetI (Z := Y) (v := v) (d := b + 12) (j := 0) (by omega) (by omega))))
  obtain ⟨s12, st12, w12, o12⟩ := cpyL_spec (Y := Y) (v := v) (b := b) (A1 := 1) (A3 := a + 4) (p := oa) (q := 0)
    (l := as) (s := s11) (by omega) (by omega) hbn (by omega) (by rw [hs11, hn]; ags) (by rw [hs11]; ags)
    (by rw [hs11]; ags)
    ((word_iff.1 hA).congr (fun t _ _ => by rw [hs11]; ags; rw [hA84, hs4]; ags)) has (by rw [hn]; omega)
    (by rw [hn]; omega)
  have F12 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s12.reg r = s11.reg r := fun r hr => Step.reg_fr st12 (cpyL_wr hr)
  have v12 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → r ≠ b → s12.reg r = s4.reg r := by
    intro r hr h0'
    rw [F12 r hr, hs11]; ags; exact G8 r h0' (by omega) (by omega) (by omega) (by omega)
  -- the pad wire `zr` at `a + 4`, then the remainder `replicate (m + 1) zr` into `a` from `2`
  obtain ⟨s16, st16, hs16⟩ := Step.ex
    ((stStore (Z := Y) (v := v) (A := a + 4) (r := b + 1) (x := b + 24) (i := n) (n := k + 1) (s := s12)
      (by omega) (by omega) (by omega) (by rw [v12 _ (by omega) (by omega), hs4]; ags; exact h1) (by omega)
      (by rw [v12 _ (by omega) (by omega), hs4]; ags) (by omega)).seq
    ((stAddI (Z := Y) (v := v) (d := b + 9) (x := b + 23) (n := m) (j := 1) (by omega) (by omega)
      (by ags; rw [v12 _ (by omega) (by omega), hs4]; ags; rw [hm]) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 2) (by omega) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 13) (x := b + 24) (n := k + 1) (by omega) (by omega)
      (by ags; rw [v12 _ (by omega) (by omega), hs4]; ags) (by omega)))))
  obtain ⟨s17, st17, w17, o17⟩ := fillL_spec (Y := Y) (v := v) (b := b) (A := a) (d := 0) (n := m + 1) (p := 2)
    (x := k + 1) (s := s16) (by omega) hbn (by omega) (by rw [hs16]; ags) (by rw [hs16]; ags) (by rw [hs16]; ags)
    (by omega) (by omega)
  have F17 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s17.reg r = s16.reg r := fun r hr => Step.reg_fr st17 (fillL_wr hr)
  have v17 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → r ≠ b → s17.reg r = s4.reg r := by
    intro r hr h0'; rw [F17 r hr, hs16]; ags; exact v12 r hr h0'
  -- the root word `sqT one zr (replicate (m + 1) zr) (replicate m zr)` into `a + 5` at `m`
  obtain ⟨s21, st21, hs21⟩ := Step.ex
    ((stStore (Z := Y) (v := v) (A := a + 5) (r := b + 23) (x := b + 19) (i := m) (n := k) (s := s17)
      (by omega) (by omega) (by omega) (by rw [v17 _ (by omega) (by omega), hs4]; ags; rw [hm]) (by omega)
      (by rw [v17 _ (by omega) (by omega), hs4]; ags) (by omega)).seq
    ((stAddI (Z := Y) (v := v) (d := b + 12) (x := b + 23) (n := m) (j := 1) (by omega) (by omega)
      (by ags; rw [v17 _ (by omega) (by omega), hs4]; ags; rw [hm]) (by omega)).seq
    ((stAddI (Z := Y) (v := v) (d := b + 9) (x := b + 23) (n := m) (j := 2) (by omega) (by omega)
      (by ags; rw [v17 _ (by omega) (by omega), hs4]; ags; rw [hm]) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 13) (x := b + 24) (n := k + 1) (by omega) (by omega)
      (by ags; rw [v17 _ (by omega) (by omega), hs4]; ags) (by omega)))))
  obtain ⟨s22, st22, w22, o22⟩ := fillL_spec (Y := Y) (v := v) (b := b) (A := a + 5) (d := 0) (n := m + 2)
    (p := m + 1) (x := k + 1) (s := s21) (by omega) hbn (by omega) (by rw [hs21]; ags) (by rw [hs21]; ags)
    (by rw [hs21]; ags) (by omega) (by omega)
  have F22 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s22.reg r = s21.reg r := fun r hr => Step.reg_fr st22 (fillL_wr hr)
  have v22 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → r ≠ b → r ≠ b + 20 → r ≠ b + 22 → s22.reg r = s4.reg r := by
    intro r hr h0' _ _; rw [F22 r hr, hs21]; ags; exact v17 r hr h0'
  -- the loop count
  obtain ⟨s24, st24, hs24⟩ := Step.ex
    ((stMovR (Z := Y) (v := v) (d := b + 20) (x := b + 23) (n := m) (s := s22) (by omega) (by omega)
      (by rw [v22 _ (by omega) (by omega) (by omega) (by omega), hs4]; ags; rw [hm]) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 22) (x := b + 23) (n := m) (by omega) (by omega)
      (by ags; rw [v22 _ (by omega) (by omega) (by omega) (by omega), hs4]; ags; rw [hm]) (by omega)))
  -- the pre-loop part as one step
  have stpre := st5.seq (st6.seq (st7.seq (st8.seq (st11.seq (st12.seq (st16.seq (st17.seq (st21.seq
    (st22.seq st24)))))))))
  have Fp : ∀ r, (r < b ∨ (b < r ∧ r < b + 6) ∨ r = b + 19 ∨ r = b + 23 ∨ r = b + 24) → s24.reg r = s4.reg r :=
    fun r hr => Step.reg_fr (P := spre2 b a) stpre (spre2_wr hr)
  have Ap : s24.arr 1 = s4.arr 1 := Step.arr_fr (P := spre2 b a) stpre (spre2_warr ha2)
  have hc24 : ECtx Y s24 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc4 (fun r hr => Fp r (by omega))
    (by
      rw [hs24]; ags
      rw [w22.2.2 0 (by omega), hs21]; ags
      rw [w17.2.2 0 (by omega), hs16]; ags
      rw [w12.2.2 0 (by omega), hs11]; ags
      rw [hA84])
  have hP24 : Hd s24 (a + 4) 0 (as ++ [k + 1]) := by
    refine Hd.append_iff.2 ⟨w12.1.congr (fun t _ h2' => ?_), Hd.cons_iff.2 ⟨?_, Hd.nil _ _ _⟩⟩
    · rw [hs24]; ags
      rw [w22.2.2 (a + 4) (by omega), hs21]; ags
      rw [w17.2.2 (a + 4) (by omega), hs16]; agz
    · rw [hs24]; ags
      rw [w22.2.2 (a + 4) (by omega), hs21]; ags
      rw [w17.2.2 (a + 4) (by omega), hs16]; agz
  have hR24 : Hd s24 a 2 (List.replicate (m + 1) (k + 1)) := by
    rw [← range'_zero_step]
    exact w17.1.congr (fun t _ _ => by rw [hs24]; ags; rw [w22.2.2 a (by omega), hs21]; ags)
  have hQ24 : Hd s24 (a + 5) m (sqT k (k + 1) (List.replicate (m + 1) (k + 1)) (List.replicate m (k + 1))) := by
    rw [sqT_eq (by simp)]
    refine Hd.cons_iff.2 ⟨?_, ?_⟩
    · rw [hs24]; ags; rw [w22.2.1 m (Or.inl (by omega)), hs21]; agz
    · rw [replicate_two, ← range'_zero_step]
      exact w22.1.congr (fun t _ _ => by rw [hs24]; ags)
  have hk24 : s24.reg b = ((k + 2 : ℕ) : ℤ) := by
    rw [hs24]; ags; rw [F22 _ (by omega), hs21]; ags; rw [F17 _ (by omega), hs16]; ags
    rw [F12 _ (by omega), hs11]; ags; rw [k8]
  -- the loop
  have hPv : ∀ x ∈ as ++ [k + 1], x < 2 ^ Y := by
    intro y hy
    rw [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    exacts [has y hy, by omega]
  have hpl : (pairsOf (k + 1) as).length = m := by rw [pairsOf_length, hn, hm]
  obtain ⟨s25, it25, o25, k25, Q25, V25, A25⟩ := sloop_iter (Y := Y) (v := v) (b := b) (a := a) (m := m)
    (one := k) (zr := k + 1) (P := as ++ [k + 1]) (ps := pairsOf (k + 1) as) (cN m 1) hb8 ha2 hbn han hY hpl
    (fun j hj => pairsOf_getD (k + 1) as j (by rw [hn, hm]; exact hj)) (by simp [hn]; omega) hPv (by omega)
    (by omega) hmY m s24 (k + 2) (List.replicate (m + 1) (k + 1)) (List.replicate m (k + 1)) le_rfl hc24
    (by rw [Fp _ (by omega), hs4]; ags) (by rw [hs24]; ags)
    (by rw [Fp _ (by omega), hs4]; ags; rw [hm]) (by rw [Fp _ (by omega), hs4]; ags) hk24 hP24 hR24
    (by simp) (by simp) hQ24 (by intro y hy; rw [List.eq_of_mem_replicate hy]; omega)
    (by intro y hy; rw [List.eq_of_mem_replicate hy]; omega) (by omega)
  have st25 := rep_iter (Y := Y) (W := v) (r := b + 22) (by omega) (by rw [hs24]; ags) (by omega) it25
  have htk : (pairsOf (k + 1) as).take m = pairsOf (k + 1) as := List.take_of_length_le (by omega)
  rw [htk] at o25 Q25 V25
  have hQd : usqrtQ k as = sqLoopQ (k + 2) k (k + 1) (List.replicate (m + 1) (k + 1))
      (List.replicate m (k + 1)) (pairsOf (k + 1) as).reverse := by
    simp only [usqrtQ, hn, hm]
  have F25 : ∀ r, ((r < b + 6 ∧ r ≠ b) ∨ r = b + 19 ∨ r = b + 22 ∨ r = b + 23 ∨ r = b + 24) →
      s25.reg r = s24.reg r := fun r hr => Step.reg_fr st25 (sstep_wr hr)
  -- the copy of the root word to `o`
  obtain ⟨s28, st28, hs28⟩ := Step.ex
    ((stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 23) (n := m) (s := s25) (by omega) (by omega)
      (by rw [F25 _ (by omega), Fp _ (by omega), hs4]; ags; rw [hm]) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 10) (j := 2) (by omega) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 12) (x := b + 3) (n := o) (by omega) (by omega)
      (by ags; rw [F25 _ (by omega), Fp _ (by omega), hs4]; ags; exact h3) (by omega))))
  obtain ⟨s29, st29, w29, o29⟩ := cpyL_spec (Y := Y) (v := v) (b := b) (A1 := a + 5) (A3 := 1) (p := 2) (q := o)
    (l := usqrtQ k as) (s := s28) (by omega) (by omega) hbn (by omega) (by rw [hs28, hQl]; ags)
    (by rw [hs28]; ags) (by rw [hs28]; ags) (by rw [hQd]; exact Q25.congr (fun t _ _ => by rw [hs28]; ags))
    (by rw [hQd]; exact V25) (by rw [hQl]; omega) (by rw [hQl]; omega)
  have F29 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s29.reg r = s28.reg r := fun r hr => Step.reg_fr st29 (cpyL_wr hr)
  have stall := st4.seq (stpre.seq (st25.seq (st28.seq st29)))
  refine ⟨s29, stall.mono ?_, ?_, w29.1, ?_, ?_⟩
  · rw [hQl, hn]
    linarith only [Nat.mul_le_mul_right (U (Y + 1) v) hn2m, Nat.zero_le (m * m * U (Y + 1) v),
      Nat.zero_le (m * U (Y + 1) v), Nat.zero_le (U (Y + 1) v)]
  · rw [o29, hs28]; ags
    rw [o25, hs24]; ags
    rw [o22, hs21]; ags
    rw [o17, hs16]; ags
    rw [o12, hs11]; ags
    rw [o8]; simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]; rw [o6]; simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]; rw [hs4]; ags
    simp only [usqrtG, hn, hm, List.append_assoc, _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append]
    rw [_root_.LinearQuerySynthesis.IBC.B1a.tapeOf_cons e v kr B tab (.const 1)]
    simp only [Nat.cast_one, Nat.cast_zero, List.append_assoc]
  · rw [F29 _ (by omega), hs28]; ags; rw [k25, h0, hG]; push_cast; ring
  · refine ⟨fun j hj => Step.reg_fr stall (sqrtP_wr hj), fun A hA h1' => Step.arr_fr stall (sqrtP_warr hA h1'),
      fun t ht => ?_⟩
    rw [w29.2.1 t ht, hs28]; ags; rw [A25, Ap, hs4]; ags

/-- **Explicit square-root twin (`twin_usqrtC_explicit`)**: uses `sqrtP` with constant `24000`, wire and
offset bounds below `2^(Z + 1)` (slack `1`), output offset bounded by the root length `⌈|as|/2⌉`, and no
disjointness requirement between input and output. -/
theorem twin_usqrtC_explicit (b a : ℕ) (hb : 8 ≤ b) (ha : 2 ≤ a) (Z v k oa o : ℕ) (as : List ℕ)
    (hba : b + a < 2 ^ Z) (hk : k + (GenX.usqrtC k as).val.1.length + 1 < 2 ^ (Z + 1))
    (hoa : oa + as.length < 2 ^ (Z + 1)) (ho : o + (as.length + 1) / 2 < 2 ^ (Z + 1))
    (has : ∀ x ∈ as, x < 2 ^ (Z + 1)) :
    Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = as.length ∧ s.reg (b + 2) = oa ∧
        s.reg (b + 3) = o ∧ Word s oa as)
      (sqrtP b a) (GenX.usqrtC k as) Prod.fst o Prod.snd
      (24000 * ((GenX.usqrtC k as).val.1.length + as.length + 1) * (v + cB Z)) := by
  apply twin_of
  intro e kr B tab s hc hpre
  obtain ⟨h0, h1, h2, h3, hA⟩ := hpre
  obtain ⟨hbn, _, hY⟩ := names_ok hb ha hba
  have han := arr8_ok hb ha hba
  rw [GenX.usqrtC_val] at hk ⊢
  obtain ⟨s', st, p1, p2, p3, p4⟩ := sqrtP_spec (Y := Z + 1) (ECtx.up hc) hb ha hbn han hY h0 h1 h2 h3 hA has hk
    hoa ho
  refine ⟨s', st.mono ?_, p1, p2, p3, p4⟩
  have hu := U_le Z v
  have hG := GenX.usqrtG_length k as
  simp only
  rw [hG]
  generalize as.length = n
  generalize U (Z + 1 + 1) v = u at hu ⊢
  generalize v + cB Z = w at hu ⊢
  obtain ⟨m, hm⟩ : ∃ m, (n + 1) / 2 = m := ⟨_, rfl⟩
  rw [hm]
  have hsq : (m + 1) * (m + 1) ≤ 2 + m * (9 * (m + 1) + 12) + n + 1 := by nlinarith
  calc (m + 1) * ((m + 1) * (800 * u)) ≤ (m + 1) * ((m + 1) * (800 * (30 * w))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
    _ = 24000 * ((m + 1) * (m + 1)) * w := by ring
    _ ≤ 24000 * (2 + m * (9 * (m + 1) + 12) + n + 1) * w :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq)

end B1b

end IBC

end LinearQuerySynthesis
