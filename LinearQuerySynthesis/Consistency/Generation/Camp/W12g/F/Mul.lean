import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.SqrtP
--

set_option autoImplicit false

/-!
`mulP b a`: the accumulator `replicate W z0` in array `a`, then one `mstep` per bit `b_j` of `bs` (register
`b + 19 = j`): the operand `replicate j z0 ++ range' k (W - j)` in `a + 1`, the AND gates of `as.take (W - j)` with
`b_j` (`andL`), the adder of the accumulator and the operand (sum to `a + 2`), the sum copied back to `a`; finally
the accumulator copied to `arr 1` at `o`. The input words are only read, so they may overlap the output.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace B1b

open Exec Gen SLC Refined Refined.XC RandomSubcubic

local infixr:60 " ⨾ " => Prog.seq

def mrow1 (b : ℕ) : Prog :=
  .ins (.op .sub (.reg (b + 20)) (.reg (b + 1)) (.reg (b + 19))) ⨾
  .ins (.mov (.reg (b + 9)) (.reg (b + 19))) ⨾
  .ins (.mov (.reg (b + 12)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 13)) (.reg (b + 2)))

def mrow2 (b : ℕ) : Prog :=
  .ins (.mov (.reg (b + 9)) (.reg (b + 20))) ⨾
  .ins (.mov (.reg (b + 12)) (.reg (b + 19))) ⨾
  .ins (.mov (.reg (b + 13)) (.reg b))

def mrow3 (b : ℕ) : Prog :=
  .ins (.op .add (.reg (b + 21)) (.reg (b + 4)) (.reg (b + 19))) ⨾
  .ins (.mov (.reg (b + 15)) (.idx 1 (b + 21))) ⨾
  .ins (.mov (.reg (b + 9)) (.reg (b + 20))) ⨾
  .ins (.mov (.reg (b + 10)) (.reg (b + 3)))

def mrow4 (b : ℕ) : Prog :=
  .ins (.mov (.reg (b + 9)) (.reg (b + 1))) ⨾
  .ins (.mov (.reg (b + 10)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 11)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 12)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 15)) (.reg (b + 2)))

def mrow5 (b : ℕ) : Prog :=
  .ins (.mov (.reg (b + 9)) (.reg (b + 1))) ⨾
  .ins (.mov (.reg (b + 10)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 12)) (.imm 0))

/-- **One row of the schoolbook product** (register `b + 19` holds the row `j`). -/
def mstep (b a : ℕ) : Prog :=
  mrow1 b ⨾ fillL b (a + 1) 0 ⨾ mrow2 b ⨾ fillL b (a + 1) 1 ⨾ mrow3 b ⨾ andL b 1 ⨾ mrow4 b ⨾
    addL b a (a + 1) (a + 2) ⨾ mrow5 b ⨾ cpyL b (a + 2) a ⨾
    .ins (.op .add (.reg (b + 19)) (.reg (b + 19)) (.imm 1))

theorem mstep_wr {b a r : ℕ} (hr : (r < b + 6 ∧ r ≠ b) ∨ r = b + 22) : r ∉ (mstep b a).wregs := by
  simp [mstep, mrow1, mrow2, mrow3, mrow4, mrow5, fillL, fillB, andL, andB, gate2M, addL, addB, cpyL, cpyB,
    gseq, relM, incM, emitG, Prog.block, Prog.wregs, Ins.wregs, Dst.wregs]
  omega

theorem mstep_warr {b a A : ℕ} (h0 : A ≠ a) (h1 : A ≠ a + 1) (h2 : A ≠ a + 2) : A ∉ (mstep b a).warrs := by
  simp [mstep, mrow1, mrow2, mrow3, mrow4, mrow5, fillL, fillB, andL, andB, gate2M, addL, addB, cpyL, cpyB,
    gseq, relM, incM, emitG, Prog.block, Prog.warrs, Ins.warrs, Dst.arrs]
  omega

theorem mstep_spec {Y v kr B b a W z0 oa ob j kc bj : ℕ} {tab : ℕ → ℕ} {e : Bool} {as acc : List ℕ} {s : St}
    (hc : ECtx Y s v kr B tab e) (hb8 : 8 ≤ b) (ha2 : 2 ≤ a) (hbn : b + 40 < 2 ^ (Y + 1))
    (han : a + 4 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hW : as.length = W) (hacc : acc.length = W) (hj : j < W)
    (h1 : s.reg (b + 1) = W) (h2 : s.reg (b + 2) = z0) (h3 : s.reg (b + 3) = oa) (h4 : s.reg (b + 4) = ob)
    (h19 : s.reg (b + 19) = j) (hk : s.reg b = kc) (hA : Hd s 1 oa as) (hbj : s.arr 1 (ob + j) = bj)
    (hR : Hd s a 0 acc) (has : ∀ x ∈ as, x < 2 ^ Y) (hbjv : bj < 2 ^ Y) (haccv : ∀ x ∈ acc, x < 2 ^ Y)
    (hz0 : z0 + W < 2 ^ Y) (hkc : kc + ((W - j) + 5 * W) < 2 ^ Y) (hoa : oa + W < 2 ^ Y)
    (hob : ob + W < 2 ^ Y) :
    ∃ s', Step (mstep b a) s s' ((W + 1) * (150 * U (Y + 1) v)) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (mulStep W z0 as kc acc j bj).1 ∧
      s'.reg b = ((kc + ((W - j) + 5 * W) : ℕ) : ℤ) ∧ s'.reg (b + 19) = ((j + 1 : ℕ) : ℤ) ∧
      Hd s' a 0 (mulStep W z0 as kc acc j bj).2 ∧ (∀ x ∈ (mulStep W z0 as kc acc j bj).2, x < 2 ^ Y) ∧
      s'.arr 1 = s.arr 1 ∧ ECtx Y s' v kr B tab e := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Y
  obtain ⟨d, hd⟩ : ∃ d, W - j = d := ⟨_, rfl⟩
  have hjd : j + d = W := by omega
  rw [hd] at hkc ⊢
  have htk : (as.take d).length = d := by rw [List.length_take, hW]; omega
  -- the first block: `W - j`, the zero fill's count, start and value
  obtain ⟨s6, st6, hs6⟩ := Step.ex
    ((stSubR (Z := Y) (v := v) (d := b + 20) (x := b + 1) (y := b + 19) (n := W) (m := j) (s := s) (by omega)
      (by omega) (by omega) h1 h19 (by omega) (by omega)).seq
    ((stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 19) (n := j) (by omega) (by omega) (by ags; exact h19)
      (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 0) (by omega) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 13) (x := b + 2) (n := z0) (by omega) (by omega) (by ags; exact h2)
      (by omega)))))
  have G6 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → r ≠ b + 20 → s6.reg r = s.reg r := by
    intro r hr h20; rw [hs6]; ags
  -- `replicate j z0` into `a + 1`
  obtain ⟨s7, st7, w7, o7⟩ := fillL_spec (Y := Y) (v := v) (b := b) (A := a + 1) (d := 0) (n := j) (p := 0)
    (x := z0) (s := s6) (by omega) hbn (by omega) (by rw [hs6]; ags) (by rw [hs6]; ags) (by rw [hs6]; ags)
    (by omega) (by omega)
  have G7 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → r ≠ b + 20 → s7.reg r = s.reg r :=
    fun r hr h20 => (Step.reg_fr st7 (fillL_wr hr)).trans (G6 r hr h20)
  have v7_20 : s7.reg (b + 20) = d := by rw [Step.reg_fr st7 (fillL_wr (by omega)), hs6]; ags; rw [hd]
  -- the second block, then `range' kc d` into `a + 1` from `j`
  obtain ⟨s10, st10, hs10⟩ := Step.ex
    ((stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 20) (n := d) (s := s7) (by omega) (by omega) v7_20
      (by omega)).seq
    ((stMovR (Z := Y) (v := v) (d := b + 12) (x := b + 19) (n := j) (by omega) (by omega)
      (by ags; rw [G7 _ (by omega) (by omega)]; exact h19) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 13) (x := b) (n := kc) (by omega) (by omega)
      (by ags; rw [G7 _ (by omega) (by omega)]; exact hk) (by omega))))
  obtain ⟨s11, st11, w11, o11⟩ := fillL_spec (Y := Y) (v := v) (b := b) (A := a + 1) (d := 1) (n := d) (p := j)
    (x := kc) (s := s10) (by omega) hbn le_rfl (by rw [hs10]; ags) (by rw [hs10]; ags) (by rw [hs10]; ags)
    (by omega) (by omega)
  have G11 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → r ≠ b + 20 → s11.reg r = s.reg r := by
    intro r hr h20; rw [Step.reg_fr st11 (fillL_wr hr), hs10]; ags; exact G7 r hr h20
  have v11_20 : s11.reg (b + 20) = d := by rw [Step.reg_fr st11 (fillL_wr (by omega)), hs10]; ags; exact v7_20
  have hO11 : Hd s11 (a + 1) 0 (List.replicate j z0 ++ List.range' kc d) := by
    refine Hd.append_iff.2 ⟨?_, ?_⟩
    · rw [← range'_zero_step]
      exact w7.1.congr (fun t _ h2' => by
        rw [w11.2.1 t (Or.inl (by simp only [List.length_range'] at h2'; omega)), hs10]; ags)
    · rw [List.length_replicate, Nat.zero_add]; exact w11.1
  have hA11 : ∀ A, A ≠ a + 1 → s11.arr A = s.arr A := by
    intro A hA'; rw [w11.2.2 A hA', hs10]; ags; rw [w7.2.2 A hA', hs6]; ags
  -- the third block: the bit `b_j`, the AND's count and pointer
  obtain ⟨s13, st13, hs13⟩ := Step.ex
    ((stAddR (Z := Y) (v := v) (d := b + 21) (x := b + 4) (y := b + 19) (n := ob) (m := j) (s := s11) (by omega)
      (by omega) (by omega) (by rw [G11 _ (by omega) (by omega)]; exact h4)
      (by rw [G11 _ (by omega) (by omega)]; exact h19) (by omega)).seq
    ((stLoad (Z := Y) (v := v) (d := b + 15) (A := 1) (r := b + 21) (i := ob + j) (x := bj) (by omega) (by omega)
      (by omega) (by ags) (by omega) (by ags; rw [hA11 1 (by omega)]; exact hbj) hbjv).seq
    ((stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 20) (n := d) (by omega) (by omega) (by ags; exact v11_20)
      (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 10) (x := b + 3) (n := oa) (by omega) (by omega)
      (by ags; rw [G11 _ (by omega) (by omega)]; exact h3) (by omega)))))
  have hc13 : ECtx Y s13 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc
    (fun r hr => by rw [hs13]; ags; exact G11 r (by omega) (by omega)) (by rw [hs13]; ags; exact hA11 0 (by omega))
  -- the AND gates
  obtain ⟨s14, st14, o14, a14, k14, hc14⟩ := andL_spec (Y := Y) (v := v) (b := b) (A := 1) (p := oa) (k := kc)
    (w := bj) (l := as.take d) (s := s13) hc13 hb8 hbn hY (by omega) (by rw [hs13, htk]; ags) (by rw [hs13]; ags)
    ((hA.take d).congr (fun t _ _ => by rw [hs13]; ags; rw [hA11 1 (by omega)]))
    (fun y hy => has y (List.mem_of_mem_take hy)) (by rw [htk]; omega) (by rw [hs13]; ags) hbjv
    (by rw [hs13]; ags; rw [G11 _ (by omega) (by omega)]; exact hk) (by rw [htk]; omega)
  rw [htk] at k14
  have G14 : ∀ r, r ≠ b → (r < b + 6 ∨ b + 19 ≤ r) → r ≠ b + 20 → r ≠ b + 21 → s14.reg r = s.reg r := by
    intro r h0 hr h20 h21; rw [Step.reg_fr st14 (andL_wr h0 hr), hs13]; ags; exact G11 r hr h20
  -- the fourth block: the adder's count, pointers and carry
  obtain ⟨s17, st17, hs17⟩ := Step.ex
    ((stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 1) (n := W) (s := s14) (by omega) (by omega)
      (by rw [G14 _ (by omega) (by omega) (by omega) (by omega)]; exact h1) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 10) (j := 0) (by omega) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 11) (j := 0) (by omega) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 0) (by omega) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 15) (x := b + 2) (n := z0) (by omega) (by omega)
      (by ags; rw [G14 _ (by omega) (by omega) (by omega) (by omega)]; exact h2) (by omega))))))
  have hc17 : ECtx Y s17 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc14 (fun r hr => by rw [hs17]; ags) (by rw [hs17]; ags)
  have hA17 : ∀ A, A ≠ a + 1 → s17.arr A = s.arr A := by
    intro A hA'; rw [hs17]; ags; rw [a14, hs13]; ags; exact hA11 A hA'
  have eO : acc.length = (List.replicate j z0 ++ List.range' kc d).length := by simp; omega
  -- the adder
  obtain ⟨s18, st18, o18, w18, k18, c18, hc18⟩ := addL_spec (Y := Y) (v := v) (b := b) (A1 := a) (A2 := a + 1)
    (A3 := a + 2) (p := 0) (p' := 0) (q := 0) (k := kc + d) (c := z0) (as := acc)
    (bs := List.replicate j z0 ++ List.range' kc d) (s := s17) hc17 hb8 hbn hY (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) eO (by rw [hs17, hacc]; ags) (by rw [hs17]; ags) (by rw [hs17]; ags)
    (by rw [hs17]; ags) (hR.congr (fun t _ _ => by rw [hA17 a (by omega)]))
    (hO11.congr (fun t _ _ => by rw [hs17]; ags; rw [a14, hs13]; ags)) haccv
    (by
      intro y hy
      rw [List.mem_append] at hy
      rcases hy with hy | hy
      · rw [List.eq_of_mem_replicate hy]; omega
      · have := mem_range'_lt hy; omega)
    (by rw [hs17]; ags) (by omega) (by rw [hs17]; ags; exact k14) (by rw [hacc]; omega) (by rw [hacc]; omega)
    (by rw [hacc]; omega) (by rw [hacc]; omega)
  rw [hacc] at k18
  have G18 : ∀ r, r ≠ b → (r < b + 6 ∨ b + 19 ≤ r) → r ≠ b + 20 → r ≠ b + 21 → s18.reg r = s.reg r := by
    intro r h0 hr h20 h21; rw [Step.reg_fr st18 (addL_wr h0 hr), hs17]; ags; exact G14 r h0 hr h20 h21
  set S := addSum (kc + d) acc (List.replicate j z0 ++ List.range' kc d) z0 with hS
  have hSlen : S.length = W := by rw [hS, addSum_length _ _ _ _ eO, hacc]
  have hSv : ∀ y ∈ S, y < kc + (d + 5 * W) := by
    intro y hy
    have := addSum_lt (kc + d) acc (List.replicate j z0 ++ List.range' kc d) z0 eO y hy
    rw [hacc] at this; omega
  -- the fifth block, then the sum copied back to `a`
  obtain ⟨s21, st21, hs21⟩ := Step.ex
    ((stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 1) (n := W) (s := s18) (by omega) (by omega)
      (by rw [G18 _ (by omega) (by omega) (by omega) (by omega)]; exact h1) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 10) (j := 0) (by omega) (by omega)).seq
    (stSetI (Z := Y) (v := v) (d := b + 12) (j := 0) (by omega) (by omega))))
  obtain ⟨s22, st22, w22, o22⟩ := cpyL_spec (Y := Y) (v := v) (b := b) (A1 := a + 2) (A3 := a) (p := 0) (q := 0)
    (l := S) (s := s21) (by omega) (by omega) hbn (by omega) (by rw [hs21, hSlen]; ags) (by rw [hs21]; ags)
    (by rw [hs21]; ags) (w18.1.congr (fun t _ _ => by rw [hs21]; ags)) (fun y hy => by have := hSv y hy; omega)
    (by rw [hSlen]; omega) (by rw [hSlen]; omega)
  have F22 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s22.reg r = s21.reg r := fun r hr => Step.reg_fr st22 (cpyL_wr hr)
  have st23 := stAddI (Z := Y) (v := v) (d := b + 19) (x := b + 19) (n := j) (j := 1) (s := s22) (by omega)
    (by omega)
    (by rw [F22 _ (by omega), hs21]; ags; rw [G18 _ (by omega) (by omega) (by omega) (by omega)]; exact h19)
    (by omega)
  refine ⟨_, (st6.seq (st7.seq (st10.seq (st11.seq (st13.seq (st14.seq (st17.seq (st18.seq (st21.seq
    (st22.seq st23)))))))))).mono ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htk, hacc, hSlen]
    have hjdU : (j + d) * U (Y + 1) v = W * U (Y + 1) v := by rw [hjd]
    linarith only [hjdU, Nat.zero_le (j * U (Y + 1) v), Nat.zero_le (d * U (Y + 1) v),
      Nat.zero_le (W * U (Y + 1) v), Nat.zero_le (U (Y + 1) v)]
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, o22, hs21]; ags
    rw [o18, hs17]; ags
    rw [o14, hs13]; ags
    rw [o11, hs10]; ags
    rw [o7, hs6]; ags
    simp only [mulStep, hd, _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append, List.append_assoc]
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), F22 _ (by omega), hs21]; ags; rw [k18]; omega
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · simp only [mulStep, hd]
    exact w22.1.congr (fun t _ _ => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr])
  · simp only [mulStep, hd]
    intro y hy
    have := hSv y hy
    omega
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, w22.2.2 1 (by omega), hs21]; ags; rw [w18.2.2 1 (by omega), hA17 1 (by omega)]
  · exact ECtx.setReg (_root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc18 (fun r hr => by rw [F22 _ (by omega), hs21]; ags)
      (by rw [w22.2.2 0 (by omega), hs21]; ags)) (by omega) _

end B1b

end IBC

end LinearQuerySynthesis
