import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.Common
--

set_option autoImplicit false

/-!
`divP b a`: the negated divisor (`notL`), the constants `1`, `0`, the word `nbs ++ [one] = range' k (n + 1)` in
array `a + 1`, the remainder `rs = replicate n zr` in array `a` from `1`, then one `dstep` per dividend wire from the
top: the wire into `a[0]`, the adder (`addL`, sum to `a + 2`), the multiplexer (`muxL`, output to `a + 3`), the quotient
wire to `arr 1 (o + i)`, the new remainder copied back to `a[1..]`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace B1b

open Exec Gen SLC Refined Refined.XC RandomSubcubic

local infixr:60 " ⨾ " => Prog.seq

/-! ### One division step -/

def dseg1 (b a : ℕ) : Prog :=
  .ins (.op .sub (.reg (b + 20)) (.reg (b + 20)) (.imm 1)) ⨾
  .ins (.op .add (.reg (b + 21)) (.reg (b + 2)) (.reg (b + 20))) ⨾
  .ins (.mov (.reg (b + 13)) (.idx 1 (b + 21))) ⨾
  .ins (.mov (.reg (b + 12)) (.imm 0)) ⨾
  .ins (.mov (.idx a (b + 12)) (.reg (b + 13))) ⨾
  .ins (.mov (.reg (b + 10)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 11)) (.imm 0)) ⨾
  .ins (.op .add (.reg (b + 15)) (.reg (b + 19)) (.reg (b + 1))) ⨾
  .ins (.op .add (.reg (b + 9)) (.reg (b + 1)) (.imm 1))

def dseg2 (b : ℕ) : Prog :=
  .ins (.mov (.reg (b + 10)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 11)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 12)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 9)) (.reg (b + 1)))

def dseg3 (b : ℕ) : Prog :=
  .ins (.op .add (.reg (b + 21)) (.reg (b + 4)) (.reg (b + 20))) ⨾
  .ins (.mov (.idx 1 (b + 21)) (.reg (b + 15))) ⨾
  .ins (.mov (.reg (b + 10)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 12)) (.imm 1)) ⨾
  .ins (.mov (.reg (b + 9)) (.reg (b + 1)))

/-- **One step of restoring division** (register `b + 20` counts the dividend wires down). -/
def dstep (b a : ℕ) : Prog :=
  dseg1 b a ⨾ addL b a (a + 1) (a + 2) ⨾ dseg2 b ⨾ muxL b (a + 2) a (a + 3) ⨾ dseg3 b ⨾ cpyL b (a + 3) a

theorem dstep_wr {b a r : ℕ} (hr : (r < b + 6 ∧ r ≠ b) ∨ r = b + 19) : r ∉ (dstep b a).wregs := by
  simp [dstep, dseg1, dseg2, dseg3, addL, addB, muxL, muxB, cpyL, cpyB, gseq, gate2M, relM, incM, emitG,
    Prog.block, Prog.wregs, Ins.wregs, Dst.wregs]
  omega

theorem dstep_warr {b a A : ℕ} (h1 : A ≠ 1) (h2 : A ≠ a) (h3 : A ≠ a + 2) (h4 : A ≠ a + 3) :
    A ∉ (dstep b a).warrs := by
  simp [dstep, dseg1, dseg2, dseg3, addL, addB, muxL, muxB, cpyL, cpyB, gseq, gate2M, relM, incM, emitG,
    Prog.block, Prog.warrs, Ins.warrs, Dst.arrs]
  omega

theorem dstep_spec {Y v kr B b a n oa o k0 kc i : ℕ} {tab : ℕ → ℕ} {e : Bool} {as rs : List ℕ} {s : St}
    (hc : ECtx Y s v kr B tab e) (hb8 : 8 ≤ b) (ha2 : 2 ≤ a) (hbn : b + 40 < 2 ^ (Y + 1))
    (han : a + 4 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hn : as.length = n) (hrs : rs.length = n) (hi : i < n)
    (h1 : s.reg (b + 1) = n) (h2 : s.reg (b + 2) = oa) (h4 : s.reg (b + 4) = o) (h19 : s.reg (b + 19) = k0)
    (h20 : s.reg (b + 20) = ((i + 1 : ℕ) : ℤ)) (hk : s.reg b = kc) (hA : Hd s 1 oa as) (hR : Hd s a 1 rs)
    (hO : Hd s (a + 1) 0 (List.range' k0 n ++ [k0 + n])) (has : ∀ x ∈ as, x < 2 ^ Y)
    (hrv : ∀ x ∈ rs, x < 2 ^ Y) (hk0 : k0 + n < 2 ^ Y) (hkc : kc + (8 * n + 5) < 2 ^ Y)
    (hoa : oa + n < 2 ^ Y) (ho : o + n < 2 ^ Y) :
    ∃ s', Step (dstep b a) s s' ((n + 1) * (230 * U (Y + 1) v)) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (stepG kc (as.getD i 0) (k0 + n) rs (List.range' k0 n)) ∧
      s'.reg b = ((kc + (8 * n + 5) : ℕ) : ℤ) ∧ s'.reg (b + 20) = (i : ℤ) ∧
      Hd s' a 1 (stepR kc (as.getD i 0) (k0 + n) rs (List.range' k0 n)) ∧
      s'.arr 1 (o + i) = ((XC.stepC kc (as.getD i 0) (k0 + n) rs (List.range' k0 n) : ℕ) : ℤ) ∧
      (∀ t, t ≠ o + i → s'.arr 1 t = s.arr 1 t) ∧ ECtx Y s' v kr B tab e := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Y
  have hxv : as.getD i 0 < 2 ^ Y := getD_lt has (pos_pow Y) i
  -- the first block: the dividend wire into `a[0]`, the adder's pointers, carry and count
  obtain ⟨s9, st9, hs9⟩ := Step.ex
    ((stSubI (Z := Y) (v := v) (d := b + 20) (x := b + 20) (n := i + 1) (j := 1) (s := s) (by omega) (by omega)
      h20 (by omega) (by omega)).seq
    ((stAddR (Z := Y) (v := v) (d := b + 21) (x := b + 2) (y := b + 20) (n := oa) (m := i) (by omega) (by omega)
      (by omega) (by ags; exact h2) (by ags; simp) (by omega)).seq
    ((stLoad (Z := Y) (v := v) (d := b + 13) (A := 1) (r := b + 21) (i := oa + i) (x := as.getD i 0) (by omega)
      (by omega) (by omega) (by ags) (by omega) (by ags; exact hA i (by omega)) hxv).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 0) (by omega) (by omega)).seq
    ((stStore (Z := Y) (v := v) (A := a) (r := b + 12) (x := b + 13) (i := 0) (n := as.getD i 0) (by omega)
      (by omega) (by omega) (by ags) (by omega) (by ags) hxv).seq
    ((stSetI (Z := Y) (v := v) (d := b + 10) (j := 0) (by omega) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 11) (j := 0) (by omega) (by omega)).seq
    ((stAddR (Z := Y) (v := v) (d := b + 15) (x := b + 19) (y := b + 1) (n := k0) (m := n) (by omega) (by omega)
      (by omega) (by ags; exact h19) (by ags; exact h1) (by omega)).seq
    (stAddI (Z := Y) (v := v) (d := b + 9) (x := b + 1) (n := n) (j := 1) (by omega) (by omega)
      (by ags; exact h1) (by omega))))))))))
  have hc9 : ECtx Y s9 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc (fun r hr => by rw [hs9]; ags) (by rw [hs9]; ags)
  have hd9 : Hd s9 a 0 (as.getD i 0 :: rs) :=
    Hd.cons_iff.2 ⟨by rw [hs9]; ags, hR.congr (fun t ht1 _ => by rw [hs9]; ags)⟩
  have e1 : (as.getD i 0 :: rs).length = n + 1 := by simp [hrs]
  -- the adder
  obtain ⟨s10, st10, o10, w10, k10, c10, hc10⟩ := addL_spec (Y := Y) (v := v) (b := b) (A1 := a) (A2 := a + 1)
    (A3 := a + 2) (p := 0) (p' := 0) (q := 0) (k := kc) (c := k0 + n) (as := as.getD i 0 :: rs)
    (bs := List.range' k0 n ++ [k0 + n]) (s := s9) hc9 hb8 hbn hY (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simp [hrs]) (by rw [hs9, e1]; ags) (by rw [hs9]; ags) (by rw [hs9]; ags)
    (by rw [hs9]; ags) hd9 (hO.congr (fun t _ _ => by rw [hs9]; ags))
    (by
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      exacts [hxv, hrv y hy])
    (by
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · have := mem_range'_lt hy; omega
      · omega)
    (by rw [hs9]; ags) (by omega) (by rw [hs9]; ags; exact hk) (by rw [e1]; omega) (by rw [e1]; omega)
    (by rw [e1]; omega) (by rw [e1]; omega)
  have F10 : ∀ r, r ≠ b → (r < b + 6 ∨ b + 19 ≤ r) → s10.reg r = s9.reg r :=
    fun r h0 hr => Step.reg_fr st10 (addL_wr h0 hr)
  have v10_1 : s10.reg (b + 1) = n := by rw [F10 _ (by omega) (by omega), hs9]; ags; exact h1
  set S := addSum kc (as.getD i 0 :: rs) (List.range' k0 n ++ [k0 + n]) (k0 + n) with hS
  set C := addCarry kc (as.getD i 0 :: rs) (List.range' k0 n ++ [k0 + n]) (k0 + n) with hC
  have hSlen : S.length = n + 1 := by rw [hS, addSum_length _ _ _ _ (by simp [hrs]), e1]
  have hTlen : (S.take n).length = n := by rw [List.length_take, hSlen]; omega
  have hT2len : ((as.getD i 0 :: rs).take n).length = n := by rw [List.length_take, e1]; omega
  have hCv : C < 2 ^ Y := by
    rcases addCarry_mem kc (as.getD i 0 :: rs) (List.range' k0 n ++ [k0 + n]) (k0 + n) with h | ⟨_, h⟩
    · rw [hC, h]; exact hk0
    · rw [addW_length _ _ _ _ (by simp [hrs]), e1] at h; rw [hC]; omega
  -- the second block: the multiplexer's pointers and count
  obtain ⟨s14, st14, hs14⟩ := Step.ex
    ((stSetI (Z := Y) (v := v) (d := b + 10) (j := 0) (s := s10) (by omega) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 11) (j := 0) (by omega) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 0) (by omega) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 1) (n := n) (by omega) (by omega) (by ags; exact v10_1)
      (by omega)))))
  have hc14 : ECtx Y s14 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc10 (fun r hr => by rw [hs14]; ags) (by rw [hs14]; ags)
  -- the multiplexer
  obtain ⟨s15, st15, o15, w15, k15, c15, hc15⟩ := muxL_spec (Y := Y) (v := v) (b := b) (A1 := a + 2) (A2 := a)
    (A3 := a + 3) (p := 0) (p' := 0) (q := 0) (k := kc + 5 * (n + 1)) (c := C) (as := S.take n)
    (bs := (as.getD i 0 :: rs).take n) (s := s14) hc14 hb8 hbn hY (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [hTlen, hT2len]) (by rw [hs14, hTlen]; ags) (by rw [hs14]; ags)
    (by rw [hs14]; ags) (by rw [hs14]; ags) ((w10.1.take n).congr (fun t _ _ => by rw [hs14]; ags))
    ((hd9.take n).congr (fun t _ _ => by rw [hs14]; ags; rw [w10.2.2 a (by omega)]))
    (by
      intro y hy
      have := addSum_lt kc (as.getD i 0 :: rs) (List.range' k0 n ++ [k0 + n]) (k0 + n) (by simp [hrs]) y
        (List.mem_of_mem_take hy)
      rw [e1] at this; omega)
    (by
      intro y hy
      have hy' := List.mem_of_mem_take hy
      simp only [List.mem_cons] at hy'
      rcases hy' with rfl | hy'
      exacts [hxv, hrv y hy'])
    (by rw [hs14]; ags; rw [c10]) hCv (by rw [hs14]; ags; rw [k10, e1]) (by rw [hTlen]; omega)
    (by rw [hTlen]; omega) (by rw [hTlen]; omega) (by rw [hTlen]; omega)
  have F15 : ∀ r, r ≠ b → (r < b + 6 ∨ b + 19 ≤ r) → s15.reg r = s14.reg r :=
    fun r h0 hr => Step.reg_fr st15 (muxL_wr h0 hr)
  have G15 : ∀ r, r ≠ b → r < b + 6 ∨ b + 19 ≤ r → r ≠ b + 9 → r ≠ b + 10 → r ≠ b + 11 → r ≠ b + 12 →
      s15.reg r = s9.reg r := by
    intro r h0 hr h9 h10 h11 h12
    rw [F15 r h0 hr, hs14]; ags; exact F10 r h0 hr
  set M := muxOut (kc + 5 * (n + 1)) (S.take n) ((as.getD i 0 :: rs).take n) with hM
  have hMlen : M.length = n := by rw [hM, muxOut_length _ _ _ (by rw [hTlen, hT2len]), hTlen]
  have v15_4 : s15.reg (b + 4) = o := by
    rw [G15 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hs9]; ags; exact h4
  have v15_20 : s15.reg (b + 20) = i := by
    rw [G15 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hs9]; ags; simp
  have v15_1 : s15.reg (b + 1) = n := by
    rw [G15 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hs9]; ags; exact h1
  -- the third block: the quotient wire, the copy's pointers and count
  obtain ⟨s20, st20, hs20⟩ := Step.ex
    ((stAddR (Z := Y) (v := v) (d := b + 21) (x := b + 4) (y := b + 20) (n := o) (m := i) (s := s15) (by omega)
      (by omega) (by omega) v15_4 v15_20 (by omega)).seq
    ((stStore (Z := Y) (v := v) (A := 1) (r := b + 21) (x := b + 15) (i := o + i) (n := C) (by omega) (by omega)
      (by omega) (by ags) (by omega) (by ags; exact c15) hCv).seq
    ((stSetI (Z := Y) (v := v) (d := b + 10) (j := 0) (by omega) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 1) (by omega) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 1) (n := n) (by omega) (by omega)
      (by ags; exact v15_1)
      (by omega))))))
  -- the copy of the new remainder
  obtain ⟨s21, st21, w21, o21⟩ := cpyL_spec (Y := Y) (v := v) (b := b) (A1 := a + 3) (A3 := a) (p := 0) (q := 1)
    (l := M) (s := s20) (by omega) (by omega) hbn (by omega) (by rw [hs20, hMlen]; ags) (by rw [hs20]; ags)
    (by rw [hs20]; ags) (w15.1.congr (fun t _ _ => by rw [hs20]; ags))
    (by
      intro y hy
      have := (muxOut_bound _ _ _ y hy).2
      rw [hTlen] at this; omega)
    (by rw [hMlen]; omega) (by rw [hMlen]; omega)
  have F21 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s21.reg r = s20.reg r := fun r hr => Step.reg_fr st21 (cpyL_wr hr)
  refine ⟨s21, (st9.seq (st10.seq (st14.seq (st15.seq (st20.seq st21))))).mono ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, hTlen, hMlen]
    linarith only [Nat.zero_le (n * U (Y + 1) v), Nat.zero_le (U (Y + 1) v)]
  · rw [o21, hs20]; ags
    rw [o15, hs14]; ags
    rw [o10, hs9]; ags
    rw [List.append_assoc, ← _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append]
    simp only [stepG, stepA, XC.stepC, stepS, hrs, hS, hC]
  · rw [F21 _ (by omega), hs20]; ags; rw [k15, hTlen]; push_cast; ring
  · rw [F21 _ (by omega), hs20]; ags; exact v15_20
  · simp only [stepR, stepS, hrs]; exact w21.1
  · rw [w21.2.2 1 (by omega), hs20]; ags; simp only [XC.stepC, hC]
  · intro t ht
    rw [w21.2.2 1 (by omega), hs20]; ags
    rw [w15.2.2 1 (by omega), hs14]; ags
    rw [w10.2.2 1 (by omega), hs9]; ags
  · exact _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc15 (fun r hr => by rw [F21 _ (by omega), hs20]; ags)
      (by rw [w21.2.2 0 (by omega), hs20]; ags)

end B1b

end IBC

end LinearQuerySynthesis
