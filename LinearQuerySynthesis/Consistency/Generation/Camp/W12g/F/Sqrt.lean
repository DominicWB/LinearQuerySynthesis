import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.DivP
--

set_option autoImplicit false

/-!
Arrays: the remainder `lo:: hi:: rs` in `a` (`rs` from `2`), the word `range' k (|rs| + 2)` in `a + 1`, the sum in
`a + 2`, the multiplexer output in `a + 3`, the padded dividend `as ++ [zr]` in `a + 4`, and the word
`sqT one zr rs qs = one:: zr:: qs ++ [zr]` in `a + 5` at the loop counter `i + 1`; one step moves it to `i`.
Registers: `b + 19 = one`, `b + 20` the loop counter, `b + 21` scratch, `b + 23 = m`, `b + 24 = zr`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace B1b

open Exec Gen SLC Refined Refined.XC RandomSubcubic

local infixr:60 " ⨾ " => Prog.seq

theorem arr_setArr_idx (s : St) {A i j : ℕ} (x : ℤ) (h : j = i) : (s.setArr A i x).arr A j = x := by
  subst h; exact _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self s A j x

/-- `ags` with a stored cell read at an index equal (by `omega`) to the store's. -/
syntax "agz" : tactic
macro_rules
  | `(tactic| agz) =>
    `(tactic| simp (config := { failIfUnchanged := false }) (disch := omega) only [reg_set_ne, reg_set_self,
      reg_setArr, arr_set, out_set, out_setArr, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_ne, arr_setArr_idx, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other])

theorem arr8_ok {Z b a : ℕ} (hb : 8 ≤ b) (ha : 2 ≤ a) (hba : b + a < 2 ^ Z) : a + 8 < 2 ^ (Z + 1 + 1) := by
  have h16 := pow_ge16 hb ha hba
  have e : 2 ^ (Z + 1 + 1) = 4 * 2 ^ Z := by ring
  omega

theorem sqT_eq {one zr : ℕ} {rs qs : List ℕ} (h : rs.length = qs.length + 1) :
    sqT one zr rs qs = one :: zr :: (qs ++ [zr]) := by
  simp [sqT, h]

def sseg1 (b a : ℕ) : Prog :=
  .ins (.op .sub (.reg (b + 20)) (.reg (b + 20)) (.imm 1)) ⨾
  .ins (.op .add (.reg (b + 21)) (.reg (b + 20)) (.reg (b + 20))) ⨾
  .ins (.mov (.reg (b + 13)) (.idx (a + 4) (b + 21))) ⨾
  .ins (.mov (.reg (b + 12)) (.imm 0)) ⨾
  .ins (.mov (.idx a (b + 12)) (.reg (b + 13))) ⨾
  .ins (.op .add (.reg (b + 21)) (.reg (b + 21)) (.imm 1)) ⨾
  .ins (.mov (.reg (b + 13)) (.idx (a + 4) (b + 21))) ⨾
  .ins (.mov (.reg (b + 12)) (.imm 1)) ⨾
  .ins (.mov (.idx a (b + 12)) (.reg (b + 13))) ⨾
  .ins (.op .add (.reg (b + 9)) (.reg (b + 23)) (.imm 3)) ⨾
  .ins (.mov (.reg (b + 12)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 13)) (.reg b))

def sseg2 (b : ℕ) : Prog :=
  .ins (.op .add (.reg (b + 10)) (.reg (b + 20)) (.imm 1)) ⨾
  .ins (.op .add (.reg (b + 9)) (.reg (b + 23)) (.imm 3))

def sseg3 (b : ℕ) : Prog :=
  .ins (.mov (.reg (b + 10)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 11)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 12)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 15)) (.reg (b + 19))) ⨾
  .ins (.op .add (.reg (b + 9)) (.reg (b + 23)) (.imm 3))

def sseg4 (b : ℕ) : Prog :=
  .ins (.mov (.reg (b + 10)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 11)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 12)) (.imm 0)) ⨾
  .ins (.op .add (.reg (b + 9)) (.reg (b + 23)) (.imm 1))

def sseg5 (b a : ℕ) : Prog :=
  .ins (.op .add (.reg (b + 21)) (.reg (b + 20)) (.imm 2)) ⨾
  .ins (.mov (.idx (a + 5) (b + 21)) (.reg (b + 15))) ⨾
  .ins (.op .add (.reg (b + 21)) (.reg (b + 20)) (.imm 1)) ⨾
  .ins (.mov (.idx (a + 5) (b + 21)) (.reg (b + 24))) ⨾
  .ins (.mov (.idx (a + 5) (b + 20)) (.reg (b + 19))) ⨾
  .ins (.op .add (.reg (b + 21)) (.reg (b + 20)) (.reg (b + 23))) ⨾
  .ins (.op .add (.reg (b + 21)) (.reg (b + 21)) (.imm 2)) ⨾
  .ins (.mov (.idx (a + 5) (b + 21)) (.reg (b + 24))) ⨾
  .ins (.mov (.reg (b + 10)) (.imm 0)) ⨾
  .ins (.mov (.reg (b + 12)) (.imm 2)) ⨾
  .ins (.op .add (.reg (b + 9)) (.reg (b + 23)) (.imm 1))

/-- **One step of the square root** (register `b + 20` counts the pairs down). -/
def sstep (b a : ℕ) : Prog :=
  sseg1 b a ⨾ fillL b (a + 1) 1 ⨾ sseg2 b ⨾ notL b (a + 5) ⨾ sseg3 b ⨾ addL b a (a + 1) (a + 2) ⨾ sseg4 b ⨾
    muxL b (a + 2) a (a + 3) ⨾ sseg5 b a ⨾ cpyL b (a + 3) a

theorem sstep_wr {b a r : ℕ} (hr : (r < b + 6 ∧ r ≠ b) ∨ r = b + 19 ∨ r = b + 22 ∨ r = b + 23 ∨ r = b + 24) :
    r ∉ (sstep b a).wregs := by
  simp [sstep, sseg1, sseg2, sseg3, sseg4, sseg5, fillL, fillB, notL, notB, gate1M, addL, addB, muxL, muxB, cpyL,
    cpyB, gseq, gate2M, relM, incM, emitG, Prog.block, Prog.wregs, Ins.wregs, Dst.wregs]
  omega

theorem sstep_warr {b a A : ℕ} (h0 : A ≠ a) (h1 : A ≠ a + 1) (h2 : A ≠ a + 2) (h3 : A ≠ a + 3) (h5 : A ≠ a + 5) :
    A ∉ (sstep b a).warrs := by
  simp [sstep, sseg1, sseg2, sseg3, sseg4, sseg5, fillL, fillB, notL, notB, gate1M, addL, addB, muxL, muxB, cpyL,
    cpyB, gseq, gate2M, relM, incM, emitG, Prog.block, Prog.warrs, Ins.warrs, Dst.arrs]
  omega

set_option maxHeartbeats 1000000 in
theorem sstep_spec {Y v kr B b a m one zr kc i lo hi : ℕ} {tab : ℕ → ℕ} {e : Bool} {rs qs : List ℕ} {s : St}
    (hc : ECtx Y s v kr B tab e) (hb8 : 8 ≤ b) (ha2 : 2 ≤ a) (hbn : b + 40 < 2 ^ (Y + 1))
    (han : a + 8 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hrs : rs.length = m + 1) (hqs : qs.length = m) (him : i < m)
    (h19 : s.reg (b + 19) = one) (h20 : s.reg (b + 20) = ((i + 1 : ℕ) : ℤ)) (h23 : s.reg (b + 23) = m)
    (h24 : s.reg (b + 24) = zr) (hk : s.reg b = kc) (hlo : s.arr (a + 4) (2 * i) = lo)
    (hhi : s.arr (a + 4) (2 * i + 1) = hi) (hR : Hd s a 2 rs) (hQ : Hd s (a + 5) (i + 1) (sqT one zr rs qs))
    (hlov : lo < 2 ^ Y) (hhiv : hi < 2 ^ Y) (hone : one < 2 ^ Y) (hzr : zr < 2 ^ Y)
    (hrv : ∀ x ∈ rs, x < 2 ^ Y) (hqv : ∀ x ∈ qs, x < 2 ^ Y) (hkc : kc + (9 * m + 21) < 2 ^ Y)
    (hmY : 2 * m + 4 < 2 ^ Y) :
    ∃ s', Step (sstep b a) s s' ((m + 1) * (700 * U (Y + 1) v)) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (sqStepG kc lo hi one zr rs qs) ∧
      s'.reg b = ((kc + (9 * rs.length + 12) : ℕ) : ℤ) ∧ s'.reg (b + 20) = (i : ℤ) ∧
      Hd s' a 2 (sqStepR kc lo hi one rs) ∧
      Hd s' (a + 5) i (sqT one zr (sqStepR kc lo hi one rs) (sqStepQ kc lo hi one rs qs)) ∧
      (∀ x ∈ sqStepR kc lo hi one rs, x < 2 ^ Y) ∧ (∀ x ∈ sqStepQ kc lo hi one rs qs, x < 2 ^ Y) ∧
      ECtx Y s' v kr B tab e := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Y
  have hTe : sqT one zr rs qs = one :: zr :: (qs ++ [zr]) := sqT_eq (by omega)
  have hTl : (sqT one zr rs qs).length = rs.length + 2 := by rw [hTe]; simp [hqs, hrs]
  have eL : (lo :: hi :: rs).length = rs.length + 2 := by simp
  -- the first block: `lo`, `hi` into `a[0]`, `a[1]`; the fill's count, pointer and start
  obtain ⟨s12, st12, hs12⟩ := Step.ex
    ((stSubI (Z := Y) (v := v) (d := b + 20) (x := b + 20) (n := i + 1) (j := 1) (s := s) (by omega) (by omega)
      h20 (by omega) (by omega)).seq
    ((stAddR (Z := Y) (v := v) (d := b + 21) (x := b + 20) (y := b + 20) (n := i) (m := i) (by omega) (by omega)
      (by omega) (by ags; simp) (by ags; simp) (by omega)).seq
    ((stLoad (Z := Y) (v := v) (d := b + 13) (A := a + 4) (r := b + 21) (i := i + i) (x := lo) (by omega)
      (by omega) (by omega) (by ags) (by omega) (by ags; rw [← hlo]; congr 1; omega) hlov).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 0) (by omega) (by omega)).seq
    ((stStore (Z := Y) (v := v) (A := a) (r := b + 12) (x := b + 13) (i := 0) (n := lo) (by omega)
      (by omega) (by omega) (by ags) (by omega) (by ags) hlov).seq
    ((stAddI (Z := Y) (v := v) (d := b + 21) (x := b + 21) (n := i + i) (j := 1) (by omega) (by omega)
      (by ags) (by omega)).seq
    ((stLoad (Z := Y) (v := v) (d := b + 13) (A := a + 4) (r := b + 21) (i := i + i + 1) (x := hi) (by omega)
      (by omega) (by omega) (by ags) (by omega) (by ags; rw [← hhi]; congr 1; omega) hhiv).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 1) (by omega) (by omega)).seq
    ((stStore (Z := Y) (v := v) (A := a) (r := b + 12) (x := b + 13) (i := 1) (n := hi) (by omega)
      (by omega) (by omega) (by ags) (by omega) (by ags) hhiv).seq
    ((stAddI (Z := Y) (v := v) (d := b + 9) (x := b + 23) (n := m) (j := 3) (by omega) (by omega)
      (by ags; exact h23) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 0) (by omega) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 13) (x := b) (n := kc) (by omega) (by omega) (by ags; exact hk)
      (by omega)))))))))))))
  have hc12 : ECtx Y s12 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc (fun r hr => by rw [hs12]; ags) (by rw [hs12]; ags)
  have v12_19 : s12.reg (b + 19) = one := by rw [hs12]; ags; exact h19
  have v12_20 : s12.reg (b + 20) = i := by rw [hs12]; ags; simp
  have v12_23 : s12.reg (b + 23) = m := by rw [hs12]; ags; exact h23
  have v12_24 : s12.reg (b + 24) = zr := by rw [hs12]; ags; exact h24
  have hd12 : Hd s12 a 0 (lo :: hi :: rs) := by
    refine Hd.cons_iff.2 ⟨by rw [hs12]; agz, Hd.cons_iff.2 ⟨by rw [hs12]; agz, ?_⟩⟩
    exact hR.congr (fun t h1 _ => by rw [hs12]; agz)
  have hA12 : s12.arr (a + 5) = s.arr (a + 5) := by rw [hs12]; agz
  -- the word `range' kc (|rs| + 2)` into `a + 1`
  obtain ⟨s13, st13, w13, o13⟩ := fillL_spec (Y := Y) (v := v) (b := b) (A := a + 1) (d := 1) (n := rs.length + 2)
    (p := 0) (x := kc) (s := s12) (by omega) hbn le_rfl (by rw [hs12]; ags; omega) (by rw [hs12]; ags)
    (by rw [hs12]; ags) (by omega) (by omega)
  have F13 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s13.reg r = s12.reg r :=
    fun r hr => Step.reg_fr st13 (fillL_wr hr)
  have hc13 : ECtx Y s13 v kr B tab e :=
    _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc12 (fun r hr => Step.reg_fr st13 (fillL_wr (by omega))) (w13.2.2 0 (by omega))
  -- the second block: the negation's pointer and count
  obtain ⟨s15, st15, hs15⟩ := Step.ex
    ((stAddI (Z := Y) (v := v) (d := b + 10) (x := b + 20) (n := i) (j := 1) (s := s13) (by omega) (by omega)
      (by rw [F13 _ (by omega)]; exact v12_20) (by omega)).seq
    (stAddI (Z := Y) (v := v) (d := b + 9) (x := b + 23) (n := m) (j := 3) (by omega) (by omega)
      (by ags; rw [F13 _ (by omega)]; exact v12_23) (by omega)))
  have G15 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s15.reg r = s12.reg r := by
    intro r hr; rw [hs15]; ags; exact F13 r hr
  have hc15 : ECtx Y s15 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc13 (fun r hr => by rw [hs15]; ags) (by rw [hs15]; ags)
  have hA15 : s15.arr (a + 5) = s.arr (a + 5) := by
    rw [hs15]; ags; rw [w13.2.2 (a + 5) (by omega), hA12]
  -- the negation of `sqT one zr rs qs`
  obtain ⟨s16, st16, o16, a16, k16, hc16⟩ := notL_spec (Y := Y) (v := v) (b := b) (A := a + 5) (p := i + 1)
    (k := kc) (l := sqT one zr rs qs) (s := s15) hc15 hb8 hbn hY (by omega)
    (by rw [hs15, hTl]; ags; omega) (by rw [hs15]; ags)
    (hQ.congr (fun t _ _ => by rw [hA15]))
    (by
      rw [hTe]
      intro y hy
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | hy | rfl
      · exact hone
      · exact hzr
      · exact hqv y hy
      · exact hzr)
    (by rw [hTl]; omega) (by rw [G15 _ (by omega), hs12]; ags; exact hk)
    (by rw [hTl]; omega)
  rw [hTl] at k16
  have G16 : ∀ r, r ≠ b → (r < b + 6 ∨ b + 19 ≤ r) → s16.reg r = s12.reg r :=
    fun r h0 hr => (Step.reg_fr st16 (notL_wr h0 hr)).trans (G15 r hr)
  -- the third block: the adder's pointers, carry and count
  obtain ⟨s21, st21, hs21⟩ := Step.ex
    ((stSetI (Z := Y) (v := v) (d := b + 10) (j := 0) (s := s16) (by omega) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 11) (j := 0) (by omega) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 0) (by omega) (by omega)).seq
    ((stMovR (Z := Y) (v := v) (d := b + 15) (x := b + 19) (n := one) (by omega) (by omega)
      (by ags; rw [G16 _ (by omega) (by omega)]; exact v12_19) hone).seq
    (stAddI (Z := Y) (v := v) (d := b + 9) (x := b + 23) (n := m) (j := 3) (by omega) (by omega)
      (by ags; rw [G16 _ (by omega) (by omega)]; exact v12_23) (by omega))))))
  have G21 : ∀ r, r ≠ b → (r < b + 6 ∨ b + 19 ≤ r) → s21.reg r = s12.reg r := by
    intro r h0 hr; rw [hs21]; ags; exact G16 r h0 hr
  have hc21 : ECtx Y s21 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc16 (fun r hr => by rw [hs21]; ags) (by rw [hs21]; ags)
  have hd21 : Hd s21 a 0 (lo :: hi :: rs) :=
    hd12.congr (fun t _ _ => by rw [hs21]; ags; rw [a16, hs15]; ags; rw [w13.2.2 a (by omega)])
  have hO21 : Hd s21 (a + 1) 0 (List.range' kc (rs.length + 2)) :=
    w13.1.congr (fun t _ _ => by rw [hs21]; ags; rw [a16, hs15]; ags)
  -- the adder
  obtain ⟨s22, st22, o22, w22, k22, c22, hc22⟩ := addL_spec (Y := Y) (v := v) (b := b) (A1 := a) (A2 := a + 1)
    (A3 := a + 2) (p := 0) (p' := 0) (q := 0) (k := kc + (rs.length + 2)) (c := one) (as := lo :: hi :: rs)
    (bs := List.range' kc (rs.length + 2)) (s := s21) hc21 hb8 hbn hY (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simp) (by rw [hs21, eL]; ags; omega) (by rw [hs21]; ags) (by rw [hs21]; ags)
    (by rw [hs21]; ags) hd21 hO21
    (by
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      exacts [hlov, hhiv, hrv y hy])
    (by intro y hy; have := mem_range'_lt hy; omega)
    (by rw [hs21]; ags) hone (by rw [hs21]; ags; exact k16) (by rw [eL]; omega) (by rw [eL]; omega)
    (by rw [eL]; omega) (by rw [eL]; omega)
  have G22 : ∀ r, r ≠ b → (r < b + 6 ∨ b + 19 ≤ r) → s22.reg r = s12.reg r :=
    fun r h0 hr => (Step.reg_fr st22 (addL_wr h0 hr)).trans (G21 r h0 hr)
  rw [eL] at k22
  set S := addSum (kc + (rs.length + 2)) (lo :: hi :: rs) (List.range' kc (rs.length + 2)) one with hS
  set C := addCarry (kc + (rs.length + 2)) (lo :: hi :: rs) (List.range' kc (rs.length + 2)) one with hC
  have hSlen : S.length = rs.length + 2 := by rw [hS, addSum_length _ _ _ _ (by simp), eL]
  have hTlen : (S.take rs.length).length = rs.length := by rw [List.length_take, hSlen]; omega
  have hT2len : ((lo :: hi :: rs).take rs.length).length = rs.length := by rw [List.length_take, eL]; omega
  have hCv : C < 2 ^ Y := by
    rcases addCarry_mem (kc + (rs.length + 2)) (lo :: hi :: rs) (List.range' kc (rs.length + 2)) one with
      h | ⟨_, h⟩
    · rw [hC, h]; exact hone
    · rw [addW_length _ _ _ _ (by simp), eL] at h; rw [hC]; omega
  -- the fourth block: the multiplexer's pointers and count
  obtain ⟨s26, st26, hs26⟩ := Step.ex
    ((stSetI (Z := Y) (v := v) (d := b + 10) (j := 0) (s := s22) (by omega) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 11) (j := 0) (by omega) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 0) (by omega) (by omega)).seq
    (stAddI (Z := Y) (v := v) (d := b + 9) (x := b + 23) (n := m) (j := 1) (by omega) (by omega)
      (by ags; rw [G22 _ (by omega) (by omega)]; exact v12_23) (by omega)))))
  have G26 : ∀ r, r ≠ b → (r < b + 6 ∨ b + 19 ≤ r) → s26.reg r = s12.reg r := by
    intro r h0 hr; rw [hs26]; ags; exact G22 r h0 hr
  have hc26 : ECtx Y s26 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc22 (fun r hr => by rw [hs26]; ags) (by rw [hs26]; ags)
  -- the multiplexer
  obtain ⟨s27, st27, o27, w27, k27, c27, hc27⟩ := muxL_spec (Y := Y) (v := v) (b := b) (A1 := a + 2) (A2 := a)
    (A3 := a + 3) (p := 0) (p' := 0) (q := 0) (k := kc + (rs.length + 2) + 5 * (rs.length + 2)) (c := C)
    (as := S.take rs.length) (bs := (lo :: hi :: rs).take rs.length) (s := s26) hc26 hb8 hbn hY (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hTlen, hT2len])
    (by rw [hs26, hTlen]; ags; omega) (by rw [hs26]; ags) (by rw [hs26]; ags) (by rw [hs26]; ags)
    ((w22.1.take _).congr (fun t _ _ => by rw [hs26]; ags))
    ((hd21.take _).congr (fun t _ _ => by rw [hs26]; ags; rw [w22.2.2 a (by omega)]))
    (by
      intro y hy
      have := addSum_lt (kc + (rs.length + 2)) (lo :: hi :: rs) (List.range' kc (rs.length + 2)) one
        (by simp) y (List.mem_of_mem_take hy)
      rw [eL] at this; omega)
    (by
      intro y hy
      have hy' := List.mem_of_mem_take hy
      simp only [List.mem_cons] at hy'
      rcases hy' with rfl | rfl | hy'
      exacts [hlov, hhiv, hrv y hy'])
    (by rw [hs26]; ags; rw [c22]) hCv (by rw [hs26]; ags; rw [k22]) (by rw [hTlen]; omega)
    (by rw [hTlen]; omega) (by rw [hTlen]; omega) (by rw [hTlen]; omega)
  have G27 : ∀ r, r ≠ b → (r < b + 6 ∨ b + 19 ≤ r) → s27.reg r = s12.reg r :=
    fun r h0 hr => (Step.reg_fr st27 (muxL_wr h0 hr)).trans (G26 r h0 hr)
  set M := muxOut (kc + (rs.length + 2) + 5 * (rs.length + 2)) (S.take rs.length)
    ((lo :: hi :: rs).take rs.length) with hM
  have hMlen : M.length = rs.length := by rw [hM, muxOut_length _ _ _ (by rw [hTlen, hT2len]), hTlen]
  have hMv : ∀ y ∈ M, y < kc + (9 * rs.length + 12) := by
    intro y hy
    have := (muxOut_bound _ _ _ y hy).2
    rw [hTlen] at this; omega
  have hA27 : s27.arr (a + 5) = s.arr (a + 5) := by
    rw [w27.2.2 (a + 5) (by omega), hs26]; ags
    rw [w22.2.2 (a + 5) (by omega), hs21]; ags
    rw [a16, hA15]
  have v27_20 : s27.reg (b + 20) = i := by rw [G27 _ (by omega) (by omega)]; exact v12_20
  -- the fifth block: the root word moves down by one, the copy's pointers and count
  obtain ⟨s38, st38, hs38⟩ := Step.ex
    ((stAddI (Z := Y) (v := v) (d := b + 21) (x := b + 20) (n := i) (j := 2) (s := s27) (by omega) (by omega)
      v27_20 (by omega)).seq
    ((stStore (Z := Y) (v := v) (A := a + 5) (r := b + 21) (x := b + 15) (i := i + 2) (n := C) (by omega)
      (by omega) (by omega) (by ags) (by omega) (by ags; exact c27) hCv).seq
    ((stAddI (Z := Y) (v := v) (d := b + 21) (x := b + 20) (n := i) (j := 1) (by omega) (by omega)
      (by ags; exact v27_20) (by omega)).seq
    ((stStore (Z := Y) (v := v) (A := a + 5) (r := b + 21) (x := b + 24) (i := i + 1) (n := zr) (by omega)
      (by omega) (by omega) (by ags) (by omega)
      (by ags; rw [G27 _ (by omega) (by omega)]; exact v12_24) hzr).seq
    ((stStore (Z := Y) (v := v) (A := a + 5) (r := b + 20) (x := b + 19) (i := i) (n := one) (by omega)
      (by omega) (by omega) (by ags; exact v27_20) (by omega)
      (by ags; rw [G27 _ (by omega) (by omega)]; exact v12_19) hone).seq
    ((stAddR (Z := Y) (v := v) (d := b + 21) (x := b + 20) (y := b + 23) (n := i) (m := m) (by omega) (by omega)
      (by omega) (by ags; exact v27_20) (by ags; rw [G27 _ (by omega) (by omega)]; exact v12_23)
      (by omega)).seq
    ((stAddI (Z := Y) (v := v) (d := b + 21) (x := b + 21) (n := i + m) (j := 2) (by omega) (by omega)
      (by ags) (by omega)).seq
    ((stStore (Z := Y) (v := v) (A := a + 5) (r := b + 21) (x := b + 24) (i := i + m + 2) (n := zr) (by omega)
      (by omega) (by omega) (by ags) (by omega)
      (by ags; rw [G27 _ (by omega) (by omega)]; exact v12_24) hzr).seq
    ((stSetI (Z := Y) (v := v) (d := b + 10) (j := 0) (by omega) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 2) (by omega) (by omega)).seq
    (stAddI (Z := Y) (v := v) (d := b + 9) (x := b + 23) (n := m) (j := 1) (by omega) (by omega)
      (by ags; rw [G27 _ (by omega) (by omega)]; exact v12_23) (by omega))))))))))))
  have hc38 : ECtx Y s38 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc27 (fun r hr => by rw [hs38]; ags) (by rw [hs38]; ags)
  -- the copy of the new remainder
  obtain ⟨s39, st39, w39, o39⟩ := cpyL_spec (Y := Y) (v := v) (b := b) (A1 := a + 3) (A3 := a) (p := 0) (q := 2)
    (l := M) (s := s38) (by omega) (by omega) hbn (by omega) (by rw [hs38, hMlen]; ags; omega)
    (by rw [hs38]; ags) (by rw [hs38]; ags) (w27.1.congr (fun t _ _ => by rw [hs38]; ags))
    (fun y hy => by have := hMv y hy; omega) (by rw [hMlen]; omega) (by rw [hMlen]; omega)
  have F39 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s39.reg r = s38.reg r := fun r hr => Step.reg_fr st39 (cpyL_wr hr)
  -- the root word
  have hQ0 : Hd s (a + 5) (i + 1) (one :: zr :: (qs ++ [zr])) := by rw [← hTe]; exact hQ
  have hqs3 : Hd s (a + 5) (i + 3) qs := (Hd.append_iff.1 hQ0.tail.tail).1
  have hdl : qs.dropLast.length = m - 1 := by rw [List.length_dropLast, hqs]
  have hQ39 : Hd s39 (a + 5) i (one :: zr :: C :: (qs.dropLast ++ [zr])) := by
    have e39 : ∀ t, s39.arr (a + 5) t = s38.arr (a + 5) t := fun t => by rw [w39.2.2 (a + 5) (by omega)]
    refine Hd.cons_iff.2 ⟨?_, Hd.cons_iff.2 ⟨?_, Hd.cons_iff.2 ⟨?_, Hd.append_iff.2 ⟨?_, ?_⟩⟩⟩⟩
    · rw [e39, hs38]; agz
    · rw [e39, hs38]; agz
    · rw [e39, hs38]; agz
    · rw [List.dropLast_eq_take]
      have hlt : (qs.take (qs.length - 1)).length = m - 1 := by rw [List.length_take]; omega
      refine (hqs3.take _).congr (fun t h1 h2 => ?_)
      rw [e39, hs38]; agz; rw [hA27]
    · refine Hd.cons_iff.2 ⟨?_, Hd.nil _ _ _⟩
      rw [e39, hs38]; agz
  have hRl : (sqStepR kc lo hi one rs).length = (sqStepQ kc lo hi one rs qs).length + 1 := by
    rw [GenX.sqStepR_length]; simp only [sqStepQ, List.length_cons, List.length_dropLast]; omega
  refine ⟨s39, (st12.seq (st13.seq (st15.seq (st16.seq (st21.seq (st22.seq (st26.seq (st27.seq
    (st38.seq st39))))))))).mono ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hTl, eL, hTlen, hMlen, hrs]
    linarith only [Nat.zero_le (m * U (Y + 1) v), Nat.zero_le (U (Y + 1) v)]
  · rw [o39, hs38]; ags
    rw [o27, hs26]; ags
    rw [o22, hs21]; ags
    rw [o16, hs15]; ags
    rw [o13, hs12]; ags
    simp only [sqStepG, sqC, sqS, _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append, List.append_assoc, hS, hC]
  · rw [F39 _ (by omega), hs38]; ags; rw [k27, hTlen]; omega
  · rw [F39 _ (by omega), hs38]; ags; exact v27_20
  · simp only [sqStepR, sqS]; exact w39.1
  · rw [sqT_eq hRl]
    simp only [sqStepQ, sqC, List.cons_append]
    exact hQ39
  · intro y hy
    have := hMv y hy
    omega
  · intro y hy
    simp only [sqStepQ, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hCv
    · exact hqv y (List.mem_of_mem_dropLast hy)
  · exact _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc38 (fun r hr => by rw [F39 _ (by omega)]) (w39.2.2 0 (by omega))

end B1b

end IBC

end LinearQuerySynthesis
