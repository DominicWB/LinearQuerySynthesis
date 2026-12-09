import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.Macro
--

set_option autoImplicit false

/-! Supporting definitions and lemmas (`addB`, `addL`, `addB_step`, `add_iter`, `addL_spec`, `muxB`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace B1b

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- Register reads through `setReg`, `setArr` (names compared by `omega`). -/
syntax "rgs" : tactic
macro_rules
  | `(tactic| rgs) =>
    `(tactic| simp (disch := omega) only [reg_set_ne, reg_set_self, reg_setArr, arr_set, out_set, out_setArr])

section M

variable {Y v kr B b : ℕ} {tab : ℕ → ℕ} {e : Bool}

/-! ### The adder -/

def addB (b A1 A2 A3 : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 13)) (.idx A1 (b + 10))))
  (.seq (.ins (.mov (.reg (b + 14)) (.idx A2 (b + 11))))
  (.seq (.ins (.mov (.reg (b + 16)) (.reg b)))
  (.seq (.ins (.op .add (.reg (b + 17)) (.reg (b + 16)) (.imm 2)))
  (.seq (.ins (.op .add (.reg (b + 18)) (.reg (b + 16)) (.imm 3)))
  (.seq (gseq b [(4, b + 13, b + 14), (4, b + 16, b + 15), (3, b + 13, b + 14), (3, b + 16, b + 15),
      (4, b + 17, b + 18)])
  (.seq (.ins (.op .add (.reg (b + 17)) (.reg (b + 16)) (.imm 1)))
  (.seq (.ins (.mov (.idx A3 (b + 12)) (.reg (b + 17))))
  (.seq (.ins (.op .add (.reg (b + 15)) (.reg (b + 16)) (.imm 4)))
  (.seq (.ins (.op .add (.reg (b + 10)) (.reg (b + 10)) (.imm 1)))
  (.seq (.ins (.op .add (.reg (b + 11)) (.reg (b + 11)) (.imm 1)))
    (.ins (.op .add (.reg (b + 12)) (.reg (b + 12)) (.imm 1)))))))))))))

/-- **The adder `addW`** on the words at `A1[p ..]`, `A2[p' ..]`, the carry wire in `b + 15`; the sum wires
written to `A3[q ..]`, the final carry left in `b + 15`. -/
def addL (b A1 A2 A3 : ℕ) : Prog := .rep (.reg (b + 9)) (addB b A1 A2 A3)

theorem addB_step {A1 A2 A3 p p' q a a' k c : ℕ} {s : St} (hc : ECtx Y s v kr B tab e) (hb8 : 8 ≤ b)
    (hbn : b + 40 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hA1 : A1 < 2 ^ (Y + 1)) (hA2 : A2 < 2 ^ (Y + 1))
    (hA3 : A3 < 2 ^ (Y + 1)) (h30 : A3 ≠ 0) (hp : s.reg (b + 10) = p) (hp' : s.reg (b + 11) = p')
    (hq : s.reg (b + 12) = q) (ha : s.arr A1 p = a) (ha' : s.arr A2 p' = a') (hav : a < 2 ^ Y)
    (hav' : a' < 2 ^ Y) (hcw : s.reg (b + 15) = c) (hcv : c < 2 ^ Y) (hk : s.reg b = k) (hk5 : k + 5 < 2 ^ Y)
    (hp1 : p + 1 < 2 ^ Y) (hp1' : p' + 1 < 2 ^ Y) (hq1 : q + 1 < 2 ^ Y) :
    ∃ s', Step (addB b A1 A2 A3) s s' (77 * U (Y + 1) v) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (fullAdd k a a' c) ∧ s'.arr = (s.setArr A3 q ((k + 1 : ℕ) : ℤ)).arr ∧
      s'.reg b = ((k + 5 : ℕ) : ℤ) ∧ s'.reg (b + 15) = ((k + 4 : ℕ) : ℤ) ∧
      s'.reg (b + 10) = ((p + 1 : ℕ) : ℤ) ∧ s'.reg (b + 11) = ((p' + 1 : ℕ) : ℤ) ∧
      s'.reg (b + 12) = ((q + 1 : ℕ) : ℤ) ∧ ECtx Y s' v kr B tab e := by
  have st1 := stLoad (Z := Y) (v := v) (d := b + 13) (A := A1) (r := b + 10) (i := p) (x := a) (s := s)
    (by omega) hA1 (by omega) hp (by omega) ha hav
  have st2 := stLoad (Z := Y) (v := v) (d := b + 14) (A := A2) (r := b + 11) (i := p') (x := a')
    (s := s.setReg (b + 13) a) (by omega) hA2 (by omega) (by rgs; exact hp') (by omega) (by rgs; exact ha') hav'
  have st3 := stMovR (Z := Y) (v := v) (d := b + 16) (x := b) (n := k)
    (s := (s.setReg (b + 13) a).setReg (b + 14) a') (by omega) (by omega) (by rgs; exact hk) (by omega)
  have st4 := stAddI (Z := Y) (v := v) (d := b + 17) (x := b + 16) (n := k) (j := 2)
    (s := ((s.setReg (b + 13) a).setReg (b + 14) a').setReg (b + 16) k) (by omega) (by omega) (by rgs) (by omega)
  have st5 := stAddI (Z := Y) (v := v) (d := b + 18) (x := b + 16) (n := k) (j := 3)
    (s := (((s.setReg (b + 13) a).setReg (b + 14) a').setReg (b + 16) k).setReg (b + 17) ((k + 2 : ℕ) : ℤ))
    (by omega) (by omega) (by rgs) (by omega)
  set s5 := ((((s.setReg (b + 13) a).setReg (b + 14) a').setReg (b + 16) k).setReg (b + 17)
    ((k + 2 : ℕ) : ℤ)).setReg (b + 18) ((k + 3 : ℕ) : ℤ) with hs5
  have r13 : s5.reg (b + 13) = (a : ℤ) := by rw [hs5]; rgs
  have r14 : s5.reg (b + 14) = (a' : ℤ) := by rw [hs5]; rgs
  have r15 : s5.reg (b + 15) = (c : ℤ) := by rw [hs5]; rgs; exact hcw
  have r16 : s5.reg (b + 16) = (k : ℤ) := by rw [hs5]; rgs
  have r17 : s5.reg (b + 17) = ((k + 2 : ℕ) : ℤ) := by rw [hs5]; rgs
  have r18 : s5.reg (b + 18) = ((k + 3 : ℕ) : ℤ) := by rw [hs5]; rgs
  have hc5 : ECtx Y s5 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc (fun r hr => by rw [hs5]; rgs) (by rw [hs5]; rfl)
  have hk5' : s5.reg b = k := by rw [hs5]; rgs; exact hk
  have hok : ∀ g ∈ [(4, b + 13, b + 14), (4, b + 16, b + 15), (3, b + 13, b + 14), (3, b + 16, b + 15),
      (4, b + 17, b + 18)], GOk Y b (fun r => (s5.reg r).toNat) s5 g := by
    intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact GOk.mk (Or.inr rfl) hbn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ r13 r14 hav hav'
    · exact GOk.mk (Or.inr rfl) hbn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ r16 r15 (by omega) hcv
    · exact GOk.mk (Or.inl rfl) hbn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ r13 r14 hav hav'
    · exact GOk.mk (Or.inl rfl) hbn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ r16 r15 (by omega) hcv
    · exact GOk.mk (Or.inr rfl) hbn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ r17 r18 (by omega) (by omega)
  obtain ⟨s6, st6, o6, a6, k6, f6⟩ := gseq_spec (v := v) (kr := kr) (B := B) (tab := tab) (e := e) hb8
    (by omega) hY (fun r => (s5.reg r).toNat) _ s5 k hc5 hk5' (by simp only [List.length_cons, List.length_nil]; omega)
    hok
  replace st6 := st6.mono (T' := 65 * U (Y + 1) v) (by simp only [List.length_cons, List.length_nil]; omega)
  have g6 : ∀ r, r ≠ b → r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → s6.reg r = s5.reg r := f6
  have st7 := stAddI (Z := Y) (v := v) (d := b + 17) (x := b + 16) (n := k) (j := 1) (s := s6) (by omega)
    (by omega) (by rw [g6 _ (by omega) (by omega) (by omega) (by omega)]; exact r16) (by omega)
  have st8 := stStore (Z := Y) (v := v) (A := A3) (r := b + 12) (x := b + 17) (i := q) (n := k + 1)
    (s := s6.setReg (b + 17) ((k + 1 : ℕ) : ℤ)) hA3 (by omega) (by omega)
    (by rgs; rw [g6 _ (by omega) (by omega) (by omega) (by omega), hs5]; rgs; exact hq) (by omega) (by rgs) (by omega)
  have st9 := stAddI (Z := Y) (v := v) (d := b + 15) (x := b + 16) (n := k) (j := 4)
    (s := (s6.setReg (b + 17) ((k + 1 : ℕ) : ℤ)).setArr A3 q (k + 1)) (by omega) (by omega)
    (by rgs; rw [g6 _ (by omega) (by omega) (by omega) (by omega)]; exact r16) (by omega)
  have st10 := stAddI (Z := Y) (v := v) (d := b + 10) (x := b + 10) (n := p) (j := 1)
    (s := ((s6.setReg (b + 17) ((k + 1 : ℕ) : ℤ)).setArr A3 q (k + 1)).setReg (b + 15) ((k + 4 : ℕ) : ℤ))
    (by omega) (by omega) (by rgs; rw [g6 _ (by omega) (by omega) (by omega) (by omega), hs5]; rgs; exact hp)
    (by omega)
  have st11 := stAddI (Z := Y) (v := v) (d := b + 11) (x := b + 11) (n := p') (j := 1)
    (s := (((s6.setReg (b + 17) ((k + 1 : ℕ) : ℤ)).setArr A3 q (k + 1)).setReg (b + 15)
      ((k + 4 : ℕ) : ℤ)).setReg (b + 10) ((p + 1 : ℕ) : ℤ))
    (by omega) (by omega) (by rgs; rw [g6 _ (by omega) (by omega) (by omega) (by omega), hs5]; rgs; exact hp')
    (by omega)
  have st12 := stAddI (Z := Y) (v := v) (d := b + 12) (x := b + 12) (n := q) (j := 1)
    (s := ((((s6.setReg (b + 17) ((k + 1 : ℕ) : ℤ)).setArr A3 q (k + 1)).setReg (b + 15)
      ((k + 4 : ℕ) : ℤ)).setReg (b + 10) ((p + 1 : ℕ) : ℤ)).setReg (b + 11) ((p' + 1 : ℕ) : ℤ))
    (by omega) (by omega) (by rgs; rw [g6 _ (by omega) (by omega) (by omega) (by omega), hs5]; rgs; exact hq)
    (by omega)
  have ho : (List.map (fun g : ℕ × ℕ × ℕ => g2 g.1 ((fun r => (s5.reg r).toNat) g.2.1)
      ((fun r => (s5.reg r).toNat) g.2.2)) [(4, b + 13, b + 14), (4, b + 16, b + 15), (3, b + 13, b + 14),
      (3, b + 16, b + 15), (4, b + 17, b + 18)]) = fullAdd k a a' c := by
    simp [r13, r14, r15, r16, r17, r18, g2, fullAdd]
    constructor <;> omega
  have hs5o : s5.out = s.out := by rw [hs5]; rfl
  have hs5a : s5.arr = s.arr := by rw [hs5]; rfl
  refine ⟨_, (st1.seq (st2.seq (st3.seq (st4.seq (st5.seq (st6.seq (st7.seq (st8.seq (st9.seq (st10.seq
    (st11.seq st12))))))))))).mono (by omega), ?_, ?_, ?_, by rgs, by rgs, by rgs, by rgs, ?_⟩
  · rgs; rw [o6, hs5o, ho]
  · rgs; exact arr_setArr_congr (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, a6, hs5a]) _ _ _
  · rgs; rw [k6]; rfl
  · exact _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc (fun r hr => by rgs; rw [g6 _ (by omega) (by omega) (by omega) (by omega), hs5]; rgs)
      (by rgs; rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (Ne.symm h30), arr_set, a6, hs5a])

theorem add_iter {A1 A2 A3 : ℕ} (c0 : ℕ) (hb8 : 8 ≤ b) (hbn : b + 40 < 2 ^ (Y + 1)) (hY : 3 ≤ Y)
    (hA1 : A1 < 2 ^ (Y + 1)) (hA2 : A2 < 2 ^ (Y + 1)) (hA3 : A3 < 2 ^ (Y + 1)) (h31 : A3 ≠ A1)
    (h32 : A3 ≠ A2) (h30 : A3 ≠ 0) :
    ∀ (as bs : List ℕ) (s : St) (p p' q k c : ℕ), as.length = bs.length → ECtx Y s v kr B tab e →
      s.reg (b + 10) = p → s.reg (b + 11) = p' → s.reg (b + 12) = q → Hd s A1 p as → Hd s A2 p' bs →
      (∀ x ∈ as, x < 2 ^ Y) → (∀ x ∈ bs, x < 2 ^ Y) → s.reg (b + 15) = c → c < 2 ^ Y → s.reg b = k →
      k + 5 * as.length < 2 ^ Y → p + as.length < 2 ^ Y → p' + as.length < 2 ^ Y → q + as.length < 2 ^ Y →
      ∃ s', Iter (addB b A1 A2 A3) c0 as.length s s' (as.length * (c0 + 77 * U (Y + 1) v)) ∧
        s'.out = s.out ++ tapeOf e v kr B tab (addW k as bs c) ∧ Wr A3 q (addSum k as bs c) s s' ∧
        s'.reg b = ((k + 5 * as.length : ℕ) : ℤ) ∧ s'.reg (b + 15) = ((addCarry k as bs c : ℕ) : ℤ) ∧
        ECtx Y s' v kr B tab e
  | [], bs, s, p, p', q, k, c, _, hc, _, _, _, _, _, _, _, hcw, _, hk, _, _, _, _ =>
    ⟨s, (Iter.zero _ _ _).mono (by simp), by simp [addW, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil], by simp only [addSum]; exact Wr.nil rfl,
      by simpa using hk, by simpa [addCarry] using hcw, hc⟩
  | _ :: _, [], _, _, _, _, _, _, hl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hl (by simp)
  | a :: as, a' :: bs, s, p, p', q, k, c, hl, hc, hp, hp', hq, hd, hd', hl1, hl2, hcw, hcv, hk, hkn, hpn, hpn',
      hqn => by
    simp only [List.length_cons] at hl hkn hpn hpn' hqn ⊢
    obtain ⟨s1, st1, o1, a1, k1, c1, p1, p1', q1, hc1⟩ := addB_step hc hb8 hbn hY hA1 hA2 hA3 h30 hp hp' hq
      hd.head hd'.head (hl1 a List.mem_cons_self) (hl2 a' List.mem_cons_self) hcw hcv hk (by omega) (by omega)
      (by omega) (by omega)
    obtain ⟨s2, it2, o2, w2, k2, c2, hc2⟩ := add_iter c0 hb8 hbn hY hA1 hA2 hA3 h31 h32 h30 as bs s1 (p + 1)
      (p' + 1) (q + 1) (k + 5) (k + 4) (by omega) hc1 p1 p1' q1
      (hd.tail.of_arr (by rw [a1, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (Ne.symm h31)]))
      (hd'.tail.of_arr (by rw [a1, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (Ne.symm h32)]))
      (fun x hx => hl1 x (List.mem_cons_of_mem _ hx)) (fun x hx => hl2 x (List.mem_cons_of_mem _ hx)) c1
      (by omega) k1 (by omega) (by omega) (by omega) (by omega)
    refine ⟨s2, Iter.succ' st1 it2, ?_, Wr.cons a1 w2, by rw [k2]; push_cast; ring, c2, hc2⟩
    rw [o2, o1, List.append_assoc, ← _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append]; rfl

theorem addL_spec {A1 A2 A3 p p' q k c : ℕ} {as bs : List ℕ} {s : St} (hc : ECtx Y s v kr B tab e)
    (hb8 : 8 ≤ b) (hbn : b + 40 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hA1 : A1 < 2 ^ (Y + 1)) (hA2 : A2 < 2 ^ (Y + 1))
    (hA3 : A3 < 2 ^ (Y + 1)) (h31 : A3 ≠ A1) (h32 : A3 ≠ A2) (h30 : A3 ≠ 0) (hl : as.length = bs.length)
    (hn : s.reg (b + 9) = as.length) (hp : s.reg (b + 10) = p) (hp' : s.reg (b + 11) = p')
    (hq : s.reg (b + 12) = q) (hd : Hd s A1 p as) (hd' : Hd s A2 p' bs) (hl1 : ∀ x ∈ as, x < 2 ^ Y)
    (hl2 : ∀ x ∈ bs, x < 2 ^ Y) (hcw : s.reg (b + 15) = c) (hcv : c < 2 ^ Y) (hk : s.reg b = k)
    (hkn : k + 5 * as.length < 2 ^ Y) (hpn : p + as.length < 2 ^ Y) (hpn' : p' + as.length < 2 ^ Y)
    (hqn : q + as.length < 2 ^ Y) :
    ∃ s', Step (addL b A1 A2 A3) s s' ((as.length + 1) * (78 * U (Y + 1) v)) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (addW k as bs c) ∧ Wr A3 q (addSum k as bs c) s s' ∧
      s'.reg b = ((k + 5 * as.length : ℕ) : ℤ) ∧ s'.reg (b + 15) = ((addCarry k as bs c : ℕ) : ℤ) ∧
      ECtx Y s' v kr B tab e := by
  obtain ⟨s', it, h1, h2, h3, h4, h5⟩ := add_iter (cN as.length 1) hb8 hbn hY hA1 hA2 hA3 h31 h32 h30 as bs s p
    p' q k c hl hc hp hp' hq hd hd' hl1 hl2 hcw hcv hk hkn hpn hpn' hqn
  exact ⟨s', (rep_iter (Y := Y) (W := v) (by omega) hn (by omega) it).mono (le_of_eq (by ring)), h1, h2, h3, h4,
    h5⟩

/-! ### The multiplexer -/

def muxB (b A1 A2 A3 : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 13)) (.idx A1 (b + 10))))
  (.seq (.ins (.mov (.reg (b + 14)) (.idx A2 (b + 11))))
  (.seq (.ins (.mov (.reg (b + 16)) (.reg b)))
  (.seq (.ins (.op .add (.reg (b + 17)) (.reg (b + 16)) (.imm 1)))
  (.seq (gseq b [(4, b + 13, b + 14), (3, b + 15, b + 16), (4, b + 14, b + 17)])
  (.seq (.ins (.op .add (.reg (b + 17)) (.reg (b + 16)) (.imm 2)))
  (.seq (.ins (.mov (.idx A3 (b + 12)) (.reg (b + 17))))
  (.seq (.ins (.op .add (.reg (b + 10)) (.reg (b + 10)) (.imm 1)))
  (.seq (.ins (.op .add (.reg (b + 11)) (.reg (b + 11)) (.imm 1)))
    (.ins (.op .add (.reg (b + 12)) (.reg (b + 12)) (.imm 1)))))))))))

/-- **The multiplexer `muxW`** on the words at `A1[p ..]`, `A2[p' ..]`, the control wire in `b + 15`; the output
wires written to `A3[q ..]`. -/
def muxL (b A1 A2 A3 : ℕ) : Prog := .rep (.reg (b + 9)) (muxB b A1 A2 A3)

theorem muxB_step {A1 A2 A3 p p' q a a' k c : ℕ} {s : St} (hc : ECtx Y s v kr B tab e) (hb8 : 8 ≤ b)
    (hbn : b + 40 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hA1 : A1 < 2 ^ (Y + 1)) (hA2 : A2 < 2 ^ (Y + 1))
    (hA3 : A3 < 2 ^ (Y + 1)) (h30 : A3 ≠ 0) (hp : s.reg (b + 10) = p) (hp' : s.reg (b + 11) = p')
    (hq : s.reg (b + 12) = q) (ha : s.arr A1 p = a) (ha' : s.arr A2 p' = a') (hav : a < 2 ^ Y)
    (hav' : a' < 2 ^ Y) (hcw : s.reg (b + 15) = c) (hcv : c < 2 ^ Y) (hk : s.reg b = k) (hk3 : k + 3 < 2 ^ Y)
    (hp1 : p + 1 < 2 ^ Y) (hp1' : p' + 1 < 2 ^ Y) (hq1 : q + 1 < 2 ^ Y) :
    ∃ s', Step (muxB b A1 A2 A3) s s' (48 * U (Y + 1) v) ∧
      s'.out = s.out ++ tapeOf e v kr B tab [.xor a a', .and c k, .xor a' (k + 1)] ∧
      s'.arr = (s.setArr A3 q ((k + 2 : ℕ) : ℤ)).arr ∧ s'.reg b = ((k + 3 : ℕ) : ℤ) ∧ s'.reg (b + 15) = (c : ℤ) ∧
      s'.reg (b + 10) = ((p + 1 : ℕ) : ℤ) ∧ s'.reg (b + 11) = ((p' + 1 : ℕ) : ℤ) ∧
      s'.reg (b + 12) = ((q + 1 : ℕ) : ℤ) ∧ ECtx Y s' v kr B tab e := by
  have st1 := stLoad (Z := Y) (v := v) (d := b + 13) (A := A1) (r := b + 10) (i := p) (x := a) (s := s)
    (by omega) hA1 (by omega) hp (by omega) ha hav
  have st2 := stLoad (Z := Y) (v := v) (d := b + 14) (A := A2) (r := b + 11) (i := p') (x := a')
    (s := s.setReg (b + 13) a) (by omega) hA2 (by omega) (by rgs; exact hp') (by omega) (by rgs; exact ha') hav'
  have st3 := stMovR (Z := Y) (v := v) (d := b + 16) (x := b) (n := k)
    (s := (s.setReg (b + 13) a).setReg (b + 14) a') (by omega) (by omega) (by rgs; exact hk) (by omega)
  have st4 := stAddI (Z := Y) (v := v) (d := b + 17) (x := b + 16) (n := k) (j := 1)
    (s := ((s.setReg (b + 13) a).setReg (b + 14) a').setReg (b + 16) k) (by omega) (by omega) (by rgs) (by omega)
  set s4 := (((s.setReg (b + 13) a).setReg (b + 14) a').setReg (b + 16) k).setReg (b + 17) ((k + 1 : ℕ) : ℤ)
    with hs4
  have r13 : s4.reg (b + 13) = (a : ℤ) := by rw [hs4]; rgs
  have r14 : s4.reg (b + 14) = (a' : ℤ) := by rw [hs4]; rgs
  have r15 : s4.reg (b + 15) = (c : ℤ) := by rw [hs4]; rgs; exact hcw
  have r16 : s4.reg (b + 16) = (k : ℤ) := by rw [hs4]; rgs
  have r17 : s4.reg (b + 17) = ((k + 1 : ℕ) : ℤ) := by rw [hs4]; rgs
  have hc4 : ECtx Y s4 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc (fun r hr => by rw [hs4]; rgs) (by rw [hs4]; rfl)
  have hk4 : s4.reg b = k := by rw [hs4]; rgs; exact hk
  have hok : ∀ g ∈ [(4, b + 13, b + 14), (3, b + 15, b + 16), (4, b + 14, b + 17)],
      GOk Y b (fun r => (s4.reg r).toNat) s4 g := by
    intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact GOk.mk (Or.inr rfl) hbn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ r13 r14 hav hav'
    · exact GOk.mk (Or.inl rfl) hbn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ r15 r16 hcv (by omega)
    · exact GOk.mk (Or.inr rfl) hbn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ r14 r17 hav' (by omega)
  obtain ⟨s5, st5, o5, a5, k5, f5⟩ := gseq_spec (v := v) (kr := kr) (B := B) (tab := tab) (e := e) hb8
    (by omega) hY (fun r => (s4.reg r).toNat) _ s4 k hc4 hk4 (by simp only [List.length_cons, List.length_nil]; omega)
    hok
  replace st5 := st5.mono (T' := 39 * U (Y + 1) v) (by simp only [List.length_cons, List.length_nil]; omega)
  have g5 : ∀ r, r ≠ b → r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → s5.reg r = s4.reg r := f5
  have st6 := stAddI (Z := Y) (v := v) (d := b + 17) (x := b + 16) (n := k) (j := 2) (s := s5) (by omega)
    (by omega) (by rw [g5 _ (by omega) (by omega) (by omega) (by omega)]; exact r16) (by omega)
  have st7 := stStore (Z := Y) (v := v) (A := A3) (r := b + 12) (x := b + 17) (i := q) (n := k + 2)
    (s := s5.setReg (b + 17) ((k + 2 : ℕ) : ℤ)) hA3 (by omega) (by omega)
    (by rgs; rw [g5 _ (by omega) (by omega) (by omega) (by omega), hs4]; rgs; exact hq) (by omega) (by rgs) (by omega)
  have st8 := stAddI (Z := Y) (v := v) (d := b + 10) (x := b + 10) (n := p) (j := 1)
    (s := (s5.setReg (b + 17) ((k + 2 : ℕ) : ℤ)).setArr A3 q (k + 2))
    (by omega) (by omega) (by rgs; rw [g5 _ (by omega) (by omega) (by omega) (by omega), hs4]; rgs; exact hp)
    (by omega)
  have st9 := stAddI (Z := Y) (v := v) (d := b + 11) (x := b + 11) (n := p') (j := 1)
    (s := ((s5.setReg (b + 17) ((k + 2 : ℕ) : ℤ)).setArr A3 q (k + 2)).setReg (b + 10) ((p + 1 : ℕ) : ℤ))
    (by omega) (by omega) (by rgs; rw [g5 _ (by omega) (by omega) (by omega) (by omega), hs4]; rgs; exact hp')
    (by omega)
  have st10 := stAddI (Z := Y) (v := v) (d := b + 12) (x := b + 12) (n := q) (j := 1)
    (s := (((s5.setReg (b + 17) ((k + 2 : ℕ) : ℤ)).setArr A3 q (k + 2)).setReg (b + 10)
      ((p + 1 : ℕ) : ℤ)).setReg (b + 11) ((p' + 1 : ℕ) : ℤ))
    (by omega) (by omega) (by rgs; rw [g5 _ (by omega) (by omega) (by omega) (by omega), hs4]; rgs; exact hq)
    (by omega)
  have ho : (List.map (fun g : ℕ × ℕ × ℕ => g2 g.1 ((fun r => (s4.reg r).toNat) g.2.1)
      ((fun r => (s4.reg r).toNat) g.2.2)) [(4, b + 13, b + 14), (3, b + 15, b + 16), (4, b + 14, b + 17)]) =
      [.xor a a', .and c k, .xor a' (k + 1)] := by
    simp [r13, r14, r15, r16, r17, g2]
  have hs4o : s4.out = s.out := by rw [hs4]; rfl
  have hs4a : s4.arr = s.arr := by rw [hs4]; rfl
  refine ⟨_, (st1.seq (st2.seq (st3.seq (st4.seq (st5.seq (st6.seq (st7.seq (st8.seq (st9.seq
    st10))))))))).mono (by omega), ?_, ?_, ?_, ?_, by rgs, by rgs, by rgs, ?_⟩
  · rgs; rw [o5, hs4o, ho]
  · rgs; exact arr_setArr_congr (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, a5, hs4a]) _ _ _
  · rgs; rw [k5]; rfl
  · rgs; rw [g5 _ (by omega) (by omega) (by omega) (by omega)]; exact r15
  · exact _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc (fun r hr => by rgs; rw [g5 _ (by omega) (by omega) (by omega) (by omega), hs4]; rgs)
      (by rgs; rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (Ne.symm h30), arr_set, a5, hs4a])

theorem mux_iter {A1 A2 A3 c : ℕ} (c0 : ℕ) (hb8 : 8 ≤ b) (hbn : b + 40 < 2 ^ (Y + 1)) (hY : 3 ≤ Y)
    (hA1 : A1 < 2 ^ (Y + 1)) (hA2 : A2 < 2 ^ (Y + 1)) (hA3 : A3 < 2 ^ (Y + 1)) (h31 : A3 ≠ A1)
    (h32 : A3 ≠ A2) (h30 : A3 ≠ 0) (hcv : c < 2 ^ Y) :
    ∀ (as bs : List ℕ) (s : St) (p p' q k : ℕ), as.length = bs.length → ECtx Y s v kr B tab e →
      s.reg (b + 10) = p → s.reg (b + 11) = p' → s.reg (b + 12) = q → Hd s A1 p as → Hd s A2 p' bs →
      (∀ x ∈ as, x < 2 ^ Y) → (∀ x ∈ bs, x < 2 ^ Y) → s.reg (b + 15) = c → s.reg b = k →
      k + 3 * as.length < 2 ^ Y → p + as.length < 2 ^ Y → p' + as.length < 2 ^ Y → q + as.length < 2 ^ Y →
      ∃ s', Iter (muxB b A1 A2 A3) c0 as.length s s' (as.length * (c0 + 48 * U (Y + 1) v)) ∧
        s'.out = s.out ++ tapeOf e v kr B tab (muxW k c as bs) ∧ Wr A3 q (muxOut k as bs) s s' ∧
        s'.reg b = ((k + 3 * as.length : ℕ) : ℤ) ∧ s'.reg (b + 15) = (c : ℤ) ∧ ECtx Y s' v kr B tab e
  | [], bs, s, p, p', q, k, _, hc, _, _, _, _, _, _, _, hcw, hk, _, _, _, _ =>
    ⟨s, (Iter.zero _ _ _).mono (by simp), by simp [muxW, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil], by simp only [muxOut]; exact Wr.nil rfl,
      by simpa using hk, hcw, hc⟩
  | _ :: _, [], _, _, _, _, _, hl, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hl (by simp)
  | a :: as, a' :: bs, s, p, p', q, k, hl, hc, hp, hp', hq, hd, hd', hl1, hl2, hcw, hk, hkn, hpn, hpn', hqn => by
    simp only [List.length_cons] at hl hkn hpn hpn' hqn ⊢
    obtain ⟨s1, st1, o1, a1, k1, c1, p1, p1', q1, hc1⟩ := muxB_step hc hb8 hbn hY hA1 hA2 hA3 h30 hp hp' hq
      hd.head hd'.head (hl1 a List.mem_cons_self) (hl2 a' List.mem_cons_self) hcw hcv hk (by omega) (by omega)
      (by omega) (by omega)
    obtain ⟨s2, it2, o2, w2, k2, c2, hc2⟩ := mux_iter c0 hb8 hbn hY hA1 hA2 hA3 h31 h32 h30 hcv as bs s1 (p + 1)
      (p' + 1) (q + 1) (k + 3) (by omega) hc1 p1 p1' q1
      (hd.tail.of_arr (by rw [a1, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (Ne.symm h31)]))
      (hd'.tail.of_arr (by rw [a1, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (Ne.symm h32)]))
      (fun x hx => hl1 x (List.mem_cons_of_mem _ hx)) (fun x hx => hl2 x (List.mem_cons_of_mem _ hx)) c1
      k1 (by omega) (by omega) (by omega) (by omega)
    refine ⟨s2, Iter.succ' st1 it2, ?_, Wr.cons a1 w2, by rw [k2]; push_cast; ring, c2, hc2⟩
    rw [o2, o1, List.append_assoc, ← _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append]; rfl

theorem muxL_spec {A1 A2 A3 p p' q k c : ℕ} {as bs : List ℕ} {s : St} (hc : ECtx Y s v kr B tab e)
    (hb8 : 8 ≤ b) (hbn : b + 40 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hA1 : A1 < 2 ^ (Y + 1)) (hA2 : A2 < 2 ^ (Y + 1))
    (hA3 : A3 < 2 ^ (Y + 1)) (h31 : A3 ≠ A1) (h32 : A3 ≠ A2) (h30 : A3 ≠ 0) (hl : as.length = bs.length)
    (hn : s.reg (b + 9) = as.length) (hp : s.reg (b + 10) = p) (hp' : s.reg (b + 11) = p')
    (hq : s.reg (b + 12) = q) (hd : Hd s A1 p as) (hd' : Hd s A2 p' bs) (hl1 : ∀ x ∈ as, x < 2 ^ Y)
    (hl2 : ∀ x ∈ bs, x < 2 ^ Y) (hcw : s.reg (b + 15) = c) (hcv : c < 2 ^ Y) (hk : s.reg b = k)
    (hkn : k + 3 * as.length < 2 ^ Y) (hpn : p + as.length < 2 ^ Y) (hpn' : p' + as.length < 2 ^ Y)
    (hqn : q + as.length < 2 ^ Y) :
    ∃ s', Step (muxL b A1 A2 A3) s s' ((as.length + 1) * (49 * U (Y + 1) v)) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (muxW k c as bs) ∧ Wr A3 q (muxOut k as bs) s s' ∧
      s'.reg b = ((k + 3 * as.length : ℕ) : ℤ) ∧ s'.reg (b + 15) = (c : ℤ) ∧ ECtx Y s' v kr B tab e := by
  obtain ⟨s', it, h1, h2, h3, h4, h5⟩ := mux_iter (cN as.length 1) hb8 hbn hY hA1 hA2 hA3 h31 h32 h30 hcv as bs s
    p p' q k hl hc hp hp' hq hd hd' hl1 hl2 hcw hk hkn hpn hpn' hqn
  exact ⟨s', (rep_iter (Y := Y) (W := v) (by omega) hn (by omega) it).mono (le_of_eq (by ring)), h1, h2, h3, h4,
    h5⟩

end M

/-! ### Write footprints: a macro writes only the counter, its scratch `b + 6 … b + 18` and its target array -/

theorem fillL_wr {b A d r : ℕ} (hr : r < b + 6 ∨ b + 19 ≤ r) : r ∉ (fillL b A d).wregs := by
  simp [fillL, fillB, Prog.wregs, Ins.wregs, Dst.wregs]; omega

theorem cpyL_wr {b A1 A3 r : ℕ} (hr : r < b + 6 ∨ b + 19 ≤ r) : r ∉ (cpyL b A1 A3).wregs := by
  simp [cpyL, cpyB, Prog.wregs, Ins.wregs, Dst.wregs]; omega

theorem notL_wr {b A r : ℕ} (h0 : r ≠ b) (hr : r < b + 6 ∨ b + 19 ≤ r) : r ∉ (notL b A).wregs := by
  simp [notL, notB, gate1M, relM, incM, emitG, Prog.block, Prog.wregs, Ins.wregs, Dst.wregs]; omega

theorem andL_wr {b A r : ℕ} (h0 : r ≠ b) (hr : r < b + 6 ∨ b + 19 ≤ r) : r ∉ (andL b A).wregs := by
  simp [andL, andB, gate2M, relM, incM, emitG, Prog.block, Prog.wregs, Ins.wregs, Dst.wregs]; omega

theorem addL_wr {b A1 A2 A3 r : ℕ} (h0 : r ≠ b) (hr : r < b + 6 ∨ b + 19 ≤ r) :
    r ∉ (addL b A1 A2 A3).wregs := by
  simp [addL, addB, gseq, gate2M, relM, incM, emitG, Prog.block, Prog.wregs, Ins.wregs, Dst.wregs]; omega

theorem muxL_wr {b A1 A2 A3 r : ℕ} (h0 : r ≠ b) (hr : r < b + 6 ∨ b + 19 ≤ r) :
    r ∉ (muxL b A1 A2 A3).wregs := by
  simp [muxL, muxB, gseq, gate2M, relM, incM, emitG, Prog.block, Prog.wregs, Ins.wregs, Dst.wregs]; omega

end B1b

end IBC

end LinearQuerySynthesis
