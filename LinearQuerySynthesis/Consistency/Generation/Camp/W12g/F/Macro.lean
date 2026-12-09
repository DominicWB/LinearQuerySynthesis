import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.Base
--

set_option autoImplicit false

/-!
Counted loops over words held in arrays, each against the package's recursion:

* `fillL b A d`: `A[p..]:= x, x + d, x + 2d, …` (`List.range' x n d`);
* `cpyL b A1 A3`: copy a word;
* `notL b A`: the gates `notW`; `andL b A`: the gates `andG`;
* `addL b A1 A2 A3`: the ripple-carry adder `addW`, its sum `addSum` written, its carry `addCarry` in a register;
* `muxL b A1 A2 A3`: the multiplexer `muxW`, its output `muxOut` written.

Registers: `b` the gate counter, `b + 6, b + 7, b + 8` the gate scratch, `b + 9` the count, `b + 10, b + 11, b + 12`
the pointers, `b + 13 … b + 18` values (`b + 15` the carry or control wire). Each loop costs at most
`(n + 1) * (K * U (Y + 1) v)` for `n` iterations.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace B1b

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### Iterations and frames -/

/-- `n` iterations of `p` take `s` to `s'` at a cost of at most `T`. -/
def Iter (p : Prog) (c n : ℕ) (s s' : St) (T : ℕ) : Prop :=
  (iter p.run c n s).val = s' ∧ (iter p.run c n s).cost ≤ T

theorem Iter.zero (p : Prog) (c : ℕ) (s : St) : Iter p c 0 s s 0 := ⟨rfl, by simp [iter]⟩

theorem Iter.succ {p : Prog} {c n T₁ T₂ : ℕ} {s s₁ s₂ : St} (h₁ : Step p s s₁ T₁) (h₂ : Iter p c n s₁ s₂ T₂) :
    Iter p c (n + 1) s s₂ (c + T₁ + T₂) := by
  obtain ⟨a1, a2⟩ := h₁
  obtain ⟨b1, b2⟩ := h₂
  subst a1
  exact ⟨by rw [iter_succ_val]; exact b1, by rw [iter_succ_cost]; omega⟩

theorem Iter.succ' {p : Prog} {c n T : ℕ} {s s₁ s₂ : St} (h₁ : Step p s s₁ T) (h₂ : Iter p c n s₁ s₂ (n * (c + T))) :
    Iter p c (n + 1) s s₂ ((n + 1) * (c + T)) := by
  have e : (n + 1) * (c + T) = c + T + n * (c + T) := by ring
  rw [e]; exact Iter.succ h₁ h₂

theorem Iter.mono {p : Prog} {c n T T' : ℕ} {s s' : St} (h : Iter p c n s s' T) (hT : T ≤ T') :
    Iter p c n s s' T' :=
  ⟨h.1, h.2.trans hT⟩

theorem rep_iter {Y W r n T : ℕ} {p : Prog} {s s' : St} (hr : r < 2 ^ (Y + 1)) (hm : s.reg r = n)
    (hnY : n < 2 ^ Y) (h : Iter p (cN n 1) n s s' (n * (cN n 1 + T))) :
    Step (.rep (.reg r) p) s s' ((n + 1) * (T + U (Y + 1) W)) := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Y
  have hmv : ((Arg.reg r).val s).toNat = n := by simp only [Arg.val, hm]; simp
  have hc := _root_.LinearQuerySynthesis.IBC.B1a.cost_reg (Y := Y + 1) (s := s) hr (by rw [hm]; simp; omega)
  have hcN : cN n 1 ≤ cB (Y + 1) :=
    cN_le_cB (by omega) (by have := two_le_pow (Z := Y + 1) (by omega); omega)
  have hU : cB (Y + 1) + (2 * (Y + 1) + 1) ≤ U (Y + 1) W := by simp only [U]; omega
  have hB4 := cB_ge (Y + 1)
  refine ⟨by rw [run_rep_val, hmv]; exact h.1, ?_⟩
  rw [run_rep_cost, hmv]
  have h2 := h.2
  have : n * (cN n 1 + T) ≤ n * (T + U (Y + 1) W) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem Step.reg_fr {P : Prog} {s s' : St} {T : ℕ} (h : Step P s s' T) {r : ℕ} (hr : r ∉ P.wregs) :
    s'.reg r = s.reg r := by
  rw [← h.1]; exact Prog.reg_frame P s r hr

theorem Step.arr_fr {P : Prog} {s s' : St} {T : ℕ} (h : Step P s s' T) {A : ℕ} (hA : A ∉ P.warrs) :
    s'.arr A = s.arr A := by
  rw [← h.1]; exact Prog.arr_frame P s A hA

theorem arr_setArr_congr {s t : St} (h : s.arr = t.arr) (A i : ℕ) (x : ℤ) :
    (s.setArr A i x).arr = (t.setArr A i x).arr := by
  simp [St.setArr, h]

theorem ECtx.setReg {Z v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St} (h : ECtx Z s v kr B tab e) {r : ℕ}
    (hr : 4 ≤ r) (x : ℤ) : ECtx Z (s.setReg r x) v kr B tab e :=
  _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame h (fun r' hr' => reg_set_ne _ _ (by omega)) rfl

theorem ECtx.up {Z v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St} (h : ECtx Z s v kr B tab e) :
    ECtx (Z + 1) s v kr B tab e := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  exact ⟨h0, h1, h2, h3, fun t ht => ⟨(h4 t ht).1, by have := (h4 t ht).2; omega⟩, by omega, by omega, by omega⟩

theorem GOk.mk {Z b tg x y : ℕ} {s : St} (htg : tg = 3 ∨ tg = 4) (hbn : b + 40 < 2 ^ (Z + 1))
    (hx : b + 9 ≤ x ∧ x ≤ b + 40) (hy : b + 9 ≤ y ∧ y ≤ b + 40) {mx my : ℕ} (vx : s.reg x = mx)
    (vy : s.reg y = my) (hmx : mx < 2 ^ Z) (hmy : my < 2 ^ Z) :
    GOk Z b (fun r => (s.reg r).toNat) s (tg, x, y) := by
  simp only [GOk]
  refine ⟨htg, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by rw [vx]; simp, by rw [vy]; simp, by rw [vx]; simpa using hmx, by rw [vy]; simpa using hmy⟩

section M

variable {Y v kr B b : ℕ} {tab : ℕ → ℕ} {e : Bool}

/-! ### Fill -/

def fillB (b A d : ℕ) : Prog :=
  .seq (.ins (.mov (.idx A (b + 12)) (.reg (b + 13))))
    (.seq (.ins (.op .add (.reg (b + 13)) (.reg (b + 13)) (.imm d)))
      (.ins (.op .add (.reg (b + 12)) (.reg (b + 12)) (.imm 1))))

/-- **Fill**: `A[p + i] := x + i d` for `i < n` (count in `b + 9`, `p` in `b + 12`, `x` in `b + 13`). -/
def fillL (b A d : ℕ) : Prog := .rep (.reg (b + 9)) (fillB b A d)

theorem fillB_step {A d p x : ℕ} {s : St} (hA : A < 2 ^ (Y + 1)) (hbn : b + 40 < 2 ^ (Y + 1))
    (hp : s.reg (b + 12) = p) (hx : s.reg (b + 13) = x) (hp1 : p + 1 < 2 ^ Y) (hx1 : x + d < 2 ^ Y) :
    ∃ s', Step (fillB b A d) s s' (3 * U (Y + 1) v) ∧ s'.arr = (s.setArr A p x).arr ∧ s'.out = s.out ∧
      s'.reg (b + 12) = ((p + 1 : ℕ) : ℤ) ∧ s'.reg (b + 13) = ((x + d : ℕ) : ℤ) := by
  have st1 := stStore (Z := Y) (v := v) (A := A) (r := b + 12) (x := b + 13) (i := p) (n := x) (s := s) hA
    (by omega) (by omega) hp (by omega) hx (by omega)
  have st2 := stAddI (Z := Y) (v := v) (d := b + 13) (x := b + 13) (n := x) (j := d) (s := s.setArr A p x)
    (by omega) (by omega) (by simpa using hx) (by omega)
  have st3 := stAddI (Z := Y) (v := v) (d := b + 12) (x := b + 12) (n := p) (j := 1)
    (s := (s.setArr A p x).setReg (b + 13) ((x + d : ℕ) : ℤ)) (by omega) (by omega)
    (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; simpa using hp) (by omega)
  exact ⟨_, (st1.seq (st2.seq st3)).mono (by omega), by simp, by simp, by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same],
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]⟩

theorem fill_iter {A d : ℕ} (c0 : ℕ) (hA : A < 2 ^ (Y + 1)) (hbn : b + 40 < 2 ^ (Y + 1)) (hd : d ≤ 1) :
    ∀ (n : ℕ) (s : St) (p x : ℕ), s.reg (b + 12) = p → s.reg (b + 13) = x → p + n < 2 ^ Y → x + n < 2 ^ Y →
      ∃ s', Iter (fillB b A d) c0 n s s' (n * (c0 + 3 * U (Y + 1) v)) ∧ Wr A p (List.range' x n d) s s' ∧
        s'.out = s.out
  | 0, s, p, x, _, _, _, _ => ⟨s, (Iter.zero _ _ _).mono (by simp), Wr.nil rfl, rfl⟩
  | n + 1, s, p, x, hp, hx, hpn, hxn => by
    obtain ⟨s1, st1, a1, o1, p1, x1⟩ := fillB_step (v := v) (d := d) hA hbn hp hx (by omega) (by omega)
    obtain ⟨s2, it2, w2, o2⟩ := fill_iter c0 hA hbn hd n s1 (p + 1) (x + d) p1 x1 (by omega) (by omega)
    refine ⟨s2, Iter.succ' st1 it2, ?_, by rw [o2, o1]⟩
    rw [List.range'_succ]
    exact Wr.cons a1 w2

theorem fillL_spec {A d n p x : ℕ} {s : St} (hA : A < 2 ^ (Y + 1)) (hbn : b + 40 < 2 ^ (Y + 1)) (hd : d ≤ 1)
    (hn : s.reg (b + 9) = n) (hp : s.reg (b + 12) = p) (hx : s.reg (b + 13) = x) (hpn : p + n < 2 ^ Y)
    (hxn : x + n < 2 ^ Y) :
    ∃ s', Step (fillL b A d) s s' ((n + 1) * (4 * U (Y + 1) v)) ∧ Wr A p (List.range' x n d) s s' ∧
      s'.out = s.out := by
  obtain ⟨s', it, w, o⟩ := fill_iter (v := v) (cN n 1) hA hbn hd n s p x hp hx hpn hxn
  exact ⟨s', (rep_iter (Y := Y) (W := v) (by omega) hn (by omega) it).mono (le_of_eq (by ring)), w, o⟩

/-! ### Copy -/

def cpyB (b A1 A3 : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 13)) (.idx A1 (b + 10))))
    (.seq (.ins (.mov (.idx A3 (b + 12)) (.reg (b + 13))))
      (.seq (.ins (.op .add (.reg (b + 10)) (.reg (b + 10)) (.imm 1)))
        (.ins (.op .add (.reg (b + 12)) (.reg (b + 12)) (.imm 1)))))

/-- **Copy**: `A3[q + i] := A1[p + i]` for `i < n` (count in `b + 9`, `p` in `b + 10`, `q` in `b + 12`). -/
def cpyL (b A1 A3 : ℕ) : Prog := .rep (.reg (b + 9)) (cpyB b A1 A3)

theorem cpyB_step {A1 A3 p q a : ℕ} {s : St} (hA1 : A1 < 2 ^ (Y + 1)) (hA3 : A3 < 2 ^ (Y + 1))
    (hbn : b + 40 < 2 ^ (Y + 1)) (hp : s.reg (b + 10) = p) (hq : s.reg (b + 12) = q) (ha : s.arr A1 p = a)
    (hav : a < 2 ^ Y) (hp1 : p + 1 < 2 ^ Y) (hq1 : q + 1 < 2 ^ Y) :
    ∃ s', Step (cpyB b A1 A3) s s' (4 * U (Y + 1) v) ∧ s'.arr = (s.setArr A3 q a).arr ∧ s'.out = s.out ∧
      s'.reg (b + 10) = ((p + 1 : ℕ) : ℤ) ∧ s'.reg (b + 12) = ((q + 1 : ℕ) : ℤ) := by
  have st1 := stLoad (Z := Y) (v := v) (d := b + 13) (A := A1) (r := b + 10) (i := p) (x := a) (s := s)
    (by omega) hA1 (by omega) hp (by omega) ha hav
  have st2 := stStore (Z := Y) (v := v) (A := A3) (r := b + 12) (x := b + 13) (i := q) (n := a)
    (s := s.setReg (b + 13) a) hA3 (by omega) (by omega) (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact hq)
    (by omega) (_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _) hav
  have st3 := stAddI (Z := Y) (v := v) (d := b + 10) (x := b + 10) (n := p) (j := 1)
    (s := (s.setReg (b + 13) a).setArr A3 q a) (by omega) (by omega)
    (by simp only [_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr]; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact hp) (by omega)
  have st4 := stAddI (Z := Y) (v := v) (d := b + 12) (x := b + 12) (n := q) (j := 1)
    (s := ((s.setReg (b + 13) a).setArr A3 q a).setReg (b + 10) ((p + 1 : ℕ) : ℤ)) (by omega) (by omega)
    (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; simp only [_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr]; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact hq)
    (by omega)
  refine ⟨_, (st1.seq (st2.seq (st3.seq st4))).mono (by omega), ?_, by simp, ?_, by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]⟩
  · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; exact arr_setArr_congr rfl _ _ _
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]

theorem cpy_iter {A1 A3 : ℕ} (c0 : ℕ) (hA1 : A1 < 2 ^ (Y + 1)) (hA3 : A3 < 2 ^ (Y + 1))
    (hbn : b + 40 < 2 ^ (Y + 1)) (h31 : A3 ≠ A1) :
    ∀ (l : List ℕ) (s : St) (p q : ℕ), s.reg (b + 10) = p → s.reg (b + 12) = q → Hd s A1 p l →
      (∀ a ∈ l, a < 2 ^ Y) → p + l.length < 2 ^ Y → q + l.length < 2 ^ Y →
      ∃ s', Iter (cpyB b A1 A3) c0 l.length s s' (l.length * (c0 + 4 * U (Y + 1) v)) ∧ Wr A3 q l s s' ∧
        s'.out = s.out
  | [], s, p, q, _, _, _, _, _, _ => ⟨s, (Iter.zero _ _ _).mono (by simp), Wr.nil rfl, rfl⟩
  | a :: l, s, p, q, hp, hq, hd, hl, hpn, hqn => by
    simp only [List.length_cons] at hpn hqn ⊢
    obtain ⟨s1, st1, a1, o1, p1, q1⟩ := cpyB_step (v := v) hA1 hA3 hbn hp hq hd.head
      (hl a List.mem_cons_self) (by omega) (by omega)
    obtain ⟨s2, it2, w2, o2⟩ := cpy_iter c0 hA1 hA3 hbn h31 l s1 (p + 1) (q + 1) p1 q1
      (hd.tail.of_arr (by rw [a1, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (Ne.symm h31)]))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (by omega) (by omega)
    exact ⟨s2, Iter.succ' st1 it2, Wr.cons a1 w2, by rw [o2, o1]⟩

theorem cpyL_spec {A1 A3 p q : ℕ} {l : List ℕ} {s : St} (hA1 : A1 < 2 ^ (Y + 1)) (hA3 : A3 < 2 ^ (Y + 1))
    (hbn : b + 40 < 2 ^ (Y + 1)) (h31 : A3 ≠ A1) (hn : s.reg (b + 9) = l.length) (hp : s.reg (b + 10) = p)
    (hq : s.reg (b + 12) = q) (hd : Hd s A1 p l) (hl : ∀ a ∈ l, a < 2 ^ Y) (hpn : p + l.length < 2 ^ Y)
    (hqn : q + l.length < 2 ^ Y) :
    ∃ s', Step (cpyL b A1 A3) s s' ((l.length + 1) * (5 * U (Y + 1) v)) ∧ Wr A3 q l s s' ∧ s'.out = s.out := by
  obtain ⟨s', it, w, o⟩ := cpy_iter (v := v) (cN l.length 1) hA1 hA3 hbn h31 l s p q hp hq hd hl hpn hqn
  exact ⟨s', (rep_iter (Y := Y) (W := v) (by omega) hn (by omega) it).mono (le_of_eq (by ring)), w, o⟩

/-! ### Negation -/

def notB (b A : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 13)) (.idx A (b + 10))))
    (.seq (gate1M b (b + 13)) (.ins (.op .add (.reg (b + 10)) (.reg (b + 10)) (.imm 1))))

/-- **The gates `notW`** on the word at `A[p ..]` (count in `b + 9`, `p` in `b + 10`). -/
def notL (b A : ℕ) : Prog := .rep (.reg (b + 9)) (notB b A)

theorem notB_step {A p a k : ℕ} {s : St} (hc : ECtx Y s v kr B tab e) (hb8 : 8 ≤ b)
    (hbn : b + 40 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hA : A < 2 ^ (Y + 1)) (hp : s.reg (b + 10) = p)
    (ha : s.arr A p = a) (hav : a < 2 ^ Y) (hp1 : p + 1 < 2 ^ Y) (hk : s.reg b = k) (hk1 : k + 1 < 2 ^ Y) :
    ∃ s', Step (notB b A) s s' (11 * U (Y + 1) v) ∧ s'.out = s.out ++ tapeOf e v kr B tab [.not a] ∧
      s'.arr = s.arr ∧ s'.reg b = ((k + 1 : ℕ) : ℤ) ∧ s'.reg (b + 10) = ((p + 1 : ℕ) : ℤ) ∧
      ECtx Y s' v kr B tab e := by
  have st1 := stLoad (Z := Y) (v := v) (d := b + 13) (A := A) (r := b + 10) (i := p) (x := a) (s := s)
    (by omega) hA (by omega) hp (by omega) ha hav
  have hc1 : ECtx Y (s.setReg (b + 13) a) v kr B tab e := ECtx.setReg hc (by omega) _
  obtain ⟨s2, st2, o2, a2, k2, f2⟩ := gate1M_spec (Z := Y) (b := b) (x := b + 13) (tx := a) (k := k) hc1 hb8
    (by omega) hY (_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _) hav (by omega) (by omega)
    (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact hk) hk1
  have hp2 : s2.reg (b + 10) = p := by
    rw [f2 _ (by omega) (by omega) (by omega) (by omega), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact hp
  have st3 := stAddI (Z := Y) (v := v) (d := b + 10) (x := b + 10) (n := p) (j := 1) (s := s2) (by omega)
    (by omega) hp2 (by omega)
  refine ⟨_, (st1.seq (st2.seq st3)).mono (by omega), by simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]; rw [o2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out],
    by simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; rw [a2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact k2, by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same], ?_⟩
  exact _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc1 (fun r hr => by
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), f2 _ (by omega) (by omega) (by omega) (by omega)]) (by simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; rw [a2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr])

theorem not_iter {A : ℕ} (c0 : ℕ) (hb8 : 8 ≤ b) (hbn : b + 40 < 2 ^ (Y + 1)) (hY : 3 ≤ Y)
    (hA : A < 2 ^ (Y + 1)) :
    ∀ (l : List ℕ) (s : St) (p k : ℕ), ECtx Y s v kr B tab e → s.reg (b + 10) = p → Hd s A p l →
      (∀ a ∈ l, a < 2 ^ Y) → p + l.length < 2 ^ Y → s.reg b = k → k + l.length < 2 ^ Y →
      ∃ s', Iter (notB b A) c0 l.length s s' (l.length * (c0 + 11 * U (Y + 1) v)) ∧
        s'.out = s.out ++ tapeOf e v kr B tab (notW k l) ∧ s'.arr = s.arr ∧
        s'.reg b = ((k + l.length : ℕ) : ℤ) ∧ ECtx Y s' v kr B tab e
  | [], s, p, k, hc, _, _, _, _, hk, _ =>
    ⟨s, (Iter.zero _ _ _).mono (by simp), by simp [notW, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil], rfl, by simpa using hk, hc⟩
  | a :: l, s, p, k, hc, hp, hd, hl, hpn, hk, hkn => by
    simp only [List.length_cons] at hpn hkn ⊢
    obtain ⟨s1, st1, o1, a1, k1, p1, hc1⟩ := notB_step hc hb8 hbn hY hA hp hd.head (hl a List.mem_cons_self)
      (by omega) hk (by omega)
    obtain ⟨s2, it2, o2, a2, k2, hc2⟩ := not_iter c0 hb8 hbn hY hA l s1 (p + 1) (k + 1) hc1 p1
      (hd.tail.of_arr (by rw [a1])) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (by omega) k1 (by omega)
    refine ⟨s2, Iter.succ' st1 it2, ?_, by rw [a2, a1],
      by rw [k2]; push_cast; ring, hc2⟩
    rw [o2, o1, List.append_assoc, ← _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append]; rfl

theorem notL_spec {A p k : ℕ} {l : List ℕ} {s : St} (hc : ECtx Y s v kr B tab e) (hb8 : 8 ≤ b)
    (hbn : b + 40 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hA : A < 2 ^ (Y + 1)) (hn : s.reg (b + 9) = l.length)
    (hp : s.reg (b + 10) = p) (hd : Hd s A p l) (hl : ∀ a ∈ l, a < 2 ^ Y) (hpn : p + l.length < 2 ^ Y)
    (hk : s.reg b = k) (hkn : k + l.length < 2 ^ Y) :
    ∃ s', Step (notL b A) s s' ((l.length + 1) * (12 * U (Y + 1) v)) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (notW k l) ∧ s'.arr = s.arr ∧
      s'.reg b = ((k + l.length : ℕ) : ℤ) ∧ ECtx Y s' v kr B tab e := by
  obtain ⟨s', it, h1, h2, h3, h4⟩ := not_iter (cN l.length 1) hb8 hbn hY hA l s p k hc hp hd hl hpn hk hkn
  exact ⟨s', (rep_iter (Y := Y) (W := v) (by omega) hn (by omega) it).mono (le_of_eq (by ring)), h1, h2, h3, h4⟩

/-! ### AND with one wire -/

def andB (b A : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 13)) (.idx A (b + 10))))
    (.seq (gate2M b 3 (b + 13) (b + 15)) (.ins (.op .add (.reg (b + 10)) (.reg (b + 10)) (.imm 1))))

/-- **The gates `andG w`** on the word at `A[p ..]`, the wire `w` in `b + 15`. -/
def andL (b A : ℕ) : Prog := .rep (.reg (b + 9)) (andB b A)

theorem andB_step {A p a k w : ℕ} {s : St} (hc : ECtx Y s v kr B tab e) (hb8 : 8 ≤ b)
    (hbn : b + 40 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hA : A < 2 ^ (Y + 1)) (hp : s.reg (b + 10) = p)
    (ha : s.arr A p = a) (hav : a < 2 ^ Y) (hp1 : p + 1 < 2 ^ Y) (hw : s.reg (b + 15) = w) (hwv : w < 2 ^ Y)
    (hk : s.reg b = k) (hk1 : k + 1 < 2 ^ Y) :
    ∃ s', Step (andB b A) s s' (15 * U (Y + 1) v) ∧ s'.out = s.out ++ tapeOf e v kr B tab [.and a w] ∧
      s'.arr = s.arr ∧ s'.reg b = ((k + 1 : ℕ) : ℤ) ∧ s'.reg (b + 10) = ((p + 1 : ℕ) : ℤ) ∧
      s'.reg (b + 15) = w ∧ ECtx Y s' v kr B tab e := by
  have st1 := stLoad (Z := Y) (v := v) (d := b + 13) (A := A) (r := b + 10) (i := p) (x := a) (s := s)
    (by omega) hA (by omega) hp (by omega) ha hav
  have hc1 : ECtx Y (s.setReg (b + 13) a) v kr B tab e := ECtx.setReg hc (by omega) _
  have hg : g2 3 a w = .and a w := by simp [g2]
  obtain ⟨s2, st2, o2, a2, k2, f2⟩ := gate2M_spec (Z := Y) (b := b) (tg := 3) (x := b + 13) (y := b + 15)
    (tx := a) (ty := w) (k := k) (g2 3 a w) (g2_bits 3 a w v (Or.inl rfl)) hc1 hb8 (by omega) (by omega) hY
    (_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _) (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact hw) hav hwv (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact hk) hk1
  rw [hg] at o2
  have hp2 : s2.reg (b + 10) = p := by
    rw [f2 _ (by omega) (by omega) (by omega) (by omega), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact hp
  have st3 := stAddI (Z := Y) (v := v) (d := b + 10) (x := b + 10) (n := p) (j := 1) (s := s2) (by omega)
    (by omega) hp2 (by omega)
  refine ⟨_, (st1.seq (st2.seq st3)).mono (by omega), by simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]; rw [o2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out],
    by simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; rw [a2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact k2, by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same],
    ?_, ?_⟩
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), f2 _ (by omega) (by omega) (by omega) (by omega), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]
    exact hw
  · exact _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc1 (fun r hr => by
      rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), f2 _ (by omega) (by omega) (by omega) (by omega)])
      (by simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; rw [a2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr])

theorem and_iter {A w : ℕ} (c0 : ℕ) (hb8 : 8 ≤ b) (hbn : b + 40 < 2 ^ (Y + 1)) (hY : 3 ≤ Y)
    (hA : A < 2 ^ (Y + 1)) (hwv : w < 2 ^ Y) :
    ∀ (l : List ℕ) (s : St) (p k : ℕ), ECtx Y s v kr B tab e → s.reg (b + 10) = p → Hd s A p l →
      (∀ a ∈ l, a < 2 ^ Y) → p + l.length < 2 ^ Y → s.reg (b + 15) = w → s.reg b = k → k + l.length < 2 ^ Y →
      ∃ s', Iter (andB b A) c0 l.length s s' (l.length * (c0 + 15 * U (Y + 1) v)) ∧
        s'.out = s.out ++ tapeOf e v kr B tab (andG w l) ∧ s'.arr = s.arr ∧
        s'.reg b = ((k + l.length : ℕ) : ℤ) ∧ ECtx Y s' v kr B tab e
  | [], s, p, k, hc, _, _, _, _, _, hk, _ =>
    ⟨s, (Iter.zero _ _ _).mono (by simp), by simp [andG, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil], rfl, by simpa using hk, hc⟩
  | a :: l, s, p, k, hc, hp, hd, hl, hpn, hw, hk, hkn => by
    simp only [List.length_cons] at hpn hkn ⊢
    obtain ⟨s1, st1, o1, a1, k1, p1, w1, hc1⟩ := andB_step hc hb8 hbn hY hA hp hd.head
      (hl a List.mem_cons_self) (by omega) hw hwv hk (by omega)
    obtain ⟨s2, it2, o2, a2, k2, hc2⟩ := and_iter c0 hb8 hbn hY hA hwv l s1 (p + 1) (k + 1) hc1 p1
      (hd.tail.of_arr (by rw [a1])) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (by omega) w1 k1 (by omega)
    refine ⟨s2, Iter.succ' st1 it2, ?_, by rw [a2, a1],
      by rw [k2]; push_cast; ring, hc2⟩
    rw [o2, o1, List.append_assoc, ← _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append]; rfl

theorem andL_spec {A p k w : ℕ} {l : List ℕ} {s : St} (hc : ECtx Y s v kr B tab e) (hb8 : 8 ≤ b)
    (hbn : b + 40 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hA : A < 2 ^ (Y + 1)) (hn : s.reg (b + 9) = l.length)
    (hp : s.reg (b + 10) = p) (hd : Hd s A p l) (hl : ∀ a ∈ l, a < 2 ^ Y) (hpn : p + l.length < 2 ^ Y)
    (hw : s.reg (b + 15) = w) (hwv : w < 2 ^ Y) (hk : s.reg b = k) (hkn : k + l.length < 2 ^ Y) :
    ∃ s', Step (andL b A) s s' ((l.length + 1) * (16 * U (Y + 1) v)) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (andG w l) ∧ s'.arr = s.arr ∧
      s'.reg b = ((k + l.length : ℕ) : ℤ) ∧ ECtx Y s' v kr B tab e := by
  obtain ⟨s', it, h1, h2, h3, h4⟩ := and_iter (cN l.length 1) hb8 hbn hY hA hwv l s p k hc hp hd hl hpn hw hk hkn
  exact ⟨s', (rep_iter (Y := Y) (W := v) (by omega) hn (by omega) it).mono (le_of_eq (by ring)), h1, h2, h3, h4⟩

end M

end B1b

end IBC

end LinearQuerySynthesis
