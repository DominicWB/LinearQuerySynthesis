import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Ent2

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
`decTabP g b`: the parameter stage `prmP b`, then the table writer `wrLoop` three times, with the entries
`bnBody`, `caBody`, `cmBody`, into the arrays `g + 14, g + 16, g + 18` (counter `b + 21`, entry `b + 22`).

**`decTab_main`**: at every width `Z` with `b + 128 < 2^Z`, `4n + 20 ≤ Z` and `VB n p < 2^Z`, the three tables
of `envWRb` are written, registers below `b`, the other arrays below `a` and the tape are kept, and the time is
at most `Tot n p · uC Z`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined GF2

/-- **The program of `DecTabW`.** -/
def decTabP (g b : ℕ) : Prog :=
  .seq (prmP b) (.seq (wrLoop (g + 14) (b + 21) (b + 22) (b + 14) (bnBody b))
    (.seq (wrLoop (g + 16) (b + 21) (b + 22) (b + 15) (caBody b)) (wrLoop (g + 18) (b + 21) (b + 22) (b + 16) (cmBody b))))

/-- **The time in units.** -/
def Tot (n p : ℕ) : ℕ :=
  costA n + costB n + costC n p + (1 + Prm.J n * WRowT.S6 n p * (3 + cE6 n p)) +
    (1 + Prm.J n * WRowT.S7 n * (3 + cE7 n)) + (1 + Prm.J n * WRowT.S8 n * (3 + cE8 n))

theorem PrmV.frm {b n p : ℕ} {t t' : St} (h : PrmV b n p t) (hf : ∀ j, j < b + 20 → t'.reg j = t.reg j)
    (hb : 2 ≤ b) : PrmV b n p t' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := h
  exact ⟨by rw [hf 0 (by omega)]; exact h0, by rw [hf 1 (by omega)]; exact h1, by rw [hf b (by omega)]; exact h2,
    by rw [hf _ (by omega)]; exact h3, by rw [hf _ (by omega)]; exact h4, by rw [hf _ (by omega)]; exact h5,
    by rw [hf _ (by omega)]; exact h6, by rw [hf _ (by omega)]; exact h7, by rw [hf _ (by omega)]; exact h8,
    by rw [hf _ (by omega)]; exact h9, by rw [hf _ (by omega)]; exact h10, by rw [hf _ (by omega)]; exact h11,
    by rw [hf _ (by omega)]; exact h12, by rw [hf _ (by omega)]; exact h13, by rw [hf _ (by omega)]; exact h14,
    by rw [hf _ (by omega)]; exact h15, by rw [hf _ (by omega)]; exact h16, by rw [hf _ (by omega)]; exact h17,
    by rw [hf _ (by omega)]; exact h18, by rw [hf _ (by omega)]; exact h19⟩

@[simp] theorem setArr_reg : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr :=
  @_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr
@[simp] theorem setArr_out : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.out_setArr :=
  @_root_.LinearQuerySynthesis.IBC.B1a.out_setArr
theorem setArr_arr_ne {s : St} {A B i : ℕ} {x : ℤ} (h : B ≠ A) : (s.setArr A i x).arr B = s.arr B  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other, *]

/-- The invariant of the table writers: the numbers, the frame to the initial state, and two arrays. -/
def TInv (b g a n p : ℕ) (s0 : St) (A₁ A₂ : ℕ) (F₁ F₂ : ℕ → ℤ) (t : St) : Prop :=
  PrmV b n p t ∧ (∀ j < b, t.reg j = s0.reg j) ∧
    (∀ A < a, A ≠ g + 14 → A ≠ g + 16 → A ≠ g + 18 → t.arr A = s0.arr A) ∧ t.out = s0.out ∧
    (∀ i, t.arr A₁ i = F₁ i) ∧ ∀ i, t.arr A₂ i = F₂ i

theorem TInv.setArr {b g a n p : ℕ} {s0 : St} {A A₁ A₂ : ℕ} {F₁ F₂ : ℕ → ℤ} {t : St} (h : TInv b g a n p s0 A₁ A₂ F₁ F₂ t)
    (hA : A = g + 14 ∨ A = g + 16 ∨ A = g + 18) (h1 : A ≠ A₁) (h2 : A ≠ A₂) (i : ℕ) (x : ℤ) :
    TInv b g a n p s0 A₁ A₂ F₁ F₂ (t.setArr A i x) := by
  obtain ⟨v, r, ar, o, f1, f2⟩ := h
  refine ⟨v, r, fun B hB b1 b2 b3 => ?_, o, fun i => ?_, fun i => ?_⟩
  · rw [setArr_arr_ne (by omega)]; exact ar B hB b1 b2 b3
  · rw [setArr_arr_ne (Ne.symm h1)]; exact f1 i
  · rw [setArr_arr_ne (Ne.symm h2)]; exact f2 i

theorem TInv.setReg {b g a n p : ℕ} {s0 : St} {A₁ A₂ : ℕ} {F₁ F₂ : ℕ → ℤ} {t : St} (h : TInv b g a n p s0 A₁ A₂ F₁ F₂ t)
    (hb : 8 ≤ b) (x : ℤ) : TInv b g a n p s0 A₁ A₂ F₁ F₂ (t.setReg (b + 21) x) := by
  obtain ⟨v, r, ar, o, f1, f2⟩ := h
  exact ⟨v.frm (fun j hj => reg_set_ne (by omega)) (by omega), fun j hj => by rw [reg_set_ne (by omega)]; exact r j hj,
    ar, o, f1, f2⟩

theorem TInv.frm {b g a n p : ℕ} {s0 : St} {A₁ A₂ : ℕ} {F₁ F₂ : ℕ → ℤ} {t t' : St}
    (h : TInv b g a n p s0 A₁ A₂ F₁ F₂ t) (hb : 8 ≤ b) (hf : Frm (b + 22) (b + 128) t t') :
    TInv b g a n p s0 A₁ A₂ F₁ F₂ t' := by
  obtain ⟨v, r, ar, o, f1, f2⟩ := h
  refine ⟨v.frm (fun j hj => hf.1 j (by omega)) (by omega), fun j hj => by rw [hf.1 j (by omega)]; exact r j hj,
    fun A hA a1 a2 a3 => by rw [hf.2.1]; exact ar A hA a1 a2 a3, by rw [hf.2.2]; exact o,
    fun i => by rw [hf.2.1]; exact f1 i, fun i => by rw [hf.2.1]; exact f2 i⟩

theorem bit_lt {x : ℕ} : ((x % 2 : ℕ) : ℤ).natAbs < 2 ^ 1 := by
  have := Nat.mod_lt x (show 0 < 2 by norm_num); simp; omega

theorem wr_cost {Z len c : ℕ} : (3 * Z + 4) + len * (3 * cB Z + c * uC Z + 10 * Z + 2 * 1 + 8) ≤
    (1 + len * (3 + c)) * uC Z := by
  have h1 : 3 * cB Z + c * uC Z + 10 * Z + 2 * 1 + 8 ≤ (3 + c) * uC Z := by unfold uC; nlinarith
  have h2 := Nat.mul_le_mul_left len h1
  have h3 : 3 * Z + 4 ≤ uC Z := by unfold uC cB; nlinarith
  calc _ ≤ uC Z + len * ((3 + c) * uC Z) := by omega
    _ = _ := by ring

theorem tz6 (n p r i : ℕ) : (WRowT.envWRb n p r).tz 6 i =
    if i < Prm.J n * WRowT.S6 n p then WRowT.bnF n p r (i / WRowT.S6 n p) (i % WRowT.S6 n p) else 0 := by
  simp [WRowT.envWRb, WRowT.tzRb, WRowT.tzR]

theorem tz7 (n p r i : ℕ) : (WRowT.envWRb n p r).tz 7 i =
    if i < Prm.J n * WRowT.S7 n then WRowT.caF n p r (i / WRowT.S7 n) (i % WRowT.S7 n) else 0 := by
  simp [WRowT.envWRb, WRowT.tzRb, WRowT.tzR]

theorem tz8 (n p r i : ℕ) : (WRowT.envWRb n p r).tz 8 i =
    if i < Prm.J n * WRowT.S8 n then WRowT.cmF n p r (i / WRowT.S8 n) (i % WRowT.S8 n) else 0 := by
  simp [WRowT.envWRb, WRowT.tzRb, WRowT.tzR]

theorem PrmV.l7 {b n p : ℕ} {t : St} (h : PrmV b n p t) : t.reg (b + 15) = ((Prm.J n * WRowT.S7 n : ℕ) : ℤ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := h; exact h15

theorem PrmV.l8 {b n p : ℕ} {t : St} (h : PrmV b n p t) : t.reg (b + 16) = ((Prm.J n * WRowT.S8 n : ℕ) : ℤ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := h; exact h16

theorem bnF_bit (n p r i z : ℕ) : (WRowT.bnF n p r i z).natAbs < 2 ^ 1 := by rw [bnF_eq]; exact bit_lt
theorem caF_bit (n p r i z : ℕ) : (WRowT.caF n p r i z).natAbs < 2 ^ 1 := by rw [caF_eq]; exact bit_lt
theorem cmF_bit (n p r i z : ℕ) : (WRowT.cmF n p r i z).natAbs < 2 ^ 1 := by rw [cmF_eq]; exact bit_lt

/-- **The program writes the three tables**, within `Tot n p · uC Z`. -/
theorem decTab_main {Z g b a n p : ℕ} (r : ℕ) (s0 : St) (hg : 4 ≤ g) (hb : 8 ≤ b) (ha : g + 2 + 2 * 98 ≤ a)
    (hbZ : b + 128 < 2 ^ Z) (haZ : a < 2 ^ Z) (hnZ : 4 * n + 20 ≤ Z) (hVB : VB n p < 2 ^ Z)
    (h0 : s0.reg 0 = (n : ℤ)) (h1 : s0.reg 1 = (p : ℤ)) (hz : ∀ t, 6 ≤ t → t ≤ 8 → ∀ i, s0.arr (g + 2 + 2 * t) i = 0) :
    (∀ t, 6 ≤ t → t ≤ 8 → ∀ i, ((decTabP g b).run s0).val.arr (g + 2 + 2 * t) i = (WRowT.envWRb n p r).tz t i) ∧
      (∀ j < b, ((decTabP g b).run s0).val.reg j = s0.reg j) ∧
      (∀ A < a, A ≠ g + 14 → A ≠ g + 16 → A ≠ g + 18 → ((decTabP g b).run s0).val.arr A = s0.arr A) ∧
      ((decTabP g b).run s0).val.out = s0.out ∧ ((decTabP g b).run s0).cost ≤ Tot n p * uC Z := by
  have hZ8 := Z_ge_8 hbZ
  have hV := P6_le_VB n p
  obtain ⟨-, -, -, -, -, -, -, d8, d9, d10, -, -⟩ := P6_facts n p
  have hS6 : WRowT.S6 n p = Prm.L n p * fieldDeg n * WRowT.sB n := rfl
  have hS7 : WRowT.S7 n = WRowT.sB n * (WRowT.sB n + 1) * fieldDeg n := rfl
  have hS8 : WRowT.S8 n = WRowT.sB n * (WRowT.sB n + 1) * fieldDeg n * fieldDeg n := rfl
  rw [← hS6] at d8; rw [← hS7] at d9; rw [← hS8] at d10
  have z6 := hz 6 (by omega) (by omega)
  have z7 := hz 7 (by omega) (by omega)
  have z8 := hz 8 (by omega) (by omega)
  simp only [show g + 2 + 2 * 6 = g + 14 by ring, show g + 2 + 2 * 7 = g + 16 by ring,
    show g + 2 + 2 * 8 = g + 18 by ring] at z6 z7 z8
  -- the numbers
  obtain ⟨pv, pf, pc⟩ := prmP_spec (Z := Z) (b := b) (n := n) (p := p) s0 hb hbZ hnZ hVB h0 h1
  set s1 := ((prmP b).run s0).val with hs1
  set F6 : ℕ → ℤ := fun k => WRowT.bnF n p r (k / WRowT.S6 n p) (k % WRowT.S6 n p) with hF6
  set F7 : ℕ → ℤ := fun k => WRowT.caF n p r (k / WRowT.S7 n) (k % WRowT.S7 n) with hF7
  set F8 : ℕ → ℤ := fun k => WRowT.cmF n p r (k / WRowT.S8 n) (k % WRowT.S8 n) with hF8
  set T6 : ℕ → ℤ := fun i => if i < Prm.J n * WRowT.S6 n p then F6 i else 0 with hT6
  set T7 : ℕ → ℤ := fun i => if i < Prm.J n * WRowT.S7 n then F7 i else 0 with hT7
  have I1 : TInv b g a n p s0 (g + 16) (g + 18) (fun _ => 0) (fun _ => 0) s1 :=
    ⟨pv, fun j hj => pf.1 j (by omega), fun A _ _ _ _ => by rw [pf.2.1], pf.2.2, fun i => by rw [pf.2.1]; exact z7 i,
      fun i => by rw [pf.2.1]; exact z8 i⟩
  -- table 6
  have W6 := wrLoop_spec (g + 14) (b + 21) (b + 22) (b + 14) (bnBody b) (Prm.J n * WRowT.S6 n p) Z 1
    (cE6 n p * uC Z) F6 (TInv b g a n p s0 (g + 16) (g + 18) (fun _ => 0) (fun _ => 0)) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (fun k _ => bnF_bit n p r _ _)
    (fun t i x h => h.setArr (by omega) (by omega) (by omega) i x) (fun t x h => h.setReg hb x)
    (fun k hk t ⟨ht, htk⟩ => by
      obtain ⟨e1, e2, e3⟩ := bnBody_spec (Z := Z) (b := b) (n := n) (p := p) (k := k) r t hb hbZ hnZ hVB ht.1 htk hk
      exact ⟨⟨ht.frm hb e2, by rw [e2.1 _ (by omega)]; exact htk, e1, by rw [e2.2.1]⟩, e3⟩)
  obtain ⟨⟨J2, A2⟩, c2⟩ := W6 s1 ⟨I1, pv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun i => by rw [pf.2.1]; exact z6 i⟩
  set s2 := ((wrLoop (g + 14) (b + 21) (b + 22) (b + 14) (bnBody b)).run s1).val with hs2
  have I2 : TInv b g a n p s0 (g + 14) (g + 18) T6 (fun _ => 0) s2 :=
    ⟨J2.1, J2.2.1, J2.2.2.1, J2.2.2.2.1, A2, J2.2.2.2.2.2⟩
  -- table 7
  have W7 := wrLoop_spec (g + 16) (b + 21) (b + 22) (b + 15) (caBody b) (Prm.J n * WRowT.S7 n) Z 1
    (cE7 n * uC Z) F7 (TInv b g a n p s0 (g + 14) (g + 18) T6 (fun _ => 0)) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (fun k _ => caF_bit n p r _ _)
    (fun t i x h => h.setArr (by omega) (by omega) (by omega) i x) (fun t x h => h.setReg hb x)
    (fun k hk t ⟨ht, htk⟩ => by
      obtain ⟨e1, e2, e3⟩ := caBody_spec (Z := Z) (b := b) (n := n) (p := p) (k := k) r t hb hbZ hnZ hVB ht.1 htk hk
      exact ⟨⟨ht.frm hb e2, by rw [e2.1 _ (by omega)]; exact htk, e1, by rw [e2.2.1]⟩, e3⟩)
  obtain ⟨⟨J3, A3⟩, c3⟩ := W7 s2 ⟨I2, J2.1.l7, J2.2.2.2.2.1⟩
  set s3 := ((wrLoop (g + 16) (b + 21) (b + 22) (b + 15) (caBody b)).run s2).val with hs3
  have I3 : TInv b g a n p s0 (g + 14) (g + 16) T6 T7 s3 :=
    ⟨J3.1, J3.2.1, J3.2.2.1, J3.2.2.2.1, J3.2.2.2.2.1, A3⟩
  -- table 8
  have W8 := wrLoop_spec (g + 18) (b + 21) (b + 22) (b + 16) (cmBody b) (Prm.J n * WRowT.S8 n) Z 1
    (cE8 n * uC Z) F8 (TInv b g a n p s0 (g + 14) (g + 16) T6 T7) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (fun k _ => cmF_bit n p r _ _)
    (fun t i x h => h.setArr (by omega) (by omega) (by omega) i x) (fun t x h => h.setReg hb x)
    (fun k hk t ⟨ht, htk⟩ => by
      obtain ⟨e1, e2, e3⟩ := cmBody_spec (Z := Z) (b := b) (n := n) (p := p) (k := k) r t hb hbZ hnZ hVB ht.1 htk hk
      exact ⟨⟨ht.frm hb e2, by rw [e2.1 _ (by omega)]; exact htk, e1, by rw [e2.2.1]⟩, e3⟩)
  obtain ⟨⟨J4, A4⟩, c4⟩ := W8 s3 ⟨I3, J3.1.l8, J3.2.2.2.2.2⟩
  set s4 := ((wrLoop (g + 18) (b + 21) (b + 22) (b + 16) (cmBody b)).run s3).val with hs4
  have E : Ev s0 (decTabP g b) s4 ((costA n + costB n + costC n p) * uC Z +
      ((3 * Z + 4 + Prm.J n * WRowT.S6 n p * (3 * cB Z + cE6 n p * uC Z + 10 * Z + 2 * 1 + 8)) +
      ((3 * Z + 4 + Prm.J n * WRowT.S7 n * (3 * cB Z + cE7 n * uC Z + 10 * Z + 2 * 1 + 8)) +
      (3 * Z + 4 + Prm.J n * WRowT.S8 n * (3 * cB Z + cE8 n * uC Z + 10 * Z + 2 * 1 + 8))))) :=
    (Ev.of pc).seq ((Ev.of c2).seq ((Ev.of c3).seq (Ev.of c4)))
  rw [E.1]
  refine ⟨fun t ht1 ht2 i => ?_, J4.2.1, J4.2.2.1, J4.2.2.2.1, E.2.trans ?_⟩
  · interval_cases t
    · rw [tz6]; exact J4.2.2.2.2.1 i
    · rw [tz7]; exact J4.2.2.2.2.2 i
    · rw [tz8]; exact A4 i
  · have w6 := wr_cost (Z := Z) (len := Prm.J n * WRowT.S6 n p) (c := cE6 n p)
    have w7 := wr_cost (Z := Z) (len := Prm.J n * WRowT.S7 n) (c := cE7 n)
    have w8 := wr_cost (Z := Z) (len := Prm.J n * WRowT.S8 n) (c := cE8 n)
    unfold Tot
    have e : (costA n + costB n + costC n p + (1 + Prm.J n * WRowT.S6 n p * (3 + cE6 n p)) +
        (1 + Prm.J n * WRowT.S7 n * (3 + cE7 n)) + (1 + Prm.J n * WRowT.S8 n * (3 + cE8 n))) * uC Z =
        (costA n + costB n + costC n p) * uC Z + ((1 + Prm.J n * WRowT.S6 n p * (3 + cE6 n p)) * uC Z +
        ((1 + Prm.J n * WRowT.S7 n * (3 + cE7 n)) * uC Z + (1 + Prm.J n * WRowT.S8 n * (3 + cE8 n)) * uC Z)) := by ring
    rw [e]; omega

end W1y

end IBC

end LinearQuerySynthesis
