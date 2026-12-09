import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Arith3

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
* `pmodP a f fs u c B`: `c:= pmodAux F Fu A` (`F ≠ 0`, `fs = size F`, `A, F < 2^{Bv}`), scratch
  `c + 1 … c + 13`; `pmodP_spec`.
* `mulGP x y f fs pw c B`: `c:= pmod (pmul X Y) F % 2^{size F - 1}` for residues `X, Y`, scratch
  `c + 1 … c + 26`; `mulGP_spec` (the product in `GF F`, `GF.mul_val`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined GF2

/-! ### The reduction -/

/-- One reduction step (or none, once the remainder is reduced). -/
def pmodBody (f fs c B : ℕ) : Prog := Prog.seqs [
  sizeP (c + 1) (c + 2) B,
  .ins (.op .lt (.reg (c + 4)) (.reg (c + 2)) (.reg fs)),
  .ite (.reg (c + 4)) .skip (Prog.seqs [
      .ins (.op .sub (.reg (c + 5)) (.reg (c + 2)) (.reg fs)),
      pw2P (c + 5) (c + 6),
      .ins (.op .mul (.reg (c + 7)) (.reg (c + 6)) (.reg f)),
      xorP (c + 1) (c + 7) (c + 8) B,
      .ins (.mov (.reg (c + 1)) (.reg (c + 8)))])]

/-- `c := pmodAux F Fu A`. -/
def pmodP (a f fs u c B : ℕ) : Prog :=
  Prog.seqs [.ins (.mov (.reg (c + 1)) (.reg a)), .rep (.reg u) (pmodBody f fs c B),
    .ins (.mov (.reg c) (.reg (c + 1)))]

theorem pmodAux_small {f a : ℕ} (h : a.size < f.size) : ∀ k, pmodAux f k a = a
  | 0 => rfl
  | k + 1 => by rw [pmodAux, ite_eq_left h]

/-- **One step of the reduction**: from the remainder `Cur` in register `c + 1`, the body leaves
`Cur` if it is reduced and `pmodStep F Cur` otherwise. -/
theorem pmodBody_spec {Z f fs c B F Bv Cur : ℕ} (t : St) (hZ : 2 ≤ Z) (hf : f < 2 ^ Z) (hfs : fs < 2 ^ Z)
    (hc : c + 14 < 2 ^ Z) (hB : B < 2 ^ Z) (hfw : f < c ∨ c + 14 ≤ f) (hfsw : fs < c ∨ c + 14 ≤ fs)
    (hBw : B < c ∨ c + 14 ≤ B) (h1 : t.reg (c + 1) = (Cur : ℤ)) (tf : t.reg f = (F : ℤ))
    (tfs : t.reg fs = (F.size : ℤ)) (tB : t.reg B = (Bv : ℤ)) (hF0 : F ≠ 0) (hCur : Cur < 2 ^ Bv)
    (hFB : F < 2 ^ Bv) (hBZ : Bv + 2 ≤ Z) :
    Frm (c + 1) (c + 14) t ((pmodBody f fs c B).run t).val ∧
      ((pmodBody f fs c B).run t).val.reg (c + 1) =
        (((if Cur.size < F.size then Cur else pmodStep F Cur) : ℕ) : ℤ) ∧
      ((pmodBody f fs c B).run t).cost ≤ (16 * Bv + 15) * uC Z := by
  have hBz : 2 ^ Bv < 2 ^ Z := two_pow_lt (by omega)
  have hBv2 : Bv < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' Bv) hBz.le
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  have hFsB : F.size ≤ Bv := Nat.size_le.2 hFB
  obtain ⟨z1, z2, z3⟩ := sizeP_spec (x := c + 1) (c := c + 2) (B := B) (X := Cur) (Bv := Bv) t (by omega)
    (by omega) (by omega) hB (by omega) (by omega) h1 tB hCur (by omega)
  set t1 := ((sizeP (c + 1) (c + 2) B).run t).val with ht1
  have hCs : Cur.size ≤ Bv := Nat.size_le.2 hCur
  have t1f : t1.reg f = F := by rw [z2.1 f (by omega)]; exact tf
  have t1fs : t1.reg fs = F.size := by rw [z2.1 fs (by omega)]; exact tfs
  have t1B : t1.reg B = Bv := by rw [z2.1 B (by omega)]; exact tB
  have t11 : t1.reg (c + 1) = Cur := by rw [z2.1 (c + 1) (by omega)]; exact h1
  have e2 : Ev t1 (.ins (.op .lt (.reg (c + 4)) (.reg (c + 2)) (.reg fs)))
      (t1.setReg (c + 4) ((if Cur.size < F.size then 1 else 0 : ℕ) : ℤ)) (uC Z) := by
    refine Ev.op ?_ (by omega) (aok_reg (by omega) z1 (by omega)) (aok_reg hfs t1fs (by omega))
      (natAbs_cast_lt (by split_ifs <;> omega))
    regs
    by_cases hlt : Cur.size < F.size
    · simp [z1, t1fs, hlt]
    · simp [z1, t1fs, hlt]
  set t2 := t1.setReg (c + 4) ((if Cur.size < F.size then 1 else 0 : ℕ) : ℤ) with ht2
  by_cases hlt : Cur.size < F.size
  · -- reduced: nothing changes
    have e3 : Ev t2 (.ite (.reg (c + 4)) .skip (Prog.seqs [
        .ins (.op .sub (.reg (c + 5)) (.reg (c + 2)) (.reg fs)), pw2P (c + 5) (c + 6),
        .ins (.op .mul (.reg (c + 7)) (.reg (c + 6)) (.reg f)), xorP (c + 1) (c + 7) (c + 8) B,
        .ins (.mov (.reg (c + 1)) (.reg (c + 8)))])) t2 (uC Z + 0) :=
      Ev.iteT (by omega) (by rw [ht2]; regs; exact natAbs_cast_lt (by split_ifs <;> omega))
        (by rw [ht2]; regs; simp [hlt]) (Ev.skip t2)
    have E : Ev t (pmodBody f fs c B) t2 ((4 * Bv + 3) * uC Z + (uC Z + ((uC Z + 0) + 0))) :=
      (Ev.of z3).seq (e2.seq (e3.seq (Ev.skip _)))
    rw [E.1]
    refine ⟨(z2.mono (lo' := c + 1) (hi' := c + 14) (by omega) (by omega)).set' (by omega) (by omega),
      by rw [ht2]; regs; simp only [hlt, ↓reduceIte]; exact t11, E.2.trans ?_⟩
    have e1 : (4 * Bv + 3) * uC Z + (uC Z + (uC Z + 0 + 0)) = 4 * (Bv * uC Z) + 5 * uC Z := by ring
    have e2 : (16 * Bv + 15) * uC Z = 16 * (Bv * uC Z) + 15 * uC Z := by ring
    rw [e1, e2]; omega
  · -- one step `Cur ^^^ F 2^{size Cur - size F}`
    have hle : F.size ≤ Cur.size := by omega
    obtain ⟨K, hK⟩ : ∃ K, K = Cur.size - F.size := ⟨_, rfl⟩
    have hKB : K ≤ Bv := by omega
    have hFK : F * 2 ^ K < 2 ^ Cur.size := by
      have := Nat.lt_size_self F
      calc F * 2 ^ K < 2 ^ F.size * 2 ^ K := Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
        _ = 2 ^ Cur.size := by rw [← pow_add]; congr 1; omega
    have hFKB : F * 2 ^ K < 2 ^ Bv := lt_of_lt_of_le hFK (two_pow_le hCs)
    have e4 : Ev t2 (.ins (.op .sub (.reg (c + 5)) (.reg (c + 2)) (.reg fs))) (t2.setReg (c + 5) (K : ℤ)) (uC Z) := by
      refine Ev.op ?_ (by omega) (aok_reg (by omega) (by rw [ht2]; regs; exact z1) (by omega))
        (aok_reg hfs (by rw [ht2]; regs; exact t1fs) (by omega)) (natAbs_cast_lt (by omega))
      regs; rw [ht2]; regs; rw [z1, t1fs, hK]; omega
    set t3 := t2.setReg (c + 5) (K : ℤ) with ht3
    obtain ⟨w1, w2, w3⟩ := pw2P_spec (Z := Z) (k := c + 5) (r := c + 6) (K := K) t3 (by omega) (by omega) (by omega)
      (by omega) (by rw [ht3]; regs) (by omega)
    set t4 := ((pw2P (c + 5) (c + 6)).run t3).val with ht4
    have t4f : t4.reg f = F := by rw [w2.1 f (by omega), ht3, ht2]; regs; exact t1f
    have e5 : Ev t4 (.ins (.op .mul (.reg (c + 7)) (.reg (c + 6)) (.reg f))) (t4.setReg (c + 7) ((F * 2 ^ K : ℕ) : ℤ))
        (uC Z) := by
      refine Ev.op ?_ (by omega) (aok_reg (by omega) w1 (lt_of_le_of_lt (two_pow_le hKB) hBz))
        (aok_reg hf t4f (by omega)) (natAbs_cast_lt (by omega))
      regs; rw [w1, t4f]; push_cast; ring
    set t5 := t4.setReg (c + 7) ((F * 2 ^ K : ℕ) : ℤ) with ht5
    have t51 : t5.reg (c + 1) = Cur := by
      rw [ht5, reg_set_ne (by omega), w2.1 (c + 1) (by omega), ht3, ht2]; regs; exact t11
    have t5B : t5.reg B = Bv := by rw [ht5, reg_set_ne (by omega), w2.1 B (by omega), ht3, ht2]; regs; exact t1B
    obtain ⟨x1, x2, x3⟩ := xorP_spec (x := c + 1) (y := c + 7) (c := c + 8) (B := B) (X := Cur) (Y := F * 2 ^ K)
      (Bv := Bv) t5 hZ (by omega) (by omega) (by omega) hB (by omega) (by omega) (by omega) t51
      (by rw [ht5]; regs) t5B hCur hFKB (by omega)
    set t6 := ((xorP (c + 1) (c + 7) (c + 8) B).run t5).val with ht6
    have hstep : Cur ^^^ F * 2 ^ K = pmodStep F Cur := by
      rw [pmodStep, Nat.shiftLeft_eq, hK]
    have hdec : (pmodStep F Cur).size < Cur.size := size_pmodStep hF0 hle
    have hnew : Cur ^^^ F * 2 ^ K < 2 ^ Bv := by
      rw [hstep]; exact lt_of_lt_of_le (Nat.lt_size_self _) (two_pow_le (by omega))
    have e6 : Ev t6 (.ins (.mov (.reg (c + 1)) (.reg (c + 8)))) (t6.setReg (c + 1) ((Cur ^^^ F * 2 ^ K : ℕ) : ℤ))
        (uC Z) := Ev.mov (by regs; exact x1) (by omega) (aok_reg (by omega) x1 (by omega))
    have e3 : Ev t2 (.ite (.reg (c + 4)) .skip (Prog.seqs [
        .ins (.op .sub (.reg (c + 5)) (.reg (c + 2)) (.reg fs)), pw2P (c + 5) (c + 6),
        .ins (.op .mul (.reg (c + 7)) (.reg (c + 6)) (.reg f)), xorP (c + 1) (c + 7) (c + 8) B,
        .ins (.mov (.reg (c + 1)) (.reg (c + 8)))])) (t6.setReg (c + 1) ((Cur ^^^ F * 2 ^ K : ℕ) : ℤ))
        (uC Z + (uC Z + ((2 * K + 2) * uC Z + (uC Z + ((10 * Bv + 5) * uC Z + (uC Z + 0)))))) :=
      Ev.iteF (by omega) (by rw [ht2]; regs; simp [hlt])
        (e4.seq ((Ev.of w3).seq (e5.seq ((Ev.of x3).seq (e6.seq (Ev.skip _))))))
    have E : Ev t (pmodBody f fs c B) (t6.setReg (c + 1) ((Cur ^^^ F * 2 ^ K : ℕ) : ℤ))
        ((4 * Bv + 3) * uC Z + (uC Z + ((uC Z + (uC Z + ((2 * K + 2) * uC Z + (uC Z +
          ((10 * Bv + 5) * uC Z + (uC Z + 0)))))) + 0))) :=
      (Ev.of z3).seq (e2.seq (e3.seq (Ev.skip _)))
    rw [E.1]
    refine ⟨?_, by rw [ite_eq_right hlt, ← hstep]; regs, E.2.trans ?_⟩
    · exact (((((z2.mono (lo' := c + 1) (hi' := c + 14) (by omega) (by omega)).set' (by omega) (by omega)).set'
        (by omega) (by omega)).trans (w2.mono (by omega) (by omega))).set' (by omega) (by omega)).trans
        (x2.mono (by omega) (by omega)) |>.set' (by omega) (by omega)
    · have h1 : K * uC Z ≤ Bv * uC Z := Nat.mul_le_mul_right _ hKB
      have e1 : (4 * Bv + 3) * uC Z + (uC Z + ((uC Z + (uC Z + ((2 * K + 2) * uC Z + (uC Z +
          ((10 * Bv + 5) * uC Z + (uC Z + 0)))))) + 0)) = 14 * (Bv * uC Z) + 15 * uC Z + 2 * (K * uC Z) := by
        ring
      have e2 : (16 * Bv + 15) * uC Z = 16 * (Bv * uC Z) + 15 * uC Z := by ring
      rw [e1, e2]; omega

theorem pmodP_spec {Z a f fs u c B A F Fu Bv : ℕ} (s : St) (hZ : 2 ≤ Z) (ha : a < 2 ^ Z) (hf : f < 2 ^ Z)
    (hfs : fs < 2 ^ Z) (hu : u < 2 ^ Z) (hc : c + 14 < 2 ^ Z) (hB : B < 2 ^ Z) (_haw : a < c ∨ c + 14 ≤ a)
    (hfw : f < c ∨ c + 14 ≤ f) (hfsw : fs < c ∨ c + 14 ≤ fs) (huw : u < c ∨ c + 14 ≤ u)
    (hBw : B < c ∨ c + 14 ≤ B) (hA : s.reg a = (A : ℤ)) (hF : s.reg f = (F : ℤ))
    (hFs : s.reg fs = (F.size : ℤ)) (hU : s.reg u = (Fu : ℤ)) (hBv : s.reg B = (Bv : ℤ)) (hF0 : F ≠ 0)
    (hAB : A < 2 ^ Bv) (hFB : F < 2 ^ Bv) (hBZ : Bv + 2 ≤ Z) (hFuZ : Fu < 2 ^ Z) :
    ((pmodP a f fs u c B).run s).val.reg c = ((pmodAux F Fu A : ℕ) : ℤ) ∧
      Frm c (c + 14) s ((pmodP a f fs u c B).run s).val ∧
      ((pmodP a f fs u c B).run s).cost ≤ (Fu * (16 * Bv + 16) + 3) * uC Z := by
  have hBz : 2 ^ Bv < 2 ^ Z := two_pow_lt (by omega)
  have E1 : Ev s (.ins (.mov (.reg (c + 1)) (.reg a))) (s.setReg (c + 1) (A : ℤ)) (uC Z) :=
    Ev.mov (by regs; exact hA) (by omega) (aok_reg ha hA (by omega))
  let I : ℕ → St → Prop := fun m t => ∃ Cur : ℕ, Frm c (c + 14) s t ∧ t.reg (c + 1) = (Cur : ℤ) ∧
    pmodAux F m Cur = pmodAux F Fu A ∧ Cur < 2 ^ Bv
  have hst : ∀ m t, m < Fu → I (m + 1) t →
      I m ((pmodBody f fs c B).run t).val ∧ ((pmodBody f fs c B).run t).cost ≤ (16 * Bv + 15) * uC Z := by
    intro m t _ ⟨Cur, hfr, h1, hinv, hCur⟩
    obtain ⟨b1, b2, b3⟩ := pmodBody_spec (Z := Z) (f := f) (fs := fs) (c := c) (B := B) (F := F) (Bv := Bv)
      (Cur := Cur) t hZ hf hfs hc hB hfw hfsw hBw h1 (by rw [hfr.1 f (by omega)]; exact hF)
      (by rw [hfr.1 fs (by omega)]; exact hFs) (by rw [hfr.1 B (by omega)]; exact hBv) hF0 hCur hFB hBZ
    refine ⟨⟨_, hfr.trans (b1.mono (by omega) (le_refl _)), b2, ?_, ?_⟩, b3⟩
    · by_cases hlt : Cur.size < F.size
      · rw [ite_eq_left hlt, ← hinv, pmodAux, ite_eq_left hlt, pmodAux_small hlt]
      · rw [ite_eq_right hlt, ← hinv, pmodAux, ite_eq_right hlt]
    · by_cases hlt : Cur.size < F.size
      · rw [ite_eq_left hlt]; exact hCur
      · rw [ite_eq_right hlt]
        exact lt_of_lt_of_le (Nat.lt_size_self _) (two_pow_le
          (le_trans (size_pmodStep hF0 (by omega)).le (Nat.size_le.2 hCur)))
  have hI : I Fu (s.setReg (c + 1) (A : ℤ)) :=
    ⟨A, Frm.set (by omega) (by omega), by regs, rfl, hAB⟩
  obtain ⟨⟨Cur, hfr, h1, hinv, hCur⟩, hcost⟩ := rep_spec I _ (by omega) hu (by regs; exact hU) hFuZ hst hI
  set tl := ((Prog.rep (.reg u) (pmodBody f fs c B)).run (s.setReg (c + 1) (A : ℤ))).val with htl
  have e3 : Ev tl (.ins (.mov (.reg c) (.reg (c + 1)))) (tl.setReg c (Cur : ℤ)) (uC Z) :=
    Ev.mov (by regs; exact h1) (by omega) (aok_reg (by omega) h1 (by omega))
  have E : Ev s (pmodP a f fs u c B) (tl.setReg c (Cur : ℤ))
      (uC Z + ((uC Z + Fu * (uC Z + (16 * Bv + 15) * uC Z)) + (uC Z + 0))) :=
    E1.seq ((Ev.of hcost).seq (e3.seq (Ev.skip _)))
  rw [E.1]
  refine ⟨by rw [reg_set_eq rfl, ← hinv, pmodAux], hfr.set' (le_refl c) (by omega), E.2.trans (le_of_eq (by ring))⟩

/-! ### The product of residues -/

/-- `c := pmod (pmul X Y) F % pw`. -/
def mulGP (x y f fs pw c B : ℕ) : Prog :=
  Prog.seqs [pmulP x y (c + 1) B, sizeP (c + 1) (c + 11) B, pmodP (c + 1) f fs (c + 11) (c + 13) B,
    .ins (.op .mod (.reg c) (.reg (c + 13)) (.reg pw))]

theorem mulG_count (Bv : ℕ) :
    Bv * (10 * Bv + 11) + 4 + (4 * Bv + 3 + (Bv * (16 * Bv + 16) + 3 + 1)) ≤ 30 * (Bv + 1) ^ 2 := by
  nlinarith


theorem mulGP_spec {Z x y f fs pw c B X Y F Bv : ℕ} (s : St) (hZ : 2 ≤ Z) (hx : x < 2 ^ Z) (hy : y < 2 ^ Z)
    (hf : f < 2 ^ Z) (hfs : fs < 2 ^ Z) (hpw : pw < 2 ^ Z) (hc : c + 27 < 2 ^ Z) (hB : B < 2 ^ Z)
    (hxw : x < c ∨ c + 27 ≤ x) (hyw : y < c ∨ c + 27 ≤ y) (hfw : f < c ∨ c + 27 ≤ f)
    (hfsw : fs < c ∨ c + 27 ≤ fs) (hpww : pw < c ∨ c + 27 ≤ pw) (hBw : B < c ∨ c + 27 ≤ B)
    (hX : s.reg x = (X : ℤ)) (hY : s.reg y = (Y : ℤ)) (hF : s.reg f = (F : ℤ)) (hFs : s.reg fs = (F.size : ℤ))
    (hPW : s.reg pw = ((2 ^ (F.size - 1) : ℕ) : ℤ)) (hBv : s.reg B = (Bv : ℤ)) (hF0 : F ≠ 0)
    (hXr : X < 2 ^ (F.size - 1)) (hYr : Y < 2 ^ (F.size - 1)) (hFB : F.size + F.size ≤ Bv)
    (hBZ : 2 * Bv + 2 ≤ Z) :
    ((mulGP x y f fs pw c B).run s).val.reg c = ((pmod (pmul X Y) F % 2 ^ (F.size - 1) : ℕ) : ℤ) ∧
      Frm c (c + 27) s ((mulGP x y f fs pw c B).run s).val ∧
      ((mulGP x y f fs pw c B).run s).cost ≤ 30 * (Bv + 1) ^ 2 * uC Z := by
  have hBz : 2 ^ (2 * Bv + 1) < 2 ^ Z := two_pow_lt (by omega)
  have hBB : 2 ^ Bv ≤ 2 ^ (2 * Bv + 1) := two_pow_le (by omega)
  have hBv2 : Bv < 2 ^ Bv := lt_two_pow_self' Bv
  have hXs : X.size ≤ F.size - 1 := Nat.size_le.2 hXr
  have hYs : Y.size ≤ F.size - 1 := Nat.size_le.2 hYr
  have hFs1 : 1 ≤ F.size := Nat.pos_of_ne_zero (fun h => hF0 (Nat.size_eq_zero.1 h))
  -- the product
  obtain ⟨p1, p2, p3⟩ := pmulP_spec (x := x) (y := y) (c := c + 1) (B := B) (X := X) (Y := Y) (Bv := Bv) s hZ hx hy
    (by omega) hB (by omega) (by omega) (by omega) hX hY hBv (by omega) hBZ
  set s1 := ((pmulP x y (c + 1) B).run s).val with hs1
  have hP : pmul X Y < 2 ^ Bv := lt_of_lt_of_le (_root_.LinearQuerySynthesis.Refined.GenS.FieldC.pmul_lt X Y) (two_pow_le (by omega))
  have s1B : s1.reg B = Bv := by rw [p2.1 B (by omega)]; exact hBv
  obtain ⟨q1, q2, q3⟩ := sizeP_spec (x := c + 1) (c := c + 11) (B := B) (X := pmul X Y) (Bv := Bv) s1 (by omega)
    (by omega) (by omega) hB (by omega) (by omega) p1 s1B hP (by omega)
  set s2 := ((sizeP (c + 1) (c + 11) B).run s1).val with hs2
  have hPs : (pmul X Y).size ≤ Bv := Nat.size_le.2 hP
  have s2a : s2.reg (c + 1) = (pmul X Y : ℤ) := by rw [q2.1 (c + 1) (by omega)]; exact p1
  have s2f : s2.reg f = F := by rw [q2.1 f (by omega), p2.1 f (by omega)]; exact hF
  have s2fs : s2.reg fs = F.size := by rw [q2.1 fs (by omega), p2.1 fs (by omega)]; exact hFs
  have s2B : s2.reg B = Bv := by rw [q2.1 B (by omega)]; exact s1B
  have hFBv : F < 2 ^ Bv := lt_of_lt_of_le (Nat.lt_size_self F) (two_pow_le (by omega))
  obtain ⟨r1, r2, r3⟩ := pmodP_spec (a := c + 1) (f := f) (fs := fs) (u := c + 11) (c := c + 13) (B := B)
    (A := pmul X Y) (F := F) (Fu := (pmul X Y).size) (Bv := Bv) s2 hZ (by omega) hf hfs (by omega) (by omega) hB
    (by omega) (by omega) (by omega) (by omega) (by omega) s2a s2f s2fs q1 s2B hF0 hP hFBv (by omega)
    (by omega)
  set s3 := ((pmodP (c + 1) f fs (c + 11) (c + 13) B).run s2).val with hs3
  have s3pw : s3.reg pw = ((2 ^ (F.size - 1) : ℕ) : ℤ) := by
    rw [r2.1 pw (by omega), q2.1 pw (by omega), p2.1 pw (by omega)]; exact hPW
  have hpos : 0 < 2 ^ (F.size - 1) := Nat.two_pow_pos _
  have hrZ : pmodAux F (pmul X Y).size (pmul X Y) < 2 ^ Z := by
    have h1 := GF2.pmodAux_size hF0 (pmul X Y).size (pmul X Y) le_rfl
    have h2 : pmodAux F (pmul X Y).size (pmul X Y) < 2 ^ F.size :=
      lt_of_lt_of_le (Nat.lt_size_self _) (two_pow_le h1.le)
    have h3 : 2 ^ F.size ≤ 2 ^ (2 * Bv + 1) := two_pow_le (by omega)
    omega
  have e4 : Ev s3 (.ins (.op .mod (.reg c) (.reg (c + 13)) (.reg pw)))
      (s3.setReg c ((pmod (pmul X Y) F % 2 ^ (F.size - 1) : ℕ) : ℤ)) (uC Z) := by
    refine Ev.op ?_ (by omega) (aok_reg (by omega) r1 hrZ)
      (aok_reg hpw s3pw (lt_of_le_of_lt (two_pow_le (by omega)) (lt_of_le_of_lt hBB hBz)))
      (natAbs_cast_lt (lt_of_lt_of_le (Nat.mod_lt _ hpos) (le_trans (two_pow_le (by omega)) (le_of_lt
        (lt_of_le_of_lt hBB hBz)))))
    regs; rw [r1, s3pw, pmod]; norm_cast
  have E : Ev s (mulGP x y f fs pw c B) (s3.setReg c ((pmod (pmul X Y) F % 2 ^ (F.size - 1) : ℕ) : ℤ))
      ((Bv * (10 * Bv + 11) + 4) * uC Z + ((4 * Bv + 3) * uC Z + (((pmul X Y).size * (16 * Bv + 16) + 3) * uC Z +
        (uC Z + 0)))) :=
    (Ev.of p3).seq ((Ev.of q3).seq ((Ev.of r3).seq (e4.seq (Ev.skip _))))
  rw [E.1]
  refine ⟨by regs, ?_, E.2.trans ?_⟩
  · exact ((((p2.mono (lo' := c) (hi' := c + 27) (by omega) (by omega)).trans
      (q2.mono (by omega) (by omega))).trans (r2.mono (by omega) (by omega))).set' (le_refl c) (by omega))
  · have h1 : (pmul X Y).size * (16 * Bv + 16) ≤ Bv * (16 * Bv + 16) := Nat.mul_le_mul_right _ hPs
    have h2 : ((pmul X Y).size * (16 * Bv + 16) + 3) * uC Z ≤ (Bv * (16 * Bv + 16) + 3) * uC Z :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (Bv * (10 * Bv + 11) + 4) * uC Z + ((4 * Bv + 3) * uC Z + ((Bv * (16 * Bv + 16) + 3) * uC Z +
        (uC Z + 0))) ≤ 30 * (Bv + 1) ^ 2 * uC Z := by
      have := mulG_count Bv
      calc _ = (Bv * (10 * Bv + 11) + 4 + (4 * Bv + 3 + (Bv * (16 * Bv + 16) + 3 + 1))) * uC Z := by ring
        _ ≤ 30 * (Bv + 1) ^ 2 * uC Z := Nat.mul_le_mul_right _ this
    omega

end W1y

end IBC

end LinearQuerySynthesis
