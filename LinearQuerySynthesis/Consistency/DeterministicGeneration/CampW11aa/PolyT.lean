import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11aa.XorT
import LinearQuerySynthesis.Consistency.FieldGcdD

set_option autoImplicit false

/-!
# The carry-less product and the reduction with the table exclusive or

* `pmulT XA pk x y B c`: `c:= pmul X Y` in `Bv` rounds (`Y < 2^{Bv}`), one table exclusive or per round
 (`pmulT_spec`, `O(Bv)` instructions);
* `redT XA pk f a T S N c`: the counted reduction `redD` (one position per round, `O(1)` instructions each),
 as a machine loop; `redT_spec` gives `redD`'s value, hence `GF2.pmod` by `redD_val`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11aa

open Exec Gen W1jB W1y Refined GF2 Refined.GenS.FieldC

/-! ### The carry-less product -/

/-- One round: if the low bit of `y'` is set, `c := c xor x'`; then `x' := 2 x'`, `y' := y' / 2`. -/
def pmulBodyT (XA pk c : ℕ) : Prog := Prog.seqs [
  .ins (.op .mod (.reg (c + 3)) (.reg (c + 2)) (.imm 2)),
  .ite (.reg (c + 3)) (.seq (xorT XA pk c (c + 1) (c + 4)) (.ins (.mov (.reg c) (.reg (c + 4))))) .skip,
  .ins (.op .add (.reg (c + 1)) (.reg (c + 1)) (.reg (c + 1))),
  .ins (.op .div (.reg (c + 2)) (.reg (c + 2)) (.imm 2))]

/-- **`c := pmul X Y`**, `Bv` rounds (register `B`), scratch `c + 1 … c + 10`. -/
def pmulT (XA pk x y B c : ℕ) : Prog :=
  .seq (Prog.block [.mov (.reg (c + 1)) (.reg x), .mov (.reg (c + 2)) (.reg y), .mov (.reg c) (.imm 0)])
    (.rep (.reg B) (pmulBodyT XA pk c))

theorem two_lt_two_pow {Z : ℕ} (hZ : 2 ≤ Z) : 2 < 2 ^ Z :=
  lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hZ)

theorem pmulBodyT_spec {Z XA pk c K a0 x1 y1 E : ℕ} (t : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z)
    (hpk : pk < 2 ^ Z) (hc : c + 11 < 2 ^ Z) (hpkw : pk < c ∨ c + 11 ≤ pk) (hK : 1 ≤ K)
    (hT : XT XA K t) (hP : t.reg pk = ((2 ^ K : ℕ) : ℤ)) (h0 : t.reg c = (a0 : ℤ))
    (h1 : t.reg (c + 1) = (x1 : ℤ)) (h2 : t.reg (c + 2) = (y1 : ℤ)) (ha0 : a0 < 2 ^ E) (hx1 : x1 < 2 ^ E)
    (hy1 : y1 < 2 ^ Z) (hE : E + 1 ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z) :
    let t' := ((pmulBodyT XA pk c).run t).val
    Frm c (c + 11) t t' ∧ t'.reg c = ((a0 ^^^ (if y1 % 2 = 1 then x1 else 0) : ℕ) : ℤ) ∧
      t'.reg (c + 1) = ((x1 + x1 : ℕ) : ℤ) ∧ t'.reg (c + 2) = ((y1 / 2 : ℕ) : ℤ) ∧
      ((pmulBodyT XA pk c).run t).cost ≤ 56 * uC Z := by
  intro t'
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hE4 : 2 * 2 ^ E ≤ 2 ^ (4 * K) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hE
  have hEK : 2 ^ E ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2Z := two_lt_two_pow hZ
  have E1 := evMod (Z := Z) (X := y1) (Y := 2) (d := c + 3) (s := t) (by omega) (AV.reg (by omega) h2 hy1)
    (AV.imm h2Z)
  set t1 := t.setReg (c + 3) ((y1 % 2 : ℕ) : ℤ) with ht1
  have t1c : t1.reg c = a0 := by rw [ht1]; rg; exact h0
  have t11 : t1.reg (c + 1) = x1 := by rw [ht1]; rg; exact h1
  have t12 : t1.reg (c + 2) = y1 := by rw [ht1]; rg; exact h2
  -- the conditional exclusive or
  obtain ⟨t2, E2, t2c, t2f, t21, t22⟩ : ∃ t2, Ev t1 (.ite (.reg (c + 3))
      (.seq (xorT XA pk c (c + 1) (c + 4)) (.ins (.mov (.reg c) (.reg (c + 4))))) .skip) t2 (52 * uC Z) ∧
      t2.reg c = ((a0 ^^^ (if y1 % 2 = 1 then x1 else 0) : ℕ) : ℤ) ∧ Frm c (c + 11) t1 t2 ∧
      t2.reg (c + 1) = (x1 : ℤ) ∧ t2.reg (c + 2) = (y1 : ℤ) := by
    by_cases hb : y1 % 2 = 1
    · obtain ⟨x1', x2', x3'⟩ := xorT_spec (Z := Z) (XA := XA) (pk := pk) (x := c) (y := c + 1) (c := c + 4)
        (K := K) (X := a0) (Y := x1) t1 hZ hXA hpk (by omega) (by omega) (by omega) (by omega)
        (by omega) hK (hT.of_arr rfl) (by rw [ht1]; rg; exact hP) t1c t11 (by omega) (by omega) hKZ
      set t3 := ((xorT XA pk c (c + 1) (c + 4)).run t1).val with ht3
      have hxo : a0 ^^^ x1 < 2 ^ Z := lt_of_lt_of_le (Nat.xor_lt_two_pow ha0 hx1) (by omega)
      have Em := evMov (Z := Z) (X := a0 ^^^ x1) (d := c) (s := t3) (by omega) (AV.reg (by omega) x1' hxo)
      refine ⟨_, (Ev.iteT (Z := Z) (by omega) (by rw [ht1]; rg; exact natAbs_cast_lt (by omega))
        (by rw [ht1]; rg; omega) ((Ev.of x3').seq Em)).mono (by omega), ?_, ?_, ?_, ?_⟩
      · rg; simp only [hb, ↓reduceIte]
      · exact (x2'.mono (by omega) (by omega)).set' (le_refl c) (by omega)
      · rg; rw [x2'.1 (c + 1) (by omega)]; exact t11
      · rg; rw [x2'.1 (c + 2) (by omega)]; exact t12
    · refine ⟨t1, (Ev.iteF (Z := Z) (by omega) (by rw [ht1]; rg; omega) (Ev.skip t1)).mono (by omega), ?_,
        Frm.refl _ _ _, t11, t12⟩
      · rw [t1c]; simp only [hb, ↓reduceIte, Nat.xor_zero]
  have hxx : x1 + x1 < 2 ^ Z := by omega
  have E3 := evAdd (Z := Z) (X := x1) (Y := x1) (d := c + 1) (s := t2) (by omega)
    (AV.reg (r := c + 1) (by omega) t21 (by omega)) (AV.reg (r := c + 1) (by omega) t21 (by omega)) hxx
  have E4 := evDiv (Z := Z) (X := y1) (Y := 2) (d := c + 2) (s := t2.setReg (c + 1) ((x1 + x1 : ℕ) : ℤ))
    (by omega) (AV.reg (r := c + 2) (by omega) (by rg; exact t22) hy1) (AV.imm h2Z)
  have E : Ev t (pmulBodyT XA pk c) _ _ := E1.seq (E2.seq (E3.seq (E4.seq (Ev.skip _))))
  rw [show t' = _ from E.1]
  refine ⟨(((Frm.set (by omega) (by omega) : Frm c (c + 11) t t1).trans t2f).set' (by omega)
    (by omega)).set' (by omega) (by omega), by rg; exact t2c, by rg, by rg, E.2.trans (by omega)⟩

/-- **`pmulT` meets its specification.** -/
theorem pmulT_spec {Z XA pk x y B c K X Y Bv XB : ℕ} (s : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z)
    (hpk : pk < 2 ^ Z) (hx : x < 2 ^ Z) (hy : y < 2 ^ Z) (hB : B < 2 ^ Z) (hc : c + 11 < 2 ^ Z)
    (hpkw : pk < c ∨ c + 11 ≤ pk) (hy1 : y ≠ c + 1) (hBw : B < c ∨ c + 11 ≤ B) (hK : 1 ≤ K)
    (hT : XT XA K s) (hP : s.reg pk = ((2 ^ K : ℕ) : ℤ)) (hX : s.reg x = (X : ℤ)) (hY : s.reg y = (Y : ℤ))
    (hBv : s.reg B = (Bv : ℤ)) (hXB : X < 2 ^ XB) (hYB : Y < 2 ^ Bv) (hXBK : XB + Bv ≤ 4 * K)
    (hKZ : 4 * K + 1 ≤ Z) :
    ((pmulT XA pk x y B c).run s).val.reg c = (pmul X Y : ℤ) ∧ Frm c (c + 11) s ((pmulT XA pk x y B c).run s).val ∧
      ((pmulT XA pk x y B c).run s).cost ≤ (57 * Bv + 4) * uC Z := by
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hBvZ : 2 ^ Bv ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBv2 : Bv < 2 ^ Bv := Nat.lt_two_pow_self
  have hXZ : X < 2 ^ Z := lt_of_lt_of_le hXB (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h4K.le)
  have E1 : Ev s (Prog.block [.mov (.reg (c + 1)) (.reg x), .mov (.reg (c + 2)) (.reg y), .mov (.reg c) (.imm 0)])
      _ _ :=
    (evMov (Z := Z) (X := X) (by omega) (AV.reg hx hX hXZ)).blk_cons <|
    (evMov (Z := Z) (X := Y) (by omega) (AV.reg hy (by rg; exact hY) (by omega))).blk_cons <|
    (evMov (Z := Z) (X := 0) (by omega) (AV.imm (by positivity))).blk_cons <|
    Ev.blk_nil _
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = ((Prog.block [.mov (.reg (c + 1)) (.reg x), .mov (.reg (c + 2)) (.reg y),
      .mov (.reg c) (.imm 0)]).run s).val := ⟨_, rfl⟩
  have F1 : Frm c (c + 11) s s1 := by rw [hs1, E1.1]; exact ⟨fun r hr => by rg, rfl, rfl⟩
  let I : ℕ → St → Prop := fun m t => Frm c (c + 11) s t ∧ ∃ a0 : ℕ, t.reg c = (a0 : ℤ) ∧
    t.reg (c + 1) = ((X * 2 ^ (Bv - m) : ℕ) : ℤ) ∧ t.reg (c + 2) = ((Y / 2 ^ (Bv - m) : ℕ) : ℤ) ∧
    a0 < 2 ^ (XB + (Bv - m)) ∧ a0 ^^^ pmul (X * 2 ^ (Bv - m)) (Y / 2 ^ (Bv - m)) = pmul X Y
  have hst : ∀ m t, m < Bv → I (m + 1) t →
      I m ((pmulBodyT XA pk c).run t).val ∧ ((pmulBodyT XA pk c).run t).cost ≤ 56 * uC Z := by
    intro m t hm ⟨hF, a0, h0, h1, h2, ha0, hinv⟩
    obtain ⟨i, hi⟩ : ∃ i, i = Bv - (m + 1) := ⟨_, rfl⟩
    rw [← hi] at h1 h2 ha0 hinv
    have hi1 : Bv - m = i + 1 := by omega
    have hXi : X * 2 ^ i < 2 ^ (XB + i) := by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right hXB (by positivity)
    obtain ⟨b1, b2, b3, b4, b5⟩ := pmulBodyT_spec (Z := Z) (K := K) (E := XB + i) t hZ hXA hpk hc hpkw hK
      (hT.of_arr (by rw [hF.2.1])) (by rw [hF.1 pk (by omega)]; exact hP) h0 h1 h2 ha0 hXi
      (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) (by omega) hKZ
    refine ⟨⟨hF.trans b1, _, b2, ?_, ?_, ?_, ?_⟩, b5⟩
    · rw [b3, hi1, pow_succ]; congr 1; ring
    · rw [b4, hi1, pow_succ, Nat.div_div_eq_div_mul]
    · rw [hi1, ← Nat.add_assoc]
      have hx2 : (if Y / 2 ^ i % 2 = 1 then X * 2 ^ i else 0) < 2 ^ (XB + i + 1) := by
        split_ifs
        · exact lt_of_lt_of_le hXi (Nat.pow_le_pow_right (by norm_num) (by omega))
        · positivity
      exact Nat.xor_lt_two_pow (lt_of_lt_of_le ha0 (Nat.pow_le_pow_right (by norm_num) (by omega))) hx2
    · rw [hi1, pow_succ, ← Nat.div_div_eq_div_mul, show X * (2 ^ i * 2) = X * 2 ^ i + X * 2 ^ i by ring,
        Nat.xor_assoc, ← pmul_step]
      exact hinv
  have hI : I Bv s1 := by
    refine ⟨F1, 0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs1, E1.1]; rg
    · rw [hs1, E1.1]; rg; simp
    · rw [hs1, E1.1]; rg; simp
    · simp
    · simp
  have s1B : s1.reg B = (Bv : ℤ) := by rw [F1.1 B hBw]; exact hBv
  obtain ⟨⟨hF, a0, h0, -, -, -, hinv⟩, hcost⟩ := rep_spec (Z := Z) I s1 (by omega) hB s1B
    (lt_of_lt_of_le hBv2 (le_trans hBvZ h4K.le)) hst hI
  have E : Ev s (pmulT XA pk x y B c) ((Prog.rep (.reg B) (pmulBodyT XA pk c)).run s1).val _ :=
    Ev.seq (s1 := s1) ⟨hs1.symm, E1.2⟩ (Ev.of hcost)
  rw [E.1]
  refine ⟨?_, hF, E.2.trans ?_⟩
  · rw [h0]
    rw [Nat.sub_zero, Nat.div_eq_of_lt hYB, pmul_zero, Nat.xor_zero] at hinv
    rw [hinv]
  · have : Bv * (uC Z + 56 * uC Z) = 57 * Bv * uC Z := by ring
    nlinarith

/-!  ### The reduction, one position per round (`redD`) -/

/-- One round of `redD` on the triple `(a, T, S)`. -/
def redSt (f : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (redStepD f st.1 st.2.1 st.2.2, st.2.1 / 2, st.2.2 / 2)

theorem redD_iter (f : ℕ) : ∀ k a T S, (redD f k a T S).val = ((redSt f)^[k] (a, T, S)).1
  | 0, a, T, S => rfl
  | k + 1, a, T, S => by
    rw [redD_succ_val, Function.iterate_succ_apply]
    exact redD_iter f k _ _ _

theorem redSt_bound {f E Sv : ℕ} : ∀ k (st : ℕ × ℕ × ℕ), st.1 < 2 ^ E → st.2.2 ≤ Sv → f * Sv < 2 ^ E →
    ((redSt f)^[k] st).1 < 2 ^ E ∧ ((redSt f)^[k] st).2.2 ≤ Sv ∧
      ((redSt f)^[k] st).2.1 ≤ st.2.1
  | 0, st, h1, h2, _ => ⟨h1, h2, le_rfl⟩
  | k + 1, st, h1, h2, h3 => by
    rw [Function.iterate_succ_apply]
    have hfS : f * st.2.2 < 2 ^ E := lt_of_le_of_lt (Nat.mul_le_mul_left f h2) h3
    have g1 : (redSt f st).1 < 2 ^ E := by
      show redStepD f st.1 st.2.1 st.2.2 < 2 ^ E
      unfold redStepD; split_ifs
      · exact h1
      · exact Nat.xor_lt_two_pow h1 hfS
    obtain ⟨a1, a2, a3⟩ := redSt_bound k (redSt f st) g1 (le_trans (Nat.div_le_self _ _) h2) h3
    exact ⟨a1, a2, le_trans a3 (Nat.div_le_self _ _)⟩

/-- One round: `T := T / 2`; if `a ≥ T` then `a := a xor f S`; `S := S / 2`. -/
def redBodyT (XA pk f c : ℕ) : Prog := Prog.seqs [
  .ins (.op .div (.reg (c + 1)) (.reg (c + 1)) (.imm 2)),
  .ins (.op .lt (.reg (c + 3)) (.reg c) (.reg (c + 1))),
  .ite (.reg (c + 3)) .skip (Prog.seqs [
      .ins (.op .mul (.reg (c + 4)) (.reg f) (.reg (c + 2))),
      xorT XA pk c (c + 4) (c + 5),
      .ins (.mov (.reg c) (.reg (c + 5)))]),
  .ins (.op .div (.reg (c + 2)) (.reg (c + 2)) (.imm 2))]

/--  **`redD f N a T S` on the machine**, scratch `c + 1 … c + 11`, result in `c`. -/
def redT (XA pk f a T S N c : ℕ) : Prog :=
  .seq (Prog.block [.mov (.reg c) (.reg a), .mov (.reg (c + 1)) (.reg T), .mov (.reg (c + 2)) (.reg S)])
    (.rep (.reg N) (redBodyT XA pk f c))

theorem redBodyT_spec {Z XA pk f c K F a1 T1 S1 E : ℕ} (t : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z)
    (hpk : pk < 2 ^ Z) (hf : f < 2 ^ Z) (hc : c + 12 < 2 ^ Z) (hpkw : pk < c ∨ c + 12 ≤ pk)
    (hfw : f < c ∨ c + 12 ≤ f) (hK : 1 ≤ K) (hT : XT XA K t) (hP : t.reg pk = ((2 ^ K : ℕ) : ℤ))
    (hF : t.reg f = (F : ℤ)) (h0 : t.reg c = (a1 : ℤ)) (h1 : t.reg (c + 1) = (T1 : ℤ))
    (h2 : t.reg (c + 2) = (S1 : ℤ)) (ha1 : a1 < 2 ^ E) (hFS : F * S1 < 2 ^ E) (hT1 : T1 < 2 ^ Z)
    (hFZ : F < 2 ^ Z) (hS1 : S1 < 2 ^ Z) (hE : E ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z) :
    let t' := ((redBodyT XA pk f c).run t).val
    Frm c (c + 12) t t' ∧ t'.reg c = (redStepD F a1 T1 S1 : ℤ) ∧ t'.reg (c + 1) = ((T1 / 2 : ℕ) : ℤ) ∧
      t'.reg (c + 2) = ((S1 / 2 : ℕ) : ℤ) ∧ ((redBodyT XA pk f c).run t).cost ≤ 57 * uC Z := by
  intro t'
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hEK : 2 ^ E ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) hE
  have h2Z := two_lt_two_pow hZ
  have hT1' : T1 / 2 < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) hT1
  have E1 := evDiv (Z := Z) (X := T1) (Y := 2) (d := c + 1) (s := t) (by omega) (AV.reg (by omega) h1 hT1)
    (AV.imm h2Z)
  set t1 := t.setReg (c + 1) ((T1 / 2 : ℕ) : ℤ) with ht1
  have E2 := evLt (Z := Z) (X := a1) (Y := T1 / 2) (d := c + 3) (s := t1) (by omega) (by omega)
    (AV.reg (r := c) (by omega) (by rw [ht1]; rg; exact h0) (by omega))
    (AV.reg (r := c + 1) (by omega) (by rw [ht1]; rg) hT1')
  set t2 := t1.setReg (c + 3) ((if a1 < T1 / 2 then 1 else 0 : ℕ) : ℤ) with ht2
  have t2c : t2.reg c = (a1 : ℤ) := by rw [ht2, ht1]; rg; exact h0
  have t2S : t2.reg (c + 2) = (S1 : ℤ) := by rw [ht2, ht1]; rg; exact h2
  have t2f : t2.reg f = (F : ℤ) := by rw [ht2, ht1]; rg; exact hF
  have t2P : t2.reg pk = ((2 ^ K : ℕ) : ℤ) := by rw [ht2, ht1]; rg; exact hP
  have t21 : t2.reg (c + 1) = ((T1 / 2 : ℕ) : ℤ) := by rw [ht2, ht1]; rg
  obtain ⟨t3, E3, t3c, t3f, t31, t32⟩ : ∃ t3, Ev t2 (.ite (.reg (c + 3)) .skip (Prog.seqs [
      .ins (.op .mul (.reg (c + 4)) (.reg f) (.reg (c + 2))), xorT XA pk c (c + 4) (c + 5),
      .ins (.mov (.reg c) (.reg (c + 5)))])) t3 (54 * uC Z) ∧
      t3.reg c = (redStepD F a1 T1 S1 : ℤ) ∧ Frm c (c + 12) t2 t3 ∧ t3.reg (c + 1) = ((T1 / 2 : ℕ) : ℤ) ∧
      t3.reg (c + 2) = (S1 : ℤ) := by
    by_cases hlt : a1 < T1 / 2
    · refine ⟨t2, (Ev.iteT (Z := Z) (by omega) (by rw [ht2]; rg; simp [hlt]; omega) (by rw [ht2]; rg; simp [hlt])
        (Ev.skip t2)).mono (by omega), ?_, Frm.refl _ _ _, t21, t2S⟩
      rw [t2c]; unfold redStepD; simp only [hlt, ↓reduceIte]
    · have hm := evMul (Z := Z) (X := F) (Y := S1) (d := c + 4) (s := t2) (by omega) (AV.reg hf t2f hFZ)
        (AV.reg (by omega) t2S hS1) (by omega)
      set t4 := t2.setReg (c + 4) ((F * S1 : ℕ) : ℤ) with ht4
      obtain ⟨x1, x2, x3⟩ := xorT_spec (Z := Z) (XA := XA) (pk := pk) (x := c) (y := c + 4) (c := c + 5)
        (K := K) (X := a1) (Y := F * S1) t4 hZ hXA hpk (by omega) (by omega) (by omega)
        (by omega) (by omega) hK (hT.of_arr rfl) (by rw [ht4]; rg; exact t2P) (by rw [ht4]; rg; exact t2c)
        (by rw [ht4]; rg) (by omega) (by omega) hKZ
      set t5 := ((xorT XA pk c (c + 4) (c + 5)).run t4).val with ht5
      have hxo : a1 ^^^ F * S1 < 2 ^ Z := lt_of_lt_of_le (Nat.xor_lt_two_pow ha1 hFS) (by omega)
      have Emv := evMov (Z := Z) (X := a1 ^^^ F * S1) (d := c) (s := t5) (by omega) (AV.reg (by omega) x1 hxo)
      refine ⟨_, (Ev.iteF (Z := Z) (by omega) (by rw [ht2]; rg; simp [hlt]) (hm.seq ((Ev.of x3).seq (Emv.seq
        (Ev.skip _))))).mono (by omega), ?_, ?_, ?_, ?_⟩
      · rg; unfold redStepD; simp only [hlt, ↓reduceIte]
      · exact ((Frm.set (by omega) (by omega)).trans (x2.mono (by omega) (by omega))).set' (le_refl c) (by omega)
      · rg; rw [x2.1 (c + 1) (by omega), ht4]; rg; exact t21
      · rg; rw [x2.1 (c + 2) (by omega), ht4]; rg; exact t2S
  have E4 := evDiv (Z := Z) (X := S1) (Y := 2) (d := c + 2) (s := t3) (by omega)
    (AV.reg (r := c + 2) (by omega) t32 hS1) (AV.imm h2Z)
  have E : Ev t (redBodyT XA pk f c) _ _ := E1.seq (E2.seq (E3.seq (E4.seq (Ev.skip _))))
  rw [show t' = _ from E.1]
  refine ⟨(((Frm.set (by omega) (by omega) : Frm c (c + 12) t t1).set' (by omega) (by omega)).trans
    t3f).set' (by omega) (by omega), by rg; exact t3c, by rg; exact t31, by rg, E.2.trans (by omega)⟩

/--  **`redT` meets its specification**: the iterate of `redSt` (`redD`, `redD_iter`). -/
theorem redT_spec {Z XA pk f a T S N c K F A0 Tv Sv Nv E : ℕ} (s : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z)
    (hpk : pk < 2 ^ Z) (hf : f < 2 ^ Z) (ha : a < 2 ^ Z) (hT : T < 2 ^ Z) (hS : S < 2 ^ Z) (hN : N < 2 ^ Z)
    (hc : c + 12 < 2 ^ Z) (hpkw : pk < c ∨ c + 12 ≤ pk) (hfw : f < c ∨ c + 12 ≤ f)
    (hTw : T < c ∨ c + 12 ≤ T) (hSw : S < c ∨ c + 12 ≤ S) (hNw : N < c ∨ c + 12 ≤ N) (hK : 1 ≤ K)
    (hXT : XT XA K s) (hP : s.reg pk = ((2 ^ K : ℕ) : ℤ)) (hF : s.reg f = (F : ℤ)) (hA : s.reg a = (A0 : ℤ))
    (hTv : s.reg T = (Tv : ℤ)) (hSv : s.reg S = (Sv : ℤ)) (hNv : s.reg N = (Nv : ℤ)) (hA0 : A0 < 2 ^ E)
    (hFS : F * Sv < 2 ^ E) (hTZ : Tv < 2 ^ Z) (hSZ : Sv < 2 ^ Z) (hNZ : Nv < 2 ^ Z) (hFZ : F < 2 ^ Z)
    (hE : E ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z) :
    ((redT XA pk f a T S N c).run s).val.reg c = (((redSt F)^[Nv] (A0, Tv, Sv)).1 : ℤ) ∧
      Frm c (c + 12) s ((redT XA pk f a T S N c).run s).val ∧
      ((redT XA pk f a T S N c).run s).cost ≤ (58 * Nv + 4) * uC Z := by
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hEK : 2 ^ E ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) hE
  have E1 : Ev s (Prog.block [.mov (.reg c) (.reg a), .mov (.reg (c + 1)) (.reg T), .mov (.reg (c + 2)) (.reg S)])
      _ _ :=
    (evMov (Z := Z) (X := A0) (by omega) (AV.reg ha hA (by omega))).blk_cons <|
    (evMov (Z := Z) (X := Tv) (by omega) (AV.reg hT (by rg; exact hTv) hTZ)).blk_cons <|
    (evMov (Z := Z) (X := Sv) (by omega) (AV.reg hS (by rg; exact hSv) hSZ)).blk_cons <|
    Ev.blk_nil _
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = ((Prog.block [.mov (.reg c) (.reg a), .mov (.reg (c + 1)) (.reg T),
      .mov (.reg (c + 2)) (.reg S)]).run s).val := ⟨_, rfl⟩
  have F1 : Frm c (c + 12) s s1 := by rw [hs1, E1.1]; exact ⟨fun r hr => by rg, rfl, rfl⟩
  let st : ℕ → ℕ × ℕ × ℕ := fun i => (redSt F)^[i] (A0, Tv, Sv)
  have hb : ∀ i, (st i).1 < 2 ^ E ∧ (st i).2.2 ≤ Sv ∧ (st i).2.1 ≤ Tv := fun i =>
    redSt_bound i (A0, Tv, Sv) hA0 le_rfl hFS
  let I : ℕ → St → Prop := fun m t => Frm c (c + 12) s t ∧ t.reg c = ((st (Nv - m)).1 : ℤ) ∧
    t.reg (c + 1) = ((st (Nv - m)).2.1 : ℤ) ∧ t.reg (c + 2) = ((st (Nv - m)).2.2 : ℤ)
  have hst : ∀ m t, m < Nv → I (m + 1) t →
      I m ((redBodyT XA pk f c).run t).val ∧ ((redBodyT XA pk f c).run t).cost ≤ 57 * uC Z := by
    intro m t hm ⟨hFr, h0, h1, h2⟩
    obtain ⟨i, hi⟩ : ∃ i, i = Nv - (m + 1) := ⟨_, rfl⟩
    rw [← hi] at h0 h1 h2
    have hi1 : Nv - m = i + 1 := by omega
    obtain ⟨g1, g2, g3⟩ := hb i
    obtain ⟨b1, b2, b3, b4, b5⟩ := redBodyT_spec (Z := Z) (K := K) (F := F) (E := E) t hZ hXA hpk hf hc hpkw hfw
      hK (hXT.of_arr (by rw [hFr.2.1])) (by rw [hFr.1 pk (by omega)]; exact hP) (by rw [hFr.1 f hfw]; exact hF)
      h0 h1 h2 g1 (lt_of_le_of_lt (Nat.mul_le_mul_left F g2) hFS) (by omega) hFZ (by omega) hE hKZ
    have hsucc : st (i + 1) = redSt F (st i) := Function.iterate_succ_apply' _ _ _
    refine ⟨⟨hFr.trans b1, ?_, ?_, ?_⟩, b5⟩
    · rw [b2, hi1, hsucc]; rfl
    · rw [b3, hi1, hsucc]; rfl
    · rw [b4, hi1, hsucc]; rfl
  have hI : I Nv s1 := by
    refine ⟨F1, ?_, ?_, ?_⟩ <;> rw [hs1, E1.1, Nat.sub_self] <;> rg <;> rfl
  have s1N : s1.reg N = (Nv : ℤ) := by rw [F1.1 N hNw]; exact hNv
  obtain ⟨⟨hFr, h0, -, -⟩, hcost⟩ := rep_spec (Z := Z) I s1 (by omega) hN s1N hNZ hst hI
  have E : Ev s (redT XA pk f a T S N c) ((Prog.rep (.reg N) (redBodyT XA pk f c)).run s1).val _ :=
    Ev.seq (s1 := s1) ⟨hs1.symm, E1.2⟩ (Ev.of hcost)
  rw [E.1]
  refine ⟨by rw [h0, Nat.sub_zero], hFr, E.2.trans ?_⟩
  have : Nv * (uC Z + 57 * uC Z) = 58 * Nv * uC Z := by ring
  nlinarith

/--  **The reduction modulo `F`** (`redD_val`): `n + 1` rounds from `T = 2^{n + size F}`, `S = 2^n`. -/
theorem redSt_pmod {F n A0 : ℕ} (hF : F ≠ 0) (hA : A0 < 2 ^ (n + F.size)) :
    ((redSt F)^[n + 1] (A0, 2 ^ (n + F.size), 2 ^ n)).1 = pmod A0 F := by
  rw [← redD_iter, redD_val hF hA]

end W11aa

end IBC

end LinearQuerySynthesis
