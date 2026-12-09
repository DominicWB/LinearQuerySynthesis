import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11aa.PolyT

set_option autoImplicit false

/-!
# Euclid algorithm with degree tracking (`egcdD`) on the machine

`egStep` is one step of the counted Euclid `egcdD` on the state `(a, b, A, B, done)` (`A = 2^{ka}`,
`B = 2^{kb}` bound `a`, `b`); once `egcdD` returns, the state is frozen with the result in `a` (`done`).
`eg_iter`: `n` steps give `egcdD n a b A B`'s value, hence `GF2.pgcd a b` (`egcdD_val`).
`egcdT` runs the steps on the machine, `O(1)` instructions each (one table exclusive or).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11aa

open Exec Gen W1jB W1y Refined GF2 Refined.GenS.FieldC

/-! ### The step and its value -/

/-- One step of `egcdD` on `(a, b, A, B, done)`. -/
def egStep (st : ℕ × ℕ × ℕ × ℕ × Bool) : ℕ × ℕ × ℕ × ℕ × Bool :=
  match st with
  | (a, b, A, B, dn) =>
    if dn = true then (a, b, A, B, true) else
    if A = 1 then (b, b, A, B, true) else
    if B = 1 then (a, b, A, B, true) else
    if a < A / 2 then (a, b, A / 2, B, false) else
    if b < B / 2 then (a, b, A, B / 2, false) else
    if A < B then (a, b ^^^ a * (B / A), A, B / 2, false)
    else (a ^^^ b * (A / B), b, A / 2, B, false)

theorem egStep_done (a b A B : ℕ) : ∀ n, egStep^[n] (a, b, A, B, true) = (a, b, A, B, true) := by
  intro n
  apply Function.iterate_fixed
  simp [egStep]

theorem eg_iter : ∀ n a b A B, (egStep^[n] (a, b, A, B, false)).1 = (egcdD n a b A B).val
  | 0, a, b, A, B => rfl
  | n + 1, a, b, A, B => by
    rw [Function.iterate_succ_apply]
    by_cases hA : A = 1
    · simp only [egStep, hA, Bool.false_eq_true, ↓reduceIte, egStep_done, egcdD, val_bind, eqN_val,
        decide_true, val_pure]
    by_cases hB : B = 1
    · simp only [egStep, hA, hB, Bool.false_eq_true, ↓reduceIte, egStep_done, egcdD, val_bind, eqN_val,
        decide_true, decide_false, val_pure]
    by_cases h1 : a < A / 2
    · simp only [egStep, hA, hB, h1, Bool.false_eq_true, ↓reduceIte, egcdD, val_bind, eqN_val, decide_true,
        decide_false, divN_val, ltN_val]
      exact eg_iter n a b (A / 2) B
    by_cases h2 : b < B / 2
    · simp only [egStep, hA, hB, h1, h2, Bool.false_eq_true, ↓reduceIte, egcdD, val_bind, eqN_val, decide_true,
        decide_false, divN_val, ltN_val]
      exact eg_iter n a b A (B / 2)
    by_cases h3 : A < B
    · simp only [egStep, hA, hB, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, egcdD, val_bind, eqN_val,
        decide_true, decide_false, divN_val, ltN_val, mulN_val, xorN_val]
      exact eg_iter n a (b ^^^ a * (B / A)) A (B / 2)
    · simp only [egStep, hA, hB, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, egcdD, val_bind, eqN_val,
        decide_false, divN_val, ltN_val, mulN_val, xorN_val]
      exact eg_iter n (a ^^^ b * (A / B)) b (A / 2) B

/--  **`n` steps compute `GF2.pgcd`** (`egcdD_val`). -/
theorem eg_pgcd {n a b ka kb : ℕ} (ha : a < 2 ^ ka) (hb : b < 2 ^ kb) (h : ka + kb < n) :
    (egStep^[n] (a, b, 2 ^ ka, 2 ^ kb, false)).1 = pgcd a b := by
  rw [eg_iter, egcdD_val ha hb h]

/-! ### Bounds -/

/-- The bounds kept by the steps. -/
def EgOK (E : ℕ) (st : ℕ × ℕ × ℕ × ℕ × Bool) : Prop :=
  st.1 < 2 ^ E ∧ st.2.1 < 2 ^ E ∧ st.2.2.1 ≤ 2 ^ E ∧ st.2.2.2.1 ≤ 2 ^ E ∧
    (st.2.2.2.2 = false → ∃ ka kb, st.2.2.1 = 2 ^ ka ∧ st.2.2.2.1 = 2 ^ kb ∧ st.1 < st.2.2.1 ∧ st.2.1 < st.2.2.2.1)

theorem half_pow {k : ℕ} (hk : 2 ^ k ≠ 1) : 2 ^ k / 2 = 2 ^ (k - 1) ∧ 1 ≤ k := by
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk
    · exact h
  refine ⟨?_, hk1⟩
  rw [show k = k - 1 + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num), Nat.add_sub_cancel]

/-- The product shifted under the top bit stays below the larger bound. -/
theorem shift_lt {a ka kb : ℕ} (ha : a < 2 ^ ka) (h : ka ≤ kb) : a * (2 ^ kb / 2 ^ ka) < 2 ^ kb := by
  rw [Nat.pow_div h (by norm_num)]
  calc a * 2 ^ (kb - ka) < 2 ^ ka * 2 ^ (kb - ka) := Nat.mul_lt_mul_of_pos_right ha (by positivity)
    _ = 2 ^ kb := by rw [← pow_add]; congr 1; omega

theorem egStep_ok {E : ℕ} {st : ℕ × ℕ × ℕ × ℕ × Bool} (h : EgOK E st) : EgOK E (egStep st) := by
  obtain ⟨a, b, A, B, dn⟩ := st
  obtain ⟨ga, gb, gA, gB, gk⟩ := h
  simp only at ga gb gA gB gk
  cases dn with
  | true => simp only [egStep, ↓reduceIte]; exact ⟨ga, gb, gA, gB, fun h => absurd h (by simp)⟩
  | false =>
    obtain ⟨ka, kb, hA, hB, hab, hbb⟩ := gk rfl
    have hE1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    by_cases hA1 : A = 1
    · simp only [egStep, hA1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨gb, gb, by omega, gB, fun h => absurd h (by simp)⟩
    by_cases hB1 : B = 1
    · simp only [egStep, hA1, hB1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ga, gb, gA, by omega, fun h => absurd h (by simp)⟩
    subst hA hB
    obtain ⟨eA, ka1⟩ := half_pow hA1
    obtain ⟨eB, kb1⟩ := half_pow hB1
    by_cases h1 : a < 2 ^ ka / 2
    · simp only [egStep, hA1, hB1, h1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ga, gb, le_trans (Nat.div_le_self _ _) gA, gB, fun _ => ⟨ka - 1, kb, eA, rfl, h1, hbb⟩⟩
    by_cases h2 : b < 2 ^ kb / 2
    · simp only [egStep, hA1, hB1, h1, h2, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ga, gb, gA, le_trans (Nat.div_le_self _ _) gB, fun _ => ⟨ka, kb - 1, rfl, eB, hab, h2⟩⟩
    rw [eA] at h1
    rw [eB] at h2
    by_cases h3 : 2 ^ ka < 2 ^ kb
    · have hk : ka < kb := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
      simp only [egStep, hA1, hB1, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, eA, eB]
      have hx := xor_shift_lt (a := b) (b := a) (j := ka - 1) (k := kb - 1) (by omega) (not_lt.1 h2)
        (by rw [Nat.sub_add_cancel kb1]; exact hbb) (not_lt.1 h1) (by rw [Nat.sub_add_cancel ka1]; exact hab)
      rw [show kb - 1 - (ka - 1) = kb - ka by omega, ← Nat.pow_div hk.le (by norm_num)] at hx
      refine ⟨ga, lt_of_lt_of_le hx (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) gB), gA,
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) gB, fun _ => ⟨ka, kb - 1, rfl, rfl, hab, hx⟩⟩
    · have hk : kb ≤ ka := by
        by_contra hc
        exact h3 (Nat.pow_lt_pow_right (by norm_num) (by omega))
      simp only [egStep, hA1, hB1, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, eA, eB]
      have hx := xor_shift_lt (a := a) (b := b) (j := kb - 1) (k := ka - 1) (by omega) (not_lt.1 h1)
        (by rw [Nat.sub_add_cancel ka1]; exact hab) (not_lt.1 h2) (by rw [Nat.sub_add_cancel kb1]; exact hbb)
      rw [show ka - 1 - (kb - 1) = ka - kb by omega, ← Nat.pow_div hk (by norm_num)] at hx
      refine ⟨lt_of_lt_of_le hx (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) gA), gb,
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) gA, gB, fun _ => ⟨ka - 1, kb, rfl, rfl, hx, hbb⟩⟩

theorem egIter_ok {E : ℕ} {st : ℕ × ℕ × ℕ × ℕ × Bool} (h : EgOK E st) : ∀ i, EgOK E (egStep^[i] st)
  | 0 => h
  | i + 1 => by rw [Function.iterate_succ_apply']; exact egStep_ok (egIter_ok h i)

/-! ### The machine step -/

/-- The registers `c … c + 4` hold the state `(a, b, A, B, done)`. -/
def StR (c : ℕ) (t : St) (st : ℕ × ℕ × ℕ × ℕ × Bool) : Prop :=
  t.reg c = (st.1 : ℤ) ∧ t.reg (c + 1) = (st.2.1 : ℤ) ∧ t.reg (c + 2) = (st.2.2.1 : ℤ) ∧
    t.reg (c + 3) = (st.2.2.2.1 : ℤ) ∧ t.reg (c + 4) = ((if st.2.2.2.2 then 1 else 0 : ℕ) : ℤ)

theorem evIfT {Z : ℕ} {s s' : St} {c T : ℕ} {P Q : Prog} {p : Prop} [Decidable p] (hZ : 1 ≤ Z)
    (hc : c < 2 ^ Z) (hr : s.reg c = ((if p then 1 else 0 : ℕ) : ℤ)) (hp : p) (h : Ev s P s' T) :
    Ev s (.ite (.reg c) P Q) s' (uC Z + T) :=
  Ev.iteT hc (by
    rw [hr]; exact natAbs_cast_lt (by simp only [hp, ↓reduceIte]; exact Nat.one_lt_two_pow (by omega)))
    (by rw [hr]; simp [hp]) h

theorem evIfF {Z : ℕ} {s s' : St} {c T : ℕ} {P Q : Prog} {p : Prop} [Decidable p]
    (hc : c < 2 ^ Z) (hr : s.reg c = ((if p then 1 else 0 : ℕ) : ℤ)) (hp : ¬ p) (h : Ev s Q s' T) :
    Ev s (.ite (.reg c) P Q) s' (uC Z + T) :=
  Ev.iteF hc (by rw [hr]; simp [hp]) h

/-- `b := b xor a ⌊B/A⌋`, `B := B/2` (register `c + 7`). -/
def egRedA (XA pk c : ℕ) : Prog := Prog.seqs [
  .ins (.op .div (.reg (c + 8)) (.reg (c + 3)) (.reg (c + 2))),
  .ins (.op .mul (.reg (c + 8)) (.reg c) (.reg (c + 8))),
  xorT XA pk (c + 1) (c + 8) (c + 9),
  .ins (.mov (.reg (c + 1)) (.reg (c + 9))),
  .ins (.mov (.reg (c + 3)) (.reg (c + 7)))]

/-- `a := a xor b ⌊A/B⌋`, `A := A/2` (register `c + 6`). -/
def egRedB (XA pk c : ℕ) : Prog := Prog.seqs [
  .ins (.op .div (.reg (c + 8)) (.reg (c + 2)) (.reg (c + 3))),
  .ins (.op .mul (.reg (c + 8)) (.reg (c + 1)) (.reg (c + 8))),
  xorT XA pk c (c + 8) (c + 9),
  .ins (.mov (.reg c) (.reg (c + 9))),
  .ins (.mov (.reg (c + 2)) (.reg (c + 6)))]

/-- The step once neither bound is `1`. -/
def egCore (XA pk c : ℕ) : Prog := Prog.seqs [
  .ins (.op .div (.reg (c + 6)) (.reg (c + 2)) (.imm 2)),
  .ins (.op .div (.reg (c + 7)) (.reg (c + 3)) (.imm 2)),
  .ins (.op .lt (.reg (c + 5)) (.reg c) (.reg (c + 6))),
  .ite (.reg (c + 5)) (.ins (.mov (.reg (c + 2)) (.reg (c + 6)))) <| Prog.seqs [
    .ins (.op .lt (.reg (c + 5)) (.reg (c + 1)) (.reg (c + 7))),
    .ite (.reg (c + 5)) (.ins (.mov (.reg (c + 3)) (.reg (c + 7)))) <| Prog.seqs [
      .ins (.op .lt (.reg (c + 5)) (.reg (c + 2)) (.reg (c + 3))),
      .ite (.reg (c + 5)) (egRedA XA pk c) (egRedB XA pk c)]]]

/-- **One step of Euclid's algorithm** on the registers `c … c + 4`, scratch `c + 5 … c + 15`. -/
def egBodyT (XA pk c : ℕ) : Prog :=
  .ite (.reg (c + 4)) .skip <| Prog.seqs [
    .ins (.op .eq (.reg (c + 5)) (.reg (c + 2)) (.imm 1)),
    .ite (.reg (c + 5)) (.seq (.ins (.mov (.reg c) (.reg (c + 1)))) (.ins (.mov (.reg (c + 4)) (.imm 1)))) <|
      Prog.seqs [
        .ins (.op .eq (.reg (c + 5)) (.reg (c + 3)) (.imm 1)),
        .ite (.reg (c + 5)) (.ins (.mov (.reg (c + 4)) (.imm 1))) (egCore XA pk c)]]

theorem egRedA_spec {Z XA pk c K E a b A B : ℕ} (t : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z)
    (hpk : pk < 2 ^ Z) (hc : c + 16 < 2 ^ Z) (hpkw : pk < c ∨ c + 16 ≤ pk) (hK : 1 ≤ K)
    (hT : XT XA K t) (hP : t.reg pk = ((2 ^ K : ℕ) : ℤ)) (hs : StR c t (a, b, A, B, false))
    (h7 : t.reg (c + 7) = ((B / 2 : ℕ) : ℤ)) (ha : a < 2 ^ E) (hb : b < 2 ^ E) (hq : a * (B / A) < 2 ^ E)
    (hAZ : A < 2 ^ Z) (hBZ : B < 2 ^ Z) (hE : E ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z) :
    ∃ t', Ev t (egRedA XA pk c) t' (54 * uC Z) ∧ StR c t' (a, b ^^^ a * (B / A), A, B / 2, false) ∧
      Frm c (c + 16) t t' := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hEK : 2 ^ E ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) hE
  have E1 := evDiv (Z := Z) (X := B) (Y := A) (d := c + 8) (s := t) (by omega) (AV.reg (r := c + 3) (by omega) h3 hBZ)
    (AV.reg (r := c + 2) (by omega) h2 hAZ)
  set t1 := t.setReg (c + 8) ((B / A : ℕ) : ℤ) with ht1
  have E2 := evMul (Z := Z) (X := a) (Y := B / A) (d := c + 8) (s := t1) (by omega)
    (AV.reg (r := c) (by omega) (by rw [ht1]; rg; exact h0) (by omega))
    (AV.reg (r := c + 8) (by omega) (by rw [ht1]; rg) (lt_of_le_of_lt (Nat.div_le_self _ _) hBZ)) (by omega)
  set t2 := t1.setReg (c + 8) ((a * (B / A) : ℕ) : ℤ) with ht2
  obtain ⟨x1, x2, x3⟩ := xorT_spec (Z := Z) (XA := XA) (pk := pk) (x := c + 1) (y := c + 8) (c := c + 9) (K := K)
    (X := b) (Y := a * (B / A)) t2 hZ hXA hpk (by omega) (by omega) (by omega) (by omega) (by omega) hK
    (hT.of_arr rfl) (by rw [ht2, ht1]; rg; exact hP) (by rw [ht2, ht1]; rg; exact h1) (by rw [ht2]; rg)
    (by omega) (by omega) hKZ
  set t3 := ((xorT XA pk (c + 1) (c + 8) (c + 9)).run t2).val with ht3
  have hxo : b ^^^ a * (B / A) < 2 ^ E := Nat.xor_lt_two_pow hb hq
  have E4 := evMov (Z := Z) (X := b ^^^ a * (B / A)) (d := c + 1) (s := t3) (by omega)
    (AV.reg (r := c + 9) (by omega) x1 (by omega))
  have t37 : t3.reg (c + 7) = ((B / 2 : ℕ) : ℤ) := by rw [x2.1 (c + 7) (by omega), ht2, ht1]; rg; exact h7
  have E5 := evMov (Z := Z) (X := B / 2) (d := c + 3) (s := t3.setReg (c + 1) ((b ^^^ a * (B / A) : ℕ) : ℤ))
    (by omega) (AV.reg (r := c + 7) (by omega) (by rg; exact t37) (lt_of_le_of_lt (Nat.div_le_self _ _) hBZ))
  have E : Ev t (egRedA XA pk c) _ _ := E1.seq (E2.seq ((Ev.of x3).seq (E4.seq (E5.seq (Ev.skip _)))))
  refine ⟨_, E.mono (by omega), ?_, ?_⟩
  · have g : ∀ j, (j = c ∨ j = c + 2 ∨ j = c + 4) → t3.reg j = t.reg j := by
      intro j hj
      rw [x2.1 j (by omega), ht2, ht1]; rg
    refine ⟨?_, by rg, ?_, by rg, ?_⟩
    · rg; rw [g c (by omega)]; exact h0
    · rg; rw [g (c + 2) (by omega)]; exact h2
    · rg; rw [g (c + 4) (by omega)]; exact h4
  · exact ((((Frm.set (by omega) (by omega) : Frm c (c + 16) t t1).set' (by omega) (by omega)).trans
      (x2.mono (by omega) (by omega))).set' (by omega) (by omega)).set' (by omega) (by omega)

theorem egRedB_spec {Z XA pk c K E a b A B : ℕ} (t : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z)
    (hpk : pk < 2 ^ Z) (hc : c + 16 < 2 ^ Z) (hpkw : pk < c ∨ c + 16 ≤ pk) (hK : 1 ≤ K)
    (hT : XT XA K t) (hP : t.reg pk = ((2 ^ K : ℕ) : ℤ)) (hs : StR c t (a, b, A, B, false))
    (h6 : t.reg (c + 6) = ((A / 2 : ℕ) : ℤ)) (ha : a < 2 ^ E) (hb : b < 2 ^ E) (hq : b * (A / B) < 2 ^ E)
    (hAZ : A < 2 ^ Z) (hBZ : B < 2 ^ Z) (hE : E ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z) :
    ∃ t', Ev t (egRedB XA pk c) t' (54 * uC Z) ∧ StR c t' (a ^^^ b * (A / B), b, A / 2, B, false) ∧
      Frm c (c + 16) t t' := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hEK : 2 ^ E ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) hE
  have E1 := evDiv (Z := Z) (X := A) (Y := B) (d := c + 8) (s := t) (by omega) (AV.reg (r := c + 2) (by omega) h2 hAZ)
    (AV.reg (r := c + 3) (by omega) h3 hBZ)
  set t1 := t.setReg (c + 8) ((A / B : ℕ) : ℤ) with ht1
  have E2 := evMul (Z := Z) (X := b) (Y := A / B) (d := c + 8) (s := t1) (by omega)
    (AV.reg (r := c + 1) (by omega) (by rw [ht1]; rg; exact h1) (by omega))
    (AV.reg (r := c + 8) (by omega) (by rw [ht1]; rg) (lt_of_le_of_lt (Nat.div_le_self _ _) hAZ)) (by omega)
  set t2 := t1.setReg (c + 8) ((b * (A / B) : ℕ) : ℤ) with ht2
  obtain ⟨x1, x2, x3⟩ := xorT_spec (Z := Z) (XA := XA) (pk := pk) (x := c) (y := c + 8) (c := c + 9) (K := K)
    (X := a) (Y := b * (A / B)) t2 hZ hXA hpk (by omega) (by omega) (by omega) (by omega) (by omega) hK
    (hT.of_arr rfl) (by rw [ht2, ht1]; rg; exact hP) (by rw [ht2, ht1]; rg; exact h0) (by rw [ht2]; rg)
    (by omega) (by omega) hKZ
  set t3 := ((xorT XA pk c (c + 8) (c + 9)).run t2).val with ht3
  have hxo : a ^^^ b * (A / B) < 2 ^ E := Nat.xor_lt_two_pow ha hq
  have E4 := evMov (Z := Z) (X := a ^^^ b * (A / B)) (d := c) (s := t3) (by omega)
    (AV.reg (r := c + 9) (by omega) x1 (by omega))
  have t36 : t3.reg (c + 6) = ((A / 2 : ℕ) : ℤ) := by rw [x2.1 (c + 6) (by omega), ht2, ht1]; rg; exact h6
  have E5 := evMov (Z := Z) (X := A / 2) (d := c + 2) (s := t3.setReg c ((a ^^^ b * (A / B) : ℕ) : ℤ))
    (by omega) (AV.reg (r := c + 6) (by omega) (by rg; exact t36) (lt_of_le_of_lt (Nat.div_le_self _ _) hAZ))
  have E : Ev t (egRedB XA pk c) _ _ := E1.seq (E2.seq ((Ev.of x3).seq (E4.seq (E5.seq (Ev.skip _)))))
  refine ⟨_, E.mono (by omega), ?_, ?_⟩
  · have g : ∀ j, (j = c + 1 ∨ j = c + 3 ∨ j = c + 4) → t3.reg j = t.reg j := by
      intro j hj
      rw [x2.1 j (by omega), ht2, ht1]; rg
    refine ⟨by rg, ?_, by rg, ?_, ?_⟩
    · rg; rw [g (c + 1) (by omega)]; exact h1
    · rg; rw [g (c + 3) (by omega)]; exact h3
    · rg; rw [g (c + 4) (by omega)]; exact h4
  · exact ((((Frm.set (by omega) (by omega) : Frm c (c + 16) t t1).set' (by omega) (by omega)).trans
      (x2.mono (by omega) (by omega))).set' (by omega) (by omega)).set' (by omega) (by omega)

theorem egCore_spec {Z XA pk c K E a b A B : ℕ} (t : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z)
    (hpk : pk < 2 ^ Z) (hc : c + 16 < 2 ^ Z) (hpkw : pk < c ∨ c + 16 ≤ pk) (hK : 1 ≤ K)
    (hT : XT XA K t) (hP : t.reg pk = ((2 ^ K : ℕ) : ℤ)) (hs : StR c t (a, b, A, B, false))
    (hok : EgOK E (a, b, A, B, false)) (hA1 : A ≠ 1) (hB1 : B ≠ 1) (hE : E ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z) :
    ∃ t', Ev t (egCore XA pk c) t' (62 * uC Z) ∧ StR c t' (egStep (a, b, A, B, false)) ∧
      Frm c (c + 16) t t' := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨ga, gb, gA, gB, gk⟩ := hok
  simp only at ga gb gA gB gk
  obtain ⟨ka, kb, hA, hB, hab, hbb⟩ := gk trivial
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hEK : 2 ^ E ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) hE
  have hAZ : A < 2 ^ Z := by omega
  have hBZ : B < 2 ^ Z := by omega
  have h2Z := two_lt_two_pow hZ
  have E1 := evDiv (Z := Z) (X := A) (Y := 2) (d := c + 6) (s := t) (by omega) (AV.reg (r := c + 2) (by omega) h2 hAZ)
    (AV.imm h2Z)
  set t1 := t.setReg (c + 6) ((A / 2 : ℕ) : ℤ) with ht1
  have E2 := evDiv (Z := Z) (X := B) (Y := 2) (d := c + 7) (s := t1) (by omega)
    (AV.reg (r := c + 3) (by omega) (by rw [ht1]; rg; exact h3) hBZ) (AV.imm h2Z)
  set t2 := t1.setReg (c + 7) ((B / 2 : ℕ) : ℤ) with ht2
  have E3 := evLt (Z := Z) (X := a) (Y := A / 2) (d := c + 5) (s := t2) (by omega) (by omega)
    (AV.reg (r := c) (by omega) (by rw [ht2, ht1]; rg; exact h0) (by omega))
    (AV.reg (r := c + 6) (by omega) (by rw [ht2, ht1]; rg) (lt_of_le_of_lt (Nat.div_le_self _ _) hAZ))
  set t3 := t2.setReg (c + 5) ((if a < A / 2 then 1 else 0 : ℕ) : ℤ) with ht3
  have F3 : Frm c (c + 16) t t3 := ((Frm.set (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega)
    (by omega)
  have s3 : StR c t3 (a, b, A, B, false) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [ht3, ht2, ht1] <;> rg <;> assumption
  have t36 : t3.reg (c + 6) = ((A / 2 : ℕ) : ℤ) := by rw [ht3, ht2, ht1]; rg
  have t37 : t3.reg (c + 7) = ((B / 2 : ℕ) : ℤ) := by rw [ht3, ht2, ht1]; rg
  have t3P : t3.reg pk = ((2 ^ K : ℕ) : ℤ) := by rw [F3.1 pk hpkw]; exact hP
  have t3T : XT XA K t3 := hT.of_arr (by rw [F3.2.1])
  by_cases c1 : a < A / 2
  · have Em := evMov (Z := Z) (X := A / 2) (d := c + 2) (s := t3) (by omega)
      (AV.reg (r := c + 6) (by omega) t36 (lt_of_le_of_lt (Nat.div_le_self _ _) hAZ))
    refine ⟨_, (E1.seq (E2.seq (E3.seq ((evIfT (Z := Z) (by omega) (by omega) (by rw [ht3]; rg) c1 Em).seq
      (Ev.skip _))))).mono (by omega), ?_, F3.set' (by omega) (by omega)⟩
    simp only [egStep, hA1, hB1, c1, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨u0, u1, u2, u3, u4⟩ := s3
    exact ⟨by rg; exact u0, by rg; exact u1, by rg, by rg; exact u3, by rg; exact u4⟩
  have E4 := evLt (Z := Z) (X := b) (Y := B / 2) (d := c + 5) (s := t3) (by omega) (by omega)
    (AV.reg (r := c + 1) (by omega) s3.2.1 (by omega))
    (AV.reg (r := c + 7) (by omega) t37 (lt_of_le_of_lt (Nat.div_le_self _ _) hBZ))
  set t4 := t3.setReg (c + 5) ((if b < B / 2 then 1 else 0 : ℕ) : ℤ) with ht4
  have F4 : Frm c (c + 16) t t4 := F3.set' (by omega) (by omega)
  have s4 : StR c t4 (a, b, A, B, false) := by
    obtain ⟨u0, u1, u2, u3, u4⟩ := s3
    exact ⟨by rw [ht4]; rg; exact u0, by rw [ht4]; rg; exact u1, by rw [ht4]; rg; exact u2,
      by rw [ht4]; rg; exact u3, by rw [ht4]; rg; exact u4⟩
  by_cases c2 : b < B / 2
  · have Em := evMov (Z := Z) (X := B / 2) (d := c + 3) (s := t4) (by omega)
      (AV.reg (r := c + 7) (by omega) (by rw [ht4]; rg; exact t37) (lt_of_le_of_lt (Nat.div_le_self _ _) hBZ))
    refine ⟨_, (E1.seq (E2.seq (E3.seq ((evIfF (Z := Z) (by omega) (by rw [ht3]; rg) c1
      (E4.seq ((evIfT (Z := Z) (by omega) (by omega) (by rw [ht4]; rg) c2 Em).seq (Ev.skip _)))).seq
      (Ev.skip _))))).mono (by omega), ?_, F4.set' (by omega) (by omega)⟩
    simp only [egStep, hA1, hB1, c1, c2, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨u0, u1, u2, u3, u4⟩ := s4
    exact ⟨by rg; exact u0, by rg; exact u1, by rg; exact u2, by rg, by rg; exact u4⟩
  have E5 := evLt (Z := Z) (X := A) (Y := B) (d := c + 5) (s := t4) (by omega) (by omega)
    (AV.reg (r := c + 2) (by omega) s4.2.2.1 hAZ) (AV.reg (r := c + 3) (by omega) s4.2.2.2.1 hBZ)
  set t5 := t4.setReg (c + 5) ((if A < B then 1 else 0 : ℕ) : ℤ) with ht5
  have F5 : Frm c (c + 16) t t5 := F4.set' (by omega) (by omega)
  have s5 : StR c t5 (a, b, A, B, false) := by
    obtain ⟨u0, u1, u2, u3, u4⟩ := s4
    exact ⟨by rw [ht5]; rg; exact u0, by rw [ht5]; rg; exact u1, by rw [ht5]; rg; exact u2,
      by rw [ht5]; rg; exact u3, by rw [ht5]; rg; exact u4⟩
  have t5P : t5.reg pk = ((2 ^ K : ℕ) : ℤ) := by rw [F5.1 pk hpkw]; exact hP
  have t5T : XT XA K t5 := hT.of_arr (by rw [F5.2.1])
  by_cases c3 : A < B
  · have hk : ka ≤ kb := by
      rw [hA, hB] at c3; exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 c3).le
    have hq : a * (B / A) < 2 ^ E := by
      rw [hA, hB]; exact lt_of_lt_of_le (shift_lt (by rw [← hA]; exact hab) hk) (by rw [← hB]; exact gB)
    obtain ⟨t6, E6, s6, F6⟩ := egRedA_spec (E := E) t5 hZ hXA hpk hc hpkw hK t5T t5P s5
      (by rw [ht5, ht4]; rg; exact t37) ga gb hq hAZ hBZ hE hKZ
    refine ⟨t6, (E1.seq (E2.seq (E3.seq ((evIfF (Z := Z) (by omega) (by rw [ht3]; rg) c1
      (E4.seq ((evIfF (Z := Z) (by omega) (by rw [ht4]; rg) c2 (E5.seq ((evIfT (Z := Z) (by omega) (by omega)
      (by rw [ht5]; rg) c3 E6).seq (Ev.skip _)))).seq (Ev.skip _)))).seq (Ev.skip _))))).mono (by omega),
      ?_, F5.trans F6⟩
    simp only [egStep, hA1, hB1, c1, c2, c3, Bool.false_eq_true, ↓reduceIte]
    exact s6
  · have hk : kb ≤ ka := by
      rw [hA, hB] at c3
      by_contra hc'
      exact c3 (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hq : b * (A / B) < 2 ^ E := by
      rw [hA, hB]; exact lt_of_lt_of_le (shift_lt (by rw [← hB]; exact hbb) hk) (by rw [← hA]; exact gA)
    obtain ⟨t6, E6, s6, F6⟩ := egRedB_spec (E := E) t5 hZ hXA hpk hc hpkw hK t5T t5P s5
      (by rw [ht5, ht4]; rg; exact t36) ga gb hq hAZ hBZ hE hKZ
    refine ⟨t6, (E1.seq (E2.seq (E3.seq ((evIfF (Z := Z) (by omega) (by rw [ht3]; rg) c1
      (E4.seq ((evIfF (Z := Z) (by omega) (by rw [ht4]; rg) c2 (E5.seq ((evIfF (Z := Z) (by omega)
      (by rw [ht5]; rg) c3 E6).seq (Ev.skip _)))).seq (Ev.skip _)))).seq (Ev.skip _))))).mono (by omega),
      ?_, F5.trans F6⟩
    simp only [egStep, hA1, hB1, c1, c2, c3, Bool.false_eq_true, ↓reduceIte]
    exact s6

theorem egBodyT_spec {Z XA pk c K E : ℕ} (st : ℕ × ℕ × ℕ × ℕ × Bool) (t : St) (hZ : 2 ≤ Z)
    (hXA : XA < 2 ^ Z) (hpk : pk < 2 ^ Z) (hc : c + 16 < 2 ^ Z) (hpkw : pk < c ∨ c + 16 ≤ pk) (hK : 1 ≤ K)
    (hT : XT XA K t) (hP : t.reg pk = ((2 ^ K : ℕ) : ℤ)) (hs : StR c t st) (hok : EgOK E st)
    (hE : E ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z) :
    ∃ t', Ev t (egBodyT XA pk c) t' (68 * uC Z) ∧ StR c t' (egStep st) ∧ Frm c (c + 16) t t' := by
  obtain ⟨a, b, A, B, dn⟩ := st
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hEK : 2 ^ E ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) hE
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨ga, gb, gA, gB, gk⟩ := hok
  simp only at ga gb gA gB gk h0 h1 h2 h3 h4
  have h1Z : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  cases dn with
  | true =>
    refine ⟨t, (evIfT (Z := Z) (P := .skip) (by omega) (by omega) h4 rfl (Ev.skip t)).mono (by omega), ?_,
      Frm.refl _ _ _⟩
    simp only [egStep, ↓reduceIte]
    exact ⟨h0, h1, h2, h3, h4⟩
  | false =>
    have hAZ : A < 2 ^ Z := by omega
    have hBZ : B < 2 ^ Z := by omega
    have E1 := evEq (Z := Z) (X := A) (Y := 1) (d := c + 5) (s := t) (by omega) (by omega)
      (AV.reg (r := c + 2) (by omega) h2 hAZ) (AV.imm h1Z)
    set t1 := t.setReg (c + 5) ((if A = 1 then 1 else 0 : ℕ) : ℤ) with ht1
    by_cases c1 : A = 1
    · have Ea := evMov (Z := Z) (X := b) (d := c) (s := t1) (by omega)
        (AV.reg (r := c + 1) (by omega) (by rw [ht1]; rg; exact h1) (by omega))
      have Eb := evMov (Z := Z) (X := 1) (d := c + 4) (s := t1.setReg c (b : ℤ)) (by omega) (AV.imm h1Z)
      refine ⟨_, ((evIfF (Z := Z) (by omega) h4 (by simp) (E1.seq ((evIfT (Z := Z) (by omega) (by omega)
        (by rw [ht1]; rg) c1 (Ea.seq Eb)).seq (Ev.skip _))))).mono (by omega), ?_, ?_⟩
      · simp only [egStep, c1, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by rg, by rg; rw [ht1]; rg; exact h1, by rg; rw [ht1]; rg; rw [← c1]; exact h2,
          by rg; rw [ht1]; rg; exact h3, by rg; simp⟩
      · exact ((Frm.set (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)
    have E2 := evEq (Z := Z) (X := B) (Y := 1) (d := c + 5) (s := t1) (by omega) (by omega)
      (AV.reg (r := c + 3) (by omega) (by rw [ht1]; rg; exact h3) hBZ) (AV.imm h1Z)
    set t2 := t1.setReg (c + 5) ((if B = 1 then 1 else 0 : ℕ) : ℤ) with ht2
    by_cases c2 : B = 1
    · have Eb := evMov (Z := Z) (X := 1) (d := c + 4) (s := t2) (by omega) (AV.imm h1Z)
      refine ⟨_, ((evIfF (Z := Z) (by omega) h4 (by simp) (E1.seq ((evIfF (Z := Z) (by omega)
        (by rw [ht1]; rg) c1 (E2.seq ((evIfT (Z := Z) (by omega) (by omega) (by rw [ht2]; rg) c2 Eb).seq
        (Ev.skip _)))).seq (Ev.skip _))))).mono (by omega), ?_, ?_⟩
      · simp only [egStep, c1, c2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by rg; rw [ht2, ht1]; rg; exact h0, by rg; rw [ht2, ht1]; rg; exact h1,
          by rg; rw [ht2, ht1]; rg; exact h2, by rg; rw [ht2, ht1]; rg; rw [← c2]; exact h3, by rg; simp⟩
      · exact (((Frm.set (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega))
    have F2 : Frm c (c + 16) t t2 := (Frm.set (by omega) (by omega)).set' (by omega) (by omega)
    obtain ⟨t3, E3, s3, F3⟩ := egCore_spec (E := E) (a := a) (b := b) (A := A) (B := B) t2 hZ hXA hpk hc hpkw
      hK (hT.of_arr (by rw [F2.2.1])) (by rw [F2.1 pk hpkw]; exact hP)
      ⟨by rw [ht2, ht1]; rg; exact h0, by rw [ht2, ht1]; rg; exact h1, by rw [ht2, ht1]; rg; exact h2,
        by rw [ht2, ht1]; rg; exact h3, by rw [ht2, ht1]; rg; exact h4⟩ ⟨ga, gb, gA, gB, gk⟩ c1 c2 hE hKZ
    refine ⟨t3, ((evIfF (Z := Z) (by omega) h4 (by simp) (E1.seq ((evIfF (Z := Z) (by omega)
      (by rw [ht1]; rg) c1 (E2.seq ((evIfF (Z := Z) (by omega) (by rw [ht2]; rg) c2 E3).seq
      (Ev.skip _)))).seq (Ev.skip _))))).mono (by omega), s3, F2.trans F3⟩

/-- **Euclid's algorithm on the machine**: `N` steps from `(a, b, A, B)`, result in `c`, scratch `c + 1 … c + 15`. -/
def egcdT (XA pk a b A B N c : ℕ) : Prog :=
  .seq (Prog.block [.mov (.reg c) (.reg a), .mov (.reg (c + 1)) (.reg b), .mov (.reg (c + 2)) (.reg A),
    .mov (.reg (c + 3)) (.reg B), .mov (.reg (c + 4)) (.imm 0)]) (.rep (.reg N) (egBodyT XA pk c))

/-- **`egcdT` meets its specification**: `GF2.pgcd a b` when `a < 2^{ka}`, `b < 2^{kb}`, `ka + kb < N`. -/
theorem egcdT_spec {Z XA pk a b A B N c K E a0 b0 ka kb Nv : ℕ} (s : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z)
    (hpk : pk < 2 ^ Z) (ha : a < 2 ^ Z) (hb : b < 2 ^ Z) (hA : A < 2 ^ Z) (hB : B < 2 ^ Z) (hN : N < 2 ^ Z)
    (hc : c + 16 < 2 ^ Z) (hpkw : pk < c ∨ c + 16 ≤ pk) (hbw : b < c ∨ c + 16 ≤ b)
    (hAw : A < c ∨ c + 16 ≤ A) (hBw : B < c ∨ c + 16 ≤ B) (hNw : N < c ∨ c + 16 ≤ N) (hK : 1 ≤ K)
    (hT : XT XA K s) (hP : s.reg pk = ((2 ^ K : ℕ) : ℤ)) (ha0 : s.reg a = (a0 : ℤ)) (hb0 : s.reg b = (b0 : ℤ))
    (hA0 : s.reg A = ((2 ^ ka : ℕ) : ℤ)) (hB0 : s.reg B = ((2 ^ kb : ℕ) : ℤ)) (hNv : s.reg N = (Nv : ℤ))
    (hak : a0 < 2 ^ ka) (hbk : b0 < 2 ^ kb) (hkaE : ka ≤ E) (hkbE : kb ≤ E) (hfuel : ka + kb < Nv)
    (hNZ : Nv < 2 ^ Z) (hE : E ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z) :
    ((egcdT XA pk a b A B N c).run s).val.reg c = (pgcd a0 b0 : ℤ) ∧
      Frm c (c + 16) s ((egcdT XA pk a b A B N c).run s).val ∧
      ((egcdT XA pk a b A B N c).run s).cost ≤ (69 * Nv + 6) * uC Z ∧ pgcd a0 b0 < 2 ^ E := by
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hEK : 2 ^ E ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) hE
  have gA : 2 ^ ka ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hkaE
  have gB : 2 ^ kb ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hkbE
  have E1 : Ev s (Prog.block [.mov (.reg c) (.reg a), .mov (.reg (c + 1)) (.reg b), .mov (.reg (c + 2)) (.reg A),
      .mov (.reg (c + 3)) (.reg B), .mov (.reg (c + 4)) (.imm 0)]) _ _ :=
    (evMov (Z := Z) (X := a0) (by omega) (AV.reg ha ha0 (by omega))).blk_cons <|
    (evMov (Z := Z) (X := b0) (by omega) (AV.reg hb (by rg; exact hb0) (by omega))).blk_cons <|
    (evMov (Z := Z) (X := 2 ^ ka) (by omega) (AV.reg hA (by rg; exact hA0) (by omega))).blk_cons <|
    (evMov (Z := Z) (X := 2 ^ kb) (by omega) (AV.reg hB (by rg; exact hB0) (by omega))).blk_cons <|
    (evMov (Z := Z) (X := 0) (by omega) (AV.imm (by positivity))).blk_cons <|
    Ev.blk_nil _
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = ((Prog.block [.mov (.reg c) (.reg a), .mov (.reg (c + 1)) (.reg b),
      .mov (.reg (c + 2)) (.reg A), .mov (.reg (c + 3)) (.reg B), .mov (.reg (c + 4)) (.imm 0)]).run s).val :=
    ⟨_, rfl⟩
  have F1 : Frm c (c + 16) s s1 := by rw [hs1, E1.1]; exact ⟨fun r hr => by rg, rfl, rfl⟩
  have st0ok : EgOK E (a0, b0, 2 ^ ka, 2 ^ kb, false) :=
    ⟨by simp only; omega, by simp only; omega, gA, gB, fun _ => ⟨ka, kb, rfl, rfl, hak, hbk⟩⟩
  let I : ℕ → St → Prop := fun m t => Frm c (c + 16) s t ∧
    StR c t (egStep^[Nv - m] (a0, b0, 2 ^ ka, 2 ^ kb, false))
  have hst : ∀ m t, m < Nv → I (m + 1) t →
      I m ((egBodyT XA pk c).run t).val ∧ ((egBodyT XA pk c).run t).cost ≤ 68 * uC Z := by
    intro m t hm ⟨hF, hS⟩
    obtain ⟨t', E', S', F'⟩ := egBodyT_spec (E := E) _ t hZ hXA hpk hc hpkw hK (hT.of_arr (by rw [hF.2.1]))
      (by rw [hF.1 pk hpkw]; exact hP) hS (egIter_ok st0ok _) hE hKZ
    rw [E'.1]
    refine ⟨⟨hF.trans F', ?_⟩, E'.2⟩
    rw [show Nv - m = (Nv - (m + 1)) + 1 by omega, Function.iterate_succ_apply']
    exact S'
  have hI : I Nv s1 := by
    refine ⟨F1, ?_⟩
    rw [Nat.sub_self, Function.iterate_zero, id]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hs1, E1.1] <;> rg
    simp
  have s1N : s1.reg N = (Nv : ℤ) := by rw [F1.1 N hNw]; exact hNv
  obtain ⟨⟨hF, hS⟩, hcost⟩ := rep_spec (Z := Z) I s1 (by omega) hN s1N hNZ hst hI
  have E : Ev s (egcdT XA pk a b A B N c) ((Prog.rep (.reg N) (egBodyT XA pk c)).run s1).val _ :=
    Ev.seq (s1 := s1) ⟨hs1.symm, E1.2⟩ (Ev.of hcost)
  rw [E.1]
  refine ⟨?_, hF, E.2.trans ?_, ?_⟩
  · rw [hS.1, Nat.sub_zero, eg_pgcd hak hbk hfuel]
  · have : Nv * (uC Z + 68 * uC Z) = 69 * Nv * uC Z := by ring
    nlinarith
  · have h := (egIter_ok st0ok Nv).1
    rwa [eg_pgcd hak hbk hfuel] at h

end W11aa

end IBC

end LinearQuerySynthesis
