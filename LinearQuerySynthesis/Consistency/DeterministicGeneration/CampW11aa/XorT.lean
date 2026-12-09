import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11aa.H

set_option autoImplicit false

/-!
# Exclusive or in a constant number of instructions, by a table

The machine has no exclusive or; `xorP` spends one round per bit. Here a table of the exclusive or of
two `K`-bit chunks (`4^K` cells, `xtabP`, `xtabP_spec`) lets `xorT` combine two numbers below `2^{4K}` in four
rounds (`xorT_spec`), so a carry-less product, a reduction step or a Euclid step costs `O(1)` instructions.

* `XT XA K s`: cell `j < 4^K` of array `XA` is `⌊j / 2^K⌋ xor (j mod 2^K)`;
* `xtabP XA pk c`: fills it (`pk` holds `2^K`), cell `j ≥ 1` from cell `⌊j_hi/2⌋ 2^K + ⌊j_lo/2⌋ < j`;
* `xorT XA pk x y c`: `c:= X xor Y` for `X, Y < 2^{4K}`, scratch `c + 1 … c + 6`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11aa

open Exec Gen W1jB W1y

/-! ### Arithmetic of the exclusive or -/

theorem xor_rec (a b : ℕ) : a ^^^ b = 2 * (a / 2 ^^^ b / 2) + (a + b) % 2 := by
  have h1 := Nat.div_add_mod (a ^^^ b) 2
  have h2 : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := Nat.xor_div_two
  have h3 : (a ^^^ b) % 2 ^ 1 = a % 2 ^ 1 ^^^ b % 2 ^ 1 := Nat.xor_mod_two_pow
  simp only [pow_one] at h3
  have h4 : a % 2 ^^^ b % 2 = (a + b) % 2 := by
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb, Nat.add_mod]
  rw [h2] at h1
  omega

theorem xor_chunk (X Y w K : ℕ) :
    (X ^^^ Y) % (2 ^ w * 2 ^ K) =
      (X ^^^ Y) % 2 ^ w + 2 ^ w * ((X / 2 ^ w % 2 ^ K) ^^^ (Y / 2 ^ w % 2 ^ K)) := by
  rw [Nat.mod_mul, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, Nat.xor_mod_two_pow]

theorem divmod_pair {u v P : ℕ} (hv : v < P) : (u * P + v) / P = u ∧ (u * P + v) % P = v := by
  have hP : 0 < P := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hv, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

/-- **The exclusive-or table** in array `XA`, chunks of `K` bits. -/
def XT (XA K : ℕ) (s : St) : Prop :=
  ∀ j < 2 ^ K * 2 ^ K, s.arr XA j = ((j / 2 ^ K ^^^ j % 2 ^ K : ℕ) : ℤ)

theorem XT.of_arr {XA K : ℕ} {s s' : St} (h : XT XA K s) (ha : s'.arr XA = s.arr XA) : XT XA K s' := by
  intro j hj; rw [ha]; exact h j hj

/-! ### The table -/

/-- One cell `j = c + 2` of the table. -/
def xtabBody (XA pk c : ℕ) : Prog := Prog.block [
  .op .div (.reg (c + 4)) (.reg (c + 2)) (.reg pk),
  .op .mod (.reg (c + 5)) (.reg (c + 2)) (.reg pk),
  .op .div (.reg (c + 6)) (.reg (c + 4)) (.imm 2),
  .op .mul (.reg (c + 6)) (.reg (c + 6)) (.reg pk),
  .op .div (.reg (c + 7)) (.reg (c + 5)) (.imm 2),
  .op .add (.reg (c + 6)) (.reg (c + 6)) (.reg (c + 7)),
  .mov (.reg (c + 7)) (.idx XA (c + 6)),
  .op .add (.reg (c + 7)) (.reg (c + 7)) (.reg (c + 7)),
  .op .add (.reg (c + 8)) (.reg (c + 4)) (.reg (c + 5)),
  .op .mod (.reg (c + 8)) (.reg (c + 8)) (.imm 2),
  .op .add (.reg (c + 7)) (.reg (c + 7)) (.reg (c + 8)),
  .mov (.idx XA (c + 2)) (.reg (c + 7)),
  .op .add (.reg (c + 2)) (.reg (c + 2)) (.imm 1)]

/-- **The table writer**: `XA[0] := 0`, then the cells `1 … 4^K - 1` in order (`pk` holds `2^K`). -/
def xtabP (XA pk c : ℕ) : Prog := .seq (Prog.block [
  .op .mul (.reg (c + 1)) (.reg pk) (.reg pk),
  .mov (.reg (c + 2)) (.imm 0),
  .mov (.idx XA (c + 2)) (.imm 0),
  .op .sub (.reg (c + 3)) (.reg (c + 1)) (.imm 1),
  .mov (.reg (c + 2)) (.imm 1)]) (.rep (.reg (c + 3)) (xtabBody XA pk c))

/-- The frame of the table writer: registers outside `[c, c + 9)`, the tape and every array but `XA`. -/
def FrmX (XA c : ℕ) (s s' : St) : Prop := FrmR c (c + 9) s s' ∧ ∀ B, B ≠ XA → s'.arr B = s.arr B

theorem xtabBody_spec {Z XA pk c K j : ℕ} (t : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z) (hpk : pk < 2 ^ Z)
    (hc : c + 9 < 2 ^ Z) (hpkw : pk < c ∨ c + 9 ≤ pk) (hK : 1 ≤ K) (hQ : 2 ^ K * 2 ^ K < 2 ^ Z)
    (hP : t.reg pk = ((2 ^ K : ℕ) : ℤ)) (hj : t.reg (c + 2) = (j : ℤ)) (hj1 : 1 ≤ j) (hjQ : j < 2 ^ K * 2 ^ K)
    (hT : ∀ i < j, t.arr XA i = ((i / 2 ^ K ^^^ i % 2 ^ K : ℕ) : ℤ)) :
    let t' := ((xtabBody XA pk c).run t).val
    FrmR c (c + 9) t t' ∧ (∀ B, B ≠ XA → t'.arr B = t.arr B) ∧ t'.reg (c + 2) = ((j + 1 : ℕ) : ℤ) ∧
      (∀ i < j + 1, t'.arr XA i = ((i / 2 ^ K ^^^ i % 2 ^ K : ℕ) : ℤ)) ∧
      ((xtabBody XA pk c).run t).cost ≤ 13 * uC Z := by
  intro t'
  obtain ⟨P, hPd⟩ : ∃ P, P = 2 ^ K := ⟨_, rfl⟩
  rw [← hPd] at hP hQ hjQ hT ⊢
  have hP2 : 2 ≤ P := by rw [hPd]; exact (Nat.pow_le_pow_right (by norm_num) hK : 2 ^ 1 ≤ 2 ^ K)
  have hPZ : P < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left P (by omega)) hQ
  have h2Z : 2 < 2 ^ Z := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hZ)
  obtain ⟨a, ha⟩ : ∃ a, a = j / P := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = j % P := ⟨_, rfl⟩
  have hbP : b < P := hb ▸ Nat.mod_lt _ (by omega)
  have hjab : j = a * P + b := by rw [ha, hb]; exact (Nat.div_add_mod' j P).symm
  have haP : a < P := by
    by_contra h
    have : P * P ≤ a * P := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 = a / 2 * P + b / 2 := ⟨_, rfl⟩
  have hb2 : b / 2 < P := by omega
  obtain ⟨di1, di2⟩ := divmod_pair (u := a / 2) hb2
  rw [← hi0] at di1 di2
  have ha2P : a / 2 * P ≤ a * P := Nat.mul_le_mul_right P (Nat.div_le_self a 2)
  have hi0j : i0 < j := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · have hj' : j = b := by rw [hjab, h0, zero_mul, zero_add]
      rw [hi0, h0]; simp; omega
    · rw [hi0, hjab]
      have : a / 2 * P + P ≤ a * P := by
        have := Nat.mul_le_mul_right P (show a / 2 + 1 ≤ a by omega)
        rw [Nat.add_mul, one_mul] at this; exact this
      omega
  have hTi0 := hT i0 hi0j
  rw [di1, di2] at hTi0
  obtain ⟨v, hv⟩ : ∃ v, v = a / 2 ^^^ b / 2 := ⟨_, rfl⟩
  rw [← hv] at hTi0
  have hvP : v < P := by
    rw [hv, hPd]; exact Nat.xor_lt_two_pow (by rw [← hPd]; omega) (by rw [← hPd]; omega)
  have hab : a ^^^ b = 2 * v + (a + b) % 2 := by rw [hv]; exact xor_rec a b
  have hjZ : j < 2 ^ Z := by omega
  have h2P : 2 * P ≤ P * P := Nat.mul_le_mul_right P hP2
  have E : Ev t (xtabBody XA pk c) _ _ :=
    (evDiv (Z := Z) (X := j) (Y := P) (by omega) (AV.reg (by omega) hj hjZ) (AV.reg hpk hP hPZ)).blk_cons <|
    (evMod (Z := Z) (X := j) (Y := P) (by omega) (AV.reg (by omega) (by rg; exact hj) hjZ)
      (AV.reg hpk (by rg; exact hP) hPZ)).blk_cons <|
    (evDiv (Z := Z) (X := j / P) (Y := 2) (by omega) (AV.reg (by omega) (by rg) (by omega)) (AV.imm h2Z)).blk_cons <|
    (evMul (Z := Z) (X := j / P / 2) (Y := P) (by omega) (AV.reg (by omega) (by rg) (by omega))
      (AV.reg hpk (by rg; exact hP) hPZ) (by rw [← ha]; omega)).blk_cons <|
    (evDiv (Z := Z) (X := j % P) (Y := 2) (by omega) (AV.reg (by omega) (by rg) (by omega)) (AV.imm h2Z)).blk_cons <|
    (evAdd (Z := Z) (X := j / P / 2 * P) (Y := j % P / 2) (by omega) (AV.reg (by omega) (by rg) (by rw [← ha]; omega))
      (AV.reg (by omega) (by rg) (by omega)) (by rw [← ha, ← hb]; omega)).blk_cons <|
    (evRd (Z := Z) (X := v) (i := i0) (by omega) hXA (by omega) (by rg; rw [hi0, ha, hb]) (by omega)
      (by ar; exact hTi0) (by omega)).blk_cons <|
    (evAdd (Z := Z) (X := v) (Y := v) (by omega) (AV.reg (by omega) (by rg) (by omega))
      (AV.reg (by omega) (by rg) (by omega)) (by omega)).blk_cons <|
    (evAdd (Z := Z) (X := j / P) (Y := j % P) (by omega) (AV.reg (by omega) (by rg) (by omega))
      (AV.reg (by omega) (by rg) (by omega)) (by omega)).blk_cons <|
    (evMod (Z := Z) (X := j / P + j % P) (Y := 2) (by omega) (AV.reg (by omega) (by rg) (by omega))
      (AV.imm h2Z)).blk_cons <|
    (evAdd (Z := Z) (X := v + v) (Y := (j / P + j % P) % 2) (by omega) (AV.reg (by omega) (by rg) (by omega))
      (AV.reg (by omega) (by rg) (by omega)) (by omega)).blk_cons <|
    (evWr (Z := Z) (X := v + v + (j / P + j % P) % 2) (i := j) hXA (by omega) (by rg; exact hj) hjZ
      (AV.reg (by omega) (by rg) (by omega))).blk_cons <|
    (evAdd (Z := Z) (X := j) (Y := 1) (by omega) (AV.reg (by omega) (by rg; exact hj) hjZ)
      (AV.imm (by omega)) (by omega)).blk_cons <|
    Ev.blk_nil _
  have hval : v + v + (j / P + j % P) % 2 = j / P ^^^ j % P := by rw [← ha, ← hb, hab]; ring
  rw [hval] at E
  rw [show t' = _ from E.1]
  refine ⟨⟨fun r hr => by rg, rfl⟩, fun B hB => ?_, by rg, fun i hi => ?_, E.2.trans (by omega)⟩
  · ar; rw [arr_setArr_ne _ _ _ hB]; ar
  · ar; rw [arr_setArr_same]; ar
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]; exact hT i (by omega)

/-- **The table writer meets its specification.** -/
theorem xtabP_spec {Z XA pk c K : ℕ} (s : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z) (hpk : pk < 2 ^ Z)
    (hc : c + 9 < 2 ^ Z) (hpkw : pk < c ∨ c + 9 ≤ pk) (hK : 1 ≤ K) (hQ : 2 ^ K * 2 ^ K < 2 ^ Z)
    (hP : s.reg pk = ((2 ^ K : ℕ) : ℤ)) :
    let s' := ((xtabP XA pk c).run s).val
    XT XA K s' ∧ FrmX XA c s s' ∧ ((xtabP XA pk c).run s).cost ≤ (15 * (2 ^ K * 2 ^ K) + 6) * uC Z := by
  intro s'
  obtain ⟨P, hPd⟩ : ∃ P, P = 2 ^ K := ⟨_, rfl⟩
  have hXT : XT XA K s' ↔ ∀ j < P * P, s'.arr XA j = ((j / P ^^^ j % P : ℕ) : ℤ) := by rw [hPd]; rfl
  rw [hXT]
  have hspec := @xtabBody_spec Z XA pk c K
  rw [← hPd] at hP hQ hspec ⊢
  have hP2 : 2 ≤ P := by rw [hPd]; exact (Nat.pow_le_pow_right (by norm_num) hK : 2 ^ 1 ≤ 2 ^ K)
  have hPZ : P < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left P (by omega)) hQ
  have hPP : 1 ≤ P * P := by nlinarith
  have E1 : Ev s (Prog.block [
      .op .mul (.reg (c + 1)) (.reg pk) (.reg pk), .mov (.reg (c + 2)) (.imm 0),
      .mov (.idx XA (c + 2)) (.imm 0), .op .sub (.reg (c + 3)) (.reg (c + 1)) (.imm 1),
      .mov (.reg (c + 2)) (.imm 1)]) _ _ :=
    (evMul (Z := Z) (X := P) (Y := P) (by omega) (AV.reg hpk hP hPZ) (AV.reg hpk hP hPZ) hQ).blk_cons <|
    (evMov (Z := Z) (X := 0) (by omega) (AV.imm (by positivity))).blk_cons <|
    (evWr (Z := Z) (X := 0) (i := 0) hXA (by omega) (by rg) (by positivity) (AV.imm (by positivity))).blk_cons <|
    (evSub (Z := Z) (X := P * P) (Y := 1) (by omega) (AV.reg (by omega) (by rg) hQ) (AV.imm (by omega)) hPP).blk_cons <|
    (evMov (Z := Z) (X := 1) (by omega) (AV.imm (by omega))).blk_cons <|
    Ev.blk_nil _
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = ((Prog.block [
      .op .mul (.reg (c + 1)) (.reg pk) (.reg pk), .mov (.reg (c + 2)) (.imm 0),
      .mov (.idx XA (c + 2)) (.imm 0), .op .sub (.reg (c + 3)) (.reg (c + 1)) (.imm 1),
      .mov (.reg (c + 2)) (.imm 1)]).run s).val := ⟨_, rfl⟩
  have F1 : FrmX XA c s s1 := by
    rw [hs1, E1.1]
    refine ⟨⟨fun r hr => by rg, rfl⟩, fun B hB => ?_⟩
    ar; rw [arr_setArr_ne _ _ _ hB]; ar
  have s1P : s1.reg pk = (P : ℤ) := by rw [F1.1.1 pk (by omega)]; exact hP
  have s1j : s1.reg (c + 2) = ((1 : ℕ) : ℤ) := by rw [hs1, E1.1]; rg
  have s1n : s1.reg (c + 3) = ((P * P - 1 : ℕ) : ℤ) := by rw [hs1, E1.1]; rg
  have s10 : s1.arr XA 0 = ((0 / P ^^^ 0 % P : ℕ) : ℤ) := by
    rw [hs1, E1.1]; ar; rw [arr_setArr_same]; simp
  let I : ℕ → St → Prop := fun m t => FrmX XA c s t ∧ t.reg pk = (P : ℤ) ∧
    t.reg (c + 2) = ((P * P - m : ℕ) : ℤ) ∧ ∀ i < P * P - m, t.arr XA i = ((i / P ^^^ i % P : ℕ) : ℤ)
  have hst : ∀ m t, m < P * P - 1 → I (m + 1) t →
      I m ((xtabBody XA pk c).run t).val ∧ ((xtabBody XA pk c).run t).cost ≤ 13 * uC Z := by
    intro m t hm ⟨hF, htP, htj, htT⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := hspec (j := P * P - (m + 1)) t hZ hXA hpk hc hpkw hK hQ htP htj
      (by omega) (by omega) htT
    refine ⟨⟨⟨(hF.1.trans b1), ?_⟩, ?_, ?_, ?_⟩, b5⟩
    · intro B hB; rw [b2 B hB]; exact hF.2 B hB
    · rw [b1.1 pk (by omega)]; exact htP
    · rw [b3]; congr 1; omega
    · intro i hi; exact b4 i (by omega)
  have hI : I (P * P - 1) s1 := by
    refine ⟨F1, s1P, by rw [s1j]; congr 1; omega, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this; exact s10
  obtain ⟨⟨hF, -, -, hT⟩, hcost⟩ := rep_spec (Z := Z) I s1 (by omega) (by omega) s1n (by omega) hst hI
  have E : Ev s (xtabP XA pk c) ((Prog.rep (.reg (c + 3)) (xtabBody XA pk c)).run s1).val _ :=
    Ev.seq (s1 := s1) ⟨hs1.symm, E1.2⟩ (Ev.of hcost)
  rw [show s' = _ from E.1]
  refine ⟨fun j hj => hT j (by omega), hF, E.2.trans ?_⟩
  have h14 : (P * P - 1) * (uC Z + 13 * uC Z) ≤ 14 * (P * P) * uC Z := by
    calc (P * P - 1) * (uC Z + 13 * uC Z) ≤ (P * P) * (14 * uC Z) := Nat.mul_le_mul (by omega) (by omega)
      _ = 14 * (P * P) * uC Z := by ring
  nlinarith [h14]

/-! ### The exclusive or by the table -/

/-- One chunk: `c += T[(x mod P) P + (y mod P)] · w`, `x /= P`, `y /= P`, `w *= P`. -/
def xorBodyT (XA pk c : ℕ) : Prog := Prog.block [
  .op .mod (.reg (c + 4)) (.reg (c + 1)) (.reg pk),
  .op .mul (.reg (c + 4)) (.reg (c + 4)) (.reg pk),
  .op .mod (.reg (c + 5)) (.reg (c + 2)) (.reg pk),
  .op .add (.reg (c + 4)) (.reg (c + 4)) (.reg (c + 5)),
  .mov (.reg (c + 4)) (.idx XA (c + 4)),
  .op .mul (.reg (c + 4)) (.reg (c + 4)) (.reg (c + 3)),
  .op .add (.reg c) (.reg c) (.reg (c + 4)),
  .op .div (.reg (c + 1)) (.reg (c + 1)) (.reg pk),
  .op .div (.reg (c + 2)) (.reg (c + 2)) (.reg pk),
  .op .mul (.reg (c + 3)) (.reg (c + 3)) (.reg pk)]

/-- **`c := X xor Y`** for `X, Y < 2^{4K}` (four chunks of `K` bits), scratch `c + 1 … c + 6`. -/
def xorT (XA pk x y c : ℕ) : Prog := .seq (Prog.block [
  .mov (.reg (c + 1)) (.reg x), .mov (.reg (c + 2)) (.reg y), .mov (.reg c) (.imm 0),
  .mov (.reg (c + 3)) (.imm 1), .mov (.reg (c + 6)) (.imm 4)]) (.rep (.reg (c + 6)) (xorBodyT XA pk c))

theorem xorBodyT_spec {Z XA pk c K x1 y1 w a0 : ℕ} (t : St) (hXA : XA < 2 ^ Z)
    (hpk : pk < 2 ^ Z) (hc : c + 7 < 2 ^ Z) (hpkw : pk < c ∨ c + 7 ≤ pk) (hK : 1 ≤ K)
    (hT : XT XA K t) (hP : t.reg pk = ((2 ^ K : ℕ) : ℤ)) (h0 : t.reg c = (a0 : ℤ))
    (h1 : t.reg (c + 1) = (x1 : ℤ)) (h2 : t.reg (c + 2) = (y1 : ℤ)) (h3 : t.reg (c + 3) = (w : ℤ))
    (hx1 : x1 < 2 ^ Z) (hy1 : y1 < 2 ^ Z) (hQ : 2 ^ K * 2 ^ K < 2 ^ Z) (hw : w * 2 ^ K < 2 ^ Z)
    (ha0 : a0 + w * 2 ^ K < 2 ^ Z) :
    let t' := ((xorBodyT XA pk c).run t).val
    Frm c (c + 7) t t' ∧
      t'.reg c = ((a0 + w * (x1 % 2 ^ K ^^^ y1 % 2 ^ K) : ℕ) : ℤ) ∧ t'.reg (c + 1) = ((x1 / 2 ^ K : ℕ) : ℤ) ∧
      t'.reg (c + 2) = ((y1 / 2 ^ K : ℕ) : ℤ) ∧ t'.reg (c + 3) = ((w * 2 ^ K : ℕ) : ℤ) ∧
      ((xorBodyT XA pk c).run t).cost ≤ 10 * uC Z := by
  intro t'
  obtain ⟨P, hPd⟩ : ∃ P, P = 2 ^ K := ⟨_, rfl⟩
  have hTP : ∀ j < P * P, t.arr XA j = ((j / P ^^^ j % P : ℕ) : ℤ) := by rw [hPd]; exact hT
  rw [← hPd] at hP hQ hw ha0 ⊢
  have hP2 : 2 ≤ P := by rw [hPd]; exact (Nat.pow_le_pow_right (by norm_num) hK : 2 ^ 1 ≤ 2 ^ K)
  have hPZ : P < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left P (by omega)) hQ
  obtain ⟨u, hu⟩ : ∃ u, u = x1 % P := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y1 % P := ⟨_, rfl⟩
  have huP : u < P := hu ▸ Nat.mod_lt _ (by omega)
  have hvP : v < P := hv ▸ Nat.mod_lt _ (by omega)
  obtain ⟨d1, d2⟩ := divmod_pair (u := u) hvP
  have huPP : u * P ≤ (P - 1) * P := Nat.mul_le_mul_right P (by omega)
  have hPm : (P - 1) * P + P = P * P := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hidx : u * P + v < P * P := by omega
  have hTv := hTP (u * P + v) hidx
  rw [d1, d2] at hTv
  have huv : u ^^^ v < P := by rw [hPd]; exact Nat.xor_lt_two_pow (by rw [← hPd]; omega) (by rw [← hPd]; omega)
  have hwle : w * (u ^^^ v) ≤ w * P := Nat.mul_le_mul_left w huv.le
  have hwP : w ≤ w * P := Nat.le_mul_of_pos_right w (by omega)
  have hcm : (u ^^^ v) * w = w * (u ^^^ v) := Nat.mul_comm _ _
  have E : Ev t (xorBodyT XA pk c) _ _ :=
    (evMod (Z := Z) (X := x1) (Y := P) (by omega) (AV.reg (by omega) h1 hx1) (AV.reg hpk hP hPZ)).blk_cons <|
    (evMul (Z := Z) (X := x1 % P) (Y := P) (by omega) (AV.reg (by omega) (by rg) (by omega))
      (AV.reg hpk (by rg; exact hP) hPZ) (by rw [← hu]; omega)).blk_cons <|
    (evMod (Z := Z) (X := y1) (Y := P) (by omega) (AV.reg (by omega) (by rg; exact h2) hy1)
      (AV.reg hpk (by rg; exact hP) hPZ)).blk_cons <|
    (evAdd (Z := Z) (X := x1 % P * P) (Y := y1 % P) (by omega) (AV.reg (by omega) (by rg) (by rw [← hu]; omega))
      (AV.reg (by omega) (by rg) (by omega)) (by rw [← hu, ← hv]; omega)).blk_cons <|
    (evRd (Z := Z) (X := u ^^^ v) (i := u * P + v) (by omega) hXA (by omega) (by rg; rw [hu, hv]) (by omega)
      (by ar; exact hTv) (by omega)).blk_cons <|
    (evMul (Z := Z) (X := u ^^^ v) (Y := w) (by omega) (AV.reg (by omega) (by rg) (by omega))
      (AV.reg (by omega) (by rg; exact h3) (by omega)) (by omega)).blk_cons <|
    (evAdd (Z := Z) (X := a0) (Y := (u ^^^ v) * w) (by omega) (AV.reg (by omega) (by rg; exact h0) (by omega))
      (AV.reg (by omega) (by rg) (by omega)) (by omega)).blk_cons <|
    (evDiv (Z := Z) (X := x1) (Y := P) (by omega) (AV.reg (by omega) (by rg; exact h1) hx1)
      (AV.reg hpk (by rg; exact hP) hPZ)).blk_cons <|
    (evDiv (Z := Z) (X := y1) (Y := P) (by omega) (AV.reg (by omega) (by rg; exact h2) hy1)
      (AV.reg hpk (by rg; exact hP) hPZ)).blk_cons <|
    (evMul (Z := Z) (X := w) (Y := P) (by omega) (AV.reg (by omega) (by rg; exact h3) (by omega))
      (AV.reg hpk (by rg; exact hP) hPZ) hw).blk_cons <|
    Ev.blk_nil _
  rw [show t' = _ from E.1]
  refine ⟨⟨fun r hr => by rg, rfl, rfl⟩, ?_, by rg, by rg, by rg, E.2.trans (by omega)⟩
  rg; rw [hcm, hu, hv]

/-- **`xorT` meets its specification**: `c := X xor Y` for `X, Y < 2^{4K}`. -/
theorem xorT_spec {Z XA pk x y c K X Y : ℕ} (s : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z) (hpk : pk < 2 ^ Z)
    (hx : x < 2 ^ Z) (hy : y < 2 ^ Z) (hc : c + 7 < 2 ^ Z) (hpkw : pk < c ∨ c + 7 ≤ pk)
    (hyw : y < c ∨ c + 7 ≤ y) (hK : 1 ≤ K)
    (hT : XT XA K s) (hP : s.reg pk = ((2 ^ K : ℕ) : ℤ)) (hX : s.reg x = (X : ℤ)) (hY : s.reg y = (Y : ℤ))
    (hXK : X < 2 ^ (4 * K)) (hYK : Y < 2 ^ (4 * K)) (hKZ : 4 * K + 1 ≤ Z) :
    ((xorT XA pk x y c).run s).val.reg c = ((X ^^^ Y : ℕ) : ℤ) ∧ Frm c (c + 7) s ((xorT XA pk x y c).run s).val ∧
      ((xorT XA pk x y c).run s).cost ≤ 50 * uC Z := by
  have h4Z : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h4Z2 : 2 * 2 ^ (4 * K) ≤ 2 ^ Z := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ : 2 ^ K * 2 ^ K < 2 ^ Z := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h4 : (4 : ℕ) < 2 ^ Z := lt_of_lt_of_le (by norm_num : (4 : ℕ) < 2 ^ 3)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have E1 : Ev s (Prog.block [
      .mov (.reg (c + 1)) (.reg x), .mov (.reg (c + 2)) (.reg y), .mov (.reg c) (.imm 0),
      .mov (.reg (c + 3)) (.imm 1), .mov (.reg (c + 6)) (.imm 4)]) _ _ :=
    (evMov (Z := Z) (X := X) (by omega) (AV.reg hx hX (by omega))).blk_cons <|
    (evMov (Z := Z) (X := Y) (by omega) (AV.reg hy (by rg; exact hY) (by omega))).blk_cons <|
    (evMov (Z := Z) (X := 0) (by omega) (AV.imm (by positivity))).blk_cons <|
    (evMov (Z := Z) (X := 1) (by omega) (AV.imm (by omega))).blk_cons <|
    (evMov (Z := Z) (X := 4) (by omega) (AV.imm h4)).blk_cons <|
    Ev.blk_nil _
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = ((Prog.block [
      .mov (.reg (c + 1)) (.reg x), .mov (.reg (c + 2)) (.reg y), .mov (.reg c) (.imm 0),
      .mov (.reg (c + 3)) (.imm 1), .mov (.reg (c + 6)) (.imm 4)]).run s).val := ⟨_, rfl⟩
  have F1 : Frm c (c + 7) s s1 := by
    rw [hs1, E1.1]
    exact ⟨fun r hr => by rg, rfl, rfl⟩
  let I : ℕ → St → Prop := fun m t => Frm c (c + 7) s t ∧
    t.reg c = (((X ^^^ Y) % 2 ^ (K * (4 - m)) : ℕ) : ℤ) ∧ t.reg (c + 1) = ((X / 2 ^ (K * (4 - m)) : ℕ) : ℤ) ∧
    t.reg (c + 2) = ((Y / 2 ^ (K * (4 - m)) : ℕ) : ℤ) ∧ t.reg (c + 3) = ((2 ^ (K * (4 - m)) : ℕ) : ℤ)
  have hst : ∀ m t, m < 4 → I (m + 1) t →
      I m ((xorBodyT XA pk c).run t).val ∧ ((xorBodyT XA pk c).run t).cost ≤ 10 * uC Z := by
    intro m t hm ⟨hF, h0, h1, h2, h3⟩
    obtain ⟨w, hw⟩ : ∃ w, w = K * (4 - (m + 1)) := ⟨_, rfl⟩
    rw [← hw] at h0 h1 h2 h3
    have hw' : K * (4 - m) = w + K := by rw [hw, ← Nat.mul_succ]; congr 1; omega
    have hw4 : w + K ≤ 4 * K := by
      rw [← hw', Nat.mul_comm]; exact Nat.mul_le_mul_right K (by omega)
    have hwK : 2 ^ w * 2 ^ K ≤ 2 ^ (4 * K) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hw4
    have hw1 : 2 ^ w ≤ 2 ^ w * 2 ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    have hxor : (X ^^^ Y) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := xorBodyT_spec (Z := Z) (K := K) (x1 := X / 2 ^ w)
      (y1 := Y / 2 ^ w) (w := 2 ^ w) (a0 := (X ^^^ Y) % 2 ^ w) t hXA hpk hc hpkw hK
      (hT.of_arr (by rw [hF.2.1])) (by rw [hF.1 pk (by omega)]; exact hP) h0 h1 h2 h3
      (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
      hQ (by omega) (by omega)
    refine ⟨⟨hF.trans b1, ?_, ?_, ?_, ?_⟩, b6⟩
    · rw [b2, hw', pow_add, xor_chunk]
    · rw [b3, hw', pow_add, Nat.div_div_eq_div_mul]
    · rw [b4, hw', pow_add, Nat.div_div_eq_div_mul]
    · rw [b5, hw', pow_add]
  have hI : I 4 s1 := by
    refine ⟨F1, ?_, ?_, ?_, ?_⟩ <;> rw [hs1, E1.1] <;> rg <;> simp
  have s1n : s1.reg (c + 6) = ((4 : ℕ) : ℤ) := by rw [hs1, E1.1]; rg
  obtain ⟨⟨hF, h0, -, -, -⟩, hcost⟩ := rep_spec (Z := Z) I s1 (by omega) (by omega) s1n h4 hst hI
  have E : Ev s (xorT XA pk x y c) ((Prog.rep (.reg (c + 6)) (xorBodyT XA pk c)).run s1).val _ :=
    Ev.seq (s1 := s1) ⟨hs1.symm, E1.2⟩ (Ev.of hcost)
  rw [E.1]
  refine ⟨?_, hF, E.2.trans (by omega)⟩
  rw [h0, show K * (4 - 0) = 4 * K by ring, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hXK hYK)]

end W11aa

end IBC

end LinearQuerySynthesis
