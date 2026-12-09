/-
* `lfW_ok`: `(2s + 400) Mv² < 2^{lfW d - 1}`, `lfW d = 40 ⌈log₂ d⌉ + 480`.
* `offB_ok`: `Rb · 2^{b+2c} + 7 Pb ≤ 15 · offB · 2^{b+2c}`.

Route: as `SelC.Tb_Mv_le` / `SelC.scanW_ok` / `SelC.offset_ok` (ScanGates, SelEval): every bound is a
power of two (`SelC.p2_mul`, `p2_mono`, `p2_add`), with `L = ⌈log₂ d⌉`, `d ≤ 2^L`, `s ≤ 2^L`,
mesh bits `b ≤ 2L + 14`, copy bits `c = L + 19`, offset `offB ≤ 2^{6L+62}`; then
`Mv ≤ 2^{14L+160}` and `(2s+400) Mv² ≤ 2^{29L+329} < 2^{40L+479}`.
-/
import LinearQuerySynthesis.Consistency.LargeFractionDefs

/-! # Appendix H.2: the word length and the offset of the scan instance -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace LFC

open SLC XC Exec Exec.OnePass Exec.LargeFraction

section P5a

/-- Every summand of `Mv` is nonnegative, hence so is `Mv`. -/
theorem lfMv_nonneg (s c b B : ℕ) : 0 ≤ Mv s c b B := by
  unfold Mv numb X1b X2b Db Tq Zb Qb Lb Pb Vb K1 Rb Yb Gb
  positivity

/-- **The bound on `Mv`** at mesh bits `b ≤ 2L + 14`, copy bits `c = L + 19`, `s ≤ 2^L` and an
offset `B ≤ 2^{6L+62}`. -/
theorem lfMv_le_pow {s c b L B : ℕ} (hs : (s : ℤ) ≤ 2 ^ L) (hb : b ≤ 2 * L + 14) (hc : c = L + 19)
    (hB : (B : ℤ) ≤ 2 ^ (6 * L + 62)) : Mv s c b B ≤ 2 ^ (14 * L + 160) := by
  subst hc
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg B
  have h2p : ∀ {a e : ℕ}, a ≤ e → (2 : ℤ) ^ a ≤ 2 ^ e := fun h =>
    pow_le_pow_right₀ (by norm_num) h
  have h2n : ∀ a : ℕ, (0 : ℤ) ≤ 2 ^ a := fun a => by positivity
  have hR0 : 0 ≤ Rb s b := by unfold Rb; positivity
  have hY0 : 0 ≤ Yb (L + 19) := by unfold Yb; positivity
  have hG0 : 0 ≤ Gb (L + 19) := by unfold Gb; positivity
  have hV0 : 0 ≤ Vb s (L + 19) b := by unfold Vb Rb Yb; positivity
  have hL0 : 0 ≤ Lb s (L + 19) b := by unfold Lb Vb Rb Yb; positivity
  have hQ0 : 0 ≤ Qb s (L + 19) b := by unfold Qb Vb Rb Yb; positivity
  have hZ0 : 0 ≤ Zb s (L + 19) b := by unfold Zb Gb Vb Rb Yb; positivity
  have hT0 : 0 ≤ Tq s (L + 19) b := by unfold Tq Zb Gb Vb Rb Yb; positivity
  have hP0 : 0 ≤ Pb s (L + 19) b := by unfold Pb Vb Rb Yb; positivity
  have hK0 : 0 ≤ K1 (L + 19) b := by unfold K1; positivity
  -- the leaves
  have hR : Rb s b ≤ 2 ^ (3 * L + 32) := by
    unfold Rb
    exact SelC.p2_mono (SelC.p2_mul (h2n _) (h2p (show b + 18 ≤ 2 * L + 32 by omega)) hs0 hs)
      (by omega)
  have hY : Yb (L + 19) ≤ 2 ^ (L + 19) := by unfold Yb; exact le_rfl
  have hG : Gb (L + 19) ≤ 2 ^ (2 * L + 38) := by unfold Gb; exact h2p (by omega)
  have hRY : Rb s b * Yb (L + 19) ≤ 2 ^ (4 * L + 51) :=
    SelC.p2_mono (SelC.p2_mul hR0 hR hY0 hY) (by omega)
  have hV : Vb s (L + 19) b ≤ 2 ^ (5 * L + 52) := by
    unfold Vb
    exact SelC.p2_mono (SelC.p2_mul hs0 hs (add_nonneg (mul_nonneg hR0 hY0) (mul_nonneg hR0 hY0))
      (SelC.p2_add hRY hRY le_rfl le_rfl)) (by omega)
  have hVY : Vb s (L + 19) b * Yb (L + 19) ≤ 2 ^ (6 * L + 71) :=
    SelC.p2_mono (SelC.p2_mul hV0 hV hY0 hY) (by omega)
  have hLb : Lb s (L + 19) b ≤ 2 ^ (7 * L + 72) := by
    unfold Lb
    exact SelC.p2_mono (SelC.p2_mul hs0 hs (add_nonneg (mul_nonneg hV0 hY0) (mul_nonneg hV0 hY0))
      (SelC.p2_add hVY hVY le_rfl le_rfl)) (by omega)
  have hVV : Vb s (L + 19) b * Vb s (L + 19) b ≤ 2 ^ (10 * L + 104) :=
    SelC.p2_mono (SelC.p2_mul hV0 hV hV0 hV) (by omega)
  have hPb : Pb s (L + 19) b ≤ 2 ^ (10 * L + 105) := by
    unfold Pb; exact SelC.p2_add hVV hVV le_rfl le_rfl
  have hQb : Qb s (L + 19) b ≤ 2 ^ (11 * L + 105) := by
    unfold Qb
    exact SelC.p2_mono (SelC.p2_mul hs0 hs (add_nonneg (mul_nonneg hV0 hV0) (mul_nonneg hV0 hV0))
      (SelC.p2_add hVV hVV le_rfl le_rfl)) (by omega)
  have hGV : Gb (L + 19) * Vb s (L + 19) b ≤ 2 ^ (7 * L + 90) :=
    SelC.p2_mono (SelC.p2_mul hG0 hG hV0 hV) (by omega)
  have hZb : Zb s (L + 19) b ≤ 2 ^ (8 * L + 91) := by
    unfold Zb
    exact SelC.p2_mono (SelC.p2_mul hs0 hs (add_nonneg (mul_nonneg hG0 hV0) (mul_nonneg hG0 hV0))
      (SelC.p2_add hGV hGV le_rfl le_rfl)) (by omega)
  have hVZ : Vb s (L + 19) b * Zb s (L + 19) b ≤ 2 ^ (13 * L + 143) :=
    SelC.p2_mono (SelC.p2_mul hV0 hV hZ0 hZb) (by omega)
  have hTq : Tq s (L + 19) b ≤ 2 ^ (14 * L + 144) := by
    unfold Tq
    exact SelC.p2_mono (SelC.p2_mul hs0 hs (add_nonneg (mul_nonneg hV0 hZ0) (mul_nonneg hV0 hZ0))
      (SelC.p2_add hVZ hVZ le_rfl le_rfl)) (by omega)
  have hK : K1 (L + 19) b ≤ 2 ^ (4 * L + 52) := by unfold K1; exact h2p (by omega)
  -- constant multiples
  have c120 : (120 : ℤ) * K1 (L + 19) b ≤ 2 ^ (4 * L + 59) :=
    SelC.p2_mono (SelC.p2_mul (by norm_num) (show (120 : ℤ) ≤ 2 ^ 7 by norm_num) hK0 hK) (by omega)
  have c135 : (135 : ℤ) * K1 (L + 19) b ≤ 2 ^ (4 * L + 60) :=
    SelC.p2_mono (SelC.p2_mul (by norm_num) (show (135 : ℤ) ≤ 2 ^ 8 by norm_num) hK0 hK) (by omega)
  have c7L : (7 : ℤ) * Lb s (L + 19) b ≤ 2 ^ (7 * L + 75) :=
    SelC.p2_mono (SelC.p2_mul (by norm_num) (show (7 : ℤ) ≤ 2 ^ 3 by norm_num) hL0 hLb) (by omega)
  have c8L : (8 : ℤ) * Lb s (L + 19) b ≤ 2 ^ (7 * L + 75) :=
    SelC.p2_mono (SelC.p2_mul (by norm_num) (show (8 : ℤ) ≤ 2 ^ 3 by norm_num) hL0 hLb) (by omega)
  -- the compound bounds
  have hA1 : 120 * K1 (L + 19) b + Lb s (L + 19) b ≤ 2 ^ (7 * L + 73) :=
    SelC.p2_add c120 hLb (by omega) (by omega)
  have hA2 : 120 * K1 (L + 19) b + 7 * Lb s (L + 19) b ≤ 2 ^ (7 * L + 76) :=
    SelC.p2_add c120 c7L (by omega) (by omega)
  have hA10 : 0 ≤ 120 * K1 (L + 19) b + Lb s (L + 19) b := by positivity
  have hA20 : 0 ≤ 120 * K1 (L + 19) b + 7 * Lb s (L + 19) b := by positivity
  have h16 : 16 * (120 * K1 (L + 19) b + Lb s (L + 19) b) *
      (120 * K1 (L + 19) b + 7 * Lb s (L + 19) b) ≤ 2 ^ (14 * L + 153) :=
    SelC.p2_mono (SelC.p2_mul (by positivity)
      (SelC.p2_mul (by norm_num) (show (16 : ℤ) ≤ 2 ^ 4 by norm_num) hA10 hA1) hA20 hA2) (by omega)
  have hGQ : Gb (L + 19) * Qb s (L + 19) b ≤ 2 ^ (13 * L + 143) :=
    SelC.p2_mono (SelC.p2_mul hG0 hG hQ0 hQb) (by omega)
  have h112 : (112 : ℤ) * Tq s (L + 19) b ≤ 2 ^ (14 * L + 151) :=
    SelC.p2_mono (SelC.p2_mul (by norm_num) (show (112 : ℤ) ≤ 2 ^ 7 by norm_num) hT0 hTq) (by omega)
  have hX2 : X2b s (L + 19) b ≤ 2 ^ (14 * L + 155) := by
    unfold X2b
    exact SelC.p2_add (SelC.p2_add h16 hGQ le_rfl (by omega)) h112 (by omega) (by omega)
  have hX1 : X1b s (L + 19) b ≤ 2 ^ (7 * L + 77) := by
    unfold X1b
    exact SelC.p2_add (SelC.p2_add c135 c8L (by omega) le_rfl) (show (1 : ℤ) ≤ 2 ^ 0 by norm_num)
      (by omega) (by omega)
  have hDb : Db s (L + 19) b ≤ 2 ^ (7 * L + 76) := by unfold Db; exact hA2
  have hD0 : 0 ≤ Db s (L + 19) b := by unfold Db; exact hA20
  have c15D : (15 : ℤ) * Db s (L + 19) b ≤ 2 ^ (7 * L + 80) :=
    SelC.p2_mono (SelC.p2_mul (by norm_num) (show (15 : ℤ) ≤ 2 ^ 4 by norm_num) hD0 hDb) (by omega)
  have c15B : (15 : ℤ) * B ≤ 2 ^ (6 * L + 66) :=
    SelC.p2_mono (SelC.p2_mul (by norm_num) (show (15 : ℤ) ≤ 2 ^ 4 by norm_num) hB0 hB) (by omega)
  have hnum : numb s (L + 19) b B ≤ 2 ^ (13 * L + 143) := by
    unfold numb
    have t1 : Rb s b * Db s (L + 19) b ≤ 2 ^ (10 * L + 108) :=
      SelC.p2_mono (SelC.p2_mul hR0 hR hD0 hDb) (by omega)
    have t2 : (7 : ℤ) * Pb s (L + 19) b ≤ 2 ^ (10 * L + 108) :=
      SelC.p2_mono (SelC.p2_mul (by norm_num) (show (7 : ℤ) ≤ 2 ^ 3 by norm_num) hP0 hPb)
        (by omega)
    have t3 : (15 : ℤ) * B * Db s (L + 19) b ≤ 2 ^ (13 * L + 142) :=
      SelC.p2_mono (SelC.p2_mul (by positivity) c15B hD0 hDb) (by omega)
    exact SelC.p2_add (SelC.p2_add t1 t2 le_rfl le_rfl) t3 (by omega) le_rfl
  have c128 : (128 : ℤ) * 2 ^ b ≤ 2 ^ (2 * L + 21) :=
    SelC.p2_mono (SelC.p2_mul (by norm_num) (show (128 : ℤ) ≤ 2 ^ 7 by norm_num) (h2n _) le_rfl)
      (by omega)
  have hs1 : (s : ℤ) + 1 ≤ 2 ^ (L + 1) := by
    have : (1 : ℤ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith
  have c32 : (32 : ℤ) * ((s : ℤ) + 1) ≤ 2 ^ (L + 6) :=
    SelC.p2_mono (SelC.p2_mul (by norm_num) (show (32 : ℤ) ≤ 2 ^ 5 by norm_num) (by linarith) hs1)
      (by omega)
  have c256 : (2 : ℤ) ^ (b + 8) ≤ 2 ^ (2 * L + 22) := h2p (by omega)
  -- every summand of `Mv` is at most `2^{14L+155}`; there are 19 of them
  have m1 := SelC.p2_mono hY (show L + 19 ≤ 14 * L + 155 by omega)
  have m2 := SelC.p2_mono hG (show 2 * L + 38 ≤ 14 * L + 155 by omega)
  have m3 := SelC.p2_mono c128 (show 2 * L + 21 ≤ 14 * L + 155 by omega)
  have m4 := SelC.p2_mono hR (show 3 * L + 32 ≤ 14 * L + 155 by omega)
  have m5 := SelC.p2_mono hV (show 5 * L + 52 ≤ 14 * L + 155 by omega)
  have m6 := SelC.p2_mono hLb (show 7 * L + 72 ≤ 14 * L + 155 by omega)
  have m7 := SelC.p2_mono hQb (show 11 * L + 105 ≤ 14 * L + 155 by omega)
  have m8 := SelC.p2_mono hZb (show 8 * L + 91 ≤ 14 * L + 155 by omega)
  have m9 := SelC.p2_mono hTq (show 14 * L + 144 ≤ 14 * L + 155 by omega)
  have m10 := SelC.p2_mono hPb (show 10 * L + 105 ≤ 14 * L + 155 by omega)
  have m11 := SelC.p2_mono hX1 (show 7 * L + 77 ≤ 14 * L + 155 by omega)
  have m13 := SelC.p2_mono c15D (show 7 * L + 80 ≤ 14 * L + 155 by omega)
  have m14 := SelC.p2_mono hnum (show 13 * L + 143 ≤ 14 * L + 155 by omega)
  have m15 := SelC.p2_mono c15B (show 6 * L + 66 ≤ 14 * L + 155 by omega)
  have m16 := SelC.p2_mono c120 (show 4 * L + 59 ≤ 14 * L + 155 by omega)
  have m17 := SelC.p2_mono c135 (show 4 * L + 60 ≤ 14 * L + 155 by omega)
  have m18 := SelC.p2_mono c32 (show L + 6 ≤ 14 * L + 155 by omega)
  have m19 := SelC.p2_mono c256 (show 2 * L + 22 ≤ 14 * L + 155 by omega)
  have hTT := h2n (14 * L + 155)
  have e32 : (2 : ℤ) ^ (14 * L + 160) = 32 * 2 ^ (14 * L + 155) := by ring
  rw [e32]
  unfold Mv
  linarith

/-- `(2s + 400) Mv² ≤ 2^{29L + 329}` for the H.2 parameters, whenever `d ≤ 2^L`. -/
theorem lfLT_le {k s L : ℕ} (hdN : k + s ≤ 2 ^ L) (hb : onePassMeshBits (k + s) s ≤ 2 * L + 14)
    (hc : lfC (k + s) = L + 19) :
    LTb s (Mv s (lfC (k + s)) (onePassMeshBits (k + s) s) (offB k s)) ≤ 2 ^ (29 * L + 329) := by
  have hd : ((k + s : ℕ) : ℤ) ≤ 2 ^ L := by exact_mod_cast hdN
  push_cast at hd
  have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hs : (s : ℤ) ≤ 2 ^ L := by linarith
  have hd1 : (k : ℤ) + s + 1 ≤ 2 ^ (L + 1) := by
    have : (1 : ℤ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith
  have hB : ((offB k s : ℕ) : ℤ) ≤ 2 ^ (6 * L + 62) := by
    unfold offB
    push_cast
    have t1 : ((k : ℤ) + s + 1) ^ 4 ≤ 2 ^ ((L + 1) * 4) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hd1 4
    exact SelC.p2_mono (SelC.p2_mul (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show onePassMeshBits (k + s) s + 44 ≤ 2 * L + 58 by omega))
      (by positivity) t1) (by omega)
  have hM := lfMv_le_pow hs hb hc hB
  have hM0 := lfMv_nonneg s (lfC (k + s)) (onePassMeshBits (k + s) s) (offB k s)
  have hMM := SelC.p2_mul hM0 hM hM0 hM
  have h400 : 2 * (s : ℤ) + 400 ≤ 2 ^ (L + 9) := by
    have : (1 : ℤ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    have e : (2 : ℤ) ^ (L + 9) = 512 * 2 ^ L := by ring
    rw [e]; linarith
  unfold LTb
  exact SelC.p2_mono (SelC.p2_mul (by linarith) h400 (mul_nonneg hM0 hM0) hMM) (by omega)

/-- The offset inequality for any mesh bits `b` and copy bits `c`, with the offset
`2^{b+44} (d+1)^4`. -/
theorem offB_le_gen (k s b c : ℕ) :
    Rb s b * 2 ^ (b + 2 * c) + 7 * Pb s c b ≤
      15 * ((2 ^ (b + 44) * (k + s + 1) ^ 4 : ℕ) : ℤ) * 2 ^ (b + 2 * c) := by
  have hS0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hSE : (s : ℤ) ≤ (k : ℤ) + s + 1 := by linarith
  have hE1 : (1 : ℤ) ≤ (k : ℤ) + s + 1 := by linarith
  have h4 : (s : ℤ) ^ 4 ≤ ((k : ℤ) + s + 1) ^ 4 := pow_le_pow_left₀ hS0 hSE 4
  have h1 : (s : ℤ) ≤ ((k : ℤ) + s + 1) ^ 4 := hSE.trans (le_self_pow₀ hE1 (by norm_num))
  have hE4 : (0 : ℤ) ≤ ((k : ℤ) + s + 1) ^ 4 := by positivity
  have key : 262144 * (s : ℤ) + 3848290697216 * (s : ℤ) ^ 4 ≤
      263882790666240 * ((k : ℤ) + s + 1) ^ 4 := by
    linarith
  have eL : Rb s b * 2 ^ (b + 2 * c) + 7 * Pb s c b =
      (2 : ℤ) ^ b * 2 ^ b * (2 ^ c) ^ 2 * (262144 * (s : ℤ) + 3848290697216 * (s : ℤ) ^ 4) := by
    unfold Pb Vb Rb Yb; ring
  have eR : 15 * ((2 ^ (b + 44) * (k + s + 1) ^ 4 : ℕ) : ℤ) * 2 ^ (b + 2 * c) =
      (2 : ℤ) ^ b * 2 ^ b * (2 ^ c) ^ 2 * (263882790666240 * ((k : ℤ) + s + 1) ^ 4) := by
    push_cast; ring
  rw [eL, eR]
  exact mul_le_mul_of_nonneg_left key (by positivity)

end P5a

/-! ## Section definitions (`lfW_ok`, `offB_ok`) -/

section P5aTargets

variable {k s : ℕ}

/-- **The word holds every entry**: `(2s + 400) Mv² < 2^{lfW d - 1}` with `lfW d = 40⌈log₂ d⌉ + 480`. -/
theorem lfW_ok (hs1 : 1 ≤ s) (h16 : 16 * s ≤ k + s) :
    LTb s (Mv s (lfC (k + s)) (onePassMeshBits (k + s) s) (offB k s)) < 2 ^ (lfW (k + s) - 1) := by
  have _ := hs1
  have _ := h16
  have hdN : k + s ≤ 2 ^ Nat.clog 2 (k + s) := Nat.le_pow_clog one_lt_two _
  have hb : onePassMeshBits (k + s) s ≤ 2 * Nat.clog 2 (k + s) + 14 := by
    unfold onePassMeshBits
    apply Nat.clog_le_of_le_pow
    calc 2 ^ 14 * (k + s) * s ≤ 2 ^ 14 * 2 ^ Nat.clog 2 (k + s) * 2 ^ Nat.clog 2 (k + s) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hdN) (by omega)
      _ = 2 ^ (2 * Nat.clog 2 (k + s) + 14) := by ring
  have hc : lfC (k + s) = Nat.clog 2 (k + s) + 19 := by unfold lfC lfSelBits; omega
  have h := lfLT_le hdN hb hc
  have e1 : lfW (k + s) - 1 = 40 * Nat.clog 2 (k + s) + 479 := by unfold lfW; omega
  rw [e1]
  exact lt_of_le_of_lt h (pow_lt_pow_right₀ (by norm_num) (by omega))

/-- **The offset makes every dividend nonnegative** (`hBP` of `lfProg_allIn`). -/
theorem offB_ok (hs1 : 1 ≤ s) (h16 : 16 * s ≤ k + s) :
    Rb s (onePassMeshBits (k + s) s) * 2 ^ (onePassMeshBits (k + s) s + 2 * lfC (k + s)) +
        7 * Pb s (lfC (k + s)) (onePassMeshBits (k + s) s) ≤
      15 * (offB k s : ℤ) * 2 ^ (onePassMeshBits (k + s) s + 2 * lfC (k + s)) := by
  have _ := hs1
  have _ := h16
  unfold offB
  exact offB_le_gen k s _ _

end P5aTargets

end LFC

end Refined

end LinearQuerySynthesis
