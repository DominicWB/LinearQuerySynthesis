/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Decoder

/-!
# The output block of a permutation bit

After the decoder and the transition blocks, the block `Prm.Out` (from position `oO`) computes:

* `e₆ = [τ mod 8 = 6]`, `e₇ = [τ mod 8 = 7]`;
* for every transition `c`, with `ρ_c` the padded index decoded at level `c + 1`, `d = d_{c+1}` and
  the destination words `dest_r` of the block of transition `c`:
  `ω_c = [⌊τ/8⌋ = c + 1] (e₆ Σ_r r [dest_r = ρ_c] + e₇ Σ_r [r = ρ_c] dest_r + [ρ_c ≥ d] ρ_c)`
  (the index of `π'(x)` or `π'⁻¹(x)`, `π' = π ⊕ id`);
* `ω = Σ_c ω_c`, its bits `b_m = ⌊ω/2^m⌋ - 2⌊ω/2^{m+1}⌋` (`m < K₁`), the masked sum
  `Σ_m b_m x_m` with the mask bits `x_m`, and the output `v (Σ_m b_m x_m mod 2)`, `v = [τ < 8(J+1)]`.

The comparisons are `[x = y] = [x - y ≥ 0][y - x ≥ 0]` on values in range.
-/

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC FbC

variable (n p : ℕ)

/-- `[x = y]` for values in range. -/
def eqW (W : ℕ) (x y : WExp) : WExp := mul (geZ W (sub x y)) (geZ W (sub y x))

theorem eval_eqW {W : ℕ} {G : ℕ → ℤ} {x y : WExp} (h1 : InRange W (x.eval G - y.eval G))
    (h2 : InRange W (y.eval G - x.eval G)) :
    (eqW W x y).eval G = if x.eval G = y.eval G then 1 else 0 := by
  simp only [eqW, eval]
  rw [eval_geZ G (sub x y) h1, eval_geZ G (sub y x) h2]
  have e1 : (sub x y).eval G = x.eval G - y.eval G := rfl
  have e2 : (sub y x).eval G = y.eval G - x.eval G := rfl
  by_cases hxy : x.eval G = y.eval G
  · rw [ite_eq_left hxy, ite_eq_left (by rw [e1]; omega), ite_eq_left (by rw [e2]; omega)]; norm_num
  · rw [ite_eq_right hxy]
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [ite_eq_right (show ¬ (0 ≤ (sub x y).eval G) by rw [e1]; omega)]; ring
    · rw [ite_eq_right (show ¬ (0 ≤ (sub y x).eval G) by rw [e2]; omega)]; ring

/-- The position of the destination word of row `r` in the block of transition `c`. -/
abbrev dP (W E1 : ℕ) (bpos : ℕ → ℕ) (c r : ℕ) : ℕ := (trF n p W E1 c).dest r + bpos c

/-- `Σ_r r [dest_r = ρ_c]`. -/
def w6E (W E1 : ℕ) (bpos : ℕ → ℕ) (c : ℕ) : WExp :=
  sumE ((List.range (dimL n (c + 1))).map fun r : ℕ =>
    mul (cst (r : ℤ)) (eqW W (var (dP n p W E1 bpos c r)) (var (dL n p c 4))))

/-- `Σ_r [r = ρ_c] dest_r`. -/
def w7E (W E1 : ℕ) (bpos : ℕ → ℕ) (c : ℕ) : WExp :=
  sumE ((List.range (dimL n (c + 1))).map fun r : ℕ =>
    mul (eqW W (cst (r : ℤ)) (var (dL n p c 4))) (var (dP n p W E1 bpos c r)))

/-- The word of transition `c`. -/
def wE (W E1 oO : ℕ) (bpos : ℕ → ℕ) (c : ℕ) : WExp :=
  mul (eqW W (var (dT1 n p)) (cst ((c + 1 : ℕ) : ℤ)))
    (add (add (mul (var oO) (w6E n p W E1 bpos c)) (mul (var (oO + 1)) (w7E n p W E1 bpos c)))
      (mul (geZ W (sub (var (dL n p c 4)) (cst (dimL n (c + 1) : ℤ)))) (var (dL n p c 4))))

/-- The words of the output block. -/
def outE (W E1 oO : ℕ) (bpos : ℕ → ℕ) (u : ℕ) : WExp :=
  if u = 0 then eqW W (var (dT2 n p)) (cst 6)
  else if u = 1 then eqW W (var (dT2 n p)) (cst 7)
  else if u < 2 + J n then wE n p W E1 oO bpos (u - 2)
  else if u = 2 + J n then sumE ((List.range (J n)).map fun c => var (oO + 2 + c))
  else if u < 3 + J n + K₁ n p then
    sub (sar (var (oO + 2 + J n)) (u - (3 + J n)))
      (mul (cst 2) (sar (var (oO + 2 + J n)) (u - (3 + J n) + 1)))
  else if u = 3 + J n + K₁ n p then
    sumE ((List.range (K₁ n p)).map fun m => mul (var (oO + 3 + J n + m)) (var m))
  else mul (var (dV n p)) (sub (var (oO + 3 + J n + K₁ n p))
    (mul (cst 2) (sar (var (oO + 3 + J n + K₁ n p)) 1)))

/-- The number of words of the output block. -/
abbrev nOut : ℕ := 5 + J n + K₁ n p

/-- **The output block.** -/
def Out (W E1 oO : ℕ) (bpos : ℕ → ℕ) : List WExp :=
  List.ofFn fun u : Fin (nOut n p) => outE n p W E1 oO bpos u

theorem Out_length (W E1 oO : ℕ) (bpos : ℕ → ℕ) : (Out n p W E1 oO bpos).length = nOut n p := by
  simp [Out]

/-! ### Well-formedness -/

theorem K1_le_widthX : K₁ n p ≤ widthX n p := by
  show K₁ n p ≤ K₁ n p + (K₂ n p + Kx n p) + _; omega

theorem outE_vars (W E1 oO : ℕ) (bpos : ℕ → ℕ) (hO : widthX n p + nDec n p ≤ oO)
    (hb : ∀ c < J n, ∀ r < dimL n (c + 1), dP n p W E1 bpos c r < oO) {u : ℕ} (hu : u < nOut n p) :
    (outE n p W E1 oO bpos u).VarsLt (oO + u) := by
  have _ := hu  -- not needed by this proof; kept in the statement
  have hK := K1_le_widthX n p
  have hdec : ∀ k, k < nDec n p → widthX n p + k < oO := fun k hk => by omega
  have hL : ∀ c < J n, dL n p c 4 < oO := fun c hc => by
    have h1 : c * LW n p + 4 < J n * LW n p := by
      have : (c + 1) * LW n p ≤ J n * LW n p := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, one_mul] at this; unfold LW at this ⊢; omega
    have := hdec (7 + (c * LW n p + 4)) (by unfold nDec; omega)
    unfold dL; omega
  unfold outE
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact ⟨⟨trivial, ⟨show dT2 n p < _ by have := hdec 4 (by unfold nDec; omega); unfold dT2; omega,
      trivial⟩⟩, ⟨trivial, ⟨trivial, show dT2 n p < _ by
        have := hdec 4 (by unfold nDec; omega); unfold dT2; omega⟩⟩⟩
  · exact ⟨⟨trivial, ⟨show dT2 n p < _ by have := hdec 4 (by unfold nDec; omega); unfold dT2; omega,
      trivial⟩⟩, ⟨trivial, ⟨trivial, show dT2 n p < _ by
        have := hdec 4 (by unfold nDec; omega); unfold dT2; omega⟩⟩⟩
  · have hc : u - 2 < J n := by omega
    have hT1 : dT1 n p < oO := by have := hdec 3 (by unfold nDec; omega); unfold dT1; omega
    have hL4 := hL (u - 2) hc
    have hsum6 : (w6E n p W E1 bpos (u - 2)).VarsLt (oO + u) := by
      apply varsLt_sumE
      intro e he
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
      have := hb (u - 2) hc r (List.mem_range.1 hr)
      exact ⟨trivial, ⟨trivial, ⟨show _ < _ by omega, show _ < _ by omega⟩⟩,
        ⟨trivial, ⟨show _ < _ by omega, show _ < _ by omega⟩⟩⟩
    have hsum7 : (w7E n p W E1 bpos (u - 2)).VarsLt (oO + u) := by
      apply varsLt_sumE
      intro e he
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
      have := hb (u - 2) hc r (List.mem_range.1 hr)
      exact ⟨⟨⟨trivial, ⟨trivial, show _ < _ by omega⟩⟩, ⟨trivial, ⟨show _ < _ by omega, trivial⟩⟩⟩,
        show _ < _ by omega⟩
    refine ⟨⟨⟨trivial, ⟨show _ < _ by omega, trivial⟩⟩, ⟨trivial, ⟨trivial, show _ < _ by omega⟩⟩⟩,
      ⟨⟨⟨show oO < oO + u by omega, hsum6⟩, ⟨show oO + 1 < oO + u by omega, hsum7⟩⟩,
        ⟨⟨trivial, ⟨show _ < _ by omega, trivial⟩⟩, show _ < _ by omega⟩⟩⟩
  · apply varsLt_sumE
    intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    have := List.mem_range.1 hc
    show _ < _; omega
  · exact ⟨show _ < _ by omega, ⟨trivial, show _ < _ by omega⟩⟩
  · apply varsLt_sumE
    intro e he
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
    have := List.mem_range.1 hm
    exact ⟨show _ < _ by omega, show _ < _ by omega⟩
  · have := hdec 2 (by unfold nDec; omega)
    exact ⟨show dV n p < _ by unfold dV; omega,
      ⟨show _ < _ by omega, ⟨trivial, show _ < _ by omega⟩⟩⟩

theorem Out_ok (W E1 oO : ℕ) (bpos : ℕ → ℕ) (hO : widthX n p + nDec n p ≤ oO)
    (hb : ∀ c < J n, ∀ r < dimL n (c + 1), dP n p W E1 bpos c r < oO) :
    LetsOK (Out n p W E1 oO bpos) oO :=
  letsOK_ofFn fun u => outE_vars n p W E1 oO bpos hO hb u.2

/-! ### The values -/

/-- `Σ_r [dest_r = ρ] r`. -/
def W6v (G : ℕ → ℤ) (W E1 : ℕ) (bpos : ℕ → ℕ) (c : ℕ) (ρ : ℤ) : ℤ :=
  ∑ r ∈ Finset.range (dimL n (c + 1)), if G (dP n p W E1 bpos c r) = ρ then (r : ℤ) else 0

/-- `Σ_r [r = ρ] dest_r`. -/
def W7v (G : ℕ → ℤ) (W E1 : ℕ) (bpos : ℕ → ℕ) (c : ℕ) (ρ : ℤ) : ℤ :=
  ∑ r ∈ Finset.range (dimL n (c + 1)), if (r : ℤ) = ρ then G (dP n p W E1 bpos c r) else 0

/-- The padded index decoded at level `c + 1`. -/
def rhoOf (b : ℕ → ℕ) (c : ℕ) : ℕ := qOf n p b c / cLow n p c / cGrid n p

/-- The tag number. -/
def tauOf (b : ℕ → ℕ) : ℕ := vN n p b / (2 ^ n * cRTop n p)

theorem dimL_mono (c : ℕ) : ∀ k, dimL n c ≤ dimL n (c + k)
  | 0 => le_rfl
  | k + 1 => (dimL_mono c k).trans (Nat.le_add_right (dimL n (c + k)) (s n (c + k + 1)))

theorem dimL_le_top {c : ℕ} (hc : c ≤ J n) : dimL n c ≤ 2 ^ n := by
  rw [← dimR_top n]
  have := dimL_mono n c (J n - c)
  rwa [show c + (J n - c) = J n by omega] at this

theorem cast_two_pow (k : ℕ) : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl

theorem top_le_T : 2 ^ n ≤ 2 ^ Aw n p :=
  le_trans (Nat.le_mul_of_pos_right _ (cR_pos n p (J n))) (top_le_Aw n p)

/-- **The inputs of the output block**: a fixed point of the decoder and of the output block, with
the destination words of every transition in `[0, d_{c+1})` and the mask bits in `{0, 1}`. -/
structure OutIn (W E1 oO : ℕ) (bpos : ℕ → ℕ) (G : ℕ → ℤ) (b : ℕ → ℕ) : Prop where
  dec : DecIn n p W G b
  fix : IsFix (Out n p W E1 oO bpos) G oO
  hO : widthX n p + nDec n p ≤ oO
  dst : ∀ c < J n, ∀ r < dimL n (c + 1),
    0 ≤ G (dP n p W E1 bpos c r) ∧ G (dP n p W E1 bpos c r) < dimL n (c + 1)
  msk : ∀ m < K₁ n p, 0 ≤ G m ∧ G m ≤ 1

variable {n p}

namespace OutIn

variable {W E1 oO : ℕ} {bpos : ℕ → ℕ} {G : ℕ → ℤ} {b : ℕ → ℕ}
  (O : OutIn n p W E1 oO bpos G b)
include O

theorem at_ {u : ℕ} (hu : u < nOut n p) : G (oO + u) = (outE n p W E1 oO bpos u).eval G := by
  have := O.fix.ofFn ⟨u, hu⟩
  simpa using this

theorem inR {x : ℤ} (h1 : -(2 ^ Aw n p : ℤ) - 2 ^ Aw n p ≤ x) (h2 : x ≤ 2 ^ Aw n p + 2 ^ Aw n p) :
    InRange W x := by
  have hW := O.dec.hW
  have h : (2 : ℤ) ^ (Aw n p + 2) ≤ 2 ^ (W - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h0 : (0 : ℤ) < 2 ^ Aw n p := by positivity
  rw [pow_succ, pow_succ] at h
  constructor <;> omega

theorem e6 : G oO = if tauOf n p b % 8 = 6 then 1 else 0 := by
  have := O.at_ (u := 0) (by unfold nOut; omega)
  rw [Nat.add_zero] at this
  rw [this, outE, ite_eq_left rfl]
  have ht := O.dec.tag2
  have hT : (8 * (J n + 1) : ℤ) < 2 ^ Aw n p := by exact_mod_cast J8_lt n p
  unfold tauOf
  generalize vN n p b / (2 ^ n * cRTop n p) = τ at ht ⊢
  have hT2 : τ % 8 < 8 := Nat.mod_lt _ (by norm_num)
  rw [eval_eqW] <;> simp only [eval, ht]
  · split_ifs <;> omega
  all_goals exact O.inR (by omega) (by omega)

theorem e7 : G (oO + 1) = if tauOf n p b % 8 = 7 then 1 else 0 := by
  have := O.at_ (u := 1) (by unfold nOut; omega)
  rw [this, outE, ite_eq_right (by omega), ite_eq_left rfl]
  have ht := O.dec.tag2
  have hT : (8 * (J n + 1) : ℤ) < 2 ^ Aw n p := by exact_mod_cast J8_lt n p
  unfold tauOf
  generalize vN n p b / (2 ^ n * cRTop n p) = τ at ht ⊢
  have hT2 : τ % 8 < 8 := Nat.mod_lt _ (by norm_num)
  rw [eval_eqW] <;> simp only [eval, ht]
  · split_ifs <;> omega
  all_goals exact O.inR (by omega) (by omega)

theorem rho_le {c : ℕ} (hc : c < J n) : G (dL n p c 4) = (rhoOf n p b c : ℤ) ∧
    rhoOf n p b c < 2 ^ Aw n p := by
  refine ⟨O.dec.L4 hc, ?_⟩
  unfold rhoOf
  exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) (O.dec.qOf_lt c)

theorem w6 {c : ℕ} (hc : c < J n) :
    (w6E n p W E1 bpos c).eval G = W6v n p G W E1 bpos c (rhoOf n p b c) := by
  obtain ⟨hρ, hρT⟩ := O.rho_le hc
  have hd := (dimL_le_top n (c := c + 1) hc).trans (top_le_T n p)
  have hρT' : ((rhoOf n p b c : ℕ) : ℤ) < 2 ^ Aw n p := by exact_mod_cast hρT
  have hd' : ((dimL n (c + 1) : ℕ) : ℤ) ≤ 2 ^ Aw n p := by exact_mod_cast hd
  unfold w6E W6v
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  obtain ⟨h0, h1⟩ := O.dst c hc r hr'
  simp only [Function.comp_apply, eval]
  rw [eval_eqW] <;> simp only [eval, hρ]
  · split_ifs <;> simp
  all_goals exact O.inR (by omega) (by omega)

theorem w7 {c : ℕ} (hc : c < J n) :
    (w7E n p W E1 bpos c).eval G = W7v n p G W E1 bpos c (rhoOf n p b c) := by
  obtain ⟨hρ, hρT⟩ := O.rho_le hc
  have hd := (dimL_le_top n (c := c + 1) hc).trans (top_le_T n p)
  have hρT' : ((rhoOf n p b c : ℕ) : ℤ) < 2 ^ Aw n p := by exact_mod_cast hρT
  have hd' : ((dimL n (c + 1) : ℕ) : ℤ) ≤ 2 ^ Aw n p := by exact_mod_cast hd
  unfold w7E W7v
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  simp only [Function.comp_apply, eval]
  rw [eval_eqW] <;> simp only [eval, hρ]
  · split_ifs <;> simp
  all_goals exact O.inR (by omega) (by omega)

/-- **The word of transition `c`.** -/
theorem wd {c : ℕ} (hc : c < J n) : G (oO + 2 + c) =
    (if tauOf n p b / 8 = c + 1 then 1 else 0) *
      (G oO * W6v n p G W E1 bpos c (rhoOf n p b c) +
        G (oO + 1) * W7v n p G W E1 bpos c (rhoOf n p b c) +
        (if dimL n (c + 1) ≤ rhoOf n p b c then 1 else 0) * (rhoOf n p b c : ℤ)) := by
  obtain ⟨hρ, hρT⟩ := O.rho_le hc
  have hd := (dimL_le_top n (c := c + 1) hc).trans (top_le_T n p)
  have hρT' : ((rhoOf n p b c : ℕ) : ℤ) < 2 ^ Aw n p := by exact_mod_cast hρT
  have hd' : ((dimL n (c + 1) : ℕ) : ℤ) ≤ 2 ^ Aw n p := by exact_mod_cast hd
  have hJ' : ((J n : ℕ) : ℤ) * 8 + 8 < 2 ^ Aw n p := by
    have := J8_lt n p
    exact_mod_cast (by omega : J n * 8 + 8 < 2 ^ Aw n p)
  have := O.at_ (u := 2 + c) (by unfold nOut; omega)
  rw [show oO + (2 + c) = oO + 2 + c by omega] at this
  rw [this, outE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 + c - 2 = c by omega, wE]
  simp only [eval]
  rw [O.w6 hc, O.w7 hc, hρ]
  have ht := O.dec.tag1
  have hτ0 := vN_lt n p O.dec.bit
  unfold tauOf
  have hτT : vN n p b / (2 ^ n * cRTop n p) / 8 < 2 ^ Aw n p :=
    lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) hτ0
  generalize vN n p b / (2 ^ n * cRTop n p) = τ at ht hτT ⊢
  have hτT' : ((τ / 8 : ℕ) : ℤ) < 2 ^ Aw n p := by exact_mod_cast hτT
  rw [eval_eqW, eval_geZ] <;> simp only [eval, ht, hρ]
  · congr 1
    · split_ifs <;> omega
    · congr 1
      split_ifs <;> omega
  all_goals exact O.inR (by omega) (by omega)

theorem om : G (oO + 2 + J n) = ∑ c ∈ Finset.range (J n), G (oO + 2 + c) := by
  have := O.at_ (u := 2 + J n) (by unfold nOut; omega)
  rw [show oO + (2 + J n) = oO + 2 + J n by omega] at this
  rw [this, outE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, eval_sumE,
    List.map_map, SelC.listSum_range]
  rfl

theorem bit {Ω : ℕ} (hΩ : G (oO + 2 + J n) = (Ω : ℤ)) {m : ℕ} (hm : m < K₁ n p) :
    G (oO + 3 + J n + m) = ((Ω / 2 ^ m % 2 : ℕ) : ℤ) := by
  have := O.at_ (u := 3 + J n + m) (by unfold nOut; omega)
  rw [show oO + (3 + J n + m) = oO + 3 + J n + m by omega] at this
  rw [this, outE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), show 3 + J n + m - (3 + J n) = m by omega]
  simp only [eval, hΩ]
  rw [cast_div_pow, cast_div_pow, pow_succ, ← Nat.div_div_eq_div_mul,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Prm.sub_mul_div]

theorem ps : G (oO + 3 + J n + K₁ n p) =
    ∑ m ∈ Finset.range (K₁ n p), G (oO + 3 + J n + m) * G m := by
  have := O.at_ (u := 3 + J n + K₁ n p) (by unfold nOut; omega)
  rw [show oO + (3 + J n + K₁ n p) = oO + 3 + J n + K₁ n p by omega] at this
  rw [this, outE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
  rfl

theorem out : G (oO + 4 + J n + K₁ n p) =
    G (dV n p) * (G (oO + 3 + J n + K₁ n p) % 2) := by
  have := O.at_ (u := 4 + J n + K₁ n p) (by unfold nOut; omega)
  rw [show oO + (4 + J n + K₁ n p) = oO + 4 + J n + K₁ n p by omega] at this
  rw [this, outE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [eval]
  rw [Int.emod_def]
  norm_num

end OutIn

end Prm

end LinearQuerySynthesis
