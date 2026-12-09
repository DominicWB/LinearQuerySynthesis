import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11aa.EgcdT

set_option autoImplicit false

/-!
# The gcd irreducibility test and the search of the modulus on the machine

* `gcdTestT`: `GF2.gcdTest F` (iterated squaring of `X` modulo `F`, `gcd(F, X^{2^i} - X) = 1` for
 `1 ≤ i ≤ ⌊d/2⌋`), each round a product `pmulT`, a reduction `redT` and a Euclid `egcdT`: `O(d)`
 instructions per round, `O(d²)` per candidate (`gcdTestT_spec`);
* `findT`: the first of the `2^d` candidates `2^d + t` passing the test, i.e. `findIrrG d`, which is
 the package's modulus `GF2.findIrr d` (`findIrrG_eq`); `O(2^d d²)` instructions (`findT_spec`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11aa

open Exec Gen W1jB W1y Refined GF2 Refined.GenS.FieldC

theorem Ev.congr_st {s s1 s1' : St} {P : Prog} {c : ℕ} (h : Ev s P s1 c) (e : s1 = s1') : Ev s P s1' c :=
  e ▸ h

/-- The parameter registers of the test: `2^K`, the candidate, `2^{d+1}`, `4^{d+1}`, `d + 2`, `2d + 3`, `d`. -/
def GPar (pk F P2 T2 F1 F2 Bd K d Fv : ℕ) (s : St) : Prop :=
  s.reg pk = ((2 ^ K : ℕ) : ℤ) ∧ s.reg F = (Fv : ℤ) ∧ s.reg P2 = ((2 ^ (d + 1) : ℕ) : ℤ) ∧
    s.reg T2 = ((2 ^ (d + 1) * 2 ^ (d + 1) : ℕ) : ℤ) ∧ s.reg F1 = ((d + 2 : ℕ) : ℤ) ∧
    s.reg F2 = ((2 * d + 3 : ℕ) : ℤ) ∧ s.reg Bd = (d : ℤ)

theorem GPar.frm {pk F P2 T2 F1 F2 Bd K d Fv lo hi : ℕ} {s s' : St} (h : GPar pk F P2 T2 F1 F2 Bd K d Fv s)
    (hf : Frm lo hi s s') (h1 : pk < lo ∨ hi ≤ pk) (h2 : F < lo ∨ hi ≤ F) (h3 : P2 < lo ∨ hi ≤ P2)
    (h4 : T2 < lo ∨ hi ≤ T2) (h5 : F1 < lo ∨ hi ≤ F1) (h6 : F2 < lo ∨ hi ≤ F2) (h7 : Bd < lo ∨ hi ≤ Bd) :
    GPar pk F P2 T2 F1 F2 Bd K d Fv s' := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  exact ⟨by rw [hf.1 _ h1]; exact g1, by rw [hf.1 _ h2]; exact g2, by rw [hf.1 _ h3]; exact g3,
    by rw [hf.1 _ h4]; exact g4, by rw [hf.1 _ h5]; exact g5, by rw [hf.1 _ h6]; exact g6, by rw [hf.1 _ h7]; exact g7⟩

/-- One round of the test: `x := x² mod F`, `flag := flag ∧ gcd(F, x xor 2) = 1`. -/
def gBody (XA pk F P2 T2 F1 F2 Bd c : ℕ) : Prog := Prog.seqs [
  pmulT XA pk c c Bd (c + 5),
  redT XA pk F (c + 5) T2 P2 F1 (c + 20),
  .ins (.mov (.reg c) (.reg (c + 20))),
  .ins (.mov (.reg (c + 3)) (.imm 2)),
  xorT XA pk c (c + 3) (c + 5),
  egcdT XA pk F (c + 5) P2 P2 F2 (c + 40),
  .ins (.op .eq (.reg (c + 4)) (.reg (c + 40)) (.imm 1)),
  .ins (.op .mul (.reg (c + 2)) (.reg (c + 2)) (.reg (c + 4)))]

/-- **The gcd test of the candidate in register `F`**: the flag in `c + 2`, scratch `c … c + 55`. -/
def gcdTestT (XA pk F P2 T2 F1 F2 H Bd c : ℕ) : Prog := Prog.seqs [
  .ins (.mov (.reg (c + 1)) (.imm 2)),
  redT XA pk F (c + 1) T2 P2 F1 (c + 20),
  .ins (.mov (.reg c) (.reg (c + 20))),
  .ins (.mov (.reg (c + 2)) (.imm 1)),
  .rep (.reg H) (gBody XA pk F P2 T2 F1 F2 Bd c)]

theorem redSt_pmod' {Fv d A0 : ℕ} (hF : Fv ≠ 0) (hs : Fv.size = d + 1) (hA : A0 < 2 ^ (2 * (d + 1))) :
    ((redSt Fv)^[d + 2] (A0, 2 ^ (d + 1) * 2 ^ (d + 1), 2 ^ (d + 1))).1 = pmod A0 Fv := by
  have h := redSt_pmod (n := d + 1) hF (by rw [hs]; rw [show d + 1 + (d + 1) = 2 * (d + 1) by ring]; exact hA)
  rw [hs] at h
  rw [← pow_add, show d + 2 = d + 1 + 1 from rfl]
  exact h

theorem flag_mul (fl : Bool) (g : ℕ) :
    ((if fl = true then 1 else 0 : ℕ) : ℤ) * ((if g = 1 then 1 else 0 : ℕ) : ℤ) =
      ((if (fl && decide (g = 1)) = true then 1 else 0 : ℕ) : ℤ) := by
  cases fl <;> by_cases hg : g = 1 <;> simp [hg]

theorem cost_gBody (d u : ℕ) :
    (57 * d + 4) * u + ((58 * (d + 2) + 4) * u + (u + (u + (50 * u + ((69 * (2 * d + 3) + 6) * u +
      (u + (u + 0))))))) ≤ 300 * (d + 2) * u := by
  have e : (57 * d + 4) * u + ((58 * (d + 2) + 4) * u + (u + (u + (50 * u + ((69 * (2 * d + 3) + 6) * u +
      (u + (u + 0))))))) = (253 * d + 391) * u := by ring
  rw [e, show 300 * (d + 2) * u = (300 * d + 600) * u by ring]
  exact Nat.mul_le_mul_right _ (by omega)

theorem gBody_spec {Z XA pk F P2 T2 F1 F2 Bd c K d Fv x : ℕ} {fl : Bool} (t : St) (hZ : 2 ≤ Z)
    (hXA : XA < 2 ^ Z) (hpk : pk < 2 ^ Z) (hF : F < 2 ^ Z) (hP2 : P2 < 2 ^ Z) (hT2 : T2 < 2 ^ Z)
    (hF1 : F1 < 2 ^ Z) (hF2 : F2 < 2 ^ Z) (hBd : Bd < 2 ^ Z) (hc : c + 56 < 2 ^ Z)
    (w1 : pk < c ∨ c + 56 ≤ pk) (w2 : F < c ∨ c + 56 ≤ F) (w3 : P2 < c ∨ c + 56 ≤ P2)
    (w4 : T2 < c ∨ c + 56 ≤ T2) (w5 : F1 < c ∨ c + 56 ≤ F1) (w6 : F2 < c ∨ c + 56 ≤ F2)
    (w7 : Bd < c ∨ c + 56 ≤ Bd) (hK : 1 ≤ K) (hT : XT XA K t) (hG : GPar pk F P2 T2 F1 F2 Bd K d Fv t)
    (hd : 1 ≤ d) (hs : Fv.size = d + 1) (hdK : 2 * (d + 1) ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z)
    (h0 : t.reg c = (x : ℤ)) (h2 : t.reg (c + 2) = ((if fl = true then 1 else 0 : ℕ) : ℤ)) (hx : x < 2 ^ d) :
    let t' := ((gBody XA pk F P2 T2 F1 F2 Bd c).run t).val
    t'.reg c = (sqStep Fv x : ℤ) ∧
      t'.reg (c + 2) = ((if (fl && decide (pgcd Fv (sqStep Fv x ^^^ 2) = 1)) = true then 1 else 0 : ℕ) : ℤ) ∧
      Frm c (c + 56) t t' ∧ ((gBody XA pk F P2 T2 F1 F2 Bd c).run t).cost ≤ 300 * (d + 2) * uC Z := by
  intro t'
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hG
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hE2 : 2 ^ (2 * (d + 1)) ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) hdK
  have hFv0 : Fv ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hFv : Fv < 2 ^ (d + 1) := by rw [← hs]; exact Nat.lt_size_self Fv
  have hdd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hd1 : 2 ^ (d + 1) ≤ 2 ^ (2 * (d + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPP : 2 ^ (d + 1) * 2 ^ (d + 1) = 2 ^ (2 * (d + 1)) := by rw [← pow_add]; congr 1; ring
  have h22 : 2 < 2 ^ (d + 1) := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdZ : 2 * d + 3 < 2 ^ Z := small_lt (by omega)
  -- 1. the square
  obtain ⟨p1, p2, p3⟩ := pmulT_spec (Z := Z) (XA := XA) (pk := pk) (x := c) (y := c) (B := Bd) (c := c + 5) (K := K)
    (X := x) (Y := x) (Bv := d) (XB := d) t hZ hXA hpk (by omega) (by omega) hBd (by omega) (by omega) (by omega)
    (by omega) hK hT g1 h0 h0 g7 hx hx (by omega) hKZ
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = ((pmulT XA pk c c Bd (c + 5)).run t).val := ⟨_, rfl⟩
  rw [← ht1] at p1 p2
  have hpx : pmul x x < 2 ^ (2 * (d + 1)) := by
    have := pmul_lt x x
    have hxs : x.size ≤ d := Nat.size_le.2 hx
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- 2. the reduction
  obtain ⟨r1, r2, r3⟩ := redT_spec (Z := Z) (XA := XA) (pk := pk) (f := F) (a := c + 5) (T := T2) (S := P2) (N := F1)
    (c := c + 20) (K := K) (F := Fv) (A0 := pmul x x) (Tv := 2 ^ (d + 1) * 2 ^ (d + 1)) (Sv := 2 ^ (d + 1))
    (Nv := d + 2) (E := 2 * (d + 1)) t1 hZ hXA hpk hF (by omega) hT2 hP2 hF1 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hK (hT.of_arr (by rw [p2.2.1])) (by rw [p2.1 pk (by omega)]; exact g1)
    (by rw [p2.1 F (by omega)]; exact g2) p1 (by rw [p2.1 T2 (by omega)]; exact g4)
    (by rw [p2.1 P2 (by omega)]; exact g3) (by rw [p2.1 F1 (by omega)]; exact g5) hpx
    (by rw [← hPP]; exact Nat.mul_lt_mul_of_pos_right hFv (by positivity)) (by omega) (by omega) (by omega)
    (by omega) (by omega) hKZ
  rw [redSt_pmod' hFv0 hs hpx] at r1
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = ((redT XA pk F (c + 5) T2 P2 F1 (c + 20)).run t1).val := ⟨_, rfl⟩
  rw [← ht2] at r1 r2
  have hsq : sqStep Fv x = pmod (pmul x x) Fv := rfl
  have hsqd : pmod (pmul x x) Fv < 2 ^ d := by
    have := (pmod_spec hFv0 (pmul x x)).1; rwa [hs, Nat.add_sub_cancel] at this
  have F2' : Frm c (c + 56) t t2 := (p2.mono (by omega) (by omega)).trans (r2.mono (by omega) (by omega))
  -- 3., 4. the new residue and the constant 2
  have E3 := evMov (Z := Z) (X := pmod (pmul x x) Fv) (d := c) (s := t2) (by omega)
    (AV.reg (r := c + 20) (by omega) r1 (by omega))
  have E4 := evMov (Z := Z) (X := 2) (d := c + 3) (s := t2.setReg c (pmod (pmul x x) Fv : ℤ)) (by omega)
    (AV.imm (by omega))
  obtain ⟨t4, ht4⟩ : ∃ t4, t4 = (t2.setReg c (pmod (pmul x x) Fv : ℤ)).setReg (c + 3) ((2 : ℕ) : ℤ) := ⟨_, rfl⟩
  have F4 : Frm c (c + 56) t t4 := by rw [ht4]; exact (F2'.set' (by omega) (by omega)).set' (by omega) (by omega)
  have t4c : t4.reg c = (pmod (pmul x x) Fv : ℤ) := by rw [ht4]; rg
  have t42 : t4.reg (c + 2) = ((if fl = true then 1 else 0 : ℕ) : ℤ) := by
    rw [ht4]; rg; rw [r2.1 (c + 2) (by omega), p2.1 (c + 2) (by omega)]; exact h2
  -- 5. the exclusive or with `X`
  obtain ⟨x1, x2, x3⟩ := xorT_spec (Z := Z) (XA := XA) (pk := pk) (x := c) (y := c + 3) (c := c + 5) (K := K)
    (X := pmod (pmul x x) Fv) (Y := 2) t4 hZ hXA hpk (by omega) (by omega) (by omega) (by omega)
    (by omega) hK (hT.of_arr (by rw [F4.2.1])) (by rw [F4.1 pk (by omega)]; exact g1) t4c
    (by rw [ht4]; rg) (by omega) (by omega) hKZ
  obtain ⟨t5, ht5⟩ : ∃ t5, t5 = ((xorT XA pk c (c + 3) (c + 5)).run t4).val := ⟨_, rfl⟩
  rw [← ht5] at x1 x2
  have F5 : Frm c (c + 56) t t5 := F4.trans (x2.mono (by omega) (by omega))
  have hy : pmod (pmul x x) Fv ^^^ 2 < 2 ^ (d + 1) := Nat.xor_lt_two_pow (by omega) h22
  -- 6. the gcd
  obtain ⟨e1, e2, e3, e4⟩ := egcdT_spec (Z := Z) (XA := XA) (pk := pk) (a := F) (b := c + 5) (A := P2) (B := P2)
    (N := F2) (c := c + 40) (K := K) (E := d + 1) (a0 := Fv) (b0 := pmod (pmul x x) Fv ^^^ 2) (ka := d + 1)
    (kb := d + 1) (Nv := 2 * d + 3) t5 hZ hXA hpk hF (by omega) hP2 hP2 hF2 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hK (hT.of_arr (by rw [F5.2.1])) (by rw [F5.1 pk (by omega)]; exact g1)
    (by rw [F5.1 F (by omega)]; exact g2) x1 (by rw [F5.1 P2 (by omega)]; exact g3)
    (by rw [F5.1 P2 (by omega)]; exact g3) (by rw [F5.1 F2 (by omega)]; exact g6) hFv hy le_rfl le_rfl
    (by omega) hdZ (by omega) hKZ
  obtain ⟨t6, ht6⟩ : ∃ t6, t6 = ((egcdT XA pk F (c + 5) P2 P2 F2 (c + 40)).run t5).val := ⟨_, rfl⟩
  rw [← ht6] at e1 e2
  have F6 : Frm c (c + 56) t t6 := F5.trans (e2.mono (by omega) (by omega))
  -- 7., 8. the flag
  have t62 : t6.reg (c + 2) = ((if fl = true then 1 else 0 : ℕ) : ℤ) := by
    rw [e2.1 (c + 2) (by omega), x2.1 (c + 2) (by omega)]; exact t42
  have t6c : t6.reg c = (pmod (pmul x x) Fv : ℤ) := by
    rw [e2.1 c (by omega), x2.1 c (by omega)]; exact t4c
  obtain ⟨g, hgd⟩ : ∃ g, g = pgcd Fv (pmod (pmul x x) Fv ^^^ 2) := ⟨_, rfl⟩
  rw [← hgd] at e1 e4
  have h1Z : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  have hgZ : g < 2 ^ Z := by omega
  have E7 := evEq (Z := Z) (X := g) (Y := 1) (d := c + 4) (s := t6) (by omega)
    (by omega) (AV.reg (r := c + 40) (by omega) e1 hgZ) (AV.imm h1Z)
  have hfl : (if fl = true then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  have hgl : (if g = 1 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  have hpr : (if fl = true then 1 else 0 : ℕ) * (if g = 1 then 1 else 0 : ℕ) ≤ 1 * 1 := Nat.mul_le_mul hfl hgl
  have E8 := evMul (Z := Z) (X := if fl = true then 1 else 0) (Y := if g = 1 then 1 else 0) (d := c + 2)
    (s := t6.setReg (c + 4) ((if g = 1 then 1 else 0 : ℕ) : ℤ)) (by omega)
    (AV.reg (r := c + 2) (by omega) (by rg; exact t62) (by omega)) (AV.reg (r := c + 4) (by omega) (by rg) (by omega))
    (by omega)
  have E : Ev t (gBody XA pk F P2 T2 F1 F2 Bd c) _ _ :=
    (Ev.mk' ht1.symm p3).seq ((Ev.mk' ht2.symm r3).seq (E3.seq ((Ev.congr_st E4 ht4.symm).seq
      ((Ev.mk' ht5.symm x3).seq ((Ev.mk' ht6.symm e3).seq (E7.seq (E8.seq (Ev.skip _))))))))
  rw [show t' = _ from E.1]
  refine ⟨by rg; rw [t6c, hsq], ?_, (F6.set' (by omega) (by omega)).set' (by omega) (by omega),
    E.2.trans (le_trans (le_of_eq (by ring)) (cost_gBody d (uC Z)))⟩
  rg; rw [Nat.cast_mul, flag_mul, hsq, hgd]

theorem cost_gcdTest (d u : ℕ) :
    u + ((58 * (d + 2) + 4) * u + (u + (u + ((u + d / 2 * (u + 300 * (d + 2) * u)) + 0)))) ≤
      400 * (d + 2) * (d + 2) * u := by
  have hd2 : d / 2 ≤ d := Nat.div_le_self _ _
  have h1 : d / 2 * (u + 300 * (d + 2) * u) ≤ d * (u + 300 * (d + 2) * u) := Nat.mul_le_mul_right _ hd2
  have e : u + ((58 * (d + 2) + 4) * u + (u + (u + ((u + d * (u + 300 * (d + 2) * u)) + 0)))) =
      (300 * d * d + 659 * d + 124) * u := by ring
  have e2 : 400 * (d + 2) * (d + 2) * u = (400 * d * d + 1600 * d + 1600) * u := by ring
  calc _ ≤ u + ((58 * (d + 2) + 4) * u + (u + (u + ((u + d * (u + 300 * (d + 2) * u)) + 0)))) := by omega
    _ = (300 * d * d + 659 * d + 124) * u := e
    _ ≤ (400 * d * d + 1600 * d + 1600) * u := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := e2.symm

/-- **The gcd test on the machine** (`GF2.gcdTest`). -/
theorem gcdTestT_spec {Z XA pk F P2 T2 F1 F2 H Bd c K d Fv : ℕ} (s : St) (hZ : 2 ≤ Z)
    (hXA : XA < 2 ^ Z) (hpk : pk < 2 ^ Z) (hF : F < 2 ^ Z) (hP2 : P2 < 2 ^ Z) (hT2 : T2 < 2 ^ Z)
    (hF1 : F1 < 2 ^ Z) (hF2 : F2 < 2 ^ Z) (hH : H < 2 ^ Z) (hBd : Bd < 2 ^ Z) (hc : c + 56 < 2 ^ Z)
    (w1 : pk < c ∨ c + 56 ≤ pk) (w2 : F < c ∨ c + 56 ≤ F) (w3 : P2 < c ∨ c + 56 ≤ P2)
    (w4 : T2 < c ∨ c + 56 ≤ T2) (w5 : F1 < c ∨ c + 56 ≤ F1) (w6 : F2 < c ∨ c + 56 ≤ F2)
    (w7 : Bd < c ∨ c + 56 ≤ Bd) (w8 : H < c ∨ c + 56 ≤ H) (hK : 1 ≤ K) (hT : XT XA K s)
    (hG : GPar pk F P2 T2 F1 F2 Bd K d Fv s) (hHv : s.reg H = ((d / 2 : ℕ) : ℤ))
    (hd : 1 ≤ d) (hs : Fv.size = d + 1) (hdK : 2 * (d + 1) ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z) :
    ((gcdTestT XA pk F P2 T2 F1 F2 H Bd c).run s).val.reg (c + 2) =
        ((if gcdTest Fv = true then 1 else 0 : ℕ) : ℤ) ∧
      Frm c (c + 56) s ((gcdTestT XA pk F P2 T2 F1 F2 H Bd c).run s).val ∧
      ((gcdTestT XA pk F P2 T2 F1 F2 H Bd c).run s).cost ≤ 400 * (d + 2) * (d + 2) * uC Z := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hG
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hE2 : 2 ^ (2 * (d + 1)) ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) hdK
  have hFv0 : Fv ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hFv : Fv < 2 ^ (d + 1) := by rw [← hs]; exact Nat.lt_size_self Fv
  have hdd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hd1 : 2 ^ (d + 1) ≤ 2 ^ (2 * (d + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPP : 2 ^ (d + 1) * 2 ^ (d + 1) = 2 ^ (2 * (d + 1)) := by rw [← pow_add]; congr 1; ring
  have h22 : 2 < 2 ^ (2 * (d + 1)) := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdZ : 2 * d + 3 < 2 ^ Z := small_lt (by omega)
  have E1 := evMov (Z := Z) (X := 2) (d := c + 1) (s := s) (by omega) (AV.imm (by omega))
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = s.setReg (c + 1) ((2 : ℕ) : ℤ) := ⟨_, rfl⟩
  have F1' : Frm c (c + 56) s s1 := by rw [hs1]; exact Frm.set (by omega) (by omega)
  obtain ⟨r1, r2, r3⟩ := redT_spec (Z := Z) (XA := XA) (pk := pk) (f := F) (a := c + 1) (T := T2) (S := P2) (N := F1)
    (c := c + 20) (K := K) (F := Fv) (A0 := 2) (Tv := 2 ^ (d + 1) * 2 ^ (d + 1)) (Sv := 2 ^ (d + 1))
    (Nv := d + 2) (E := 2 * (d + 1)) s1 hZ hXA hpk hF (by omega) hT2 hP2 hF1 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hK (hT.of_arr (by rw [F1'.2.1])) (by rw [F1'.1 pk w1]; exact g1)
    (by rw [F1'.1 F w2]; exact g2) (by rw [hs1]; rg) (by rw [F1'.1 T2 w4]; exact g4)
    (by rw [F1'.1 P2 w3]; exact g3) (by rw [F1'.1 F1 w5]; exact g5) h22
    (by rw [← hPP]; exact Nat.mul_lt_mul_of_pos_right hFv (by positivity)) (by omega) (by omega) (by omega)
    (by omega) (by omega) hKZ
  rw [redSt_pmod' hFv0 hs h22] at r1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = ((redT XA pk F (c + 1) T2 P2 F1 (c + 20)).run s1).val := ⟨_, rfl⟩
  rw [← hs2] at r1 r2
  have F2' : Frm c (c + 56) s s2 := F1'.trans (r2.mono (by omega) (by omega))
  have hp2 : pmod 2 Fv < 2 ^ d := by
    have := (pmod_spec hFv0 2).1; rwa [hs, Nat.add_sub_cancel] at this
  have E3 := evMov (Z := Z) (X := pmod 2 Fv) (d := c) (s := s2) (by omega)
    (AV.reg (r := c + 20) (by omega) r1 (by omega))
  have E4 := evMov (Z := Z) (X := 1) (d := c + 2) (s := s2.setReg c (pmod 2 Fv : ℤ)) (by omega)
    (AV.imm (by omega))
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = (s2.setReg c (pmod 2 Fv : ℤ)).setReg (c + 2) ((1 : ℕ) : ℤ) := ⟨_, rfl⟩
  have F4 : Frm c (c + 56) s s4 := by rw [hs4]; exact (F2'.set' (by omega) (by omega)).set' (by omega) (by omega)
  have hGs : ∀ t, Frm c (c + 56) s t → GPar pk F P2 T2 F1 F2 Bd K d Fv t := fun t ht =>
    GPar.frm ⟨g1, g2, g3, g4, g5, g6, g7⟩ ht w1 w2 w3 w4 w5 w6 w7
  let I : ℕ → St → Prop := fun m t => Frm c (c + 56) s t ∧ t.reg c = ((gcdLoop Fv (d / 2 - m)).1 : ℤ) ∧
    t.reg (c + 2) = ((if (gcdLoop Fv (d / 2 - m)).2 = true then 1 else 0 : ℕ) : ℤ)
  have hst : ∀ m t, m < d / 2 → I (m + 1) t →
      I m ((gBody XA pk F P2 T2 F1 F2 Bd c).run t).val ∧
        ((gBody XA pk F P2 T2 F1 F2 Bd c).run t).cost ≤ 300 * (d + 2) * uC Z := by
    intro m t hm ⟨hFr, h0, h2⟩
    obtain ⟨i, hi⟩ : ∃ i, i = d / 2 - (m + 1) := ⟨_, rfl⟩
    rw [← hi] at h0 h2
    have hx : (gcdLoop Fv i).1 < 2 ^ d := by
      have := gcdLoop_fst_lt hFv0 i; rwa [hs, Nat.add_sub_cancel] at this
    obtain ⟨b1, b2, b3, b4⟩ := gBody_spec (Z := Z) (fl := (gcdLoop Fv i).2) t hZ hXA hpk hF hP2 hT2 hF1 hF2 hBd hc
      w1 w2 w3 w4 w5 w6 w7 hK (hT.of_arr (by rw [hFr.2.1])) (hGs t hFr) hd hs hdK hKZ h0 h2 hx
    refine ⟨⟨hFr.trans b3, ?_, ?_⟩, b4⟩
    · rw [b1, show d / 2 - m = i + 1 by omega]; rfl
    · rw [b2, show d / 2 - m = i + 1 by omega]; rfl
  have hI : I (d / 2) s4 := by
    refine ⟨F4, ?_, ?_⟩
    · rw [Nat.sub_self, hs4]; rg; rfl
    · rw [Nat.sub_self, hs4]; rg; rfl
  have s4H : s4.reg H = ((d / 2 : ℕ) : ℤ) := by rw [F4.1 H w8]; exact hHv
  obtain ⟨⟨hFr, -, h2⟩, hcost⟩ := rep_spec (Z := Z) I s4 (by omega) hH s4H (small_lt (by omega)) hst hI
  have E : Ev s (gcdTestT XA pk F P2 T2 F1 F2 H Bd c) _ _ :=
    ((Ev.congr_st E1 hs1.symm).seq ((Ev.mk' hs2.symm r3).seq (E3.seq ((Ev.congr_st E4 hs4.symm).seq
      ((Ev.of hcost).seq (Ev.skip _))))))
  rw [E.1]
  refine ⟨?_, hFr, E.2.trans (cost_gcdTest d (uC Z))⟩
  rw [h2, Nat.sub_zero]
  have : gcdTest Fv = (gcdLoop Fv ((Fv.size - 1) / 2)).2 := rfl
  rw [this, hs, Nat.add_sub_cancel]

/-! ### The search of the modulus -/

/-- The test of candidate `t`. -/
def tG (d t : ℕ) : Bool := gcdTest (2 ^ d + t)

/-- Whether one of the first `i` candidates passed. -/
def gfound (d i : ℕ) : Bool := ((List.range i).find? (tG d)).isSome

/-- The candidate found among the first `i`, or `2^d`. -/
def gres (d i : ℕ) : ℕ :=
  match (List.range i).find? (tG d) with
  | some t => 2 ^ d + t
  | none => 2 ^ d

theorem find_range_succ' (p : ℕ → Bool) (i : ℕ) :
    (List.range (i + 1)).find? p = ((List.range i).find? p).or (if p i then some i else none) := by
  rw [List.range_succ, List.find?_append]
  congr 1
  by_cases h : p i <;> simp [h]

theorem gres_full (d : ℕ) : gres d (2 ^ d) = findIrr d := by
  rw [← findIrrG_eq]
  unfold gres findIrrG tG
  rfl

theorem gfound_succ (d i : ℕ) : gfound d (i + 1) = (gfound d i || tG d i) := by
  unfold gfound
  rw [find_range_succ']
  cases h : (List.range i).find? (tG d) <;> by_cases hp : tG d i <;> simp [hp]

theorem gres_succ_found {d i : ℕ} (h : gfound d i = true) : gres d (i + 1) = gres d i := by
  unfold gres
  unfold gfound at h
  rw [find_range_succ']
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  rw [ht]; rfl

theorem gres_succ_not {d i : ℕ} (h : gfound d i = false) :
    gres d (i + 1) = if tG d i then 2 ^ d + i else 2 ^ d := by
  unfold gres
  unfold gfound at h
  rw [find_range_succ']
  have h' : (List.range i).find? (tG d) = none := by simpa using h
  rw [h']
  by_cases hp : tG d i <;> simp [hp]

theorem gres_not {d i : ℕ} (h : gfound d i = false) : gres d i = 2 ^ d := by
  unfold gres
  unfold gfound at h
  have h' : (List.range i).find? (tG d) = none := by simpa using h
  rw [h']

/-- One candidate `t = c + 2`: if none was found yet, test `2^d + t` and record it if it passes. -/
def sBody (XA pk P P2 T2 F1 F2 H Bd c : ℕ) : Prog := Prog.seqs [
  .ite (.reg (c + 1)) .skip (Prog.seqs [
    .ins (.op .add (.reg (c + 3)) (.reg P) (.reg (c + 2))),
    gcdTestT XA pk (c + 3) P2 T2 F1 F2 H Bd (c + 10),
    .ite (.reg (c + 12)) (.seq (.ins (.mov (.reg c) (.reg (c + 3)))) (.ins (.mov (.reg (c + 1)) (.imm 1)))) .skip]),
  .ins (.op .add (.reg (c + 2)) (.reg (c + 2)) (.imm 1))]

/-- **The search of the modulus** (`P` holds `2^d`): `c := findIrr d`, scratch `c … c + 65`. -/
def findT (XA pk P P2 T2 F1 F2 H Bd c : ℕ) : Prog :=
  .seq (Prog.block [.mov (.reg c) (.reg P), .mov (.reg (c + 1)) (.imm 0), .mov (.reg (c + 2)) (.imm 0)])
    (.rep (.reg P) (sBody XA pk P P2 T2 F1 F2 H Bd c))

end W11aa

end IBC

end LinearQuerySynthesis
