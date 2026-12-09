import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11aa.SearchT
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11aa.EnvOdd

set_option autoImplicit false

/-! Supporting definitions and lemmas (`ifT`, `ifF`, `modulus_size'`, `modulus_ne_zero'`, `lab_val'`, `fld_val_lt'`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W11aa

open Exec Gen W1jB W1y Refined GF2 Refined.GenS.FieldC

/-! ### Field facts -/

theorem ifT {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

theorem ifF {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

theorem modulus_size' (n : ℕ) : (modulus n).size = fieldDeg n + 1 := by
  have h1 := deg_modulus n
  have h2 : (modulus n).size ≠ 0 := by intro h; rw [h] at h1; have := one_le_fieldDeg n; omega
  omega

theorem modulus_ne_zero' (n : ℕ) : modulus n ≠ 0 := by
  intro h; have := modulus_size' n; rw [h] at this; simp at this

theorem lab_val' (n j : ℕ) : (DecC.lab n j).val = (j + 1) % 2 ^ fieldDeg n := by
  show (j + 1) % 2 ^ ((modulus n).size - 1) = _
  rw [deg_modulus]

theorem fld_val_lt' {n : ℕ} (x : Fld n) : x.val < 2 ^ fieldDeg n := by
  have := x.isLt; rwa [deg_modulus] at this

theorem fld_mul_val' {n : ℕ} (a b : Fld n) : (a * b).val = pmod (pmul a.val b.val) (modulus n) := by
  rw [GF.mul_val]; exact Nat.mod_eq_of_lt (pmod_spec (modulus_ne_zero' n) _).1

theorem bz_eq {n : ℕ} (x : Fld n) (h : ℕ) : GFB.bz n x h = ((x.val / 2 ^ h % 2 : ℕ) : ℤ) := by
  unfold GFB.bz
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ h) with e | e <;> simp [e]

theorem pow_odd_succ {n : ℕ} (a : Fld n) (u : ℕ) : a ^ (2 * (u + 1) + 1) = a ^ (2 * u + 1) * (a * a) := by
  rw [show 2 * (u + 1) + 1 = 2 * u + 1 + 2 by ring, pow_add, sq]

/-- **An entry of the odd-power table.** -/
theorem envOdd_entry {n p j u h : ℕ} (hj : j < 2 ^ n) (hu : u < Prm.L n p + 1) (hh : h < fieldDeg n) :
    (D11G.envOdd n p).tz 0 ((j * (Prm.L n p + 1) + u) * fieldDeg n + h) =
      (((DecC.lab n j ^ (2 * u + 1)).val / 2 ^ h % 2 : ℕ) : ℤ) := by
  obtain ⟨d1, d2⟩ := divmod_pair (u := j * (Prm.L n p + 1) + u) hh
  obtain ⟨e1, e2⟩ := divmod_pair (u := j) hu
  have hlt : (j * (Prm.L n p + 1) + u) * fieldDeg n + h < 2 ^ n * (Prm.L n p + 1) * fieldDeg n := by
    have h1 : j * (Prm.L n p + 1) + u + 1 ≤ 2 ^ n * (Prm.L n p + 1) := by
      have : (j + 1) * (Prm.L n p + 1) ≤ 2 ^ n * (Prm.L n p + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have h2 := Nat.mul_le_mul_right (fieldDeg n) h1
    rw [Nat.add_mul, one_mul] at h2
    omega
  simp only [D11G.envOdd, hlt, and_self, ↓reduceIte, d1, d2, e1, e2]
  exact bz_eq _ _

theorem envOdd_beyond {n p i : ℕ} (hi : 2 ^ n * (Prm.L n p + 1) * fieldDeg n ≤ i) :
    (D11G.envOdd n p).tz 0 i = 0 := by
  simp only [D11G.envOdd]
  rw [ite_eq_right_iff]
  intro h
  exact absurd h.2 (by omega)

/-! ### The field product -/

/-- `c := pmod (pmul X Y) F` (`X, Y < 2^m`), scratch `c + 1 … c + 23`. -/
def mulFT (XA pk F P2 T2 F1 M x y c : ℕ) : Prog := Prog.seqs [
  pmulT XA pk x y M (c + 1),
  redT XA pk F (c + 1) T2 P2 F1 (c + 12),
  .ins (.mov (.reg c) (.reg (c + 12)))]

theorem mulFT_spec {Z XA pk F P2 T2 F1 M x y c K m Fv X Y : ℕ} (s : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z)
    (hpk : pk < 2 ^ Z) (hF : F < 2 ^ Z) (hP2 : P2 < 2 ^ Z) (hT2 : T2 < 2 ^ Z) (hF1 : F1 < 2 ^ Z)
    (hM : M < 2 ^ Z) (hx : x < 2 ^ Z) (hy : y < 2 ^ Z) (hc : c + 24 < 2 ^ Z)
    (w1 : pk < c ∨ c + 24 ≤ pk) (w2 : F < c ∨ c + 24 ≤ F) (w3 : P2 < c ∨ c + 24 ≤ P2)
    (w4 : T2 < c ∨ c + 24 ≤ T2) (w5 : F1 < c ∨ c + 24 ≤ F1) (w6 : M < c ∨ c + 24 ≤ M)
    (wy : y < c ∨ c + 24 ≤ y) (hK : 1 ≤ K) (hT : XT XA K s)
    (hpkv : s.reg pk = ((2 ^ K : ℕ) : ℤ)) (hFv : s.reg F = (Fv : ℤ)) (hP2v : s.reg P2 = ((2 ^ (m + 1) : ℕ) : ℤ))
    (hT2v : s.reg T2 = ((2 ^ (m + 1) * 2 ^ (m + 1) : ℕ) : ℤ)) (hF1v : s.reg F1 = ((m + 2 : ℕ) : ℤ))
    (hMv : s.reg M = (m : ℤ)) (hX : s.reg x = (X : ℤ)) (hY : s.reg y = (Y : ℤ)) (hXm : X < 2 ^ m)
    (hYm : Y < 2 ^ m) (hs : Fv.size = m + 1) (hmK : 2 * (m + 1) ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z) :
    ((mulFT XA pk F P2 T2 F1 M x y c).run s).val.reg c = (pmod (pmul X Y) Fv : ℤ) ∧
      Frm c (c + 24) s ((mulFT XA pk F P2 T2 F1 M x y c).run s).val ∧
      ((mulFT XA pk F P2 T2 F1 M x y c).run s).cost ≤ 120 * (m + 2) * uC Z := by
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hE2 : 2 ^ (2 * (m + 1)) ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by norm_num) hmK
  have hFv0 : Fv ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hFvl : Fv < 2 ^ (m + 1) := by rw [← hs]; exact Nat.lt_size_self Fv
  have hPP : 2 ^ (m + 1) * 2 ^ (m + 1) = 2 ^ (2 * (m + 1)) := by rw [← pow_add]; congr 1; ring
  have hmZ : 2 * m + 3 < 2 ^ Z := small_lt (by omega)
  have hd1 : 2 ^ (m + 1) ≤ 2 ^ (2 * (m + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd0 : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨p1, p2, p3⟩ := pmulT_spec (Z := Z) (XA := XA) (pk := pk) (x := x) (y := y) (B := M) (c := c + 1) (K := K)
    (X := X) (Y := Y) (Bv := m) (XB := m) s hZ hXA hpk hx hy hM (by omega) (by omega) (by omega) (by omega) hK hT
    hpkv hX hY hMv hXm hYm (by omega) hKZ
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = ((pmulT XA pk x y M (c + 1)).run s).val := ⟨_, rfl⟩
  rw [← hs1] at p1 p2
  have hpx : pmul X Y < 2 ^ (2 * (m + 1)) := by
    have := pmul_lt X Y
    have hxs : X.size ≤ m := Nat.size_le.2 hXm
    have hys : Y.size ≤ m := Nat.size_le.2 hYm
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨r1, r2, r3⟩ := redT_spec (Z := Z) (XA := XA) (pk := pk) (f := F) (a := c + 1) (T := T2) (S := P2) (N := F1)
    (c := c + 12) (K := K) (F := Fv) (A0 := pmul X Y) (Tv := 2 ^ (m + 1) * 2 ^ (m + 1)) (Sv := 2 ^ (m + 1))
    (Nv := m + 2) (E := 2 * (m + 1)) s1 hZ hXA hpk hF (by omega) hT2 hP2 hF1 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hK (hT.of_arr (by rw [p2.2.1])) (by rw [p2.1 pk (by omega)]; exact hpkv)
    (by rw [p2.1 F (by omega)]; exact hFv) p1 (by rw [p2.1 T2 (by omega)]; exact hT2v)
    (by rw [p2.1 P2 (by omega)]; exact hP2v) (by rw [p2.1 F1 (by omega)]; exact hF1v) hpx
    (by rw [← hPP]; exact Nat.mul_lt_mul_of_pos_right hFvl (by positivity)) (by omega) (by omega) (by omega)
    (by omega) (by omega) hKZ
  rw [redSt_pmod' hFv0 hs hpx] at r1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = ((redT XA pk F (c + 1) T2 P2 F1 (c + 12)).run s1).val := ⟨_, rfl⟩
  rw [← hs2] at r1 r2
  have hpm : pmod (pmul X Y) Fv < 2 ^ m := by
    have := (pmod_spec hFv0 (pmul X Y)).1; rwa [hs, Nat.add_sub_cancel] at this
  have E3 := evMov (Z := Z) (X := pmod (pmul X Y) Fv) (d := c) (s := s2) (by omega)
    (AV.reg (r := c + 12) (by omega) r1 (by omega))
  have E : Ev s (mulFT XA pk F P2 T2 F1 M x y c) _ _ :=
    (Ev.mk' hs1.symm p3).seq ((Ev.mk' hs2.symm r3).seq (E3.seq (Ev.skip _)))
  rw [E.1]
  refine ⟨by rg, ((p2.mono (by omega) (by omega)).trans (r2.mono (by omega) (by omega))).set' (le_refl c)
    (by omega), E.2.trans ?_⟩
  have e : (57 * m + 4) * uC Z + ((58 * (m + 2) + 4) * uC Z + (uC Z + 0)) = (115 * m + 125) * uC Z := by ring
  rw [e, show 120 * (m + 2) * uC Z = (120 * m + 240) * uC Z by ring]
  exact Nat.mul_le_mul_right _ (by omega)

/-! ### The table writer -/

/-- One bit: `OUT[idx] := y mod 2`, `y := y / 2`, `idx += 1` (`y` in `c + 5`, `idx` in `c + 1`). -/
def bitBody (OUT c : ℕ) : Prog := Prog.block [
  .op .mod (.reg (c + 6)) (.reg (c + 5)) (.imm 2),
  .mov (.idx OUT (c + 1)) (.reg (c + 6)),
  .op .div (.reg (c + 5)) (.reg (c + 5)) (.imm 2),
  .op .add (.reg (c + 1)) (.reg (c + 1)) (.imm 1)]

/-- One power `x = α^{2u+1}` (`c + 4`): its `m` bits, then `x := x α²` (`α²` in `c + 3`). -/
def uBody (XA pk F P2 T2 F1 M OUT c : ℕ) : Prog := Prog.seqs [
  .ins (.mov (.reg (c + 5)) (.reg (c + 4))),
  .rep (.reg M) (bitBody OUT c),
  mulFT XA pk F P2 T2 F1 M (c + 4) (c + 3) (c + 10),
  .ins (.mov (.reg (c + 4)) (.reg (c + 10)))]

/-- One label `j` (`c`): `α = (j + 1) mod 2^m`, `α²`, then its `L + 1` odd powers. -/
def jBody (XA pk F P2 T2 F1 M pw L1 OUT c : ℕ) : Prog := Prog.seqs [
  .ins (.op .add (.reg (c + 2)) (.reg c) (.imm 1)),
  .ins (.op .mod (.reg (c + 2)) (.reg (c + 2)) (.reg pw)),
  mulFT XA pk F P2 T2 F1 M (c + 2) (c + 2) (c + 10),
  .ins (.mov (.reg (c + 3)) (.reg (c + 10))),
  .ins (.mov (.reg (c + 4)) (.reg (c + 2))),
  .rep (.reg L1) (uBody XA pk F P2 T2 F1 M OUT c),
  .ins (.op .add (.reg c) (.reg c) (.imm 1))]

/-- **The odd-power table** into array `OUT`, registers `c … c + 33`. -/
def tabT (XA pk F P2 T2 F1 M pw L1 N OUT c : ℕ) : Prog :=
  .seq (Prog.block [.mov (.reg c) (.imm 0), .mov (.reg (c + 1)) (.imm 0)])
    (.rep (.reg N) (jBody XA pk F P2 T2 F1 M pw L1 OUT c))

/-- The registers of the table phase. -/
def TP (pk F P2 T2 F1 M pw L1 N K n p : ℕ) (s : St) : Prop :=
  s.reg pk = ((2 ^ K : ℕ) : ℤ) ∧ s.reg F = (modulus n : ℤ) ∧ s.reg P2 = ((2 ^ (fieldDeg n + 1) : ℕ) : ℤ) ∧
    s.reg T2 = ((2 ^ (fieldDeg n + 1) * 2 ^ (fieldDeg n + 1) : ℕ) : ℤ) ∧ s.reg F1 = ((fieldDeg n + 2 : ℕ) : ℤ) ∧
    s.reg M = (fieldDeg n : ℤ) ∧ s.reg pw = ((2 ^ fieldDeg n : ℕ) : ℤ) ∧ s.reg L1 = ((Prm.L n p + 1 : ℕ) : ℤ) ∧
    s.reg N = ((2 ^ n : ℕ) : ℤ)

/-- The first `k` cells of `OUT` hold the table, the others are zero. -/
def Good (OUT n p : ℕ) (s : St) (k : ℕ) : Prop :=
  ∀ i, s.arr OUT i = if i < k then (D11G.envOdd n p).tz 0 i else 0

/-- The frame of the table phase: registers outside `[lo, hi)`, the tape and every array but `OUT`. -/
def FrmO (OUT lo hi : ℕ) (s s' : St) : Prop :=
  (∀ j, (j < lo ∨ hi ≤ j) → s'.reg j = s.reg j) ∧ (∀ B, B ≠ OUT → s'.arr B = s.arr B) ∧ s'.out = s.out

theorem FrmO.of {OUT lo hi : ℕ} {s s' : St} (h : Frm lo hi s s') : FrmO OUT lo hi s s' :=
  ⟨h.1, fun B _ => by rw [h.2.1], h.2.2⟩

theorem FrmO.trans {OUT lo hi : ℕ} {s s1 s2 : St} (h1 : FrmO OUT lo hi s s1) (h2 : FrmO OUT lo hi s1 s2) :
    FrmO OUT lo hi s s2 :=
  ⟨fun j hj => (h2.1 j hj).trans (h1.1 j hj), fun B hB => (h2.2.1 B hB).trans (h1.2.1 B hB), h2.2.2.trans h1.2.2⟩

theorem FrmO.mono {OUT lo hi lo' hi' : ℕ} {s s' : St} (h : FrmO OUT lo hi s s') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    FrmO OUT lo' hi' s s' := ⟨fun j hj => h.1 j (by omega), h.2.1, h.2.2⟩

theorem FrmO.refl (OUT lo hi : ℕ) (s : St) : FrmO OUT lo hi s s := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem TP.frm {pk F P2 T2 F1 M pw L1 N K n p lo hi : ℕ} {s s' : St} {OUT : ℕ}
    (h : TP pk F P2 T2 F1 M pw L1 N K n p s) (hf : FrmO OUT lo hi s s') (h1 : pk < lo ∨ hi ≤ pk)
    (h2 : F < lo ∨ hi ≤ F) (h3 : P2 < lo ∨ hi ≤ P2) (h4 : T2 < lo ∨ hi ≤ T2) (h5 : F1 < lo ∨ hi ≤ F1)
    (h6 : M < lo ∨ hi ≤ M) (h7 : pw < lo ∨ hi ≤ pw) (h8 : L1 < lo ∨ hi ≤ L1) (h9 : N < lo ∨ hi ≤ N) :
    TP pk F P2 T2 F1 M pw L1 N K n p s' := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h
  exact ⟨by rw [hf.1 _ h1]; exact g1, by rw [hf.1 _ h2]; exact g2, by rw [hf.1 _ h3]; exact g3,
    by rw [hf.1 _ h4]; exact g4, by rw [hf.1 _ h5]; exact g5, by rw [hf.1 _ h6]; exact g6,
    by rw [hf.1 _ h7]; exact g7, by rw [hf.1 _ h8]; exact g8, by rw [hf.1 _ h9]; exact g9⟩

theorem bitBody_spec {Z OUT c y k : ℕ} (t : St) (hZ : 2 ≤ Z) (hOUT : OUT < 2 ^ Z) (hc : c + 7 < 2 ^ Z)
    (h5 : t.reg (c + 5) = (y : ℤ)) (h1 : t.reg (c + 1) = (k : ℤ)) (hy : y < 2 ^ Z) (hk : k + 1 < 2 ^ Z) :
    let t' := ((bitBody OUT c).run t).val
    t'.reg (c + 5) = ((y / 2 : ℕ) : ℤ) ∧ t'.reg (c + 1) = ((k + 1 : ℕ) : ℤ) ∧
      (∀ r, r ≠ c + 1 → r ≠ c + 5 → r ≠ c + 6 → t'.reg r = t.reg r) ∧
      (∀ i, t'.arr OUT i = if i = k then ((y % 2 : ℕ) : ℤ) else t.arr OUT i) ∧
      (∀ B, B ≠ OUT → t'.arr B = t.arr B) ∧ t'.out = t.out ∧ ((bitBody OUT c).run t).cost ≤ 4 * uC Z := by
  intro t'
  have h2Z := two_lt_two_pow hZ
  have h1Z : 1 < 2 ^ Z := by omega
  have E : Ev t (bitBody OUT c) _ _ :=
    (evMod (Z := Z) (X := y) (Y := 2) (by omega) (AV.reg (by omega) h5 hy) (AV.imm h2Z)).blk_cons <|
    (evWr (Z := Z) (X := y % 2) (i := k) hOUT (by omega) (by rg; exact h1) (by omega)
      (AV.reg (by omega) (by rg) (by omega))).blk_cons <|
    (evDiv (Z := Z) (X := y) (Y := 2) (by omega) (AV.reg (by omega) (by rg; exact h5) hy) (AV.imm h2Z)).blk_cons <|
    (evAdd (Z := Z) (X := k) (Y := 1) (by omega) (AV.reg (by omega) (by rg; exact h1) (by omega)) (AV.imm h1Z)
      hk).blk_cons <|
    Ev.blk_nil _
  rw [show t' = _ from E.1]
  refine ⟨by rg, by rg, fun r h1' h5' h6' => by rg, fun i => ?_, fun B hB => ?_, rfl, E.2.trans (by omega)⟩
  · ar; rw [arr_setArr_same]; ar
  · ar; rw [arr_setArr_ne _ _ _ hB]; ar

theorem uBody_spec {Z XA pk F P2 T2 F1 M pw L1 N OUT c K n p j u : ℕ} (t : St) (hZ : 2 ≤ Z)
    (hXA : XA < 2 ^ Z) (hOUT : OUT < 2 ^ Z) (hXO : XA ≠ OUT) (hpk : pk < 2 ^ Z) (hF : F < 2 ^ Z) (hP2 : P2 < 2 ^ Z)
    (hT2 : T2 < 2 ^ Z) (hF1 : F1 < 2 ^ Z) (hM : M < 2 ^ Z) (hc : c + 34 < 2 ^ Z)
    (w1 : pk < c ∨ c + 34 ≤ pk) (w2 : F < c ∨ c + 34 ≤ F) (w3 : P2 < c ∨ c + 34 ≤ P2)
    (w4 : T2 < c ∨ c + 34 ≤ T2) (w5 : F1 < c ∨ c + 34 ≤ F1) (w6 : M < c ∨ c + 34 ≤ M) (hK : 1 ≤ K)
    (hT : XT XA K t) (hP : TP pk F P2 T2 F1 M pw L1 N K n p t) (hmK : 2 * (fieldDeg n + 1) ≤ 4 * K)
    (hKZ : 4 * K + 1 ≤ Z) (hidxZ : 2 ^ n * (Prm.L n p + 1) * fieldDeg n < 2 ^ Z) (hj : j < 2 ^ n)
    (hu : u < Prm.L n p + 1) (h4 : t.reg (c + 4) = ((DecC.lab n j ^ (2 * u + 1)).val : ℤ))
    (h3 : t.reg (c + 3) = ((DecC.lab n j * DecC.lab n j).val : ℤ))
    (h1 : t.reg (c + 1) = (((j * (Prm.L n p + 1) + u) * fieldDeg n : ℕ) : ℤ))
    (hG : Good OUT n p t ((j * (Prm.L n p + 1) + u) * fieldDeg n)) :
    let t' := ((uBody XA pk F P2 T2 F1 M OUT c).run t).val
    t'.reg (c + 4) = ((DecC.lab n j ^ (2 * (u + 1) + 1)).val : ℤ) ∧
      t'.reg (c + 1) = (((j * (Prm.L n p + 1) + (u + 1)) * fieldDeg n : ℕ) : ℤ) ∧
      Good OUT n p t' ((j * (Prm.L n p + 1) + (u + 1)) * fieldDeg n) ∧ FrmO OUT (c + 1) (c + 34) t t' ∧
      t'.reg (c + 2) = t.reg (c + 2) ∧ t'.reg (c + 3) = t.reg (c + 3) ∧
      ((uBody XA pk F P2 T2 F1 M OUT c).run t).cost ≤ 130 * (fieldDeg n + 2) * uC Z := by
  intro t'
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hP
  obtain ⟨m, hm⟩ : ∃ m, m = fieldDeg n := ⟨_, rfl⟩
  obtain ⟨Lp, hLp⟩ : ∃ Lp, Lp = Prm.L n p + 1 := ⟨_, rfl⟩
  rw [← hm] at hmK hidxZ g3 g4 g5 g6 g7 ⊢
  rw [← hm] at h1 hG
  rw [← hLp] at h1 hG ⊢
  rw [← hLp] at hu hidxZ
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmZ : 2 ^ m < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨xv, hxv⟩ : ∃ xv, xv = (DecC.lab n j ^ (2 * u + 1)).val := ⟨_, rfl⟩
  have hxvm : xv < 2 ^ m := by rw [hxv, hm]; exact fld_val_lt' _
  rw [← hxv] at h4
  obtain ⟨base, hbase⟩ : ∃ base, base = (j * Lp + u) * m := ⟨_, rfl⟩
  rw [← hbase] at h1 hG
  have hb1 : base + m ≤ 2 ^ n * Lp * m := by
    have e1 : j * Lp + u + 1 ≤ 2 ^ n * Lp := by
      have : (j + 1) * Lp ≤ 2 ^ n * Lp := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have e2 := Nat.mul_le_mul_right m e1
    rw [Nat.add_mul, one_mul] at e2
    rw [hbase]; exact e2
  -- 1. y := x
  have E1 := evMov (Z := Z) (X := xv) (d := c + 5) (s := t) (by omega) (AV.reg (r := c + 4) (by omega) h4 (by omega))
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = t.setReg (c + 5) (xv : ℤ) := ⟨_, rfl⟩
  have t1M : t1.reg M = (m : ℤ) := by rw [ht1, reg_set_ne (by omega)]; exact g6
  -- 2. the bits
  let I : ℕ → St → Prop := fun k s' => (∀ r, r ≠ c + 1 → r ≠ c + 5 → r ≠ c + 6 → s'.reg r = t1.reg r) ∧
    s'.reg (c + 5) = ((xv / 2 ^ (m - k) : ℕ) : ℤ) ∧ s'.reg (c + 1) = ((base + (m - k) : ℕ) : ℤ) ∧
    Good OUT n p s' (base + (m - k)) ∧ (∀ B, B ≠ OUT → s'.arr B = t1.arr B) ∧ s'.out = t1.out
  have hst : ∀ k s', k < m → I (k + 1) s' → I k ((bitBody OUT c).run s').val ∧
      ((bitBody OUT c).run s').cost ≤ 4 * uC Z := by
    intro k s' hk ⟨hr, h5, h1', hG', ha, ho⟩
    obtain ⟨h, hh⟩ : ∃ h, h = m - (k + 1) := ⟨_, rfl⟩
    rw [← hh] at h5 h1' hG'
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := bitBody_spec (Z := Z) (OUT := OUT) (c := c) (y := xv / 2 ^ h)
      (k := base + h) s' hZ hOUT (by omega) h5 h1' (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) (by omega)
    have e : m - k = h + 1 := by omega
    refine ⟨⟨fun r a b d => (b3 r a b d).trans (hr r a b d), ?_, ?_, fun i => ?_, fun B hB => (b5 B hB).trans (ha B hB),
      b6.trans ho⟩, b7⟩
    · rw [b1, e, pow_succ, Nat.div_div_eq_div_mul]
    · rw [b2, e]; rfl
    · rw [b4 i, e]
      by_cases hi : i = base + h
      · subst hi
        rw [ifT rfl, ifT (by omega), hbase, hxv, hm, hLp,
          envOdd_entry (by omega) (by rw [← hLp]; exact hu) (by rw [← hm]; omega)]
      · rw [ifF hi, hG' i]
        by_cases hlt : i < base + h
        · rw [ifT hlt, ifT (by omega)]
        · rw [ifF hlt, ifF (by omega)]
  have hI : I m t1 := by
    refine ⟨fun r _ _ _ => rfl, ?_, ?_, ?_, fun B _ => rfl, rfl⟩
    · rw [Nat.sub_self, pow_zero, Nat.div_one, ht1]; rg
    · rw [Nat.sub_self, Nat.add_zero, ht1]; rg; exact h1
    · intro i; rw [Nat.sub_self, Nat.add_zero, ht1]; ar; exact hG i
  obtain ⟨⟨hr2, -, h21, hG2, ha2, ho2⟩, hc2⟩ := rep_spec (Z := Z) I t1 (by omega) hM t1M (by omega) hst hI
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = ((Prog.rep (.reg M) (bitBody OUT c)).run t1).val := ⟨_, rfl⟩
  rw [← ht2] at hr2 h21 hG2 ha2 ho2
  rw [Nat.sub_zero] at h21 hG2
  have t2r : ∀ r, (r < c + 1 ∨ c + 2 ≤ r) → r ≠ c + 5 → r ≠ c + 6 → t2.reg r = t.reg r := by
    intro r h a b
    rw [hr2 r (by omega) a b, ht1, reg_set_ne a]
  -- 3. the next power
  have hy : (DecC.lab n j * DecC.lab n j).val < 2 ^ m := by rw [hm]; exact fld_val_lt' _
  obtain ⟨q1, q2, q3⟩ := mulFT_spec (Z := Z) (XA := XA) (pk := pk) (F := F) (P2 := P2) (T2 := T2) (F1 := F1)
    (M := M) (x := c + 4) (y := c + 3) (c := c + 10) (K := K) (m := m) (Fv := modulus n) (X := xv)
    (Y := (DecC.lab n j * DecC.lab n j).val) t2 hZ hXA hpk hF hP2 hT2 hF1 hM (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hK
    (hT.of_arr (by rw [ha2 XA hXO, ht1]; rfl)) (by rw [t2r pk (by omega) (by omega) (by omega)]; exact g1)
    (by rw [t2r F (by omega) (by omega) (by omega)]; exact g2) (by rw [t2r P2 (by omega) (by omega) (by omega)]; exact g3)
    (by rw [t2r T2 (by omega) (by omega) (by omega)]; exact g4) (by rw [t2r F1 (by omega) (by omega) (by omega)]; exact g5)
    (by rw [t2r M (by omega) (by omega) (by omega)]; exact g6) (by rw [t2r (c + 4) (by omega) (by omega) (by omega)]; exact h4)
    (by rw [t2r (c + 3) (by omega) (by omega) (by omega)]; exact h3) hxvm hy
    (by rw [hm]; exact modulus_size' n) hmK hKZ
  obtain ⟨t3, ht3⟩ : ∃ t3, t3 = ((mulFT XA pk F P2 T2 F1 M (c + 4) (c + 3) (c + 10)).run t2).val := ⟨_, rfl⟩
  rw [← ht3] at q1 q2
  have hnext : pmod (pmul xv (DecC.lab n j * DecC.lab n j).val) (modulus n) =
      (DecC.lab n j ^ (2 * (u + 1) + 1)).val := by
    rw [pow_odd_succ, fld_mul_val' (DecC.lab n j ^ (2 * u + 1)) (DecC.lab n j * DecC.lab n j), hxv]
  rw [hnext] at q1
  have hnv : (DecC.lab n j ^ (2 * (u + 1) + 1)).val < 2 ^ m := by rw [hm]; exact fld_val_lt' _
  have E4 := evMov (Z := Z) (X := (DecC.lab n j ^ (2 * (u + 1) + 1)).val) (d := c + 4) (s := t3) (by omega)
    (AV.reg (r := c + 10) (by omega) q1 (by omega))
  have E : Ev t (uBody XA pk F P2 T2 F1 M OUT c) _ _ :=
    (Ev.congr_st E1 ht1.symm).seq ((Ev.mk' ht2.symm hc2).seq ((Ev.mk' ht3.symm q3).seq (E4.seq (Ev.skip _))))
  rw [show t' = _ from E.1]
  refine ⟨by rg, ?_, ?_, ⟨fun r hr => ?_, fun B hB => ?_, ?_⟩, ?_, ?_, E.2.trans ?_⟩
  · rg; rw [q2.1 (c + 1) (by omega), h21, hbase]; congr 1; ring
  · intro i; ar; rw [q2.2.1, hG2 i, show base + m = (j * Lp + (u + 1)) * m by rw [hbase]; ring]
  · rg; rw [q2.1 r (by omega), t2r r (by omega) (by omega) (by omega)]
  · ar; rw [q2.2.1, ha2 B hB, ht1]; rfl
  · rw [out_set, q2.2.2, ho2, ht1, out_set]
  · rg; rw [q2.1 (c + 2) (by omega), t2r (c + 2) (by omega) (by omega) (by omega)]
  · rg; rw [q2.1 (c + 3) (by omega), t2r (c + 3) (by omega) (by omega) (by omega)]
  · refine le_trans (le_of_eq (by ring : _ = (125 * m + 243) * uC Z)) ?_
    rw [show 130 * (m + 2) * uC Z = (130 * m + 260) * uC Z by ring]
    exact Nat.mul_le_mul_right _ (by omega)

theorem cost_jBody_eq (m Lp u : ℕ) :
    u + (u + (120 * (m + 2) * u + (u + (u + ((u + Lp * (u + 130 * (m + 2) * u)) + (u + 0)))))) =
      (120 * (m + 2) + 6 + Lp * (1 + 130 * (m + 2))) * u := by ring

theorem cost_jBody_le (m Lp u : ℕ) :
    (120 * (m + 2) + 6 + Lp * (1 + 130 * (m + 2))) * u ≤ 131 * (m + 2) * (Lp + 1) * u := by
  apply Nat.mul_le_mul_right
  have h1 : Lp ≤ (m + 2) * Lp := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : Lp * (1 + 130 * (m + 2)) = Lp + 130 * (m + 2) * Lp := by ring
  have h3 : 131 * (m + 2) * (Lp + 1) = (m + 2) * Lp + 130 * (m + 2) * Lp + 131 * (m + 2) := by ring
  rw [h2, h3]
  omega

theorem jBody_spec {Z XA pk F P2 T2 F1 M pw L1 N OUT c K n p j : ℕ} (t : St) (hZ : 2 ≤ Z)
    (hXA : XA < 2 ^ Z) (hOUT : OUT < 2 ^ Z) (hXO : XA ≠ OUT) (hpk : pk < 2 ^ Z) (hF : F < 2 ^ Z)
    (hP2 : P2 < 2 ^ Z) (hT2 : T2 < 2 ^ Z) (hF1 : F1 < 2 ^ Z) (hM : M < 2 ^ Z) (hpw : pw < 2 ^ Z)
    (hL1 : L1 < 2 ^ Z) (hc : c + 34 < 2 ^ Z)
    (w1 : pk < c ∨ c + 34 ≤ pk) (w2 : F < c ∨ c + 34 ≤ F) (w3 : P2 < c ∨ c + 34 ≤ P2)
    (w4 : T2 < c ∨ c + 34 ≤ T2) (w5 : F1 < c ∨ c + 34 ≤ F1) (w6 : M < c ∨ c + 34 ≤ M)
    (w7 : pw < c ∨ c + 34 ≤ pw) (w8 : L1 < c ∨ c + 34 ≤ L1) (w9 : N < c ∨ c + 34 ≤ N) (hK : 1 ≤ K)
    (hT : XT XA K t) (hP : TP pk F P2 T2 F1 M pw L1 N K n p t) (hmK : 2 * (fieldDeg n + 1) ≤ 4 * K)
    (hKZ : 4 * K + 1 ≤ Z) (hidxZ : 2 ^ n * (Prm.L n p + 1) * fieldDeg n < 2 ^ Z) (hj : j < 2 ^ n)
    (h0 : t.reg c = (j : ℤ)) (h1 : t.reg (c + 1) = ((j * (Prm.L n p + 1) * fieldDeg n : ℕ) : ℤ))
    (hG : Good OUT n p t (j * (Prm.L n p + 1) * fieldDeg n)) :
    let t' := ((jBody XA pk F P2 T2 F1 M pw L1 OUT c).run t).val
    t'.reg c = ((j + 1 : ℕ) : ℤ) ∧ t'.reg (c + 1) = (((j + 1) * (Prm.L n p + 1) * fieldDeg n : ℕ) : ℤ) ∧
      Good OUT n p t' ((j + 1) * (Prm.L n p + 1) * fieldDeg n) ∧ FrmO OUT c (c + 34) t t' ∧
      ((jBody XA pk F P2 T2 F1 M pw L1 OUT c).run t).cost ≤
        131 * (fieldDeg n + 2) * (Prm.L n p + 1 + 1) * uC Z := by
  intro t'
  have hP' := hP
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hP'
  obtain ⟨m, hm⟩ : ∃ m, m = fieldDeg n := ⟨_, rfl⟩
  obtain ⟨Lp, hLp⟩ : ∃ Lp, Lp = Prm.L n p + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; exact one_le_fieldDeg n
  have hLp1 : 1 ≤ Lp := by omega
  rw [← hm] at hmK hidxZ g3 g4 g5 g6 g7 ⊢
  rw [← hm] at h1 hG
  rw [← hLp] at h1 hG ⊢
  rw [← hLp] at hidxZ g8
  have h4K : 2 ^ (4 * K) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmZ : 2 ^ m < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hnL : 2 ^ n ≤ 2 ^ n * Lp * m := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ n) hLp1) hm1; simpa using this
  have hjZ : j + 1 < 2 ^ Z := by omega
  -- 1., 2. the label
  have E1 := evAdd (Z := Z) (X := j) (Y := 1) (d := c + 2) (s := t) (by omega) (AV.reg (r := c) (by omega) h0 (by omega))
    (AV.imm (by omega)) hjZ
  have E2 := evMod (Z := Z) (X := j + 1) (Y := 2 ^ m) (d := c + 2) (s := t.setReg (c + 2) ((j + 1 : ℕ) : ℤ))
    (by omega) (AV.reg (r := c + 2) (by omega) (by rg) hjZ) (AV.reg (r := pw) hpw (by rg; exact g7) hmZ)
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = (t.setReg (c + 2) ((j + 1 : ℕ) : ℤ)).setReg (c + 2) (((j + 1) % 2 ^ m : ℕ) : ℤ) :=
    ⟨_, rfl⟩
  have hav : (j + 1) % 2 ^ m = (DecC.lab n j).val := by rw [hm]; exact (lab_val' n j).symm
  have F2 : FrmO OUT c (c + 34) t t2 := by
    rw [ht2]; exact FrmO.of ((Frm.set (by omega) (by omega)).set' (by omega) (by omega))
  have t2r : ∀ r, r ≠ c + 2 → t2.reg r = t.reg r := fun r hr => by rw [ht2]; rg
  have t22 : t2.reg (c + 2) = ((DecC.lab n j).val : ℤ) := by rw [ht2]; rg; rw [hav]
  have hav' : (DecC.lab n j).val < 2 ^ m := by rw [hm]; exact fld_val_lt' _
  -- 3. the square
  obtain ⟨q1, q2, q3⟩ := mulFT_spec (Z := Z) (XA := XA) (pk := pk) (F := F) (P2 := P2) (T2 := T2) (F1 := F1)
    (M := M) (x := c + 2) (y := c + 2) (c := c + 10) (K := K) (m := m) (Fv := modulus n) (X := (DecC.lab n j).val)
    (Y := (DecC.lab n j).val) t2 hZ hXA hpk hF hP2 hT2 hF1 hM (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hK
    (hT.of_arr (by rw [F2.2.1 XA hXO])) (by rw [t2r pk (by omega)]; exact g1) (by rw [t2r F (by omega)]; exact g2)
    (by rw [t2r P2 (by omega)]; exact g3) (by rw [t2r T2 (by omega)]; exact g4) (by rw [t2r F1 (by omega)]; exact g5)
    (by rw [t2r M (by omega)]; exact g6) t22 t22 hav' hav' (by rw [hm]; exact modulus_size' n) hmK hKZ
  obtain ⟨t3, ht3⟩ : ∃ t3, t3 = ((mulFT XA pk F P2 T2 F1 M (c + 2) (c + 2) (c + 10)).run t2).val := ⟨_, rfl⟩
  rw [← ht3] at q1 q2
  rw [← fld_mul_val'] at q1
  have hsq : (DecC.lab n j * DecC.lab n j).val < 2 ^ m := by rw [hm]; exact fld_val_lt' _
  -- 4., 5. `α²` and `x := α`
  have E4 := evMov (Z := Z) (X := (DecC.lab n j * DecC.lab n j).val) (d := c + 3) (s := t3) (by omega)
    (AV.reg (r := c + 10) (by omega) q1 (by omega))
  have t32 : t3.reg (c + 2) = ((DecC.lab n j).val : ℤ) := by rw [q2.1 (c + 2) (by omega)]; exact t22
  have E5 := evMov (Z := Z) (X := (DecC.lab n j).val) (d := c + 4)
    (s := t3.setReg (c + 3) ((DecC.lab n j * DecC.lab n j).val : ℤ)) (by omega)
    (AV.reg (r := c + 2) (by omega) (by rg; exact t32) (by omega))
  obtain ⟨t5, ht5⟩ : ∃ t5, t5 = (t3.setReg (c + 3) ((DecC.lab n j * DecC.lab n j).val : ℤ)).setReg (c + 4)
      ((DecC.lab n j).val : ℤ) := ⟨_, rfl⟩
  have F5 : FrmO OUT c (c + 34) t t5 := by
    rw [ht5]
    exact (F2.trans (FrmO.of (q2.mono (by omega) (by omega)))).trans
      (FrmO.of ((Frm.set (by omega) (by omega)).set' (by omega) (by omega)))
  have t5r : ∀ r, (r < c + 2 ∨ c + 34 ≤ r) → t5.reg r = t.reg r := fun r hr => by
    rw [ht5]; rg; rw [q2.1 r (by omega), t2r r (by omega)]
  have t5a : ∀ B, t5.arr B = t.arr B := fun B => by rw [ht5]; ar; rw [q2.2.1, ht2]; rfl
  -- 6. the odd powers
  let I : ℕ → St → Prop := fun k s' =>
    s'.reg (c + 4) = ((DecC.lab n j ^ (2 * (Lp - k) + 1)).val : ℤ) ∧
    s'.reg (c + 1) = (((j * Lp + (Lp - k)) * m : ℕ) : ℤ) ∧ Good OUT n p s' ((j * Lp + (Lp - k)) * m) ∧
    FrmO OUT (c + 1) (c + 34) t5 s' ∧ s'.reg (c + 2) = t5.reg (c + 2) ∧ s'.reg (c + 3) = t5.reg (c + 3)
  have hst : ∀ k s', k < Lp → I (k + 1) s' → I k ((uBody XA pk F P2 T2 F1 M OUT c).run s').val ∧
      ((uBody XA pk F P2 T2 F1 M OUT c).run s').cost ≤ 130 * (m + 2) * uC Z := by
    intro k s' hk ⟨i4, i1, iG, iF, i2, i3⟩
    obtain ⟨u, hu⟩ : ∃ u, u = Lp - (k + 1) := ⟨_, rfl⟩
    rw [← hu] at i4 i1 iG
    have hFs : FrmO OUT c (c + 34) t s' := F5.trans (iF.mono (by omega) (by omega))
    have hTP : TP pk F P2 T2 F1 M pw L1 N K n p s' := TP.frm hP hFs w1 w2 w3 w4 w5 w6 w7 w8 w9
    obtain ⟨b4, b1, bG, bF, b2, b3, bc⟩ := uBody_spec (Z := Z) (j := j) (u := u) s' hZ hXA hOUT hXO hpk hF hP2 hT2
      hF1 hM hc w1 w2 w3 w4 w5 w6 hK (hT.of_arr (by rw [hFs.2.1 XA hXO])) hTP (by rw [← hm]; exact hmK) hKZ
      (by rw [← hm, ← hLp]; exact hidxZ) hj (by rw [← hLp]; omega) i4
      (by rw [i3, ht5]; rg) (by rw [← hm, ← hLp]; exact i1) (by rw [← hm, ← hLp]; exact iG)
    rw [← hm, ← hLp] at b1 bG
    rw [← hm] at bc
    have e : Lp - k = u + 1 := by omega
    refine ⟨⟨by rw [e]; exact b4, by rw [e]; exact b1, by rw [e]; exact bG, iF.trans bF, by rw [b2, i2],
      by rw [b3, i3]⟩, bc⟩
  have hI : I Lp t5 := by
    refine ⟨?_, ?_, ?_, FrmO.refl _ _ _ _, rfl, rfl⟩
    · rw [Nat.sub_self, ht5]; rg; simp
    · rw [Nat.sub_self, t5r (c + 1) (by omega), h1]; congr 1
    · intro i; rw [Nat.sub_self, t5a, show (j * Lp + 0) * m = j * Lp * m by ring]; exact hG i
  have t5L : t5.reg L1 = ((Lp : ℕ) : ℤ) := by rw [t5r L1 (by omega)]; exact g8
  have hLpZ : Lp < 2 ^ Z := by
    have h1' := Nat.mul_le_mul (Nat.le_mul_of_pos_left Lp (Nat.two_pow_pos n)) hm1
    rw [Nat.mul_one] at h1'
    omega
  obtain ⟨⟨-, i1, iG, iF, -, -⟩, hc6⟩ := rep_spec (Z := Z) I t5 (by omega) hL1 t5L hLpZ hst hI
  obtain ⟨t6, ht6⟩ : ∃ t6, t6 = ((Prog.rep (.reg L1) (uBody XA pk F P2 T2 F1 M OUT c)).run t5).val := ⟨_, rfl⟩
  rw [← ht6] at i1 iG iF
  rw [Nat.sub_zero] at i1 iG
  have t6c : t6.reg c = (j : ℤ) := by rw [iF.1 c (by omega), t5r c (by omega)]; exact h0
  -- 7. the next label
  have E7 := evAdd (Z := Z) (X := j) (Y := 1) (d := c) (s := t6) (by omega) (AV.reg (r := c) (by omega) t6c (by omega))
    (AV.imm (by omega)) hjZ
  have E : Ev t (jBody XA pk F P2 T2 F1 M pw L1 OUT c) _ _ :=
    E1.seq ((Ev.congr_st E2 ht2.symm).seq ((Ev.mk' ht3.symm q3).seq (E4.seq ((Ev.congr_st E5 ht5.symm).seq
      ((Ev.mk' ht6.symm hc6).seq (E7.seq (Ev.skip _)))))))
  rw [show t' = _ from E.1]
  have eidx : (j * Lp + Lp) * m = (j + 1) * Lp * m := by ring
  refine ⟨by rg, ?_, ?_, ?_, E.2.trans ?_⟩
  · rg; rw [i1, eidx]
  · intro i; ar; rw [← eidx]; exact iG i
  · exact (F5.trans (iF.mono (by omega) (by omega))).trans (FrmO.of (Frm.set (le_refl c) (by omega)))
  · exact le_trans (le_of_eq (cost_jBody_eq m Lp (uC Z))) (cost_jBody_le m Lp (uC Z))

/-- **The table writer meets its specification**: array `OUT` holds `envOdd`'s table `0`. -/
theorem tabT_spec {Z XA pk F P2 T2 F1 M pw L1 N OUT c K n p : ℕ} (s : St) (hZ : 2 ≤ Z)
    (hXA : XA < 2 ^ Z) (hOUT : OUT < 2 ^ Z) (hXO : XA ≠ OUT) (hpk : pk < 2 ^ Z) (hF : F < 2 ^ Z)
    (hP2 : P2 < 2 ^ Z) (hT2 : T2 < 2 ^ Z) (hF1 : F1 < 2 ^ Z) (hM : M < 2 ^ Z) (hpw : pw < 2 ^ Z)
    (hL1 : L1 < 2 ^ Z) (hN : N < 2 ^ Z) (hc : c + 34 < 2 ^ Z)
    (w1 : pk < c ∨ c + 34 ≤ pk) (w2 : F < c ∨ c + 34 ≤ F) (w3 : P2 < c ∨ c + 34 ≤ P2)
    (w4 : T2 < c ∨ c + 34 ≤ T2) (w5 : F1 < c ∨ c + 34 ≤ F1) (w6 : M < c ∨ c + 34 ≤ M)
    (w7 : pw < c ∨ c + 34 ≤ pw) (w8 : L1 < c ∨ c + 34 ≤ L1) (w9 : N < c ∨ c + 34 ≤ N) (hK : 1 ≤ K)
    (hT : XT XA K s) (hP : TP pk F P2 T2 F1 M pw L1 N K n p s) (hmK : 2 * (fieldDeg n + 1) ≤ 4 * K)
    (hKZ : 4 * K + 1 ≤ Z) (hidxZ : 2 ^ n * (Prm.L n p + 1) * fieldDeg n < 2 ^ Z) (h0 : ∀ i, s.arr OUT i = 0) :
    (∀ i, ((tabT XA pk F P2 T2 F1 M pw L1 N OUT c).run s).val.arr OUT i = (D11G.envOdd n p).tz 0 i) ∧
      FrmO OUT c (c + 34) s ((tabT XA pk F P2 T2 F1 M pw L1 N OUT c).run s).val ∧
      ((tabT XA pk F P2 T2 F1 M pw L1 N OUT c).run s).cost ≤
        (2 ^ n * (132 * (fieldDeg n + 2) * (Prm.L n p + 1 + 1)) + 3) * uC Z := by
  have hm1 := one_le_fieldDeg n
  have hnL : 2 ^ n ≤ 2 ^ n * (Prm.L n p + 1) * fieldDeg n := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ n) (show 1 ≤ Prm.L n p + 1 by omega)) hm1; simpa using this
  have E1 : Ev s (Prog.block [.mov (.reg c) (.imm 0), .mov (.reg (c + 1)) (.imm 0)]) _ _ :=
    (evMov (Z := Z) (X := 0) (by omega) (AV.imm (by positivity))).blk_cons <|
    (evMov (Z := Z) (X := 0) (by omega) (AV.imm (by positivity))).blk_cons <|
    Ev.blk_nil _
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = ((Prog.block [.mov (.reg c) (.imm 0), .mov (.reg (c + 1)) (.imm 0)]).run s).val :=
    ⟨_, rfl⟩
  have F1' : FrmO OUT c (c + 34) s s1 := by rw [hs1, E1.1]; exact ⟨fun r hr => by rg, fun _ _ => rfl, rfl⟩
  let I : ℕ → St → Prop := fun k s' => s'.reg c = ((2 ^ n - k : ℕ) : ℤ) ∧
    s'.reg (c + 1) = (((2 ^ n - k) * (Prm.L n p + 1) * fieldDeg n : ℕ) : ℤ) ∧
    Good OUT n p s' ((2 ^ n - k) * (Prm.L n p + 1) * fieldDeg n) ∧ FrmO OUT c (c + 34) s s'
  have hst : ∀ k s', k < 2 ^ n → I (k + 1) s' →
      I k ((jBody XA pk F P2 T2 F1 M pw L1 OUT c).run s').val ∧
        ((jBody XA pk F P2 T2 F1 M pw L1 OUT c).run s').cost ≤
          131 * (fieldDeg n + 2) * (Prm.L n p + 1 + 1) * uC Z := by
    intro k s' hk ⟨i0, i1, iG, iF⟩
    obtain ⟨j, hj⟩ : ∃ j, j = 2 ^ n - (k + 1) := ⟨_, rfl⟩
    rw [← hj] at i0 i1 iG
    obtain ⟨b0, b1, bG, bF, bc⟩ := jBody_spec (Z := Z) (j := j) s' hZ hXA hOUT hXO hpk hF hP2 hT2 hF1 hM hpw hL1
      hc w1 w2 w3 w4 w5 w6 w7 w8 w9 hK (hT.of_arr (by rw [iF.2.1 XA hXO])) (TP.frm hP iF w1 w2 w3 w4 w5 w6 w7 w8 w9)
      hmK hKZ hidxZ (by omega) i0 i1 iG
    have e : 2 ^ n - k = j + 1 := by omega
    exact ⟨⟨by rw [e]; exact b0, by rw [e]; exact b1, by rw [e]; exact bG, iF.trans bF⟩, bc⟩
  have hI : I (2 ^ n) s1 := by
    refine ⟨?_, ?_, ?_, F1'⟩
    · rw [Nat.sub_self, hs1, E1.1]; rg
    · rw [Nat.sub_self, zero_mul, zero_mul, hs1, E1.1]; rg
    · intro i; rw [Nat.sub_self, zero_mul, zero_mul, hs1, E1.1]; ar; rw [h0 i]; simp
  have s1N : s1.reg N = ((2 ^ n : ℕ) : ℤ) := by rw [F1'.1 N w9]; exact hP.2.2.2.2.2.2.2.2
  obtain ⟨⟨-, -, iG, iF⟩, hcost⟩ := rep_spec (Z := Z) I s1 (by omega) hN s1N (by omega) hst hI
  have E : Ev s (tabT XA pk F P2 T2 F1 M pw L1 N OUT c) _ _ := Ev.seq (s1 := s1) ⟨hs1.symm, E1.2⟩ (Ev.of hcost)
  rw [E.1]
  refine ⟨fun i => ?_, iF, E.2.trans ?_⟩
  · rw [Nat.sub_zero] at iG
    rw [iG i]
    split_ifs with hi
    · rfl
    · exact (envOdd_beyond (by omega)).symm
  · refine le_trans (le_of_eq (by ring : _ = (3 + 2 ^ n * (1 + 131 * (fieldDeg n + 2) * (Prm.L n p + 1 + 1))) * uC Z)) ?_
    apply Nat.mul_le_mul_right
    have : 1 + 131 * (fieldDeg n + 2) * (Prm.L n p + 1 + 1) ≤ 132 * (fieldDeg n + 2) * (Prm.L n p + 1 + 1) := by
      nlinarith
    have := Nat.mul_le_mul_left (2 ^ n) this
    omega

end W11aa

end IBC

end LinearQuerySynthesis
