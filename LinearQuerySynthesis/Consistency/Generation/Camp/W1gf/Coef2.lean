import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Isqrt
import LinearQuerySynthesis.Refined.GenCostT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gf.Coef1

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
`restP`: from the parameters in registers `32, …, 37`, the row `j` (register 201) and the column `t ≥ 1`
(register 202), it computes `u = (t-1)/m`, `h = (t-1) % m`, the label `x = (j+1) mod 2^m`, the reduced exponent
`K' = 2u mod (2^m - 1) + 1`, the power `x^{K'} = x^{2u+1}` (`gpowP`, `m` rounds, `gpow_red`), its bit `h`
(`bitP`), `lq = L/(u+1)`, its bit length (`sizeP`, `e_*` rounds), `d = e_* - (1 + (size lq - 1))`,
`2^d` (`pw2P`) and the entry `bit · 2^d` into register 42. Scratch registers `204, …, 253`.

The field steps run at the width `Zg = 4m + 10`, the others at `Zc = Zpar n p = 3 vA2 + 20`:
**`restP_spec`**, time `(6 e_* + 21) uC Zc + (m (60 (2m+3)² + 6) + 2m + 8) uC Zg`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gf

open Exec Gen W1jB Refined GF2 W1y

/-! ### The frame of an entry -/

/-- Registers below `200` other than `42`, the arrays and the tape kept. -/
def Fz (s s' : St) : Prop := (∀ r, r < 200 → r ≠ 42 → s'.reg r = s.reg r) ∧ s'.arr = s.arr ∧ s'.out = s.out

theorem Fz.refl (s : St) : Fz s s := ⟨fun _ _ _ => rfl, rfl, rfl⟩

theorem Fz.trans {s s1 s2 : St} (h1 : Fz s s1) (h2 : Fz s1 s2) : Fz s s2 :=
  ⟨fun r hr h42 => (h2.1 r hr h42).trans (h1.1 r hr h42), h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem Fz.set {s s' : St} (h : Fz s s') {r : ℕ} (x : ℤ) (hr : 200 ≤ r ∨ r = 42) : Fz s (s'.setReg r x) :=
  h.trans ⟨fun j hj h42 => reg_set_ne (by omega), rfl, rfl⟩

theorem Fz.frm {s s' s'' : St} (h : Fz s s') {c d : ℕ} (hf : Frm c d s' s'') (hc : 200 ≤ c) : Fz s s'' :=
  h.trans ⟨fun j hj _ => hf.1 j (by omega), hf.2.1, hf.2.2⟩

theorem monus_eq (x y : ℕ) : max ((x : ℤ) - (y : ℤ)) 0 = ((x - y : ℕ) : ℤ)  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1x.max_sub_zero, *]

/-! ### The widths -/

theorem Zc_facts (n p : ℕ) :
    9 ≤ Zpar n p ∧ 512 ≤ 2 ^ Zpar n p ∧ 4 * W1z.nZ n p < 2 ^ Zpar n p ∧ fieldDeg n + 3 ≤ Zpar n p ∧
      estar (Prm.L n p) + 11 ≤ Zpar n p := by
  have h1 : n + p + 3 ≤ 2 ^ Nat.clog 2 (n + p + 3) := Nat.le_pow_clog (by norm_num) _
  have h3 : 2 ^ (n + Nat.clog 2 (n + p + 3) + 9) ≤ 2 ^ Zpar n p := two_pow_le (by unfold Zpar vA2; omega)
  rw [pow_add, pow_add] at h3
  have h4 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h5 : (n + 1) * (n + p + 1) ≤ 2 ^ n * 2 ^ Nat.clog 2 (n + p + 3) := Nat.mul_le_mul h4 (by omega)
  have h6 : 21 * (n + 1) * (n + p + 1) = 21 * ((n + 1) * (n + p + 1)) := by ring
  have h7 := W1z.nZ_le n p
  have h8 : 0 < 2 ^ n * 2 ^ Nat.clog 2 (n + p + 3) := by positivity
  have h9 := W1z.estar_le_vA2 n p
  have hmn := fieldDeg_le n
  have h512 : 2 ^ 9 ≤ 2 ^ Zpar n p := two_pow_le (by unfold Zpar; omega)
  norm_num at h3 h512
  refine ⟨by unfold Zpar; omega, h512, by nlinarith, by unfold Zpar vA2; omega, by unfold Zpar; omega⟩

/-! ### The program -/

/-- **One entry at `t ≥ 1`.** -/
def restP : Prog := .seq (Prog.seqs [
    .ins (.op .monus (.reg 204) (.reg 202) (.imm 1)),
    .ins (.op .div (.reg 205) (.reg 204) (.reg 36)),
    .ins (.op .mod (.reg 206) (.reg 204) (.reg 36)),
    .ins (.op .add (.reg 207) (.reg 201) (.imm 1)),
    .ins (.op .mod (.reg 208) (.reg 207) (.reg 34)),
    .ins (.op .add (.reg 209) (.reg 205) (.reg 205)),
    .ins (.op .monus (.reg 210) (.reg 34) (.imm 1)),
    .ins (.op .mod (.reg 211) (.reg 209) (.reg 210)),
    .ins (.op .add (.reg 211) (.reg 211) (.imm 1)),
    .ins (.op .add (.reg 212) (.reg 33) (.reg 33))]) <|
  .seq (gpowP 208 211 32 33 34 220 212 36) <| .seq (bitP 220 206 252) <|
  .seq (Prog.seqs [.ins (.op .add (.reg 213) (.reg 205) (.imm 1)), .ins (.op .div (.reg 214) (.reg 35) (.reg 213))]) <|
  .seq (sizeP 214 215 37) <|
  .seq (Prog.seqs [.ins (.op .monus (.reg 217) (.reg 215) (.imm 1)), .ins (.op .add (.reg 217) (.reg 217) (.imm 1)),
    .ins (.op .monus (.reg 218) (.reg 37) (.reg 217))]) <|
  .seq (pw2P 218 219) (.ins (.op .mul (.reg 42) (.reg 252) (.reg 219)))

/-- The field part of the time of an entry, in units of `uC Zg`. -/
def cG (m : ℕ) : ℕ := m * (60 * (2 * m + 3) ^ 2 + 6) + 2 * m + 8

theorem restCost_le (U V m h es d c : ℕ) (hh : h < m) (hd : d ≤ es) (hc : c = 2 * m + 3) :
    (U + (U + (U + (U + (U + (U + (U + (U + (U + (U + 0)))))))))) +
      ((m * (60 * c ^ 2 + 6) + 4) * V + ((2 * h + 4) * V + ((U + (U + 0)) + ((4 * es + 3) * U +
      ((U + (U + (U + 0))) + ((2 * d + 2) * U + U)))))) ≤ (6 * es + 21) * U + cG m * V := by
  subst hc
  have k1 : (2 * h + 4) * V ≤ (2 * m + 4) * V := Nat.mul_le_mul_right _ (by omega)
  have k2 : (2 * d + 2) * U ≤ (2 * es + 2) * U := Nat.mul_le_mul_right _ (by omega)
  unfold cG
  nlinarith [k1, k2]

theorem restP_spec {n p j t : ℕ} (s : St)
    (h32 : s.reg 32 = (modulus n : ℤ)) (h33 : s.reg 33 = ((modulus n).size : ℤ))
    (h34 : s.reg 34 = ((2 ^ ((modulus n).size - 1) : ℕ) : ℤ)) (h35 : s.reg 35 = (Prm.L n p : ℤ))
    (h36 : s.reg 36 = (fieldDeg n : ℤ)) (h37 : s.reg 37 = (estar (Prm.L n p) : ℤ))
    (h201 : s.reg 201 = (j : ℤ)) (h202 : s.reg 202 = (t : ℤ)) (ht1 : 1 ≤ t) (htn : t < W1z.nZ n p)
    (hj : j + 1 < 2 ^ Zpar n p) :
    let s' := (restP.run s).val
    s'.reg 42 = (((GF.gpow (GF.ofNat' (j + 1) : Fld n) (2 * ((t - 1) / fieldDeg n) + 1)).val /
        2 ^ ((t - 1) % fieldDeg n) % 2 *
        2 ^ (estar (Prm.L n p) - (1 + ((Prm.L n p / ((t - 1) / fieldDeg n + 1)).size - 1))) : ℕ) : ℤ) ∧
      Fz s s' ∧
      (restP.run s).cost ≤ (6 * estar (Prm.L n p) + 21) * uC (Zpar n p) + cG (fieldDeg n) * uC (4 * fieldDeg n + 10) := by
  intro s'
  obtain ⟨hZ9, h512, hnZ4, hmZ, hesZ⟩ := Zc_facts n p
  have hm1 := one_le_fieldDeg n
  have hsz := _root_.LinearQuerySynthesis.Gen.PrmC.modulus_size n
  set m := fieldDeg n with hm
  set L := Prm.L n p with hL
  set es := estar L with hes
  set Z := Zpar n p with hZ
  set Zg := 4 * m + 10 with hZg
  set F := modulus n with hF
  have hpw : 2 ^ (F.size - 1) = 2 ^ m := by rw [hsz, Nat.add_sub_cancel]
  rw [hpw] at h34
  have hFlt : F < 2 ^ (m + 1) := by rw [← hsz]; exact Nat.lt_size_self _
  have hnZ : W1z.nZ n p = 1 + L * m := rfl
  -- the numbers
  have hLes : 2 * L + 1 ≤ 2 ^ es := Nat.le_pow_clog (by norm_num) _
  have hmZ2 : 2 ^ (m + 2) ≤ 2 ^ Z := two_pow_le (by omega)
  have hesZ2 : 2 ^ (es + 1) ≤ 2 ^ Z := two_pow_le (by omega)
  have hesZ3 : es < 2 ^ es := lt_two_pow_self' es
  rw [pow_succ, pow_succ] at hmZ2
  rw [pow_succ] at hesZ2
  have hpm : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := two_pow_le hm1
  have hmlt : m < 2 ^ m := lt_two_pow_self' m
  set u := (t - 1) / m with hu
  set h := (t - 1) % m with hh
  have hult : u < L := by
    rw [hu, Nat.div_lt_iff_lt_mul (by omega)]; rw [hnZ] at htn; omega
  have hhm : h < m := Nat.mod_lt _ (by omega)
  have hut : u ≤ t - 1 := Nat.div_le_self _ _
  set x := (j + 1) % 2 ^ m with hx
  have hxlt : x < 2 ^ m := Nat.mod_lt _ (by omega)
  set q := 2 ^ m - 1 with hq
  set r := (u + u) % q with hr
  have hrq : r < q := Nat.mod_lt _ (by omega)
  have hrZ : r + 1 < 2 ^ m := by omega
  have hZgm : 2 ^ (m + 1) ≤ 2 ^ Zg := two_pow_le (by omega)
  rw [pow_succ] at hZgm
  have hZg512 : 2 ^ 9 ≤ 2 ^ Zg := two_pow_le (by omega)
  norm_num at hZg512
  -- ten steps at `Zc`
  have e1 : Ev s (Prog.seqs [
      .ins (.op .monus (.reg 204) (.reg 202) (.imm 1)), .ins (.op .div (.reg 205) (.reg 204) (.reg 36)),
      .ins (.op .mod (.reg 206) (.reg 204) (.reg 36)), .ins (.op .add (.reg 207) (.reg 201) (.imm 1)),
      .ins (.op .mod (.reg 208) (.reg 207) (.reg 34)), .ins (.op .add (.reg 209) (.reg 205) (.reg 205)),
      .ins (.op .monus (.reg 210) (.reg 34) (.imm 1)), .ins (.op .mod (.reg 211) (.reg 209) (.reg 210)),
      .ins (.op .add (.reg 211) (.reg 211) (.imm 1)), .ins (.op .add (.reg 212) (.reg 33) (.reg 33))])
      ((((((((((s.setReg 204 ((t - 1 : ℕ) : ℤ)).setReg 205 (u : ℤ)).setReg 206 (h : ℤ)).setReg 207
        ((j + 1 : ℕ) : ℤ)).setReg 208 (x : ℤ)).setReg 209 ((u + u : ℕ) : ℤ)).setReg 210 (q : ℤ)).setReg 211
        (r : ℤ)).setReg 211 ((r + 1 : ℕ) : ℤ)).setReg 212 ((F.size + F.size : ℕ) : ℤ))
      (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + 0)))))))))) :=
    (opZ Z (by regs; rw [h202]; exact_mod_cast monus_eq t 1) (by omega) (aok_reg (by omega) h202 (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [h36]; exact (Int.natCast_div _ _).symm) (by omega)
      (aok_reg (X := t - 1) (by omega) (by regs) (by omega)) (aok_reg (by omega) (by regs; exact h36) (by omega))
      (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [h36]; exact (Int.natCast_mod _ _).symm) (by omega)
      (aok_reg (X := t - 1) (by omega) (by regs) (by omega)) (aok_reg (by omega) (by regs; exact h36) (by omega))
      (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [h201]; push_cast; ring) (by omega) (aok_reg (by omega) (by regs; exact h201) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [h34]; exact (Int.natCast_mod _ _).symm) (by omega)
      (aok_reg (X := j + 1) (by omega) (by regs) (by omega)) (aok_reg (by omega) (by regs; exact h34) (by omega))
      (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := u) (by omega) (by regs) (by omega))
      (aok_reg (X := u) (by omega) (by regs) (by omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [h34]; exact_mod_cast monus_eq (2 ^ m) 1) (by omega)
      (aok_reg (by omega) (by regs; exact h34) (by omega)) (aok_lit 1 (by simp; omega))
      (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; exact (Int.natCast_mod _ _).symm) (by omega)
      (aok_reg (X := u + u) (by omega) (by regs) (by omega)) (aok_reg (X := q) (by omega) (by regs) (by omega))
      (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := r) (by omega) (by regs) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [h33]; push_cast; ring) (by omega) (aok_reg (by omega) (by regs; exact h33) (by omega))
      (aok_reg (by omega) (by regs; exact h33) (by omega)) (natAbs_cast_lt (by omega))).seq
      (Ev.skip _))))))))))
  set sA := ((((((((((s.setReg 204 ((t - 1 : ℕ) : ℤ)).setReg 205 (u : ℤ)).setReg 206 (h : ℤ)).setReg 207
        ((j + 1 : ℕ) : ℤ)).setReg 208 (x : ℤ)).setReg 209 ((u + u : ℕ) : ℤ)).setReg 210 (q : ℤ)).setReg 211
        (r : ℤ)).setReg 211 ((r + 1 : ℕ) : ℤ)).setReg 212 ((F.size + F.size : ℕ) : ℤ)) with hsA
  have fA : Fz s sA := by
    rw [hsA]
    exact ((((((((((Fz.refl s).set _ (by omega)).set _ (by omega)).set _ (by omega)).set _ (by omega)).set _
      (by omega)).set _ (by omega)).set _ (by omega)).set _ (by omega)).set _ (by omega)).set _ (by omega)
  -- the power
  set X : Fld n := GF.ofNat' (j + 1) with hXd
  have hXv : X.val = x := by show (j + 1) % 2 ^ (F.size - 1) = _; rw [hpw]
  obtain ⟨g1, g2, g3⟩ := gpowP_spec (Z := Zg) (x := 208) (k := 211) (f := 32) (fs := 33) (pw := 34) (c := 220)
    (B := 212) (G := 36) (K := r + 1) (Bv := F.size + F.size) (Gv := m) (n := n) X sA (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hsA, hXv]; regs) (by rw [hsA]; regs) (by rw [hsA]; regs; exact h32) (by rw [hsA]; regs; exact h33)
    (by rw [hsA, hpw]; regs; exact h34) (by rw [hsA]; regs) (by rw [hsA]; regs; exact h36) hrZ (by omega)
    (by omega) le_rfl (by omega)
  set sB := ((gpowP 208 211 32 33 34 220 212 36).run sA).val with hsB
  set y := (GF.gpow X (2 * u + 1)).val with hy
  have hyv : (X ^ (r + 1)).val = y := by
    show (GF.gpow X (r + 1)).val = _
    rw [hr, gpow_red, hy, two_mul]
  rw [hyv] at g1
  have hylt : y < 2 ^ m := by
    have := fld_val_lt (GF.gpow X (2 * u + 1)); rw [hpw] at this; exact this
  have fB : Fz s sB := fA.frm g2 (by omega)
  have sB206 : sB.reg 206 = (h : ℤ) := by rw [g2.1 206 (by omega), hsA]; regs
  -- its bit
  obtain ⟨b1, b2, b3⟩ := bitP_spec (Z := Zg) (x := 220) (h := 206) (c := 252) (X := y) (H := h) sB (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) g1 sB206 (by omega) (by omega)
  set sC := ((bitP 220 206 252).run sB).val with hsC
  have fC : Fz s sC := fB.frm b2 (by omega)
  set bb := y / 2 ^ h % 2 with hbb
  have hbb1 : bb ≤ 1 := by have := Nat.mod_lt (y / 2 ^ h) (show 0 < 2 by norm_num); omega
  have sC205 : sC.reg 205 = (u : ℤ) := by rw [b2.1 205 (by omega), g2.1 205 (by omega), hsA]; regs
  have sC35 : sC.reg 35 = (L : ℤ) := by rw [fC.1 35 (by omega) (by omega)]; exact h35
  -- `L / (u + 1)`
  have hLu : L / (u + 1) ≤ L := Nat.div_le_self _ _
  have e2 : Ev sC (Prog.seqs [.ins (.op .add (.reg 213) (.reg 205) (.imm 1)),
      .ins (.op .div (.reg 214) (.reg 35) (.reg 213))])
      ((sC.setReg 213 ((u + 1 : ℕ) : ℤ)).setReg 214 ((L / (u + 1) : ℕ) : ℤ)) (uC Z + (uC Z + 0)) :=
    (opZ Z (by regs; rw [sC205]; push_cast; ring) (by omega) (aok_reg (by omega) sC205 (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [sC35]; exact (Int.natCast_div _ _).symm) (by omega)
      (aok_reg (by omega) (by regs; exact sC35) (by omega)) (aok_reg (X := u + 1) (by omega) (by regs) (by omega))
      (natAbs_cast_lt (by omega))).seq (Ev.skip _))
  set sD := (sC.setReg 213 ((u + 1 : ℕ) : ℤ)).setReg 214 ((L / (u + 1) : ℕ) : ℤ) with hsD
  have fD : Fz s sD := (fC.set _ (by omega)).set _ (by omega)
  -- its bit length
  have sD37 : sD.reg 37 = (es : ℤ) := by rw [fD.1 37 (by omega) (by omega)]; exact h37
  obtain ⟨z1, z2, z3⟩ := sizeP_spec (Z := Z) (x := 214) (c := 215) (B := 37) (X := L / (u + 1)) (Bv := es) sD
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hsD]; regs) sD37 (by omega)
    (by omega)
  set sE := ((sizeP 214 215 37).run sD).val with hsE
  have fE : Fz s sE := fD.frm z2 (by omega)
  set ls := (L / (u + 1)).size with hls
  have hlses : ls ≤ es := Nat.size_le.2 (by omega)
  set e := 1 + (ls - 1) with he
  set d := es - e with hd
  have sE37 : sE.reg 37 = (es : ℤ) := by rw [fE.1 37 (by omega) (by omega)]; exact h37
  have e3 : Ev sE (Prog.seqs [.ins (.op .monus (.reg 217) (.reg 215) (.imm 1)),
      .ins (.op .add (.reg 217) (.reg 217) (.imm 1)), .ins (.op .monus (.reg 218) (.reg 37) (.reg 217))])
      (((sE.setReg 217 ((ls - 1 : ℕ) : ℤ)).setReg 217 ((e : ℕ) : ℤ)).setReg 218 ((d : ℕ) : ℤ))
      (uC Z + (uC Z + (uC Z + 0))) :=
    (opZ Z (by regs; rw [z1]; exact_mod_cast monus_eq ls 1) (by omega) (aok_reg (by omega) z1 (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [he]; push_cast; ring) (by omega) (aok_reg (X := ls - 1) (by omega) (by regs) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [sE37]; exact monus_eq es e) (by omega)
      (aok_reg (by omega) (by regs; exact sE37) (by omega)) (aok_reg (X := e) (by omega) (by regs) (by omega))
      (natAbs_cast_lt (by omega))).seq (Ev.skip _)))
  set sF := ((sE.setReg 217 ((ls - 1 : ℕ) : ℤ)).setReg 217 ((e : ℕ) : ℤ)).setReg 218 ((d : ℕ) : ℤ) with hsF
  have fF : Fz s sF := ((fE.set _ (by omega)).set _ (by omega)).set _ (by omega)
  -- `2^d`
  obtain ⟨w1, w2, w3⟩ := pw2P_spec (Z := Z) (k := 218) (r := 219) (K := d) sF (by omega) (by omega) (by omega)
    (by omega) (by rw [hsF]; regs) (by omega)
  set sG := ((pw2P 218 219).run sF).val with hsG
  have fG : Fz s sG := fF.frm w2 (by omega)
  have sG252 : sG.reg 252 = (bb : ℤ) := by
    rw [w2.1 252 (by omega), hsF]; regs; rw [z2.1 252 (by omega), hsD]; regs; exact b1
  have hdes : 2 ^ d ≤ 2 ^ es := two_pow_le (by omega)
  have hbd : bb * 2 ^ d ≤ 2 ^ d := by
    calc bb * 2 ^ d ≤ 1 * 2 ^ d := Nat.mul_le_mul_right _ hbb1
      _ = 2 ^ d := one_mul _
  have e4 : Ev sG (.ins (.op .mul (.reg 42) (.reg 252) (.reg 219))) (sG.setReg 42 ((bb * 2 ^ d : ℕ) : ℤ)) (uC Z) :=
    opZ Z (by regs; rw [sG252, w1]; push_cast; ring) (by omega) (aok_reg (by omega) sG252 (by omega))
      (aok_reg (by omega) w1 (by omega)) (natAbs_cast_lt (by omega))
  have fH : Fz s (sG.setReg 42 ((bb * 2 ^ d : ℕ) : ℤ)) := fG.set _ (by omega)
  have E : Ev s restP (sG.setReg 42 ((bb * 2 ^ d : ℕ) : ℤ))
      ((uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + 0)))))))))) +
        ((m * (60 * (F.size + F.size + 1) ^ 2 + 6) + 4) * uC Zg + ((2 * h + 4) * uC Zg +
        ((uC Z + (uC Z + 0)) + ((4 * es + 3) * uC Z + ((uC Z + (uC Z + (uC Z + 0))) +
        ((2 * d + 2) * uC Z + uC Z))))))) :=
    e1.seq ((Ev.of g3).seq ((Ev.of b3).seq (e2.seq ((Ev.of z3).seq (e3.seq ((Ev.of w3).seq e4))))))
  have hs' : s' = _ := E.1
  rw [hs']
  exact ⟨by regs, fH, E.2.trans (restCost_le _ _ _ _ _ _ _ hhm (by omega) (by omega))⟩

end W1gf

end IBC

end LinearQuerySynthesis
