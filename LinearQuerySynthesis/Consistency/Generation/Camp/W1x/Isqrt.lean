import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Mach

set_option autoImplicit false

/-!
* `isqBody_runs`: one pass of `isqBody c` takes `y` (register `c+3`) to `nwStep N y` within `5 iC (W+1) Zi`,
 touching only registers `c+3 … c+6`.
* **`isq_spec`** (stronger form, explicit): `isqP c` leaves `(nwStep N)^[k] x` in register `c+3`, keeps the
 registers outside `c+3 … c+6`, the arrays and the tape, within `(k + 1) · 7 iC (W+1) Zi` for any `W` with
 `N, x, k < 2^W` (no hypothesis on `x` beyond its size).
* **`isqrtSub: IsqrtSub`** with `P = isqP`, `K = 1000`; `isqrtSub_strong`: the same
 from `⌊log₂ (size N)⌋ + 2` steps and also from any start `x ≤ 1`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1x

open Exec Gen W1jB

theorem op_rr' (o : Op) (d a b : ℕ) (s : St) (v : ℤ) {V Zi : ℕ} (hv : o.app (s.reg a) (s.reg b) = v)
    (hd : d < 2 ^ Zi) (ha : a < 2 ^ Zi) (hb : b < 2 ^ Zi) (hva : (s.reg a).natAbs < 2 ^ V)
    (hvb : (s.reg b).natAbs < 2 ^ V) (hvr : v.natAbs < 2 ^ V) :
    Runs (.ins (.op o (.reg d) (.reg a) (.reg b))) s (s.setReg d v) (iC V Zi) := by
  subst hv; exact op_rr o d a b s hd ha hb hva hvb hvr

theorem op_ri' (o : Op) (d a : ℕ) (k : ℤ) (s : St) (v : ℤ) {V Zi : ℕ} (hv : o.app (s.reg a) k = v)
    (hd : d < 2 ^ Zi) (ha : a < 2 ^ Zi) (hva : (s.reg a).natAbs < 2 ^ V) (hk : k.natAbs < 2 ^ V)
    (hvr : v.natAbs < 2 ^ V) :
    Runs (.ins (.op o (.reg d) (.reg a) (.imm k))) s (s.setReg d v) (iC V Zi) := by
  subst hv; exact op_ri o d a k s hd ha hva hk hvr

theorem op_ir' (o : Op) (d : ℕ) (k : ℤ) (b : ℕ) (s : St) (v : ℤ) {V Zi : ℕ} (hv : o.app k (s.reg b) = v)
    (hd : d < 2 ^ Zi) (hb : b < 2 ^ Zi) (hk : k.natAbs < 2 ^ V) (hvb : (s.reg b).natAbs < 2 ^ V)
    (hvr : v.natAbs < 2 ^ V) :
    Runs (.ins (.op o (.reg d) (.imm k) (.reg b))) s (s.setReg d v) (iC V Zi) := by
  subst hv; exact op_ir o d k b s hd hb hk hvb hvr

theorem mov_rr' (d a : ℕ) (s : St) (v : ℤ) {V Zi : ℕ} (hv : s.reg a = v) (hd : d < 2 ^ Zi)
    (ha : a < 2 ^ Zi) (hva : v.natAbs < 2 ^ V) :
    Runs (.ins (.mov (.reg d) (.reg a))) s (s.setReg d v) (iC V Zi) := by
  subst hv; exact mov_rr d a s hd ha hva

theorem natAbs_lt {n V : ℕ} (h : n < 2 ^ V) : ((n : ℤ)).natAbs < 2 ^ V  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1y.natAbs_cast_lt, *]

theorem max_sub_zero (y u : ℕ) : max ((y : ℤ) - u) 0 = ((y - u : ℕ) : ℤ) := by
  rcases le_total u y with h | h
  · rw [max_eq_left (by omega), Nat.cast_sub h]
  · rw [max_eq_right (by omega), Nat.sub_eq_zero_of_le h]; simp

theorem setReg_reg_self (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).reg r = x  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, *]

theorem setReg_reg_ne (s : St) {r j : ℕ} (x : ℤ) (h : j ≠ r) : (s.setReg r x).reg j = s.reg j  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, *]

/-- **One Newton pass on the machine.** -/
theorem isqBody_runs (c Zi N y W : ℕ) (t : St) (hZ : c + 7 < 2 ^ Zi) (hW : 1 ≤ W) (hN : N < 2 ^ W)
    (hy : y < 2 ^ W) (h0 : t.reg c = N) (h3 : t.reg (c + 3) = y) :
    ∃ t', Runs (isqBody c) t t' (5 * iC (W + 1) Zi) ∧ t'.reg (c + 3) = ((nwStep N y : ℕ) : ℤ) ∧
      (∀ j, j ≠ c + 3 → j ≠ c + 4 → j ≠ c + 5 → j ≠ c + 6 → t'.reg j = t.reg j) ∧
      t'.arr = t.arr ∧ t'.out = t.out := by
  have hc : ∀ i, i ≤ 7 → c + i < 2 ^ Zi := fun i hi => by omega
  have hc0 : c < 2 ^ Zi := by omega
  have hW1 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [pow_succ]; ring
  have hW2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have hNW : N < 2 ^ (W + 1) := by omega
  have hyW : y < 2 ^ (W + 1) := by omega
  have hqN : N / y ≤ N := Nat.div_le_self N y
  have hstep : nwStep N y = y - (y - (y + N / y) / 2) := by
    rw [Nat.sub_sub_eq_min]; rfl
  have hle : nwStep N y ≤ y := nwStep_le N y
  set q := N / y with hq
  set u := (y + q) / 2 with hu
  set t1 := t.setReg (c + 4) (q : ℤ) with ht1
  set t2 := t1.setReg (c + 5) ((y + q : ℕ) : ℤ) with ht2
  set t3 := t2.setReg (c + 5) (u : ℤ) with ht3
  set t4 := t3.setReg (c + 6) ((y - u : ℕ) : ℤ) with ht4
  set t5 := t4.setReg (c + 3) ((nwStep N y : ℕ) : ℤ) with ht5
  have a3 : t1.reg (c + 3) = y := by rw [ht1, setReg_reg_ne _ _ (by omega), h3]
  have a4 : t1.reg (c + 4) = (q : ℤ) := by rw [ht1, setReg_reg_self]
  have b5 : t2.reg (c + 5) = ((y + q : ℕ) : ℤ) := by rw [ht2, setReg_reg_self]
  have c3 : t3.reg (c + 3) = y := by
    rw [ht3, setReg_reg_ne _ _ (by omega), ht2, setReg_reg_ne _ _ (by omega), a3]
  have c5 : t3.reg (c + 5) = (u : ℤ) := by rw [ht3, setReg_reg_self]
  have d3 : t4.reg (c + 3) = y := by rw [ht4, setReg_reg_ne _ _ (by omega), c3]
  have d6 : t4.reg (c + 6) = ((y - u : ℕ) : ℤ) := by rw [ht4, setReg_reg_self]
  refine ⟨t5, ?_, by rw [ht5, setReg_reg_self], ?_, rfl, rfl⟩
  · have r1 : Runs (.ins (.op .div (.reg (c + 4)) (.reg c) (.reg (c + 3)))) t t1 (iC (W + 1) Zi) :=
      op_rr' .div (c + 4) c (c + 3) t (q : ℤ)
        (by show t.reg c / t.reg (c + 3) = _; rw [h0, h3]; exact (Int.natCast_div N y).symm)
        (hc 4 (by norm_num)) hc0 (hc 3 (by norm_num)) (by rw [h0]; exact natAbs_lt hNW)
        (by rw [h3]; exact natAbs_lt hyW) (natAbs_lt (by omega))
    have r2 : Runs (.ins (.op .add (.reg (c + 5)) (.reg (c + 3)) (.reg (c + 4)))) t1 t2 (iC (W + 1) Zi) :=
      op_rr' .add (c + 5) (c + 3) (c + 4) t1 ((y + q : ℕ) : ℤ)
        (by show t1.reg (c + 3) + t1.reg (c + 4) = _; rw [a3, a4]; push_cast; rfl)
        (hc 5 (by norm_num)) (hc 3 (by norm_num)) (hc 4 (by norm_num))
        (by rw [a3]; exact natAbs_lt hyW) (by rw [a4]; exact natAbs_lt (by omega)) (natAbs_lt (by omega))
    have r3 : Runs (.ins (.op .div (.reg (c + 5)) (.reg (c + 5)) (.imm 2))) t2 t3 (iC (W + 1) Zi) :=
      op_ri' .div (c + 5) (c + 5) 2 t2 (u : ℤ)
        (by show t2.reg (c + 5) / 2 = _; rw [b5]; exact (Int.natCast_div _ 2).symm)
        (hc 5 (by norm_num)) (hc 5 (by norm_num)) (by rw [b5]; exact natAbs_lt (by omega))
        (natAbs_lt (n := 2) (by omega)) (natAbs_lt (by omega))
    have r4 : Runs (.ins (.op .monus (.reg (c + 6)) (.reg (c + 3)) (.reg (c + 5)))) t3 t4 (iC (W + 1) Zi) :=
      op_rr' .monus (c + 6) (c + 3) (c + 5) t3 ((y - u : ℕ) : ℤ)
        (by show max (t3.reg (c + 3) - t3.reg (c + 5)) 0 = _; rw [c3, c5]; exact max_sub_zero _ _)
        (hc 6 (by norm_num)) (hc 3 (by norm_num)) (hc 5 (by norm_num))
        (by rw [c3]; exact natAbs_lt hyW) (by rw [c5]; exact natAbs_lt (by omega))
        (natAbs_lt (lt_of_le_of_lt (Nat.sub_le y u) hyW))
    have r5 : Runs (.ins (.op .sub (.reg (c + 3)) (.reg (c + 3)) (.reg (c + 6)))) t4 t5 (iC (W + 1) Zi) :=
      op_rr' .sub (c + 3) (c + 3) (c + 6) t4 ((nwStep N y : ℕ) : ℤ)
        (by show t4.reg (c + 3) - t4.reg (c + 6) = _; rw [d3, d6, hstep, Nat.cast_sub (Nat.sub_le y _)])
        (hc 3 (by norm_num)) (hc 3 (by norm_num)) (hc 6 (by norm_num))
        (by rw [d3]; exact natAbs_lt hyW) (by rw [d6]; exact natAbs_lt (lt_of_le_of_lt (Nat.sub_le y u) hyW))
        (natAbs_lt (lt_of_le_of_lt hle hyW))
    have := r1.seq (r2.seq (r3.seq (r4.seq r5)))
    exact this.mono (by omega)
  · intro j h3' h4 h5 h6
    rw [ht5, setReg_reg_ne _ _ h3', ht4, setReg_reg_ne _ _ h6, ht3, setReg_reg_ne _ _ h5, ht2,
      setReg_reg_ne _ _ h5, ht1, setReg_reg_ne _ _ h4]

/-- **The square-root subroutine, explicit form**: `(nwStep N)^[k] x` in register `c+3`, registers outside
`c+3 … c+6`, arrays and tape kept, within `(k + 1) · 7 iC (W + 1) Zi`. -/
theorem isq_spec (c Zi N x k W : ℕ) (hZ : c + 7 < 2 ^ Zi) (hW : 1 ≤ W) (hN : N < 2 ^ W) (hx : x < 2 ^ W)
    (hk : k < 2 ^ W) (s : St) (h0 : s.reg c = N) (h1 : s.reg (c + 1) = x) (h2 : s.reg (c + 2) = k) :
    ((isqP c).run s).val.reg (c + 3) = (((nwStep N)^[k] x : ℕ) : ℤ) ∧
      (∀ j, (j < c + 3 ∨ c + 7 ≤ j) → ((isqP c).run s).val.reg j = s.reg j) ∧
      ((isqP c).run s).val.arr = s.arr ∧ ((isqP c).run s).val.out = s.out ∧
      ((isqP c).run s).cost ≤ (k + 1) * (7 * iC (W + 1) Zi) := by
  have hW1 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [pow_succ]; ring
  have r1 := mov_rr' (V := W + 1) (Zi := Zi) (c + 3) (c + 1) s (x : ℤ) h1 (by omega) (by omega)
    (natAbs_lt (by omega))
  set s1 := s.setReg (c + 3) (x : ℤ) with hs1
  let I : ℕ → St → Prop := fun j t => j ≤ k ∧ t.reg c = N ∧
    t.reg (c + 3) = (((nwStep N)^[k - j] x : ℕ) : ℤ) ∧
    (∀ r, (r < c + 3 ∨ c + 7 ≤ r) → t.reg r = s.reg r) ∧ t.arr = s.arr ∧ t.out = s.out
  have hstep : ∀ j t, I (j + 1) t → I j ((isqBody c).run t).val ∧
      ((isqBody c).run t).cost ≤ 5 * iC (W + 1) Zi := by
    intro j t ⟨hj, ht0, ht3, htr, hta, hto⟩
    have hyx : (nwStep N)^[k - (j + 1)] x ≤ x := iter_le N x _
    obtain ⟨t', ⟨hr1, hr2⟩, h3', hfr, ha', ho'⟩ :=
      isqBody_runs c Zi N ((nwStep N)^[k - (j + 1)] x) W t hZ hW hN (by omega) ht0 ht3
    rw [hr1]
    refine ⟨⟨by omega, ?_, ?_, ?_, by rw [ha', hta], by rw [ho', hto]⟩, hr2⟩
    · rw [hfr c (by omega) (by omega) (by omega) (by omega), ht0]
    · rw [h3', show k - j = (k - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
    · intro r hr
      rw [hfr r (by omega) (by omega) (by omega) (by omega), htr r hr]
  have hI0 : I k s1 := by
    refine ⟨le_rfl, ?_, ?_, ?_, rfl, rfl⟩
    · rw [hs1, setReg_reg_ne _ _ (by omega), h0]
    · rw [hs1, setReg_reg_self, Nat.sub_self]; rfl
    · intro r hr
      rw [hs1, setReg_reg_ne _ _ (by omega)]
  have hk2 : s1.reg (c + 2) = (k : ℤ) := by rw [hs1, setReg_reg_ne _ _ (by omega), h2]
  obtain ⟨⟨_, _, hf3, hfr, hfa, hfo⟩, hcost⟩ :=
    rep_rule (c + 2) (isqBody c) s1 k hk2 I (5 * iC (W + 1) Zi) hstep hI0
  have hrun : (isqP c).run s = ⟨((Prog.rep (.reg (c + 2)) (isqBody c)).run s1).val,
      ((Prog.ins (.mov (.reg (c + 3)) (.reg (c + 1)))).run s).cost +
        ((Prog.rep (.reg (c + 2)) (isqBody c)).run s1).cost⟩ := by
    show (Prog.seq _ _).run s = _
    rw [← r1.1]; rfl
  rw [hrun]
  refine ⟨by rw [hf3]; simp, hfr, hfa, hfo, ?_⟩
  show _ + _ ≤ _
  have c1 := r1.2
  have c2 : acc (c + 2) k + 1 ≤ iC (W + 1) Zi := acc_le_iC (by omega) (by omega)
  have c3 : cN k 1 ≤ iC (W + 1) Zi := cN_le_iC Zi (by omega)
  have c4 : k * (cN k 1 + 5 * iC (W + 1) Zi) ≤ k * (6 * iC (W + 1) Zi) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : (k + 1) * (7 * iC (W + 1) Zi) = 7 * (k * iC (W + 1) Zi) + 7 * iC (W + 1) Zi := by ring
  have e2 : k * (6 * iC (W + 1) Zi) = 6 * (k * iC (W + 1) Zi) := by ring
  omega

/-- **`IsqrtSub`, stronger form**: `⌊log₂ (size N)⌋ + 2` steps, start `x ≤ 2√N` or `x ≤ 1`; `K = 1000`. -/
theorem isqrtSub_strong : ∃ (P : ℕ → Prog) (K : ℕ), ∀ c Zi : ℕ, c + 8 < 2 ^ Zi →
    ∀ N x k : ℕ, N < (x + 1) * (x + 1) → (x * x ≤ 4 * N ∨ x ≤ 1) → Nat.log 2 (Nat.size N) + 2 ≤ k →
      Triple (fun s => s.reg c = N ∧ s.reg (c + 1) = x ∧ s.reg (c + 2) = k) (P c)
        (fun s s' => s'.reg (c + 3) = (Nat.sqrt N : ℤ) ∧ (∀ j, (j < c ∨ c + 8 ≤ j) → s'.reg j = s.reg j) ∧
          s'.arr = s.arr ∧ s'.out = s.out)
        (K * ((k + 1) * (Nat.size N + Nat.size k + 1) ^ 2) * cB Zi) := by
  refine ⟨isqP, 1000, fun c Zi hZ N x k h1 h2 hk => ?_⟩
  intro s ⟨e0, e1, e2⟩
  set A := Nat.size N + Nat.size k + 1 with hA
  have hN : N < 2 ^ A := lt_of_lt_of_le (Nat.lt_size_self N) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hk' : k < 2 ^ A := lt_of_lt_of_le (Nat.lt_size_self k) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hx : x < 2 ^ A := by
    have hN1 : 2 * N < 2 ^ (Nat.size N + 1) := by
      rw [pow_succ]; have := Nat.lt_size_self N; omega
    have hpow : 2 ^ (Nat.size N + 1) ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases h2 with h2 | h2
    · have : x ≤ 2 * N := by
        by_contra hc
        push Not at hc
        nlinarith
      omega
    · have : 1 ≤ 2 ^ A := Nat.one_le_two_pow
      have : 2 ≤ 2 ^ A := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  obtain ⟨a, b, c', d, e⟩ := isq_spec c Zi N x k A (by omega) (by omega) hN hx hk' s e0 e1 e2
  refine ⟨⟨by rw [a, newtonCount_strong N x k h1 h2 hk], fun j hj => b j (by omega), c', d⟩, ?_⟩
  refine e.trans ?_
  have hA1 : 1 ≤ A := by omega
  have hsq : (A + 1 + 1) ^ 2 ≤ 9 * A ^ 2 := by nlinarith
  unfold iC iQ
  calc (k + 1) * (7 * (8 * ((A + 1 + 1) ^ 2 * cB Zi)))
      = 56 * ((k + 1) * (A + 1 + 1) ^ 2 * cB Zi) := by ring
    _ ≤ 56 * ((k + 1) * (9 * A ^ 2) * cB Zi) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left _ hsq
    _ = 504 * ((k + 1) * A ^ 2) * cB Zi := by ring
    _ ≤ 1000 * ((k + 1) * A ^ 2) * cB Zi := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; norm_num

/--  **`IsqrtSub`**. -/
theorem isqrtSub : IsqrtSub := by
  obtain ⟨P, K, h⟩ := isqrtSub_strong
  exact ⟨P, K, fun c Zi hZ N x k h1 h2 hk => h c Zi hZ N x k h1 (Or.inl h2) (by omega)⟩

end W1x

end IBC

end LinearQuerySynthesis

