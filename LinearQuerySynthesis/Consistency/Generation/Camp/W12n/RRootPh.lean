import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Isqrt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Mach
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.RootMath
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.RootPh
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.RRootMath

set_option autoImplicit false

/-!
* `ph1_runs`: `P:= 2^pr` in register `c+2` (one move, `pr` doublings).
* `lg_runs`: `kk:= 2 + ⌊log₂ (2 pr + 1)⌋` in register `c+3` (`2 pr + 1` halvings).
  (The per-entry Newton step `rtBody_runs` is in `RRootBody.lean`.)

Every value stays below `2^V` when `2 · 2^pr · 2^pr < 2^V`, `2 pr + 3 < 2^V` (and `bb, j < 2^V`); charges are
`iC (V + 1) Zi` per instruction.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12nR

open Exec Gen W1jB


theorem setReg_setReg (s : St) (r : ℕ) (x y : ℤ) : (s.setReg r x).setReg r y = s.setReg r y  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.B1a.set_set, *]

theorem mov_ri' (d : ℕ) (k : ℤ) (s : St) (v : ℤ) {V Zi : ℕ} (hv : k = v) (hd : d < 2 ^ Zi)
    (hk : k.natAbs < 2 ^ V) : Runs (.ins (.mov (.reg d) (.imm k))) s (s.setReg d v) (iC V Zi) := by
  subst hv; exact mov_ri d k s hd hk

theorem mov_ar' (A j v : ℕ) (s : St) (jv : ℕ) (x : ℤ) {V Zi : ℕ} (hjv : s.reg j = (jv : ℤ))
    (hx : s.reg v = x) (hA : A < 2 ^ Zi) (hj : j < 2 ^ Zi) (hv : v < 2 ^ Zi) (hvj : jv < 2 ^ V)
    (hvv : x.natAbs < 2 ^ V) :
    Runs (.ins (.mov (.idx A j) (.reg v))) s (s.setArr A jv x) (iC V Zi) := by
  have h := mov_ar A j v s hA hj hv (V := V) (by rw [hjv]; simpa using hvj) (by rw [hx]; exact hvv)
  rw [hjv, hx] at h
  simpa using h

/-! ### Phase 1: `P := 2^pr` -/

theorem ph1_runs (c Zi pr V : ℕ) (s : St) (hZ : c + 16 < 2 ^ Zi) (hF1 : 2 * 2 ^ pr * 2 ^ pr < 2 ^ V)
    (hF3 : 2 * pr + 3 < 2 ^ V) (h0 : s.reg c = (pr : ℤ)) :
    Runs (.seq (.ins (.mov (.reg (c + 2)) (.imm 1)))
        (.rep (.reg c) (.ins (.op .add (.reg (c + 2)) (.reg (c + 2)) (.reg (c + 2))))))
      s (s.setReg (c + 2) ((2 ^ pr : ℕ) : ℤ)) ((2 * pr + 2) * iC (V + 1) Zi) := by
  have hVV : 2 ^ V ≤ 2 ^ (V + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP1 : 1 ≤ 2 ^ pr := Nat.one_le_two_pow
  have hPV : 2 * 2 ^ pr < 2 ^ V := by nlinarith
  have r1 : Runs (.ins (.mov (.reg (c + 2)) (.imm 1))) s (s.setReg (c + 2) ((2 ^ (pr - pr) : ℕ) : ℤ))
      (iC (V + 1) Zi) :=
    mov_ri' (c + 2) 1 s _ (by simp) (by omega) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (n := 1) (by omega))
  let I : ℕ → St → Prop := fun i t => i ≤ pr ∧ t = s.setReg (c + 2) ((2 ^ (pr - i) : ℕ) : ℤ)
  have hstep : ∀ i t, I (i + 1) t →
      I i ((Prog.ins (.op .add (.reg (c + 2)) (.reg (c + 2)) (.reg (c + 2)))).run t).val ∧
      ((Prog.ins (.op .add (.reg (c + 2)) (.reg (c + 2)) (.reg (c + 2)))).run t).cost ≤ iC (V + 1) Zi := by
    intro i t ⟨hi, ht⟩
    have hv : t.reg (c + 2) = ((2 ^ (pr - (i + 1)) : ℕ) : ℤ) := by rw [ht, setReg_reg_self]
    have hpw : 2 ^ (pr - (i + 1)) ≤ 2 ^ pr := Nat.pow_le_pow_right (by norm_num) (by omega)
    have he : 2 ^ (pr - (i + 1)) + 2 ^ (pr - (i + 1)) = 2 ^ (pr - i) := by
      rw [show pr - i = pr - (i + 1) + 1 by omega, pow_succ]; ring
    have hpi : 2 ^ (pr - i) ≤ 2 ^ pr := Nat.pow_le_pow_right (by norm_num) (by omega)
    have r := op_rr' (V := V + 1) (Zi := Zi) .add (c + 2) (c + 2) (c + 2) t ((2 ^ (pr - i) : ℕ) : ℤ)
      (by show t.reg (c + 2) + t.reg (c + 2) = _; rw [hv, ← he]; push_cast; ring)
      (by omega) (by omega) (by omega) (by rw [hv]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
      (by rw [hv]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
    rw [r.1]
    refine ⟨⟨by omega, ?_⟩, r.2⟩
    rw [ht, setReg_setReg]
  have hm : (s.setReg (c + 2) ((2 ^ (pr - pr) : ℕ) : ℤ)).reg c = (pr : ℤ) := by
    rw [_root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), h0]
  obtain ⟨⟨_, hf⟩, hc⟩ := _root_.LinearQuerySynthesis.IBC.W1x.rep_rule c _ _ pr hm I (iC (V + 1) Zi) hstep ⟨le_rfl, rfl⟩
  have r2 : Runs (.rep (.reg c) (.ins (.op .add (.reg (c + 2)) (.reg (c + 2)) (.reg (c + 2)))))
      (s.setReg (c + 2) ((2 ^ (pr - pr) : ℕ) : ℤ)) (s.setReg (c + 2) ((2 ^ pr : ℕ) : ℤ))
      (2 * pr * iC (V + 1) Zi + iC (V + 1) Zi) := by
    refine ⟨by rw [hf]; simp, hc.trans ?_⟩
    have a1 : acc c pr + 1 ≤ iC (V + 1) Zi := acc_le_iC (by omega) (by omega)
    have a2 : cN pr 1 ≤ iC (V + 1) Zi := cN_le_iC Zi (by omega)
    have a3 : pr * (cN pr 1 + iC (V + 1) Zi) ≤ pr * (2 * iC (V + 1) Zi) := Nat.mul_le_mul_left _ (by omega)
    have e : pr * (2 * iC (V + 1) Zi) = 2 * pr * iC (V + 1) Zi := by ring
    omega
  have := r1.seq r2
  refine this.mono ?_
  have e : (2 * pr + 2) * iC (V + 1) Zi = 2 * pr * iC (V + 1) Zi + 2 * iC (V + 1) Zi := by ring
  omega

/-! ### Phase 2: `kk := 2 + ⌊log₂ (2 pr + 1)⌋` -/

/-- The counting loop, from `t` with `t.reg (c+7) = T`, `t.reg (c+3) = 2`, count `T` in `c+8`. -/
theorem lg_runs (c Zi pr V : ℕ) (t : St) (hZ : c + 16 < 2 ^ Zi) (hF3 : 2 * pr + 3 < 2 ^ V)
    (h7 : t.reg (c + 7) = ((2 * pr + 1 : ℕ) : ℤ)) (h8 : t.reg (c + 8) = ((2 * pr + 1 : ℕ) : ℤ))
    (h3 : t.reg (c + 3) = 2) :
    ∃ t', Runs (.rep (.reg (c + 8)) (lgBody c)) t t' (iC (V + 1) Zi + (2 * pr + 1) * (4 * iC (V + 1) Zi)) ∧
      t'.reg (c + 3) = ((2 + Nat.log 2 (2 * pr + 1) : ℕ) : ℤ) ∧
      (∀ r, r ≠ c + 3 → r ≠ c + 7 → r ≠ c + 9 → t'.reg r = t.reg r) ∧ t'.arr = t.arr ∧ t'.out = t.out := by
  have hVV : 2 ^ V ≤ 2 ^ (V + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set T := 2 * pr + 1 with hT
  set L := Nat.log 2 T with hL
  have hLT : L ≤ T := Nat.log_le_self 2 T
  let I : ℕ → St → Prop := fun i u => i ≤ T ∧ u.reg (c + 7) = ((T / 2 ^ (T - i) : ℕ) : ℤ) ∧
    u.reg (c + 3) = ((2 + min (T - i) L : ℕ) : ℤ) ∧
    (∀ r, r ≠ c + 3 → r ≠ c + 7 → r ≠ c + 9 → u.reg r = t.reg r) ∧ u.arr = t.arr ∧ u.out = t.out
  have hstep : ∀ i u, I (i + 1) u → I i ((lgBody c).run u).val ∧ ((lgBody c).run u).cost ≤ 3 * iC (V + 1) Zi := by
    intro i u ⟨hi, hv7, hv3, hur, hua, huo⟩
    set j := T - (i + 1) with hj
    have hj1 : T - i = j + 1 := by omega
    have hTj : T / 2 ^ j ≤ T := Nat.div_le_self _ _
    have hTj1 : T / 2 ^ (j + 1) ≤ T := Nat.div_le_self _ _
    set fl : ℕ := if 0 < T / 2 ^ (j + 1) then 1 else 0 with hfl
    have hfl1 : fl ≤ 1 := by rw [hfl]; split_ifs <;> omega
    have hmin : min j L ≤ L := min_le_right _ _
    have hmin1 : min (j + 1) L ≤ L := min_le_right _ _
    set u1 := u.setReg (c + 7) ((T / 2 ^ (j + 1) : ℕ) : ℤ) with hu1
    set u2 := u1.setReg (c + 9) (fl : ℤ) with hu2
    set u3 := u2.setReg (c + 3) ((2 + min (j + 1) L : ℕ) : ℤ) with hu3
    have a7 : u1.reg (c + 7) = ((T / 2 ^ (j + 1) : ℕ) : ℤ) := by rw [hu1, setReg_reg_self]
    have b3 : u2.reg (c + 3) = ((2 + min j L : ℕ) : ℤ) := by
      rw [hu2, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu1, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hv3]
    have b9 : u2.reg (c + 9) = (fl : ℤ) := by rw [hu2, setReg_reg_self]
    have r1 : Runs (.ins (.op .div (.reg (c + 7)) (.reg (c + 7)) (.imm 2))) u u1 (iC (V + 1) Zi) :=
      op_ri' .div (c + 7) (c + 7) 2 u _
        (by show u.reg (c + 7) / 2 = _; rw [hv7, ← _root_.LinearQuerySynthesis.IBC.W1x.div_pow_succ]; exact (Int.natCast_div _ 2).symm)
        (by omega) (by omega) (by rw [hv7]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (n := 2) (by omega))
        (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
    have r2 : Runs (.ins (.op .lt (.reg (c + 9)) (.imm 0) (.reg (c + 7)))) u1 u2 (iC (V + 1) Zi) :=
      op_ir' .lt (c + 9) 0 (c + 7) u1 _
        (by
          show (if (0 : ℤ) < u1.reg (c + 7) then 1 else 0) = _
          rw [a7, hfl]
          split_ifs <;> omega)
        (by omega) (by omega) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (n := 0) (by omega)) (by rw [a7]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
        (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
    have r3 : Runs (.ins (.op .add (.reg (c + 3)) (.reg (c + 3)) (.reg (c + 9)))) u2 u3 (iC (V + 1) Zi) :=
      op_rr' .add (c + 3) (c + 3) (c + 9) u2 _
        (by
          show u2.reg (c + 3) + u2.reg (c + 9) = _
          have hls := _root_.LinearQuerySynthesis.IBC.W1x.lg_step T j
          rw [← hL] at hls
          rw [b3, b9, hls, ← hfl]; push_cast; ring)
        (by omega) (by omega) (by omega) (by rw [b3]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
        (by rw [b9]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (by omega))
    have r : Runs (lgBody c) u u3 (iC (V + 1) Zi + (iC (V + 1) Zi + (iC (V + 1) Zi + 0))) :=
      r1.seq (r2.seq (r3.seq (Runs.skip u3)))
    rw [r.1]
    refine ⟨⟨by omega, ?_, ?_, ?_, hua, huo⟩, by have := r.2; omega⟩
    · rw [hu3, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu2, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), hu1, setReg_reg_self, hj1]
    · rw [hu3, setReg_reg_self, hj1]
    · intro r h3' h7' h9'
      rw [hu3, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ h3', hu2, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ h9', hu1, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ h7', hur r h3' h7' h9']
  have hI0 : I T t := by
    refine ⟨le_rfl, ?_, ?_, fun r _ _ _ => rfl, rfl, rfl⟩
    · rw [h7, Nat.sub_self, pow_zero, Nat.div_one]
    · rw [h3, Nat.sub_self]; simp
  obtain ⟨⟨_, _, hf3, hfr, hfa, hfo⟩, hc⟩ := _root_.LinearQuerySynthesis.IBC.W1x.rep_rule (c + 8) (lgBody c) t T h8 I (3 * iC (V + 1) Zi) hstep hI0
  refine ⟨_, ⟨rfl, hc.trans ?_⟩, ?_, hfr, hfa, hfo⟩
  · have a1 : acc (c + 8) T + 1 ≤ iC (V + 1) Zi := acc_le_iC (by omega) (by omega)
    have a2 : cN T 1 ≤ iC (V + 1) Zi := cN_le_iC Zi (by omega)
    have a3 : T * (cN T 1 + 3 * iC (V + 1) Zi) ≤ T * (4 * iC (V + 1) Zi) := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [hf3, Nat.sub_zero, min_eq_right hLT]

end W12nR

end IBC

end LinearQuerySynthesis
