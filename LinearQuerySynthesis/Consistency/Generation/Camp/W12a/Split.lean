import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Ladder

set_option autoImplicit false

/-!  # Phases (2) and (3), `x = c mod P_T` and the in-place split into bits -/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC

theorem cast_dbl (u : ℕ) : (u : ℤ) + u = ((2 * u : ℕ) : ℤ) := by push_cast; ring
theorem cast_add1 (m : ℕ) : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring

theorem div_pow_cast (y L : ℕ) : (y : ℤ) / (2 : ℤ) ^ L = ((y / 2 ^ L : ℕ) : ℤ)  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Prm.cast_div_pow, *]
theorem mod_pow_cast (y L : ℕ) : (y : ℤ) % (2 : ℤ) ^ L = ((y % 2 ^ L : ℕ) : ℤ) := by push_cast; rfl

theorem szN {m n V : ℕ} (h : m < 2 ^ n) (hn : n ≤ V) : ((m : ℤ)).natAbs.size ≤ V := by
  rw [sz_nat]; exact (Nat.size_le.2 h).trans hn

/-- **The inner invariant** after `n` of the `N` splits of level `L` (chunks of `2L` bits into `L` bits). -/
def II (b a x L N i T : ℕ) (n : ℕ) (s : St) : Prop :=
  s.reg (b + 23) = ((N - n : ℕ) : ℤ) ∧ s.reg (b + 22) = (2 : ℤ) ^ L ∧
    (∀ u < N - n, s.arr (a + 1) u = ((chunk x (2 * L) u : ℕ) : ℤ)) ∧
    (∀ u, N - n ≤ u → u < N → s.arr (a + 1) (2 * u) = ((chunk x L (2 * u) : ℕ) : ℤ) ∧
      s.arr (a + 1) (2 * u + 1) = ((chunk x L (2 * u + 1) : ℕ) : ℤ)) ∧
    s.reg (b + 21) = (i : ℤ) ∧ s.reg (b + 24) = ((N : ℕ) : ℤ) ∧ (∀ t ≤ T, s.arr a t = (2 : ℤ) ^ 2 ^ t)

/-- **One split** `A[2u] := A[u] mod 2^L`, `A[2u+1] := A[u] div 2^L`. -/
theorem inner_step {b a R x L N i T n : ℕ} (hb : b + 30 < 2 ^ R) (ha : a + 2 < 2 ^ R) (hL : 1 ≤ L)
    (hNR : 2 * N < 2 ^ (R + 1)) (hn : n < N) {s : St} (hI : II b a x L N i T n s) :
    II b a x L N i T (n + 1) ((inner b a).run s).val ∧
      ((inner b a).run s).cost ≤ 8 * U R (R + 2 * L + 2) := by
  obtain ⟨h23, h22, hD, hE, h21, h24, hLad⟩ := hI
  have hu : ((N - n : ℕ) : ℤ) - 1 = ((N - n - 1 : ℕ) : ℤ) := by omega
  have hu1 : N - (n + 1) = N - n - 1 := by omega
  have hy := hD (N - n - 1) (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp (disch := omega) only [inner, Prog.seqs, run_seq_val, skip_val, opR_run, opI_run, rdA_run, wrA_run,
      sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_arr, h23, hu, hu1, Op.app]
  · simp (disch := omega) only [inner, Prog.seqs, run_seq_val, skip_val, opR_run, opI_run, rdA_run, wrA_run,
      sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_arr, h22]
  · intro u hu'
    simp (disch := omega) only [inner, Prog.seqs, run_seq_val, skip_val, opR_run, opI_run, rdA_run, wrA_run,
      sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_arr, sA_self_ne, h23, hu, Int.toNat_natCast, cast_dbl, cast_add1, Op.app]
    exact hD u (by omega)
  · intro u hu1' hu2
    rcases Nat.eq_or_lt_of_le (show N - n - 1 ≤ u by omega) with h | h
    · subst h
      simp (disch := omega) only [inner, Prog.seqs, run_seq_val, skip_val, opR_run, opI_run, rdA_run, wrA_run,
        sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_arr, sA_self_ne, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self, h23, h22, hu, Int.toNat_natCast, cast_dbl,
        cast_add1, Op.app, hy, div_pow_cast, mod_pow_cast, chunk_lo, chunk_hi, and_self]
    · simp (disch := omega) only [inner, Prog.seqs, run_seq_val, skip_val, opR_run, opI_run, rdA_run, wrA_run,
        sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_arr, sA_self_ne, h23, hu, Int.toNat_natCast, cast_dbl, cast_add1, Op.app]
      exact hE u (by omega) hu2
  · simp (disch := omega) only [inner, Prog.seqs, run_seq_val, skip_val, opR_run, opI_run, rdA_run, wrA_run,
      sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_arr, h21]
  · simp (disch := omega) only [inner, Prog.seqs, run_seq_val, skip_val, opR_run, opI_run, rdA_run, wrA_run,
      sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_arr, h24]
  · intro t ht
    simp (disch := omega) only [inner, Prog.seqs, run_seq_val, skip_val, opR_run, opI_run, rdA_run, wrA_run,
      sR_self, sR_ne, sA_reg, sR_arr, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other]
    exact hLad t ht
  · have hok : Ok R (R + 2 * L + 2) (inner b a) s := by
      simp (disch := omega) only [Ok, inner, Prog.seqs, opR_run, opI_run, rdA_run, wrA_run, sR_self, sR_ne,
        _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_arr, h23, h22, hu, Int.toNat_natCast, cast_dbl, cast_add1, Op.app, hy, div_pow_cast,
        mod_pow_cast, chunk_lo, chunk_hi, and_true]
      repeat' apply And.intro
      all_goals first | apply ok_opR | apply ok_opI | apply ok_rdA | apply ok_wrA
      all_goals first
        | exact nsz (by omega)
        | (simp only [Int.natAbs_one, Nat.size_one]; omega)
        | (simp (disch := omega) only [sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_arr, h23, h22, Int.toNat_natCast, hy]
           first
             | exact szN (chunk_lt _ _ _) (by omega)
             | exact szN (n := R + 1) (by omega) (by omega)
             | (rw [sz_pow2]; omega))
    have hsz : sz (inner b a) = 8 := rfl
    exact (ok_cost _ s hok).trans (by rw [hsz])

/-- **The outer invariant** after `ℓ` levels: `2^ℓ` chunks of `2^(T-ℓ)` bits. -/
def OI (b a x T : ℕ) (ℓ : ℕ) (s : St) : Prop :=
  s.reg (b + 21) = ((T - ℓ : ℕ) : ℤ) ∧ s.reg (b + 24) = ((2 ^ ℓ : ℕ) : ℤ) ∧
    (∀ u < 2 ^ ℓ, s.arr (a + 1) u = ((chunk x (2 ^ (T - ℓ)) u : ℕ) : ℤ)) ∧
    (∀ t ≤ T, s.arr a t = (2 : ℤ) ^ 2 ^ t)

theorem U_split (R L : ℕ) : U R (R + 2 * L + 2) ≤ 2 * U R (R + 2) + 128 * L ^ 2 := by
  unfold U; nlinarith [sq_nonneg ((2 * R + 3 : ℤ) - 2 * L)]

/-- **One level of the split.** -/
theorem outer_step {b a R x T ℓ : ℕ} (hb : b + 30 < 2 ^ R) (ha : a + 2 < 2 ^ R) (hℓ : ℓ < T)
    (hTR : 2 ^ T < 2 ^ (R + 1)) {s : St} (hO : OI b a x T ℓ s) :
    OI b a x T (ℓ + 1) ((outer b a).run s).val ∧
      ((outer b a).run s).cost ≤ 4 * U R (R + 2) + U R (R + 2 * 2 ^ (T - ℓ - 1) + 2) +
        2 ^ ℓ * (U R (R + 2) + 8 * U R (R + 2 * 2 ^ (T - ℓ - 1) + 2)) := by
  obtain ⟨h21, h24, hD, hLad⟩ := hO
  set i := T - ℓ - 1 with hi
  set N := 2 ^ ℓ with hN
  have hN2 : 2 * N ≤ 2 ^ T := by
    rw [hN, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hNR : 2 * N < 2 ^ (R + 1) := by omega
  have hTl : 2 ^ (T - ℓ) = 2 * 2 ^ i := by rw [← pow_succ']; congr 1; omega
  have hs1 : ((T - ℓ : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
  have hT2 : T < 2 ^ T := Nat.lt_two_pow_self
  have h2N : 2 ^ (ℓ + 1) = 2 * N := by rw [hN, pow_succ']
  -- the first three instructions
  set s3 := ((mvR (b + 23) (b + 24)).run ((rdA (b + 22) a (b + 21)).run
    ((opI .sub (b + 21) (b + 21) 1).run s).val).val).val with hs3
  have r21 : s3.reg (b + 21) = (i : ℤ) := by
    simp (disch := omega) only [hs3, mvR_run, rdA_run, opI_run, sR_self, sR_ne, h21, Op.app, hs1]
  have r22 : s3.reg (b + 22) = (2 : ℤ) ^ 2 ^ i := by
    simp (disch := omega) only [hs3, mvR_run, rdA_run, opI_run, sR_self, sR_ne, sR_arr, h21, Op.app, hs1,
      Int.toNat_natCast]
    exact hLad i (by omega)
  have r23 : s3.reg (b + 23) = ((N : ℕ) : ℤ) := by
    simp (disch := omega) only [hs3, mvR_run, rdA_run, opI_run, sR_self, sR_ne, h24]
  have r24 : s3.reg (b + 24) = ((N : ℕ) : ℤ) := by
    simp (disch := omega) only [hs3, mvR_run, rdA_run, opI_run, sR_self, sR_ne, h24]
  have rA : s3.arr = s.arr := by simp only [hs3, mvR_run, rdA_run, opI_run, sR_arr]
  have c3 : ((opI .sub (b + 21) (b + 21) 1).run s).cost + (((rdA (b + 22) a (b + 21)).run
      ((opI .sub (b + 21) (b + 21) 1).run s).val).cost + ((mvR (b + 23) (b + 24)).run ((rdA (b + 22) a (b + 21)).run
      ((opI .sub (b + 21) (b + 21) 1).run s).val).val).cost) ≤
      2 * U R (R + 2) + U R (R + 2 * 2 ^ i + 2) := by
    have k1 : ((opI .sub (b + 21) (b + 21) 1).run s).cost ≤ U R (R + 2) := by
      apply opI_cost (nsz (by omega)) (nsz (by omega))
      · rw [h21]; exact szN (n := R + 1) (by omega) (by omega)
      · simp
    have k2 : ((rdA (b + 22) a (b + 21)).run ((opI .sub (b + 21) (b + 21) 1).run s).val).cost ≤
        U R (R + 2 * 2 ^ i + 2) := by
      apply rdA_cost (nsz (by omega)) (nsz (by omega)) (nsz (by omega))
      · simp (disch := omega) only [opI_run, sR_self, h21, Op.app, hs1]
        exact szN (n := R + 1) (by omega) (by omega)
      · simp (disch := omega) only [opI_run, sR_self, sR_arr, h21, Op.app, hs1, Int.toNat_natCast]
        rw [hLad i (by omega), sz_pow2]; omega
    have k3 : ((mvR (b + 23) (b + 24)).run ((rdA (b + 22) a (b + 21)).run
        ((opI .sub (b + 21) (b + 21) 1).run s).val).val).cost ≤ U R (R + 2) := by
      apply mvR_cost (nsz (by omega)) (nsz (by omega))
      simp (disch := omega) only [opI_run, rdA_run, sR_ne, h24]
      exact szN (n := R + 1) (by omega) (by omega)
    omega
  -- the inner loop
  have hII0 : II b a x (2 ^ i) N i T 0 s3 := by
    refine ⟨by rw [r23]; simp, r22, fun u hu => ?_, fun u h1 h2 => by omega, r21, r24, fun t ht => ?_⟩
    · rw [rA, hD u (by omega), hTl]
    · rw [rA]; exact hLad t ht
  have hL1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  obtain ⟨i1, i2⟩ := iter_idx (inner b a).run (cN N 1) (II b a x (2 ^ i) N i T) (fun _ => 8 * U R (R + 2 * 2 ^ i + 2))
    N 0 s3 hII0 (fun j t _ hj ht => inner_step hb ha hL1 hNR (by omega) ht)
  rw [zero_add] at i1
  set s4 := (iter (inner b a).run (cN N 1) N s3).val with hs4
  obtain ⟨g23, g22, gD, gE, g21, g24, gLad⟩ := i1
  -- the whole level
  have hrun : (outer b a).run s = ⟨((opR .add (b + 24) (b + 24) (b + 24)).run s4).val,
      ((opI .sub (b + 21) (b + 21) 1).run s).cost + (((rdA (b + 22) a (b + 21)).run
      ((opI .sub (b + 21) (b + 21) 1).run s).val).cost + (((mvR (b + 23) (b + 24)).run ((rdA (b + 22) a (b + 21)).run
      ((opI .sub (b + 21) (b + 21) 1).run s).val).val).cost + ((acc (b + 24) (s3.reg (b + 24)) + 1 +
        (iter (inner b a).run (cN N 1) N s3).cost) + (((opR .add (b + 24) (b + 24) (b + 24)).run s4).cost + 0))))⟩ := by
    have e : (s3.reg (b + 24)).toNat = N := by rw [r24, Int.toNat_natCast]
    simp only [outer, Prog.seqs, Prog.run, ← hs3, Arg.val, Arg.cost, e, ← hs4]
    rfl
  rw [hrun]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp (disch := omega) only [opR_run, sR_ne, g21]
    exact_mod_cast (show i = T - (ℓ + 1) by omega)
  · simp only [opR_run, sR_self, g24, Op.app, cast_dbl]; congr 1; rw [hN, pow_succ']
  · intro w hw
    simp only [opR_run, sR_arr]
    have hw' : T - (ℓ + 1) = i := by omega
    rw [hw']
    rcases Nat.even_or_odd' w with ⟨u, rfl | rfl⟩
    · exact (gE u (by omega) (by omega)).1
    · exact (gE u (by omega) (by omega)).2
  · intro t ht; simp only [opR_run, sR_arr]; exact gLad t ht
  · have k4 : acc (b + 24) (s3.reg (b + 24)) + 1 ≤ U R (R + 2) := by
      rw [r24]; exact acc1_le (nsz (by omega)) (szN (n := R + 1) (by omega) (by omega))
    have k5 : ((opR .add (b + 24) (b + 24) (b + 24)).run s4).cost ≤ U R (R + 2) := by
      apply opR_cost (nsz (by omega)) (nsz (by omega)) (nsz (by omega)) <;>
        (rw [g24]; exact szN (n := R + 1) (by omega) (by omega))
    have k6 : (iter (inner b a).run (cN N 1) N s3).cost ≤ N * (U R (R + 2) + 8 * U R (R + 2 * 2 ^ i + 2)) := by
      refine i2.trans ?_
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hRR : 2 ^ (R + 1) ≤ 2 ^ (R + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : cN N 1 ≤ U R (R + 2) := cN_le_U (Nat.size_le.2 (by omega))
      gcongr
    simp only []
    linarith

/-- **Phase (3)**: the `T` levels of the split. -/
theorem split_run {b a R x T : ℕ} (hb : b + 30 < 2 ^ R) (ha : a + 2 < 2 ^ R) (hTR : 2 ^ T < 2 ^ (R + 1))
    {s : St} (hO : OI b a x T 0 s) (h13 : s.reg (b + 13) = (T : ℤ)) :
    OI b a x T T ((split b a).run s).val ∧
      ((split b a).run s).cost ≤ U R (R + 2) + ∑ j ∈ Finset.range T, (cN T 1 + (4 * U R (R + 2) +
        U R (R + 2 * 2 ^ (T - j - 1) + 2) + 2 ^ j * (U R (R + 2) + 8 * U R (R + 2 * 2 ^ (T - j - 1) + 2)))) := by
  rw [split, rep_val, rep_cost, h13, Int.toNat_natCast]
  obtain ⟨i1, i2⟩ := iter_idx (outer b a).run (cN T 1) (OI b a x T) (fun j => 4 * U R (R + 2) +
    U R (R + 2 * 2 ^ (T - j - 1) + 2) + 2 ^ j * (U R (R + 2) + 8 * U R (R + 2 * 2 ^ (T - j - 1) + 2))) T 0 s hO
    (fun j t _ hj ht => outer_step hb ha (by omega) hTR ht)
  rw [zero_add] at i1
  refine ⟨i1, ?_⟩
  have hTR' : T < 2 ^ (R + 1) := lt_of_lt_of_le Nat.lt_two_pow_self hTR.le
  have k : acc (b + 13) (T : ℤ) + 1 ≤ U R (R + 2) := acc1_le (nsz (by omega)) (szN (n := R + 1) hTR' (by omega))
  simp only [zero_add] at i2
  omega

/-- The split costs at most `(6T + 19·2^T + 1) U_s + 1152 T 4^T`. -/
theorem split_sum_le (R T : ℕ) (hTR : T < 2 ^ (R + 1)) :
    ∑ j ∈ Finset.range T, (cN T 1 + (4 * U R (R + 2) + U R (R + 2 * 2 ^ (T - j - 1) + 2) +
        2 ^ j * (U R (R + 2) + 8 * U R (R + 2 * 2 ^ (T - j - 1) + 2)))) ≤
      (5 * T + 19 * 2 ^ T) * U R (R + 2) + 1152 * T * 4 ^ T := by
  have hRR : 2 ^ (R + 1) ≤ 2 ^ (R + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : cN T 1 ≤ U R (R + 2) := cN_le_U (Nat.size_le.2 (by omega))
  calc ∑ j ∈ Finset.range T, (cN T 1 + (4 * U R (R + 2) + U R (R + 2 * 2 ^ (T - j - 1) + 2) +
        2 ^ j * (U R (R + 2) + 8 * U R (R + 2 * 2 ^ (T - j - 1) + 2))))
      ≤ ∑ j ∈ Finset.range T, (5 * U R (R + 2) + 19 * U R (R + 2) * 2 ^ j + 1152 * 4 ^ T) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        have u1 := U_split R (2 ^ (T - j - 1))
        have p1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have p2 : 2 ^ j * (2 ^ (T - j - 1)) ^ 2 ≤ 4 ^ T := by
          rw [← pow_mul, show 4 ^ T = 2 ^ (2 * T) by rw [pow_mul]; norm_num, ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have q1 : U R (R + 2 * 2 ^ (T - j - 1) + 2) ≤ 2 ^ j * U R (R + 2 * 2 ^ (T - j - 1) + 2) :=
          Nat.le_mul_of_pos_left _ (by omega)
        have q2 : 2 ^ j * U R (R + 2 * 2 ^ (T - j - 1) + 2) ≤
            2 ^ j * (2 * U R (R + 2)) + 128 * (2 ^ j * (2 ^ (T - j - 1)) ^ 2) := by
          have := Nat.mul_le_mul_left (2 ^ j) u1
          nlinarith
        nlinarith
    _ = 5 * T * U R (R + 2) + 19 * U R (R + 2) * ∑ j ∈ Finset.range T, 2 ^ j + 1152 * T * 4 ^ T := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
          smul_eq_mul, smul_eq_mul, Finset.mul_sum]
        ring
    _ ≤ (5 * T + 19 * 2 ^ T) * U R (R + 2) + 1152 * T * 4 ^ T := by
        have := sum_two_pow_lt T
        have : 19 * U R (R + 2) * ∑ j ∈ Finset.range T, 2 ^ j ≤ 19 * U R (R + 2) * 2 ^ T :=
          Nat.mul_le_mul_left _ this.le
        nlinarith

end CstW12a

end IBC

end LinearQuerySynthesis
