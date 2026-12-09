import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.CodeH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Split

set_option autoImplicit false

/-! # The hinted ladder (rounds against a target `M` in `b+19`, from a start level `t₀` to the stop level `T_f`) -/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC

/-- **The hinted ladder invariant after `i` rounds**, from level `t₀`, stop level `T_f`, target `M`. -/
def LIH (b a t0 Tf M : ℕ) (i : ℕ) (s : St) : Prop :=
  s.reg (b + 13) = ((min (t0 + i) Tf : ℕ) : ℤ) ∧ s.reg (b + 11) = (2 : ℤ) ^ 2 ^ min (t0 + i) Tf ∧
    s.reg (b + 12) = (2 : ℤ) ^ min (t0 + i) Tf ∧ s.reg (b + 14) = (if t0 + i ≤ Tf then 1 else 0) ∧
    (∀ t ≤ min (t0 + i) Tf, s.arr a t = (2 : ℤ) ^ 2 ^ t) ∧ s.reg (b + 19) = (M : ℤ)

/-- The bounds of the hinted ladder. -/
structure LH (b a R t0 Tf M : ℕ) : Prop where
  hb : b + 30 < 2 ^ R
  ha : a + 2 < 2 ^ R
  hM : M < 2 ^ R
  hTf : Tf ≤ R
  ht0 : t0 ≤ Tf
  hlt : ∀ t, t0 ≤ t → t < Tf → 2 ^ t < M
  hge : M ≤ 2 ^ Tf

theorem szP (R t : ℕ) : ((2 : ℤ) ^ 2 ^ t).natAbs.size ≤ R + 2 * 2 ^ t + 2 := by rw [sz_pow2]; omega

/-- A squaring round. -/
theorem lH_sq {b a R t0 Tf M : ℕ} (F : LH b a R t0 Tf M) {i : ℕ} (hi : t0 + i < Tf) {s : St}
    (hI : LIH b a t0 Tf M i s) :
    LIH b a t0 Tf M (i + 1) ((ladBodyH b a).run s).val ∧
      ((ladBodyH b a).run s).cost ≤ 7 * U R (R + 2 * 2 ^ (t0 + i) + 2) := by
  obtain ⟨h13, h11, h12, h14, hL, h19⟩ := hI
  have hm : min (t0 + i) Tf = t0 + i := by omega
  have hm1 : min (t0 + (i + 1)) Tf = t0 + i + 1 := by omega
  rw [hm] at h13 h11 h12 hL
  have hiT : t0 + i ≤ Tf := by omega
  have hi1 : t0 + (i + 1) ≤ Tf := by omega
  simp only [hiT, ↓reduceIte] at h14
  have c2 : ¬ ((M : ℤ) ≤ (2 : ℤ) ^ (t0 + i)) := by
    rw [not_le]; exact_mod_cast F.hlt (t0 + i) (by omega) hi
  have hb := F.hb; have ha := F.ha; have hTR := F.hTf
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hm1]
    simp (disch := omega) only [ladBodyH, ladActH, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, opI_run, wrA_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h11, h12, h13, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
    push_cast; ring
  · rw [hm1]
    simp (disch := omega) only [ladBodyH, ladActH, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, opI_run, wrA_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h11, h12, h13, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
    exact pow_sq (t0 + i)
  · rw [hm1]
    simp (disch := omega) only [ladBodyH, ladActH, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, opI_run, wrA_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h11, h12, h13, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
    exact pow_dbl (t0 + i)
  · simp (disch := omega) only [ladBodyH, ladActH, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, opI_run, wrA_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h11, h12, h13, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, hi1]
  · rw [hm1]
    intro t ht
    simp (disch := omega) only [ladBodyH, ladActH, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, opI_run, wrA_run, sR_self, sR_ne, h11, h12, h13, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, toNat_add_one]
    rcases Nat.lt_or_ge t (t0 + i + 1) with h | h
    · rw [sA_self_ne _ _ _ (by omega)]; exact hL t (by omega)
    · rw [show t = t0 + i + 1 by omega, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self]; exact pow_sq (t0 + i)
  · simp (disch := omega) only [ladBodyH, ladActH, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, opI_run, wrA_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h11, h12, h13, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
  · have fP := szP R (t0 + i)
    have fP1 : ((2 : ℤ) ^ 2 ^ (t0 + i) * 2 ^ 2 ^ (t0 + i)).natAbs.size ≤ R + 2 * 2 ^ (t0 + i) + 2 := by
      rw [pow_sq, sz_pow2, pow_succ]; omega
    have hlt2 : t0 + i < 2 ^ (t0 + i) := Nat.lt_two_pow_self
    have fE : ((2 : ℤ) ^ (t0 + i)).natAbs.size ≤ R + 2 * 2 ^ (t0 + i) + 2 := by rw [sz_pow2]; omega
    have fM : ((M : ℤ)).natAbs.size ≤ R + 2 * 2 ^ (t0 + i) + 2 := by
      rw [sz_nat]; have := Nat.size_le.2 F.hM; omega
    have f0 : ((0 : ℤ)).natAbs.size ≤ R + 2 * 2 ^ (t0 + i) + 2 := by simp
    have f1 : ((1 : ℤ)).natAbs.size ≤ R + 2 * 2 ^ (t0 + i) + 2 := by simp
    have fi : ((t0 + i : ℕ) : ℤ).natAbs.size ≤ R + 2 * 2 ^ (t0 + i) + 2 := by
      rw [sz_nat]; have := size_le_self (t0 + i); omega
    have fi1 : (((t0 + i : ℕ) : ℤ) + 1).natAbs.size ≤ R + 2 * 2 ^ (t0 + i) + 2 := by
      have : (((t0 + i : ℕ) : ℤ) + 1) = ((t0 + i + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, sz_nat]; have := size_le_self (t0 + i + 1); omega
    have hok : Ok R (R + 2 * 2 ^ (t0 + i) + 2) (ladBodyH b a) s := by
      simp (disch := omega) only [Ok, ladBodyH, ladActH, ladSq, Prog.seqs, Arg.val, Arg.cost, opR_run, opI_run,
          sR_self, sR_ne, h11, h12, h13, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, and_true]
      repeat' apply And.intro
      all_goals first
        | (apply ok_opR <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [sR_ne, h11, h12, h19]; assumption))
        | (apply ok_opI <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [sR_ne, h13]; assumption) | assumption)
        | (apply ok_wrA <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [sR_self, sR_ne]; assumption))
        | exact acc1_le (nsz (by omega)) (by assumption)
    have hsz : sz (ladBodyH b a) = 7 := rfl
    exact (ok_cost _ s hok).trans (by rw [hsz])

/-- The stopping round (`t₀ + i = T_f`, `M ≤ 2^T_f`). -/
theorem lH_stop {b a R t0 Tf M : ℕ} (F : LH b a R t0 Tf M) {i : ℕ} (hi : t0 + i = Tf) {s : St}
    (hI : LIH b a t0 Tf M i s) :
    LIH b a t0 Tf M (i + 1) ((ladBodyH b a).run s).val ∧
      ((ladBodyH b a).run s).cost ≤ 7 * U R (R + 2 * 2 ^ (t0 + i) + 2) := by
  obtain ⟨h13, h11, h12, h14, hL, h19⟩ := hI
  have hm : min (t0 + i) Tf = t0 + i := by omega
  have hm1 : min (t0 + (i + 1)) Tf = t0 + i := by omega
  rw [hm] at h13 h11 h12 hL
  have hiT : t0 + i ≤ Tf := by omega
  have hn : ¬ (t0 + (i + 1) ≤ Tf) := by omega
  simp only [hiT, ↓reduceIte] at h14
  have c2 : (M : ℤ) ≤ (2 : ℤ) ^ (t0 + i) := by rw [hi]; exact_mod_cast F.hge
  have hb := F.hb; have ha := F.ha; have hTR := F.hTf
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hm1]
    simp (disch := omega) only [ladBodyH, ladActH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, mvI_run, sR_self, sR_ne, h12, h13, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero,
      not_false_eq_true]
  · rw [hm1]
    simp (disch := omega) only [ladBodyH, ladActH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, mvI_run, sR_self, sR_ne, h11, h12, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero,
      not_false_eq_true]
  · rw [hm1]
    simp (disch := omega) only [ladBodyH, ladActH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, mvI_run, sR_self, sR_ne, h12, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero,
      not_false_eq_true]
  · simp (disch := omega) only [ladBodyH, ladActH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val, opR_run,
      mvI_run, sR_self, h12, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, hn]
  · rw [hm1]
    intro t ht
    simp (disch := omega) only [ladBodyH, ladActH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val, opR_run,
        mvI_run, sR_self, sR_arr, h12, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    exact hL t ht
  · simp (disch := omega) only [ladBodyH, ladActH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, mvI_run, sR_self, sR_ne, h12, h14, h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero,
      not_false_eq_true]
  · have hlt2 : t0 + i < 2 ^ (t0 + i) := Nat.lt_two_pow_self
    have fE : ((2 : ℤ) ^ (t0 + i)).natAbs.size ≤ R + 2 * 2 ^ (t0 + i) + 2 := by rw [sz_pow2]; omega
    have fM : ((M : ℤ)).natAbs.size ≤ R + 2 * 2 ^ (t0 + i) + 2 := by
      rw [sz_nat]; have := Nat.size_le.2 F.hM; omega
    have f0 : ((0 : ℤ)).natAbs.size ≤ R + 2 * 2 ^ (t0 + i) + 2 := by simp
    have f1 : ((1 : ℤ)).natAbs.size ≤ R + 2 * 2 ^ (t0 + i) + 2 := by simp
    have hok : Ok R (R + 2 * 2 ^ (t0 + i) + 2) (ladBodyH b a) s := by
      simp (disch := omega) only [Ok, ladBodyH, ladActH, Prog.seqs, Arg.val, Arg.cost, opR_run, sR_self, h12, h14,
          h19, Op.app, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, and_true]
      repeat' apply And.intro
      all_goals first
        | (apply ok_opR <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [h12, h19]; assumption))
        | (apply ok_mvI <;> first | exact nsz (by omega) | assumption)
        | exact acc1_le (nsz (by omega)) (by assumption)
    have hsz : sz (ladBodyH b a) = 7 := rfl
    exact (ok_cost _ s hok).trans (by rw [hsz])

/-- An idle round (`go = 0`): nothing changes. -/
theorem lH_idle {b a R : ℕ} (hb : b + 30 < 2 ^ R) {s : St} (h14 : s.reg (b + 14) = 0) :
    ((ladBodyH b a).run s).val = s ∧ ((ladBodyH b a).run s).cost ≤ 7 * U R R := by
  refine ⟨by simp only [ladBodyH, ite_val, Arg.val, h14, ne_eq, not_true_eq_false, ↓reduceIte, skip_val], ?_⟩
  have hok : Ok R R (ladBodyH b a) s := by
    simp only [Ok, ladBodyH, Arg.val, Arg.cost, h14, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
    exact acc1_le (nsz (by omega)) (by simp)
  have hsz : sz (ladBodyH b a) = 7 := rfl
  exact (ok_cost _ s hok).trans (by rw [hsz])

/-- **One round.** -/
theorem lH_step {b a R t0 Tf M : ℕ} (F : LH b a R t0 Tf M) {i : ℕ} {s : St}
    (hI : LIH b a t0 Tf M i s) :
    LIH b a t0 Tf M (i + 1) ((ladBodyH b a).run s).val ∧
      ((ladBodyH b a).run s).cost ≤
        (if t0 + i ≤ Tf then 7 * U R (R + 2 * 2 ^ (t0 + i) + 2) else 7 * U R R) := by
  rcases Nat.lt_trichotomy (t0 + i) Tf with h | h | h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h.le)]; exact lH_sq F h hI
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h.le)]; exact lH_stop F h hI
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    have h14 := hI.2.2.2.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at h14
    obtain ⟨v1, c1⟩ := lH_idle (a := a) F.hb h14
    rw [v1]
    refine ⟨?_, c1⟩
    obtain ⟨h13, h11, h12, _, hL, h19⟩ := hI
    have hm : min (t0 + (i + 1)) Tf = min (t0 + i) Tf := by omega
    refine ⟨by rw [hm]; exact h13, by rw [hm]; exact h11, by rw [hm]; exact h12, ?_, by rw [hm]; exact hL, h19⟩
    rw [h14, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem sum_four_lt (n : ℕ) : 3 * ∑ t ∈ Finset.range n, 4 ^ t < 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sum_shift_le (m c t0 Tf Y : ℕ) (X : ℕ → ℕ) :
    ∑ j ∈ Finset.range m, (c + (if t0 + (0 + j) ≤ Tf then X (t0 + (0 + j)) else Y)) ≤
      m * (c + Y) + ∑ t ∈ Finset.range (Tf + 1), X t := by
  calc ∑ j ∈ Finset.range m, (c + (if t0 + (0 + j) ≤ Tf then X (t0 + (0 + j)) else Y))
      ≤ ∑ j ∈ Finset.range m, ((c + Y) + (if t0 + j ≤ Tf then X (t0 + j) else 0)) :=
        Finset.sum_le_sum fun j _ => by rw [zero_add]; split <;> omega
    _ = ∑ j ∈ Finset.range m, (c + Y) + ∑ j ∈ Finset.range m, (if t0 + j ≤ Tf then X (t0 + j) else 0) :=
        Finset.sum_add_distrib
    _ ≤ m * (c + Y) + ∑ t ∈ Finset.range (Tf + 1), X t := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        apply Nat.add_le_add_left
        rw [← Finset.sum_filter]
        calc ∑ j ∈ (Finset.range m).filter (fun j => t0 + j ≤ Tf), X (t0 + j)
            = ∑ t ∈ ((Finset.range m).filter (fun j => t0 + j ≤ Tf)).map (addLeftEmbedding t0), X t := by
              rw [Finset.sum_map]; rfl
          _ ≤ ∑ t ∈ Finset.range (Tf + 1), X t := by
              apply Finset.sum_le_sum_of_subset
              intro t ht
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range, addLeftEmbedding_apply] at ht
              obtain ⟨j, ⟨_, hj⟩, rfl⟩ := ht
              simp only [Finset.mem_range]; omega

/-- The rounds of one ladder loop cost `≤ 14 (T_f + 1) U_s + 1792 · 4^T_f` beyond the idle charge. -/
theorem ladH_geo (R Tf : ℕ) :
    ∑ t ∈ Finset.range (Tf + 1), 7 * U R (R + 2 * 2 ^ t + 2) ≤ 14 * (Tf + 1) * U R (R + 2) + 1792 * 4 ^ Tf := by
  have h1 : ∀ t ∈ Finset.range (Tf + 1), 7 * U R (R + 2 * 2 ^ t + 2) ≤ 14 * U R (R + 2) + 896 * 4 ^ t := by
    intro t _
    have := U_split R (2 ^ t)
    have e : (2 ^ t) ^ 2 = 4 ^ t := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e] at this
    omega
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
  have := sum_four_lt (Tf + 1)
  rw [pow_succ] at this
  have e2 : (Tf + 1) * (14 * U R (R + 2)) = 14 * (Tf + 1) * U R (R + 2) := by ring
  omega

/-- **One hinted ladder loop** (active start): after `W + 1` rounds the ladder stands at `T_f`. -/
theorem ladderH_spec {b a R t0 Tf M W : ℕ} (F : LH b a R t0 Tf M) (hW : W + 1 < 2 ^ R)
    {s : St} (h0 : LIH b a t0 Tf M 0 s) (h16 : s.reg (b + 16) = ((W + 1 : ℕ) : ℤ)) :
    LIH b a t0 Tf M (W + 1) ((ladderH b a).run s).val ∧
      ((ladderH b a).run s).cost ≤
        U R R + (W + 1) * (U R R + 7 * U R R) + (14 * (Tf + 1) * U R (R + 2) + 1792 * 4 ^ Tf) := by
  rw [ladderH, rep_val, rep_cost, h16, Int.toNat_natCast]
  obtain ⟨i1, i2⟩ := iter_idx (ladBodyH b a).run (cN (W + 1) 1) (LIH b a t0 Tf M)
    (fun i => if t0 + i ≤ Tf then 7 * U R (R + 2 * 2 ^ (t0 + i) + 2) else 7 * U R R) (W + 1) 0 s h0
    (fun j t _ _ ht => lH_step F ht)
  rw [zero_add] at i1
  refine ⟨i1, ?_⟩
  have hb := F.hb
  have e1 : acc (b + 16) ((W + 1 : ℕ) : ℤ) + 1 ≤ U R R := acc1_le (nsz (by omega)) (by rw [sz_nat]; exact nsz hW)
  have e2 : cN (W + 1) 1 ≤ U R R := cN_le_U (nsz hW)
  have e3 := sum_shift_le (W + 1) (cN (W + 1) 1) t0 Tf (7 * U R R) (fun t => 7 * U R (R + 2 * 2 ^ t + 2))
  have e4 : (W + 1) * (cN (W + 1) 1 + 7 * U R R) ≤ (W + 1) * (U R R + 7 * U R R) := by gcongr
  have e5 := ladH_geo R Tf
  omega

/-- **An idle hinted ladder loop** (`go = 0`): nothing changes. -/
theorem ladderH_idle {b a R W : ℕ} (hb : b + 30 < 2 ^ R) (hW : W + 1 < 2 ^ R) {s : St}
    (h14 : s.reg (b + 14) = 0) (h16 : s.reg (b + 16) = ((W + 1 : ℕ) : ℤ)) :
    ((ladderH b a).run s).val = s ∧ ((ladderH b a).run s).cost ≤ U R R + (W + 1) * (U R R + 7 * U R R) := by
  rw [ladderH, rep_val, rep_cost, h16, Int.toNat_natCast]
  obtain ⟨i1, i2⟩ := iter_idx (ladBodyH b a).run (cN (W + 1) 1) (fun _ t => t = s) (fun _ => 7 * U R R)
    (W + 1) 0 s rfl (fun j t _ _ ht => by subst ht; exact lH_idle (a := a) hb h14)
  refine ⟨i1, ?_⟩
  have e1 : acc (b + 16) ((W + 1 : ℕ) : ℤ) + 1 ≤ U R R := acc1_le (nsz (by omega)) (by rw [sz_nat]; exact nsz hW)
  have e2 : cN (W + 1) 1 ≤ U R R := cN_le_U (nsz hW)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at i2
  have e4 : (W + 1) * (cN (W + 1) 1 + 7 * U R R) ≤ (W + 1) * (U R R + 7 * U R R) := by gcongr
  omega

end CstW12a

end IBC

end LinearQuerySynthesis
