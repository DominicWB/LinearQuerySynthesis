import LinearQuerySynthesis.Consistency.TerminalRows.W5q.AngStep
set_option autoImplicit false

/-!
`angT` (parameters `prec, n`) pushes the powers `2^0, …, 2^{prec+1}` on the heap, then for
`K = 0, …, n - 1` writes `[rreZ prec K, rimZ prec K]`: `[2^prec, 0]`, `[-2^prec, 0]`, then the
half-angle pair `[C_{K-2}, S_{K-2}]` (recomputed from `(0, 2^prec)` for each `K`, `K - 2` steps of
`O(prec)` work each). By `rre_eq`, `rim_eq` these are `AngC.rre prec K`, `AngC.rim prec K`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5q

open Exec Gen

/-- **The body of the output loop** (depth `5`: `prec, n` at `0, 1`, the table address `a` at `2`,
`prec + 1` at `3`, `K` at `4`). -/
def angOutB : LProg :=
  .bind .add (.var 2) (.var 0) <| .hget (.var 5) <| .bind .lt (.var 4) (.lit 2) <|
    .ite (.var 7)
      (.bind .eq (.var 4) (.lit 0) <|
        .ite (.var 8) (.seq (.out (.var 6)) (.out (.lit 0)))
          (.bind .sub (.lit 0) (.var 6) <| .seq (.out (.var 9)) (.out (.lit 0))))
      (.bind .sub (.var 4) (.lit 2) <| haOutQ 9 (.var 8) (.var 0) (.var 2))

/-- **The twin of the angle constants** (parameters `prec, n`). -/
def angT : LProg :=
  .hlen <| .bind .add (.var 0) (.lit 1) <| .seq (powTabP 4 (.var 3)) <| .loop (.var 1) angOutB

/-- The work bound of one loop step. -/
def Wo (prec n : ℕ) : ℕ := 27 + n * (44 + 17 * prec)

/-- The work bound of the twin. -/
def W0 (prec n : ℕ) : ℕ := 2 + (4 + (prec + 1) * 9) + (2 + n * (Wo prec n + 2))

section Out

variable (prec n a : ℕ)

theorem out_spec (K : ℕ) (hK : K < n) (m : Mem) (hq : PowTab a (prec + 1) m.heap) :
    (angOutB.run [(prec : ℤ), (n : ℤ), (a : ℤ), (prec : ℤ) + 1, (K : ℤ)] m).buf =
        m.buf ++ [rreZ prec K, rimZ prec K] ∧
      angOutB.work [(prec : ℤ), (n : ℤ), (a : ℤ), (prec : ℤ) + 1, (K : ℤ)] m ≤ Wo prec n := by
  have e1 : ((a : ℤ) + (prec : ℤ)).toNat = a + prec := by omega
  have p0 := hq.2 prec (by omega)
  have hkm : (K - 2) * (44 + 17 * prec) ≤ n * (44 + 17 * prec) := Nat.mul_le_mul_right _ (by omega)
  rcases Nat.lt_or_ge K 2 with h2 | h2
  · have hK2 : (K : ℤ) < 2 := by exact_mod_cast h2
    interval_cases K
    · simp only [angOutB, LProg.run, LProg.work, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, e1, p0]
      simp [rreZ, rimZ, Wo]
      omega
    · simp only [angOutB, LProg.run, LProg.work, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, e1, p0]
      simp [rreZ, rimZ, Wo]
      omega
  · have hK2 : ¬ (K : ℤ) < 2 := by omega
    have hk : (Atom.var 8).ev [(prec : ℤ), (n : ℤ), (a : ℤ), (prec : ℤ) + 1, (K : ℤ), (a : ℤ) + (prec : ℤ),
        2 ^ prec, 0, (K : ℤ) - 2] = ((K - 2 : ℕ) : ℤ) := by
      simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]; omega
    obtain ⟨o1, o2⟩ := haOutQ_spec (env := [(prec : ℤ), (n : ℤ), (a : ℤ), (prec : ℤ) + 1, (K : ℤ),
        (a : ℤ) + (prec : ℤ), 2 ^ prec, 0, (K : ℤ) - 2]) (ak := .var 8) (ab := .var 0) (aT := .var 2)
      (k := K - 2) (b := prec) (a := a) (T := prec + 1)
      (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp [Atom.WS]) hk (by simp) (by simp) le_rfl hq
    have er : angOutB.run [(prec : ℤ), (n : ℤ), (a : ℤ), (prec : ℤ) + 1, (K : ℤ)] m =
        (haOutQ 9 (.var 8) (.var 0) (.var 2)).run [(prec : ℤ), (n : ℤ), (a : ℤ), (prec : ℤ) + 1, (K : ℤ),
          (a : ℤ) + (prec : ℤ), 2 ^ prec, 0, (K : ℤ) - 2] m := by
      simp only [angOutB, LProg.run, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, e1, p0, hK2, ite_false, ne_eq, not_true_eq_false]
    have ew : angOutB.work [(prec : ℤ), (n : ℤ), (a : ℤ), (prec : ℤ) + 1, (K : ℤ)] m =
        6 + (haOutQ 9 (.var 8) (.var 0) (.var 2)).work [(prec : ℤ), (n : ℤ), (a : ℤ), (prec : ℤ) + 1, (K : ℤ),
          (a : ℤ) + (prec : ℤ), 2 ^ prec, 0, (K : ℤ) - 2] m := by
      simp only [angOutB, LProg.work, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, e1, p0, hK2, ite_false, ne_eq, not_true_eq_false]
      omega
    have hr : rreZ prec K = ((hQ prec (K - 2)).1 : ℤ) := by
      simp only [rreZ]; split_ifs <;> omega
    have hi : rimZ prec K = ((hQ prec (K - 2)).2 : ℤ) := by
      simp only [rimZ]; split_ifs <;> omega
    have o2' : (haOutQ 9 (.var 8) (.var 0) (.var 2)).work [(prec : ℤ), (n : ℤ), (a : ℤ), (prec : ℤ) + 1, (K : ℤ),
        (a : ℤ) + (prec : ℤ), 2 ^ prec, 0, (K : ℤ) - 2] m ≤ 21 + (K - 2) * (44 + 17 * prec) := o2
    rw [er, ew, hr, hi]
    refine ⟨o1, ?_⟩
    unfold Wo
    omega

theorem out_fits {Z : ℕ} (K : ℕ) (hK : K < n) (m : Mem) (hq : PowTab a (prec + 1) m.heap)
    (hZ : 2 * prec + 4 ≤ Z) (hnZ : n < 2 ^ Z)
    (hb1 : m.buf.length + Wo prec n < 2 ^ Z) (hb2 : m.heap.length + Wo prec n < 2 ^ Z) :
    angOutB.Fits Z [(prec : ℤ), (n : ℤ), (a : ℤ), (prec : ℤ) + 1, (K : ℤ)] m := by
  have e1 : ((a : ℤ) + (prec : ℤ)).toNat = a + prec := by omega
  have p0 := hq.2 prec (by omega)
  have hlen := hq.1
  have hkm : (K - 2) * (44 + 17 * prec) ≤ n * (44 + 17 * prec) := Nat.mul_le_mul_right _ (by omega)
  have hY := cast_lt_two_pow (show m.heap.length < 2 ^ Z by omega)
  have hPZ : (2 : ℤ) ^ prec < 2 ^ Z := two_pow_lt (by omega)
  have hP0 : (0 : ℤ) < 2 ^ prec := by positivity
  have hKZ : (K : ℤ) < 2 ^ Z := cast_lt_two_pow (by omega)
  have hZ1 : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  have hW : 27 ≤ Wo prec n := by unfold Wo; omega
  rcases Nat.lt_or_ge K 2 with h2 | h2
  · have hK2 : (K : ℤ) < 2 := by exact_mod_cast h2
    interval_cases K
    · simp only [angOutB, LProg.Fits, LProg.run, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, e1, p0]
      simp only [Int.reduceLT, ite_true, ne_eq, one_ne_zero, not_false_eq_true,
        List.length_append, List.length_singleton, Int.natAbs_one, Nat.cast_zero]
      refine ⟨nab (by positivity) (by omega), by omega, by omega, by omega, by omega⟩
    · simp only [angOutB, LProg.Fits, LProg.run, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, e1, p0]
      simp only [Nat.cast_one, Int.reduceLT, ite_true, ne_eq, one_ne_zero, not_false_eq_true,
        List.length_append, List.length_singleton, Int.natAbs_one, Int.natAbs_zero, ite_false,
        not_true_eq_false, zero_sub]
      refine ⟨nab (by positivity) (by omega), by omega, by omega, by omega, nab' (by linarith) (by linarith),
        by omega, by omega⟩
  · have hK2 : ¬ (K : ℤ) < 2 := by omega
    have hk : (Atom.var 8).ev [(prec : ℤ), (n : ℤ), (a : ℤ), (prec : ℤ) + 1, (K : ℤ), (a : ℤ) + (prec : ℤ),
        2 ^ prec, 0, (K : ℤ) - 2] = ((K - 2 : ℕ) : ℤ) := by
      simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]; omega
    have f := haOutQ_fits (env := [(prec : ℤ), (n : ℤ), (a : ℤ), (prec : ℤ) + 1, (K : ℤ),
        (a : ℤ) + (prec : ℤ), 2 ^ prec, 0, (K : ℤ) - 2]) (ak := .var 8) (ab := .var 0) (aT := .var 2)
      (k := K - 2) (b := prec) (a := a) (T := prec + 1) (Z := Z)
      (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp [Atom.WS]) hk (by simp) (by simp) le_rfl hq hZ
      (by unfold Wo at hb2; omega) (by omega)
    simp only [angOutB, LProg.Fits, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, e1, p0, hK2, ite_false, ne_eq, not_true_eq_false]
    refine ⟨nab (by positivity) (by omega), by omega, by omega, nab (by omega) (by omega), f⟩

end Out

/-! ### The whole twin -/

section Top

variable (prec n : ℕ)

theorem angT_eq : angT = .hlen (.bind .add (.var 0) (.lit 1) (.seq (powTabP 4 (.var 3)) (.loop (.var 1) angOutB))) :=
  rfl

theorem top_spec (m : Mem) :
    (angT.run [(prec : ℤ), (n : ℤ)] m).buf = m.buf ++ (List.range n).flatMap (fun K => [rreZ prec K, rimZ prec K]) ∧
    angT.work [(prec : ℤ), (n : ℤ)] m ≤ W0 prec n ∧
    ∀ Z, 2 * prec + 4 ≤ Z → n < 2 ^ Z → m.buf.length + W0 prec n < 2 ^ Z → m.heap.length + W0 prec n < 2 ^ Z →
      angT.Fits Z [(prec : ℤ), (n : ℤ)] m := by
  obtain ⟨h0, hh0⟩ : ∃ h0, h0 = m.heap.length := ⟨_, rfl⟩
  have hK : (Atom.var 3).ev [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1] = ((prec + 1 : ℕ) : ℤ) := by
    simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
  have hq : PowTab h0 (prec + 1) ((powTabP 4 (.var 3)).run [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1] m).heap := by
    rw [hh0]; exact powTab_tab (env := [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1]) hK m
  have hb : ((powTabP 4 (.var 3)).run [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1] m).buf = m.buf :=
    powTab_buf (env := [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1]) hK m
  have hw : (powTabP 4 (.var 3)).work [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1] m ≤ 4 + (prec + 1) * 9 :=
    powTab_work (env := [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1]) hK m
  have hl := run_hlen_work (powTabP 4 (.var 3)) [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1] m
  have hc : ((Atom.var 1).ev [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1]).toNat = n := by
    simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
  obtain ⟨c1, c2⟩ := loopOut_spec (env := [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1]) (c := .var 1)
    (body := angOutB) (F := fun K => [rreZ prec K, rimZ prec K]) (Wo := Wo prec n) hc (powTab_mono h0 (prec + 1))
    (fun K hK m' hq' => out_spec prec n h0 K hK m' hq') hq
  have er : angT.run [(prec : ℤ), (n : ℤ)] m = (LProg.loop (.var 1) angOutB).run [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1]
      ((powTabP 4 (.var 3)).run [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1] m) := by
    rw [hh0]; simp only [angT_eq, LProg.run, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
  have ew : angT.work [(prec : ℤ), (n : ℤ)] m = 2 + (powTabP 4 (.var 3)).work [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1] m +
      (LProg.loop (.var 1) angOutB).work [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1]
        ((powTabP 4 (.var 3)).run [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1] m) := by
    rw [hh0]; simp only [angT_eq, LProg.work, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    omega
  refine ⟨by rw [er, c1, hb], by rw [ew]; unfold W0; omega, ?_⟩
  intro Z hZ hnZ h1 h2
  have hpf := powTab_fits (env := [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1]) (Z := Z) hK (by omega) m
    (by unfold W0 at h2; omega)
  have hf := loopOut_fits (env := [(prec : ℤ), (n : ℤ), (h0 : ℤ), (prec : ℤ) + 1]) (c := .var 1)
    (body := angOutB) (F := fun K => [rreZ prec K, rimZ prec K]) (Wo := Wo prec n) (Z := Z) hc (powTab_mono h0 (prec + 1))
    (fun K hK m' hq' => out_spec prec n h0 K hK m' hq')
    (fun K hK m' hq' hb1 hb2 => out_fits prec n h0 K hK m' hq' hZ hnZ hb1 hb2) hq
    (by rw [hb]; unfold W0 at h1; omega) (by unfold W0 at h2; omega)
  have hY := cast_lt_two_pow (show prec + 1 < 2 ^ Z from
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  push_cast at hY
  rw [hh0] at hpf hf
  simp only [angT_eq, LProg.Fits, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero]
  exact ⟨nab (by positivity) hY, hpf, hf⟩

theorem W0_le : W0 prec n ≤ 100 * (n + 1) ^ 2 * (prec + 1) := by
  obtain ⟨N, hN⟩ : ∃ N, N = n + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = prec + 1 := ⟨_, rfl⟩
  have e1 : 44 + 17 * prec ≤ 44 * Q := by omega
  have e2 : n * (44 + 17 * prec) ≤ N * (44 * Q) := Nat.mul_le_mul (by omega) e1
  have e3 : n * (27 + n * (44 + 17 * prec) + 2) ≤ N * (29 + N * (44 * Q)) := Nat.mul_le_mul (by omega) (by omega)
  have e4 : N * (29 + N * (44 * Q)) = 29 * N + 44 * (N * N * Q) := by ring
  have hN1 : 1 ≤ N := by omega
  have hQ1 : 1 ≤ Q := by omega
  have e5 : N ≤ N * N * Q := by
    calc N = N * 1 * 1 := by ring
      _ ≤ N * N * Q := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hN1) hQ1
  have e6 : Q ≤ N * N * Q := by
    calc Q = 1 * 1 * Q := by ring
      _ ≤ N * N * Q := Nat.mul_le_mul (Nat.mul_le_mul hN1 hN1) le_rfl
  have e7 : (n + 1) ^ 2 * (prec + 1) = N * N * Q := by rw [hN, hQ]; ring
  unfold W0 Wo
  rw [mul_assoc, e7]
  omega

end Top

/-- **The angle constants twin with explicit constants**: work at most `100 (n + 1)^2 (prec + 1)`, width
bound `2 prec + 4`. -/
theorem angle_twin_explicit (prec n : ℕ) :
    IsTwin angT 2 (fun xs _ => xs = [(prec : ℤ), (n : ℤ)])
      (fun _ _ => (List.range n).flatMap fun K => [AngC.rre prec K, AngC.rim prec K])
      (fun _ => 100 * (n + 1) ^ 2 * (prec + 1)) (fun _ => 2 * prec + 4) where
  ws := by
    simp [angT, angOutB, haOutQ, haInQ, haStepQ, haRestQ, haFinQ, sqrtP, powTabP, W5q.iterP, W5q.withLast,
      LProg.WS, Atom.WS]
  run := by
    intro xs m _ hxs
    subst hxs
    have e : (fun K => [AngC.rre prec K, AngC.rim prec K]) = fun K => [rreZ prec K, rimZ prec K] := by
      funext K; rw [rre_eq, rim_eq]
    rw [e]
    exact (top_spec prec n m).1
  work := by
    intro xs m _ hxs
    subst hxs
    exact le_trans (top_spec prec n m).2.1 (W0_le prec n)
  fits := by
    intro Z xs m _ hxs hB hE hM h1 h2
    subst hxs
    have hW := W0_le prec n
    have hn : n < 2 ^ Z := by
      have := hE (n : ℤ) (by simp)
      simpa using this
    have hF := (top_spec prec n m).2.2 Z hB hn (by omega) (by omega)
    refine ⟨hF, memB_run angT _ m (lit_of_lmax angT ?_) hE hM hF⟩
    have h4 : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hl : angT.lmax ≤ 2 := by decide
    omega

end W5q

end LP

end IBC

end LinearQuerySynthesis
