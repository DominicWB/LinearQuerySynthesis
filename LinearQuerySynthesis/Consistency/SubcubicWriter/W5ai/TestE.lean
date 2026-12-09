import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ai.Loops
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Expl

set_option autoImplicit false

/-!  # Remainder: the trace test as a let-program (`testE_twin'`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC

/-! ### The encoding of the trace test -/

theorem trace_size' (s : ℕ) : (WiredScreen.traceE s).size = s + 1 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [WiredScreen.traceE, WExp.size, ih]

theorem opd_trace (d s : ℕ) : TwinLX.opd d (WiredScreen.traceE s) = -(d : ℤ) := by
  cases s <;> rfl

theorem opd_var (d t : ℕ) : TwinLX.opd d (WExp.var t) = (t : ℤ) := rfl

theorem encWE_trace (s : ℕ) : TwinLX.encWE (WiredScreen.traceE s) =
    [1, 0, 0, 0] ++ (List.range s).flatMap fun i : ℕ => [2, -1, ((i : ℕ) : ℤ), 0] := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.range_succ, List.flatMap_append, ← List.append_assoc, ← ih]
    simp [WiredScreen.traceE, TwinLX.encWE, opd_trace, opd_var, WExp.size]

/-- The value of `testP`. -/
def teList (s e u : ℕ) : List ℤ :=
  [1, 1 * 64 ^ u, 0, 0, 1, 0, 0, 0] ++ ((List.range s).flatMap fun i : ℕ => [2, -1, ((i : ℕ) : ℤ), 0]) ++
    [4, -2 - (s : ℤ), -1, 0, 1, 1 * 9 ^ u * 2 ^ e, 0, 0, 3, -2, -1, 0, 6, -1, 0, 0]

theorem teList_length (s e u : ℕ) : (teList s e u).length = 4 * s + 24 := by
  simp only [teList, List.length_append, List.length_cons, List.length_nil,
    flatMap_length_block s 4 (fun i : ℕ => [2, -1, ((i : ℕ) : ℤ), 0]) (fun _ _ => rfl)]
  ring

theorem encLEs_testE (s e u : ℕ) :
    TwinLX.encLEs ([WiredScreen.testE s e u].map Refined.LX.LE.e) = teList s e u := by
  have hL : ((WiredScreen.left u : ℕ) : ℤ) = 1 * 64 ^ u := by
    simp only [WiredScreen.left, Nat.cast_pow, pow_mul, one_mul]; norm_num
  have hR : ((WiredScreen.right e u : ℕ) : ℤ) = 1 * 9 ^ u * 2 ^ e := by
    simp only [WiredScreen.right, Nat.cast_mul, Nat.cast_pow, pow_mul, one_mul]; norm_num
  simp only [TwinLX.encLEs, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, TwinLX.encLE, WiredScreen.testE, TwinLX.encWE, encWE_trace, opd_trace,
    WExp.size, trace_size', hL, hR, teList]
  simp only [TwinLX.opd, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
    List.append_cancel_left_eq, true_and, and_true]
  push_cast
  ring_nf
  simp

/-! ### The program -/

section
variable (s e u : ℕ) (buf H : List ℤ)

/-- The heap length after the first power loop. -/
abbrev teA : ℤ := (((H ++ powT0 1 64 u ++ [1 * 64 ^ u]).length : ℕ) : ℤ)

/-- The heap after the three power loops (top `9^u 2^e`). -/
abbrev teH : List ℤ := H ++ powT0 1 64 u ++ [1 * 64 ^ u] ++ powT0 1 9 u ++ powT0 (1 * 9 ^ u) 2 e

theorem testP_run :
    (testP.run [(s : ℤ), (e : ℤ), (u : ℤ)] ⟨buf, H⟩).buf = buf ++ teList s e u := by
  have I1 := powS_iter (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), (i : ℤ)]) 4 (fun _ => rfl) 64
  have I2 := powS_iter (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), teA u H, teA u H - 1, 1 * 64 ^ u, (i : ℤ)])
    7 (fun _ => rfl) 9
  have I3 := powS_iter (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), teA u H, teA u H - 1, 1 * 64 ^ u, (i : ℤ)])
    7 (fun _ => rfl) 2
  have I4 := iter_app (fun i : ℕ => [2, -1, (i : ℤ), 0])
  simp only [testP, teOut, tePre, teMid, tePost, LProg.run, Atom.ev, Op.app,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast,
    I1, I2, I3, I4, top_read, TW5.outs_run, List.map_cons, List.map_nil]
  simp only [teList, ← List.range_eq_range', List.append_assoc, List.cons_append, List.nil_append]

theorem testP_work :
    testP.work [(s : ℤ), (e : ℤ), (u : ℤ)] ⟨buf, H⟩ = 69 + 18 * u + 9 * e + 10 * s := by
  have I1 := powS_iter (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), (i : ℤ)]) 4 (fun _ => rfl) 64
  have I2 := powS_iter (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), teA u H, teA u H - 1, 1 * 64 ^ u, (i : ℤ)])
    7 (fun _ => rfl) 9
  have I3 := powS_iter (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), teA u H, teA u H - 1, 1 * 64 ^ u, (i : ℤ)])
    7 (fun _ => rfl) 2
  have I4 := iter_app (fun i : ℕ => [2, -1, (i : ℤ), 0])
  have W1 := powS_work (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), (i : ℤ)]) 4 (fun _ => rfl) 64
  have W2 := powS_work (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), teA u H, teA u H - 1, 1 * 64 ^ u, (i : ℤ)])
    7 (fun _ => rfl) 9
  have W3 := powS_work (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), teA u H, teA u H - 1, 1 * 64 ^ u, (i : ℤ)])
    7 (fun _ => rfl) 2
  simp only [testP, teOut, tePre, teMid, tePost, LProg.work, LProg.run, Atom.ev, Op.app,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast,
    I1, I2, I3, W1, W2, W3, top_read, TW5.outs_run, TW5.outs_work, List.map_cons, List.map_nil,
    List.length_cons, List.length_nil, iterW_const]
  ring

theorem pow64_lt {u Z : ℕ} (hZ : 6 * u < Z) : ∀ j ≤ u, ((1 : ℤ) * 64 ^ j).natAbs < 2 ^ Z := by
  intro j hj
  have e : ((1 : ℤ) * 64 ^ j).natAbs = 2 ^ (6 * j) := by
    simp only [one_mul, Int.natAbs_pow]
    rw [pow_mul]; rfl
  rw [e]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem pow9_lt {u Z : ℕ} (hZ : 4 * u < Z) : ∀ j ≤ u, ((1 : ℤ) * 9 ^ j).natAbs < 2 ^ Z := by
  intro j hj
  have e : ((1 : ℤ) * 9 ^ j).natAbs = 9 ^ j := by simp [Int.natAbs_pow]
  rw [e]
  calc 9 ^ j ≤ 16 ^ j := Nat.pow_le_pow_left (by norm_num) j
    _ = 2 ^ (4 * j) := by rw [pow_mul]; rfl
    _ < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem pow92_lt {u e Z : ℕ} (hZ : 4 * u + e < Z) : ∀ j ≤ e, ((1 : ℤ) * 9 ^ u * 2 ^ j).natAbs < 2 ^ Z := by
  intro j hj
  have e1 : ((1 : ℤ) * 9 ^ u * 2 ^ j).natAbs = 9 ^ u * 2 ^ j := by simp [Int.natAbs_mul, Int.natAbs_pow]
  rw [e1]
  calc 9 ^ u * 2 ^ j ≤ 16 ^ u * 2 ^ j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) u)
    _ = 2 ^ (4 * u + j) := by rw [pow_add, pow_mul]; rfl
    _ < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem testP_fits (Z : ℕ) (hB : 6 * u + e + 64 ≤ Z)
    (h1 : buf.length + (69 + 18 * u + 9 * e + 10 * s) < 2 ^ Z)
    (h2 : H.length + (69 + 18 * u + 9 * e + 10 * s) < 2 ^ Z) :
    testP.Fits Z [(s : ℤ), (e : ℤ), (u : ℤ)] ⟨buf, H⟩ := by
  have I1 := powS_iter (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), (i : ℤ)]) 4 (fun _ => rfl) 64
  have I2 := powS_iter (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), teA u H, teA u H - 1, 1 * 64 ^ u, (i : ℤ)])
    7 (fun _ => rfl) 9
  have I3 := powS_iter (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), teA u H, teA u H - 1, 1 * 64 ^ u, (i : ℤ)])
    7 (fun _ => rfl) 2
  have I4 := iter_app (fun i : ℕ => [2, -1, (i : ℤ), 0])
  have F1 := powS_fits (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), (i : ℤ)]) 4 (fun _ => rfl) 64 Z u 0 1 buf H
    (by omega) (pow64_lt (by omega))
  have F2 := powS_fits (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), teA u H, teA u H - 1, 1 * 64 ^ u, (i : ℤ)])
    7 (fun _ => rfl) 9 Z u 0 1 buf (H ++ powT0 1 64 u ++ [1 * 64 ^ u]) (by simp [powT0_length]; omega)
    (pow9_lt (by omega))
  have F3 := powS_fits (fun i : ℕ => [(s : ℤ), (e : ℤ), (u : ℤ), teA u H, teA u H - 1, 1 * 64 ^ u, (i : ℤ)])
    7 (fun _ => rfl) 2 Z e 0 (1 * 9 ^ u) buf (H ++ powT0 1 64 u ++ [1 * 64 ^ u] ++ powT0 1 9 u)
    (by simp [powT0_length]; omega) (pow92_lt (by omega))
  simp only [testP, teOut, tePre, teMid, tePost, LProg.Fits, LProg.run, Atom.ev, Op.app,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast,
    I1, I2, I3, I4, top_read, TW5.outs_run, List.map_cons, List.map_nil]
  refine ⟨by omega, F1, ?_, ?_, ?_, F2, F3, ?_, ?_, by omega, TW5.outs_fits _ _ _ (by simp; omega),
    outsA_fits _ _ _ Z (fun _ => rfl) s 0 _ (by simp; omega), TW5.outs_fits _ _ _ ?_⟩
  all_goals simp only [List.length_append, List.length_cons, List.length_nil, powT0_length,
    ← List.range_eq_range', flatMap_length_block s 4 (fun i : ℕ => [2, -1, ((i : ℕ) : ℤ), 0]) (fun _ _ => rfl)]
  all_goals omega

theorem testE_prog : IsTwin testP 3 (PE [(s : ℤ), (e : ℤ), (u : ℤ)] (fun _ => True))
    (fun _ _ => TwinLX.encLEs ([WiredScreen.testE s e u].map Refined.LX.LE.e))
    (fun _ => 69 + 18 * u + 9 * e + 10 * s) (fun _ => 6 * u + e + 64) := by
  refine TW5.ofFits (by simp [testP, powS, teOut, tePre, teMid, tePost, TW5.outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
    (fun _ => ?_)
  · rintro xs ⟨buf, H⟩ - ⟨rfl, -⟩
    rw [testP_run, encLEs_testE]
  · rintro xs ⟨buf, H⟩ - ⟨rfl, -⟩
    rw [testP_work]
  · rintro Z xs ⟨buf, H⟩ - ⟨rfl, -⟩ hB - - h1 h2
    exact testP_fits s e u buf H Z hB h1 h2
  · have : testP.lmax = 64 := by decide
    omega
end

/-- **The trace-test twin (`testE_twin'`)**, from `testE_prog`: work `69 + 18u + 9e + 10s`, fit
width `6u + e + 64`. -/
theorem testE_twin' : ∃ (T : LProg) (C : ℕ), ∀ (s e u : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(s : ℤ), (e : ℤ), (u : ℤ)])
      (fun _ _ => TwinLX.encLEs ([WiredScreen.testE s e u].map Refined.LX.LE.e))
      (fun _ => C * (s + u + e + 1)) (fun _ => 6 * u + e + C) :=
  ⟨testP, 69, fun s e u => (testE_prog s e u).mono (fun _ _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => by omega) (fun _ => by omega)⟩

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis

