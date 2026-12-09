import LinearQuerySynthesis.Consistency.RowLayout.W3i.TwinLibE
import LinearQuerySynthesis.Consistency.RowLayout.W5ba.Progs
set_option autoImplicit false

/-!
`fqPrmsP` (`Progs.lean`) pushes the table `2^0, …, 2^N`, `N = KM + 2A`, by doubling, counts the
indices `j < N` with `2^j < P` (`cntP P N = min N (clog 2 P)`), reads `2^KM` and `2^(A + clog 2 P)`
from the table and computes the rest of `Gen.FqT.prms ⟨W, s, L, P, KM, A⟩ 1 (L + 2)` by straight-line
arithmetic. The count is `clog 2 P` when `clog 2 P ≤ N`, i.e. whenever `P ≤ 2^(KM + A)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

namespace W5ba

open IBC IBC.LP

/-! ### The table of powers and the count -/

/-- The table `2^0, …, 2^(n-1)`. -/
def pws (n : ℕ) : List ℤ := (List.range n).map fun i => ((2 ^ i : ℕ) : ℤ)

theorem pws_length (n : ℕ) : (pws n).length = n := by simp [pws]

theorem pws_succ (n : ℕ) : pws (n + 1) = pws n ++ [((2 ^ n : ℕ) : ℤ)] := by
  simp [pws, List.range_succ]

theorem pws_getD {n i : ℕ} (h : i < n) : (pws n).getD i 0 = ((2 ^ i : ℕ) : ℤ) := by
  rw [List.getD_eq_getElem?_getD]
  simp [pws, h]

theorem heap_read (H : List ℤ) {n i : ℕ} (h : i < n) :
    (H ++ pws n).getD (H.length + i) 0 = ((2 ^ i : ℕ) : ℤ) := by
  rw [getD_len_add]; exact pws_getD h

/-- The number of `i < n` with `2^i < P`. -/
def cntP (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cntP P n + if 2 ^ n < P then 1 else 0

theorem cntP_le (P : ℕ) : ∀ n, cntP P n ≤ n
  | 0 => le_refl _
  | n + 1 => by
    have := cntP_le P n
    simp only [cntP]
    split <;> omega

theorem cntP_eq (P : ℕ) : ∀ n, cntP P n = min n (Nat.clog 2 P)
  | 0 => by simp [cntP]
  | n + 1 => by
    have ih := cntP_eq P n
    have key : n < Nat.clog 2 P ↔ 2 ^ n < P := Nat.lt_clog_iff_pow_lt (by norm_num)
    simp only [cntP, ih]
    by_cases h : 2 ^ n < P
    · simp only [h, ↓reduceIte]; have := key.2 h; omega
    · simp only [h, ↓reduceIte]; have := mt key.1 h; omega

/-! ### The doubling loop -/

section Loop

variable (w0 w1 w2 w4 w5 w7 w8 w9 : ℤ) (P : ℕ) (Bf H : List ℤ)

theorem fqBody_read (j : ℕ) :
    (H ++ pws (j + 1)).getD (((H.length : ℤ) + (j : ℤ)).toNat) 0 = ((2 ^ j : ℕ) : ℤ) := by
  rw [TW5.toNat_cast_add]; exact heap_read H (by omega)

theorem fqBody_run (j : ℕ) :
    fqBody.run [w0, w1, w2, (P : ℤ), w4, w5, (H.length : ℤ), w7, w8, w9, (j : ℤ)]
        ⟨Bf ++ List.replicate (cntP P j) 0, H ++ pws (j + 1)⟩ =
      ⟨Bf ++ List.replicate (cntP P (j + 1)) 0, H ++ pws (j + 1 + 1)⟩ := by
  have hr := fqBody_read H j
  have e2 : ((2 ^ j : ℕ) : ℤ) * 2 = ((2 ^ (j + 1) : ℕ) : ℤ) := by push_cast; ring
  simp only [fqBody, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero, hr, e2]
  rw [pws_succ (j + 1)]
  by_cases h : 2 ^ j < P
  · have h' : ((2 ^ j : ℕ) : ℤ) < (P : ℤ) := by exact_mod_cast h
    have e1 : cntP P (j + 1) = cntP P j + 1 := by simp [cntP, h]
    simp only [h', ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, e1, List.replicate_succ',
      List.append_assoc]
  · have h' : ¬ ((2 ^ j : ℕ) : ℤ) < (P : ℤ) := by exact_mod_cast h
    have e1 : cntP P (j + 1) = cntP P j := by simp [cntP, h]
    simp only [h', ↓reduceIte, ne_eq, not_true_eq_false, e1, List.append_assoc]

theorem fqBody_work (j : ℕ) :
    fqBody.work [w0, w1, w2, (P : ℤ), w4, w5, (H.length : ℤ), w7, w8, w9, (j : ℤ)]
        ⟨Bf ++ List.replicate (cntP P j) 0, H ++ pws (j + 1)⟩ ≤ 10 := by
  have hr := fqBody_read H j
  simp only [fqBody, LProg.work, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, hr]
  by_cases h' : ((2 ^ j : ℕ) : ℤ) < (P : ℤ) <;>
    simp only [h', ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false] <;> omega

theorem fqBody_fits (Z j : ℕ) (h1 : H.length + j + 2 < 2 ^ Z) (h2 : Bf.length + j + 1 < 2 ^ Z)
    (h3 : j + 1 < Z) :
    fqBody.Fits Z [w0, w1, w2, (P : ℤ), w4, w5, (H.length : ℤ), w7, w8, w9, (j : ℤ)]
        ⟨Bf ++ List.replicate (cntP P j) 0, H ++ pws (j + 1)⟩ := by
  have hr := fqBody_read H j
  have hc := cntP_le P j
  have hp : 2 ^ (j + 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) h3
  have hp1 : 2 ≤ 2 ^ Z := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : ((2 ^ j : ℕ) : ℤ) * 2 = ((2 ^ (j + 1) : ℕ) : ℤ) := by push_cast; ring
  simp only [fqBody, LProg.Fits, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, hr, e2, List.length_append, List.length_replicate, pws_length,
    Int.natAbs_natCast]
  by_cases h' : ((2 ^ j : ℕ) : ℤ) < (P : ℤ) <;>
    simp only [h', ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false,
      Int.natAbs_one, Int.natAbs_zero, List.length_append, pws_length, true_and] <;> omega

theorem fqIter_run : ∀ r j : ℕ,
    iterM (fun i m' => fqBody.run [w0, w1, w2, (P : ℤ), w4, w5, (H.length : ℤ), w7, w8, w9, (i : ℤ)] m') j r
        ⟨Bf ++ List.replicate (cntP P j) 0, H ++ pws (j + 1)⟩ =
      ⟨Bf ++ List.replicate (cntP P (j + r)) 0, H ++ pws (j + r + 1)⟩
  | 0, j => by simp [iterM]
  | r + 1, j => by
    simp only [iterM]
    rw [fqBody_run, fqIter_run r (j + 1), show j + 1 + r = j + (r + 1) by omega]

theorem fqIter_work : ∀ r j : ℕ,
    iterW (fun i m' => fqBody.run [w0, w1, w2, (P : ℤ), w4, w5, (H.length : ℤ), w7, w8, w9, (i : ℤ)] m')
        (fun i m' => fqBody.work [w0, w1, w2, (P : ℤ), w4, w5, (H.length : ℤ), w7, w8, w9, (i : ℤ)] m') j r
        ⟨Bf ++ List.replicate (cntP P j) 0, H ++ pws (j + 1)⟩ ≤ 12 * r
  | 0, j => by simp [iterW]
  | r + 1, j => by
    simp only [iterW]
    rw [fqBody_run]
    have := fqBody_work w0 w1 w2 w4 w5 w7 w8 w9 P Bf H j
    have := fqIter_work r (j + 1)
    omega

theorem fqIter_fits (Z : ℕ) : ∀ r j : ℕ, H.length + j + r + 1 < 2 ^ Z → Bf.length + j + r < 2 ^ Z →
    j + r < Z →
    iterF (fun i m' => fqBody.run [w0, w1, w2, (P : ℤ), w4, w5, (H.length : ℤ), w7, w8, w9, (i : ℤ)] m')
        (fun i m' => fqBody.Fits Z [w0, w1, w2, (P : ℤ), w4, w5, (H.length : ℤ), w7, w8, w9, (i : ℤ)] m') j r
        ⟨Bf ++ List.replicate (cntP P j) 0, H ++ pws (j + 1)⟩
  | 0, _, _, _, _ => trivial
  | r + 1, j, h1, h2, h3 => by
    simp only [iterF]
    refine ⟨fqBody_fits w0 w1 w2 w4 w5 w7 w8 w9 P Bf H Z j (by omega) (by omega) (by omega), ?_⟩
    rw [fqBody_run]
    exact fqIter_fits Z r (j + 1) (by omega) (by omega) (by omega)

end Loop

/-! ### The loop with its bounds -/

section FqLoop

variable (W s L P KM A : ℕ) (bl : ℤ) (Bf H : List ℤ)

theorem fqLoop_run :
    fqLoop.run [(W : ℤ), (s : ℤ), (L : ℤ), (P : ℤ), (KM : ℤ), (A : ℤ), (H.length : ℤ), bl] ⟨Bf, H ++ [1]⟩ =
      ⟨Bf ++ List.replicate (cntP P (KM + A + A)) 0, H ++ pws (KM + A + A + 1)⟩ := by
  have e0 : (⟨Bf, H ++ [1]⟩ : Mem) = ⟨Bf ++ List.replicate (cntP P 0) 0, H ++ pws (0 + 1)⟩ := by
    simp [cntP, pws]
  simp only [fqLoop, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [show ((KM : ℤ) + (A : ℤ) + (A : ℤ)).toNat = KM + A + A by omega, e0,
    fqIter_run _ _ _ _ _ _ _ _ P Bf H (KM + A + A) 0, Nat.zero_add]

theorem fqLoop_work :
    fqLoop.work [(W : ℤ), (s : ℤ), (L : ℤ), (P : ℤ), (KM : ℤ), (A : ℤ), (H.length : ℤ), bl] ⟨Bf, H ++ [1]⟩ ≤
      4 + 12 * (KM + A + A) := by
  have e0 : (⟨Bf, H ++ [1]⟩ : Mem) = ⟨Bf ++ List.replicate (cntP P 0) 0, H ++ pws (0 + 1)⟩ := by
    simp [cntP, pws]
  simp only [fqLoop, LProg.work, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [show ((KM : ℤ) + (A : ℤ) + (A : ℤ)).toNat = KM + A + A by omega, e0]
  have := fqIter_work (W : ℤ) (s : ℤ) (L : ℤ) (KM : ℤ) (A : ℤ) bl ((KM : ℤ) + (A : ℤ))
    ((KM : ℤ) + (A : ℤ) + (A : ℤ)) P Bf H (KM + A + A) 0
  omega

theorem fqLoop_fits (Z : ℕ) (hZ : KM + A + A < Z) (hH : H.length + (KM + A + A) + 1 < 2 ^ Z)
    (hB : Bf.length + (KM + A + A) < 2 ^ Z) :
    fqLoop.Fits Z [(W : ℤ), (s : ℤ), (L : ℤ), (P : ℤ), (KM : ℤ), (A : ℤ), (H.length : ℤ), bl]
      ⟨Bf, H ++ [1]⟩ := by
  have e0 : (⟨Bf, H ++ [1]⟩ : Mem) = ⟨Bf ++ List.replicate (cntP P 0) 0, H ++ pws (0 + 1)⟩ := by
    simp [cntP, pws]
  have hz : KM + A + A < 2 ^ Z := lt_trans hZ Nat.lt_two_pow_self
  simp only [fqLoop, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [show ((KM : ℤ) + (A : ℤ) + (A : ℤ)).toNat = KM + A + A by omega, e0]
  refine ⟨by omega, by omega, ?_⟩
  exact fqIter_fits _ _ _ _ _ _ _ _ P Bf H Z (KM + A + A) 0 (by omega) (by omega) (by omega)

end FqLoop

/-! ### The straight-line part -/

/-- The 19 numbers, with the count `c` in place of `clog 2 P`. -/
def fqVals (W s L P KM A c : ℕ) : List ℕ :=
  [W, s, L, P, KM, 2 ^ KM, A + c, (2 ^ (A + c) + P - 1) / P, L + 2, L + 4, 5 * L, 5 * L + s * (L + 4),
    5 * L + s * (L + 4) + 1, 6 * L + s * (L + 4) + 1, 7 * L + s * (L + 4) + 3,
    L + 2 + L * (7 * L + s * (L + 4) + 3), L + 2 + L * (7 * L + s * (L + 4) + 3) + s + 1, 1, L + 2]

theorem prms_eq (W s L P KM A : ℕ) :
    Gen.FqT.prms ⟨W, s, L, P, KM, A⟩ 1 (L + 2) = fqVals W s L P KM A (Nat.clog 2 P) := rfl

section FqRest

variable (W s L P KM A c N : ℕ) (Bf H : List ℤ)

theorem fqRest_reads (hK : KM ≤ N) (hc : A + c ≤ N) :
    (H ++ pws (N + 1)).getD (((H.length : ℤ) + (KM : ℤ)).toNat) 0 = ((2 ^ KM : ℕ) : ℤ) ∧
    (H ++ pws (N + 1)).getD (((H.length : ℤ) + ((A : ℤ) + (c : ℤ))).toNat) 0 = ((2 ^ (A + c) : ℕ) : ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [TW5.toNat_cast_add]; exact heap_read H (by omega)
  · rw [show ((H.length : ℤ) + ((A : ℤ) + (c : ℤ))).toNat = H.length + (A + c) by omega]
    exact heap_read H (by omega)

theorem fqRest_div :
    (((2 ^ (A + c) : ℕ) : ℤ) + (P : ℤ) - 1) / (P : ℤ) = (((2 ^ (A + c) + P - 1) / P : ℕ) : ℤ) := by
  have h1 : 1 ≤ 2 ^ (A + c) := Nat.one_le_two_pow
  have e : (((2 ^ (A + c) : ℕ) : ℤ) + (P : ℤ) - 1) = ((2 ^ (A + c) + P - 1 : ℕ) : ℤ) := by omega
  rw [e]; rfl

theorem fqRest_run (hK : KM ≤ N) (hc : A + c ≤ N) :
    fqRest.run [(W : ℤ), (s : ℤ), (L : ℤ), (P : ℤ), (KM : ℤ), (A : ℤ), (H.length : ℤ), (c : ℤ)]
        ⟨Bf, H ++ pws (N + 1)⟩ = ⟨Bf ++ encL (fqVals W s L P KM A c), H ++ pws (N + 1)⟩ := by
  obtain ⟨r1, r2⟩ := fqRest_reads KM A c N H hK hc
  have hd := fqRest_div P A c
  simp only [fqRest, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero, r1, r2, hd, TW5.outs_run, fqOuts, List.map_cons, List.map_nil]
  congr 1
  congr 1
  simp only [encL, fqVals, List.map_cons, List.map_nil, List.cons.injEq]
  repeat' apply And.intro
  all_goals first | trivial | (push_cast; ring)

theorem fqRest_work (env : List ℤ) (m : Mem) : fqRest.work env m = 61 := by
  simp [fqRest, LProg.work, TW5.outs_work, fqOuts]

theorem fqRest_fits (Z : ℕ) (hK : KM ≤ N) (hc : A + c ≤ N) (hHN : H.length + N < 2 ^ Z)
    (hpow : 2 ^ (A + c) + P < 2 ^ Z)
    (hbig : L + 2 + L * (L * 5 + s * (L + 4) + 1 + L + L + 2) + s + 1 +
      (L * 5 + s * (L + 4) + 1 + L + L + 2) + 4 < 2 ^ Z)
    (hBf : Bf.length + 19 < 2 ^ Z) :
    fqRest.Fits Z [(W : ℤ), (s : ℤ), (L : ℤ), (P : ℤ), (KM : ℤ), (A : ℤ), (H.length : ℤ), (c : ℤ)]
      ⟨Bf, H ++ pws (N + 1)⟩ := by
  obtain ⟨r1, r2⟩ := fqRest_reads KM A c N H hK hc
  have hd := fqRest_div P A c
  have hbigZ : (L : ℤ) + 2 + (L : ℤ) * ((L : ℤ) * 5 + (s : ℤ) * ((L : ℤ) + 4) + 1 + (L : ℤ) + (L : ℤ) + 2) +
      (s : ℤ) + 1 + ((L : ℤ) * 5 + (s : ℤ) * ((L : ℤ) + 4) + 1 + (L : ℤ) + (L : ℤ) + 2) + 4 <
      ((2 ^ Z : ℕ) : ℤ) := by exact_mod_cast hbig
  have hu : 0 ≤ (s : ℤ) * ((L : ℤ) + 4) := by positivity
  have hv : 0 ≤ (L : ℤ) * ((L : ℤ) * 5 + (s : ℤ) * ((L : ℤ) + 4) + 1 + (L : ℤ) + (L : ℤ) + 2) := by
    positivity
  have hp1 : 1 ≤ 2 ^ (A + c) := Nat.one_le_two_pow
  have hq : (2 ^ (A + c) + P - 1) / P ≤ 2 ^ (A + c) + P - 1 := Nat.div_le_self _ _
  have hz : N < 2 ^ Z := by omega
  simp only [fqRest, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, r1, r2, hd, List.length_append, pws_length,
    Int.natAbs_natCast]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, ?_⟩
  exact TW5.outs_fits _ _ _ (by simp only [fqOuts, List.length_cons, List.length_nil]; omega)

end FqRest

/-! ### The twin -/

theorem fqPrmsP_ws : fqPrmsP.WS 6 := by
  simp [fqPrmsP, fqLoop, fqBody, fqRest, fqOuts, TW5.outs, LProg.WS, Atom.WS]

theorem fqPrmsP_lmax : fqPrmsP.lmax = 5 := by decide

theorem fqPrms_run (W s L P KM A : ℕ) (hP : P ≤ 2 ^ (KM + A)) (m : Mem) :
    fqPrmsP.run [(W : ℤ), (s : ℤ), (L : ℤ), (P : ℤ), (KM : ℤ), (A : ℤ)] m =
      ⟨m.buf ++ encL (Gen.FqT.prms ⟨W, s, L, P, KM, A⟩ 1 (L + 2)), m.heap ++ pws (KM + A + A + 1)⟩ := by
  have hc : Nat.clog 2 P ≤ KM + A := (Nat.clog_le_iff_le_pow (by norm_num)).2 hP
  have ec : cntP P (KM + A + A) = Nat.clog 2 P := by rw [cntP_eq]; omega
  simp only [fqPrmsP, LProg.run, Atom.ev, List.cons_append, List.nil_append]
  rw [fqLoop_run]
  simp only [List.length_append, List.length_replicate, Nat.add_sub_cancel_left, ec]
  rw [fqRest_run W s L P KM A (Nat.clog 2 P) (KM + A + A) m.buf m.heap (by omega) (by omega), prms_eq]

/-- **(1a), with explicit constants.** For `P ≤ 2^(KM + A)`, `fqPrmsP` writes the 19 numbers with work
`72 (KM + A + 1)` and fits at width `(64 (s + L + 1)^3).size + 72 (KM + A + 1)`. -/
theorem fqPrms_twinC (W s L P KM A : ℕ) (hP : P ≤ 2 ^ (KM + A)) :
    IsTwin fqPrmsP 6 (fun xs _ => xs = [(W : ℤ), (s : ℤ), (L : ℤ), (P : ℤ), (KM : ℤ), (A : ℤ)])
      (fun _ _ => encL (Gen.FqT.prms ⟨W, s, L, P, KM, A⟩ 1 (L + 2)))
      (fun _ => 72 * (KM + A + 1))
      (fun _ => (64 * (s + L + 1) ^ 3).size + 72 * (KM + A + 1)) := by
  have hc : Nat.clog 2 P ≤ KM + A := (Nat.clog_le_iff_le_pow (by norm_num)).2 hP
  have ec : cntP P (KM + A + A) = Nat.clog 2 P := by rw [cntP_eq]; omega
  refine ⟨fqPrmsP_ws, ?_, ?_, ?_⟩
  · rintro xs m - rfl
    rw [fqPrms_run W s L P KM A hP m]
  · rintro xs m - rfl
    simp only [fqPrmsP, LProg.work, LProg.run, Atom.ev, List.cons_append, List.nil_append]
    rw [fqRest_work]
    have := fqLoop_work W s L P KM A (m.buf.length : ℤ) m.buf m.heap
    omega
  · rintro Z xs m - rfl hBZ hE hM h1 h2
    -- the cubic bound of the offsets
    have hX : L + 2 + L * (L * 5 + s * (L + 4) + 1 + L + L + 2) + s + 1 +
        (L * 5 + s * (L + 4) + 1 + L + L + 2) + 4 ≤ 64 * (s + L + 1) ^ 3 := by
      have hs : s ≤ s + L + 1 := by omega
      have hL : L ≤ s + L + 1 := by omega
      have h1X : 1 ≤ s + L + 1 := by omega
      have a1 : s * L * L ≤ (s + L + 1) * (s + L + 1) * (s + L + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul hs hL) hL
      have a2 : L * L ≤ (s + L + 1) * (s + L + 1) * (s + L + 1) :=
        (Nat.mul_le_mul hL hL).trans (Nat.le_mul_of_pos_right _ h1X)
      have a3 : s * L ≤ (s + L + 1) * (s + L + 1) * (s + L + 1) :=
        (Nat.mul_le_mul hs hL).trans (Nat.le_mul_of_pos_right _ h1X)
      have a4 : s + L + 1 ≤ (s + L + 1) * (s + L + 1) * (s + L + 1) := by
        have : 1 ≤ (s + L + 1) * (s + L + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        calc s + L + 1 = 1 * (s + L + 1) := (Nat.one_mul _).symm
          _ ≤ (s + L + 1) * (s + L + 1) * (s + L + 1) := Nat.mul_le_mul_right _ this
      have e1 : L + 2 + L * (L * 5 + s * (L + 4) + 1 + L + L + 2) + s + 1 +
          (L * 5 + s * (L + 4) + 1 + L + L + 2) + 4 =
          s * L * L + 7 * (L * L) + 5 * (s * L) + 11 * L + 5 * s + 10 := by ring
      have e2 : (s + L + 1) ^ 3 = (s + L + 1) * (s + L + 1) * (s + L + 1) := by ring
      rw [e1, e2]
      omega
    have hQ : 64 * (s + L + 1) ^ 3 < 2 ^ Z :=
      lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hZN : KM + A + A + 1 < Z := by omega
    have hpw : 2 ^ (A + Nat.clog 2 P) + P < 2 ^ Z := by
      have a : 2 ^ (A + Nat.clog 2 P) ≤ 2 ^ (KM + A + A) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have b : P ≤ 2 ^ (KM + A + A) := hP.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have c : 2 ^ (KM + A + A + 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) hZN
      rw [pow_succ] at c
      omega
    have F : fqPrmsP.Fits Z [(W : ℤ), (s : ℤ), (L : ℤ), (P : ℤ), (KM : ℤ), (A : ℤ)] m := by
      simp only [fqPrmsP, LProg.Fits, LProg.run, Atom.ev, List.cons_append, List.nil_append]
      rw [fqLoop_run]
      simp only [List.length_append, List.length_replicate, Nat.add_sub_cancel_left, ec]
      refine ⟨by omega, fqLoop_fits W s L P KM A _ m.buf m.heap Z (by omega) (by omega) (by omega), ?_⟩
      exact fqRest_fits W s L P KM A (Nat.clog 2 P) (KM + A + A) m.buf m.heap Z (by omega) (by omega)
        (by omega) hpw (by omega) (by omega)
    refine ⟨F, memB_run _ _ m (lit_of_lmax _ ?_) hE hM F⟩
    rw [fqPrmsP_lmax]
    calc 5 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)

end W5ba

open IBC IBC.LP

/-! ### The statements -/


/-- Auxiliary specification `fqPrms_twin_le`. -/
theorem fqPrms_twin_le : ∃ (T : LProg) (c : ℕ), ∀ (W s L P KM A : ℕ), P ≤ 2 ^ (KM + A) →
    IsTwin T 6 (fun xs _ => xs = [(W : ℤ), (s : ℤ), (L : ℤ), (P : ℤ), (KM : ℤ), (A : ℤ)])
      (fun _ _ => encL (Gen.FqT.prms ⟨W, s, L, P, KM, A⟩ 1 (L + 2)))
      (fun _ => c * (KM + A + P.size + 1))
      (fun _ => (64 * (s + L + 1) ^ 3).size + c * (KM + A + P.size + 1)) := by
  refine ⟨W5ba.fqPrmsP, 72, fun W s L P KM A hP => ?_⟩
  refine (W5ba.fqPrms_twinC W s L P KM A hP).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) ?_ ?_
  · intro _; exact Nat.mul_le_mul_left _ (by omega)
  · intro _; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis

