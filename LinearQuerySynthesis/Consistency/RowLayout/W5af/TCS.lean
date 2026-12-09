import LinearQuerySynthesis.Consistency.RowLayout.W5af.TCT
set_option autoImplicit false

/-!
# Loops, and the compiled sum template

* `loop_gen`: a loop whose body appends `g r` to the output and grows the heap writes the
  concatenation, with summed work and growth.
* `encWE_sumE`: the encoding of a sum is its terms, the constant `0` and the add instructions in
  reverse order (`RA`).
* `TSpec.sum`: the forward pass writes the terms; the reverse pass re-runs each term under `count`
  to read its size and code, keeping the size of the rest on the heap top.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TC

open Gen SLC TwinLX

/-! ### A loop with a uniform body -/

section Loop

variable {body : LProg} {env : List ℤ} {Q : Mem → Prop} {g : ℕ → List ℤ} {wI : ℕ} {P : ℕ → Prop}

theorem iter_gen (n : ℕ) (hQ : ∀ (m : Mem) (X J : List ℤ), Q m → Q ⟨m.buf ++ X, m.heap ++ J⟩)
    (hB : ∀ r < n, ∀ m, Q m → ∃ J, body.run (env ++ [(r : ℤ)]) m = ⟨m.buf ++ g r, m.heap ++ J⟩ ∧
      (g r).length + J.length ≤ wI ∧ body.work (env ++ [(r : ℤ)]) m ≤ wI ∧
      ∀ Z, P Z → m.buf.length + wI < 2 ^ Z → m.heap.length + wI < 2 ^ Z → body.Fits Z (env ++ [(r : ℤ)]) m) :
    ∀ k i, i + k ≤ n → ∀ m, Q m → ∃ J,
      iterM (fun i m' => body.run (env ++ [(i : ℤ)]) m') i k m =
        ⟨m.buf ++ (List.range' i k).flatMap g, m.heap ++ J⟩ ∧
      ((List.range' i k).flatMap g).length + J.length ≤ k * wI ∧
      iterW (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.work (env ++ [(i : ℤ)]) m') i k m ≤
        k * (wI + 2) ∧
      ∀ Z, P Z → m.buf.length + k * wI < 2 ^ Z → m.heap.length + k * wI < 2 ^ Z →
        iterF (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.Fits Z (env ++ [(i : ℤ)]) m') i k m
  | 0, i, _, m, _ => ⟨[], by simp [iterM], by simp, by simp [iterW], fun _ _ _ _ => trivial⟩
  | k + 1, i, hik, m, hm => by
    obtain ⟨J1, r1, g1, w1, f1⟩ := hB i (by omega) m hm
    obtain ⟨J2, r2, g2, w2, f2⟩ := iter_gen n hQ hB k (i + 1) (by omega) _ (hQ m (g i) J1 hm)
    refine ⟨J1 ++ J2, ?_, ?_, ?_, ?_⟩
    · simp only [iterM]; rw [r1, r2]
      simp [List.range'_succ, List.append_assoc]
    · simp only [List.range'_succ, List.flatMap_cons, List.length_append] at g2 ⊢; rw [Nat.succ_mul]; omega
    · simp only [iterW]; rw [r1]; rw [Nat.succ_mul]; omega
    · intro Z hP hb hh
      simp only [iterF]
      refine ⟨f1 Z hP (by rw [Nat.succ_mul] at hb; omega) (by rw [Nat.succ_mul] at hh; omega), ?_⟩
      rw [r1]
      exact f2 Z hP (by simp only [List.length_append]; rw [Nat.succ_mul] at hb; omega)
        (by simp only [List.length_append]; rw [Nat.succ_mul] at hh; omega)

/-- **A loop with a uniform body.** -/
theorem loop_gen (c : Atom) (n : ℕ) (hc : (c.ev env).toNat = n)
    (hQ : ∀ (m : Mem) (X J : List ℤ), Q m → Q ⟨m.buf ++ X, m.heap ++ J⟩)
    (hB : ∀ r < n, ∀ m, Q m → ∃ J, body.run (env ++ [(r : ℤ)]) m = ⟨m.buf ++ g r, m.heap ++ J⟩ ∧
      (g r).length + J.length ≤ wI ∧ body.work (env ++ [(r : ℤ)]) m ≤ wI ∧
      ∀ Z, P Z → m.buf.length + wI < 2 ^ Z → m.heap.length + wI < 2 ^ Z → body.Fits Z (env ++ [(r : ℤ)]) m)
    (m : Mem) (hm : Q m) : ∃ J,
      (LProg.loop c body).run env m = ⟨m.buf ++ (List.range n).flatMap g, m.heap ++ J⟩ ∧
      ((List.range n).flatMap g).length + J.length ≤ n * wI ∧
      (LProg.loop c body).work env m ≤ 2 + n * (wI + 2) ∧
      ∀ Z, P Z → m.buf.length + n * wI < 2 ^ Z → m.heap.length + n * wI < 2 ^ Z →
        (LProg.loop c body).Fits Z env m := by
  obtain ⟨J, r, gr, w, f⟩ := iter_gen n hQ hB n 0 (by omega) m hm
  rw [← List.range_eq_range'] at r gr
  refine ⟨J, ?_, gr, ?_, ?_⟩
  · simp only [LProg.run, hc]; exact r
  · simp only [LProg.work, hc]; omega
  · intro Z hP hb hh; simp only [LProg.Fits, hc]; exact f Z hP hb hh

end Loop

/-! ### The encoding of a sum -/

/-- The add instructions of a sum, last term first. -/
def RA : List WExp → List ℤ
  | [] => []
  | e :: es => RA es ++ [2, opd (1 + (WExp.sumE es).size) e, -1, 0]

theorem opd_sumE (k : ℕ) (l : List WExp) : opd k (WExp.sumE l) = -(k : ℤ) := by cases l <;> rfl

theorem code_sumE (l : List WExp) : code (WExp.sumE l) = -1 := by cases l <;> rfl

theorem encWE_sumE : ∀ l : List WExp, encWE (WExp.sumE l) = l.flatMap encWE ++ [1, 0, 0, 0] ++ RA l
  | [] => rfl
  | e :: es => by
    simp only [WExp.sumE, encWE, encWE_sumE es, opd_sumE, RA, List.flatMap_cons, List.append_assoc]
    simp

theorem RA_length : ∀ l : List WExp, (RA l).length = 4 * l.length
  | [] => rfl
  | e :: es => by simp [RA, RA_length es]; ring

/-! ### The add instruction of the reverse pass -/

theorem revOut_spec (d1 : ℕ) (env' : List ℤ) (S len ck : ℤ) (m : Mem) (hd : env'.length = d1 + 10)
    (hS : env'.getD (d1 + 3) 0 = S) (hL : env'.getD (d1 + 6) 0 = len) (hC : env'.getD (d1 + 9) 0 = ck) :
    (revOut d1).run env' m = ⟨m.buf ++ [2, if ck < 0 then -(S + 1) else ck, -1, 0], m.heap ++ [len / 4 + (S + 1)]⟩ ∧
    (revOut d1).work env' m = 16 ∧
    ∀ Z, 1 ≤ Z → (S + 1).natAbs < 2 ^ Z → (len / 4 + (S + 1)).natAbs < 2 ^ Z → (len / 4).natAbs < 2 ^ Z →
      m.buf.length + 4 < 2 ^ Z → m.heap.length + 1 < 2 ^ Z → (revOut d1).Fits Z env' m := by
  have l3 : ∀ X : List ℤ, (env' ++ X).getD (d1 + 3) 0 = S := fun X => by rw [gD_lt (by omega), hS]
  have l6 : ∀ X : List ℤ, (env' ++ X).getD (d1 + 6) 0 = len := fun X => by rw [gD_lt (by omega), hL]
  have l9 : ∀ X : List ℤ, (env' ++ X).getD (d1 + 9) 0 = ck := fun X => by rw [gD_lt (by omega), hC]
  have lj : ∀ (X : List ℤ) (j : ℕ), (env' ++ X).getD (d1 + 10 + j) 0 = X.getD j 0 := fun X j => by
    rw [← hd, gD_len]
  have l10 : ∀ X : List ℤ, (env' ++ X).getD (d1 + 10) 0 = X.getD 0 0 := fun X => by simpa using lj X 0
  have l11 : ∀ X : List ℤ, (env' ++ X).getD (d1 + 11) 0 = X.getD 1 0 := fun X => lj X 1
  have l12 : ∀ X : List ℤ, (env' ++ X).getD (d1 + 12) 0 = X.getD 2 0 := fun X => lj X 2
  have l13 : ∀ X : List ℤ, (env' ++ X).getD (d1 + 13) 0 = X.getD 3 0 := fun X => lj X 3
  have l14 : ∀ X : List ℤ, (env' ++ X).getD (d1 + 14) 0 = X.getD 4 0 := fun X => lj X 4
  by_cases h : ck < 0
  · refine ⟨?_, ?_, ?_⟩
    · simp only [revOut, LProg.run, Atom.ev, Op.app, hC, List.append_assoc, List.cons_append, List.nil_append,
        l3, l6, l10, l11, l12, l13, l14, List.getD_cons_zero, List.getD_cons_succ, h, ↓reduceIte, ne_eq,
        one_ne_zero, not_false_eq_true, zero_sub]
    · simp only [revOut, LProg.work, Atom.ev, Op.app, hC, List.append_assoc, List.cons_append,
        List.nil_append, l3, l6, l10, l11, l13, List.getD_cons_zero, List.getD_cons_succ, h,
        ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    · intro Z hZ h1 h2 h3 hb hh
      have : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      simp only [revOut, LProg.Fits, LProg.run, Atom.ev, Op.app, hC, List.append_assoc, List.cons_append,
        List.nil_append, l3, l6, l10, l11, l12, l13, List.getD_cons_zero, List.getD_cons_succ, h,
        ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, List.length_append, List.length_cons,
        List.length_nil, zero_sub, Int.natAbs_neg]
      exact ⟨by simp; omega, h1, h1, h3, h2, by omega, by omega, by omega, by omega, by omega⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [revOut, LProg.run, Atom.ev, Op.app, hC, List.append_assoc, List.cons_append, List.nil_append,
        l3, l6, l9, l10, l11, l13, l14, List.getD_cons_zero, List.getD_cons_succ, h, ↓reduceIte, ne_eq,
        not_true_eq_false, zero_sub]
    · simp only [revOut, LProg.work, Atom.ev, Op.app, hC, List.append_assoc, List.cons_append,
        List.nil_append, l3, l6, l10, l11, l13, List.getD_cons_zero, List.getD_cons_succ, h,
        ↓reduceIte, ne_eq, not_true_eq_false]
    · intro Z hZ h1 h2 h3 hb hh
      have : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      simp only [revOut, LProg.Fits, LProg.run, Atom.ev, Op.app, hC, List.append_assoc, List.cons_append,
        List.nil_append, l3, l6, l9, l10, l11, l13, List.getD_cons_zero, List.getD_cons_succ, h,
        ↓reduceIte, ne_eq, not_true_eq_false, List.length_append, List.length_cons,
        List.length_nil, zero_sub, Int.natAbs_neg]
      exact ⟨by simp, h1, h1, h3, h2, by omega, by omega, by omega, by omega, by omega⟩

variable {E : Env} {Y : Lay} {lvs ctx U : List ℕ}

/-- **One step of the reverse pass**: term `k = n - 1 - i` re-run under `count`, the size `S` of the
rest on the heap top. -/
theorem revStep_spec {rev : ℕ → ℕ → LProg} {es : ℕ → WExp} {wt : ℕ} {Lt : ℕ → ℕ → Prop} {n : ℕ}
    (hT : ∀ r < n, ∀ lev, TSpec E Y (lvs ++ [lev]) (ctx ++ [r]) U (rev lev) (es r) wt (Lt r))
    (env1 : List ℤ) (h1 : 1 ≤ env1.length) (hn : env1.getD (env1.length - 1) 0 = n)
    (hl : LvOK Y lvs ctx env1) (i : ℕ) (hi : i < n) (m : Mem) (H : List ℤ) (S : ℕ)
    (hm : m.heap = H ++ [(S : ℤ)]) (hh : HOK E Y U env1 m) :
    ∃ J, (revStep rev env1.length).run (env1 ++ [(i : ℤ)]) m =
        ⟨m.buf ++ [2, opd (1 + S) (es (n - 1 - i)), -1, 0],
          m.heap ++ J ++ [code (es (n - 1 - i))] ++ [((S + (es (n - 1 - i)).size + 1 : ℕ) : ℤ)]⟩ ∧
      (encWE (es (n - 1 - i))).length + J.length + 1 ≤ wt ∧
      (revStep rev env1.length).work (env1 ++ [(i : ℤ)]) m ≤ wt + 30 ∧
      ∀ Z, Lt (n - 1 - i) Z → 1 ≤ Z → n < 2 ^ Z → m.buf.length + wt + 5 < 2 ^ Z →
        m.heap.length + wt + 6 < 2 ^ Z → S + (es (n - 1 - i)).size + 2 < 2 ^ Z →
        (revStep rev env1.length).Fits Z (env1 ++ [(i : ℤ)]) m := by
  obtain ⟨k, hk⟩ : ∃ k, k = n - 1 - i := ⟨_, rfl⟩
  rw [← hk]
  have hkz : (n : ℤ) - i - 1 = (k : ℤ) := by omega
  -- the environments of the step
  have hdI : (env1 ++ [(i : ℤ)]).length = env1.length + 1 := by simp
  have g3a : ∀ X : List ℤ, (env1 ++ [(i : ℤ)] ++ X).getD (env1.length - 1) 0 = n := fun X => by
    rw [List.append_assoc, gD_lt (by omega), hn]
  have g3b : ∀ X : List ℤ, (env1 ++ [(i : ℤ)] ++ X).getD env1.length 0 = i := fun X => by
    rw [List.append_assoc, gD_len0]; rfl
  have g4 : (env1 ++ [(i : ℤ)] ++ [((H.length + 1 : ℕ) : ℤ), (H.length : ℤ), (S : ℤ)] ++
      [(n : ℤ) - i]).getD (env1.length + 4) 0 = (n : ℤ) - i := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [gD_len]; rfl
  set EC : List ℤ := env1 ++ [(i : ℤ)] ++ [((H.length + 1 : ℕ) : ℤ), (H.length : ℤ), (S : ℤ)] ++
      [(n : ℤ) - i] ++ [(n : ℤ) - i - 1] with hEC
  have lC : EC.length = env1.length + 6 := by simp [hEC]
  have eEC : ∀ X : List ℤ, EC ++ X = env1 ++ ([(i : ℤ), ((H.length + 1 : ℕ) : ℤ), (H.length : ℤ), (S : ℤ),
      (n : ℤ) - i, (n : ℤ) - i - 1] ++ X) := fun X => by simp [hEC]
  -- the term `k`, run under `count`
  have hlP : LvOK Y (lvs ++ [env1.length + 5]) (ctx ++ [k]) (EC ++ [(m.buf.length : ℤ)]) := by
    rw [eEC]
    refine (hl.ext _).snoc (by simp) ?_
    rw [gD_len]; simp [hkz]
  have hhP : HOK E Y U (EC ++ [(m.buf.length : ℤ)]) m := by rw [eEC]; exact hh.ext _
  obtain ⟨J, r1, r2, r3, r4⟩ := hT k (by omega) (env1.length + 5) (env1.length + 7) (EC ++ [(m.buf.length : ℤ)]) m
    (by simp [lC]) hlP hhP
  set mB : Mem := ⟨m.buf, m.heap ++ J ++ [code (es k)]⟩ with hmB
  set lenZ : ℤ := (((m.buf ++ encWE (es k)).length - m.buf.length : ℕ) : ℤ) with hlenZ
  have hlen : lenZ = 4 * ((es k).size : ℤ) := by
    rw [hlenZ, List.length_append, encWE_length]; omega
  set ED : List ℤ := EC ++ [lenZ] ++ [(((m.heap ++ J).length + 1 : ℕ) : ℤ), ((m.heap ++ J).length : ℤ),
    code (es k)] with hED
  have lD : ED.length = env1.length + 10 := by simp [hED, lC]
  have dS : ED.getD (env1.length + 3) 0 = S := by
    rw [hED, List.append_assoc, eEC, gD_len]; rfl
  have dL : ED.getD (env1.length + 6) 0 = lenZ := by
    rw [hED, List.append_assoc, ← lC, gD_len0]; rfl
  have dC : ED.getD (env1.length + 9) 0 = code (es k) := by
    rw [hED, show env1.length + 9 = (EC ++ [lenZ]).length + 2 by simp [lC], gD_len]; rfl
  obtain ⟨o1, o2, o3⟩ := revOut_spec env1.length ED (S : ℤ) lenZ (code (es k)) mB lD dS dL dC
  have hS' : lenZ / 4 + ((S : ℤ) + 1) = ((S + (es k).size + 1 : ℕ) : ℤ) := by rw [hlen]; push_cast; omega
  have hop : (if code (es k) < 0 then -((S : ℤ) + 1) else code (es k)) = opd (1 + S) (es k) := by
    rw [← opd_code]; split_ifs <;> push_cast <;> ring
  -- the count and its body
  have hcnt : (LProg.count (rev (env1.length + 5) (env1.length + 7)) (rt1 (env1.length + 7) (revOut env1.length))).run
      EC m = ⟨m.buf ++ [2, opd (1 + S) (es k), -1, 0],
        m.heap ++ J ++ [code (es k)] ++ [((S + (es k).size + 1 : ℕ) : ℤ)]⟩ := by
    simp only [LProg.run]
    rw [r1]
    rw [rt1_run _ _ _ (mB) (m.heap ++ J) (code (es k)) (by simp [lC]) rfl]
    rw [show EC ++ [lenZ] ++ [(((m.heap ++ J).length + 1 : ℕ) : ℤ), ((m.heap ++ J).length : ℤ), code (es k)] = ED
      from rfl, o1, hS', hop]
  have hcw : (LProg.count (rev (env1.length + 5) (env1.length + 7)) (rt1 (env1.length + 7) (revOut env1.length))).work
      EC m ≤ wt + 24 := by
    simp only [LProg.work]
    rw [r1]
    rw [rt1_work _ _ _ (mB) (m.heap ++ J) (code (es k)) (by simp [lC]) rfl]
    rw [show EC ++ [lenZ] ++ [(((m.heap ++ J).length + 1 : ℕ) : ℤ), ((m.heap ++ J).length : ℤ), code (es k)] = ED
      from rfl, o2]
    omega
  have hcf : ∀ Z, Lt k Z → 1 ≤ Z → m.buf.length + wt + 5 < 2 ^ Z → m.heap.length + wt + 6 < 2 ^ Z →
      S + (es k).size + 2 < 2 ^ Z →
      (LProg.count (rev (env1.length + 5) (env1.length + 7)) (rt1 (env1.length + 7) (revOut env1.length))).Fits
        Z EC m := by
    intro Z hL hZ hb hp hSZ
    simp only [LProg.Fits]
    rw [r1]
    refine ⟨r4 Z hL hZ (by omega) (by omega), ?_⟩
    refine rt1_fits _ _ _ (mB) (m.heap ++ J) (code (es k)) Z (by simp [lC]) rfl (by simp; omega) ?_
    rw [show EC ++ [lenZ] ++ [(((m.heap ++ J).length + 1 : ℕ) : ℤ), ((m.heap ++ J).length : ℤ), code (es k)] = ED
      from rfl]
    refine o3 Z hZ (by omega) (by rw [hS']; simp; omega) (by rw [hlen]; simp; omega) (by simp [hmB]; omega)
      (by simp [hmB]; omega)
  have bR : ∀ (o : Op) (x y : Atom) (B : LProg) (e : List ℤ) (mm : Mem),
      (LProg.bind o x y B).run e mm = B.run (e ++ [o.app (x.ev e) (y.ev e)]) mm := fun _ _ _ _ _ _ => rfl
  have bW : ∀ (o : Op) (x y : Atom) (B : LProg) (e : List ℤ) (mm : Mem),
      (LProg.bind o x y B).work e mm = 1 + B.work (e ++ [o.app (x.ev e) (y.ev e)]) mm := fun _ _ _ _ _ _ => rfl
  have bF : ∀ (o : Op) (x y : Atom) (B : LProg) (Z : ℕ) (e : List ℤ) (mm : Mem),
      (LProg.bind o x y B).Fits Z e mm =
        ((o.app (x.ev e) (y.ev e)).natAbs < 2 ^ Z ∧ B.Fits Z (e ++ [o.app (x.ev e) (y.ev e)]) mm) :=
    fun _ _ _ _ _ _ _ => rfl
  refine ⟨J, ?_, r2, ?_, ?_⟩
  · simp only [revStep]
    rw [rt1_run _ _ _ m H S hdI hm, bR, bR]
    simp only [Atom.ev, Op.app, g3a, g3b, g4]
    rw [← hEC, hcnt]
  · simp only [revStep]
    rw [rt1_work _ _ _ m H S hdI hm, bW, bW]
    simp only [Atom.ev, Op.app, g3a, g3b, g4]
    rw [← hEC]
    omega
  · intro Z hL hZ hnZ hb hp hSZ
    simp only [revStep]
    refine rt1_fits _ _ _ m H S Z hdI hm (by rw [hm] at hp; simp at hp; omega) ?_
    rw [bF, bF]
    simp only [Atom.ev, Op.app, g3a, g3b, g4]
    rw [← hEC]
    exact ⟨by omega, by omega, hcf Z hL hZ hb hp hSZ⟩

/-! ### Iterations, last step first -/

theorem iterM_snoc (f : ℕ → Mem → Mem) : ∀ k i m, iterM f i (k + 1) m = f (i + k) (iterM f i k m)
  | 0, i, m => by simp [iterM]
  | k + 1, i, m => by
    rw [iterM, iterM_snoc f k (i + 1), iterM, show i + 1 + k = i + (k + 1) by omega]

theorem iterW_snoc (f : ℕ → Mem → Mem) (g : ℕ → Mem → ℕ) : ∀ k i m,
    iterW f g i (k + 1) m = iterW f g i k m + (g (i + k) (iterM f i k m) + 2)
  | 0, i, m => by simp [iterW, iterM]
  | k + 1, i, m => by
    rw [iterW, iterW_snoc f g k (i + 1), iterW, iterM, show i + 1 + k = i + (k + 1) by omega]; omega

theorem iterF_snoc (f : ℕ → Mem → Mem) (F : ℕ → Mem → Prop) : ∀ k i m,
    iterF f F i (k + 1) m ↔ iterF f F i k m ∧ F (i + k) (iterM f i k m)
  | 0, i, m => by simp [iterF, iterM]
  | k + 1, i, m => by
    rw [iterF, iterF_snoc f F k (i + 1), iterF, iterM, show i + 1 + k = i + (k + 1) by omega]; tauto

theorem size_sumE_drop : ∀ (l : List WExp) (k : ℕ), (WExp.sumE (l.drop k)).size ≤ (WExp.sumE l).size
  | [], k => by simp
  | e :: es, 0 => le_rfl
  | e :: es, k + 1 => by
    simp only [List.drop_succ_cons]
    have := size_sumE_drop es k
    simp only [WExp.sumE, WExp.size]; omega

theorem drop_cons_eq {l : List WExp} {k : ℕ} (hk : k < l.length) : l.drop k = l[k] :: l.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk]

/-- **The reverse pass.** -/
theorem revLoop_spec {rev : ℕ → ℕ → LProg} {es : ℕ → WExp} {wt : ℕ} {Lt : ℕ → ℕ → Prop} {n : ℕ}
    (hT : ∀ r < n, ∀ lev, TSpec E Y (lvs ++ [lev]) (ctx ++ [r]) U (rev lev) (es r) wt (Lt r))
    (env1 : List ℤ) (h1 : 1 ≤ env1.length) (hn : env1.getD (env1.length - 1) 0 = n)
    (hl : LvOK Y lvs ctx env1) (m0 : Mem) (H0 : List ℤ) (hm0 : m0.heap = H0 ++ [1])
    (hh0 : HOK E Y U env1 ⟨m0.buf, H0⟩) : ∀ j ≤ n, ∃ X,
      iterM (fun i m' => (revStep rev env1.length).run (env1 ++ [(i : ℤ)]) m') 0 j m0 =
        ⟨m0.buf ++ RA (((List.range n).map es).drop (n - j)),
          H0 ++ X ++ [((WExp.sumE (((List.range n).map es).drop (n - j))).size : ℤ)]⟩ ∧
      X.length ≤ j * (wt + 6) ∧
      iterW (fun i m' => (revStep rev env1.length).run (env1 ++ [(i : ℤ)]) m')
        (fun i m' => (revStep rev env1.length).work (env1 ++ [(i : ℤ)]) m') 0 j m0 ≤ j * (wt + 32) ∧
      ∀ Z, (∀ r < n, Lt r Z) → 1 ≤ Z → n < 2 ^ Z → m0.buf.length + n * (wt + 6) < 2 ^ Z →
        m0.heap.length + n * (wt + 6) < 2 ^ Z →
        (WExp.sumE ((List.range n).map es)).size + 1 < 2 ^ Z →
        iterF (fun i m' => (revStep rev env1.length).run (env1 ++ [(i : ℤ)]) m')
          (fun i m' => (revStep rev env1.length).Fits Z (env1 ++ [(i : ℤ)]) m') 0 j m0
  | 0, _ => by
    refine ⟨[], ?_, by simp, by simp [iterW], fun _ _ _ _ _ _ _ => trivial⟩
    have hd : List.drop n (List.map es (List.range n)) = [] := by simp
    obtain ⟨b0, h0⟩ := m0
    simp only at hm0
    simp [iterM, hd, RA, WExp.sumE, WExp.size, hm0]
  | j + 1, hj => by
    obtain ⟨X, r1, g1, w1, f1⟩ := revLoop_spec hT env1 h1 hn hl m0 H0 hm0 hh0 j (by omega)
    set l := (List.range n).map es with hl'
    have hll : l.length = n := by simp [hl']
    have hk : n - (j + 1) < l.length := by omega
    have hdrop : l.drop (n - (j + 1)) = es (n - 1 - j) :: l.drop (n - j) := by
      rw [drop_cons_eq hk]
      have e1 : n - (j + 1) + 1 = n - j := by omega
      rw [e1]; simp [hl', show n - (j + 1) = n - 1 - j by omega]
    set S := (WExp.sumE (l.drop (n - j))).size with hS
    set mj : Mem := ⟨m0.buf ++ RA (l.drop (n - j)), H0 ++ X ++ [(S : ℤ)]⟩ with hmj
    have hhj : HOK E Y U env1 mj := by
      have := hh0.heap (m0.buf ++ RA (l.drop (n - j))) (X ++ [(S : ℤ)])
      rw [hmj, List.append_assoc]; exact this
    obtain ⟨J, s1, s2, s3, s4⟩ := revStep_spec hT env1 h1 hn hl j (by omega) mj (H0 ++ X) S rfl hhj
    have hSz : (WExp.sumE (l.drop (n - (j + 1)))).size = S + (es (n - 1 - j)).size + 1 := by
      rw [hdrop, hS]; simp only [WExp.sumE, WExp.size]; omega
    refine ⟨X ++ [(S : ℤ)] ++ J ++ [code (es (n - 1 - j))], ?_, ?_, ?_, ?_⟩
    · rw [iterM_snoc, Nat.zero_add, r1, s1, hdrop, RA, ← hdrop, hSz]
      simp [hmj, hS, List.append_assoc]
    · simp only [List.length_append, List.length_singleton]; rw [Nat.succ_mul]; omega
    · rw [iterW_snoc, Nat.zero_add, r1]; rw [Nat.succ_mul]; omega
    · intro Z hL hZ hnZ hb hp hsz
      rw [iterF_snoc, Nat.zero_add, r1]
      refine ⟨f1 Z hL hZ hnZ hb hp hsz, s4 Z (hL _ (by omega)) hZ hnZ ?_ ?_ ?_⟩
      · have : (RA (l.drop (n - j))).length = 4 * j := by
          rw [RA_length]; simp [hll]; omega
        simp only [hmj, List.length_append, this]
        have : (j + 1) * (wt + 6) ≤ n * (wt + 6) := Nat.mul_le_mul_right _ (by omega)
        have h4 : 4 * j ≤ j * (wt + 6) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        rw [Nat.succ_mul] at this
        omega
      · simp only [hmj, List.length_append, List.length_singleton]
        have e0 := congrArg List.length hm0
        simp only [List.length_append, List.length_singleton] at e0
        have : (j + 1) * (wt + 6) ≤ n * (wt + 6) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        omega
      · have := size_sumE_drop l (n - (j + 1))
        omega

theorem sumTail_run (rev : ℕ → ℕ → LProg) (D : ℕ) (e : List ℤ) (mm : Mem) :
    (sumTail rev D).run e mm =
      ⟨((LProg.loop (.var (D - 1)) (revStep rev D)).run e ⟨mm.buf ++ [1, 0, 0, 0], mm.heap ++ [1]⟩).buf,
        ((LProg.loop (.var (D - 1)) (revStep rev D)).run e ⟨mm.buf ++ [1, 0, 0, 0], mm.heap ++ [1]⟩).heap ++
          [-1]⟩ := by
  simp only [sumTail, LProg.run, Atom.ev, List.append_assoc, List.cons_append, List.nil_append]

theorem sumTail_work (rev : ℕ → ℕ → LProg) (D : ℕ) (e : List ℤ) (mm : Mem) :
    (sumTail rev D).work e mm =
      12 + (LProg.loop (.var (D - 1)) (revStep rev D)).work e ⟨mm.buf ++ [1, 0, 0, 0], mm.heap ++ [1]⟩ := by
  simp only [sumTail, LProg.work, LProg.run, Atom.ev, List.append_assoc, List.cons_append, List.nil_append]
  omega

theorem sumTail_fits (rev : ℕ → ℕ → LProg) (D : ℕ) (e : List ℤ) (mm : Mem) (Z : ℕ)
    (hb : mm.buf.length + 4 < 2 ^ Z) (hh : mm.heap.length + 1 < 2 ^ Z)
    (hL : (LProg.loop (.var (D - 1)) (revStep rev D)).Fits Z e ⟨mm.buf ++ [1, 0, 0, 0], mm.heap ++ [1]⟩)
    (hP : ((LProg.loop (.var (D - 1)) (revStep rev D)).run e
      ⟨mm.buf ++ [1, 0, 0, 0], mm.heap ++ [1]⟩).heap.length + 1 < 2 ^ Z) :
    (sumTail rev D).Fits Z e mm := by
  simp only [sumTail, LProg.Fits, LProg.run, Atom.ev, List.append_assoc, List.cons_append, List.nil_append,
    List.length_append, List.length_cons, List.length_nil]
  exact ⟨by omega, by omega, by omega, by omega, by omega, hL, hP⟩

/-- **A sum** of the terms `es r`, `r < n`. -/
theorem TSpec.sum {Pm : ℕ → (ℕ → LProg) → LProg} {Pt : ℕ → ℕ → LProg} {n : ℕ} {es : ℕ → WExp}
    {wm wt : ℕ} {Lm : ℕ → Prop} {Lt : ℕ → ℕ → Prop} (hM : NSpec E Y lvs ctx U Pm (n : ℤ) wm Lm)
    (hT : ∀ r < n, ∀ lev, TSpec E Y (lvs ++ [lev]) (ctx ++ [r]) U (Pt lev) (es r) wt (Lt r)) :
    TSpec E Y lvs ctx U (fun d => Pm d (fun d1 => .seq (.loop (.var (d1 - 1)) (Pt d1 (d1 + 1)))
      (sumTail Pt d1))) (WExp.sumE ((List.range n).map es)) (wm + 20 + n * (2 * wt + 40))
      (fun Z => Lm Z ∧ n < 2 ^ Z ∧ ∀ r < n, Lt r Z) := by
  intro d env m hd hl hh
  subst hd
  beta_reduce
  obtain ⟨pre, h1, h2, h3⟩ := hM env.length
    (fun d1 => .seq (.loop (.var (d1 - 1)) (Pt d1 (d1 + 1))) (sumTail Pt d1)) env m rfl hl hh
  set env1 := env ++ pre ++ [(n : ℤ)] with he1
  have hd1 : env1.length = env.length + pre.length + 1 := by simp [he1]; omega
  have hl1 : LvOK Y lvs ctx env1 := by rw [he1, List.append_assoc]; exact hl.ext _
  have hh1 : HOK E Y U env1 m := by rw [he1, List.append_assoc]; exact hh.ext _
  have hn : env1.getD (env1.length - 1) 0 = n := by
    rw [hd1, Nat.add_sub_cancel, he1, List.append_assoc, gD_len, gD_len0]; rfl
  have hc' : (env1.getD (env.length + pre.length + 1 - 1) 0).toNat = n := by
    simp only [show env.length + pre.length + 1 - 1 = env1.length - 1 by rw [hd1], hn, Int.toNat_natCast]
  have hc : ((Atom.var (env.length + pre.length + 1 - 1)).ev env1).toNat = n := hc'
  -- the forward pass
  obtain ⟨JF, f1, f2, f3, f4⟩ := loop_gen (body := Pt (env.length + pre.length + 1) (env.length + pre.length + 1 + 1))
    (env := env1) (Q := fun m' => HOK E Y U env1 m') (g := fun r => encWE (es r)) (wI := wt)
    (P := fun Z => (∀ r < n, Lt r Z) ∧ 1 ≤ Z) (.var (env.length + pre.length + 1 - 1)) n hc
    (fun m' X J h => h.heap _ _) (fun r hr m' hm' => by
      have hlr : LvOK Y (lvs ++ [env.length + pre.length + 1]) (ctx ++ [r]) (env1 ++ [(r : ℤ)]) :=
        (hl1.ext _).snoc (by simp [hd1]) (by rw [← hd1, gD_len0]; rfl)
      obtain ⟨J, t1, t2, t3, t4⟩ := hT r hr (env.length + pre.length + 1) (env.length + pre.length + 1 + 1)
        (env1 ++ [(r : ℤ)]) m' (by simp [hd1]) hlr (hm'.ext _)
      exact ⟨J ++ [code (es r)], by rw [t1, List.append_assoc], by simp; omega, t3,
        fun Z hP hb hp => t4 Z (hP.1 r hr) hP.2 hb hp⟩) m hh1
  set l := (List.range n).map es with hl'
  have hF : (List.range n).flatMap (fun r => encWE (es r)) = l.flatMap encWE := by
    rw [hl', List.flatMap_map]
  rw [hF] at f1 f2
  set mF : Mem := ⟨m.buf ++ l.flatMap encWE, m.heap ++ JF⟩ with hmF
  set mT : Mem := ⟨mF.buf ++ [1, 0, 0, 0], mF.heap ++ [1]⟩ with hmT
  have hhT : HOK E Y U env1 ⟨mT.buf, mF.heap⟩ := hh1.heap _ _
  obtain ⟨X, q1, q2, q3, q4⟩ := revLoop_spec hT env1 (by omega) hn hl1 mT mF.heap rfl hhT n le_rfl
  rw [hd1] at q1 q3 q4
  simp only [Nat.sub_self, List.drop_zero] at q1 q4
  rw [← hl'] at q1 q4
  have hlen : (encWE (WExp.sumE l)).length = 4 * (WExp.sumE l).size := encWE_length _
  have hRA : (RA l).length = 4 * n := by rw [RA_length]; simp [hl']
  have hXn : X.length ≤ n * (wt + 6) := q2
  have hsz : (encWE (WExp.sumE l)).length = (l.flatMap encWE).length + 4 + 4 * n := by
    rw [encWE_sumE]; simp [hRA]; omega
  have sR : ∀ (p q : LProg) (e : List ℤ) (mm : Mem), (LProg.seq p q).run e mm = q.run e (p.run e mm) :=
    fun _ _ _ _ => rfl
  have sW : ∀ (p q : LProg) (e : List ℤ) (mm : Mem),
      (LProg.seq p q).work e mm = p.work e mm + q.work e (p.run e mm) := fun _ _ _ _ => rfl
  have sF : ∀ (p q : LProg) (Z : ℕ) (e : List ℤ) (mm : Mem),
      (LProg.seq p q).Fits Z e mm = (p.Fits Z e mm ∧ q.Fits Z e (p.run e mm)) := fun _ _ _ _ _ => rfl
  -- the tail
  have hloop : (LProg.loop (.var (env.length + pre.length + 1 - 1)) (revStep Pt (env.length + pre.length + 1))).run
      env1 mT = ⟨mT.buf ++ RA l, mF.heap ++ X ++ [((WExp.sumE l).size : ℤ)]⟩ := by
    simp only [LProg.run]; rw [hc]; exact q1
  have tail : (sumTail Pt (env.length + pre.length + 1)).run env1 mF =
      ⟨mT.buf ++ RA l, mF.heap ++ X ++ [((WExp.sumE l).size : ℤ)] ++ [-1]⟩ := by
    rw [sumTail_run]
    rw [show (⟨mF.buf ++ [1, 0, 0, 0], mF.heap ++ [1]⟩ : Mem) = mT from rfl, hloop]
  have tailW : (sumTail Pt (env.length + pre.length + 1)).work env1 mF ≤ 16 + n * (wt + 32) := by
    rw [sumTail_work, show (⟨mF.buf ++ [1, 0, 0, 0], mF.heap ++ [1]⟩ : Mem) = mT from rfl]
    simp only [LProg.work]; rw [hc]
    omega
  have hW1 : n * (2 * wt + 40) = n * (wt + 32) + n * (wt + 2) + 6 * n := by ring
  have hW3 : n * (wt + 6) + n * wt + 34 * n = n * (2 * wt + 40) := by ring
  have h4n : 4 * n ≤ n * (wt + 6) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨JF ++ X ++ [((WExp.sumE l).size : ℤ)], ?_, ?_, ?_, ?_⟩
  · rw [h1, sR, f1, tail, code_sumE, encWE_sumE]
    simp [hmT, hmF, List.append_assoc]
  · simp only [List.length_append, List.length_singleton]; omega
  · refine h2.trans ?_
    rw [sW, f1]
    have := tailW
    omega
  · intro Z hL hZ hb hp
    refine h3 Z hL.1 hZ (by omega) ?_
    rw [sF, f1]
    refine ⟨f4 Z ⟨hL.2.2, hZ⟩ (by omega) (by omega), ?_⟩
    refine sumTail_fits _ _ _ _ Z (by simp only [hmF, List.length_append]; omega)
      (by simp only [hmF, List.length_append]; omega) ?_ ?_
    · rw [show (⟨mF.buf ++ [1, 0, 0, 0], mF.heap ++ [1]⟩ : Mem) = mT from rfl]
      simp only [LProg.Fits]; rw [hc]
      refine q4 Z hL.2.2 hZ hL.2.1 ?_ ?_ ?_
      · simp only [hmT, hmF, List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [hmT, hmF, List.length_append, List.length_cons, List.length_nil]; omega
      · omega
    · rw [show (⟨mF.buf ++ [1, 0, 0, 0], mF.heap ++ [1]⟩ : Mem) = mT from rfl, hloop]
      simp only [hmF, List.length_append, List.length_singleton]; omega

end TC

end LP

end IBC

end LinearQuerySynthesis
