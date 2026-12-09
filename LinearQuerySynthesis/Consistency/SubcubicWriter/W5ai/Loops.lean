import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ai.Progs
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-!
Closed forms of the loops of `powS` (push `top * b`) and `halfS` (push `top / 2` when nonzero): run,
work and `Fits`, by induction on the number of steps. The loop body's environment is any `envF i` of
the right length (so the lemmas rewrite the loops of `LProg.run` by higher-order matching). Also loops
whose body only appends a function of the counter.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP

/-! ### Reading -/

theorem top_read (H : List ℤ) (x : ℤ) : (H ++ [x]).getD ((((H ++ [x]).length : ℕ) : ℤ) - 1).toNat 0 = x := by
  have e : ((((H ++ [x]).length : ℕ) : ℤ) - 1).toNat = H.length := by simp
  rw [e, getD_len]
  rfl

/-- The environment of a step: `env`, then four bound values. -/
theorem getD_env4 (env : List ℤ) (a b c d : ℤ) :
    (env ++ [a]).getD env.length 0 = a ∧ (env ++ [a] ++ [b]).getD (env.length + 1) 0 = b ∧
      (env ++ [a] ++ [b] ++ [c]).getD (env.length + 2) 0 = c ∧
      (env ++ [a] ++ [b] ++ [c] ++ [d]).getD (env.length + 3) 0 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [getD_len]; rfl
  · rw [List.append_assoc, getD_len_add]; rfl
  · rw [List.append_assoc, List.append_assoc, getD_len_add]; rfl
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, getD_len_add]; rfl

/-! ### Powers -/

/-- The powers `x b^j`, `j < r`. -/
def powT0 (x b : ℤ) (r : ℕ) : List ℤ := (List.range r).map fun j => x * b ^ j

theorem powT0_succ (x b : ℤ) (r : ℕ) : powT0 x b (r + 1) = x :: powT0 (x * b) b r := by
  simp only [powT0, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, mul_one,
    List.cons.injEq, true_and]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, pow_succ]
  ring

theorem powT0_length (x b : ℤ) (r : ℕ) : (powT0 x b r).length = r := by simp [powT0]

theorem powS_run (env : List ℤ) (n : ℕ) (hn : env.length = n) (b x : ℤ) (buf H : List ℤ) :
    (powS b n).run env ⟨buf, H ++ [x]⟩ = ⟨buf, H ++ [x] ++ [x * b]⟩ := by
  subst hn
  obtain ⟨e0, e1, e2, e3⟩ := getD_env4 env (((H ++ [x]).length : ℕ) : ℤ) ((((H ++ [x]).length : ℕ) : ℤ) - 1)
    x (x * b)
  simp only [powS, LProg.run, Atom.ev, Op.app, e0, e1, top_read, e2, e3]

theorem powS_work1 (env : List ℤ) (b : ℤ) (n : ℕ) (m : Mem) : (powS b n).work env m = 7 := by
  simp [powS, LProg.work]

theorem powS_fits1 (env : List ℤ) (n : ℕ) (hn : env.length = n) (b x : ℤ) (buf H : List ℤ) (Z : ℕ)
    (hL : H.length + 2 < 2 ^ Z) (hv : (x * b).natAbs < 2 ^ Z) :
    (powS b n).Fits Z env ⟨buf, H ++ [x]⟩ := by
  subst hn
  obtain ⟨e0, e1, e2, -⟩ := getD_env4 env (((H ++ [x]).length : ℕ) : ℤ) ((((H ++ [x]).length : ℕ) : ℤ) - 1)
    x (x * b)
  simp only [powS, LProg.Fits, Atom.ev, Op.app, e0, e1, top_read, e2]
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    Int.natAbs_natCast, Int.toNat_natCast]
  exact ⟨by omega, by omega, hv, by omega⟩

theorem powS_iter (envF : ℕ → List ℤ) (n : ℕ) (hn : ∀ i, (envF i).length = n) (b : ℤ) :
    ∀ (r i : ℕ) (x : ℤ) (buf H : List ℤ),
    iterM (fun i m' => (powS b n).run (envF i) m') i r ⟨buf, H ++ [x]⟩ =
      ⟨buf, H ++ powT0 x b r ++ [x * b ^ r]⟩
  | 0, i, x, buf, H => by simp [iterM, powT0]
  | r + 1, i, x, buf, H => by
    simp only [iterM]
    rw [powS_run (envF i) n (hn i), powS_iter envF n hn b r (i + 1) (x * b) buf (H ++ [x]), powT0_succ,
      show x * b * b ^ r = x * b ^ (r + 1) by ring]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem powS_work (envF : ℕ → List ℤ) (n : ℕ) (hn : ∀ i, (envF i).length = n) (b : ℤ) :
    ∀ (r i : ℕ) (x : ℤ) (buf H : List ℤ),
    iterW (fun i m' => (powS b n).run (envF i) m') (fun i m' => (powS b n).work (envF i) m')
      i r ⟨buf, H ++ [x]⟩ = 9 * r
  | 0, i, x, buf, H => rfl
  | r + 1, i, x, buf, H => by
    simp only [iterW]
    rw [powS_run (envF i) n (hn i), powS_work envF n hn b r (i + 1) (x * b) buf (H ++ [x]), powS_work1]
    ring

theorem powS_fits (envF : ℕ → List ℤ) (n : ℕ) (hn : ∀ i, (envF i).length = n) (b : ℤ) (Z : ℕ) :
    ∀ (r i : ℕ) (x : ℤ) (buf H : List ℤ), H.length + r + 2 < 2 ^ Z →
    (∀ j ≤ r, (x * b ^ j).natAbs < 2 ^ Z) →
    iterF (fun i m' => (powS b n).run (envF i) m') (fun i m' => (powS b n).Fits Z (envF i) m')
      i r ⟨buf, H ++ [x]⟩
  | 0, _, _, _, _, _, _ => trivial
  | r + 1, i, x, buf, H, hL, hv => by
    refine ⟨?_, ?_⟩
    · have h1 := hv 1 (by omega)
      rw [pow_one] at h1
      exact powS_fits1 (envF i) n (hn i) b x buf H Z (by omega) h1
    · show iterF _ _ (i + 1) r ((powS b n).run (envF i) ⟨buf, H ++ [x]⟩)
      rw [powS_run (envF i) n (hn i)]
      refine powS_fits envF n hn b Z r (i + 1) (x * b) buf (H ++ [x]) (by simp; omega) fun j hj => ?_
      have := hv (j + 1) (by omega)
      rwa [pow_succ, mul_comm (b ^ j) b, ← mul_assoc] at this

/-! ### Halving -/

/-- The halves of `t` pushed by `r` halving steps. -/
def halves : ℕ → ℕ → List ℤ
  | 0, _ => []
  | r + 1, t => if t / 2 = 0 then [] else ((t / 2 : ℕ) : ℤ) :: halves r (t / 2)

theorem halves_zero {t : ℕ} (h : t / 2 = 0) : ∀ r, halves r t = []
  | 0 => rfl
  | r + 1 => by simp [halves, h]

theorem halves_length : ∀ (r t : ℕ), (halves r t).length = min r t.log2
  | 0, t => by simp [halves]
  | r + 1, t => by
    by_cases h : t / 2 = 0
    · rw [halves_zero h, Nat.log2_def]
      have : ¬ 2 ≤ t := by omega
      simp [this]
    · simp only [halves, h, ite_false, List.length_cons, halves_length r (t / 2)]
      have e : t.log2 = (t / 2).log2 + 1 := by
        rw [Nat.log2_def t]; simp [show 2 ≤ t by omega]
      rw [e]
      omega

theorem div2_cast (t : ℕ) : (t : ℤ) / 2 = ((t / 2 : ℕ) : ℤ) := by omega

theorem halfS_run (env : List ℤ) (n : ℕ) (hn : env.length = n) (t : ℕ) (buf H : List ℤ) :
    (halfS n).run env ⟨buf, H ++ [(t : ℤ)]⟩ =
      ⟨buf, H ++ [(t : ℤ)] ++ (if t / 2 = 0 then [] else [((t / 2 : ℕ) : ℤ)])⟩ := by
  subst hn
  obtain ⟨e0, e1, e2, e3⟩ := getD_env4 env (((H ++ [(t : ℤ)]).length : ℕ) : ℤ)
    ((((H ++ [(t : ℤ)]).length : ℕ) : ℤ) - 1) (t : ℤ) (((t / 2 : ℕ) : ℤ))
  simp only [halfS, LProg.run, Atom.ev, Op.app, e0, e1, top_read, e2, div2_cast, e3]
  by_cases h : t / 2 = 0
  · simp [h]
  · have h' : ¬ (t : ℤ) / 2 = 0 := by omega
    simp [h, h']

theorem halfS_work1 (env : List ℤ) (n : ℕ) (hn : env.length = n) (t : ℕ) (buf H : List ℤ) :
    (halfS n).work env ⟨buf, H ++ [(t : ℤ)]⟩ = if t / 2 = 0 then 6 else 8 := by
  subst hn
  obtain ⟨e0, e1, e2, e3⟩ := getD_env4 env (((H ++ [(t : ℤ)]).length : ℕ) : ℤ)
    ((((H ++ [(t : ℤ)]).length : ℕ) : ℤ) - 1) (t : ℤ) (((t / 2 : ℕ) : ℤ))
  simp only [halfS, LProg.work, Atom.ev, Op.app, e0, e1, top_read, e2, div2_cast, e3]
  by_cases h : t / 2 = 0
  · simp [h]
  · have h' : ¬ (t : ℤ) / 2 = 0 := by omega
    simp [h, h']

theorem halfS_fits1 (env : List ℤ) (n : ℕ) (hn : env.length = n) (t : ℕ) (buf H : List ℤ) (Z : ℕ)
    (hL : H.length + 2 < 2 ^ Z) (ht : t < 2 ^ Z) :
    (halfS n).Fits Z env ⟨buf, H ++ [(t : ℤ)]⟩ := by
  subst hn
  obtain ⟨e0, e1, e2, e3⟩ := getD_env4 env (((H ++ [(t : ℤ)]).length : ℕ) : ℤ)
    ((((H ++ [(t : ℤ)]).length : ℕ) : ℤ) - 1) (t : ℤ) (((t / 2 : ℕ) : ℤ))
  simp only [halfS, LProg.Fits, Atom.ev, Op.app, e0, e1, top_read, e2, div2_cast, e3]
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    Int.natAbs_natCast, Int.toNat_natCast]
  refine ⟨by omega, by omega, by omega, ?_⟩
  by_cases h : t / 2 = 0
  · simp [h]
  · simp only [ne_eq, Nat.cast_eq_zero, h, not_false_eq_true, ite_true]
    show _ + 1 < _
    omega

theorem halfS_iter (envF : ℕ → List ℤ) (n : ℕ) (hn : ∀ i, (envF i).length = n) :
    ∀ (r i t : ℕ) (buf H : List ℤ),
    iterM (fun i m' => (halfS n).run (envF i) m') i r ⟨buf, H ++ [(t : ℤ)]⟩ =
      ⟨buf, H ++ [(t : ℤ)] ++ halves r t⟩
  | 0, i, t, buf, H => by simp [iterM, halves]
  | r + 1, i, t, buf, H => by
    simp only [iterM]
    rw [halfS_run (envF i) n (hn i)]
    by_cases h : t / 2 = 0
    · simp only [h, ite_true, List.append_nil]
      rw [halfS_iter envF n hn r (i + 1) t buf H, halves_zero h, halves_zero h]
    · simp only [h, ite_false]
      rw [halfS_iter envF n hn r (i + 1) (t / 2) buf (H ++ [(t : ℤ)])]
      simp [halves, h]

theorem halfS_work (envF : ℕ → List ℤ) (n : ℕ) (hn : ∀ i, (envF i).length = n) :
    ∀ (r i t : ℕ) (buf H : List ℤ),
    iterW (fun i m' => (halfS n).run (envF i) m') (fun i m' => (halfS n).work (envF i) m')
      i r ⟨buf, H ++ [(t : ℤ)]⟩ = 8 * r + 2 * (halves r t).length
  | 0, i, t, buf, H => rfl
  | r + 1, i, t, buf, H => by
    simp only [iterW]
    rw [halfS_work1 (envF i) n (hn i), halfS_run (envF i) n (hn i)]
    by_cases h : t / 2 = 0
    · simp only [h, ite_true, List.append_nil]
      rw [halfS_work envF n hn r (i + 1) t buf H, halves_zero h, halves_zero h]
      simp only [List.length_nil]
      ring
    · simp only [h, ite_false]
      rw [halfS_work envF n hn r (i + 1) (t / 2) buf (H ++ [(t : ℤ)])]
      simp only [halves, h, ite_false, List.length_cons]
      ring

theorem halfS_fits (envF : ℕ → List ℤ) (n : ℕ) (hn : ∀ i, (envF i).length = n) (Z : ℕ) :
    ∀ (r i t : ℕ) (buf H : List ℤ), H.length + r + 2 < 2 ^ Z → t < 2 ^ Z →
    iterF (fun i m' => (halfS n).run (envF i) m') (fun i m' => (halfS n).Fits Z (envF i) m')
      i r ⟨buf, H ++ [(t : ℤ)]⟩
  | 0, _, _, _, _, _, _ => trivial
  | r + 1, i, t, buf, H, hL, ht => by
    refine ⟨halfS_fits1 (envF i) n (hn i) t buf H Z (by omega) ht, ?_⟩
    show iterF _ _ (i + 1) r ((halfS n).run (envF i) ⟨buf, H ++ [(t : ℤ)]⟩)
    rw [halfS_run (envF i) n (hn i)]
    by_cases h : t / 2 = 0
    · simp only [h, ite_true, List.append_nil]
      exact halfS_fits envF n hn Z r (i + 1) t buf H (by omega) ht
    · simp only [h, ite_false]
      exact halfS_fits envF n hn Z r (i + 1) (t / 2) buf (H ++ [(t : ℤ)]) (by simp; omega)
        (lt_of_le_of_lt (Nat.div_le_self t 2) ht)

/-! ### Loops whose body appends a function of the counter -/

theorem iter_app (g : ℕ → List ℤ) :
    ∀ (r i : ℕ) (m : Mem), iterM (fun i m' => (⟨m'.buf ++ g i, m'.heap⟩ : Mem)) i r m =
      ⟨m.buf ++ (List.range' i r).flatMap g, m.heap⟩
  | 0, i, m => by simp [iterM]
  | r + 1, i, m => by
    simp only [iterM]
    rw [iter_app g r (i + 1)]
    simp [List.range'_succ, List.append_assoc]

theorem iterW_const (f : ℕ → Mem → Mem) (c : ℕ) :
    ∀ (r i : ℕ) (m : Mem), iterW f (fun _ _ => c) i r m = (c + 2) * r
  | 0, i, m => rfl
  | r + 1, i, m => by
    simp only [iterW]
    rw [iterW_const f c r (i + 1)]
    ring

theorem outsL_fits (envF : ℕ → List ℤ) (as : List Atom) (Z : ℕ) :
    ∀ (r i : ℕ) (m : Mem), m.buf.length + as.length * r < 2 ^ Z →
    iterF (fun i m' => (TW5.outs as).run (envF i) m')
      (fun i m' => (TW5.outs as).Fits Z (envF i) m') i r m
  | 0, _, _, _ => trivial
  | r + 1, i, m, h => by
    rw [Nat.mul_succ] at h
    refine ⟨TW5.outs_fits _ _ _ (by omega), ?_⟩
    show iterF _ _ (i + 1) r ((TW5.outs as).run (envF i) m)
    apply outsL_fits envF as Z r (i + 1)
    rw [TW5.outs_run]
    simp only [List.length_append, List.length_map]
    omega

theorem outsA_fits (g : ℕ → List ℤ) (envF : ℕ → List ℤ) (as : List Atom) (Z : ℕ)
    (hg : ∀ i, (g i).length = as.length) :
    ∀ (r i : ℕ) (m : Mem), m.buf.length + as.length * r < 2 ^ Z →
    iterF (fun i m' => (⟨m'.buf ++ g i, m'.heap⟩ : Mem))
      (fun i m' => (TW5.outs as).Fits Z (envF i) m') i r m
  | 0, _, _, _ => trivial
  | r + 1, i, m, h => by
    rw [Nat.mul_succ] at h
    refine ⟨TW5.outs_fits _ _ _ (by omega), ?_⟩
    apply outsA_fits g envF as Z hg r (i + 1)
    simp only [List.length_append, hg]
    omega

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
