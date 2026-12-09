import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPTop
set_option autoImplicit false

/-!
`memB_run`: a run that fits at width `Z`, from an environment and a memory below `2^Z`, with literals
below `2^Z`, leaves a memory below `2^Z`. `run_hlen_work`: the heap grows by at most the work.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

theorem getD_lt_of {Z : ℕ} {l : List ℤ} (h : ∀ x ∈ l, x.natAbs < 2 ^ Z) (i : ℕ) :
    (l.getD i 0).natAbs < 2 ^ Z := by
  by_cases hi : i < l.length
  · exact h _ (getD_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

/-- An atom is below `2^Z` (no scoping needed: unbound variables read `0`). -/
theorem atom_ev_lt' {Z : ℕ} {env : List ℤ} (hE : EnvB Z env) {a : Atom} (hl : a.Lit Z) :
    (a.ev env).natAbs < 2 ^ Z := by
  cases a with
  | lit k => exact hl
  | var i => exact getD_lt_of hE i

theorem memB_iter {Z : ℕ} {env : List ℤ} (hE : EnvB Z env) {body : LProg}
    (ih : ∀ (env' : List ℤ) (m : Mem), EnvB Z env' → MemB Z m → body.Fits Z env' m →
      MemB Z (body.run env' m)) (K : ℕ) (hK : K < 2 ^ Z) :
    ∀ (r i : ℕ) (m : Mem), i + r = K → MemB Z m →
      iterF (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.Fits Z (env ++ [(i : ℤ)]) m')
        i r m →
      MemB Z (iterM (fun i m' => body.run (env ++ [(i : ℤ)]) m') i r m)
  | 0, _, m, _, hM, _ => hM
  | r + 1, i, m, hir, hM, hF =>
    memB_iter hE ih K hK r (i + 1) _ (by omega)
      (ih _ m (envB_snoc hE (by omega)) hM hF.1) hF.2

/-- **The memory stays below `2^Z`.** -/
theorem memB_run {Z : ℕ} : ∀ (P : LProg) (env : List ℤ) (m : Mem), P.Lit Z → EnvB Z env → MemB Z m →
    P.Fits Z env m → MemB Z (P.run env m)
  | .skip, _, _, _, _, hM, _ => hM
  | .seq p q, env, m, hl, hE, hM, hF =>
    memB_run q env _ hl.2 hE (memB_run p env m hl.1 hE hM hF.1) hF.2
  | .out a, env, m, hl, hE, hM, hF => by
    refine ⟨?_, hM.2.1, ?_, hM.2.2.2⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hM.1 x hx
      · rw [List.mem_singleton.1 hx]; exact atom_ev_lt' hE hl
    · show (m.buf ++ [a.ev env]).length < 2 ^ Z
      have : m.buf.length + 1 < 2 ^ Z := hF
      simp only [List.length_append, List.length_singleton]
      omega
  | .push a, env, m, hl, hE, hM, hF => by
    refine ⟨hM.1, ?_, hM.2.2.1, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hM.2.1 x hx
      · rw [List.mem_singleton.1 hx]; exact atom_ev_lt' hE hl
    · show (m.heap ++ [a.ev env]).length < 2 ^ Z
      have : m.heap.length + 1 < 2 ^ Z := hF
      simp only [List.length_append, List.length_singleton]
      omega
  | .bind o a b body, env, m, hl, hE, hM, hF =>
    memB_run body _ m hl.2.2 (envB_snoc hE hF.1) hM hF.2
  | .loop c body, env, m, hl, hE, hM, hF => by
    have hc := atom_ev_lt' hE hl.1
    exact memB_iter hE (fun env' m' hE' hM' hF' => memB_run body env' m' hl.2 hE' hM' hF')
      (c.ev env).toNat (by omega) _ 0 m (by omega) hM hF
  | .ite c p q, env, m, hl, hE, hM, hF => by
    simp only [LProg.run, LProg.Fits] at hF ⊢
    by_cases h : c.ev env ≠ 0
    · rw [ite_eq_left h] at hF ⊢; exact memB_run p env m hl.2.1 hE hM hF
    · rw [ite_eq_right h] at hF ⊢; exact memB_run q env m hl.2.2 hE hM hF
  | .hget a body, env, m, hl, hE, hM, hF =>
    memB_run body _ m hl.2 (envB_snoc hE (getD_lt_of hM.2.1 _)) hM hF.2
  | .count p body, env, m, hl, hE, hM, hF => by
    have h1 := memB_run p _ m hl.1 (envB_snoc hE (by simpa using hM.2.2.1)) hM hF.1
    obtain ⟨t, ht⟩ := run_prefix p (env ++ [(m.buf.length : ℤ)]) m
    have hlen : (p.run (env ++ [(m.buf.length : ℤ)]) m).buf.length < 2 ^ Z := h1.2.2.1
    exact memB_run body _ _ hl.2 (envB_snoc hE (by omega)) ⟨hM.1, h1.2.1, hM.2.2.1, h1.2.2.2⟩ hF.2
  | .hlen body, env, m, hl, hE, hM, hF =>
    memB_run body _ m hl (envB_snoc hE (by simpa using hM.2.2.2)) hM hF
  | .blen body, env, m, hl, hE, hM, hF =>
    memB_run body _ m hl (envB_snoc hE (by simpa using hM.2.2.1)) hM hF
  | .bget a body, env, m, hl, hE, hM, hF =>
    memB_run body _ m hl.2 (envB_snoc hE (getD_lt_of hM.1 _)) hM hF.2

/-- The heap grows by at most the work. -/
theorem iterM_hlen (f : ℕ → Mem → Mem) (g : ℕ → Mem → ℕ)
    (hf : ∀ i m, (f i m).heap.length ≤ m.heap.length + g i m) :
    ∀ k i m, (iterM f i k m).heap.length ≤ m.heap.length + iterW f g i k m
  | 0, _, m => by simp [iterM]
  | k + 1, i, m => by
    have h1 := hf i m
    have h2 := iterM_hlen f g hf k (i + 1) (f i m)
    simp only [iterM, iterW]
    omega

theorem run_hlen_work : ∀ (P : LProg) (env : List ℤ) (m : Mem),
    (P.run env m).heap.length ≤ m.heap.length + P.work env m
  | .skip, _, m => by simp [LProg.run]
  | .seq p q, env, m => by
    have h1 := run_hlen_work p env m
    have h2 := run_hlen_work q env (p.run env m)
    simp only [LProg.run, LProg.work]
    omega
  | .out a, env, m => by simp [LProg.run, LProg.work]
  | .push _, _, m => by simp [LProg.run, LProg.work]
  | .bind o a b body, env, m => by
    have := run_hlen_work body (env ++ [o.app (a.ev env) (b.ev env)]) m
    simp only [LProg.run, LProg.work]
    omega
  | .loop c body, env, m =>
    (iterM_hlen _ _ (fun i m' => run_hlen_work body (env ++ [(i : ℤ)]) m') (c.ev env).toNat 0 m).trans
      (Nat.add_le_add_left (Nat.le_add_left _ 2) _)
  | .ite c p q, env, m => by
    have h1 := run_hlen_work p env m
    have h2 := run_hlen_work q env m
    simp only [LProg.run, LProg.work]
    split <;> omega
  | .hget a body, env, m => by
    have := run_hlen_work body (env ++ [m.heap.getD (a.ev env).toNat 0]) m
    simp only [LProg.run, LProg.work]
    omega
  | .count p body, env, m => by
    have h1 := run_hlen_work p (env ++ [(m.buf.length : ℤ)]) m
    have h2 := run_hlen_work body
      (env ++ [(((p.run (env ++ [(m.buf.length : ℤ)]) m).buf.length - m.buf.length : ℕ) : ℤ)])
      ⟨m.buf, (p.run (env ++ [(m.buf.length : ℤ)]) m).heap⟩
    simp only [LProg.run, LProg.work] at h2 ⊢
    omega
  | .hlen body, env, m => by
    have := run_hlen_work body (env ++ [(m.heap.length : ℤ)]) m
    simp only [LProg.run, LProg.work]
    omega
  | .blen body, env, m => by
    have := run_hlen_work body (env ++ [(m.buf.length : ℤ)]) m
    simp only [LProg.run, LProg.work]
    omega
  | .bget a body, env, m => by
    have := run_hlen_work body (env ++ [m.buf.getD (a.ev env).toNat 0]) m
    simp only [LProg.run, LProg.work]
    omega

end LP

end IBC

end LinearQuerySynthesis

