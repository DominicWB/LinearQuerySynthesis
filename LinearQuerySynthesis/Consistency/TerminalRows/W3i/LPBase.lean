import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPDefs
set_option autoImplicit false

/-! Supporting definitions and lemmas (`setReg_reg`, `setReg_arr`, `setReg_out`, `setArr_reg`, `setArr_arr`, `getD_mem`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

/-! ### Machine state updates -/

@[simp] theorem setReg_reg (s : St) (r r' : ℕ) (x : ℤ) :
    (s.setReg r x).reg r' = if r' = r then x else s.reg r' := by
  simp [St.setReg, Function.update_apply]

@[simp] theorem setReg_arr (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).arr = s.arr := rfl

@[simp] theorem setReg_out (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).out = s.out := rfl

@[simp] theorem setArr_reg (s : St) (A i : ℕ) (x : ℤ) : (s.setArr A i x).reg = s.reg := rfl


theorem setArr_arr (s : St) (A i A' j : ℕ) (x : ℤ) :
    (s.setArr A i x).arr A' j = if A' = A ∧ j = i then x else s.arr A' j := by
  simp only [St.setArr, Function.update_apply]
  by_cases h1 : A' = A
  · subst h1
    by_cases h2 : j = i
    · simp [h2]
    · simp [h2]
  · simp [h1]

/-! ### Lists -/

theorem getD_mem {l : List ℤ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getElem_mem]

theorem getD_append_lt {l l' : List ℤ} {i : ℕ} (h : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (l : List ℤ) (x : ℤ) : (l ++ [x]).getD l.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

/-! ### Operands -/

theorem arg_val_lt {Z : ℕ} {s : St} {x : Arg} (h : x.Small Z s) : (x.val s).natAbs < 2 ^ Z := by
  cases x with
  | imm k => exact h
  | reg r => exact h.2
  | idx A r => exact h.2.2.2

theorem mov_cost_le {Z : ℕ} {s : St} {d : Dst} {x : Arg} (h : (Ins.mov d x).Small Z s) :
    ((Ins.mov d x).run s).cost ≤ Kc Z := by
  have e := L0.ins_run_cost s (.mov d x)
  have o := Ins.over_le_of_small h
  simp only [Ins.chg] at e
  unfold Kc
  omega

theorem op_cost_le {Z : ℕ} {s : St} {o : Op} {d : Dst} {x y : Arg} (h : (Ins.op o d x y).Small Z s) :
    ((Ins.op o d x y).run s).cost ≤ Kc Z := by
  have e := L0.ins_run_cost s (.op o d x y)
  have ov := Ins.over_le_of_small h
  have c : cI (x.val s) (y.val s) ≤ cB Z := cI_le_cB (arg_val_lt h.1) (arg_val_lt h.2.1)
  simp only [Ins.chg] at e
  unfold Kc
  omega

theorem arg_cost_le_Kc {Z : ℕ} {s : St} {x : Arg} (h : x.Small Z s) : x.cost s + 1 ≤ Kc Z := by
  have := Arg.cost_le_of_small h
  unfold Kc
  omega

/-! ### The invariant -/

section InvLemmas

variable {env : List ℤ} {m : Mem} {s : St}

theorem Inv.setReg_free (h : Inv env m s) {r : ℕ} (hr : r = 2 ∨ 3 + env.length ≤ r) (x : ℤ) :
    Inv env m (s.setReg r x) where
  env i hi := by
    rw [setReg_reg, ite_eq_right (by omega)]
    exact h.env i hi
  rp := by rw [setReg_reg, ite_eq_right (by omega)]; exact h.rp
  hp := by rw [setReg_reg, ite_eq_right (by omega)]; exact h.hp
  ob j hj := by rw [setReg_arr]; exact h.ob j hj
  hb j hj := by rw [setReg_arr]; exact h.hb j hj

theorem Inv.snoc (h : Inv env m s) {x : ℤ} (hx : s.reg (3 + env.length) = x) : Inv (env ++ [x]) m s where
  env i hi := by
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hi' : i < env.length
    · rw [getD_append_lt hi']
      exact h.env i hi'
    · have : i = env.length := by omega
      subst this
      rw [getD_snoc_eq]
      exact hx
  rp := h.rp
  hp := h.hp
  ob := h.ob
  hb := h.hb

theorem Inv.drop {x : ℤ} (h : Inv (env ++ [x]) m s) : Inv env m s where
  env i hi := by
    have := h.env i (by simp; omega)
    rwa [getD_append_lt hi] at this
  rp := h.rp
  hp := h.hp
  ob := h.ob
  hb := h.hb

theorem Inv.push_var (h : Inv env m s) (x : ℤ) : Inv (env ++ [x]) m (s.setReg (3 + env.length) x) :=
  (h.setReg_free (Or.inr le_rfl) x).snoc (by rw [setReg_reg, ite_eq_left rfl])

theorem Inv.reg_last {x : ℤ} (h : Inv (env ++ [x]) m s) : s.reg (3 + env.length) = x := by
  have := h.env env.length (by simp)
  rwa [getD_snoc_eq] at this

end InvLemmas

theorem envB_snoc {Z : ℕ} {env : List ℤ} (h : EnvB Z env) {x : ℤ} (hx : x.natAbs < 2 ^ Z) :
    EnvB Z (env ++ [x]) := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact h y hy
  · rw [List.mem_singleton.1 hy]; exact hx

/-! ### Atoms on the machine -/

section Atoms

variable {Z : ℕ} {env : List ℤ} {m : Mem} {s : St}

theorem atom_val (hI : Inv env m s) {a : Atom} (ha : a.WS env.length) : a.arg.val s = a.ev env := by
  cases a with
  | lit k => rfl
  | var i => exact hI.env i ha

theorem atom_ev_lt (hE : EnvB Z env) {a : Atom} (ha : a.WS env.length) (hl : a.Lit Z) :
    (a.ev env).natAbs < 2 ^ Z := by
  cases a with
  | lit k => exact hl
  | var i => exact hE _ (getD_mem ha)

theorem atom_small (hI : Inv env m s) (hE : EnvB Z env) (hR : 3 + env.length < 2 ^ Z) {a : Atom}
    (ha : a.WS env.length) (hl : a.Lit Z) : a.arg.Small Z s := by
  cases a with
  | lit k => exact hl
  | var i =>
    have hi : i < env.length := ha
    refine ⟨by omega, ?_⟩
    show (s.reg (3 + i)).natAbs < 2 ^ Z
    rw [hI.env i hi]
    exact hE _ (getD_mem hi)

end Atoms

/-! ### Semantic facts -/

/-- The output only grows. -/
theorem iterM_prefix (f : ℕ → Mem → Mem) (hf : ∀ i m, ∃ t, (f i m).buf = m.buf ++ t) :
    ∀ k i m, ∃ t, (iterM f i k m).buf = m.buf ++ t
  | 0, _, m => ⟨[], by simp [iterM]⟩
  | k + 1, i, m => by
    obtain ⟨t1, h1⟩ := hf i m
    obtain ⟨t2, h2⟩ := iterM_prefix f hf k (i + 1) (f i m)
    exact ⟨t1 ++ t2, by rw [iterM, h2, h1, List.append_assoc]⟩

theorem run_prefix : ∀ (P : LProg) (env : List ℤ) (m : Mem), ∃ t, (P.run env m).buf = m.buf ++ t
  | .skip, _, m => ⟨[], by simp [LProg.run]⟩
  | .seq p q, env, m => by
    obtain ⟨t1, h1⟩ := run_prefix p env m
    obtain ⟨t2, h2⟩ := run_prefix q env (p.run env m)
    exact ⟨t1 ++ t2, by rw [LProg.run, h2, h1, List.append_assoc]⟩
  | .out a, env, m => ⟨[a.ev env], rfl⟩
  | .push _, _, m => ⟨[], by simp [LProg.run]⟩
  | .bind o a b body, env, m => run_prefix body _ m
  | .loop c body, env, m =>
    iterM_prefix _ (fun i m' => run_prefix body (env ++ [(i : ℤ)]) m') _ 0 m
  | .ite c p q, env, m => by
    simp only [LProg.run]
    split
    · exact run_prefix p env m
    · exact run_prefix q env m
  | .hget a body, env, m => run_prefix body _ m
  | .count p body, env, m => run_prefix body _ _
  | .hlen body, env, m => run_prefix body _ m
  | .blen body, env, m => run_prefix body _ m
  | .bget a body, env, m => run_prefix body _ m

/-- The heap only grows. -/
theorem iterM_hprefix (f : ℕ → Mem → Mem) (hf : ∀ i m, ∃ t, (f i m).heap = m.heap ++ t) :
    ∀ k i m, ∃ t, (iterM f i k m).heap = m.heap ++ t
  | 0, _, m => ⟨[], by simp [iterM]⟩
  | k + 1, i, m => by
    obtain ⟨t1, h1⟩ := hf i m
    obtain ⟨t2, h2⟩ := iterM_hprefix f hf k (i + 1) (f i m)
    exact ⟨t1 ++ t2, by rw [iterM, h2, h1, List.append_assoc]⟩

theorem run_hprefix : ∀ (P : LProg) (env : List ℤ) (m : Mem), ∃ t, (P.run env m).heap = m.heap ++ t
  | .skip, _, m => ⟨[], by simp [LProg.run]⟩
  | .seq p q, env, m => by
    obtain ⟨t1, h1⟩ := run_hprefix p env m
    obtain ⟨t2, h2⟩ := run_hprefix q env (p.run env m)
    exact ⟨t1 ++ t2, by rw [LProg.run, h2, h1, List.append_assoc]⟩
  | .out _, _, m => ⟨[], by simp [LProg.run]⟩
  | .push a, env, m => ⟨[a.ev env], rfl⟩
  | .bind o a b body, env, m => run_hprefix body _ m
  | .loop c body, env, m =>
    iterM_hprefix _ (fun i m' => run_hprefix body (env ++ [(i : ℤ)]) m') _ 0 m
  | .ite c p q, env, m => by
    simp only [LProg.run]
    split
    · exact run_hprefix p env m
    · exact run_hprefix q env m
  | .hget a body, env, m => run_hprefix body _ m
  | .count p body, env, m => by
    obtain ⟨t1, h1⟩ := run_hprefix p (env ++ [(m.buf.length : ℤ)]) m
    obtain ⟨t2, h2⟩ := run_hprefix body
      (env ++ [(((p.run (env ++ [(m.buf.length : ℤ)]) m).buf.length - m.buf.length : ℕ) : ℤ)])
      ⟨m.buf, (p.run (env ++ [(m.buf.length : ℤ)]) m).heap⟩
    refine ⟨t1 ++ t2, ?_⟩
    simp only [LProg.run]
    rw [h2]
    show (p.run (env ++ [(m.buf.length : ℤ)]) m).heap ++ t2 = _
    rw [h1, List.append_assoc]
  | .hlen body, env, m => run_hprefix body _ m
  | .blen body, env, m => run_hprefix body _ m
  | .bget a body, env, m => run_hprefix body _ m


/-- The output grows by at most the work. -/
theorem iterM_len (f : ℕ → Mem → Mem) (g : ℕ → Mem → ℕ)
    (hf : ∀ i m, (f i m).buf.length ≤ m.buf.length + g i m) :
    ∀ k i m, (iterM f i k m).buf.length ≤ m.buf.length + iterW f g i k m
  | 0, _, m => by simp [iterM]
  | k + 1, i, m => by
    have h1 := hf i m
    have h2 := iterM_len f g hf k (i + 1) (f i m)
    simp only [iterM, iterW]
    omega

theorem run_len_work : ∀ (P : LProg) (env : List ℤ) (m : Mem),
    (P.run env m).buf.length ≤ m.buf.length + P.work env m
  | .skip, _, m => by simp [LProg.run]
  | .seq p q, env, m => by
    have h1 := run_len_work p env m
    have h2 := run_len_work q env (p.run env m)
    simp only [LProg.run, LProg.work]
    omega
  | .out a, env, m => by simp [LProg.run, LProg.work]
  | .push _, _, m => by simp [LProg.run, LProg.work]
  | .bind o a b body, env, m => by
    have := run_len_work body (env ++ [o.app (a.ev env) (b.ev env)]) m
    simp only [LProg.run, LProg.work]
    omega
  | .loop c body, env, m =>
    (iterM_len _ _ (fun i m' => run_len_work body (env ++ [(i : ℤ)]) m') (c.ev env).toNat 0 m).trans
      (Nat.add_le_add_left (Nat.le_add_left _ 2) _)
  | .ite c p q, env, m => by
    have h1 := run_len_work p env m
    have h2 := run_len_work q env m
    simp only [LProg.run, LProg.work]
    split <;> omega
  | .hget a body, env, m => by
    have := run_len_work body (env ++ [m.heap.getD (a.ev env).toNat 0]) m
    simp only [LProg.run, LProg.work]
    omega
  | .count p body, env, m => by
    have := run_len_work body
      (env ++ [(((p.run (env ++ [(m.buf.length : ℤ)]) m).buf.length - m.buf.length : ℕ) : ℤ)])
      ⟨m.buf, (p.run (env ++ [(m.buf.length : ℤ)]) m).heap⟩
    simp only [LProg.run, LProg.work] at this ⊢
    omega
  | .hlen body, env, m => by
    have := run_len_work body (env ++ [(m.heap.length : ℤ)]) m
    simp only [LProg.run, LProg.work]
    omega
  | .blen body, env, m => by
    have := run_len_work body (env ++ [(m.buf.length : ℤ)]) m
    simp only [LProg.run, LProg.work]
    omega
  | .bget a body, env, m => by
    have := run_len_work body (env ++ [m.buf.getD (a.ev env).toNat 0]) m
    simp only [LProg.run, LProg.work]
    omega

end LP

end IBC

end LinearQuerySynthesis
