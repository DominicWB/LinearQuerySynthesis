import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPBase
set_option autoImplicit false

/-!
`comp_spec`: from a machine state holding the environment and the memory (`Inv`), the compiled
program reaches a state holding the memory of the run, writes nothing to the tape, and costs at most
`work · (cB Z + 16 Z + 16)`, provided every name, literal and value is below `2^Z`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

/-- **The simulation statement** for one list program at width `Z`. -/
def Spec (Z : ℕ) (P : LProg) : Prop :=
  ∀ (d : ℕ) (env : List ℤ) (m : Mem) (s : St), env.length = d → P.WS d → P.Lit Z →
    3 + d + P.depth < 2 ^ Z → EnvB Z env → MemB Z m → Inv env m s → P.Fits Z env m →
    Inv env (P.run env m) ((comp d P).run s).val ∧ MemB Z (P.run env m) ∧
      ((comp d P).run s).val.out = s.out ∧ ((comp d P).run s).cost ≤ P.work env m * Kc Z

/-! ### Memory steps -/

theorem Inv.out_step {env : List ℤ} {m : Mem} {s : St} (h : Inv env m s) (v : ℤ) :
    Inv env ⟨m.buf ++ [v], m.heap⟩ ((s.setArr 0 m.buf.length v).setReg 0 ((m.buf.length : ℤ) + 1)) where
  env i hi := by rw [setReg_reg, ite_eq_right (by omega), setArr_reg]; exact h.env i hi
  rp := by simp
  hp := by rw [setReg_reg, ite_eq_right (by omega), setArr_reg]; exact h.hp
  ob j hj := by
    rw [setReg_arr, setArr_arr]
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < m.buf.length
    · rw [ite_eq_right (by omega), getD_append_lt hjl]; exact h.ob j hjl
    · have : j = m.buf.length := by omega
      subst this
      rw [ite_eq_left ⟨rfl, rfl⟩, getD_snoc_eq]
  hb j hj := by
    rw [setReg_arr, setArr_arr, ite_eq_right (by omega)]; exact h.hb j hj

theorem Inv.push_step {env : List ℤ} {m : Mem} {s : St} (h : Inv env m s) (v : ℤ) :
    Inv env ⟨m.buf, m.heap ++ [v]⟩ ((s.setArr 1 m.heap.length v).setReg 1 ((m.heap.length : ℤ) + 1)) where
  env i hi := by rw [setReg_reg, ite_eq_right (by omega), setArr_reg]; exact h.env i hi
  rp := by rw [setReg_reg, ite_eq_right (by omega), setArr_reg]; exact h.rp
  hp := by simp
  ob j hj := by
    rw [setReg_arr, setArr_arr, ite_eq_right (by omega)]; exact h.ob j hj
  hb j hj := by
    rw [setReg_arr, setArr_arr]
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < m.heap.length
    · rw [ite_eq_right (by omega), getD_append_lt hjl]; exact h.hb j hjl
    · have : j = m.heap.length := by omega
      subst this
      rw [ite_eq_left ⟨rfl, rfl⟩, getD_snoc_eq]

theorem memB_out {Z : ℕ} {m : Mem} (h : MemB Z m) {v : ℤ} (hv : v.natAbs < 2 ^ Z)
    (hl : m.buf.length + 1 < 2 ^ Z) : MemB Z ⟨m.buf ++ [v], m.heap⟩ := by
  refine ⟨?_, h.2.1, by simp; omega, h.2.2.2⟩
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h.1 x hx
  · rw [List.mem_singleton.1 hx]; exact hv

theorem memB_push {Z : ℕ} {m : Mem} (h : MemB Z m) {v : ℤ} (hv : v.natAbs < 2 ^ Z)
    (hl : m.heap.length + 1 < 2 ^ Z) : MemB Z ⟨m.buf, m.heap ++ [v]⟩ := by
  refine ⟨h.1, ?_, h.2.2.1, by simp; omega⟩
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h.2.1 x hx
  · rw [List.mem_singleton.1 hx]; exact hv

/-! ### The constructors -/

theorem spec_skip (Z : ℕ) : Spec Z .skip := by
  intro d env m s _ _ _ _ _ hM hI _
  exact ⟨hI, hM, rfl, by simp [comp, LProg.work]⟩

theorem spec_seq {Z : ℕ} {p q : LProg} (hp : Spec Z p) (hq : Spec Z q) : Spec Z (.seq p q) := by
  intro d env m s hd hws hl hR hE hM hI hF
  obtain ⟨wp, wq⟩ := hws
  obtain ⟨lp, lq⟩ := hl
  obtain ⟨fp, fq⟩ := hF
  have h1 := Nat.le_max_left p.depth q.depth
  have h2 := Nat.le_max_right p.depth q.depth
  simp only [LProg.depth] at hR
  obtain ⟨I1, M1, O1, C1⟩ := hp d env m s hd wp lp (by omega) hE hM hI fp
  obtain ⟨I2, M2, O2, C2⟩ := hq d env (p.run env m) _ hd wq lq (by omega) hE M1 I1 fq
  refine ⟨I2, M2, ?_, ?_⟩
  · show ((comp d q).run ((comp d p).run s).val).val.out = s.out
    rw [O2, O1]
  · show ((comp d p).run s).cost + ((comp d q).run ((comp d p).run s).val).cost ≤
      (p.work env m + q.work env (p.run env m)) * Kc Z
    rw [Nat.add_mul]
    omega

theorem spec_out {Z : ℕ} (a : Atom) : Spec Z (.out a) := by
  intro d env m s hd hws hl hR hE hM hI hF
  subst hd
  have hR' : 3 + env.length < 2 ^ Z := by simp only [LProg.depth] at hR; omega
  have hv := atom_val hI hws
  have hsm := atom_small hI hE hR' hws hl
  have hev := atom_ev_lt hE hws hl
  have hF' : m.buf.length + 1 < 2 ^ Z := hF
  have hlen := hM.2.2.1
  have e1 : ((Ins.mov (.idx 0 0) a.arg).run s).val = s.setArr 0 m.buf.length (a.ev env) := by
    simp [Ins.run, Dst.put, hv, hI.rp]
  have s1 : (Ins.mov (.idx 0 0) a.arg).Small Z s :=
    ⟨hsm, by omega, by omega, by rw [hI.rp]; omega, by rw [hv]; exact hev⟩
  set t := s.setArr 0 m.buf.length (a.ev env) with ht
  have tr : t.reg 0 = m.buf.length := by rw [ht, setArr_reg]; exact hI.rp
  have e2 : ((Ins.op .add (.reg 0) (.reg 0) (.imm 1)).run t).val =
      t.setReg 0 ((m.buf.length : ℤ) + 1) := by
    simp [Ins.run, Dst.put, Arg.val, Op.app, tr]
  have s2 : (Ins.op .add (.reg 0) (.reg 0) (.imm 1)).Small Z t :=
    ⟨⟨by omega, by rw [tr]; omega⟩, by show (1 : ℤ).natAbs < 2 ^ Z; omega,
      ⟨by omega, by simp only [Arg.val, Op.app, tr]; omega⟩⟩
  have c1 := mov_cost_le s1
  have c2 := op_cost_le s2
  refine ⟨?_, memB_out hM hev hF', ?_, ?_⟩
  · show Inv env ⟨m.buf ++ [a.ev env], m.heap⟩
      ((Ins.op .add (.reg 0) (.reg 0) (.imm 1)).run ((Ins.mov (.idx 0 0) a.arg).run s).val).val
    rw [e1, e2]
    exact hI.out_step _
  · show ((Ins.op .add (.reg 0) (.reg 0) (.imm 1)).run ((Ins.mov (.idx 0 0) a.arg).run s).val).val.out = s.out
    rw [e1, e2]
    rfl
  · show ((Ins.mov (.idx 0 0) a.arg).run s).cost +
      ((Ins.op .add (.reg 0) (.reg 0) (.imm 1)).run ((Ins.mov (.idx 0 0) a.arg).run s).val).cost ≤ 2 * Kc Z
    rw [e1]
    omega

theorem spec_push {Z : ℕ} (a : Atom) : Spec Z (.push a) := by
  intro d env m s hd hws hl hR hE hM hI hF
  subst hd
  have hR' : 3 + env.length < 2 ^ Z := by simp only [LProg.depth] at hR; omega
  have hv := atom_val hI hws
  have hsm := atom_small hI hE hR' hws hl
  have hev := atom_ev_lt hE hws hl
  have hF' : m.heap.length + 1 < 2 ^ Z := hF
  have hlen := hM.2.2.2
  have e1 : ((Ins.mov (.idx 1 1) a.arg).run s).val = s.setArr 1 m.heap.length (a.ev env) := by
    simp [Ins.run, Dst.put, hv, hI.hp]
  have s1 : (Ins.mov (.idx 1 1) a.arg).Small Z s :=
    ⟨hsm, by omega, by omega, by rw [hI.hp]; omega, by rw [hv]; exact hev⟩
  set t := s.setArr 1 m.heap.length (a.ev env) with ht
  have tr : t.reg 1 = m.heap.length := by rw [ht, setArr_reg]; exact hI.hp
  have e2 : ((Ins.op .add (.reg 1) (.reg 1) (.imm 1)).run t).val =
      t.setReg 1 ((m.heap.length : ℤ) + 1) := by
    simp [Ins.run, Dst.put, Arg.val, Op.app, tr]
  have s2 : (Ins.op .add (.reg 1) (.reg 1) (.imm 1)).Small Z t :=
    ⟨⟨by omega, by rw [tr]; omega⟩, by show (1 : ℤ).natAbs < 2 ^ Z; omega,
      ⟨by omega, by simp only [Arg.val, Op.app, tr]; omega⟩⟩
  have c1 := mov_cost_le s1
  have c2 := op_cost_le s2
  refine ⟨?_, memB_push hM hev hF', ?_, ?_⟩
  · show Inv env ⟨m.buf, m.heap ++ [a.ev env]⟩
      ((Ins.op .add (.reg 1) (.reg 1) (.imm 1)).run ((Ins.mov (.idx 1 1) a.arg).run s).val).val
    rw [e1, e2]
    exact hI.push_step _
  · show ((Ins.op .add (.reg 1) (.reg 1) (.imm 1)).run ((Ins.mov (.idx 1 1) a.arg).run s).val).val.out = s.out
    rw [e1, e2]
    rfl
  · show ((Ins.mov (.idx 1 1) a.arg).run s).cost +
      ((Ins.op .add (.reg 1) (.reg 1) (.imm 1)).run ((Ins.mov (.idx 1 1) a.arg).run s).val).cost ≤ 2 * Kc Z
    rw [e1]
    omega

theorem spec_bind {Z : ℕ} (o : Op) (a b : Atom) {body : LProg} (hb : Spec Z body) :
    Spec Z (.bind o a b body) := by
  intro d env m s hd hws hl hR hE hM hI hF
  obtain ⟨wa, wb, wbody⟩ := hws
  obtain ⟨la, lb, lbody⟩ := hl
  obtain ⟨fx, fbody⟩ := hF
  simp only [LProg.depth] at hR
  subst hd
  have hR' : 3 + env.length < 2 ^ Z := by omega
  set x := o.app (a.ev env) (b.ev env) with hx
  have e1 : ((Ins.op o (.reg (3 + env.length)) a.arg b.arg).run s).val = s.setReg (3 + env.length) x := by
    simp [Ins.run, Dst.put, atom_val hI wa, atom_val hI wb, hx]
  have s1 : (Ins.op o (.reg (3 + env.length)) a.arg b.arg).Small Z s :=
    ⟨atom_small hI hE hR' wa la, atom_small hI hE hR' wb lb,
      ⟨hR', by rw [atom_val hI wa, atom_val hI wb]; exact fx⟩⟩
  have c1 := op_cost_le s1
  obtain ⟨I2, M2, O2, C2⟩ := hb (env.length + 1) (env ++ [x]) m _ (by simp) wbody lbody (by omega)
    (envB_snoc hE fx) hM (hI.push_var x) fbody
  refine ⟨?_, M2, ?_, ?_⟩
  · show Inv env (body.run (env ++ [x]) m)
      ((comp (env.length + 1) body).run ((Ins.op o (.reg (3 + env.length)) a.arg b.arg).run s).val).val
    rw [e1]
    exact I2.drop
  · show ((comp (env.length + 1) body).run ((Ins.op o (.reg (3 + env.length)) a.arg b.arg).run s).val).val.out
      = s.out
    rw [e1, O2]
    rfl
  · show ((Ins.op o (.reg (3 + env.length)) a.arg b.arg).run s).cost +
      ((comp (env.length + 1) body).run ((Ins.op o (.reg (3 + env.length)) a.arg b.arg).run s).val).cost ≤
      (1 + body.work (env ++ [x]) m) * Kc Z
    rw [e1, Nat.add_mul, Nat.one_mul]
    omega

theorem spec_ite {Z : ℕ} (c : Atom) {p q : LProg} (hp : Spec Z p) (hq : Spec Z q) :
    Spec Z (.ite c p q) := by
  intro d env m s hd hws hl hR hE hM hI hF
  obtain ⟨wc, wp, wq⟩ := hws
  obtain ⟨lc, lp, lq⟩ := hl
  have h1 := Nat.le_max_left p.depth q.depth
  have h2 := Nat.le_max_right p.depth q.depth
  simp only [LProg.depth] at hR
  subst hd
  have hR' : 3 + env.length < 2 ^ Z := by omega
  have hv := atom_val hI wc
  have kc := arg_cost_le_Kc (atom_small hI hE hR' wc lc)
  by_cases hcv : c.ev env ≠ 0
  · have hF' : p.Fits Z env m := by simpa [LProg.Fits, hcv] using hF
    have hcs : c.arg.val s ≠ 0 := by rw [hv]; exact hcv
    obtain ⟨I1, M1, O1, C1⟩ := hp env.length env m s rfl wp lp (by omega) hE hM hI hF'
    have er : (comp env.length (.ite c p q)).run s =
        ⟨((comp env.length p).run s).val, c.arg.cost s + 1 + ((comp env.length p).run s).cost⟩ :=
      run_ite_pos c.arg _ _ s hcs
    have rr : (LProg.ite c p q).run env m = p.run env m := by simp [LProg.run, hcv]
    have ww : (LProg.ite c p q).work env m = 1 + p.work env m := by simp [LProg.work, hcv]
    rw [er, rr, ww]
    refine ⟨I1, M1, O1, ?_⟩
    show c.arg.cost s + 1 + ((comp env.length p).run s).cost ≤ (1 + p.work env m) * Kc Z
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hF' : q.Fits Z env m := by simpa [LProg.Fits, hcv] using hF
    have hcs : ¬ c.arg.val s ≠ 0 := by rw [hv]; exact hcv
    obtain ⟨I1, M1, O1, C1⟩ := hq env.length env m s rfl wq lq (by omega) hE hM hI hF'
    have er : (comp env.length (.ite c p q)).run s =
        ⟨((comp env.length q).run s).val, c.arg.cost s + 1 + ((comp env.length q).run s).cost⟩ :=
      run_ite_neg c.arg _ _ s hcs
    have rr : (LProg.ite c p q).run env m = q.run env m := by simp [LProg.run, hcv]
    have ww : (LProg.ite c p q).work env m = 1 + q.work env m := by simp [LProg.work, hcv]
    rw [er, rr, ww]
    refine ⟨I1, M1, O1, ?_⟩
    show c.arg.cost s + 1 + ((comp env.length q).run s).cost ≤ (1 + q.work env m) * Kc Z
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem spec_hget {Z : ℕ} (a : Atom) {body : LProg} (hb : Spec Z body) : Spec Z (.hget a body) := by
  intro d env m s hd hws hl hR hE hM hI hF
  obtain ⟨wa, wbody⟩ := hws
  obtain ⟨la, lbody⟩ := hl
  obtain ⟨fi, fbody⟩ := hF
  simp only [LProg.depth] at hR
  subst hd
  have hR' : 3 + env.length < 2 ^ Z := by omega
  have hv := atom_val hI wa
  have hev := atom_ev_lt hE wa la
  set x := m.heap.getD (a.ev env).toNat 0 with hx
  have hxm : x ∈ m.heap := getD_mem fi
  have hxb : x.natAbs < 2 ^ Z := hM.2.1 x hxm
  set t := s.setReg 2 (a.ev env) with ht
  have e1 : ((Ins.mov (.reg 2) a.arg).run s).val = t := by simp [Ins.run, Dst.put, hv, ht]
  have s1 : (Ins.mov (.reg 2) a.arg).Small Z s :=
    ⟨atom_small hI hE hR' wa la, ⟨by omega, by rw [hv]; exact hev⟩⟩
  have t2 : t.reg 2 = a.ev env := by rw [ht, setReg_reg, ite_eq_left rfl]
  have tcell : t.arr 1 (t.reg 2).toNat = x := by
    rw [t2, ht, setReg_arr]; exact hI.hb _ fi
  have It : Inv env m t := hI.setReg_free (Or.inl rfl) _
  have e2 : ((Ins.mov (.reg (3 + env.length)) (.idx 1 2)).run t).val = t.setReg (3 + env.length) x := by
    simp only [Ins.run, Dst.put, Arg.val]
    rw [tcell]
  have s2 : (Ins.mov (.reg (3 + env.length)) (.idx 1 2)).Small Z t :=
    ⟨⟨by omega, by omega, by rw [t2]; exact hev, by rw [tcell]; exact hxb⟩,
      ⟨hR', by show (t.arr 1 (t.reg 2).toNat).natAbs < 2 ^ Z; rw [tcell]; exact hxb⟩⟩
  have c1 := mov_cost_le s1
  have c2 := mov_cost_le s2
  obtain ⟨I2, M2, O2, C2⟩ := hb (env.length + 1) (env ++ [x]) m _ (by simp) wbody lbody (by omega)
    (envB_snoc hE hxb) hM (It.push_var x) fbody
  refine ⟨?_, M2, ?_, ?_⟩
  · show Inv env (body.run (env ++ [x]) m)
      ((Prog.seq (.ins (.mov (.reg (3 + env.length)) (.idx 1 2))) (comp (env.length + 1) body)).run
        ((Ins.mov (.reg 2) a.arg).run s).val).val
    rw [e1, run_seq_val]
    show Inv env _ ((comp (env.length + 1) body).run ((Ins.mov (.reg (3 + env.length)) (.idx 1 2)).run t).val).val
    rw [e2]
    exact I2.drop
  · show ((Prog.seq (.ins (.mov (.reg (3 + env.length)) (.idx 1 2))) (comp (env.length + 1) body)).run
      ((Ins.mov (.reg 2) a.arg).run s).val).val.out = s.out
    rw [e1, run_seq_val]
    show ((comp (env.length + 1) body).run ((Ins.mov (.reg (3 + env.length)) (.idx 1 2)).run t).val).val.out
      = s.out
    rw [e2, O2]
    rfl
  · show ((Ins.mov (.reg 2) a.arg).run s).cost +
      ((Prog.seq (.ins (.mov (.reg (3 + env.length)) (.idx 1 2))) (comp (env.length + 1) body)).run
        ((Ins.mov (.reg 2) a.arg).run s).val).cost ≤ (2 + body.work (env ++ [x]) m) * Kc Z
    rw [e1, run_seq_cost]
    show _ + (((Ins.mov (.reg (3 + env.length)) (.idx 1 2)).run t).cost +
      ((comp (env.length + 1) body).run ((Ins.mov (.reg (3 + env.length)) (.idx 1 2)).run t).val).cost) ≤ _
    rw [e2, Nat.add_mul]
    omega

theorem spec_bget {Z : ℕ} (a : Atom) {body : LProg} (hb : Spec Z body) : Spec Z (.bget a body) := by
  intro d env m s hd hws hl hR hE hM hI hF
  obtain ⟨wa, wbody⟩ := hws
  obtain ⟨la, lbody⟩ := hl
  obtain ⟨fi, fbody⟩ := hF
  simp only [LProg.depth] at hR
  subst hd
  have hR' : 3 + env.length < 2 ^ Z := by omega
  have hv := atom_val hI wa
  have hev := atom_ev_lt hE wa la
  set x := m.buf.getD (a.ev env).toNat 0 with hx
  have hxm : x ∈ m.buf := getD_mem fi
  have hxb : x.natAbs < 2 ^ Z := hM.1 x hxm
  set t := s.setReg 2 (a.ev env) with ht
  have e1 : ((Ins.mov (.reg 2) a.arg).run s).val = t := by simp [Ins.run, Dst.put, hv, ht]
  have s1 : (Ins.mov (.reg 2) a.arg).Small Z s :=
    ⟨atom_small hI hE hR' wa la, ⟨by omega, by rw [hv]; exact hev⟩⟩
  have t2 : t.reg 2 = a.ev env := by rw [ht, setReg_reg, ite_eq_left rfl]
  have tcell : t.arr 0 (t.reg 2).toNat = x := by
    rw [t2, ht, setReg_arr]; exact hI.ob _ fi
  have It : Inv env m t := hI.setReg_free (Or.inl rfl) _
  have e2 : ((Ins.mov (.reg (3 + env.length)) (.idx 0 2)).run t).val = t.setReg (3 + env.length) x := by
    simp only [Ins.run, Dst.put, Arg.val]
    rw [tcell]
  have s2 : (Ins.mov (.reg (3 + env.length)) (.idx 0 2)).Small Z t :=
    ⟨⟨by omega, by omega, by rw [t2]; exact hev, by rw [tcell]; exact hxb⟩,
      ⟨hR', by show (t.arr 0 (t.reg 2).toNat).natAbs < 2 ^ Z; rw [tcell]; exact hxb⟩⟩
  have c1 := mov_cost_le s1
  have c2 := mov_cost_le s2
  obtain ⟨I2, M2, O2, C2⟩ := hb (env.length + 1) (env ++ [x]) m _ (by simp) wbody lbody (by omega)
    (envB_snoc hE hxb) hM (It.push_var x) fbody
  refine ⟨?_, M2, ?_, ?_⟩
  · show Inv env (body.run (env ++ [x]) m)
      ((Prog.seq (.ins (.mov (.reg (3 + env.length)) (.idx 0 2))) (comp (env.length + 1) body)).run
        ((Ins.mov (.reg 2) a.arg).run s).val).val
    rw [e1, run_seq_val]
    show Inv env _ ((comp (env.length + 1) body).run ((Ins.mov (.reg (3 + env.length)) (.idx 0 2)).run t).val).val
    rw [e2]
    exact I2.drop
  · show ((Prog.seq (.ins (.mov (.reg (3 + env.length)) (.idx 0 2))) (comp (env.length + 1) body)).run
      ((Ins.mov (.reg 2) a.arg).run s).val).val.out = s.out
    rw [e1, run_seq_val]
    show ((comp (env.length + 1) body).run ((Ins.mov (.reg (3 + env.length)) (.idx 0 2)).run t).val).val.out
      = s.out
    rw [e2, O2]
    rfl
  · show ((Ins.mov (.reg 2) a.arg).run s).cost +
      ((Prog.seq (.ins (.mov (.reg (3 + env.length)) (.idx 0 2))) (comp (env.length + 1) body)).run
        ((Ins.mov (.reg 2) a.arg).run s).val).cost ≤ (2 + body.work (env ++ [x]) m) * Kc Z
    rw [e1, run_seq_cost]
    show _ + (((Ins.mov (.reg (3 + env.length)) (.idx 0 2)).run t).cost +
      ((comp (env.length + 1) body).run ((Ins.mov (.reg (3 + env.length)) (.idx 0 2)).run t).val).cost) ≤ _
    rw [e2, Nat.add_mul]
    omega

/-- Binding a register that holds a value of the memory (`hlen`, `blen`). -/
theorem spec_movreg {Z : ℕ} {body : LProg} (hb : Spec Z body) {d : ℕ} {env : List ℤ} {m : Mem} {s : St}
    (hd : env.length = d) (wbody : body.WS (d + 1)) (lbody : body.Lit Z)
    (hR : 3 + d + (body.depth + 1) < 2 ^ Z) (hE : EnvB Z env) (hM : MemB Z m) (hI : Inv env m s)
    (r : ℕ) (hr : r < 2) (x : ℤ) (hx : s.reg r = x) (hxb : x.natAbs < 2 ^ Z)
    (hF : body.Fits Z (env ++ [x]) m) :
    Inv env (body.run (env ++ [x]) m)
        ((Prog.seq (.ins (.mov (.reg (3 + d)) (.reg r))) (comp (d + 1) body)).run s).val ∧
      MemB Z (body.run (env ++ [x]) m) ∧
      ((Prog.seq (.ins (.mov (.reg (3 + d)) (.reg r))) (comp (d + 1) body)).run s).val.out = s.out ∧
      ((Prog.seq (.ins (.mov (.reg (3 + d)) (.reg r))) (comp (d + 1) body)).run s).cost ≤
        (1 + body.work (env ++ [x]) m) * Kc Z := by
  subst hd
  have hR' : 3 + env.length < 2 ^ Z := by omega
  have e1 : ((Ins.mov (.reg (3 + env.length)) (.reg r)).run s).val = s.setReg (3 + env.length) x := by
    simp [Ins.run, Dst.put, Arg.val, hx]
  have s1 : (Ins.mov (.reg (3 + env.length)) (.reg r)).Small Z s :=
    ⟨⟨by omega, by rw [hx]; exact hxb⟩, ⟨hR', by simp only [Arg.val]; rw [hx]; exact hxb⟩⟩
  have c1 := mov_cost_le s1
  have e1' : ((Prog.ins (Ins.mov (.reg (3 + env.length)) (.reg r))).run s).val =
      s.setReg (3 + env.length) x := e1
  have c1' : ((Prog.ins (Ins.mov (.reg (3 + env.length)) (.reg r))).run s).cost ≤ Kc Z := c1
  obtain ⟨I2, M2, O2, C2⟩ := hb (env.length + 1) (env ++ [x]) m _ (by simp) wbody lbody (by omega)
    (envB_snoc hE hxb) hM (hI.push_var x) hF
  refine ⟨?_, M2, ?_, ?_⟩
  · rw [run_seq_val, e1']; exact I2.drop
  · rw [run_seq_val, e1', O2]; rfl
  · rw [run_seq_cost, e1', Nat.add_mul, Nat.one_mul]
    omega

theorem spec_hlen {Z : ℕ} {body : LProg} (hb : Spec Z body) : Spec Z (.hlen body) := by
  intro d env m s hd hws hl hR hE hM hI hF
  simp only [LProg.depth] at hR
  exact spec_movreg hb hd hws hl hR hE hM hI 1 (by omega) _ hI.hp (by simpa using hM.2.2.2) hF

theorem spec_blen {Z : ℕ} {body : LProg} (hb : Spec Z body) : Spec Z (.blen body) := by
  intro d env m s hd hws hl hR hE hM hI hF
  simp only [LProg.depth] at hR
  exact spec_movreg hb hd hws hl hR hE hM hI 0 (by omega) _ hI.rp (by simpa using hM.2.2.1) hF

end LP

end IBC

end LinearQuerySynthesis
