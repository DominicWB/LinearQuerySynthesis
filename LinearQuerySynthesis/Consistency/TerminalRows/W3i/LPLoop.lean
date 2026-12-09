import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPSpec
set_option autoImplicit false

/-! Supporting definitions and lemmas (`seq_bound`, `loop_key`, `spec_loop`, `Inv.restore`, `spec_count`, `comp_spec`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

/-- Sequencing with explicit intermediate states. -/
theorem seq_bound {p q : Prog} {s t u : St} {a b : ℕ} (hp : (p.run s).val = t) (hpc : (p.run s).cost ≤ a)
    (hq : (q.run t).val = u) (hqc : (q.run t).cost ≤ b) :
    ((Prog.seq p q).run s).val = u ∧ ((Prog.seq p q).run s).cost ≤ a + b := by
  refine ⟨by rw [run_seq_val, hp, hq], ?_⟩
  rw [run_seq_cost, hp]
  omega

/-! ### Loops -/

/-- **One loop, iteration by iteration**: from iteration `i` with `r` iterations left. -/
theorem loop_key {Z : ℕ} {body : LProg} (hb : Spec Z body) {env : List ℤ}
    (wbody : body.WS (env.length + 1)) (lbody : body.Lit Z)
    (hR : 3 + env.length + (body.depth + 1) < 2 ^ Z) (hE : EnvB Z env) (K : ℕ) (hK : K < 2 ^ Z) :
    ∀ (r i : ℕ) (m : Mem) (s : St), i + r = K → Inv env m s → s.reg (3 + env.length) = (i : ℤ) →
      MemB Z m →
      iterF (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.Fits Z (env ++ [(i : ℤ)]) m')
        i r m →
      Inv env (iterM (fun i m' => body.run (env ++ [(i : ℤ)]) m') i r m)
          (iter (Prog.seq (comp (env.length + 1) body)
            (.ins (.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1)))).run
            (cN K 1) r s).val ∧
        (iter (Prog.seq (comp (env.length + 1) body)
            (.ins (.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1)))).run
            (cN K 1) r s).val.reg (3 + env.length) = ((i + r : ℕ) : ℤ) ∧
        MemB Z (iterM (fun i m' => body.run (env ++ [(i : ℤ)]) m') i r m) ∧
        (iter (Prog.seq (comp (env.length + 1) body)
            (.ins (.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1)))).run
            (cN K 1) r s).val.out = s.out ∧
        (iter (Prog.seq (comp (env.length + 1) body)
            (.ins (.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1)))).run
            (cN K 1) r s).cost ≤
          iterW (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.work (env ++ [(i : ℤ)]) m')
            i r m * Kc Z := by
  have hR' : 3 + env.length < 2 ^ Z := by omega
  have h1Z : (1 : ℕ) < 2 ^ Z := by omega
  have hcN : cN K 1 ≤ Kc Z := (cN_le_cB hK h1Z).trans (by unfold Kc; omega)
  intro r
  induction r with
  | zero =>
    intro i m s _ hI hr hM _
    exact ⟨hI, by simpa [iter] using hr, hM, rfl, by simp [iter]⟩
  | succ r ih =>
    intro i m s hir hI hr hM hF
    obtain ⟨Fi, Frest⟩ := hF
    have hiZ : ((i : ℤ)).natAbs < 2 ^ Z := by omega
    obtain ⟨I1, M1, O1, C1⟩ := hb (env.length + 1) (env ++ [(i : ℤ)]) m s (by simp) wbody lbody
      (by omega) (envB_snoc hE hiZ) hM (hI.snoc hr) Fi
    have r1 : ((comp (env.length + 1) body).run s).val.reg (3 + env.length) = (i : ℤ) := I1.reg_last
    have e2 : ((Ins.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1)).run
        ((comp (env.length + 1) body).run s).val).val =
        ((comp (env.length + 1) body).run s).val.setReg (3 + env.length) ((i : ℤ) + 1) := by
      simp [Ins.run, Dst.put, Arg.val, Op.app, r1]
    have sm2 : (Ins.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1)).Small Z
        ((comp (env.length + 1) body).run s).val :=
      ⟨⟨hR', by rw [r1]; omega⟩, by show (1 : ℤ).natAbs < 2 ^ Z; omega,
        ⟨hR', by simp only [Arg.val, Op.app, r1]; omega⟩⟩
    have c2 := op_cost_le sm2
    obtain ⟨hBv, hBc⟩ := seq_bound (p := comp (env.length + 1) body)
      (q := .ins (.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1))) rfl C1 e2 c2
    have I2 : Inv env (body.run (env ++ [(i : ℤ)]) m)
        ((Prog.seq (comp (env.length + 1) body)
          (.ins (.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1)))).run s).val := by
      rw [hBv]
      exact I1.drop.setReg_free (Or.inr le_rfl) _
    have R2 : ((Prog.seq (comp (env.length + 1) body)
          (.ins (.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1)))).run s).val.reg
          (3 + env.length) = ((i + 1 : ℕ) : ℤ) := by
      rw [hBv, setReg_reg, ite_eq_left rfl]
      push_cast
      ring
    obtain ⟨J1, J2, J3, J4, J5⟩ := ih (i + 1) (body.run (env ++ [(i : ℤ)]) m) _ (by omega) I2 R2 M1 Frest
    refine ⟨?_, ?_, J3, ?_, ?_⟩
    · rw [iter_succ_val]; exact J1
    · rw [iter_succ_val, J2]
      push_cast
      ring
    · rw [iter_succ_val, J4, hBv]
      exact O1
    · rw [iter_succ_cost]
      show _ ≤ (body.work (env ++ [(i : ℤ)]) m + 2 +
          iterW (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.work (env ++ [(i : ℤ)]) m')
            (i + 1) r (body.run (env ++ [(i : ℤ)]) m)) * Kc Z
      rw [Nat.add_mul, Nat.add_mul]
      omega

theorem spec_loop {Z : ℕ} (c : Atom) {body : LProg} (hb : Spec Z body) : Spec Z (.loop c body) := by
  intro d env m s hd hws hl hR hE hM hI hF
  obtain ⟨wc, wbody⟩ := hws
  obtain ⟨lc, lbody⟩ := hl
  simp only [LProg.depth] at hR
  subst hd
  have hR' : 3 + env.length < 2 ^ Z := by omega
  have hcev := atom_ev_lt hE wc lc
  have hK : (c.ev env).toNat < 2 ^ Z := by omega
  -- the counter
  have e1 : ((Ins.mov (.reg (3 + env.length)) (.imm 0)).run s).val = s.setReg (3 + env.length) 0 := by
    simp [Ins.run, Dst.put, Arg.val]
  have sm1 : (Ins.mov (.reg (3 + env.length)) (.imm 0)).Small Z s :=
    ⟨by show (0 : ℤ).natAbs < 2 ^ Z; omega, ⟨hR', by show (0 : ℤ).natAbs < 2 ^ Z; omega⟩⟩
  have c1 := mov_cost_le sm1
  have I1 : Inv env m (s.setReg (3 + env.length) 0) := hI.setReg_free (Or.inr le_rfl) 0
  have r1 : (s.setReg (3 + env.length) 0).reg (3 + env.length) = ((0 : ℕ) : ℤ) := by simp
  have hv1 : c.arg.val (s.setReg (3 + env.length) 0) = c.ev env := atom_val I1 wc
  have kc := arg_cost_le_Kc (atom_small I1 hE hR' wc lc)
  obtain ⟨J1, -, J3, J4, J5⟩ := loop_key hb wbody lbody hR hE (c.ev env).toNat hK (c.ev env).toNat 0 m
    (s.setReg (3 + env.length) 0) (by omega) I1 r1 hM hF
  -- the loop
  have hrv : ((Prog.rep c.arg (.seq (comp (env.length + 1) body)
      (.ins (.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1))))).run
      (s.setReg (3 + env.length) 0)).val =
      (iter (Prog.seq (comp (env.length + 1) body)
        (.ins (.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1)))).run
        (cN (c.ev env).toNat 1) (c.ev env).toNat (s.setReg (3 + env.length) 0)).val := by
    rw [run_rep_val, hv1]
  have hrc : ((Prog.rep c.arg (.seq (comp (env.length + 1) body)
      (.ins (.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1))))).run
      (s.setReg (3 + env.length) 0)).cost =
      c.arg.cost (s.setReg (3 + env.length) 0) + 1 +
      (iter (Prog.seq (comp (env.length + 1) body)
        (.ins (.op .add (.reg (3 + env.length)) (.reg (3 + env.length)) (.imm 1)))).run
        (cN (c.ev env).toNat 1) (c.ev env).toNat (s.setReg (3 + env.length) 0)).cost := by
    rw [run_rep_cost, hv1]
  obtain ⟨hv, hc⟩ := seq_bound (p := .ins (.mov (.reg (3 + env.length)) (.imm 0))) e1 c1 hrv (le_of_eq hrc)
  refine ⟨?_, J3, ?_, ?_⟩
  · show Inv env (iterM (fun i m' => body.run (env ++ [(i : ℤ)]) m') 0 (c.ev env).toNat m)
      ((comp env.length (.loop c body)).run s).val
    exact hv ▸ J1
  · show ((comp env.length (.loop c body)).run s).val.out = s.out
    exact hv ▸ J4
  · show ((comp env.length (.loop c body)).run s).cost ≤
      (2 + iterW (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.work (env ++ [(i : ℤ)]) m')
        0 (c.ev env).toNat m) * Kc Z
    refine hc.trans ?_
    rw [Nat.add_mul]
    omega

/-! ### Counts -/

theorem Inv.restore {env : List ℤ} {m1 : Mem} {s : St} (h : Inv env m1 s) {b t : List ℤ}
    (hpre : m1.buf = b ++ t) : Inv env ⟨b, m1.heap⟩ (s.setReg 0 (b.length : ℤ)) where
  env i hi := by rw [setReg_reg, ite_eq_right (by omega)]; exact h.env i hi
  rp := by simp
  hp := by rw [setReg_reg, ite_eq_right (by omega)]; exact h.hp
  ob j hj := by
    rw [setReg_arr]
    have hj0 : j < b.length := hj
    have hj' : j < m1.buf.length := by rw [hpre, List.length_append]; omega
    rw [h.ob j hj', hpre, getD_append_lt hj0]
  hb j hj := by rw [setReg_arr]; exact h.hb j hj

theorem spec_count {Z : ℕ} {p body : LProg} (hp : Spec Z p) (hb : Spec Z body) :
    Spec Z (.count p body) := by
  intro d env m s hd hws hl hR hE hM hI hF
  obtain ⟨wp, wbody⟩ := hws
  obtain ⟨lp, lbody⟩ := hl
  obtain ⟨fp, fbody⟩ := hF
  have h1 := Nat.le_max_left p.depth body.depth
  have h2 := Nat.le_max_right p.depth body.depth
  simp only [LProg.depth] at hR
  subst hd
  have hR' : 3 + env.length < 2 ^ Z := by omega
  have hL : m.buf.length < 2 ^ Z := hM.2.2.1
  -- 1. save the output length
  have e1 : ((Ins.mov (.reg (3 + env.length)) (.reg 0)).run s).val =
      s.setReg (3 + env.length) (m.buf.length : ℤ) := by
    simp [Ins.run, Dst.put, Arg.val, hI.rp]
  have sm1 : (Ins.mov (.reg (3 + env.length)) (.reg 0)).Small Z s :=
    ⟨⟨by omega, by rw [hI.rp]; omega⟩, ⟨hR', by simp only [Arg.val]; rw [hI.rp]; omega⟩⟩
  have c1 := mov_cost_le sm1
  have I1 : Inv (env ++ [(m.buf.length : ℤ)]) m (s.setReg (3 + env.length) (m.buf.length : ℤ)) :=
    hI.push_var _
  -- 2. the counted program
  obtain ⟨Ip, Mp, Oq, Cp⟩ := hp (env.length + 1) (env ++ [(m.buf.length : ℤ)]) m
    (s.setReg (3 + env.length) (m.buf.length : ℤ)) (by simp) wp lp (by omega)
    (envB_snoc hE (by omega)) hM I1 fp
  obtain ⟨tl, htl⟩ := run_prefix p (env ++ [(m.buf.length : ℤ)]) m
  set m1 := p.run (env ++ [(m.buf.length : ℤ)]) m with hm1
  set s2 := ((comp (env.length + 1) p).run (s.setReg (3 + env.length) (m.buf.length : ℤ))).val with hs2
  have hLL : m.buf.length ≤ m1.buf.length := by rw [htl, List.length_append]; omega
  have hL1 : m1.buf.length < 2 ^ Z := Mp.2.2.1
  have r20 : s2.reg 0 = m1.buf.length := Ip.rp
  have r2d : s2.reg (3 + env.length) = m.buf.length := Ip.reg_last
  -- 3. the length of the counted output
  set x : ℤ := ((m1.buf.length - m.buf.length : ℕ) : ℤ) with hx
  have hxv : (m1.buf.length : ℤ) - (m.buf.length : ℤ) = x := by rw [hx]; omega
  have hxZ : x.natAbs < 2 ^ Z := by rw [hx]; omega
  have e3 : ((Ins.op .sub (.reg 2) (.reg 0) (.reg (3 + env.length))).run s2).val = s2.setReg 2 x := by
    simp only [Ins.run, Dst.put, Arg.val, Op.app, r20, r2d, hxv]
  have sm3 : (Ins.op .sub (.reg 2) (.reg 0) (.reg (3 + env.length))).Small Z s2 :=
    ⟨⟨by omega, by rw [r20]; omega⟩, ⟨hR', by rw [r2d]; omega⟩,
      ⟨by omega, by simp only [Arg.val, Op.app]; rw [r20, r2d]; omega⟩⟩
  have c3 := op_cost_le sm3
  -- 4. restore the output length
  have r3d : (s2.setReg 2 x).reg (3 + env.length) = m.buf.length := by
    rw [setReg_reg, ite_eq_right (by omega), r2d]
  have e4 : ((Ins.mov (.reg 0) (.reg (3 + env.length))).run (s2.setReg 2 x)).val =
      (s2.setReg 2 x).setReg 0 (m.buf.length : ℤ) := by
    simp only [Ins.run, Dst.put, Arg.val, r3d]
  have sm4 : (Ins.mov (.reg 0) (.reg (3 + env.length))).Small Z (s2.setReg 2 x) :=
    ⟨⟨hR', by rw [r3d]; omega⟩, ⟨by omega, by simp only [Arg.val]; rw [r3d]; omega⟩⟩
  have c4 := mov_cost_le sm4
  -- 5. bind the length
  have r42 : ((s2.setReg 2 x).setReg 0 (m.buf.length : ℤ)).reg 2 = x := by simp
  have e5 : ((Ins.mov (.reg (3 + env.length)) (.reg 2)).run ((s2.setReg 2 x).setReg 0 (m.buf.length : ℤ))).val =
      ((s2.setReg 2 x).setReg 0 (m.buf.length : ℤ)).setReg (3 + env.length) x := by
    simp only [Ins.run, Dst.put, Arg.val, r42]
  have sm5 : (Ins.mov (.reg (3 + env.length)) (.reg 2)).Small Z ((s2.setReg 2 x).setReg 0 (m.buf.length : ℤ)) :=
    ⟨⟨by omega, by rw [r42]; exact hxZ⟩, ⟨hR', by simp only [Arg.val]; rw [r42]; exact hxZ⟩⟩
  have c5 := mov_cost_le sm5
  have I4 : Inv env ⟨m.buf, m1.heap⟩ ((s2.setReg 2 x).setReg 0 (m.buf.length : ℤ)) :=
    (Ip.drop.setReg_free (Or.inl rfl) x).restore htl
  have M4 : MemB Z ⟨m.buf, m1.heap⟩ := ⟨hM.1, Mp.2.1, hM.2.2.1, Mp.2.2.2⟩
  -- 6. the body
  obtain ⟨I6, M6, O6, C6⟩ := hb (env.length + 1) (env ++ [x]) ⟨m.buf, m1.heap⟩
    (((s2.setReg 2 x).setReg 0 (m.buf.length : ℤ)).setReg (3 + env.length) x) (by simp) wbody lbody
    (by omega) (envB_snoc hE hxZ) M4 (I4.push_var x) fbody
  -- assemble
  obtain ⟨v5, k5⟩ := seq_bound (p := .ins (.mov (.reg (3 + env.length)) (.reg 2))) e5 c5 rfl C6
  obtain ⟨v4, k4⟩ := seq_bound (p := .ins (.mov (.reg 0) (.reg (3 + env.length)))) e4 c4 v5 k5
  obtain ⟨v3, k3⟩ := seq_bound (p := .ins (.op .sub (.reg 2) (.reg 0) (.reg (3 + env.length)))) e3 c3 v4 k4
  obtain ⟨v2, k2⟩ := seq_bound (p := comp (env.length + 1) p) hs2.symm Cp v3 k3
  obtain ⟨v1, k1⟩ := seq_bound (p := .ins (.mov (.reg (3 + env.length)) (.reg 0))) e1 c1 v2 k2
  refine ⟨?_, M6, ?_, ?_⟩
  · show Inv env (body.run (env ++ [x]) ⟨m.buf, m1.heap⟩) ((comp env.length (.count p body)).run s).val
    exact v1 ▸ I6.drop
  · show ((comp env.length (.count p body)).run s).val.out = s.out
    rw [show ((comp env.length (.count p body)).run s).val = _ from v1, O6]
    simp only [setReg_out]
    rw [hs2, Oq]
    rfl
  · show ((comp env.length (.count p body)).run s).cost ≤
      (4 + p.work (env ++ [(m.buf.length : ℤ)]) m + body.work (env ++ [x]) ⟨m.buf, m1.heap⟩) * Kc Z
    refine k1.trans ?_
    rw [Nat.add_mul, Nat.add_mul]
    omega

/-! ### The simulation theorem -/

/-- **The compilation simulates every list program**: values, memory, tape, cost. -/
theorem comp_spec (Z : ℕ) : ∀ P : LProg, Spec Z P
  | .skip => spec_skip Z
  | .seq p q => spec_seq (comp_spec Z p) (comp_spec Z q)
  | .out a => spec_out a
  | .push a => spec_push a
  | .bind o a b body => spec_bind o a b (comp_spec Z body)
  | .loop c body => spec_loop c (comp_spec Z body)
  | .ite c p q => spec_ite c (comp_spec Z p) (comp_spec Z q)
  | .hget a body => spec_hget a (comp_spec Z body)
  | .count p body => spec_count (comp_spec Z p) (comp_spec Z body)
  | .hlen body => spec_hlen (comp_spec Z body)
  | .blen body => spec_blen (comp_spec Z body)
  | .bget a body => spec_bget a (comp_spec Z body)

end LP

end IBC

end LinearQuerySynthesis

