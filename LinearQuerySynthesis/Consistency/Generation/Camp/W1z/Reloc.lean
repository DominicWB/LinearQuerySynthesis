import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

/-!
`Prog.sh k P` renames every register `r` of `P` (operands, destinations and the index registers of array
accesses) to `r + k`; array names are kept. `St.view k s` is the state seen from register `k` on.

* **`run_sh`**: running `P.sh k` from `s` is running `P` from `s.view k` (seen from `k`), the registers below
  `k` are kept, and the cost grows by at most `3 · size k` per executed step;
* **`triple_sh`**: a triple of `P` gives one of `P.sh k` at `(3 · size k + 1)` times the time
  (`Prog.steps_le_cost`).

So a program written at register base `0` with a time free of register indices runs at any base `k` with
time multiplied by `O(log k)`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1z

open Exec Gen

/-! ### The shift -/

/-- An operand with its registers shifted by `k`. -/
def Arg.sh (k : ℕ) : Arg → Arg
  | .imm z => .imm z
  | .reg r => .reg (r + k)
  | .idx A r => .idx A (r + k)

/-- A destination with its registers shifted by `k`. -/
def Dst.sh (k : ℕ) : Dst → Dst
  | .reg r => .reg (r + k)
  | .idx A r => .idx A (r + k)

/-- An instruction with its registers shifted by `k`. -/
def Ins.sh (k : ℕ) : Ins → Ins
  | .mov d x => .mov (Dst.sh k d) (Arg.sh k x)
  | .op o d x y => .op o (Dst.sh k d) (Arg.sh k x) (Arg.sh k y)
  | .emit w x => .emit (Arg.sh k w) (Arg.sh k x)

/-- **A program with its registers shifted by `k`.** -/
def Prog.sh (k : ℕ) : Prog → Prog
  | .ins i => .ins (Ins.sh k i)
  | .skip => .skip
  | .seq p q => .seq (Prog.sh k p) (Prog.sh k q)
  | .ite c p q => .ite (Arg.sh k c) (Prog.sh k p) (Prog.sh k q)
  | .rep c p => .rep (Arg.sh k c) (Prog.sh k p)

/-- **The state seen from register `k`.** -/
def St.view (k : ℕ) (s : St) : St := ⟨fun r => s.reg (r + k), s.arr, s.out⟩

@[simp] theorem view_reg (k : ℕ) (s : St) (r : ℕ) : (St.view k s).reg r = s.reg (r + k) := rfl
@[simp] theorem view_arr (k : ℕ) (s : St) : (St.view k s).arr = s.arr := rfl
@[simp] theorem view_out (k : ℕ) (s : St) : (St.view k s).out = s.out := rfl

theorem size_add_le (r k : ℕ) : (r + k).size ≤ r.size + k.size := by
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · subst h0; simp
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0; simp
  have h1 : r < 2 ^ r.size := Nat.lt_size_self r
  have h2 : k < 2 ^ k.size := Nat.lt_size_self k
  have hr1 : 1 ≤ r.size := Nat.size_pos.2 hr
  have hk1 : 1 ≤ k.size := Nat.size_pos.2 hk
  apply Nat.size_le.2
  have e : 2 ^ (r.size + k.size) = 2 ^ r.size * 2 ^ k.size := pow_add _ _ _
  have a1 : 2 ≤ 2 ^ r.size := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r.size := Nat.pow_le_pow_right (by norm_num) hr1
  have a2 : 2 ≤ 2 ^ k.size := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k.size := Nat.pow_le_pow_right (by norm_num) hk1
  rw [e]
  nlinarith

theorem acc_sh (r k : ℕ) (x : ℤ) : acc (r + k) x ≤ acc r x + k.size := by
  have := size_add_le r k
  unfold acc; omega

/-! ### Operands and destinations -/

theorem Arg.val_sh (k : ℕ) (s : St) : ∀ x : Arg, (Arg.sh k x).val s = x.val (St.view k s)
  | .imm _ => rfl
  | .reg _ => rfl
  | .idx _ _ => rfl

theorem Arg.cost_sh (k : ℕ) (s : St) : ∀ x : Arg, (Arg.sh k x).cost s ≤ x.cost (St.view k s) + k.size
  | .imm _ => by simp [Arg.sh, Arg.cost]
  | .reg r => by
    show acc (r + k) (s.reg (r + k)) ≤ acc r (s.reg (r + k)) + k.size
    exact acc_sh r k _
  | .idx A r => by
    show acc (r + k) (s.reg (r + k)) + (A.size + acc (s.reg (r + k)).toNat (s.arr A (s.reg (r + k)).toNat)) ≤
      acc r (s.reg (r + k)) + (A.size + acc (s.reg (r + k)).toNat (s.arr A (s.reg (r + k)).toNat)) + k.size
    have := acc_sh r k (s.reg (r + k))
    omega

theorem Dst.put_sh (k : ℕ) (s : St) (x : ℤ) : ∀ d : Dst,
    St.view k ((Dst.sh k d).put s x) = d.put (St.view k s) x ∧
      ∀ j < k, ((Dst.sh k d).put s x).reg j = s.reg j
  | .reg r => by
    refine ⟨?_, fun j hj => ?_⟩
    · show St.view k (s.setReg (r + k) x) = (St.view k s).setReg r x
      simp only [St.view, St.setReg, St.mk.injEq, and_true]
      funext j
      by_cases h : j = r
      · subst h; simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne h]
    · show Function.update s.reg (r + k) x j = s.reg j
      rw [Function.update_of_ne (by omega)]
  | .idx A r => ⟨rfl, fun _ _ => rfl⟩

theorem Dst.cost_sh (k : ℕ) (s : St) (x : ℤ) : ∀ d : Dst,
    (Dst.sh k d).cost s x ≤ d.cost (St.view k s) x + k.size
  | .reg r => acc_sh r k x
  | .idx A r => by
    show acc (r + k) (s.reg (r + k)) + (A.size + acc (s.reg (r + k)).toNat x) ≤
      acc r (s.reg (r + k)) + (A.size + acc (s.reg (r + k)).toNat x) + k.size
    have := acc_sh r k (s.reg (r + k))
    omega

/-! ### Instructions -/

theorem Ins.run_sh (k : ℕ) (s : St) : ∀ i : Ins,
    St.view k ((Ins.sh k i).run s).val = (i.run (St.view k s)).val ∧
      (∀ j < k, ((Ins.sh k i).run s).val.reg j = s.reg j) ∧
      ((Ins.sh k i).run s).cost ≤ (i.run (St.view k s)).cost + 3 * k.size
  | .mov d x => by
    have hv := Arg.val_sh k s x
    obtain ⟨p1, p2⟩ := Dst.put_sh k s (x.val (St.view k s)) d
    have c1 := Arg.cost_sh k s x
    have c2 := Dst.cost_sh k s (x.val (St.view k s)) d
    refine ⟨?_, ?_, ?_⟩
    · show St.view k ((Dst.sh k d).put s ((Arg.sh k x).val s)) = d.put (St.view k s) (x.val (St.view k s))
      rw [hv, p1]
    · intro j hj
      show ((Dst.sh k d).put s ((Arg.sh k x).val s)).reg j = s.reg j
      rw [hv]; exact p2 j hj
    · show (Arg.sh k x).cost s + (Dst.sh k d).cost s ((Arg.sh k x).val s) ≤
        x.cost (St.view k s) + d.cost (St.view k s) (x.val (St.view k s)) + 3 * k.size
      rw [hv]; omega
  | .op o d x y => by
    have hx := Arg.val_sh k s x
    have hy := Arg.val_sh k s y
    obtain ⟨p1, p2⟩ := Dst.put_sh k s (o.app (x.val (St.view k s)) (y.val (St.view k s))) d
    have c1 := Arg.cost_sh k s x
    have c2 := Arg.cost_sh k s y
    have c3 := Dst.cost_sh k s (o.app (x.val (St.view k s)) (y.val (St.view k s))) d
    refine ⟨?_, ?_, ?_⟩
    · show St.view k ((Dst.sh k d).put s (o.app ((Arg.sh k x).val s) ((Arg.sh k y).val s))) =
        d.put (St.view k s) (o.app (x.val (St.view k s)) (y.val (St.view k s)))
      rw [hx, hy, p1]
    · intro j hj
      show ((Dst.sh k d).put s (o.app ((Arg.sh k x).val s) ((Arg.sh k y).val s))).reg j = s.reg j
      rw [hx, hy]; exact p2 j hj
    · show (Arg.sh k x).cost s + (Arg.sh k y).cost s + cI ((Arg.sh k x).val s) ((Arg.sh k y).val s) +
          (Dst.sh k d).cost s (o.app ((Arg.sh k x).val s) ((Arg.sh k y).val s)) ≤
        x.cost (St.view k s) + y.cost (St.view k s) + cI (x.val (St.view k s)) (y.val (St.view k s)) +
          d.cost (St.view k s) (o.app (x.val (St.view k s)) (y.val (St.view k s))) + 3 * k.size
      rw [hx, hy]; omega
  | .emit w x => by
    have hw := Arg.val_sh k s w
    have hx := Arg.val_sh k s x
    have c1 := Arg.cost_sh k s w
    have c2 := Arg.cost_sh k s x
    refine ⟨?_, fun j _ => rfl, ?_⟩
    · show St.view k { s with out := s.out ++ bitsN ((Arg.sh k w).val s).toNat ((Arg.sh k x).val s).toNat } =
        { St.view k s with out := (St.view k s).out ++ bitsN (w.val (St.view k s)).toNat (x.val (St.view k s)).toNat }
      rw [hw, hx]; rfl
    · show (Arg.sh k w).cost s + (Arg.sh k x).cost s + (((Arg.sh k w).val s).toNat + 1) ≤
        w.cost (St.view k s) + x.cost (St.view k s) + ((w.val (St.view k s)).toNat + 1) + 3 * k.size
      rw [hw]; omega

/-! ### Programs -/

/-- The shifted iteration. -/
theorem iter_sh (k : ℕ) (p : Prog) (c : ℕ)
    (ih : ∀ s : St, St.view k ((Prog.sh k p).run s).val = (p.run (St.view k s)).val ∧
      (∀ j < k, ((Prog.sh k p).run s).val.reg j = s.reg j) ∧
      ((Prog.sh k p).run s).cost ≤ (p.run (St.view k s)).cost + 3 * k.size * p.steps (St.view k s)) :
    ∀ (m : ℕ) (s : St), St.view k (iter (Prog.sh k p).run c m s).val = (iter p.run c m (St.view k s)).val ∧
      (∀ j < k, (iter (Prog.sh k p).run c m s).val.reg j = s.reg j) ∧
      (iter (Prog.sh k p).run c m s).cost ≤
        (iter p.run c m (St.view k s)).cost + 3 * k.size * iterSteps p.run p.steps m (St.view k s)
  | 0, s => ⟨rfl, fun _ _ => rfl, by simp [iter, iterSteps]⟩
  | m + 1, s => by
    obtain ⟨a1, a2, a3⟩ := ih s
    obtain ⟨b1, b2, b3⟩ := iter_sh k p c ih m ((Prog.sh k p).run s).val
    rw [a1] at b1 b3
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · rw [iter_succ_val, iter_succ_val, b1]
    · rw [iter_succ_val, b2 j hj, a2 j hj]
    · rw [iter_succ_cost, iter_succ_cost]
      simp only [iterSteps]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have : 0 ≤ 3 * k.size := Nat.zero_le _
      omega

/-- **The shifted program runs as the program on the view**, keeps the registers below `k`, and costs at most
`3 · size k` more per executed step. -/
theorem run_sh (k : ℕ) : ∀ (P : Prog) (s : St),
    St.view k ((Prog.sh k P).run s).val = (P.run (St.view k s)).val ∧
      (∀ j < k, ((Prog.sh k P).run s).val.reg j = s.reg j) ∧
      ((Prog.sh k P).run s).cost ≤ (P.run (St.view k s)).cost + 3 * k.size * P.steps (St.view k s)
  | .ins i, s => by
    obtain ⟨a1, a2, a3⟩ := Ins.run_sh k s i
    refine ⟨a1, a2, ?_⟩
    show ((Ins.sh k i).run s).cost ≤ (i.run (St.view k s)).cost + 3 * k.size * 1
    omega
  | .skip, s => ⟨rfl, fun _ _ => rfl, by simp [Prog.sh]⟩
  | .seq p q, s => by
    obtain ⟨a1, a2, a3⟩ := run_sh k p s
    obtain ⟨b1, b2, b3⟩ := run_sh k q ((Prog.sh k p).run s).val
    rw [a1] at b1 b3
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · show St.view k ((Prog.sh k q).run ((Prog.sh k p).run s).val).val = _
      rw [b1]; rfl
    · show ((Prog.sh k q).run ((Prog.sh k p).run s).val).val.reg j = s.reg j
      rw [b2 j hj, a2 j hj]
    · show ((Prog.sh k p).run s).cost + ((Prog.sh k q).run ((Prog.sh k p).run s).val).cost ≤
        ((p.run (St.view k s)).cost + (q.run (p.run (St.view k s)).val).cost) +
          3 * k.size * (p.steps (St.view k s) + q.steps (p.run (St.view k s)).val)
      rw [Nat.mul_add]; omega
  | .ite c p q, s => by
    have hc := Arg.val_sh k s c
    have cc := Arg.cost_sh k s c
    by_cases h : c.val (St.view k s) ≠ 0
    · have h' : (Arg.sh k c).val s ≠ 0 := by rw [hc]; exact h
      obtain ⟨a1, a2, a3⟩ := run_sh k p s
      refine ⟨?_, ?_, ?_⟩
      · show St.view k ((Prog.ite (Arg.sh k c) (Prog.sh k p) (Prog.sh k q)).run s).val = _
        rw [run_ite_pos _ _ _ _ h', run_ite_pos _ _ _ _ h]; exact a1
      · intro j hj
        show ((Prog.ite (Arg.sh k c) (Prog.sh k p) (Prog.sh k q)).run s).val.reg j = _
        rw [run_ite_pos _ _ _ _ h']; exact a2 j hj
      · show ((Prog.ite (Arg.sh k c) (Prog.sh k p) (Prog.sh k q)).run s).cost ≤
          ((Prog.ite c p q).run (St.view k s)).cost +
            3 * k.size * (1 + if c.val (St.view k s) ≠ 0 then p.steps (St.view k s) else q.steps (St.view k s))
        rw [run_ite_pos _ _ _ _ h', run_ite_pos _ _ _ _ h, ite_eq_left h]
        simp only
        rw [Nat.mul_add, Nat.mul_one]; omega
    · have h' : ¬ (Arg.sh k c).val s ≠ 0 := by rw [hc]; exact h
      obtain ⟨a1, a2, a3⟩ := run_sh k q s
      refine ⟨?_, ?_, ?_⟩
      · show St.view k ((Prog.ite (Arg.sh k c) (Prog.sh k p) (Prog.sh k q)).run s).val = _
        rw [run_ite_neg _ _ _ _ h', run_ite_neg _ _ _ _ h]; exact a1
      · intro j hj
        show ((Prog.ite (Arg.sh k c) (Prog.sh k p) (Prog.sh k q)).run s).val.reg j = _
        rw [run_ite_neg _ _ _ _ h']; exact a2 j hj
      · show ((Prog.ite (Arg.sh k c) (Prog.sh k p) (Prog.sh k q)).run s).cost ≤
          ((Prog.ite c p q).run (St.view k s)).cost +
            3 * k.size * (1 + if c.val (St.view k s) ≠ 0 then p.steps (St.view k s) else q.steps (St.view k s))
        rw [run_ite_neg _ _ _ _ h', run_ite_neg _ _ _ _ h, ite_eq_right h]
        simp only
        rw [Nat.mul_add, Nat.mul_one]; omega
  | .rep c p, s => by
    have hc := Arg.val_sh k s c
    have cc := Arg.cost_sh k s c
    obtain ⟨a1, a2, a3⟩ := iter_sh k p (cN (c.val (St.view k s)).toNat 1) (fun t => run_sh k p t)
      (c.val (St.view k s)).toNat s
    refine ⟨?_, ?_, ?_⟩
    · show St.view k ((Prog.rep (Arg.sh k c) (Prog.sh k p)).run s).val = _
      rw [run_rep_val, run_rep_val, hc]; exact a1
    · intro j hj
      show ((Prog.rep (Arg.sh k c) (Prog.sh k p)).run s).val.reg j = _
      rw [run_rep_val, hc]; exact a2 j hj
    · show ((Prog.rep (Arg.sh k c) (Prog.sh k p)).run s).cost ≤ ((Prog.rep c p).run (St.view k s)).cost +
        3 * k.size * (1 + iterSteps p.run p.steps (c.val (St.view k s)).toNat (St.view k s))
      rw [run_rep_cost, run_rep_cost, hc, Nat.mul_add, Nat.mul_one]
      omega

/-- **A triple of a program gives one of the shifted program**, at `3 · size k + 1` times the time. -/
theorem triple_sh {pre : St → Prop} {P : Prog} {post : St → St → Prop} {T : ℕ} (h : Triple pre P post T)
    (k : ℕ) :
    Triple (fun s => pre (St.view k s)) (Prog.sh k P)
      (fun s s' => post (St.view k s) (St.view k s') ∧ ∀ j < k, s'.reg j = s.reg j)
      ((3 * k.size + 1) * T) := by
  intro s hs
  obtain ⟨h1, h2⟩ := h (St.view k s) hs
  obtain ⟨a1, a2, a3⟩ := run_sh k P s
  have hst := Prog.steps_le_cost P (St.view k s)
  refine ⟨⟨by rw [a1]; exact h1, a2⟩, ?_⟩
  have e1 : 3 * k.size * P.steps (St.view k s) ≤ 3 * k.size * (P.run (St.view k s)).cost :=
    Nat.mul_le_mul_left _ hst
  have e2 : (3 * k.size + 1) * (P.run (St.view k s)).cost ≤ (3 * k.size + 1) * T := Nat.mul_le_mul_left _ h2
  have e3 : (3 * k.size + 1) * (P.run (St.view k s)).cost =
      3 * k.size * (P.run (St.view k s)).cost + (P.run (St.view k s)).cost := by ring
  omega

end W1z

end IBC

end LinearQuerySynthesis

