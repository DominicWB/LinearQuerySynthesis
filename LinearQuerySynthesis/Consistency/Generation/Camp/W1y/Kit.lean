import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.GenStmts
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.SchedB

set_option autoImplicit false

/-!
A uniform width `Z` bounds every register name, array name, index and value a program touches; then
every instruction, test and loop counter costs at most `uC Z = cB Z + 6 Z + 6`.

* `Ev s P s' c`: `P` runs from `s` to `s'` within `c`; `Ev.seq`, `Ev.op`, `Ev.mov`, `Ev.iteT`, `Ev.iteF`;
* `rep_spec`: the loop rule (invariant indexed by the iterations left), cost `uC Z + K (uC Z + B)`;
* `Frm lo hi s s'`: registers outside `[lo, hi)`, the arrays and the tape kept.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB

/-- **The unit cost** at width `Z`: one instruction, test or loop iteration. -/
def uC (Z : ℕ) : ℕ := cB Z + 6 * Z + 6

/-- `P` runs from `s` to `s'` within `c`. -/
def Ev (s : St) (P : Prog) (s' : St) (c : ℕ) : Prop := (P.run s).val = s' ∧ (P.run s).cost ≤ c

theorem Ev.mono {s s' : St} {P : Prog} {c c' : ℕ} (h : Ev s P s' c) (hc : c ≤ c') : Ev s P s' c' :=
  ⟨h.1, h.2.trans hc⟩

theorem Ev.seq {s s1 s2 : St} {P Q : Prog} {c1 c2 : ℕ} (h1 : Ev s P s1 c1) (h2 : Ev s1 Q s2 c2) :
    Ev s (.seq P Q) s2 (c1 + c2) := by
  refine ⟨?_, ?_⟩
  · rw [run_seq_val, h1.1, h2.1]
  · rw [run_seq_cost, h1.1]; have := h1.2; have := h2.2; omega

theorem Ev.skip (s : St) : Ev s .skip s 0 := ⟨rfl, le_refl _⟩

theorem Ev.self (s : St) (P : Prog) : Ev s P (P.run s).val (P.run s).cost := ⟨rfl, le_refl _⟩

theorem Ev.of {s : St} {P : Prog} {c : ℕ} (h : (P.run s).cost ≤ c) : Ev s P (P.run s).val c := ⟨rfl, h⟩

theorem aok_reg {Z : ℕ} {s : St} {r X : ℕ} (hr : r < 2 ^ Z) (h : s.reg r = (X : ℤ)) (hX : X < 2 ^ Z) :
    ArgOK Z Z s (.reg r) := ⟨hr, by rw [h]; simpa using hX⟩

theorem aok_imm {Z : ℕ} {s : St} (k : ℕ) (h : k < 2 ^ Z) : ArgOK Z Z s (.imm (k : ℤ)) := by
  show (k : ℤ).natAbs < 2 ^ Z
  simpa using h

theorem natAbs_cast_lt {X Z : ℕ} (h : X < 2 ^ Z) : ((X : ℤ)).natAbs < 2 ^ Z := by simpa using h

/-- **One operation**, with its result named. -/
theorem Ev.op {s : St} {Z : ℕ} {o : Op} {d : ℕ} {a b : Arg} {x : ℤ}
    (hx : o.app (a.val s) (b.val s) = x) (hd : d < 2 ^ Z) (ha : ArgOK Z Z s a) (hb : ArgOK Z Z s b)
    (hxZ : x.natAbs < 2 ^ Z) : Ev s (.ins (.op o (.reg d) a b)) (s.setReg d x) (uC Z) := by
  refine ⟨by rw [run_op_val, hx], ?_⟩
  have := op_cost o d a b s hd ha hb (by rw [hx]; exact hxZ)
  unfold uC; omega

/-- **One move.** -/
theorem Ev.mov {s : St} {Z : ℕ} {d : ℕ} {a : Arg} {x : ℤ} (hx : a.val s = x) (hd : d < 2 ^ Z)
    (ha : ArgOK Z Z s a) : Ev s (.ins (.mov (.reg d) a)) (s.setReg d x) (uC Z) := by
  refine ⟨by show s.setReg d (a.val s) = _; rw [hx], ?_⟩
  show a.cost s + acc d (a.val s) ≤ _
  have h1 := ha.cost_le
  have h2 : acc d (a.val s) ≤ Z + Z + 1 := acc_le hd ha.val_lt
  unfold uC; omega

/-- **A test, taken.** -/
theorem Ev.iteT {s s' : St} {Z c T : ℕ} {P Q : Prog} (hc : c < 2 ^ Z) (hv : (s.reg c).natAbs < 2 ^ Z)
    (h0 : s.reg c ≠ 0) (h : Ev s P s' T) : Ev s (.ite (.reg c) P Q) s' (uC Z + T) := by
  rw [Ev, run_ite_pos _ _ _ _ (by exact h0)]
  refine ⟨h.1, ?_⟩
  have h1 : acc c (s.reg c) ≤ Z + Z + 1 := acc_le hc hv
  have := h.2
  show acc c (s.reg c) + 1 + _ ≤ _
  unfold uC; omega

/-- **A test, not taken.** -/
theorem Ev.iteF {s s' : St} {Z c T : ℕ} {P Q : Prog} (hc : c < 2 ^ Z) (h0 : s.reg c = 0)
    (h : Ev s Q s' T) : Ev s (.ite (.reg c) P Q) s' (uC Z + T) := by
  rw [Ev, run_ite_neg _ _ _ _ (by show ¬ s.reg c ≠ 0; exact not_not.2 h0)]
  refine ⟨h.1, ?_⟩
  have h1 : acc c (s.reg c) ≤ Z + Z + 1 := acc_le hc (by rw [h0]; simp)
  have := h.2
  show acc c (s.reg c) + 1 + _ ≤ _
  unfold uC; omega

/-- **The loop rule**: an invariant indexed by the iterations left, a bound per iteration. -/
theorem rep_spec {k : ℕ} {body : Prog} {Z K B : ℕ} (I : ℕ → St → Prop) (s : St) (hZ : 1 ≤ Z)
    (hk : k < 2 ^ Z) (hK : s.reg k = (K : ℤ)) (hKZ : K < 2 ^ Z)
    (hstep : ∀ m t, m < K → I (m + 1) t → I m (body.run t).val ∧ (body.run t).cost ≤ B) (h0 : I K s) :
    I 0 ((Prog.rep (.reg k) body).run s).val ∧
      ((Prog.rep (.reg k) body).run s).cost ≤ uC Z + K * (uC Z + B) := by
  let I' : ℕ → St → Prop := fun m t => m ≤ K ∧ I m t
  have hst : ∀ m t, I' (m + 1) t → I' m (body.run t).val ∧ (body.run t).cost ≤ B := by
    intro m t ⟨hm, ht⟩
    obtain ⟨a, b⟩ := hstep m t (by omega) ht
    exact ⟨⟨by omega, a⟩, b⟩
  have hit := iter_rule body.run (cN K 1) B I' hst K s ⟨le_rfl, h0⟩
  have hcnt : (Arg.val s (.reg k)).toNat = K := by show (s.reg k).toNat = K; rw [hK]; simp
  refine ⟨?_, ?_⟩
  · rw [run_rep_val, hcnt]; exact hit.1.2
  · rw [run_rep_cost, hcnt]
    have e1 : Arg.cost s (.reg k) ≤ Z + Z + 1 := acc_le hk (by rw [hK]; simpa using hKZ)
    have e2 : cN K 1 ≤ cB Z := cN_le_cB hKZ (Nat.one_lt_two_pow_iff.2 (by omega))
    have e3 : K * (cN K 1 + B) ≤ K * (uC Z + B) := Nat.mul_le_mul le_rfl (by unfold uC; omega)
    have := hit.2
    unfold uC at e3 ⊢
    omega

/-! ### Registers -/

theorem reg_set_eq {s : St} {r j : ℕ} {x : ℤ} (h : j = r) : (s.setReg r x).reg j = x := by
  subst h; show Function.update s.reg j x j = x; rw [Function.update_self]

theorem reg_set_ne {s : St} {r j : ℕ} {x : ℤ} (h : j ≠ r) : (s.setReg r x).reg j = s.reg j  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, *]

@[simp] theorem arr_set (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).arr = s.arr  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, *]
@[simp] theorem out_set (s : St) (r : ℕ) (x : ℤ) : (s.setReg r x).out = s.out  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, *]

/-- **The frame**: registers outside `[lo, hi)`, the arrays and the tape kept. -/
def Frm (lo hi : ℕ) (s s' : St) : Prop :=
  (∀ j, (j < lo ∨ hi ≤ j) → s'.reg j = s.reg j) ∧ s'.arr = s.arr ∧ s'.out = s.out

theorem Frm.refl (lo hi : ℕ) (s : St) : Frm lo hi s s := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Frm.trans {lo hi : ℕ} {s s1 s2 : St} (h1 : Frm lo hi s s1) (h2 : Frm lo hi s1 s2) : Frm lo hi s s2 :=
  ⟨fun j hj => (h2.1 j hj).trans (h1.1 j hj), h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem Frm.mono {lo hi lo' hi' : ℕ} {s s' : St} (h : Frm lo hi s s') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    Frm lo' hi' s s' := ⟨fun j hj => h.1 j (by omega), h.2.1, h.2.2⟩

theorem Frm.set {lo hi r : ℕ} {s : St} {x : ℤ} (h1 : lo ≤ r) (h2 : r < hi) : Frm lo hi s (s.setReg r x) :=
  ⟨fun j hj => reg_set_ne (by omega), rfl, rfl⟩

theorem Frm.set' {lo hi r : ℕ} {s s' : St} {x : ℤ} (h : Frm lo hi s s') (h1 : lo ≤ r) (h2 : r < hi) :
    Frm lo hi s (s'.setReg r x) := h.trans (Frm.set h1 h2)

end W1y

end IBC

end LinearQuerySynthesis
