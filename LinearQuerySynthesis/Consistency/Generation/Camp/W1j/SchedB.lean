import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.TabW

set_option autoImplicit false

/-!
From `n` in register `0`, `schedP x c t q B` computes `J n` into register `c` and `d₀ n` into register `x`:
`x:= 2^n` (doubling `n` times), `B:= 180 n` (`J n ≤ 180 n`), then `B` rounds of
`t:= [256 ≤ x]; c:= c + t; q:= x / 128; q:= q t; x:= x - q`, i.e. `x:= scheduleNext x`, counting
the rounds with `x ≥ 256` (exactly the first `J n`, `ge256_iff`).

* **`ge256_iff`**: `256 ≤ scheduleNext^[u] (2^n) ↔ u < J n`;
* **`body_spec`**, **`loopS_spec`**: one round and the `B` rounds, with register frame and explicit time;
* **`itS_d0`**: from `J n` rounds on the iterate is `d₀ n`; **`dblS_spec`**: `x:= 2^n` by doubling;
* **`schedP_spec`**: `J n`, `d₀ n`, `180 n` into registers `c`, `x`, `B`; the other registers (given distinct),
  the arrays and the tape kept; time `(181 n + 5) (7 cB (n + 10) + 16 (Zi + n + 11))` (budget `(n+1)³`
  in the `K · Bd · cB Zi` form). Hypotheses: the five registers distinct, `x ≠ 0`, all below `2^Zi`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1jB

open Exec Gen

/-! ### The schedule -/

/-- The iterate `u` of the schedule from `2^n`. -/
abbrev itS (n u : ℕ) : ℕ := scheduleNext^[u] (2 ^ n)

theorem sched_fix {d : ℕ} (h : d < 256) : scheduleNext d = d := by
  unfold scheduleNext; rw [ite_eq_right (by omega)]


theorem itS_le (n : ℕ) : ∀ u, itS n u ≤ 2 ^ n
  | 0 => le_rfl
  | u + 1 => by
    show scheduleNext^[u + 1] (2 ^ n) ≤ _
    rw [Function.iterate_succ_apply']
    exact (_root_.LinearQuerySynthesis.scheduleNext_le _).trans (itS_le n u)

theorem itS_stay (n : ℕ) (u : ℕ) (h : itS n u < 256) : ∀ v, itS n (u + v) = itS n u
  | 0 => rfl
  | v + 1 => by
    show scheduleNext^[u + v + 1] (2 ^ n) = _
    rw [Function.iterate_succ_apply']
    have := itS_stay n u h v
    show scheduleNext (itS n (u + v)) = _
    rw [this, sched_fix h]

/-- **The rounds with `x ≥ 256` are exactly the first `J n`.** -/
theorem ge256_iff (n u : ℕ) : 256 ≤ itS n u ↔ u < Prm.J n := by
  constructor
  · intro h
    by_contra hu
    have h1 := itS_stay n (Prm.J n) (Prm.J_spec n) (u - Prm.J n)
    rw [Nat.add_sub_cancel' (by omega)] at h1
    have := Prm.J_spec n
    have : itS n u < 256 := by rw [h1]; exact this
    omega
  · intro hu
    have := Nat.find_min (Prm.schedule_exists n) (show u < Nat.find (Prm.schedule_exists n) from hu)
    exact Nat.le_of_not_lt this

/-! ### One round -/

/-- One round: `t := [256 ≤ x]; c := c + t; q := x / 128; q := q t; x := x - q`. -/
def bodyS (x c t q : ℕ) : Prog :=
  Prog.block [.op .le (.reg t) (.imm 256) (.reg x), .op .add (.reg c) (.reg c) (.reg t),
    .op .div (.reg q) (.reg x) (.imm 128), .op .mul (.reg q) (.reg q) (.reg t),
    .op .sub (.reg x) (.reg x) (.reg q)]

/-- An operand read cheaply: a literal, or a register below `2^Zi`, of value below `2^D`. -/
def ArgOK (Zi D : ℕ) (s : St) : Arg → Prop
  | .imm k => k.natAbs < 2 ^ D
  | .reg r => r < 2 ^ Zi ∧ (s.reg r).natAbs < 2 ^ D
  | .idx _ _ => False

theorem ArgOK.cost_le {Zi D : ℕ} {s : St} : ∀ {a : Arg}, ArgOK Zi D s a → a.cost s ≤ Zi + D + 1
  | .imm k, h => by have := Nat.size_le.2 h; show k.natAbs.size + 1 ≤ _; omega
  | .reg r, h => acc_le h.1 h.2
  | .idx _ _, h => h.elim

theorem ArgOK.val_lt {Zi D : ℕ} {s : St} : ∀ {a : Arg}, ArgOK Zi D s a → (a.val s).natAbs < 2 ^ D
  | .imm _, h => h
  | .reg _, h => h.2
  | .idx _ _, h => h.elim

/-- **The time of one operation** on cheap operands into a register below `2^Zi`. -/
theorem op_cost (o : Op) (d : ℕ) (a b : Arg) (s : St) {Zi D : ℕ} (hd : d < 2 ^ Zi) (ha : ArgOK Zi D s a)
    (hb : ArgOK Zi D s b) (hr : (o.app (a.val s) (b.val s)).natAbs < 2 ^ D) :
    ((Prog.ins (.op o (.reg d) a b)).run s).cost ≤ 3 * (Zi + D + 1) + cB D := by
  show a.cost s + b.cost s + cI (a.val s) (b.val s) + acc d (o.app (a.val s) (b.val s)) ≤ _
  have h1 := ha.cost_le
  have h2 := hb.cost_le
  have h3 : cI (a.val s) (b.val s) ≤ cB D := cI_le_cB ha.val_lt hb.val_lt
  have h4 : acc d (o.app (a.val s) (b.val s)) ≤ Zi + D + 1 := acc_le hd hr
  omega

theorem run_op_val (o : Op) (d : ℕ) (a b : Arg) (s : St) :
    ((Prog.ins (.op o (.reg d) a b)).run s).val = s.setReg d (o.app (a.val s) (b.val s)) := rfl

theorem natAbs_lt_of {z : ℤ} {m D : ℕ} (hz : z = m) (hm : m < 2 ^ D) : z.natAbs < 2 ^ D := by
  subst hz; simpa using hm

/-- **One round of the schedule**: values, frame and an explicit time. -/
theorem body_spec (x c t q Zi D : ℕ) (hxc : x ≠ c) (hxt : x ≠ t) (hxq : x ≠ q) (hct : c ≠ t) (hcq : c ≠ q)
    (htq : t ≠ q) (hx : x < 2 ^ Zi) (hc : c < 2 ^ Zi) (ht : t < 2 ^ Zi) (hq : q < 2 ^ Zi)
    (s : St) (X C : ℕ) (hX : s.reg x = X) (hC : s.reg c = C) (hXD : X < 2 ^ D) (hCD : C + 1 < 2 ^ D)
    (h256 : 256 < 2 ^ D) :
    ((bodyS x c t q).run s).val.reg x = (scheduleNext X : ℤ) ∧
    ((bodyS x c t q).run s).val.reg c = (C + if 256 ≤ X then 1 else 0 : ℕ) ∧
    (∀ r, r ≠ x → r ≠ c → r ≠ t → r ≠ q → ((bodyS x c t q).run s).val.reg r = s.reg r) ∧
    ((bodyS x c t q).run s).val.arr = s.arr ∧ ((bodyS x c t q).run s).val.out = s.out ∧
    ((bodyS x c t q).run s).cost ≤ 5 * (3 * (Zi + D + 1) + cB D) := by
  obtain ⟨tn, htn, htn1⟩ : ∃ tn : ℕ, tn = (if 256 ≤ X then 1 else 0) ∧ tn ≤ 1 :=
    ⟨_, rfl, by split_ifs <;> omega⟩
  have htv : Op.app .le (256 : ℤ) (X : ℤ) = (tn : ℤ) := by
    show (if (256 : ℤ) ≤ (X : ℤ) then (1 : ℤ) else 0) = _
    rw [htn]
    by_cases h : 256 ≤ X
    · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left h]; rfl
    · rw [ite_eq_right (by exact_mod_cast h), ite_eq_right h]; rfl
  have hdiv : Op.app .div (X : ℤ) 128 = ((X / 128 : ℕ) : ℤ) := by show (X : ℤ) / 128 = _; omega
  have hmul : Op.app .mul ((X / 128 : ℕ) : ℤ) (tn : ℤ) = ((X / 128 * tn : ℕ) : ℤ) := by
    show _ * _ = _; push_cast; ring
  have hsub : Op.app .sub (X : ℤ) ((X / 128 * tn : ℕ) : ℤ) = ((X - X / 128 * tn : ℕ) : ℤ) := by
    show _ - _ = _
    have : X / 128 * tn ≤ X := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 htn1 with e | e <;> rw [e] <;> omega
    push_cast [this]; ring
  have hadd : Op.app .add (C : ℤ) (tn : ℤ) = ((C + tn : ℕ) : ℤ) := by show _ + _ = _; push_cast; ring
  -- the five states
  set s1 := s.setReg t (tn : ℤ) with hs1
  set s2 := s1.setReg c ((C + tn : ℕ) : ℤ) with hs2
  set s3 := s2.setReg q ((X / 128 : ℕ) : ℤ) with hs3
  set s4 := s3.setReg q ((X / 128 * tn : ℕ) : ℤ) with hs4
  set s5 := s4.setReg x ((X - X / 128 * tn : ℕ) : ℤ) with hs5
  have r1x : s1.reg x = X := by rw [hs1]; simp [St.setReg, hxt, hX]
  have r1t : s1.reg t = tn := by rw [hs1]; simp [St.setReg]
  have r1c : s1.reg c = C := by rw [hs1]; simp [St.setReg, hct, hC]
  have r2x : s2.reg x = X := by rw [hs2]; simp [St.setReg, hxc, r1x]
  have r2t : s2.reg t = tn := by rw [hs2]; simp [St.setReg, hct.symm, r1t]
  have r3q : s3.reg q = ((X / 128 : ℕ) : ℤ) := by rw [hs3]; simp [St.setReg]
  have r3t : s3.reg t = tn := by rw [hs3]; simp [St.setReg, htq, r2t]
  have r3x : s3.reg x = X := by rw [hs3]; simp [St.setReg, hxq, r2x]
  have r4q : s4.reg q = ((X / 128 * tn : ℕ) : ℤ) := by rw [hs4]; simp [St.setReg]
  have r4x : s4.reg x = X := by rw [hs4]; simp [St.setReg, hxq, r3x]
  have e1 : ((Prog.ins (.op .le (.reg t) (.imm 256) (.reg x))).run s).val = s1 := by
    rw [run_op_val]; show s.setReg t (Op.app .le 256 (s.reg x)) = s1; rw [hX, htv]
  have e2 : ((Prog.ins (.op .add (.reg c) (.reg c) (.reg t))).run s1).val = s2 := by
    rw [run_op_val]; show s1.setReg c (Op.app .add (s1.reg c) (s1.reg t)) = s2; rw [r1c, r1t, hadd]
  have e3 : ((Prog.ins (.op .div (.reg q) (.reg x) (.imm 128))).run s2).val = s3 := by
    rw [run_op_val]; show s2.setReg q (Op.app .div (s2.reg x) 128) = s3; rw [r2x, hdiv]
  have e4 : ((Prog.ins (.op .mul (.reg q) (.reg q) (.reg t))).run s3).val = s4 := by
    rw [run_op_val]; show s3.setReg q (Op.app .mul (s3.reg q) (s3.reg t)) = s4; rw [r3q, r3t, hmul]
  have e5 : ((Prog.ins (.op .sub (.reg x) (.reg x) (.reg q))).run s4).val = s5 := by
    rw [run_op_val]; show s4.setReg x (Op.app .sub (s4.reg x) (s4.reg q)) = s5; rw [r4x, r4q, hsub]
  have hrun : ((bodyS x c t q).run s).val = s5 := by
    simp only [bodyS, Prog.block, run_seq_val, e1, e2, e3, e4, e5, run_skip]
    rfl
  -- the time
  have hD1 : 1 < 2 ^ D := by omega
  have b1 := op_cost .le t (.imm 256) (.reg x) s (Zi := Zi) (D := D) ht (show (256 : ℤ).natAbs < _ by simpa using h256)
    ⟨hx, natAbs_lt_of hX hXD⟩ (natAbs_lt_of (m := tn) (by show Op.app .le 256 (s.reg x) = _; rw [hX, htv]) (by omega))
  have b2 := op_cost .add c (.reg c) (.reg t) s1 (Zi := Zi) (D := D) hc ⟨hc, natAbs_lt_of r1c (by omega)⟩
    ⟨ht, natAbs_lt_of r1t (by omega)⟩ (natAbs_lt_of (by show Op.app .add (s1.reg c) (s1.reg t) = _; rw [r1c, r1t, hadd]) (by omega))
  have b3 := op_cost .div q (.reg x) (.imm 128) s2 (Zi := Zi) (D := D) hq ⟨hx, natAbs_lt_of r2x hXD⟩
    (show (128 : ℤ).natAbs < _ by simp; omega)
    (natAbs_lt_of (by show Op.app .div (s2.reg x) 128 = _; rw [r2x, hdiv]) (by omega))
  have hmX : X / 128 * tn ≤ X := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 htn1 with e | e <;> rw [e] <;> omega
  have b4 := op_cost .mul q (.reg q) (.reg t) s3 (Zi := Zi) (D := D) hq ⟨hq, natAbs_lt_of r3q (by omega)⟩
    ⟨ht, natAbs_lt_of r3t (by omega)⟩
    (natAbs_lt_of (by show Op.app .mul (s3.reg q) (s3.reg t) = _; rw [r3q, r3t, hmul]) (by omega))
  have b5 := op_cost .sub x (.reg x) (.reg q) s4 (Zi := Zi) (D := D) hx ⟨hx, natAbs_lt_of r4x hXD⟩
    ⟨hq, natAbs_lt_of r4q (by omega)⟩
    (natAbs_lt_of (by show Op.app .sub (s4.reg x) (s4.reg q) = _; rw [r4x, r4q, hsub]) (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun]
    show Function.update s4.reg x _ x = _
    rw [Function.update_self]
    congr 1
    unfold scheduleNext
    rw [htn]
    split_ifs <;> omega
  · rw [hrun]
    show Function.update s4.reg x _ c = _
    rw [Function.update_of_ne hxc.symm]
    show Function.update s3.reg q _ c = _
    rw [Function.update_of_ne hcq]
    show Function.update s2.reg q _ c = _
    rw [Function.update_of_ne hcq]
    show Function.update s1.reg c _ c = _
    rw [Function.update_self, htn]
  · intro r h1 h2 h3 h4
    rw [hrun]
    simp [hs5, hs4, hs3, hs2, hs1, St.setReg, h1, h2, h3, h4]
  · rw [hrun]; rfl
  · rw [hrun]; rfl
  · simp only [bodyS, Prog.block, run_seq_cost, e1, e2, e3, e4, run_skip]
    show _ + (_ + (_ + (_ + (_ + 0)))) ≤ _
    omega

/-! ### The rounds -/

/-- The `B` rounds of the schedule (count in register `B`). -/
def loopS (x c t q B : ℕ) : Prog := .rep (.reg B) (bodyS x c t q)

/-- **The rounds of the schedule**: from `x = 2^n`, `c = 0` and `B ≥ J n` rounds, register `c` ends at `J n`
and register `x` at the iterate `B`; the other registers, the arrays and the tape are kept. -/
theorem loopS_spec (n x c t q B Zi D Bv : ℕ) (hxc : x ≠ c) (hxt : x ≠ t) (hxq : x ≠ q) (hct : c ≠ t)
    (hcq : c ≠ q) (htq : t ≠ q) (hx : x < 2 ^ Zi) (hc : c < 2 ^ Zi) (ht : t < 2 ^ Zi) (hq : q < 2 ^ Zi)
    (hB : B < 2 ^ Zi) (hnD : 2 ^ n < 2 ^ D) (hBD : Bv + 1 < 2 ^ D) (h256 : 256 < 2 ^ D) (hJB : Prm.J n ≤ Bv)
    (s : St) (hX : s.reg x = ((2 ^ n : ℕ) : ℤ)) (hC : s.reg c = 0) (hBv : s.reg B = Bv) :
    ((loopS x c t q B).run s).val.reg x = (itS n Bv : ℤ) ∧
    ((loopS x c t q B).run s).val.reg c = (Prm.J n : ℤ) ∧
    (∀ r, r ≠ x → r ≠ c → r ≠ t → r ≠ q → ((loopS x c t q B).run s).val.reg r = s.reg r) ∧
    ((loopS x c t q B).run s).val.arr = s.arr ∧ ((loopS x c t q B).run s).val.out = s.out ∧
    ((loopS x c t q B).run s).cost ≤ (Zi + D + 2) + Bv * (6 * cB D + 15 * (Zi + D + 1)) := by
  let I : ℕ → St → Prop := fun m u => m ≤ Bv ∧ u.reg x = (itS n (Bv - m) : ℤ) ∧
    u.reg c = (min (Bv - m) (Prm.J n) : ℕ) ∧ (∀ r, r ≠ x → r ≠ c → r ≠ t → r ≠ q → u.reg r = s.reg r) ∧
    u.arr = s.arr ∧ u.out = s.out
  have hstep : ∀ m u, I (m + 1) u → I m ((bodyS x c t q).run u).val ∧
      ((bodyS x c t q).run u).cost ≤ 5 * (3 * (Zi + D + 1) + cB D) := by
    intro m u ⟨hm, hux, huc, hur, hua, huo⟩
    have hXD : itS n (Bv - (m + 1)) < 2 ^ D := lt_of_le_of_lt (itS_le n _) hnD
    have hCD : min (Bv - (m + 1)) (Prm.J n) + 1 < 2 ^ D := by omega
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := body_spec x c t q Zi D hxc hxt hxq hct hcq htq hx hc ht hq u _ _ hux huc
      hXD hCD h256
    refine ⟨⟨by omega, ?_, ?_, fun r h1 h2 h3 h4 => (b3 r h1 h2 h3 h4).trans (hur r h1 h2 h3 h4),
      b4.trans hua, b5.trans huo⟩, b6⟩
    · rw [b1]
      congr 1
      rw [show Bv - m = Bv - (m + 1) + 1 by omega]
      show _ = scheduleNext^[Bv - (m + 1) + 1] (2 ^ n)
      rw [Function.iterate_succ_apply']
    · rw [b2]
      congr 1
      have := ge256_iff n (Bv - (m + 1))
      split_ifs with h <;> omega
  have hI : I Bv s := ⟨le_rfl, by rw [hX, Nat.sub_self]; rfl, by rw [hC, Nat.sub_self]; simp,
    fun _ _ _ _ _ => rfl, rfl, rfl⟩
  have hit := iter_rule (bodyS x c t q).run (cN Bv 1) (5 * (3 * (Zi + D + 1) + cB D)) I hstep Bv s hI
  have hcnt : (Arg.val s (.reg B)).toNat = Bv := by show (s.reg B).toNat = Bv; rw [hBv]; simp
  have hval : ((loopS x c t q B).run s).val = (iter (bodyS x c t q).run (cN Bv 1) Bv s).val := by
    show ((Prog.rep (.reg B) (bodyS x c t q)).run s).val = _
    rw [run_rep_val, hcnt]
  have hcost : ((loopS x c t q B).run s).cost =
      acc B (s.reg B) + 1 + (iter (bodyS x c t q).run (cN Bv 1) Bv s).cost := by
    show ((Prog.rep (.reg B) (bodyS x c t q)).run s).cost = _
    rw [run_rep_cost, hcnt]
    rfl
  obtain ⟨⟨_, hfx, hfc, hfr, hfa, hfo⟩, hfcost⟩ := hit
  rw [Nat.sub_zero] at hfx hfc
  refine ⟨by rw [hval]; exact hfx, by rw [hval, hfc, Nat.min_eq_right hJB], fun r h1 h2 h3 h4 => by
    rw [hval]; exact hfr r h1 h2 h3 h4, by rw [hval]; exact hfa, by rw [hval]; exact hfo, ?_⟩
  rw [hcost, hBv]
  have e1 : acc B (Bv : ℤ) ≤ Zi + D + 1 := acc_le hB (by simpa using (show Bv < 2 ^ D by omega))
  have e2 : cN Bv 1 ≤ cB D := cN_le_cB (by omega) (by omega)
  have e3 : Bv * (cN Bv 1 + 5 * (3 * (Zi + D + 1) + cB D)) ≤ Bv * (6 * cB D + 15 * (Zi + D + 1)) :=
    Nat.mul_le_mul le_rfl (by omega)
  generalize Bv * (cN Bv 1 + 5 * (3 * (Zi + D + 1) + cB D)) = Q at hfcost e3
  generalize Bv * (6 * cB D + 15 * (Zi + D + 1)) = R at e3 ⊢
  omega

/-- After `J n` rounds the schedule stays: the iterate `B ≥ J n` is `d₀ n`. -/
theorem itS_d0 (n Bv : ℕ) (h : Prm.J n ≤ Bv) : itS n Bv = Prm.d₀ n := by
  have := itS_stay n (Prm.J n) (Prm.J_spec n) (Bv - Prm.J n)
  rw [Nat.add_sub_cancel' h] at this
  rw [this]
  show _ = scheduleNext^[Prm.J n - 0] (2 ^ n)
  rw [Nat.sub_zero]

/-! ### The whole schedule -/

/-- `x := 2^n` by doubling `n` times (count in register `0`). -/
def dblS (x : ℕ) : Prog := .rep (.reg 0) (.ins (.op .add (.reg x) (.reg x) (.reg x)))

theorem dblS_spec (n x Zi D : ℕ) (hx : x < 2 ^ Zi) (h0 : 0 < 2 ^ Zi) (hnD : 2 ^ (n + 1) < 2 ^ D)
    (hn : n < 2 ^ D) (s : St) (hn0 : s.reg 0 = n) (hX : s.reg x = 1) :
    ((dblS x).run s).val.reg x = ((2 ^ n : ℕ) : ℤ) ∧
    (∀ r, r ≠ x → ((dblS x).run s).val.reg r = s.reg r) ∧
    ((dblS x).run s).val.arr = s.arr ∧ ((dblS x).run s).val.out = s.out ∧
    ((dblS x).run s).cost ≤ (Zi + D + 2) + n * (cB D + 3 * (Zi + D + 1) + cB D) := by
  let I : ℕ → St → Prop := fun m u => m ≤ n ∧ u.reg x = ((2 ^ (n - m) : ℕ) : ℤ) ∧
    (∀ r, r ≠ x → u.reg r = s.reg r) ∧ u.arr = s.arr ∧ u.out = s.out
  have hstep : ∀ m u, I (m + 1) u → I m ((Prog.ins (.op .add (.reg x) (.reg x) (.reg x))).run u).val ∧
      ((Prog.ins (.op .add (.reg x) (.reg x) (.reg x))).run u).cost ≤ 3 * (Zi + D + 1) + cB D := by
    intro m u ⟨hm, hux, hur, hua, huo⟩
    have hp : 2 ^ (n - (m + 1)) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp1 : 2 ^ (n - m) = 2 ^ (n - (m + 1)) + 2 ^ (n - (m + 1)) := by
      rw [show n - m = n - (m + 1) + 1 by omega, pow_succ]; ring
    have h2n : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ]; ring
    have hval : Op.app .add (u.reg x) (u.reg x) = ((2 ^ (n - m) : ℕ) : ℤ) := by
      show u.reg x + u.reg x = _; rw [hux, hp1]; push_cast; ring
    refine ⟨⟨by omega, ?_, fun r hr => ?_, hua, huo⟩, ?_⟩
    · rw [run_op_val]; show Function.update u.reg x _ x = _; rw [Function.update_self]; exact hval
    · rw [run_op_val]; show Function.update u.reg x _ r = _; rw [Function.update_of_ne hr]; exact hur r hr
    · exact op_cost .add x (.reg x) (.reg x) u hx ⟨hx, natAbs_lt_of hux (by omega)⟩ ⟨hx, natAbs_lt_of hux (by omega)⟩
        (natAbs_lt_of (by show Op.app .add (u.reg x) (u.reg x) = _; exact hval) (by omega))
  have hI : I n s := ⟨le_rfl, by rw [hX, Nat.sub_self]; rfl, fun _ _ => rfl, rfl, rfl⟩
  have hit := iter_rule (Prog.ins (.op .add (.reg x) (.reg x) (.reg x))).run (cN n 1)
    (3 * (Zi + D + 1) + cB D) I hstep n s hI
  have hcnt : (Arg.val s (.reg 0)).toNat = n := by show (s.reg 0).toNat = n; rw [hn0]; simp
  have hval : ((dblS x).run s).val = (iter (Prog.ins (.op .add (.reg x) (.reg x) (.reg x))).run (cN n 1) n s).val := by
    show ((Prog.rep (.reg 0) _).run s).val = _
    rw [run_rep_val, hcnt]
  have hcost : ((dblS x).run s).cost =
      acc 0 (s.reg 0) + 1 + (iter (Prog.ins (.op .add (.reg x) (.reg x) (.reg x))).run (cN n 1) n s).cost := by
    show ((Prog.rep (.reg 0) _).run s).cost = _
    rw [run_rep_cost, hcnt]
    rfl
  obtain ⟨⟨_, hfx, hfr, hfa, hfo⟩, hfc⟩ := hit
  rw [Nat.sub_zero] at hfx
  refine ⟨by rw [hval]; exact hfx, fun r hr => by rw [hval]; exact hfr r hr, by rw [hval]; exact hfa,
    by rw [hval]; exact hfo, ?_⟩
  rw [hcost, hn0]
  have e1 : acc 0 (n : ℤ) ≤ Zi + D + 1 := acc_le h0 (by simpa using hn)
  have hD1 : 1 < 2 ^ D := by have := Nat.one_lt_two_pow_iff.2 (show n + 1 ≠ 0 by omega); omega
  have e2 : cN n 1 ≤ cB D := cN_le_cB hn hD1
  have e3 : n * (cN n 1 + (3 * (Zi + D + 1) + cB D)) ≤ n * (cB D + 3 * (Zi + D + 1) + cB D) :=
    Nat.mul_le_mul le_rfl (by omega)
  generalize n * (cN n 1 + (3 * (Zi + D + 1) + cB D)) = Q at hfc e3
  generalize n * (cB D + 3 * (Zi + D + 1) + cB D) = R at e3 ⊢
  omega

/-- **The schedule program**: `J n` into register `c`, `d₀ n` into register `x`, `180 n` into register `B`. -/
def schedP (x c t q B : ℕ) : Prog :=
  Prog.seqs [.ins (.mov (.reg x) (.imm 1)), dblS x, .ins (.op .mul (.reg B) (.reg 0) (.imm 180)),
    .ins (.mov (.reg c) (.imm 0)), loopS x c t q B]

theorem two_pow_big (n : ℕ) : 180 * n + 2 < 2 ^ (n + 10) ∧ 2 ^ (n + 1) < 2 ^ (n + 10) ∧ 256 < 2 ^ (n + 10) := by
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ (n + 10) = 1024 * 2 ^ n := by rw [pow_add]; ring
  refine ⟨by omega, Nat.pow_lt_pow_right (by norm_num) (by omega), by omega⟩

/-- **The schedule program meets its specification**, with an explicit time. -/
theorem schedP_spec (n x c t q B Zi : ℕ) (hxc : x ≠ c) (hxt : x ≠ t) (hxq : x ≠ q) (hct : c ≠ t)
    (hcq : c ≠ q) (htq : t ≠ q) (hxB : x ≠ B) (hcB : c ≠ B) (htB : t ≠ B) (hqB : q ≠ B)
    (hx0 : x ≠ 0)
    (hx : x < 2 ^ Zi) (hc : c < 2 ^ Zi) (ht : t < 2 ^ Zi) (hq : q < 2 ^ Zi) (hB : B < 2 ^ Zi)
    (s : St) (hn0 : s.reg 0 = n) :
    ((schedP x c t q B).run s).val.reg c = (Prm.J n : ℤ) ∧
    ((schedP x c t q B).run s).val.reg x = (Prm.d₀ n : ℤ) ∧
    ((schedP x c t q B).run s).val.reg B = ((180 * n : ℕ) : ℤ) ∧
    (∀ r, r ≠ x → r ≠ c → r ≠ t → r ≠ q → r ≠ B → ((schedP x c t q B).run s).val.reg r = s.reg r) ∧
    ((schedP x c t q B).run s).val.arr = s.arr ∧ ((schedP x c t q B).run s).val.out = s.out ∧
    ((schedP x c t q B).run s).cost ≤ (181 * n + 5) * (7 * cB (n + 10) + 16 * (Zi + n + 11)) := by
  obtain ⟨hb1, hb2, hb3⟩ := two_pow_big n
  have h0Z : 0 < 2 ^ Zi := Nat.two_pow_pos Zi
  set D := n + 10 with hD
  -- the states
  set s1 := s.setReg x 1 with hs1
  have e1 : ((Prog.ins (.mov (.reg x) (.imm 1))).run s).val = s1 := rfl
  have r1n : s1.reg 0 = n := by rw [hs1]; simp [St.setReg, Ne.symm hx0, hn0]
  have r1x : s1.reg x = 1 := by rw [hs1]; simp [St.setReg]
  obtain ⟨d1, d2, d3, d4, d5⟩ := dblS_spec n x Zi D hx h0Z hb2 (by omega) s1 r1n r1x
  set s2 := ((dblS x).run s1).val with hs2
  have r2n : s2.reg 0 = n := by rw [d2 0 (Ne.symm hx0), r1n]
  set s3 := s2.setReg B ((180 * n : ℕ) : ℤ) with hs3
  have e3 : ((Prog.ins (.op .mul (.reg B) (.reg 0) (.imm 180))).run s2).val = s3 := by
    rw [run_op_val, hs3]; show s2.setReg B (s2.reg 0 * 180) = _; rw [r2n]; congr 1; push_cast; ring
  set s4 := s3.setReg c 0 with hs4
  have e4 : ((Prog.ins (.mov (.reg c) (.imm 0))).run s3).val = s4 := rfl
  have r4x : s4.reg x = ((2 ^ n : ℕ) : ℤ) := by
    rw [hs4]; simp only [St.setReg, Function.update_of_ne hxc]
    rw [hs3]; simp only [St.setReg, Function.update_of_ne hxB]; exact d1
  have r4c : s4.reg c = 0 := by rw [hs4]; simp [St.setReg]
  have r4B : s4.reg B = (180 * n : ℕ) := by
    rw [hs4]; simp only [St.setReg, Function.update_of_ne hcB.symm]
    rw [hs3]; simp [St.setReg]
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := loopS_spec n x c t q B Zi D (180 * n) hxc hxt hxq hct hcq htq hx hc ht hq hB
    (by omega) (by omega) (by omega) (Prm.J_le n) s4 r4x r4c r4B
  have hval : ((schedP x c t q B).run s).val = ((loopS x c t q B).run s4).val := by
    simp only [schedP, Prog.seqs, run_seq_val, e1, ← hs2, e3, e4, run_skip]
    rfl
  refine ⟨by rw [hval, l2], by rw [hval, l1, itS_d0 n _ (Prm.J_le n)], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hval, l3 B hxB.symm hcB.symm htB.symm hqB.symm, r4B]
  · intro r h1 h2 h3 h4 h5
    rw [hval, l3 r h1 h2 h3 h4]
    rw [hs4]; simp only [St.setReg, Function.update_of_ne h2]
    rw [hs3]; simp only [St.setReg, Function.update_of_ne h5]
    rw [d2 r h1, hs1]; simp [St.setReg, h1]
  · rw [hval, l4]; show s2.arr = s.arr; rw [d3]; rfl
  · rw [hval, l5]; show s2.out = s.out; rw [d4]; rfl
  · simp only [schedP, Prog.seqs, run_seq_cost, e1, ← hs2, e3, e4, run_skip]
    have c1 : ((Prog.ins (.mov (.reg x) (.imm 1))).run s).cost ≤ 2 + (Zi + D + 1) := by
      show (1 : ℤ).natAbs.size + 1 + acc x 1 ≤ _
      have : acc x (1 : ℤ) ≤ Zi + D + 1 := acc_le hx (by show 1 < 2 ^ D; omega)
      have : (1 : ℤ).natAbs.size + 1 = 2 := by decide
      omega
    have c3 := op_cost .mul B (.reg 0) (.imm 180) s2 (Zi := Zi) (D := D) hB
      ⟨h0Z, natAbs_lt_of r2n (by omega)⟩ (show (180 : ℤ).natAbs < _ by simp; omega)
      (natAbs_lt_of (m := 180 * n) (by show s2.reg 0 * 180 = _; rw [r2n]; push_cast; ring) (by omega))
    have c4 : ((Prog.ins (.mov (.reg c) (.imm 0))).run s3).cost ≤ 1 + (Zi + D + 1) := by
      show (0 : ℤ).natAbs.size + 1 + acc c 0 ≤ _
      have : acc c (0 : ℤ) ≤ Zi + D + 1 := acc_le hc (by simp)
      have : (0 : ℤ).natAbs.size + 1 = 1 := by decide
      omega
    have hc0' : (pure ((loopS x c t q B).run s4).val : Cnt St).cost = 0 := rfl
    have hm1 : n * (cB D + 3 * (Zi + D + 1) + cB D) ≤ n * (7 * cB D + 16 * (Zi + n + 11)) :=
      Nat.mul_le_mul le_rfl (by omega)
    have hm2 : 180 * n * (6 * cB D + 15 * (Zi + D + 1)) ≤ 180 * n * (7 * cB D + 16 * (Zi + n + 11)) :=
      Nat.mul_le_mul le_rfl (by omega)
    have hm3 : (181 * n + 5) * (7 * cB D + 16 * (Zi + n + 11)) =
        n * (7 * cB D + 16 * (Zi + n + 11)) + 180 * n * (7 * cB D + 16 * (Zi + n + 11)) +
          5 * (7 * cB D + 16 * (Zi + n + 11)) := by ring
    rw [hm3]
    generalize n * (cB D + 3 * (Zi + D + 1) + cB D) = Q1 at d5 hm1
    generalize 180 * n * (6 * cB D + 15 * (Zi + D + 1)) = Q2 at l6 hm2
    generalize n * (7 * cB D + 16 * (Zi + n + 11)) = R1 at hm1 ⊢
    generalize 180 * n * (7 * cB D + 16 * (Zi + n + 11)) = R2 at hm2 ⊢
    have : 0 ≤ cB D := Nat.zero_le _
    omega

end W1jB

end IBC

end LinearQuerySynthesis

