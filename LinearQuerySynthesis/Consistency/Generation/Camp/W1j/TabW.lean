import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB

set_option autoImplicit false

/-!
`wrLoop A jr v cnt body` sets register `jr` to `0` and, as many times as register `cnt` says, runs `body`
(which leaves the entry `f k` in register `v`), writes it into cell `k` of array `A` and increments `jr`.

**`wrLoop_spec`**: from an invariant `J` stable under writes to array `A` and register `jr`, register `cnt`
holding `len`, array `A` zero, and a body that keeps `J`, register `jr` and array `A` and puts `f k` into
register `v` within `cE`, the loop ends with `J`, `arr A i = f i` for `i < len` and `0` beyond, within
`(3 Zi + 4) + len · (3 cB Zi + cE + 10 Zi + 2 D + 8)` when the registers `jr, v, cnt`, the array `A` and
`len` are below `2^Zi` and every `|f k|` below `2^D` (explicit; no hidden exponent).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1jB

open Exec Gen

/-- One step: the body, the write of register `v` into `A[jr]`, the increment of `jr`. -/
def wrStep (A jr v : ℕ) (body : Prog) : Prog :=
  .seq body (.seq (.ins (.mov (.idx A jr) (.reg v))) (.ins (.op .add (.reg jr) (.reg jr) (.imm 1))))

/-- **The table writer.** -/
def wrLoop (A jr v cnt : ℕ) (body : Prog) : Prog :=
  .seq (.ins (.mov (.reg jr) (.imm 0))) (.rep (.reg cnt) (wrStep A jr v body))

theorem size_lt {x Z : ℕ} (h : x < 2 ^ Z) : x.size ≤ Z  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Dense.size_le_of_lt, *]

/-- **The table writer meets its specification**, with an explicit time. -/
theorem wrLoop_spec (A jr v cnt : ℕ) (body : Prog) (len Zi D cE : ℕ) (f : ℕ → ℤ) (J : St → Prop)
    (hcj : cnt ≠ jr) (hA : A < 2 ^ Zi) (hjr : jr < 2 ^ Zi) (hv : v < 2 ^ Zi) (hcnt : cnt < 2 ^ Zi)
    (hlen : len < 2 ^ Zi) (hZ : 1 ≤ Zi) (hf : ∀ k < len, (f k).natAbs < 2 ^ D)
    (hJa : ∀ s i x, J s → J (s.setArr A i x)) (hJr : ∀ s x, J s → J (s.setReg jr x))
    (hbody : ∀ k < len, Triple (fun s => J s ∧ s.reg jr = k) body
      (fun s s' => J s' ∧ s'.reg jr = k ∧ s'.reg v = f k ∧ s'.arr A = s.arr A) cE) :
    Triple (fun s => J s ∧ s.reg cnt = len ∧ ∀ i, s.arr A i = 0) (wrLoop A jr v cnt body)
      (fun _ s' => J s' ∧ ∀ i, s'.arr A i = if i < len then f i else 0)
      ((3 * Zi + 4) + len * (3 * cB Zi + cE + 10 * Zi + 2 * D + 8)) := by
  intro s ⟨hJ, hc, h0⟩
  -- the invariant with `m` iterations left
  let I : ℕ → St → Prop := fun m t => m ≤ len ∧ J t ∧ t.reg jr = ((len - m : ℕ) : ℤ) ∧
    (∀ i < len - m, t.arr A i = f i) ∧ ∀ i, len - m ≤ i → t.arr A i = 0
  have hstep : ∀ m t, I (m + 1) t → I m ((wrStep A jr v body).run t).val ∧
      ((wrStep A jr v body).run t).cost ≤ cE + (2 * cB Zi + 10 * Zi + 2 * D + 8) := by
    intro m t ⟨hm, hJt, hjt, hlt, hge⟩
    have hk : len - (m + 1) < len := by omega
    obtain ⟨⟨hJ1, hj1, hv1, ha1⟩, hc1⟩ := hbody (len - (m + 1)) hk t ⟨hJt, hjt⟩
    set t1 := (body.run t).val with ht1
    set k := len - (m + 1) with hkdef
    have hkZ : k < 2 ^ Zi := by omega
    have hk1Z : k + 1 < 2 ^ Zi := by omega
    have hfk := hf k hk
    have htoN : (t1.reg jr).toNat = k := by rw [hj1]; simp
    -- the two instructions
    set t2 := t1.setArr A k (f k) with ht2
    set t3 := t2.setReg jr ((k : ℤ) + 1) with ht3
    have hrun : ((wrStep A jr v body).run t).val = t3 := by
      show (Prog.run (.ins (.op .add (.reg jr) (.reg jr) (.imm 1)))
        (Prog.run (.ins (.mov (.idx A jr) (.reg v))) t1).val).val = t3
      show ((t1.setArr A (t1.reg jr).toNat (t1.reg v)).setReg jr
        ((t1.setArr A (t1.reg jr).toNat (t1.reg v)).reg jr + 1)) = t3
      rw [htoN, hv1]
      show t2.setReg jr (t2.reg jr + 1) = t3
      have : t2.reg jr = t1.reg jr := rfl
      rw [this, hj1]
    have hcost : ((wrStep A jr v body).run t).cost =
        (body.run t).cost + ((acc v (t1.reg v) + (acc jr (t1.reg jr) + (A.size +
          acc (t1.reg jr).toNat (t1.reg v)))) +
          (acc jr (t2.reg jr) + ((1 : ℤ).natAbs.size + 1) + cI (t2.reg jr) 1 +
            acc jr (t2.reg jr + 1))) := by
      show (body.run t).cost + ((acc v (t1.reg v) + (acc jr (t1.reg jr) + (A.size +
          acc (t1.reg jr).toNat (t1.reg v)))) +
          (acc jr ((t1.setArr A (t1.reg jr).toNat (t1.reg v)).reg jr) + ((1 : ℤ).natAbs.size + 1) +
            cI ((t1.setArr A (t1.reg jr).toNat (t1.reg v)).reg jr) 1 +
            acc jr ((t1.setArr A (t1.reg jr).toNat (t1.reg v)).reg jr + 1))) = _
      rw [htoN, hv1]
    have ht2j : t2.reg jr = (k : ℤ) := hj1
    refine ⟨?_, ?_⟩
    · rw [hrun]
      refine ⟨by omega, hJr _ _ (hJa _ _ _ hJ1), ?_, ?_, ?_⟩
      · show (Function.update t2.reg jr ((k : ℤ) + 1)) jr = _
        rw [Function.update_self]
        omega
      · intro i hi
        show (Function.update t1.arr A (Function.update (t1.arr A) k (f k))) A i = f i
        rw [Function.update_self, ha1]
        by_cases hik : i = k
        · subst hik; rw [Function.update_self]
        · rw [Function.update_of_ne hik]; exact hlt i (by omega)
      · intro i hi
        show (Function.update t1.arr A (Function.update (t1.arr A) k (f k))) A i = 0
        rw [Function.update_self, ha1, Function.update_of_ne (by omega)]
        exact hge i (by omega)
    · have e1 : acc v (t1.reg v) ≤ Zi + D + 1 := by rw [hv1]; exact acc_le hv hfk
      have e2 : acc jr (t1.reg jr) ≤ Zi + Zi + 1 := by rw [hj1]; exact acc_le hjr (by simpa using hkZ)
      have e3 : A.size ≤ Zi := size_lt hA
      have e4 : acc (t1.reg jr).toNat (t1.reg v) ≤ Zi + D + 1 := by rw [htoN, hv1]; exact acc_le hkZ hfk
      have e5 : (1 : ℤ).natAbs.size + 1 = 2 := by decide
      have e6 : cI (t2.reg jr) 1 ≤ cB Zi := by
        rw [ht2j]
        exact cI_le_cB (by simpa using hkZ)
          (by simpa using (Nat.one_lt_two_pow_iff.2 (by omega) : 1 < 2 ^ Zi))
      have e7 : acc jr (t2.reg jr) ≤ Zi + Zi + 1 := by rw [ht2j]; exact acc_le hjr (by simpa using hkZ)
      have e8 : acc jr (t2.reg jr + 1) ≤ Zi + Zi + 1 := by
        rw [ht2j, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
        exact acc_le hjr (by rw [Int.natAbs_natCast]; exact hk1Z)
      have hc0 : (body.run t).cost ≤ cE := hc1
      have := hcost
      omega
  -- the initial move and the repetition
  set s1 := s.setReg jr 0 with hs1
  have hs1c : s1.reg cnt = len := by
    show Function.update s.reg jr 0 cnt = _
    rw [Function.update_of_ne hcj, hc]
  have hI : I len s1 := by
    refine ⟨le_rfl, hJr _ _ hJ, ?_, ?_, ?_⟩
    · show Function.update s.reg jr 0 jr = _
      rw [Function.update_self]; simp
    · intro i hi; omega
    · intro i _; exact h0 i
  have hit := iter_rule (wrStep A jr v body).run (cN len 1)
    (cE + (2 * cB Zi + 10 * Zi + 2 * D + 8)) I hstep len s1 hI
  have hcnt' : (Arg.val s1 (.reg cnt)).toNat = len := by
    show (s1.reg cnt).toNat = len
    rw [hs1c]; simp
  have hrunv : ((wrLoop A jr v cnt body).run s).val =
      (iter (wrStep A jr v body).run (cN len 1) len s1).val := by
    show ((Prog.rep (.reg cnt) (wrStep A jr v body)).run s1).val = _
    rw [run_rep_val, hcnt']
  have hrunc : ((wrLoop A jr v cnt body).run s).cost =
      ((0 : ℤ).natAbs.size + 1 + acc jr 0) +
        (acc cnt (s1.reg cnt) + 1 + (iter (wrStep A jr v body).run (cN len 1) len s1).cost) := by
    show ((0 : ℤ).natAbs.size + 1 + acc jr 0) + ((Prog.rep (.reg cnt) (wrStep A jr v body)).run s1).cost = _
    rw [run_rep_cost, hcnt']
    rfl
  obtain ⟨⟨_, hJf, _, hltf, hgef⟩, hcf⟩ := hit
  refine ⟨?_, ?_⟩
  · rw [hrunv]
    refine ⟨hJf, fun i => ?_⟩
    split_ifs with hi
    · exact hltf i (by omega)
    · exact hgef i (by omega)
  · rw [hrunc, hs1c]
    have e1 : acc jr (0 : ℤ) ≤ Zi + 0 + 1 := acc_le (x := 0) (Z := 0) hjr (by norm_num)
    have e0 : (0 : ℤ).natAbs.size + 1 = 1 := by decide
    have e2 : acc cnt (len : ℤ) ≤ Zi + Zi + 1 := acc_le hcnt (by simpa using hlen)
    have e3 : cN len 1 ≤ cB Zi := cN_le_cB hlen (Nat.one_lt_two_pow_iff.2 (by omega))
    have e4 : len * (cN len 1 + (cE + (2 * cB Zi + 10 * Zi + 2 * D + 8))) ≤
        len * (3 * cB Zi + cE + 10 * Zi + 2 * D + 8) :=
      Nat.mul_le_mul le_rfl (by omega)
    generalize len * (cN len 1 + (cE + (2 * cB Zi + 10 * Zi + 2 * D + 8))) = Q at hcf e4
    generalize len * (3 * cB Zi + cE + 10 * Zi + 2 * D + 8) = R at e4 ⊢
    omega

end W1jB

end IBC

end LinearQuerySynthesis

