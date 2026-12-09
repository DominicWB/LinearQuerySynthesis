import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.NumBlk

set_option autoImplicit false

/-!
* `wrIs A i xs`: for each register `x` of `xs`, `A[i]:= x; i:= i + 1`;
* **`wrIs_spec`**: from `i = k`, cell `k + j` of array `A` receives register `xs[j]`; the other arrays and the
  tape are kept, register `i` ends at `k + |xs|`, every other register is kept; time `|xs| (7 (Zr + D + 1) + cB D)`;
* **`numW_spec`**: `numW g b` writes registers `b+21, b+19, b+20, b+17, b+1, b+22, b+11, b+10` into cells
  `0 … 7` of array `g`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gb

open Exec Gen W1jB

/-- `A[i] := x; i := i + 1`. -/
def wrI (A i x : ℕ) : List Ins := [.mov (.idx A i) (.reg x), opR .add i (.reg i) (.imm 1)]

/-- The writes of a list of registers. -/
def wrIs (A i : ℕ) : List ℕ → List Ins
  | [] => []
  | x :: xs => wrI A i x ++ wrIs A i xs

theorem movIdx_run (A i x : ℕ) (s : St) :
    (Prog.ins (.mov (.idx A i) (.reg x))).run s = ⟨s.setArr A (s.reg i).toNat (s.reg x),
      acc x (s.reg x) + (acc i (s.reg i) + (A.size + acc (s.reg i).toNat (s.reg x)))⟩  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W12m.run_movAR, *]

theorem movIdx_cost {A i x Zr D k : ℕ} {s : St} (hA : A < 2 ^ Zr) (hi : i < 2 ^ Zr) (hx : x < 2 ^ Zr)
    (hk : k < 2 ^ D) (hv : (s.reg x).natAbs < 2 ^ D) (hsi : s.reg i = k) :
    ((Prog.ins (.mov (.idx A i) (.reg x))).run s).cost ≤ 4 * (Zr + D + 1) := by
  rw [movIdx_run]
  show acc x (s.reg x) + (acc i (s.reg i) + (A.size + acc (s.reg i).toNat (s.reg x))) ≤ _
  rw [hsi]
  simp only [Int.toNat_natCast]
  have h1 : acc x (s.reg x) ≤ Zr + D + 1 := acc_le hx hv
  have h2 : acc i (k : ℤ) ≤ Zr + D + 1 := acc_le hi (by simpa using hk)
  have h3 : A.size ≤ Zr := Nat.size_le.2 hA
  have h4 : acc k (s.reg x) ≤ D + D + 1 := acc_le hk hv
  omega

theorem wrI_spec (A i x Zr D k : ℕ) (hA : A < 2 ^ Zr) (hi : i < 2 ^ Zr) (hx : x < 2 ^ Zr)
    (hk : k + 1 < 2 ^ D) (s : St) (hsi : s.reg i = k) (hv : (s.reg x).natAbs < 2 ^ D) :
    ((Prog.block (wrI A i x)).run s).val.reg = Function.update s.reg i ((k + 1 : ℕ) : ℤ) ∧
    ((Prog.block (wrI A i x)).run s).val.arr = Function.update s.arr A (Function.update (s.arr A) k (s.reg x)) ∧
    ((Prog.block (wrI A i x)).run s).val.out = s.out ∧
    ((Prog.block (wrI A i x)).run s).cost ≤ 7 * (Zr + D + 1) + cB D := by
  set s1 := s.setArr A k (s.reg x) with hs1
  have e1 : ((Prog.ins (.mov (.idx A i) (.reg x))).run s).val = s1 := by rw [movIdx_run, hsi]; simp [hs1]
  have c1 := movIdx_cost (Zr := Zr) (D := D) hA hi hx (by omega) hv hsi
  have r1 : s1.reg i = k := by rw [hs1]; exact hsi
  have hI : InsOK Zr D (opR .add i (.reg i) (.imm 1)) s1.reg := by
    simp (disch := omega) only [InsOK, AOK, aV, r1, Op.app]
    repeat' apply And.intro
    all_goals blkf
  obtain ⟨e2, c2⟩ := ins_spec _ s1 hI
  have hval : ((Prog.block (wrI A i x)).run s).val = { s1 with reg := insR (opR .add i (.reg i) (.imm 1)) s1.reg } := by
    show ((Prog.seq (.ins (opR .add i (.reg i) (.imm 1))) .skip).run
      ((Prog.ins (.mov (.idx A i) (.reg x))).run s).val).val = _
    rw [e1]; show ((Prog.ins (opR .add i (.reg i) (.imm 1))).run s1).val = _; rw [e2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hval]; show Function.update s1.reg i _ = _
    simp only [aV, r1, Op.app]; rw [hs1]; push_cast; rfl
  · rw [hval]; show s1.arr = _; rw [hs1]; rfl
  · rw [hval]; show s1.out = _; rw [hs1]; rfl
  · show ((Prog.ins (.mov (.idx A i) (.reg x))).run s).cost +
      (((Prog.ins (opR .add i (.reg i) (.imm 1))).run ((Prog.ins (.mov (.idx A i) (.reg x))).run s).val).cost + 0) ≤ _
    rw [e1]
    omega

/-- **The writes of a list of registers.** -/
theorem wrIs_spec (A i Zr D : ℕ) (hA : A < 2 ^ Zr) (hi : i < 2 ^ Zr) :
    ∀ (xs : List ℕ) (k : ℕ) (s : St), (∀ x ∈ xs, x ≠ i ∧ x < 2 ^ Zr ∧ (s.reg x).natAbs < 2 ^ D) →
      s.reg i = k → k + xs.length < 2 ^ D →
      ((Prog.block (wrIs A i xs)).run s).val.reg i = ((k + xs.length : ℕ) : ℤ) ∧
      (∀ r, r ≠ i → ((Prog.block (wrIs A i xs)).run s).val.reg r = s.reg r) ∧
      (∀ A', A' ≠ A → ((Prog.block (wrIs A i xs)).run s).val.arr A' = s.arr A') ∧
      (∀ j, ((Prog.block (wrIs A i xs)).run s).val.arr A j =
        if k ≤ j ∧ j < k + xs.length then s.reg (xs.getD (j - k) 0) else s.arr A j) ∧
      ((Prog.block (wrIs A i xs)).run s).val.out = s.out ∧
      ((Prog.block (wrIs A i xs)).run s).cost ≤ xs.length * (7 * (Zr + D + 1) + cB D)
  | [], k, s, _, hk, _ => by
    refine ⟨by show s.reg i = ((k + ([] : List ℕ).length : ℕ) : ℤ); simp [hk], fun _ _ => rfl, fun _ _ => rfl, fun j => ?_, rfl, by simp [wrIs, Prog.block]⟩
    split_ifs with h
    · simp at h; exfalso; omega
    · rfl
  | x :: xs, k, s, hx, hk, hlen => by
    obtain ⟨hxi, hxZ, hxv⟩ := hx x (by simp)
    obtain ⟨e1, a1, o1, c1⟩ := wrI_spec A i x Zr D k hA hi hxZ (by simp at hlen; omega) s hk hxv
    obtain ⟨ev, ec⟩ := block_append (wrI A i x) (wrIs A i xs) s
    set s1 := ((Prog.block (wrI A i x)).run s).val with hs1
    have r1 : ∀ r, r ≠ i → s1.reg r = s.reg r := fun r hr => by rw [e1, Function.update_of_ne hr]
    have r1i : s1.reg i = ((k + 1 : ℕ) : ℤ) := by rw [e1, Function.update_self]
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := wrIs_spec A i Zr D hA hi xs (k + 1) s1
      (fun y hy => by
        obtain ⟨h1, h2, h3⟩ := hx y (by simp [hy])
        exact ⟨h1, h2, by rw [r1 y h1]; exact h3⟩) r1i (by simp at hlen; omega)
    have hw : wrIs A i (x :: xs) = wrI A i x ++ wrIs A i xs := rfl
    rw [hw, ev]
    refine ⟨?_, fun r hr => ?_, fun A' hA' => ?_, fun j => ?_, ?_, ?_⟩
    · rw [f1]; simp only [List.length_cons]; push_cast; ring
    · rw [f2 r hr, r1 r hr]
    · rw [f3 A' hA', a1, Function.update_of_ne hA']
    · rw [f4 j, a1, Function.update_self]
      by_cases hj : j = k
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        split_ifs with h1 h2 h2
        · have hidx : j - (k + 1) < xs.length := by omega
          have hmem : xs.getD (j - (k + 1)) 0 ∈ xs := by
            rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem _
          rw [r1 _ (hx _ (List.mem_cons_of_mem _ hmem)).1]
          have e : j - k = (j - (k + 1)) + 1 := by omega
          rw [e, List.getD_cons_succ]
        · exfalso; simp only [List.length_cons] at h2; omega
        · exfalso; simp only [List.length_cons] at h2; omega
        · rfl
    · rw [f5, o1]
    · rw [ec]
      simp only [List.length_cons]
      rw [Nat.add_one_mul]
      omega

/-- The source registers of the eight numbers (`prmAdW` order). -/
def numRegs (b : ℕ) : List ℕ := [b + 21, b + 19, b + 20, b + 17, b + 1, b + 22, b + 11, b + 10]

theorem numW_eq (g b : ℕ) : numW g b = Prog.block ([.mov (.reg (b + 43)) (.imm 0)] ++
    (wrIs g (b + 43) [b + 21, b + 19, b + 20, b + 17, b + 1, b + 22, b + 11] ++
      [.mov (.idx g (b + 43)) (.reg (b + 10))])) := rfl

/-- **The eight numbers into array `g`.** -/
theorem numW_spec (g b Zr D : ℕ) (hb : b + 64 ≤ 2 ^ Zr) (hg : g < 2 ^ Zr) (hD : 8 < 2 ^ D) (s : St)
    (hv : ∀ x ∈ numRegs b, (s.reg x).natAbs < 2 ^ D) :
    (∀ j, ((numW g b).run s).val.arr g j = if j < 8 then s.reg ((numRegs b).getD j 0) else s.arr g j) ∧
    (∀ A, A ≠ g → ((numW g b).run s).val.arr A = s.arr A) ∧
    (∀ r, r ≠ b + 43 → ((numW g b).run s).val.reg r = s.reg r) ∧
    ((numW g b).run s).val.out = s.out ∧
    ((numW g b).run s).cost ≤ 9 * (7 * (Zr + D + 1) + cB D) := by
  obtain ⟨s1, hs1⟩ : ∃ x : St, x = s.setReg (b + 43) 0 := ⟨_, rfl⟩
  have e0 : ((Prog.block [.mov (.reg (b + 43)) (.imm 0)]).run s).val = s1 := by rw [hs1]; rfl
  have c0 : ((Prog.block [.mov (.reg (b + 43)) (.imm 0)]).run s).cost ≤ Zr + 2 := by
    show (0 : ℤ).natAbs.size + 1 + acc (b + 43) 0 + 0 ≤ _
    have : acc (b + 43) (0 : ℤ) ≤ Zr + 0 + 1 := acc_le (x := 0) (Z := 0) (by omega) (by simp)
    have : (0 : ℤ).natAbs.size + 1 = 1 := by decide
    omega
  have r1 : ∀ r, r ≠ b + 43 → s1.reg r = s.reg r := fun r hr => by
    rw [hs1]; show Function.update s.reg (b + 43) 0 r = _; rw [Function.update_of_ne hr]
  have r1i : s1.reg (b + 43) = ((0 : ℕ) : ℤ) := by
    rw [hs1]; show Function.update s.reg (b + 43) 0 (b + 43) = _; simp
  have hvx : ∀ x ∈ numRegs b, x ≠ b + 43 ∧ x < 2 ^ Zr ∧ (s1.reg x).natAbs < 2 ^ D := by
    intro x hx
    have hx' := hx
    simp only [numRegs, List.mem_cons, List.not_mem_nil, or_false] at hx'
    have hne : x ≠ b + 43 := by omega
    exact ⟨hne, by omega, by rw [r1 x hne]; exact hv x hx⟩
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := wrIs_spec g (b + 43) Zr D hg (by omega)
    [b + 21, b + 19, b + 20, b + 17, b + 1, b + 22, b + 11] 0 s1
    (fun x hx => hvx x (by simp only [numRegs, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega)) r1i (by simp; omega)
  obtain ⟨s2, hs2⟩ : ∃ x : St, x = ((Prog.block (wrIs g (b + 43)
    [b + 21, b + 19, b + 20, b + 17, b + 1, b + 22, b + 11])).run s1).val := ⟨_, rfl⟩
  rw [← hs2] at w1 w2 w3 w4 w5
  have v10 : (s2.reg (b + 10)).natAbs < 2 ^ D := by
    rw [w2 _ (by omega), r1 _ (by omega)]; exact hv _ (by simp [numRegs])
  have c3 := movIdx_cost (A := g) (i := b + 43) (x := b + 10) (Zr := Zr) (D := D) (k := 7) hg (by omega) (by omega)
    (by omega) v10 (by rw [w1]; rfl)
  obtain ⟨ea, ca⟩ := block_append [.mov (.reg (b + 43)) (.imm 0)]
    (wrIs g (b + 43) [b + 21, b + 19, b + 20, b + 17, b + 1, b + 22, b + 11] ++
      [.mov (.idx g (b + 43)) (.reg (b + 10))]) s
  rw [e0] at ea ca
  obtain ⟨eb, cb⟩ := block_append (wrIs g (b + 43) [b + 21, b + 19, b + 20, b + 17, b + 1, b + 22, b + 11])
    [.mov (.idx g (b + 43)) (.reg (b + 10))] s1
  rw [← hs2] at eb cb
  have hval : ((numW g b).run s).val = s2.setArr g 7 (s2.reg (b + 10)) := by
    rw [numW_eq, ea, eb]
    show ((Prog.ins (.mov (.idx g (b + 43)) (.reg (b + 10)))).run s2).val = _
    rw [movIdx_run, w1]; rfl
  rw [hval]
  refine ⟨fun j => ?_, fun A hA => ?_, fun r hr => ?_, ?_, ?_⟩
  · show Function.update s2.arr g (Function.update (s2.arr g) 7 (s2.reg (b + 10))) g j = _
    rw [Function.update_self]
    by_cases hj : j = 7
    · subst hj; rw [Function.update_self, w2 _ (by omega), r1 _ (by omega)]; simp [numRegs]
    · rw [Function.update_of_ne hj, w4 j]
      have hl : [b + 21, b + 19, b + 20, b + 17, b + 1, b + 22, b + 11].length = 7 := rfl
      rw [hl]
      split_ifs with h1 h2 h2
      · rw [Nat.sub_zero]
        have hj7 : j < 7 := by omega
        have hmem : [b + 21, b + 19, b + 20, b + 17, b + 1, b + 22, b + 11].getD j 0 ≠ b + 43 := by
          interval_cases j <;> simp
        rw [r1 _ hmem]
        interval_cases j <;> rfl
      · exfalso; omega
      · exfalso; omega
      · rw [hs1]; rfl
  · show Function.update s2.arr g _ A = _
    rw [Function.update_of_ne hA, w3 A hA, hs1]; rfl
  · show s2.reg r = _
    rw [w2 r hr, r1 r hr]
  · show s2.out = _; rw [w5, hs1]; rfl
  · rw [numW_eq, ca, cb]
    have w6' : ((Prog.block (wrIs g (b + 43) [b + 21, b + 19, b + 20, b + 17, b + 1, b + 22, b + 11])).run s1).cost ≤
        7 * (7 * (Zr + D + 1) + cB D) := by simpa using w6
    show _ + (_ + (((Prog.ins (.mov (.idx g (b + 43)) (.reg (b + 10)))).run s2).cost + 0)) ≤ _
    omega

end W1gb

end IBC

end LinearQuerySynthesis

