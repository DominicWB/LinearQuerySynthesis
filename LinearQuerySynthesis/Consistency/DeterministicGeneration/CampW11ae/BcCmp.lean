import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcEmit
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcStep
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# The block compared with the cache

* `cmp1_spec`: one cell compared, the flag `h:= h · [A[i] = A'[i]]`;
* `awCmp_spec`, `gCmp_spec`: the argument wires and the gates (their three fields) compared cell by cell;
* `all_aw`, `all_gs`: the cell comparisons decide the equality of the lists (`fields` is injective);
* Component lemmas above (`cmp1_spec`, `awCmp_spec`, `gCmp_spec`, `all_aw`, `all_gs`) are assembled
  downstream into `cmpP_spec` in `CampW11ae/BcCache.lean`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace BCY

open Exec Gen SLC Refined Refined.XC RandomSubcubic W11aeT

/-- A flag. -/
def bv (p : Bool) : ℤ := if p then 1 else 0

theorem bv_natAbs (p : Bool) : (bv p).natAbs ≤ 1 := by cases p <;> simp [bv]

theorem eq_bv (x y : ℤ) : Op.app .eq x y = bv (decide (x = y)) := by
  simp only [Op.app, bv]; by_cases h : x = y <;> simp [h]

theorem mul_bv (p q : Bool) : Op.app .mul (bv p) (bv q) = bv (p && q) := by
  cases p <;> cases q <;> simp [Op.app, bv]

theorem all_range_succ (f : ℕ → Bool) (n : ℕ) :
    (List.range (n + 1)).all f = ((List.range n).all f && f n) := by
  rw [List.range_succ, List.all_append]; simp

/-- **One cell compared.** -/
theorem cmp1_spec {Z b A A' v : ℕ} {s : St} {i : ℕ} {x y : ℤ} {p : Bool} (hbZ : b + 24 < 2 ^ Z)
    (hA : A < 2 ^ Z) (hA' : A' < 2 ^ Z) (hi : s.reg (b + 14) = (i : ℤ)) (hiZ : i < 2 ^ Z)
    (hx : s.arr A i = x) (hy : s.arr A' i = y) (hxZ : x.natAbs < 2 ^ Z) (hyZ : y.natAbs < 2 ^ Z)
    (hp : s.reg (b + 12) = bv p) :
    ∃ s', Step (cmp1 b A A') s s' (4 * U (Z + 1) v) ∧ s'.reg (b + 12) = bv (p && decide (x = y)) ∧
      s'.arr = s.arr ∧ s'.out = s.out ∧ ∀ r, r ≠ b + 12 → r ≠ b + 15 → r ≠ b + 16 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have hin : (s.reg (b + 14)).toNat = i := by rw [hi, Int.toNat_natCast]
  have st1 := st_rdA (Y := Z + 1) (W' := v) (d := b + 15) (A := A) (r := b + 14) (s := s) (by omega) (by omega)
    (by omega) (by rw [hi, natAbs_nat]; omega) (by rw [hin, hx]; omega)
  set s1 := s.setReg (b + 15) (s.arr A (s.reg (b + 14)).toNat) with hs1
  have hi1 : s1.reg (b + 14) = (i : ℤ) := by rw [hs1, reg_set_ne _ _ (by omega), hi]
  have hin1 : (s1.reg (b + 14)).toNat = i := by rw [hi1, Int.toNat_natCast]
  have st2 := st_rdA (Y := Z + 1) (W' := v) (d := b + 16) (A := A') (r := b + 14) (s := s1) (by omega) (by omega)
    (by omega) (by rw [hi1, natAbs_nat]; omega) (by rw [hin1, hs1, arr_set, hy]; omega)
  set s2 := s1.setReg (b + 16) (s1.arr A' (s1.reg (b + 14)).toNat) with hs2
  have x2 : s2.reg (b + 15) = x := by rw [hs2, reg_set_ne _ _ (by omega), hs1, reg_set_self, hin, hx]
  have y2 : s2.reg (b + 16) = y := by rw [hs2, reg_set_self, hin1, hs1, arr_set, hy]
  have st3 := st_opr (Y := Z + 1) (W' := v) .eq (d := b + 16) (x := b + 15) (y := b + 16) (s := s2) (by omega)
    (by omega) (by omega) (by rw [x2]; omega) (by rw [y2]; omega)
    (by have := eq_natAbs_le (s2.reg (b + 15)) (s2.reg (b + 16)); omega)
  set s3 := s2.setReg (b + 16) (Op.app .eq (s2.reg (b + 15)) (s2.reg (b + 16))) with hs3
  have p3 : s3.reg (b + 12) = bv p := by
    rw [hs3, reg_set_ne _ _ (by omega), hs2, reg_set_ne _ _ (by omega), hs1, reg_set_ne _ _ (by omega), hp]
  have e3 : s3.reg (b + 16) = bv (decide (x = y)) := by rw [hs3, reg_set_self, x2, y2, eq_bv]
  have st4 := st_opr (Y := Z + 1) (W' := v) .mul (d := b + 12) (x := b + 12) (y := b + 16) (s := s3) (by omega)
    (by omega) (by omega) (by rw [p3]; have := bv_natAbs p; omega)
    (by rw [e3]; have := bv_natAbs (decide (x = y)); omega)
    (by rw [p3, e3, mul_bv]; have := bv_natAbs (p && decide (x = y)); omega)
  refine ⟨_, st1.seq (st2.seq (st3.seq st4)) |>.mono (by omega), by rw [reg_set_self, p3, e3, mul_bv],
    by simp [hs3, hs2, hs1], by simp [hs3, hs2, hs1], fun r a1 a2 a3 => ?_⟩
  rw [reg_set_ne _ _ a1, hs3, reg_set_ne _ _ a3, hs2, reg_set_ne _ _ a3, hs1, reg_set_ne _ _ a2]

/-- **The argument wires compared** with the cached ones (cells `0 … n - 1` of arrays `a`, `a + 5`). -/
theorem awCmp_spec {Z b a v : ℕ} {s : St} {n : ℕ} {p : Bool} (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z)
    (hn : s.reg (b + 9) = n) (hnZ : n < 2 ^ Z)
    (hcells : ∀ j < n, (s.arr a j).natAbs < 2 ^ Z ∧ (s.arr (a + 5) j).natAbs < 2 ^ Z)
    (hp : s.reg (b + 12) = bv p) :
    ∃ s', Step (awCmp b a) s s' (6 * (n + 1) * U (Z + 1) v) ∧
      s'.reg (b + 12) = bv (p && (List.range n).all fun j => decide (s.arr a j = s.arr (a + 5) j)) ∧
      s'.arr = s.arr ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 12 → r ≠ b + 14 → r ≠ b + 15 → r ≠ b + 16 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have hU := two_le_U (Z + 1) v
  have st1 := st_mvi (Y := Z + 1) (W' := v) (d := b + 14) (k := 0) (s := s) (by omega) (by rw [n0]; omega)
  set s1 := s.setReg (b + 14) 0 with hs1
  let f : ℕ → Bool := fun j => decide (s.arr a j = s.arr (a + 5) j)
  let I : ℕ → St → Prop := fun j t =>
    t.reg (b + 14) = (j : ℤ) ∧ t.reg (b + 12) = bv (p && (List.range j).all f) ∧ t.arr = s.arr ∧ t.out = s.out ∧
      ∀ r, r ≠ b + 12 → r ≠ b + 14 → r ≠ b + 15 → r ≠ b + 16 → t.reg r = s.reg r
  have h0 : I 0 s1 := ⟨by rw [hs1, reg_set_self]; rfl, by rw [hs1, reg_set_ne _ _ (by omega), hp]; simp,
    by simp [hs1], by simp [hs1], fun r a1 a2 _ _ => reg_set_ne _ _ a2⟩
  have hstep : ∀ j t, j < n → I j t →
      I (j + 1) ((Prog.seq (cmp1 b a (a + 5)) (opi .add (b + 14) (b + 14) 1)).run t).val ∧
        ((Prog.seq (cmp1 b a (a + 5)) (opi .add (b + 14) (b + 14) 1)).run t).cost ≤ 5 * U (Z + 1) v := by
    intro j t hj ⟨i1, i2, i3, i4, i5⟩
    obtain ⟨c1, c2⟩ := hcells j hj
    obtain ⟨t1, st, r1, a1, o1, f1⟩ := cmp1_spec (Z := Z) (b := b) (A := a) (A' := a + 5) (v := v) (s := t) (i := j)
      (x := s.arr a j) (y := s.arr (a + 5) j) (p := p && (List.range j).all f) hbZ (by omega) (by omega) i1
      (by omega) (by rw [i3]) (by rw [i3]) c1 c2 i2
    have r14 : t1.reg (b + 14) = (j : ℤ) := by rw [f1 _ (by omega) (by omega) (by omega), i1]
    have st2 := st_opi (Y := Z + 1) (W' := v) .add (d := b + 14) (x := b + 14) (k := 1) (s := t1) (by omega)
      (by omega) (by rw [r14, natAbs_nat]; omega) (by rw [n1]; omega) (by rw [r14]; simp only [Op.app]; omega)
    obtain ⟨e1, c3⟩ := st.seq st2
    rw [e1]
    refine ⟨⟨?_, ?_, ?_, ?_, fun r a1' a2 a3 a4 => ?_⟩, by omega⟩
    · rw [reg_set_self, r14]; simp only [Op.app]; push_cast; ring
    · rw [reg_set_ne _ _ (by omega), r1, all_range_succ, Bool.and_assoc]
    · rw [arr_set, a1, i3]
    · rw [out_set, o1, i4]
    · rw [reg_set_ne _ _ a2, f1 r a1' a3 a4, i5 r a1' a2 a3 a4]
  have hn1 : s1.reg (b + 9) = n := by rw [hs1, reg_set_ne _ _ (by omega), hn]
  obtain ⟨r1, c1⟩ := rep_inv (Y := Z + 1) (r := b + 9) (m := n) (T := 5 * U (Z + 1) v)
    (p := .seq (cmp1 b a (a + 5)) (opi .add (b + 14) (b + 14) 1)) (s := s1) I (by omega) (by omega) hn1 (by omega)
    h0 hstep
  obtain ⟨_, j2, j3, j4, j5⟩ := r1
  have hcB : cB (Z + 1) ≤ U (Z + 1) v := by simp only [U]; omega
  refine ⟨_, (st1.seq ⟨rfl, c1⟩).mono ?_, j2, j3, j4, j5⟩
  have : n * (cB (Z + 1) + 5 * U (Z + 1) v) ≤ n * (6 * U (Z + 1) v) := Nat.mul_le_mul_left _ (by omega)
  have e2 : 6 * (n + 1) * U (Z + 1) v = n * (6 * U (Z + 1) v) + 6 * U (Z + 1) v := by ring
  omega

/-- The three fields of gate cell `n0 + j` equal to the cached ones. -/
def gEqB (s : St) (a n0 j : ℕ) : Bool :=
  decide (s.arr (a + 1) (n0 + j) = s.arr (a + 6) (n0 + j)) &&
    decide (s.arr (a + 2) (n0 + j) = s.arr (a + 7) (n0 + j)) &&
    decide (s.arr (a + 3) (n0 + j) = s.arr (a + 8) (n0 + j))

/-- **The gates compared** with the cached ones (cells `n0 + j`, `j < n`, of arrays `a + 1 … a + 3` and
`a + 6 … a + 8`). -/
theorem gCmp_spec {Z b a v : ℕ} {s : St} {n0 n : ℕ} {p : Bool} (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z)
    (hn0 : s.reg (b + 9) = n0) (hn : s.reg (b + 10) = n) (hnZ : n0 + n < 2 ^ Z)
    (hcells : ∀ j < n, ∀ q < 3, (s.arr (a + 1 + q) (n0 + j)).natAbs < 2 ^ Z ∧
      (s.arr (a + 6 + q) (n0 + j)).natAbs < 2 ^ Z)
    (hp : s.reg (b + 12) = bv p) :
    ∃ s', Step (gCmp b a) s s' (14 * (n + 1) * U (Z + 1) v) ∧
      s'.reg (b + 12) = bv (p && (List.range n).all (gEqB s a n0)) ∧ s'.arr = s.arr ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 12 → r ≠ b + 14 → r ≠ b + 15 → r ≠ b + 16 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have hU := two_le_U (Z + 1) v
  have st1 := st_mv (Y := Z + 1) (W' := v) (d := b + 14) (x := b + 9) (s := s) (by omega) (by omega)
    (by rw [hn0, natAbs_nat]; omega)
  set s1 := s.setReg (b + 14) (s.reg (b + 9)) with hs1
  let I : ℕ → St → Prop := fun j t =>
    t.reg (b + 14) = ((n0 + j : ℕ) : ℤ) ∧ t.reg (b + 12) = bv (p && (List.range j).all (gEqB s a n0)) ∧
      t.arr = s.arr ∧ t.out = s.out ∧ ∀ r, r ≠ b + 12 → r ≠ b + 14 → r ≠ b + 15 → r ≠ b + 16 → t.reg r = s.reg r
  have h0 : I 0 s1 := ⟨by rw [hs1, reg_set_self, hn0]; rfl, by rw [hs1, reg_set_ne _ _ (by omega), hp]; simp,
    by simp [hs1], by simp [hs1], fun r a1 a2 _ _ => reg_set_ne _ _ a2⟩
  have hstep : ∀ j t, j < n → I j t →
      I (j + 1) ((Prog.seq (cmp1 b (a + 1) (a + 6)) (.seq (cmp1 b (a + 2) (a + 7)) (.seq (cmp1 b (a + 3) (a + 8))
        (opi .add (b + 14) (b + 14) 1)))).run t).val ∧
        ((Prog.seq (cmp1 b (a + 1) (a + 6)) (.seq (cmp1 b (a + 2) (a + 7)) (.seq (cmp1 b (a + 3) (a + 8))
          (opi .add (b + 14) (b + 14) 1)))).run t).cost ≤ 13 * U (Z + 1) v := by
    intro j t hj ⟨i1, i2, i3, i4, i5⟩
    obtain ⟨c1, d1⟩ := hcells j hj 0 (by omega)
    obtain ⟨c2, d2⟩ := hcells j hj 1 (by omega)
    obtain ⟨c3, d3⟩ := hcells j hj 2 (by omega)
    obtain ⟨t1, sa, r1, a1, o1, f1⟩ := cmp1_spec (Z := Z) (b := b) (A := a + 1) (A' := a + 6) (v := v) (s := t)
      (i := n0 + j) (x := s.arr (a + 1) (n0 + j)) (y := s.arr (a + 6) (n0 + j))
      (p := p && (List.range j).all (gEqB s a n0)) hbZ (by omega) (by omega) i1 (by omega) (by rw [i3])
      (by rw [i3]) c1 d1 i2
    have i1' : t1.reg (b + 14) = ((n0 + j : ℕ) : ℤ) := by rw [f1 _ (by omega) (by omega) (by omega), i1]
    obtain ⟨t2, sb, r2, a2, o2, f2⟩ := cmp1_spec (Z := Z) (b := b) (A := a + 2) (A' := a + 7) (v := v) (s := t1)
      (i := n0 + j) (x := s.arr (a + 2) (n0 + j)) (y := s.arr (a + 7) (n0 + j)) hbZ (by omega) (by omega) i1'
      (by omega) (by rw [a1, i3]) (by rw [a1, i3]) c2 d2 r1
    have i2' : t2.reg (b + 14) = ((n0 + j : ℕ) : ℤ) := by rw [f2 _ (by omega) (by omega) (by omega), i1']
    obtain ⟨t3, sc, r3, a3, o3, f3⟩ := cmp1_spec (Z := Z) (b := b) (A := a + 3) (A' := a + 8) (v := v) (s := t2)
      (i := n0 + j) (x := s.arr (a + 3) (n0 + j)) (y := s.arr (a + 8) (n0 + j)) hbZ (by omega) (by omega) i2'
      (by omega) (by rw [a2, a1, i3]) (by rw [a2, a1, i3]) c3 d3 r2
    have r14 : t3.reg (b + 14) = ((n0 + j : ℕ) : ℤ) := by rw [f3 _ (by omega) (by omega) (by omega), i2']
    have st2 := st_opi (Y := Z + 1) (W' := v) .add (d := b + 14) (x := b + 14) (k := 1) (s := t3) (by omega)
      (by omega) (by rw [r14, natAbs_nat]; omega) (by rw [n1]; omega) (by rw [r14]; simp only [Op.app]; omega)
    obtain ⟨e1, c4⟩ := sa.seq (sb.seq (sc.seq st2))
    rw [e1]
    refine ⟨⟨?_, ?_, ?_, ?_, fun r a1' a2' a3' a4' => ?_⟩, by omega⟩
    · rw [reg_set_self, r14]; simp only [Op.app]; push_cast; ring
    · rw [reg_set_ne _ _ (by omega), r3, all_range_succ]
      simp only [gEqB, Bool.and_assoc]
    · rw [arr_set, a3, a2, a1, i3]
    · rw [out_set, o3, o2, o1, i4]
    · rw [reg_set_ne _ _ a2', f3 r a1' a3' a4', f2 r a1' a3' a4', f1 r a1' a3' a4', i5 r a1' a2' a3' a4']
  have hn1 : s1.reg (b + 10) = n := by rw [hs1, reg_set_ne _ _ (by omega), hn]
  obtain ⟨r1, c1⟩ := rep_inv (Y := Z + 1) (r := b + 10) (m := n) (T := 13 * U (Z + 1) v)
    (p := .seq (cmp1 b (a + 1) (a + 6)) (.seq (cmp1 b (a + 2) (a + 7)) (.seq (cmp1 b (a + 3) (a + 8))
      (opi .add (b + 14) (b + 14) 1)))) (s := s1) I (by omega) (by omega) hn1 (by omega) h0 hstep
  obtain ⟨_, j2, j3, j4, j5⟩ := r1
  have hcB : cB (Z + 1) ≤ U (Z + 1) v := by simp only [U]; omega
  refine ⟨_, (st1.seq ⟨rfl, c1⟩).mono ?_, j2, j3, j4, j5⟩
  have : n * (cB (Z + 1) + 13 * U (Z + 1) v) ≤ n * (14 * U (Z + 1) v) := Nat.mul_le_mul_left _ (by omega)
  have e2 : 14 * (n + 1) * U (Z + 1) v = n * (14 * U (Z + 1) v) + 14 * U (Z + 1) v := by ring
  omega

/-- The cell comparisons of two stored lists decide their equality. -/
theorem all_aw {s : St} {a : ℕ} {aw aw' : List ℕ} (h1 : LSt s a 0 aw) (h2 : LSt s (a + 5) 0 aw')
    (hl : aw'.length = aw.length) :
    ((List.range aw.length).all fun j => decide (s.arr a j = s.arr (a + 5) j)) = decide (aw' = aw) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    apply List.ext_getElem hl
    intro j hj1 hj2
    have e := h j hj2
    have u1 := h1 j hj2
    have u2 := h2 j hj1
    rw [Nat.zero_add] at u1 u2
    rw [u1, u2] at e
    exact_mod_cast e.symm
  · intro h j hj
    subst h
    have u1 := h1 j hj
    have u2 := h2 j hj
    rw [Nat.zero_add] at u1 u2
    rw [u1, u2]

/-- The field comparisons of two stored gate lists decide their equality. -/
theorem all_gs {s : St} {a n0 : ℕ} {gs gs' : List Gt} (h1 : GSt s (a + 1) n0 gs) (h2 : GSt s (a + 6) n0 gs')
    (hl : gs'.length = gs.length) : (List.range gs.length).all (gEqB s a n0) = decide (gs' = gs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, gEqB, Bool.and_eq_true]
  constructor
  · intro h
    apply List.ext_getElem hl
    intro j hj1 hj2
    obtain ⟨⟨e1, e2⟩, e3⟩ := h j hj2
    obtain ⟨u1, u2, u3⟩ := h1 j hj2
    obtain ⟨w1, w2, w3⟩ := h2 j hj1
    have q1 : a + 1 + 1 = a + 2 := by omega
    have q2 : a + 1 + 2 = a + 3 := by omega
    have q3 : a + 6 + 1 = a + 7 := by omega
    have q4 : a + 6 + 2 = a + 8 := by omega
    rw [q1] at u2; rw [q2] at u3; rw [q3] at w2; rw [q4] at w3
    rw [u1, w1] at e1; rw [u2, w2] at e2; rw [u3, w3] at e3
    exact (fields_inj (by exact_mod_cast e1) (by exact_mod_cast e2) (by exact_mod_cast e3)).symm
  · intro h j hj
    subst h
    obtain ⟨u1, u2, u3⟩ := h1 j hj
    obtain ⟨w1, w2, w3⟩ := h2 j hj
    have q1 : a + 1 + 1 = a + 2 := by omega
    have q2 : a + 1 + 2 = a + 3 := by omega
    have q3 : a + 6 + 1 = a + 7 := by omega
    have q4 : a + 6 + 2 = a + 8 := by omega
    rw [q1] at u2; rw [q2] at u3; rw [q3] at w2; rw [q4] at w3
    exact ⟨⟨by rw [u1, w1], by rw [u2, w2]⟩, by rw [u3, w3]⟩

/-- The cells of a stored gate list are below `2^Z` when its gates read below `n < 2^Z`. -/
theorem gst_cells {s : St} {A k0 Z : ℕ} {gs : List Gt} (h : GSt s A k0 gs) (hrd : ∀ g ∈ gs, g.Reads (k0 + gs.length))
    (hZ : k0 + gs.length < 2 ^ Z) (h8 : 8 ≤ 2 ^ Z) :
    ∀ j < gs.length, ∀ q < 3, (s.arr (A + q) (k0 + j)).natAbs < 2 ^ Z := by
  intro j hj q hq
  obtain ⟨u1, u2, u3⟩ := h j hj
  have hpos : 0 < k0 + gs.length := by omega
  have r := hrd _ (List.getElem_mem hj)
  have x1 := fX_le_of_reads r hpos
  have y1 := fY_le_of_reads r hpos
  have t1 := fT_le (gs[j])
  interval_cases q
  · rw [Nat.add_zero, u1, natAbs_nat]; omega
  · rw [u2, natAbs_nat]; omega
  · rw [u3, natAbs_nat]; omega

end BCY

end D11G

end IBC

end LinearQuerySynthesis
