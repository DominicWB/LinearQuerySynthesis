import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcCmp
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcEmit
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcStep
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# A miss stores the block in the cache, then emits it

* `cp1_spec`: one cell copied;
* `hdr_spec`: the header `[1, |aw|, |gs|, k]` of the new cache;
* `cpAw_spec`, `cpG_spec`: the argument wires and the gates copied into the cache arrays;
* Component lemmas above (`cp1_spec`, `hdr_spec`, `cpAw_spec`, `cpG_spec`) are assembled downstream into
  `missP_spec` in `CampW11ae/BcCache.lean`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace BCY

open Exec Gen SLC Refined Refined.XC RandomSubcubic W11aeT

/-- The header of the new cache (part of `missP`). -/
def hdrP (b a : ℕ) : Prog :=
  .seq (mvi (b + 14) 0) (.seq (mvi (b + 15) 1) (.seq (wrA (a + 9) (b + 14) (b + 15))
    (.seq (mvi (b + 14) 1) (.seq (wrA (a + 9) (b + 14) (b + 9)) (.seq (mvi (b + 14) 2)
      (.seq (wrA (a + 9) (b + 14) (b + 10)) (.seq (mvi (b + 14) 3) (wrA (a + 9) (b + 14) b))))))))

/-- The copy of the argument wires (part of `missP`). -/
def cpAwP (b a : ℕ) : Prog :=
  .seq (mvi (b + 14) 0) (.rep (.reg (b + 9)) (.seq (cp1 b a (a + 5)) (opi .add (b + 14) (b + 14) 1)))

/-- The copy of the gates (part of `missP`). -/
def cpGP (b a : ℕ) : Prog :=
  .seq (mv (b + 14) (b + 9)) (.rep (.reg (b + 10)) (.seq (cp1 b (a + 1) (a + 6))
    (.seq (cp1 b (a + 2) (a + 7)) (.seq (cp1 b (a + 3) (a + 8)) (opi .add (b + 14) (b + 14) 1)))))

theorem missP_eq (b a : ℕ) :
    missP b a = .seq (mv (b + 13) b) (.seq (hdrP b a) (.seq (cpAwP b a) (.seq (cpGP b a) (emitL b a)))) := rfl

/-- **One cell copied**: `A'[i] := A[i]`. -/
theorem cp1_spec {Z b A A' v : ℕ} {s : St} {i : ℕ} {x : ℤ} (hbZ : b + 24 < 2 ^ Z) (hA : A < 2 ^ Z)
    (hA' : A' < 2 ^ Z) (hi : s.reg (b + 14) = (i : ℤ)) (hiZ : i < 2 ^ Z) (hx : s.arr A i = x)
    (hxZ : x.natAbs < 2 ^ Z) :
    ∃ s', Step (cp1 b A A') s s' (2 * U (Z + 1) v) ∧ s'.arr A' i = x ∧
      (∀ B j, (B ≠ A' ∨ j ≠ i) → s'.arr B j = s.arr B j) ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 15 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have hin : (s.reg (b + 14)).toNat = i := by rw [hi, Int.toNat_natCast]
  have st1 := st_rdA (Y := Z + 1) (W' := v) (d := b + 15) (A := A) (r := b + 14) (s := s) (by omega) (by omega)
    (by omega) (by rw [hi, natAbs_nat]; omega) (by rw [hin, hx]; omega)
  set s1 := s.setReg (b + 15) (s.arr A (s.reg (b + 14)).toNat) with hs1
  have hi1 : s1.reg (b + 14) = (i : ℤ) := by rw [hs1, reg_set_ne _ _ (by omega), hi]
  have x1 : s1.reg (b + 15) = x := by rw [hs1, reg_set_self, hin, hx]
  have st2 := st_wrA (Y := Z + 1) (W' := v) (A := A') (r := b + 14) (x := b + 15) (s := s1) (by omega)
    (by omega) (by omega) (by rw [hi1, natAbs_nat]; omega) (by rw [x1]; omega)
  have hin1 : (s1.reg (b + 14)).toNat = i := by rw [hi1, Int.toNat_natCast]
  refine ⟨_, (st1.seq st2).mono (by omega), by rw [hin1, arr_setArr_self, x1], fun B j h => ?_, by simp [hs1],
    fun r hr => by rw [reg_setArr, hs1, reg_set_ne _ _ hr]⟩
  rw [hin1, arr_setArr_ne _ _ (by rcases h with h | h; exact Or.inl h; exact Or.inr h), hs1, arr_set]

/-- **The header of the new cache.** -/
theorem hdr_spec {Z b a v : ℕ} {s : St} {na ng k : ℕ} (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z)
    (hna : s.reg (b + 9) = na) (hng : s.reg (b + 10) = ng) (hk : s.reg b = k) (hnaZ : na < 2 ^ Z)
    (hngZ : ng < 2 ^ Z) (hkZ : k < 2 ^ Z) (hb4 : 4 ≤ b) :
    ∃ s', Step (hdrP b a) s s' (9 * U (Z + 1) v) ∧ s'.arr (a + 9) 0 = 1 ∧ s'.arr (a + 9) 1 = (na : ℤ) ∧
      s'.arr (a + 9) 2 = (ng : ℤ) ∧ s'.arr (a + 9) 3 = (k : ℤ) ∧
      (∀ B j, (B ≠ a + 9 ∨ 3 < j) → s'.arr B j = s.arr B j) ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 14 → r ≠ b + 15 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  -- the registers read keep their values until the end
  have l0 := st_mvi (Y := Z + 1) (W' := v) (d := b + 14) (k := 0) (s := s) (by omega) (by rw [n0]; omega)
  set s1 := s.setReg (b + 14) 0 with hs1
  have l1 := st_mvi (Y := Z + 1) (W' := v) (d := b + 15) (k := 1) (s := s1) (by omega) (by rw [n1]; omega)
  set s2 := s1.setReg (b + 15) 1 with hs2
  have r2 : ∀ r, r ≠ b + 14 → r ≠ b + 15 → s2.reg r = s.reg r := fun r a1 a2 => by
    rw [hs2, reg_set_ne _ _ a2, hs1, reg_set_ne _ _ a1]
  have i2 : s2.reg (b + 14) = 0 := by rw [hs2, reg_set_ne _ _ (by omega), hs1, reg_set_self]
  have l2 := st_wrA (Y := Z + 1) (W' := v) (A := a + 9) (r := b + 14) (x := b + 15) (s := s2) (by omega)
    (by omega) (by omega) (by rw [i2, n0]; omega) (by rw [hs2, reg_set_self, n1]; omega)
  set s3 := s2.setArr (a + 9) (s2.reg (b + 14)).toNat (s2.reg (b + 15)) with hs3
  have l3 := st_mvi (Y := Z + 1) (W' := v) (d := b + 14) (k := 1) (s := s3) (by omega) (by rw [n1]; omega)
  set s4 := s3.setReg (b + 14) 1 with hs4
  have r4 : ∀ r, r ≠ b + 14 → r ≠ b + 15 → s4.reg r = s.reg r := fun r a1 a2 => by
    rw [hs4, reg_set_ne _ _ a1, hs3, reg_setArr, r2 r a1 a2]
  have l4 := st_wrA (Y := Z + 1) (W' := v) (A := a + 9) (r := b + 14) (x := b + 9) (s := s4) (by omega)
    (by omega) (by omega) (by rw [hs4, reg_set_self, n1]; omega)
    (by rw [r4 _ (by omega) (by omega), hna, natAbs_nat]; omega)
  set s5 := s4.setArr (a + 9) (s4.reg (b + 14)).toNat (s4.reg (b + 9)) with hs5
  have l5 := st_mvi (Y := Z + 1) (W' := v) (d := b + 14) (k := 2) (s := s5) (by omega) (by simp; omega)
  set s6 := s5.setReg (b + 14) 2 with hs6
  have r6 : ∀ r, r ≠ b + 14 → r ≠ b + 15 → s6.reg r = s.reg r := fun r a1 a2 => by
    rw [hs6, reg_set_ne _ _ a1, hs5, reg_setArr, r4 r a1 a2]
  have l6 := st_wrA (Y := Z + 1) (W' := v) (A := a + 9) (r := b + 14) (x := b + 10) (s := s6) (by omega)
    (by omega) (by omega) (by rw [hs6, reg_set_self]; simp; omega)
    (by rw [r6 _ (by omega) (by omega), hng, natAbs_nat]; omega)
  set s7 := s6.setArr (a + 9) (s6.reg (b + 14)).toNat (s6.reg (b + 10)) with hs7
  have l7 := st_mvi (Y := Z + 1) (W' := v) (d := b + 14) (k := 3) (s := s7) (by omega) (by simp; omega)
  set s8 := s7.setReg (b + 14) 3 with hs8
  have r8 : ∀ r, r ≠ b + 14 → r ≠ b + 15 → s8.reg r = s.reg r := fun r a1 a2 => by
    rw [hs8, reg_set_ne _ _ a1, hs7, reg_setArr, r6 r a1 a2]
  have l8 := st_wrA (Y := Z + 1) (W' := v) (A := a + 9) (r := b + 14) (x := b) (s := s8) (by omega)
    (by omega) (by omega) (by rw [hs8, reg_set_self]; simp; omega)
    (by rw [r8 _ (by omega) (by omega), hk, natAbs_nat]; omega)
  have st := l0.seq (l1.seq (l2.seq (l3.seq (l4.seq (l5.seq (l6.seq (l7.seq l8)))))))
  have t2 : (s2.reg (b + 14)).toNat = 0 := by rw [i2]; rfl
  have t4 : (s4.reg (b + 14)).toNat = 1 := by rw [hs4, reg_set_self]; rfl
  have t6 : (s6.reg (b + 14)).toNat = 2 := by rw [hs6, reg_set_self]; rfl
  have t8 : (s8.reg (b + 14)).toNat = 3 := by rw [hs8, reg_set_self]; rfl
  have v2 : s2.reg (b + 15) = 1 := by rw [hs2, reg_set_self]
  refine ⟨_, st.mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t8, arr_setArr_ne _ _ (Or.inr (by omega)), hs8, arr_set, hs7, t6, arr_setArr_ne _ _ (Or.inr (by omega)),
      hs6, arr_set, hs5, t4, arr_setArr_ne _ _ (Or.inr (by omega)), hs4, arr_set, hs3, t2, arr_setArr_self, v2]
  · rw [t8, arr_setArr_ne _ _ (Or.inr (by omega)), hs8, arr_set, hs7, t6, arr_setArr_ne _ _ (Or.inr (by omega)),
      hs6, arr_set, hs5, t4, arr_setArr_self, r4 _ (by omega) (by omega), hna]
  · rw [t8, arr_setArr_ne _ _ (Or.inr (by omega)), hs8, arr_set, hs7, t6, arr_setArr_self,
      r6 _ (by omega) (by omega), hng]
  · rw [t8, arr_setArr_self, r8 _ (by omega) (by omega), hk]
  · intro B j h
    have h' : ∀ q : ℕ, q ≤ 3 → (B ≠ a + 9 ∨ j ≠ q) := fun q hq => by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    rw [t8, arr_setArr_ne _ _ (h' 3 le_rfl), hs8, arr_set, hs7, t6, arr_setArr_ne _ _ (h' 2 (by omega)),
      hs6, arr_set, hs5, t4, arr_setArr_ne _ _ (h' 1 (by omega)), hs4, arr_set, hs3, t2,
      arr_setArr_ne _ _ (h' 0 (by omega)), hs2, arr_set, hs1, arr_set]
  · simp [hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
  · intro r a1 a2
    rw [reg_setArr, r8 r a1 a2]

/-- **The argument wires copied** into the cache array `a + 5`. -/
theorem cpAw_spec {Z b a v : ℕ} {s : St} {aw : List ℕ} (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z)
    (hna : s.reg (b + 9) = aw.length) (hnaZ : aw.length < 2 ^ Z) (haw : LSt s a 0 aw)
    (hawZ : ∀ y ∈ aw, y < 2 ^ Z) :
    ∃ s', Step (cpAwP b a) s s' (4 * (aw.length + 1) * U (Z + 1) v) ∧ LSt s' (a + 5) 0 aw ∧
      (∀ A, A ≠ a + 5 → s'.arr A = s.arr A) ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 14 → r ≠ b + 15 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have hU := two_le_U (Z + 1) v
  have st1 := st_mvi (Y := Z + 1) (W' := v) (d := b + 14) (k := 0) (s := s) (by omega) (by rw [n0]; omega)
  set s1 := s.setReg (b + 14) 0 with hs1
  let I : ℕ → St → Prop := fun j t =>
    t.reg (b + 14) = (j : ℤ) ∧ (∀ i (hi : i < j) (h' : i < aw.length), t.arr (a + 5) i = (aw[i] : ℤ)) ∧
      (∀ A, A ≠ a + 5 → t.arr A = s.arr A) ∧ t.out = s.out ∧ ∀ r, r ≠ b + 14 → r ≠ b + 15 → t.reg r = s.reg r
  have h0 : I 0 s1 := ⟨by rw [hs1, reg_set_self]; rfl, fun i hi => absurd hi (by omega), fun A _ => by simp [hs1],
    by simp [hs1], fun r a1 _ => reg_set_ne _ _ a1⟩
  have hstep : ∀ j t, j < aw.length → I j t →
      I (j + 1) ((Prog.seq (cp1 b a (a + 5)) (opi .add (b + 14) (b + 14) 1)).run t).val ∧
        ((Prog.seq (cp1 b a (a + 5)) (opi .add (b + 14) (b + 14) 1)).run t).cost ≤ 3 * U (Z + 1) v := by
    intro j t hj ⟨i1, i2, i3, i4, i5⟩
    have cell : t.arr a j = (aw[j] : ℤ) := by rw [i3 a (by omega)]; have := haw j hj; simpa using this
    have hwj : aw[j] < 2 ^ Z := hawZ _ (List.getElem_mem _)
    obtain ⟨t1, st, c1, c2, o1, f1⟩ := cp1_spec (Z := Z) (b := b) (A := a) (A' := a + 5) (v := v) (s := t) (i := j)
      (x := (aw[j] : ℤ)) hbZ (by omega) (by omega) i1 (by omega) cell (by rw [natAbs_nat]; exact hwj)
    have r14 : t1.reg (b + 14) = (j : ℤ) := by rw [f1 _ (by omega), i1]
    have st2 := st_opi (Y := Z + 1) (W' := v) .add (d := b + 14) (x := b + 14) (k := 1) (s := t1) (by omega)
      (by omega) (by rw [r14, natAbs_nat]; omega) (by rw [n1]; omega) (by rw [r14]; simp only [Op.app]; omega)
    obtain ⟨e1, c3⟩ := st.seq st2
    rw [e1]
    refine ⟨⟨?_, fun i hi h' => ?_, fun A hA => ?_, ?_, fun r a1 a2 => ?_⟩, by omega⟩
    · rw [reg_set_self, r14]; simp only [Op.app]; push_cast; ring
    · rw [arr_set]
      rcases Nat.lt_or_ge i j with h | h
      · rw [c2 _ _ (Or.inr (by omega)), i2 i h h']
      · have : i = j := by omega
        subst this; exact c1
    · rw [arr_set]; funext q; rw [c2 _ _ (Or.inl hA), i3 A hA]
    · rw [out_set, o1, i4]
    · rw [reg_set_ne _ _ a1, f1 r a2, i5 r a1 a2]
  have hn1 : s1.reg (b + 9) = aw.length := by rw [hs1, reg_set_ne _ _ (by omega), hna]
  obtain ⟨r1, c1⟩ := rep_inv (Y := Z + 1) (r := b + 9) (m := aw.length) (T := 3 * U (Z + 1) v)
    (p := .seq (cp1 b a (a + 5)) (opi .add (b + 14) (b + 14) 1)) (s := s1) I (by omega) (by omega) hn1 (by omega)
    h0 hstep
  obtain ⟨_, j2, j3, j4, j5⟩ := r1
  have hcB : cB (Z + 1) ≤ U (Z + 1) v := by simp only [U]; omega
  refine ⟨_, (st1.seq ⟨rfl, c1⟩).mono ?_, fun i hi => by rw [Nat.zero_add]; exact j2 i hi hi, j3, j4, j5⟩
  have : aw.length * (cB (Z + 1) + 3 * U (Z + 1) v) ≤ aw.length * (4 * U (Z + 1) v) :=
    Nat.mul_le_mul_left _ (by omega)
  have e2 : 4 * (aw.length + 1) * U (Z + 1) v = aw.length * (4 * U (Z + 1) v) + 4 * U (Z + 1) v := by ring
  omega

/-- **The gates copied** into the cache arrays `a + 6, a + 7, a + 8` (cells `n0 + j`). -/
theorem cpG_spec {Z b a v : ℕ} {s : St} {n0 : ℕ} {gs : List Gt} (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z)
    (hn0 : s.reg (b + 9) = n0) (hng : s.reg (b + 10) = gs.length) (hnZ : n0 + gs.length < 2 ^ Z)
    (hg : GSt s (a + 1) n0 gs) (hrd : ∀ g ∈ gs, g.Reads (n0 + gs.length)) :
    ∃ s', Step (cpGP b a) s s' (8 * (gs.length + 1) * U (Z + 1) v) ∧ GSt s' (a + 6) n0 gs ∧
      (∀ A, A ≠ a + 6 → A ≠ a + 7 → A ≠ a + 8 → s'.arr A = s.arr A) ∧ s'.out = s.out ∧
      ∀ r, r ≠ b + 14 → r ≠ b + 15 → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hZ1 := Z_pos hbZ
  have hU := two_le_U (Z + 1) v
  have h8 : (8 : ℕ) ≤ 2 ^ Z := by omega
  have st1 := st_mv (Y := Z + 1) (W' := v) (d := b + 14) (x := b + 9) (s := s) (by omega) (by omega)
    (by rw [hn0, natAbs_nat]; omega)
  set s1 := s.setReg (b + 14) (s.reg (b + 9)) with hs1
  let I : ℕ → St → Prop := fun j t =>
    t.reg (b + 14) = ((n0 + j : ℕ) : ℤ) ∧
      (∀ i (hi : i < j) (h' : i < gs.length), t.arr (a + 6) (n0 + i) = (fT gs[i] : ℤ) ∧
        t.arr (a + 7) (n0 + i) = (fX gs[i] : ℤ) ∧ t.arr (a + 8) (n0 + i) = (fY gs[i] : ℤ)) ∧
      (∀ A, A ≠ a + 6 → A ≠ a + 7 → A ≠ a + 8 → t.arr A = s.arr A) ∧ t.out = s.out ∧
      ∀ r, r ≠ b + 14 → r ≠ b + 15 → t.reg r = s.reg r
  have h0 : I 0 s1 := ⟨by rw [hs1, reg_set_self, hn0]; rfl, fun i hi => absurd hi (by omega),
    fun A _ _ _ => by simp [hs1], by simp [hs1], fun r a1 _ => reg_set_ne _ _ a1⟩
  have hstep : ∀ j t, j < gs.length → I j t →
      I (j + 1) ((Prog.seq (cp1 b (a + 1) (a + 6)) (.seq (cp1 b (a + 2) (a + 7)) (.seq (cp1 b (a + 3) (a + 8))
        (opi .add (b + 14) (b + 14) 1)))).run t).val ∧
        ((Prog.seq (cp1 b (a + 1) (a + 6)) (.seq (cp1 b (a + 2) (a + 7)) (.seq (cp1 b (a + 3) (a + 8))
          (opi .add (b + 14) (b + 14) 1)))).run t).cost ≤ 7 * U (Z + 1) v := by
    intro j t hj ⟨i1, i2, i3, i4, i5⟩
    obtain ⟨u1, u2, u3⟩ := hg j hj
    have hpos : 0 < n0 + gs.length := by omega
    have z2 := fX_le_of_reads (hrd _ (List.getElem_mem hj)) hpos
    have z3 := fY_le_of_reads (hrd _ (List.getElem_mem hj)) hpos
    have z1 := fT_le gs[j]
    have q1 : a + 1 + 1 = a + 2 := by omega
    have q2 : a + 1 + 2 = a + 3 := by omega
    rw [q1] at u2; rw [q2] at u3
    obtain ⟨t1, sa, c1, d1, o1, f1⟩ := cp1_spec (Z := Z) (b := b) (A := a + 1) (A' := a + 6) (v := v) (s := t)
      (i := n0 + j) (x := (fT gs[j] : ℤ)) hbZ (by omega) (by omega) i1 (by omega)
      (by rw [i3 _ (by omega) (by omega) (by omega), u1]) (by rw [natAbs_nat]; omega)
    have j1 : t1.reg (b + 14) = ((n0 + j : ℕ) : ℤ) := by rw [f1 _ (by omega), i1]
    obtain ⟨t2, sb, c2, d2, o2, f2⟩ := cp1_spec (Z := Z) (b := b) (A := a + 2) (A' := a + 7) (v := v) (s := t1)
      (i := n0 + j) (x := (fX gs[j] : ℤ)) hbZ (by omega) (by omega) j1 (by omega)
      (by rw [d1 _ _ (Or.inl (by omega)), i3 _ (by omega) (by omega) (by omega), u2]) (by rw [natAbs_nat]; omega)
    have j2 : t2.reg (b + 14) = ((n0 + j : ℕ) : ℤ) := by rw [f2 _ (by omega), j1]
    obtain ⟨t3, sc, c3, d3, o3, f3⟩ := cp1_spec (Z := Z) (b := b) (A := a + 3) (A' := a + 8) (v := v) (s := t2)
      (i := n0 + j) (x := (fY gs[j] : ℤ)) hbZ (by omega) (by omega) j2 (by omega)
      (by rw [d2 _ _ (Or.inl (by omega)), d1 _ _ (Or.inl (by omega)), i3 _ (by omega) (by omega) (by omega), u3])
      (by rw [natAbs_nat]; omega)
    have r14 : t3.reg (b + 14) = ((n0 + j : ℕ) : ℤ) := by rw [f3 _ (by omega), j2]
    have st2 := st_opi (Y := Z + 1) (W' := v) .add (d := b + 14) (x := b + 14) (k := 1) (s := t3) (by omega)
      (by omega) (by rw [r14, natAbs_nat]; omega) (by rw [n1]; omega) (by rw [r14]; simp only [Op.app]; omega)
    obtain ⟨e1, c4⟩ := sa.seq (sb.seq (sc.seq st2))
    rw [e1]
    refine ⟨⟨?_, fun i hi h' => ?_, fun A hA hB hC => ?_, ?_, fun r a1 a2 => ?_⟩, by omega⟩
    · rw [reg_set_self, r14]; simp only [Op.app]; push_cast; ring
    · simp only [arr_set]
      rcases Nat.lt_or_ge i j with h | h
      · obtain ⟨w1, w2, w3⟩ := i2 i h h'
        refine ⟨?_, ?_, ?_⟩
        · rw [d3 _ _ (Or.inl (by omega)), d2 _ _ (Or.inl (by omega)), d1 _ _ (Or.inr (by omega)), w1]
        · rw [d3 _ _ (Or.inl (by omega)), d2 _ _ (Or.inr (by omega)), d1 _ _ (Or.inl (by omega)), w2]
        · rw [d3 _ _ (Or.inr (by omega)), d2 _ _ (Or.inl (by omega)), d1 _ _ (Or.inl (by omega)), w3]
      · have : i = j := by omega
        subst this
        refine ⟨?_, ?_, c3⟩
        · rw [d3 _ _ (Or.inl (by omega)), d2 _ _ (Or.inl (by omega)), c1]
        · rw [d3 _ _ (Or.inl (by omega)), c2]
    · simp only [arr_set]; funext q
      rw [d3 _ _ (Or.inl hC), d2 _ _ (Or.inl hB), d1 _ _ (Or.inl hA), i3 A hA hB hC]
    · rw [out_set, o3, o2, o1, i4]
    · rw [reg_set_ne _ _ a1, f3 r a2, f2 r a2, f1 r a2, i5 r a1 a2]
  have hn1 : s1.reg (b + 10) = gs.length := by rw [hs1, reg_set_ne _ _ (by omega), hng]
  obtain ⟨r1, c1⟩ := rep_inv (Y := Z + 1) (r := b + 10) (m := gs.length) (T := 7 * U (Z + 1) v)
    (p := .seq (cp1 b (a + 1) (a + 6)) (.seq (cp1 b (a + 2) (a + 7)) (.seq (cp1 b (a + 3) (a + 8))
      (opi .add (b + 14) (b + 14) 1)))) (s := s1) I (by omega) (by omega) hn1 (by omega) h0 hstep
  obtain ⟨_, j2, j3, j4, j5⟩ := r1
  have hcB : cB (Z + 1) ≤ U (Z + 1) v := by simp only [U]; omega
  refine ⟨_, (st1.seq ⟨rfl, c1⟩).mono ?_, fun i hi => ?_, j3, j4, j5⟩
  · have : gs.length * (cB (Z + 1) + 7 * U (Z + 1) v) ≤ gs.length * (8 * U (Z + 1) v) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : 8 * (gs.length + 1) * U (Z + 1) v = gs.length * (8 * U (Z + 1) v) + 8 * U (Z + 1) v := by ring
    omega
  · obtain ⟨w1, w2, w3⟩ := j2 i hi hi
    exact ⟨w1, by rw [show a + 6 + 1 = a + 7 by omega]; exact w2, by rw [show a + 6 + 2 = a + 8 by omega]; exact w3⟩

end BCY

end D11G

end IBC

end LinearQuerySynthesis
