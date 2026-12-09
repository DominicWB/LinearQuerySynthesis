import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcStep
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# The relocated emission and the padded output row of a block

* **`emitL_spec`**: the gates of the store, every one relocated by the block (`relocS (aw.getD · z) |aw| base`)
  and by the stage: the tape `tapeOf e v kr B tab (gs.map (Gt.reloc σ))` (`bcAt`'s gates), the counter `b`
  advanced by `|gs|`, the arrays kept, within `32 (|gs| + 1) U (Z + 1) v`;
* **`rowP_spec`**: the output word `os.map σ ++ replicate (W - |os|) z0` (`bcAt`'s word at the base in
  `b + 13`) written at row `m` of the word table, nothing else of array `1` changed, within
  `11 (W + 1) U (Z + 1) v`;
  (`rowP_spec` also preserves every row of array `1` outside row `m`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace BCY

open Exec Gen SLC Refined Refined.XC RandomSubcubic W11aeT

theorem Z_pos {Z n : ℕ} (h : n + 24 < 2 ^ Z) : 1 ≤ Z := by
  rcases Nat.eq_zero_or_pos Z with hz | hz
  · subst hz; simp at h
  · exact hz

theorem getD_eq_get {l : List ℕ} {i : ℕ} (z : ℕ) (h : i < l.length) : l.getD i z = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- **The emission of the stored gates.** -/
theorem emitL_spec {Z b a : ℕ} {v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St} {na base k : ℕ}
    {aw : List ℕ} {gs : List Gt} (z : ℕ)
    (hc : ECtx Z s v kr B tab e) (hb4 : 4 ≤ b) (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z)
    (hg : GSt s (a + 1) na gs) (hrd : ∀ g ∈ gs, g.Reads (na + gs.length)) (hngZ : na + gs.length < 2 ^ Z)
    (hbsZ : base + gs.length < 2 ^ Z) (hna : s.reg (b + 9) = na) (hng : s.reg (b + 10) = gs.length)
    (hbase : s.reg (b + 13) = base) (haw : LSt s a 0 aw) (hlen : aw.length = na)
    (hawZ : ∀ y ∈ aw, y < 2 ^ Z) (hk : s.reg b = k) (hkZ : k + gs.length < 2 ^ Z) :
    ∃ s', Step (emitL b a) s s' (32 * (gs.length + 1) * U (Z + 1) v) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (gs.map (Gt.reloc (relocS (fun i => aw.getD i z) na base))) ∧
      s'.arr = s.arr ∧ s'.reg b = ((k + gs.length : ℕ) : ℤ) ∧
      ∀ r, r ≠ b → (r < b + 14 ∨ b + 23 ≤ r) → s'.reg r = s.reg r := by
  obtain ⟨h0, h1, h2, h3, htab, hv, hkr, hB⟩ := hc
  have hP := W11aeT.pow_succ' Z
  have hU := two_le_U (Z + 1) v
  have hZ1 := Z_pos hbZ
  set σ := relocS (fun i => aw.getD i z) na base with hσ
  have st1 := st_mv (Y := Z + 1) (W' := v) (d := b + 14) (x := b + 9) (s := s) (by omega) (by omega)
    (by rw [hna]; simp; omega)
  set s1 := s.setReg (b + 14) (s.reg (b + 9)) with hs1
  have q1 : ∀ r, r ≠ b + 14 → s1.reg r = s.reg r := fun r hr => reg_set_ne _ _ hr
  let I : ℕ → St → Prop := fun j t =>
    t.reg (b + 14) = ((na + j : ℕ) : ℤ) ∧ t.reg b = ((k + j : ℕ) : ℤ) ∧
      t.out = s.out ++ tapeOf e v kr B tab ((gs.take j).map (Gt.reloc σ)) ∧ t.arr = s.arr ∧
      ∀ r, r ≠ b → (r < b + 14 ∨ b + 23 ≤ r) → t.reg r = s.reg r
  have h0I : I 0 s1 := by
    refine ⟨by rw [hs1, reg_set_self, hna]; simp, by rw [q1 b (by omega), hk]; simp, ?_, by simp [hs1],
      fun r a1 a2 => q1 r (by omega)⟩
    simp [hs1, tapeOf_nil]
  have hstep : ∀ j t, j < gs.length → I j t →
      I (j + 1) ((Prog.seq (gateE b a) (opi .add (b + 14) (b + 14) 1)).run t).val ∧
        ((Prog.seq (gateE b a) (opi .add (b + 14) (b + 14) 1)).run t).cost ≤ 31 * U (Z + 1) v := by
    intro j t hj ⟨i1, i2, i3, i4, i5⟩
    have hct : ECtx Z t v kr B tab e := ⟨by rw [i5 0 (by omega) (by omega), h0],
      by rw [i5 1 (by omega) (by omega), h1], by rw [i5 2 (by omega) (by omega), h2],
      by rw [i5 3 (by omega) (by omega), h3], by rw [i4]; exact htab, hv, hkr, hB⟩
    obtain ⟨t1, st, o1, a1, k1, f1⟩ := gateE_spec (Z := Z) (b := b) (a := a) (s := t) (na := na) (base := base)
      (kk := k + j) (j := j) (aw := aw) (gs := gs) z hct hb4 hbZ haZ (fun j' hj' => by rw [i4]; exact hg j' hj')
      hj i1 (hrd _ (List.getElem_mem _)) hngZ hbsZ (by rw [i5 _ (by omega) (by omega), hna])
      (by rw [i5 _ (by omega) (by omega), hbase]) (fun j' hj' => by rw [i4]; exact haw j' hj') hlen hawZ i2
      (by omega)
    have r14 : t1.reg (b + 14) = ((na + j : ℕ) : ℤ) := by rw [f1 _ (by omega) (by omega), i1]
    have st2 := st_opi (Y := Z + 1) (W' := v) .add (d := b + 14) (x := b + 14) (k := 1) (s := t1) (by omega)
      (by omega) (by rw [r14, natAbs_nat]; omega) (by rw [n1]; omega) (by rw [r14]; simp only [Op.app]; omega)
    obtain ⟨e1, c1⟩ := st.seq st2
    rw [e1]
    refine ⟨⟨?_, ?_, ?_, ?_, fun r a5 a6 => ?_⟩, by omega⟩
    · rw [reg_set_self, r14]; simp only [Op.app]; push_cast; ring
    · rw [reg_set_ne _ _ (by omega), k1]; push_cast; ring
    · rw [out_set, o1, i3, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
        tapeOf_append, List.append_assoc]
      rfl
    · rw [arr_set, a1, i4]
    · rw [reg_set_ne _ _ (by omega), f1 r a5 (by omega), i5 r a5 a6]
  have hng1 : s1.reg (b + 10) = gs.length := by rw [q1 _ (by omega), hng]
  obtain ⟨r1, c1⟩ := rep_inv (Y := Z + 1) (r := b + 10) (m := gs.length) (T := 31 * U (Z + 1) v)
    (p := .seq (gateE b a) (opi .add (b + 14) (b + 14) 1)) (s := s1) I (by omega) (by omega) hng1 (by omega)
    h0I hstep
  obtain ⟨_, j2, j3, j4, j5⟩ := r1
  have hcB : cB (Z + 1) ≤ U (Z + 1) v := by simp only [U]; omega
  refine ⟨_, st1.seq ⟨rfl, c1⟩ |>.mono ?_, by rw [j3, List.take_length], j4, j2, fun r a5 a6 => j5 r a5 a6⟩
  have : gs.length * (cB (Z + 1) + 31 * U (Z + 1) v) ≤ gs.length * (32 * U (Z + 1) v) :=
    Nat.mul_le_mul_left _ (by omega)
  have e2 : 32 * (gs.length + 1) * U (Z + 1) v = gs.length * (32 * U (Z + 1) v) + 32 * U (Z + 1) v := by ring
  omega

/-- The cell `j` of the padded output word. -/
theorem word_getD {W z0 : ℕ} {σ : ℕ → ℕ} {os : List ℕ} {j : ℕ} (hos : os.length ≤ W) (hj : j < W) :
    (os.map σ ++ List.replicate (W - os.length) z0).getD j 0 = if h : j < os.length then σ (os[j]) else z0 := by
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
    simp [List.getElem?_eq_getElem h]
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map]
    rw [List.getElem?_replicate]
    simp [show j - os.length < W - os.length by omega]

/-- **The padded output row** at row `m`. -/
theorem rowP_spec {Z b a v : ℕ} {s : St} {W z0 m na ng base : ℕ} {aw os : List ℕ}
    (hb4 : 4 ≤ b) (hbZ : b + 24 < 2 ^ Z) (haZ : a + 9 < 2 ^ Z) (ha2 : 2 ≤ a)
    (hW : s.reg (b + 1) = W) (hz0 : s.reg (b + 2) = z0) (hm : s.reg (b + 5) = m) (hna : s.reg (b + 9) = na)
    (hno : s.reg (b + 11) = os.length) (hbase : s.reg (b + 13) = base)
    (haw : LSt s a 0 aw) (hlen : aw.length = na) (hawZ : ∀ y ∈ aw, y < 2 ^ Z) (hos : LSt s (a + 4) 0 os)
    (hosr : ∀ o ∈ os, o < na + ng) (hosW : os.length ≤ W) (hngZ : na + ng < 2 ^ Z) (hbsZ : base + ng < 2 ^ Z)
    (hz0Z : z0 < 2 ^ Z) (hmW : (m + 2) * (W + 1) < 2 ^ Z) :
    ∃ s', Step (rowP b a) s s' (11 * (W + 1) * U (Z + 1) v) ∧
      Word s' (m * W) (os.map (relocS (fun i => aw.getD i z0) na base) ++ List.replicate (W - os.length) z0) ∧
      (∀ i, (i < m * W ∨ m * W + W ≤ i) → s'.arr 1 i = s.arr 1 i) ∧ (∀ A, A ≠ 1 → s'.arr A = s.arr A) ∧
      s'.out = s.out ∧ ∀ r, (r < b + 17 ∨ b + 25 ≤ r) → s'.reg r = s.reg r := by
  have hP := W11aeT.pow_succ' Z
  have hU := two_le_U (Z + 1) v
  have hZ1 := Z_pos hbZ
  set σ := relocS (fun i => aw.getD i z0) na base with hσ
  set w := os.map σ ++ List.replicate (W - os.length) z0 with hw
  have hmWle : m * W + W < 2 ^ Z := by nlinarith
  have hmZ : m < 2 ^ Z := by nlinarith
  have hWZ : W < 2 ^ Z := by nlinarith
  have hσlt : ∀ t, t < na + ng → σ t < 2 ^ Z := by
    intro t ht
    rw [hσ]; unfold relocS
    split
    · rename_i h
      show aw.getD t z0 < 2 ^ Z
      rw [getD_eq_get z0 (by omega)]; exact hawZ _ (List.getElem_mem _)
    · omega
  have st1 := st_opr (Y := Z + 1) (W' := v) .mul (d := b + 23) (x := b + 5) (y := b + 1) (s := s) (by omega)
    (by omega) (by omega) (by rw [hm, natAbs_nat]; omega) (by rw [hW, natAbs_nat]; omega)
    (by rw [hm, hW]; simp only [Op.app]; rw [← Nat.cast_mul, natAbs_nat]; nlinarith)
  set s1 := s.setReg (b + 23) (Op.app .mul (s.reg (b + 5)) (s.reg (b + 1))) with hs1
  have st2 := st_mvi (Y := Z + 1) (W' := v) (d := b + 24) (k := 0) (s := s1) (by omega) (by rw [n0]; omega)
  set s2 := s1.setReg (b + 24) 0 with hs2
  have q2 : ∀ r, r ≠ b + 23 → r ≠ b + 24 → s2.reg r = s.reg r := fun r a1 a2 => by
    rw [hs2, reg_set_ne _ _ a2, hs1, reg_set_ne _ _ a1]
  let body : Prog := .seq (opr .lt (b + 21) (b + 24) (b + 11))
      (.seq (.ite (.reg (b + 21)) (.seq (rdA (b + 17) (a + 4) (b + 24)) (innerM b a (b + 17))) (mv (b + 17) (b + 2)))
        (.seq (wrA 1 (b + 23) (b + 17)) (.seq (opi .add (b + 23) (b + 23) 1) (opi .add (b + 24) (b + 24) 1))))
  let I : ℕ → St → Prop := fun j t =>
    t.reg (b + 24) = (j : ℤ) ∧ t.reg (b + 23) = ((m * W + j : ℕ) : ℤ) ∧ t.out = s.out ∧
      (∀ A, A ≠ 1 → t.arr A = s.arr A) ∧ (∀ i, (i < m * W ∨ m * W + j ≤ i) → t.arr 1 i = s.arr 1 i) ∧
      (∀ i < j, t.arr 1 (m * W + i) = ((w.getD i 0 : ℕ) : ℤ)) ∧ ∀ r, (r < b + 17 ∨ b + 25 ≤ r) → t.reg r = s.reg r
  have h0I : I 0 s2 := by
    refine ⟨by rw [hs2, reg_set_self]; rfl, ?_, by simp [hs2, hs1], fun A _ => by simp [hs2, hs1],
      fun i _ => by simp [hs2, hs1], fun i hi => absurd hi (by omega), fun r hr => q2 r (by omega) (by omega)⟩
    rw [hs2, reg_set_ne _ _ (by omega), hs1, reg_set_self]; simp only [Op.app, hm, hW]; push_cast; ring
  have hstep : ∀ j t, j < W → I j t → I (j + 1) (body.run t).val ∧ (body.run t).cost ≤ 10 * U (Z + 1) v := by
    intro j t hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
    have hno' : t.reg (b + 11) = os.length := by rw [i7 _ (by omega), hno]
    have st1 := st_opr (Y := Z + 1) (W' := v) .lt (d := b + 21) (x := b + 24) (y := b + 11) (s := t) (by omega)
      (by omega) (by omega) (by rw [i1]; simp; omega) (by rw [hno']; simp; omega)
      (by have := lt_natAbs_le (t.reg (b + 24)) (t.reg (b + 11)); omega)
    set t1 := t.setReg (b + 21) (Op.app .lt (t.reg (b + 24)) (t.reg (b + 11))) with ht1
    have p1 : ∀ r, r ≠ b + 21 → t1.reg r = t.reg r := fun r hr => reg_set_ne _ _ hr
    -- the value of the cell
    have hval : ∃ t2, Step (.ite (.reg (b + 21)) (.seq (rdA (b + 17) (a + 4) (b + 24)) (innerM b a (b + 17)))
        (mv (b + 17) (b + 2))) t1 t2 (6 * U (Z + 1) v) ∧ t2.reg (b + 17) = ((w.getD j 0 : ℕ) : ℤ) ∧
        t2.arr = t.arr ∧ t2.out = t.out ∧ ∀ r, r ≠ b + 17 → r ≠ b + 21 → r ≠ b + 22 → t2.reg r = t.reg r := by
      rw [hw, word_getD hosW hj]
      by_cases hlt : j < os.length
      · have hv1 : t1.reg (b + 21) = 1 := by
          rw [ht1, reg_set_self]; simp only [Op.app, i1, hno']; simp [hlt]
        have hj1 : t1.reg (b + 24) = (j : ℤ) := by rw [p1 _ (by omega), i1]
        have hcell : t1.arr (a + 4) (t1.reg (b + 24)).toNat = ((os[j]'hlt : ℕ) : ℤ) := by
          rw [hj1]; simp only [ht1, arr_set, Int.toNat_natCast]; rw [i4 _ (by omega)]
          have := hos j hlt; simpa using this
        have hoj : os[j]'hlt < na + ng := hosr _ (List.getElem_mem _)
        have sa := st_rdA (Y := Z + 1) (W' := v) (d := b + 17) (A := a + 4) (r := b + 24) (s := t1) (by omega)
          (by omega) (by omega) (by rw [hj1]; simp; omega) (by rw [hcell]; simp; omega)
        set t2 := t1.setReg (b + 17) (t1.arr (a + 4) (t1.reg (b + 24)).toNat) with ht2
        have p2 : ∀ r, r ≠ b + 17 → r ≠ b + 21 → t2.reg r = t.reg r := fun r a1 a2 => by
          rw [ht2, reg_set_ne _ _ a1, p1 r a2]
        obtain ⟨t3, sb, r3, a3, o3, f3⟩ := innerM_spec (Y := Z + 1) (W' := v) (b := b) (a := a) (x := b + 17)
          (na := na) (base := base) (tx := os[j]'hlt) (aw := aw) (s := t2) z0 (by omega) (by omega) (by omega)
          (by omega) (by omega) (by rw [p2 _ (by omega) (by omega), i7 _ (by omega), hna])
          (by rw [p2 _ (by omega) (by omega), i7 _ (by omega), hbase])
          (fun j' hj' => by rw [ht2, arr_set, ht1, arr_set, i4 _ (by omega)]; exact haw j' hj') hlen
          (fun y hy => by have := hawZ y hy; omega) (by rw [ht2, reg_set_self, hcell]) (by omega) (by omega)
          (by omega) (by have h := hσlt _ hoj; simp only [hσ] at h; omega)
        refine ⟨t3, (Step.ite_pos (q := mv (b + 17) (b + 2)) (by simp only [Arg.val]; rw [hv1]; simp)
          (cost_reg (Y := Z + 1) (by omega) (by rw [hv1, n1]; omega)) (sa.seq sb)).mono (by omega), ?_, ?_, ?_, ?_⟩
        · rw [r3]; simp [hlt, hσ]
        · rw [a3, ht2, arr_set, ht1, arr_set]
        · rw [o3, ht2, out_set, ht1, out_set]
        · intro r a1 a2 a5; rw [f3 r a1 a5, p2 r a1 a2]
      · have hv1 : t1.reg (b + 21) = 0 := by
          rw [ht1, reg_set_self]; simp only [Op.app, i1, hno']; simp [hlt]
        have hz1 : t1.reg (b + 2) = z0 := by rw [p1 _ (by omega), i7 _ (by omega), hz0]
        have sa := st_mv (Y := Z + 1) (W' := v) (d := b + 17) (x := b + 2) (s := t1) (by omega) (by omega)
          (by rw [hz1]; simp; omega)
        refine ⟨_, (Step.ite_neg (p := .seq (rdA (b + 17) (a + 4) (b + 24)) (innerM b a (b + 17)))
          (by simp only [Arg.val]; rw [hv1]; simp) (cost_reg (Y := Z + 1) (by omega) (by rw [hv1, n0]; omega))
          sa).mono (by omega), ?_, by simp [ht1], by simp [ht1], fun r a1 a2 _ => ?_⟩
        · rw [reg_set_self, hz1]; simp [hlt]
        · rw [reg_set_ne _ _ a1, p1 r a2]
    obtain ⟨t2, sv, r2, a2, o2, f2⟩ := hval
    have hwj : w.getD j 0 < 2 ^ Z := by
      rw [hw, word_getD hosW hj]
      split
      · rename_i h; exact hσlt _ (hosr _ (List.getElem_mem _))
      · exact hz0Z
    have p23 : t2.reg (b + 23) = ((m * W + j : ℕ) : ℤ) := by rw [f2 _ (by omega) (by omega) (by omega), i2]
    have sw := st_wrA (Y := Z + 1) (W' := v) (A := 1) (r := b + 23) (x := b + 17) (s := t2) (by omega) (by omega)
      (by omega) (by rw [p23, natAbs_nat]; omega) (by rw [r2, natAbs_nat]; omega)
    set t3 := t2.setArr 1 (t2.reg (b + 23)).toNat (t2.reg (b + 17)) with ht3
    have p3 : t3.reg (b + 23) = ((m * W + j : ℕ) : ℤ) := by rw [ht3, reg_setArr, p23]
    have si := st_opi (Y := Z + 1) (W' := v) .add (d := b + 23) (x := b + 23) (k := 1) (s := t3) (by omega)
      (by omega) (by rw [p3, natAbs_nat]; omega) (by rw [n1]; omega) (by rw [p3]; simp only [Op.app]; omega)
    set t4 := t3.setReg (b + 23) (Op.app .add (t3.reg (b + 23)) 1) with ht4
    have p4 : t4.reg (b + 24) = (j : ℤ) := by
      rw [ht4, reg_set_ne _ _ (by omega), ht3, reg_setArr, f2 _ (by omega) (by omega) (by omega), i1]
    have sj := st_opi (Y := Z + 1) (W' := v) .add (d := b + 24) (x := b + 24) (k := 1) (s := t4) (by omega)
      (by omega) (by rw [p4]; simp; omega) (by rw [n1]; omega) (by rw [p4]; simp only [Op.app]; omega)
    have hall := st1.seq (sv.seq (sw.seq (si.seq sj)))
    obtain ⟨e1, c1⟩ := hall
    show I (j + 1) (body.run t).val ∧ (body.run t).cost ≤ 10 * U (Z + 1) v
    have eb : body.run t = (Prog.seq (opr .lt (b + 21) (b + 24) (b + 11))
      (.seq (.ite (.reg (b + 21)) (.seq (rdA (b + 17) (a + 4) (b + 24)) (innerM b a (b + 17))) (mv (b + 17) (b + 2)))
        (.seq (wrA 1 (b + 23) (b + 17)) (.seq (opi .add (b + 23) (b + 23) 1) (opi .add (b + 24) (b + 24) 1))))).run t :=
      rfl
    rw [eb, e1]
    have hpos : (t2.reg (b + 23)).toNat = m * W + j := by rw [p23, Int.toNat_natCast]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · rw [reg_set_self, p4]; simp only [Op.app]; push_cast; ring
    · rw [reg_set_ne _ _ (by omega), ht4, reg_set_self, p3]; simp only [Op.app]; push_cast; ring
    · simp only [out_set]; rw [ht4, out_set, ht3, out_setArr, o2, i3]
    · intro A hA
      simp only [arr_set]; rw [ht4, arr_set, ht3, arr_setArr_other _ _ _ hA, a2, i4 A hA]
    · intro i hi
      simp only [arr_set]; rw [ht4, arr_set, ht3, hpos, arr_setArr_ne _ _ (Or.inr (by omega)), a2, i5 i (by omega)]
    · intro i hi
      simp only [arr_set]; rw [ht4, arr_set, ht3, hpos]
      rcases Nat.lt_or_ge i j with h | h
      · rw [arr_setArr_ne _ _ (Or.inr (by omega)), a2, i6 i h]
      · have : i = j := by omega
        subst this
        rw [arr_setArr_self, r2]
    · intro r hr
      rw [reg_set_ne _ _ (by omega), ht4, reg_set_ne _ _ (by omega), ht3, reg_setArr,
        f2 r (by omega) (by omega) (by omega), i7 r hr]
  have hW2 : s2.reg (b + 1) = W := by rw [q2 _ (by omega) (by omega), hW]
  obtain ⟨r1, c1⟩ := rep_inv (Y := Z + 1) (r := b + 1) (m := W) (T := 10 * U (Z + 1) v) (p := body) (s := s2) I
    (by omega) (by omega) hW2 (by omega) h0I hstep
  obtain ⟨_, _, j3, j4, j5, j6, j7⟩ := r1
  have hcB : cB (Z + 1) ≤ U (Z + 1) v := by simp only [U]; omega
  refine ⟨_, (st1.seq (st2.seq ⟨rfl, c1⟩)).mono ?_, ?_, fun i hi => j5 i hi, j4, j3, j7⟩
  · have : W * (cB (Z + 1) + 10 * U (Z + 1) v) ≤ W * (11 * U (Z + 1) v) := Nat.mul_le_mul_left _ (by omega)
    have e2 : 11 * (W + 1) * U (Z + 1) v = W * (11 * U (Z + 1) v) + 11 * U (Z + 1) v := by ring
    omega
  · intro i hi
    have hwl : w.length = W := by rw [hw]; simp; omega
    rw [hwl] at hi
    exact j6 i hi


end BCY

end D11G

end IBC

end LinearQuerySynthesis
