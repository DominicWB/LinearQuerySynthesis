import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false

/-!
# The instruction call, the variable map and the loop

* `callB_spec`: one instruction through B2 at base `BB` (the compile state advances by the instruction, the
  register of its row lands in `rd`, the tape gets its gates, array `1` changes on its row only).
* `rdVM_spec`, `setVM_spec`: read and bind the variable map (array `2`).
* `iter_up`, `rep_spec`: the loop with an invariant indexed by the iteration and a charge per iteration.

The instruction-level charges take the width as a parameter (`Tool.lean`: `mv_cost_le` and the others);
the specifications here use the width `F.Z` of the parameters.
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

variable {Y : Lay} {F : Fx} {KN KZ KB : ℕ}

theorem rowsW_of {s : St} {W m Z : ℕ} {R : ℕ → List ℕ} {κ : XK} {i j : ℕ} (h : Rows s W m R)
    (hr : Reads Z κ i j m) : RowsW W R κ i j := by
  cases κ
  · trivial
  · exact ⟨(h i hr.1).1, (h j hr.2).1⟩
  · exact ⟨(h i hr.1).1, (h j hr.2).1⟩
  · exact ⟨(h i hr.1).1, (h j hr.2).1⟩
  · exact (h i hr.1).1
  · exact ⟨(h i hr.1).1, (h j hr.2).1⟩
  · exact (h i hr).1

theorem ins_reads {Z m i j : ℕ} {c : ℤ} {κ : XK} (hr : Reads Z κ i j m) : (κ.ins i j c).Reads m := by
  cases κ
  · trivial
  · exact hr
  · exact hr
  · exact hr
  · exact hr.1
  · exact hr
  · exact hr

/-- **One instruction through B2.** -/
theorem callB_spec (H : Hyp Y F KN KZ KB) (κ : XK) {ri rj rc rd : ℕ} {cs : CS} {s : St} {i j : ℕ} {c : ℤ}
    (hrel : Rel Y F cs s) (hg : Good F cs) (hfit : Fit F (cs.adv F [κ.ins i j c]))
    (hri : s.reg ri = i) (hrj : s.reg rj = j) (hrc : s.reg rc = c)
    (hR : Reads F.Z κ i j cs.nv) (hi : i < 2 ^ F.Z) (hj : j < 2 ^ F.Z) (hc : c.natAbs < 2 ^ F.Z)
    (hri' : ri < Y.BB) (hrj' : rj < Y.BB) (hrc' : rc < Y.BB) (hrd : rd < Y.BB) (hrd8 : Y.b + 8 ≤ rd) :
    Rel Y F (cs.adv F [κ.ins i j c]) ((Y.callB κ ri rj rc rd).run s).val ∧
    Good F (cs.adv F [κ.ins i j c]) ∧
    ((Y.callB κ ri rj rc rd).run s).val.reg rd = cs.nv ∧
    (∀ r < Y.BB, r ≠ Y.b → r ≠ Y.b + 6 → r ≠ rd → ((Y.callB κ ri rj rc rd).run s).val.reg r = s.reg r) ∧
    (∀ A < Y.AA, A ≠ 1 → ((Y.callB κ ri rj rc rd).run s).val.arr A = s.arr A) ∧
    Win F.W cs.nv (cs.nv + 1) s ((Y.callB κ ri rj rc rd).run s).val ∧
    ((Y.callB κ ri rj rc rd).run s).val.out = s.out ++ tp F (cs.wc F [κ.ins i j c]).val.1 ∧
    ((Y.callB κ ri rj rc rd).run s).cost ≤ (cs.wc F [κ.ins i j c]).cost +
      (KB + 96) * ((cs.wc F [κ.ins i j c]).val.1.length + F.W + 1) * (F.v + cB F.Z) := by
  -- the numbers
  have hfr := H.fr
  have hW1 := H.W1
  have hWZ := H.WZ
  have hb8 := H.b8
  have hga := H.ga
  have hg3 := H.g3
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hAAd : Y.AA = Y.a + Y.D := rfl
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hWp : F.W < 2 ^ F.Z := lt_trans hWZ Nat.lt_two_pow_self
  have hpW : 2 ^ F.W < 2 ^ F.Z := Nat.pow_lt_pow_right (by norm_num) hWZ
  obtain ⟨wc1, wc2, wc3⟩ := wc_one F cs (κ.ins i j c)
  have hxi : GenX.xcompInsC F.W F.z0 F.z1 (2 ^ F.W) cs.k cs.R (κ.ins i j c) = cs.xi F (κ.ins i j c) := rfl
  obtain ⟨f1, f2⟩ := hfit
  simp only [adv_k, adv_nv, List.length_singleton] at f1
  rw [wc1] at f1
  have hmW : cs.nv + 3 ≤ (cs.nv + 1 + 2) * (F.W + 1) := by nlinarith
  have hmW' : (cs.nv + 2) * (F.W + 1) ≤ (cs.nv + 1 + 2) * (F.W + 1) := Nat.mul_le_mul_right _ (by omega)
  have hk : cs.k + (cs.xi F (κ.ins i j c)).val.1.length < 2 ^ F.Z := by omega
  have hz0 := hg.z0
  have hz1 := hg.z1
  obtain ⟨ectx, env, rk, rW, rz0, rz1, rpW, rt, rnv, rsh, rows, vm⟩ := hrel
  -- the loads
  have hsrc : ∀ x ∈ [Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc], x < Y.BB := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  obtain ⟨l1, l2, l3, l4⟩ := ldN_run Y.BB [Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc] 0 s hsrc
  have lc := ldN_cost (Z := F.Z) [Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc] 0 s hsrc
    (by simp only [List.length_cons, List.length_nil]; omega) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h | h | h | h | h | h <;> subst h
      · rw [rk]; simp only [Int.natAbs_natCast]; omega
      · rw [rW]; simp only [Int.natAbs_natCast]; omega
      · rw [rz0]; simp only [Int.natAbs_natCast]; omega
      · rw [rz1]; simp only [Int.natAbs_natCast]; omega
      · rw [rpW, Int.natAbs_pow]; norm_num; omega
      · rw [rnv]; simp only [Int.natAbs_natCast]; omega
      · rw [hri]; simp only [Int.natAbs_natCast]; omega
      · rw [hrj]; simp only [Int.natAbs_natCast]; omega
      · rw [hrc]; omega)
  set s9 := ((ldN Y.BB [Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc] 0).run s).val with hs9
  have k9 : ∀ j < Y.BB, s9.reg j = s.reg j := fun j hj => l1 j (Or.inl (by omega))
  have v9 : ∀ t (ht : t < 9), s9.reg (Y.BB + t) =
      s.reg ([Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc][t]'(by simpa using ht)) :=
    fun t ht => by simpa using l4 t (by simpa using ht)
  -- B2
  obtain ⟨hlen, htw⟩ := H.pb κ Y.BB Y.AA (by omega) F.Z F.v F.W F.z0 F.z1 cs.k cs.nv i j c cs.R hR hfr
    (by omega) hc hWZ (by omega) (by omega) (fun l hl x hx => by have := hg.below l hl x hx; omega)
    (by rw [hxi]; exact hk)
  have hlen' := hlen (rowsW_of rows hR)
  rw [hxi] at hlen'
  have pre9 : s9.reg Y.BB = cs.k ∧ s9.reg (Y.BB + 1) = F.W ∧ s9.reg (Y.BB + 2) = F.z0 ∧
      s9.reg (Y.BB + 3) = F.z1 ∧ s9.reg (Y.BB + 4) = 2 ^ F.W ∧ s9.reg (Y.BB + 5) = cs.nv ∧
      s9.reg (Y.BB + 6) = i ∧ s9.reg (Y.BB + 7) = j ∧ s9.reg (Y.BB + 8) = c ∧ Rows s9 F.W cs.nv cs.R := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun l hl => ⟨(rows l hl).1, fun t ht => ?_⟩⟩
    · have := v9 0 (by norm_num); simp only [add_zero] at this; rw [this]; exact rk
    · rw [v9 1 (by norm_num)]; exact rW
    · rw [v9 2 (by norm_num)]; exact rz0
    · rw [v9 3 (by norm_num)]; exact rz1
    · rw [v9 4 (by norm_num)]; exact rpW
    · rw [v9 5 (by norm_num)]; exact rnv
    · rw [v9 6 (by norm_num)]; exact hri
    · rw [v9 7 (by norm_num)]; exact hrj
    · rw [v9 8 (by norm_num)]; exact hrc
    · rw [l2]; exact (rows l hl).2 t ht
  have ectx9 : ECtx F.Z s9 F.v F.kr F.B F.tab F.e :=
    _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame ectx (fun j hj => k9 j (by omega)) (by rw [l2])
  obtain ⟨⟨o1, o2, o3, o4⟩, ocost⟩ := htw F.e F.kr F.B F.tab s9 ⟨ectx9, pre9⟩
  rw [hxi] at o1 o2 o3 o4 ocost
  set s10 := ((Y.PB κ Y.BB Y.AA).run s9).val with hs10
  obtain ⟨q1, q2, q3⟩ := o4
  rw [hlen'] at q3
  -- the three closing instructions
  set s11 := ((mv Y.b Y.BB).run s10).val with hs11
  set s12 := ((mv rd (Y.b + 6)).run s11).val with hs12
  set s13 := ((opi .add (Y.b + 6) (Y.b + 6) 1).run s12).val with hs13
  have e11 : s11 = s10.setReg Y.b (s10.reg Y.BB) := rfl
  have e12 : s12 = s11.setReg rd (s11.reg (Y.b + 6)) := rfl
  have e13 : s13 = s12.setReg (Y.b + 6) (s12.reg (Y.b + 6) + 1) := rfl
  have r6 : s12.reg (Y.b + 6) = cs.nv := by
    rw [e12, sR_ne _ _ (by omega), e11, sR_ne _ _ (by omega), q1 _ (by omega), k9 _ (by omega)]; exact rnv
  have r11 : s11.reg (Y.b + 6) = cs.nv := by
    rw [e11, sR_ne _ _ (by omega), q1 _ (by omega), k9 _ (by omega)]; exact rnv
  have fin : ∀ r, r ≠ Y.b → r ≠ Y.b + 6 → r ≠ rd → s13.reg r = s10.reg r := fun r h1 h2 h3 => by
    rw [e13, sR_ne _ _ h2, e12, sR_ne _ _ h3, e11, sR_ne _ _ h1]
  have kfin : ∀ r < Y.BB, r ≠ Y.b → r ≠ Y.b + 6 → r ≠ rd → s13.reg r = s.reg r := fun r hr h1 h2 h3 => by
    rw [fin r h1 h2 h3, q1 r hr, k9 r hr]
  have arr13 : s13.arr = s10.arr := by rw [e13, sR_arr, e12, sR_arr, e11, sR_arr]
  have out13 : s13.out = s10.out := by rw [e13, sR_out, e12, sR_out, e11, sR_out]
  have afin : ∀ A < Y.AA, A ≠ 1 → s13.arr A = s.arr A := fun A hA h1 => by
    rw [arr13, q2 A hA h1, l2]
  have w13 : Win F.W cs.nv (cs.nv + 1) s s13 := by
    intro x hx
    rw [arr13, q3 x (by rw [Nat.succ_mul] at hx; omega), l2]
  have eval : ((Y.callB κ ri rj rc rd).run s).val = s13 := rfl
  rw [eval]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, kfin, afin, w13, ?_, ?_⟩
  · exact _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame ectx (fun j hj => kfin j (by omega) (by omega) (by omega) (by omega)) (afin 0 (by omega) (by omega))
  · obtain ⟨e1, e2, e3, e4⟩ := env
    refine ⟨fun x => by rw [afin _ (by omega) (by omega)]; exact e1 x,
      fun x => by rw [afin _ (by omega) (by omega)]; exact e2 x, fun t ht x => ?_, e4⟩
    rw [afin _ (by omega) (by omega), afin (Y.g + 3 + 2 * t) (by omega) (by omega)]
    exact e3 t ht x
  · rw [e13, sR_ne _ _ (by omega), e12, sR_ne _ _ (by omega), e11, sR_self, o3, pre9.1]
    simp only [adv_k, wc1, Nat.cast_add]
  · rw [kfin _ (by omega) (by omega) (by omega) (by omega)]; exact rW
  · rw [kfin _ (by omega) (by omega) (by omega) (by omega)]; exact rz0
  · rw [kfin _ (by omega) (by omega) (by omega) (by omega)]; exact rz1
  · rw [kfin _ (by omega) (by omega) (by omega) (by omega)]; exact rpW
  · rw [kfin _ (by omega) (by omega) (by omega) (by omega)]; exact rt
  · rw [e13, sR_self, r6]; simp
  · rw [kfin _ (by omega) (by omega) (by omega) (by omega)]; exact rsh
  · intro l hl
    simp only [adv_nv, adv_R, List.length_singleton] at hl ⊢
    rw [wc2]
    by_cases hl' : l = cs.nv
    · subst hl'
      rw [Function.update_self]
      refine ⟨hlen', fun t ht => ?_⟩
      rw [arr13]; exact o2 t ht
    · rw [Function.update_of_ne hl']
      have hl2 : l < cs.nv := by omega
      obtain ⟨r1, r2⟩ := rows l hl2
      refine ⟨r1, fun t ht => ?_⟩
      have : l * F.W + t < cs.nv * F.W := by
        rw [r1] at ht
        have : (l + 1) * F.W ≤ cs.nv * F.W := Nat.mul_le_mul_right _ hl2
        rw [Nat.succ_mul] at this; omega
      rw [arr13, q3 _ (Or.inl this), l2]; exact r2 t ht
  · intro x; rw [afin 2 (by omega) (by omega)]; exact vm x
  · exact good_adv1 F hg hW1 (fun l hl => (rows l hl).1) (ins_reads hR)
  · rw [e13, sR_ne _ _ (by omega), e12, sR_self, r11]
  · rw [out13, o1, l3, wc1]; rfl
  · -- the cost
    have c11 := mv_cost_le (Z := F.Z) (s := s10) (d := Y.b) (x := Y.BB) (by omega) (by omega)
      (by rw [o3, pre9.1]; simp only [← Nat.cast_add, Int.natAbs_natCast]; omega)
    have c12 := mv_cost_le (Z := F.Z) (s := s11) (d := rd) (x := Y.b + 6) (by omega) (by omega)
      (by rw [r11]; simp only [Int.natAbs_natCast]; omega)
    have c13 := opi_cost_le (Z := F.Z) (s := s12) (o := .add) (d := Y.b + 6) (x := Y.b + 6) (k := 1)
      (by omega) (by omega) (by omega) (by norm_num) (by rw [r6]; simp only [Int.natAbs_natCast]; omega)
      (by rw [r6]; show ((cs.nv : ℤ) + 1).natAbs < _; omega)
    have ecost : ((Y.callB κ ri rj rc rd).run s).cost =
        ((ldN Y.BB [Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc] 0).run s).cost +
        (((Y.PB κ Y.BB Y.AA).run s9).cost + (((mv Y.b Y.BB).run s10).cost +
        (((mv rd (Y.b + 6)).run s11).cost + ((opi .add (Y.b + 6) (Y.b + 6) 1).run s12).cost))) := rfl
    rw [ecost]
    simp only [List.length_cons, List.length_nil] at lc
    simp only at ocost
    rw [wc1]
    have hX : cB F.Z ≤ ((cs.xi F (κ.ins i j c)).val.1.length + F.W + 1) * (F.v + cB F.Z) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
    have hsplit : (KB + 96) * ((cs.xi F (κ.ins i j c)).val.1.length + F.W + 1) * (F.v + cB F.Z) =
        KB * ((cs.xi F (κ.ins i j c)).val.1.length + F.W + 1) * (F.v + cB F.Z) +
        96 * (((cs.xi F (κ.ins i j c)).val.1.length + F.W + 1) * (F.v + cB F.Z)) := by ring
    omega

/-! ## The variable map -/

/-- **Read the variable map**: `rd := vm u` for the variable `u` in register `ri`. -/
theorem rdVM_spec {cs : CS} {s : St} {rd ri tmp u : ℕ} (hrel : Rel Y F cs s) (hg : Good F cs) (hfit : Fit F cs)
    (hu : s.reg ri = u) (hut : u < cs.t) (hZ : 1 ≤ F.Z) (hri : ri < 2 ^ F.Z) (hrd : rd < 2 ^ F.Z)
    (htmp : tmp < 2 ^ F.Z) (hne : ri ≠ tmp) :
    KeepR Y (fun j => j = rd ∨ j = tmp) s ((Lay.rdVM rd ri tmp).run s).val ∧
      ((Lay.rdVM rd ri tmp).run s).val.reg rd = cs.vm u ∧
      ((Lay.rdVM rd ri tmp).run s).cost ≤ 16 * cB F.Z := by
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hv := hg.vm u hut
  obtain ⟨f1, f2⟩ := hfit
  have : cs.nv + 2 ≤ (cs.nv + 2) * (F.W + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hu' : (s.reg ri).toNat = u := by rw [hu]; simp
  have ha : s.arr 2 u = (cs.vm u : ℤ) - u := hrel.vm u
  set s1 := ((rdA tmp 2 ri).run s).val with hs1
  have e1 : s1 = s.setReg tmp (s.arr 2 (s.reg ri).toNat) := rfl
  have t1 : s1.reg tmp = (cs.vm u : ℤ) - u := by rw [e1, sR_self, hu', ha]
  have i1 : s1.reg ri = u := by rw [e1, sR_ne _ _ hne, hu]
  have e2 : ((Lay.rdVM rd ri tmp).run s).val = s1.setReg rd (Op.add.app (s1.reg tmp) (s1.reg ri)) := rfl
  have c1 := rdA_cost_le (Z := F.Z) (s := s) (d := tmp) (A := 2) (r := ri) (by omega)
    (by have := Nat.one_lt_two_pow_iff.2 (show F.Z + 1 ≠ 0 by omega); omega) (by omega)
    (by rw [hu]; simp only [Int.natAbs_natCast]; omega) (by rw [hu', ha]; omega)
  have c2 := opr_cost_le (Z := F.Z) (s := s1) (o := .add) (d := rd) (x := tmp) (y := ri) hZ (by omega) (by omega)
    (by omega) (by rw [t1]; omega) (by rw [i1]; simp only [Int.natAbs_natCast]; omega)
    (by rw [t1, i1]; simp only [Op.app, sub_add_cancel, Int.natAbs_natCast]; omega)
  refine ⟨⟨fun j _ hj => ?_, by rw [e2, sR_arr, e1, sR_arr], by rw [e2, sR_out, e1, sR_out]⟩, ?_, ?_⟩
  · rw [e2, sR_ne _ _ (fun h => hj (Or.inl h)), e1, sR_ne _ _ (fun h => hj (Or.inr h))]
  · rw [e2, sR_self, t1, i1]; simp [Op.app]
  · have ec : ((Lay.rdVM rd ri tmp).run s).cost = ((rdA tmp 2 ri).run s).cost +
        ((opr .add rd tmp ri).run s1).cost := rfl
    omega

/-- **Bind the next variable** to the register index `x` held in `r`. -/
theorem setVM_spec (H : Hyp Y F KN KZ KB) {cs : CS} {s : St} {r tmp x : ℕ} (hrel : Rel Y F cs s)
    (hx : s.reg r = x) (hxZ : x < 2 ^ F.Z) (ht : cs.t + 1 < 2 ^ F.Z) (hr : r < Y.BB) (htmp : tmp < Y.BB)
    (htmp8 : Y.b + 8 ≤ tmp) :
    Rel Y F ⟨cs.k, cs.R, Function.update cs.vm cs.t x, cs.t + 1, cs.nv⟩ ((Y.setVM r tmp).run s).val ∧
      (∀ j < Y.BB, j ≠ tmp → j ≠ Y.b + 5 → ((Y.setVM r tmp).run s).val.reg j = s.reg j) ∧
      (∀ A, A ≠ 2 → ((Y.setVM r tmp).run s).val.arr A = s.arr A) ∧
      ((Y.setVM r tmp).run s).val.out = s.out ∧
      ((Y.setVM r tmp).run s).cost ≤ 24 * cB F.Z := by
  have hfr := H.fr
  have hb8 := H.b8
  have hga := H.ga
  have hg3 := H.g3
  have hWZ := H.WZ
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  obtain ⟨ectx, env, rk, rW, rz0, rz1, rpW, rt, rnv, rsh, rows, vm⟩ := hrel
  set s1 := ((opr .sub tmp r (Y.b + 5)).run s).val with hs1
  set s2 := ((wrA 2 (Y.b + 5) tmp).run s1).val with hs2
  have e1 : s1 = s.setReg tmp ((x : ℤ) - cs.t) := by rw [hs1, opr_run, hx, rt]; rfl
  have e2 : s2 = s1.setArr 2 cs.t ((x : ℤ) - cs.t) := by
    rw [hs2, wrA_run]; simp only
    rw [e1, sR_ne _ _ (by omega), rt, sR_self]; simp
  have e3 : ((Y.setVM r tmp).run s).val = s2.setReg (Y.b + 5) (s2.reg (Y.b + 5) + 1) := rfl
  have r25 : s2.reg (Y.b + 5) = cs.t := by rw [e2, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, e1, sR_ne _ _ (by omega), rt]
  have kr : ∀ j, j ≠ tmp → j ≠ Y.b + 5 → ((Y.setVM r tmp).run s).val.reg j = s.reg j := fun j h1 h2 => by
    rw [e3, sR_ne _ _ h2, e2, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, e1, sR_ne _ _ h1]
  have ka : ∀ A, A ≠ 2 → ((Y.setVM r tmp).run s).val.arr A = s.arr A := fun A hA => by
    rw [e3, sR_arr, e2, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hA, e1, sR_arr]
  have ko : ((Y.setVM r tmp).run s).val.out = s.out := by rw [e3, sR_out, e2, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, e1, sR_out]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun j _ h1 h2 => kr j h1 h2, ka, ko, ?_⟩
  · exact _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame ectx (fun j hj => kr j (by omega) (by omega)) (ka 0 (by omega))
  · obtain ⟨e1, e2, e3, e4⟩ := env
    refine ⟨fun i => by rw [ka _ (by omega)]; exact e1 i, fun i => by rw [ka _ (by omega)]; exact e2 i,
      fun t ht i => ?_, e4⟩
    rw [ka _ (by omega), ka (Y.g + 3 + 2 * t) (by omega)]
    exact e3 t ht i
  · rw [kr _ (by omega) (by omega)]; exact rk
  · rw [kr _ (by omega) (by omega)]; exact rW
  · rw [kr _ (by omega) (by omega)]; exact rz0
  · rw [kr _ (by omega) (by omega)]; exact rz1
  · rw [kr _ (by omega) (by omega)]; exact rpW
  · rw [e3, sR_self, r25]; simp
  · rw [kr _ (by omega) (by omega)]; exact rnv
  · rw [kr _ (by omega) (by omega)]; exact rsh
  · intro l hl; refine ⟨(rows l hl).1, fun t ht => ?_⟩; rw [ka 1 (by omega)]; exact (rows l hl).2 t ht
  · intro i
    rw [e3, sR_arr, e2]
    by_cases hi : i = cs.t
    · subst hi; rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self]; dsimp only; rw [Function.update_self]
    · rw [_root_.LinearQuerySynthesis.IBC.CstW12a.sA_self_ne _ _ _ hi, e1, sR_arr, vm i]; dsimp only; rw [Function.update_of_ne hi]
  · have c1 := opr_cost_le (Z := F.Z) (s := s) (o := .sub) (d := tmp) (x := r) (y := Y.b + 5) (by omega)
      (by omega) (by omega) (by omega) (by rw [hx]; simp only [Int.natAbs_natCast]; omega)
      (by rw [rt]; simp only [Int.natAbs_natCast]; omega) (by rw [hx, rt]; simp only [Op.app]; omega)
    have c2 := wrA_cost_le (Z := F.Z) (s := s1) (A := 2) (r := Y.b + 5) (x := tmp)
      (by have := Nat.one_lt_two_pow_iff.2 (show F.Z + 1 ≠ 0 by omega); omega) (by omega) (by omega)
      (by rw [e1, sR_ne _ _ (by omega), rt]; simp only [Int.natAbs_natCast]; omega)
      (by rw [e1, sR_self]; omega)
    have c3 := opi_cost_le (Z := F.Z) (s := s2) (o := .add) (d := Y.b + 5) (x := Y.b + 5) (k := 1)
      (by omega) (by omega) (by omega) (by norm_num) (by rw [r25]; simp only [Int.natAbs_natCast]; omega)
      (by rw [r25]; show ((cs.t : ℤ) + 1).natAbs < _; omega)
    have ec : ((Y.setVM r tmp).run s).cost = ((opr .sub tmp r (Y.b + 5)).run s).cost +
        (((wrA 2 (Y.b + 5) tmp).run s1).cost + ((opi .add (Y.b + 5) (Y.b + 5) 1).run s2).cost) := rfl
    omega

/-! ## The loop -/

/-- **The loop rule counting up**: an invariant indexed by the iteration, a charge per iteration. -/
theorem iter_up (f : St → Cnt St) (c : ℕ) (I : ℕ → St → Prop) (C : ℕ → ℕ) (m : ℕ)
    (hstep : ∀ u < m, ∀ s, I u s → I (u + 1) (f s).val ∧ (f s).cost ≤ C u) :
    ∀ (n j : ℕ) (s : St), j + n = m → I j s →
      I m (iter f c n s).val ∧ (iter f c n s).cost ≤ ∑ u ∈ Finset.range n, (c + C (j + u))
  | 0, j, s, h, hI => by subst h; exact ⟨hI, by simp [iter]⟩
  | n + 1, j, s, h, hI => by
    obtain ⟨h1, h2⟩ := hstep j (by omega) s hI
    obtain ⟨i1, i2⟩ := iter_up f c I C m hstep n (j + 1) (f s).val (by omega) h1
    refine ⟨by rw [iter_succ_val]; exact i1, ?_⟩
    rw [iter_succ_cost, Finset.sum_range_succ']
    have e : ∑ u ∈ Finset.range n, (c + C (j + 1 + u)) = ∑ u ∈ Finset.range n, (c + C (j + (u + 1))) :=
      Finset.sum_congr rfl fun u _ => by rw [show j + 1 + u = j + (u + 1) by omega]
    rw [← e]; simp only [add_zero]; omega

/-- **A loop over the count in register `r`.** -/
theorem rep_spec (r : ℕ) (p : Prog) (I : ℕ → St → Prop) (C : ℕ → ℕ) (s : St) (m : ℕ) (hm : s.reg r = m)
    (hstep : ∀ u < m, ∀ s, I u s → I (u + 1) (p.run s).val ∧ (p.run s).cost ≤ C u) (h0 : I 0 s) :
    I m ((Prog.rep (.reg r) p).run s).val ∧
      ((Prog.rep (.reg r) p).run s).cost ≤ acc r m + 1 + ∑ u ∈ Finset.range m, (cN m 1 + C u) := by
  have hv : (Arg.val s (.reg r)).toNat = m := by simp [Arg.val, hm]
  obtain ⟨i1, i2⟩ := iter_up p.run (cN m 1) I C m hstep m 0 s (by omega) h0
  simp only [zero_add] at i2
  refine ⟨by rw [run_rep_val, hv]; exact i1, ?_⟩
  rw [run_rep_cost, hv]
  have : Arg.cost s (.reg r) = acc r m := by simp [Arg.cost, hm]
  omega

end F1bW1l

end IBC

end LinearQuerySynthesis

