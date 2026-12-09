import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Irr

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
`findIrrP d c B`: `c:= findIrr dv` (`dv` in register `d`): the candidates `2^dv + t`, `t < 2^dv`, are
tested in order until one passes `irrTest`; scratch `c + 1 … c + 27`; `findIrrP_spec`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined GF2

/-- The test of candidate `t`. -/
def testF (dv t : ℕ) : Bool := irrTest (2 ^ dv + t)

/-- The candidate found among the first `i`, or `2^dv`. -/
def fres (dv i : ℕ) : ℕ :=
  match (List.range i).find? (testF dv) with
  | some t => 2 ^ dv + t
  | none => 2 ^ dv

/-- Whether one of the first `i` candidates passed. -/
def ffound (dv i : ℕ) : Bool := ((List.range i).find? (testF dv)).isSome

theorem findIrr_eq_fres (dv : ℕ) : findIrr dv = fres dv (2 ^ dv) := rfl

theorem ffound_zero (dv : ℕ) : ffound dv 0 = false := rfl
theorem fres_zero (dv : ℕ) : fres dv 0 = 2 ^ dv := rfl

theorem ffound_succ (dv i : ℕ) : ffound dv (i + 1) = (ffound dv i || testF dv i) := by
  unfold ffound
  rw [find_range_succ]
  cases h : (List.range i).find? (testF dv) <;> by_cases hp : testF dv i <;> simp [hp]

theorem fres_succ_found {dv i : ℕ} (h : ffound dv i = true) : fres dv (i + 1) = fres dv i := by
  unfold fres
  unfold ffound at h
  rw [find_range_succ]
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  rw [ht]; rfl

theorem fres_succ_not {dv i : ℕ} (h : ffound dv i = false) :
    fres dv (i + 1) = if testF dv i then 2 ^ dv + i else 2 ^ dv := by
  unfold fres
  unfold ffound at h
  rw [find_range_succ]
  have h' : (List.range i).find? (testF dv) = none := by simpa using h
  rw [h']
  by_cases hp : testF dv i <;> simp [hp]

theorem fres_not {dv i : ℕ} (h : ffound dv i = false) : fres dv i = 2 ^ dv := by
  unfold fres
  unfold ffound at h
  have h' : (List.range i).find? (testF dv) = none := by simpa using h
  rw [h']

/-- The test of a new candidate and its record. -/
def findNew (d c B : ℕ) : Prog := .seq (Prog.seqs [
  .ins (.op .add (.reg (c + 4)) (.reg (c + 1)) (.reg (c + 3))),
  .ins (.op .add (.reg (c + 5)) (.reg d) (.imm 1)),
  .ins (.op .div (.reg (c + 6)) (.reg d) (.imm 2)),
  .ins (.op .add (.reg (c + 6)) (.reg (c + 6)) (.imm 1))]) <| Prog.seqs [
  pw2P (c + 6) (c + 7),
  irrTestP (c + 4) (c + 5) (c + 7) (c + 8) B,
  .ite (.reg (c + 8)) (Prog.block [.mov (.reg (c + 2)) (.imm 1), .mov (.reg c) (.reg (c + 4))]) .skip]

/-- One candidate `t` (register `c + 3`). -/
def findBody (d c B : ℕ) : Prog := Prog.seqs [
  .ite (.reg (c + 2)) .skip (findNew d c B),
  .ins (.op .add (.reg (c + 3)) (.reg (c + 3)) (.imm 1))]

/-- `c := findIrr dv`. -/
def findIrrP (d c B : ℕ) : Prog :=
  .seq (.seq (pw2P d (c + 1)) (Prog.block [.mov (.reg c) (.reg (c + 1)), .mov (.reg (c + 2)) (.imm 0),
    .mov (.reg (c + 3)) (.imm 0)])) (.rep (.reg (c + 1)) (findBody d c B))

/-- The time of one candidate. -/
def cF (dv Bv : ℕ) : ℕ := 2 ^ (dv / 2 + 1) * ((dv + 1) * (16 * Bv + 16) + 4 * Bv + 13) + dv + 16

theorem findNew_spec {Z d c B dv Bv i : ℕ} (t : St) (hZ : 2 ≤ Z) (hd : d < 2 ^ Z) (hc : c + 28 < 2 ^ Z)
    (hB : B < 2 ^ Z) (hdw : d < c ∨ c + 28 ≤ d) (hBw : B < c ∨ c + 28 ≤ B) (td : t.reg d = (dv : ℤ))
    (tB : t.reg B = (Bv : ℤ)) (t1 : t.reg (c + 1) = ((2 ^ dv : ℕ) : ℤ)) (t3 : t.reg (c + 3) = (i : ℤ))
    (t2 : t.reg (c + 2) = ((0 : ℕ) : ℤ)) (t0 : t.reg c = ((2 ^ dv : ℕ) : ℤ))
    (hi : i < 2 ^ dv) (hdB : dv + 2 ≤ Bv) (hBZ : Bv + 2 ≤ Z) :
    Frm c (c + 28) t ((findNew d c B).run t).val ∧
      ((findNew d c B).run t).val.reg (c + 1) = t.reg (c + 1) ∧
      ((findNew d c B).run t).val.reg (c + 3) = (i : ℤ) ∧
      ((findNew d c B).run t).val.reg (c + 2) = ((if testF dv i then 1 else 0 : ℕ) : ℤ) ∧
      ((findNew d c B).run t).val.reg c = ((if testF dv i then 2 ^ dv + i else 2 ^ dv : ℕ) : ℤ) ∧
      ((findNew d c B).run t).cost ≤
        (2 ^ (dv / 2 + 1) * ((dv + 1) * (16 * Bv + 16) + 4 * Bv + 13) + dv + 14) * uC Z := by
  have hBz : 2 ^ Bv < 2 ^ Z := two_pow_lt (by omega)
  have hBv2 : Bv < 2 ^ Bv := lt_two_pow_self' Bv
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  have hPB : 2 ^ (dv + 1) ≤ 2 ^ Bv := two_pow_le (by omega)
  have hP2 : 2 ^ (dv + 1) = 2 * 2 ^ dv := by rw [pow_succ]; ring
  have hdZ : dv < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' dv) (by omega)
  have hcF : 2 * (dv / 2 + 1) + 2 ≤ dv + 4 := by omega
  have e1 : Ev t (Prog.seqs [.ins (.op .add (.reg (c + 4)) (.reg (c + 1)) (.reg (c + 3))),
      .ins (.op .add (.reg (c + 5)) (.reg d) (.imm 1)), .ins (.op .div (.reg (c + 6)) (.reg d) (.imm 2)),
      .ins (.op .add (.reg (c + 6)) (.reg (c + 6)) (.imm 1))])
      ((((t.setReg (c + 4) ((2 ^ dv + i : ℕ) : ℤ)).setReg (c + 5) ((dv + 1 : ℕ) : ℤ)).setReg (c + 6)
        ((dv / 2 : ℕ) : ℤ)).setReg (c + 6) ((dv / 2 + 1 : ℕ) : ℤ)) (uC Z + (uC Z + (uC Z + (uC Z + 0)))) := by
    refine (opZ Z (x := ((2 ^ dv + i : ℕ) : ℤ)) ?_ (by omega) (aok_reg (by omega) t1 (by omega))
      (aok_reg (by omega) t3 (by omega)) (natAbs_cast_lt (by omega))).seq
      ((opZ Z (x := ((dv + 1 : ℕ) : ℤ)) ?_ (by omega) (aok_reg hd (by regs; exact td) hdZ)
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
      ((opZ Z (x := ((dv / 2 : ℕ) : ℤ)) ?_ (by omega) (aok_reg hd (by regs; exact td) hdZ)
      (aok_lit 2 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
      ((opZ Z (x := ((dv / 2 + 1 : ℕ) : ℤ)) ?_ (by omega) (aok_reg (X := dv / 2) (by omega) (by regs) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq (Ev.skip _))))
    · regs; simp only [t1, t3]; push_cast; ring
    · regs; simp only [td]; push_cast; ring
    · regs; simp only [td]; omega
    · regs; push_cast; ring
  set tb := (((t.setReg (c + 4) ((2 ^ dv + i : ℕ) : ℤ)).setReg (c + 5) ((dv + 1 : ℕ) : ℤ)).setReg (c + 6)
        ((dv / 2 : ℕ) : ℤ)).setReg (c + 6) ((dv / 2 + 1 : ℕ) : ℤ) with htb
  obtain ⟨w1, w2, w3⟩ := pw2P_spec (Z := Z) (k := c + 6) (r := c + 7) (K := dv / 2 + 1) tb (by omega) (by omega)
    (by omega) (by omega) (by rw [htb]; regs) (by omega)
  set tc := ((pw2P (c + 6) (c + 7)).run tb).val with htc
  have hsz : (2 ^ dv + i).size = dv + 1 := size_two_pow_add hi
  have tc4 : tc.reg (c + 4) = ((2 ^ dv + i : ℕ) : ℤ) := by rw [w2.1 (c + 4) (by omega), htb]; regs
  have tc5 : tc.reg (c + 5) = (((2 ^ dv + i).size : ℕ) : ℤ) := by
    rw [w2.1 (c + 5) (by omega), htb, hsz]; regs
  have tc7 : tc.reg (c + 7) = ((2 ^ (((2 ^ dv + i).size - 1) / 2 + 1) : ℕ) : ℤ) := by
    rw [w1, hsz, Nat.add_sub_cancel]
  have tcB : tc.reg B = Bv := by rw [w2.1 B (by omega), htb]; regs; exact tB
  obtain ⟨r1, r2, r3⟩ := irrTestP_spec (Z := Z) (F := c + 4) (fs := c + 5) (Bg := c + 7) (c := c + 8) (B := B)
    (Fv := 2 ^ dv + i) (Bv := Bv) tc hZ (by omega) (by omega) (by omega) (by omega) hB (by omega) (by omega)
    (by omega) (by omega) tc4 tc5 tc7 tcB (by omega) (by rw [hsz, Nat.add_sub_cancel]; exact two_pow_le (by omega))
    hBZ
  set td' := ((irrTestP (c + 4) (c + 5) (c + 7) (c + 8) B).run tc).val with htd
  have td4 : td'.reg (c + 4) = ((2 ^ dv + i : ℕ) : ℤ) := by rw [r2.1 (c + 4) (by omega)]; exact tc4
  have td2 : td'.reg (c + 2) = ((0 : ℕ) : ℤ) := by
    rw [r2.1 (c + 2) (by omega), w2.1 (c + 2) (by omega), htb]; regs; exact t2
  have td0 : td'.reg c = ((2 ^ dv : ℕ) : ℤ) := by
    rw [r2.1 c (by omega), w2.1 c (by omega), htb]; regs; exact t0
  have td3 : td'.reg (c + 3) = (i : ℤ) := by
    rw [r2.1 (c + 3) (by omega), w2.1 (c + 3) (by omega), htb]; regs; exact t3
  have td1 : td'.reg (c + 1) = t.reg (c + 1) := by
    rw [r2.1 (c + 1) (by omega), w2.1 (c + 1) (by omega), htb]; regs
  have hcost_irr := r3
  rw [hsz, Nat.add_sub_cancel] at hcost_irr
  have fd : Frm c (c + 28) t td' :=
    (((Frm.set (s := t) (lo := c) (hi := c + 28) (r := c + 4) (x := ((2 ^ dv + i : ℕ) : ℤ)) (by omega)
      (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega) |>.set' (by omega) (by omega) |>.trans
      (w2.mono (by omega) (by omega)) |>.trans (r2.mono (by omega) (by omega)))
  -- the record
  obtain ⟨te, ee, fe, e2', e0', e3', e1'⟩ : ∃ te : St, Ev td' (.ite (.reg (c + 8))
      (Prog.block [.mov (.reg (c + 2)) (.imm 1), .mov (.reg c) (.reg (c + 4))]) .skip) te (3 * uC Z) ∧
      Frm c (c + 28) td' te ∧ te.reg (c + 2) = ((if testF dv i then 1 else 0 : ℕ) : ℤ) ∧
      te.reg c = ((if testF dv i then 2 ^ dv + i else 2 ^ dv : ℕ) : ℤ) ∧ te.reg (c + 3) = td'.reg (c + 3) ∧
      te.reg (c + 1) = td'.reg (c + 1) := by
    by_cases hp : testF dv i = true
    · have hr : irrTest (2 ^ dv + i) = true := hp
      have em : Ev td' (Prog.block [.mov (.reg (c + 2)) (.imm 1), .mov (.reg c) (.reg (c + 4))])
          ((td'.setReg (c + 2) 1).setReg c ((2 ^ dv + i : ℕ) : ℤ)) (uC Z + (uC Z + 0)) :=
        (movZ Z rfl (by omega) (aok_lit 1 (by simp; omega))).seq ((movZ Z (by regs; exact td4) (by omega)
          (aok_reg (X := 2 ^ dv + i) (by omega) (by regs; exact td4) (by omega))).seq (Ev.skip _))
      have ei : Ev td' (.ite (.reg (c + 8)) (Prog.block [.mov (.reg (c + 2)) (.imm 1), .mov (.reg c) (.reg (c + 4))])
          .skip) ((td'.setReg (c + 2) 1).setReg c ((2 ^ dv + i : ℕ) : ℤ)) (uC Z + (uC Z + (uC Z + 0))) :=
        Ev.iteT (by omega) (by rw [r1, hr]; exact natAbs_cast_lt (by simp; omega)) (by rw [r1, hr]; norm_num) em
      refine ⟨_, ei.mono (by omega), (Frm.set (by omega) (by omega)).set' (le_refl c) (by omega), ?_, ?_, ?_, ?_⟩
      · regs; simp [hp]
      · regs; simp [hp]
      · regs
      · regs
    · have hp' : testF dv i = false := by simpa using hp
      have hr : irrTest (2 ^ dv + i) = false := hp'
      have ei : Ev td' (.ite (.reg (c + 8)) (Prog.block [.mov (.reg (c + 2)) (.imm 1), .mov (.reg c) (.reg (c + 4))])
          .skip) td' (uC Z + 0) := Ev.iteF (by omega) (by rw [r1, hr]; rfl) (Ev.skip td')
      refine ⟨td', ei.mono (by omega), Frm.refl _ _ _, ?_, ?_, rfl, rfl⟩
      · simp [hp', td2]
      · simp [hp', td0]
  have E : Ev t (findNew d c B) te (uC Z + (uC Z + (uC Z + (uC Z + 0))) + ((2 * (dv / 2 + 1) + 2) * uC Z +
      ((2 ^ (dv / 2 + 1) * ((dv + 1) * (16 * Bv + 16) + 4 * Bv + 13) + 3) * uC Z + (3 * uC Z + 0)))) :=
    e1.seq ((Ev.of w3).seq ((Ev.of hcost_irr).seq (ee.seq (Ev.skip _))))
  rw [E.1]
  refine ⟨fd.trans fe, by rw [e1', td1], by rw [e3', td3], e2', e0', E.2.trans ?_⟩
  have h1 : (2 * (dv / 2 + 1) + 2) * uC Z ≤ (dv + 4) * uC Z := Nat.mul_le_mul_right _ hcF
  generalize 2 ^ (dv / 2 + 1) * ((dv + 1) * (16 * Bv + 16) + 4 * Bv + 13) = Xc
  generalize uC Z = U at h1 ⊢
  have e1 : U + (U + (U + (U + 0))) + ((2 * (dv / 2 + 1) + 2) * U + ((Xc + 3) * U + (3 * U + 0))) =
      Xc * U + (2 * (dv / 2 + 1) + 2) * U + 10 * U := by ring
  have e2 : (Xc + dv + 14) * U = Xc * U + (dv + 4) * U + 10 * U := by ring
  rw [e1, e2]; omega

theorem findBody_spec {Z d c B dv Bv i : ℕ} (t : St) (hZ : 2 ≤ Z) (hd : d < 2 ^ Z) (hc : c + 28 < 2 ^ Z)
    (hB : B < 2 ^ Z) (hdw : d < c ∨ c + 28 ≤ d) (hBw : B < c ∨ c + 28 ≤ B) (td : t.reg d = (dv : ℤ))
    (tB : t.reg B = (Bv : ℤ)) (t1 : t.reg (c + 1) = ((2 ^ dv : ℕ) : ℤ)) (t3 : t.reg (c + 3) = (i : ℤ))
    (t2 : t.reg (c + 2) = ((if ffound dv i then 1 else 0 : ℕ) : ℤ)) (t0 : t.reg c = (fres dv i : ℤ))
    (hi : i < 2 ^ dv) (hdB : dv + 2 ≤ Bv) (hBZ : Bv + 2 ≤ Z) :
    Frm c (c + 28) t ((findBody d c B).run t).val ∧
      ((findBody d c B).run t).val.reg (c + 1) = t.reg (c + 1) ∧
      ((findBody d c B).run t).val.reg (c + 3) = ((i + 1 : ℕ) : ℤ) ∧
      ((findBody d c B).run t).val.reg (c + 2) = ((if ffound dv (i + 1) then 1 else 0 : ℕ) : ℤ) ∧
      ((findBody d c B).run t).val.reg c = (fres dv (i + 1) : ℤ) ∧
      ((findBody d c B).run t).cost ≤ cF dv Bv * uC Z := by
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  have hBz : 2 ^ Bv < 2 ^ Z := two_pow_lt (by omega)
  have hiZ : i + 1 < 2 ^ Z := by have := two_pow_le (show dv ≤ Bv by omega); omega
  obtain ⟨ta, ea, fa, a1, a3, a2, a0⟩ : ∃ ta : St, Ev t (.ite (.reg (c + 2)) .skip (findNew d c B)) ta
      ((2 ^ (dv / 2 + 1) * ((dv + 1) * (16 * Bv + 16) + 4 * Bv + 13) + dv + 15) * uC Z) ∧
      Frm c (c + 28) t ta ∧ ta.reg (c + 1) = t.reg (c + 1) ∧ ta.reg (c + 3) = (i : ℤ) ∧
      ta.reg (c + 2) = ((if ffound dv (i + 1) then 1 else 0 : ℕ) : ℤ) ∧ ta.reg c = (fres dv (i + 1) : ℤ) := by
    by_cases hf : ffound dv i = true
    · have ei : Ev t (.ite (.reg (c + 2)) .skip (findNew d c B)) t (uC Z + 0) :=
        Ev.iteT (by omega) (by rw [t2]; exact natAbs_cast_lt (lt_of_le_of_lt (b2n_le _) (by omega)))
          (by rw [t2, hf]; norm_num) (Ev.skip t)
      refine ⟨t, ei.mono ?_, Frm.refl _ _ _, rfl, t3, ?_, ?_⟩
      · calc uC Z + 0 = 1 * uC Z := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      · rw [t2, ffound_succ, hf]; rfl
      · rw [t0, fres_succ_found hf]
    · have hf' : ffound dv i = false := by simpa using hf
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := findNew_spec (Z := Z) (d := d) (c := c) (B := B) (dv := dv) (Bv := Bv)
        (i := i) t hZ hd hc hB hdw hBw td tB t1 t3 (by rw [t2, hf']; rfl) (by rw [t0, fres_not hf']) hi hdB hBZ
      have ei : Ev t (.ite (.reg (c + 2)) .skip (findNew d c B)) ((findNew d c B).run t).val
          (uC Z + (2 ^ (dv / 2 + 1) * ((dv + 1) * (16 * Bv + 16) + 4 * Bv + 13) + dv + 14) * uC Z) :=
        Ev.iteF (by omega) (by rw [t2, hf']; rfl) (Ev.of n6)
      refine ⟨_, ei.mono (le_of_eq (by ring)), n1, n2, n3, ?_, ?_⟩
      · rw [n4, ffound_succ, hf']; rfl
      · rw [n5, fres_succ_not hf']
  have e9 : Ev ta (.ins (.op .add (.reg (c + 3)) (.reg (c + 3)) (.imm 1))) (ta.setReg (c + 3) ((i + 1 : ℕ) : ℤ))
      (uC Z) :=
    opZ Z (by regs; rw [a3]; push_cast; ring) (by omega) (aok_reg (by omega) a3 (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt hiZ)
  have E : Ev t (findBody d c B) (ta.setReg (c + 3) ((i + 1 : ℕ) : ℤ))
      ((2 ^ (dv / 2 + 1) * ((dv + 1) * (16 * Bv + 16) + 4 * Bv + 13) + dv + 15) * uC Z + (uC Z + 0)) :=
    ea.seq (e9.seq (Ev.skip _))
  rw [E.1]
  refine ⟨fa.set' (by omega) (by omega), by regs; exact a1, by regs, by regs; exact a2, by regs; exact a0,
    E.2.trans (le_of_eq (by unfold cF; ring))⟩

theorem findIrrP_spec {Z d c B dv Bv : ℕ} (s : St) (hZ : 2 ≤ Z) (hd : d < 2 ^ Z) (hc : c + 28 < 2 ^ Z)
    (hB : B < 2 ^ Z) (hdw : d < c ∨ c + 28 ≤ d) (hBw : B < c ∨ c + 28 ≤ B) (hdv : s.reg d = (dv : ℤ))
    (hBv : s.reg B = (Bv : ℤ)) (hdB : dv + 2 ≤ Bv) (hBZ : Bv + 2 ≤ Z) :
    ((findIrrP d c B).run s).val.reg c = (findIrr dv : ℤ) ∧ Frm c (c + 28) s ((findIrrP d c B).run s).val ∧
      ((findIrrP d c B).run s).cost ≤ (2 * dv + 6 + 2 ^ dv * (cF dv Bv + 1)) * uC Z := by
  have hBz : 2 ^ Bv < 2 ^ Z := two_pow_lt (by omega)
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  have hPZ : 2 ^ dv < 2 ^ Z := two_pow_lt (by omega)
  obtain ⟨w1, w2, w3⟩ := pw2P_spec (Z := Z) (k := d) (r := c + 1) (K := dv) s (by omega) (by omega) hd (by omega)
    hdv (by omega)
  set s1 := ((pw2P d (c + 1)).run s).val with hs1
  have E1 : Ev s1 (Prog.block [.mov (.reg c) (.reg (c + 1)), .mov (.reg (c + 2)) (.imm 0), .mov (.reg (c + 3)) (.imm 0)])
      (((s1.setReg c ((2 ^ dv : ℕ) : ℤ)).setReg (c + 2) ((0 : ℕ) : ℤ)).setReg (c + 3) ((0 : ℕ) : ℤ))
      (uC Z + (uC Z + (uC Z + 0))) :=
    (movZ Z (by regs; exact w1) (by omega) (aok_reg (by omega) w1 hPZ)).seq ((movZ Z rfl (by omega)
      (aok_lit 0 (by simp))).seq ((movZ Z rfl (by omega) (aok_lit 0 (by simp))).seq (Ev.skip _)))
  set s2 := ((s1.setReg c ((2 ^ dv : ℕ) : ℤ)).setReg (c + 2) ((0 : ℕ) : ℤ)).setReg (c + 3) ((0 : ℕ) : ℤ) with hs2
  let I : ℕ → St → Prop := fun m t => Frm c (c + 28) s t ∧ t.reg (c + 1) = ((2 ^ dv : ℕ) : ℤ) ∧
    t.reg (c + 3) = ((2 ^ dv - m : ℕ) : ℤ) ∧
    t.reg (c + 2) = ((if ffound dv (2 ^ dv - m) then 1 else 0 : ℕ) : ℤ) ∧ t.reg c = (fres dv (2 ^ dv - m) : ℤ)
  have hst : ∀ m t, m < 2 ^ dv → I (m + 1) t →
      I m ((findBody d c B).run t).val ∧ ((findBody d c B).run t).cost ≤ cF dv Bv * uC Z := by
    intro m t hm ⟨hfr, h1, h3, h2, h0⟩
    obtain ⟨b1, b11, b2, b3, b4, b5⟩ := findBody_spec (Z := Z) (d := d) (c := c) (B := B) (dv := dv) (Bv := Bv)
      (i := 2 ^ dv - (m + 1)) t hZ hd hc hB hdw hBw (by rw [hfr.1 d (by omega)]; exact hdv)
      (by rw [hfr.1 B (by omega)]; exact hBv) h1 h3 h2 h0 (by omega) hdB hBZ
    have e : 2 ^ dv - (m + 1) + 1 = 2 ^ dv - m := by omega
    rw [e] at b2 b3 b4
    exact ⟨⟨hfr.trans b1, by rw [b11]; exact h1, b2, b3, b4⟩, b5⟩
  have hI : I (2 ^ dv) s2 := by
    refine ⟨((w2.mono (by omega) (by omega)).set' (le_refl c) (by omega)).set' (by omega) (by omega) |>.set'
      (by omega) (by omega), by rw [hs2]; regs; exact w1, by rw [hs2, Nat.sub_self]; regs, ?_, ?_⟩
    · rw [hs2, Nat.sub_self, ffound_zero]; regs; rfl
    · rw [hs2, Nat.sub_self, fres_zero]; regs
  obtain ⟨⟨hfr, -, -, -, h0⟩, hcost⟩ := rep_spec (k := c + 1) I s2 (by omega) (by omega) (by rw [hs2]; regs; exact w1) hPZ hst hI
  rw [Nat.sub_zero, ← findIrr_eq_fres] at h0
  have E : Ev s (findIrrP d c B) ((Prog.rep (.reg (c + 1)) (findBody d c B)).run s2).val
      ((2 * dv + 2) * uC Z + (uC Z + (uC Z + (uC Z + 0))) + (uC Z + 2 ^ dv * (uC Z + cF dv Bv * uC Z))) :=
    ((Ev.of w3).seq E1).seq (Ev.of hcost)
  rw [E.1]
  exact ⟨h0, hfr, E.2.trans (le_of_eq (by ring))⟩

end W1y

end IBC

end LinearQuerySynthesis
