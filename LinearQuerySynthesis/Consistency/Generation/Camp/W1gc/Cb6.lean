import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TAE
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.Bound
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb5

set_option autoImplicit false

/-!
**`cg_spec`**: see `Cb5.lean` for the plan; the result registers: `B + 73 = oc 0`, `B + 32 = nC`,
`B + 91 = wim`, `B + 92 = wrR`, `B + 93 = wiR`, `B + 94 = wre - one`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

/-- **The global phase.** -/
def cgP (PR : ℕ → ℕ → ℕ → Prog) (g B : ℕ) : Prog := Prog.seqs [
  .ins (.mov (.reg (B + 40)) (.reg B)), .ins (.mov (.reg (B + 41)) (.reg (B + 1))),
  .ins (.mov (.reg (B + 42)) (.reg (B + 2))), .ins (.mov (.reg (B + 43)) (.reg (B + 3))),
  .ins (.mov (.reg (B + 44)) (.reg (B + 4))), .ins (.mov (.reg (B + 45)) (.reg (B + 5))),
  .ins (.mov (.reg (B + 46)) (.reg (B + 15))), .ins (.mov (.reg (B + 47)) (.reg (B + 6))),
  evPL (B + 40) 7 (B + 47) (B + 128) (B + 64) cgE,
  wrRegs g (B + 12) (B + 64) 8,
  .ins (.mov (.reg (B + 14)) (.reg (B + 72))), powW (g + 2) (B + 12) (B + 13) (B + 14),
  .ins (.mov (.reg (B + 48)) (.reg (B + 74))), .ins (.mov (.reg (B + 49)) (.reg (B + 75))), PR (B + 48) (g + 6) (g + 10),
  .ins (.mov (.reg (B + 48)) (.reg (B + 76))), .ins (.mov (.reg (B + 49)) (.reg (B + 77))), PR (B + 48) (g + 3) (g + 7),
  .ins (.mov (.reg (B + 12)) (.reg (B + 80))), .ins (.mov (.reg (B + 90)) (.idx (g + 3) (B + 12))),
  .ins (.mov (.reg (B + 91)) (.idx (g + 7) (B + 12))), .ins (.mov (.reg (B + 14)) (.reg (B + 82))),
  clrW (g + 3) (B + 12) (B + 14), clrW (g + 7) (B + 12) (B + 14),
  .ins (.mov (.reg (B + 48)) (.reg (B + 78))), .ins (.mov (.reg (B + 49)) (.reg (B + 75))), PR (B + 48) (g + 3) (g + 7),
  .ins (.mov (.reg (B + 12)) (.reg (B + 79))), .ins (.mov (.reg (B + 92)) (.idx (g + 3) (B + 12))),
  .ins (.mov (.reg (B + 93)) (.idx (g + 7) (B + 12))), .ins (.mov (.reg (B + 14)) (.reg (B + 81))),
  clrW (g + 3) (B + 12) (B + 14), clrW (g + 7) (B + 12) (B + 14),
  .ins (.op .sub (.reg (B + 94)) (.reg (B + 90)) (.reg (B + 84))),
  .ins (.mov (.reg (B + 32)) (.reg (B + 15)))]

/-- The registers written by the global phase. -/
def Wcg (B j : ℕ) : Prop := (B + 12 ≤ j ∧ j ≤ B + 14) ∨ j = B + 32 ∨ (B + 40 ≤ j ∧ j ≤ B + 94)

/-- The time of the global phase. -/
def ccg (n p Y KR : ℕ) : ℕ :=
  20 * (2 * ((Y + ZT n p) + ZT n p + 1)) + 8 * (AE.opsL cgE + cgE.length) * AE.opC (ZT n p) * cB Y +
    8 * (7 * ((Y + ZT n p) + ZT n p + 1)) + 4 * (5 * ((Y + ZT n p) + ZT n p + 1)) +
    (4 * ((Y + ZT n p) + ZT n p + 1) + 2 * (Y + ZT n p) + 2 +
      WCT.BW n p (RS.rCh n p) * (cB (Y + ZT n p) + (12 * ((Y + ZT n p) + ZT n p + 1) + 2 * cB (ZT n p)))) +
    KR * ((Prm.bB n p + Prm.prec n p + 1) ^ 3 * (Nat.log 2 (Prm.bB n p + Prm.prec n p + 1) + 1)) * cB Y +
    KR * ((AddrC.eK n p + Bin.PrmB.bZ n p + 1) ^ 3 * (Nat.log 2 (AddrC.eK n p + Bin.PrmB.bZ n p + 1) + 1)) * cB Y +
    KR * ((Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1) ^ 3 *
      (Nat.log 2 (Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1) + 1)) * cB Y +
    4 * (2 * ((Y + ZT n p) + (Y + ZT n p) + 1) + 2 * (Y + ZT n p) + 2 +
      ZT n p * (cB (Y + ZT n p) + (10 * ((Y + ZT n p) + (Y + ZT n p) + 1) + cB (Y + ZT n p)))) +
    (3 * ((Y + ZT n p) + ZT n p + 1) + cB (ZT n p))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **The global phase meets its specification.** -/
theorem cg_spec (PR : ℕ → ℕ → ℕ → Prog) (KR : ℕ) (hPR : RootTabWS PR KR) (g B Y n p : ℕ)
    (hY : B + 2 * g + 128 + ScC < 2 ^ Y) (s : St) (hA : AtomsAt s B (asT n p) (B + 6) (ZT n p))
    (h15 : s.reg (B + 15) = (WireC.iB n p (RS.rCh n p) (Prm.J n) : ℤ))
    (h0 : ∀ A, A = g ∨ A = g + 2 ∨ A = g + 3 ∨ A = g + 6 ∨ A = g + 7 ∨ A = g + 10 → ∀ i, s.arr A i = 0) :
    ((∀ i, ((cgP PR g B).run s).val.arr g i = ((WCT.prmG n p (RS.rCh n p)).getD i 0 : ℤ)) ∧
      (∀ i, ((cgP PR g B).run s).val.arr (g + 2) i = (AsmT.powL (WCT.BW n p (RS.rCh n p))).getD i 0) ∧
      (∀ i, ((cgP PR g B).run s).val.arr (g + 3) i = 0) ∧ (∀ i, ((cgP PR g B).run s).val.arr (g + 7) i = 0) ∧
      (∀ i, ((cgP PR g B).run s).val.arr (g + 6) i = (AsmT.rreL (Prm.prec n p) (Prm.bB n p)).getD i 0) ∧
      (∀ i, ((cgP PR g B).run s).val.arr (g + 10) i = (AsmT.rimL (Prm.prec n p) (Prm.bB n p)).getD i 0) ∧
      (∀ A, A ≠ g → A ≠ g + 2 → A ≠ g + 3 → A ≠ g + 6 → A ≠ g + 7 → A ≠ g + 10 →
        ((cgP PR g B).run s).val.arr A = s.arr A) ∧
      ((cgP PR g B).run s).val.reg (B + 73) = (WireC.oc n p (RS.rCh n p) 0 : ℤ) ∧
      ((cgP PR g B).run s).val.reg (B + 32) = (WireC.iB n p (RS.rCh n p) (Prm.J n) : ℤ) ∧
      ((cgP PR g B).run s).val.reg (B + 91) = ClC.CPar.wim (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) ∧
      ((cgP PR g B).run s).val.reg (B + 92) = WireT.wrR n p (RS.rCh n p) ∧
      ((cgP PR g B).run s).val.reg (B + 93) = WireT.wiR n p (RS.rCh n p) ∧
      ((cgP PR g B).run s).val.reg (B + 94) =
        ClC.CPar.wre (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) - 2 ^ Bin.PrmB.bZ n p ∧
      (∀ j, j < B + 128 → ¬ Wcg B j → ((cgP PR g B).run s).val.reg j = s.reg j) ∧
      ((cgP PR g B).run s).val.out = s.out) ∧
      ((cgP PR g B).run s).cost ≤ ccg n p Y KR := by
  rw [show cgP PR g B = Prog.seqs [
    .ins (.mov (.reg (B + 40)) (.reg B)), .ins (.mov (.reg (B + 41)) (.reg (B + 1))),
    .ins (.mov (.reg (B + 42)) (.reg (B + 2))), .ins (.mov (.reg (B + 43)) (.reg (B + 3))),
    .ins (.mov (.reg (B + 44)) (.reg (B + 4))), .ins (.mov (.reg (B + 45)) (.reg (B + 5))),
    .ins (.mov (.reg (B + 46)) (.reg (B + 15))), .ins (.mov (.reg (B + 47)) (.reg (B + 6))),
    evPL (B + 40) 7 (B + 47) (B + 128) (B + 64) cgE,
    wrRegs g (B + 12) (B + 64) 8,
    .ins (.mov (.reg (B + 14)) (.reg (B + 72))), powW (g + 2) (B + 12) (B + 13) (B + 14),
    .ins (.mov (.reg (B + 48)) (.reg (B + 74))), .ins (.mov (.reg (B + 49)) (.reg (B + 75))), PR (B + 48) (g + 6) (g + 10),
    .ins (.mov (.reg (B + 48)) (.reg (B + 76))), .ins (.mov (.reg (B + 49)) (.reg (B + 77))), PR (B + 48) (g + 3) (g + 7),
    .ins (.mov (.reg (B + 12)) (.reg (B + 80))), .ins (.mov (.reg (B + 90)) (.idx (g + 3) (B + 12))),
    .ins (.mov (.reg (B + 91)) (.idx (g + 7) (B + 12))), .ins (.mov (.reg (B + 14)) (.reg (B + 82))),
    clrW (g + 3) (B + 12) (B + 14), clrW (g + 7) (B + 12) (B + 14),
    .ins (.mov (.reg (B + 48)) (.reg (B + 78))), .ins (.mov (.reg (B + 49)) (.reg (B + 75))), PR (B + 48) (g + 3) (g + 7),
    .ins (.mov (.reg (B + 12)) (.reg (B + 79))), .ins (.mov (.reg (B + 92)) (.idx (g + 3) (B + 12))),
    .ins (.mov (.reg (B + 93)) (.idx (g + 7) (B + 12))), .ins (.mov (.reg (B + 14)) (.reg (B + 81))),
    clrW (g + 3) (B + 12) (B + 14), clrW (g + 7) (B + 12) (B + 14),
    .ins (.op .sub (.reg (B + 94)) (.reg (B + 90)) (.reg (B + 84))),
    .ins (.mov (.reg (B + 32)) (.reg (B + 15)))] from rfl]
  obtain ⟨hBW, hpb, hzb, hbb⟩ := cg_bounds n p
  have h3 := bB_ge n p
  have hK3 := eK_ge n p
  set Z := ZT n p with hZdef
  have hZe : Z = 1048576 * (n + p + 1) + 2 := by rw [hZdef]; unfold ZT; simp only [pow_one]
  set Yw := Y + Z with hYw
  have hYle : ∀ x, x < 2 ^ Y → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hZle : ∀ x, x < 2 ^ Z → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR : ∀ j, j ≤ 128 + ScC → B + j < 2 ^ Yw := fun j hj => hYle _ (by omega)
  have hG : ∀ j, j ≤ 10 → g + j < 2 ^ Yw := fun j hj => hYle _ (by omega)
  have hZpow : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hYw1 : 1 ≤ Yw := by omega
  have cast_lt : ∀ {x : ℕ}, x < 2 ^ Z → ((x : ℕ) : ℤ).natAbs < 2 ^ Z := fun h => natAbs_cast_lt h
  have hgv := gv_lt n p
  have hA0 := hA.1
  -- steps 1 to 8: the global atoms
  have sv : ∀ i < 6, s.reg (B + i) = ((asT n p).getD i 0 : ℤ) := fun i hi => hA0 i (by simp [asT]; omega)
  have sZ : s.reg (B + 6) = Z := hA.2
  have hasT : ∀ i, (asT n p).getD i 0 < 2 ^ Z := by
    intro i
    have hr := _root_.LinearQuerySynthesis.IBC.W12m.rCh_le n p
    have hJ := Prm.J_le n
    have hd := (Prm.ok n 0).hd0'
    have hs := _root_.LinearQuerySynthesis.IBC.W12m.s1_le n
    rcases i with _ | _ | _ | _ | _ | _ | i <;>
      simp only [asT, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    · exact lt_of_le_of_lt (by omega : n ≤ Z) hZpow
    · exact lt_of_le_of_lt (by omega : p ≤ Z) hZpow
    · exact lt_of_le_of_lt (by omega : RS.rCh n p ≤ Z) hZpow
    · exact lt_of_le_of_lt (by omega : Prm.J n ≤ Z) hZpow
    · exact lt_of_le_of_lt (by omega : Prm.d₀ n ≤ Z) hZpow
    · exact lt_of_le_of_lt hs (Nat.pow_lt_pow_right (by norm_num) (by omega))
    · exact Nat.two_pow_pos _
  have mv : ∀ (d r : ℕ) (u : St) (x : ℤ), d ≤ 128 + ScC → r ≤ 128 + ScC → u.reg (B + r) = x → x.natAbs < 2 ^ Z →
      ((Prog.ins (.mov (.reg (B + d)) (.reg (B + r)))).run u).val = u.setReg (B + d) x ∧
      ((Prog.ins (.mov (.reg (B + d)) (.reg (B + r)))).run u).cost ≤ 2 * (Yw + Z + 1) := fun d r u x hd hr hx hxZ => by
    obtain ⟨a1, a2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + d) (B + r) Yw Z (hR d hd) (hR r hr) u (by rw [hx]; exact hxZ)
    exact ⟨by rw [a1, hx], a2⟩
  obtain ⟨e1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 40) B Yw Z (hR 40 (by omega)) (by have := hR 0 (by omega); simpa using this) s
    (by have := sv 0 (by omega); simp only [add_zero] at this; rw [this]; exact cast_lt (hasT 0))
  set s1 := s.setReg (B + 40) (s.reg B) with hs1
  obtain ⟨e2, c2⟩ := mv 41 1 s1 ((asT n p).getD 1 0 : ℤ) (by omega) (by omega) (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact sv 1 (by omega))
    (cast_lt (hasT 1))
  set s2 := s1.setReg (B + 41) ((asT n p).getD 1 0 : ℤ) with hs2
  obtain ⟨e3, c3⟩ := mv 42 2 s2 ((asT n p).getD 2 0 : ℤ) (by omega) (by omega)
    (by rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]; exact sv 2 (by omega))
    (cast_lt (hasT 2))
  set s3 := s2.setReg (B + 42) ((asT n p).getD 2 0 : ℤ) with hs3
  have k3 : ∀ j, j < B + 40 → s3.reg j = s.reg j := fun j hj => by
    rw [hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]
  obtain ⟨e4, c4⟩ := mv 43 3 s3 ((asT n p).getD 3 0 : ℤ) (by omega) (by omega) (by rw [k3 _ (by omega)]; exact sv 3 (by omega))
    (cast_lt (hasT 3))
  set s4 := s3.setReg (B + 43) ((asT n p).getD 3 0 : ℤ) with hs4
  obtain ⟨e5, c5⟩ := mv 44 4 s4 ((asT n p).getD 4 0 : ℤ) (by omega) (by omega)
    (by rw [hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k3 _ (by omega)]; exact sv 4 (by omega)) (cast_lt (hasT 4))
  set s5 := s4.setReg (B + 44) ((asT n p).getD 4 0 : ℤ) with hs5
  obtain ⟨e6, c6⟩ := mv 45 5 s5 ((asT n p).getD 5 0 : ℤ) (by omega) (by omega)
    (by rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k3 _ (by omega)]
        exact sv 5 (by omega)) (cast_lt (hasT 5))
  set s6 := s5.setReg (B + 45) ((asT n p).getD 5 0 : ℤ) with hs6
  have k6 : ∀ j, j < B + 40 → s6.reg j = s.reg j := fun j hj => by
    rw [hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      k3 j hj]
  have hnC : WireC.iB n p (RS.rCh n p) (Prm.J n) < 2 ^ Z := lt_Z n p _ 397 (_root_.LinearQuerySynthesis.IBC.W12n.iB_le n p _ le_rfl) (by norm_num)
  obtain ⟨e7, c7⟩ := mv 46 15 s6 ((WireC.iB n p (RS.rCh n p) (Prm.J n) : ℕ) : ℤ) (by omega) (by omega) (by rw [k6 _ (by omega), h15]) (cast_lt hnC)
  set s7 := s6.setReg (B + 46) ((WireC.iB n p (RS.rCh n p) (Prm.J n) : ℕ) : ℤ) with hs7
  obtain ⟨e8, c8⟩ := mv 47 6 s7 ((Z : ℕ) : ℤ) (by omega) (by omega)
    (by rw [hs7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k6 _ (by omega), sZ]) (cast_lt hZpow)
  set s8 := s7.setReg (B + 47) ((Z : ℕ) : ℤ) with hs8
  have A8 : AtomsAt s8 (B + 40) (asG n p) (B + 47) Z := by
    refine ⟨fun i hi => ?_, by rw [hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]⟩
    simp only [asG, List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, add_zero, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
      have := sv 0 (by omega); simp only [add_zero] at this; rw [this]; rfl
    · rw [hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
  have k8 : ∀ j, j < B + 40 → s8.reg j = s.reg j := fun j hj => by
    rw [hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k6 j hj]
  have k8' : ∀ j, (j < B + 40 ∨ B + 47 < j) → s8.reg j = s.reg j := fun j hj => by
    rw [hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]
  have a8 : s8.arr = s.arr := rfl
  -- step 9: the global numbers
  have hscL : scrL cgE ≤ ScC := by unfold scrL ScC; omega
  obtain ⟨⟨f9a, f9b, f9c, f9d⟩, c9⟩ := evPL_spec (B + 40) 7 (B + 47) (B + 128) (asG n p) Z Y rfl (by omega)
    (by omega) (two_le_ZT n p) cgE (B + 64) (by rw [cgE_length]; omega) (Or.inr (by omega)) (Or.inl (by omega))
    (cgE_lt n p) (by omega) s8 A8
  generalize hs9 : ((evPL (B + 40) 7 (B + 47) (B + 128) (B + 64) cgE).run s8).val = s9 at f9a f9b f9c f9d
  have r9 : ∀ j < 25, s9.reg (B + 64 + j) = (gv n p j : ℤ) := fun j hj => f9a j (by rw [cgE_length]; exact hj)
  have k9 : ∀ j, (j < B + 64 ∨ B + 89 ≤ j) → j < B + 128 → s9.reg j = s8.reg j := fun j h1 h2 =>
    f9b j (by rw [cgE_length]; exact h1) (Or.inl h2)
  -- step 10: prmG into array g
  have hBg : ∀ j, j < 25 → (gv n p j : ℕ) < 2 ^ Z := fun j _ => hgv j
  obtain ⟨w1, w2, w3, w4, w5, c10⟩ := wrRegs_spec g (B + 12) (B + 64) Yw Z (hG 0 (by omega)) (hR 12 (by omega)) 8 s9
    (fun i _ => by omega) (le_of_lt (hR 72 (by omega))) (by have : 8 < 2 ^ Z := lt_of_le_of_lt (by omega) hZpow; omega)
    (by have : 8 < 2 ^ Yw := hZle _ (lt_of_le_of_lt (by omega) hZpow); omega)
    (fun i hi => by rw [r9 i (by omega)]; exact cast_lt (hgv i))
  generalize hs10 : ((wrRegs g (B + 12) (B + 64) 8).run s9).val = s10 at w1 w2 w3 w4 w5
  have eg : ∀ i, s10.arr g i = ((WCT.prmG n p (RS.rCh n p)).getD i 0 : ℤ) := by
    intro i
    by_cases hi : i < 8
    · rw [w1 i hi, r9 i (by omega), gv_prmG n p i hi]
    · rw [w2 i (by omega), f9c, a8, h0 g (Or.inl rfl) i,
        List.getD_eq_default _ _ (by rw [prmG_length]; omega)]; rfl
  have r10 : ∀ j < 25, s10.reg (B + 64 + j) = (gv n p j : ℤ) := fun j hj => by
    rw [w4 _ (by omega), r9 j hj]
  -- the value of a global number in a register
  have gvt : ∀ k, gv n p (8 + k) = ([WCT.BW n p (RS.rCh n p), WireC.oc n p (RS.rCh n p) 0, Prm.prec n p,
      Prm.bB n p, Bin.PrmB.bZ n p, AddrC.eK n p, CfB.bP (RS.rCh n p) (Prm.bB n p), Prm.bB n p - 3, AddrC.eK n p - 3,
      Prm.bB n p - 1, AddrC.eK n p - 1, Prm.J n + 1, 2 ^ Bin.PrmB.bZ n p, 2 ^ WCT.BW n p (RS.rCh n p),
      2 ^ (Prm.bB n p + Prm.prec n p + 1), 2 ^ (AddrC.eK n p + Bin.PrmB.bZ n p + 1),
      2 ^ (Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1)] : List ℕ).getD k 0 := gv_tail n p
  -- the registers written after step 9 avoid B + 64 … B + 88
  -- step 11, 12: powers into g + 2
  obtain ⟨e11, c11⟩ := mv 14 72 s10 ((WCT.BW n p (RS.rCh n p) : ℕ) : ℤ) (by omega) (by omega)
    (by rw [show B + 72 = B + 64 + 8 by omega, r10 8 (by omega), show 8 = 8 + 0 from rfl, gvt]; rfl)
    (cast_lt (lt_of_lt_of_le hBW hZpow.le))
  set s11 := s10.setReg (B + 14) ((WCT.BW n p (RS.rCh n p) : ℕ) : ℤ) with hs11
  obtain ⟨q12a, q12b, q12c, q12d, c12⟩ := powW_spec (g + 2) (B + 12) (B + 13) (B + 14) Yw Z (WCT.BW n p (RS.rCh n p))
    (by omega) (by omega) (by omega) (hG 2 (by omega)) (hR 12 (by omega)) (hR 13 (by omega)) (hR 14 (by omega))
    (hZle _ (lt_of_lt_of_le hBW hZpow.le)) hBW hYw1 s11
    (fun i => by rw [hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, w3 _ (by omega), f9c, a8, h0 _ (by omega) i]) (by rw [hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
  generalize hs12 : ((powW (g + 2) (B + 12) (B + 13) (B + 14)).run s11).val = s12 at q12a q12b q12c q12d
  have r12 : ∀ j < 25, s12.reg (B + 64 + j) = (gv n p j : ℤ) := fun j hj => by
    rw [q12c _ (by omega) (by omega), hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r10 j hj]
  -- steps 13 to 15: the root tables at precision prec
  have gget : ∀ (u : St) (k : ℕ), (∀ j < 25, u.reg (B + 64 + j) = (gv n p j : ℤ)) → k < 17 →
      u.reg (B + 72 + k) = (gv n p (8 + k) : ℤ) := fun u k hu hk => by
    rw [show B + 72 + k = B + 64 + (8 + k) by omega, hu _ (by omega)]
  obtain ⟨e13, c13⟩ := mv 48 74 s12 ((Prm.prec n p : ℕ) : ℤ) (by omega) (by omega)
    (by rw [show B + 74 = B + 72 + 2 by omega, gget s12 2 r12 (by omega), gvt]; rfl)
    (cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s13 := s12.setReg (B + 48) ((Prm.prec n p : ℕ) : ℤ) with hs13
  obtain ⟨e14, c14⟩ := mv 49 75 s13 ((Prm.bB n p : ℕ) : ℤ) (by omega) (by omega)
    (by rw [hs13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), show B + 75 = B + 72 + 3 by omega, gget s12 3 r12 (by omega), gvt]; rfl)
    (cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s14 := s13.setReg (B + 49) ((Prm.bB n p : ℕ) : ℤ) with hs14
  have a14 : ∀ A, A ≠ g → A ≠ g + 2 → s14.arr A = s.arr A := fun A h1 h2 => by
    rw [hs14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, q12b A h2, hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, w3 A h1, f9c, a8]
  obtain ⟨⟨p15a, p15b, p15c, p15d, p15e⟩, c15⟩ := hPR (B + 48) (g + 6) (g + 10) Y (by omega) (by omega)
    (Prm.prec n p) (Prm.bB n p) s14
    ⟨by rw [hs14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same],
      by rw [show B + 48 + 1 = B + 49 by omega, hs14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same],
      fun i => by rw [a14 _ (by omega) (by omega), h0 _ (by omega) i],
      fun i => by rw [a14 _ (by omega) (by omega), h0 _ (by omega) i]⟩
  generalize hs15 : ((PR (B + 48) (g + 6) (g + 10)).run s14).val = s15 at p15a p15b p15c p15d p15e
  have r15 : ∀ j < 25, s15.reg (B + 64 + j) = (gv n p j : ℤ) := fun j hj => by
    rw [p15c _ (Or.inr (by omega)), hs14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r12 j hj]
  -- steps 16 to 18: the root tables at precision bZ
  obtain ⟨e16, c16⟩ := mv 48 76 s15 ((Bin.PrmB.bZ n p : ℕ) : ℤ) (by omega) (by omega)
    (by rw [show B + 76 = B + 72 + 4 by omega, gget s15 4 r15 (by omega), gvt]; rfl)
    (cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s16 := s15.setReg (B + 48) ((Bin.PrmB.bZ n p : ℕ) : ℤ) with hs16
  obtain ⟨e17, c17⟩ := mv 49 77 s16 ((AddrC.eK n p : ℕ) : ℤ) (by omega) (by omega)
    (by rw [hs16, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), show B + 77 = B + 72 + 5 by omega, gget s15 5 r15 (by omega), gvt]; rfl)
    (cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s17 := s16.setReg (B + 49) ((AddrC.eK n p : ℕ) : ℤ) with hs17
  have a17 : ∀ A, A ≠ g → A ≠ g + 2 → A ≠ g + 6 → A ≠ g + 10 → s17.arr A = s.arr A := fun A h1 h2 h6 h10 => by
    rw [hs17, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs16, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, p15d A h6 h10, a14 A h1 h2]
  obtain ⟨⟨p18a, p18b, p18c, p18d, p18e⟩, c18⟩ := hPR (B + 48) (g + 3) (g + 7) Y (by omega) (by omega)
    (Bin.PrmB.bZ n p) (AddrC.eK n p) s17
    ⟨by rw [hs17, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs16, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same],
      by rw [show B + 48 + 1 = B + 49 by omega, hs17, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same],
      fun i => by rw [a17 _ (by omega) (by omega) (by omega) (by omega), h0 _ (by omega) i],
      fun i => by rw [a17 _ (by omega) (by omega) (by omega) (by omega), h0 _ (by omega) i]⟩
  generalize hs18 : ((PR (B + 48) (g + 3) (g + 7)).run s17).val = s18 at p18a p18b p18c p18d p18e
  have r18 : ∀ j < 25, s18.reg (B + 64 + j) = (gv n p j : ℤ) := fun j hj => by
    rw [p18c _ (Or.inr (by omega)), hs17, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs16, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r15 j hj]
  -- steps 19 to 21: wre, wim
  have hidxK : AddrC.eK n p - 3 < 2 ^ Yw := hZle _ (lt_of_le_of_lt (by omega) hZpow)
  obtain ⟨hwre, hwim⟩ := wre_lt n p
  have hbZ2 : 2 ^ (Bin.PrmB.bZ n p + 2) + 1 ≤ 2 ^ Z := by
    have : 2 ^ (Bin.PrmB.bZ n p + 2) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨e19, c19⟩ := mv 12 80 s18 ((AddrC.eK n p - 3 : ℕ) : ℤ) (by omega) (by omega)
    (by rw [show B + 80 = B + 72 + 8 by omega, gget s18 8 r18 (by omega), gvt]; rfl)
    (cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s19 := s18.setReg (B + 12) ((AddrC.eK n p - 3 : ℕ) : ℤ) with hs19
  have g20 : s19.arr (g + 3) (AddrC.eK n p - 3) = ClC.CPar.wre (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) := by
    rw [hs19, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, p18a, wre_eq]
  obtain ⟨e20, c20⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rdA_spec (B + 90) (g + 3) (B + 12) Yw Z (hR 90 (by omega)) (hG 3 (by omega)) (hR 12 (by omega))
    s19 (AddrC.eK n p - 3) (by rw [hs19, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]) hidxK (by rw [g20]; omega)
  set s20 := s19.setReg (B + 90) (s19.arr (g + 3) (AddrC.eK n p - 3)) with hs20
  have g21 : s20.arr (g + 7) (AddrC.eK n p - 3) = ClC.CPar.wim (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) := by
    rw [hs20, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs19, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, p18b, wim_eq]
  obtain ⟨e21, c21⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rdA_spec (B + 91) (g + 7) (B + 12) Yw Z (hR 91 (by omega)) (hG 7 (by omega)) (hR 12 (by omega))
    s20 (AddrC.eK n p - 3) (by rw [hs20, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs19, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]) hidxK
    (by rw [g21]; omega)
  set s21 := s20.setReg (B + 91) (s20.arr (g + 7) (AddrC.eK n p - 3)) with hs21
  have r21 : ∀ j < 25, s21.reg (B + 64 + j) = (gv n p j : ℤ) := fun j hj => by
    rw [hs21, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs20, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs19, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      r18 j hj]
  -- steps 22 to 24: clear g + 3, g + 7
  obtain ⟨e22, c22⟩ := mv 14 82 s21 ((AddrC.eK n p - 1 : ℕ) : ℤ) (by omega) (by omega)
    (by rw [show B + 82 = B + 72 + 10 by omega, gget s21 10 r21 (by omega), gvt]; rfl)
    (cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s22 := s21.setReg (B + 14) ((AddrC.eK n p - 1 : ℕ) : ℤ) with hs22
  have hlenK : AddrC.eK n p - 1 + 1 < 2 ^ Yw := hZle _ (lt_of_le_of_lt (by omega) hZpow)
  obtain ⟨k23a, k23b, k23c, k23d, c23⟩ := clrW_spec (g + 3) (B + 12) (B + 14) Yw (AddrC.eK n p - 1) (by omega)
    (hG 3 (by omega)) (hR 12 (by omega)) (hR 14 (by omega)) hlenK hYw1 s22 (by rw [hs22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
  generalize hs23 : ((clrW (g + 3) (B + 12) (B + 14)).run s22).val = s23 at k23a k23b k23c k23d
  obtain ⟨k24a, k24b, k24c, k24d, c24⟩ := clrW_spec (g + 7) (B + 12) (B + 14) Yw (AddrC.eK n p - 1) (by omega)
    (hG 7 (by omega)) (hR 12 (by omega)) (hR 14 (by omega)) hlenK hYw1 s23
    (by rw [k23c _ (by omega), hs22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
  generalize hs24 : ((clrW (g + 7) (B + 12) (B + 14)).run s23).val = s24 at k24a k24b k24c k24d
  have arr21 : s21.arr = s18.arr := by rw [hs21, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs20, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs19, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  have z24a : ∀ i, s24.arr (g + 3) i = 0 := fun i => by
    rw [k24b _ (by omega), k23a]
    by_cases hi : i < AddrC.eK n p - 1
    · rw [itT hi]
    · rw [itF hi, hs22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, arr21, p18a, rreL_len_zero _ _ _ (by omega)]
  have z24b : ∀ i, s24.arr (g + 7) i = 0 := fun i => by
    rw [k24a]
    by_cases hi : i < AddrC.eK n p - 1
    · rw [itT hi]
    · rw [itF hi, k23b _ (by omega), hs22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, arr21, p18b, rimL_len_zero _ _ _ (by omega)]
  have r24 : ∀ j < 25, s24.reg (B + 64 + j) = (gv n p j : ℤ) := fun j hj => by
    rw [k24c _ (by omega), k23c _ (by omega), hs22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r21 j hj]
  -- steps 25 to 27: the root tables at precision bP
  obtain ⟨e25, c25⟩ := mv 48 78 s24 ((CfB.bP (RS.rCh n p) (Prm.bB n p) : ℕ) : ℤ) (by omega) (by omega)
    (by rw [show B + 78 = B + 72 + 6 by omega, gget s24 6 r24 (by omega), gvt]; rfl)
    (cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s25 := s24.setReg (B + 48) ((CfB.bP (RS.rCh n p) (Prm.bB n p) : ℕ) : ℤ) with hs25
  obtain ⟨e26, c26⟩ := mv 49 75 s25 ((Prm.bB n p : ℕ) : ℤ) (by omega) (by omega)
    (by rw [hs25, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), show B + 75 = B + 72 + 3 by omega, gget s24 3 r24 (by omega), gvt]; rfl)
    (cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s26 := s25.setReg (B + 49) ((Prm.bB n p : ℕ) : ℤ) with hs26
  obtain ⟨⟨p27a, p27b, p27c, p27d, p27e⟩, c27⟩ := hPR (B + 48) (g + 3) (g + 7) Y (by omega) (by omega)
    (CfB.bP (RS.rCh n p) (Prm.bB n p)) (Prm.bB n p) s26
    ⟨by rw [hs26, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs25, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same],
      by rw [show B + 48 + 1 = B + 49 by omega, hs26, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same],
      fun i => by rw [hs26, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs25, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, z24a i],
      fun i => by rw [hs26, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs25, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, z24b i]⟩
  generalize hs27 : ((PR (B + 48) (g + 3) (g + 7)).run s26).val = s27 at p27a p27b p27c p27d p27e
  have r27 : ∀ j < 25, s27.reg (B + 64 + j) = (gv n p j : ℤ) := fun j hj => by
    rw [p27c _ (Or.inr (by omega)), hs26, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs25, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r24 j hj]
  -- steps 28 to 30: wrR, wiR
  have hidxB : Prm.bB n p - 3 < 2 ^ Yw := hZle _ (lt_of_le_of_lt (by omega) hZpow)
  obtain ⟨hwr, hwi⟩ := wrR_lt n p
  obtain ⟨e28, c28⟩ := mv 12 79 s27 ((Prm.bB n p - 3 : ℕ) : ℤ) (by omega) (by omega)
    (by rw [show B + 79 = B + 72 + 7 by omega, gget s27 7 r27 (by omega), gvt]; rfl)
    (cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s28 := s27.setReg (B + 12) ((Prm.bB n p - 3 : ℕ) : ℤ) with hs28
  have g29 : s28.arr (g + 3) (Prm.bB n p - 3) = WireT.wrR n p (RS.rCh n p) := by
    rw [hs28, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, p27a, wrR_eq]
  obtain ⟨e29, c29⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rdA_spec (B + 92) (g + 3) (B + 12) Yw Z (hR 92 (by omega)) (hG 3 (by omega)) (hR 12 (by omega))
    s28 (Prm.bB n p - 3) (by rw [hs28, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]) hidxB (by rw [g29]; exact hwr)
  set s29 := s28.setReg (B + 92) (s28.arr (g + 3) (Prm.bB n p - 3)) with hs29
  have g30 : s29.arr (g + 7) (Prm.bB n p - 3) = WireT.wiR n p (RS.rCh n p) := by
    rw [hs29, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs28, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, p27b, wiR_eq]
  obtain ⟨e30, c30⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rdA_spec (B + 93) (g + 7) (B + 12) Yw Z (hR 93 (by omega)) (hG 7 (by omega)) (hR 12 (by omega))
    s29 (Prm.bB n p - 3) (by rw [hs29, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs28, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]) hidxB (by rw [g30]; exact hwi)
  set s30 := s29.setReg (B + 93) (s29.arr (g + 7) (Prm.bB n p - 3)) with hs30
  have r30 : ∀ j < 25, s30.reg (B + 64 + j) = (gv n p j : ℤ) := fun j hj => by
    rw [hs30, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs29, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs28, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      r27 j hj]
  -- steps 31 to 33: clear again
  obtain ⟨e31, c31⟩ := mv 14 81 s30 ((Prm.bB n p - 1 : ℕ) : ℤ) (by omega) (by omega)
    (by rw [show B + 81 = B + 72 + 9 by omega, gget s30 9 r30 (by omega), gvt]; rfl)
    (cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s31 := s30.setReg (B + 14) ((Prm.bB n p - 1 : ℕ) : ℤ) with hs31
  have hlenB : Prm.bB n p - 1 + 1 < 2 ^ Yw := hZle _ (lt_of_le_of_lt (by omega) hZpow)
  obtain ⟨k32a, k32b, k32c, k32d, c32⟩ := clrW_spec (g + 3) (B + 12) (B + 14) Yw (Prm.bB n p - 1) (by omega)
    (hG 3 (by omega)) (hR 12 (by omega)) (hR 14 (by omega)) hlenB hYw1 s31 (by rw [hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
  generalize hs32 : ((clrW (g + 3) (B + 12) (B + 14)).run s31).val = s32 at k32a k32b k32c k32d
  obtain ⟨k33a, k33b, k33c, k33d, c33⟩ := clrW_spec (g + 7) (B + 12) (B + 14) Yw (Prm.bB n p - 1) (by omega)
    (hG 7 (by omega)) (hR 12 (by omega)) (hR 14 (by omega)) hlenB hYw1 s32
    (by rw [k32c _ (by omega), hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
  generalize hs33 : ((clrW (g + 7) (B + 12) (B + 14)).run s32).val = s33 at k33a k33b k33c k33d
  have arr30 : s30.arr = s27.arr := by rw [hs30, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs29, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs28, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  have z33a : ∀ i, s33.arr (g + 3) i = 0 := fun i => by
    rw [k33b _ (by omega), k32a]
    by_cases hi : i < Prm.bB n p - 1
    · rw [itT hi]
    · rw [itF hi, hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, arr30, p27a, rreL_len_zero _ _ _ (by omega)]
  have z33b : ∀ i, s33.arr (g + 7) i = 0 := fun i => by
    rw [k33a]
    by_cases hi : i < Prm.bB n p - 1
    · rw [itT hi]
    · rw [itF hi, k32b _ (by omega), hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, arr30, p27b, rimL_len_zero _ _ _ (by omega)]
  -- step 34: wre - one; step 35: nC into the level block
  have q90 : s33.reg (B + 90) = ClC.CPar.wre (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) := by
    rw [k33c _ (by omega), k32c _ (by omega), hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs30, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      hs29, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs28, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), p27c _ (Or.inr (by omega)), hs26,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs25, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k24c _ (by omega), k23c _ (by omega), hs22,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs21, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs20, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, g20]
  have q84 : s33.reg (B + 84) = ((2 ^ Bin.PrmB.bZ n p : ℕ) : ℤ) := by
    rw [k33c _ (by omega), k32c _ (by omega), hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      show B + 84 = B + 72 + 12 by omega, gget s30 12 r30 (by omega), gvt]; rfl
  have hp2 : 2 ^ Bin.PrmB.bZ n p < 2 ^ (Bin.PrmB.bZ n p + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsubv : (ClC.CPar.wre (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) -
      ((2 ^ Bin.PrmB.bZ n p : ℕ) : ℤ)).natAbs < 2 ^ Z := by
    have h1 : (2 : ℕ) ^ (Bin.PrmB.bZ n p + 3) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2 : ℕ) ^ (Bin.PrmB.bZ n p + 3) = 2 * 2 ^ (Bin.PrmB.bZ n p + 2) := by rw [pow_succ]; ring
    have := Int.natAbs_sub_le (ClC.CPar.wre (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0))
      ((2 ^ Bin.PrmB.bZ n p : ℕ) : ℤ)
    rw [Int.natAbs_natCast] at this
    omega
  obtain ⟨e34, c34⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .sub (B + 94) (.reg (B + 90)) (.reg (B + 84)) s33 (Y := Yw) (D := Z) (hR 94 (by omega))
    ⟨hR 90 (by omega), by rw [q90]; omega⟩ ⟨hR 84 (by omega), by rw [q84]; exact cast_lt (lt_of_lt_of_le hp2 (by omega))⟩
    (by show (s33.reg (B + 90) - s33.reg (B + 84)).natAbs < _; rw [q90, q84]; exact hsubv)
  set s34 := s33.setReg (B + 94) (Op.app .sub (Arg.val s33 (.reg (B + 90))) (Arg.val s33 (.reg (B + 84)))) with hs34
  obtain ⟨e35, c35⟩ := mv 32 15 s34 ((WireC.iB n p (RS.rCh n p) (Prm.J n) : ℕ) : ℤ) (by omega) (by omega)
    (by rw [hs34, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k33c _ (by omega), k32c _ (by omega), hs31,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs30, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs29, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs28,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), p27c _ (Or.inl (by omega)), hs26, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs25,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k24c _ (by omega), k23c _ (by omega), hs22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs21,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs20, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs19, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      p18c _ (Or.inl (by omega)), hs17, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs16, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      p15c _ (Or.inl (by omega)), hs14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      q12c _ (by omega) (by omega), hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), w4 _ (by omega), k9 _ (Or.inl (by omega))
      (by omega), k8 _ (by omega), h15])
    (cast_lt hnC)
  set s35 := s34.setReg (B + 32) ((WireC.iB n p (RS.rCh n p) (Prm.J n) : ℕ) : ℤ) with hs35
  -- the frame of the registers
  have hWo : ∀ j, ¬ Wcg B j → (j < B + 12 ∨ (B + 14 < j ∧ j < B + 40 ∧ j ≠ B + 32) ∨ B + 94 < j) := by
    intro j h; simp only [Wcg, not_or, not_and, not_le] at h; omega
  have Ffin : ∀ j, j < B + 128 → ¬ Wcg B j → s35.reg j = s.reg j := fun j hj hW => by
    have h := hWo j hW
    rw [hs35, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs34, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k33c _ (by omega), k32c _ (by omega),
      hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs30, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs29, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs28,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), p27c _ (by omega), hs26, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs25,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k24c _ (by omega), k23c _ (by omega), hs22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs21,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs20, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs19, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      p18c _ (by omega), hs17, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs16, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      p15c _ (by omega), hs14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      q12c _ (by omega) (by omega), hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), w4 _ (by omega), k9 _ (by omega) hj,
      k8' _ (by omega)]
  -- the result registers
  have f73 : s35.reg (B + 73) = (WireC.oc n p (RS.rCh n p) 0 : ℤ) := by
    rw [hs35, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs34, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k33c _ (by omega), k32c _ (by omega),
      hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), show B + 73 = B + 72 + 1 by omega, gget s30 1 r30 (by omega), gvt]; rfl
  have f91 : s35.reg (B + 91) = ClC.CPar.wim (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) := by
    rw [hs35, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs34, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k33c _ (by omega), k32c _ (by omega),
      hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs30, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs29, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs28,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), p27c _ (Or.inr (by omega)), hs26, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs25,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k24c _ (by omega), k23c _ (by omega), hs22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs21,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, g21]
  have f92 : s35.reg (B + 92) = WireT.wrR n p (RS.rCh n p) := by
    rw [hs35, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs34, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k33c _ (by omega), k32c _ (by omega),
      hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs30, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs29, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, g29]
  have f93 : s35.reg (B + 93) = WireT.wiR n p (RS.rCh n p) := by
    rw [hs35, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs34, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k33c _ (by omega), k32c _ (by omega),
      hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs30, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, g30]
  have f94 : s35.reg (B + 94) =
      ClC.CPar.wre (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) - 2 ^ Bin.PrmB.bZ n p := by
    rw [hs35, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs34, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
    show s33.reg (B + 90) - s33.reg (B + 84) = _
    rw [q90, q84]; push_cast; rfl
  have f32 : s35.reg (B + 32) = (WireC.iB n p (RS.rCh n p) (Prm.J n) : ℤ) := by rw [hs35, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  -- the arrays
  have arr35 : s35.arr = s33.arr := by rw [hs35, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs34, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  have A33 : ∀ A, A ≠ g + 3 → A ≠ g + 7 → s33.arr A = s24.arr A := fun A h3 h7 => by
    rw [k33b A h7, k32b A h3, hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, arr30, p27d A h3 h7, hs26, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs25, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  have A24 : ∀ A, A ≠ g + 3 → A ≠ g + 7 → s24.arr A = s15.arr A := fun A h3 h7 => by
    rw [k24b A h7, k23b A h3, hs22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, arr21, p18d A h3 h7, hs17, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs16, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  have A15 : ∀ A, A ≠ g + 6 → A ≠ g + 10 → s15.arr A = s12.arr A := fun A h6 h10 => by
    rw [p15d A h6 h10, hs14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  have A12 : ∀ A, A ≠ g + 2 → s12.arr A = s10.arr A := fun A h2 => by rw [q12b A h2, hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  have A10 : ∀ A, A ≠ g → s10.arr A = s.arr A := fun A h => by rw [w3 A h, f9c, a8]
  -- the run
  have hcl : ∀ (len : ℕ), len ≤ Z → 2 * (Yw + Yw + 1) + 2 * Yw + 2 + len * (cB Yw + (10 * (Yw + Yw + 1) + cB Yw)) ≤
      2 * (Yw + Yw + 1) + 2 * Yw + 2 + Z * (cB Yw + (10 * (Yw + Yw + 1) + cB Yw)) := fun len h =>
    Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  let Qf : St → Prop := fun t =>
    (∀ i, t.arr g i = ((WCT.prmG n p (RS.rCh n p)).getD i 0 : ℤ)) ∧
      (∀ i, t.arr (g + 2) i = (AsmT.powL (WCT.BW n p (RS.rCh n p))).getD i 0) ∧
      (∀ i, t.arr (g + 3) i = 0) ∧ (∀ i, t.arr (g + 7) i = 0) ∧
      (∀ i, t.arr (g + 6) i = (AsmT.rreL (Prm.prec n p) (Prm.bB n p)).getD i 0) ∧
      (∀ i, t.arr (g + 10) i = (AsmT.rimL (Prm.prec n p) (Prm.bB n p)).getD i 0) ∧
      (∀ A, A ≠ g → A ≠ g + 2 → A ≠ g + 3 → A ≠ g + 6 → A ≠ g + 7 → A ≠ g + 10 → t.arr A = s.arr A) ∧
      t.reg (B + 73) = (WireC.oc n p (RS.rCh n p) 0 : ℤ) ∧
      t.reg (B + 32) = (WireC.iB n p (RS.rCh n p) (Prm.J n) : ℤ) ∧
      t.reg (B + 91) = ClC.CPar.wim (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) ∧
      t.reg (B + 92) = WireT.wrR n p (RS.rCh n p) ∧ t.reg (B + 93) = WireT.wiR n p (RS.rCh n p) ∧
      t.reg (B + 94) = ClC.CPar.wre (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) - 2 ^ Bin.PrmB.bZ n p ∧
      (∀ j, j < B + 128 → ¬ Wcg B j → t.reg j = s.reg j) ∧ t.out = s.out
  have hfin : Qf s35 := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => by rw [arr35]; exact z33a i, fun i => by rw [arr35]; exact z33b i,
      fun i => ?_, fun i => ?_, fun A a0 a2 a3 a6 a7 a10 => ?_, f73, f32, f91, f92, f93, f94, Ffin, ?_⟩
    · rw [arr35, A33 _ (by omega) (by omega), A24 _ (by omega) (by omega), A15 _ (by omega) (by omega),
        A12 _ (by omega), eg]
    · rw [arr35, A33 _ (by omega) (by omega), A24 _ (by omega) (by omega), A15 _ (by omega) (by omega), q12a]
    · rw [arr35, A33 _ (by omega) (by omega), A24 _ (by omega) (by omega), p15a]
    · rw [arr35, A33 _ (by omega) (by omega), A24 _ (by omega) (by omega), p15b]
    · rw [arr35, A33 A a3 a7, A24 A a3 a7, A15 A a6 a10, A12 A a2, A10 A a0]
    · rw [hs35, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs34, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, k33d, k32d, hs31, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs30, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs29, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs28,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, p27e, hs26, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs25, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, k24d, k23d, hs22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs21, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs20,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs19, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, p18e, hs17, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs16, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, p15e, hs14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs13,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, q12d, hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, w5, f9d]; rfl
  have key := _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e1 c1 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e2 c2 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e3 c3 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e4 c4 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e5 c5 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e6 c6 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e7 c7 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e8 c8 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) hs9 c9 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) hs10 c10 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e11 c11 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) hs12 c12 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e13 c13 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e14 c14 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) hs15 c15 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e16 c16 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e17 c17 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) hs18 c18 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e19 c19 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e20 c20 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e21 c21 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e22 c22 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) hs23 (c23.trans (hcl _ (by omega))) <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) hs24 (c24.trans (hcl _ (by omega))) <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e25 c25 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e26 c26 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) hs27 c27 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e28 c28 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e29 c29 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e30 c30 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e31 c31 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) hs32 (c32.trans (hcl _ (by omega))) <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) hs33 (c33.trans (hcl _ (by omega))) <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e34 c34 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e35 c35 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain_nil (Q := Qf) hfin
  refine ⟨key.1, key.2.trans ?_⟩
  clear * - hZdef hYw
  unfold ccg
  rw [← hZdef, ← hYw]
  omega

end W1gc

end IBC

end LinearQuerySynthesis

