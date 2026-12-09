import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATBridge
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false

/-!
# The hypotheses of the block leaves without the instruction layer

* **`HypB`**: block-leaf hypotheses (omitting the instruction layer `B2V` and wide width `Zb`),
  together with `HypB.Z1` and `HypA.of_hypB`;
* **`setVM_specB`**: specification of `setVM` under `HypB`.
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

/--  **The hypotheses of the block leaves**: `HypV` without `pb` and `Zb`. -/
structure HypB (Y : Lay) (F : Fx) (KN KZ : ℕ) : Prop where
  pn : F1aNE Y.PN KN
  pz : F1aZE Y.PZ KZ
  W1 : 1 ≤ F.W
  fr : Y.BB + Y.AA < 2 ^ F.Z
  sh : F.sh < 2 ^ F.Z
  tabOK : F.E.TabOK
  ga : Y.g + 2 + 2 * Y.T ≤ Y.a
  g3 : 3 ≤ Y.g
  b8 : 8 ≤ Y.b

variable {Y : Lay} {F : Fx} {KN KZ : ℕ}


theorem HypB.Z1 (H : HypB Y F KN KZ) : 1 ≤ F.Z := by
  by_contra h
  have h0 : F.Z = 0 := by omega
  have hf := H.fr
  have hb := H.b8
  rw [h0, pow_zero] at hf
  simp only [Lay.BB] at hf
  omega

theorem HypA.of_hypB (H : HypB Y F KN KZ) : ATY.HypA Y F KN KZ :=
  ⟨H.pn, H.pz, H.fr, H.tabOK, H.ga, H.g3, H.b8⟩

theorem setVM_specB (H : HypB Y F KN KZ) {cs : CS} {s : St} {r tmp x : ℕ} (hrel : RelV Y F cs s)
    (hx : s.reg r = x) (hxZ : x < 2 ^ F.Z) (ht : cs.t + 1 < 2 ^ F.Z) (hr : r < Y.BB) (htmp : tmp < Y.BB)
    (htmp8 : Y.b + 8 ≤ tmp) :
    RelV Y F ⟨cs.k, cs.R, Function.update cs.vm cs.t x, cs.t + 1, cs.nv⟩ ((Y.setVM r tmp).run s).val ∧
      (∀ j < Y.BB, j ≠ tmp → j ≠ Y.b + 5 → ((Y.setVM r tmp).run s).val.reg j = s.reg j) ∧
      (∀ A, A ≠ 2 → ((Y.setVM r tmp).run s).val.arr A = s.arr A) ∧
      ((Y.setVM r tmp).run s).val.out = s.out ∧
      ((Y.setVM r tmp).run s).cost ≤ 24 * cB F.Z := by
  have hfr := H.fr
  have hb8 := H.b8
  have hga := H.ga
  have hg3 := H.g3
  have hWZ : 1 ≤ F.Z := H.Z1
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
  have r25 : s2.reg (Y.b + 5) = cs.t := by rw [e2, sA_reg, e1, sR_ne _ _ (by omega), rt]
  have kr : ∀ j, j ≠ tmp → j ≠ Y.b + 5 → ((Y.setVM r tmp).run s).val.reg j = s.reg j := fun j h1 h2 => by
    rw [e3, sR_ne _ _ h2, e2, sA_reg, e1, sR_ne _ _ h1]
  have ka : ∀ A, A ≠ 2 → ((Y.setVM r tmp).run s).val.arr A = s.arr A := fun A hA => by
    rw [e3, sR_arr, e2, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hA, e1, sR_arr]
  have ko : ((Y.setVM r tmp).run s).val.out = s.out := by rw [e3, sR_out, e2, sA_out, e1, sR_out]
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
    · subst hi; rw [sA_self]; dsimp only; rw [Function.update_self]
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

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis
