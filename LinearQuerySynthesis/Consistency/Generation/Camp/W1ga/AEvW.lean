import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEv

set_option autoImplicit false

/-! Supporting definitions and lemmas (`evP`, `evPL`, `opC_cB_facts`, `evP_spec`, `evPL_spec`, `aEval`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ga

open Exec Gen Gen.AE

/-- The evaluator of one expression: the code at the scratch base `w`, then `d := w`. -/
def evP (c k zr w d : ℕ) (e : AE) : Prog := .seq (code c k zr e w) (.ins (.mov (.reg d) (.reg w)))

/-- The evaluator of a list: the expressions one after the other into `d, d + 1, …`. -/
def evPL (c k zr w : ℕ) : ℕ → List AE → Prog
  | _, [] => .skip
  | d, e :: es => .seq (evP c k zr w d e) (evPL c k zr w (d + 1) es)

/-- The node charge and the final move within the product form. -/
theorem opC_cB_facts (Z Zi : ℕ) (hZ : 2 ≤ Z) :
    nd Z Zi ≤ 2 * (AE.opC Z * cB Zi) ∧ 2 * (Zi + Z + 1) ≤ AE.opC Z * cB Zi := by
  have h1 : 4 * Z + 12 ≤ 2 * (4 * (Z + 2)) := by omega
  have a := cB_ge (Z + 1)
  have b := cB_ge Zi
  have hab : 2 * cB (Z + 1) + 2 * cB Zi ≤ cB (Z + 1) * cB Zi := by nlinarith
  have hm : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  have h3 : 3 * (Z + 1) ≤ cB (Z + 1) := by unfold cB; nlinarith
  have h4 : 3 * Zi ≤ cB Zi := by unfold cB; nlinarith
  have h2 : oc Z Zi ≤ cB (Z + 1) * cB Zi := by unfold oc; omega
  have e : AE.opC Z * cB Zi = (4 * (Z + 2)) * (cB (Z + 1) * cB Zi) := by unfold AE.opC; ring
  refine ⟨?_, ?_⟩
  · calc nd Z Zi = (4 * Z + 12) * oc Z Zi := rfl
      _ ≤ (2 * (4 * (Z + 2))) * (cB (Z + 1) * cB Zi) := Nat.mul_le_mul h1 h2
      _ = 2 * (AE.opC Z * cB Zi) := by rw [e]; ring
  · have h5 : 8 * (cB (Z + 1) * cB Zi) ≤ (4 * (Z + 2)) * (cB (Z + 1) * cB Zi) :=
      Nat.mul_le_mul_right _ (by omega)
    have := small_le_oc Z Zi
    omega

/-- **The evaluator of one expression meets the target frame**, with `K = 8`. -/
theorem evP_spec (c k zr w d : ℕ) (e : AE) (as : List ℕ) (Z Zi : ℕ) (hk : as.length = k)
    (hcw : c + k ≤ w) (hzw : zr < w) (hZ : 2 ≤ Z) (hL : e.Lt as Z) (hd : d < 2 ^ Zi)
    (hw : w + scr e < 2 ^ Zi) :
    Triple (fun s => AtomsAt s c as zr Z) (evP c k zr w d e)
      (fun s s' => s'.reg d = ((e.eval as : ℕ) : ℤ) ∧
        (∀ j, j ≠ d → (j < w ∨ w + scr e ≤ j) → s'.reg j = s.reg j) ∧
        s'.arr = s.arr ∧ s'.out = s.out)
      (8 * (e.ops + 1) * AE.opC Z * cB Zi) := by
  subst hk
  intro s hs
  have hse : scr e = 4 * e.ops + 8 := rfl
  have hG : Good as c zr Z s := hs
  obtain ⟨a1, a2, a3⟩ := code_spec2 as c zr Z Zi hZ e w s hcw hzw (by omega) hG hL
  set s1 := ((code c as.length zr e w).run s).val with hs1
  have hv := lt_of_Lt hZ e hL
  have hrun : (evP c as.length zr w d e).run s = ⟨s1.setReg d (s1.reg w),
      ((code c as.length zr e w).run s).cost + (acc w (s1.reg w) + acc d (s1.reg w))⟩ := rfl
  rw [hrun]
  refine ⟨⟨?_, fun j hj hjw => ?_, ?_, ?_⟩, ?_⟩
  · show (s1.setReg d (s1.reg w)).reg d = _
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, a1]
  · show (s1.setReg d (s1.reg w)).reg j = _
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hj]
    rcases hjw with h | h
    · exact a2 j h
    · exact reg_frameW _ s j (fun hm => by have := code_wregs c as.length zr e w j hm; omega)
  · show (s1.setReg d _).arr = s.arr
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; exact arr_of_wA _ (code_warrs _ _ _ e w) s
  · show (s1.setReg d _).out = s.out
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]; exact out_of_noEmit _ (code_noEmit _ _ _ e w) s
  · show ((code c as.length zr e w).run s).cost + (acc w (s1.reg w) + acc d (s1.reg w)) ≤ _
    rw [a1]
    have b1 := acc2 (x := ((e.eval as : ℕ) : ℤ)) (by omega : w < 2 ^ Zi) (_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hv)
    have b2 := acc2 (x := ((e.eval as : ℕ) : ℤ)) hd (_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt hv)
    obtain ⟨f1, f2⟩ := opC_cB_facts Z Zi hZ
    have f3 : (4 * e.ops + 1) * nd Z Zi ≤ (4 * e.ops + 1) * (2 * (AE.opC Z * cB Zi)) :=
      Nat.mul_le_mul_left _ f1
    have e1 : (4 * e.ops + 1) * (2 * (AE.opC Z * cB Zi)) =
        8 * (e.ops * (AE.opC Z * cB Zi)) + 2 * (AE.opC Z * cB Zi) := by ring
    have e2 : 8 * (e.ops + 1) * AE.opC Z * cB Zi =
        8 * (e.ops * (AE.opC Z * cB Zi)) + 8 * (AE.opC Z * cB Zi) := by ring
    omega

/-- **The evaluator of a list meets the target frame**, with `K = 8`. -/
theorem evPL_spec (c k zr w : ℕ) (as : List ℕ) (Z Zi : ℕ) (hk : as.length = k) (hcw : c + k ≤ w)
    (hzw : zr < w) (hZ : 2 ≤ Z) :
    ∀ (es : List AE) (d : ℕ), d + es.length ≤ w → (d + es.length ≤ c ∨ c + k ≤ d) →
      (zr < d ∨ d + es.length ≤ zr) → (∀ e ∈ es, e.Lt as Z) → w + scrL es < 2 ^ Zi →
      Triple (fun s => AtomsAt s c as zr Z) (evPL c k zr w d es)
        (fun s s' => (∀ j < es.length, s'.reg (d + j) = (((es.map (AE.eval as)).getD j 0 : ℕ) : ℤ)) ∧
          (∀ j, (j < d ∨ d + es.length ≤ j) → (j < w ∨ w + scrL es ≤ j) → s'.reg j = s.reg j) ∧
          s'.arr = s.arr ∧ s'.out = s.out)
        (8 * (AE.opsL es + es.length) * AE.opC Z * cB Zi)
  | [], d, _, _, _, _, _ => by
    intro s _
    exact ⟨⟨fun j hj => by simp at hj, fun j _ _ => rfl, rfl, rfl⟩, by simp [evPL]⟩
  | e :: es, d, hdw, hdc, hzd, hL, hW => by
    intro s hs
    have hLe : e.Lt as Z := hL e List.mem_cons_self
    have hLs : ∀ e' ∈ es, e'.Lt as Z := fun e' he' => hL e' (List.mem_cons_of_mem _ he')
    have hops : AE.opsL (e :: es) = e.ops + AE.opsL es := by simp [AE.opsL]
    have hlen : (e :: es).length = es.length + 1 := rfl
    have hse : scr e = 4 * e.ops + 8 := rfl
    have hsl : scrL es = 4 * AE.opsL es + 8 := rfl
    have hsc : scrL (e :: es) = 4 * (e.ops + AE.opsL es) + 8 := by unfold scrL; rw [hops]
    obtain ⟨⟨p1, p2, p3, p4⟩, pc⟩ := evP_spec c k zr w d e as Z Zi hk hcw hzw hZ hLe (by omega) (by omega) s hs
    set s1 := ((evP c k zr w d e).run s).val with hs1
    have hs1A : AtomsAt s1 c as zr Z := by
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [p2 (c + i) (by omega) (Or.inl (by omega))]; exact hs.1 i hi
      · rw [p2 zr (by omega) (Or.inl hzw)]; exact hs.2
    obtain ⟨⟨q1, q2, q3, q4⟩, qc⟩ := evPL_spec c k zr w as Z Zi hk hcw hzw hZ es (d + 1) (by omega)
      (by omega) (by omega) hLs (by omega) s1 hs1A
    have hrun : (evPL c k zr w d (e :: es)).run s = ⟨((evPL c k zr w (d + 1) es).run s1).val,
        ((evP c k zr w d e).run s).cost + ((evPL c k zr w (d + 1) es).run s1).cost⟩ := rfl
    rw [hrun]
    refine ⟨⟨fun j hj => ?_, fun j hj1 hj2 => ?_, ?_, ?_⟩, ?_⟩
    · rcases j with _ | j
      · simp only [List.map_cons, List.getD_cons_zero, Nat.add_zero]
        rw [q2 d (Or.inl (by omega)) (Or.inl (by omega)), p1]
      · simp only [List.map_cons, List.getD_cons_succ]
        rw [show d + (j + 1) = d + 1 + j by omega]
        exact q1 j (by omega)
    · show ((evPL c k zr w (d + 1) es).run s1).val.reg j = s.reg j
      rw [q2 j (by omega) (by omega), p2 j (by omega) (by omega)]
    · show ((evPL c k zr w (d + 1) es).run s1).val.arr = s.arr
      rw [q3, p3]
    · show ((evPL c k zr w (d + 1) es).run s1).val.out = s.out
      rw [q4, p4]
    · show ((evP c k zr w d e).run s).cost + ((evPL c k zr w (d + 1) es).run s1).cost ≤ _
      have e1 : 8 * (AE.opsL (e :: es) + (e :: es).length) * AE.opC Z * cB Zi =
          8 * (e.ops + 1) * AE.opC Z * cB Zi + 8 * (AE.opsL es + es.length) * AE.opC Z * cB Zi := by
        rw [hops, hlen]; ring
      omega

/-- **The target evaluator of one expression** (`AEvalStmt.lean`). -/
theorem aEval : AEval :=
  ⟨evP, 8, fun c k zr w d e as Z Zi hk hcw hzw hZ hL hd hw =>
    evP_spec c k zr w d e as Z Zi hk hcw hzw hZ hL hd hw⟩

/-- **The target evaluator of a list** (`AEvalStmt.lean`). -/
theorem aEvalL : AEvalL :=
  ⟨fun c k zr w d es => evPL c k zr w d es, 8, fun c k zr w d es as Z Zi hk hcw hzw hdw hdc hzd hZ hL hW =>
    evPL_spec c k zr w as Z Zi hk hcw hzw hZ es d hdw hdc hzd hL hW⟩

end W1ga

end IBC

end LinearQuerySynthesis

