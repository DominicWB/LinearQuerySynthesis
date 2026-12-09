import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA1

set_option autoImplicit false

/-!
# The arrays of the terminal environment `envTA` on the machine

From the atoms in registers `B, …, B + 6` (`wt1_spec`, atoms phase), `ta2 g B` writes the two arrays of
`WTA9.envTA n p r` (`r = RS.rCh n p`) that are not zero:

* array `g`: the 70 numbers (the list evaluator `evPL_spec`, then `wrRegs_spec`);
* array `g + 2`: the powers `powL (bdP + 1)` (the table length by `evP_spec`, then `powW_spec`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12m

open Exec Gen Refined W1jB W1ga

/-! ### Scratch windows -/

theorem ops_le_opsL : ∀ {es : List AE} {e : AE}, e ∈ es → e.ops ≤ AE.opsL es
  | [], _, h => absurd h List.not_mem_nil
  | e' :: es, e, h => by
    simp only [AE.opsL, List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ops_le_opsL h; simp only [AE.opsL] at this; omega

/-- A scratch window for every evaluation of the stage. -/
def ScT : ℕ := 4 * (AE.opsL taE + AE.opsL txE) + 8

theorem scrL_taE : scrL taE ≤ ScT := by unfold scrL ScT; omega

theorem scr_tx {j : ℕ} (hj : j < 2) : scr (tx j) ≤ ScT := by
  have := ops_le_opsL (tx_mem hj); unfold scr ScT; omega

/-! ### The program -/

/--  **Phase 2**: the arrays of the terminal environment. -/
def ta2 (g B : ℕ) : Prog := Prog.seqs [
  evPL B 6 (B + 6) (B + 128) (B + 48) taE,
  wrRegs g (B + 12) (B + 48) 70,
  evP B 6 (B + 6) (B + 128) (B + 14) (tx 0),
  powW (g + 2) (B + 12) (B + 13) (B + 14)]

theorem atoms_keep {s s' : St} {B : ℕ} {as : List ℕ} {Z : ℕ} (has : as.length = 6)
    (h : AtomsAt s B as (B + 6) Z) (hk : ∀ j < B + 7, s'.reg j = s.reg j) : AtomsAt s' B as (B + 6) Z :=
  ⟨fun i hi => by rw [hk _ (by omega)]; exact h.1 i hi, by rw [hk _ (by omega)]; exact h.2⟩

theorem asT_length (n p : ℕ) : (asT n p).length = 6 := rfl

theorem taE_ops0 : AE.opsL taE = 6052 := by decide

/-- The charge of one auxiliary evaluation. -/
def EV (n p Y : ℕ) : ℕ := 8 * (AE.opsL txE + 1) * AE.opC (ZT n p) * cB Y

theorem taE_vals_lt (n p i : ℕ) : (taE.map (AE.eval (asT n p))).getD i 0 < 2 ^ ZT n p := by
  by_cases hi : i < taE.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
    exact AE.lt_of_Lt (two_le_ZT n p) _ (taE_lt n p _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega)]; exact Nat.two_pow_pos _

theorem prmsTA_length (n p r : ℕ) : (WTA9.prmsT n p r ++ WTA9.prmsW n p r).length = 70 := by
  have := congrArg List.length (taE_val n p r)
  rw [List.length_map] at this
  rw [← this]; rfl

/-- **One auxiliary evaluation** into a register `d ≥ B + 7`. -/
theorem evStep (B Y n p d j : ℕ) (hj : j < 2) (hd : B + 7 ≤ d) (hdY : d < 2 ^ Y)
    (hW : B + 128 + ScT < 2 ^ Y) (t : St) (hA : AtomsAt t B (asT n p) (B + 6) (ZT n p)) :
    ((evP B 6 (B + 6) (B + 128) d (tx j)).run t).val.reg d = (((tx j).eval (asT n p) : ℕ) : ℤ) ∧
      (∀ i, i ≠ d → i < B + 128 → ((evP B 6 (B + 6) (B + 128) d (tx j)).run t).val.reg i = t.reg i) ∧
      ((evP B 6 (B + 6) (B + 128) d (tx j)).run t).val.arr = t.arr ∧
      ((evP B 6 (B + 6) (B + 128) d (tx j)).run t).val.out = t.out ∧
      AtomsAt ((evP B 6 (B + 6) (B + 128) d (tx j)).run t).val B (asT n p) (B + 6) (ZT n p) ∧
      ((evP B 6 (B + 6) (B + 128) d (tx j)).run t).cost ≤ EV n p Y := by
  have hs := scr_tx hj
  obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := evP_spec B 6 (B + 6) (B + 128) d (tx j) (asT n p) (ZT n p) Y
    (asT_length n p) (by omega) (by omega) (two_le_ZT n p) (tx_lt n p hj) hdY (by omega) t hA
  have hk : ∀ i, i ≠ d → i < B + 128 → ((evP B 6 (B + 6) (B + 128) d (tx j)).run t).val.reg i = t.reg i :=
    fun i h1 h2 => a2 i h1 (Or.inl h2)
  refine ⟨a1, hk, a3, a4, atoms_keep (asT_length n p) hA (fun i hi => hk i (by omega) (by omega)), a5.trans ?_⟩
  have := ops_le_opsL (tx_mem hj)
  unfold EV
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

/-- **The time of phase 2.** -/
def cw2 (n p Y : ℕ) : ℕ :=
  8 * (AE.opsL taE + taE.length) * AE.opC (ZT n p) * cB Y + 70 * (7 * ((Y + ZT n p) + ZT n p + 1)) +
    EV n p Y +
    (4 * ((Y + ZT n p) + ZT n p + 1) + 2 * (Y + ZT n p) + 2 +
      (WTA9.bdP n p (RS.rCh n p) + 1) *
        (cB (Y + ZT n p) + (12 * ((Y + ZT n p) + ZT n p + 1) + 2 * cB (ZT n p))))

set_option maxHeartbeats 1000000 in
/-- **Phase 2 meets its specification.** -/
theorem ta2_spec (g B Y n p : ℕ) (hB : 8 ≤ B) (hY : B + 2 * g + 128 + ScT < 2 ^ Y) (s : St)
    (hA : AtomsAt s B (asT n p) (B + 6) (ZT n p)) (h0 : ∀ i, s.arr g i = 0 ∧ s.arr (g + 2) i = 0) :
    ((∀ i, ((ta2 g B).run s).val.arr g i =
        (((WTA9.prmsT n p (RS.rCh n p) ++ WTA9.prmsW n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ)) ∧
      (∀ i, ((ta2 g B).run s).val.arr (g + 2) i = (AsmT.powL (WTA9.bdP n p (RS.rCh n p) + 1)).getD i 0) ∧
      (∀ A, A ≠ g → A ≠ g + 2 → ((ta2 g B).run s).val.arr A = s.arr A) ∧
      (∀ j < B, ((ta2 g B).run s).val.reg j = s.reg j) ∧ ((ta2 g B).run s).val.out = s.out) ∧
      ((ta2 g B).run s).cost ≤ cw2 n p Y := by
  rw [show ta2 g B = Prog.seqs [
      evPL B 6 (B + 6) (B + 128) (B + 48) taE,
      wrRegs g (B + 12) (B + 48) 70,
      evP B 6 (B + 6) (B + 128) (B + 14) (tx 0),
      powW (g + 2) (B + 12) (B + 13) (B + 14)] from rfl]
  have hbd := ta_bound n p
  set Z := ZT n p with hZdef
  have hZ2 : 2 ≤ Z := two_le_ZT n p
  have hZe : Z = 1048576 * (n + p + 1) + 2 := by rw [hZdef]; unfold ZT; simp only [pow_one]
  set Yw := Y + Z with hYw
  have hYle : ∀ x, x < 2 ^ Y → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hZle : ∀ x, x < 2 ^ Z → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR : ∀ k, k ≤ 2 * g + 128 + ScT → B + k < 2 ^ Y := fun k hk => by omega
  have hRw : ∀ k, k ≤ 2 * g + 128 + ScT → B + k < 2 ^ Yw := fun k hk => hYle _ (hR k hk)
  have hG : ∀ k, k ≤ 2 → g + k < 2 ^ Yw := fun k hk => hYle _ (by omega)
  have hW : B + 128 + ScT < 2 ^ Y := by omega
  have hZpow : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hYw1 : 1 ≤ Yw := by omega
  -- step 1: the 70 numbers
  obtain ⟨⟨f1a, f1b, f1c, f1d⟩, c1⟩ := evPL_spec B 6 (B + 6) (B + 128) (asT n p) Z Y (asT_length n p) (by omega)
    (by omega) hZ2 taE (B + 48) (by rw [taE_length]; omega) (Or.inr (by omega)) (Or.inl (by omega))
    (taE_lt n p) (by have := scrL_taE; omega) s hA
  generalize ht1 : ((evPL B 6 (B + 6) (B + 128) (B + 48) taE).run s).val = t1 at f1a f1b f1c f1d
  have l1 : ∀ j < B + 7, t1.reg j = s.reg j := fun j hj => f1b j (Or.inl (by omega)) (Or.inl (by omega))
  -- step 2: array g
  obtain ⟨w1, w2, w3, w4, w5, c2⟩ := wrRegs_spec g (B + 12) (B + 48) Yw Z (hG 0 (by omega)) (hRw 12 (by omega))
    70 t1 (fun i _ => by omega) (le_of_lt (hRw 118 (by omega)))
    (by have : 70 < 2 ^ Z := lt_of_le_of_lt (by omega) hZpow; omega)
    (le_of_lt (lt_of_le_of_lt (show 70 ≤ B + 118 by omega) (hRw 118 (by omega))))
    (fun i hi => by rw [f1a i (by rw [taE_length]; exact hi)]; exact natAbs_cast_lt (taE_vals_lt n p i))
  generalize ht2 : ((wrRegs g (B + 12) (B + 48) 70).run t1).val = t2 at w1 w2 w3 w4 w5
  have eg : ∀ i, t2.arr g i =
      (((WTA9.prmsT n p (RS.rCh n p) ++ WTA9.prmsW n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ) := by
    intro i
    by_cases hi : i < 70
    · rw [w1 i hi, f1a i (by rw [taE_length]; exact hi), taE_eval]
    · rw [w2 i (by omega), f1c, (h0 i).1, List.getD_eq_default _ _ (by rw [prmsTA_length]; omega)]; rfl
  have a2 : ∀ A, A ≠ g → t2.arr A = s.arr A := fun A h => by rw [w3 A h, f1c]
  have l2 : ∀ j < B + 7, t2.reg j = s.reg j := fun j hj => by rw [w4 j (by omega), l1 j hj]
  have o2 : t2.out = s.out := by rw [w5, f1d]
  have A2 : AtomsAt t2 B (asT n p) (B + 6) Z := atoms_keep (asT_length n p) hA l2
  -- step 3: the table length bdP + 1
  obtain ⟨v3a, v3b, v3c, v3d, A3, c3⟩ := evStep B Y n p (B + 14) 0 (by norm_num) (by omega) (hR 14 (by omega)) hW
    t2 A2
  generalize ht3 : ((evP B 6 (B + 6) (B + 128) (B + 14) (tx 0)).run t2).val = t3 at v3a v3b v3c v3d A3
  -- step 4: the powers into g + 2
  obtain ⟨q4a, q4b, q4c, q4d, c4⟩ := powW_spec (g + 2) (B + 12) (B + 13) (B + 14) Yw Z
    (WTA9.bdP n p (RS.rCh n p) + 1)
    (by omega) (by omega) (by omega) (hG 2 (by omega)) (hRw 12 (by omega)) (hRw 13 (by omega)) (hRw 14 (by omega))
    (hZle _ (lt_of_lt_of_le hbd hZpow.le)) hbd hYw1 t3
    (fun i => by rw [v3c, a2 _ (by omega), (h0 i).2])
    (by rw [v3a, tx0])
  generalize ht4 : ((powW (g + 2) (B + 12) (B + 13) (B + 14)).run t3).val = t4 at q4a q4b q4c q4d
  -- the final state
  let Qf : St → Prop := fun t =>
    (∀ i, t.arr g i = (((WTA9.prmsT n p (RS.rCh n p) ++ WTA9.prmsW n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ)) ∧
      (∀ i, t.arr (g + 2) i = (AsmT.powL (WTA9.bdP n p (RS.rCh n p) + 1)).getD i 0) ∧
      (∀ A, A ≠ g → A ≠ g + 2 → t.arr A = s.arr A) ∧
      (∀ j < B, t.reg j = s.reg j) ∧ t.out = s.out
  have hfin : Qf t4 := by
    refine ⟨fun i => ?_, q4a, fun A h0' h2 => ?_, fun j hj => ?_, ?_⟩
    · rw [q4b g (by omega), v3c, eg]
    · rw [q4b A h2, v3c, a2 A h0']
    · rw [q4c j (by omega) (by omega), v3b j (by omega) (by omega), l2 j (by omega)]
    · rw [q4d, v3d, o2]
  have key := chain (Q := Qf) ht1 c1 <| chain (Q := Qf) ht2 c2 <| chain (Q := Qf) ht3 c3 <|
    chain (Q := Qf) ht4 c4 <| chain_nil (Q := Qf) hfin
  refine ⟨key.1, key.2.trans ?_⟩
  clear * - hYw hZdef
  unfold cw2
  rw [← hZdef, ← hYw]
  generalize EV n p Y = ev at *
  generalize AE.opC Z = oc at *
  omega

end W12m

end IBC

end LinearQuerySynthesis

