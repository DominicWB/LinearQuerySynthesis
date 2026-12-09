import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.AsmTop

set_option autoImplicit false

/-! # Six `ColSubJS` column-stage twin statements from `BRowsJ` (`w0_twin_of` … `w1c2_twin_of`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds PlanTwin

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

noncomputable section

/-- Bundled column-stage twin propositions (phases, references, and payload blocks) for `i < (final C₀ n p).J`. -/
structure BRowsJ : Prop where
  phase : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))
  refs : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encAP (phS (final C₀ n p) (exponent C₀ n p) i b).phase.refs)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))
  reads : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))
  idx : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (idxP (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))
  pinO : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (pinO (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))
  pinL : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (pinL (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))
  floors : PlanTwin.RowStage fun G => encGtL G.floorsG
  phaseG : PlanTwin.RowStage fun G => encGtL G.phaseG
  c1 : PlanTwin.RowStage fun G => encGtL G.c₁.code
  c1out : PlanTwin.RowStage fun G => encL G.c₁.out
  c2 : PlanTwin.RowStage fun G => encGtL G.c₂.code
  c2out : PlanTwin.RowStage fun G => encL G.c₂.out
  negL : PlanTwin.RowNegL
  adjPins : PlanTwin.RowAdjPins

private theorem cj_le' {c j S : ℕ} (hc : c ≤ S) (hj : j ≤ S) : c * 21 ^ j ≤ S * 21 ^ S :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right (by norm_num) hj)

private theorem c_le' {c S : ℕ} (hc : c ≤ S) : c ≤ S * 21 ^ S :=
  le_trans hc (Nat.le_mul_of_pos_right S (Nat.one_le_pow _ _ (by norm_num)))

set_option maxHeartbeats 1200000 in
/-- One program set and one constant pair for all levels `i < J`. -/
theorem rows_good_J (R : BRowsJ) : ∃ (P : BProgs) (cQ jT : ℕ), 1 ≤ cQ ∧ 1 ≤ jT ∧
    ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ), i < (final C₀ n p).J →
      (∀ aC aπ : ℕ, Good0 H b aC aπ P (tailWork C₀ n p i (4 * cQ) jT) (Bfin C₀ n p i b cQ jT)) ∧
      (∀ aC aπ : ℕ, Good1 H b aC aπ P (tailWork C₀ n p i (4 * cQ) jT) (Bfin C₀ n p i b cQ jT)) := by
  obtain ⟨Tph, cph, jph, hph⟩ := R.phase
  obtain ⟨Trd, crd, jrd, hrd⟩ := R.reads
  obtain ⟨Trf, crf, jrf, hrf⟩ := R.refs
  obtain ⟨Tix, cix, jix, hix⟩ := R.idx
  obtain ⟨Tpo, cpo, jpo, hpo⟩ := R.pinO
  obtain ⟨Tpl, cpl, jpl, hpl⟩ := R.pinL
  obtain ⟨Tfl, cfl, jfl, hfl⟩ := R.floors
  obtain ⟨Tpg, cpg, jpg, hpg⟩ := R.phaseG
  obtain ⟨Tc1, cc1, jc1, hc1⟩ := R.c1
  obtain ⟨Tc1o, cc1o, jc1o, hc1o⟩ := R.c1out
  obtain ⟨Tc2, cc2, jc2, hc2⟩ := R.c2
  obtain ⟨Tc2o, cc2o, jc2o, hc2o⟩ := R.c2out
  obtain ⟨Tnl, cnl, jnl, hnl⟩ := R.negL
  obtain ⟨Tap, cap, jap, hap⟩ := R.adjPins
  obtain ⟨Tsz, csz, hsz⟩ := Kit.size_twin
  obtain ⟨Taf, caf, haf⟩ := GateTwin.affine_twin
  let S := cph + crd + crf + cix + cpo + cpl + cfl + cpg + cc1 + cc1o + cc2 + cc2o + cnl + cap + csz + caf +
    jph + jrd + jrf + jix + jpo + jpl + jfl + jpg + jc1 + jc1o + jc2 + jc2o + jnl + jap + 1
  let P : BProgs := ⟨Tph, Trd, Trf, Tix, Tpo, Tpl, Tsz, Taf, .seq Tfl (.seq Tpg (.seq Tc1 Tc2)), Tc1o, Tc2o,
    Tnl, Tap⟩
  have hS1 : 1 ≤ S := by omega
  have hcQ : 1 ≤ S * 21 ^ S := c_le' hS1
  refine ⟨P, S * 21 ^ S, S, hcQ, hS1, fun C₀ n p i H b hi => ?_⟩
  set cQ := S * 21 ^ S with hcQdef
  set t := tailWork C₀ n p i (4 * cQ) S with htdef
  set Bt := Bfin C₀ n p i b cQ S with hBtdef
  have hX := tailWork_ge (C₀ := C₀) (n := n) (p := p) (i := i) (c := 1) (j := S) le_rfl hS1
  have et : t = 4 * cQ * tailWork C₀ n p i 1 S := by rw [htdef]; unfold tailWork; ring
  have hts : tailSmall C₀ n p i + 1 ≤ t := by rw [et]; nlinarith
  have htd : dim (final C₀ n p) (i+1) + tailSmall C₀ n p i + 1 ≤ t := by rw [et]; nlinarith
  have hdrop : (final C₀ n p).drop (i+1) ≤ dim (final C₀ n p) (i+1) := by rw [dim_succ]; omega
  have hdi : dim (final C₀ n p) i ≤ dim (final C₀ n p) (i+1) := by rw [dim_succ]; omega
  have hvs : (ComplexStageSchedule.shape C₀ n p i).vSlot ≤ tailSmall C₀ n p i := by dsimp only [tailSmall]; omega
  have hL : (final C₀ n p).L ≤ tailSmall C₀ n p i := by dsimp only [tailSmall]; omega
  have hB1 : 1 ≤ Bt := by rw [hBtdef]; unfold Bfin; nlinarith
  have twc : ∀ {c j : ℕ}, c ≤ S → j ≤ S → tailWork C₀ n p i c j ≤ t := fun hc hj =>
    tailWork_mono' (le_trans (c_le' hc) (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))) hj
  have fitc : ∀ {x c : ℕ}, c ≤ S → x ≤ b + 1000 * t → x.size + c ≤ Bt := fun hc hx =>
    fitB (c_le' hc) hcQ hx
  have gA : ∀ {T : LProg} {c j : ℕ} {v : List ℤ}, c ≤ S → j ≤ S →
      IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => v)
        (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) →
      IsTwin T 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True) (fun _ _ => v) (fun _ => t) (fun _ => Bt) :=
    fun hc hj h => liftA b (c_le' hc) hj h
  have gph := gA (by omega) (by omega) (hph C₀ n p i b hi)
  have grd := gA (by omega) (by omega) (hrd C₀ n p i b hi)
  have l1 : (encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full).length ≤ t :=
    outLen gph (m := ⟨[], []⟩) rfl ⟨rfl, trivial⟩
  have l2 : (encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b)).length ≤ t :=
    outLen grd (m := ⟨[], []⟩) rfl ⟨rfl, trivial⟩
  rw [encGtL_length] at l1 l2
  have hp5 : pos₅ (final C₀ n p) (exponent C₀ n p) i b ≤ b + t := by rw [pos₅_eq]; omega
  have gs1 : IsTwin Tsz 2 (fun xs (_ : Mem) =>
      xs = [((final C₀ n p).drop (i+1) : ℤ), ((final C₀ n p).drop (i+1) : ℤ)] ∧ True)
      (fun _ _ => [(((final C₀ n p).drop (i+1)).size : ℤ)]) (fun _ => t) (fun _ => Bt) := by
    refine mono_K (pureT (hsz _ _ Nat.lt_two_pow_self)) ?_ ?_
    · rw [et]; have : csz ≤ 4 * cQ := by have := c_le' (show csz ≤ S by omega); omega
      nlinarith
    · rw [hBtdef]; unfold Bfin; have := c_le' (show csz ≤ S by omega); nlinarith
  have gs2 : IsTwin Tsz 2 (fun xs (_ : Mem) =>
      xs = [(((final C₀ n p).L + 2 : ℕ) : ℤ), (((final C₀ n p).L + 2 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => [(((final C₀ n p).L + 2).size : ℤ)]) (fun _ => t) (fun _ => Bt) := by
    refine mono_K (pureT (hsz _ _ Nat.lt_two_pow_self)) ?_ ?_
    · rw [et]; have : csz ≤ cQ := c_le' (show csz ≤ S by omega)
      nlinarith
    · rw [hBtdef]; unfold Bfin; have := c_le' (show csz ≤ S by omega); nlinarith
  have gaf1 : IsTwin Taf 3 (fun xs (_ : Mem) =>
      xs = [(dim (final C₀ n p) i : ℤ), 1, ((final C₀ n p).drop (i+1) : ℤ)] ∧ True)
      (fun _ _ => encL ((List.range ((final C₀ n p).drop (i+1))).map fun j => dim (final C₀ n p) i + 1 * j))
      (fun _ => t) (fun _ => Bt) := by
    refine mono_K (pureT (haf (dim (final C₀ n p) i) 1 ((final C₀ n p).drop (i+1)))) ?_ ?_
    · rw [et]; have : caf ≤ cQ := c_le' (show caf ≤ S by omega)
      nlinarith
    · refine fitc (show caf ≤ S by omega) ?_
      rw [dim_succ] at htd; omega
  have gaf2 : IsTwin Taf 3 (fun xs (_ : Mem) => xs = [0, 1, (dim (final C₀ n p) i : ℤ)] ∧ True)
      (fun _ _ => encL ((List.range (dim (final C₀ n p) i)).map fun j => 0 + 1 * j)) (fun _ => t) (fun _ => Bt) := by
    refine mono_K (pureT (haf 0 1 (dim (final C₀ n p) i))) ?_ ?_
    · rw [et]; have : caf ≤ cQ := c_le' (show caf ≤ S by omega)
      nlinarith
    · refine fitc (show caf ≤ S by omega) ?_
      omega
  have hb0 : (plan0 H b).base ≤ b + 200 * t := by rw [base0]; omega
  have et4 : 4 * tailWork C₀ n p i cQ S = t := (tw_mul 4 cQ S).symm
  have tq : tailWork C₀ n p i cQ S ≤ t := by omega
  have G0 : ∀ aC aπ : ℕ, Good0 H b aC aπ P t Bt := fun aC aπ =>
    { ph := gph
      rd := grd
      rf := gA (by omega) (by omega) (hrf C₀ n p i b hi)
      ix := gA (by omega) (by omega) (hix C₀ n p i b hi)
      po := gA (by omega) (by omega) (hpo C₀ n p i b hi)
      pl := gA (by omega) (by omega) (hpl C₀ n p i b hi)
      s1 := gs1
      s2 := gs2
      af1 := gaf1
      af2 := gaf2
      code := St0_mono H b aC aπ (code0 H b aC aπ
        (liftSt0 H b aC aπ (V := fun G => encGtL G.floorsG) (cj_le' (by omega) (by omega)) (by omega) hfl hb0)
        (liftSt0 H b aC aπ (V := fun G => encGtL G.phaseG) (cj_le' (by omega) (by omega)) (by omega) hpg hb0)
        (liftSt0 H b aC aπ (V := fun G => encGtL G.c₁.code) (cj_le' (by omega) (by omega)) (by omega) hc1 hb0)
        (liftSt0 H b aC aπ (V := fun G => encGtL G.c₂.code) (cj_le' (by omega) (by omega)) (by omega) hc2 hb0))
        et4.le
      c1o := St0_mono H b aC aπ
        (liftSt0 H b aC aπ (V := fun G => encL G.c₁.out) (cj_le' (by omega) (by omega)) (by omega) hc1o hb0) tq
      c2o := St0_mono H b aC aπ
        (liftSt0 H b aC aπ (V := fun G => encL G.c₂.out) (cj_le' (by omega) (by omega)) (by omega) hc2o hb0) tq
      hv := hv_fin hcQ hS1
      hB1 := hB1
      ht := hts }
  refine ⟨G0, fun aC aπ => ?_⟩
  have hw0 := stage0_inst H b 0 (encAP H.chosen).length (G0 _ _) (G0 0 (encAP H.chosen).length).code
  have lc : (encGtL (plan0 H b).code).length ≤ 80 * t + 240 :=
    outLen hw0 (colArgs_len _ _ _ _ _ _ _) ⟨rfl, colHeap_some' H⟩
  rw [encGtL_length] at lc
  have gnl : ∀ a : ℕ, IsTwin Tnl 4 (fun xs m => xs = [(dim (final C₀ n p) (i+1) : ℤ), (p6 H b : ℤ),
        ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ), (a : ℤ)] ∧ HeapAt m a (encAP H.chosen) ∧
        ∀ x y k, (H.chosen x y k).length = (ComplexStageSchedule.shape C₀ n p i).vSlot)
      (fun _ _ => encGtL (nL H b)) (fun _ => t) (fun _ => Bt) := by
    intro a
    have hw : cnl * (dim (final C₀ n p) (i+1) + 1) ^ 2 * ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) ^ jnl ≤ t := by
      refine le_trans ?_ (twc (c := cnl) (j := jnl) (by omega) (by omega))
      unfold tailWork
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    refine mono_K (hnl _ _ _ _ _) hw (fitc (show cnl ≤ S by omega) ?_)
    unfold p6; omega
  have gap : ∀ a : ℕ, IsTwin Tap 4 (fun xs m => xs = [(dim (final C₀ n p) (i+1) : ℤ), (p6 H b : ℤ),
        ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ), (a : ℤ)] ∧ HeapAt m a (encAP H.chosen) ∧
        ∀ x y k, (H.chosen x y k).length = (ComplexStageSchedule.shape C₀ n p i).vSlot)
      (fun _ _ => encAP (ColumnAdjoint.adjPins (p6 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot H.chosen))
      (fun _ => t) (fun _ => Bt) := by
    intro a
    have hw : cap * (dim (final C₀ n p) (i+1) + 1) ^ 2 * ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) ^ jap ≤ t := by
      refine le_trans ?_ (twc (c := cap) (j := jap) (by omega) (by omega))
      unfold tailWork
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    refine mono_K (hap _ _ _ _ _) hw (fitc (show cap ≤ S by omega) ?_)
    unfold p6; omega
  have lN : (encGtL (nL H b)).length ≤ t :=
    outLen (gnl 0) rfl ⟨rfl, by simpa using heapAt_append_self [] [] (encAP H.chosen), chosen_len H⟩
  rw [encGtL_length] at lN
  have hb1 : (plan1 H b).base ≤ b + 200 * t := by rw [base1]; unfold p6; omega
  exact
    { code := St1_mono H b aπ (code1 H b aπ
        (liftSt1 H b aπ (V := fun G => encGtL G.floorsG) (cj_le' (by omega) (by omega)) (by omega) hfl hb1)
        (liftSt1 H b aπ (V := fun G => encGtL G.phaseG) (cj_le' (by omega) (by omega)) (by omega) hpg hb1)
        (liftSt1 H b aπ (V := fun G => encGtL G.c₁.code) (cj_le' (by omega) (by omega)) (by omega) hc1 hb1)
        (liftSt1 H b aπ (V := fun G => encGtL G.c₂.code) (cj_le' (by omega) (by omega)) (by omega) hc2 hb1))
        et4.le
      c1o := St1_mono H b aπ
        (liftSt1 H b aπ (V := fun G => encL G.c₁.out) (cj_le' (by omega) (by omega)) (by omega) hc1o hb1) tq
      c2o := St1_mono H b aπ
        (liftSt1 H b aπ (V := fun G => encL G.c₂.out) (cj_le' (by omega) (by omega)) (by omega) hc2o hb1) tq
      nl := gnl aC
      ap := gap aC
      hl0 := lc
      hlN := lN }

private theorem work0_le {C₀ n p i cQ jT : ℕ} (hcQ : 1 ≤ cQ) (hjT : 1 ≤ jT) :
    80 * tailWork C₀ n p i (4 * cQ) jT + 240 ≤ tailWork C₀ n p i (1000000 * cQ) jT := by
  have h1 := tailWork_ge (C₀ := C₀) (n := n) (p := p) (i := i) (c := 1) (j := jT) le_rfl hjT
  have e4 : tailWork C₀ n p i (4 * cQ) jT = 4 * cQ * tailWork C₀ n p i 1 jT := by unfold tailWork; ring
  have e6 : tailWork C₀ n p i (1000000 * cQ) jT = 1000000 * cQ * tailWork C₀ n p i 1 jT := by
    unfold tailWork; ring
  rw [e4, e6]
  nlinarith

private theorem work1_le {C₀ n p i cQ jT : ℕ} (hcQ : 1 ≤ cQ) (hjT : 1 ≤ jT) :
    10000 * tailWork C₀ n p i (4 * cQ) jT + 30000 ≤ tailWork C₀ n p i (1000000 * cQ) jT := by
  have h1 := tailWork_ge (C₀ := C₀) (n := n) (p := p) (i := i) (c := 1) (j := jT) le_rfl hjT
  have e4 : tailWork C₀ n p i (4 * cQ) jT = 4 * cQ * tailWork C₀ n p i 1 jT := by unfold tailWork; ring
  have e6 : tailWork C₀ n p i (1000000 * cQ) jT = 1000000 * cQ * tailWork C₀ n p i 1 jT := by
    unfold tailWork; ring
  rw [e4, e6]
  nlinarith

/-! ## Section definitions (`w0_twin_of`, `w0c1_twin_of`, `w0c2_twin_of`, `adj_twin_of`, `w1c1_twin_of`, ...) -/

theorem w0_twin_of (R : BRowsJ) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encGtL (plan0 H b).code)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨P, cQ, jT, hcQ, hjT, hgood⟩ := rows_good_J R
  refine ⟨P.w0, 1000000 * cQ, jT, fun C₀ n p i H b aC aπ hi => ?_⟩
  have G0 := (hgood C₀ n p i H b hi).1 aC aπ
  exact mono_K (stage0_inst H b aC aπ G0 G0.code) (work0_le hcQ hjT) le_rfl

theorem w0c1_twin_of (R : BRowsJ) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encL (plan0 H b).c₁.out)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨P, cQ, jT, hcQ, hjT, hgood⟩ := rows_good_J R
  refine ⟨P.w0c1, 1000000 * cQ, jT, fun C₀ n p i H b aC aπ hi => ?_⟩
  have G0 := (hgood C₀ n p i H b hi).1 aC aπ
  exact mono_K (stage0_inst H b aC aπ G0 G0.c1o) (work0_le hcQ hjT) le_rfl

theorem w0c2_twin_of (R : BRowsJ) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encL (plan0 H b).c₂.out)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨P, cQ, jT, hcQ, hjT, hgood⟩ := rows_good_J R
  refine ⟨P.w0c2, 1000000 * cQ, jT, fun C₀ n p i H b aC aπ hi => ?_⟩
  have G0 := (hgood C₀ n p i H b hi).1 aC aπ
  exact mono_K (stage0_inst H b aC aπ G0 G0.c2o) (work0_le hcQ hjT) le_rfl

theorem adj_twin_of (R : BRowsJ) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encGtL (adjB H b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨P, cQ, jT, hcQ, hjT, hgood⟩ := rows_good_J R
  refine ⟨P.adj, 1000000 * cQ, jT, fun C₀ n p i H b aC aπ hi => ?_⟩
  have G0 := (hgood C₀ n p i H b hi).1 aC aπ
  have G1 := (hgood C₀ n p i H b hi).2 aC aπ
  have hw0 := stage0_inst H b aC aπ G0 G0.code
  have h1 := stage1_inst H b aC aπ G0 G1 hw0 G1.code
    (ex := P.nl.call 4 81 argsN) (U := encGtL (nL H b))
    (fun Rm _ hA xs hxs =>
      callP G1.nl rfl (ws_argsN (by norm_num)) (fun ys hy => by subst hy; exact hxs)
        (fun m hm => ⟨hA m hm, chosen_len H⟩) (Bfin C₀ n p i b cQ jT) le_rfl (fun Z _ => lit_argsN Z))
  refine (mono_K h1 (work1_le hcQ hjT) le_rfl).mono (fun _ _ _ h => h) ?_ (fun _ => le_rfl) (fun _ => le_rfl)
  intro _ _ _ _
  rw [adjB_eq, W5aeK.encGtL_append]

theorem w1c1_twin_of (R : BRowsJ) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encL (plan1 H b).c₁.out)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨P, cQ, jT, hcQ, hjT, hgood⟩ := rows_good_J R
  refine ⟨P.w1c1, 1000000 * cQ, jT, fun C₀ n p i H b aC aπ hi => ?_⟩
  have G0 := (hgood C₀ n p i H b hi).1 aC aπ
  have G1 := (hgood C₀ n p i H b hi).2 aC aπ
  have hw0 := stage0_inst H b aC aπ G0 G0.code
  have h1 := stage1_inst H b aC aπ G0 G1 hw0 G1.c1o (ex := .skip) (U := [])
    (fun Rm _ _ xs _ => mono_K (TW5.skip (k := 81) (fun ys m => ys = xs ∧ Rm m)) (Nat.zero_le _) (Nat.zero_le _))
  exact (mono_K h1 (work1_le hcQ hjT) le_rfl).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

theorem w1c2_twin_of (R : BRowsJ) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encL (plan1 H b).c₂.out)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨P, cQ, jT, hcQ, hjT, hgood⟩ := rows_good_J R
  refine ⟨P.w1c2, 1000000 * cQ, jT, fun C₀ n p i H b aC aπ hi => ?_⟩
  have G0 := (hgood C₀ n p i H b hi).1 aC aπ
  have G1 := (hgood C₀ n p i H b hi).2 aC aπ
  have hw0 := stage0_inst H b aC aπ G0 G0.code
  have h1 := stage1_inst H b aC aπ G0 G1 hw0 G1.c2o (ex := .skip) (U := [])
    (fun Rm _ _ xs _ => mono_K (TW5.skip (k := 81) (fun ys m => ys = xs ∧ Rm m)) (Nat.zero_le _) (Nat.zero_le _))
  exact (mono_K h1 (work1_le hcQ hjT) le_rfl).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

end

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
