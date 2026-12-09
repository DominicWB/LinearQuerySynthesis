import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.AsmInst

set_option autoImplicit false

/-! # Six column-stage assembly twins from `BRows` (`w0_twin_of` … `w1c2_twin_of`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds PlanTwin

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

/-- The fit width of B's statements. -/
noncomputable def Bfin (C₀ n p i b cQ jT : ℕ) : ℕ :=
  (b + tailWork C₀ n p i (1000000 * cQ) jT).size + 1000000 * cQ * (tailSmall C₀ n p i + 1)

section Bounds

variable {C₀ n p i : ℕ}

theorem tw_mul (a c j : ℕ) : tailWork C₀ n p i (a * c) j = a * tailWork C₀ n p i c j := by
  unfold tailWork; ring

theorem fits_le {x M Z : ℕ} (h : x ≤ M) (hZ : M.size ≤ Z) : ((x : ℤ)).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  calc x ≤ M := h
    _ < 2 ^ M.size := Nat.lt_size_self M
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by omega) hZ

theorem size_part {b M Z : ℕ} {x : ℕ} (hx : x ≤ b + M) (hZ : (b + M).size ≤ Z) : x.size ≤ Z :=
  (Nat.size_le_size hx).trans hZ

/-- Values below `b + 1000 t + 1000 (tailSmall + 1)` fit `Bfin`. -/
theorem hv_fin {b cQ jT : ℕ} (hc : 1 ≤ cQ) (hj : 1 ≤ jT) :
    ∀ x : ℕ, x ≤ b + 1000 * tailWork C₀ n p i (4 * cQ) jT + 1000 * (tailSmall C₀ n p i + 1) →
      ∀ Z, Bfin C₀ n p i b cQ jT ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z := by
  intro x hx Z hZ
  have h1 := tailWork_ge (C₀ := C₀) (n := n) (p := p) (i := i) (c := 1) (j := jT) le_rfl hj
  have e4 : tailWork C₀ n p i (4 * cQ) jT = 4 * cQ * tailWork C₀ n p i 1 jT := by unfold tailWork; ring
  have e6 : tailWork C₀ n p i (1000000 * cQ) jT = 1000000 * cQ * tailWork C₀ n p i 1 jT := by
    unfold tailWork; ring
  rw [e4] at hx
  refine fits_le (M := b + tailWork C₀ n p i (1000000 * cQ) jT) ?_ (by unfold Bfin at hZ; omega)
  rw [e6]
  generalize tailWork C₀ n p i 1 jT = X at *
  have h2 : 1000 * (tailSmall C₀ n p i + 1) ≤ 1000 * cQ * X := by nlinarith
  nlinarith

theorem fitA {b c j cQ jT : ℕ} (hc : c ≤ cQ) (hj : j ≤ jT) :
    (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1) ≤ Bfin C₀ n p i b cQ jT := by
  unfold Bfin
  have h1 := tailWork_mono' (C₀ := C₀) (n := n) (p := p) (i := i) (show c ≤ 1000000 * cQ by omega) hj
  have h2 := Nat.size_le_size (Nat.add_le_add_left h1 b)
  have h3 : c * (tailSmall C₀ n p i + 1) ≤ 1000000 * cQ * (tailSmall C₀ n p i + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- A fit `(x).size + c` with `x ≤ b + K t`, `K ≤ 1000`, `c ≤ cQ`. -/
theorem fitB {b c cQ jT x : ℕ} (hc : c ≤ cQ) (hcQ : 1 ≤ cQ)
    (hx : x ≤ b + 1000 * tailWork C₀ n p i (4 * cQ) jT) : x.size + c ≤ Bfin C₀ n p i b cQ jT := by
  unfold Bfin
  have h1 : x ≤ b + tailWork C₀ n p i (1000000 * cQ) jT := by
    rw [tw_mul] at hx; rw [tw_mul]
    have := Nat.mul_le_mul_right (tailWork C₀ n p i cQ jT) (show 1000 * 4 ≤ 1000000 by norm_num)
    nlinarith
  have h2 := Nat.size_le_size h1
  have h3 : c ≤ 1000000 * cQ * (tailSmall C₀ n p i + 1) := by nlinarith
  omega

end Bounds

section Lift

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aC aπ : ℕ)

theorem liftA {T : LProg} {c j cQ jT : ℕ} {v : List ℤ} (hc : c ≤ cQ) (hj : j ≤ jT)
    (h : IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => v)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))) :
    IsTwin T 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True) (fun _ _ => v)
      (fun _ => tailWork C₀ n p i (4 * cQ) jT) (fun _ => Bfin C₀ n p i b cQ jT) :=
  mono_K (pureT h) (tailWork_mono' (by omega) hj) (fitA hc hj)

/-- One plan stage at `plan0`, lifted to work `tailWork cQ jT`. -/
theorem liftSt0 {T : LProg} {c j cQ jT : ℕ} {V : ∀ {P : RecordColumn.Shape} {d : ℕ}, ColumnWords.Plan P d → List ℤ}
    (hc : c * 21 ^ j ≤ cQ) (hj : j ≤ jT)
    (h : ∀ (P : RecordColumn.Shape) (d : ℕ) (G : ColumnWords.Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
      IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
          PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
        (fun _ _ => V G) (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j))
    (hbase : (plan0 H b).base ≤ b + 200 * tailWork C₀ n p i (4 * cQ) jT) :
    St0 H b aC aπ T (V (plan0 H b)) (tailWork C₀ n p i cQ jT) (Bfin C₀ n p i b cQ jT) := by
  intro aZ aR aT aL aDR aCR
  have hw : planWork (plan0 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot (wzN C₀ n p) c j ≤
      tailWork C₀ n p i cQ jT := (planWork0_le H b c j).trans (tailWork_mono' hc hj)
  refine mono_K (h _ _ _ _ _ _ _ _ _ _ _ _ _) hw ?_
  unfold planFit Bfin
  have hs := planSmall0_le H b
  have hc' : c ≤ cQ := le_trans (Nat.le_mul_of_pos_right c (Nat.one_le_pow _ _ (by norm_num))) hc
  have e4 : tailWork C₀ n p i (4 * cQ) jT = 4 * tailWork C₀ n p i cQ jT := tw_mul 4 cQ jT
  have e6 : tailWork C₀ n p i (1000000 * cQ) jT = 1000000 * tailWork C₀ n p i cQ jT := tw_mul 1000000 cQ jT
  have hx : (plan0 H b).base + planWork (plan0 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot (wzN C₀ n p) c j ≤
      b + tailWork C₀ n p i (1000000 * cQ) jT := by omega
  have h2 := Nat.size_le_size hx
  have h3 : c * (planSmall (plan0 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot (wzN C₀ n p) + 1) ≤ 1000000 * cQ * (tailSmall C₀ n p i + 1) := by
    have : planSmall (plan0 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot (wzN C₀ n p) + 1 ≤ 21 * (tailSmall C₀ n p i + 1) := by omega
    calc c * _ ≤ c * (21 * (tailSmall C₀ n p i + 1)) := Nat.mul_le_mul_left _ this
      _ ≤ _ := by nlinarith
  omega

theorem liftSt1 {T : LProg} {c j cQ jT : ℕ} {V : ∀ {P : RecordColumn.Shape} {d : ℕ}, ColumnWords.Plan P d → List ℤ}
    (hc : c * 21 ^ j ≤ cQ) (hj : j ≤ jT)
    (h : ∀ (P : RecordColumn.Shape) (d : ℕ) (G : ColumnWords.Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
      IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
          PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
        (fun _ _ => V G) (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j))
    (hbase : (plan1 H b).base ≤ b + 200 * tailWork C₀ n p i (4 * cQ) jT) :
    St1 H b aπ T (V (plan1 H b)) (tailWork C₀ n p i cQ jT) (Bfin C₀ n p i b cQ jT) := by
  intro aA aZ aR aT aL aRR
  have hw : planWork (plan1 H b) ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) (wzN C₀ n p) c j ≤
      tailWork C₀ n p i cQ jT := (planWork1_le H b c j).trans (tailWork_mono' hc hj)
  refine mono_K (h _ _ _ _ _ _ _ _ _ _ _ _ _) hw ?_
  unfold planFit Bfin
  have hs := planSmall1_le H b
  have hc' : c ≤ cQ := le_trans (Nat.le_mul_of_pos_right c (Nat.one_le_pow _ _ (by norm_num))) hc
  have e4 : tailWork C₀ n p i (4 * cQ) jT = 4 * tailWork C₀ n p i cQ jT := tw_mul 4 cQ jT
  have e6 : tailWork C₀ n p i (1000000 * cQ) jT = 1000000 * tailWork C₀ n p i cQ jT := tw_mul 1000000 cQ jT
  have hx : (plan1 H b).base + planWork (plan1 H b) ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) (wzN C₀ n p) c j ≤
      b + tailWork C₀ n p i (1000000 * cQ) jT := by omega
  have h2 := Nat.size_le_size hx
  have h3 : c * (planSmall (plan1 H b) ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) (wzN C₀ n p) + 1) ≤ 1000000 * cQ * (tailSmall C₀ n p i + 1) := by
    have : planSmall (plan1 H b) ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) (wzN C₀ n p) + 1 ≤ 21 * (tailSmall C₀ n p i + 1) := by omega
    calc c * _ ≤ c * (21 * (tailSmall C₀ n p i + 1)) := Nat.mul_le_mul_left _ this
      _ ≤ _ := by nlinarith
  omega

theorem code0 {T1 T2 T3 T4 : LProg} {t Bt : ℕ}
    (h1 : St0 H b aC aπ T1 (encGtL (plan0 H b).floorsG) t Bt) (h2 : St0 H b aC aπ T2 (encGtL (plan0 H b).phaseG) t Bt)
    (h3 : St0 H b aC aπ T3 (encGtL (plan0 H b).c₁.code) t Bt) (h4 : St0 H b aC aπ T4 (encGtL (plan0 H b).c₂.code) t Bt) :
    St0 H b aC aπ (.seq T1 (.seq T2 (.seq T3 T4))) (encGtL (plan0 H b).code) (4 * t) Bt := by
  intro aZ aR aT aL aDR aCR
  have hS := stable_planHeap (plan0 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot (wzN C₀ n p) aC aZ aR aT aL
    (aπ + dim (final C₀ n p) i) aDR aCR
  refine (seqP hS (h1 _ _ _ _ _ _) (seqP hS (h2 _ _ _ _ _ _) (seqP hS (h3 _ _ _ _ _ _) (h4 _ _ _ _ _ _)))).mono
    (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => by omega) (fun _ => le_rfl)
  simp only [ColumnWords.Plan.code, W5aeK.encGtL_append, List.append_assoc]

/-- The code twin at `plan1`. -/
theorem code1 {T1 T2 T3 T4 : LProg} {t Bt : ℕ}
    (h1 : St1 H b aπ T1 (encGtL (plan1 H b).floorsG) t Bt) (h2 : St1 H b aπ T2 (encGtL (plan1 H b).phaseG) t Bt)
    (h3 : St1 H b aπ T3 (encGtL (plan1 H b).c₁.code) t Bt) (h4 : St1 H b aπ T4 (encGtL (plan1 H b).c₂.code) t Bt) :
    St1 H b aπ (.seq T1 (.seq T2 (.seq T3 T4))) (encGtL (plan1 H b).code) (4 * t) Bt := by
  intro aA aZ aR aT aL aRR
  have hS := stable_planHeap (plan1 H b) ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) (wzN C₀ n p) aA aZ aR aT
    aL aRR (aπ + dim (final C₀ n p) i) aπ
  refine (seqP hS (h1 _ _ _ _ _ _) (seqP hS (h2 _ _ _ _ _ _) (seqP hS (h3 _ _ _ _ _ _) (h4 _ _ _ _ _ _)))).mono
    (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => by omega) (fun _ => le_rfl)
  simp only [ColumnWords.Plan.code, W5aeK.encGtL_append, List.append_assoc]

theorem St0_mono {T : LProg} {V : List ℤ} {t t' Bt : ℕ} (h : St0 H b aC aπ T V t Bt) (ht : t ≤ t') :
    St0 H b aC aπ T V t' Bt := fun _ _ _ _ _ _ => mono_t (h _ _ _ _ _ _) ht

theorem St1_mono {T : LProg} {V : List ℤ} {t t' Bt : ℕ} (h : St1 H b aπ T V t Bt) (ht : t ≤ t') :
    St1 H b aπ T V t' Bt := fun _ _ _ _ _ _ => mono_t (h _ _ _ _ _ _) ht

theorem colHeap_some' : ColHeap H 0 (encAP H.chosen).length ⟨[], encAP H.chosen ++ encPerm (H.F.bank.perm i)⟩ := by
  refine ⟨⟨by simp, fun j hj => ?_⟩, heapAt_append_self _ _ _⟩
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hj]

end Lift

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
