import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.AsmS0

set_option autoImplicit false

/-!
# A plan stage at `plan1 H b` (route `rt₁`)

After the prefix: `pos₆ b = pos₅ b + |(plan0 H b).code|` (by `count` over the stage-0 code twin), the
first wire `pos₆ b + |negL|` of the adjoint plan (by `count` over `negL_twin`), the adjoint pins
(`adjPins_twin`, copied to the heap, width `outW + 1`), the route tables of `rt₁` (`rr` by
`affine_twin`; `dr`, `cr` are slices of the permutation table), then an optional prefix program
`ex` (the negation layer itself, for `adj_twin`) and the stage twin on `planArgs (plan1 H b)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds PlanTwin

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

/-- The arguments of the negation layer and of the adjoint pins (level-independent atoms). -/
def argsN : List Atom := [.var 16, .var 69, .var 24, .var 27]

/-- The arguments of a plan stage at `plan1 H b` (level 81). -/
def args1 : List Atom :=
  [.var 13, .var 15, .var 66, .var 11, .var 16, .var 49, .var 3, .var 7, .var 61, .var 14, .var 12, .var 24,
    .lit 1, .var 10, .var 8, .var 5, .var 6, .var 72, .lit 0, .lit 1, .var 76, .var 59, .var 75, .var 36,
    .var 39, .var 37, .var 42, .var 40, .var 45, .var 43, .var 79, .var 80, .var 28]

/-- **The continuation of a stage at `plan1`** (level 67); `ex` runs at level 81 before the stage. -/
def cont1 (w0 nl ap af st ex : LProg) : LProg :=
  .count (w0.call 29 68 (idArgs 29)) (
  .bind .div (.var 67) (.lit 3) (
  .bind .add (.var 33) (.var 68) (
  .count (nl.call 4 71 argsN) (
  .bind .div (.var 70) (.lit 3) (
  .bind .add (.var 69) (.var 71) (
  mt (ap.call 4 73 argsN) 73 (
  .bind .add (.var 24) (.lit 1) (
  mt (af.call 3 77 [.var 15, .lit 1, .var 13]) 77 (
  .bind .add (.var 28) (.var 15) (
  .seq ex (st.call 33 81 args1)))))))))))

theorem lit_args1 (Z : ℕ) (hZ : 1 ≤ Z) : ∀ a ∈ args1, a.Lit Z := by
  intro a ha
  apply TW5.lit_lt_of_le
  simp only [args1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h <;> subst h <;> simp [Atom.lmax] <;> omega

theorem ws_args1 : ∀ a ∈ args1, a.WS 81 := by
  intro a ha
  simp only [args1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h <;> subst h <;> simp [Atom.WS]

theorem ws_argsN {d : ℕ} (hd : 70 ≤ d) : ∀ a ∈ argsN, a.WS d := by
  intro a ha
  simp only [argsN, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> simp [Atom.WS] <;> omega

theorem lit_argsN (Z : ℕ) : ∀ a ∈ argsN, a.Lit Z := by
  intro a ha
  simp only [argsN, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> trivial

section Inst

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aC aπ : ℕ)

/-- The first wire of the adjoint block. -/
noncomputable def p6 : ℕ := pos₅ (final C₀ n p) (exponent C₀ n p) i b + (plan0 H b).code.length

theorem pos6_eq : pos₆ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b H.F.layout.outW H.chosen b =
    p6 H b := rfl

/-- The negation layer of the level. -/
noncomputable def nL : List Gt := ColumnAdjoint.negL (p6 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot H.chosen

theorem adjB_eq : adjB H b = nL H b ++ (plan1 H b).code := rfl

theorem zp1 : (plan1 H b).zp = 0 := cZ_eq H.C (exponent C₀ n p) i

theorem op1 : (plan1 H b).op = 1 := cO_eq H.C (exponent C₀ n p) i

theorem n1 : (plan1 H b).n = ((final C₀ n p).drop (i+1)).size := rfl

theorem L1 : (plan1 H b).L = (final C₀ n p).L := rfl

theorem Q1 : (plan1 H b).Q = (final C₀ n p).Q := rfl

theorem ea1 : (plan1 H b).ea = (final C₀ n p).mixBits i := rfl

theorem ez1 : (plan1 H b).ez = (final C₀ n p).zBits := rfl

theorem va1 : (plan1 H b).va = (ComplexStageSchedule.shape C₀ n p i).vSlot := rfl

theorem vz1 : (plan1 H b).vz = 1 := rfl

theorem prec1 : (plan1 H b).prec = (final C₀ n p).prec := rfl

theorem bB1 : (plan1 H b).bB = (final C₀ n p).Bbits := rfl

theorem K11 : (plan1 H b).K₁ = (final C₀ n p).K₁ := rfl

theorem K21 : (plan1 H b).K₂ = (final C₀ n p).K₂ := rfl

theorem base1 : (plan1 H b).base = p6 H b + (nL H b).length := by simp only [plan1, pl₁]; rfl

theorem a1 : (plan1 H b).a = ColumnAdjoint.adjPins (p6 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot H.chosen := by
  simp only [plan1, pl₁]; rfl

theorem z1 : (plan1 H b).z = (phS (final C₀ n p) (exponent C₀ n p) i b).phase.refs := rfl

theorem reg1 : (plan1 H b).reg = idxP (final C₀ n p) (exponent C₀ n p) i b := by simp only [plan1, pl₁]

theorem T1 : (plan1 H b).T = pinO (final C₀ n p) (exponent C₀ n p) i b := by simp only [plan1, pl₁]

theorem lb1 : (plan1 H b).lb = pinL (final C₀ n p) (exponent C₀ n p) i b := by simp only [plan1, pl₁]

theorem route1_rr' : PlanTwin.encRoute (plan1 H b).R.rr =
    encL ((List.range ((final C₀ n p).drop (i+1))).map fun j => dim (final C₀ n p) i + 1 * j) :=
  route1_rr (H.F.bank.perm i) _

/-- The plan-stage parameters at `plan1 H b`, in the form the environment holds them. -/
theorem planArgs1_eq (aA hZ hR hT hL aRR : ℕ) :
    planArgs (plan1 H b) (((ComplexStageSchedule.shape C₀ n p i).vSlot) + 1) (wzN C₀ n p) aA hZ hR hT hL aRR (aπ + dim (final C₀ n p) i) aπ =
      [(((final C₀ n p).drop (i+1) : ℕ) : ℤ), ((dim (final C₀ n p) i : ℕ) : ℤ), ((eN C₀ n p i + eN C₀ n p i : ℕ) : ℤ),
      (((final C₀ n p).rowBits : ℕ) : ℤ), ((dim (final C₀ n p) (i+1) : ℕ) : ℤ), ((((final C₀ n p).drop (i+1)).size : ℕ) : ℤ),
      (((final C₀ n p).L : ℕ) : ℤ), (((final C₀ n p).Q : ℕ) : ℤ), (((final C₀ n p).Bbits * 2 + 1 : ℕ) : ℤ), (((final C₀ n p).mixBits i : ℕ) : ℤ),
      (((final C₀ n p).zBits : ℕ) : ℤ), (((ComplexStageSchedule.shape C₀ n p i).vSlot : ℕ) : ℤ), 1, (((final C₀ n p).prec : ℕ) : ℤ), (((final C₀ n p).Bbits : ℕ) : ℤ),
      (((final C₀ n p).K₁ : ℕ) : ℤ), (((final C₀ n p).K₂ : ℕ) : ℤ), ((p6 H b + (nL H b).length : ℕ) : ℤ), 0, 1,
      ((((ComplexStageSchedule.shape C₀ n p i).vSlot) + 1 : ℕ) : ℤ), ((wzN C₀ n p : ℕ) : ℤ), ((aA : ℕ) : ℤ), ((hZ : ℕ) : ℤ), ((hR : ℕ) : ℤ),
      (((encL (idxP (final C₀ n p) (exponent C₀ n p) i b)).length : ℕ) : ℤ), ((hT : ℕ) : ℤ),
      (((encL (pinO (final C₀ n p) (exponent C₀ n p) i b)).length : ℕ) : ℤ), ((hL : ℕ) : ℤ),
      (((encL (pinL (final C₀ n p) (exponent C₀ n p) i b)).length : ℕ) : ℤ), ((aRR : ℕ) : ℤ),
      ((aπ + dim (final C₀ n p) i : ℕ) : ℤ), ((aπ : ℕ) : ℤ)] := by
  simp only [planArgs, n1, L1, Q1, ea1, ez1, va1, vz1, prec1, bB1, K11, K21, base1, zp1, op1, reg1, T1, lb1,
    shp_s, shp_k, shp_E, shp_b, layb, Q_size', encL, List.length_map, ← eN_eq, Nat.cast_one, Nat.cast_zero]

/-- The heap of the stage at `plan1 H b`. -/
theorem planHeap1 {hZ hR hT hL hN hW aA aRR : ℕ} {m : Mem}
    (hq : Q67 C₀ n p i b aC aπ H hZ hR hT hL hN hW m)
    (hA : HeapAt m aA (encAP (ColumnAdjoint.adjPins (p6 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot H.chosen)))
    (hRR : HeapAt m aRR (encL ((List.range ((final C₀ n p).drop (i+1))).map fun j =>
      dim (final C₀ n p) i + 1 * j))) :
    PlanHeap (plan1 H b) ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) (wzN C₀ n p) aA hZ hR hT hL
      aRR (aπ + dim (final C₀ n p) i) aπ m := by
  obtain ⟨⟨⟨⟨⟨⟨⟨hC, hP⟩, hz⟩, hr⟩, ht⟩, hl⟩, -⟩, -⟩ := hq
  unfold PlanHeap
  rw [a1, z1, reg1, T1, lb1]
  refine ⟨hA, hz, hr, ht, hl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [route1_rr']; exact hRR
  · show HeapAt m (aπ + dim (final C₀ n p) i) (PlanTwin.encRoute (rt₁ _ i _ _).dr)
    rw [route1_dr]
    have := TW5.heapAt_drop (encPerm_split (H.F.bank.perm i) ▸ hP)
    rwa [encPerm_len] at this
  · show HeapAt m aπ (PlanTwin.encRoute (rt₁ _ i _ _).cr)
    rw [route1_cr]
    exact TW5.heapAt_take (encPerm_split (H.F.bank.perm i) ▸ hP)
  · intro x y k; exact adjPins_len _ _ _ x y k
  · intro x y k
    exact (refs_len _ _ _ _ x y k).trans (wzN_eq C₀ n p i b).symm

set_option maxHeartbeats 1000000 in
/-- **A plan stage at `plan1 H b`**, the continuation after the prefix. -/
theorem cont1_twin {w0 nl ap af st ex : LProg} {t Bt : ℕ} {V U : List ℤ}
    (hw0 : IsTwin w0 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encGtL (plan0 H b).code) (fun _ => t) (fun _ => Bt))
    (hnl : IsTwin nl 4 (fun xs m => xs = [(dim (final C₀ n p) (i+1) : ℤ), (p6 H b : ℤ),
        ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ), (aC : ℤ)] ∧ HeapAt m aC (encAP H.chosen) ∧
        ∀ x y k, (H.chosen x y k).length = (ComplexStageSchedule.shape C₀ n p i).vSlot)
      (fun _ _ => encGtL (nL H b)) (fun _ => t) (fun _ => Bt))
    (hap : IsTwin ap 4 (fun xs m => xs = [(dim (final C₀ n p) (i+1) : ℤ), (p6 H b : ℤ),
        ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ), (aC : ℤ)] ∧ HeapAt m aC (encAP H.chosen) ∧
        ∀ x y k, (H.chosen x y k).length = (ComplexStageSchedule.shape C₀ n p i).vSlot)
      (fun _ _ => encAP (ColumnAdjoint.adjPins (p6 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot H.chosen))
      (fun _ => t) (fun _ => Bt))
    (haf : IsTwin af 3 (fun xs (_ : Mem) =>
        xs = [(dim (final C₀ n p) i : ℤ), 1, ((final C₀ n p).drop (i+1) : ℤ)] ∧ True)
      (fun _ _ => encL ((List.range ((final C₀ n p).drop (i+1))).map fun j => dim (final C₀ n p) i + 1 * j))
      (fun _ => t) (fun _ => Bt))
    (hex : ∀ (R : Mem → Prop), StableH R → (∀ m, R m → HeapAt m aC (encAP H.chosen)) → ∀ xs : List ℤ,
      argVals xs argsN = [(dim (final C₀ n p) (i+1) : ℤ), (p6 H b : ℤ),
        ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ), (aC : ℤ)] →
      IsTwin ex 81 (fun ys m => ys = xs ∧ R m) (fun _ _ => U) (fun _ => t) (fun _ => Bt))
    (hst : ∀ aA aZ aR aT aL aRR : ℕ, IsTwin st 33 (fun xs m =>
        xs = planArgs (plan1 H b) ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) (wzN C₀ n p) aA aZ aR aT aL
          aRR (aπ + dim (final C₀ n p) i) aπ ∧
        PlanHeap (plan1 H b) ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) (wzN C₀ n p) aA aZ aR aT aL
          aRR (aπ + dim (final C₀ n p) i) aπ m)
      (fun _ _ => V) (fun _ => t) (fun _ => Bt))
    (hl0 : 3 * (plan0 H b).code.length ≤ t) (hlN : 3 * (nL H b).length ≤ t)
    (hp5 : pos₅ (final C₀ n p) (exponent C₀ n p) i b ≤ b + t)
    (hv : ∀ x : ℕ, x ≤ b + 4 * t + tailSmall C₀ n p i + 20 → ∀ Z, Bt ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z)
    (hB1 : 1 ≤ Bt) (hZ hR hT hL hN hW : ℕ) :
    IsTwin (cont1 w0 nl ap af st ex) 67
      (fun ys m => ys = env67 C₀ n p i b aC aπ hZ hR hT hL hN hW ∧ Q67 C₀ n p i b aC aπ H hZ hR hT hL hN hW m)
      (fun _ _ => U ++ V) (fun _ => 40 * t + 80) (fun _ => Bt) := by
  have hvs : (ComplexStageSchedule.shape C₀ n p i).vSlot ≤ tailSmall C₀ n p i := by
    dsimp only [tailSmall]; omega
  have hS := stable_Q67 C₀ n p i b aC aπ H hZ hR hT hL hN hW
  apply mono_K (hB := le_refl _)
  case h =>
    unfold cont1 mt
    apply count_K hS
    · exact callP hw0 (idArgs_length 29) (ws_id' (by norm_num : 29 ≤ 68))
        (fun xs hx => by obtain ⟨t', rfl⟩ := hx; simp only [env67, List.append_assoc]; exact args29' C₀ n p i b aC aπ _)
        (fun m hm => hm.1.1.1.1.1.1) Bt le_rfl (fun _ _ => lit_id')
    · rfl
    apply bind_K .div (wsv' 67 68 (by norm_num)) (wsl' 3 68) (x := ((plan0 H b).code.length : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · simp only [env67]; ev_simp_al; rw [encGtL_length]; push_cast; omega
    apply bind_K .add (wsv' 33 69 (by norm_num)) (wsv' 68 69 (by norm_num)) (x := (p6 H b : ℤ))
      (hxB := fun Z hZ => hv _ (by unfold p6; omega) Z hZ) (hnext := rfl)
    · simp only [env67]; ev_simp_al; unfold p6; push_cast; ring
    apply count_K hS
    · exact callP hnl rfl (ws_argsN (by norm_num))
        (fun xs hx => by obtain ⟨t', rfl⟩ := hx; simp only [env67, argsN]; ev_simp_al)
        (fun m hm => ⟨hm.1.1.1.1.1.1.1, chosen_len H⟩) Bt le_rfl (fun Z _ => lit_argsN Z)
    · rfl
    apply bind_K .div (wsv' 70 71 (by norm_num)) (wsl' 3 71) (x := ((nL H b).length : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · simp only [env67]; ev_simp_al; rw [encGtL_length]; push_cast; omega
    apply bind_K .add (wsv' 69 72 (by norm_num)) (wsv' 71 72 (by norm_num))
      (x := ((p6 H b + (nL H b).length : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by unfold p6; omega) Z hZ) (hnext := rfl)
    · simp only [env67]; ev_simp_al; push_cast; ring
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact hS
    case hR =>
      exact callP hap rfl (ws_argsN (by norm_num))
        (fun xs hx => by subst hx; simp only [env67, argsN]; ev_simp_al)
        (fun m hm => ⟨hm.1.1.1.1.1.1.1, chosen_len H⟩) Bt le_rfl (fun Z _ => lit_argsN Z)
    intro hA
    apply bind_K .add (wsv' 24 76 (by norm_num)) (wsl' 1 76)
      (x := (((ComplexStageSchedule.shape C₀ n p i).vSlot + 1 : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · simp only [env67]; ev_simp_al; push_cast; ring
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact stableH_and hS (stableH_heapAt _ _)
    case hR =>
      exact callP haf rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; rfl)
        (fun _ _ => True.intro) Bt le_rfl (fun Z hZ => by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> first | exact True.intro | exact TW5.lit_lt_of_le (le_trans (by decide) (show 1 ≤ Z by omega)))
    intro hRR
    apply bindKM .add (wsv' 28 80 (by norm_num)) (wsv' 15 80 (by norm_num))
      (x := ((aπ + dim (final C₀ n p) i : ℕ) : ℤ)) (hnext := rfl)
    · exact (Nat.cast_add aπ (dim (final C₀ n p) i)).symm
    · rintro Z m ⟨⟨hq, -⟩, -⟩ hM
      have hP := hq.1.1.1.1.1.1.2
      have h1 := hP.1
      have h2 := hM.2.2.2
      have h3 : (encPerm (H.F.bank.perm i)).length = dim (final C₀ n p) i + (final C₀ n p).drop (i+1) := by
        simp [encPerm]
      rw [h3] at h1
      simp only [Int.natAbs_natCast]
      omega
    apply seqP (stableH_and (stableH_and hS (stableH_heapAt _ _)) (stableH_heapAt _ _))
    · exact hex _ (stableH_and (stableH_and hS (stableH_heapAt _ _)) (stableH_heapAt _ _))
        (fun m hm => hm.1.1.1.1.1.1.1.1.1) _ (by simp only [argVals, argsN, List.map_cons, List.map_nil, Atom.ev, env67, List.append_assoc, List.cons_append, List.nil_append]; rfl)
    · exact callP (hst hA hZ hR hT hL hRR) rfl ws_args1
        (fun xs hx => by
          subst hx
          rw [planArgs1_eq]
          simp only [argVals, args1, List.map_cons, List.map_nil, Atom.ev, env67, List.append_assoc,
            List.cons_append, List.nil_append]
          rfl)
        (fun m hm => planHeap1 H b aC aπ hm.1.1 hm.1.2 hm.2) Bt le_rfl (fun Z hZ => lit_args1 Z (by omega))
  case hW => omega

end Inst

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
