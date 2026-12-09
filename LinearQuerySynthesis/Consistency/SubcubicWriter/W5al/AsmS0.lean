import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.AsmPre

set_option autoImplicit false

/-!
# A plan stage at `plan0 H b` (route `rt₀`)

After the prefix: the route tables of `rt₀` (`dr`, `cr` by `affine_twin`, copied to the heap; `rr`
is the slice of the permutation table from `dim i`), then the stage twin on `planArgs (plan0 H b)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds PlanTwin

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

/-- The arguments of a plan stage at `plan0 H b` (level 74). -/
def args0 : List Atom :=
  [.var 13, .var 15, .var 66, .var 11, .var 16, .var 49, .var 3, .var 7, .var 61, .var 14, .var 12, .var 24,
    .lit 1, .var 10, .var 8, .var 5, .var 6, .var 33, .lit 0, .lit 1, .var 24, .var 59, .var 27, .var 36,
    .var 39, .var 37, .var 42, .var 40, .var 45, .var 43, .var 73, .var 69, .var 72]

/-- **The continuation of a stage at `plan0`** (level 67). -/
def cont0 (af st : LProg) : LProg :=
  mt (af.call 3 67 [.var 15, .lit 1, .var 13]) 67 (
  mt (af.call 3 70 [.lit 0, .lit 1, .var 15]) 70 (
  .bind .add (.var 28) (.var 15) (
  st.call 33 74 args0)))

theorem stable_planHeap {P : RecordColumn.Shape} {d : ℕ} (G : ColumnWords.Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ) : StableH (PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR) := by
  unfold PlanHeap
  repeat (first | exact stableH_heapAt _ _ | exact stableH_const _ | apply stableH_and)

theorem lit_args0 (Z : ℕ) (hZ : 1 ≤ Z) : ∀ a ∈ args0, a.Lit Z := by
  intro a ha
  apply TW5.lit_lt_of_le
  simp only [args0, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h <;> subst h <;> simp [Atom.lmax] <;> omega

theorem ws_args0 : ∀ a ∈ args0, a.WS 74 := by
  intro a ha
  simp only [args0, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h <;> subst h <;> simp [Atom.WS]

section Inst

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aC aπ : ℕ)

theorem zp0 : (plan0 H b).zp = 0 := cZ_eq H.C (exponent C₀ n p) i

theorem op0 : (plan0 H b).op = 1 := cO_eq H.C (exponent C₀ n p) i

theorem n0 : (plan0 H b).n = ((final C₀ n p).drop (i+1)).size := rfl

theorem L0 : (plan0 H b).L = (final C₀ n p).L := rfl

theorem Q0 : (plan0 H b).Q = (final C₀ n p).Q := rfl

theorem ea0 : (plan0 H b).ea = (final C₀ n p).mixBits i := rfl

theorem ez0 : (plan0 H b).ez = (final C₀ n p).zBits := rfl

theorem va0 : (plan0 H b).va = (ComplexStageSchedule.shape C₀ n p i).vSlot := rfl

theorem vz0 : (plan0 H b).vz = 1 := rfl

theorem prec0 : (plan0 H b).prec = (final C₀ n p).prec := rfl

theorem bB0 : (plan0 H b).bB = (final C₀ n p).Bbits := rfl

theorem K10 : (plan0 H b).K₁ = (final C₀ n p).K₁ := rfl

theorem K20 : (plan0 H b).K₂ = (final C₀ n p).K₂ := rfl

theorem base0 : (plan0 H b).base = pos₅ (final C₀ n p) (exponent C₀ n p) i b := rfl

theorem a0 : (plan0 H b).a = H.chosen := rfl

theorem z0 : (plan0 H b).z = (phS (final C₀ n p) (exponent C₀ n p) i b).phase.refs := rfl

theorem reg0 : (plan0 H b).reg = idxP (final C₀ n p) (exponent C₀ n p) i b := by simp only [plan0, pl₀]

theorem T0 : (plan0 H b).T = pinO (final C₀ n p) (exponent C₀ n p) i b := by simp only [plan0, pl₀]

theorem lb0 : (plan0 H b).lb = pinL (final C₀ n p) (exponent C₀ n p) i b := by simp only [plan0, pl₀]

theorem Q_size' (C₀ n p : ℕ) : (final C₀ n p).Q.size = (final C₀ n p).Bbits * 2 + 1 := by
  rw [Q_size]; ring

theorem shp_s (C : Config) (i ea : ℕ) : (shp C i ea).s = C.drop (i+1) := rfl

theorem shp_k (C : Config) (i ea : ℕ) : (shp C i ea).k = dim C i := rfl

theorem shp_E (C : Config) (i ea : ℕ) : (shp C i ea).E =
    RecordColumn.Arrays.Route.E ea C.zBits C.rowBits + RecordColumn.Arrays.Route.E ea C.zBits C.rowBits := rfl

theorem shp_b (C : Config) (i ea : ℕ) : (shp C i ea).b = C.rowBits := rfl

theorem layb : H.F.layout.b = (final C₀ n p).mixBits i := rfl

/-- The heap of the stage at `plan0 H b`. -/
theorem planHeap0 {hZ hR hT hL hN hW aDR aCR : ℕ} {m : Mem}
    (hq : Q67 C₀ n p i b aC aπ H hZ hR hT hL hN hW m)
    (hDR : HeapAt m aDR (encL ((List.range ((final C₀ n p).drop (i+1))).map fun j =>
      dim (final C₀ n p) i + 1 * j)))
    (hCR : HeapAt m aCR (encL ((List.range (dim (final C₀ n p) i)).map fun j => 0 + 1 * j))) :
    PlanHeap (plan0 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot (wzN C₀ n p) aC hZ hR hT hL
      (aπ + dim (final C₀ n p) i) aDR aCR m := by
  obtain ⟨⟨⟨⟨⟨⟨⟨hC, hP⟩, hz⟩, hr⟩, ht⟩, hl⟩, -⟩, -⟩ := hq
  unfold PlanHeap
  rw [a0, z0, reg0, T0, lb0]
  refine ⟨hC, hz, hr, ht, hl, ?_, ?_, ?_, ?_, ?_⟩
  · show HeapAt m (aπ + dim (final C₀ n p) i) (PlanTwin.encRoute (rt₀ _ i _ _).rr)
    rw [route0_rr]
    have := TW5.heapAt_drop (encPerm_split (H.F.bank.perm i) ▸ hP)
    rwa [encPerm_len] at this
  · show HeapAt m aDR (PlanTwin.encRoute (rt₀ _ i _ _).dr)
    rw [route0_dr]; exact hDR
  · show HeapAt m aCR (PlanTwin.encRoute (rt₀ _ i _ _).cr)
    rw [route0_cr]; exact hCR
  · intro x y k; exact chosen_len H x y k
  · intro x y k
    exact (refs_len _ _ _ _ x y k).trans (wzN_eq C₀ n p i b).symm

set_option maxHeartbeats 1000000 in
/-- **A plan stage at `plan0 H b`**, the continuation after the prefix. -/
theorem cont0_twin {af st : LProg} {t Bt : ℕ} {V : List ℤ}
    (haf1 : IsTwin af 3 (fun xs (_ : Mem) =>
        xs = [(dim (final C₀ n p) i : ℤ), 1, ((final C₀ n p).drop (i+1) : ℤ)] ∧ True)
      (fun _ _ => encL ((List.range ((final C₀ n p).drop (i+1))).map fun j => dim (final C₀ n p) i + 1 * j))
      (fun _ => t) (fun _ => Bt))
    (haf2 : IsTwin af 3 (fun xs (_ : Mem) => xs = [0, 1, (dim (final C₀ n p) i : ℤ)] ∧ True)
      (fun _ _ => encL ((List.range (dim (final C₀ n p) i)).map fun j => 0 + 1 * j)) (fun _ => t) (fun _ => Bt))
    (hst : ∀ aZ aR aT aL aDR aCR : ℕ, IsTwin st 33 (fun xs m =>
        xs = planArgs (plan0 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot (wzN C₀ n p) aC aZ aR aT aL
          (aπ + dim (final C₀ n p) i) aDR aCR ∧
        PlanHeap (plan0 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot (wzN C₀ n p) aC aZ aR aT aL
          (aπ + dim (final C₀ n p) i) aDR aCR m)
      (fun _ _ => V) (fun _ => t) (fun _ => Bt))
    (hB1 : 1 ≤ Bt) (hZ hR hT hL hN hW : ℕ) :
    IsTwin (cont0 af st) 67
      (fun ys m => ys = env67 C₀ n p i b aC aπ hZ hR hT hL hN hW ∧ Q67 C₀ n p i b aC aπ H hZ hR hT hL hN hW m)
      (fun _ _ => V) (fun _ => 20 * t + 40) (fun _ => Bt) := by
  apply mono_K (hB := le_refl _)
  case h =>
    unfold cont0 mt
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact stable_Q67 _ _ _ _ _ _ _ _ _ _ _ _ _ _
    case hR =>
      exact callP haf1 rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; simp only [env67]; ev_simp_al)
        (fun _ _ => trivial) Bt le_rfl (fun Z hZ => by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> first | trivial | exact TW5.lit_lt_of_le (le_trans (by decide) (show 1 ≤ Z by omega)))
    intro hDR
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact stableH_and (stable_Q67 _ _ _ _ _ _ _ _ _ _ _ _ _ _) (stableH_heapAt _ _)
    case hR =>
      exact callP haf2 rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; simp only [env67]; ev_simp_al)
        (fun _ _ => trivial) Bt le_rfl (fun Z hZ => by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> first | trivial | exact TW5.lit_lt_of_le (le_trans (by decide) (show 1 ≤ Z by omega)))
    intro hCR
    apply bindKM .add (wsv' 28 73 (by norm_num)) (wsv' 15 73 (by norm_num))
      (x := ((aπ + dim (final C₀ n p) i : ℕ) : ℤ)) (hnext := rfl)
    · simp only [env67]; ev_simp_al; push_cast; ring
    · rintro Z m ⟨⟨hq, -⟩, -⟩ hM
      have hP := hq.1.1.1.1.1.1.2
      have h1 := hP.1
      have h2 := hM.2.2.2
      have h3 : (encPerm (H.F.bank.perm i)).length = dim (final C₀ n p) i + (final C₀ n p).drop (i+1) := by
        simp [encPerm]
      rw [h3] at h1
      simp only [Int.natAbs_natCast]
      omega
    exact callP (hst hZ hR hT hL hDR hCR) rfl ws_args0
      (fun xs hx => by
        subst hx
        simp only [env67, args0]
        ev_simp_al
        simp only [planArgs, n0, L0, Q0, ea0, ez0, va0, vz0, prec0, bB0, K10, K20, base0, zp0, op0, reg0, T0, lb0,
          shp_s, shp_k, shp_E, shp_b, layb, Q_size', encL, List.length_map, ← eN_eq]
        push_cast
        rfl)
      (fun m hm => planHeap0 H b aC aπ hm.1.1 hm.1.2 hm.2) Bt le_rfl (fun Z hZ => lit_args0 Z (by omega))
  case hW => omega

end Inst

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
