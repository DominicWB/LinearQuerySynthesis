import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.BProps
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.Kit
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.Kit
import LinearQuerySynthesis.Refined.GenXCost

set_option autoImplicit false

/-!
# Pure layout and route-table facts for column-stage assembly

The plan fields of `plan0 H b`, `plan1 H b` in terms of the public numbers, the word widths of the
chosen array, of the phase array and of the adjoint pins, the route tables as slices of the
permutation table, and the small-size bound `size (drop (i+1)) ≤ mixBits i + 1`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds PlanTwin

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

/-! ## Register widths of the word compilers -/

theorem comp_len {W z0 z1 : ℕ} : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → ∀ j, ((SLC.comp W z0 z1 k R n prog).2 j).length = W
  | [], k, R, n, hR, j => by simpa [SLC.comp] using hR j
  | ins :: is, k, R, n, hR, j => by
    simp only [SLC.comp]
    refine comp_len is _ _ (n + 1) (fun i => ?_) j
    by_cases h : i = n
    · subst h; simpa using Gen.compIns_snd_length hR ins
    · rw [Function.update_of_ne h]; exact hR i

theorem wout_len (W n : ℕ) (prog : List WIns) (j : ℕ) : (wout W n prog j).length = W :=
  comp_len prog _ _ n (fun i => by simp [inWords]) j

theorem xcomp_len {W z0 z1 : ℕ} : ∀ (prog : List Refined.XC.XIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → ∀ j, ((Refined.XC.xcomp W z0 z1 k R n prog).2 j).length = W
  | [], k, R, n, hR, j => by simpa [Refined.XC.xcomp] using hR j
  | ins :: is, k, R, n, hR, j => by
    simp only [Refined.XC.xcomp]
    refine xcomp_len is _ _ (n + 1) (fun i => ?_) j
    by_cases h : i = n
    · subst h; simpa using Refined.GenX.xcompIns_snd_length hR ins
    · rw [Function.update_of_ne h]; exact hR i

/-! ## The word widths of the plan inputs -/

section Widths

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem layout_b : H.F.layout.b = (final C₀ n p).mixBits i := rfl

theorem layout_outW : H.F.layout.outW = (ComplexStageSchedule.shape C₀ n p i).vSlot := rfl

/-- The chosen array: every word has the slot width. -/
theorem chosen_len (a b c) : (H.chosen a b c).length = H.F.layout.outW := by
  simp [ChildFrame.chosen, WiredScreenCandidate.Public.slices, WiredScreenCandidate.wordSlice,
    WiredScreen.wordPins]

/-- The phase array at record precision: every word has the layout width. -/
theorem refs_len (C : Config) (es : ℕ → ℕ) (i b : ℕ) (x y : Fin (C.drop (i+1))) (a : Fin 2) :
    ((phS C es i b).phase.refs x y a).length = (phS C es i b).phase.W := by
  unfold ZPhase.Layout.refs
  split
  · simp only [List.length_map, ZPhase.Layout.raw, Refined.PhaseC.phOut, Refined.XC.xwout]
    exact xcomp_len _ _ _ _ (fun _ => by simp [inWords]) _
  · simp

theorem phase_W (C : Config) (es : ℕ → ℕ) (i b : ℕ) :
    (phS C es i b).phase.W = (C.L + 2).size + 2 * C.K + 3 * C.zBits + 10 := rfl

/-- The adjoint pins: every word is one wider. -/
theorem adjPins_len {d : ℕ} (base W : ℕ) (a : ComplexFeedbackInput.ArrayPins d)
    (x y : Fin d) (k : Fin 2) :
    (ColumnAdjoint.adjPins base W a x y k).length = W + 1 := by
  unfold ColumnAdjoint.adjPins
  split
  · exact WiredScreen.resize_length _ _
  · simp only [RecordTerminalJobs.Op.out, List.length_map, ColumnWords.negOp]
    exact wout_len _ _ _ _

end Widths

/-! ## Public numbers -/

theorem cZ_eq (C : Config) (es : ℕ → ℕ) (i : ℕ) : cZ C es i = 0 := rfl

theorem cO_eq (C : Config) (es : ℕ → ℕ) (i : ℕ) : cO C es i = 1 := rfl

theorem Q_size (C₀ n p : ℕ) : (final C₀ n p).Q.size = 2 * (final C₀ n p).Bbits + 1 := by
  rw [show (final C₀ n p).Q = 2 ^ (2 * (final C₀ n p).Bbits) from rfl, Nat.size_pow]

theorem dim_succ (C : Config) (i : ℕ) : dim C (i+1) = dim C i + C.drop (i+1) := rfl

theorem pubArgs_get (C₀ n p i : ℕ) :
    pubArgs C₀ n p i = [(i : ℤ), ((final C₀ n p).J : ℤ), ((final C₀ n p).d₀ : ℤ),
      ((final C₀ n p).L : ℤ), ((final C₀ n p).K : ℤ), ((final C₀ n p).K₁ : ℤ), ((final C₀ n p).K₂ : ℤ),
      ((final C₀ n p).Q : ℤ), ((final C₀ n p).Bbits : ℤ), ((final C₀ n p).prime : ℤ),
      ((final C₀ n p).prec : ℤ), ((final C₀ n p).rowBits : ℤ), ((final C₀ n p).zBits : ℤ),
      ((final C₀ n p).drop (i+1) : ℤ), ((final C₀ n p).mixBits i : ℤ), (dim (final C₀ n p) i : ℤ),
      (dim (final C₀ n p) (i+1) : ℤ), (exponent C₀ n p i : ℤ), (exponent C₀ n p (i+1) : ℤ),
      (AssembledBit.W (final C₀ n p) : ℤ), (AssembledBit.D (final C₀ n p) : ℤ),
      (AssembledBit.K (final C₀ n p) : ℤ), (card (final C₀ n p) i : ℤ), (card (final C₀ n p) (i+1) : ℤ),
      ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ), (SubcubicFile.rowQ n p : ℤ)] := rfl

/-! ## Route tables -/

section Routes

variable {C : Config} {i : ℕ} (π : Equiv.Perm (Split C i)) (ea : ℕ)

theorem encPerm_split : encPerm π =
    encL (List.ofFn fun c : Fin (dim C i) => ((finSumFinEquiv (π (.inl c)) : Fin (dim C i + C.drop (i+1))) : ℕ)) ++
      encL (List.ofFn fun j : Fin (C.drop (i+1)) =>
        ((finSumFinEquiv (π (.inr j)) : Fin (dim C i + C.drop (i+1))) : ℕ)) := by
  unfold encPerm
  rw [← List.ofFn_eq_map, List.ofFn_add]
  simp only [encL, List.map_ofFn]
  congr 1
  · congr 1; funext c
    have h : finSumFinEquiv.symm (Fin.castAdd (C.drop (i+1)) c) =
        (Sum.inl c : Fin (dim C i) ⊕ Fin (C.drop (i+1))) := finSumFinEquiv_symm_apply_castAdd c
    simp only [Function.comp]
    rw [← h]; rfl
  · congr 1; funext j
    simp [Function.comp, finSumFinEquiv_symm_apply_natAdd]

theorem encPerm_len : (encL (List.ofFn fun c : Fin (dim C i) =>
    ((finSumFinEquiv (π (.inl c)) : Fin (dim C i + C.drop (i+1))) : ℕ))).length = dim C i := by
  simp [encL]

theorem route0_rr : PlanTwin.encRoute (rt₀ C i π ea).rr = encL (List.ofFn fun j : Fin (C.drop (i+1)) =>
    ((finSumFinEquiv (π (.inr j)) : Fin (dim C i + C.drop (i+1))) : ℕ)) := rfl

theorem route1_dr : PlanTwin.encRoute (rt₁ C i π ea).dr = encL (List.ofFn fun j : Fin (C.drop (i+1)) =>
    ((finSumFinEquiv (π (.inr j)) : Fin (dim C i + C.drop (i+1))) : ℕ)) := rfl

theorem route1_cr : PlanTwin.encRoute (rt₁ C i π ea).cr = encL (List.ofFn fun c : Fin (dim C i) =>
    ((finSumFinEquiv (π (.inl c)) : Fin (dim C i + C.drop (i+1))) : ℕ)) := rfl

theorem ofFn_eq_range {m : ℕ} (f : Fin m → ℕ) (g : ℕ → ℕ) (h : ∀ j : Fin m, f j = g j) :
    List.ofFn f = (List.range m).map g := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp [h]

theorem route0_dr : PlanTwin.encRoute (rt₀ C i π ea).dr =
    encL ((List.range (C.drop (i+1))).map fun j => dim C i + 1 * j) := by
  unfold PlanTwin.encRoute; congr 1
  exact ofFn_eq_range _ _ fun j => by simp only [rt₀, Nat.one_mul]; rfl

theorem route0_cr : PlanTwin.encRoute (rt₀ C i π ea).cr =
    encL ((List.range (dim C i)).map fun j => 0 + 1 * j) := by
  unfold PlanTwin.encRoute; congr 1
  exact ofFn_eq_range _ _ fun j => by simp only [rt₀, Nat.one_mul, Nat.zero_add]; rfl

theorem route1_rr : PlanTwin.encRoute (rt₁ C i π ea).rr =
    encL ((List.range (C.drop (i+1))).map fun j => dim C i + 1 * j) := by
  unfold PlanTwin.encRoute; congr 1
  exact ofFn_eq_range _ _ fun j => by simp only [rt₁, Nat.one_mul]; rfl

end Routes

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
