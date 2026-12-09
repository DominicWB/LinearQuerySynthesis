import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.AsmBound

set_option autoImplicit false

/-!
# Column-stage assembly twins at a single instance

`BProgs`: the programs of the inputs (A1, A2, the kit, `affine_twin`, B1-B4) and of B's six twins
(`w0`, `w0c1`, `w0c2`, `adj`, `w1c1`, `w1c2`). `Good0` / `Good1`: the inputs' twin facts at one
instance with a common work `t` and fit width `Bt`. `stage0_inst`, `stage1_inst`: a stage at `plan0`,
`plan1` from these.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds PlanTwin

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

/-- The programs of the inputs. -/
structure BProgs where
  ph : LProg
  rd : LProg
  rf : LProg
  ix : LProg
  po : LProg
  pl : LProg
  sz : LProg
  af : LProg
  code : LProg
  c1o : LProg
  c2o : LProg
  nl : LProg
  ap : LProg

namespace BProgs

variable (P : BProgs)

/-- The prefix with a continuation. -/
def pre (body : LProg) : LProg := prefixP P.ph P.rd P.rf P.ix P.po P.pl P.sz body

/-- **`w0`**: the words of `plan0`. -/
def w0 : LProg := P.pre (cont0 P.af P.code)
/-- **`w0c1`**. -/
def w0c1 : LProg := P.pre (cont0 P.af P.c1o)
/-- **`w0c2`**. -/
def w0c2 : LProg := P.pre (cont0 P.af P.c2o)
/-- **`adj`**: the negation layer, then the words of `plan1`. -/
def adj : LProg := P.pre (cont1 P.w0 P.nl P.ap P.af P.code (P.nl.call 4 81 argsN))
/-- **`w1c1`**. -/
def w1c1 : LProg := P.pre (cont1 P.w0 P.nl P.ap P.af P.c1o .skip)
/-- **`w1c2`**. -/
def w1c2 : LProg := P.pre (cont1 P.w0 P.nl P.ap P.af P.c2o .skip)

end BProgs

section Inst

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aC aπ : ℕ)

/-- A stage twin at `plan0` with value `V`. -/
def St0 (st : LProg) (V : List ℤ) (t Bt : ℕ) : Prop :=
  ∀ aZ aR aT aL aDR aCR : ℕ, IsTwin st 33 (fun xs m =>
      xs = planArgs (plan0 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot (wzN C₀ n p) aC aZ aR aT aL
        (aπ + dim (final C₀ n p) i) aDR aCR ∧
      PlanHeap (plan0 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot (wzN C₀ n p) aC aZ aR aT aL
        (aπ + dim (final C₀ n p) i) aDR aCR m)
    (fun _ _ => V) (fun _ => t) (fun _ => Bt)

/-- A stage twin at `plan1` with value `V`. -/
def St1 (st : LProg) (V : List ℤ) (t Bt : ℕ) : Prop :=
  ∀ aA aZ aR aT aL aRR : ℕ, IsTwin st 33 (fun xs m =>
      xs = planArgs (plan1 H b) ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) (wzN C₀ n p) aA aZ aR aT aL
        aRR (aπ + dim (final C₀ n p) i) aπ ∧
      PlanHeap (plan1 H b) ((ComplexStageSchedule.shape C₀ n p i).vSlot + 1) (wzN C₀ n p) aA aZ aR aT aL
        aRR (aπ + dim (final C₀ n p) i) aπ m)
    (fun _ _ => V) (fun _ => t) (fun _ => Bt)

/-- **The inputs of a stage at `plan0`**, at work `t` and fit width `Bt`. -/
structure Good0 (P : BProgs) (t Bt : ℕ) : Prop where
  ph : IsTwin P.ph 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
    (fun _ _ => encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full) (fun _ => t) (fun _ => Bt)
  rd : IsTwin P.rd 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
    (fun _ _ => encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b)) (fun _ => t) (fun _ => Bt)
  rf : IsTwin P.rf 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
    (fun _ _ => encAP (phS (final C₀ n p) (exponent C₀ n p) i b).phase.refs) (fun _ => t) (fun _ => Bt)
  ix : IsTwin P.ix 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
    (fun _ _ => encL (idxP (final C₀ n p) (exponent C₀ n p) i b)) (fun _ => t) (fun _ => Bt)
  po : IsTwin P.po 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
    (fun _ _ => encL (pinO (final C₀ n p) (exponent C₀ n p) i b)) (fun _ => t) (fun _ => Bt)
  pl : IsTwin P.pl 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
    (fun _ _ => encL (pinL (final C₀ n p) (exponent C₀ n p) i b)) (fun _ => t) (fun _ => Bt)
  s1 : IsTwin P.sz 2 (fun xs (_ : Mem) =>
      xs = [((final C₀ n p).drop (i+1) : ℤ), ((final C₀ n p).drop (i+1) : ℤ)] ∧ True)
    (fun _ _ => [(((final C₀ n p).drop (i+1)).size : ℤ)]) (fun _ => t) (fun _ => Bt)
  s2 : IsTwin P.sz 2 (fun xs (_ : Mem) =>
      xs = [(((final C₀ n p).L + 2 : ℕ) : ℤ), (((final C₀ n p).L + 2 : ℕ) : ℤ)] ∧ True)
    (fun _ _ => [(((final C₀ n p).L + 2).size : ℤ)]) (fun _ => t) (fun _ => Bt)
  af1 : IsTwin P.af 3 (fun xs (_ : Mem) =>
      xs = [(dim (final C₀ n p) i : ℤ), 1, ((final C₀ n p).drop (i+1) : ℤ)] ∧ True)
    (fun _ _ => encL ((List.range ((final C₀ n p).drop (i+1))).map fun j => dim (final C₀ n p) i + 1 * j))
    (fun _ => t) (fun _ => Bt)
  af2 : IsTwin P.af 3 (fun xs (_ : Mem) => xs = [0, 1, (dim (final C₀ n p) i : ℤ)] ∧ True)
    (fun _ _ => encL ((List.range (dim (final C₀ n p) i)).map fun j => 0 + 1 * j)) (fun _ => t) (fun _ => Bt)
  code : St0 H b aC aπ P.code (encGtL (plan0 H b).code) t Bt
  c1o : St0 H b aC aπ P.c1o (encL (plan0 H b).c₁.out) t Bt
  c2o : St0 H b aC aπ P.c2o (encL (plan0 H b).c₂.out) t Bt
  hv : ∀ x : ℕ, x ≤ b + 1000 * t + 1000 * (tailSmall C₀ n p i + 1) → ∀ Z, Bt ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z
  hB1 : 1 ≤ Bt
  ht : tailSmall C₀ n p i + 1 ≤ t

/-- **The further inputs of a stage at `plan1`.** -/
structure Good1 (P : BProgs) (t Bt : ℕ) : Prop where
  code : St1 H b aπ P.code (encGtL (plan1 H b).code) t Bt
  c1o : St1 H b aπ P.c1o (encL (plan1 H b).c₁.out) t Bt
  c2o : St1 H b aπ P.c2o (encL (plan1 H b).c₂.out) t Bt
  nl : IsTwin P.nl 4 (fun xs m => xs = [(dim (final C₀ n p) (i+1) : ℤ), (p6 H b : ℤ),
        ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ), (aC : ℤ)] ∧ HeapAt m aC (encAP H.chosen) ∧
        ∀ x y k, (H.chosen x y k).length = (ComplexStageSchedule.shape C₀ n p i).vSlot)
    (fun _ _ => encGtL (nL H b)) (fun _ => t) (fun _ => Bt)
  ap : IsTwin P.ap 4 (fun xs m => xs = [(dim (final C₀ n p) (i+1) : ℤ), (p6 H b : ℤ),
        ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ), (aC : ℤ)] ∧ HeapAt m aC (encAP H.chosen) ∧
        ∀ x y k, (H.chosen x y k).length = (ComplexStageSchedule.shape C₀ n p i).vSlot)
    (fun _ _ => encAP (ColumnAdjoint.adjPins (p6 H b) (ComplexStageSchedule.shape C₀ n p i).vSlot H.chosen))
    (fun _ => t) (fun _ => Bt)
  hl0 : 3 * (plan0 H b).code.length ≤ 80 * t + 240
  hlN : 3 * (nL H b).length ≤ t

theorem mono_t {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {u : List ℤ} {t t' Bt : ℕ}
    (h : IsTwin T k pre (fun _ _ => u) (fun _ => t) (fun _ => Bt)) (ht : t ≤ t') :
    IsTwin T k pre (fun _ _ => u) (fun _ => t') (fun _ => Bt) :=
  mono_K h ht le_rfl

/-- **A stage at `plan0`.** -/
theorem stage0_inst {P : BProgs} {t Bt : ℕ} (G : Good0 H b aC aπ P t Bt) {st : LProg} {V : List ℤ}
    (hst : St0 H b aC aπ st V t Bt) :
    IsTwin (P.pre (cont0 P.af st)) 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => V) (fun _ => 80 * t + 240) (fun _ => Bt) := by
  refine mono_K (prefix_twin H b aC aπ G.ph G.rd G.rf G.ix G.po G.pl G.s1 G.s2
    (fun x hx Z hZ => G.hv x (by have := G.ht; omega) Z hZ)
    (fun hZ hR hT hL hN hW => cont0_twin H b aC aπ G.af1 G.af2 hst G.hB1 hZ hR hT hL hN hW)) (by omega) le_rfl

/-- **A stage at `plan1`** (after the optional program `ex`). -/
theorem stage1_inst {P : BProgs} {t Bt : ℕ} (G : Good0 H b aC aπ P t Bt) (G1 : Good1 H b aC aπ P t Bt)
    (hw0 : IsTwin P.w0 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encGtL (plan0 H b).code) (fun _ => 80 * t + 240) (fun _ => Bt))
    {st ex : LProg} {V U : List ℤ} (hst : St1 H b aπ st V t Bt)
    (hex : ∀ (R : Mem → Prop), StableH R → (∀ m, R m → HeapAt m aC (encAP H.chosen)) → ∀ xs : List ℤ,
      argVals xs argsN = [(dim (final C₀ n p) (i+1) : ℤ), (p6 H b : ℤ),
        ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ), (aC : ℤ)] →
      IsTwin ex 81 (fun ys m => ys = xs ∧ R m) (fun _ _ => U) (fun _ => t) (fun _ => Bt)) :
    IsTwin (P.pre (cont1 P.w0 P.nl P.ap P.af st ex)) 29
      (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => U ++ V) (fun _ => 10000 * t + 30000) (fun _ => Bt) := by
  have l1 : (encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full).length ≤ t :=
    outLen G.ph (m := ⟨[], []⟩) rfl ⟨rfl, trivial⟩
  have l2 : (encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b)).length ≤ t :=
    outLen G.rd (m := ⟨[], []⟩) rfl ⟨rfl, trivial⟩
  rw [encGtL_length] at l1 l2
  have hp5 : pos₅ (final C₀ n p) (exponent C₀ n p) i b ≤ b + (80 * t + 240) := by rw [pos₅_eq]; omega
  have hle : t ≤ 80 * t + 240 := by omega
  refine mono_K (prefix_twin H b aC aπ (mono_t G.ph hle) (mono_t G.rd hle) (mono_t G.rf hle)
    (mono_t G.ix hle) (mono_t G.po hle) (mono_t G.pl hle) (mono_t G.s1 hle) (mono_t G.s2 hle)
    (fun x hx Z hZ => G.hv x (by have := G.ht; omega) Z hZ)
    (fun hZ hR hT hL hN hW => cont1_twin H b aC aπ hw0 (mono_t G1.nl hle) (mono_t G1.ap hle)
      (mono_t G.af1 hle) (fun R hR hA xs hxs => mono_t (hex R hR hA xs hxs) hle)
      (fun aA aZ aR aT aL aRR => mono_t (hst aA aZ aR aT aL aRR) hle) (by have := G1.hl0; omega)
      (by have := G1.hlN; omega) hp5 (fun x hx Z hZ => G.hv x (by have := G.ht; omega) Z hZ) G.hB1
      hZ hR hT hL hN hW)) (by omega) le_rfl

end Inst

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
