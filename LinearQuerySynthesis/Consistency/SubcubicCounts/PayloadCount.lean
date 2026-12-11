import LinearQuerySynthesis.Consistency.SubcubicCounts.PayCount
import LinearQuerySynthesis.Consistency.SubcubicCounts.ColLen

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.PayloadCount` (`rest_le`, `payGates_le`, `payGates_le_payCost`, `payGates_le_explicit`, `payload_count_frames`, `grow`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

namespace PayFree
open RecordPayload
attribute [-instance] Refined.instEnumPiFin

/-- Auxiliary specification `rest_le`. -/
theorem rest_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J) (base : ℕ)
    (code : List Gt) (hbase : base=width H.C (exponent C₀ n p) (i+1)+code.length) :
    (((p2 H.C (exponent C₀ n p) i (rowQ n p)).seq (p1 H.C (exponent C₀ n p) i)).gates base).length≤
      RecordRowKinds.blockCost H.C i (rowQ n p)+PermKinds.cost H.C (exponent C₀ n p) i := by
  let b' : Bank (final C₀ n p) := { H.F.bank with perm := fun j => GateFactor.front (final C₀ n p) j }
  have h2 := p2_at b' (eng H) (exponent C₀ n p) i (rowQ n p) hi (RecordRowKinds.pub_final C₀ n p i hi)
    code base hbase
  have h3 : base+((p2 H.C (exponent C₀ n p) i (rowQ n p)).gates base).length=
      width H.C (exponent C₀ n p) (i+1)+(code++(p2 H.C (exponent C₀ n p) i (rowQ n p)).gates base).length := by
    rw [List.length_append,←Nat.add_assoc,←hbase]
  have h4 := p1_at b' (eng H) (exponent C₀ n p) i hi rfl _ _ h3
  exact (seq_at hbase h2 h4).2.1

/--
 **The payload of a level within its budget, for every frame** (`payGates_length`
without `ct`, `idn`, `rows`, `perm`).
-/
theorem payGates_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J) :
    (payGates H).length≤ColKinds.cost H+
      (RecordRowKinds.blockCost H.C i (rowQ n p)+PermKinds.cost H.C (exponent C₀ n p) i) := by
  let Q := colPart H
  have hb : H.base+H.front.length=width H.C (exponent C₀ n p) (i+1)+H.front.length := rfl
  have h1 : H.base+H.front.length+(Q.gates (H.base+H.front.length)).length=
      width H.C (exponent C₀ n p) (i+1)+(H.front++Q.gates (H.base+H.front.length)).length := by
    rw [List.length_append,←Nat.add_assoc,←hb]
  have r := rest_le H hi _ _ h1
  have e : (payGates H).length=(Q.gates (H.base+H.front.length)).length+
      (((p2 H.C (exponent C₀ n p) i (rowQ n p)).seq (p1 H.C (exponent C₀ n p) i)).gates
        (H.base+H.front.length+(Q.gates (H.base+H.front.length)).length)).length := by
    show (Q.gates (H.base+H.front.length)++
      ((p2 H.C (exponent C₀ n p) i (rowQ n p)).seq (p1 H.C (exponent C₀ n p) i)).gates
        (H.base+H.front.length+(Q.gates (H.base+H.front.length)).length)).length=_
    exact List.length_append
  rw [e]
  exact Nat.add_le_add (ColKinds.gates_le_cost H hi) r

/--  The same in the budget notation `payCost`. -/
theorem payGates_le_payCost {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J) :
    (payGates H).length≤payCost H :=
  payGates_le H hi

/-- **Explicit constants**, for every frame. -/
theorem payGates_le_explicit {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J) :
    (payGates H).length≤
      (600000000000000000*ColCount.Sc C₀ n p^7+16002*(2000000*PayCount.Tb C₀ n p^3)^5)*(2^n)^2 := by
  have a := payGates_le H hi
  have b := ColCount.cost_le H hi
  have c := PayCount.pc_rest C₀ n p i (exponent C₀ n p) hi
  calc (payGates H).length ≤ _ := a
    _ ≤ 600000000000000000*(ColCount.Sc C₀ n p^7*(2^n)^2)+
          16002*((2000000*PayCount.Tb C₀ n p^3)^5*(2^n)^2) := Nat.add_le_add b c
    _ = _ := by ring

/-- **`N^2 poly(n+p)` for every frame**, one constant pair, independent of `r`. -/
theorem payload_count_frames (C₀ : ℕ) : ∃ (K : ℝ) (c : ℕ), ∀ (n p i : ℕ)
    (H : ChildFrame C₀ n p i (final C₀ n p)), i<H.C.J →
    (((payGates H).length : ℕ):ℝ)≤K*((2:ℝ)^n)^2*(((1+n+p : ℕ):ℝ))^c := by
  obtain ⟨K₁,c₁,h₁⟩ := ColCount.cost_quad C₀
  obtain ⟨K₂,c₂,h₂⟩ := PayCount.pc_restQuad C₀
  exact ⟨_,_,fun n p i H hi => PayCount.pc_combine n p 0 (payGates_le H hi)
    (h₁ n p 0 i H hi) (h₂ n p 0 i (exponent C₀ n p) hi)⟩

/-- A bound in `1+n+p` gives one in `1+n+p+r`. -/
theorem grow (n p r : ℕ) (K : ℝ) (c : ℕ) :
    K*((2:ℝ)^n)^2*(((1+n+p : ℕ):ℝ))^c≤max K 0*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c := by
  have s : (0:ℝ)≤((2:ℝ)^n)^2 := sq_nonneg _
  have a0 : (0:ℝ)≤((1+n+p : ℕ):ℝ) := Nat.cast_nonneg _
  have ab : ((1+n+p : ℕ):ℝ)≤((1+n+p+r : ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
  calc K*((2:ℝ)^n)^2*(((1+n+p : ℕ):ℝ))^c≤max K 0*((2:ℝ)^n)^2*(((1+n+p : ℕ):ℝ))^c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K 0) s) (pow_nonneg a0 c)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 ab c) (mul_nonneg (le_max_right K 0) s)

end PayFree

/--
 **COUNT-PAY.** Payload of one level is quadratic in the dimension.
Appendix J.3, “Full cost and coherent execution”: "each fit d^2 poly(n+p) at the stage".
-/
theorem payload_count {x : ℝ} (f : Fixed x) (cf S C₀ : ℕ) : ∃ (K : ℝ) (c : ℕ),
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      LegalTape C₀ n p r tape → ∀ i<(final C₀ n p).J,
      (((payGates (frame f cf S C₀ n p X tape i)).length : ℕ):ℝ)≤K*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c := by
  obtain ⟨K,c,h⟩ := PayFree.payload_count_frames C₀
  exact ⟨max K 0,c,fun n p r X tape _ i hi =>
    (h n p i (frame f cf S C₀ n p X tape i) hi).trans (PayFree.grow n p r K c)⟩

end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
