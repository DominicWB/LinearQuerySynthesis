import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2Defs
import LinearQuerySynthesis.Consistency.SubcubicSchedule

set_option autoImplicit false

/-! Supporting definitions and lemmas (`Q_eq`, `Q_size`, `prime_eq`, `prime_size`, `tailMaj`, `tailSmall_le`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open OracleRecords RecordRoot RecursiveSchedule SubcubicFile

theorem Q_eq (C₀ n p : ℕ) : (final C₀ n p).Q = 2 ^ (2 * (final C₀ n p).Bbits) := rfl

theorem Q_size (C₀ n p : ℕ) : (final C₀ n p).Q.size = 2 * (final C₀ n p).Bbits + 1 := by
  rw [Q_eq, Nat.size_pow]

theorem prime_eq (C₀ n p : ℕ) : (final C₀ n p).prime = RecursiveSchedule.prime n (final C₀ n p).L := rfl

theorem prime_size (C₀ n p : ℕ) : (final C₀ n p).prime.size ≤ n + (final C₀ n p).L + 2 := by
  rw [prime_eq]
  set L := (final C₀ n p).L
  have hq := (Nat.find_spec (primeExists n L)).2.1
  change RecursiveSchedule.prime n L ≤ 2 * (2 ^ n + L) at hq
  have h1 : L + 1 < 2 ^ (L + 1) := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h3 : 2 ^ n * (L + 2) ≤ 2 ^ n * 2 ^ (L + 1) := Nat.mul_le_mul_left _ (by omega)
  have h5 : 2 ^ (n + L + 2) = 2 * (2 ^ n * 2 ^ (L + 1)) := by
    rw [show n + L + 2 = n + (L + 1) + 1 by omega, pow_succ, pow_add]; ring
  refine Nat.size_le.mpr ?_
  have h6 : 2 * (2 ^ n + L) < 2 * (2 ^ n * (L + 2)) := by
    have : 2 ^ n + L < 2 ^ n * (L + 2) := by nlinarith
    omega
  omega

/-- A uniform majorant of `tailSmall` over the levels `i < J`. -/
noncomputable def tailMaj (C₀ n p : ℕ) : ℕ :=
  let C := final C₀ n p
  C.J + C.L + C.K + C.K₁ + C.K₂ + (2 * C.Bbits + 1) + C.Bbits + (n + C.L + 2) + C.prec + C.rowBits +
    C.zBits + (ComplexStageSchedule.U n p + ComplexStageSchedule.G C₀ n) + ComplexStageSchedule.U n p +
    ComplexStageSchedule.U n p + AssembledBit.W C + AssembledBit.D C + AssembledBit.K C +
    (3 * ComplexStageSchedule.U n p + 3 * ComplexStageSchedule.G C₀ n)

theorem tailSmall_le {C₀ n p i : ℕ} (hi : i < (final C₀ n p).J) : tailSmall C₀ n p i ≤ tailMaj C₀ n p := by
  obtain ⟨B, -⟩ := ComplexStageSchedule.scheduled C₀ n p i hi
  have hm : (final C₀ n p).mixBits i ≤ ComplexStageSchedule.U n p + ComplexStageSchedule.G C₀ n :=
    B.eMixed
  have hv := B.vSlot
  have e0 := grid_le (C₀ := C₀) (n := n) (p := p) (i := i) hi.le
  have e1 := grid_le (C₀ := C₀) (n := n) (p := p) (i := i + 1) hi
  have hq := Q_size C₀ n p
  have hp := prime_size C₀ n p
  unfold tailSmall tailMaj
  dsimp only
  omega

/-- **The small sizes are polynomial** for the scheduled configuration, with constants depending on
the walk constant `C₀` only (with `dim (i+1) ≤ 2^n`, `tailWork ≤ c' (2^n)^2 (1+n+p)^{c''}`). -/
theorem tailSmall_poly (C₀ : ℕ) : ∃ K c : ℕ, ∀ n p i : ℕ, i < (final C₀ n p).J →
    tailSmall C₀ n p i ≤ K * (1 + n + p) ^ c := by
  obtain ⟨fL, fK, fK₁, fB, fP, fR, fZ⟩ := fields_polyN C₀
  obtain ⟨wK, wK₂, -, wD, wW, -⟩ := words_polyN C₀
  have fJ := levels_polyN C₀
  have fU := U_polyN
  have fG := G_polyN C₀
  have a1 := ((((fJ.add fL).add fK).add fK₁).add wK₂)
  have a2 := (a1.add (((PolyN.const 2).mul fB).add (PolyN.const 1))).add fB
  have a3 := ((a2.add ((PolyN.var_n.add fL).add (PolyN.const 2))).add fP).add fR
  have a4 := ((a3.add fZ).add (fU.add fG)).add fU
  have a5 := (((a4.add fU).add wW).add wD).add wK
  have P := a5.add (((PolyN.const 3).mul fU).add ((PolyN.const 3).mul fG))
  obtain ⟨K, c, h⟩ := P
  refine ⟨K, c, fun n p i hi => (tailSmall_le hi).trans ?_⟩
  have := h n p 0
  simpa [tailMaj] using this

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis

