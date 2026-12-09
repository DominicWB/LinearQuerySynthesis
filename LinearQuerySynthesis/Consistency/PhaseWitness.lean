import LinearQuerySynthesis.PaperRoute.Theorem61

/-! # Theorem F.1: a term of `Sec6.PhaseCircuits`, and the labelled-column endpoint instantiated with it -/

/-!
Manuscript, `oracle_synthesis_10-12-26.tex` l.1962 (Theorem F.1): "each phase is computable with a
reversible circuit of size polynomial in `b_λ`, `log d` and the number of precision bits".
The docstring of `Sec6.PhaseCircuits` names a witness of this premise for a uniform family
(`z = 1`, `circ P i` the single gate `X` on bit `P` of the real word); no declaration built it.

* `Sec6.PhaseCircuits.unit`: that witness, a term of `PhaseCircuits KZ cZ b s d (fun _ _ => 1)` for
  every `KZ ≥ 1`, with no work qubit and cost `0` (`PhaseCircuits.unit_cost`).
* **`Sec6.labelled_columns_unit`**: the labelled-column endpoint `Sec6.labelled_columns`
  (Theorem F.1) instantiated at the phases `z = 1` and this term: with circuit arguments `MulAddCircuits` and `FlagRotCircuits`. The package proves `Sec6.mulAddCircuits` and derives the flag-rotation argument from the two named published hypotheses in `FlagRotProof.flagRotCircuits_of_published`.
* `Sec6.swapV_hyps`: the remaining hypotheses of the endpoint are met by the exchange matrix on
  `k = s = 1` with `D = 0 = X Y†`, `X = Y = 0`, `r = 0`.
* **`Sec6.labelled_columns_unit_swap`**: for that matrix and the unit phases the conclusion of
  Theorem F.1 is reached, so the hypotheses of the endpoint are jointly satisfiable when supplied with the two circuit arguments above.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Gates
open LinearQuerySynthesis.Machine (LinProg LinOp)

namespace PhaseCircuits

/-- The wire of bit `P` of the real part of the output word. -/
def unitWire (b P : ℕ) : (Fin b ⊕ CWord (P + 2)) ⊕ Fin 0 :=
  Sum.inl (Sum.inr (false, ⟨P, by omega⟩))

/-- The output word of the unit phase: bit `P` of the real part (the word of `2^P`). -/
def unitWord (P : ℕ) : CWord (P + 2) → Bool := fun q => decide (q = (false, ⟨P, by omega⟩))

theorem cwVal_unitWord (P : ℕ) : cwVal (P + 2) P (unitWord P) = 1 := by
  have h1 : (twos fun i : Fin (P + 2) => unitWord P (false, i)) = 2 ^ P := by
    unfold twos unitWord
    rw [Finset.sum_eq_single (⟨P, by omega⟩ : Fin (P + 2))]
    · simp
    · intro i _ hi
      have : ¬ ((false, i) = ((false, ⟨P, by omega⟩) : CWord (P + 2))) := by
        intro h; exact hi (Prod.mk.inj h).2
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (twos fun i : Fin (P + 2) => unitWord P (true, i)) = 0 := by
    unfold twos unitWord
    refine Finset.sum_eq_zero fun i _ => ?_
    simp
  unfold cwVal cwInt
  rw [h1, h2]
  apply Complex.ext <;> simp

/-- **A term of `PhaseCircuits`**: the unit phases `z = 1`, each computed by the single gate `X`
on bit `P` of the real word, with no work qubit. One gate, so the size premise holds for every
`KZ ≥ 1` and every exponent `cZ`. -/
def unit (KZ cZ b s d : ℕ) (hKZ : 1 ≤ KZ) : PhaseCircuits KZ cZ b s d (fun _ _ => 1) where
  work := fun _ _ => 0
  circ := fun P _ => [Gate.X (unitWire b P)]
  wf := fun P i g hg => by
    have : g = Gate.X (unitWire b P) := by simpa using hg
    subst this
    trivial
  size := fun P i => by
    have h1 : 1 ≤ (1 + b + Nat.clog 2 (d + 1) + P) ^ cZ := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ KZ * (1 + b + Nat.clog 2 (d + 1) + P) ^ cZ := Nat.mul_pos hKZ h1
    simpa using h2
  spec := fun P i l => by
    refine ⟨unitWord P, ?_, ?_⟩
    · rw [cwVal_unitWord, sub_self, norm_zero]
      positivity
    · have hcl : ∀ g ∈ ([Gate.X (unitWire b P)] : Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin 0)),
          Col.IsCl g := by
        intro g hg
        have : g = Gate.X (unitWire b P) := by simpa using hg
        subst this
        trivial
      rw [Col.BPhase.eval_mul_ket_of_cl hcl]
      congr 1
      funext x
      show Function.update _ (unitWire b P) _ x = _
      rcases x with (j | q) | w
      · simp [unitWire]
      · by_cases hq : q = (false, ⟨P, by omega⟩)
        · subst hq
          simp [unitWire, unitWord, zeros]
        · have : (Sum.inl (Sum.inr q) : (Fin b ⊕ CWord (P + 2)) ⊕ Fin 0) ≠ unitWire b P := by
            intro h
            exact hq (Sum.inr_injective (Sum.inl_injective h))
          simp [Function.update_of_ne this, unitWord, hq, zeros]
      · exact Fin.elim0 w

/-- The unit phase circuits have no non-Clifford gate: `C_Z = 0`. -/
theorem unit_cost (KZ cZ b s d : ℕ) (hKZ : 1 ≤ KZ) (P : ℕ) : (unit KZ cZ b s d hKZ).cost P = 0 := by
  unfold cost
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => ?_)
  show Circ.nonClifford [Gate.X (unitWire b P)] ≤ 0
  simp [Circ.nonClifford, Gate.nonClifford]

end PhaseCircuits

/-- **Theorem F.1 instantiated at the unit phases.** The endpoint `labelled_columns` with the
phase family `z = 1` and the term `PhaseCircuits.unit` (one `X` gate per phase, `C_Z = 0`): given the two circuit arguments, for every fixed `0 ≤ r < 1` there are constants `K, e` such
that for all sizes and accuracies there are a working precision `P ≤ K L^e`, a work size `w` and a
template `T`, well formed, with non-Clifford count at most `K (sh + (k+s)√B_λ) L^e`, which for every
unitary `V` with balanced factors `D = XY†`, `‖X‖, ‖Y‖ ≤ √r`, with probability at least `1 - δ`
over the signs implements (F.1) with error at most `ε` from every memory holding the stored arrays
to `P` bits. The premise on the phase circuits has been discharged. -/
theorem labelled_columns_unit (hM : MulAddCircuits) (hF : FlagRotCircuits) (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ∃ (K : ℝ) (e : ℕ),
      ∀ (k s h b : ℕ), 1 ≤ k → h ≤ s →
      ∀ (δ ε : ℝ), 0 < δ → δ < 1 / 2 → 0 < ε → ε ≤ 1 →
      ∃ P : ℕ,
        (P : ℝ) ≤ K * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
            Real.logb 2 (1 / ε)) ^ e ∧
        (∀ (σ : (Fin (Nat.clog 2 k) → Bool) → Bool)
            (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ),
          V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
          ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r →
          ∃ mem : ColMem k s h (Nat.clog 2 k) P → Bool,
            MemWithin P (walshSigned σ * padRows (Nat.clog 2 k) k * blkA V)
              (walshSigned σ * padRows (Nat.clog 2 k) k * blkB V) (blkC V) X Yᴴ σ mem) ∧
        ∃ (w : ℕ) (T : MCirc (ColWire b (Nat.clog 2 k) w) (ColMem k s h (Nat.clog 2 k) P)),
          T.WF ∧
          (T.nonClifford : ℝ) ≤
            K * ((s : ℝ) * h + ((k + s : ℝ)) * Real.sqrt (Blam b k δ)) * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
            Real.logb 2 (1 / ε)) ^ e ∧
          ∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ),
            V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
            ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r →
            1 - δ ≤ unifProb ((Fin (Nat.clog 2 k) → Bool) → Bool) fun σ =>
              ∀ mem : ColMem k s h (Nat.clog 2 k) P → Bool,
                MemWithin P (walshSigned σ * padRows (Nat.clog 2 k) k * blkA V)
                    (walshSigned σ * padRows (Nat.clog 2 k) k * blkB V) (blkC V) X Yᴴ σ mem →
                  ‖(T.inst mem).eval * colIn b (Nat.clog 2 k) w k -
                      colTarget b (Nat.clog 2 k) w V (fun _ _ => 1)‖ ≤ ε := by
  obtain ⟨-, -, hmain⟩ := labelled_columns
  obtain ⟨K, e, _, _, hK⟩ := hmain hM hF r hr0 hr1
  refine ⟨K, e, fun k s h b hk hh δ ε hδ0 hδ1 hε0 hε1 => ?_⟩
  obtain ⟨P, hP, hmem, hph⟩ := hK k s h b hk hh δ ε hδ0 hδ1 hε0 hε1
  obtain ⟨w, T, hwf, hnc, hV, -⟩ := hph 1 0 (fun _ _ => 1) (fun _ _ => norm_one)
    (PhaseCircuits.unit 1 0 b s (k + s) le_rfl)
  refine ⟨P, hP, hmem, w, T, hwf, ?_, hV⟩
  rw [PhaseCircuits.unit_cost, Nat.cast_zero, mul_zero, add_zero] at hnc
  exact hnc

/-- The exchange matrix on one retained and one eliminated coordinate: `A = D = 0`, `B = C = 1`. -/
def swapV : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks 0 1 1 0

/-- **The matrix hypotheses of Theorem F.1 are satisfiable**: the exchange matrix is unitary, its
block `D = 0` has the balanced factors `X = Y = 0`, of norm `0 = √0`. -/
theorem swapV_hyps :
    swapV ∈ unitaryGroup (Fin 1 ⊕ Fin 1) ℂ ∧
      blkD swapV = (0 : Matrix (Fin 1) (Fin 1) ℂ) * (0 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ ∧
      ‖(0 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ Real.sqrt 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    unfold swapV
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  · unfold swapV
    simp [blkD]
  · simp

/-- **The hypotheses of the labelled-column endpoint are jointly satisfiable.** Relative to the two
circuit premises `MulAddCircuits` and `FlagRotCircuits` as explicit arguments, for the unit phases with the term `PhaseCircuits.unit`, `k = s = h = 1`,
`r = 0` and the exchange matrix `swapV` (factors `X = Y = 0`): for every label width `b` and all
`0 < δ < 1/2`, `0 < ε ≤ 1` there are a precision `P`, a work size `w` and a well-formed template
`T` such that every sign vector admits a memory holding the stored arrays to `P` bits, and with
probability at least `1 - δ` over the signs every such memory makes `T` implement (F.1) for
`swapV` with error at most `ε`. This special case retains the two circuit arguments. Supplying `Sec6.mulAddCircuits` and the flag-rotation construction instantiates it under `Cited.VMW_Theorem_4_3` and `Cited.Boykin_Sec3`. -/
theorem labelled_columns_unit_swap (hM : MulAddCircuits) (hF : FlagRotCircuits) (b : ℕ)
    (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (P w : ℕ) (T : MCirc (ColWire b (Nat.clog 2 1) w) (ColMem 1 1 1 (Nat.clog 2 1) P)),
      T.WF ∧
      (∀ σ : (Fin (Nat.clog 2 1) → Bool) → Bool,
        ∃ mem : ColMem 1 1 1 (Nat.clog 2 1) P → Bool,
          MemWithin P (walshSigned σ * padRows (Nat.clog 2 1) 1 * blkA swapV)
            (walshSigned σ * padRows (Nat.clog 2 1) 1 * blkB swapV) (blkC swapV)
            (0 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ σ mem) ∧
      1 - δ ≤ unifProb ((Fin (Nat.clog 2 1) → Bool) → Bool) fun σ =>
        ∀ mem : ColMem 1 1 1 (Nat.clog 2 1) P → Bool,
          MemWithin P (walshSigned σ * padRows (Nat.clog 2 1) 1 * blkA swapV)
              (walshSigned σ * padRows (Nat.clog 2 1) 1 * blkB swapV) (blkC swapV)
              (0 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ σ mem →
            ‖(T.inst mem).eval * colIn b (Nat.clog 2 1) w 1 -
                colTarget b (Nat.clog 2 1) w swapV (fun _ _ => 1)‖ ≤ ε := by
  obtain ⟨K, e, hK⟩ := labelled_columns_unit hM hF 0 le_rfl one_pos
  obtain ⟨P, -, hmem, w, T, hwf, -, hV⟩ := hK 1 1 1 b le_rfl le_rfl δ ε hδ0 hδ1 hε0 hε1
  obtain ⟨hu, hD, hn⟩ := swapV_hyps
  exact ⟨P, w, T, hwf, fun σ => hmem σ swapV 0 0 hu hD hn hn, hV swapV 0 0 hu hD hn hn⟩

end Sec6

end LinearQuerySynthesis
