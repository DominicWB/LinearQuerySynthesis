import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Fit2

set_option autoImplicit false

/-! Supporting definitions and lemmas (`wLev`, `levelBody_fits_iff`, `sum_le_of_lt`, `levelLoop_fits`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP TW5 G5Iter

/-- The work bound of level `i` (`levelStep_work_le`). -/
def wLev (K R g : ℕ) : ℕ := 38 + 9 * g + R * (16 + 26 * g + 12 * K)

theorem levelBody_fits_iff (Z : ℕ) (env : List ℤ) (hl : env.length = 10) (J K R t aT aW P₂ : ℕ)
    (h0 : env.getD 0 0 = (J : ℤ)) (h1 : env.getD 1 0 = (K : ℤ)) (h3 : env.getD 3 0 = (R : ℤ))
    (h4 : env.getD 4 0 = (t : ℤ)) (h5 : env.getD 5 0 = (aT : ℤ)) (h6 : env.getD 6 0 = (aW : ℤ))
    (h9 : env.getD 9 0 = (P₂ : ℤ)) (i : ℕ) (m' : Mem) :
    levelBody.Fits Z (env ++ [(i : ℤ)]) m' ↔ levelStep.Fits Z (lArgs J K R t aT aW P₂ i) m' := by
  simp only [levelBody, av]
  rw [fits_call (by simp [hl]) (by simp) (by simp [Atom.WS])]
  simp only [argVals, List.map_cons, List.map_nil, ev_var]
  rw [getD_snoc_of_lt (by omega), getD_snoc_of_lt (by omega), getD_snoc_of_lt (by omega),
    getD_snoc_of_lt (by omega), getD_snoc_of_lt (by omega), getD_snoc_of_lt (by omega),
    getD_snoc_of_lt (by omega), getD_snoc_of_eq (by omega), h0, h1, h3, h4, h5, h6, h9]
  rfl

theorem sum_le_of_lt (w : ℕ → ℕ) {i J : ℕ} (hi : i < J) :
    ∑ j ∈ Finset.range i, (w j + 2) + (w i + 2) ≤ ∑ j ∈ Finset.range J, (w j + 2) := by
  rw [← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)

theorem levelLoop_fits (Z : ℕ) (env : List ℤ) (hl : env.length = 10) (J K R t aT aW P₂ : ℕ)
    (h0 : env.getD 0 0 = (J : ℤ)) (h1 : env.getD 1 0 = (K : ℤ)) (h3 : env.getD 3 0 = (R : ℤ))
    (h4 : env.getD 4 0 = (t : ℤ)) (h5 : env.getD 5 0 = (aT : ℤ)) (h6 : env.getD 6 0 = (aW : ℤ))
    (h9 : env.getD 9 0 = (P₂ : ℤ)) (ms gs : ℕ → ℕ) (seeds : ℕ → ℕ → ℕ) (b Hp : List ℤ)
    (htbl : ∀ i < J, Hp.getD (aW + 2 * i) 0 = ((ms i : ℕ) : ℤ) ∧ Hp.getD (aW + 2 * i + 1) 0 = ((gs i : ℕ) : ℤ) ∧
      aW + 2 * i + 1 < Hp.length)
    (hseed : ∀ i < J, J - i - 1 < t → ∀ c < R, aT + (t - 1 - (J - i - 1)) * R + c < Hp.length ∧
      Hp.getD (aT + (t - 1 - (J - i - 1)) * R + c) 0 = ((seeds i c : ℕ) : ℤ))
    (hbase : ∀ i < J, J - i - 1 < t → aT + (t - 1 - (J - i - 1)) * R ≤ Hp.length)
    (hsv : ∀ i < J, ∀ c < R, seeds i c < 2 ^ Z) (hmZ : ∀ i < J, 11 * ms i + 16 < 2 ^ Z)
    (hLg : ∀ i < J, alen (ms i) ^ gs i < 2 ^ Z) (hrg : ∀ i < J, GateFields.radix (ms i) ^ gs i < 2 ^ Z)
    (hP₂ : P₂ < 2 ^ Z) (hJ : J < 2 ^ Z) (ht : t < 2 ^ Z) (hZ : 16 ≤ 2 ^ Z)
    (hlen : Hp.length + ∑ j ∈ Finset.range J, (wLev K R (gs j) + 2) < 2 ^ Z)
    (hbl : b.length + ∑ j ∈ Finset.range J, (wLev K R (gs j) + 2) < 2 ^ Z) :
    levelLoop.Fits Z env ⟨b, Hp⟩ := by
  simp only [levelLoop, av, LProg.Fits, ev_var, h0, Int.toNat_natCast]
  obtain ⟨-, -, a3⟩ := iter_inv (fun i m' => levelBody.run (env ++ [(i : ℤ)]) m')
    (fun i m' => levelBody.Fits Z (env ++ [(i : ℤ)]) m')
    (fun i m' => ∃ X, m'.heap = Hp ++ X ∧
      m'.heap.length ≤ Hp.length + ∑ j ∈ Finset.range i, (wLev K R (gs j) + 2) ∧
      m'.buf.length ≤ b.length + ∑ j ∈ Finset.range i, (wLev K R (gs j) + 2))
    (fun i => levelOut J K R t P₂ i (ms i) (gs i) (seeds i)) J
    (fun i m' hi hP => by
      rcases m' with ⟨bf, hq⟩
      obtain ⟨X, hX, hql, hbf⟩ := hP
      simp only at hX hql hbf
      have hsum := sum_le_of_lt (fun j => wLev K R (gs j)) hi
      have r1 : hq.getD (aW + 2 * i) 0 = ((ms i : ℕ) : ℤ) := by
        rw [hX, getD_append_lt (by have := (htbl i hi).2.2; omega)]; exact (htbl i hi).1
      have r2 : hq.getD (aW + 2 * i + 1) 0 = ((gs i : ℕ) : ℤ) := by
        rw [hX, getD_append_lt (htbl i hi).2.2]; exact (htbl i hi).2.1
      have hpl : Hp.length ≤ hq.length := by rw [hX]; simp
      obtain ⟨Y, he⟩ := levelStep_run J K R t aT aW P₂ i (ms i) (gs i) hi (seeds i) hq bf r1 r2
        (fun hj c hc => by
          refine ⟨by have := (hseed i hi hj c hc).1; omega, ?_⟩
          rw [hX, getD_append_lt (hseed i hi hj c hc).1]; exact (hseed i hi hj c hc).2)
      have hrun := levelBody_run env hl J K R t aT aW P₂ h0 h1 h3 h4 h5 h6 h9 i ⟨bf, hq⟩
      have hw := levelStep_work_le J K R t aT aW P₂ i (gs i) hi hq bf r2
      have hlw := run_hlen_work levelStep (lArgs J K R t aT aW P₂ i) ⟨bf, hq⟩
      have hbw := run_len_work levelStep (lArgs J K R t aT aW P₂ i) ⟨bf, hq⟩
      have hwe : wLev K R (gs i) = 38 + 9 * gs i + R * (16 + 26 * gs i + 12 * K) := rfl
      have hwl : gs i + 1 + R * (2 + 2 * gs i + K) + 2 ≤ wLev K R (gs i) := by
        unfold wLev
        have : R * (2 + 2 * gs i + K) ≤ R * (16 + 26 * gs i + 12 * K) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hwb : 1 + R * K ≤ wLev K R (gs i) := by
        unfold wLev
        have : R * K ≤ R * (16 + 26 * gs i + 12 * K) := Nat.mul_le_mul_left _ (by omega)
        omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hrun, he]
      · rw [hrun]
        refine ⟨X ++ Y, by rw [he]; simp only [hX, List.append_assoc], ?_, ?_⟩
        · rw [Finset.sum_range_succ]; dsimp only at hlw; rw [← hwe] at hw; omega
        · rw [Finset.sum_range_succ]; dsimp only at hbw; rw [← hwe] at hw; omega
      · rw [levelBody_fits_iff Z env hl J K R t aT aW P₂ h0 h1 h3 h4 h5 h6 h9]
        exact levelStep_fits Z J K R t aT aW P₂ i (ms i) (gs i) hi (seeds i) hq bf r1 r2
          (by have := (htbl i hi).2.2; omega)
          (fun hj c hc => by
            refine ⟨by have := (hseed i hi hj c hc).1; omega, ?_⟩
            rw [hX, getD_append_lt (hseed i hi hj c hc).1]; exact (hseed i hi hj c hc).2)
          (fun hj => by have := hbase i hi hj; omega) (hsv i hi) (hmZ i hi) (hLg i hi) (hrg i hi) hP₂
          (by omega) (by omega) hJ ht hZ)
    J 0 ⟨b, Hp⟩ (by omega) ⟨[], by simp, by simp, by simp⟩
  exact a3

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis
