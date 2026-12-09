import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Val

set_option autoImplicit false

/-!
Each module's work, on any parameter list of its length (read through `toNat`), then the whole
decoder: `codesP2_work`, at most `codesW`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP TW5 G5Iter

theorem getD_app_lt' {l l' : List ℤ} {n : ℕ} (h : n < l.length) : (l ++ l').getD n 0 = l.getD n 0 :=
  getD_append_lt h

theorem powP_work_gen (env : List ℤ) (m : Mem) : powP.work env m = 4 + 9 * (env.getD 1 0).toNat := by
  simp only [powP, LProg.work, ev_var, av, al]
  rw [iterW_const _ _ 7 (fun i m => stepP_work _ _ _ _)]
  ring

theorem digLoop_work_gen (env : List ℤ) (hl : env.length = 4) (m : Mem) :
    digLoop.work env m = 2 + 26 * (env.getD 0 0).toNat := by
  simp only [digLoop, LProg.work, ev_var, av]
  rw [iterW_const _ _ 24 (fun c m' => by
    rw [work_call (by simp [hl]) (by simp) (by simp [Atom.WS])]; exact digStep_work _ _)]
  ring

theorem bitLoop_work_gen (env : List ℤ) (hl : env.length = 1) (m : Mem) :
    bitLoop.work env m = 2 + 12 * (env.getD 0 0).toNat := by
  simp only [bitLoop, LProg.work, ev_var, av]
  rw [iterW_const _ _ 10 (fun c m' => by rw [work_call (by simp [hl]) (by simp) (by simp)]; exact bitStep_work _ _)]
  ring

theorem seedStep_work_gen (env : List ℤ) (hl : env.length = 8) (m : Mem) :
    seedStep.work env m = 13 + 26 * (env.getD 2 0).toNat + 12 * (env.getD 6 0).toNat := by
  simp only [seedStep, LProg.work, LProg.run, ev_var, av, al, List.append_assoc]
  rw [work_call (by simp [hl]) (by simp) (by simp [Atom.WS]), work_call (by simp [hl]) (by simp) (by simp [Atom.WS]),
    digLoop_work_gen _ (by simp [argVals]) _, bitLoop_work_gen _ (by simp [argVals]) _]
  simp only [argVals, List.map_cons, List.map_nil, ev_var, List.getD_cons_zero]
  rw [getD_app_lt' (by omega), getD_app_lt' (by omega)]
  ring

theorem seedLoop_work_gen (env : List ℤ) (hl : env.length = 20) (m : Mem) :
    seedLoop.work env m = 2 + (env.getD 2 0).toNat *
      (16 + 26 * (env.getD 1 0).toNat + 12 * (env.getD 3 0).toNat) := by
  simp only [seedLoop, seedBody, LProg.work, ev_var, av]
  rw [iterW_const _ _ (14 + 26 * (env.getD 1 0).toNat + 12 * (env.getD 3 0).toNat) (fun c m' => by
    rw [work_call (by simp [hl]) (by simp) (by simp [Atom.WS]), seedStep_work_gen _ (by simp [argVals]) _]
    simp only [argVals, List.map_cons, List.map_nil, ev_var, List.getD_cons_zero, List.getD_cons_succ]
    rw [getD_app_lt' (by simp [hl]), getD_app_lt' (by omega), getD_app_lt' (by simp [hl]),
      getD_app_lt' (by omega)]
    ring)]
  ring

theorem presentP2_work (x y z : ℤ) (g R K : ℕ) (m : Mem) :
    presentP2.work [x, (g : ℤ), (R : ℤ), (K : ℤ), z, y] m = 23 + 9 * g + R * (16 + 26 * g + 12 * K) := by
  rw [presentP2_eq]
  simp only [LProg.work, ev_var, ev_lit, av, al, Op.app, List.cons_append, List.nil_append, List.getD_cons_zero,
    List.getD_cons_succ]
  rw [work_call (by simp) (by simp) (by simp [Atom.WS]), powP_work_gen, seedLoop_work_gen _ ?_]
  · simp only [argVals, List.map_cons, List.map_nil, ev_var, List.getD_cons_zero, List.getD_cons_succ,
      Int.toNat_natCast]
    ring
  · simp

theorem levelStep_work_le (J K R t aT aW P₂ i g : ℕ) (hi : i < J) (Hh b : List ℤ)
    (hg : Hh.getD (aW + 2 * i + 1) 0 = (g : ℤ)) :
    levelStep.work (lArgs J K R t aT aW P₂ i) ⟨b, Hh⟩ ≤ 38 + 9 * g + R * (16 + 26 * g + 12 * K) := by
  have hj : ((J : ℤ) - (i : ℤ) - 1) = ((J - i - 1 : ℕ) : ℤ) := by omega
  simp only [levelStep, lArgs, av, al, LProg.work, Op.app, ev_var, ev_lit, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ, idx_cast1, hg, hj, Nat.cast_lt]
  by_cases h : J - i - 1 < t
  · simp only [h, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    rw [work_call (by simp) (by simp) (by simp [Atom.WS])]
    simp only [argVals, List.map_cons, List.map_nil, ev_var, List.getD_cons_zero, List.getD_cons_succ]
    rw [presentP2_work]
    omega
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false]
    omega

theorem levelBody_work (env : List ℤ) (hl : env.length = 10) (J K R t aT aW P₂ : ℕ)
    (h0 : env.getD 0 0 = (J : ℤ)) (h1 : env.getD 1 0 = (K : ℤ)) (h3 : env.getD 3 0 = (R : ℤ))
    (h4 : env.getD 4 0 = (t : ℤ)) (h5 : env.getD 5 0 = (aT : ℤ)) (h6 : env.getD 6 0 = (aW : ℤ))
    (h9 : env.getD 9 0 = (P₂ : ℤ)) (i : ℕ) (m' : Mem) :
    levelBody.work (env ++ [(i : ℤ)]) m' = levelStep.work (lArgs J K R t aT aW P₂ i) m' := by
  simp only [levelBody, av]
  rw [work_call (by simp [hl]) (by simp) (by simp [Atom.WS])]
  simp only [argVals, List.map_cons, List.map_nil, ev_var]
  rw [getD_snoc_of_lt (by omega), getD_snoc_of_lt (by omega), getD_snoc_of_lt (by omega),
    getD_snoc_of_lt (by omega), getD_snoc_of_lt (by omega), getD_snoc_of_lt (by omega),
    getD_snoc_of_lt (by omega), getD_snoc_of_eq (by omega), h0, h1, h3, h4, h5, h6, h9]
  rfl

theorem iterW_inv (f : ℕ → Mem → Mem) (g : ℕ → Mem → ℕ) (P : ℕ → Mem → Prop) (w : ℕ → ℕ) (C : ℕ)
    (hstep : ∀ i m, i < C → P i m → g i m ≤ w i ∧ P (i + 1) (f i m)) :
    ∀ k i m, i + k = C → P i m → iterW f g i k m ≤ ∑ j ∈ Finset.range k, (w (i + j) + 2)
  | 0, _, _, _, _ => by simp [iterW]
  | k + 1, i, m, hk, hP => by
    obtain ⟨h1, h2⟩ := hstep i m (by omega) hP
    have := iterW_inv f g P w C hstep k (i + 1) (f i m) (by omega) h2
    rw [iterW, Finset.sum_range_succ']
    have e : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
    simp only [e] at this
    simp only [Nat.add_zero]
    omega

theorem levelLoop_work_add (env : List ℤ) (hl : env.length = 10) (J K R t aT aW P₂ : ℕ)
    (h0 : env.getD 0 0 = (J : ℤ)) (h1 : env.getD 1 0 = (K : ℤ)) (h3 : env.getD 3 0 = (R : ℤ))
    (h4 : env.getD 4 0 = (t : ℤ)) (h5 : env.getD 5 0 = (aT : ℤ)) (h6 : env.getD 6 0 = (aW : ℤ))
    (h9 : env.getD 9 0 = (P₂ : ℤ)) (gs : ℕ → ℕ) (b Hp : List ℤ)
    (htbl : ∀ i < J, Hp.getD (aW + 2 * i + 1) 0 = ((gs i : ℕ) : ℤ) ∧ aW + 2 * i + 1 < Hp.length) (n Y : ℕ)
    (hY : n + 2 + ∑ j ∈ Finset.range J, (38 + 9 * gs j + R * (16 + 26 * gs j + 12 * K) + 2) ≤ Y) :
    n + levelLoop.work env ⟨b, Hp⟩ ≤ Y := by
  simp only [levelLoop, LProg.work, ev_var, av, h0, Int.toNat_natCast]
  have hW := iterW_inv (fun i m' => levelBody.run (env ++ [(i : ℤ)]) m') (fun i m' => levelBody.work (env ++ [(i : ℤ)]) m')
    (fun _ m' => ∃ X, m'.heap = Hp ++ X) (fun i => 38 + 9 * gs i + R * (16 + 26 * gs i + 12 * K)) J
    (fun i m' hi hP => by
      rcases m' with ⟨bf, hq⟩
      obtain ⟨X, hX⟩ := hP
      simp only at hX
      have r2 : hq.getD (aW + 2 * i + 1) 0 = ((gs i : ℕ) : ℤ) := by
        rw [hX, getD_append_lt (htbl i hi).2]; exact (htbl i hi).1
      refine ⟨?_, ?_⟩
      · rw [levelBody_work env hl J K R t aT aW P₂ h0 h1 h3 h4 h5 h6 h9 i]
        exact levelStep_work_le J K R t aT aW P₂ i (gs i) hi hq bf r2
      · obtain ⟨Y, hY⟩ := run_hprefix levelBody (env ++ [(i : ℤ)]) ⟨bf, hq⟩
        exact ⟨X ++ Y, by rw [hY]; simp only [hX, List.append_assoc]⟩)
    J 0 ⟨b, Hp⟩ (by omega) ⟨[], by simp⟩
  simp only [Nat.zero_add] at hW
  omega

theorem codesP2_work (J K sb R t aT aW : ℕ) (gs : ℕ → ℕ) (Hh b : List ℤ)
    (htbl : ∀ i < J, Hh.getD (aW + 2 * i + 1) 0 = ((gs i : ℕ) : ℤ) ∧ aW + 2 * i + 1 < Hh.length) :
    codesP2.work [(J : ℤ), (K : ℤ), (sb : ℤ), (R : ℤ), (t : ℤ), (aT : ℤ), (aW : ℤ)] ⟨b, Hh⟩ ≤
      codesW J K sb R gs := by
  rw [codesP2_eq]
  simp only [LProg.work]
  rw [work_call (by simp) (by simp) (by simp [Atom.WS]), run_call (by simp) (by simp) (by simp [Atom.WS]),
    powP_work_gen]
  have hp := powP_run 2 sb Hh b
  simp only [Nat.cast_ofNat] at hp
  simp only [argVals, List.map_cons, List.map_nil, ev_var, ev_lit, al, av, List.getD_cons_zero,
    List.getD_cons_succ, Int.toNat_natCast]
  rw [hp]
  simp only [Op.app, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, top_range_map,
    ← Nat.add_assoc]
  apply levelLoop_work_add _ (by simp) J K R t aT aW (2 ^ sb) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) gs b _
    (fun i hi => ⟨by rw [getD_append_lt (htbl i hi).2]; exact (htbl i hi).1, by simp; have := (htbl i hi).2; omega⟩)
  unfold codesW
  have hsum : ∑ j ∈ Finset.range J, (38 + 9 * gs j + R * (16 + 26 * gs j + 12 * K) + 2) ≤
      ∑ j ∈ Finset.range J, 64 * ((R + 1) * (gs j + K + 2)) := by
    apply Finset.sum_le_sum
    intro j _
    nlinarith [Nat.zero_le (R * gs j), Nat.zero_le (R * K)]
  rw [← Finset.mul_sum] at hsum
  omega

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis
