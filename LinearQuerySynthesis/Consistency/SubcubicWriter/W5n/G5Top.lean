import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Lev

set_option autoImplicit false

/-! Supporting definitions and lemmas (`lArgs`, `levelOut`, `levelStep_run`, `levelBody`, `levelLoop`, `codesP2_eq`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP TW5 G5Iter

/-- The parameters of one level. -/
def lArgs (J K R t aT aW P₂ i : ℕ) : List ℤ :=
  [(J : ℤ), (K : ℤ), (R : ℤ), (t : ℤ), (aT : ℤ), (aW : ℤ), (P₂ : ℤ), (i : ℤ)]

/-- What level `i` writes: on the tape (depth `J - i - 1 < t`), its seed count and the bits of its seeds. -/
def levelOut (J K R t P₂ i m g : ℕ) (seeds : ℕ → ℕ) : List ℤ :=
  if J - i - 1 < t then (R : ℤ) :: levelBits m g K P₂ R seeds else [0]

theorem levelStep_run (J K R t aT aW P₂ i m g : ℕ) (hi : i < J) (seeds : ℕ → ℕ) (Hh b : List ℤ)
    (hm : Hh.getD (aW + 2 * i) 0 = (m : ℤ)) (hg : Hh.getD (aW + 2 * i + 1) 0 = (g : ℤ))
    (hseed : J - i - 1 < t → ∀ c < R, aT + (t - 1 - (J - i - 1)) * R + c < Hh.length ∧
      Hh.getD (aT + (t - 1 - (J - i - 1)) * R + c) 0 = ((seeds c : ℕ) : ℤ)) :
    ∃ X : List ℤ, levelStep.run (lArgs J K R t aT aW P₂ i) ⟨b, Hh⟩ =
      ⟨b ++ levelOut J K R t P₂ i m g seeds, Hh ++ X⟩ := by
  have hj : ((J : ℤ) - (i : ℤ) - 1) = ((J - i - 1 : ℕ) : ℤ) := by omega
  simp only [levelStep, lArgs, av, al, LProg.run, Op.app, ev_var, ev_lit, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ, idx_cast, idx_cast1, hm, hg, hj, Nat.cast_lt]
  by_cases h : J - i - 1 < t
  · have ht : ((t : ℤ) - 1 - ((J - i - 1 : ℕ) : ℤ)) = ((t - 1 - (J - i - 1) : ℕ) : ℤ) := by omega
    simp only [h, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, ht, mul_cast, add_cast]
    rw [run_call (by simp) (by simp) (by simp [Atom.WS])]
    simp only [argVals, List.map_cons, List.map_nil, ev_var, List.getD_cons_zero, List.getD_cons_succ]
    obtain ⟨X, hX⟩ := presentP2_run m g R K P₂ (aT + (t - 1 - (J - i - 1)) * R) seeds Hh b (hseed h)
    exact ⟨X, by rw [show [(m : ℤ), (g : ℤ), (R : ℤ), (K : ℤ), (P₂ : ℤ),
      ((aT + (t - 1 - (J - i - 1)) * R : ℕ) : ℤ)] = pArgs m g R K P₂ (aT + (t - 1 - (J - i - 1)) * R) from rfl,
      hX, levelOut, ite_eq_left h]⟩
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false]
    exact ⟨[], by simp [levelOut, h]⟩

/-- The body and the loop of the levels in `codesP2`. -/
def levelBody : LProg := levelStep.call 8 11 [av 0, av 1, av 3, av 4, av 5, av 6, av 9, av 10]

def levelLoop : LProg := .loop (av 0) levelBody

theorem codesP2_eq : codesP2 =
    .seq (powP.call 2 7 [al 2, av 2]) (.hlen (.bind .sub (av 7) (al 1) (.hget (av 8) levelLoop))) := rfl

theorem levelBody_run (env : List ℤ) (hl : env.length = 10) (J K R t aT aW P₂ : ℕ)
    (h0 : env.getD 0 0 = (J : ℤ)) (h1 : env.getD 1 0 = (K : ℤ)) (h3 : env.getD 3 0 = (R : ℤ))
    (h4 : env.getD 4 0 = (t : ℤ)) (h5 : env.getD 5 0 = (aT : ℤ)) (h6 : env.getD 6 0 = (aW : ℤ))
    (h9 : env.getD 9 0 = (P₂ : ℤ)) (i : ℕ) (m' : Mem) :
    levelBody.run (env ++ [(i : ℤ)]) m' = levelStep.run (lArgs J K R t aT aW P₂ i) m' := by
  simp only [levelBody, av]
  rw [run_call (by simp [hl]) (by simp) (by simp [Atom.WS])]
  simp only [argVals, List.map_cons, List.map_nil, ev_var]
  rw [getD_snoc_of_lt (by omega), getD_snoc_of_lt (by omega), getD_snoc_of_lt (by omega),
    getD_snoc_of_lt (by omega), getD_snoc_of_lt (by omega), getD_snoc_of_lt (by omega),
    getD_snoc_of_lt (by omega), getD_snoc_of_eq (by omega), h0, h1, h3, h4, h5, h6, h9]
  rfl

theorem levelLoop_exists (env : List ℤ) (hl : env.length = 10) (J K R t aT aW P₂ : ℕ)
    (h0 : env.getD 0 0 = (J : ℤ)) (h1 : env.getD 1 0 = (K : ℤ)) (h3 : env.getD 3 0 = (R : ℤ))
    (h4 : env.getD 4 0 = (t : ℤ)) (h5 : env.getD 5 0 = (aT : ℤ)) (h6 : env.getD 6 0 = (aW : ℤ))
    (h9 : env.getD 9 0 = (P₂ : ℤ)) (ms gs : ℕ → ℕ) (seeds : ℕ → ℕ → ℕ) (b b' Hh Hp P0 : List ℤ)
    (hp : Hp = Hh ++ P0)
    (htbl : ∀ i < J, Hp.getD (aW + 2 * i) 0 = ((ms i : ℕ) : ℤ) ∧ Hp.getD (aW + 2 * i + 1) 0 = ((gs i : ℕ) : ℤ) ∧
      aW + 2 * i + 1 < Hp.length)
    (hseed : ∀ i < J, J - i - 1 < t → ∀ c < R, aT + (t - 1 - (J - i - 1)) * R + c < Hp.length ∧
      Hp.getD (aT + (t - 1 - (J - i - 1)) * R + c) 0 = ((seeds i c : ℕ) : ℤ))
    (hb' : b' = b ++ (List.range J).flatMap fun i => levelOut J K R t P₂ i (ms i) (gs i) (seeds i)) :
    ∃ X : List ℤ, levelLoop.run env ⟨b, Hp⟩ = ⟨b', Hh ++ X⟩ := by
  simp only [levelLoop, av, LProg.run, ev_var, h0, Int.toNat_natCast]
  obtain ⟨a1, a2, -⟩ := iter_inv (fun i m' => levelBody.run (env ++ [(i : ℤ)]) m') (fun _ _ => True)
    (fun _ m' => ∃ X, m'.heap = Hp ++ X) (fun i => levelOut J K R t P₂ i (ms i) (gs i) (seeds i)) J
    (fun i m' hi hP => by
      rcases m' with ⟨bf, hq⟩
      obtain ⟨X, hX⟩ := hP
      simp only at hX
      have r1 : hq.getD (aW + 2 * i) 0 = ((ms i : ℕ) : ℤ) := by
        rw [hX, getD_append_lt (by have := (htbl i hi).2.2; omega)]; exact (htbl i hi).1
      have r2 : hq.getD (aW + 2 * i + 1) 0 = ((gs i : ℕ) : ℤ) := by
        rw [hX, getD_append_lt (htbl i hi).2.2]; exact (htbl i hi).2.1
      obtain ⟨Y, he⟩ := levelStep_run J K R t aT aW P₂ i (ms i) (gs i) hi (seeds i) hq bf r1 r2
        (fun hj c hc => by
          refine ⟨by rw [hX]; simp; have := (hseed i hi hj c hc).1; omega, ?_⟩
          rw [hX, getD_append_lt (hseed i hi hj c hc).1]; exact (hseed i hi hj c hc).2)
      have hrun := levelBody_run env hl J K R t aT aW P₂ h0 h1 h3 h4 h5 h6 h9 i ⟨bf, hq⟩
      refine ⟨?_, ?_, trivial⟩
      · rw [hrun, he]
      · rw [hrun, he]; exact ⟨X ++ Y, by simp only [hX, List.append_assoc]⟩)
    J 0 ⟨b, Hp⟩ (by omega) ⟨[], by simp⟩
  obtain ⟨X, hX⟩ := a2
  refine ⟨P0 ++ X, ?_⟩
  generalize iterM (fun i m' => levelBody.run (env ++ [(i : ℤ)]) m') 0 J ⟨b, Hp⟩ = res at a1 hX ⊢
  rcases res with ⟨bf, hq⟩
  simp only at a1 hX
  rw [a1, hX, hb', hp, List.range_eq_range']
  simp only [List.append_assoc]

theorem levelLoop_buf (env : List ℤ) (hl : env.length = 10) (J K R t aT aW P₂ : ℕ)
    (h0 : env.getD 0 0 = (J : ℤ)) (h1 : env.getD 1 0 = (K : ℤ)) (h3 : env.getD 3 0 = (R : ℤ))
    (h4 : env.getD 4 0 = (t : ℤ)) (h5 : env.getD 5 0 = (aT : ℤ)) (h6 : env.getD 6 0 = (aW : ℤ))
    (h9 : env.getD 9 0 = (P₂ : ℤ)) (ms gs : ℕ → ℕ) (seeds : ℕ → ℕ → ℕ) (b Hp : List ℤ)
    (htbl : ∀ i < J, Hp.getD (aW + 2 * i) 0 = ((ms i : ℕ) : ℤ) ∧ Hp.getD (aW + 2 * i + 1) 0 = ((gs i : ℕ) : ℤ) ∧
      aW + 2 * i + 1 < Hp.length)
    (hseed : ∀ i < J, J - i - 1 < t → ∀ c < R, aT + (t - 1 - (J - i - 1)) * R + c < Hp.length ∧
      Hp.getD (aT + (t - 1 - (J - i - 1)) * R + c) 0 = ((seeds i c : ℕ) : ℤ)) :
    (levelLoop.run env ⟨b, Hp⟩).buf =
      b ++ (List.range J).flatMap fun i => levelOut J K R t P₂ i (ms i) (gs i) (seeds i) := by
  obtain ⟨X, hX⟩ := levelLoop_exists env hl J K R t aT aW P₂ h0 h1 h3 h4 h5 h6 h9 ms gs seeds b _ Hp Hp []
    (by simp) htbl hseed rfl
  rw [hX]

/-- The decoder writes the levels. -/
theorem codesP2_run (J K sb R t aT aW : ℕ) (ms gs : ℕ → ℕ) (seeds : ℕ → ℕ → ℕ) (Hh b : List ℤ)
    (htbl : ∀ i < J, Hh.getD (aW + 2 * i) 0 = ((ms i : ℕ) : ℤ) ∧ Hh.getD (aW + 2 * i + 1) 0 = ((gs i : ℕ) : ℤ) ∧
      aW + 2 * i + 1 < Hh.length)
    (hseed : ∀ i < J, J - i - 1 < t → ∀ c < R, aT + (t - 1 - (J - i - 1)) * R + c < Hh.length ∧
      Hh.getD (aT + (t - 1 - (J - i - 1)) * R + c) 0 = ((seeds i c : ℕ) : ℤ)) :
    (codesP2.run [(J : ℤ), (K : ℤ), (sb : ℤ), (R : ℤ), (t : ℤ), (aT : ℤ), (aW : ℤ)] ⟨b, Hh⟩).buf =
      b ++ (List.range J).flatMap fun i => levelOut J K R t (2 ^ sb) i (ms i) (gs i) (seeds i) := by
  rw [codesP2_eq]
  simp only [LProg.run]
  rw [run_call (by simp) (by simp) (by simp [Atom.WS])]
  have hp := powP_run 2 sb Hh b
  simp only [Nat.cast_ofNat] at hp
  simp only [argVals, List.map_cons, List.map_nil, ev_var, ev_lit, al, av, List.getD_cons_zero,
    List.getD_cons_succ]
  rw [hp]
  simp only [Op.app, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, top_range_map]
  apply levelLoop_buf _ (by simp) J K R t aT aW (2 ^ sb) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) ms gs seeds b _
    (fun i hi => by
      refine ⟨?_, ?_, by simp; have := (htbl i hi).2.2; omega⟩
      · rw [getD_append_lt (by have := (htbl i hi).2.2; omega)]; exact (htbl i hi).1
      · rw [getD_append_lt (htbl i hi).2.2]; exact (htbl i hi).2.1)
    (fun i hi hj c hc => by
      refine ⟨by simp; have := (hseed i hi hj c hc).1; omega, ?_⟩
      rw [getD_append_lt (hseed i hi hj c hc).1]; exact (hseed i hi hj c hc).2)

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis
