import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Fit3

set_option autoImplicit false

/-! Supporting definitions and lemmas (`codesP2_fits`, `lit_subst`, `lit_call`, `codesP2_lit`, `codesP2_ws`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP TW5 G5Iter

theorem codesP2_fits (Z J K sb R t aT aW : ℕ) (ms gs : ℕ → ℕ) (seeds : ℕ → ℕ → ℕ) (Hh b : List ℤ)
    (htbl : ∀ i < J, Hh.getD (aW + 2 * i) 0 = ((ms i : ℕ) : ℤ) ∧ Hh.getD (aW + 2 * i + 1) 0 = ((gs i : ℕ) : ℤ) ∧
      aW + 2 * i + 1 < Hh.length)
    (hseed : ∀ i < J, J - i - 1 < t → ∀ c < R, aT + (t - 1 - (J - i - 1)) * R + c < Hh.length ∧
      Hh.getD (aT + (t - 1 - (J - i - 1)) * R + c) 0 = ((seeds i c : ℕ) : ℤ))
    (hbase : ∀ i < J, J - i - 1 < t → aT + (t - 1 - (J - i - 1)) * R ≤ Hh.length)
    (hsv : ∀ i < J, ∀ c < R, seeds i c < 2 ^ Z) (hmZ : ∀ i < J, 11 * ms i + 16 < 2 ^ Z)
    (hLg : ∀ i < J, alen (ms i) ^ gs i < 2 ^ Z) (hrg : ∀ i < J, GateFields.radix (ms i) ^ gs i < 2 ^ Z)
    (hsb : sb < Z) (hJ : J < 2 ^ Z) (ht : t < 2 ^ Z) (hZ : 16 ≤ 2 ^ Z)
    (hlen : Hh.length + codesW J K sb R gs < 2 ^ Z) (hbl : b.length + codesW J K sb R gs < 2 ^ Z) :
    codesP2.Fits Z [(J : ℤ), (K : ℤ), (sb : ℤ), (R : ℤ), (t : ℤ), (aT : ℤ), (aW : ℤ)] ⟨b, Hh⟩ := by
  have hsum : ∑ j ∈ Finset.range J, (wLev K R (gs j) + 2) ≤
      ∑ j ∈ Finset.range J, 64 * ((R + 1) * (gs j + K + 2)) := by
    apply Finset.sum_le_sum
    intro j _
    unfold wLev
    nlinarith [Nat.zero_le (R * gs j), Nat.zero_le (R * K)]
  rw [← Finset.mul_sum] at hsum
  have hW : sb + 1 + ∑ j ∈ Finset.range J, (wLev K R (gs j) + 2) + 2 ≤ codesW J K sb R gs := by
    unfold codesW; omega
  have hpz : 2 ^ sb < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) hsb
  have hpf := powP_fits Z 2 sb Hh b (by omega) (fun j hj => Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hp := powP_run 2 sb Hh b
  simp only [Nat.cast_ofNat] at hp hpf
  rw [codesP2_eq]
  simp only [LProg.Fits]
  rw [fits_call (by simp) (by simp) (by simp [Atom.WS]), run_call (by simp) (by simp) (by simp [Atom.WS])]
  simp only [argVals, List.map_cons, List.map_nil, ev_var, ev_lit, al, av, List.getD_cons_zero,
    List.getD_cons_succ]
  rw [hp]
  dsimp only
  simp only [Op.app, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, top_range_map]
  refine ⟨hpf, by simp; omega, by simp; omega, ?_⟩
  apply levelLoop_fits Z _ (by simp) J K R t aT aW (2 ^ sb) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) ms gs seeds b _
    (fun i hi => ⟨by rw [getD_append_lt (by have := (htbl i hi).2.2; omega)]; exact (htbl i hi).1,
      by rw [getD_append_lt (htbl i hi).2.2]; exact (htbl i hi).2.1, by simp; have := (htbl i hi).2.2; omega⟩)
    (fun i hi hj c hc => ⟨by simp; have := (hseed i hi hj c hc).1; omega,
      by rw [getD_append_lt (hseed i hi hj c hc).1]; exact (hseed i hi hj c hc).2⟩)
    (fun i hi hj => by simp; have := hbase i hi hj; omega) hsv hmZ hLg hrg hpz hJ ht hZ
    (by simp; omega) (by omega)

/-! ### Literals and scope -/

theorem lit_subst (Z : ℕ) (σ : ℕ → Atom) (hσ : ∀ i, (σ i).Lit Z) : ∀ P : LProg, P.Lit Z → (P.subst σ).Lit Z
  | .skip, _ => trivial
  | .seq p q, h => ⟨lit_subst Z σ hσ p h.1, lit_subst Z σ hσ q h.2⟩
  | .out a, h => by cases a <;> first | exact h | exact hσ _
  | .push a, h => by cases a <;> first | exact h | exact hσ _
  | .bind _ a b body, h => ⟨by cases a <;> first | exact h.1 | exact hσ _,
      by cases b <;> first | exact h.2.1 | exact hσ _, lit_subst Z σ hσ body h.2.2⟩
  | .loop c body, h => ⟨by cases c <;> first | exact h.1 | exact hσ _, lit_subst Z σ hσ body h.2⟩
  | .ite c p q, h => ⟨by cases c <;> first | exact h.1 | exact hσ _, lit_subst Z σ hσ p h.2.1,
      lit_subst Z σ hσ q h.2.2⟩
  | .hget a body, h => ⟨by cases a <;> first | exact h.1 | exact hσ _, lit_subst Z σ hσ body h.2⟩
  | .count p body, h => ⟨lit_subst Z σ hσ p h.1, lit_subst Z σ hσ body h.2⟩
  | .hlen body, h => lit_subst Z σ hσ body h
  | .blen body, h => lit_subst Z σ hσ body h
  | .bget a body, h => ⟨by cases a <;> first | exact h.1 | exact hσ _, lit_subst Z σ hσ body h.2⟩

theorem lit_call (Z k d : ℕ) (args : List Atom) (hargs : ∀ a ∈ args, a.Lit Z) (P : LProg) (h : P.Lit Z) :
    (P.call k d args).Lit Z := by
  apply lit_subst Z _ _ P h
  intro i
  unfold callσ
  split_ifs with hi
  · rw [List.getD_eq_getElem?_getD]
    cases hg : args[i]? with
    | none => simp [Atom.Lit]
    | some a => exact hargs a (List.mem_of_getElem? hg)
  · trivial

theorem codesP2_lit (Z : ℕ) (hZ : 16 ≤ 2 ^ Z) : codesP2.Lit Z := by
  have h1 : (1 : ℕ) < 2 ^ Z := by omega
  have h2 : (2 : ℕ) < 2 ^ Z := by omega
  have h3 : (3 : ℕ) < 2 ^ Z := by omega
  have h9 : (9 : ℕ) < 2 ^ Z := by omega
  have h11 : (11 : ℕ) < 2 ^ Z := by omega
  have hpow : powP.Lit Z := by simp [powP, stepP, LProg.Lit, Atom.Lit, h1]
  have hdig : digStep.Lit Z := by simp [digStep, LProg.Lit, Atom.Lit, h1, h2, h3, h9, h11]
  have hdl : digLoop.Lit Z := ⟨trivial, lit_call Z 3 5 _ (by simp [Atom.Lit]) _ hdig⟩
  have hbit : bitStep.Lit Z := by simp [bitStep, LProg.Lit, Atom.Lit, h1, h2]
  have hbl : bitLoop.Lit Z := ⟨trivial, lit_call Z 0 2 _ (by simp) _ hbit⟩
  have hseed : seedStep.Lit Z := by
    have a := lit_call Z 4 12 [av 2, av 3, av 4, av 5] (by simp [Atom.Lit]) _ hdl
    have b := lit_call Z 1 12 [av 6] (by simp [Atom.Lit]) _ hbl
    simp [seedStep, LProg.Lit, Atom.Lit, a, b]
  have hpres : presentP2.Lit Z := by
    have a := lit_call Z 2 15 [av 11, av 1] (by simp [Atom.Lit]) _ hpow
    have b := lit_call Z 8 22 [av 19, av 17, av 1, av 11, av 14, av 7, av 3, av 21] (by simp [Atom.Lit]) _ hseed
    simp [presentP2, LProg.Lit, Atom.Lit, a, b, h1, h2, h9, h11]
  have hlev : levelStep.Lit Z := by
    have a := lit_call Z 6 20 [av 10, av 12, av 2, av 1, av 6, av 19] (by simp [Atom.Lit]) _ hpres
    simp [levelStep, LProg.Lit, Atom.Lit, a, h1, h2]
  have a := lit_call Z 2 7 [al 2, av 2] (by simp [Atom.Lit, h2]) _ hpow
  have b := lit_call Z 8 11 [av 0, av 1, av 3, av 4, av 5, av 6, av 9, av 10] (by simp [Atom.Lit]) _ hlev
  simp [codesP2, LProg.Lit, Atom.Lit, a, b, h1]

theorem codesP2_ws : codesP2.WS 7 := by
  have hpow : powP.WS 2 := by simp [powP, stepP, LProg.WS, Atom.WS]
  have hdig : digStep.WS 3 := by simp [digStep, LProg.WS, Atom.WS]
  have hdl : digLoop.WS 4 := ⟨by simp [Atom.WS], ws_call (by rfl) (by simp [Atom.WS]) digStep 0 hdig⟩
  have hbit : bitStep.WS 0 := by simp [bitStep, LProg.WS, Atom.WS]
  have hbl : bitLoop.WS 1 := ⟨by simp [Atom.WS], ws_call (by rfl) (by simp) bitStep 0 hbit⟩
  have hseed : seedStep.WS 8 := by
    have a : (digLoop.call 4 12 [av 2, av 3, av 4, av 5]).WS 12 :=
      ws_call (by rfl) (by simp [Atom.WS]) digLoop 0 hdl
    have b : (bitLoop.call 1 12 [av 6]).WS 12 := ws_call (by rfl) (by simp [Atom.WS]) bitLoop 0 hbl
    simp [seedStep, LProg.WS, Atom.WS, a, b]
  have hpres : presentP2.WS 6 := by
    have a : (powP.call 2 15 [av 11, av 1]).WS 15 := ws_call (by rfl) (by simp [Atom.WS]) powP 0 hpow
    have b : (seedStep.call 8 22 [av 19, av 17, av 1, av 11, av 14, av 7, av 3, av 21]).WS 22 :=
      ws_call (by rfl) (by simp [Atom.WS]) seedStep 0 hseed
    simp [presentP2, LProg.WS, Atom.WS, a, b]
  have hlev : levelStep.WS 8 := by
    have a : (presentP2.call 6 20 [av 10, av 12, av 2, av 1, av 6, av 19]).WS 20 :=
      ws_call (by rfl) (by simp [Atom.WS]) presentP2 0 hpres
    simp [levelStep, LProg.WS, Atom.WS, a]
  have a : (powP.call 2 7 [al 2, av 2]).WS 7 := ws_call (by rfl) (by simp [Atom.WS]) powP 0 hpow
  have b : (levelStep.call 8 11 [av 0, av 1, av 3, av 4, av 5, av 6, av 9, av 10]).WS 11 :=
    ws_call (by rfl) (by simp [Atom.WS]) levelStep 0 hlev
  simp [codesP2, LProg.WS, Atom.WS, a, b]

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis
