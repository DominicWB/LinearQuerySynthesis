import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafMixW

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `dqPos_succ`, `drPos_succ`: the quotient's and remainder's variables after `i + 1` division steps;
* **`encPr_lmixO`**: the output map `lmixO K K K ℓ` encoded, as three loops and one pair;
* **`mixO_twin`**: its writer `mixOP` over `[K, ℓ]`; `mixO_ok`: the output map is in range.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

theorem dqPos_succ : ∀ (i t qv : ℕ), dqPos t qv (i + 1) = t + 6 + 7 * i
  | 0, t, qv => by simp [dqPos]
  | i + 1, t, qv => by rw [dqPos, dqPos_succ i (t + 7) (t + 6)]; ring

theorem drPos_succ : ∀ (i t r : ℕ), drPos t r (i + 1) = t + 4 + 7 * i
  | 0, t, r => by simp [drPos]
  | i + 1, t, r => by rw [drPos, drPos_succ i (t + 7) (t + 4)]; ring

theorem dq_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : dqPos (20 + 6 * ℓ) 10 ℓ = 13 * ℓ + 19 := by
  obtain ⟨l, rfl⟩ : ∃ l, ℓ = l + 1 := ⟨ℓ - 1, by omega⟩
  rw [dqPos_succ]
  ring

theorem dr_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : drPos (20 + 6 * ℓ) (17 + 6 * ℓ) ℓ = 13 * ℓ + 17 := by
  obtain ⟨l, rfl⟩ : ∃ l, ℓ = l + 1 := ⟨ℓ - 1, by omega⟩
  rw [drPos_succ]
  ring

theorem encPr_pairs (a K s : ℕ) :
    TwinRC.encPr ((List.range K).map fun x : ℕ => (a, x + s - s)) =
      (List.range K).flatMap fun j : ℕ => [(a : ℤ), (j : ℤ)] := by
  simp [TwinRC.encPr, List.flatMap_map]

/-- **The mixed exchange's output map, encoded.** -/
theorem encPr_lmixO (K ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    TwinRC.encPr (List.ofFn (lmixO K K K ℓ)) =
      ((List.range K).flatMap fun j : ℕ => [((13 * ℓ + 19 : ℕ) : ℤ), (j : ℤ)]) ++
        (((List.range K).flatMap fun j : ℕ => [((13 * ℓ + 17 : ℕ) : ℤ), (j : ℤ)]) ++
          ([((6 * ℓ + 19 : ℕ) : ℤ), 0] ++
            (List.range K).flatMap fun j : ℕ => [((6 * ℓ + 16 : ℕ) : ℤ), (j : ℤ)])) := by
  rw [ofFn_eq_range (lmixO K K K ℓ)
      (fun x : ℕ => if x < K then (dqPos (20 + 6 * ℓ) 10 ℓ, x)
        else if x < K + K then (drPos (20 + 6 * ℓ) (17 + 6 * ℓ) ℓ, x - K)
        else if x = K + K then (19 + 6 * ℓ, 0) else (16 + 6 * ℓ, x - (K + K + 1))) (fun _ => rfl),
    show 1 * (K + K + 1 + K) = K + K + 1 + K by ring, List.range_add, List.range_succ, List.range_add,
    List.map_append, List.map_append, List.map_append, encPr_append, encPr_append, encPr_append,
    List.append_assoc, List.append_assoc, dq_eq hℓ, dr_eq hℓ]
  congr 1
  · rw [List.map_congr_left (g := fun x : ℕ => ((13 * ℓ + 19 : ℕ), x)) (fun x hx => by
      simp [List.mem_range.1 hx])]
    simp [TwinRC.encPr, List.flatMap_map]
  · congr 1
    · rw [List.map_map, List.map_congr_left (g := fun x : ℕ => ((13 * ℓ + 17 : ℕ), x)) (fun x hx => by
        have := List.mem_range.1 hx
        simp [show ¬ K + x < K by omega, show K + x < K + K by omega])]
      simp [TwinRC.encPr, List.flatMap_map]
    · congr 1
      · simp [TwinRC.encPr]
        ring_nf
      · rw [List.map_map, List.map_congr_left (g := fun x : ℕ => ((6 * ℓ + 16 : ℕ), x)) (fun x hx => by
          simp [show ¬ K + K + 1 + x < K by omega, show ¬ K + K + 1 + x < K + K by omega,
            show K + K + 1 + x ≠ K + K by omega]
          ring_nf)]
        simp [TwinRC.encPr, List.flatMap_map]

/-- The output map is in range. -/
theorem mixO_ok (K ℓ c D : ℕ) (hℓ : 1 ≤ ℓ) (q : Fin (1 * (K + K + 1 + K))) :
    (lmixO K K K ℓ q).1 < 1 + (lmixProg K K K ℓ c D).length ∧ (lmixO K K K ℓ q).2 < K + K + K + 4 := by
  have hq := q.2
  rw [lmixProg_length]
  unfold lmixO
  rw [dq_eq hℓ, dr_eq hℓ]
  split_ifs <;> simp <;> omega

/-- **The writer of the mixed exchange's output map** over `[K, ℓ]`. -/
def mixOP : LProg :=
  .bind .mul (.var 1) (.lit 13) <| .bind .add (.var 2) (.lit 19) <| .bind .add (.var 2) (.lit 17) <|
  .bind .mul (.var 1) (.lit 6) <| .bind .add (.var 5) (.lit 19) <| .bind .add (.var 5) (.lit 16) <|
  .seq (.loop (.var 0) (outsP [.var 3, .var 8]))
    (.seq (.loop (.var 0) (outsP [.var 4, .var 8]))
      (.seq (outsP [.var 6, .lit 0]) (.loop (.var 0) (outsP [.var 7, .var 8]))))

theorem pairOut_twin {xs₀ : List ℤ} (hl : xs₀.length = 8) (a : ℕ) (ha : a < 8) (v : ℤ) (hv : xs₀.getD a 0 = v)
    (B : ℕ) (hB : 5 ≤ B) (j : ℕ) :
    IsTwin (outsP [.var a, .var 8]) 9 (fun ys m => ys = xs₀ ++ [(j : ℤ)] ∧ (fun _ => True) m)
      (fun _ _ => [v, (j : ℤ)]) (fun _ => 2 * 2) (fun _ => B) :=
  outs_K [.var a, .var 8] (atoms_ws (by simp [Atom.wsb]; omega)) (fun Z hZ => atoms_lit (by simp [Atom.litb]) Z
    (le_trans hB hZ)) (by
      simp only [List.map_cons, List.map_nil, Atom.ev]
      rw [getD_snoc_lt (by omega), hv, getD_snoc_len hl.symm])

theorem mixO_twin (K ℓ B : ℕ) (hℓ : 1 ≤ ℓ) (hB : 13 * ℓ + K + 100 ≤ B) :
    ∃ W, W ≤ 30 * K + 200 ∧ IsTwin mixOP 2 (fun xs _ => xs = [(K : ℤ), (ℓ : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (lmixO K K K ℓ))) (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have hQ : StableH fun _ : Mem => True := stableH_const True
  set X : List ℤ := [(K : ℤ), (ℓ : ℤ), ((13 * ℓ : ℕ) : ℤ), ((13 * ℓ + 19 : ℕ) : ℤ), ((13 * ℓ + 17 : ℕ) : ℤ),
    ((6 * ℓ : ℕ) : ℤ), ((6 * ℓ + 19 : ℕ) : ℤ), ((6 * ℓ + 16 : ℕ) : ℤ)] with hX
  have hl : X.length = 8 := rfl
  have l1 := loop_K (Q := fun _ => True) hl hQ (c := .var 0) (ws_var (by norm_num)) (K := K) (by simp [hX, Atom.ev])
    (pairOut_twin hl 3 (by norm_num) _ rfl B hB5 0).ws (fun j _ => pairOut_twin hl 3 (by norm_num) ((13 * ℓ + 19 : ℕ) : ℤ) (by rw [hX]; rfl) B hB5 j)
  have l2 := loop_K (Q := fun _ => True) hl hQ (c := .var 0) (ws_var (by norm_num)) (K := K) (by simp [hX, Atom.ev])
    (pairOut_twin hl 4 (by norm_num) _ rfl B hB5 0).ws (fun j _ => pairOut_twin hl 4 (by norm_num) ((13 * ℓ + 17 : ℕ) : ℤ) (by rw [hX]; rfl) B hB5 j)
  have l4 := loop_K (Q := fun _ => True) hl hQ (c := .var 0) (ws_var (by norm_num)) (K := K) (by simp [hX, Atom.ev])
    (pairOut_twin hl 7 (by norm_num) _ rfl B hB5 0).ws (fun j _ => pairOut_twin hl 7 (by norm_num) ((6 * ℓ + 16 : ℕ) : ℤ) (by rw [hX]; rfl) B hB5 j)
  have l3 : IsTwin (outsP [.var 6, .lit 0]) 8 (fun xs m => xs = X ∧ (fun _ => True) m)
      (fun _ _ => [((6 * ℓ + 19 : ℕ) : ℤ), 0]) (fun _ => 2 * 2) (fun _ => B) :=
    outs_K [.var 6, .lit 0] (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ)) rfl
  have hS := seqK hQ l1 (seqK hQ l2 (seqK hQ l3 l4))
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold mixOP
    rw [encPr_lmixO K ℓ hℓ]
    exact bind_A (x := ((13 * ℓ : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((13 * ℓ + 19 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((13 * ℓ + 17 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 19 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 16 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    hS.mono (fun xs m _ hp => ⟨by rw [hp.1, hX]; simp, trivial⟩) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
      (fun _ => le_rfl)
  case bound =>
    omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis
