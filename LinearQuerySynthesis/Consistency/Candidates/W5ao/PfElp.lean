import LinearQuerySynthesis.Consistency.Candidates.W5ao.PfGate
set_option autoImplicit false

/-!
Provides the finish-loop twin lemmas `finB_pt` and `finP_pt` together with gate-word encoding
and power-table helpers (`encGs_eq`, `encGs_getD`, `encGs_length`, `pows`, `pows_getD`, `pows_length`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 Elem WordNumerics

/-! ## The finishing block -/

/-- The parameters of `finP`. -/
def envF (d4 d o E : ℕ) : List ℤ := [(d4 : ℤ), (d : ℤ), (o : ℤ), (E : ℤ)]

/-- The finishing block with `d4` for `d * 4`. -/
def finSpec' (d4 d o E : ℕ) : List ℤ :=
  (List.range d).flatMap fun x => (List.range d).flatMap fun y =>
    recF (o + (0 + 4 * y + d4 * x)) E ++ recF (o + (1 + 4 * y + d4 * x)) E

theorem finB_pt {d4 d o E x y N : ℕ} {Q : Mem → Prop} (hx : x < d) (hy : y < d)
    (hN : o + 4 * d + d4 * d + E + 3 ≤ N) :
    PT finB (envF d4 d o E ++ [(x : ℤ)] ++ [(y : ℤ)]) Q
      (recF (o + (0 + 4 * y + d4 * x)) E ++ recF (o + (1 + 4 * y + d4 * x)) E) 120 (N + 64).size := by
  have hdx : d4 * x ≤ d4 * d := Nat.mul_le_mul_left _ hx.le
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 2 * 56))))))) ?_ (by norm_num) le_rfl
  refine pt_bindB .mul (.lit 4) (.var 5) trivial (by simp [Atom.WS, envF]) (x := ((4 * y : ℕ) : ℤ)) (N := N)
    (by simp [Atom.ev, Op.app, envF]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .mul (.var 0) (.var 4) (by simp [Atom.WS, envF]) (by simp [Atom.WS, envF])
    (x := ((d4 * x : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envF]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 6) (.var 7) (by simp [Atom.WS, envF]) (by simp [Atom.WS, envF])
    (x := ((4 * y + d4 * x : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envF])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 2) (.var 8) (by simp [Atom.WS, envF]) (by simp [Atom.WS, envF])
    (x := ((o + (0 + 4 * y + d4 * x) : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envF])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 9) (.lit 1) (by simp [Atom.WS, envF]) trivial
    (x := ((o + (1 + 4 * y + d4 * x) : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envF]; ring)
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 9) (.lit 2) (by simp [Atom.WS, envF]) trivial
    (x := ((o + (0 + 4 * y + d4 * x) + 2 : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envF])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindB .add (.var 10) (.lit 2) (by simp [Atom.WS, envF]) trivial
    (x := ((o + (1 + 4 * y + d4 * x) + 2 : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envF])
    (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_outsB _ (by simp [Atom.WS, envF, aF]) ?_ N (by simp [argsLmax, aF, Atom.lmax])
  simp [Atom.ev, envF, aF, recF]

theorem finB_ws : finB.WS 6 := by
  simp [finB, TW5.outs, aF, LProg.WS, Atom.WS]

theorem finP_pt {d4 d o E N : ℕ} {Q : Mem → Prop} (hQ : HMono Q) (hN : o + 4 * d + d4 * d + E + 3 ≤ N) :
    PT finP (envF d4 d o E) Q (finSpec' d4 d o E) (2 + d * (4 + d * 122)) (N + 64).size := by
  refine pt_mono (pt_loop (.var 1) (by simp [Atom.WS, envF]) rfl (C := d) (by simp [Atom.ev, envF])
    (stableM_of_hmono hQ) (by simp [envF, LProg.WS, Atom.WS]; exact finB_ws) _ (fun _ => 2 + d * 122) _
    (fun x hx => ?_)) (by rw [sum_const_range]; apply le_of_eq; ring) le_rfl
  refine pt_mono (pt_loop (.var 1) (by simp [Atom.WS, envF]) rfl (C := d) (by simp [Atom.ev, envF])
    (stableM_of_hmono hQ) (by simpa [envF] using finB_ws) _ (fun _ => 120) _
    (fun y hy => finB_pt hx hy hN)) (by rw [sum_const_range]) le_rfl

/-! ## Heap reads -/

theorem flatMap_getD_range {α β : Type} (l : List α) (dflt : α) (f : α → List β) :
    l.flatMap f = (List.range l.length).flatMap fun t => f (l.getD t dflt) := by
  conv_lhs => rw [eq_map_getD l dflt]
  rw [List.flatMap_map]

/-- The codes of a gate word, three numbers each. -/
def gcs {m : ℕ} (gates : List (EG (Fin m))) : List (ℕ × ℕ × ℕ) := gates.map gcode

theorem encGs_eq {m : ℕ} (gates : List (EG (Fin m))) :
    encGs gates = (List.range gates.length).flatMap fun t =>
      [(((gcs gates).getD t (0, 0, 0)).1 : ℤ), (((gcs gates).getD t (0, 0, 0)).2.1 : ℤ),
        (((gcs gates).getD t (0, 0, 0)).2.2 : ℤ)] := by
  have h : encGs gates = (gcs gates).flatMap fun c => [(c.1 : ℤ), (c.2.1 : ℤ), (c.2.2 : ℤ)] := by
    simp only [encGs, encC, gcs, List.flatMap_map]
    exact List.flatMap_congr (fun g _ => by simp [encG_gcode])
  rw [h, flatMap_getD_range _ (0, 0, 0)]
  simp [gcs]

theorem encGs_getD {m : ℕ} (gates : List (EG (Fin m))) {t u : ℕ} (ht : t < gates.length) (hu : u < 3) :
    (encGs gates).getD (t * 3 + u) 0 =
      [(((gcs gates).getD t (0, 0, 0)).1 : ℤ), (((gcs gates).getD t (0, 0, 0)).2.1 : ℤ),
        (((gcs gates).getD t (0, 0, 0)).2.2 : ℤ)].getD u 0 := by
  rw [encGs_eq]
  exact flatMap_range_getD _ 3 0 gates.length (fun _ _ => rfl) t u ht hu

theorem encGs_length {m : ℕ} (gates : List (EG (Fin m))) : (encGs gates).length = gates.length * 3 := by
  rw [encGs_eq]
  exact flatMap_range_length _ 3 _ (fun _ _ => rfl)

theorem gcs_lt {m : ℕ} (gates : List (EG (Fin m))) {t : ℕ} (ht : t < gates.length) :
    ((gcs gates).getD t (0, 0, 0)).2.1 < m ∧ ((gcs gates).getD t (0, 0, 0)).2.2 < m := by
  have : (gcs gates).getD t (0, 0, 0) = gcode gates[t] := by
    simp [gcs, List.getD_eq_getElem?_getD, ht]
  rw [this]; exact gcode_lt _

/-- The powers `2^0, …, 2^m`. -/
def pows (m : ℕ) : List ℕ := (List.range (m + 1)).map (2 ^ ·)

theorem pows_getD {m k : ℕ} (hk : k < m + 1) : (pows m).getD k 0 = 2 ^ k := by
  simp [pows, List.getD_eq_getElem?_getD, hk]

theorem pows_length (m : ℕ) : (pows m).length = m + 1 := by simp [pows]

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
