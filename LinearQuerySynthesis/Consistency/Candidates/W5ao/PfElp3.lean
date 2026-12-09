import LinearQuerySynthesis.Consistency.Candidates.W5ao.PfElp2
set_option autoImplicit false

/-! Supporting definitions and lemmas (`gtB_ws`, `pt_seqB`, `elpP_pt`, `elp_spec`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 Elem WordNumerics

theorem gtB_ws : gtB.WS 11 :=
  ⟨aw (by omega), al _ _, aw (by omega), aw (by omega), aw (by omega), aw (by omega), al _ _, aw (by omega),
    aw (by omega), al _ _, aw (by omega), aw (by omega), aw (by omega), aw (by omega), aw (by omega),
    aw (by omega), aw (by omega), aw (by omega), aw (by omega),
    call_ws (d := 23) (k := 9) rfl (by simp [Atom.WS]) (by simpa [envG] using (gateP_pt (d4 := 0) (o := 0) (d := 0)
      (P := 0) (κ := 0) (a := 0) (b := 0) (pa := 0) (pb := 0) (N := bndR 0 0 0 0 0 0 0) (Q := fun _ => True)
      (hmono_const True) le_rfl).ws)⟩

theorem pt_seqB {P P' : LProg} {L : List ℤ} {Q : Mem → Prop} {o₁ o₂ : List ℤ} {W₁ W₂ B : ℕ}
    (hQ : HMono Q) (h₁ : PT P L Q o₁ W₁ B) (h₂ : PT P' L Q o₂ W₂ B) :
    PT (.seq P P') L Q (o₁ ++ o₂) (W₁ + W₂) B :=
  pt_mono (pt_seqH hQ h₁ h₂) le_rfl (max_le le_rfl le_rfl)

/-- **The zeroed let-program**, in numbers. -/
theorem elpP_pt {d m E aG aPw : ℕ} (gates : List (EG (Fin m))) {Q : Mem → Prop} (hQ : HMono Q)
    (hQE : ∀ mm, Q mm → QE gates aG aPw mm) (hm : 2 ^ m ≤ d) :
    PT elpP [(d : ℤ), (m : ℤ), (gates.length : ℤ), (aG : ℤ), (aPw : ℤ), (E : ℤ)] Q
      ((List.range gates.length).flatMap (fun t => gateOut d m ((gcs gates).getD t (0, 0, 0)) t) ++
        finSpec d (gates.length * (d * (d * 4))) E) (elpW d gates.length) (bndE d gates.length E + 64).size := by
  have hadrP : ∀ mm, Q mm → aPw + m < mm.heap.length := by
    intro mm hq; have := heapAt_encL_lt (hQE mm hq).2 (j := m) (by rw [pows_length]; omega); omega
  have hrdP : ∀ mm, Q mm → mm.heap.getD (aPw + m) 0 = ((2 ^ m : ℕ) : ℤ) := by
    intro mm hq
    rw [heapAt_encL (hQE mm hq).2 (by rw [pows_length]; omega), pows_getD (by omega)]
  have hc1 : d * (d * 4) ≤ (gates.length + 1) * (d * (d * 4)) := Nat.le_mul_of_pos_left _ (by omega)
  have hc2 : gates.length * (d * (d * 4)) ≤ (gates.length + 1) * (d * (d * 4)) :=
    Nat.mul_le_mul_right _ (by omega)
  refine pt_mono (W := 1 + (1 + (1 + (2 + ((2 + ∑ _t ∈ Finset.range gates.length,
      ((20 + d * (34 + d * 117)) + 2)) + (1 + (2 + d * (4 + d * 122)))))))) ?_ ?_ le_rfl
  rotate_left
  · rw [sum_const_range, elpW]
    generalize d * (34 + d * 117) = X
    generalize d * (4 + d * 122) = Y
    ring_nf; omega
  refine pt_bindB .mul (.var 0) (.lit 4) (by simp [Atom.WS]) trivial (x := ((d * 4 : ℕ) : ℤ))
    (N := bndE d gates.length E) (by simp [Atom.ev, Op.app]) (by simp only [Int.natAbs_natCast]; unfold bndE; nlinarith) ?_
  refine pt_bindB .mul (.var 0) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((d * (d * 4) : ℕ) : ℤ)) (N := bndE d gates.length E) (by simp [Atom.ev, Op.app])
    (by simp only [Int.natAbs_natCast]; unfold bndE; omega) ?_
  refine pt_bindA .add (.var 4) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((aPw + m : ℕ) : ℤ)) (by simp [Atom.ev, Op.app])
    (fun mm hq => by simp only [Int.natAbs_natCast]; exact hadrP mm hq) ?_
  refine pt_hget (.var 8) (by simp [Atom.WS]) (x := ((2 ^ m : ℕ) : ℤ))
    (fun mm hq => by
      simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      exact hrdP mm hq)
    (fun mm hq => by simp [Atom.ev]; exact hadrP mm hq) ?_
  refine pt_seqB hQ ?_ ?_
  · refine pt_loop (.var 2) (by simp [Atom.WS]) rfl (C := gates.length) (by simp [Atom.ev])
      (stableM_of_hmono hQ) (by simpa using gtB_ws) _ (fun _ => 20 + d * (34 + d * 117)) _ (fun t ht => ?_)
    have h := gtB_pt (E := E) (κ := ((gcs gates).getD t (0, 0, 0)).1) (a := ((gcs gates).getD t (0, 0, 0)).2.1)
      (b := ((gcs gates).getD t (0, 0, 0)).2.2) hQ hQE hm ht rfl
    exact h
  · refine pt_bindB .mul (.var 2) (.var 7) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((gates.length * (d * (d * 4)) : ℕ) : ℤ)) (N := bndE d gates.length E) (by simp [Atom.ev, Op.app])
      (by simp only [Int.natAbs_natCast]; unfold bndE; omega) ?_
    have hF : gates.length * (d * (d * 4)) + 4 * d + d * 4 * d + E + 3 ≤ bndE d gates.length E := by
      unfold bndE; nlinarith
    exact pt_callB (finP_pt (d4 := d * 4) (d := d) (o := gates.length * (d * (d * 4))) (E := E) hQ hF)
      [.var 6, .var 0, .var 10, .var 5] rfl rfl (by simp) (by simp [Atom.WS]) (by simp [argVals, Atom.ev, envF])
      (fun _ h => h) (by simp [argsLmax, Atom.lmax])

/-- **The numbers are the zeroed let-program of `complete`.** -/
theorem elp_spec {d m : ℕ} (h : 2 ^ m ≤ d) (b E : ℕ) (gates : List (EG (Fin m))) :
    (List.range gates.length).flatMap (fun t => gateOut d m ((gcs gates).getD t (0, 0, 0)) t) ++
        finSpec d (gates.length * (d * (d * 4))) (E + gates.length) =
      TwinLX.encLEs (((WiredRowsFinish.complete d b E (gates.map (GateRows.row (GateRows.layout m h)))).map
        zeroCst).map Refined.LX.LE.e) := by
  rw [encLEs_complete, List.length_map]
  congr 1
  refine List.flatMap_congr (fun t ht => ?_)
  have ht' : t < gates.length := List.mem_range.mp ht
  have e1 : (gcs gates).getD t (0, 0, 0) = gcode gates[t] := by simp [gcs, List.getD_eq_getElem?_getD, ht']
  have e2 : (gates.map (GateRows.row (GateRows.layout m h))).getD t (fun x => .copy x) =
      GateRows.row (GateRows.layout m h) gates[t] := by simp [List.getD_eq_getElem?_getD, ht']
  rw [e1, e2, gateOut]
  refine List.flatMap_congr (fun i hi => ?_)
  have hi' : i < d := List.mem_range.mp hi
  rw [rowPt, dite_pos' hi', row_layout h gates[t] i hi']

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
