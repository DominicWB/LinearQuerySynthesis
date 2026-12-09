import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.FSegC

set_option autoImplicit false

/-!
`segB_twin`: from level 70 (`envA`, heap `QA`): the Horner circuit (`circ_twin'`), `|circG|`, `top`, the
selector's pins (`muxPins_twin'`), `pass` (their first entry), the rounded child words
(`afterPins_twin_stmt`), the guard (`GuardT`), `|finG|`, `M`; then the continuation at level 87 (`envB`,
heap `QB`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace FrW

open IBC IBC.LP IBC.LP.FrE SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

variable (K : Subs) {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem le_one_mul (x : ℕ) : x ≤ 1 * x := (Nat.one_mul x).ge

theorem ws_args38 (d : ℕ) (extra : List Atom) (h38 : 38 ≤ d) (he : ∀ a ∈ extra, a.WS d) :
    ∀ a ∈ idArgs 38 ++ extra, a.WS d := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · have := idArgs_ws (k := 38) (e := d - 38) a h
    rwa [show 38 + (d - 38) = d by omega] at this
  · exact he a h

theorem lmax_args38 (B : ℕ) (extra : List Atom) (he : ∀ a ∈ extra, a.lmax ≤ B) :
    ∀ a ∈ idArgs 38 ++ extra, a.lmax ≤ B := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · simp only [idArgs, List.mem_map] at h
    obtain ⟨_, _, rfl⟩ := h
    exact Nat.zero_le _
  · exact he a h

theorem argVals_fa (aK aU : ℕ) (l : List ℤ) (extra : List Atom) :
    argVals (frontArgs H aK aU ++ l) (idArgs 38 ++ extra) =
      frontArgs H aK aU ++ argVals (frontArgs H aK aU ++ l) extra := by
  rw [show argVals (frontArgs H aK aU ++ l) (idArgs 38 ++ extra) =
      argVals (frontArgs H aK aU ++ l) (idArgs 38) ++ argVals (frontArgs H aK aU ++ l) extra by
    simp [argVals]]
  rw [argVals_idArgs (frontArgs_length H aK aU)]

/-- The heap facts of `QA` used by segment B, flat. -/
theorem QA_parts {aK aU aR aQ aG aP aMx aS : ℕ} {m : Mem} (h : QA H aK aU aR aQ aG aP aMx aS m) :
    FrontHeap H aK aU m ∧ HeapAt m aG (encL (grid H)) ∧ HeapAt m aS (srcE H) := by
  obtain ⟨⟨⟨⟨⟨⟨hF, _⟩, _⟩, hG⟩, _⟩, _⟩, hS⟩ := h
  exact ⟨hF, hG, hS⟩

theorem segB_twin (aK aU aR aQ aG aP aMx aS : ℕ) (hOK : FrontOK H) {body : LProg} {out : List ℤ} {Wb : ℕ}
    (hb : ∀ aC aMu aA aF : ℕ, IsTwin body 87
      (fun ys m => ys = envB H aK aU aR aQ aG aP aMx aS aC aMu aA aF ∧
        QB H aK aU aR aQ aG aP aMx aS aC aMu aA aF m)
      (fun _ _ => out) (fun _ => Wb) (fun _ => Bfix H K.Cfin)) :
    IsTwin (segB K.Tc K.Tm K.Tf K.Tg body) 70 (fun ys m => ys = envA H aK aU aR aQ aG aP aMx aS ∧
        QA H aK aU aR aQ aG aP aMx aS m)
      (fun _ _ => out) (fun _ => WB H K + Wb) (fun _ => Bfix H K.Cfin) := by
  have hP := hp_QA H aK aU aR aQ aG aP aMx aS
  have hB := bfix_ge K H
  have hW1 := one_le_work H
  have cf := cfinF K H
  unfold segB mc
  apply wmono (hB := le_rfl)
  -- the Horner circuit
  apply matW hP (envA_length H _ _ _ _ _ _ _ _) (lC K H hOK)
    (callW (args := idArgs 38 ++ [.var 69, .var 46, .var 51, .var 49])
      (K.hc C₀ n p i H aK aU aS (after H) aG (grid H) hOK) (by simp [idArgs])
      (ws_args38 70 _ (by omega) (by simp [Atom.WS])) (lmax_args38 _ _ (by simp [Atom.lmax]))
      (bC K H) (by
        simp only [envA, argVals_fa, horArgs, List.append_cancel_left_eq]
        fsimp)
      (fun m h => ⟨⟨rfl, (QA_parts H h).1, (QA_parts H h).2.2⟩, (QA_parts H h).2.1⟩) (le_one_mul _))
  intro aC
  -- `|circG|`, `top`
  apply bindE (x := ((circG H).length : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [envA]; fsimp0; rw [encGtL_len]; omega)
    (vB K H (by have := lC K H hOK; have := clen H; omega))
  apply bindE (x := ((top H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [envA]; fsimp0; rw [top_eq]; push_cast; ring)
    (vB K H (by have := top_le K H hOK; omega))
  -- the selector's pins and `pass`
  apply matW (hP.and (hp_heapAt _ _))
    (by simp only [List.length_append, envA_length, List.length_cons, List.length_nil]) (lM K H hOK)
    (callW (args := idArgs 38 ++ [.var 69, .var 56])
      (K.hm C₀ n p i H aK aU aS (nxt H) hOK) (by simp [idArgs])
      (ws_args38 75 _ (by omega) (by simp [Atom.WS])) (lmax_args38 _ _ (by simp [Atom.lmax]))
      (bM K H) (by
        simp only [envA, List.append_assoc, argVals_fa, List.append_cancel_left_eq]
        fsimp)
      (fun m h => ⟨rfl, (QA_parts H h.1).1, (QA_parts H h.1).2.2⟩) (le_one_mul _))
  intro aMu
  apply hgetE (x := (H.pass : ℤ)) (by simp [Atom.WS]) (fun m h => by
    have hne : 0 < (pinsE H).length := by
      simp only [pinsE, encL_length]; exact List.length_pos_of_ne_nil (pins_ne H _)
    have hc := heapAt_cell h.2 hne
    simp only [envA]
    fsimp0
    refine ⟨by simpa using hc.1, ?_⟩
    have e := hc.2
    rw [Nat.add_zero, pass_eq] at e
    simpa using e)
  -- the rounded child words
  apply matW ((hP.and (hp_heapAt _ _)).and (hp_heapAt _ _))
    (by simp only [List.length_append, envA_length, List.length_cons, List.length_nil]) (lA K H hOK)
    (callW (args := idArgs 38 ++ [.var 69, .var 46, .var 51, .var 49])
      (K.hf C₀ n p i H aK aU aS (after H) aG (grid H) hOK) (by simp [idArgs])
      (ws_args38 79 _ (by omega) (by simp [Atom.WS])) (lmax_args38 _ _ (by simp [Atom.lmax]))
      (bA K H) (by
        simp only [envA, argVals_fa, horArgs, List.append_assoc, List.append_cancel_left_eq]
        fsimp)
      (fun m h => ⟨⟨rfl, (QA_parts H h.1.1).1, (QA_parts H h.1.1).2.2⟩, (QA_parts H h.1.1).2.1⟩) (le_one_mul _))
  intro aA
  -- the guard
  apply matW (((hP.and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _))
    (by simp only [List.length_append, envA_length, List.length_cons, List.length_nil]) (lF K H)
    (callW (args := [.var 74, .var 22, .var 33, .var 78, .var 2, .var 22, .var 81])
      (K.hg (top H) H.V (Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1)) H.pass
        (dim H.C i) H.V (cpins H) aA (cpins_word H)) rfl
      (by simp [Atom.WS]) (by simp [Atom.lmax]) (bF K H hOK) (by simp only [envA]; fsimp)
      (fun m h => h.2) (wF K H))
  intro aF
  -- `|finG|`, `M`
  apply bindE (x := ((finG H).length : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [envA]; fsimp0; rw [encGtL_len]; omega)
    (vB K H (by have := lF K H; have := flen H; omega))
  apply bindE (x := ((H.M : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [envA]; fsimp0; rw [M_eq]; push_cast; ring)
    (vB K H (by have := M_le K H hOK; omega))
  exact preEq (hb aC aMu aA aF) (by simp only [envB, List.append_assoc, List.cons_append, List.nil_append])
    (fun m h => h)
  unfold WB
  omega

end FrW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
