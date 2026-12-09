import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.FSegD

set_option autoImplicit false

/-!
`segC_twin`: from level 87 (`envB`, heap `QB`): the register remainder (`rem_twin_pf`), `|tailG|`, `M₂`,
the parent cap (`cap_twin_pf_concrete`), its flag (`capFlag_twin_pf_concrete`) and `capBit`, then the continuation at level 99
(`envC`, heap `QC`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace FrW

open IBC IBC.LP IBC.LP.FrE SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

variable (K : Subs) {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-- The heap facts of `QB` used later, flat. -/
theorem QB_parts {aK aU aR aQ aG aP aMx aS aC aMu aA aF : ℕ} {m : Mem}
    (h : QB H aK aU aR aQ aG aP aMx aS aC aMu aA aF m) :
    HeapAt m aR (encL H.regW) ∧ HeapAt m aMx (encAP (RecordRoot.matrix H.d H.W H.e)) := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hR⟩, _⟩, _⟩, _⟩, hMx⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨hR, hMx⟩

theorem segC_twin (aK aU aR aQ aG aP aMx aS aC aMu aA aF : ℕ) (hOK : FrontOK H) {body : LProg}
    {out : List ℤ} {Wb : ℕ}
    (hb : ∀ aT aCap aCB : ℕ, IsTwin body 99
      (fun ys m => ys = envC H aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB ∧
        QC H aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB m)
      (fun _ _ => out) (fun _ => Wb) (fun _ => Bfix H K.Cfin)) :
    IsTwin (segC K.Tt K.Tk K.Tb body) 87 (fun ys m => ys = envB H aK aU aR aQ aG aP aMx aS aC aMu aA aF ∧
        QB H aK aU aR aQ aG aP aMx aS aC aMu aA aF m)
      (fun _ _ => out) (fun _ => WC H K + Wb) (fun _ => Bfix H K.Cfin) := by
  have hP := hp_QB H aK aU aR aQ aG aP aMx aS aC aMu aA aF
  have hB := bfix_ge K H
  have hW1 := one_le_work H
  have cf := cfinF K H
  unfold segC mc
  apply wmono (hB := le_rfl)
  -- the register remainder
  apply matW hP (envB_length H _ _ _ _ _ _ _ _ _ _ _ _) (lT K H)
    (callW (args := [.var 86, .var 5, .var 9, .var 41, .var 39])
      (K.ht H.M (AssembledBit.D H.C) (card H.C i) H.regW aR) rfl (by simp [Atom.WS])
      (by simp [Atom.lmax]) (bT K H hOK) (by simp only [envB, envA]; fsimp)
      (fun m h => (QB_parts H h).1) (wT K H))
  intro aT
  -- `|tailG|`, `M₂`
  apply bindE (x := ((H.tailG.length : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [envB, envA]; fsimp0; rw [encGtL_len]; omega)
    (vB K H (by have := lT K H; have := tlen H; omega))
  apply bindE (x := ((H.M₂ : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [envB, envA]; fsimp0; rw [M₂_eq]; push_cast; ring)
    (vB K H (by have := M₂_le K H hOK; omega))
  -- the parent cap
  apply matW ((hP.and (hp_heapAt _ _))) (by simp only [List.length_append, envB_length, List.length_cons, List.length_nil]) (lK K H)
    (callW (args := [.var 91, .var 59, .var 6, .var 1, .var 59, .var 65])
      (K.hk H.M₂ (H.e + 4) H.e H.d (H.e + 4) (RecordRoot.matrix H.d H.W H.e) aMx (matrix_word H)) rfl
      (by simp [Atom.WS]) (by simp [Atom.lmax]) (bK K H hOK) (by simp only [envB, envA]; fsimp)
      (fun m h => (QB_parts H h.1).2) (wK K H))
  intro aCap
  -- its flag, `capBit`
  apply matW (((hP.and (hp_heapAt _ _)).and (hp_heapAt _ _))) (by simp only [List.length_append, envB_length, List.length_cons, List.length_nil])
    (Lo := frontWork H) (by simp; omega)
    (callW (args := [.var 91, .var 1, .var 59, .var 6]) (preTrue (K.hb H.M₂ H.d (H.e + 4) H.e)) rfl (by simp [Atom.WS]) (by simp [Atom.lmax])
      (bB K H hOK) (by simp only [envB, envA]; fsimp) (fun _ _ => trivial) (wB K H))
  intro aCB
  apply hgetE (x := (H.capBit : ℤ)) (by simp [Atom.WS]) (fun m h => by
    have hc := heapAt_cell h.2 (j := 0) (by simp)
    simp only [envB, envA]
    fsimp0
    exact ⟨by simpa using hc.1, by simpa [ChildFrame.capBit] using hc.2⟩)
  exact preEq (hb aT aCap aCB) (by simp only [envC, List.append_assoc, List.cons_append, List.nil_append]; rfl)
    (fun m h => h)
  unfold WC
  omega

end FrW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
