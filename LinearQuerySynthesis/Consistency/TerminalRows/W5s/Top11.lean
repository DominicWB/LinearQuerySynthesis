import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Top10
set_option autoImplicit false

/-! Supporting definitions and lemmas (`pieceE`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TermTwin RecordTerminalRead TW5

theorem pieceE : ∃ (T : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT aN wF aF wA aA : ℕ)
    (Ts Ns : List ℕ) (F A : ℕ → List ℕ),
    IsTwin T 19 (Pin (cArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA)
        (hC d aT aN aF aA Ts Ns F A))
      (fun _ _ => encGtL (cl d a Q B K₁ K₂ base z o Ts Ns F A).code ++
        (encGtL (cr d a Q B K₁ K₂ base z o Ts Ns F A).code ++
        (encGtL (SelectArray.gates (cp d a Q B K₁ K₂ base z o q₂ Ts Ns F A)) ++
          encL (cp d a Q B K₁ K₂ base z o q₂ Ts Ns F A).out)))
      (fun _ => C * (wTail d a K₁ K₂ + wPre3 d a K₁ K₂ +
        (eP d a K₁ + (RecordTerminalPayload.width a + 1) ^ 2 + 1) +
        ((d + 1) * (Idx.W d a + 1) ^ 2 + (RecordTerminalIndex.gates d a Q).length)))
      (fun _ => max (max (yTail d a Q B K₁ K₂ base).size
          (rowCap d (nPre d a Q base + 1) (RecordTerminalBatch.cost a Q B)
            (RecordTerminalPayload.width a * 3 + (RecordTerminalPayload.code a Q B).length) z o).size)
          (nPre2 d a Q B K₁ base).size +
        (((d + 3) * Idx.W d a + C * wPre3 d a K₁ K₂).size +
          (3 * RecordTerminalPayload.width a + C * wPre3 d a K₁ K₂).size + (K₁ + K₂ + d + 5).size +
          (payCap (RecordTerminalPayload.width a) a Q B).size + eP d a K₁ + (2 * d + 3).size + C)) := by
  obtain ⟨TE, TW, CP, hP⟩ := prefix_twin
  obtain ⟨TP, TEp, TW2, CP2, hP2⟩ := prefix2_twin
  obtain ⟨TWd, TCl, TPt, TRw, CP3, hP3⟩ := prefix3_twin
  obtain ⟨TAf, TTb, TSl, Ct, hT⟩ := tail_twin
  refine ⟨prefP TE TW (pre2P TP TEp TW2 (pre3P TWd TCl TPt TRw (tail4P TAf TTb TSl))), CP + CP2 + CP3 + Ct + 64,
    fun d a Q B K₁ K₂ base z o q₁ q₂ aT aN wF aF wA aA Ts Ns F A => ?_⟩
  have hb1 : ∀ aE aG : ℕ, IsTwin (pre2P TP TEp TW2 (pre3P TWd TCl TPt TRw (tail4P TAf TTb TSl))) 39
      (Pin (rPre d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA aE aG).reverse
        (hPre d a Q (hC d aT aN aF aA Ts Ns F A) aE aG)) _ _ _ := fun aE aG =>
    hP2 d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA _ (hC_hm _ _ _ _ _ _ _ _ _) aE aG _ _ _ _
      (fun aP aEp aCd =>
        hP3 d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA _ (hC_hm _ _ _ _ _ _ _ _ _)
          aE aG aP aEp aCd _ _ _ _ (fun aR0 aR2 aH aI aJ aRo aRT aRF =>
          hT d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA Ts Ns F A _
            (hC_hm _ _ _ _ _ _ _ _ _) aE aG aP aEp aCd aR0 aR2 aH aI aJ aRo aRT aRF))
  refine weakC (hP d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA _ (hC_hm _ _ _ _ _ _ _ _ _)
    _ _ _ _ hb1) (fun _ _ _ hp => hp) rfl ?_ ?_
  · generalize wTail d a K₁ K₂ = X1
    generalize wPre3 d a K₁ K₂ = X2
    generalize eP d a K₁ + (RecordTerminalPayload.width a + 1) ^ 2 + 1 = X3
    generalize (d + 1) * (Idx.W d a + 1) ^ 2 + (RecordTerminalIndex.gates d a Q).length = X4
    nlinarith [Nat.mul_le_mul_right X1 (show Ct ≤ CP + CP2 + CP3 + Ct + 64 by omega),
      Nat.mul_le_mul_right X2 (show CP3 ≤ CP + CP2 + CP3 + Ct + 64 by omega),
      Nat.mul_le_mul_right X3 (show CP2 ≤ CP + CP2 + CP3 + Ct + 64 by omega),
      Nat.mul_le_mul_right X4 (show CP ≤ CP + CP2 + CP3 + Ct + 64 by omega)]
  · have s1 := size_mono (show (d + 3) * Idx.W d a + CP3 * wPre3 d a K₁ K₂ ≤
      (d + 3) * Idx.W d a + (CP + CP2 + CP3 + Ct + 64) * wPre3 d a K₁ K₂ from
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    have s2 := size_mono (show 3 * RecordTerminalPayload.width a + CP3 * wPre3 d a K₁ K₂ ≤
      3 * RecordTerminalPayload.width a + (CP + CP2 + CP3 + Ct + 64) * wPre3 d a K₁ K₂ from
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    have s3 := size_mono (show nPre d a Q base ≤ nPre2 d a Q B K₁ base by unfold nPre2; omega)
    simp only [max_le_iff]
    omega

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
