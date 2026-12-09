import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Top5
set_option autoImplicit false

/-! Supporting definitions and lemmas (`cn_eq`, `cLay_enc`, `tailD`, `pieceD`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TermTwin RecordTerminalRead TW5

theorem cn_eq (d a Q base : ℕ) (Ts Ns : List ℕ) (F : ℕ → List ℕ) :
    cn d a Q base Ts Ns F = nPre d a Q base := by
  rw [cn, cG_length, nPre]; ring

theorem cLay_enc (d a Q B base z : ℕ) (Ts Ns : List ℕ) (F A : ℕ → List ℕ) :
    encGtL (cLay d a Q B base z Ts Ns F A) = (List.range (d + 1)).flatMap fun k =>
      encGtL (WiredProduct.link (nPre d a Q base + 1 + k * RecordTerminalBatch.cost a Q B)
        (RecordTerminalBatch.flat (RecordTerminalPayload.width a) 3 (RecordTerminalPort.data d a z base F A k))
        (RecordTerminalPayload.code a Q B)) := by
  rw [cLay, layer_eq, encGtL_flatMap, cn_eq]
  rfl

def tailD (TLy : LProg) : LProg := TLy.call 12 63 [av 0, av 26, av 6, av 7, av 59, av 58, av 54, av 55, av 16, av 15,
  av 18, av 17]

theorem pieceD : ∃ (T : LProg) (C : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT aN wF aF wA aA : ℕ)
    (Ts Ns : List ℕ) (F A : ℕ → List ℕ), (∀ j ≤ d, (F j).length = wF) → (∀ j < d, (A j).length = wA) →
    IsTwin T 19 (Pin (cArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA)
        (hC d aT aN aF aA Ts Ns F A))
      (fun _ _ => encGtL (cLay d a Q B base z Ts Ns F A))
      (fun _ => C * ((d + 1) * (RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length + 1) +
        ((d + 1) * (Idx.W d a + 1) ^ 2 + (RecordTerminalIndex.gates d a Q).length) +
        (eP d a K₁ + (RecordTerminalPayload.width a + 1) ^ 2 + 1)))
      (fun _ => (nPre2 d a Q B K₁ base + 3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length +
        base + RecordTerminalPayload.width a + d + 1).size + (2 * d + 3).size +
        (payCap (RecordTerminalPayload.width a) a Q B).size + eP d a K₁ + C) := by
  obtain ⟨TE, TW, CP, hP⟩ := prefix_twin
  obtain ⟨TP, TEp, TW2, CP2, hP2⟩ := prefix2_twin
  obtain ⟨TLy, CLy, hLy⟩ := layer_twin
  refine ⟨prefP TE TW (pre2P TP TEp TW2 (tailD TLy)), CP + CP2 + CLy + 64,
    fun d a Q B K₁ K₂ base z o q₁ q₂ aT aN wF aF wA aA Ts Ns F A hF hA => ?_⟩
  have hF' : ∀ j < d + 1, (F j).length = wF := fun j hj => hF j (by omega)
  have hb2 : ∀ aE aG aP aEp aCd : ℕ, IsTwin (tailD TLy) 63
      (Pin (rPre2 d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA aE aG aP aEp aCd).reverse
        (hPre2 d a Q B K₁ (hC d aT aN aF aA Ts Ns F A) aE aG aP aEp aCd))
      (fun _ _ => encGtL (cLay d a Q B base z Ts Ns F A))
      (fun _ => CLy * (d + 1) * (RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length + 1))
      (fun _ => max ((nPre d a Q base + 1 + d * RecordTerminalBatch.cost a Q B + (3 * RecordTerminalPayload.width a +
        (RecordTerminalPayload.code a Q B).length) + base + RecordTerminalPayload.width a + d + 1).size + CLy)
        (TW5.argsLmax [av 0, av 26, av 6, av 7, av 59, av 58, av 54, av 55, av 16, av 15, av 18, av 17])) := by
    intro aE aG aP aEp aCd
    have h := hLy a d base z (nPre d a Q base + 1) (RecordTerminalBatch.cost a Q B) aCd aF wF aA wA
      (3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length)
      (RecordTerminalPayload.code a Q B) F A hF' hA (code_reads a Q B)
    refine weakC (callP (pin_of h) _ rfl (by simp [Atom.WS]) (fun m hm => by
      unfold hPre2 hPre hC at hm
      exact ⟨by simp [argVals, Atom.ev, rPre2, rPre, cRev, RecordTerminalBatch.cost], hm.2, hm.1.1.1.1.1.2.2.1,
        hm.1.1.1.1.1.2.2.2⟩)) (fun _ _ _ hp => hp) (cLay_enc d a Q B base z Ts Ns F A).symm le_rfl le_rfl
  have hb1 : ∀ aE aG : ℕ, IsTwin (pre2P TP TEp TW2 (tailD TLy)) 39
      (Pin (rPre d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA aE aG).reverse
        (hPre d a Q (hC d aT aN aF aA Ts Ns F A) aE aG)) (fun _ _ => encGtL (cLay d a Q B base z Ts Ns F A)) _ _ :=
    fun aE aG => hP2 d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA _ (hC_hm _ _ _ _ _ _ _ _ _)
      aE aG _ _ _ _ (hb2 aE aG)
  refine weakC (hP d a Q B K₁ K₂ base z o q₁ q₂ aT Ts.length aN Ns.length wF aF wA aA _ (hC_hm _ _ _ _ _ _ _ _ _)
    _ _ _ _ hb1) (fun _ _ _ hp => hp) rfl ?_ ?_
  · generalize RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length + 1 = X1
    generalize (d + 1) * (Idx.W d a + 1) ^ 2 + (RecordTerminalIndex.gates d a Q).length = X2
    generalize eP d a K₁ + (RecordTerminalPayload.width a + 1) ^ 2 + 1 = X3
    have e1 : CLy * (d + 1) * X1 = CLy * ((d + 1) * X1) := by ring
    rw [e1]
    nlinarith [Nat.mul_le_mul_right ((d + 1) * X1) (show CLy ≤ CP + CP2 + CLy + 64 by omega),
      Nat.mul_le_mul_right X2 (show CP ≤ CP + CP2 + CLy + 64 by omega),
      Nat.mul_le_mul_right X3 (show CP2 ≤ CP + CP2 + CLy + 64 by omega)]
  · have s1 : (nPre d a Q base + 1 + d * RecordTerminalBatch.cost a Q B + (3 * RecordTerminalPayload.width a +
        (RecordTerminalPayload.code a Q B).length) + base + RecordTerminalPayload.width a + d + 1).size ≤
        (nPre2 d a Q B K₁ base + 3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length +
          base + RecordTerminalPayload.width a + d + 1).size := by
      apply size_mono
      have : d * RecordTerminalBatch.cost a Q B ≤ (d + 1) * RecordTerminalBatch.cost a Q B :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [nPre2]; omega
    have s2 : (nPre d a Q base).size ≤ (nPre2 d a Q B K₁ base + 3 * RecordTerminalPayload.width a +
        (RecordTerminalPayload.code a Q B).length + base + RecordTerminalPayload.width a + d + 1).size := by
      apply size_mono; simp only [nPre2]; omega
    have s3 : (nPre2 d a Q B K₁ base).size ≤ (nPre2 d a Q B K₁ base + 3 * RecordTerminalPayload.width a +
        (RecordTerminalPayload.code a Q B).length + base + RecordTerminalPayload.width a + d + 1).size := by
      apply size_mono; omega
    simp only [max_le_iff, TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    omega

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

