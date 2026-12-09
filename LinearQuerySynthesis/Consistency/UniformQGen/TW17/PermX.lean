import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.D

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC

/-- Auxiliary specification `permG_twin`. -/
theorem permG_twin (mw : ℕ) (inW outW : Fin mw ↪ ℕ) (posF : ℕ → ℕ)
    (NF kF : ℕ) (gsF : List Gt) (oF : Fin mw → ℕ) (posI : ℕ → ℕ) (NI kI : ℕ) (gsI : List Gt)
    (oI : Fin mw → ℕ) (aIn aOut aPF aGF aOF aPI aGI aOI : ℕ) :
    IsTwin permG 13 (fun xs m => xs = [(mw : ℤ), (aIn : ℤ), (aOut : ℤ), (kF : ℤ), (aPF : ℤ), (aGF : ℤ),
        (gsF.length : ℤ), (aOF : ℤ), (kI : ℤ), (aPI : ℤ), (aGI : ℤ), (gsI.length : ℤ), (aOI : ℤ)] ∧
        HeapAt m aIn (encL (List.ofFn fun j => inW j)) ∧ HeapAt m aOut (encL (List.ofFn fun j => outW j)) ∧
        HeapAt m aPF (tbl NF posF) ∧ HeapAt m aGF (encGtL gsF) ∧ HeapAt m aOF (encL (List.ofFn oF)) ∧
        HeapAt m aPI (tbl NI posI) ∧ HeapAt m aGI (encGtL gsI) ∧ HeapAt m aOI (encL (List.ofFn oI)) ∧
        WF kF gsF ∧ kF + gsF.length ≤ NF ∧ (∀ j, oF j < NF) ∧
        WF kI gsI ∧ kI + gsI.length ≤ NI ∧ (∀ j, oI j < NI))
      (fun _ _ => encC (RCirc.lower (permRC inW outW posF kF gsF oF posI kI gsI oI)))
      (fun _ => 900 * (gsF.length + gsI.length + mw + 1)) (fun _ => 900) := by
  set pre : List ℤ → Mem → Prop := fun xs m => xs = [(mw : ℤ), (aIn : ℤ), (aOut : ℤ), (kF : ℤ), (aPF : ℤ),
      (aGF : ℤ), (gsF.length : ℤ), (aOF : ℤ), (kI : ℤ), (aPI : ℤ), (aGI : ℤ), (gsI.length : ℤ), (aOI : ℤ)] ∧
      HeapAt m aIn (encL (List.ofFn fun j => inW j)) ∧ HeapAt m aOut (encL (List.ofFn fun j => outW j)) ∧
      HeapAt m aPF (tbl NF posF) ∧ HeapAt m aGF (encGtL gsF) ∧ HeapAt m aOF (encL (List.ofFn oF)) ∧
      HeapAt m aPI (tbl NI posI) ∧ HeapAt m aGI (encGtL gsI) ∧ HeapAt m aOI (encL (List.ofFn oI)) ∧
      WF kF gsF ∧ kF + gsF.length ≤ NF ∧ (∀ j, oF j < NF) ∧
      WF kI gsI ∧ kI + gsI.length ≤ NI ∧ (∀ j, oI j < NI) with hpre
  have keep : ∀ (P : LProg) xs m, pre xs m → pre xs (P.run xs m) := by
    rintro P xs m ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h0, HeapAt.run h1 _ _, HeapAt.run h2 _ _, HeapAt.run h3 _ _, HeapAt.run h4 _ _, HeapAt.run h5 _ _,
      HeapAt.run h6 _ _, HeapAt.run h7 _ _, HeapAt.run h8 _ _, h9⟩
  have litA : ∀ (Z : ℕ), 3 ≤ Z → ∀ (args : List Atom), (∀ x ∈ args, x = L 0 ∨ x = L 1 ∨ ∃ i, x = V i) →
      ∀ x ∈ args, x.Lit Z := by
    intro Z hZ args h x hx
    rcases h x hx with rfl | rfl | ⟨i, rfl⟩
    · exact lit_of_le hZ (by decide)
    · exact lit_of_le hZ (by decide)
    · exact lit_V
  have hF := (benTw posF NF kF gsF (List.ofFn fun j => (oF j, outW j)) aPF aGF aOF aOut 1).callT (d := 13)
    (args := [V 3, V 4, V 5, V 6, V 7, V 2, L 1, V 0]) rfl (by simp [ws_V]) pre
    (by
      rintro ys m - ⟨rfl, hIn, hOut, hPF, hGF, hOF, -, -, -, hwF, hNF, hoF, -⟩
      refine ⟨by simp [argVals], hPF, hGF, hwF, hNF, pairsAt_ofFn hOF hOut, ?_⟩
      intro q hq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
      exact hoF j)
    (fun _ => 436 * (gsF.length + mw + 1)) (fun _ => 3) (fun _ _ _ _ => by simp)
    (fun Z _ _ _ _ hB => ⟨hB, litA Z hB _ (by simp)⟩)
  have hI := (benTw posI NI kI gsI (List.ofFn fun j => (oI j, inW j)) aPI aGI aOI aIn 1).callT (d := 13)
    (args := [V 8, V 9, V 10, V 11, V 12, V 1, L 1, V 0]) rfl (by simp [ws_V]) pre
    (by
      rintro ys m - ⟨rfl, hIn, hOut, -, -, -, hPI, hGI, hOI, -, -, -, hwI, hNI, hoI⟩
      refine ⟨by simp [argVals], hPI, hGI, hwI, hNI, pairsAt_ofFn hOI hIn, ?_⟩
      intro q hq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
      exact hoI j)
    (fun _ => 436 * (gsI.length + mw + 1)) (fun _ => 3) (fun _ _ _ _ => by simp)
    (fun Z _ _ _ _ hB => ⟨hB, litA Z hB _ (by simp)⟩)
  have hS := (pairTw .sw id 0 (List.ofFn fun j => (inW j, outW j)) 0 aIn aOut 1).callT (d := 13)
    (args := [L 0, V 1, V 2, L 1, V 0]) rfl (by simp [ws_V]) pre
    (by
      rintro ys m - ⟨rfl, hIn, hOut, -⟩
      exact ⟨by simp [argVals], pairsAt_ofFn hIn hOut, fun h => absurd h (by decide)⟩)
    (fun _ => 28 * (mw + 1)) (fun _ => 3) (fun _ _ _ _ => by simp)
    (fun Z _ _ _ _ hB => ⟨hB, litA Z hB _ (by simp)⟩)
  refine (hF.seq (hI.seq hS (fun xs m _ h => keep _ xs m h)) (fun xs m _ h => keep _ xs m h)).mono
    (fun _ _ _ h => h) ?_ (fun _ => by ring_nf; omega) (fun _ => by norm_num)
  intro xs m _ _
  simp only [permRC, lower_append, encC_append, encC_swaps _ id, List.append_assoc]

end TwinRC

end LinearQuerySynthesis
