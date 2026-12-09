import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptValues

namespace LinearQuerySynthesis.RandomSubcubic.KeptTwin
open SLC IBC IBC.LP TwinRC RecordTerminalRead
abbrev pubLen (d a Q B width : ℕ) :=
  (d+3)*iw a+lG d a Q+1+(1+((d+1)*RecordTerminalBatch.cost a Q B+
    (3*width*(2^Idx.h d-1)+(3*width*(2^Idx.h d-1)+6*width))))

theorem published_length (d a Q B K₁ K₂ base z o q₁ q₂ : ℕ) (w : ℕ → List ℕ) (p : ℕ → ℕ → List ℕ)
    (hK : K₂ ≤ wa a) (hI : Idx.h d ≤ iw a) :
    (published d a Q B K₁ K₂ base z o q₁ q₂ w p).code.length = pubLen d a Q B (K₁+K₂) := by
  let W := K₁+K₂
  let l := tL d a Q B K₁ K₂ base z o w p
  let r := tR d a Q B K₁ K₂ base z o w p
  have hl := emit_len W (Idx.idword d a Q base 0) (bM d a Q B base w p)
    (RecordTerminalWriter.row true a d Q B K₁ K₂ (bL d a Q base w) z o) (fun k _ => row_len d a Q B K₁ K₂ z o true _ hK k)
  have hr := emit_len W (Idx.idword d a Q base 2) (bM d a Q B base w p+l.code.length)
    (RecordTerminalWriter.row false a d Q B K₁ K₂ (bL d a Q base w) z o) (fun k _ => row_len d a Q B K₁ K₂ z o false _ hK k)
  change l.code.length = _ ∧ l.out.length = W at hl
  change r.code.length = _ ∧ r.out.length = W at hr
  rw [idword_len d a Q base 0 hI] at hl
  rw [idword_len d a Q base 2 hI] at hr
  have hs := (sel2 (bS d a Q B K₁ K₂ base z o w p) W (List.replicate W z)
    ⟨nP d a Q base w,l.out⟩ ⟨q₂,r.out⟩ (by simp) hl.2 hr.2).1
  rw [pub_code,List.length_append]
  simp only [List.length_append,List.length_cons,List.length_nil,RecordTerminalBatch.size_layer]
  change (Idx.G d a Q base w).length + (1 + (_ + (l.code.length + (r.code.length + _)))) = _
  rw [hl.1,hr.1,show (SelectArray.gates (sP d a Q B K₁ K₂ base z o q₂ w p)).length=6*W from hs]
  unfold Idx.G;rw [WiredProduct.length,P_len];rfl

end LinearQuerySynthesis.RandomSubcubic.KeptTwin