import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseEndpoints
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.CapPure
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Out

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP SLC TwinRC Refined Refined.PhaseC Refined.XC
open WiredPhase WiredPhaseGrid
abbrev regIds (A : Layout) (js : List (Fin A.s × Fin 2)) :=
  js.map (fun (i,a) => xI (A.L+1) A.s A.K i A.K a)

theorem raw_words_twin :
    ∃ (T : LProg) (C : ℕ), ∀ (A : Layout) (js : List (Fin A.s × Fin 2)) (ws : List ℕ) (aE aR aU : ℕ),
    let n := A.L+1
    let v := n*A.W
    let E := encPh n A.s A.K A.e
    IsTwin T 10 (fun xs m => xs = [(A.W : ℤ),(n : ℤ),((v+2 : ℕ) : ℤ),(v : ℤ),((v+1 : ℕ) : ℤ),
        (aE : ℤ),(E.length : ℤ),(aR : ℤ),(aU : ℤ),(js.length : ℤ)] ∧
       HeapAt m aE E ∧ HeapAt m aR (encL (List.range (v+2))) ∧ HeapAt m aU (encL (regIds A js)))
      (fun _ _ => encL (js.flatMap (fun (i,a) => (A.numbered ws).raw i a)))
      (fun _ => C * (n+E.length+js.length+1) * (A.W+1)^3)
      (fun _ => (v+2+C*(n+E.length+js.length+1)*(A.W+1)^3).size+C) := by
  obtain ⟨T,C,h⟩ := GateTwin.compLetsOut_twin
  refine ⟨T,C,fun A js ws aE aR aU => ?_⟩
  dsimp only
  let n := A.L+1
  let es := (expressions A).map RowsTwin.zeroCst
  let v := n*A.W
  have enc : TwinLX.encLEs (es.map LX.LE.e) = encPh n A.s A.K A.e := encLEs_zero _ _ _ _ _ _ _
  have ln : es.length = nPh A.s A.K := by simp [es,expressions,phW,nPh,Nat.add_assoc]
  have hw : 1 ≤ A.W := by unfold Layout.W; omega
  have hr : ∀ j<n, (inWords A.W j).length = A.W := by simp [inWords]
  have hs : ∀ u ∈ regIds A js, u < n+es.length := by
    intro u hu
    obtain ⟨⟨i,a⟩,_,rfl⟩ := List.mem_map.1 hu
    rw [ln]; exact xI_lt i.isLt le_rfl a.isLt
  have hi := h A.W n (v+2) v (v+1) (inWords A.W) es (regIds A js) aE aR aU
  rw [enc,PK.srcTab_inWords] at hi
  simp only [regIds,List.length_map] at hi
  refine hi.mono (fun xs m _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,letsOK_zero _ _ _ _ _ _ _,hw,hr,hs⟩)
    (fun xs m _ hp => ?_) (fun _ => le_rfl) (fun _ => le_rfl)
  apply congrArg encL
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro ⟨i,a⟩ _
  exact (numbered_raw_zero A ws i a).symm

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT