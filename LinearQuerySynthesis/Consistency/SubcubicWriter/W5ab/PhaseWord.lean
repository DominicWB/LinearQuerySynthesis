import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseRaw
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhasePrefix
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.CompRefs

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC
open WiredPhase
abbrev refTop (A : Layout) := pinCount A+(zeroPrim A).length
abbrev wordL (A : Layout) (i : Fin A.s) (a : Fin 2) (aE aSrc : ℕ) : List ℤ :=
  [(A.W : ℤ),((nz A : ℕ) : ℤ),((pinCount A+2 : ℕ) : ℤ),((pinCount A : ℕ) : ℤ),
   ((pinCount A+1 : ℕ) : ℤ),(aE : ℤ),((encFor A).length : ℤ),(aSrc : ℤ),
   (A.base : ℤ),((refTop A : ℕ) : ℤ),((xI (nz A) A.s A.K i A.K a : ℕ) : ℤ)]
abbrev wordHeap (A : Layout) (aE aSrc : ℕ) (m : IBC.LP.Mem) :=
  HeapAt m aE (encFor A) ∧ HeapAt m aSrc (encL (List.range (pinCount A+2)))

def oneWordP (Tr : LProg) : LProg :=
  matP 11 (shiftP (outsP [.var 10]) 11 1)
    (copyCall 14 Tr 10 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 13,.var 11]
      (.loop (.var 14) (portB 17 16 9 8)))

theorem diagonal_ref (A : Layout) (ws : List ℕ) (i : Fin A.s) (a : Fin 2) :
    (A.numbered ws).refs i i a = ((A.numbered ws).raw i a).map (WiredProduct.port A.base (refTop A)) := by
  have topEq : (A.numbered ws).ps.length + (A.numbered ws).primitive.length = refTop A := by
    change (phasePins A ws).length + (phCirc _ _ _ _ _ _ _ _).length = _
    rw [phCirc_eq,wcirc_patch_pf,patch_length]
    simp only [phasePins,WiredPhaseGrid.pack,List.length_ofFn,refTop,pinCount,nz]
    rfl
  unfold Layout.refs
  split
  · rw [topEq]; rfl
  · rename_i h; exact False.elim (h rfl)

theorem one_word_twin : ∃ (Tr : LProg) (C : ℕ), ∀ (A : Layout) (ws : List ℕ)
    (i : Fin A.s) (a : Fin 2) (aE aSrc B : ℕ),
    (pinCount A+2 + C*(nz A+(encFor A).length+2)*(A.W+1)^3).size + C ≤ B →
    (A.base+refTop A).size ≤ B →
    let l := (A.numbered ws).raw i a
    IsTwin (oneWordP Tr) 11 (fun xs m => xs = wordL A i a aE aSrc ∧ wordHeap A aE aSrc m)
      (fun _ _ => encL ((A.numbered ws).refs i i a))
      (fun _ => C*(nz A+(encFor A).length+2)*(A.W+1)^3+21*l.length+40) (fun _ => B) := by
  obtain ⟨Tr,C,hr⟩ := raw_words_twin
  refine ⟨Tr,C,fun A ws i a aE aSrc B hRaw hPort => ?_⟩
  dsimp only
  let u := xI (nz A) A.s A.K i A.K a
  let l := (A.numbered ws).raw i a
  have hx (aU : ℕ) := hr A [(i,a)] ws aE aSrc aU
  simp only [List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hx
  have H : HP (wordHeap A aE aSrc) := (hp_heapAt _ _).and (hp_heapAt _ _)
  unfold oneWordP copyCall
  rw [diagonal_ref]
  apply wmono (hB := le_rfl)
  apply matW (k := 11) (L := wordL A i a aE aSrc) H rfl (Nat.le_refl [((u : ℕ) : ℤ)].length)
    (outsE (as := [.var 10]) (by simp [Atom.WS]) (by simp [Atom.lmax]) rfl)
  intro aU
  apply matW (k := 14) (H.and (hp_heapAt _ _)) rfl (Nat.le_refl _)
    (callW (args := [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 13,.var 11]) (hx aU)
     rfl (by simp [Atom.WS]) (by simp [Atom.lmax]) hRaw rfl (fun _ h => ⟨h.1.1,h.1.2,h.2⟩) le_rfl)
  intro aV
  let E := wordL A i a aE aSrc ++ [(1 : ℤ),((aU+1 : ℕ) : ℤ),(aU : ℤ)] ++ [((encL l).length : ℤ),((aV+(encL l).length : ℕ) : ℤ),(aV : ℤ)]
  let Q := fun m : IBC.LP.Mem => (wordHeap A aE aSrc m ∧ HeapAt m aU [(u : ℤ)]) ∧ HeapAt m aV (encL l)
  have hQ : HMono Q := hmono_and (hmono_and (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)) (hmono_heapAt _ _)) (hmono_heapAt _ _)
  have h := portLoop_pt' E 17 16 9 8 14 rfl (by change 16 < 17; decide) (by change 9 < 17; decide) (by change 8 < 17; decide)
    (by change 14 < 17; decide) aV (refTop A) A.base l.length rfl rfl rfl (by simp [E,wordL,encL]) l Q hQ.stableM
    (fun _ h => h.2) le_rfl B (fun Z hz => (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (le_trans hPort hz)))
  rw [List.take_of_length_le (by simp)] at h
  exact h
  simp only [encL,List.length_map,List.length_cons,List.length_nil,nz,encFor,l,Nat.add_assoc,Nat.reduceAdd]
  omega

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
