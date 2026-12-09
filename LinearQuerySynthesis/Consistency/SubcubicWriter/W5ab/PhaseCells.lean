import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhasePair

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC WiredPhase HornerTwin
def first15 : List Atom := [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.var 10,.var 11,.var 12,.var 13,.var 14]
def zeroWord : LProg := .loop (.var 0) (.out (.var 13))
def zeroPair : LProg := .seq zeroWord zeroWord
def refCell (T : LProg) : LProg := .bind .eq (.var 14) (.var 15) (.ite (.var 16) (T.call 15 17 first15) zeroPair)
def refArray (T : LProg) : LProg := .loop (.var 12) (.loop (.var 12) (refCell T))
abbrev zeros (A : Layout) := encL (List.replicate A.W A.z₀) ++ encL (List.replicate A.W A.z₀)
abbrev cellVal (A : Layout) (ws : List ℕ) (i j : Fin A.s) :=
  (List.finRange 2).flatMap fun a => encL ((A.numbered ws).refs i j a)
abbrev cellWork (A : Layout) (C i j : ℕ) := 2 + (if i=j then pairTime A C else 8*A.W+4)
abbrev arrayTime (A : Layout) (C : ℕ) := 2 + A.s*(5 + A.s*(8*A.W+8)+pairTime A C)

theorem flat_replicate (n : ℕ) (z : ℤ) : (List.range n).flatMap (fun _ => [z]) = List.replicate n z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.flatMap_append,ih]; simp [List.replicate_add]

theorem zero_pt (A : Layout) (aE aS : ℕ) (l : List ℤ) (B : ℕ) :
    PT zeroWord (refArgs A aE aS ++ l) (wordHeap A aE aS)
      (encL (List.replicate A.W A.z₀)) (2+4*A.W) B := by
  let L := refArgs A aE aS ++ l
  have hm := (hmono_and (hmono_heapAt aE (encFor A)) (hmono_heapAt aS (encL (List.range (pinCount A+2))))).stableM
  have hbody (u : ℕ) (hu : u < A.W) : PT (.out (.var 13)) (L++[(u : ℤ)]) (wordHeap A aE aS) [(A.z₀ : ℤ)] 2 B := by
    apply pt_mono (pt_eq (pt_out (L := L++[(u : ℤ)]) (Q := wordHeap A aE aS) (.var 13) (by simp [L,Atom.WS])) (by rfl)) le_rfl
    simp [Atom.lmax]
  have count : ((Atom.var 0).ev L).toNat = A.W := Int.toNat_natCast _
  have z := pt_loop (L := L) (.var 0) (by simp [L,Atom.WS]) rfl count hm (body := .out (.var 13))
    (by simp [L,LProg.WS,Atom.WS]) (fun _ => [(A.z₀ : ℤ)]) (fun _ => 2) B hbody
  exact pt_mono (pt_eq z (by rw [flat_replicate]; simp [encL])) (by simp [Nat.mul_comm]) le_rfl

theorem cell_values (A : Layout) (ws : List ℕ) (i j : Fin A.s) :
    cellVal A ws i j = if i=j then pairOut A ws i else zeros A := by
  have e : List.finRange 2 = [0,1] := rfl
  unfold cellVal
  rw [e]
  by_cases h : i=j
  · subst j
    simp [pairOut]
  · have off (a : Fin 2) : (A.numbered ws).refs i j a = List.replicate A.W A.z₀ := by
      unfold Layout.refs
      split
      · rename_i he; exact False.elim (h he)
      · rfl
    rw [ite_eq_right h]
    simp [off,zeros]

def PairSpec (T : LProg) (C : ℕ) := ∀ (A : Layout) (ws : List ℕ) (i : Fin A.s) (aE aS B : ℕ), RefFits A C B →
    IsTwin T 15 (fun ys m => ys = refArgs A aE aS ++ [(i.val : ℤ)] ∧ wordHeap A aE aS m)
      (fun _ _ => pairOut A ws i) (fun _ => pairTime A C) (fun _ => B)

theorem pair_ws {T : LProg} {C : ℕ} (hp : PairSpec T C) : T.WS 15 := by
  let A : Layout := ⟨0,0,1,0,0,0,0,fun _ _ => 0⟩
  let B := (pinCount A+2+rawTime A C).size+C+(A.base+refTop A).size+(bias A + A.s*stride A+2).size
  exact (hp A [] ⟨0,by decide⟩ 0 0 B ⟨by unfold B;omega,by unfold B;omega,by unfold B;omega⟩).ws

theorem cell_ws {T : LProg} {C : ℕ} (hp : PairSpec T C) : (refCell T).WS 16 := by
  have w : (T.call 15 17 first15).WS 17 := ws_call (k := 15) (d := 17) (args := first15) rfl (by simp [first15,Atom.WS]) T 0 (pair_ws hp)
  exact ⟨by simp [Atom.WS],by simp [Atom.WS],by simp [Atom.WS],w,by simp [zeroPair,zeroWord,LProg.WS,Atom.WS]⟩

set_option maxHeartbeats 800000 in
theorem cell_pt {T : LProg} {C : ℕ} (hp : PairSpec T C) (A : Layout) (ws : List ℕ) (i j : Fin A.s)
    (aE aS B : ℕ) (fit : RefFits A C B) :
    PT (refCell T) (refArgs A aE aS ++ [(i.val : ℤ)] ++ [(j.val : ℤ)]) (wordHeap A aE aS)
      (cellVal A ws i j) (cellWork A C i j) B := by
  have w : (T.call 15 17 first15).WS 17 := ws_call (k := 15) (d := 17) (args := first15) rfl (by simp [first15,Atom.WS]) T 0 (pair_ws hp)
  rw [cell_values]
  unfold refCell cellWork
  by_cases eq : i=j
  · subst j; simp only [ite_true]
    apply wmono (hB := le_rfl)
    apply bindE (WB:=1+pairTime A C) (x:=1) (by simp [Atom.WS,refArgs]) (by simp [Atom.WS,refArgs])
      (by simp [Atom.ev,Op.app,refArgs]) (natB (x:=1) (by omega) fit.reg)
    change PT (.ite (.var 16) (T.call 15 17 first15) zeroPair) (refArgs A aE aS ++ [(i.val : ℤ)] ++ [(i.val : ℤ)] ++ [1]) (wordHeap A aE aS) (pairOut A ws i) (1+(pairTime A C)) B
    apply pt_iteT (L := refArgs A aE aS ++ [(i.val : ℤ)] ++ [(i.val : ℤ)] ++ [1]) (Q := wordHeap A aE aS) (.var 16) (by simp [Atom.WS,refArgs]) (by simp [Atom.ev,refArgs])
    · exact callW (args := first15) (hp A ws i aE aS B fit) rfl (by simp [first15,Atom.WS]) (by simp [first15,Atom.lmax])
        le_rfl (by simp [argVals,Atom.ev,first15,refArgs]) (fun _ h => h) le_rfl
    · simp [zeroPair,zeroWord,LProg.WS,Atom.WS,refArgs]
    · omega
  · have ne : i.val ≠ j.val := fun e => eq (Fin.ext e)
    simp only [ite_eq_right eq,ite_eq_right ne]
    apply wmono (hB := le_rfl)
    apply bindE (WB:=1+((2+4*A.W)+(2+4*A.W))) (x:=0) (by simp [Atom.WS,refArgs]) (by simp [Atom.WS,refArgs])
      (by simp [Atom.ev,Op.app,refArgs,ne]) (natB (x:=0) (by omega) fit.reg)
    change PT (.ite (.var 16) (T.call 15 17 first15) zeroPair) (refArgs A aE aS ++ [(i.val : ℤ)] ++ [(j.val : ℤ)] ++ [0]) (wordHeap A aE aS) (zeros A) (1+((2+4*A.W)+(2+4*A.W))) B
    apply pt_iteF (L := refArgs A aE aS ++ [(i.val : ℤ)] ++ [(j.val : ℤ)] ++ [0]) (Q := wordHeap A aE aS) (.var 16) (by simp [Atom.WS,refArgs]) (by simp [Atom.ev,refArgs])
    · apply seqE ((hp_heapAt _ _).and (hp_heapAt _ _))
      · exact zero_pt A aE aS [(i.val : ℤ),(j.val : ℤ),0] B
      · exact zero_pt A aE aS [(i.val : ℤ),(j.val : ℤ),0] B
    · exact w
    · omega
end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
