import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseRefData
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseArray
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Basic

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC WiredPhase HornerTwin
def arraySlots : List Atom := [.var 16,.var 9,.var 26,.var 17,.var 25,.var 20,.var 18,.var 37,.var 5,.var 27,.var 34,.var 29,.var 2,.var 6]

def sourceP (Ta T : LProg) : LProg :=
  (.bind .add (.var 17) (.lit 1)
    (.bind .add (.var 17) (.lit 2)
    (.bind .add (.var 17) (.var 24)
    (.bind .add (.var 0) (.lit 1)
    (.bind .mul (.lit 2) (.var 28)
    (.bind .mul (.var 2) (.var 0)
    (.bind .add (.var 9) (.var 2)
    (.bind .add (.var 31) (.var 30)
    (.bind .mul (.lit 2) (.var 0)
    (.bind .add (.var 32) (.var 33)
    (copyCall 35 Ta 3 [.lit 0,.lit 1,.var 26] (T.call 14 38 arraySlots))))))))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem finish_ref_stage : ∃ (Ts : LProg) (Cr Ca : ℕ), ∀ (A : Layout) (ws : List ℕ) (aW aX aE aG B : ℕ),
    RefFits A Cr B → (refNumbers A).size ≤ B → (pinCount A+2).size+Ca ≤ B → 2 ≤ B →
    IsTwin Ts 25 (fun ys m => ys = primitiveArgs A ws aW aX aE aG ∧ primitiveHeap A ws aW aX aE aG m)
      (fun _ _ => encAP (fun i j a => (A.numbered ws).refs i j a))
      (fun _ => sourceTime A Ca+arrayTime A Cr) (fun _ => B) := by
  obtain ⟨Ta,Ca,ha⟩ := GateTwin.affine_twin
  obtain ⟨T,Cr,hr⟩ := array_twin
  refine ⟨sourceP Ta T,Cr,Ca,fun A ws aW aX aE aG B fr hn hw hTwo => ?_⟩
  have ha' := preTrue (ha 0 1 (pinCount A+2))
  have ids (l : List ℕ) : l.map (fun i => i) = l := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,ih]
  simp only [Nat.zero_add,Nat.one_mul,ids] at ha'
  apply wmono (hB:=le_rfl)
  unfold sourceP copyCall
  have hp : HP (primitiveHeap A ws aW aX aE aG) :=
    (((hp_heapAt _ _).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)
  apply bindE (x:=(((pinCount A+1 : ℕ)) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by  phase_eval) (natB (by unfold refNumbers bias stride; omega) hn)
  apply bindE (x:=(((pinCount A+2 : ℕ)) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by  phase_eval) (natB (by unfold refNumbers bias stride; omega) hn)
  apply bindE (x:=(((refTop A : ℕ)) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by unfold refTop; phase_eval) (natB (by unfold refNumbers bias stride; omega) hn)
  apply bindE (x:=(((A.K+1 : ℕ)) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by  phase_eval) (natB (by unfold refNumbers bias stride; omega) hn)
  apply bindE (x:=(((stride A : ℕ)) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by unfold stride; phase_eval) (natB (by unfold refNumbers bias stride; omega) hn)
  apply bindE (x:=(((A.s*A.K : ℕ)) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by  phase_eval) (natB (by unfold refNumbers bias stride; omega) hn)
  apply bindE (x:=(((nz A+A.s : ℕ)) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by  phase_eval) (natB (by unfold refNumbers bias stride; omega) hn)
  apply bindE (x:=(((nz A+A.s+A.s*A.K : ℕ)) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by  phase_eval) (natB (by unfold refNumbers bias stride; omega) hn)
  apply bindE (x:=(((2*A.K : ℕ)) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by  phase_eval) (natB (by unfold refNumbers bias stride; omega) hn)
  apply bindE (x:=(((bias A : ℕ)) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by unfold bias; phase_eval) (natB (by unfold refNumbers bias stride; omega) hn)
  apply matW (k:=35) (L:=primitiveArgs A ws aW aX aE aG ++ [(((pinCount A+1 : ℕ)) : ℤ)] ++ [(((pinCount A+2 : ℕ)) : ℤ)] ++ [(((refTop A : ℕ)) : ℤ)] ++ [(((A.K+1 : ℕ)) : ℤ)] ++ [(((stride A : ℕ)) : ℤ)] ++ [(((A.s*A.K : ℕ)) : ℤ)] ++ [(((nz A+A.s : ℕ)) : ℤ)] ++ [(((nz A+A.s+A.s*A.K : ℕ)) : ℤ)] ++ [(((2*A.K : ℕ)) : ℤ)] ++ [(((bias A : ℕ)) : ℤ)]) hp rfl (show (encL (List.range (pinCount A+2))).length ≤ pinCount A+2 by simp [encL])
    (callW (args:=[.lit 0,.lit 1,.var 26]) ha' rfl (by simp [Atom.WS]) (by simp [Atom.lmax]; exact (by omega))
      hw (by rfl) (fun _ _ => trivial) le_rfl)
  intro aS
  exact callW (args:=arraySlots) (hr A ws aE aS B fr) rfl (by simp [arraySlots,Atom.WS]) (by simp [arraySlots,Atom.lmax])
    le_rfl (by unfold arraySlots refArgs; phase_eval) (fun _ h => ⟨h.1.1.2,h.2⟩) le_rfl
  unfold sourceTime; omega

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
