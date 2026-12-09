import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseEndpoints
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.FComb
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Mux
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.PatchL

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC
open WiredPhase WiredPhaseGrid WiredProduct

def finishP (Tp Tl : LProg) : LProg :=
  matP 11 (shiftP (Tp.call 4 11 [.var 7,.var 8,.var 9,.var 10]) 11 1)
    (matP 14 (shiftP (pinsP.call 6 14 [.var 0,.var 1,.var 3,.var 4,.var 5,.var 6]) 14 1)
      (Tl.call 5 17 [.var 2,.var 16,.var 14,.var 13,.var 8]))

abbrev finishArgs (A : Layout) (ws : List ℕ) (aW aG aB : ℕ) : List ℤ :=
  [(A.K : ℤ),(A.L : ℤ),(A.base : ℤ),(A.W : ℤ),(A.z₀ : ℤ),(aW : ℤ),(ws.length : ℤ),
   (aG : ℤ),((zeroPrim A).length : ℤ),(aB : ℤ),((wbits A.W (expressions A)).length : ℤ)]

abbrev finishHeap (A : Layout) (ws : List ℕ) (aW aG aB : ℕ) (m : IBC.LP.Mem) :=
  HeapAt m aW (encL ws) ∧ HeapAt m aG (encGtL (zeroPrim A)) ∧ HeapAt m aB (encL (wbits A.W (expressions A)))

abbrev pinTime (A : Layout) : ℕ :=
  1 + (2 + ∑ _q ∈ Finset.range (A.L+1), ((2 + ∑ _u ∈ Finset.range A.W, (pinWB + 2)) + 2))

abbrev phasePins (A : Layout) (ws : List ℕ) := pack A.K A.L A.W A.z₀ (Layout.numberPin A.K A.L ws)

theorem finish_twin :
    ∃ Tp Tl Cp Cl, ∀ (A : Layout) (ws : List ℕ) (aW aG aB B : ℕ),
    Cp ≤ B → (nPin A.K A.L A.W 0).size ≤ B →
    (A.base + ((A.L+1)*A.W + (zeroPrim A).length)).size + Cl ≤ B →
    IsTwin (finishP Tp Tl) 11 (fun xs m => xs = finishArgs A ws aW aG aB ∧ finishHeap A ws aW aG aB m)
      (fun _ _ => encGtL (A.numbered ws).gates)
      (fun _ => Cp * ((zeroPrim A).length + 1) + 7 * (encGtL (patched A)).length +
        (pinTime A + 7 * (encL (phasePins A ws)).length +
           Cl * ((phasePins A ws).length + (patched A).length + 1) + 10) + 10)
      (fun _ => B) := by
  obtain ⟨Tp,Cp,hp⟩ := patchL_twin_pf
  obtain ⟨Tl,Cl,hl⟩ := GateTwin.link_twin
  refine ⟨Tp,Tl,Cp,Cl,fun A ws aW aG aB B hb1 hb2 hb3 => ?_⟩
  have hH : FrE.HP (finishHeap A ws aW aG aB) :=
    (FrE.hp_heapAt _ _).and ((FrE.hp_heapAt _ _).and (FrE.hp_heapAt _ _))
  rw [numbered_gates_patch]
  unfold finishP
  apply FrE.matW (k := 11) (L := finishArgs A ws aW aG aB) hH rfl (Nat.le_refl _)
    (FrE.callW (args := [.var 7,.var 8,.var 9,.var 10]) (hp (zeroPrim A) (wbits A.W (expressions A)) aG aB) rfl
       (by simp [Atom.WS]) (by simp [Atom.lmax]) hb1 rfl (fun _ h => h.2) le_rfl)
  intro aF
  apply FrE.matW (k := 14) (hH.and (FrE.hp_heapAt _ _)) rfl (Nat.le_refl _)
    (FrE.callW (args := [.var 0,.var 1,.var 3,.var 4,.var 5,.var 6]) (pins_pt0 (hmono_heapAt aW (encL ws)) A.K A.L A.W A.z₀ aW ws (fun _ h => h)) rfl
       (by simp [Atom.WS]) (by simp [Atom.lmax]) hb2 rfl (fun _ h => h.1.1) le_rfl)
  intro aP
  apply FrE.callW (args := [.var 2,.var 16,.var 14,.var 13,.var 8]) (hl A.base ((A.L+1)*A.W+(zeroPrim A).length) (phasePins A ws) (patched A) aP aF (patched_reads A))
    rfl (by simp [Atom.WS]) (by simp [Atom.lmax]) hb3 _ (fun _ h => ⟨h.2,h.1.2⟩) le_rfl
  simp [argVals,Atom.ev,finishArgs,encL,patched_length]

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
