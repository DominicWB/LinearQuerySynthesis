import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhasePrefix
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aa.RBTwin

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC
open WiredPhase
abbrev dBits (A : Layout) := cbits A.W (rootRe A.e A.K - 2^A.e)
noncomputable def bitsTime (A : Layout) (C : ℕ) := (21*A.K+20) + 7*(tabL (A.P+1) A.K).length +
   C*(A.K+1)*(A.e+A.W+1)^3 + 7*(encL (roots A)).length + (22*A.W+6) + 7*(encL (dBits A)).length +
   wWB A.W A.L A.s A.K + 7*(encL (bitsFor A)).length + 40

set_option maxHeartbeats 1250000 in
theorem bits_stage : ∃ (Tr : LProg) (C : ℕ), ∀ (A : Layout) (ws : List ℕ) (aW aX aE aG B : ℕ),
    (2*(A.P+1)).size ≤ B → (A.e+A.K+A.W+2).size+C ≤ B → 2 ≤ B → (nWB A.W A.L A.s A.K A.P).size ≤ B →
    ∀ {body : LProg} {out : List ℤ} {Wb : ℕ},
    (∀ aT aR aD aB : ℕ, IsTwin body 37
      (fun ys m => ys = patchArgs A ws aW aX aE aG aT aR aD aB ∧ patchHeap A ws aW aX aE aG aT aR aD aB m)
      (fun _ _ => out) (fun _ => Wb) (fun _ => B)) →
    IsTwin (bitProgram Tr body) 25 (fun ys m => ys = primitiveArgs A ws aW aX aE aG ∧ primitiveHeap A ws aW aX aE aG m)
      (fun _ _ => out) (fun _ => bitsTime A C + Wb) (fun _ => B) := by
  obtain ⟨Tr,C,hr⟩ := rootBits_twin_pf
  refine ⟨Tr,C,fun A ws aW aX aE aG B hTab hRoot hSub hBits body out Wb hb => ?_⟩
  have hK : A.K < A.W := by unfold Layout.W; omega
  have he : A.e < A.W := by unfold Layout.W; omega
  have hW : 2 ≤ A.W := by unfold Layout.W; omega
  have hH : HP (primitiveHeap A ws aW aX aE aG) :=
    (((hp_heapAt _ _).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)
  unfold bitProgram copyCall
  apply wmono (hB := le_rfl)
  apply matW (k := 25) (L := primitiveArgs A ws aW aX aE aG) hH rfl (Nat.le_refl _)
    (callW (args := [.var 10,.var 0]) (tab_pt (A.P+1) A.K (by omega) hmono_true)
      rfl (by simp [Atom.WS]) (by simp [Atom.lmax]) hTab rfl (fun _ _ => trivial) le_rfl)
  intro aT
  apply matW (k := 28) (hH.and (hp_heapAt _ _)) rfl (Nat.le_refl _)
    (callW (args := [.var 14,.var 0,.var 16]) (preTrue (hr A.e A.K A.W)) rfl
      (by simp [Atom.WS]) (by simp [Atom.lmax]) hRoot rfl (fun _ _ => trivial) le_rfl)
  intro aR
  have hsub := sub_pt (Q := fun m => HeapAt m aR (encL (roots A))) (hmono_heapAt _ _)
    (b := A.e) (aR := aR) (rootRe A.e A.K) he (l := encL (cbits A.W (rootIm A.e A.K))) (fun m h => by
       simpa [roots,encL] using h)
  apply matW (k := 31) ((hH.and (hp_heapAt _ _)).and (hp_heapAt _ _)) rfl (Nat.le_refl _)
    (callW (args := [.var 16,.var 14,.var 30]) hsub rfl (by simp [Atom.WS]) (by simp [Atom.lmax])
       hSub rfl (fun _ h => h.2) le_rfl)
  intro aD
  let Q := fun m : IBC.LP.Mem => (HeapAt m aT (tabL (A.P+1) A.K) ∧ HeapAt m aR (encL (roots A))) ∧ HeapAt m aD (encL (dBits A))
  have hm : HMono Q := hmono_and (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)) (hmono_heapAt _ _)
  have hbit := wb_pt hm A.W A.L A.s A.K A.P A.e aT A.K aR aD (A.P+1) (rootRe A.e A.K) (rootIm A.e A.K)
    hK he hW (by omega) (by omega) (fun _ h => h.1.1) (fun _ h => h.1.2) (fun _ h => h.2)
  apply matW (k := 34) (((hH.and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)) rfl (Nat.le_refl _)
    (callW (args := [.var 16,.var 1,.var 2,.var 0,.var 3,.var 14,.var 27,.var 0,.var 30,.var 33]) hbit
       rfl (by simp [Atom.WS]) (by simp [Atom.lmax]) hBits rfl (fun _ h => ⟨⟨h.1.1.2,h.1.2⟩,h.2⟩) le_rfl)
  intro aB
  exact preEq (hb aT aR aD aB) (by simp [patchArgs,List.append_assoc]; rfl) (fun _ h => h)
  simp only [bitsTime,tabL,roots,dBits,bitsFor,expressions]
  omega
end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
