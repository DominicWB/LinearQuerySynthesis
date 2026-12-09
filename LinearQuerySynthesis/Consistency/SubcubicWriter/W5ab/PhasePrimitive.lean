import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhasePrefix
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Lets

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC
open WiredPhase
noncomputable def primitiveTime (A : Layout) (C : ℕ) := wEnc (nz A) A.s A.K + 7*(encFor A).length +
  C*(nz A+(encFor A).length+1)*(A.W+1)^2 + 7*(encGtL (zeroPrim A)).length + 21
theorem primitive_stage : ∃ (Tc : LProg) (C : ℕ), ∀ (A : Layout) (ws : List ℕ) (aW aX B : ℕ),
    C ≤ B → (nEnc (nz A) A.s A.K A.e).size ≤ B → (zeroPrim A).length.size ≤ B →
    ∀ {body : LProg} {out : List ℤ} {Wb : ℕ},
      (∀ aE aG : ℕ, IsTwin body 25 (fun ys m => ys = primitiveArgs A ws aW aX aE aG ∧ primitiveHeap A ws aW aX aE aG m)
        (fun _ _ => out) (fun _ => Wb) (fun _ => B)) →
    IsTwin (primitiveP Tc body) 18 (fun ys m => ys = wideArgs A ws aW aX ∧ wideHeap A ws aW aX m)
      (fun _ _ => out) (fun _ => primitiveTime A C + Wb) (fun _ => B) := by
  obtain ⟨Tc,C,hc⟩ := GateTwin.wcircLets_twin
  refine ⟨Tc,C,fun A ws aW aX B hC hE hN body out Wb hb => ?_⟩
  let E := (expressions A).map RowsTwin.zeroCst
  have enc : TwinLX.encLEs (E.map LX.LE.e) = encFor A := encLEs_zero _ _ _ _ _ _ _
  have hw : 1 ≤ A.W := by unfold Layout.W; omega
  have g (aE : ℕ) := hc A.W (nz A) E aE
  simp only [enc] at g
  unfold primitiveP copyCall
  apply wmono (hB := le_rfl)
  have hH : HP (wideHeap A ws aW aX) := (hp_heapAt _ _).and (hp_heapAt _ _)
  apply matW (k := 18) (L := wideArgs A ws aW aX) hH rfl (Nat.le_refl _)
    (callW (args := [.var 9,.var 2,.var 0,.var 14])
      (encP_pt (hmono_true.stableM) (nz A) A.s A.K A.e) rfl (by simp [Atom.WS]) (by simp [Atom.lmax])
      hE rfl (fun _ _ => trivial) le_rfl)
  intro aE
  apply matW (k := 21) (hH.and (hp_heapAt _ _)) rfl (Nat.le_refl _)
    (callW (args := [.var 16,.var 9,.var 20,.var 18]) (g aE) rfl
      (by simp [Atom.WS]) (by simp [Atom.lmax]) hC rfl
      (fun _ h => ⟨h.2,letsOK_zero _ _ _ _ _ _ _,hw⟩) le_rfl)
  intro aG
  apply bindE (x := ((zeroPrim A).length : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by change ((encGtL (zeroPrim A)).length : ℤ)/3 = _; rw [PK.encGtL_length]; push_cast; omega)
    (natB (Nat.le_refl _) hN)
  exact preEq (hb aE aG) (by simp [primitiveArgs,List.append_assoc]; rfl) (fun _ h => h)
  change wEnc (nz A) A.s A.K + 7*(encFor A).length + (C*(nz A+(encFor A).length+1)*(A.W+1)^2 + 7*(encGtL (zeroPrim A)).length + (1+Wb)+10)+10 ≤ _
  unfold primitiveTime
  omega
end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
