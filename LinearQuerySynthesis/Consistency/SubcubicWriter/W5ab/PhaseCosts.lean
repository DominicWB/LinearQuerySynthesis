import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhasePrefix
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseBudget
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.FPure

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC
open WiredPhase
theorem bit_length_budget (A : Layout) : (encL (bitsFor A)).length ≤ 1000 * phWork A := by
  let t := tabL (A.P+1) A.K
  let r := encL (roots A)
  let d := encL (cbits A.W (rootRe A.e A.K - 2^A.e))
  let m : IBC.LP.Mem := ⟨[],t++r++d⟩
  let Q := fun x : IBC.LP.Mem => (HeapAt x 0 t ∧ HeapAt x t.length r) ∧ HeapAt x (t++r).length d
  have hm : Q m := ⟨⟨FrW.heapAt_mid (A := []) (B := r++d) (by simp [m,List.append_assoc]),
      FrW.heapAt_mid (A := t) (B := d) rfl⟩,FrW.heapAt_mid (A := t++r) (B := []) (by simp [m])⟩
  have hQ : HMono Q := hmono_and (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)) (hmono_heapAt _ _)
  have h := wb_pt hQ A.W A.L A.s A.K A.P A.e 0 A.K t.length (t++r).length (A.P+1) (rootRe A.e A.K) (rootIm A.e A.K)
    (by unfold Layout.W; omega) (by unfold Layout.W; omega) (by unfold Layout.W; omega) (by omega) (by omega)
    (fun _ h => h.1.1) (fun _ h => h.1.2) (fun _ h => h.2)
  exact (PK.out_len_le h (m := m) rfl ⟨rfl,hm⟩).trans (wb_budget A)

theorem encoded_budget (A : Layout) :
    (nz A+(encFor A).length+1)*(A.W+1)^2 ≤ 205*phWork A := by
  have e := encPh_length_le (nz A) A.s A.K A.e
  change (encFor A).length ≤ _ at e
  have b := Nat.mul_le_mul_right ((A.W+1)^2) (show nz A+(encFor A).length+1 ≤ nz A+200*(A.s+1)*(nz A+A.K+1)+1 by omega)
  apply b.trans
  unfold phWork nz
  ring_nf
  omega

set_option maxHeartbeats 1700000 in
theorem data_bounds (A : Layout) :
    1 ≤ phWork A ∧ A.s+1 ≤ phWork A ∧ A.K+1 ≤ phWork A ∧ A.L+1 ≤ phWork A ∧ A.W+1 ≤ phWork A ∧
    pinCount A ≤ phWork A ∧ A.K*(A.L+1) ≤ phWork A ∧ (A.s+1)*(A.K+2) ≤ 2*phWork A ∧
    (A.L+1)*(A.s+A.K+1) ≤ 2*phWork A ∧ (A.K+1)*(A.e+A.W+1)^3 ≤ 8*phWork A := by
  let S := A.s+1
  let D := A.L+A.K+2
  let V := A.W+1
  have hS : 1 ≤ S := by unfold S; omega
  have hD : 1 ≤ D := by unfold D; omega
  have hV : 1 ≤ V := by unfold V; omega
  have hs2 : S ≤ S^2 := by simpa using (Nat.pow_le_pow_right hS (show 1 ≤ 2 by decide))
  have hv3 : V ≤ V^3 := by simpa using (Nat.pow_le_pow_right hV (show 1 ≤ 3 by decide))
  have hF : S*D*V ≤ phWork A := Nat.mul_le_mul (Nat.mul_le_mul_right D hs2) hv3
  have d : D ≤ S*D := Nat.le_mul_of_pos_left _ hS
  have v : V ≤ S*D*V := Nat.le_mul_of_pos_left _ (Nat.mul_pos hS hD)
  have sd : S*D ≤ S*D*V := Nat.le_mul_of_pos_right _ hV
  have sw : S ≤ S*D := Nat.le_mul_of_pos_right _ hD
  have dw : D*V ≤ S*D*V := Nat.mul_le_mul_right V d
  have l : A.L+1 ≤ D := by unfold D; omega
  have k : A.K+2 ≤ D := by unfold D; omega
  have hk : A.K ≤ V := by unfold V Layout.W; omega
  have he : A.e + A.W+1 ≤ 2*V := by unfold V Layout.W; omega
  have pc : pinCount A ≤ D*V := Nat.mul_le_mul l (by unfold V; omega)
  have kl : A.K*(A.L+1) ≤ D*V := by rw [Nat.mul_comm];exact Nat.mul_le_mul l hk
  have sk : S*(A.K+2) ≤ S*D := Nat.mul_le_mul_left _ k
  have ls : (A.L+1)*S ≤ S*D := by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ l
  have k3 : (A.K+1)*V^3 ≤ phWork A := Nat.mul_le_mul_right _ ((show A.K+1 ≤ D by omega).trans (d.trans (Nat.mul_le_mul_right D hs2)))
  have m := Nat.mul_le_mul_left (A.K+1) (Nat.pow_le_pow_left he 3)
  have m' : (A.K+1)*(2*V)^3 = 8*((A.K+1)*V^3) := by ring
  rw [m'] at m
  have lk : (A.L+1)*(A.s+A.K+1) = (A.L+1)*S + A.K*(A.L+1) := by unfold S; ring
  rw [lk]
  change 1 ≤ phWork A ∧ S ≤ phWork A ∧ A.K+1 ≤ phWork A ∧ A.L+1 ≤ phWork A ∧ V ≤ phWork A ∧
    pinCount A ≤ phWork A ∧ A.K*(A.L+1) ≤ phWork A ∧ S*(A.K+2) ≤ 2*phWork A ∧
    (A.L+1)*S + A.K*(A.L+1) ≤ 2*phWork A ∧ _ 
  omega

theorem pre_budget (A : Layout) : 100*(A.K+A.L+A.s+4) ≤ 500*phWork A := by
  obtain ⟨h1,hs,hk,hl,-⟩ := data_bounds A
  omega

theorem enc_work_budget (A : Layout) : wEnc (nz A) A.s A.K ≤ 1200*phWork A := by
  unfold wEnc nz phWork
  ring_nf
  omega

theorem pin_time_budget (A : Layout) : pinTime A ≤ 40*phWork A := by
  unfold pinTime pinWB phWork
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
  ring_nf
  omega

theorem phasePins_length (A : Layout) (ws : List ℕ) : (phasePins A ws).length = pinCount A := by
  simp only [phasePins,WiredPhaseGrid.pack,List.length_ofFn,pinCount,nz]

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
