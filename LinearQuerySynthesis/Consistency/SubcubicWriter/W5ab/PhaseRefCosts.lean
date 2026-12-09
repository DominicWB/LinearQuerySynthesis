import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseRefData
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseAllowance

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC WiredPhase
theorem raw_factor (A : Layout) : (A.s+1)*(nz A+(encFor A).length+2)*(A.W+1)^3 ≤ 205*phWork A := by
  have en : (encFor A).length ≤ 200*(A.s+1)*(A.L+A.K+2) := by
    simpa only [encFor,nz,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using encPh_length_le (nz A) A.s A.K A.e
  have n : nz A+2 ≤ 5*(A.s+1)*(A.L+A.K+2) := by unfold nz;ring_nf;omega
  have le : nz A+(encFor A).length+2 ≤ 205*((A.s+1)*(A.L+A.K+2)) := by
    rw [Nat.mul_assoc 200] at en;rw [Nat.mul_assoc 5] at n;omega
  have step := Nat.mul_le_mul_right ((A.W+1)^3) (Nat.mul_le_mul_left (A.s+1) le)
  simpa only [phWork,pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using step

theorem refNumber_le (A : Layout) : refNumbers A ≤ 1300*phWork A := by
  obtain ⟨f,hs,hk,hl,hw,pc,kl,sk,ls,root⟩ := data_bounds A
  have z := zero_primitive_budget A
  have a : A.s*A.K ≤ (A.s+1)*(A.K+2) := Nat.mul_le_mul (by omega) (by omega)
  have b : A.s*(A.K+1) ≤ (A.s+1)*(A.K+2) := Nat.mul_le_mul (by omega) (by omega)
  have eq : A.s*stride A = 2*(A.s*(A.K+1)) := by unfold stride;ring
  unfold refNumbers
  rw [eq]
  unfold refTop bias stride nz
  omega

theorem ref_fits (A : Layout) (Cc Cr Ca : ℕ) :
    let C := gateC Cc Cr Ca 0
    let B := fullWidth A C
    GateFits A Cc Cr Ca 0 B ∧ RefFits A Cr B ∧ (refNumbers A).size ≤ B ∧ (pinCount A+2).size+Ca ≤ B := by
  dsimp only
  let C := gateC Cc Cr Ca 0
  have b : C*phWork A = 1000000*(Cc*phWork A+Cr*phWork A+Ca*phWork A+phWork A) := by unfold C gateC;ring
  obtain ⟨f,hs,hk,hl,hw,pc,kl,sk,ls,root⟩ := data_bounds A
  have hs' : 1 ≤ A.s+1 := by omega
  have le : (nz A+(encFor A).length+2)*(A.W+1)^3 ≤ 205*phWork A := by
    apply le_trans _ (raw_factor A)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hs')
  have r := Nat.mul_le_mul_left Cr le
  change Cr*((nz A+(encFor A).length+2)*(A.W+1)^3) ≤ Cr*(205*phWork A) at r
  rw [← Nat.mul_assoc Cr, Nat.mul_left_comm Cr 205] at r
  have rn := refNumber_le A
  have z := zero_primitive_budget A
  have wd {x d : ℕ} (hx : x ≤ fullNumber A C) (hd : d ≤ C) : x.size+d ≤ fullWidth A C := by
    exact Nat.add_le_add (Nat.size_le_size hx) hd
  change GateFits A Cc Cr Ca 0 (fullWidth A C) ∧ _
  refine ⟨fits_frozen A Cc Cr Ca 0,⟨?_,?_,?_⟩,?_,?_⟩
  · apply wd; unfold rawTime fullNumber;omega
    unfold C gateC;omega
  · apply wd (d:=0);unfold fullNumber refTop;omega
    omega
  · apply wd (d:=0);unfold fullNumber;unfold refNumbers at rn;omega
    omega
  · apply wd (d:=0);unfold fullNumber;omega
    omega
  · apply wd;unfold fullNumber;omega
    unfold C gateC;omega

set_option maxHeartbeats 2500000 in
theorem ref_time (A : Layout) (Cc Cr Ca : ℕ) :
    100*(A.K+A.L+A.s+4)+(primitiveTime A Cc+(sourceTime A Ca+arrayTime A Cr))+50 ≤ gateC Cc Cr Ca 0*phWork A := by
  obtain ⟨f,hs,hk,hl,hw,pc,kl,sk,ls,root⟩ := data_bounds A
  have hg := zero_primitive_budget A
  have pre := pre_budget A
  have enc := enc_work_budget A
  have c1 := Nat.mul_le_mul_left Cc (encoded_budget A)
  have c2 := Nat.mul_le_mul_left Cr (raw_factor A)
  have c3 := Nat.mul_le_mul_left Ca (show pinCount A+2+1 ≤ 4*phWork A by omega)
  have ew : (encFor A).length ≤ 400*phWork A := by
    apply (encPh_length_le (nz A) A.s A.K A.e).trans
    unfold nz phWork;ring_nf;omega
  have e1 : Cc*(nz A+(encFor A).length+1)*(A.W+1)^2 = Cc*((nz A+(encFor A).length+1)*(A.W+1)^2) := by ring
  have e2 : A.s*(2*rawTime A Cr) ≤ 2*(Cr*((A.s+1)*(nz A+(encFor A).length+2)*(A.W+1)^3)) := by
    unfold rawTime;ring_nf;omega
  have sq : A.s*(5+A.s*(8*A.W+8)+(2*(21*A.W+40)+3)) ≤ 200*phWork A := by unfold phWork;ring_nf;omega
  have eq : arrayTime A Cr = 2 + A.s*(5+A.s*(8*A.W+8)+(2*(21*A.W+40)+3)) + A.s*(2*rawTime A Cr) := by unfold arrayTime pairTime;ring
  have b : gateC Cc Cr Ca 0*phWork A = 1000000*(Cc*phWork A+Cr*phWork A+Ca*phWork A+phWork A) := by unfold gateC;ring
  rw [Nat.mul_left_comm Cc 205] at c1
  rw [Nat.mul_left_comm Cr 205] at c2
  rw [Nat.mul_left_comm Ca 4] at c3
  unfold primitiveTime sourceTime
  rw [eq,b,e1,PK.encGtL_length]
  omega
end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
