import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhasePrimitive
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseBits
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseCosts

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC
open WiredPhase
abbrev gateC (Cc Cr Cp Cl : ℕ) := 1000000*(Cc+Cr+Cp+Cl+1)
abbrev fullNumber (A : Layout) (C : ℕ) := A.base + A.z₀ + A.P + A.t + C*phWork A
abbrev fullWidth (A : Layout) (C : ℕ) := (fullNumber A C).size+C
abbrev finishTime (A : Layout) (ws : List ℕ) (Cp Cl : ℕ) :=
  Cp*((zeroPrim A).length+1)+7*(encGtL (patched A)).length + (pinTime A + 7*(encL (phasePins A ws)).length +
    Cl*((phasePins A ws).length+(patched A).length+1)+10)+10

structure GateFits (A : Layout) (Cc Cr Cp Cl B : ℕ) : Prop where
  pre : (nPre A.K A.L A.s A.P A.t).size ≤ B
  vals : (nz A+(A.P+1)+pinCount A).size ≤ B
  circ : Cc ≤ B
  enc : (nEnc (nz A) A.s A.K A.e).size ≤ B
  prim : (zeroPrim A).length.size ≤ B
  tab : (2*(A.P+1)).size ≤ B
  root : (A.e+A.K+A.W+2).size+Cr ≤ B
  two : 2 ≤ B
  bits : (nWB A.W A.L A.s A.K A.P).size ≤ B
  patch : Cp ≤ B
  pins : (nPin A.K A.L A.W 0).size ≤ B
  link : (A.base+(pinCount A+(zeroPrim A).length)).size+Cl ≤ B

theorem fits_frozen (A : Layout) (Cc Cr Cp Cl : ℕ) :
    GateFits A Cc Cr Cp Cl (fullWidth A (gateC Cc Cr Cp Cl)) := by
  obtain ⟨f,hs,hk,hl,hw,hpc,hkl,hsk,hls,hr⟩ := data_bounds A
  have hg := zero_primitive_budget A
  have he : A.e ≤ A.W := by unfold Layout.W; omega
  let C := gateC Cc Cr Cp Cl
  have hb : C * phWork A = 1000000 * (Cc*phWork A+Cr*phWork A+Cp*phWork A+Cl*phWork A+phWork A) := by unfold C gateC; ring
  have bound {x k : ℕ} (h : x ≤ 16 * fullNumber A C) (hC : k+4 ≤ C) : x.size+k ≤ fullWidth A C := by
    have q := size_le_of_le_pow_mul (j := 4) (N := fullNumber A C) (y := x) (by simpa using h)
    unfold fullWidth; omega
  have plain {x : ℕ} (h : x ≤ 16 * fullNumber A C) : x.size ≤ fullWidth A C := bound (k := 0) h (by unfold C gateC; omega)
  change GateFits A Cc Cr Cp Cl (fullWidth A C)
  constructor
  · apply plain; unfold nPre fullNumber; omega
  · apply plain; unfold fullNumber nz; omega
  · unfold fullWidth C gateC; omega
  · apply plain; unfold nEnc fullNumber nz; rw [Nat.mul_assoc 4 (A.s+1)]; omega
  · apply plain; unfold fullNumber; omega
  · apply plain; unfold fullNumber; omega
  · apply bound; unfold fullNumber; omega
    unfold C gateC; omega
  · unfold fullWidth C gateC; omega
  · apply plain; unfold nWB fullNumber; rw [Nat.mul_assoc 4 (A.s+1)]; omega
  · unfold fullWidth C gateC; omega
  · apply plain; unfold nPin fullNumber; omega
  · apply bound; unfold fullNumber; omega
    unfold C gateC; omega

theorem total_time (A : Layout) (ws : List ℕ) (Cc Cr Cp Cl : ℕ) :
    100*(A.K+A.L+A.s+4) + (primitiveTime A Cc + (bitsTime A Cr + finishTime A ws Cp Cl)) + 50 ≤
      gateC Cc Cr Cp Cl * phWork A := by
  obtain ⟨f,hs,hk,hl,hw,hpc,hkl,hsk,hls,hr⟩ := data_bounds A
  have hg := zero_primitive_budget A
  have hb := bit_length_budget A
  have hp := pin_time_budget A
  have hwB := wb_budget A
  have enc := enc_work_budget A
  have pre := pre_budget A
  have c1 := Nat.mul_le_mul_left Cc (encoded_budget A)
  have c2 := Nat.mul_le_mul_left Cr hr
  have c3 := Nat.mul_le_mul_left Cp (show (zeroPrim A).length+1 ≤ 1203 * phWork A by omega)
  have c4 := Nat.mul_le_mul_left Cl (show (phasePins A ws).length + (patched A).length +1 ≤ 1204 * phWork A by rw [phasePins_length,patched_length]; omega)
  have hon := encPh_length_le (nz A) A.s A.K A.e
  have he : (encFor A).length ≤ 400*phWork A := by
    apply hon.trans
    unfold nz phWork; ring_nf; omega
  have hb' : (encL (roots A)).length = 2*A.W := by simp [roots,encL,cbits]; omega
  have hd : (encL (dBits A)).length = A.W := by simp [dBits,encL,cbits]
  have eq1 : Cc*(nz A+(encFor A).length+1)*(A.W+1)^2 =
      Cc*((nz A+(encFor A).length+1)*(A.W+1)^2) := by ring
  have eq2 : Cr*(A.K+1)*(A.e+A.W+1)^3 = Cr*((A.K+1)*(A.e+A.W+1)^3) := by ring
  have bnd : gateC Cc Cr Cp Cl * phWork A = 1000000*(Cc*phWork A+Cr*phWork A+Cp*phWork A+Cl*phWork A+phWork A) := by unfold gateC; ring
  simp only [Nat.mul_left_comm Cc 205,Nat.mul_left_comm Cr 8,Nat.mul_left_comm Cp 1203,Nat.mul_left_comm Cl 1204] at c1 c2 c3 c4
  unfold primitiveTime bitsTime finishTime
  rw [bnd,eq1,eq2,PK.encGtL_length,PK.encGtL_length,patched_length,tabL_length,hb',hd]
  simp only [encL,List.length_map,phasePins_length] at hb ⊢
  rw [phasePins_length,patched_length] at c4
  omega

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
