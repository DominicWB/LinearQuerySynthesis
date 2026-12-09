import LinearQuerySynthesis.RandomSubcubic.WiredPhasePins
import LinearQuerySynthesis.Refined.StageProg
import LinearQuerySynthesis.Exec.ChildCost

/-! From the actual K-bit address coordinates of any equal-register grid
point to a full Cartesian dyadic representation of its addressed phase matrix.
The construction invokes the existing scalar powering circuit once for all
diagonal entries. Off-diagonal entries all read the same constant zero. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredPhase
open SLC Exec Refined PhaseC WiredPhaseGrid WiredProduct
set_option maxHeartbeats 1200000

structure Layout where
  K : ℕ
  L : ℕ
  s : ℕ
  P : ℕ
  t : ℕ
  base : ℕ
  z₀ : ℕ
  pin : ℕ → ℕ → ℕ

namespace Layout
variable (A : Layout)

abbrev e := phaseBits A.s A.K A.t
abbrev W := (A.L+2).size+2*A.K+3*A.e+10
def ps := pack A.K A.L A.W A.z₀ A.pin
def primitive := phCirc (A.L+1) A.s A.K A.e (cf A.K A.L A.s A.P)
  (rootRe A.e A.K) (rootIm A.e A.K) A.W
def raw (i : Fin A.s) (a : Fin 2) := phOut (A.L+1) A.s A.K A.e (cf A.K A.L A.s A.P)
  (rootRe A.e A.K) (rootIm A.e A.K) A.W (xI (A.L+1) A.s A.K i A.K a)
def gates := link A.base A.ps A.primitive
def refs (i j : Fin A.s) (a : Fin 2) : List ℕ :=
  if i=j then (A.raw i a).map (port A.base (A.ps.length+A.primitive.length)) else List.replicate A.W A.z₀
def cap := (A.L+1)*A.W + (2+32*A.W^2*(38*A.s*((A.L+1)+A.K+1)))+1
def array (z : Grid (2^A.K) A.L) := phaseQ (s:=A.s) A.e A.K A.P z

theorem width_ok : Tph (A.L+1) A.K A.e < 2^(A.W-1) := by
  let q := 2*A.K+3*A.e+8
  have exp : A.W-1=(A.L+2).size+q+1 := by unfold W q;omega
  rw [exp,pow_succ,pow_add,Tph]
  have h : ((A.L+1:ℕ):ℤ)+1 < 2^(A.L+2).size := by
    exact_mod_cast Nat.lt_size_self (A.L+2)
  have h' := mul_lt_mul_of_pos_right h (by positivity : (0:ℤ)<2^q)
  change (((A.L+1:ℕ):ℤ)+1)*2^q < (2:ℤ)^(A.L+2).size*2^q*2
  linarith [show 0 ≤ (2:ℤ)^(A.L+2).size*2^q by positivity]

theorem range_val (z : Grid (2^A.K) A.L) :
    StageWidths.Fits A.e 1 (A.array z).get ∧
    ∀ i j a, InRange A.W (WiredRowsInput.lane (ComplexWire.encode A.e (A.array z).get) i j a) := by
  have pars := step_params 0 A.s A.K A.t
  have fit : StageWidths.Fits A.e 1 (A.array z).get := fun i j =>
    (phaseQ_entry_bd pars.1 pars.2.1 A.P z i j).mono dvd_rfl (by norm_num)
  refine ⟨fit,?_⟩
  intro i j a
  have bound := ComplexWire.encode_bound fit i j
  have small : 2^(A.e+1)<2^(A.W-1) := Nat.pow_lt_pow_right (by decide) (by unfold W;omega)
  have into {u : ℤ} (h : u.natAbs ≤ 2^(A.e+1)) : InRange A.W u := by
    apply WExp.inRange_of_abs _ small
    rw [←Int.natCast_natAbs]
    exact_mod_cast h
  fin_cases a
  · exact into bound.1
  · exact into bound.2

theorem circuit (z : Grid (2^A.K) A.L) (mem : Mem) (hz : mem A.z₀=0) (hb : A.z₀<A.base)
    (hp : ∀ i<A.L+1, ∀ u<A.K, A.pin i u < A.base ∧
      mem (A.pin i u) = ((data z i / 2^u % 2 : ℕ):ZMod 2)) :
    let post := run mem A.base A.gates
    WF A.base A.gates ∧ A.gates.length≤A.cap ∧ StageWidths.Fits A.e 1 (A.array z).get ∧
      ∀ i j a, let n := WiredRowsInput.lane (ComplexWire.encode A.e (A.array z).get) i j a
               Holds post (A.refs i j a) A.W n ∧ Below (A.base+A.gates.length) (A.refs i j a) ∧ InRange A.W n := by
  have ⟨len,below,ein⟩ := pack_spec z A.pin mem (show A.K≤A.W by unfold W;omega)
    (show 0<A.W by unfold W;omega) hz hb hp
  have pars := step_params 0 A.s A.K A.t
  have hzv (u : ℕ) (_ : u<A.L+1) : 0≤grid z u ∧ grid z u < 2^A.K :=
    ⟨Int.natCast_nonneg _,by unfold grid;exact_mod_cast lt_mod z u⟩
  obtain ⟨wf,bnd,H⟩ := ph_circuit (s:=A.s) (rootOK pars.1 pars.2.1) (rootQ_num A.e A.K)
    (by omega) hzv (cf_lt A.K A.L A.s A.P) A.width_ok
  have wf' : WF A.ps.length A.primitive := len ▸ wf
  obtain ⟨fit,rng⟩ := A.range_val z
  have count : A.gates.length≤A.cap := by
    unfold gates cap
    rw [WiredProduct.length,show A.ps.length=(A.L+1)*A.W from len]
    exact Nat.add_le_add_right (Nat.add_le_add_left (bnd.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ Refined.StageC.phProg_size) _)) _) _
  refine ⟨link_wf _ _ _ below wf',count,fit,?_⟩
  intro i j a
  refine ⟨?_,?_,rng i j a⟩
  · by_cases h : i=j
    · subst j
      rw [refs,ite_eq_left rfl]
      have ev := H i i.isLt
      have eq : (cV (A.L+1) A.K (cf A.K A.L A.s A.P) (grid z) i).toNat =
          (pairing (freqVec (M:=2^A.K) (L:=A.L) A.P i) z).val := by
        rw [cV,WiredPhaseGrid.dot A.P i z,Int.toNat_natCast]
      rw [eq] at ev
      have re : Holds (run (input mem A.ps) A.ps.length A.primitive) (A.raw i a) A.W
          (WiredRowsInput.lane (ComplexWire.encode A.e (A.array z).get) i i a) := by
        rw [show input mem A.ps=inBits A.W (A.L+1) (grid z) from ein, show A.ps.length=(A.L+1)*A.W from len]
        fin_cases a
        · change Holds _ (A.raw i 0) _ (DyadicM10b.word A.e ((A.array z).get i i).re)
          rw [array,phaseQ,QArr.get_ofMat_apply,Matrix.diagonal_apply_eq]
          exact ev.1
        · change Holds _ (A.raw i 1) _ (DyadicM10b.word A.e ((A.array z).get i i).im)
          rw [array,phaseQ,QArr.get_ofMat_apply,Matrix.diagonal_apply_eq]
          exact ev.2
      exact (linked_word mem A.ps A.primitive _ below wf' re).1
    · have hz' : run mem A.base A.gates A.z₀=0 := (run_lt _ _ _ hb).trans hz
      rw [refs,ite_eq_right h]
      have hh := numW_replicate (run mem A.base A.gates) A.z₀ A.W
      simp only [hz',ZMod.val_zero,Nat.add_zero,Nat.zero_mul] at hh
      fin_cases a <;> refine ⟨List.length_replicate,?_⟩ <;>
        simp [hh,array,phaseQ,ComplexWire.encode,WiredRowsInput.lane,Matrix.diagonal_apply_ne _ h,DyadicM10b.word]
  · unfold refs
    split
    · intro x hx; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
      unfold gates; rw [WiredProduct.length]
      have := port_lt A.base (A.ps.length+A.primitive.length) v
      omega
    · intro x hx;rw [(List.mem_replicate.mp hx).2];omega

end Layout
end LinearQuerySynthesis.RandomSubcubic.WiredPhase
