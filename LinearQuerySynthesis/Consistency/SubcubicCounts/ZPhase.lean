import LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddress

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.ZPhase` (`Layout`, `Good`, `W`, `ps`, `primitive`, `raw`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.ZPhase
open SLC Exec Refined PhaseC WiredPhaseGrid WiredProduct ComplexWireChain ComplexFeedbackInput
open OracleRecords WiredPhaseAddressIndex
set_option synthInstance.maxSize 8192

structure Layout where
  K : ℕ
  L : ℕ
  s : ℕ
  P : ℕ
  e : ℕ
  base : ℕ
  z₀ : ℕ
  pin : ℕ → ℕ → ℕ

namespace Layout
variable (A : Layout)

/-- The precision conditions of `phaseQ_entry_bd` and `rootOK`. -/
abbrev Good : Prop := 9 ≤ A.e ∧ (4:ℝ)^A.K*(30*(1/2:ℝ)^A.e) ≤ 1/8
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

theorem range_val (pars : A.Good) (z : Grid (2^A.K) A.L) :
    StageWidths.Fits A.e 1 (A.array z).get ∧
    ∀ i j a, InRange A.W (WiredRowsInput.lane (ComplexWire.encode A.e (A.array z).get) i j a) := by
  have fit : StageWidths.Fits A.e 1 (A.array z).get := fun i j =>
    (phaseQ_entry_bd pars.1 pars.2 A.P z i j).mono dvd_rfl (by norm_num)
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

theorem circuit (pars : A.Good) (z : Grid (2^A.K) A.L) (mem : Mem) (hz : mem A.z₀=0) (hb : A.z₀<A.base)
    (hp : ∀ i<A.L+1, ∀ u<A.K, A.pin i u < A.base ∧
      mem (A.pin i u) = ((data z i / 2^u % 2 : ℕ):ZMod 2)) :
    let post := run mem A.base A.gates
    WF A.base A.gates ∧ A.gates.length≤A.cap ∧ StageWidths.Fits A.e 1 (A.array z).get ∧
      ∀ i j a, let n := WiredRowsInput.lane (ComplexWire.encode A.e (A.array z).get) i j a
               Holds post (A.refs i j a) A.W n ∧ Below (A.base+A.gates.length) (A.refs i j a) ∧ InRange A.W n := by
  have ⟨len,below,ein⟩ := pack_spec z A.pin mem (show A.K≤A.W by unfold W;omega)
    (show 0<A.W by unfold W;omega) hz hb hp
  have hzv (u : ℕ) (_ : u<A.L+1) : 0≤grid z u ∧ grid z u < 2^A.K :=
    ⟨Int.natCast_nonneg _,by unfold grid;exact_mod_cast lt_mod z u⟩
  obtain ⟨wf,bnd,H⟩ := ph_circuit (s:=A.s) (rootOK pars.1 pars.2) (rootQ_num A.e A.K)
    (by omega) hzv (cf_lt A.K A.L A.s A.P) A.width_ok
  have wf' : WF A.ps.length A.primitive := len ▸ wf
  obtain ⟨fit,rng⟩ := A.range_val pars z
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

namespace Layout
variable (A : Layout)

def numbered (ws : List ℕ) : Layout := {A with pin := WiredPhase.Layout.numberPin A.K A.L ws}

theorem from_number (pars : A.Good) (ws : List ℕ) (B : ℕ) (z : Grid (2^A.K) A.L) (mem : Mem)
    (hz : mem A.z₀=0) (hb : A.z₀<A.base) (wide : A.K*(A.L+1)≤B)
    (read : Holds mem ws B (number z:ℤ)) (bounded : Below A.base ws) :
    let F := A.numbered ws
    WF A.base F.gates ∧ F.gates.length≤A.cap ∧
      ArrayAtPins F.W (A.base+F.gates.length) F.e 1 (F.array z) F.refs (run mem A.base F.gates) := by
  let F := A.numbered ws
  let G := number z
  have gin : G<2^B := by
    exact (number_lt z).trans_le (Nat.pow_le_pow_right (by decide) wide)
  have bits (q : ℕ) (hq : q<A.L+1) (u : ℕ) (hu : u<A.K) :
      F.pin q u < F.base ∧ mem (F.pin q u) = ((data z q / 2^u % 2 : ℕ):ZMod 2) := by
    have off : offset A.K A.L q≤A.K*A.L := by
      unfold offset
      exact Nat.mul_le_mul_left _ (by split <;> omega)
    have ix : offset A.K A.L q+u<B := by rw [Nat.mul_succ] at wide;omega
    change ws.getD (offset A.K A.L q+u) 0 < A.base ∧ _
    refine ⟨bounded _ ?_,?_⟩
    · rw [List.getD_eq_getElem _ _ (read.1.symm ▸ ix)]; exact List.getElem_mem ..
    · change mem (ws.getD _ 0) = _
      rw [word_digit read _ ix,enum_digit z G rfl q hq u hu]
      have mod : (G:ℤ)%2^B=(G:ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast gin)
      simp only [digit,mod,Int.toNat_natCast,G]
  obtain ⟨wf,size,fit,holds⟩ := F.circuit pars z mem hz hb bits
  refine ⟨wf,size,⟨by unfold W;omega,fit,?_⟩⟩
  intro i j a
  fin_cases a
  · exact holds i j 0
  · exact holds i j 1

end Layout

structure Source (C : Config) where
  i : ℕ
  base : ℕ
  z₀ : ℕ
  U : ℕ
  reg : List ℕ
  e : ℕ

namespace Source
variable {C : Config} (S : Source C)
abbrev B (_S : Source C) := C.K*(C.L+1)
abbrev m := divisor C S.i
abbrev d := max (max S.U S.B) S.m.size + 1
def qG := WiredPhaseQuot.gates S.base S.d S.m S.reg
def qr := WiredPhaseQuot.refs S.base S.d S.m S.B S.reg
def phase : Layout := ⟨C.K,C.L,C.drop (S.i+1),C.prime,S.e,
  S.base+S.qG.length,S.z₀,WiredPhase.Layout.numberPin C.K C.L S.qr⟩
def full := S.qG++S.phase.gates
def cap := SignedDivision.width S.d+(2+42*(SignedDivision.width S.d)^2)+1+S.phase.cap

theorem from_register [NeZero C.Q] (pars : S.phase.Good) (v : ℕ) (valid : v/card C S.i < count C S.i)
    (mem : Mem) (hz : mem S.z₀=0) (hb : S.z₀<S.base) (hU : 0<S.U)
    (holds : Holds mem S.reg S.U (v:ℤ)) (bd : Below S.base S.reg) (hr : InRange S.U (v:ℤ)) :
    let z := point C S.i v valid
    let post := run mem S.base S.full
    WF S.base S.full ∧ S.full.length≤S.cap ∧
      ArrayAtPins S.phase.W (S.base+S.full.length) S.phase.e 1
        (phaseQ (s:=C.drop (S.i+1)) S.phase.e C.K C.prime z) S.phase.refs post := by
  have hv : v≤2^S.d := by
    have h : v < 2^(S.U-1) := by exact_mod_cast hr.2
    apply h.le.trans (Nat.pow_le_pow_right (by decide) _)
    unfold d;omega
  have hd : 0<S.d := by unfold d;omega
  have hm : S.m≤2^S.d := by
    apply (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) _)
    unfold d;omega
  have hb' : S.B≤SignedDivision.width S.d := by unfold SignedDivision.width d; omega
  obtain ⟨wf,sz,HQ,BQ⟩ := WiredPhaseQuot.spec (B:=S.B) mem S.reg hU hv hr holds bd hd
    (positive C S.i) hm hb'
  let z := point C S.i v valid
  have read : Holds (run mem S.base S.qG) S.qr S.B (number z:ℤ) := by
    rw [show number z = _ from point_number C S.i v valid];exact HQ
  have hh := S.phase.from_number pars S.qr S.B z (run mem S.base S.qG) ((run_lt _ _ _ hb).trans hz)
    (show S.z₀<S.base+S.qG.length by omega) (by rfl) read BQ
  have wf' : WF (S.base+S.qG.length) S.phase.gates := hh.1
  have size : S.phase.gates.length≤S.phase.cap := hh.2.1
  have AW : ArrayAtPins S.phase.W ((S.base+S.qG.length)+S.phase.gates.length)
      S.phase.e 1 (S.phase.array z) S.phase.refs (run (run mem S.base S.qG) (S.base+S.qG.length) S.phase.gates) := hh.2.2
  refine ⟨WF_append wf wf',?_,?_⟩
  · rw [full,List.length_append];exact Nat.add_le_add sz size
  · rw [full,List.length_append,←Nat.add_assoc,run_append]
    exact AW
end Source

end LinearQuerySynthesis.RandomSubcubic.ZPhase
