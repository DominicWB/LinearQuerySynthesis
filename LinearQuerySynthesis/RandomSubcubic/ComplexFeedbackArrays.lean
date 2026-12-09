import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackInput

/-! One fixed gate list from the two ordinary arrays to the reader's actual
rounded child. No independently prepared block, conjugate, intermediate
power, or common-grid data is assumed. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackArrays
open ComplexWire ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackFull ComplexFeedbackChild ComplexFeedbackInput WiredProduct SLC Exec Matrix OracleRecords
set_option maxHeartbeats 1400000

structure Layout (C : Config) where
  bank : Bank C
  i : ℕ
  kernel : Kernel
  ea : ℕ
  ez : ℕ
  base : ℕ
  z : ℕ
  o : ℕ
  ap : ArrayPins (dim C (i+1))
  zp : ArrayPins (C.drop (i+1))

namespace Layout
variable {C : Config} (L : Layout C)
abbrev d := dim C L.i
abbrev s := C.drop (L.i+1)
abbrev D := dim C (L.i+1)
def e := max L.ea L.ez
def m := stepIters (C.tolerance L.i+1)
def b := stepBits L.d L.s (C.tolerance L.i+1)
def aPins := aligned L.ea L.e L.kernel.W L.z L.ap
def zPins := aligned L.ez L.e L.kernel.W L.z L.zp
def aGs := WiredRowsGaussian.gates L.D L.kernel.W L.base L.z L.o L.aPins
def aPort := WiredRowsGaussian.port L.D L.kernel.W L.base L.z L.o L.aPins
def offA := L.base+L.aGs.length
def zGs := WiredRowsGaussian.gates L.s L.kernel.W L.offA L.z L.o L.zPins
def zPort := WiredRowsGaussian.port L.s L.kernel.W L.offA L.z L.o L.zPins
def offZ := L.offA+L.zGs.length

def rr (i : Split C L.i) : Fin L.D := finSumFinEquiv (L.bank.perm L.i i)
def cc (i : Split C L.i) : Fin L.D := finSumFinEquiv i

def ports : Ports L.d L.s :=
  ⟨gather L.aPort (L.rr ∘ Sum.inl) (L.cc ∘ Sum.inl), gather L.aPort (L.rr ∘ Sum.inl) (L.cc ∘ Sum.inr),
   gather L.aPort (L.rr ∘ Sum.inr) (L.cc ∘ Sum.inl), gather L.aPort (L.rr ∘ Sum.inr) (L.cc ∘ Sum.inr),L.zPort⟩

abbrev Z (pt : Grid (2^C.K) C.L) : QArr L.s L.s :=
  phaseQ (phaseBits L.s C.K (C.tolerance L.i+1)) C.K C.prime pt

theorem make {wa wz va vz : ℕ} (A : ArrayAt C (L.i+1)) (pt : Grid (2^C.K) C.L) (x : Mem)
    (a : ArrayAtPins wa L.base L.ea va A L.ap x) (q : ArrayAtPins wz L.base L.ez vz (L.Z pt) L.zp x)
    (hx : L.e+max va vz+2 ≤ L.kernel.W)
    (hz : L.z<L.base) (ho : L.o<L.base) (v0 : x L.z=0) (v1 : x L.o=1) :
    let y := run (run x L.base L.aGs) L.offA L.zGs
    WF L.base L.aGs ∧ WF L.offA L.zGs ∧ L.aGs.length=L.D*L.D*(6*L.kernel.W) ∧
    L.zGs.length=L.s*L.s*(6*L.kernel.W) ∧
    SourceOK L.kernel.W L.offZ L.e (max va vz) y (source L.bank L.i A pt) L.ports := by
  have aa := aligned_spec a (Nat.le_max_left ..) (by omega : L.e+va+2≤L.kernel.W) hz v0
  have zz := aligned_spec q (Nat.le_max_right ..) (by omega : L.e+vz+2≤L.kernel.W) hz v0
  let y := run x L.base L.aGs
  obtain ⟨wfa,la,bda,rda⟩ := realify aa L.kernel.W L.z L.o hz ho v0 v1
  have zl : L.z < L.offA := hz.trans_le (Nat.le_add_right ..)
  have ol : L.o < L.offA := ho.trans_le (Nat.le_add_right ..)
  obtain ⟨wfz,lz,bdz,rdz⟩ := realify (zz.persist L.aGs) L.kernel.W L.z L.o zl ol
    ((run_lt x L.base L.aGs hz).trans v0) ((run_lt x L.base L.aGs ho).trans v1)
  have bc : Bounded L.kernel.W L.offA L.aPort := bda
  have bc' : Bounded L.kernel.W L.offZ L.aPort := fun i j t ht => (bc i j t ht).trans_le (Nat.le_add_right ..)
  have ra : Reads L.kernel.W y L.aPort (block (encode L.e A.get)) := rda
  have ra' : Reads L.kernel.W (run y L.offA L.zGs) L.aPort (block (encode L.e A.get)) :=
    fun i j t ht => (run_lt _ _ _ (bc i j t ht)).trans (ra i j t ht)
  have af := aa.fits.weaken (le_refl _) (Nat.le_max_left va vz)
  refine ⟨wfa,wfz,la,lz,?_⟩
  constructor
  · exact gather_spec A af bc' ra' (L.rr ∘ Sum.inl) (L.cc ∘ Sum.inl)
  · exact gather_spec A af bc' ra' (L.rr ∘ Sum.inl) (L.cc ∘ Sum.inr)
  · exact gather_spec A af bc' ra' (L.rr ∘ Sum.inr) (L.cc ∘ Sum.inl)
  · exact gather_spec A af bc' ra' (L.rr ∘ Sum.inr) (L.cc ∘ Sum.inr)
  · exact ⟨zz.fits.weaken (le_refl _) (Nat.le_max_right ..),bdz,rdz⟩

def tail (H : side L.d L.s+side L.d L.s ≤ L.kernel.k^L.kernel.h) :=
  ComplexFeedbackFull.plan L.kernel L.offZ L.z L.o L.e L.m L.ports H

def gates (H : side L.d L.s+side L.d L.s ≤ L.kernel.k^L.kernel.h) :=
  L.aGs ++ (L.zGs ++ (L.tail H).gs)

def output (H : side L.d L.s+side L.d L.s ≤ L.kernel.k^L.kernel.h) (V : ℕ) (sg : Bool) (i j : Fin L.d) :=
  outWord L.kernel L.offZ L.z L.o L.e L.m L.b V L.ports H sg i j

theorem child_spec {wa wz va vz c : ℕ} (A : ArrayAt C (L.i+1)) (pt : Grid (2^C.K) C.L) (x : Mem)
    (a : ArrayAtPins wa L.base L.ea va A L.ap x) (q : ArrayAtPins wz L.base L.ez vz (L.Z pt) L.zp x)
    (ct : Certified L.kernel) (H : side L.d L.s+side L.d L.s ≤ L.kernel.k^L.kernel.h)
    (hs : side L.d L.s ≤ 2^c) (hw : guard L.e (max va vz) c L.m ≤ L.kernel.w)
    (hz : L.z<L.base) (ho : L.o<L.base) (v0 : x L.z=0) (v1 : x L.o=1) (V : ℕ) :
    WF L.base (L.gates H) ∧
      (L.gates H).length=(L.D*L.D+L.s*L.s)*(6*L.kernel.W)+(L.m+2)*L.kernel.cost ∧
      ∀ sg i j, Holds (run x L.base (L.gates H)) (L.output H V sg i j) V
        (DyadicM10b.word L.b (sideVal sg ((child L.bank L.i A pt).get i j))) ∧
        Below (L.base+(L.gates H).length) (L.output H V sg i j) := by
  have hsize : (L.e+L.e)+((max va vz+max va vz+c)+c) ≤ L.kernel.w :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos L.m)).trans hw
  have hW : L.e+max va vz+2 ≤ L.kernel.W := by
    unfold Kernel.W ComplexWire.width SignedDivision.width ExactProduct.divideBits BooleanLower.bitWidth
    omega
  obtain ⟨wf₁,wf₂,l₁,l₂,src⟩ := L.make A pt x a q hW hz ho v0 v1
  let endX := run (run x L.base L.aGs) L.offA L.zGs
  have bp : L.base≤L.offZ := (Nat.le_add_right L.base L.aGs.length).trans (Nat.le_add_right ..)
  have low (j : ℕ) (hj : j<L.base) : endX j=x j :=
    (run_lt _ _ _ (hj.trans_le (Nat.le_add_right ..))).trans (run_lt _ _ _ hj)
  obtain ⟨wf₃,l₃,vals⟩ := from_selected L.bank L.i A pt L.kernel ct V L.ports endX H hs hw src
    (hz.trans_le bp) (ho.trans_le bp) ((low L.z hz).trans v0) ((low L.o ho).trans v1)
  have len : (L.tail H).gs.length=(L.m+2)*L.kernel.cost := l₃
  have ee : L.base+(L.gates H).length=L.offZ+(L.tail H).gs.length := by
    simp only [gates,List.length_append,offZ,offA,Nat.add_assoc]
  have runEq : run x L.base (L.gates H)=run endX L.offZ (L.tail H).gs := by
    simp only [gates,run_append,offZ,offA,endX]
  refine ⟨WF_append wf₁ (WF_append wf₂ wf₃),?_,?_⟩
  · simp only [gates,List.length_append,l₁,l₂,len,Nat.add_mul,Nat.add_assoc]
  · rw [runEq,ee]
    exact vals

end Layout
end LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackArrays
