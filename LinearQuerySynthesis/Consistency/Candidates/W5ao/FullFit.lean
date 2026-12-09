import Mathlib.Tactic.ClearExcept
import LinearQuerySynthesis.Consistency.Candidates.W5ao.FullValue
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section
variable (x : Data)

theorem fullEnvelope (v : ℕ) : FullEnvelope x v := by
  obtain ⟨s1,v1,f1,sf,vf,_,dd,ss,ds,sl,rg,gd,ee,ce⟩ := bounds x.L x.ok
  change 1≤x.F at f1
  change x.S≤x.F at sf
  change x.V≤x.F at vf
  change x.L.d*x.L.d+1≤x.S at dd
  change x.rc≤x.g at rg
  change x.cell+x.es.length+x.U.length+1≤337*x.S at ce
  obtain ⟨_,c1,_,prefixW,_,_,_,_,_,_,_⟩ := estimates x
  have basic := Nat.le_mul_of_pos_left x.F c1
  have cap : (x.rc+1)*(x.L.d*x.L.d)≤x.S := (Nat.mul_le_mul (Nat.succ_le_succ rg)
    (Nat.le_add_right _ 1)).trans gd
  have rcS : x.rc≤x.S := rg.trans (le_trans (Nat.le_add_right _ 1) ((Nat.le_mul_of_pos_right _
    (show 1≤x.L.d*x.L.d+1 by omega)).trans gd))
  have wv : x.L.W+x.L.V+1=x.V := rfl
  have nw := width x.L
  have ns : x.N=x.D+65536*(c*x.F) := by unfold N;ring
  have dn : x.D=x.L.base+x.L.z₀+x.L.z₁+x.L.E+x.L.e+dim x.Cf x.L.level+x.w₀ := rfl
  have cellEq : x.cell=x.L.d*x.L.d*4 := by unfold cell cells WiredRows.cells;ring
  have cellMul : (x.rc+1)*x.cell=4*((x.rc+1)*(x.L.d*x.L.d)) := by rw [cellEq];ring
  have nf : x.nF=2*(x.L.d*x.L.d) := by unfold nF;ring
  have uf : x.fu.length=x.nF := by simp [fu,usF,nF]
  have we : x.Wo≤339*(c*x.F) := by
    change coeff compLetsOut_twin*(x.cell+x.es.length+x.fu.length+1)*(x.L.W+1)^3≤_
    calc _ ≤ c*(339*x.S)*x.V^3 := Nat.mul_le_mul
           (Nat.mul_le_mul (by clear * - x; unfold c;omega) (by clear * - nf uf ce dd;omega))
           (Nat.pow_le_pow_left (by clear * - wv;omega) 3)
         _ = _ := by change _ = 339*(c*(x.S*x.V^3));ring
  have d1 : 1≤x.L.d := Nat.one_le_two_pow.trans x.ok.pow
  have d21 : 1≤x.L.d*x.L.d := Nat.mul_pos d1 d1
  let Y := x.L.d*x.L.d*(v+1)
  have rsz : x.Wr v≤3*(c*Y) := by
    calc x.Wr v ≤ c*(3*(x.L.d*x.L.d))*(v+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul
                    (by clear * - x;unfold c;omega) (by clear * - nf d21;omega))
         _ = _ := by unfold Y;ring
  have big : 1048576*c≤cFinal := by
    calc _ ≤ 4194304*(c*c) := Nat.mul_le_mul (by decide) (Nat.le_mul_of_pos_right _ c1)
         _ = _ := by unfold cFinal;ring
  have bigF : 1048576*(c*x.F) ≤ cFinal*x.F := by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ big
  have bigY : 1048576*(c*Y) ≤ cFinal*Y := by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ big
  have finalSum : cFinal*x.Ff v = cFinal*x.F+cFinal*Y := by change cFinal*(x.F+Y)=_;ring
  have head : 8*(x.dW+x.pW+x.eW+x.sW)≤x.wr := by unfold wr;omega
  have wu : x.Wu≤12*x.F := by change 2+x.nF*5≤_;clear * - nf dd sf f1;omega
  have endC : c≤cFinal := (Nat.le_mul_of_pos_left _ (by decide : 0<1048576)).trans big
  constructor
  · change _≤x.N+v
    clear * - ns dn nf sf vf dd rcS basic wv nw cellMul cap f1
    omega
  · apply Nat.add_le_add (Nat.size_le_size ?_) (show coeff compLetsOut_twin≤c by clear * - x;unfold c;omega)
    change _ ≤ x.N+v+64
    clear * - ns dn we
    omega
  · apply Nat.add_le_add (Nat.size_le_size ?_) (show coeff resizeTab_twin≤c by clear * - x;unfold c;omega)
    change _ ≤ x.N+v+64
    clear * - ns nf dd sf vf wv basic f1
    omega
  · clear * - head prefixW wu we rsz bigF bigY f1 basic finalSum
    omega
  · exact Nat.add_le_add (Nat.size_le_size (show x.N+v+64≤x.D+v+cFinal*x.Ff v by
      clear * - ns bigF f1 basic finalSum;omega)) endC

end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
