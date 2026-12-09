import Mathlib.Tactic.ClearExcept
import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidateWork
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section
variable (x : Data)

namespace Limits
theorem core (ns : x.N=x.D+65536*(c*x.F))
    (dnm : x.D=x.L.base+x.L.z₀+x.L.z₁+x.L.E+x.L.e+dim x.Cf x.L.level+x.w₀)
    (sf : x.S≤x.F)
    (vf : x.V≤x.F)
    (dd : x.L.d*x.L.d+1≤x.S)
    (ss : x.L.s*x.L.s+1≤x.S)
    (nw : x.L.W=x.L.w+x.L.b+(x.rc+x.rc)+4)
    (basic : x.F≤c*x.F)
    (zz : x.zlen≤337*(c*x.F))
    (wv : x.L.W+x.L.V+1=x.V) :
    x.rc+(x.L.w+x.L.b+(x.rc+x.rc)+4)+(x.L.E+x.rc)+x.L.d*x.L.d*4+ (x.L.s*x.L.s+x.L.s*x.L.s)+x.L.b+(x.L.base+x.zlen)≤x.N := by
  omega

theorem dec (ns : x.N=x.D+65536*(c*x.F))
    (md : x.m≤x.L.d)
    (ds : x.L.d≤x.S)
    (sf : x.S≤x.F)
    (basic : x.F≤c*x.F)
    (f1 : 1≤x.F) :
    (x.m+1).size+coeff decode_twin ≤ x.B := by
  apply Nat.add_le_add (Nat.size_le_size (Nat.le_trans ?_ (Nat.le_add_right x.N 64))) (show coeff decode_twin≤c by clear * - x;unfold c;omega)
  omega

theorem pow (ns : x.N=x.D+65536*(c*x.F))
    (md : x.m≤x.L.d)
    (powLe : 2^x.m≤x.L.d)
    (ds : x.L.d≤x.S)
    (sf : x.S≤x.F)
    (basic : x.F≤c*x.F)
    (f1 : 1≤x.F) :
    2^x.m+x.m+2≤x.N := by
  omega

theorem exp (ns : x.N=x.D+65536*(c*x.F))
    (dnm : x.D=x.L.base+x.L.z₀+x.L.z₁+x.L.E+x.L.e+dim x.Cf x.L.level+x.w₀)
    (bE : bndE x.L.d x.rc (x.L.E+x.rc)=4*((x.rc+1)*(x.L.d*x.L.d))+24*(x.L.d*x.L.d)+16*x.L.d+4*x.rc+x.L.E+16)
    (cap : (x.rc+1)*(x.L.d*x.L.d)≤x.S)
    (dd : x.L.d*x.L.d+1≤x.S)
    (ds : x.L.d≤x.S)
    (nle : x.rc≤x.S)
    (sf : x.S≤x.F)
    (basic : x.F≤c*x.F)
    (f1 : 1≤x.F) :
    bndE x.L.d x.rc (x.L.E+x.rc)≤x.N := by
  omega

theorem src (ns : x.N=x.D+65536*(c*x.F))
    (dnm : x.D=x.L.base+x.L.z₀+x.L.z₁+x.L.E+x.L.e+dim x.Cf x.L.level+x.w₀)
    (cellEq : x.cell=4*(x.L.d*x.L.d))
    (dd : x.L.d*x.L.d+1≤x.S)
    (wv : x.L.W+x.L.V+1=x.V)
    (vf : x.V≤x.F)
    (sf : x.S≤x.F)
    (basic : x.F≤c*x.F)
    (f1 : 1≤x.F) :
    (x.cell+x.w₀+x.L.W+1).size+coeff resizeTab_twin≤x.B := by
  apply Nat.add_le_add (Nat.size_le_size (Nat.le_trans ?_ (Nat.le_add_right x.N 64))) (show coeff resizeTab_twin≤c by clear * - x;unfold c;omega)
  omega

theorem circ (ns : x.N=x.D+65536*(c*x.F))
    (dnm : x.D=x.L.base+x.L.z₀+x.L.z₁+x.L.E+x.L.e+dim x.Cf x.L.level+x.w₀)
    (z : x.zW≤337*(c*x.F)) :
    (x.L.base+x.zW).size+coeff compLets_twin≤x.B := by
  apply Nat.add_le_add (Nat.size_le_size (Nat.le_trans ?_ (Nat.le_add_right x.N 64))) (show coeff compLets_twin≤c by clear * - x;unfold c;omega)
  omega

theorem slot (ns : x.N=x.D+65536*(c*x.F))
    (cap : (x.rc+1)*(x.L.d*x.L.d)≤x.S)
    (dd : x.L.d*x.L.d+1≤x.S)
    (ds : x.L.d≤x.S)
    (nle : x.rc≤x.S)
    (sf : x.S≤x.F)
    (basic : x.F≤c*x.F)
    (cc : (x.rc+1)*(x.L.d*x.L.d*4)=4*((x.rc+1)*(x.L.d*x.L.d)))
    (d2 : 2*x.L.d*x.L.d=2*(x.L.d*x.L.d))
    (dimsum : dim x.Cf x.L.level+x.L.s=x.L.d) :
    (x.rc+1)*(x.L.d*x.L.d*4)+2*x.L.d*x.L.d+2*x.L.d+ 2*(dim x.Cf x.L.level+x.L.s)+x.rc+2≤x.N := by
  rw [cc,d2,dimsum]
  omega

theorem words (ns : x.N=x.D+65536*(c*x.F))
    (dnm : x.D=x.L.base+x.L.z₀+x.L.z₁+x.L.E+x.L.e+dim x.Cf x.L.level+x.w₀)
    (f : x.fW≤337*(c*x.F)) :
    (x.L.base+x.fW).size+coeff compLetsOut_twin≤x.B := by
  apply Nat.add_le_add (Nat.size_le_size (Nat.le_trans ?_ (Nat.le_add_right x.N 64))) (show coeff compLetsOut_twin≤c by clear * - x;unfold c;omega)
  omega

theorem shift (ns : x.N=x.D+65536*(c*x.F))
    (rad : x.L.b≤x.L.W)
    (wv : x.L.W+x.L.V+1=x.V)
    (vf : x.V≤x.F)
    (basic : x.F≤c*x.F)
    (f1 : 1≤x.F) :
    x.L.W+(x.L.b-x.L.e)+2≤x.N := by
  omega

theorem rho (ns : x.N=x.D+65536*(c*x.F))
    (rad : x.L.b≤x.L.W)
    (wv : x.L.W+x.L.V+1=x.V)
    (vf : x.V≤x.F)
    (basic : x.F≤c*x.F)
    (f1 : 1≤x.F) :
    (x.L.b+x.L.W+1).size+coeff rhoBits_twin≤x.B := by
  apply Nat.add_le_add (Nat.size_le_size (Nat.le_trans ?_ (Nat.le_add_right x.N 64))) (show coeff rhoBits_twin≤c by clear * - x;unfold c;omega)
  omega

theorem patch (ns : x.N=x.D+65536*(c*x.F))
    (rad : x.L.b≤x.L.W)
    (wv : x.L.W+x.L.V+1=x.V)
    (vf : x.V≤x.F)
    (basic : x.F≤c*x.F)
    (f1 : 1≤x.F) :
    (x.L.W+x.L.b+1).size+coeff patch_twin≤x.B := by
  apply Nat.add_le_add (Nat.size_le_size (Nat.le_trans ?_ (Nat.le_add_right x.N 64))) (show coeff patch_twin≤c by clear * - x;unfold c;omega)
  omega

theorem gauss (ns : x.N=x.D+65536*(c*x.F))
    (dnm : x.D=x.L.base+x.L.z₀+x.L.z₁+x.L.E+x.L.e+dim x.Cf x.L.level+x.w₀)
    (wv : x.L.W+x.L.V+1=x.V)
    (vf : x.V≤x.F)
    (sl : x.L.s≤x.S)
    (sf : x.S≤x.F)
    (basic : x.F≤c*x.F)
    (zz : x.zlen≤337*(c*x.F))
    (gterm : 6*(x.L.s*x.L.s+1)*(x.L.V+1)≤6*x.F) :
    x.gf+coeff gauss_twin≤x.B := by
  apply Nat.add_le_add (Nat.size_le_size (Nat.le_trans ?_ (Nat.le_add_right x.N 64))) (show coeff gauss_twin≤c by clear * - x;unfold c;omega)
  omega

theorem gateport (ns : x.N=x.D+65536*(c*x.F))
    (dnm : x.D=x.L.base+x.L.z₀+x.L.z₁+x.L.E+x.L.e+dim x.Cf x.L.level+x.w₀)
    (wv : x.L.W+x.L.V+1=x.V)
    (vf : x.V≤x.F)
    (sl : x.L.s≤x.S)
    (sf : x.S≤x.F)
    (basic : x.F≤c*x.F)
    (zz : x.zlen≤337*(c*x.F))
    (gterm : 6*(x.L.s*x.L.s+1)*(x.L.V+1)≤6*x.F) :
    x.gf+coeff gport_twin≤x.B := by
  apply Nat.add_le_add (Nat.size_le_size (Nat.le_trans ?_ (Nat.le_add_right x.N 64))) (show coeff gport_twin≤c by clear * - x;unfold c;omega)
  omega

theorem frontW (sq : cFinal*x.F=4194304*(c*c*x.F))
    (prefixCost : x.wr≤10000*(c*x.F))
    (rho : x.rW≤3*(c*x.F))
    (patch : x.paW≤340*(c*c*x.F))
    (ga : x.gaW≤c*x.F)
    (f1 : 1≤x.F)
    (cq : c*x.F≤c*c*x.F)
    (basic : x.F≤c*x.F) :
    x.wr+(8*x.rW+(x.paW+x.gaW)+10)≤cFinal*x.F := by
  omega

theorem portW (sq : cFinal*x.F=4194304*(c*c*x.F))
    (prefixCost : x.wr≤10000*(c*x.F))
    (gp : x.gpW≤c*x.F)
    (cq : c*x.F≤c*c*x.F) :
    x.wr+x.gpW≤cFinal*x.F := by
  omega

theorem bits (ns : x.N=x.D+65536*(c*x.F))
    (sq : cFinal*x.F=4194304*(c*c*x.F))
    (cq : c*x.F≤c*c*x.F)
    (f1 : 1≤x.F)
    (basic : x.F≤c*x.F)
    (fitCoeff : c≤cFinal) :
    x.B≤(x.D+cFinal*x.F).size+cFinal := by
  apply Nat.add_le_add (Nat.size_le_size ?_) fitCoeff
  omega

end Limits
end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
