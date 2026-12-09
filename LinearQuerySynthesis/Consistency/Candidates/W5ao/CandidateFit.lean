import Mathlib.Tactic.ClearExcept
import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidateNumbers
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section
variable (x : Data)

theorem envelope : Envelope x := by
  obtain ⟨s1,v1,f1,sf,vf,_,dd,ss,ds,sl,rg,gd,ee,ce⟩ := bounds x.L x.ok
  change 1≤x.S at s1
  change 1≤x.V at v1
  change 1≤x.F at f1
  change x.S≤x.F at sf
  change x.V≤x.F at vf
  change x.L.d*x.L.d+1≤x.S at dd
  change x.L.s*x.L.s+1≤x.S at ss
  change x.L.d≤x.S at ds
  change x.L.s≤x.S at sl
  change x.rc≤x.g at rg
  change x.cell+x.es.length+x.U.length+1≤337*x.S at ce
  obtain ⟨_,c1,cq,prefixCost,ga,gp,rho,patch,z,f,zz⟩ := estimates x
  have basic := Nat.le_mul_of_pos_left x.F c1
  have dimsum : dim x.Cf x.L.level+x.L.s=x.L.d := rfl
  have dnm : x.D=x.L.base+x.L.z₀+x.L.z₁+x.L.E+x.L.e+dim x.Cf x.L.level+x.w₀ := rfl
  have ns := Limits.nEq x
  have sq := Limits.sqEq x
  have nle : x.rc≤x.S := rg.trans (le_trans (Nat.le_add_right _ 1)
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos (x.L.d*x.L.d))).trans gd))
  have wv : x.L.W+x.L.V+1=x.V := rfl
  have nw := width x.L
  have cellEq : x.cell=4*(x.L.d*x.L.d) := by unfold cell cells WiredRows.cells;ring
  have md := (Nat.lt_two_pow_self (n:=x.m)).le.trans x.ok.pow
  have cap : (x.rc+1)*(x.L.d*x.L.d)≤x.S := (Nat.mul_le_mul (Nat.succ_le_succ rg) (Nat.le_add_right _ 1)).trans gd
  have cc := Limits.capEq x
  have bE := Limits.bndEq x
  have rad : x.L.b ≤ x.L.W := by clear * - nw;omega
  have gterm := Limits.wordCount x ss v1
  have fitCoeff := Limits.enoughCoeff c1
  have powLe := x.ok.pow
  have d2 := Limits.d2Eq x
  exact ⟨Limits.core x ns dnm sf vf dd ss nw basic zz wv,
    Limits.dec x ns md ds sf basic f1,
    Limits.pow x ns md powLe ds sf basic f1,
    Limits.exp x ns dnm bE cap dd ds nle sf basic f1,
    Limits.src x ns dnm cellEq dd wv vf sf basic f1,
    Limits.circ x ns dnm z,
    Limits.slot x ns cap dd ds nle sf basic cc d2 dimsum,
    Limits.words x ns dnm f,
    Limits.shift x ns rad wv vf basic f1,
    Limits.rho x ns rad wv vf basic f1,
    Limits.patch x ns rad wv vf basic f1,
    Limits.gauss x ns dnm wv vf sl sf basic zz gterm,
    Limits.gateport x ns dnm wv vf sl sf basic zz gterm,
    Limits.frontW x sq prefixCost rho patch ga f1 cq basic,
    Limits.portW x sq prefixCost gp cq,
    Limits.bits x ns sq cq f1 basic fitCoeff⟩
end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
