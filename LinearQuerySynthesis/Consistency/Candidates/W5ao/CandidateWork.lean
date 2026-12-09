import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidateEnvelope
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section
variable (x : Data)

structure Estimates (x : Data) : Prop where
  one : 1≤x.F
  scalar : 1≤c
  cp : c*x.F ≤ c*c*x.F
  sum : x.wr ≤ 10000*(c*x.F)
  gate : x.gaW≤c*x.F
  port : x.gpW≤c*x.F
  rho : x.rW≤3*(c*x.F)
  patch : x.paW≤340*(c*c*x.F)
  z : x.zW≤337*(c*x.F)
  f : x.fW≤337*(c*x.F)
  Zlen : x.zlen≤337*(c*x.F)

theorem estimates : Estimates x := by
  obtain ⟨s1,v1,f1,sf,vf,bk,dd,ss,ds,sl,rg,_,ee,ce⟩ := bounds x.L x.ok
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
  have c1 : 1≤c := by unfold c; omega
  have v3 : x.V≤x.V^3 := by simpa using Nat.pow_le_pow_right v1 (by decide : 1≤3)
  have wv : x.L.W+1≤x.V := by unfold V bits; omega
  have vv : x.L.V+1≤x.V := by unfold V bits; omega
  have f (a b k : ℕ) (ha : a≤k*x.S) (hb : b≤x.V^3) : a*b≤k*x.F :=
    (Nat.mul_le_mul ha hb).trans_eq (Nat.mul_assoc _ _ _)
  have coeffBound (a k v : ℕ) (ha : a≤c) (hv : v≤k*x.F) : a*v≤k*(c*x.F) := by
    calc a*v ≤ c*(k*x.F) := Nat.mul_le_mul ha hv
      _ = k*(c*x.F) := by ring
  have dd4 : x.cell=4*(x.L.d*x.L.d) := by unfold cell cells WiredRows.cells; ring
  have uu : x.nc=2*(x.L.s*x.L.s) := by unfold nc cornerCount; ring
  have dW : x.dW ≤ c*x.F := by
    change coeff decode_twin*(x.g+1)*(x.K+1) ≤ _
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (by unfold c; omega) (bk.trans sf)
  have pW : x.pW≤40*x.F := by
    have m := Nat.lt_two_pow_self (n:=x.m)
    have := x.ok.pow
    change 20*(x.m+1)≤_
    omega
  have eW : x.eW≤330*x.F := ee.trans (Nat.mul_le_mul_left _ sf)
  have sW : x.sW≤5*(c*x.F) := by
    change coeff resizeTab_twin*(x.cell+1)*(x.L.W+1)≤_
    rw [Nat.mul_assoc]
    exact coeffBound _ _ _ (by unfold c;omega) (f _ _ _ (by omega) (wv.trans v3))
  have w2 : (x.L.W+1)^2≤x.V^3 := (Nat.pow_le_pow_left wv 2).trans (Nat.pow_le_pow_right v1 (by decide))
  have z : x.zW≤337*(c*x.F) := by
    unfold zW;rw [Nat.mul_assoc]
    exact coeffBound _ _ _ (by unfold c;omega) (f _ _ _ (by omega) w2)
  have ff : x.fW≤337*(c*x.F) := by
    unfold fW;rw [Nat.mul_assoc]
    exact coeffBound _ _ _ (by unfold c;omega) (f _ _ _ ce (Nat.pow_le_pow_left wv 3))
  have zz : x.zlen ≤ 337*(c*x.F) := (circuit_size x.L x.ok (spec compLets_twin)).trans z
  have us : x.uW≤27*x.F := by
    have e : x.uW = 7 + 10*x.L.s + 10*(x.L.s*x.L.s) := by unfold uW;ring
    omega
  have sh : x.shW≤40*x.F := by
    have lhs : x.nc*(4+x.L.W*15) ≤ 38*x.F := by
      have h0 := Nat.mul_le_mul (show x.nc≤2*x.S by omega) (show 4+x.L.W*15≤19*x.V^3 by omega)
      calc _ ≤ (2*x.S)*(19*x.V^3) := h0
        _ = _ := by change _=38*(x.S*x.V^3);ring
    change 2+x.nc*(4+x.L.W*15)≤_
    omega
  have ones := Nat.le_mul_of_pos_left x.F c1
  have cpos : c≤c*x.F := Nat.le_mul_of_pos_right _ f1
  have sq : c*x.F≤c*c*x.F := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right c c1)
  have gV : (x.L.s*x.L.s+1)*(x.L.V+1) ≤ x.F := Nat.mul_le_mul ss (vv.trans v3)
  have gg : x.gaW≤c*x.F := by unfold gaW;rw [Nat.mul_assoc]; exact Nat.mul_le_mul (by unfold c;omega) gV
  have gp : x.gpW≤c*x.F := by unfold gpW;rw [Nat.mul_assoc]; exact Nat.mul_le_mul (by unfold c;omega) gV
  have rw' : x.rW≤3*(c*x.F) := by
    have bw : x.L.b+1≤x.L.W+1 := by rw [width];omega
    have b2 := (Nat.pow_le_pow_left bw 2).trans w2
    have v2 : x.V^3≤x.F := Nat.le_mul_of_pos_left _ s1
    exact coeffBound _ _ _ (by unfold c;omega) (by omega)
  have pp : x.paW≤340*(c*c*x.F) := by
    have hZ : x.zlen+1≤340*(c*x.F) := by omega
    calc x.paW ≤ c*(340*(c*x.F)) := Nat.mul_le_mul (by unfold c;omega) hZ
      _ = _ := by ring
  refine ⟨f1,c1,sq,?_,gg,gp,rw',pp,z,ff,zz⟩
  change 8*(x.dW+x.pW+x.eW+x.sW+x.zW+x.uW+x.fW+x.shW)+200≤_
  omega

end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
