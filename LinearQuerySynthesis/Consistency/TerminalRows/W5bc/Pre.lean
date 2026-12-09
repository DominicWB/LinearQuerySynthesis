import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Tails
set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.LP.W5bc
open TN
namespace Inp
variable {I : Inp}

private theorem prefixGet0 (I : Inp) (l : List ℤ) : (I.e85++l).getD 0 0=((I.L:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet2 (I : Inp) (l : List ℤ) : (I.e85++l).getD 2 0=((I.K₁:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet3 (I : Inp) (l : List ℤ) : (I.e85++l).getD 3 0=((I.K₂:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet4 (I : Inp) (l : List ℤ) : (I.e85++l).getD 4 0=((I.Q:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet7 (I : Inp) (l : List ℤ) : (I.e85++l).getD 7 0=((I.s:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet8 (I : Inp) (l : List ℤ) : (I.e85++l).getD 8 0=((I.k:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet11 (I : Inp) (l : List ℤ) : (I.e85++l).getD 11 0=((I.qQ:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet18 (I : Inp) (l : List ℤ) : (I.e85++l).getD 18 0=((2^I.Bb:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet23 (I : Inp) (l : List ℤ) : (I.e85++l).getD 23 0=((I.cWB:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet24 (I : Inp) (l : List ℤ) : (I.e85++l).getD 24 0=((I.cWc:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet26 (I : Inp) (l : List ℤ) : (I.e85++l).getD 26 0=((I.cMA:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet30 (I : Inp) (l : List ℤ) : (I.e85++l).getD 30 0=((I.X:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet36 (I : Inp) (l : List ℤ) : (I.e85++l).getD 36 0=((I.Q+1:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet61 (I : Inp) (l : List ℤ) : (I.e85++l).getD 61 0=((I.tD:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet62 (I : Inp) (l : List ℤ) : (I.e85++l).getD 62 0=((2^I.tD:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet83 (I : Inp) (l : List ℤ) : (I.e85++l).getD 83 0=((I.W:ℕ):ℤ)  := by
  rw [List.getD_append _ _ _ _ (by rw [e85_len]; decide)]; rfl
private theorem prefixGet85 (I : Inp) (l : List ℤ) : (I.e85++l).getD 85 0=l.getD 0 0 := getD_app e85_len 0
private theorem prefixGet86 (I : Inp) (l : List ℤ) : (I.e85++l).getD 86 0=l.getD 1 0 := getD_app e85_len 1
private theorem prefixGet87 (I : Inp) (l : List ℤ) : (I.e85++l).getD 87 0=l.getD 2 0 := getD_app e85_len 2
private theorem prefixGet88 (I : Inp) (l : List ℤ) : (I.e85++l).getD 88 0=l.getD 3 0 := getD_app e85_len 3
private theorem prefixGet89 (I : Inp) (l : List ℤ) : (I.e85++l).getD 89 0=l.getD 4 0 := getD_app e85_len 4
private theorem prefixGet90 (I : Inp) (l : List ℤ) : (I.e85++l).getD 90 0=l.getD 5 0 := getD_app e85_len 5
private theorem prefixGet91 (I : Inp) (l : List ℤ) : (I.e85++l).getD 91 0=l.getD 6 0 := getD_app e85_len 6
private theorem prefixGet92 (I : Inp) (l : List ℤ) : (I.e85++l).getD 92 0=l.getD 7 0 := getD_app e85_len 7
private theorem prefixGet93 (I : Inp) (l : List ℤ) : (I.e85++l).getD 93 0=l.getD 8 0 := getD_app e85_len 8
private theorem prefixGet94 (I : Inp) (l : List ℤ) : (I.e85++l).getD 94 0=l.getD 9 0 := getD_app e85_len 9
private theorem prefixGet95 (I : Inp) (l : List ℤ) : (I.e85++l).getD 95 0=l.getD 10 0 := getD_app e85_len 10
private theorem prefixGet96 (I : Inp) (l : List ℤ) : (I.e85++l).getD 96 0=l.getD 11 0 := getD_app e85_len 11
private theorem prefixGet97 (I : Inp) (l : List ℤ) : (I.e85++l).getD 97 0=l.getD 12 0 := getD_app e85_len 12
private theorem prefixGet98 (I : Inp) (l : List ℤ) : (I.e85++l).getD 98 0=l.getD 13 0 := getD_app e85_len 13
private theorem prefixGet99 (I : Inp) (l : List ℤ) : (I.e85++l).getD 99 0=l.getD 14 0 := getD_app e85_len 14
private theorem prefixGet100 (I : Inp) (l : List ℤ) : (I.e85++l).getD 100 0=l.getD 15 0 := getD_app e85_len 15
private theorem prefixGet101 (I : Inp) (l : List ℤ) : (I.e85++l).getD 101 0=l.getD 16 0 := getD_app e85_len 16
private theorem prefixGet102 (I : Inp) (l : List ℤ) : (I.e85++l).getD 102 0=l.getD 17 0 := getD_app e85_len 17
private theorem prefixGet103 (I : Inp) (l : List ℤ) : (I.e85++l).getD 103 0=l.getD 18 0 := getD_app e85_len 18
private theorem prefixGet104 (I : Inp) (l : List ℤ) : (I.e85++l).getD 104 0=l.getD 19 0 := getD_app e85_len 19
private theorem prefixGet105 (I : Inp) (l : List ℤ) : (I.e85++l).getD 105 0=l.getD 20 0 := getD_app e85_len 20
private theorem prefixGet106 (I : Inp) (l : List ℤ) : (I.e85++l).getD 106 0=l.getD 21 0 := getD_app e85_len 21
private theorem prefixGet107 (I : Inp) (l : List ℤ) : (I.e85++l).getD 107 0=l.getD 22 0 := getD_app e85_len 22
private theorem prefixGet108 (I : Inp) (l : List ℤ) : (I.e85++l).getD 108 0=l.getD 23 0 := getD_app e85_len 23
private theorem prefixGet109 (I : Inp) (l : List ℤ) : (I.e85++l).getD 109 0=l.getD 24 0 := getD_app e85_len 24
private theorem prefixGet110 (I : Inp) (l : List ℤ) : (I.e85++l).getD 110 0=l.getD 25 0 := getD_app e85_len 25
private theorem prefixGet111 (I : Inp) (l : List ℤ) : (I.e85++l).getD 111 0=l.getD 26 0 := getD_app e85_len 26

private theorem evalAppend (a b : List Stp) (env : List ℤ) :
    letsEnv (a++b) env = letsEnv b (letsEnv a env) := by
  induction a generalizing env with
  | nil => rfl
  | cons h xs ih => rcases h with ⟨op,a,b⟩; exact ih _

private def steps0 : List Stp := [(.add, av 0, al 15), (.add, av 30, al 1), (.mul, al 2, av 86), (.add, av 85, av 87), (.mul, al 2, av 30), (.add, av 88, av 89), (.add, av 90, al 9)]
private theorem preBlock0 (I : Inp) :
    letsEnv steps0 (I.e85++encL []) = I.e85++encL [I.nA, I.X + 1, 2 * (I.X + 1), I.oC, 2 * I.X, I.oD, I.oD + 9] := by
  simp only [steps0,letsEnv,Atom.ev,Op.app,List.append_assoc,List.cons_append,List.nil_append,encL,List.map_cons,List.map_nil,prefixGet0,prefixGet30,prefixGet85,prefixGet86,prefixGet87,prefixGet88,prefixGet89,prefixGet90,List.getD_cons_succ,List.getD_cons_zero,List.append_cancel_left_eq,List.cons.injEq]
  simp only [nA,oC,oD,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  and_intros
  all_goals first | trivial | omega

private def steps7 : List Stp := [(.add, av 62, av 23), (.sub, av 92, al 1), (.div, av 93, av 23)]
private theorem preBlock7 (I : Inp) :
    letsEnv steps7 (I.e85++encL [I.nA, I.X + 1, 2 * (I.X + 1), I.oC, 2 * I.X, I.oD, I.oD + 9]) = I.e85++encL [I.nA, I.X + 1, 2 * (I.X + 1), I.oC, 2 * I.X, I.oD, I.oD + 9, 2 ^ I.tD + I.cWB, 2 ^ I.tD + I.cWB - 1, I.mg I.cWB] := by
  have p : 1 ≤ 2^I.tD := Nat.one_le_two_pow
  have sub (d : ℕ) : ((2^I.tD:ℕ):ℤ)+(d:ℤ)-1=((2^I.tD+d-1:ℕ):ℤ) := by omega
  simp only [steps7,letsEnv,Atom.ev,Op.app,List.append_assoc,List.cons_append,List.nil_append,encL,List.map_cons,List.map_nil,prefixGet23,prefixGet62,prefixGet92,prefixGet93,List.getD_cons_succ,List.getD_cons_zero,List.append_cancel_left_eq,List.cons.injEq,true_and, sub,←Int.natCast_ediv]
  simp only [mg,Nat.cast_add]
  and_intros
  all_goals trivial

private def steps10 : List Stp := [(.add, av 62, av 24), (.sub, av 95, al 1), (.div, av 96, av 24)]
private theorem preBlock10 (I : Inp) :
    letsEnv steps10 (I.e85++encL [I.nA, I.X + 1, 2 * (I.X + 1), I.oC, 2 * I.X, I.oD, I.oD + 9, 2 ^ I.tD + I.cWB, 2 ^ I.tD + I.cWB - 1, I.mg I.cWB]) = I.e85++encL [I.nA, I.X + 1, 2 * (I.X + 1), I.oC, 2 * I.X, I.oD, I.oD + 9, 2 ^ I.tD + I.cWB, 2 ^ I.tD + I.cWB - 1, I.mg I.cWB, 2 ^ I.tD + I.cWc, 2 ^ I.tD + I.cWc - 1, I.mg I.cWc] := by
  have p : 1 ≤ 2^I.tD := Nat.one_le_two_pow
  have sub (d : ℕ) : ((2^I.tD:ℕ):ℤ)+(d:ℤ)-1=((2^I.tD+d-1:ℕ):ℤ) := by omega
  simp only [steps10,letsEnv,Atom.ev,Op.app,List.append_assoc,List.cons_append,List.nil_append,encL,List.map_cons,List.map_nil,prefixGet24,prefixGet62,prefixGet95,prefixGet96,List.getD_cons_succ,List.getD_cons_zero,List.append_cancel_left_eq,List.cons.injEq,true_and, sub,←Int.natCast_ediv]
  simp only [mg,Nat.cast_add]
  and_intros
  all_goals trivial

private def steps13 : List Stp := [(.add, av 62, av 26), (.sub, av 98, al 1), (.div, av 99, av 26)]
private theorem preBlock13 (I : Inp) :
    letsEnv steps13 (I.e85++encL [I.nA, I.X + 1, 2 * (I.X + 1), I.oC, 2 * I.X, I.oD, I.oD + 9, 2 ^ I.tD + I.cWB, 2 ^ I.tD + I.cWB - 1, I.mg I.cWB, 2 ^ I.tD + I.cWc, 2 ^ I.tD + I.cWc - 1, I.mg I.cWc]) = I.e85++encL [I.nA, I.X + 1, 2 * (I.X + 1), I.oC, 2 * I.X, I.oD, I.oD + 9, 2 ^ I.tD + I.cWB, 2 ^ I.tD + I.cWB - 1, I.mg I.cWB, 2 ^ I.tD + I.cWc, 2 ^ I.tD + I.cWc - 1, I.mg I.cWc, 2 ^ I.tD + I.cMA, 2 ^ I.tD + I.cMA - 1, I.mg I.cMA] := by
  have p : 1 ≤ 2^I.tD := Nat.one_le_two_pow
  have sub (d : ℕ) : ((2^I.tD:ℕ):ℤ)+(d:ℤ)-1=((2^I.tD+d-1:ℕ):ℤ) := by omega
  simp only [steps13,letsEnv,Atom.ev,Op.app,List.append_assoc,List.cons_append,List.nil_append,encL,List.map_cons,List.map_nil,prefixGet26,prefixGet62,prefixGet98,prefixGet99,List.getD_cons_succ,List.getD_cons_zero,List.append_cancel_left_eq,List.cons.injEq,true_and, sub,←Int.natCast_ediv]
  simp only [mg,Nat.cast_add]
  and_intros
  all_goals trivial

private def steps16 : List Stp := [(.add, av 62, av 8), (.sub, av 101, al 1), (.div, av 102, av 8)]
private theorem preBlock16 (I : Inp) :
    letsEnv steps16 (I.e85++encL [I.nA, I.X + 1, 2 * (I.X + 1), I.oC, 2 * I.X, I.oD, I.oD + 9, 2 ^ I.tD + I.cWB, 2 ^ I.tD + I.cWB - 1, I.mg I.cWB, 2 ^ I.tD + I.cWc, 2 ^ I.tD + I.cWc - 1, I.mg I.cWc, 2 ^ I.tD + I.cMA, 2 ^ I.tD + I.cMA - 1, I.mg I.cMA]) = I.e85++encL [I.nA, I.X + 1, 2 * (I.X + 1), I.oC, 2 * I.X, I.oD, I.oD + 9, 2 ^ I.tD + I.cWB, 2 ^ I.tD + I.cWB - 1, I.mg I.cWB, 2 ^ I.tD + I.cWc, 2 ^ I.tD + I.cWc - 1, I.mg I.cWc, 2 ^ I.tD + I.cMA, 2 ^ I.tD + I.cMA - 1, I.mg I.cMA, 2 ^ I.tD + I.k, 2 ^ I.tD + I.k - 1, I.mg I.k] := by
  have p : 1 ≤ 2^I.tD := Nat.one_le_two_pow
  have sub (d : ℕ) : ((2^I.tD:ℕ):ℤ)+(d:ℤ)-1=((2^I.tD+d-1:ℕ):ℤ) := by omega
  simp only [steps16,letsEnv,Atom.ev,Op.app,List.append_assoc,List.cons_append,List.nil_append,encL,List.map_cons,List.map_nil,prefixGet8,prefixGet62,prefixGet101,prefixGet102,List.getD_cons_succ,List.getD_cons_zero,List.append_cancel_left_eq,List.cons.injEq,true_and, sub,←Int.natCast_ediv]
  simp only [mg,Nat.cast_add]
  and_intros
  all_goals trivial

private def steps19 : List Stp := [(.add, av 3, av 2), (.sub, av 30, al 1), (.add, al 2, av 7), (.add, av 2, av 3), (.add, al 3, av 7), (.add, av 107, al 1), (.add, av 108, av 109), (.add, av 110, av 90)]
private theorem Ok.preBlock19 (h : I.Ok) :
    letsEnv steps19 (I.e85++encL [I.nA, I.X + 1, 2 * (I.X + 1), I.oC, 2 * I.X, I.oD, I.oD + 9, 2 ^ I.tD + I.cWB, 2 ^ I.tD + I.cWB - 1, I.mg I.cWB, 2 ^ I.tD + I.cWc, 2 ^ I.tD + I.cWc - 1, I.mg I.cWc, 2 ^ I.tD + I.cMA, 2 ^ I.tD + I.cMA - 1, I.mg I.cMA, 2 ^ I.tD + I.k, 2 ^ I.tD + I.k - 1, I.mg I.k]) = I.e85++encL [I.nA, I.X + 1, 2 * (I.X + 1), I.oC, 2 * I.X, I.oD, I.oD + 9, 2 ^ I.tD + I.cWB, 2 ^ I.tD + I.cWB - 1, I.mg I.cWB, 2 ^ I.tD + I.cWc, 2 ^ I.tD + I.cWc - 1, I.mg I.cWc, 2 ^ I.tD + I.cMA, 2 ^ I.tD + I.cMA - 1, I.mg I.cMA, 2 ^ I.tD + I.k, 2 ^ I.tD + I.k - 1, I.mg I.k, I.K₂ + I.K₁, I.X - 1, 2 + I.s, I.K₁ + I.K₂, 3 + I.s, I.K₁ + I.K₂ + 1, I.o, I.o + I.oD] := by
  have sx : 1 ≤ I.X := by have := h.k1; unfold X; omega
  have cut : (I.X:ℤ)-1=((I.X-1:ℕ):ℤ) := by omega
  simp only [steps19,letsEnv,Atom.ev,Op.app,List.append_assoc,List.cons_append,List.nil_append,encL,List.map_cons,List.map_nil,prefixGet2,prefixGet3,prefixGet7,prefixGet30,prefixGet90,prefixGet107,prefixGet108,prefixGet109,prefixGet110,List.getD_cons_succ,List.getD_cons_zero,List.append_cancel_left_eq,List.cons.injEq,true_and, cut]
  simp only [nA,oC,oD,o,Nat.add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  and_intros
  all_goals trivial

theorem Ok.env4 (h : I.Ok) : letsEnv L4 I.e85=I.e112 := by
  have eqs : L4 = steps0 ++ (steps7 ++ (steps10 ++ (steps13 ++ (steps16 ++ (steps19))))) := rfl
  have e0 := preBlock0 I
  rw [show encL ([] : List ℕ)=[] from rfl, List.append_nil] at e0
  rw [eqs, evalAppend, e0, evalAppend, preBlock7 I, evalAppend, preBlock10 I, evalAppend, preBlock13 I, evalAppend, preBlock16 I, h.preBlock19]
  rfl

theorem Ok.E4n_lt (h : I.Ok) {B : ℕ} (hB : I.Big < 2^B) : ∀ x∈I.E4n, x<2^B := by
  have bd := h.dom.1
  have bl := h.dom.2.1
  have pT : 1 ≤ 2^I.tD := Nat.one_le_two_pow
  have pD : 1 ≤ 2^I.D := Nat.one_le_two_pow
  obtain ⟨pc,pm,pl⟩ := h.low1
  have wb : 1 ≤ I.cWB := by unfold cWB; omega
  have wc : 1 ≤ I.cWc := by unfold cWc; omega
  have bw : I.cWB ≤ I.low := (le_mul_one wc).trans (le_mul_one pm)
  have bc : I.cWc ≤ I.low := (le_one_mul wb).trans (le_mul_one pm)
  have bm : I.cMA ≤ I.low := le_one_mul (Nat.mul_pos wb wc)
  have bx : I.k+I.s+I.L=I.X := rfl
  have bk : I.K₁+I.K₂ ≤ I.W := by unfold W; omega
  have ob : I.o = 3+I.s+(I.K₁+I.K₂+1) := by unfold o; omega
  have nAeq : I.nA=15+I.L := rfl
  have oc : I.oC=I.nA+2*(I.X+1) := rfl
  have od : I.oD=I.oC+2*I.X := rfl
  have bb : 2^I.tD+I.W+16*2^I.D+64 ≤ I.Big := by
    unfold Big; have := Nat.zero_le (2^I.EA); have := Nat.zero_le (2^I.Bb); omega
  have dm (d : ℕ) : I.mg d ≤ 2^I.tD+d := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have d1 := dm I.cWB
  have d2 := dm I.cWc
  have d3 := dm I.cMA
  have d4 := dm I.k
  simp only [E4n,List.forall_mem_cons]
  and_intros
  all_goals first | omega | simp

theorem Ok.preOut (h : I.Ok) (B : ℕ) (B2 : 2 ≤ B) :
    IsTwin (outsP preAt) 112 (fun xs _=>xs=I.e112) (fun _ _=>encL I.preList)
      (fun _=>94) (fun _=>B) := by
  apply outsC I.e112 preAt B (by simp [preAt,Atom.WS]) (by simp [preAt, Atom.lmax]; omega)
  rw [show I.preList = [I.W,I.k,I.s,I.L,I.qQ,2^I.Bb,0,0,0,0,I.cWB,0,I.cMA,I.tD,I.Q,I.X,I.nA,I.nA,I.oC,I.oD,I.oD+9,I.mg I.cWB,I.mg I.cWc,I.mg I.cMA,I.mg I.k,I.K₂+I.K₁,I.X-1,I.Q+1,0,1,2,2+I.s,I.o,0,0,0,0,0,0,0,0,0,0,0,0,0,I.o+I.oD] by unfold preList; rw [h.q]]
  simp only [preAt,encL,List.map_cons,List.map_nil, Atom.ev,e112,prefixGet0,prefixGet4,prefixGet7,prefixGet8,prefixGet11,prefixGet18,prefixGet23,prefixGet26,prefixGet30,prefixGet36,prefixGet61,prefixGet83,prefixGet85,prefixGet88,prefixGet90,prefixGet91,prefixGet94,prefixGet97,prefixGet100,prefixGet103,prefixGet104,prefixGet105,prefixGet106,prefixGet110,prefixGet111,E4n,List.getD_cons_succ,List.getD_cons_zero]
  rfl

theorem Ok.preT_twin (h : I.Ok) {B : ℕ} (hB : I.Big < 2^B) :
    IsTwin preT 85 (fun xs _=>xs=I.e85) (fun _ _=>encL I.preList) (fun _=>121) (fun _=>B) :=
  lets_twin' L4 I.e85 e85_len (WB:=94) (BB:=B) (by rw [h.env4]; exact h.preOut B (h.B2 hB))
    (by simp [L4,LetsWS,Atom.WS]) _ B le_rfl le_rfl (by rw [h.env4]; exact drop_encL e85_len (h.E4n_lt hB))

end Inp
end LinearQuerySynthesis.IBC.LP.W5bc
