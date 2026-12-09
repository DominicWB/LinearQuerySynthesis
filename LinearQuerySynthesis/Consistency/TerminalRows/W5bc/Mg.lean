import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Tails
set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.LP.W5bc
open TN
namespace Inp
variable {I : Inp}

def mgSteps : List Stp := [(.add,av 62,av 85),(.add,av 85,al 1),(.div,av 86,av 87)]

def mgMid (I : Inp) (u : ℕ) := [2^I.tD+u, u+1,I.mg (u+1)]

theorem mgEnv (I : Inp) (u : ℕ) : letsEnv mgSteps (I.e85++[(u:ℤ)]) = (I.e85++[(u:ℤ)])++encL (I.mgMid u) := by
  let V := I.e85
  change letsEnv mgSteps (V++[(u:ℤ)])=(V++[(u:ℤ)])++_
  have hv : V.length = 85 := rfl
  have h62 : ∀ l : List ℤ, (V++l).getD 62 0=((2^I.tD:ℕ):ℤ) := fun l => by
    rw [List.getD_append _ _ _ _ (by omega)]; rfl
  have h85 (v : ℤ) (l : List ℤ) : (V++v::l).getD 85 0=v := getD_app hv 0
  have h86 (a b : ℤ) (l : List ℤ) : (V++a::b::l).getD 86 0=b := getD_app hv 1
  have h87 (a b c : ℤ) (l : List ℤ) : (V++a::b::c::l).getD 87 0=c := getD_app hv 2
  simp only [mgSteps, letsEnv,Atom.ev,Op.app,List.append_assoc,List.cons_append,List.nil_append,
    h62,h85,h86,h87,mgMid,mg, Nat.add_succ_sub_one,encL,List.map_cons,List.map_nil,
    Nat.cast_add,Nat.cast_one,Int.natCast_ediv]

theorem Ok.mgBody (h : I.Ok) {B : ℕ} (hB : I.Big<2^B) (u : ℕ) (hu : u≤I.L) :
    IsTwin (letsP mgSteps (outsP [av 88])) 86 (fun xs _=>xs=I.e85++[(u:ℤ)])
      (fun _ _=>[((I.mg (u+1):ℕ):ℤ)]) (fun _=>5) (fun _=>B) := by
  have t : IsTwin (outsP [av 88]) 89 (fun xs _=>xs=(I.e85++[(u:ℤ)])++encL (I.mgMid u))
      (fun _ _=>[((I.mg (u+1):ℕ):ℤ)]) (fun _=>2) (fun _=>B) := by
    apply outsC _ _ B (by simp [Atom.WS]) (by simp [Atom.lmax])
    simp only [List.map_cons,List.map_nil,Atom.ev,encL,mgMid,List.append_assoc,List.cons_append,List.nil_append]
    rw [getD_app (e85_len (I:=I)) 3]
    rfl
  apply lets_twin' mgSteps (I.e85++[(u:ℤ)]) (show (I.e85++[(u:ℤ)]).length=86 by simp [e85_len])
    (WB:=2) (BB:=B) (by rw [mgEnv]; exact t) (by simp [mgSteps,LetsWS,Atom.WS]) _ B le_rfl le_rfl
  rw [mgEnv]
  apply drop_encL (by simp [e85_len])
  have dx := h.dom.1
  have ux : I.L ≤ I.X := by unfold X; omega
  have p : 1 ≤ 2^I.D := Nat.one_le_two_pow
  have hb : 2^I.tD+16*2^I.D+64 ≤ I.Big := by unfold Big; have := Nat.zero_le (2^I.EA); have := Nat.zero_le (2^I.Bb); omega
  have dm : I.mg (u+1) ≤ 2^I.tD+u := by
    simpa only [mg,Nat.add_succ_sub_one] using (Nat.div_le_self (2^I.tD+u) (u+1))
  simp only [mgMid,List.forall_mem_cons]
  exact ⟨by omega,by omega,by omega,by simp⟩

theorem Ok.mgT_twin (h : I.Ok) {B : ℕ} (hB : I.Big < 2^B) :
    IsTwin mgT 85 (fun xs _=>xs=I.e85) (fun _ _=>encL I.mgL)
      (fun _=>2+I.L*7) (fun _=>B) := by
  have hL := loopG_twin (c:=av 0) (body:=letsP mgSteps (outsP [av 88])) I.e85 e85_len I.L
    (out0 I) (by simp [Atom.WS]) rfl (fun u=>[((I.mg (u+1):ℕ):ℤ)])
    (h.mgBody hB 0 (Nat.zero_le _)).ws (fun u hu=>h.mgBody hB u hu.le) _ B le_rfl le_rfl
  have eqv (l : List ℕ) : (l.flatMap fun u => [((I.mg (u+1):ℕ):ℤ)]) = l.map (fun u => ((I.mg (u+1):ℕ):ℤ)) := by
    induction l with | nil => rfl | cons _ _ ih => simp [ih]
  simpa only [mgT,mgSteps,letsP,mgL,encL,List.map_map,eqv,Function.comp_def] using hL

end Inp
end LinearQuerySynthesis.IBC.LP.W5bc
