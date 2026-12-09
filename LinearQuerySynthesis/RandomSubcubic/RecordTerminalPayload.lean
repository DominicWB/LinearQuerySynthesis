import LinearQuerySynthesis.RandomSubcubic.RecordTerminalMux
import LinearQuerySynthesis.RandomSubcubic.WiredScreenResize

/-! Generate a terminal payload from two consecutive cumulative floors and
a phase. At the failure label the right boundary is Q, even when the left
boundary is greater than Q: the length is then zero. Each field is reduced
modulo its own radix before publication. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalPayload
open SLC WExp Exec TermS WiredProduct WiredTerminal ComplexWireChain
set_option maxHeartbeats 1000000

def width (a : ℕ) := (5*a+3)*200+4
def sat (W : ℕ) (u : WExp) := WExp.mul (geZ W u) u
def remE (a m : ℕ) (u : WExp) := WExp.sub u (.mul (.cst m) (divE u m (2^a) (5*a)))
def payload (W a Q B : ℕ) :=
  let l := WExp.var 0
  let n := sat W (.sub (.var 1) (.var 0))
  let p := WExp.var 2
  WExp.add (remE a B p) (.mul (.cst B) (.add (remE a (Q+1) n) (.mul (.cst (Q+1:ℕ)) (remE a (Q+1) l))))
def code (a Q B : ℕ) := wcirc (width a) 3 (letsProg 3 [payload (width a) a Q B])
def out (a Q B : ℕ) := wout (width a) 3 (letsProg 3 [payload (width a) a Q B])
  (letsReg 3 [payload (width a) a Q B] 3)

private theorem rem_value {a m : ℕ} (ha : 0<a) (hm : 0<m) (hb : m≤2^a) (v : ℕ → ℤ)
    (u : WExp) (j : ℕ) (hu : u.eval v=j) (hj : j≤2^a) :
    (remE a m u).eval v=((j%m:ℕ):ℤ) := by
  obtain ⟨_,z⟩ := SignedDivision.local_spec ha hm hb (fun _=> (j:ℤ)) 0 (by simpa using hj)
  have z' : (divE u m (2^a) (5*a)).eval v=(j:ℤ)/m := by
    simpa only [SignedDivision.divExpr,divE,eval,hu] using z
  simp only [remE,eval,hu,z',Int.natCast_emod];exact (Int.emod_def ..).symm

private theorem rem_bound {a m : ℕ} (hm : m≤2^a) (u : WExp)
    (hu : u.CBd (fun _=>2^a) (5*a+3)) : (remE a m u).CBd (fun _=>2^a) (5*a+3) := by
  let V := 5*a+3
  have pa : (2:ℕ)^a≤2^V := Nat.pow_le_pow_right (by decide) (by dsimp [V];omega)
  have pm : (2:ℕ)^a*m≤2^V :=
    (Nat.mul_le_mul_left _ hm).trans (by rw [←pow_add]; apply Nat.pow_le_pow_right (by decide);dsimp [V];omega)
  have pr : ((2^(5*a)+m-1)/m:ℕ)≤2^V := by
    refine (Nat.div_le_self ..).trans ((Nat.sub_le ..).trans ?_)
    have h := hm.trans (Nat.pow_le_pow_right (by decide : 0<2) (show a≤5*a by omega))
    calc
      _ ≤ 2^(5*a)+2^(5*a) := Nat.add_le_add_left h _
      _ = (2:ℕ)^(5*a+1) := by rw [pow_succ];omega
      _ ≤ 2^V := Nat.pow_le_pow_right (by decide) (by dsimp [V];omega)
  exact ⟨hu,hm.trans pa,⟨⟨hu,pm⟩,pr⟩,pa⟩

theorem raw (a Q B : ℕ) (v : ℕ → ℕ) (ha : 0<a) (hq : Q+1≤2^a) (hB : 0<B) (hb : B≤2^a)
    (hv : ∀ i<3,v i≤2^a) :
    let W := width a
    WF (3*W) (code a Q B) ∧ (code a Q B).length≤2+6*W^2*120 ∧
      Holds (run (inBits W 3 (fun i => (v i:ℤ))) (3*W) (code a Q B)) (out a Q B) W
        (recIdx Q B (v 0%(Q+1)) ((v 1-v 0)%(Q+1)) (v 2%B):ℕ) := by
  let W := width a
  let z := fun i => (v i:ℤ)
  let V := 5*a+3
  let d := WExp.sub (.var 1) (.var 0)
  let n := sat W d
  have big : (2:ℕ)^a<2^(W-1) := Nat.pow_lt_pow_right (by decide) (by dsimp [W,width];omega)
  have small (j : ℕ) (h : j≤2^a) : InRange W (j:ℤ) := inRange_of_abs (m:=j) (by simp) (h.trans_lt big)
  have diff : InRange W (d.eval z) := by
    change InRange W ((v 1:ℤ)-v 0)
    obtain ⟨_,r⟩ := small _ (hv 0 (by decide))
    obtain ⟨_,s⟩ := small _ (hv 1 (by decide))
    constructor <;> linarith [Nat.cast_nonneg (α:=ℤ) (v 0),Nat.cast_nonneg (α:=ℤ) (v 1)]
  have eq : n.eval z=((v 1-v 0:ℕ):ℤ) := by
    change (geZ W d).eval z*d.eval z=_
    rw [eval_geZ _ _ diff];change (if 0≤(v 1:ℤ)-v 0 then 1 else 0)*((v 1:ℤ)-v 0)=_
    split <;> simp <;> omega
  have rem0 := rem_value ha (Nat.succ_pos Q) hq z (.var 0) (v 0) rfl (hv 0 (by decide))
  have rem1 := rem_value ha (Nat.succ_pos Q) hq z n _ eq ((Nat.sub_le ..).trans (hv 1 (by decide)))
  have rem2 := rem_value ha hB hb z (.var 2) (v 2) rfl (hv 2 (by decide))
  have eqn : (payload W a Q B).eval z=(recIdx Q B (v 0%(Q+1)) ((v 1-v 0)%(Q+1)) (v 2%B):ℕ) := by
    change (remE a B (.var 2)).eval z + (B:ℤ)*((remE a (Q+1) n).eval z+((Q+1:ℕ):ℤ)*(remE a (Q+1) (.var 0)).eval z)=_
    rw [rem0,rem1,rem2];simp [recIdx]
  have vs (u : WExp) (h:u.VarsLt 3) (m : ℕ) : (remE a m u).VarsLt 3 :=
    ⟨h,trivial,varsLt_divE h ..⟩
  have vD : d.VarsLt 3 := ⟨show 1<3 by decide,show 0<3 by decide⟩
  have vN : n.VarsLt 3 := ⟨varsLt_geZ vD,vD⟩
  have vp : (payload W a Q B).VarsLt 3 := ⟨vs (.var 2) (show 2<3 by decide) _,trivial,vs _ vN _,trivial,vs (.var 0) (show 0<3 by decide) _⟩
  have pa : (2:ℕ)^a≤2^V := Nat.pow_le_pow_right (by decide) (by dsimp [V];omega)
  have cbD : d.CBd (fun _=>2^a) V := ⟨pa,pa⟩
  have cbN : n.CBd (fun _=>2^a) V := ⟨CBd_geZ cbD,cbD⟩
  have cbP : (payload W a Q B).CBd (fun _=>2^a) V :=
    ⟨rem_bound hb _ pa,hb.trans pa,rem_bound hq _ cbN,hq.trans pa,rem_bound hq _ pa⟩
  have sz : (payload W a Q B).size≤120 := by simp [payload,remE,sat,size_geZ,size_divE,size]
  have ok : LetsOK [payload W a Q B] 3 := BlkOK.letsOK (fun e h => List.mem_singleton.mp h ▸ vp)
  have safe := magOK_crude (by dsimp [V];omega) _ cbP (W:=W) (by
    have s := Nat.mul_le_mul_left (5*a+3) (show (payload W a Q B).size+1≤200 by omega)
    change (5*a+3)*((payload W a Q B).size+1)<(5*a+3)*200+4-1;omega)
  have ai := allIn_of_magOK (fun i hi => (show |z i|≤((2^a:ℕ):ℤ) by simpa [z] using (show (v i:ℤ)≤(2^a:ℕ) by exact_mod_cast hv i hi))) vp safe
  obtain ⟨wf,val,len⟩ := letCirc_spec (by dsimp [W,width];omega : 1≤W) ok z
    (fun i hi => small _ (hv i hi)) (show LetsIn W [payload W a Q B] z 3 from ⟨ai,trivial⟩)
  have val' := val 3 (by simp)
  refine ⟨wf,len.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by simpa only [letsSize,List.map_singleton,List.sum_singleton] using sz)) _),?_⟩
  rw [letsEval_cons,eqn] at val'
  exact val'

end LinearQuerySynthesis.RandomSubcubic.RecordTerminalPayload
