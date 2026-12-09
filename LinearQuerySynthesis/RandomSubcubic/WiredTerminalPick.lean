import LinearQuerySynthesis.SLLen
import LinearQuerySynthesis.SLBlock

/-! A terminal interval-enable on the actual prefix floor words. Five
unsigned quantities, embedded in signed scratch words, are `F_d,Q,F_j,t,R_j`
with R_j=F_{j+1} or Q on the last label. This also implements the global
first-lookup rejection in an overfull column. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredTerminalPick
open SLC WExp
set_option maxHeartbeats 1000000

def width (a : ℕ) := 3*a+10
def le (W i j : ℕ) := geZ W (.sub (.var j) (.var i))
def lt (W i j : ℕ) := geZ W (.sub (.sub (.var j) (.var i)) (.cst 1))
def expr (W : ℕ) := WExp.mul (le W 0 1) (.mul (le W 2 3) (lt W 3 4))
def code (a : ℕ) := wcirc (width a) 5 (letsProg 5 [expr (width a)])
def out (a : ℕ) := wout (width a) 5 (letsProg 5 [expr (width a)]) (letsReg 5 [expr (width a)] 5)

theorem used (W : ℕ) : (expr W).VarsLt 5 := by simp [expr,le,lt,geZ,VarsLt]

theorem circuit (a : ℕ) (v : ℕ → ℕ) (hv : ∀ i<5, v i≤2^a) :
    let W := width a
    WF (5*W) (code a) ∧ (code a).length ≤ 2+96*W^2 ∧
      Holds (run (inBits W 5 (fun i => (v i:ℤ))) (5*W) (code a)) (out a) W
        (if v 0≤v 1 ∧ v 2≤v 3 ∧ v 3<v 4 then 1 else 0) := by
  let W := width a
  let b := 2^a
  let z := fun i => (v i:ℤ)
  have hP:b≥1 := Nat.one_le_two_pow
  have hs : 2^(W-1)=b^3*512 := by
    rw [show W-1=a*3+9 by dsimp [W,width];omega,pow_add,pow_mul];rfl
  have sm : (1+(b+b))*((1+(b+b))*(1+(b+b+1)))<2^(W-1) := by
    have H : 1+(b+b+1)≤4*b := by omega
    have h : 1+(b+b)≤4*b := by omega
    have p := Nat.mul_le_mul h (Nat.mul_le_mul h H)
    rw [hs];nlinarith only [p,pow_pos (by omega : 0<b) 3]
  have bd : b < 2^(W-1) := by rw [hs];nlinarith [Nat.le_self_pow (by decide : (3:ℕ)≠0) b]
  have h0 : 1+(b+b+1)<2^(W-1) := by rw [hs];nlinarith [Nat.le_self_pow (by decide : (3:ℕ)≠0) b]
  have h1 : (1+(b+b))*(1+(b+b+1))<2^(W-1) :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans_lt sm
  have mg : (expr W).MagOK (fun _=>b) W := by
    simp only [expr,le,lt,geZ,MagOK,mag,Int.natAbs_one]
    repeat' apply And.intro
    all_goals omega
  have hb (i : ℕ) (hi : i<5) : |z i| ≤ (b:ℤ) := by
    simpa [z,b] using (show (v i:ℤ)≤(2^a:ℕ) by exact_mod_cast hv i hi)
  have ok := allIn_of_magOK hb (used W) mg
  have range (e : WExp) (i : ℕ) (hi : i<5) (j : ℕ) (hj : j<5) (c : ℤ) (hc : |c|≤1)
      (he : e.eval z=z j-z i+c) : InRange W (e.eval z) := by
    apply inRange_of_abs (m:=b+b+1) _ (by omega)
    have hab := abs_add_le (z j-z i) c
    have hsub := abs_sub (z j) (z i)
    rw [he];push_cast;linarith [hb j hj,hb i hi]
  have cmp (i j : ℕ) (hi : i<5) (hj : j<5) : (le W i j).eval z=(if v i≤v j then 1 else 0:ℤ) := by
    have hr := range (.sub (.var j) (.var i)) i hi j hj 0 (by norm_num) (by simp [eval,sub_eq_add_neg])
    rw [le,eval_geZ z _ hr];simp [eval,z]
  have strict (i j : ℕ) (hi : i<5) (hj : j<5) : (lt W i j).eval z=(if v i<v j then 1 else 0:ℤ) := by
    have hr := range (.sub (.sub (.var j) (.var i)) (.cst 1)) i hi j hj (-1) (by norm_num) (by simp [eval,sub_eq_add_neg])
    rw [lt,eval_geZ z _ hr]
    have iff : (0:ℤ) ≤ z j-z i-1 ↔ v i<v j := by unfold z; omega
    simp only [eval,iff]
  have ev : (expr W).eval z=(if v 0≤v 1 ∧ v 2≤v 3 ∧ v 3<v 4 then 1 else 0:ℤ) := by
    rw [expr,eval,eval,cmp 0 1 (by decide) (by decide),cmp 2 3 (by decide) (by decide),strict 3 4 (by decide) (by decide)]
    split_ifs <;> simp_all
  have L : LetsOK [expr W] 5 := by apply BlkOK.letsOK; intro e he;simp only [List.mem_singleton] at he;subst e;exact used W
  obtain ⟨wf,value,len⟩ := letCirc_spec (by dsimp [W,width];omega : 1≤W) L z
    (fun i hi => inRange_of_abs (hb i hi) bd) (show LetsIn W [expr W] z 5 from ⟨ok,trivial⟩)
  have sz : letsSize [expr W]=16 := rfl
  have hv' := value 5 (by simp)
  rw [letsEval_cons,ev] at hv'
  rw [sz] at len
  exact ⟨wf,by simpa only [code] using len.trans_eq (by ring),hv'⟩

end LinearQuerySynthesis.RandomSubcubic.WiredTerminalPick
