import LinearQuerySynthesis.RandomSubcubic.ComplexWireChain
import LinearQuerySynthesis.RandomSubcubic.WiredScreen

/-! Total entrywise admissibility test. This uses no operator-norm premise.
In particular the same emitted Boolean gates work on oversized entries at a
bad seed. Equality at either endpoint passes, as in OracleRecords.fits. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredOverflow
open SLC Exec ComplexWireChain

def single (W cap i : ℕ) : WExp :=
  .mul (WExp.geZ W (.sub (.cst cap) (.var i))) (WExp.geZ W (.add (.cst cap) (.var i)))
def expr (W cap : ℕ) : ℕ → WExp
  | 0 => .cst 1
  | n+1 => .mul (expr W cap n) (single W cap n)

private theorem fits_ge {W : ℕ} {x : ℕ → ℤ} (e : WExp) (hw : 2≤W)
    (h : e.AllIn W x) (hr : InRange W (e.eval x)) : (WExp.geZ W e).AllIn W x := by
  have lim : (1:ℤ)<2^(W-1) := one_lt_pow₀ (by norm_num) (by omega)
  have eq := WExp.geZ_val hr
  change InRange W 1 ∧ (e.AllIn W x ∧ InRange W (e.eval x/2^(W-1))) ∧
    InRange W (1+e.eval x/2^(W-1))
  unfold InRange
  refine ⟨⟨by omega,by omega⟩,⟨h,?_⟩,?_⟩ <;> split at eq <;> constructor <;> omega

private theorem single_spec {W cap i : ℕ} (hw : 2≤W) (x : ℕ → ℤ)
    (xr : |x i|+(cap:ℤ) < 2^(W-1)) :
    (single W cap i).AllIn W x ∧ (single W cap i).eval x=if |x i|≤(cap:ℤ) then 1 else 0 := by
  have lim : (1:ℤ)<2^(W-1) := one_lt_pow₀ (by norm_num) (by omega)
  have a := le_abs_self (x i)
  have b := neg_abs_le (x i)
  have z : (0:ℤ)≤cap := Nat.cast_nonneg _
  have u : InRange W (cap:ℤ) := ⟨by linarith [abs_nonneg (x i)],by linarith [abs_nonneg (x i)]⟩
  have v : InRange W (x i) := ⟨by linarith,by linarith⟩
  have lo : InRange W ((cap:ℤ)-x i) := ⟨by linarith,by linarith⟩
  have hi : InRange W ((cap:ℤ)+x i) := ⟨by linarith,by linarith⟩
  let l : WExp := .sub (.cst cap) (.var i)
  let r : WExp := .add (.cst cap) (.var i)
  have lz : l.AllIn W x := ⟨u,v,lo⟩
  have rz : r.AllIn W x := ⟨u,v,hi⟩
  have leq := WExp.eval_geZ x l lo
  have req := WExp.eval_geZ x r hi
  have eq : (single W cap i).eval x=if |x i|≤(cap:ℤ) then 1 else 0 := by
    change (WExp.geZ W l).eval x*(WExp.geZ W r).eval x=_
    rw [leq,req]
    change (if 0≤(cap:ℤ)-x i then 1 else 0)*(if 0≤(cap:ℤ)+x i then 1 else 0) = _
    split_ifs <;> simp_all only [abs_le] <;> omega
  refine ⟨⟨fits_ge l hw lz lo,fits_ge r hw rz hi,?_⟩,eq⟩
  change InRange W ((single W cap i).eval x)
  rw [eq]; unfold InRange; split <;> constructor <;> omega

def within (x : ℕ → ℤ) (cap n : ℕ) : Bool :=
  (List.range n).all fun i => decide (|x i|≤(cap:ℤ))
theorem within_iff (x : ℕ → ℤ) (cap n : ℕ) :
    within x cap n=true ↔ ∀ i<n, |x i|≤(cap:ℤ) := by simp [within]
private theorem specE {W cap : ℕ} (hw : 2≤W) (x : ℕ → ℤ) (n : ℕ)
    (xr : ∀ i<n, |x i|+(cap:ℤ)<2^(W-1)) :
    (expr W cap n).AllIn W x ∧ (expr W cap n).eval x=if within x cap n then 1 else 0 := by
  have lim : (1:ℤ)<2^(W-1) := one_lt_pow₀ (by norm_num) (by omega)
  induction n with
  | zero =>
    exact ⟨⟨by omega,by omega⟩,by rfl⟩
  | succ n ih =>
    obtain ⟨ph,pv⟩ := ih (fun i h => xr i (by omega))
    obtain ⟨sh,sv⟩ := single_spec hw x (xr n (by omega))
    have comb : within x cap (n+1) = (within x cap n && decide (|x n|≤(cap:ℤ))) := by
      simp [within,List.range_succ]
    have value : (expr W cap (n+1)).eval x=if within x cap (n+1) then 1 else 0 := by
      change (expr W cap n).eval x*(single W cap n).eval x=_
      rw [comb,pv,sv]
      cases within x cap n <;> split <;> simp_all
    refine ⟨⟨ph,sh,?_⟩,value⟩
    change InRange W ((expr W cap (n+1)).eval x)
    rw [value]; unfold InRange; split <;> constructor <;> omega

private theorem vars {W cap n t : ℕ} (h : n≤t) : (expr W cap n).VarsLt t := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih (by omega),WExp.varsLt_geZ ⟨trivial,(show n<t by omega)⟩,
      WExp.varsLt_geZ ⟨trivial,(show n<t by omega)⟩⟩

theorem size (W cap n : ℕ) : (expr W cap n).size=12*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [expr,WExp.size,single,WExp.size_geZ,ih,Nat.mul_succ]

def gates (W cap n : ℕ) := wcirc W n (letsProg n [expr W cap n])
def flag (W cap n : ℕ) := (wout W n (letsProg n [expr W cap n]) (letsReg n [expr W cap n] n)).getD 0 0

theorem test {W cap n : ℕ} (hw : 2≤W) (x : ℕ → ℤ) (xr : ∀ i<n, |x i|+(cap:ℤ)<2^(W-1)) :
    WF (n*W) (gates W cap n) ∧ (gates W cap n).length≤2+6*W^2*(12*n+1) ∧
    run (inBits W n x) (n*W) (gates W cap n) (flag W cap n) = if within x cap n then 1 else 0 := by
  let e := expr W cap n
  have hOK : LetsOK [e] n := by
    apply BlkOK.letsOK
    intro a ha; obtain rfl := List.mem_singleton.mp ha
    exact vars le_rfl
  have cap0 := Nat.cast_nonneg (α:=ℤ) cap
  have inr (i : ℕ) (hi : i<n) : InRange W (x i) := by
    have h := xr i hi
    exact ⟨by linarith [neg_abs_le (x i)],by linarith [le_abs_self (x i)]⟩
  obtain ⟨range,value⟩ := specE hw x n xr
  obtain ⟨wf,ans,cost⟩ := letCirc_spec (by omega : 1≤W) hOK x inr ⟨range,trivial⟩
  have H := ans n (by simp)
  have ev : letsEval [e] x n n=e.eval x := by simp [letsEval]
  rw [ev,value] at H
  have bit := word_digit H 0 (by omega)
  refine ⟨wf,by simpa only [gates,e,letsSize,List.map_singleton,List.sum_singleton,size] using cost,?_⟩
  change run (inBits W n x) (n*W) (gates W cap n) (flag W cap n) = _ at bit
  rw [bit]
  cases within x cap n
  · simp [digit]
  · simp only [ite_true]
    unfold digit
    rw [Int.emod_eq_of_lt (by decide : (0:ℤ)≤1) (one_lt_pow₀ (by norm_num : (1:ℤ)<2) (by omega : W≠0))]
    decide

end LinearQuerySynthesis.RandomSubcubic.WiredOverflow
