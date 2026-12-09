import LinearQuerySynthesis.RandomSubcubic.FrontPermutation

/-! A finite bounded-fan-in Boolean circuit for each of the two physical
permutation-tag payload indices. Two sign tests and a constant number of
word operations suffice, even when one block has size zero. -/
namespace LinearQuerySynthesis.RandomSubcubic.FrontPermutation
open SLC WExp

def width (d : ℕ) := 2*d+8
def expr (W k s : ℕ) : WExp :=
  let ge (t : ℕ) := geZ W (.sub (.var 0) (.cst t))
  .add (.sub (.add (.var 0) (.cst s)) (.mul (.cst (k+s:ℕ)) (ge k))) (.mul (.cst k) (ge (k+s)))
def gates (d k s : ℕ) := wcirc (width d) 1 (letsProg 1 [expr (width d) k s])
def word (d k s : ℕ) := wout (width d) 1 (letsProg 1 [expr (width d) k s])
  (letsReg 1 [expr (width d) k s] 1)

private theorem keys (W k s : ℕ) : (expr W k s).VarsLt 1 := by
  simp [expr,geZ,VarsLt]

theorem rotate {d k s x : ℕ} (hd : k+s≤2^d) (hv : x≤2^d) :
    let W := width d
    let mem := run (inBits W 1 (fun _ => (x:ℤ))) W (gates d k s)
    WF W (gates d k s) ∧ (gates d k s).length ≤ 2+144*W^2 ∧
    Holds mem (word d k s) W ((rot k s x:ℕ):ℤ) := by
  let W := width d
  let v : ℕ → ℤ := fun _ => x
  let B : ℕ → ℕ := fun _ => 2^d
  have ht : (2:ℕ)^(W-1)=128*(2^d)^2 := by
    rw [show W-1=d*2+7 by unfold W width; omega,pow_add,pow_mul]; ring
  have hp : 1≤(2:ℕ)^d := Nat.one_le_two_pow
  have hmax : 2*2^d + 2*((2^d)*(1+2*2^d))<2^(W-1) := by
    rw [ht]
    have hsq : 2^d≤(2:ℕ)^(d)*2^d := Nat.le_mul_of_pos_right _ hp
    nlinarith only [hsq,hp]
  have pk : k ≤ 2^d := by omega
  have ps : s ≤ 2^d := by omega
  have mk := Nat.mul_le_mul hd (show 1+(2^d+k) ≤ 1+2*2^d by omega)
  have ms := Nat.mul_le_mul pk (show 1+(2^d+(k+s)) ≤ 1+2*2^d by omega)
  have mg : (expr W k s).MagOK B W := by
    simp only [expr,geZ,MagOK,mag,B,Int.natAbs_natCast,Int.natAbs_one]
    repeat' apply And.intro
    all_goals omega
  have bound : ∀ j<1,|v j|≤B j := by intros; simpa [v,B] using (show (x:ℤ)≤((2^d:ℕ):ℤ) by exact_mod_cast hv)
  have ar := allIn_of_magOK bound (keys W k s) mg
  have big : (2:ℤ)^d < 2^(W-1) := by exact_mod_cast (show (2:ℕ)^d<2^(W-1) by omega)
  have xi : (x:ℤ)≤2^d := by exact_mod_cast hv
  have ki : (k:ℤ)≤2^d := by exact_mod_cast pk
  have si : ((k+s:ℕ):ℤ)≤2^d := by exact_mod_cast hd
  have rK : InRange W ((.sub (.var 0) (.cst k) : WExp).eval v) := by
    change -(2:ℤ)^(W-1)≤(x:ℤ)-k ∧ (x:ℤ)-k<2^(W-1)
    omega
  have rS : InRange W ((.sub (.var 0) (.cst (k+s:ℕ)) : WExp).eval v) := by
    change -(2:ℤ)^(W-1)≤(x:ℤ)-(k+s:ℕ) ∧ (x:ℤ)-(k+s:ℕ)<2^(W-1)
    omega
  have val : (expr W k s).eval v=(rot k s x:ℕ) := by
    unfold expr rot
    simp only [eval,eval_geZ v _ rK,eval_geZ v _ rS,v]
    push_cast
    have c₁ : ((0:ℤ)≤↑x-↑k) ↔ k≤x := by omega
    have c₂ : ((0:ℤ)≤↑x-(↑k+↑s)) ↔ k+s≤x := by omega
    simp only [c₁,c₂]
    by_cases h₁ : x<k
    · have h₂ : x<k+s := by omega
      simp [h₁,Nat.not_le.mpr h₁,Nat.not_le.mpr h₂]
      omega
    · have h₁' := Nat.le_of_not_gt h₁
      by_cases h₂ : x<k+s
      · simp [h₁,h₁',h₂,Nat.not_le.mpr h₂,Nat.cast_sub h₁']
      · simp [h₁,h₁',h₂,Nat.le_of_not_gt h₂]
  have hsiz : letsSize [expr W k s] ≤24 := by simp [letsSize,expr,size_geZ,size]
  have good : LetsOK [expr W k s] 1 := by
    intro j hj
    obtain rfl : j=0 := by simpa using hj
    exact keys W k s
  have E := letCirc_spec (by unfold W width; omega : 1≤W)
    (es:=[expr W k s]) (nIn:=1) good
    v (fun j _ => by change -(2:ℤ)^(W-1) ≤ (x:ℤ) ∧ (x:ℤ)<2^(W-1); omega)
    (show LetsIn W [expr W k s] v 1 from ⟨ar,trivial⟩)
  obtain ⟨wf,vr,sz⟩ := E
  simp only [Nat.one_mul] at wf vr
  have eq := vr 1 (by simp)
  rw [letsEval_cons,val] at eq
  refine ⟨wf,?_,eq⟩
  exact sz.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hsiz) 2).trans_eq (by ring))

end LinearQuerySynthesis.RandomSubcubic.FrontPermutation
