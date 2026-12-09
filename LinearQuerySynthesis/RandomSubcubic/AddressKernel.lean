import LinearQuerySynthesis.RandomSubcubic.SignedDivision
import LinearQuerySynthesis.RandomSubcubic.OracleRecords
import LinearQuerySynthesis.RandomSubcubic.PhysicalEmission

/-! Count the bounded-fan-in gate list for decoding the mixed-radix address.
An address need not encode a valid tag. Its data-register coordinate is
deliberately ignored, as in oracleN. All four expressions are shared lets. -/
namespace LinearQuerySynthesis.RandomSubcubic.AddressKernel
open SLC OracleRecords

def program (d span R tags : ℕ) : List WExp :=
  [SignedDivision.divExpr d span 0, SignedDivision.divExpr d R 0,
   .sub (.var 0) (.mul (.var 2) (.cst R)),
   WExp.geZ (SignedDivision.width d) (.sub (.cst (tags-1 : ℕ)) (.var 1))]

def gates (d span R tags : ℕ) := wcirc (SignedDivision.width d) 1 (letsProg 1 (program d span R tags))
def output (d span R tags t : ℕ) :=
  let p := program d span R tags
  wout (SignedDivision.width d) 1 (letsProg 1 p) (letsReg 1 p t)

private theorem ok (d span R tags : ℕ) : LetsOK (program d span R tags) 1 := by
  intro j hj
  have lim : j < 4 := hj
  interval_cases j
  · exact WExp.varsLt_divE (e:=.var 0) (by decide : 0<1) _ _ _
  · exact WExp.varsLt_divE (e:=.var 0) (by decide : 0<2) _ _ _
  · exact ⟨show 0<3 by decide,show 2<3 by decide,trivial⟩
  · exact WExp.varsLt_geZ ⟨trivial,show 1<4 by decide⟩

theorem source_size (d span R tags : ℕ) : letsSize (program d span R tags) = 22 := by
  simp [program,letsSize,SignedDivision.divExpr,WExp.size_divE,WExp.size_geZ,WExp.size]

/-- The three reported fields, from one packed nonnegative input. Constants
and numerical bounds are independent of whether the particular tag is live. -/
theorem spec {d span R tags v : ℕ} (hd : 0<d) (hs : 0<span) (hr : 0<R) (ht : 0<tags)
    (hsb : span≤2^d) (hrb : R≤2^d) (htb : tags≤2^d) (hv : v≤2^d) :
    let W := SignedDivision.width d
    let gs := gates d span R tags
    let w := run (inBits W 1 (fun _ => (v:ℤ))) W gs
    WF W gs ∧ gs.length ≤ 2+132*W^2 ∧
      Holds w (output d span R tags 1) W (v/span : ℕ) ∧
      Holds w (output d span R tags 3) W (v%R : ℕ) ∧
      Holds w (output d span R tags 4) W (if v/span < tags then 1 else 0) := by
  let W := SignedDivision.width d
  let p := program d span R tags
  let x : ℕ → ℤ := fun _ => v
  let F := letsEval p x 1
  have plen : p.length=4 := rfl
  have h0 : F 0 = (v:ℤ) := letsEval_lt p x 1 (by decide : 0<1)
  have hab : (F 0).natAbs ≤ 2^d := by simpa [h0] using hv
  have h1 := SignedDivision.local_spec hd hs hsb F 0 hab
  have h2 := SignedDivision.local_spec hd hr hrb F 0 hab
  have fx := letsEval_fix p x 1 (ok d span R tags)
  have f1 : F 1 = (v/span : ℕ) := by
    have h := fx 0 (by omega)
    change F 1 = (SignedDivision.divExpr d span 0).eval F at h
    rw [h,h1.2,h0]; rfl
  have f2 : F 2 = (v/R : ℕ) := by
    have h := fx 1 (by omega)
    change F 2 = (SignedDivision.divExpr d R 0).eval F at h
    rw [h,h2.2,h0]; rfl
  have vr : (v/R)*R ≤ v := Nat.div_mul_le_self _ _
  have ee : (v:ℤ)-(v/R:ℕ)*(R:ℤ) = (v%R:ℕ) := by
    have e := Nat.div_add_mod' v R
    have e' : ((v/R:ℕ):ℤ)*R+(v%R:ℕ) = v := by exact_mod_cast e
    linarith
  have big : (2:ℤ) * (2:ℤ)^d < (2:ℤ)^(W-1) := by
    rw [←pow_succ']
    apply pow_lt_pow_right₀ (by norm_num)
    dsimp [W,SignedDivision.width]; omega
  have inr {a : ℤ} (ha : -(2:ℤ)^d ≤ a) (hb : a ≤ 2^d) : InRange W a := by
    have hp : 0<(2:ℤ)^d := by positivity
    constructor <;> linarith
  have hx : (v:ℤ) ≤ 2^d := by exact_mod_cast hv
  have hq : ((v/span : ℕ):ℤ) ≤ 2^d := by exact_mod_cast (Nat.div_le_self v span).trans hv
  have hqb : ((v/R : ℕ):ℤ) ≤ 2^d := by exact_mod_cast (Nat.div_le_self v R).trans hv
  have hp : ((v/R:ℕ):ℤ)*(R:ℤ) ≤ 2^d := by exact_mod_cast vr.trans hv
  have hR : (R:ℤ) ≤ 2^d := by exact_mod_cast hrb
  have ht' : ((tags-1:ℕ):ℤ) ≤ 2^d := by exact_mod_cast (Nat.sub_le tags 1).trans htb
  have hsub : InRange W (((tags-1:ℕ):ℤ) - (v/span:ℕ)) := inr (by linarith only [hq, Nat.cast_nonneg (α:=ℤ) (tags-1)]) (by linarith only [ht', Nat.cast_nonneg (α:=ℤ) (v/span)])
  have f3 : F 3 = (v%R:ℕ) := by
    have h := fx 2 (by omega)
    change F 3 = F 0-F 2*(R:ℤ) at h
    rw [h,h0,f2,ee]
  let flag : ℤ := if v/span < tags then 1 else 0
  let test : WExp := .sub (.cst (tags-1 : ℕ)) (.var 1)
  have ts : test.eval F = ((tags-1:ℕ):ℤ) - (v/span:ℕ) := by simp [test,WExp.eval,f1]
  have tr : InRange W (test.eval F) := ts ▸ hsub
  have ft : (WExp.geZ W test).eval F = flag := by
    rw [WExp.eval_geZ F test tr,ts]
    unfold flag
    split <;> split <;> omega
  have f4 : F 4 = flag := (fx 3 (by omega)).trans ft
  have small (v : ℕ) (b : v ≤ 2^d) : InRange W (v:ℤ) :=
    inr ((neg_nonpos.mpr (show (0:ℤ) ≤ 2^d by positivity)).trans (Nat.cast_nonneg _)) (by exact_mod_cast b)
  have hlets := LetsIn_of_fix W p x 1 (ok d span R tags) (fun j hj => by
    change (p[j]).AllIn W F
    have lim : j<4 := hj
    interval_cases j
    · exact h1.1
    · exact h2.1
    · change InRange W (F 0) ∧ (InRange W (F 2) ∧ InRange W (R:ℤ) ∧ InRange W (F 2*(R:ℤ))) ∧ InRange W (F 0 - F 2*(R:ℤ))
      rw [h0,f2,ee]
      exact ⟨small _ hv,⟨small _ ((Nat.div_le_self ..).trans hv),small _ hrb,inr ((neg_nonpos.mpr (show (0:ℤ) ≤ 2^d by positivity)).trans (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hp⟩,
        small _ ((Nat.mod_le ..).trans hv)⟩
    · change InRange W (1:ℤ) ∧ ((InRange W ((tags-1:ℕ):ℤ) ∧ InRange W (F 1) ∧ InRange W (test.eval F)) ∧ InRange W (test.eval F / 2^(W-1))) ∧ InRange W ((WExp.geZ W test).eval F)
      have one := small 1 (Nat.one_le_two_pow)
      have zero := small 0 (Nat.zero_le _)
      simp only [Nat.cast_one,Nat.cast_zero] at one zero
      have sg := WExp.geZ_val tr
      change (1:ℤ) + test.eval F / 2^(W-1) = _ at sg
      refine ⟨one,⟨⟨small _ ((Nat.sub_le ..).trans htb), f1 ▸ small _ ((Nat.div_le_self ..).trans hv),tr⟩,?_⟩,?_⟩
      · split at sg
        · simpa [show test.eval F / 2^(W-1)=0 by omega] using zero
        · rw [show test.eval F / 2^(W-1)= -1 by omega]; exact inr (neg_le_neg (one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2))) ((by norm_num : (-1:ℤ)≤0).trans (by positivity))
      · rw [ft]; unfold flag; split <;> assumption)
  obtain ⟨wf,out,size⟩ := letCirc_spec (show 1≤W by dsimp [W,SignedDivision.width]; omega) (ok d span R tags) x (fun _ _ => small _ hv) hlets
  rw [source_size] at size
  change WF W (wcirc W 1 (letsProg 1 p)) ∧ _ ∧ _ ∧ _ ∧ _
  simp only [Nat.one_mul] at wf out
  refine ⟨wf,by simpa only [gates,show 6*W^2*22=132*W^2 by ring] using size,?_,?_,?_⟩
  · have hh := out 1 (by change 1<5; decide)
    change Holds _ _ W (F 1) at hh
    rw [f1] at hh
    exact hh
  · have hh := out 3 (by change 3<5; decide)
    change Holds _ _ W (F 3) at hh
    rw [f3] at hh
    exact hh
  · have hh := out 4 (by change 4<5; decide)
    change Holds _ _ W (F 4) at hh
    rw [f4] at hh
    exact hh

end LinearQuerySynthesis.RandomSubcubic.AddressKernel
