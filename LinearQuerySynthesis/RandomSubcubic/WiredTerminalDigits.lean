import LinearQuerySynthesis.RandomSubcubic.WiredTerminal
import LinearQuerySynthesis.RandomSubcubic.SignedDivision

/-! Mixed-radix terminal output for bounded raw left, length and phase
words, even if the cumulative column mass exceeds Q. Constant divisions
use a precomputed reciprocal with a proved signed guard width. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredTerminalDigits
open SLC Exec TermS WiredTerminal
set_option maxHeartbeats 1100000

def remE (a m i : ℕ) : WExp := .sub (.var i) (.mul (.cst m) (SignedDivision.divExpr a m i))
def expression (a Q B : ℕ) : WExp :=
  .add (remE a B 2) (.mul (.cst B) (.add (remE a (Q+1) 1) (.mul (.cst (Q+1)) (remE a (Q+1) 0))))

theorem rem_value {a m : ℕ} (ha : 0<a) (hm : 0<m) (hm' : m≤2^a)
    (x : ℕ → ℕ) (i : ℕ) (hx : x i≤2^a) :
    let v := fun j => (x j:ℤ)
    (remE a m i).AllIn (SignedDivision.width a) v ∧ (remE a m i).eval v=((x i%m:ℕ):ℤ) := by
  dsimp only
  obtain ⟨ok,val⟩ := SignedDivision.local_spec ha hm hm' (fun j => (x j:ℤ)) i (by simpa using hx)
  have cap : 2^a<2^(SignedDivision.width a-1) := Nat.pow_lt_pow_right (by decide) (by unfold SignedDivision.width;omega)
  have small (y : ℕ) (hy : y≤2^a) : InRange (SignedDivision.width a) (y:ℤ) :=
    WExp.inRange_of_abs (m:=y) (by simp) (hy.trans_lt cap)
  have hp : m*(x i /m)≤2^a := (Nat.mul_div_le (x i) m).trans hx
  have heq : (remE a m i).eval (fun j => (x j:ℤ)) = ((x i%m:ℕ):ℤ) := by
    simp only [remE,WExp.eval,val,Int.natCast_emod]
    exact (Int.emod_def ..).symm
  refine ⟨⟨small _ hx,⟨small _ hm',ok,?_⟩,?_⟩,heq⟩
  · rw [show (SignedDivision.divExpr a m i).eval (fun j => (x j:ℤ)) = ((x i/m:ℕ):ℤ) from val]
    exact_mod_cast small _ hp
  · change InRange _ ((remE a m i).eval _)
    rw [heq]; exact small _ ((Nat.mod_le ..).trans hx)

private theorem radix_value {a Q B : ℕ} (ha : 0<a) (hQ : Q+1≤2^a) (hB₀ : 0<B) (hB : B≤2^a)
    (x : ℕ → ℕ) (hx : ∀ i<3, x i≤2^a) :
    let v := fun i => (x i:ℤ)
    (expression a Q B).AllIn (SignedDivision.width a) v ∧
    (expression a Q B).eval v=(recIdx Q B (x 0%(Q+1)) (x 1%(Q+1)) (x 2%B):ℕ) := by
  dsimp only
  obtain ⟨h₀,e₀⟩ := rem_value ha (Nat.zero_lt_succ Q) hQ x 0 (hx 0 (by decide))
  obtain ⟨h₁,e₁⟩ := rem_value ha (Nat.zero_lt_succ Q) hQ x 1 (hx 1 (by decide))
  obtain ⟨h₂,e₂⟩ := rem_value ha hB₀ hB x 2 (hx 2 (by decide))
  let b := 2^a
  have hb : 2≤b := by change 2^1 ≤ (2:ℕ)^a; exact Nat.pow_le_pow_right (by decide) ha
  have base : b^5 < 2^(SignedDivision.width a-1) := by
    dsimp [b,SignedDivision.width]
    rw [←pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have sb (z j : ℕ) (hj : j≤5) (hz : z≤b^j) : InRange (SignedDivision.width a) (z:ℤ) :=
    WExp.inRange_of_abs (m:=z) (by simp) (hz.trans_lt ((Nat.pow_le_pow_right (by omega) hj).trans_lt base))
  let l := x 0%(Q+1)
  let s := x 1%(Q+1)
  let p := x 2%B
  have hl : l≤b := ((Nat.mod_lt _ (Nat.zero_lt_succ Q)).le).trans hQ
  have hs : s≤b := ((Nat.mod_lt _ (Nat.zero_lt_succ Q)).le).trans hQ
  have hp : p≤b := ((Nat.mod_lt _ hB₀).le).trans hB
  have h₃ : (Q+1)*l≤b^2 := by simpa only [pow_two] using Nat.mul_le_mul hQ hl
  have h₄ : s+(Q+1)*l≤b^3 := by calc
    _ ≤ b^2+b^2 := Nat.add_le_add (hs.trans (by simpa using (Nat.pow_le_pow_right (by omega : 0<b) (by decide : 1≤2)))) h₃
    _ ≤ _ := by rw [pow_succ,←Nat.mul_two]; exact Nat.mul_le_mul_left _ hb
  have h₅ : B*(s+(Q+1)*l)≤b^4 := by simpa only [pow_succ',Nat.reduceAdd] using Nat.mul_le_mul hB h₄
  have h₆ : p+B*(s+(Q+1)*l)≤b^5 := by calc
    _ ≤ b^4+b^4 := Nat.add_le_add (hp.trans (by simpa using (Nat.pow_le_pow_right (by omega : 0<b) (by decide : 1≤4)))) h₅
    _ ≤ _ := by rw [pow_succ,←Nat.mul_two]; exact Nat.mul_le_mul_left _ hb
  have eq : (expression a Q B).eval (fun j => (x j:ℤ)) = ((p+B*(s+(Q+1)*l):ℕ):ℤ) := by
    simp only [expression,WExp.eval,e₀,e₁,e₂]; push_cast; rfl
  refine ⟨⟨h₂,⟨?_,⟨h₁,⟨?_,h₀,?_⟩,?_⟩,?_⟩,?_⟩,eq⟩
  · exact sb B 1 (by decide) (by simpa using hB)
  · exact sb (Q+1) 1 (by decide) (by simpa using hQ)
  · simp only [WExp.eval,e₀]; exact_mod_cast sb _ 2 (by decide) h₃
  · simp only [WExp.eval,e₀,e₁];exact_mod_cast sb _ 3 (by decide) h₄
  · simp only [WExp.eval,e₀,e₁];exact_mod_cast sb _ 4 (by decide) h₅
  · change InRange _ ((expression a Q B).eval _);rw [eq];exact sb _ 5 le_rfl h₆

private theorem size (a Q B : ℕ) : (expression a Q B).size=36 := by rfl

def gates (a Q B : ℕ) := wcirc (SignedDivision.width a) 3 (letsProg 3 [expression a Q B])
def out (a Q B : ℕ) :=
  wout (SignedDivision.width a) 3 (letsProg 3 [expression a Q B]) (letsReg 3 [expression a Q B] 3)

theorem circuit {a Q B : ℕ} (ha : 0<a) (hQ : Q+1≤2^a) (hB₀ : 0<B) (hB : B≤2^a)
    (x : ℕ → ℕ) (hx : ∀ i<3,x i≤2^a) :
    let W := SignedDivision.width a
    let g := gates a Q B
    WF (3*W) g ∧ g.length≤2+6*W^2*36 ∧
    Holds (run (inBits W 3 (fun j => (x j:ℤ))) (3*W) g) (out a Q B) W
      (recIdx Q B (x 0%(Q+1)) (x 1%(Q+1)) (x 2%B):ℕ) := by
  let e := expression a Q B
  have vars (i : ℕ) (hi : i<3) (m : ℕ) : (remE a m i).VarsLt 3 :=
    ⟨hi,trivial,WExp.varsLt_divE (e:=.var i) hi ..⟩
  have ok : LetsOK [e] 3 := by
    apply BlkOK.letsOK
    intro f hf; simp only [List.mem_singleton] at hf;subst f
    exact ⟨vars 2 (by decide) _,trivial,vars 1 (by decide) _,trivial,vars 0 (by decide) _⟩
  obtain ⟨si,sv⟩ := radix_value ha hQ hB₀ hB x hx
  have cap : 2^a<2^(SignedDivision.width a-1) := Nat.pow_lt_pow_right (by decide) (by unfold SignedDivision.width;omega)
  obtain ⟨wf,vals,length⟩ := letCirc_spec (by unfold SignedDivision.width;omega : 1≤SignedDivision.width a) ok
    (fun i => (x i:ℤ)) (fun i hi => WExp.inRange_of_abs (by simpa using (show ((x i:ℤ)≤(2^a:ℕ)) by exact_mod_cast hx i hi)) cap)
    (by exact ⟨si,trivial⟩)
  refine ⟨wf,?_,?_⟩
  · simpa only [gates,e,letsSize,List.map_singleton,List.sum_singleton,size] using length
  · have v := vals 3 (by simp)
    simpa only [gates,out,e,letsEval,Function.update_self,sv] using v

end LinearQuerySynthesis.RandomSubcubic.WiredTerminalDigits
