import LinearQuerySynthesis.RandomSubcubic.WiredTerminal
import LinearQuerySynthesis.SLBlock

/-! Weighted cumulative floors for the ordinary column's offset selector.
The public weight at flattened label (degree,output) is the degree. No
normalisation bound on the inputs is imposed, so overfilled tables follow
the same integer-floor arithmetic on rejected tapes. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumnFloor
open Exec SLC TermS
set_option maxHeartbeats 1100000

def sq (u : ℕ) : WExp := .mul (.var u) (.var u)
variable (α : ℕ → ℕ)

def acc : ℕ → WExp
  | 0 => .cst 0
  | k+1 => .add (acc k) (.mul (.cst (α k)) (.add (sq (2*k)) (sq (2*k+1))))
def term (Q E k : ℕ) : WExp := .sar (.mul (.cst Q) (acc α k)) (2*E+2)
def block (d Q E : ℕ) : List WExp := List.ofFn (fun i : Fin (d+1) => term α Q E i)

def mass (v : ℕ → ℤ) (E i : ℕ) : ℚ :=
  (α i:ℚ)*(((v (2*i):ℤ):ℚ)^2+((v (2*i+1):ℤ):ℚ)^2) / ((2:ℚ)^(2*E+2))

def signal (d E : ℕ) (v : ℕ → ℤ) := fun i : Fin d => mass α v E i

theorem mass_eq (v : ℕ → ℤ) (E i : ℕ) : mass α v E i =
    (α i:ℚ)*QC.normSq (⟨(v (2*i):ℚ)/2^E,(v (2*i+1):ℚ)/2^E⟩ : QC)/4 := by
  unfold mass QC.normSq
  rw [show (2:ℚ)^(2*E+2)=(2^E)^2*4 by rw [Nat.mul_comm 2 E,pow_add,pow_mul];norm_num]
  ring

theorem val (d Q E : ℕ) (v : ℕ → ℤ) {k : ℕ} (hk : k≤d) :
    (term α Q E k).eval v = ((cumF Q (signal α d E v) k : ℕ):ℤ) := by
  let p (k : ℕ) := ∑ i∈Finset.range k, α i*((v (2*i)).natAbs^2+(v (2*i+1)).natAbs^2)
  have hAcc (j : ℕ) : (acc α j).eval v=(p j:ℤ) := by
    induction j with
    | zero => simp [acc,WExp.eval,p]
    | succ j ih =>
      rw [acc,WExp.eval,ih]
      rw [show p (j+1)=p j+α j*((v (2*j)).natAbs^2+(v (2*j+1)).natAbs^2) from Finset.sum_range_succ ..]
      push_cast
      simp [sq,WExp.eval,←pow_two]
  have hcum : cumM (signal α d E v) k=(p k:ℚ)/((2:ℚ)^(2*E+2)) := by
    unfold cumM p
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h : i<d := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
    simp [msN,h,signal,mass,Nat.cast_natAbs,Int.cast_abs,sq_abs]
  have eqq : (Q:ℚ)*((p k:ℚ)/2^(2*E+2)) = ((Q*p k:ℕ):ℚ)/((2^(2*E+2):ℕ):ℚ) := by push_cast; ring
  simp only [term,WExp.eval,hAcc,cumF,hcum,eqq]
  rw [Int.natCast_floor_eq_floor (by positivity),Rat.floor_natCast_div_natCast]
  simp

theorem acc_vars {d k : ℕ} (hk : k≤d) : (acc α k).VarsLt (2*d) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have h₁ : 2*k<2*d := by omega
    have h₂ : 2*k+1<2*d := by omega
    exact ⟨ih (by omega),trivial,⟨h₁,h₁⟩,h₂,h₂⟩

theorem valid (d Q E : ℕ) : BlkOK (block α d Q E) (2*d) := by
  intro e he; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
  exact ⟨trivial,acc_vars α (by omega)⟩

theorem acc_mag {d A : ℕ} (ha : ∀ i<d,α i≤A) (B k : ℕ) (hk : k≤d) :
    (acc α k).mag (fun _ => B) ≤ k*(A*(B*B+B*B)) := by
  induction k with
  | zero => simp [acc,WExp.mag]
  | succ k ih =>
    simp only [acc,WExp.mag,sq,Int.natAbs_natCast,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_right _ (ha _ (by omega)))

def cap (d Q A B : ℕ) := (Q+1)*(d+1)*((A+1)*(B*B+B*B+1))
theorem safe_term (d Q E W A B : ℕ) (ha : ∀ i<d,α i≤A) (v : ℕ → ℤ) (hv : ∀ i<2*d, |v i|≤B)
    (hB : B<2^(W-1)) (hq : Q<2^(W-1)) (H : cap d Q A B<2^(W-1)) (k : Fin (d+1)) : (term α Q E k).AllIn W v := by
  let U := B*B+B*B
  have ab : A*U≤(A+1)*(U+1) := Nat.mul_le_mul (by omega) (by omega)
  have extra (k) (hk : k≤d+1) : k*(A*U)≤cap d Q A B := by
    have h1 : d+1≤(Q+1)*(d+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos Q)
    exact Nat.mul_le_mul (hk.trans h1) ab
  have small : (A+1)*(U+1)≤cap d Q A B := Nat.le_mul_of_pos_left _ (by positivity)
  have hA : A≤cap d Q A B := (Nat.le_succ A).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos U)).trans small)
  have hU : U≤cap d Q A B := (Nat.le_succ U).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos A)).trans small)
  have hAB : A*U<2^(W-1) := (show A*U≤cap d Q A B by simpa only [Nat.one_mul] using extra 1 (by omega)).trans_lt H
  have mo (k) (hk : k≤d) : (acc α k).MagOK (fun _ => B) W := by
    induction k with
    | zero => change 0<(2:ℕ)^_;positivity
    | succ k ih =>
      have one := ha k (by omega)
      refine ⟨ih (by omega),⟨?_,⟨⟨hB,hB,?_⟩,⟨hB,hB,?_⟩,?_⟩,?_⟩,?_⟩
      · simpa only [WExp.MagOK,Int.natAbs_natCast] using one.trans_lt (hA.trans_lt H)
      · change B*B<_; dsimp [U] at hU;omega
      · change B*B<_; dsimp [U] at hU;omega
      · exact hU.trans_lt H
      · change (α k:ℤ).natAbs*U<_
        simpa only [Int.natAbs_natCast] using (Nat.mul_le_mul_right U one).trans_lt hAB
      · have small := (extra (k+1) (by omega)).trans_lt H
        rw [Nat.succ_mul] at small
        exact (Nat.add_le_add (acc_mag α ha B k (by omega)) (by simpa only [WExp.mag,sq,Int.natAbs_natCast] using Nat.mul_le_mul_right U one)).trans_lt small
  have va : (term α Q E k).VarsLt (2*d) := ⟨trivial,acc_vars α (by omega)⟩
  apply WExp.allIn_of_magOK (B:=fun _ => B) hv va
  refine ⟨?_,mo k.val (by omega),?_⟩
  · exact hq
  · change (Q:ℤ).natAbs*((acc α k.val).mag _) < _
    simp only [Int.natAbs_natCast]
    have h₁ := Nat.mul_le_mul (Nat.le_succ Q) (acc_mag α ha B k (by omega))
    have h₂ : (Q+1)*(k.val*(A*U))≤cap d Q A B := by
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ k.isLt.le) ab
    exact (h₁.trans h₂).trans_lt H

theorem safe (d Q E W A B : ℕ) (ha : ∀ i<d,α i≤A) (v : ℕ → ℤ) (hv : ∀ i<2*d, |v i|≤B)
    (hB : B<2^(W-1)) (hq : Q<2^(W-1)) (H : cap d Q A B<2^(W-1)) : LetsIn W (block α d Q E) v (2*d) := by
  apply LetsIn_block _ _ _ _ (valid α d Q E)
  intro _ mem; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp mem
  exact safe_term α d Q E W A B ha v hv hB hq H k

private theorem term_size (Q E k : ℕ) : (term α Q E k).size=6*k+4 := by
  have h : (acc α k).size=6*k+1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [acc,WExp.size,sq,ih,Nat.mul_succ]
  simp [term,WExp.size,h];omega

def code (d Q E W : ℕ) := wcirc W (2*d) (letsProg (2*d) (block α d Q E))
def out (d Q E W k : ℕ) := wout W (2*d) (letsProg (2*d) (block α d Q E)) (letsReg (2*d) (block α d Q E) (2*d+k))

/-- Every addressable cumulative floor on the signed Gaussian column, with
the actual primitive gate list and a bound on all intermediate arithmetic. -/
theorem circuit (d Q E W A B : ℕ) (ha : ∀ i<d,α i≤A) (v : ℕ → ℤ) (hw : 1≤W) (hv : ∀ i<2*d, |v i|≤B)
    (hB : B<2^(W-1)) (hq : Q<2^(W-1))
    (H : cap d Q A B<2^(W-1)) :
    WF (2*d*W) (code α d Q E W) ∧
    (∀ k≤d, Holds (run (inBits W (2*d) v) (2*d*W) (code α d Q E W)) (out α d Q E W k) W
      ((cumF Q (signal α d E v) k:ℕ):ℤ)) ∧
    (code α d Q E W).length≤2+6*W^2*((d+1)*(6*d+4)) := by
  obtain ⟨wf,vals,len⟩ := letCirc_spec hw (valid α d Q E).letsOK v
    (fun i hi => WExp.inRange_of_abs (hv i hi) hB) (safe α d Q E W A B ha v hv hB hq H)
  have bl : (block α d Q E).length=d+1 := List.length_ofFn
  refine ⟨wf,?_,len.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)⟩
  · intro k hk
    have ik : k < (block α d Q E).length := by rw [bl];omega
    have atV := vals (2*d+k) (by omega)
    rw [letsEval_block _ _ _ (valid α d Q E),bEnv_at _ _ _ _ ik] at atV
    simpa only [out,code,block,List.getElem_ofFn,Fin.eta,val α d Q E v hk] using atV
  · unfold letsSize
    calc _ ≤ ((block α d Q E).map WExp.size).length*(6*d+4) := by
            apply List.sum_le_length_nsmul
            intro a ha
            obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
            obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
            rw [term_size];omega
         _ = _ := by simp [bl]

end LinearQuerySynthesis.RandomSubcubic.RecordColumnFloor
