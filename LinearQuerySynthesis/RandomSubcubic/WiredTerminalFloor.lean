import LinearQuerySynthesis.RandomSubcubic.WiredTerminal
import LinearQuerySynthesis.SLBlock

/-! Standalone primitive Boolean module for all d+1 terminal cumulative floors
from a selected dyadic column. The independent prefix expressions are quadratic
in the fixed leaf cutoff d. They do not iterate over Q, the precision grid. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredTerminalFloor
open Exec SLC TermS
set_option maxHeartbeats 1100000

def sq (u : ℕ) : WExp := .mul (.var u) (.var u)
def acc : ℕ → WExp
  | 0 => .cst 0
  | k+1 => .add (acc k) (.add (sq (2*k)) (sq (2*k+1)))
def term (Q E k : ℕ) : WExp := .sar (.mul (.cst Q) (acc k)) (2*E+2)
def block (d Q E : ℕ) : List WExp := List.ofFn (fun i : Fin (d+1) => term Q E i)

def mass (v : ℕ → ℤ) (E i : ℕ) : ℚ :=
  (((v (2*i):ℤ):ℚ)^2+((v (2*i+1):ℤ):ℚ)^2) / ((2:ℚ)^(2*E+2))

def signal (d E : ℕ) (v : ℕ → ℤ) := fun i : Fin d => mass v E i

theorem mass_eq (v : ℕ → ℤ) (E i : ℕ) : mass v E i =
    QC.normSq (⟨(v (2*i):ℚ)/2^E,(v (2*i+1):ℚ)/2^E⟩ : QC)/4 := by
  unfold mass QC.normSq
  rw [show (2:ℚ)^(2*E+2)=(2^E)^2*4 by rw [Nat.mul_comm 2 E,pow_add,pow_mul];norm_num]
  ring

theorem val (d Q E : ℕ) (v : ℕ → ℤ) {k : ℕ} (hk : k≤d) :
    (term Q E k).eval v = ((cumF Q (signal d E v) k : ℕ):ℤ) := by
  let p (k : ℕ) := ∑ i∈Finset.range k, ((v (2*i)).natAbs^2+(v (2*i+1)).natAbs^2)
  have hAcc (j : ℕ) : (acc j).eval v=(p j:ℤ) := by
    induction j with
    | zero => simp [acc,WExp.eval,p]
    | succ j ih =>
      rw [acc,WExp.eval,ih]
      rw [show p (j+1)=p j+((v (2*j)).natAbs^2+(v (2*j+1)).natAbs^2) from Finset.sum_range_succ ..]
      push_cast
      simp [sq,WExp.eval,←pow_two]
  have hcum : cumM (signal d E v) k=(p k:ℚ)/((2:ℚ)^(2*E+2)) := by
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

theorem acc_vars {d k : ℕ} (hk : k≤d) : (acc k).VarsLt (2*d) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have h₁ : 2*k<2*d := by omega
    have h₂ : 2*k+1<2*d := by omega
    exact ⟨ih (by omega),⟨h₁,h₁⟩,h₂,h₂⟩

theorem valid (d Q E : ℕ) : BlkOK (block d Q E) (2*d) := by
  intro e he; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
  exact ⟨trivial,acc_vars (by omega)⟩

theorem acc_mag (k B : ℕ) : (acc k).mag (fun _ => B) = k*(B*B+B*B) := by
  induction k with
  | zero => simp [acc,WExp.mag]
  | succ k ih => simp [acc,WExp.mag,sq,ih,Nat.succ_mul]

theorem safe (d Q E W B : ℕ) (v : ℕ → ℤ) (hv : ∀ i<2*d, |v i|≤B)
    (hB : B<2^(W-1)) (hq : Q<2^(W-1))
    (H : (Q+1)*((d+1)*(B*B+B*B))<2^(W-1)) : LetsIn W (block d Q E) v (2*d) := by
  let cap := (d+1)*(B*B+B*B)
  have caplt : cap<2^(W-1) := (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q)).trans_lt H
  have ha (k : ℕ) (hk : k≤d+1) : k*(B*B+B*B)≤cap := Nat.mul_le_mul_right _ hk
  have one := ha 1 (by omega)
  simp only [Nat.one_mul] at one
  have one' : B*B<2^(W-1) := by omega
  have accOK (k : ℕ) (hk : k≤d+1) : (acc k).MagOK (fun _ => B) W := by
    induction k with
    | zero => change (0:ℕ)<_; positivity
    | succ k ih =>
      have small := (ha (k+1) hk).trans_lt caplt
      rw [Nat.succ_mul] at small
      refine ⟨ih (by omega),⟨⟨hB,hB,one'⟩,⟨hB,hB,one'⟩,one.trans_lt caplt⟩,?_⟩
      change (acc k).mag _ + (B*B+B*B) < _
      rwa [acc_mag]
  apply LetsIn_block _ _ _ _ (valid d Q E)
  intro a ha'
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha'
  have va : (term Q E k).VarsLt (2*d) := ⟨trivial,acc_vars (by omega)⟩
  apply WExp.allIn_of_magOK (B:=fun _ => B) hv va
  have hK : k.val≤d+1 := k.isLt.le
  refine ⟨?_,accOK k hK,?_⟩
  · exact hq
  · change (Q:ℤ).natAbs*((acc k.val).mag _) < _
    simp only [Int.natAbs_natCast,acc_mag]
    exact (Nat.mul_le_mul (Nat.le_succ Q) (ha k hK)).trans_lt H

private theorem term_size (Q E k : ℕ) : (term Q E k).size=4*k+4 := by
  have h : (acc k).size=4*k+1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [acc,WExp.size,sq,ih,Nat.mul_succ]
  simp [term,WExp.size,h];omega

def code (d Q E W : ℕ) := wcirc W (2*d) (letsProg (2*d) (block d Q E))
def out (d Q E W k : ℕ) := wout W (2*d) (letsProg (2*d) (block d Q E)) (letsReg (2*d) (block d Q E) (2*d+k))

/-- Every addressable cumulative floor on the signed Gaussian column, with
the actual primitive gate list and a bound on all intermediate arithmetic. -/
theorem circuit (d Q E W B : ℕ) (v : ℕ → ℤ) (hw : 1≤W) (hv : ∀ i<2*d, |v i|≤B)
    (hB : B<2^(W-1)) (hq : Q<2^(W-1))
    (H : (Q+1)*((d+1)*(B*B+B*B))<2^(W-1)) :
    WF (2*d*W) (code d Q E W) ∧
    (∀ k≤d, Holds (run (inBits W (2*d) v) (2*d*W) (code d Q E W)) (out d Q E W k) W
      ((cumF Q (signal d E v) k:ℕ):ℤ)) ∧
    (code d Q E W).length≤2+6*W^2*((d+1)*(4*d+4)) := by
  obtain ⟨wf,vals,len⟩ := letCirc_spec hw (valid d Q E).letsOK v
    (fun i hi => WExp.inRange_of_abs (hv i hi) hB) (safe d Q E W B v hv hB hq H)
  have bl : (block d Q E).length=d+1 := List.length_ofFn
  refine ⟨wf,?_,len.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)⟩
  · intro k hk
    have ik : k < (block d Q E).length := by rw [bl];omega
    have atV := vals (2*d+k) (by omega)
    rw [letsEval_block _ _ _ (valid d Q E),bEnv_at _ _ _ _ ik] at atV
    simpa only [out,code,block,List.getElem_ofFn,Fin.eta,val d Q E v hk] using atV
  · unfold letsSize
    calc _ ≤ ((block d Q E).map WExp.size).length*(4*d+4) := by
            apply List.sum_le_length_nsmul
            intro a ha
            obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
            obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
            rw [term_size];omega
         _ = _ := by simp [bl]

end LinearQuerySynthesis.RandomSubcubic.WiredTerminalFloor
