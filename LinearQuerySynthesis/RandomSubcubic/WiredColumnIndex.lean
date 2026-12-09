import LinearQuerySynthesis.RandomSubcubic.ColumnCache
import LinearQuerySynthesis.RandomSubcubic.AddressKernel
/-! A column's internal row index lives on input wires. There is one copy of
the selected-row computation: the diagonal phases are masked to build its
initial row. The circuit enumerates only the s entries of the input row,
not the possible starting points of subsequent row-matrix products. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredColumnIndex
open SLC WExp Exec Matrix ColumnCache

def width (m : ℕ) := 3*m+8
def count (s : ℕ) := 2*s
def source (s : ℕ) := 1+count s
/-- Wire word 0 is the live i; input j+1 is the real or imaginary part
of the diagonal at floor(j/2). The sign test is one exactly at equality. -/
def cell (W j : ℕ) : WExp :=
  let diff : WExp := .sub (.var 0) (.cst (j/2:ℕ))
  .mul (geZ W (.sub (.cst 0) (.mul diff diff))) (.var (j+1))
def prog (s W : ℕ) := (List.range (count s)).map (cell W)
def gates (s m : ℕ) := wcirc (width m) (source s) (letsProg (source s) (prog s (width m)))
def part (s m j : ℕ) := wout (width m) (source s) (letsProg (source s) (prog s (width m)))
  (letsReg (source s) (prog s (width m)) (source s+j))

private theorem cap (m : ℕ) :
    1+(2*2^m)*(2*2^m) < (2:ℕ)^(width m-1) ∧
    (1+(2*2^m)*(2*2^m))*2^m < (2:ℕ)^(width m-1) := by
  have e : width m-1=m*3+7 := by unfold width; omega
  rw [e,pow_add,pow_mul]
  have A := Nat.one_le_two_pow (n:=m)
  have AB : 2^m≤(2:ℕ)^m*2^m := Nat.le_mul_of_pos_right _ A
  have AC : (2:ℕ)^m*2^m≤2^m*2^m*2^m := Nat.le_mul_of_pos_right _ A
  constructor <;> nlinarith only [A,AB,AC]

private theorem cell_ok {s m j : ℕ} (hs : s≤2^m) (hj : j<count s) :
    (cell (width m) j).MagOK (fun _ => 2^m) (width m) := by
  have h : j/2≤2^m := (show j/2<s by unfold count at hj; omega).le.trans hs
  have v := cap m
  have m₂ := Nat.mul_le_mul (show 2^m+j/2≤2*2^m by omega) (show 2^m+j/2≤2*2^m by omega)
  have m₃ := Nat.mul_le_mul_right (2^m) (show 1+(2^m+j/2)*(2^m+j/2)≤1+(2*2^m)*(2*2^m) by omega)
  have a := Nat.one_le_two_pow (n:=m)
  have d : 2*2^m≤(2*2^m)*(2*2^m) := Nat.le_mul_of_pos_right _ (by omega)
  simp only [cell,geZ,MagOK,mag,Int.natAbs_natCast,Int.natAbs_zero,Int.natAbs_one,Nat.zero_add]
  repeat' apply And.intro
  all_goals omega

private theorem vars {s W j : ℕ} (h : j<count s) : (cell W j).VarsLt (source s) := by
  have jv : j+1<1+count s := by omega
  have zv : 0<1+count s := by omega
  simp [cell,geZ,VarsLt,source,jv,zv]

theorem live {s m i : ℕ} (hs : s≤2^m) (v : ℕ → ℤ) (h0 : v 0=i)
    (hv : ∀ j<source s, |v j|≤((2^m:ℕ):ℤ)) :
    let W := width m
    let mem := run (inBits W (source s) v) (source s*W) (gates s m)
    WF (source s*W) (gates s m) ∧ (gates s m).length ≤ 2+120*W^2*(count s) ∧
    ∀ j<count s, Holds mem (part s m j) W (if i=j/2 then v (j+1) else 0) := by
  let W := width m
  let es := prog s W
  let F := letsEval es v (source s)
  have len : es.length=count s := by simp [es,prog]
  have atj (j) (hj : j<es.length) : es[j]=cell W j := by simp [es,prog]
  have ok : LetsOK es (source s) := fun j hj => by
    rw [atj j hj]
    exact VarsLt.mono (Nat.le_add_right _ _) (vars (len ▸ hj))
  have bounds (j) (hj : j<source s) : |F j|≤((2^m:ℕ):ℤ) := by
    rw [show F j=v j from letsEval_lt es v (source s) hj]; exact hv j hj
  have fine (j) (hj : j<count s) : (cell W j).AllIn W F :=
    allIn_of_magOK bounds (vars hj) (cell_ok hs hj)
  have hsiz : letsSize es=11*(count s) := by
    unfold letsSize; simp [es,prog, List.map_map,Function.comp_def,cell,size_geZ,size,Nat.mul_comm]
  have top := cap m
  have max : (2:ℕ)^m<2^(W-1) := by
    have f : (2:ℕ)^m ≤ (1+(2*2^m)*(2*2^m))*2^m := Nat.le_mul_of_pos_left _ (by omega)
    exact f.trans_lt top.2
  have hIn (j) (hj : j<source s) : InRange W (v j) := inRange_of_abs (hv j hj) max
  have E := letCirc_spec (by unfold W width; omega : 1≤W) ok v hIn
    (LetsIn_of_fix W es v (source s) ok (fun j hj => by rw [atj j hj]; exact fine j (len ▸ hj)))
  obtain ⟨wf,vr,sz⟩ := E
  refine ⟨wf,?_,?_⟩
  · rw [hsiz] at sz
    apply sz.trans
    nlinarith only [Nat.zero_le (W^2*count s)]
  · intro j hj
    have vo := vr (source s+j) (by omega)
    have get := letsEval_fix es v (source s) ok j (len.symm ▸ hj)
    rw [atj] at get
    change F (source s+j)=(cell W j).eval F at get
    change Holds _ _ W (F (source s+j)) at vo
    rw [get] at vo
    have ar := fine j hj
    let diff : WExp := .sub (.var 0) (.cst (j/2:ℕ))
    let negSq : WExp := .sub (.cst 0) (.mul diff diff)
    have qr : InRange W (negSq.eval F) := ar.1.2.1.1.2.2
    have fo : F 0=i := (letsEval_lt es v (source s) (by unfold source; omega)).trans h0
    have fj : F (j+1)=v (j+1) := letsEval_lt _ _ _ (by unfold source; omega)
    have r : (cell W j).eval F = if i=j/2 then v (j+1) else 0 := by
      change (geZ W negSq).eval F * F (j+1)=_
      rw [eval_geZ F _ qr]
      simp only [negSq,diff,eval,fo,fj,zero_sub]
      by_cases h : i=j/2
      · simp [h]
      · have hn : ((i:ℤ) - (j/2:ℕ)) ≠ 0 := by omega
        have pp := sq_pos_of_ne_zero hn
        rw [pow_two] at pp
        have nn := neg_lt_zero.mpr pp
        rw [ite_eq_right nn.not_ge,ite_eq_right h,zero_mul]
    rw [r] at vo
    exact vo

/-- The values on the output wires, as the one live input row to the cache. -/
def seed {s : ℕ} (Z : QArr s s) (i : ℕ) : QArr 1 s :=
  QArr.ofMat (Matrix.of fun _ j => if i=j.val then Z.get j j else 0)

/-- The loop owns a single row bank and no copy indexed by the live input i. -/
def fromRow {s k : ℕ} (b : ℕ) (initial : QArr 1 s) (X : QArr s s) (Ct : QArr s k) :
    ℕ → Cnt (QArr 1 s × List (QArr 1 k))
  | 0 => ⟨(initial,[]),0⟩
  | l+1 =>
    let r := fromRow b initial X Ct l
    let v := pathOutC b r.val.1 Ct
    let prod := mulRC r.val.1.get X.get
    let next := rndRC b prod.val
    ⟨(QArr.ofMat next.val,v.val::r.val.2),r.cost+prod.cost+next.cost+v.cost⟩

theorem seed_eq {s K L : ℕ} (bz P : ℕ) (z : Grid (2^K) L) (i : Fin s) :
    seed (phaseQ bz K P z) i = QArr.ofMat (Matrix.of fun (_ : Fin 1) j => (phaseQ (s:=s) bz K P z).get i j) := by
  apply congrArg QArr.ofMat
  apply Matrix.ext
  intro a j
  by_cases e : i=j
  · simp [e]
  · have ne : i.val≠j.val := fun h => e (Fin.ext h)
    simp [phaseQ,diagonal_apply_ne _ e,Matrix.of_apply,ne]

/-- Equality includes the actual row-loop cost, not merely the output.
In particular the published row-loop bound is incurred once. -/
theorem from_one {s k K L : ℕ} (b bz P : ℕ) (z : Grid (2^K) L) (i : Fin s)
    (X : QArr s s) (Ct : QArr s k) (l : ℕ) :
    fromRow b (seed (phaseQ bz K P z) i) X Ct l=rows b (phaseQ bz K P z) X Ct i l := by
  induction l with
  | zero => rw [seed_eq]; rfl
  | succ l ih => simp only [fromRow,rows,ih]

/-- The same costed seed circuit for every legal live row index. The
component encoder can be either signed dyadic mantissa, at any precision. -/
theorem seed_circuit {s m : ℕ} (i : Fin s) (Z : QArr s s)
    (partOf : Fin 2 → QC → ℤ) (hc : ∀ a,partOf a 0=0)
    (v : ℕ → ℤ) (hz : v 0=i) (hs : s≤2^m) (hv : ∀ j<source s, |v j|≤((2^m:ℕ):ℤ))
    (hd : ∀ (j : Fin s) (a : Fin 2),v (2*j.val+a.val+1)=partOf a (Z.get j j)) :
    let W := width m
    let mem := run (inBits W (source s) v) (source s*W) (gates s m)
    WF (source s*W) (gates s m) ∧ (gates s m).length ≤ 2+120*W^2*count s ∧
    ∀ j : Fin s, ∀ a : Fin 2, Holds mem (part s m (2*j.val+a.val)) W (partOf a ((seed Z i).get 0 j)) := by
  obtain ⟨wf,sz,out⟩ := live hs v hz hv
  refine ⟨wf,sz,?_⟩
  intro j a
  have lj := j.isLt
  have la := a.isLt
  have o := out (2*j.val+a.val) (by unfold count; omega)
  rw [show (2*j.val+a.val)/2=j.val by omega,hd] at o
  simp only [seed,QArr.get_ofMat,Matrix.of_apply]
  by_cases eq : i.val=j.val
  · simpa only [ite_eq_left eq] using o
  · simpa only [ite_eq_right eq,hc] using o

end LinearQuerySynthesis.RandomSubcubic.WiredColumnIndex
