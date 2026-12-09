import LinearQuerySynthesis.RandomSubcubic.RecordColumnFloor
import LinearQuerySynthesis.RandomSubcubic.RecordColumnPort
/-! All weighted floors in linear gate count in the number of labels:
retain integer prefix sums, then round each to an offset. This avoids a
second independent scan for each possible label. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumnPrefix
open SLC SLC.WExp Exec FbC TermS
open RecordColumnFloor (acc term)
variable (α : ℕ → ℕ)
def add (j : ℕ) := WExp.mul (.cst (α j)) (.add (RecordColumnFloor.sq (2*j)) (RecordColumnFloor.sq (2*j+1)))
def prefixE (d : ℕ) : ℕ → WExp
  | 0 => .cst 0
  | j+1 => .add (.var (2*d+j)) (add α j)
def floorE (d Q E j : ℕ) : WExp := .sar (.mul (.cst Q) (.var (2*d+j))) (2*E+2)
def shape (d Q E u : ℕ) := if u≤d then prefixE α d u else floorE d Q E (u-(d+1))
def es (d Q E : ℕ) := List.ofFn fun j : Fin (2*(d+1)) => shape α d Q E j
theorem len (d Q E : ℕ) : (es α d Q E).length=2*(d+1) := List.length_ofFn
theorem ok (d Q E : ℕ) : LetsOK (es α d Q E) (2*d) := by
  intro j hj
  have get : (es α d Q E)[j]=shape α d Q E j := List.getElem_ofFn ..
  rw [get,shape]
  split
  · rename_i h;cases j with
    | zero => trivial
    | succ j => simp only [prefixE,add,RecordColumnFloor.sq,VarsLt];exact ⟨by omega,trivial,⟨by omega,by omega⟩,by omega,by omega⟩
  · rename_i h
    exact ⟨trivial,(by omega : 2*d+(j-(d+1))<2*d+j)⟩
theorem size_bound (d Q E : ℕ) : letsSize (es α d Q E)≤2*(d+1)*7 := by
  unfold letsSize
  have h : (((es α d Q E).map size).sum)≤((es α d Q E).map size).length*7 := by
    apply List.sum_le_length_nsmul
    intro _ a;obtain ⟨e,he,rfl⟩ := List.mem_map.mp a;obtain ⟨u,rfl⟩ := List.mem_ofFn.mp he
    unfold shape; split
    · cases u.val <;> simp [prefixE,add,RecordColumnFloor.sq,size]
    · simp [floorE,size]
  simpa only [List.length_map,len] using h

def V (d Q E : ℕ) (v : ℕ → ℤ) := letsEval (es α d Q E) v (2*d)

theorem pval (d Q E : ℕ) (v : ℕ → ℤ) (j : ℕ) (hj : j≤d) :
    V α d Q E v (2*d+j)=(acc α j).eval (V α d Q E v) := by
  induction j with
  | zero =>
    have f := letsEval_fix _ v _ (ok α d Q E) 0 (by rw [len];omega)
    simpa only [V,es,List.getElem_ofFn,shape,ite_eq_left (Nat.zero_le _),prefixE,acc] using f
  | succ j ih =>
    have f := letsEval_fix _ v _ (ok α d Q E) (j+1) (by rw [len];omega)
    change V α d Q E v _ = _ at f
    simp only [es,List.getElem_ofFn,shape,ite_eq_left hj,prefixE,WExp.eval] at f
    change V α d Q E v _ = V α d Q E v _ + _ at f
    rw [ih (by omega)] at f
    exact f

theorem fval (d Q E : ℕ) (v : ℕ → ℤ) (j : ℕ) (hj : j≤d) :
    V α d Q E v (2*d+(d+1+j))=((cumF Q (RecordColumnFloor.signal α d E v) j:ℕ):ℤ) := by
  have f := letsEval_fix _ v _ (ok α d Q E) (d+1+j) (by rw [len];omega)
  change V α d Q E v _ = _ at f
  simp only [es,List.getElem_ofFn,shape,ite_eq_right (by omega : ¬d+1+j≤d),
    Nat.add_sub_cancel_left,floorE,eval] at f
  change V α d Q E v _=(Q*(V α d Q E v (2*d+j)))/_ at f
  rw [pval α d Q E v j hj] at f
  change V α d Q E v _=(term α Q E j).eval (V α d Q E v) at f
  exact f.trans ((eval_congr (v:=V α d Q E v) (v':=v)
    (show (term α Q E j).VarsLt (2*d) from ⟨trivial,RecordColumnFloor.acc_vars α hj⟩)
    (fun u hu => letsEval_lt _ _ _ hu)).trans (RecordColumnFloor.val α d Q E v hj))

private theorem range {W : ℕ} {v : ℕ → ℤ} {e : WExp} (h : e.AllIn W v) : InRange W (e.eval v) := by
  cases e with
  | cst _ | var _ => exact h
  | mul _ _ | add _ _ | sub _ _ => exact h.2.2
  | sar _ _ => exact h.2

theorem safe {d Q E W A B : ℕ} (ha : ∀ i<d,α i≤A) (v : ℕ → ℤ) (hv : ∀ i<2*d, |v i|≤B)
    (hB : B<2^(W-1)) (hq : Q<2^(W-1)) (H : RecordColumnFloor.cap d Q A B<2^(W-1)) :
    LetsIn W (es α d Q E) v (2*d) := by
  let F := V α d Q E v
  have apt (j) (hj : j≤d) : (term α Q E j).AllIn W F := by
    apply RecordColumnFloor.safe_term α d Q E W A B ha F (fun i hi => ?_) hB hq H ⟨j,by omega⟩
    exact (show F i=v i from letsEval_lt _ _ _ hi).symm ▸ hv i hi
  apply LetsIn_of_fix _ _ _ _ (ok α d Q E)
  intro j hj
  rw [show (es α d Q E)[j]=shape α d Q E j from List.getElem_ofFn ..]
  change (shape α d Q E j).AllIn W F
  by_cases h : j≤d
  · rw [shape,ite_eq_left h]
    cases j with
    | zero => exact ((apt 0 h).1.2.1 : (acc α 0).AllIn W F)
    | succ j =>
      let prev := (acc α j).eval F
      have f : F (2*d+j)=prev := pval α d Q E v j (by omega)
      have s : (acc α (j+1)).AllIn W F := (apt _ h).1.2.1
      change InRange W (F (2*d+j)) ∧ (add α j).AllIn W F ∧ InRange W (F (2*d+j)+(add α j).eval F)
      rw [f];exact ⟨range s.1,s.2.1,s.2.2⟩
  · have lb : j-(d+1)≤d := by rw [len] at hj;omega
    rw [shape,ite_eq_right h]
    have f : F (2*d+(j-(d+1)))=(acc α (j-(d+1))).eval F := pval α d Q E v _ lb
    have s := apt _ lb
    change (InRange W (Q:ℤ) ∧ InRange W (F _) ∧ InRange W (Q*F _)) ∧ InRange W (Q*F _/2^(2*E+2))
    rw [f];exact ⟨⟨s.1.1,range s.1.2.1,s.1.2.2⟩,s.2⟩
end LinearQuerySynthesis.RandomSubcubic.RecordColumnPrefix
