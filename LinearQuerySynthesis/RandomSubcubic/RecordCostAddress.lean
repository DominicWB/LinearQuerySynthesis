import LinearQuerySynthesis.RandomSubcubic.WiredProductTables
import LinearQuerySynthesis.RandomSubcubic.ProductEmitter
import LinearQuerySynthesis.RandomSubcubic.RawFields
import LinearQuerySynthesis.RandomSubcubic.WiredProductCost

/-! Uniformly compile the fixed shared mixed-radix program. Both division
reciprocals and all the wire indices of the three returned fields are computed,
rather than charging only to serialize an already-given gate list. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordCostAddress
open SLC Exec Gen WiredProductTables ProductEmitter
set_option maxHeartbeats 700000

private def source (d span R tags : ℕ) : Cnt (ℕ × List WExp) := do
  let x ← kitC d span
  let y ← kitC d R
  let v ← mulN 11 d
  let w ← addN v 1
  let h ← subN tags 1
  let l ← subN w 1
  (⟨(w,[x.expr 0,y.expr 0,.sub (.var 0) (.mul (.var 2) (.cst R)),
    .add (.cst 1) (.sar (.sub (.cst h) (.var 1)) l)]),40⟩ : Cnt _)

private theorem source_val (d span R tags : ℕ) :
    (source d span R tags).val = (SignedDivision.width d,AddressKernel.program d span R tags) := by
  simp [source,AddressKernel.program,kit_value,WExp.geZ,SignedDivision.width]

def prepBill (d span R tags : ℕ) :=
  (6*d+5)*(cB (kitBits d span)+cB (kitBits d R))+
    cN 11 d+cN (11*d) 1+cN tags 1+cN (SignedDivision.width d) 1+40

private theorem prep_cost (d span R tags : ℕ) :
    (source d span R tags).cost ≤ prepBill d span R tags := by
  simp only [source,cost_bind,kitC, mulN_cost, addN_cost, subN_cost, mulN_val, addN_val] at *
  change (kitC d span).cost+((kitC d R).cost+_)≤_
  have a := kit_cost d span
  have b := kit_cost d R
  simp only [prepBill,Nat.mul_add,SignedDivision.width]
  omega

def cache (Z d span R tags : ℕ) : Cnt Result := do
  let p ← source d span R tags
  lower Z p.1 1 p.2

private theorem literal {d m Z : ℕ} (hd : 0<d) (hm : m≤2^d)
    (hZ : 5*d < 2^Z) (i : ℕ) :
    expSmall Z (Z+SignedDivision.width d+2) (SignedDivision.divExpr d m i) := by
  let Zc := Z+SignedDivision.width d+2
  have mono (j : ℕ) (hj : j ≤ 6*d) : 2^j < (2:ℕ)^Zc := by
    apply Nat.pow_lt_pow_right (by decide)
    dsimp [Zc,SignedDivision.width]; omega
  have prod : 2^d*m < 2^Zc := by
    calc
      _ ≤ 2^d*2^d := Nat.mul_le_mul_left _ hm
      _ = 2^(d+d) := (pow_add 2 d d).symm
      _ < _ := mono _ (by omega)
  have hd5 : 2^d ≤ (2:ℕ)^(5*d) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (2^(5*d)+m-1)/m < 2^Zc := by
    calc
      _ ≤ 2^(5*d)+m := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      _ ≤ 2^(5*d)+2^(5*d) := Nat.add_le_add_left (hm.trans hd5) _
      _ = 2^(5*d+1) := by rw [pow_succ]; omega
      _ < _ := mono _ (by omega)
  exact ⟨⟨⟨⟨trivial,prod⟩,hc⟩,hZ⟩,mono _ (by omega)⟩

def W (d : ℕ) := SignedDivision.width d
def iz (d : ℕ) := PhysicalEmission.idBits (W d) 1 22
def localBill (Z d span R tags : ℕ) := prepBill d span R tags +
  (44+W d+1+(W d+1)+22*(25*(W d+1)^2)+4)*cB (iz d+W d+2) +
  (cN 0 1 + 162*cB Z)

theorem cache_spec {d span R tags : ℕ} (Z : ℕ) (hd : 0<d) (hs : span≤2^d)
    (hr : R≤2^d) (ht : tags≤2^d) :
    let S := cache Z d span R tags
    S.val.code=AddressKernel.gates d span R tags ∧
      (∀ i, view S.val.wires (inWords (W d)) (view S.val.ids id i)=AddressKernel.output d span R tags i) ∧
      S.cost≤localBill Z d span R tags := by
  dsimp only
  let p := AddressKernel.program d span R tags
  let z := iz d
  let w := W d
  have cap : PhysicalEmission.addressCap w 1 22 < 2^z := Nat.lt_log2_self
  have wh : w<2^z := by simp only [PhysicalEmission.addressCap] at cap; omega
  have sw : 5*d<2^z := by dsimp [w,W,SignedDivision.width] at wh; omega
  have pw : 2^d < (2:ℕ)^(z+w+2) := by
    apply Nat.pow_lt_pow_right (by decide); dsimp [w,W,SignedDivision.width]; omega
  have lits (e : WExp) (he : e∈p) : expSmall z (z+w+2) e := by
    change e ∈ [_,_,_,_] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with h|h|h|h <;> subst e
    · exact literal hd hs sw _
    · exact literal hd hr sw _
    · exact ⟨trivial,trivial,hr.trans_lt pw⟩
    · exact ⟨by change 1<2^(z+w+2); exact one_lt_pow₀ (by decide) (by omega),
        ⟨(Nat.sub_le tags 1).trans_lt (ht.trans_lt pw),trivial⟩,(Nat.sub_le w 1).trans_lt wh⟩
  have small : letsSize p=22 := AddressKernel.source_size ..
  have len : p.length=4 := rfl
  have old := PhysicalEmission.emit_cost w 1 22 p small.le (by omega) lits
  have H := lower_spec Z w 1 p
  have v : (cache Z d span R tags).val = (lower Z w 1 p).val := by simp [cache,source_val,p,w,W]
  refine ⟨v ▸ H.1, fun i => v ▸ H.2.1 i,?_⟩
  have co : (cache Z d span R tags).cost = (source d span R tags).cost + (lower Z w 1 p).cost := by
    simp [cache,source_val,w,W,p]
  rw [co,H.2.2,small,len]
  have pre := prep_cost d span R tags
  have rr : (rangeC 0 1).cost = cN 0 1 := by simp [rangeC]
  rw [rr]
  dsimp only [localBill]
  change (PhysicalEmission.emit w 1 p).cost ≤ _ at old
  simp only [Nat.one_mul] at old
  dsimp [w,z,iz] at *
  omega

end LinearQuerySynthesis.RandomSubcubic.RecordCostAddress
