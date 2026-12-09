import LinearQuerySynthesis.RandomSubcubic.IndexExpressions

/-! A complete Boolean product-list emitter from a prepared public layout.
Both the bilinear prefix and the signed division tail are constructed, then
lowered to the very list whose arithmetic specification is ExactProduct.circuit.
The constants for the reciprocal are built once (not per output). -/
namespace LinearQuerySynthesis.RandomSubcubic.ProductEmitter
open Bilinear BilinearEmit BooleanLower ExactProduct Exec Gen SLC IndexCost

structure DivKit where
  offset : Nat
  reciprocal : Nat
  shift : Nat
  base : Nat

def DivKit.expr (K : DivKit) (i : Nat) : WExp :=
  .sub (.sar (.mul (.add (.var i) (.cst K.offset)) (.cst K.reciprocal)) K.shift) (.cst K.base)

def kitC (d m : Nat) : Cnt DivKit := do
  let t ← mulN 5 d
  let B ← pow2C d
  let P ← pow2C t
  let o ← mulN B m
  let s ← addN P m
  let v ← subN s 1
  let k ← divN v m
  pure ⟨o,k,t,B⟩

theorem kit_value (d m i : Nat) :
    (kitC d m).val.expr i = SignedDivision.divExpr d m i := by
  simp [kitC,DivKit.expr,SignedDivision.divExpr,WExp.divE,pow2C_val]

def kitBits (d m : Nat) := (2^(5*d)+m+d+10).size + 5*d+2

theorem kit_cost (d m : Nat) :
    (kitC d m).cost ≤ (6*d+5)*cB (kitBits d m) := by
  let A := 2^(5*d)+m+d+10
  let Z := kitBits d m
  have hn (a b : Nat) (ha : a ≤ A) (hb : b ≤ A) : cN a b ≤ cB Z := by
    apply cN_le_cB
    · exact Nat.size_le.mp ((Nat.size_le_size ha).trans (by dsimp [A,Z,kitBits]; omega))
    · exact Nat.size_le.mp ((Nat.size_le_size hb).trans (by dsimp [A,Z,kitBits]; omega))
  have hd := pow2C_cost_le (Zc:=Z) d (by dsimp [Z,kitBits]; omega)
  have ht := pow2C_cost_le (Zc:=Z) (5*d) (by dsimp [Z,kitBits]; omega)
  have hp : 2^d ≤ 2^(5*d) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp₀ : 0 < 2^(5*d) := Nat.pow_pos (by decide)
  have h₀ := hn 5 d (by dsimp [A]; omega) (by dsimp [A]; omega)
  have h₁ := hn (2^d) m (by dsimp [A]; omega) (by dsimp [A]; omega)
  have h₂ := hn (2^(5*d)) m (by dsimp [A]; omega) (by dsimp [A]; omega)
  have h₃ := hn (2^(5*d)+m) 1 (by dsimp [A]; omega) (by dsimp [A]; omega)
  have h₄ := hn (2^(5*d)+m-1) m (by dsimp [A]; omega) (by dsimp [A]; omega)
  simp only [kitC,cost_bind,cost_pure,mulN_cost,addN_cost,subN_cost,divN_cost,
    mulN_val,addN_val,subN_val,pow2C_val,Nat.add_zero]
  change _ ≤ (6*d+5)*cB Z
  have hh : (6*d+5)*cB Z = d*cB Z + (5*d)*cB Z + 5*cB Z := by ring
  rw [hh]; omega

def tailC (d m first len : Nat) : Cnt (List WExp) := do
  let K ← kitC d m
  let xs ← rangeC first len
  pure (xs.map K.expr)

theorem tail_val (d m first len : Nat) : (tailC d m first len).val = divs d m first len := by
  simp only [tailC,val_bind,val_pure,rangeC_val,divs]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_map,List.getElem_range',List.getElem_ofFn,Nat.one_mul,kit_value]

theorem tail_cost (d m first len : Nat) :
    (tailC d m first len).cost ≤ (6*d+5)*cB (kitBits d m)+len*cB (first+len).size := by
  simp only [tailC,cost_bind,cost_pure,Nat.add_zero]
  exact Nat.add_le_add (kit_cost d m) (rangeC_cost_le (Nat.lt_size_self _))

/-- The constructor takes the public width, denominator, banks and offsets
as prepared inputs. All field addressing, reciprocal arithmetic and the two
gate-lowering passes execute inside this program. -/
def assemble {k r : Nat} (hk : 0<k) (hr : 0<r) (q : Coefs) (ls : List Stride)
    (base left right cnt d m first len W : Nat) : Cnt (List Gt) := do
  let pre ← prefixC hk hr q ls base left right cnt
  let tail ← tailC d m first len
  PhysicalEmission.emit W base (pre++tail)

abbrev run {k r : Nat} (q : Scheme k r) (hk : 0<k) (hr : 0<r) (h C w s : Nat) :=
  let base := 2*cells k h
  let d := divideBits q C w s h
  assemble hk hr (asCoefs q) (table k r h) base 0 (cells k h) (count k r h)
    d (denominator q h) (outBase k r h base) (cells k h) (SignedDivision.width d)

/-- The value is exactly the complete, unscaled, previously verified Boolean
product list, rather than an equally sized abstract circuit. -/
theorem run_value {k r : Nat} (q : Scheme k r) (hk : 0<k) (hr : 0<r) (h C w s : Nat) :
    let base := 2*cells k h
    let d := divideBits q C w s h
    let es := program q h base w C s (contiguous k h 0) (contiguous k h (cells k h))
    (run q hk hr h C w s).val = wcirc (SignedDivision.width d) base (letsProg base es) := by
  dsimp only
  simp only [run,assemble,val_bind,tail_val,PhysicalEmission.emit_val]
  rw [program,← rootPrefix_val q hk hr h]

/-- Indexed bit charges for *both* expression creation and physical lowering.
The four terms are respectively the addressed bilinear expressions, reciprocal
setup, consecutive de-scaling outputs, and the two lowering passes. -/
theorem run_cost {k r C m : Nat} (q : Scheme k r) (hc : CoeffBound q C m)
    (hk : 0<k) (hr : 0<r) (h w s : Nat) :
    let base := 2*cells k h
    let len := cells k h
    let first := outBase k r h base
    let F := fieldCharge k r h
    let d := divideBits q C w s h
    let W := SignedDivision.width d
    let den := denominator q h
    let S := PhysicalEmission.sites k r h
    (run q hk hr h C w s).cost ≤
      count k r h * (cB (count k r h).size + k*(k*(r*(F+F)))) +
       ((6*d+5)*cB (kitBits d den) + len*cB (first+len).size) +
       ((2*S+W+1+base*(W+1)+S*(25*(W+1)^2)+4)*cB (PhysicalEmission.idBits W base S+W+2)) := by
  dsimp only
  let p := rootPrefix q hk hr h
  let base := 2*cells k h
  let t := tailC (divideBits q C w s h) (denominator q h) (outBase k r h base) (cells k h)
  let W := SignedDivision.width (divideBits q C w s h)
  change p.cost + (t.cost + (PhysicalEmission.emit W base (p.val ++ t.val)).cost) ≤ _
  rw [← Nat.add_assoc]
  apply Nat.add_le_add (Nat.add_le_add (rootPrefix_cost q hk hr h) (tail_cost _ _ _ _))
  change (PhysicalEmission.emit W base ((rootPrefix q hk hr h).val ++ (tailC _ _ _ _).val)).cost ≤ _
  rw [rootPrefix_val,tail_val]
  exact (PhysicalEmission.product_emission q hc h base w s (contiguous k h 0)
    (contiguous k h (cells k h))).2

end LinearQuerySynthesis.RandomSubcubic.ProductEmitter
