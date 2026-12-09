import LinearQuerySynthesis.RandomSubcubic.ProductEmitter

/-! Public setup for a fixed rational tensor formula. The actual stride records
are grown, cached, and reused. Public parameters and denominator powers are
also computed with charged arithmetic. -/
namespace LinearQuerySynthesis.RandomSubcubic.ProductSetup
open Bilinear BilinearEmit BooleanLower ExactProduct Exec Gen SLC IndexCost

structure Lay where
  side : Nat
  cells : Nat
  count : Nat
  out : Nat
  levels : List Stride

def std (k r h : Nat) : Lay :=
  ⟨k^h,cells k h,count k r h,outBase k r h 0,table k r h⟩

def grow (k r : Nat) (p : Lay) : Cnt Lay := do
  let full ← mulN p.side k
  let nextCells ← mulN full full
  let pair ← mulN 2 p.cells
  let forms ← mulN r pair
  let middle ← mulN r p.count
  let mid ← addN forms middle
  let cnt ← addN mid nextCells
  pure ⟨full,nextCells,cnt,mid,
    ⟨p.side,full,p.cells,pair,forms,mid,p.count,p.out⟩::p.levels⟩

def build (k r : Nat) : Nat → Cnt Lay
  | 0 => pure ⟨1,1,1,0,[]⟩
  | h+1 => do
    let p ← build k r h
    grow k r p

theorem grow_value (k r h : Nat) : (grow k r (std k r h)).val = std k r (h+1) := by
  simp [grow,std,cells,count,outBase,table,stride,pow_succ,Nat.mul_assoc,
    Nat.mul_left_comm,Nat.mul_comm]

theorem build_value (k r h : Nat) : (build k r h).val = std k r h := by
  induction h with
  | zero => rfl
  | succ h ih => simpa only [build,val_bind,ih] using grow_value k r h

/-- A public (geometric) value cap; only its bit length is charged. -/
def strideCap (k r H : Nat) := (strideRate k r)^(H+1)+k+r+2

private theorem count_geometric (k r h : Nat) : count k r h ≤ strideRate k r ^ h := by
  have hc (j : Nat) : cells k j ≤ count k r j := by
    cases j <;> simp [cells,count]
  induction h with
  | zero => simp [count]
  | succ h ih =>
    have cc := (hc h).trans ih
    have a := Nat.mul_le_mul_left (2*r) cc
    have b := Nat.mul_le_mul_left r ih
    have c := Nat.mul_le_mul_left (k*k) cc
    have ce : cells k (h+1) = k*k*cells k h := by simp only [cells,pow_succ]; ac_rfl
    rw [count,ce,pow_succ]; unfold strideRate at a b c ⊢
    nlinarith only [a,b,c,Nat.zero_le ((3*r+k*k+2)^h)]

private theorem cNcap {a b z : Nat} (ha : a ≤ z) (hb : b ≤ z) :
    cN a b ≤ cB z.size :=
  cN_le_cB (ha.trans_lt (Nat.lt_size_self _)) (hb.trans_lt (Nat.lt_size_self _))

theorem build_cost (k r H : Nat) (hk : 0<k) (hr : 0<r) :
    (build k r H).cost ≤ 7*H*cB (strideCap k r H).size := by
  let Z := strideCap k r H
  have aux (h : Nat) (hh : h ≤ H) : (build k r h).cost ≤ 7*h*cB Z.size := by
    induction h with
    | zero => simp [build]
    | succ h ih =>
      have ih' := ih (by omega)
      have rate : 0 < strideRate k r := by unfold strideRate; omega
      have mono := Nat.pow_le_pow_right rate (show h+1 ≤ H+1 by omega)
      have cnt := (count_geometric k r (h+1)).trans mono
      have hf : k^(h+1) ≤ cells k (h+1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos hk)
      have hs : k^h ≤ k^(h+1) := Nat.pow_le_pow_right hk (by omega)
      have hfull : k^h*k = k^(h+1) := (pow_succ _ _).symm
      have hnew : k^(h+1)*k^(h+1) = cells k (h+1) := rfl
      have hp : r*(2*cells k h) = 2*r*cells k h := by ac_rfl
      have pc : 2*cells k h ≤ 2*r*cells k h := by
        have a := Nat.mul_le_mul_left (2*cells k h) hr
        simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using a
      have cr : count k r h ≤ r*count k r h := Nat.le_mul_of_pos_left _ hr
      change 2*r*cells k h+r*count k r h+cells k (h+1) ≤ _ at cnt
      have non : 0 ≤ strideRate k r ^ (H+1) := Nat.zero_le _
      have charge (a b : Nat) (ha : a≤Z) (hb : b≤Z) := cNcap ha hb
      have h₁ := charge (k^h) k (by dsimp [Z,strideCap]; omega) (by dsimp [Z,strideCap]; omega)
      have h₂ := charge (k^(h+1)) (k^(h+1)) (by dsimp [Z,strideCap]; omega) (by dsimp [Z,strideCap]; omega)
      have h₃ := charge 2 (cells k h) (by dsimp [Z,strideCap]; omega) (by dsimp [Z,strideCap]; omega)
      have h₄ := charge r (2*cells k h) (by dsimp [Z,strideCap]; omega) (by dsimp [Z,strideCap]; omega)
      have h₅ := charge r (count k r h) (by dsimp [Z,strideCap]; omega) (by dsimp [Z,strideCap]; omega)
      have h₆ := charge (2*r*cells k h) (r*count k r h) (by dsimp [Z,strideCap]; omega) (by dsimp [Z,strideCap]; omega)
      have h₇ := charge (2*r*cells k h+r*count k r h) (cells k (h+1)) (by dsimp [Z,strideCap]; omega) (by dsimp [Z,strideCap]; omega)
      simp only [build,cost_bind,build_value,grow,std,mulN_cost,mulN_val,addN_cost,addN_val,
        cost_pure,Nat.add_zero,hfull,hnew,hp]
      have I : 7*(h+1)*cB Z.size = 7*h*cB Z.size+7*cB Z.size := by ring
      rw [I]; omega
  exact aux H le_rfl


def power (a : Nat) : Nat → Cnt Nat
  | 0 => pure 1
  | h+1 => do let v ← power a h; mulN v a

theorem power_val (a e : Nat) : (power a e).val = a^e := by
  induction e <;> simp [power, pow_succ, *]

theorem power_cost (a : Nat) (ha : 0<a) (e : Nat) :
    (power a e).cost ≤ e*cB (a^e+a).size := by
  let Z := a^e+a
  have aux (j : Nat) (hj : j≤e) : (power a j).cost ≤ j*cB Z.size := by
    induction j with
    | zero => simp [power]
    | succ j ih =>
      have I := ih (by omega)
      have H : a^j ≤ a^e := Nat.pow_le_pow_right ha (by omega)
      have S := cNcap (z:=Z) (a:=a^j) (b:=a) (by dsimp [Z]; omega) (by dsimp [Z]; omega)
      simp only [power,cost_bind,power_val,mulN_cost,Nat.succ_mul]
      exact Nat.add_le_add I S
  exact aux e le_rfl

structure Params where
  d : Nat
  W : Nat
  den : Nat
  base : Nat
  first : Nat

/-- The rational formula, its coefficient bounds and their guard are fixed
at compile time. Every arithmetic multiplication/addition on a changing height or input width is charged
(excluding the recursive countdown control of `power` at `:103-105`, which charges only `mulN v a` per step). -/
def parameters (den guard h w s cells out : Nat) : Cnt Params := do
  let t ← mulN 3 h
  let powerDen ← power den t
  let a ← mulN 2 w
  let b ← mulN 3 s
  let c ← mulN b h
  let e ← addN a c
  let f ← mulN 2 e
  let g ← addN f guard
  let bw ← addN g 2
  let dh ← mulN t den
  let v ← addN bw dh
  let d ← addN v 1
  let u ← mulN 11 d
  let W ← addN u 1
  let base ← mulN 2 cells
  let first ← addN base out
  pure ⟨d,W,powerDen,base,first⟩

def pstd {k r : Nat} (q : Scheme k r) (C h w s : Nat) : Params :=
  let d := divideBits q C w s h
  let b := 2*cells k h
  ⟨d,SignedDivision.width d,denominator q h,b,outBase k r h b⟩

theorem parameters_val {k r : Nat} (q : Scheme k r) (C h w s : Nat) :
    (parameters q.den (BooleanLower.guard k r C) h w s (cells k h) (outBase k r h 0)).val =
      pstd q C h w s := by
  simp only [parameters,pstd,val_bind,val_pure,addN_val,mulN_val,power_val,divideBits,
    bitWidth,SignedDivision.width,denominator]
  rw [outBase_shift k r h (2*cells k h)]

/-- Exact schoolbook charges of the 15 public scalar additions/multiplications,
plus a bound for the separate denominator computation. No semantic run or
expression list appears in the definition of this bound. -/
def parameterBudget (den guard h w s cells out : Nat) : Nat :=
  let t := 3*h
  let a := 2*w
  let b := 3*s
  let c := b*h
  let e := a+c
  let f := 2*e
  let g := f+guard
  let bw := g+2
  let dh := t*den
  let v := bw+dh
  let d := v+1
  let base := 2*cells
  cN 3 h + (t*cB (den^t+den).size + (cN 2 w + (cN 3 s + (cN b h +
    (cN a c + (cN 2 e + (cN f guard + (cN g 2 + (cN t den + (cN bw dh +
      (cN v 1 + (cN 11 d + (cN (11*d) 1 + (cN 2 cells + cN base out))))))))))))))

theorem parameters_cost (den guard h w s cells out : Nat) (hd : 0<den) :
    (parameters den guard h w s cells out).cost ≤ parameterBudget den guard h w s cells out := by
  simp only [parameters,parameterBudget,cost_bind,cost_pure,addN_cost,mulN_cost,
    addN_val,mulN_val,Nat.add_zero]
  have H := power_cost den hd (3*h)
  omega

/-- Fixed rank/radix, input bit width and height, and a finite formula suffice:
no stride bank, root offset, dimension power or denominator word is supplied
by the caller. -/
def compiler {k r : Nat} (q : Scheme k r) (hk : 0<k) (hr : 0<r)
    (C h w s : Nat) : Cnt (List Gt) := do
  let L ← build k r h
  let p ← parameters q.den (BooleanLower.guard k r C) h w s L.cells L.out
  ProductEmitter.assemble hk hr (asCoefs q) L.levels p.base 0 L.cells L.count
    p.d p.den p.first L.cells p.W

theorem compiler_value {k r : Nat} (q : Scheme k r) (hk : 0<k) (hr : 0<r) (C h w s : Nat) :
    let b := 2*cells k h
    let es := program q h b w C s (contiguous k h 0) (contiguous k h (cells k h))
    (compiler q hk hr C h w s).val =
      wcirc (SignedDivision.width (divideBits q C w s h)) b (letsProg b es) := by
  simp only [compiler,val_bind,build_value,std,parameters_val,pstd]
  exact ProductEmitter.run_value q hk hr h C w s

/-- Complete sum of the specified `Exec.Cnt` charges (including public data) for `compiler`.
The remaining term matches the four explicit terms in `ProductEmitter.run_cost`, and
`compiler_value` identifies the emitted gate list `k.gs`. Note that `inTabC` in `Gen/Compile.lean`
builds input-word entries via uncharged `pure (t ++ [ws])` appends outside `.cost`; for the
separate machine-checked indexed RAM producer, see `KernelTwin.kernel_twin_proved` in
`SubcubicWriter/W5o/KOutT.lean` and `GateTwin.twin_machine` in `SubcubicWriter/W5j/G0Lib.lean`. -/
theorem compiler_cost {k r C m : Nat} (q : Scheme k r) (hc : CoeffBound q C m)
    (hk : 0<k) (hr : 0<r) (h w s : Nat) :
    let base := 2*cells k h
    let len := cells k h
    let first := outBase k r h base
    let F := fieldCharge k r h
    let d := divideBits q C w s h
    let W := SignedDivision.width d
    let den := denominator q h
    let S := PhysicalEmission.sites k r h
    (compiler q hk hr C h w s).cost ≤
      7*h*cB (strideCap k r h).size +
      (parameterBudget q.den (BooleanLower.guard k r C) h w s len (outBase k r h 0) +
       (count k r h * (cB (count k r h).size + k*(k*(r*(F+F)))) +
       ((6*d+5)*cB (ProductEmitter.kitBits d den) + len*cB (first+len).size) +
       ((2*S+W+1+base*(W+1)+S*(25*(W+1)^2)+4)*cB (PhysicalEmission.idBits W base S+W+2)))) := by
  dsimp only
  simp only [compiler,cost_bind,build_value,std,parameters_val,pstd]
  exact Nat.add_le_add (build_cost k r h hk hr)
    (Nat.add_le_add (parameters_cost _ _ _ _ _ _ _ q.den_pos) (ProductEmitter.run_cost q hc hk hr h w s))

end LinearQuerySynthesis.RandomSubcubic.ProductSetup
