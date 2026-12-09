import LinearQuerySynthesis.RandomSubcubic.BilinearIndex
import LinearQuerySynthesis.Gen.Basic

/-! # Counted index arithmetic for bilinear product instruction descriptors
Arithmetic on wire labels and recursive descent is counted explicitly by `Tr` / `field_cost`;
reads of the public stride list and fixed coefficient tables are not charged by bit length here.
A single call requests one operand of a fixed-arity instruction. -/
namespace LinearQuerySynthesis.RandomSubcubic.IndexCost
open Bilinear BilinearEmit Exec Gen

/-- A counted computation, decorated with its number of arithmetic operations
and its largest operand bit length. The accounting decorations are not
operations of the evaluated program. -/
structure Tr (α : Type) where
  out : Cnt α
  steps : ℕ
  peak : ℕ
  bound : out.cost ≤ steps*cB peak

def ltC (a b : ℕ) : Tr Bool :=
  ⟨ltN a b,1,max a.size b.size, by
    simpa using cN_le_cB (Nat.size_le.mp (Nat.le_max_left a.size b.size))
      (Nat.size_le.mp (Nat.le_max_right a.size b.size))⟩

def ret {α : Type} (a : α) : Tr α := ⟨pure a,0,0,by simp⟩
def bind {α β : Type} (x : Tr α) (f : α → Tr β) : Tr β :=
  let y := f x.out.val
  ⟨x.out >>= (fun a => (f a).out), x.steps+y.steps, max x.peak y.peak, by
    rw [cost_bind,Nat.add_mul]
    exact Nat.add_le_add
      (x.bound.trans (Nat.mul_le_mul_left _ (cB_mono (Nat.le_max_left _ _))))
      (y.bound.trans (Nat.mul_le_mul_left _ (cB_mono (Nat.le_max_right _ _))))⟩

instance : Monad Tr where pure := ret; bind := bind

inductive Arith where | add | sub | mul | div | rem | less
def calcN (op : Arith) (a b : ℕ) : Tr ℕ :=
  let z := max a.size b.size
  let u : Cnt ℕ := match op with
    | .add => addN a b | .sub => subN a b | .mul => mulN a b
    | .div => divN a b | .rem => modN a b
    | .less => (fun b => if b then 1 else 0) <$> (ltN a b)
  ⟨u,1,z, by
    have hh := cN_le_cB (Nat.size_le.mp (Nat.le_max_left a.size b.size))
      (Nat.size_le.mp (Nat.le_max_right a.size b.size))
    cases op <;> simpa [u,z] using hh⟩

@[simp] theorem pure_val {α : Type} (x : α) : (pure x : Tr α).out.val=x := rfl
@[simp] theorem bind_val {α β : Type} (a : Tr α) (f : α → Tr β) :
  (a >>= f).out.val = (f a.out.val).out.val := rfl
@[simp] theorem pure_steps {α : Type} (x : α) : (pure x : Tr α).steps=0 := rfl
@[simp] theorem bind_steps {α β : Type} (a : Tr α) (f : α → Tr β) :
  (a >>= f).steps = a.steps+(f a.out.val).steps := rfl
@[simp] theorem calc_steps (op : Arith) (a b : ℕ) : (calcN op a b).steps=1 := rfl

/-- Computes the wire address for one read from the two actual row-major input blocks at the top,
or from a child's materialized affine-input interval at a lower level (without performing the read). -/
def inputPred (origin k side u v i j : ℕ) : Tr ℕ := do
  let is ← calcN .mul i side
  let row ← calcN .add is u
  let full ← calcN .mul k side
  let rowOffset ← calcN .mul row full
  let js ← calcN .mul j side
  let col ← calcN .add js v
  let off ← calcN .add rowOffset col
  calcN .add origin off

/-- One reference to an entry in a shared recursive child product. -/
def outputPred (base forms childLen childOut t side u v : ℕ) : Tr ℕ := do
  let first ← calcN .add base forms
  let offset ← calcN .mul t childLen
  let child ← calcN .add first offset
  let outputs ← calcN .add child childOut
  let row ← calcN .mul u side
  let off ← calcN .add row v
  calcN .add outputs off

theorem inputPred_eq (k h origin : ℕ) (i j : Fin k) (u v : Digits k h) :
    (inputPred origin k (k^h) (idx k h u) (idx k h v) i.val j.val).out.val =
      origin + xy k (h+1) (i,u) (j,v) := by
  change origin + ((i.val*k^h+idx k h u)*(k*k^h)+(j.val*k^h+idx k h v)) = _
  simp [xy,idx,pow_succ,Nat.mul_comm k (k^h)]

theorem outBase_shift (k r h base : ℕ) : outBase k r h base = base+outBase k r h 0 := by
  cases h <;> simp [outBase,Nat.add_assoc]

theorem outputPred_eq (k r h base : ℕ) (t : Fin r) (u v : Digits k h) :
    (outputPred base (2*r*cells k h) (count k r h) (outBase k r h 0)
        t.val (k^h) (idx k h u) (idx k h v)).out.val =
      outWire k r h (childBase k r h base t.val) u v := by
  change _ = outBase k r h (childBase k r h base t.val) + xy k h u v
  rw [outBase_shift k r h (childBase k r h base t.val)]; rfl

/-- The candidates for all arithmetic operands in one addressed node.
Numbers depending only on the public level are read from a stored record. -/
structure Stride where
  side : ℕ
  full : ℕ
  cells : ℕ
  pairSpan : ℕ
  forms : ℕ
  middleEnd : ℕ
  childLen : ℕ
  childOut : ℕ

def stride (k r h : ℕ) : Stride :=
  ⟨k^h,k^(h+1),cells k h,2*cells k h,2*r*cells k h,
   2*r*cells k h+r*count k r h,count k r h,outBase k r h 0⟩

structure Loc where
  base : ℕ
  left : ℕ
  right : ℕ
  x : ℕ

structure Field where
  tag : ℕ   -- 0: multiplication, 1: linear form, 2: output recombination
  pred : ℕ
  coeff : ℤ
deriving Repr, DecidableEq

/-- Abstract table interface for a fixed bilinear formula; the concrete adapter `asCoefs q`
(`:214-220`, passed at `ProductSetup.lean:199`) returns zero outside its domain (arbitrary `Coefs` need not).
Accounting scope note: `field` wraps `q.left`, `q.right`, and `q.out` inside zero-cost `pure`;
in particular, `asCoefs q` executes up to three natural-number bounds-guard comparisons
(`:215-220`) that are not counted in `.steps`, `.peak`, or `.cost`. -/
structure Coefs where
  left : ℕ → ℕ → ℕ → ℤ
  right : ℕ → ℕ → ℕ → ℤ
  out : ℕ → ℕ → ℕ → ℤ

def field (k row col term : ℕ) (second : Bool) (q : Coefs) : List Stride → Loc → Tr Field
  | [],z => pure ⟨0,if second then z.right else z.left,0⟩
  | l::ls,z => do
    let pre ← ltC z.x l.forms
    if pre then do
      let t ← calcN .div z.x l.pairSpan
      let rem ← calcN .rem z.x l.pairSpan
      let prefer ← ltC rem l.cells
      let rhs := !prefer
      let pos ← if rhs then calcN .sub rem l.cells else pure rem
      let u ← calcN .div pos l.side
      let v ← calcN .rem pos l.side
      let pred ← inputPred (if rhs then z.right else z.left) k l.side u v row col
      pure ⟨1,pred,if rhs then q.right t row col else q.left t row col⟩
    else do
      let mid ← ltC z.x l.middleEnd
      if mid then do
        let a ← calcN .sub z.x l.forms
        let t ← calcN .div a l.childLen
        let x ← calcN .rem a l.childLen
        let ofst ← calcN .mul t l.childLen
        let c ← calcN .add z.base l.forms
        let b ← calcN .add c ofst
        let sp ← calcN .mul t l.pairSpan
        let L ← calcN .add z.base sp
        let R ← calcN .add L l.cells
        field k row col term second q ls ⟨b,L,R,x⟩
      else do
        let a ← calcN .sub z.x l.middleEnd
        let i ← calcN .div a l.full
        let j ← calcN .rem a l.full
        let rowBlock ← calcN .div i l.side
        let colBlock ← calcN .div j l.side
        let u ← calcN .rem i l.side
        let v ← calcN .rem j l.side
        let pred ← outputPred z.base l.forms l.childLen l.childOut term l.side u v
        pure ⟨2,pred,q.out rowBlock colBlock term⟩

@[simp] theorem input_steps (o k s u v i j : ℕ) : (inputPred o k s u v i j).steps = 8 := rfl
@[simp] theorem output_steps (b p l c t s u v : ℕ) : (outputPred b p l c t s u v).steps = 7 := rfl
@[simp] theorem cmp_steps (a b : ℕ) : (ltC a b).steps = 1 := rfl

theorem field_steps (k i j t : ℕ) (b : Bool) (q : Coefs) (ls : List Stride) (z : Loc) :
    (field k i j t b q ls z).steps ≤ 16*ls.length := by
  induction ls generalizing z with
  | nil => simp [field]
  | cons l ls ih =>
    rw [field,bind_steps,cmp_steps]
    split
    · simp only [bind_steps,calc_steps,cmp_steps]
      split <;> simp [List.length_cons,Nat.mul_add]
    · simp only [bind_steps,cmp_steps]
      split
      · simp only [bind_steps,calc_steps]
        rw [List.length_cons,Nat.mul_add]
        generalize he : field k i j t b q ls _ = proc
        have h : proc.steps ≤ 16*ls.length := he ▸ ih _
        omega
      · simp [List.length_cons,Nat.mul_add]

/-- Concrete arithmetic bit cost for one requested coefficient and predecessor.
Z bounds the bit lengths of arithmetic operands observed by the generator.
No bit costs are charged for pointer reads under Gen.Basic's convention. -/
theorem field_cost (k i j t : ℕ) (b : Bool) (q : Coefs) (ls : List Stride) (z : Loc) (Z : ℕ)
    (hZ : (field k i j t b q ls z).peak ≤ Z) :
    (field k i j t b q ls z).out.cost ≤ 16*ls.length*cB Z :=
  (field k i j t b q ls z).bound.trans (Nat.mul_le_mul
    (field_steps _ _ _ _ _ _ _ _) (cB_mono hZ))

/-- Cached public strides, highest level first. -/
def table (k r : ℕ) : ℕ → List Stride
  | 0 => []
  | h+1 => stride k r h :: table k r h

@[simp] theorem table_len (k r h : ℕ) : (table k r h).length=h := by
  induction h <;> simp [table, *]

def contiguous (k h origin : ℕ) : Refs k h := fun i j => origin+xy k h i j

/-- An explicit finite fixed-coefficient table; the tests below guard its
extension to out-of-range natural indices only. For lookup the finite table
can equivalently be pre-stored with a default of zero. -/
def asCoefs {k r : ℕ} (q : Scheme k r) : Coefs where
  left t i j := if ht:t<r then if hi:i<k then if hj:j<k then
    q.left ⟨t,ht⟩ ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0 else 0
  right t i j := if ht:t<r then if hi:i<k then if hj:j<k then
    q.right ⟨t,ht⟩ ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0 else 0
  out i j t := if hi:i<k then if hj:j<k then if ht:t<r then
    q.out ⟨i,hi⟩ ⟨j,hj⟩ ⟨t,ht⟩ else 0 else 0 else 0

/-- Request one slot of an actual arithmetic opcode (two-input product,
arity-k² left/right linear form, or arity-r output form). -/
def reads {k r : ℕ} (i j : Fin k) (t : Fin r) (second : Bool) (f : Field) : Op → Prop
  | .mul a b => f = ⟨0,if second then b else a,0⟩
  | .dot R w ids => ∃ e : R=r, f = ⟨2,ids (Fin.cast e.symm t),w (Fin.cast e.symm t)⟩
  | .form K w ids => ∃ e : K=k, f =
       ⟨1,ids (Fin.cast e.symm i) (Fin.cast e.symm j),w (Fin.cast e.symm i) (Fin.cast e.symm j)⟩

def leftVal (origin k s u v i j : ℕ) := origin+((i*s+u)*(k*s)+(j*s+v))
def rightVal (base F len off t s u v : ℕ) := ((base+F)+t*len)+off+(u*s+v)
def childLoc (z : Loc) (l : Stride) : Loc :=
  let g := (z.x-l.forms)/l.childLen
  ⟨z.base+l.forms+g*l.childLen,z.base+g*l.pairSpan,z.base+g*l.pairSpan+l.cells,
    (z.x-l.forms)%l.childLen⟩

theorem field_form (k i j t : ℕ) (b : Bool) (q : Coefs) (l : Stride) (ls : List Stride)
    (z : Loc) (hp : z.x<l.forms) :
    (field k i j t b q (l::ls) z).out.val =
      let lane := z.x/l.pairSpan
      let rem := z.x%l.pairSpan
      if rem<l.cells then ⟨1,leftVal z.left k l.side (rem/l.side) (rem%l.side) i j,q.left lane i j⟩
      else ⟨1,leftVal z.right k l.side ((rem-l.cells)/l.side) ((rem-l.cells)%l.side) i j,q.right lane i j⟩ := by
  by_cases he : z.x%l.pairSpan<l.cells <;>
    simp [field,bind_val,ltC,hp,calcN,he,pure_val,leftVal,inputPred]

theorem field_out (k i j t : ℕ) (b : Bool) (q : Coefs) (l : Stride) (ls : List Stride)
    (z : Loc) (hp : ¬z.x<l.forms) (ho : ¬z.x<l.middleEnd) :
    (field k i j t b q (l::ls) z).out.val =
      let pos := z.x-l.middleEnd
      let I := pos/l.full
      let J := pos%l.full
      ⟨2,rightVal z.base l.forms l.childLen l.childOut t l.side (I%l.side) (J%l.side),
          q.out (I/l.side) (J/l.side) t⟩ := by
  simp [field,bind_val,ltC,hp,ho,calcN,pure_val,rightVal,outputPred]

theorem field_child (k i j t : ℕ) (b : Bool) (q : Coefs) (l : Stride) (ls : List Stride)
    (z : Loc) (hp : ¬z.x<l.forms) (ho : z.x<l.middleEnd) :
    (field k i j t b q (l::ls) z).out.val =
      (field k i j t b q ls (childLoc z l)).out.val := by
  simp [field,bind_val,ltC,hp,ho,calcN,childLoc]

theorem inv_split (k : ℕ) (hk : 0<k) (h a : ℕ) (ha : a<k^(h+1)) :
    (unidx k hk (h+1) a).1.val = a/k^h ∧
      idx k h (unidx k hk (h+1) a).2 = a%k^h := by
  have hs : 0<k^h := Nat.pow_pos hk
  have hc : a/k^h<k := (Nat.div_lt_iff_lt_mul hs).mpr (by simpa [pow_succ,Nat.mul_comm k] using ha)
  exact ⟨Nat.mod_eq_of_lt hc, idx_unidx k hk h _ (Nat.mod_lt _ hs)⟩

theorem coordinates (k : ℕ) (hk : 0<k) (h x : ℕ) (hx : x<cells k h) :
    idx k h (xyInv k hk h x).1 = x/k^h ∧ idx k h (xyInv k hk h x).2 = x%k^h :=
  ⟨idx_unidx k hk h _ ((Nat.div_lt_iff_lt_mul (Nat.pow_pos hk)).mpr hx),
    idx_unidx k hk h _ (Nat.mod_lt _ (Nat.pow_pos hk))⟩

/-- Under a public operand width bound the instrumented decoder spends at most
16h schoolbook primitives per requested field. This does not charge prior
construction of stride tables, coefficient storage or assembly of expression
lists, and is separate from bit-serialization costs. -/
theorem table_cost {k r : ℕ} (q : Scheme k r) (h row col term : ℕ) (second : Bool)
    (z : Loc) (Z : ℕ)
    (hZ : (field k row col term second (asCoefs q) (table k r h) z).peak ≤ Z) :
    (field k row col term second (asCoefs q) (table k r h) z).out.cost ≤ 16*h*cB Z := by
  simpa using field_cost k row col term second (asCoefs q) (table k r h) z Z hZ

end LinearQuerySynthesis.RandomSubcubic.IndexCost
