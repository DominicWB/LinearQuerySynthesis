import LinearQuerySynthesis.RandomSubcubic.ProductSetup

/-! Fixed-width binary serialisation for the exact Boolean product kernel.
The emitter `emit` takes the field width `v` and gate list `gs` (without a separate gate-count parameter), while the parser `parse` takes both the field width `v` and gate count `G` as public layout data.
The writer uses suffix buffers: it never appends to or traverses a growing
prefix. Counts include extracting and writing identifier bits, in addition
to computing the identifiers in the underlying product compiler. -/
namespace LinearQuerySynthesis.RandomSubcubic.ProductSerial
open SLC Exec Gen Bilinear BilinearEmit BooleanLower

def bitsC : Nat → Nat → List Bool → Cnt (List Bool)
  | 0, _, tail => pure tail
  | v+1, x, tail => do
    let a ← modN x 2
    let b ← divN x 2
    let out ← bitsC v b tail
    pureB (decide (a = 1) :: out)
where
  pureB (bs : List Bool) : Cnt (List Bool) := ⟨bs,3⟩

def readWord : Nat → List Bool → Nat × List Bool
  | 0, xs => (0,xs)
  | _+1, [] => (0,[])
  | v+1, x::xs =>
    let r := readWord v xs
    ((if x then 1 else 0)+2*r.1,r.2)

theorem bits_length (v x : Nat) (tail : List Bool) :
    (bitsC v x tail).val.length = v + tail.length := by
  induction v generalizing x with
  | zero => simp [bitsC]
  | succ v ih =>
    simp only [bitsC, val_bind, modN_val, divN_val, bitsC.pureB, List.length_cons, ih]
    omega

theorem bits_roundtrip (v x : Nat) (tail : List Bool) (hx : x < 2^v) :
    readWord v (bitsC v x tail).val = (x,tail) := by
  induction v generalizing x with
  | zero => have h : x=0 := by simpa using hx
            simp [readWord,bitsC,h]
  | succ v ih =>
    have h := ih (x/2) (by rw [pow_succ] at hx; omega)
    simp only [bitsC,val_bind,modN_val,divN_val,bitsC.pureB,readWord,h]
    by_cases e : x%2=1 <;> simp [e] <;> omega

theorem bits_cost (v x Z : Nat) (tail : List Bool) (hx : x<2^Z) (h₂ : 2<2^Z) :
    (bitsC v x tail).cost ≤ v*(2*cB Z+3) := by
  induction v generalizing x with
  | zero => simp [bitsC]
  | succ v ih =>
    have hc := cN_le_cB hx h₂
    have hp := ih (x/2) ((Nat.div_le_self _ _).trans_lt hx)
    simp only [bitsC,cost_bind,modN_cost,divN_cost,divN_val,bitsC.pureB]
    rw [Nat.succ_mul]
    omega

/-- Header 0/1 constant, 2 NOT, 3 AND, 4 XOR, followed by two
little-endian zero-padded wire indices. Unused input fields are zero. -/
def fields : Gt → Nat × Nat × Nat
  | .const c => (c.val,0,0)
  | .not x => (2,x,0)
  | .and x y => (3,x,y)
  | .xor x y => (4,x,y)

def make : Nat → Nat → Nat → Gt
  | 0,_,_ => .const 0
  | 1,_,_ => .const 1
  | 2,x,_ => .not x
  | 3,x,y => .and x y
  | _,x,y => .xor x y

private theorem field_spec (g : Gt) : make (fields g).1 (fields g).2.1 (fields g).2.2 = g := by
  cases g with
  | const c =>
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl <;> rfl
  | not => rfl
  | and => rfl
  | xor => rfl

def emitGate (v : Nat) (g : Gt) (tail : List Bool) : Cnt (List Bool) := do
  let a := fields g
  let t ← bitsC v a.2.2 tail
  let t ← bitsC v a.2.1 t
  bitsC 3 a.1 t

def parseGate (v : Nat) (xs : List Bool) : Gt × List Bool :=
  let (tag,ys) := readWord 3 xs
  let (l,zs) := readWord v ys
  let (r,tail) := readWord v zs
  (make tag l r,tail)

private theorem fields_fit {M : Nat} (hM : 0<M) (g : Gt) (hg : g.Reads M) :
    (fields g).1 < 2^3 ∧ (fields g).2.1 < M ∧ (fields g).2.2 < M := by
  cases g with
  | const c => exact ⟨(ZMod.val_lt c).trans (by decide),hM,hM⟩
  | not x => exact ⟨by change 2 < 8; decide,hg,hM⟩
  | and x y => exact ⟨by change 3 < 8; decide,hg⟩
  | xor x y => exact ⟨by change 4 < 8; decide,hg⟩

private theorem reads_mono {g : Gt} {x y : Nat} (h : g.Reads x) (hxy : x ≤ y) : g.Reads y := by
  cases g with
  | const _ => trivial
  | not _ => exact h.trans_le hxy
  | and _ _ | xor _ _ => exact ⟨h.1.trans_le hxy,h.2.trans_le hxy⟩

private theorem parse_emit (v : Nat) (g : Gt) (tail : List Bool) (hg : g.Reads (2^v)) :
    parseGate v (emitGate v g tail).val = (g,tail) := by
  obtain ⟨ht,hl,hr⟩ := fields_fit (Nat.two_pow_pos _) g hg
  simp only [parseGate,emitGate,val_bind,bits_roundtrip _ _ _ ht,bits_roundtrip _ _ _ hl,
    bits_roundtrip _ _ _ hr,field_spec]

private theorem emit_length (v : Nat) (g : Gt) (tail : List Bool) :
    (emitGate v g tail).val.length = 3+2*v+tail.length := by
  simp only [emitGate,val_bind,bits_length]
  omega

def gateCharge (v : Nat) := 2*v*(2*cB v+3)+3*(2*cB 3+3)

private theorem emit_cost (v : Nat) (g : Gt) (tail : List Bool) (hv : 2<2^v)
    (hg : g.Reads (2^v)) : (emitGate v g tail).cost ≤ gateCharge v := by
  obtain ⟨ht,hl,hr⟩ := fields_fit (Nat.two_pow_pos _) g hg
  have a := bits_cost v _ _ tail hr hv
  have b := bits_cost v _ _ (bitsC v (fields g).2.2 tail).val hl hv
  have c := bits_cost 3 _ 3 (bitsC v (fields g).2.1 (bitsC v (fields g).2.2 tail).val).val ht (by decide)
  simp only [emitGate,cost_bind]
  unfold gateCharge
  rw [show 2*v*(2*cB v+3) = v*(2*cB v+3)+v*(2*cB v+3) by ring]
  omega

def emit (v : Nat) : List Gt → Cnt (List Bool)
  | [] => pure []
  | g::gs => do
    let tail ← emit v gs
    emitGate v g tail

def parse (v : Nat) : Nat → List Bool → List Gt × List Bool
  | 0,xs => ([],xs)
  | n+1,xs =>
    let (g,ys) := parseGate v xs
    let (gs,t) := parse v n ys
    (g::gs,t)

/-- Joint roundtrip, exact number of bits, and charged extraction/writing cost. -/
theorem serialises (v : Nat) (gs : List Gt) (hv : 2<2^v) (hg : ∀ g∈gs, g.Reads (2^v)) :
    parse v gs.length (emit v gs).val = (gs,[]) ∧
      (emit v gs).val.length = gs.length*(3+2*v) ∧
      (emit v gs).cost ≤ gs.length*gateCharge v := by
  induction gs with
  | nil => simp [emit,parse]
  | cons g gs ih =>
    obtain ⟨hp,hl,hc⟩ := ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    have hh := hg g (by simp)
    constructor
    · simp only [List.length_cons,parse,emit,val_bind,parse_emit v g _ hh,hp]
    constructor
    · simp only [emit,val_bind,emit_length,hl,List.length_cons,Nat.succ_mul]
      omega
    · simpa only [emit,cost_bind,List.length_cons,Nat.succ_mul] using Nat.add_le_add hc
        (emit_cost v g (emit v gs).val hv hh)

/-- The counted constructor (including public layout), followed by the counted bit writer. -/
def write {k r : Nat} (q : Scheme k r) (hk : 0<k) (hr : 0<r)
    (h C w s v : Nat) : Cnt (List Bool) := do
  let gs ← ProductSetup.compiler q hk hr C h w s
  emit v gs

theorem product {k r : Nat} (q : Scheme k r) (cert : TensorCertificate q)
    (hk : 0<k) (hr : 0<r) (h C m w s v : Nat) (hc : CoeffBound q C m)
    (hm : 1≤m) (hs : m≤2^s) :
    let P := ProductSetup.compiler q hk hr C h w s
    let W := SignedDivision.width (ExactProduct.divideBits q C w s h)
    let A := (2*cells k h)*W
    2 < 2^v → A + P.val.length ≤ 2^v →
      parse v P.val.length (write q hk hr h C w s v).val = (P.val,[]) ∧
      (write q hk hr h C w s v).val.length = P.val.length*(3+2*v) ∧
      (write q hk hr h C w s v).cost ≤ P.cost + P.val.length*gateCharge v := by
  dsimp only
  intro hv hcap
  let L := cells k h
  have ha : Smaller (IndexCost.contiguous k h 0) (2*L) := fun i j => by
    have hh := xy_lt k h i j; unfold IndexCost.contiguous; dsimp [L]; omega
  have hb : Smaller (IndexCost.contiguous k h L) (2*L) := fun i j => by
    have hh := xy_lt k h i j; unfold IndexCost.contiguous; dsimp [L] at *; omega
  have wf := (ExactProduct.circuit q cert h (2*L) w C m s hc hm hs _ _ ha hb
    (fun _ => 0) (by simp)).1
  rw [← ProductSetup.compiler_value q hk hr C h w s] at wf
  obtain ⟨hp,hl,hcost⟩ := serialises v _ hv (fun g hg => by
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hg
    rw [← he]
    exact reads_mono (wf j hj) (by dsimp [L] at *; omega))
  exact ⟨hp,hl,by simpa only [write,cost_bind] using Nat.add_le_add_left hcost _⟩

/-- A bound on the number of gates is sufficient to set the identifier width
in advance. Both parameters are independent of the matrix entries. -/
theorem field_width (inputs gateBound : Nat) :
    let v := 2+(inputs+gateBound).size
    2 < 2^v ∧ inputs+gateBound ≤ 2^v := by
  dsimp only
  constructor
  · exact (by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

end LinearQuerySynthesis.RandomSubcubic.ProductSerial
