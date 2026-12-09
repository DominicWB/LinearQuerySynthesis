import LinearQuerySynthesis.RandomSubcubic.RecordCostRootPins
import LinearQuerySynthesis.RandomSubcubic.RecordCostParity

/-! Assembly of the hardwired root, single recursive word circuit and last
parity into one gate list. This is counted construction of gates in addition
to the cost of generating its frontend and recursive core. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordCostShell
open SLC Exec Gen WiredChain WiredChainEmit WiredProduct RootPins

/-- The decoder fields are small lists. The flag is the first bit, the
tag and register words are only scanned inside `RecordCostRootPins.body`. -/
def assemble {w : ℕ} (K A : ℕ) (front : List Gt) (tag reg flag : List ℕ)
    (ps : List (Pin w)) (core : Circuit) : Cnt (List Gt) := do
  let n ← addN K A
  let f ← lenC front
  let b ← addN n f
  let c ← RecordCostRootPins.body b tag reg ps core
  let g ← lenC c.code
  let e ← addN b g
  let f₀ ← (⟨flag.getD 0 0,1⟩ : Cnt ℕ)
  let par ← RecordCostParity.finish e f₀ c.out
  let tail ← prependC c.code par
  prependC front tail

def bill (Z w K j m g : ℕ) :=
  let h := m+g+3
  RecordCostRootPins.overhead Z w m g K + K*(4*cB Z+2)+cB Z+2 +
    (j+h+3)*cB Z+1+h+j

private theorem ports_fn {K : ℕ} (xs : List ℕ) (hx : xs.length=K) (f : ℕ → ℕ) :
    xs.map f = List.ofFn (fun i : Fin K => f (xs.getD i.val 0)) := by
  apply List.ext_getElem
  · simp [hx]
  · intro i hi hi'
    have h : i<xs.length := by simpa using hi
    simp only [List.getElem_ofFn,List.getElem_map,List.getD_eq_getElem _ _ h]

theorem spec {Z w K A : ℕ} (F : List Gt) (tag reg flags : List ℕ)
    (ps : List (Pin w)) (core : Circuit) (H : CircuitOK ps.length K core)
    (ht : tag.length=w) (hr : reg.length=w)
    (fit : K+A+F.length + w + ps.length+core.code.length + 2*K + 8<2^Z) :
    let b := K+A+F.length
    let pins := ps.map (pin b tag reg)
    let body := RootPins.headG++link (b+2) pins core.code
    let outs := fun j : Fin K => port (b+2) (ps.length+core.code.length) (core.out.getD j 0)
    let G := assemble K A F tag reg flags ps core
    G.val=F++(body++ParityAnswer.finish (b+body.length) (flags.getD 0 0) outs Fin.val) ∧
    G.cost≤bill Z w K F.length ps.length core.code.length := by
  dsimp only
  let b := K+A+F.length
  let pins := ps.map (pin b tag reg)
  let c := RootPins.headG++link (b+2) pins core.code
  let outs := core.out.map (port (b+2) (ps.length+core.code.length))
  have body := RecordCostRootPins.body_spec tag reg ht hr ps core H (Z:=Z) (b:=b) (by dsimp [b]; omega)
  change (RecordCostRootPins.body b tag reg ps core).val=⟨c,outs⟩ ∧ _ at body
  have length : c.length=ps.length+core.code.length+3 := by
    simp only [c,RootPins.headG,List.length_append,List.length_cons,List.length_nil,WiredProduct.length,pins,List.length_map]
    omega
  let word := fun j : Fin K => port (b+2) (ps.length+core.code.length) (core.out.getD j 0)
  have outEq : outs=List.ofFn word := ports_fn core.out H.width _
  have os : outs.length=K := by simp [outs,H.width]
  have pf := RecordCostParity.value (b+c.length) (flags.getD 0 0) word
  have pc := RecordCostParity.cost (base:=b+c.length) (flag:=flags.getD 0 0) outs (by omega : 2<2^Z)
    (by dsimp [b]; rw [length,os]; omega)
  rw [os] at pc
  have m : (lenC F).cost≤F.length*cB Z := lenC_cost_le (by omega)
  have g : (lenC c).cost≤c.length*cB Z := lenC_cost_le (by omega)
  have u := cN_le_cB (by omega : K<2^Z) (by omega : A<2^Z)
  have v := cN_le_cB (by omega : K+A<2^Z) (by omega : F.length<2^Z)
  have t := cN_le_cB (by dsimp [b]; omega : b<2^Z) (by omega : c.length<2^Z)
  simp only [assemble,val_bind,cost_bind,addN_val,addN_cost,lenC_val]
  change _ ∧ _+(_+(_+((RecordCostRootPins.body b tag reg ps core).cost+_)))≤_
  rw [body.1]
  constructor
  · simp only [(prepend_spec ..).1]
    change F++(c++(RecordCostParity.finish (b+c.length) _ outs).val)=_
    rw [outEq,pf]
  · change _+(_+(_+(_+(_+(_+(1+(_+((prependC c _).cost+(prependC F _).cost))))))))≤_
    rw [(prepend_spec c _).2,(prepend_spec F _).2]
    have bc := body.2
    dsimp only [b] at pc t
    dsimp only [bill]; rw [←length]
    simp only [Nat.add_mul]
    omega

end LinearQuerySynthesis.RandomSubcubic.RecordCostShell
