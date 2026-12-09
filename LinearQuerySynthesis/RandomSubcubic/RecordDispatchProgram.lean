import LinearQuerySynthesis.RandomSubcubic.RecordDispatchBuild
import LinearQuerySynthesis.RandomSubcubic.RecordCostGuarded

/-! One generator from counted local body/leaf/root constructors to the file
used by the quantum oracle. Its local inputs produce numerical and payload
wires, not already proven complete dispatchers. The log-width and finite
address-fit conditions are explicit; public integer sizes are parameters. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchProgram
open SLC Exec Gen OracleRecords WiredProduct WiredChain AssembledBit RecordDispatchStage
set_option maxHeartbeats 1200000
variable {C : Config} [NeZero C.Q]

def gen (C : Config) (es : ℕ→ℕ) (body : ℕ→Cnt Body) (i : ℕ) : Cnt Step := do
  let x ← body i
  RecordDispatchEmit.after (width C es (i+1)) i (W C) (K C) x

def core (C : Config) (es : ℕ→ℕ) (body : ℕ→Cnt Body) (t : Cnt Circuit) :=
  WiredChainEmit.compile (width C es) (gen C es body) t C.J

def list (C : Config) (Z : ℕ) (es : ℕ→ℕ) (body : ℕ→Cnt Body) (t : Cnt Circuit)
    (rp : Cnt (List (RootPins.Pin (W C)))) :=
  RecordCostOracle.program Z (K C) (A C) (N C) (R C) (Jt C) rp (core C es body t)

def localBill (Z W K L : ℕ) := (L+24*W+7*K+25)*cB Z+L+12*W+3*K+26
/-- Each supplied constructor appears once per level. Relocating the child
and computing the new wire identifiers are charged on top. -/
def bill (C : Config) (Z : ℕ) (es : ℕ→ℕ) (body : ℕ→Cnt Body) (t : Cnt Circuit) : ℕ→ℕ
  | 0 => t.cost
  | j+1 =>
    let a := gen C es body
    let w := K C
    let n := width C es
    (body j).cost+localBill Z (W C) w (body j).val.code.length+bill C Z es body t j+
      WiredChainEmit.overhead Z (a j).val.code.length (n j) (count n w (fun i => (a i).val) t.val j) w

def Scope (C : Config) (Z : ℕ) (es : ℕ→ℕ) (body : ℕ→Cnt Body) : Prop :=
  ∀ i<C.J, width C es (i+1)+(body i).val.code.length+4*W C+8*(2*(i+1)+1)+6*K C+24<2^Z

theorem gen_spec (body : ℕ→Cnt Body) (es : ℕ→ℕ) (Z i : ℕ) (hi : i<C.J)
    (h : Body.Layout C es i (body i).val) (cap : Scope C Z es body) :
    (gen C es body i).val=(body i).val.step C es i ∧
      (gen C es body i).cost≤(body i).cost+localBill Z (W C) (K C) (body i).val.code.length := by
  obtain ⟨a,b⟩ := RecordDispatchEmit.after_spec (body i).val es i hi h (cap i hi)
  exact ⟨a,Nat.add_le_add_left b _⟩

private theorem limit (body : ℕ→Cnt Body) (es : ℕ→ℕ) (Z j : ℕ) (hj : j≤C.J) (t : Cnt Circuit)
    (h : ∀ i<C.J, Body.Layout C es i (body i).val) (cap : Scope C Z es body) :
    WiredChainEmit.charge Z (K C) (width C es) (gen C es body) t j≤bill C Z es body t j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have hi : j<C.J := by omega
    exact Nat.add_le_add_right (Nat.add_le_add (gen_spec body es Z j hi (h j hi) cap).2 (ih hi.le)) _

private theorem congr {n : ℕ→ℕ} {a b : ℕ→Step} {t : Circuit} (j : ℕ)
    (h : ∀ i<j, a i=b i) : build n a t j=build n b t j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [build,build,h j (by omega),ih (fun i hi => h i (by omega))]

/-- Bitwise equality, the cost of constructing the gate list and of writing
the file, and actual evaluation on every binary address of the same file. -/
theorem generated {k rk : ℕ} {sch : Bilinear.Scheme k rk} {hk : 1<k} (b : Bank C)
    (es : ℕ→ℕ) (X : ArrayAt C C.J) (target : StageWidths.Fits (es C.J) 2 X.get)
    (body : ℕ→Cnt Body) (t : Cnt Circuit) (rp : Cnt (List (RootPins.Pin (W C))))
    (root : rp.val=RecordRoot.rootPorts (W C) (es C.J) X)
    (ht : CircuitOK (width C es 0) (K C) t.val)
    (layout : ∀ i<C.J, Body.Layout C es i (body i).val)
    (Z : ℕ) (hz : 3≤Z) (localSize : Scope C Z es body)
    (frontFits : RecordCostFront.fit Z (K C) (A C) (D C)) :
    let E := engine b (ExactQArr.fastKernel sch hk)
    let bs := fun i => (body i).val
    let co := core C es body t
    let gs := list C Z es body t rp
    let G := (gateList C es X bs t.val).length
    let w := EvaluateBit.width (K C+A C) G
    let f := RecordCostOracle.write (K C) (A C) gs
    let allowance := RecordCostOracle.publicBill (K C) (A C) (N C) (R C) (Jt C)+
      RecordCostFront.bill Z (K C) (A C) (D C) (N C*R C) (R C) ((Jt C+1)*8)+rp.cost+
      bill C Z es body t C.J+RecordCostShell.bill Z (W C) (K C) (front C).length rp.val.length co.val.code.length
    (∀ i≤C.J,width C es i+count (width C es) (K C) (fun j => (gen C es body j).val) t.val i<2^Z) →
    K C+A C+(front C).length+W C+rp.val.length+co.val.code.length+2*K C+8<2^Z →
    K C+A C+G+1<2^Z →
    (∀ x, RecordRoot.admissible C es 0 x → evaluate (width C es 0) t.val (RecordRoot.state C es 0 x)=
      List.ofFn (WiredChainOracle.leaf b E x)) →
    (∀ i<C.J, Body.Words b E es i (bs i)) →
    gs.val=gateList C es X bs t.val ∧ gs.cost≤allowance ∧ f.val=(encoded C es X bs t.val).val ∧
    f.cost≤allowance+(G+3*Z+6)*cB Z+G*ProductSerial.gateCharge w ∧
    ∀ a, let ans := EvaluateBit.evaluate w G f.val (PublishedBit.cells a)
         ans.val=fastBit sch hk b X a ∧ ans.cost≤(K C+A C+G+4)*cB w+G*(1024*(w+1)^3) := by
  intro E bs co gs G w f budget fit h1 h2 leaf words
  have hpow := Nat.lt_two_pow_self (n:=Z)
  have eq (i) (hi : i<C.J) := (gen_spec body es Z i hi (layout i hi) localSize).1
  have s (i) (hi : i<C.J) := ((bs i).assembled b E es i (layout i hi) (words i hi)).1
  obtain ⟨same,cok,_,cc⟩ := WiredChainEmit.compile_spec (width C es) (gen C es body) t
    (by omega : 3<2^Z) ht (fun i hi => (eq i hi).symm ▸ s i hi) fit
  have coEq : co.val=build (width C es) (stages C es bs) t.val C.J := same.trans (congr C.J eq)
  have pin : rp.val.length=width C es C.J := by rw [root];exact RecordRoot.root_length ..
  have cg := cc.trans (limit body es Z C.J le_rfl t layout localSize)
  obtain ⟨raw,out,cost⟩ := RecordCostGuarded.guarded es X bs t.val rp co root coEq (pin.symm ▸ cok) frontFits h1
  change gs.val=gateList C es X bs t.val at raw
  have gEq : gs.val.length=G := congrArg List.length raw
  change f.val=(encoded C es X bs t.val).val at out
  have sc : gs.cost≤budget := cost.trans (Nat.add_le_add_right (Nat.add_le_add_left cg _) _)
  have published := RecordDispatchStage.published (sch:=sch) (hk:=hk) b es X target bs t.val ht layout leaf words
  have wr := published.2.2.2.2.1
  change (ProductSerial.emit w (gateList C es X bs t.val)).cost≤G*ProductSerial.gateCharge w at wr
  have write := RecordCostGuarded.writing gs hz (gEq.symm ▸ h2) (by rw [raw];exact wr)
  rw [gEq] at write
  refine ⟨raw,sc,out,write.trans (Nat.add_le_add_right (Nat.add_le_add_right sc _) _),?_⟩
  intro a
  rw [out]
  exact published.2.2.2.2.2 a
end LinearQuerySynthesis.RandomSubcubic.RecordDispatchProgram
