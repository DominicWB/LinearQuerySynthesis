import LinearQuerySynthesis.RandomSubcubic.RecordCostFront
import LinearQuerySynthesis.RandomSubcubic.RecordCostBridge
import LinearQuerySynthesis.Gen.AExpr

/-! Counted outer oracle generator. From public dimensions, a counted root pin
stream and a counted recursive core, it generates (rather than receiving)
the mixed-radix decoder, connects the root, builds final parity, computes
the serialization width, and writes the canonical file actually evaluated by
`PublishedBit.answer`. Local record/leaf and root-program costs remain explicit. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordCostOracle
open SLC Exec Gen OracleRecords AssembledBit WiredChain PublishedBit
set_option maxHeartbeats 700000

def program {w : ℕ} (Z K A N R Jt : ℕ) (ps : Cnt (List (RootPins.Pin w)))
    (core : Cnt Circuit) : Cnt (List Gt) := do
  let d ← addN A 1
  let span ← mulN N R
  let n ← addN Jt 1
  let tags ← mulN n 8
  let f ← RecordCostFront.generate Z K A d span R tags
  let inputs ← ps
  let c ← core
  RecordCostShell.assemble K A f.code f.tag f.reg f.flag inputs c

def publicBill (_K A N R Jt : ℕ) := cN A 1+cN N R+cN Jt 1+cN (Jt+1) 8

theorem compose {w : ℕ} (Z K A N R J : ℕ) (ps : Cnt (List (RootPins.Pin w))) (c : Cnt Circuit)
    (d : RecordCostFront.Decoder) (pins : List (RootPins.Pin w)) (u : Circuit)
    (hd : (RecordCostFront.generate Z K A (A+1) (N*R) R ((J+1)*8)).val=d)
    (hp : ps.val=pins) (hc : c.val=u) :
    let g := program Z K A N R J ps c
    let tail := RecordCostShell.assemble K A d.code d.tag d.reg d.flag pins u
    g.val=tail.val ∧ g.cost=publicBill K A N R J+(RecordCostFront.generate Z K A (A+1) (N*R) R ((J+1)*8)).cost+ps.cost+c.cost+tail.cost := by
  dsimp only
  simp only [program,val_bind,cost_bind,addN_val,mulN_val,addN_cost,mulN_cost,hd,hp,hc,publicBill]
  exact ⟨trivial,by omega⟩

variable {C : Config} [NeZero C.Q] {k rank : ℕ} {sch : Bilinear.Scheme k rank} {hk : 1<k}
    {b : Bank C} {X : ArrayAt C C.J}

def budget (Z : ℕ) (P : Pieces sch hk b X) (pinCost coreCost : ℕ) :=
  publicBill (K C) (A C) (N C) (R C) (Jt C) +
  RecordCostFront.bill Z (K C) (A C) (D C) (N C*R C) (R C) ((Jt C+1)*8)+pinCost+coreCost+
  RecordCostShell.bill Z (W C) (K C) (front C).length P.ps.length (RecordCostBridge.core P).code.length

theorem generate (P : Pieces sch hk b X) {Z : ℕ}
    (h0 : RecordCostFront.fit Z (K C) (A C) (D C)) (h1 : RecordCostBridge.fit Z P)
    (ps : Cnt (List (RootPins.Pin (W C)))) (c : Cnt Circuit)
    (hp : ps.val=P.ps) (hc : c.val=RecordCostBridge.core P) :
    let g := program Z (K C) (A C) (N C) (R C) (Jt C) ps c
    g.val=PublishedBit.gates P ∧ g.cost≤budget Z P ps.cost c.cost := by
  dsimp only
  obtain ⟨n,r,span,reg,tag⟩ := caps C
  have f := RecordCostFront.generated (by unfold D; omega : 0<D C) (Nat.mul_pos n r) r
    (by omega : 0<(Jt C+1)*8) span reg tag h0
  have h := RecordCostBridge.shell P h1
  let dec := RecordCostFront.generate Z (K C) (A C) (D C) (N C*R C) (R C) ((Jt C+1)*8)
  have dv : dec.val=⟨front C,field C 1,field C 3,field C 4⟩ := f.1
  have dc : dec.cost≤_ := f.2
  dsimp only [dec,D] at dv dc
  dsimp only at h
  obtain ⟨v,e⟩ := compose Z (K C) (A C) (N C) (R C) (Jt C) ps c ⟨front C,field C 1,field C 3,field C 4⟩ P.ps (RecordCostBridge.core P) dv hp hc
  dsimp only at v e
  constructor
  · exact Eq.trans v h.1
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left dc _) _) _) h.2

/-- Serialisation width is computed from the gate count. This avoids a
circular assumption that the exact number of gates is known before emission. -/
def write (K A : ℕ) (body : Cnt (List Gt)) : Cnt (List Bool) := do
  let gs ← body
  let n ← addN K A
  let g ← lenC gs
  let s ← addN n g
  let u ← addN s 1
  let v ← clogC u
  let w ← addN 3 v
  ProductSerial.emit w gs

theorem write_val (P : Pieces sch hk b X) (gs : Cnt (List Gt)) (h : gs.val=PublishedBit.gates P) :
    (write (K C) (A C) gs).val=(PublishedBit.file P).val := by
  simp only [write,val_bind,addN_val,lenC_val,clogC_val,h]
  rfl

theorem write_cost (P : Pieces sch hk b X) {Z : ℕ} (hZ : 3≤Z)
    (ha : K C+A C+PublishedBit.G P+1<2^Z)
    (gs : Cnt (List Gt)) (h : gs.val=PublishedBit.gates P) :
    (write (K C) (A C) gs).cost ≤ gs.cost +
      (PublishedBit.G P+3*Z+6)*cB Z+(PublishedBit.G P)*ProductSerial.gateCharge (PublishedBit.v P) := by
  let G := PublishedBit.G P
  let u := K C+A C+G+1
  have ub : u<2^Z := ha
  have a := cN_le_cB (by omega : K C<2^Z) (by omega : A C<2^Z)
  have lc := lenC_cost_le (l:=gs.val) (by rw [h]; change G<2^Z; dsimp [u] at ub; omega)
  have sz : gs.val.length=G := congrArg List.length h
  rw [sz] at lc
  have b := cN_le_cB (by dsimp [u] at ub; omega : K C+A C<2^Z) (by dsimp [u] at ub;omega : G<2^Z)
  have e := cN_le_cB (by dsimp [u] at ub;omega : K C+A C+G<2^Z) (by omega : 1<2^Z)
  have co := clogC_cost_le (by omega : 2≤Z) ub
  have lv : Nat.clog 2 u ≤ Z := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr ub.le
  have pow := Nat.lt_two_pow_self (n:=Z)
  have c := cN_le_cB (by omega : 3<2^Z) (by omega : Nat.clog 2 u<2^Z)
  have fileCost := (PublishedBit.spec P).2.2.2.2.1
  simp only [write,cost_bind,lenC_val,addN_val,addN_cost,clogC_val]
  rw [sz]
  have canon : 3+Nat.clog 2 u=PublishedBit.v P := rfl
  change gs.cost+(cN (K C) (A C)+((lenC gs.val).cost+(cN (K C+A C) G+
    (cN (K C+A C+G) 1+((clogC u).cost+(cN 3 (Nat.clog 2 u)+(ProductSerial.emit (3+Nat.clog 2 u) gs.val).cost)))))) ≤ _
  rw [canon,h]
  rw [h] at lc
  change (ProductSerial.emit (PublishedBit.v P) (PublishedBit.gates P)).cost≤G*ProductSerial.gateCharge (PublishedBit.v P) at fileCost
  change _ ≤ gs.cost + (G+3*Z+6)*cB Z + G * ProductSerial.gateCharge (PublishedBit.v P)
  simp only [Nat.add_mul] at co ⊢
  omega

end LinearQuerySynthesis.RandomSubcubic.RecordCostOracle
