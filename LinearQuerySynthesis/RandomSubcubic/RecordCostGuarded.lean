import LinearQuerySynthesis.RandomSubcubic.RecordCostFile
import LinearQuerySynthesis.RandomSubcubic.RecordDispatchOracle

/-! Costed gate-list generation specialised to the new guarded continuation
semantics. Only syntactic validity is needed for the generator theorem;
payload correctness is checked independently by `RecordDispatchStage.published`.
In particular, no canonical encoding of a failed child is required. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordCostGuarded
open SLC Exec Gen OracleRecords AssembledBit WiredChain RecordDispatchStage

variable {C : Config} [NeZero C.Q]

theorem guarded (es : ℕ → ℕ) (X : ArrayAt C C.J) (B : ℕ→Body) (leaf : Circuit)
    (rp : Cnt (List (RootPins.Pin (W C)))) (co : Cnt Circuit)
    (pinEq : rp.val=RecordRoot.rootPorts (W C) (es C.J) X)
    (eq : co.val=build (width C es) (stages C es B) leaf C.J)
    (H : CircuitOK rp.val.length (K C) co.val)
    {Z : ℕ} (h0 : RecordCostFront.fit Z (K C) (A C) (D C))
    (h1 : K C+A C+(front C).length+W C+rp.val.length+co.val.code.length+2*K C+8<2^Z) :
    let gs := RecordCostOracle.program Z (K C) (A C) (N C) (R C) (Jt C) rp co
    gs.val=gateList C es X B leaf ∧
    (RecordCostOracle.write (K C) (A C) gs).val=(encoded C es X B leaf).val ∧
    gs.cost≤RecordCostOracle.publicBill (K C) (A C) (N C) (R C) (Jt C)+
      RecordCostFront.bill Z (K C) (A C) (D C) (N C*R C) (R C) ((Jt C+1)*8)+rp.cost+co.cost+
      RecordCostShell.bill Z (W C) (K C) (front C).length rp.val.length co.val.code.length := by
  dsimp only
  obtain ⟨hn,hr,hspan,hrb,ht⟩ := caps C
  have d := RawFields.decode (by unfold D; omega : 0<D C) (show A C≤D C by unfold D; omega)
    (Nat.mul_pos hn hr) hr (by omega : 0<(Jt C+1)*8) hspan hrb ht (fun _ : Fin (K C+A C) => (0:ZMod 2))
  have S := RecordCostShell.spec (front C) (field C 1) (field C 3) (field C 4) rp.val co.val H
    d.2.2.1.1 d.2.2.2.1.1 h1
  let shell := RecordCostShell.assemble (K C) (A C) (front C) (field C 1) (field C 3) (field C 4) rp.val co.val
  have sem : shell.val=AssembledBit.emit C rp.val co.val := S.1
  have sc : shell.cost≤_ := S.2
  have F := RecordCostFront.generated (by unfold D;omega : 0<D C) (Nat.mul_pos hn hr) hr
    (by omega : 0<(Jt C+1)*8) hspan hrb ht h0
  let dec := RecordCostFront.generate Z (K C) (A C) (D C) (N C*R C) (R C) ((Jt C+1)*8)
  have dv : dec.val=⟨front C,field C 1,field C 3,field C 4⟩ := F.1
  have dc : dec.cost≤_ := F.2
  dsimp only [dec,D] at dv dc
  obtain ⟨gv,gc⟩ := RecordCostOracle.compose Z (K C) (A C) (N C) (R C) (Jt C) rp co
    ⟨front C,field C 1,field C 3,field C 4⟩ rp.val co.val dv rfl rfl
  dsimp only at gv gc
  let prog := RecordCostOracle.program Z (K C) (A C) (N C) (R C) (Jt C) rp co
  have val : prog.val=AssembledBit.emit C rp.val co.val := gv.trans sem
  rw [pinEq,eq] at val
  change prog.val=gateList C es X B leaf at val
  refine ⟨val,?_,?_⟩
  · change (RecordCostOracle.write (K C) (A C) prog).val=_
    simp only [RecordCostOracle.write,val_bind,addN_val,lenC_val,clogC_val,val]
    rfl
  · rw [gc]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left dc _) _) _) sc

/-- Writing overhead for the guarded output or any other emitted circuit.
Use the serialization-cost component of `RecordDispatchStage.published`
with `guarded`; an equality of file values is not a cost bound. -/
theorem writing {K A Z : ℕ} (gs : Cnt (List Gt)) (hz : 3≤Z) (ha : K+A+gs.val.length+1<2^Z)
    (bytes : (ProductSerial.emit (EvaluateBit.width (K+A) gs.val.length) gs.val).cost ≤
      gs.val.length*ProductSerial.gateCharge (EvaluateBit.width (K+A) gs.val.length)) :
    (RecordCostOracle.write K A gs).cost ≤ gs.cost +
      (gs.val.length+3*Z+6)*cB Z+gs.val.length*ProductSerial.gateCharge (EvaluateBit.width (K+A) gs.val.length) := by
  let G := gs.val.length
  let u := K+A+G+1
  have ub : u<2^Z := ha
  have a := cN_le_cB (by omega : K<2^Z) (by omega : A<2^Z)
  have lc := lenC_cost_le (l:=gs.val) (by omega : gs.val.length<2^Z)
  have b := cN_le_cB (by dsimp [u] at ub; omega : K+A<2^Z) (by dsimp [u] at ub;omega : G<2^Z)
  have e := cN_le_cB (by dsimp [u] at ub;omega : K+A+G<2^Z) (by omega : 1<2^Z)
  have co := clogC_cost_le (by omega : 2≤Z) ub
  have lv : Nat.clog 2 u≤Z := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr ub.le
  have pow := Nat.lt_two_pow_self (n:=Z)
  have c := cN_le_cB (by omega : 3<2^Z) (by omega : Nat.clog 2 u<2^Z)
  simp only [RecordCostOracle.write,cost_bind,lenC_val,addN_val,addN_cost,clogC_val]
  change gs.cost+(cN K A+((lenC gs.val).cost+(cN (K+A) G+
    (cN (K+A+G) 1+((clogC u).cost+(cN 3 (Nat.clog 2 u)+(ProductSerial.emit (3+Nat.clog 2 u) gs.val).cost)))))) ≤ _
  change (ProductSerial.emit (3+Nat.clog 2 u) gs.val).cost≤G*ProductSerial.gateCharge (3+Nat.clog 2 u) at bytes
  change (lenC gs.val).cost≤G*cB Z at lc
  change _ ≤ gs.cost + (G+3*Z+6)*cB Z+G*ProductSerial.gateCharge (3+Nat.clog 2 u)
  simp only [Nat.add_mul] at co ⊢
  omega

end LinearQuerySynthesis.RandomSubcubic.RecordCostGuarded
