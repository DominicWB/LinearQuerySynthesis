import LinearQuerySynthesis.RandomSubcubic.RecordColumnFloors
/-! One gate list from installed stage arrays and the live row-index register
to all cumulative floors of the actual internal-column masses. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumn.Arrays.Route
open SLC Exec FbC TermS Matrix ComplexFeedbackInput
variable {P : Shape} {d : ℕ} (R : Route P d)

theorem live_floors {Q n L base ea ez va vz wr wa wz zp op : ℕ} (hs : P.s≤2^n)
    {x : ℕ → ZMod 2} (zlt : zp<base) (olt : op<base) (z0 : x zp=0) (o1 : x op=1)
    {A : QArr d d} {Z : QArr P.s P.s} {a : ArrayPins d} {z : ArrayPins P.s}
    (hA : ArrayAtPins wa base ea va A a x) (hZ : ArrayAtPins wz base ez vz Z z x)
    (diagonal : Z.get=Matrix.diagonal fun l => Z.get l l)
    {reg : List ℕ} {i : Fin P.s} (hr : Holds x reg wr (i.val:ℤ)) (ir : Below base reg)
    (hw : 1≤wr) (signed : InRange wr (i.val:ℤ)) (hE : P.E=E ea ez P.b+E ea ez P.b) :
    let e := E ea ez P.b
    let w := wide n e va vz L
    let w' := RecordColumnMass.wide L P.k Q w
    let D := RecordColumnMass.dim L P.k
    let pins := R.portInputs n e ea ez va vz L zp a z reg
    let gs := Seed.code P w e L base zp op pins
    let r := fun j (c : Fin P.k) q => Seed.port P w e L base zp op pins j c.val q
    let next := base+gs.length
    let fs := RecordColumnMass.code L P.k Q P.b w next zp op r
    let circuit := gs++fs
    WF base circuit ∧ circuit.length≤6*w^2*(P.n*16+L*P.stride*(4*P.s+2))+84*w'^2*(D+1) ∧
    ∀ j≤D,
      let ms := fun t => colMassQ P.b Z (QArr.ofMat ((R.D A)*Z.get)) (R.C A) i
                            (RecordColumnMass.atLabel L P.k t)
      let v := ((cumF Q ms j:ℕ):ℤ)
      let ws := RecordColumnMass.out L P.k Q P.b w next zp op r j
      Holds (run x base circuit) ws w' v ∧ Below (base+circuit.length) ws ∧ InRange w' v := by
  let e := E ea ez P.b
  let w := wide n e va vz L
  let pins := R.portInputs n e ea ez va vz L zp a z reg
  let gs := Seed.code P w e L base zp op pins
  let r := fun j (c : Fin P.k) q => Seed.port P w e L base zp op pins j c.val q
  have prev := R.live (L:=L) hs zlt olt z0 o1 hA hZ diagonal hr ir hw signed hE
  obtain ⟨wf,len,vals⟩ := prev
  have we : 1≤w := by unfold w wide Shape.W; omega
  have bp : base≤base+gs.length := Nat.le_add_right ..
  have f := RecordColumnMass.floors (Q:=Q) (L:=L) (b:=P.b)
    (Z:=Z) (X:=QArr.ofMat ((R.D A)*Z.get)) (C:=R.C A) (i:=i)
    we (zlt.trans_le bp) (olt.trans_le bp)
    ((run_lt _ _ gs zlt).trans z0) ((run_lt _ _ gs olt).trans o1) r vals
  obtain ⟨fw,fl,out⟩ := f
  refine ⟨WF_append wf fw,?_,?_⟩
  · exact List.length_append ▸ Nat.add_le_add len fl
  · intro j hj
    simpa only [run_append,List.length_append,Nat.add_assoc] using out j hj

end LinearQuerySynthesis.RandomSubcubic.RecordColumn.Arrays.Route
