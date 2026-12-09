import LinearQuerySynthesis.RandomSubcubic.RecordCostOracle
import LinearQuerySynthesis.RandomSubcubic.RecordCostPoly

/-! All remaining program-dependent inputs are local. The constructor calls
each level generator just once, relocates the pieces, constructs the outer
gate list and writes the same file consumed by the indexed evaluator. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordCostFile
open SLC Exec Gen OracleRecords AssembledBit WiredChain PublishedBit

private theorem build_congr (n : ℕ → ℕ) {a b : ℕ → Step} {v u : Circuit} (eq : v=u) (j : ℕ)
    (ha : ∀ i<j,a i=b i) : build n a v j=build n b u j := by
  induction j with
  | zero => exact eq
  | succ j ih => simp only [build,ha j (by omega),ih (by intro i h; exact ha i (by omega))]

variable {C : Config} [NeZero C.Q] {k rank : ℕ} {sch : Bilinear.Scheme k rank} {hk : 1<k}
    {b : Bank C} {X : ArrayAt C C.J}

def make (Z K A N R Jt J : ℕ) {w : ℕ} (n : ℕ → ℕ) (ps : Cnt (List (RootPins.Pin w)))
    (st : ℕ → Cnt Step) (leaf : Cnt Circuit) : Cnt (List Bool) :=
  RecordCostOracle.write K A (RecordCostOracle.program Z K A N R Jt ps (WiredChainEmit.compile n st leaf J))

theorem file (P : Pieces sch hk b X) {Z : ℕ} (hw : 3≤Z)
    (h0 : RecordCostFront.fit Z (K C) (A C) (D C)) (h1 : RecordCostBridge.fit Z P)
    (h2 : K C+A C+G P+1<2^Z)
    (pins : Cnt (List (RootPins.Pin (W C)))) (st : ℕ → Cnt Step) (leaf : Cnt Circuit)
    (pinEq : pins.val=P.ps) (leafEq : leaf.val=P.t) (stEq : ∀ i<C.J,(st i).val=P.st i)
    (levels : ∀ i≤C.J,P.n i+count P.n (K C) (fun j => (st j).val) leaf.val i<2^Z) :
    let f := make Z (K C) (A C) (N C) (R C) (Jt C) C.J P.n pins st leaf
    f.val=(PublishedBit.file P).val ∧
      f.cost ≤ RecordCostOracle.budget Z P pins.cost (WiredChainEmit.charge Z (K C) P.n st leaf C.J)+
      (G P+3*Z+6)*cB Z+(G P)*ProductSerial.gateCharge (PublishedBit.v P) := by
  dsimp only
  have pow := Nat.lt_two_pow_self (n:=Z)
  obtain ⟨e,_,_,cs⟩ := WiredChainEmit.compile_spec P.n st leaf (by omega : 3<2^Z)
    (leafEq.symm ▸ P.terminal) (fun i hi => (stEq i hi).symm ▸ P.stages i hi) levels
  let co := WiredChainEmit.compile P.n st leaf C.J
  have coEq : co.val=RecordCostBridge.core P := e.trans (build_congr P.n leafEq _ stEq)
  let gs := RecordCostOracle.program Z (K C) (A C) (N C) (R C) (Jt C) pins co
  obtain ⟨v,bc⟩ := RecordCostOracle.generate P h0 h1 pins co pinEq coEq
  have vc : gs.val=PublishedBit.gates P := v
  have w := RecordCostOracle.write_cost P hw h2 gs vc
  refine ⟨RecordCostOracle.write_val P gs vc,?_⟩
  have mono : RecordCostOracle.budget Z P pins.cost co.cost≤
      RecordCostOracle.budget Z P pins.cost (WiredChainEmit.charge Z (K C) P.n st leaf C.J) := by
    unfold RecordCostOracle.budget
    exact Nat.add_le_add_right (Nat.add_le_add_left cs _) _
  exact w.trans (Nat.add_le_add_right (Nat.add_le_add_right (bc.trans mono) _) _)

end LinearQuerySynthesis.RandomSubcubic.RecordCostFile
