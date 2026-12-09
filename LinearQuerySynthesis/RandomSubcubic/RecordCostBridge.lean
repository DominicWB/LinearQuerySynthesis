import LinearQuerySynthesis.RandomSubcubic.RecordCostShell
import LinearQuerySynthesis.RandomSubcubic.PublishedBit

/-! Specialise the counted outer assembler to exactly the oracle gate list
used by the published-bit theorem. The size of the recursive core appears
linearly here; selecting a root pin only scans a short decoded field. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordCostBridge
open SLC Exec Gen OracleRecords AssembledBit WiredChain RootPins WiredProduct PublishedBit

variable {C : Config} [NeZero C.Q] {k rank : ℕ} {sch : Bilinear.Scheme k rank} {hk : 1<k}
    {b : Bank C} {X : ArrayAt C C.J}

def core (P : Pieces sch hk b X) := build P.n P.st P.t C.J

theorem fit_core (P : Pieces sch hk b X) : CircuitOK P.ps.length (K C) (core P) := by
  rw [P.len]
  exact (WiredChainOracle.finite b (OracleRecords.engine b (ExactQArr.fastKernel sch hk))
    P.n P.st P.t P.enc P.adm P.terminal P.stages P.leaf P.step).1

def fit (Z : ℕ) (P : Pieces sch hk b X) := K C+A C+(front C).length+W C+P.ps.length+
  (core P).code.length+2*K C+8<2^Z

theorem shell (P : Pieces sch hk b X) {Z : ℕ} (fitZ : fit Z P) :
    let G := RecordCostShell.assemble (K C) (A C) (front C) (field C 1) (field C 3) (field C 4) P.ps (core P)
    G.val=PublishedBit.gates P ∧ G.cost≤RecordCostShell.bill Z (W C) (K C) (front C).length
      P.ps.length (core P).code.length := by
  obtain ⟨hN,hR,hs,hr,ht⟩ := caps C
  have d := RawFields.decode (by unfold D; omega : 0<D C) (show A C≤D C by unfold D; omega)
    (Nat.mul_pos hN hR) hR (by omega : 0<(Jt C+1)*8) hs hr ht (fun _ : Fin (K C+A C) => (0:ZMod 2))
  exact RecordCostShell.spec (front C) (field C 1) (field C 3) (field C 4) P.ps (core P)
    (fit_core P) d.2.2.1.1 d.2.2.2.1.1 fitZ

end LinearQuerySynthesis.RandomSubcubic.RecordCostBridge
