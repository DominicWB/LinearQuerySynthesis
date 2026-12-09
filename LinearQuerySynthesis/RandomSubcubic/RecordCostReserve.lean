import LinearQuerySynthesis.RandomSubcubic.RecordCostLedger

/-! Width for generation can be reserved in advance from a public envelope
for the address, state and gate counts. The actual generated gate list is not
consulted in choosing it. The serialization width is still computed exactly
after construction. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordCostReserve
open SLC Exec Gen OracleRecords AssembledBit WiredChain PublishedBit

def bits (B : ℕ) := (16*(B+2)).size+3
theorem reserve (B : ℕ) : 3≤bits B ∧ 16*(B+2)<2^(bits B) := ⟨by unfold bits;omega,
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ 3))⟩

private theorem mono (n : ℕ → ℕ) (w : ℕ) (st : ℕ → Step) (t : Circuit) {i j : ℕ}
    (h : i≤j) : count n w st t i≤count n w st t j := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact ih.trans (by rw [count];omega)

variable {C : Config} [NeZero C.Q] {k rank : ℕ} {sch : Bilinear.Scheme k rank} {hk : 1<k}
    {b : Bank C} {X : ArrayAt C C.J}

theorem enough (P : Pieces sch hk b X) {B : ℕ} (k0 : K C≤B) (a0 : A C≤B)
    (w0 : W C≤B) (m0 : RecordCostFront.maxG (D C)≤B)
    (n0 : ∀ i≤C.J,P.n i≤B) (g0 : count P.n (K C) P.st P.t C.J≤B) :
    let Z := bits B
    3≤Z ∧ RecordCostFront.fit Z (K C) (A C) (D C) ∧ RecordCostBridge.fit Z P ∧
    K C+A C+G P+1<2^Z ∧ ∀ i≤C.J,P.n i+count P.n (K C) P.st P.t i<2^Z := by
  dsimp only
  have t := reserve B
  have ps : P.ps.length≤B := P.len ▸ n0 C.J le_rfl
  obtain ⟨hn,hr,hspan,hrb,ht⟩ := caps C
  have f := RawFields.decode (by unfold D;omega : 0<D C) (by unfold D;omega : A C≤D C)
    (Nat.mul_pos hn hr) hr (by omega : 0<(Jt C+1)*8) hspan hrb ht (fun _ : Fin (K C+A C) => (0:ZMod 2))
  have fl : (front C).length ≤ 4+W C+132*(W C)^2 := f.2.1
  change 2+132*(W C)^2≤B at m0
  have sr := WiredChainOracle.finite b (OracleRecords.engine b (ExactQArr.fastKernel sch hk)) P.n P.st P.t P.enc P.adm
    P.terminal P.stages P.leaf P.step
  have coreLen : (RecordCostBridge.core P).code.length≤B := sr.2.1.trans_le g0
  have g := (PublishedBit.spec P).2.1
  refine ⟨t.1,?_,?_,?_,?_⟩
  · change K C+A C+W C+(2+132*(W C)^2)+20<2^(bits B)
    omega
  · unfold RecordCostBridge.fit; omega
  · omega
  · intro i hi
    have v := (mono P.n (K C) P.st P.t hi).trans g0
    have u := n0 i hi
    omega

end LinearQuerySynthesis.RandomSubcubic.RecordCostReserve
