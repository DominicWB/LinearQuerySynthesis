import LinearQuerySynthesis.RandomSubcubic.AssembledBit
import LinearQuerySynthesis.RandomSubcubic.EvaluateBit

/-! End-to-end statement for the binary file conditional on local compilers.
An implementation supplies level-size, local step and leaf obligations, not
a circuit that is assumed to implement the whole oracle. The bit evaluator
consumes the same bytes as the round-trip theorem. List emission charged
below is once the primitive gate list has been constructed. -/
namespace LinearQuerySynthesis.RandomSubcubic.PublishedBit
open SLC OracleRecords AssembledBit WiredChain WiredProduct ProductSerial
variable {C : Config} [NeZero C.Q] {k rank : ℕ}

structure Pieces (sch : Bilinear.Scheme k rank) (hk : 1<k) (b : Bank C) (X : ArrayAt C C.J) where
  n : ℕ → ℕ
  st : ℕ → Step
  t : Circuit
  enc : ∀ i, WiredChainOracle.State C i → Mem
  adm : ∀ i, WiredChainOracle.State C i → Prop
  ps : List (RootPins.Pin (W C))
  len : ps.length=n C.J
  terminal : CircuitOK (n 0) (K C) t
  stages : ∀ i<C.J, StepOK (n (i+1)) (n i) (K C) (st i)
  leaf : ∀ x, adm 0 x → evaluate (n 0) t (enc 0 x) =
    List.ofFn (WiredChainOracle.leaf b (engine b (ExactQArr.fastKernel sch hk)) x)
  step : ∀ i<C.J, WiredChainOracle.Local b (engine b (ExactQArr.fastKernel sch hk)) i n (st i) enc adm
  input : ∀ q (hq : q<(Jt C+1)*8) r, r<R C →
    let x : WiredChainOracle.State C C.J := (X,Enum.equiv.symm ⟨q,hq⟩,r)
    adm C.J x ∧ RootPins.code ps q r = enc C.J x

def cells (a : Fin (K C+A C) → ZMod 2) := (List.ofFn a).toArray

omit [NeZero C.Q] in
private theorem cells_load (a : Fin (K C+A C) → ZMod 2) :
    WiredEvaluation.load (cells a)=RawFields.memory a := by
  funext i
  by_cases h : i<K C+A C
  · simp [WiredEvaluation.load,cells,RawFields.memory,h]
  · simp [WiredEvaluation.load,cells,RawFields.memory,h]

variable {sch : Bilinear.Scheme k rank} {hk : 1<k} {b : Bank C} {X : ArrayAt C C.J}

def gates (P : Pieces sch hk b X) := AssembledBit.emit C P.ps (build P.n P.st P.t C.J)
def G (P : Pieces sch hk b X) := (gates P).length
def v (P : Pieces sch hk b X) := EvaluateBit.width (K C+A C) (G P)
def file (P : Pieces sch hk b X) := ProductSerial.emit (v P) (gates P)
def answer (P : Pieces sch hk b X) (a : Fin (K C+A C) → ZMod 2) :=
  EvaluateBit.evaluate (v P) (G P) (file P).val (cells a)

/-- Gate count, serialized file length and write cost, and the value and cost of
the streaming evaluator on every raw address. No good-tape or successful-test
hypothesis. The recursive term in the first line counts each level once. -/
theorem spec (P : Pieces sch hk b X) :
    WF (K C+A C) (gates P) ∧
    G P ≤ count P.n (K C) P.st P.t C.J+P.ps.length+7+W C+132*(W C)^2+2*K C+2 ∧
    parse (v P) (G P) (file P).val = (gates P,[]) ∧
    (file P).val.length=G P*(3+2*v P) ∧ (file P).cost≤G P*gateCharge (v P) ∧
    ∀ a, (answer P a).val=fastBit sch hk b X a ∧
      (answer P a).cost≤(K C+A C+G P+4)*Gen.cB (v P)+G P*(1024*(v P+1)^3) := by
  obtain ⟨hw,hg,ha⟩ := raw b sch hk X P.n P.st P.t P.enc P.adm P.ps P.len P.terminal P.stages
    P.leaf P.step P.input
  change WF (K C+A C) (gates P) at hw
  have cap : K C+A C+G P≤2^(v P) :=
    (Nat.le_succ _).trans ((Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 (K C+A C+G P+1)≤v P by unfold v EvaluateBit.width; omega)))
  have hv : 2<2^(v P) := (by decide : 2<2^3).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold v EvaluateBit.width; omega))
  have every (g : Gt) (hm : g∈gates P) : g.Reads (2^(v P)) := by
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
    subst g
    have h := hw i hi
    change i<G P at hi
    have lt : K C+A C+i<2^(v P) := by omega
    generalize (gates P)[i]=g at h ⊢
    cases g with
    | const _ => trivial
    | not _ => exact h.trans lt
    | and _ _ | xor _ _ => exact ⟨h.1.trans lt,h.2.trans lt⟩
  obtain ⟨sp,sz,sc⟩ := serialises _ _ hv every
  refine ⟨hw,hg,sp,sz,sc,?_⟩
  intro a
  have size : (cells a).size=K C+A C := by simp [cells]
  have H := EvaluateBit.correct_cost (cells a) (gates P) (size.symm ▸ hw)
  dsimp only at H
  rw [size,cells_load] at H
  exact ⟨H.1.trans (ha a),H.2⟩

end LinearQuerySynthesis.RandomSubcubic.PublishedBit
