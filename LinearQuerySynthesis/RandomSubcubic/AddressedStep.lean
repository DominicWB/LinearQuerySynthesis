import LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddress
import LinearQuerySynthesis.RandomSubcubic.WiredScreenStep

/-! Full numerical path at a *numbered* nonterminal register: the hardwired
list uses no enumerated-history table, computes the phase only once, selects
the candidate, forms its feedback child, then checks the inclusive cap and
zeroes the dead output. Both gate count and data are for this same list. -/
namespace LinearQuerySynthesis.RandomSubcubic.AddressedStep
open SLC Exec OracleRecords WiredPhaseAddressIndex ComplexFeedbackInput ComplexWireChain
open WiredScreenCandidate WiredScreenNumber ComplexFeedback ComplexFeedbackFull
set_option synthInstance.maxSize 8192

def src {C : Config} (S : Public C) (base U : ℕ) (reg : List ℕ) : WiredPhaseAddress.Source C :=
  ⟨S.i,base,S.z,U,reg⟩

theorem level {C : Config} [NeZero C.Q] {S : Public C} (A : Stage S) (X : ArrayAt C (S.i+1))
    (base U : ℕ) (reg : List ℕ) (mem : WiredProduct.Mem) (us : List (Code C))
    (I : S.Input X base mem us) (v : ℕ) (valid : v/card C S.i < count C S.i)
    (uPos : 0<U) (held : Holds mem reg U (v:ℤ)) (space : Below base reg) (range : InRange U (v:ℤ))
    (ct : Certified A.kernel) (dim : side (dim C S.i) S.s ≤ 2^A.c) (V g : ℕ)
    (rows : ∀ u∈us,(S.bank.rows S.i u).length≤g) :
    let Q := src S base U reg
    let after := base+Q.qG.length
    let grid := Q.qr
    let L := A.lay after grid us
    guard L.e (max S.outW 1) A.c L.m≤A.kernel.w →
    L.b+mag (max S.outW 1) A.c L.m+4≤V →
    let G := Q.qG++WiredScreenStep.gates A after grid us V
    let res := WiredScreenStep.reference S X us (point C S.i v valid)
    let flag := WiredScreenStep.live A after grid us V
    let x := run mem base G
    WF base G ∧ G.length≤SignedDivision.width Q.d+(2+42*(SignedDivision.width Q.d)^2)+1+
      WiredScreenStep.budget A after grid us V g ∧ flag<base+G.length ∧
      (x flag=1 ↔ res.isSome) ∧ ArrayAtPins (L.b+4) (base+G.length) L.b 2
        (res.getD (QArr.ofMat 0)) (WiredScreenStep.output A after grid us V) x := by
  let Q := src S base U reg
  let after := base+Q.qG.length
  let grid := Q.qr
  let z := point C S.i v valid
  let core := WiredScreenStep.gates A after grid us V
  dsimp only
  intro hw hv
  have hd : 0<Q.d := by unfold WiredPhaseAddress.Source.d;omega
  have mpos : 0<Q.m := positive C S.i
  have mcap : Q.m≤2^Q.d := (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide)
    (by unfold WiredPhaseAddress.Source.d;omega))
  have vv : v≤2^Q.d := by
    have H : v<2^(U-1) := by exact_mod_cast range.2
    apply H.le.trans (Nat.pow_le_pow_right (by decide) _)
    change U-1≤max (max U Q.B) Q.m.size+1
    omega
  have size : Q.B≤SignedDivision.width Q.d := by unfold SignedDivision.width WiredPhaseAddress.Source.d; omega
  obtain ⟨f,c,h,bits⟩ := WiredPhaseQuot.spec (base:=base) (B:=Q.B) mem reg uPos vv range held space hd mpos mcap size
  have atz : Holds (run mem base Q.qG) grid Q.B (WiredPhaseGrid.number z:ℤ) := by
    rw [show WiredPhaseGrid.number z = _ from point_number C S.i v valid]
    exact h
  obtain ⟨wf,cost,bs,yes,data⟩ := WiredScreenStep.physical A X after (run mem base Q.qG) us
    (extend I Q.qG) z grid Q.B le_rfl atz bits ct dim hw V hv g rows
  have eq : base+(Q.qG++core).length=after+core.length := by simp [after,Nat.add_assoc]
  change WF base (Q.qG++core) ∧ (Q.qG++core).length≤_ ∧ _ < base+(Q.qG++core).length ∧
    ((run mem base (Q.qG++core)) _ = 1 ↔ _) ∧
      ArrayAtPins _ (base+(Q.qG++core).length) _ _ _ _ (run mem base (Q.qG++core))
  rw [eq,run_append,List.length_append]
  exact ⟨WF_append f wf,Nat.add_le_add c cost,bs,yes,data⟩

end LinearQuerySynthesis.RandomSubcubic.AddressedStep
