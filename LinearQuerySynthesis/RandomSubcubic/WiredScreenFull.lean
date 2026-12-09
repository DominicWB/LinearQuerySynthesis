import LinearQuerySynthesis.RandomSubcubic.ComplexGram
import LinearQuerySynthesis.RandomSubcubic.WiredScreenMatrix

/-! One Boolean gate list from an earlier bounded complex dyadic matrix port
to a literal one-bit strict pass/fail. The adjoint is a public permutation of
the realified wires; it is followed by one genuine Gram multiplication,
u chained matrix multiplications and a signed diagonal sum/comparison.
No intermediate matrix, trace or predicate is provided to the circuit. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreen
open SLC Exec ComplexWireChain
open scoped Matrix

def complete {d : ℕ} (K : Kernel) (base z o : ℕ) (H : d+d ≤ K.k^K.h)
    (A : Port (d+d) (d+d)) (u e v c : ℕ) : List Gt × ℕ :=
  let M := ComplexGram.plan K base z o H A u
  let top := base+M.gs.length
  let W := width d (gramE e u) u (numBits e v c u)
  let diag := diagPins M.out K.W W
  let F := onWires d (gramE e u) u (numBits e v c u) top z o diag
  (M.gs++F.1,topW (F.2 (letsReg d [testE d (gramE e u) u] d)))

theorem complete_spec {d e v c base z o : ℕ} (K : Kernel) (ct : Certified K)
    (H : d+d ≤ K.k^K.h) (A : Port (d+d) (d+d)) (D : QArr d d)
    (mem : WiredProduct.Mem) (hz : z<base) (ho : o<base) (v0 : mem z=0) (v1 : mem o=1)
    (bd : Bounded K.W base A) (rx : Reads K.W mem A (ComplexWire.block (ComplexWire.encode e D.get)))
    (hn : d≤2^c) (hd : StageWidths.Fits e v D.get) (u : ℕ)
    (hw : (u+1)*((e+e)+((v+v+c)+c)) ≤ K.w) :
    let F := complete K base z o H A u e v c
    let W := width d (gramE e u) u (numBits e v c u)
    WF base F.1 ∧ F.2 < base+F.1.length ∧ F.1.length ≤ (u+1)*K.cost+6*W^2*(d+5) ∧
      ((run mem base F.1) F.2).val = (TraceQC.accepts D u).toNat := by
  let M := ComplexGram.plan K base z o H A u
  let top := base+M.gs.length
  let W := width d (gramE e u) u (numBits e v c u)
  let pins := diagPins M.out K.W W
  let N := (onWires d (gramE e u) u (numBits e v c u) top z o pins).1
  let f := flag d (gramE e u) u (numBits e v c u) top z o pins
  obtain ⟨wf,len,cap,vals⟩ := ComplexGram.gram_spec K ct H A D mem hz ho v0 v1 bd rx hn hd u hw
  have hlim : numBits e v c u ≤ K.w := by
    have h : numBits e v c u = u*((e+e)+((v+v+c)+c)) := by unfold numBits gramMag gramE; ring
    rw [h]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ u)).trans hw
  have hword : numBits e v c u+2 ≤ K.W := by
    unfold Kernel.W ComplexWire.width SignedDivision.width ExactProduct.divideBits BooleanLower.bitWidth
    omega
  obtain ⟨wf',out,len',val⟩ := matrix_flag D u e v c top z o M.out (run mem base M.gs)
    (hz.trans_le (Nat.le_add_right ..)) (ho.trans_le (Nat.le_add_right ..))
    ((run_lt _ _ _ hz).trans v0) ((run_lt _ _ _ ho).trans v1) hd hn hword cap vals
  change WF base (M.gs++N) ∧ f < base+(M.gs++N).length ∧ (M.gs++N).length ≤ _ ∧
    ((run mem base (M.gs++N)) f).val = _
  rw [List.length_append,run_append]
  refine ⟨WF_append wf wf', ?_,?_, val⟩
  · change f < top+N.length at out
    simpa only [top,Nat.add_assoc] using out
  · exact Nat.add_le_add len.le len'

end LinearQuerySynthesis.RandomSubcubic.WiredScreen
