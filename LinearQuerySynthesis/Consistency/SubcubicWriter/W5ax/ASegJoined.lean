import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.AStep0
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.AStep1
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.AStep2

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.FrW
open IBC IBC.LP IBC.LP.FrE SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain
variable (K : Subs) {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))
theorem segA_twin (aK aU : ℕ) {body : LProg} {out : List ℤ} {Wb : ℕ}
    (hb : ∀ aR aQ aG aP aMx aS : ℕ, IsTwin body 70
      (fun ys m => ys = envA H aK aU aR aQ aG aP aMx aS ∧ QA H aK aU aR aQ aG aP aMx aS m)
      (fun _ _ => out) (fun _ => Wb) (fun _ => Bfix H K.Cfin)) :
    IsTwin (segA K.Ta K.Tq K.Tr K.Tp K.Ti body) 38
      (fun ys m => ys = frontArgs H aK aU ∧ FrontHeap H aK aU m)
      (fun _ _ => out) (fun _ => WA H K + Wb) (fun _ => Bfix H K.Cfin) := by
  have h := A0_twin K H aK aU (fun aR aQ aG => A1_twin K H aK aU aR aQ aG
    (fun aP => A2_twin K H aK aU aR aQ aG aP (hb aR aQ aG aP)))
  apply wmono h _ le_rfl
  unfold A0W A1W A2W WA
  omega
end LinearQuerySynthesis.RandomSubcubic.FrontTwin.FrW