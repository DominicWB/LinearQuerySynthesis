import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.AParts

set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.FrW
open IBC IBC.LP IBC.LP.FrE SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain
variable (K : Subs) {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem A2_twin (aK aU aR aQ aG aP : ℕ) {body : LProg} {out : List ℤ} {Wb : ℕ}
   (hb : ∀ aMx aS : ℕ, IsTwin body 70 (fun ys m => ys = envA H aK aU aR aQ aG aP aMx aS ∧ QA H aK aU aR aQ aG aP aMx aS m)
     (fun _ _ => out) (fun _ => Wb) (fun _ => Bfix H K.Cfin)) :
   IsTwin (A2P K.Ta K.Ti body) 63 (fun ys m => ys = E2 H aK aU aR aQ aG aP ∧ Q2 H aK aU aR aQ aG aP m)
     (fun _ _ => out) (fun _ => A2W K H + Wb) (fun _ => Bfix H K.Cfin) := by
  have hp := hp_front H aK aU
  have hB := bfix_ge K H
  have h1 := one_le_work H
  have cf := cfinF K H
  have ww := wid_work H (W_wid H)
  have ew := e_N H
  have Lw : H.C.L + 1 ≤ frontWork H := cnt_work H (by unfold frontCnt; omega)
  have mm := matrix_mass_le H
  have dsq : H.d * H.d * 2 ≤ 2 * H.d * H.d * (H.e + 4) := by
    calc H.d * H.d * 2 = 2 * H.d * H.d := by ring
         _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have hReg := preTrue (K.ha (H.W + 2) 1 H.W)
  rw [regW_affine] at hReg
  have hMatrix := preTrue (K.ha (2 + 2 * H.W) 1 (2 * H.d * H.d * (H.e + 4)))
  rw [matrix_affine] at hMatrix
  unfold A2P mc
  apply wmono (hB := le_rfl)
  apply matW ((((hp.and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)) (by simp only [E2_length]) (show (encAP (RecordRoot.matrix H.d H.W H.e)).length ≤ 20 * frontWork H by rw [matrix_len]; exact mm)
    (callW (args := [.var 58, .lit 1, .var 62])
      (hMatrix) rfl (by simp [Atom.WS]) (by simp [Atom.lmax]; omega)
      (bMx K H) (by simp only [E2]; fsimp) (fun _ _ => trivial) (wMx K H))
  intro aMx
  apply bindE (x := ((H.F.layout.w + 2 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [E2]; fsimp) (vB K H (by have := w_N H; omega))
  apply matW (((((hp.and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)) (by simp only [List.length_append, E2_length, List.length_cons, List.length_nil]) (lS K H)
    (callW (args := [.var 1, .var 59, .var 66, .lit 0, .var 65])
      (K.hi H.d (H.e + 4) (H.F.layout.w + 2) 0 (RecordRoot.matrix H.d H.W H.e) aMx (matrix_word H)) rfl (by simp [Atom.WS]) (by simp [Atom.lmax])
      (bS K H) (by simp only [E2]; fsimp) (fun _ h => h.2) (wS K H))
  intro aS
  exact preEq (hb aMx aS) (by simp only [E2, envA, List.append_assoc, List.cons_append, List.nil_append]) (fun _ h => h)
  unfold A2W
  omega

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.FrW
