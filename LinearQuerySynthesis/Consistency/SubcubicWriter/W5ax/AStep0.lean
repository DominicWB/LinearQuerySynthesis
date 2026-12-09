import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.AParts

set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.FrW
open IBC IBC.LP IBC.LP.FrE SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain
variable (K : Subs) {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem A0_twin (aK aU : ℕ) {body : LProg} {out : List ℤ} {Wb : ℕ}
   (hb : ∀ aR aQ aG : ℕ, IsTwin body 52 (fun ys m => ys = E1 H aK aU aR aQ aG ∧ Q1 H aK aU aR aQ aG m)
     (fun _ _ => out) (fun _ => Wb) (fun _ => Bfix H K.Cfin)) :
   IsTwin (A0P K.Ta K.Tq K.Tr body) 38 (fun ys m => ys = frontArgs H aK aU ∧ FrontHeap H aK aU m)
     (fun _ _ => out) (fun _ => A0W K H + Wb) (fun _ => Bfix H K.Cfin) := by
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
  unfold A0P mc
  apply wmono (hB := le_rfl)
  apply bindE (x := ((H.W + 2 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by fsimp) (vB K H (by omega))
  apply matW hp (by simp only [List.length_append, frontArgs_length, List.length_cons, List.length_nil]) (show (encL H.regW).length ≤ frontWork H by rw [encL_regW_length]; omega)
    (callW (args := [.var 38, .lit 1, .var 4])
      (hReg) rfl (by simp [Atom.WS]) (by simp [Atom.lmax]; omega)
      (bR K H) (by fsimp) (fun _ _ => trivial) (wR K H))
  intro aR
  apply matW (hp.and (hp_heapAt _ _)) (by simp only [List.length_append, frontArgs_length, List.length_cons, List.length_nil]) (lQ K H)
    (callW (args := [.var 8, .var 11, .var 10, .var 41, .var 39])
      (K.hq H.base H.Q.d (WiredPhaseAddressIndex.divisor H.C i) H.regW aR) rfl (by simp [Atom.WS]) (by simp [Atom.lmax])
      (bQ K H) (by fsimp) (fun _ h => h.2) (wQ K H))
  intro aQ
  apply bindE (x := (((qG H).length : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by fsimp0; exact div3 _) (vB K H (by have := lQ K H; have := qlen H; omega))
  apply bindE (x := ((after H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by fsimp0; rfl) (vB K H (by have := after_le K H; omega))
  apply bindE (x := ((H.C.L + 1 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by fsimp) (vB K H (by omega))
  apply bindE (x := ((H.C.K * (H.C.L + 1) : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by fsimp) (vB K H (by have := kl_work H; omega))
  apply matW ((hp.and (hp_heapAt _ _)).and (hp_heapAt _ _)) (by simp only [List.length_append, frontArgs_length, List.length_cons, List.length_nil]) (lG K H)
    (callW (args := [.var 8, .var 11, .var 10, .var 48])
      (preTrue (K.hr H.base H.Q.d (WiredPhaseAddressIndex.divisor H.C i) (H.C.K * (H.C.L + 1)) H.regW)) rfl (by simp [Atom.WS]) (by simp [Atom.lmax])
      (bG K H) (by fsimp) (fun _ _ => trivial) (wG K H))
  intro aG
  exact preEq (hb aR aQ aG) (by simp only [E1, List.append_assoc, List.cons_append, List.nil_append]) (fun _ h => h)
  unfold A0W
  omega

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.FrW
