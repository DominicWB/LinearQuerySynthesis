import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.AParts

set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.FrW
open IBC IBC.LP IBC.LP.FrE SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain
variable (K : Subs) {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem A1_twin (aK aU aR aQ aG : ℕ) {body : LProg} {out : List ℤ} {Wb : ℕ}
   (hb : ∀ aP : ℕ, IsTwin body 63 (fun ys m => ys = E2 H aK aU aR aQ aG aP ∧ Q2 H aK aU aR aQ aG aP m)
     (fun _ _ => out) (fun _ => Wb) (fun _ => Bfix H K.Cfin)) :
   IsTwin (A1P K.Tp body) 52 (fun ys m => ys = E1 H aK aU aR aQ aG ∧ Q1 H aK aU aR aQ aG m)
     (fun _ _ => out) (fun _ => A1W K H + Wb) (fun _ => Bfix H K.Cfin) := by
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
  unfold A1P mc
  apply wmono (hB := le_rfl)
  apply matW (((hp.and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)) (by simp only [E1_length]) (lP K H)
    (callW (args := [.var 12, .var 13, .var 3, .var 14, .var 15, .var 46, .lit 0, .var 51, .var 49])
      (K.hp (WiredScreenNumber.Stage.template H.F.layout (after H)) (grid H) aG) rfl (by simp [Atom.WS]) (by simp [Atom.lmax])
      (bP K H) (by rw [phaseArgs_here]; simp only [E1]; fsimp) (fun _ h => h.2) (wP K H _))
  intro aP
  apply bindE (x := (((phG H).length : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [E1]; fsimp0; exact div3 _) (vB K H (by have := lP K H; have := plen H; omega))
  apply bindE (x := ((nxt H : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [E1]; fsimp0; rw [nxt_eq]; push_cast; ring) (vB K H (by have := nxt_le K H; omega))
  apply bindE (x := ((H.W * 2 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [E1]; fsimp) (vB K H (by omega))
  apply bindE (x := ((2 + 2 * H.W : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [E1]; fsimp) (vB K H (by omega))
  apply bindE (x := ((H.e + 4 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [E1]; fsimp) (vB K H (by omega))
  apply bindE (x := ((H.d * H.d : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [E1]; fsimp) (vB K H (by omega))
  apply bindE (x := ((H.d * H.d * 2 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [E1]; fsimp) (vB K H (by omega))
  apply bindE (x := ((2 * H.d * H.d * (H.e + 4) : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [E1]; fsimp) (vB K H (by omega))
  exact preEq (hb aP) (by simp only [E1, E2, List.append_assoc, List.cons_append, List.nil_append]) (fun _ h => h)
  unfold A1W
  omega

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.FrW
