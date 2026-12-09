import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Public
import LinearQuerySynthesis.Consistency.RowLayout.W5bf.Core
import LinearQuerySynthesis.Consistency.RowLayout.W5bn.RowBounds
set_option autoImplicit false

namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.W5bc OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin RowTwin RowTwin.RowNumbers

noncomputable section

def liftC (g : ℕ) : ℕ := g*(40000^5+40001)+8192

theorem bounds_arith (g D S Y Z F V wd N : ℕ) (d1 : 1≤D) (s1 : 1≤S)
    (hY : Y ≤ 40000*D^2*S^3) (hZ : Z ≤ 40000*S^3) (hF : F ≤ 40000*S)
    (hv : V ≤ g*(Y*Z^4)) (hwd : wd ≤ 2048*D^2*S^3) (hN : N≤S) :
    wd+27+(94+7*47+((2+N*7)+7*N+V+10)+10) ≤ liftC g*D^2*S^15 ∧
    g*(F+1) ≤ liftC g*S ∧ 2048*S ≤ liftC g*S ∧ V ≤ liftC g*D^2*S^15 := by
  let H := D^2*S^15
  have dpos : 1≤D^2 := Nat.one_le_pow _ _ d1
  have sa : S ≤ S^15 := by simpa using Nat.pow_le_pow_right s1 (show 1≤15 by decide)
  have sp : S^3 ≤ S^15 := Nat.pow_le_pow_right s1 (by decide)
  have h1 : 1≤H := Nat.mul_pos dpos (Nat.one_le_pow _ _ s1)
  have sh : S≤H := sa.trans (Nat.le_mul_of_pos_left _ dpos)
  have wdH : wd≤2048*H := by
    refine hwd.trans ?_
    exact (Nat.mul_le_mul_left _ sp).trans_eq (by dsimp [H]; ring)
  have vH : V≤(g*40000^5)*H := by
    refine hv.trans ((Nat.mul_le_mul_left g (Nat.mul_le_mul hY (Nat.pow_le_pow_left hZ 4))).trans_eq ?_)
    dsimp [H]; ring
  have e : liftC g*D^2*S^15 = (g*40000^5)*H + (g*40001)*H + 8192*H := by unfold liftC H; ring
  have hf : F+1≤40001*S := by omega
  have fg := Nat.mul_le_mul_left g hf
  have fg' : g*(F+1) ≤ g*40001*S := by simpa only [Nat.mul_assoc] using fg
  have fe : liftC g*S = (g*40000^5)*S + g*40001*S + 8192*S := by unfold liftC;ring
  rw [e,fe];omega

theorem pre_len (I : Inp) : (encL I.preList).length=47 := by
  rw [encL,List.length_map]
  rfl

theorem mg_len (I : Inp) : (encL I.mgL).length=I.L := by
  simp [encL,Inp.mgL]

theorem bounds_sched (C₀ n p i g V : ℕ) (hi : i<(final C₀ n p).J)
    (hv : V ≤ g*(W5bf.rowY (rowLay C₀ n p i) * (rowSm (rowLay C₀ n p i)+1)^4)) :
    let I := inp C₀ n p i
    let S := tailSmall C₀ n p i+1
    let T := tailWork C₀ n p i (liftC g) 15
    I.Wd+27+(94+7*(encL I.preList).length+((2+I.L*7)+7*(encL I.mgL).length+V+10)+10) ≤ T ∧
      g*(rowFitW (rowLay C₀ n p i)+1)≤liftC g*S ∧ 2048*S≤liftC g*S ∧ V≤T := by
  intro I S T
  obtain ⟨hy,hz,hf⟩ := W5bn.rowBounds_explicit C₀ n p i hi
  obtain ⟨_,_,hw⟩ := publicBounds C₀ n p i hi
  have hw' : I.Wd ≤ tailWork C₀ n p i 2048 3 := (Nat.le_add_right I.Wd (numsW I)).trans ((Nat.le_add_right _ 128).trans ((Nat.le_add_right _ (7*I.L)).trans hw))
  have hl : I.L ≤ S := by
    have h := (W5bn.small_le C₀ n p i).1
    change (final C₀ n p).L ≤ tailSmall C₀ n p i+1
    omega
  have pl := pre_len I
  have ml := mg_len I
  rw [pl,ml]
  exact bounds_arith g _ S _ _ _ V I.Wd I.L (Nat.succ_pos _) (Nat.succ_pos _) hy hz hf hv hw' hl

end
end LinearQuerySynthesis.RandomSubcubic.W5bgF
