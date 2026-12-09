import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Bridge
import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Tails
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers
open IBC IBC.LP IBC.LP.W5bc OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin
attribute [-instance] Refined.instEnumPiFin
noncomputable section

abbrev inp (C₀ n p i : ℕ) := ofC (final C₀ n p) i (SubcubicFile.rowQ n p)

def numsW (I : Inp) := 8+((1+(20+14*(I.K*I.L)))+(2+I.L*(20+14*(I.K*I.L)+2)))

theorem fit (I : Inp) (S : ℕ) (hs : 1 ≤ S) (hd : I.D ≤ S) (hb : I.Bb ≤ S)
    (hea : I.EA ≤ 6*S) (ht : I.tD ≤ 14*S) (hw : I.W ≤ 500*S^2) :
    I.Big < 2^(2048*S) := by
  have ps : S ≤ 2^S := Nat.lt_two_pow_self.le
  have ss : S^2 ≤ 2^(2*S) := by
    have t := Nat.pow_le_pow_left ps 2
    rw [←pow_mul, Nat.mul_comm S 2] at t
    exact t
  let R := 2^(14*S)
  have pd : 2^I.D ≤ R := Inp.two_pow_le_two_pow (by omega)
  have pb : 2^I.Bb ≤ R := Inp.two_pow_le_two_pow (by omega)
  have pt : 2^I.tD ≤ R := Inp.two_pow_le_two_pow ht
  have pa : 2^I.EA ≤ R := Inp.two_pow_le_two_pow (by omega)
  have pq : S^2 ≤ R := ss.trans (Inp.two_pow_le_two_pow (by omega))
  have pr : 1 ≤ R := Nat.one_le_two_pow
  have le : 1024*R ≤ 2^(2048*S) := by
    change 1024 * 2^(14*S) ≤ _
    rw [show 1024 = 2^10 by decide, ←pow_add]
    exact Inp.two_pow_le_two_pow (by omega)
  unfold Inp.Big
  omega

theorem work (I : Inp) (S : ℕ) (hs : 1 ≤ S)
    (hl : I.L ≤ S) (hk : I.K ≤ S) (hk1 : I.K₁ ≤ S) (hk2 : I.K₂ ≤ S)
    (hb : I.Bb ≤ S) (he : I.E ≤ 7*S) (hea : I.EA ≤ 6*S) (ht : I.tD ≤ 14*S) :
    I.Wd+numsW I+128+7*I.L ≤ 2048*S^3 := by
  have s2 : S ≤ S^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right S hs
  have s3 : S^2 ≤ S^3 := Nat.pow_le_pow_right hs (by decide)
  have one3 : 1 ≤ S^3 := hs.trans (s2.trans s3)
  have hwd : I.Wd ≤ 687*S := by unfold Inp.Wd; omega
  have kl : I.K*I.L ≤ S^2 := by simpa [pow_two] using Nat.mul_le_mul hk hl
  have lk : I.L*(I.K*I.L) ≤ S^3 := by simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul hl kl
  have nw : numsW I = 31+14*(I.K*I.L)+22*I.L+14*(I.L*(I.K*I.L)) := by unfold numsW; ring
  omega

theorem publicBounds (C₀ n p i : ℕ) (hi : i < (final C₀ n p).J) :
    let I := inp C₀ n p i
    let S := tailSmall C₀ n p i+1
    I.Ok ∧ I.Big < 2^(2048*S) ∧ I.Wd + numsW I + 128 + 7*I.L ≤ tailWork C₀ n p i 2048 3 := by
  let C := final C₀ n p
  let q := SubcubicFile.rowQ n p
  let I := ofC C i q
  let S := tailSmall C₀ n p i+1
  have hs : 1 ≤ S := Nat.succ_pos _
  let _ : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
  have hp := RecordRowKinds.pub_final C₀ n p i hi
  have ho : I.Ok := ok C i q hp hi
  have bh : C.L+C.K+C.K₁+C.K₂+C.Q.size+C.Bbits+AssembledBit.D C+1 ≤ S := by
    simp only [S,tailSmall,C]; omega
  have hl : I.L ≤ S := by change C.L ≤ S; omega
  have hk : I.K ≤ S := by change C.K ≤ S; omega
  have hk1 : I.K₁ ≤ S := by change C.K₁ ≤ S; omega
  have hk2 : I.K₂ ≤ S := by change C.K₂ ≤ S; omega
  have hd : I.D ≤ S := by change AssembledBit.D C ≤ S; omega
  have hb : I.Bb ≤ S := by change C.Bbits ≤ S; omega
  have he : I.E ≤ 7*S := by unfold Inp.E; omega
  have hea : I.EA ≤ 6*S := by unfold Inp.EA; omega
  have ht : I.tD ≤ 14*S := by have := ho.Aq_le.2; unfold Inp.tD; omega
  have hw : I.W ≤ 500*S^2 := (width_eq C i q).le.trans ((ReadsR.rowW_le C hp hi).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bh 2)))
  have dx : 1 ≤ (dim C (i+1)+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have dm : 2048*S^3 ≤ 2048*(dim C (i+1)+1)^2*S^3 :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ dx)
  exact ⟨ho, fit I S hs hd hb hea ht hw, (work I S hs hl hk hk1 hk2 hb he hea ht).trans dm⟩

def takeArgs : List Atom := [av 3,av 4,av 5,av 6,av 7,av 8,av 9,av 13,av 15,av 20,av 22,av 25]

theorem lifted (T : LProg) (C₀ n p i b : ℕ) (O : List ℤ) (w : ℕ)
    (tw : IsTwin T 12 (fun xs _ => xs=(inp C₀ n p i).V) (fun _ _=>O)
      (fun _=>w) (fun _=>2048*(tailSmall C₀ n p i+1)))
    (hw : w ≤ tailWork C₀ n p i 2048 3) :
    IsTwin (T.call 12 27 takeArgs) 27 (fun xs _=>xs=partArgs C₀ n p i b)
      (fun _ _=>O) (fun _=>tailWork C₀ n p i 2048 3)
      (fun _=>(b+tailWork C₀ n p i 2048 3).size+2048*(tailSmall C₀ n p i+1)) := by
  apply tw.callT (args := takeArgs) rfl (by simp [takeArgs,Atom.WS])
  · rintro ys m _ rfl
    rfl
  · exact fun _ _ _ _ => hw
  · intro Z _ _ _ _ hZ
    exact ⟨(Nat.le_add_left _ _).trans hZ, by simp [takeArgs, Atom.Lit]⟩

theorem rowNums_twinJ : RowTwin.rowNums_twinJ_statement := by
  refine ⟨numsP.call 12 27 takeArgs,2048,3,?_⟩
  intro C₀ n p i b hi
  obtain ⟨ho,hB,hw⟩ := publicBounds C₀ n p i hi
  rw [←nums_eq]
  exact lifted numsP C₀ n p i b _ _ (ho.der_twin hB (ho.numsT_twin hB)) (by
    change (inp C₀ n p i).Wd+numsW (inp C₀ n p i) ≤ _
    omega)

end
end LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers
