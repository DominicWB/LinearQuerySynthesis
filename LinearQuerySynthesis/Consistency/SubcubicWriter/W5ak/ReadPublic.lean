import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.ReadCalls
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.ReadClamp

set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.ColTwin.A2Public
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ak SLC TwinRC GateTwin ColumnKinds W5akF W5akR W5akC W5akP W5akA W5akM
open OracleRecords RecursiveSchedule BodyTwin RecordRoot
attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ
noncomputable section

def allK (F P K : ℕ) : ℕ := 3*F+P+K+27

theorem bounds (W M T : ℕ) (hW : W ≤ T) (hM : M ≤ T+2) :
    (W+1)^3 ≤ (T+5)^3 ∧ (M+3)^2 ≤ (T+5)^3 ∧ M+2 ≤ (T+5)^3 := by
  have hb : (T+5)^2 ≤ (T+5)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hx : T+5 ≤ (T+5)^3 := by
    calc T+5 = (T+5)^1 := (pow_one _).symm
         _ ≤ (T+5)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨Nat.pow_le_pow_left (by omega) 3,(Nat.pow_le_pow_left (by omega) 2).trans hb,(by omega)⟩

theorem work_sum (W M T F P K : ℕ) (hW : W ≤ T) (hM : M ≤ T+2) :
    3*(F*(W+1)^3)+(P*(W+1)^3+17*(M+2)+K*(M+3)^2+10) ≤ allK F P K*(T+5)^3 := by
  obtain ⟨hw,hc,hm⟩ := bounds W M T hW hM
  let x := (T+5)^3
  have h10 : 10 ≤ 10*x := Nat.le_mul_of_pos_right _ (by dsimp [x];positivity)
  calc _ ≤ 3*(F*x)+(P*x+17*x+K*x+10*x) :=
             Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw))
               (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hw) (Nat.mul_le_mul_left _ hm))
                 (Nat.mul_le_mul_left _ hc)) h10)
       _ = _ := by dsimp [allK,x];ring

set_option maxHeartbeats 800000 in
theorem reads_components {TA Taf Tq Tr Tm Tp Tw Tl : LProg} {cA jA Ca Cq Cr Cm Cp Cw Cl : ℕ}
    (hA : PhT TA cA jA) (haf : AfT Taf Ca) (hq : QuotT Tq Cq) (hr : RefsT Tr Cr) (hm : RemT Tm Cm)
    (hp : RemPT Tp Cp) (hw : W5akC.WcT Tw Cw) (hl : LkT Tl Cl) :
    ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  let F := KF Cq Cr Cm
  let P := KP Cq Cr Cp
  let K := KC Cw Cl
  let kb := allK F P K
  let c := cA+125*(kb+KZ Cq Cr Cm Ca)
  refine ⟨preP TA Taf Tq Tr Tm (gatesP (frP Tq Tr Tm) (fpP Tq Tr Tp) (W5akC.clP Tw Tl)),c,jA+3,?_⟩
  intro C₀ n p i b hi
  let C := final C₀ n p
  let T := tailSmall C₀ n p i
  let x := (T+5)^3
  let M := selM C i
  let es := exponent C₀ n p
  let B := (b+tailWork C₀ n p i c (jA+3)).size+c*(T+1)
  obtain ⟨_,_,hW,hD⟩ := small_le hi
  have hM : M≤T+2 := (selM_le hi).trans (Nat.add_le_add_right hD _)
  obtain ⟨hWX,hCX,_⟩ := bounds (AssembledBit.W C) M T hW hM
  have hrc := room hA hq hr hm kb C₀ n p i b hi (Ca:=Ca)
  have hcc := card_le hi
  have hscale (k : ℕ) (hk : k≤kb) : k+5 ≤ c := by dsimp [c,KZ];omega
  have hF : F≤kb := by dsimp [kb,allK];omega
  have hP : P≤kb := by dsimp [kb,allK];omega
  have hK : K≤kb := by dsimp [kb,allK];omega
  have room' (pos k Y : ℕ) (hpos : pos≤pos₄ C es i b) (hk : k≤kb) (hy : Y≤x) :
      pos+k*Y ≤ b+tailWork C₀ n p i c (jA+3) :=
    roomx hpos (Nat.mul_le_mul (hk.trans (Nat.le_add_right _ _)) hy) hrc
  have rf : ∀ pos d m, pos≤pos₄ C es i b → d≤card C (i+1) → m≤card C (i+1) →
       frB Cq Cr Cm pos (AssembledBit.W C) d m≤B :=
    fun pos d m hpos hd hm' => frB_fit (room' pos F _ hpos hF hWX)
      (hd.trans hcc) (hm'.trans hcc) (mulT (hscale F hF) hD)
  obtain ⟨d1,m1,_,_,_,_⟩ := reads_le C i
  have m1' : Enum.card (TgtT C i) ≤card C (i+1) := by rw [tgt_eq];exact m1
  have hpfit : fpB Cq Cr Cp (pos₁ C es i b) (AssembledBit.W C) (FieldRead.Div.target C i) (Enum.card (TgtT C i)) ≤B :=
    frB_fit (room' _ P _ (by show pos₁ C es i b ≤ pos₁ C es i b+_+_+_;omega) hP hWX) (d1.trans hcc) (m1'.trans hcc) (mulT (hscale P hP) hD)
  have hcfit : (pos₄ C es i b+K*(M+3)^2).size+K ≤B :=
    fit_le' (room' _ K _ le_rfl hK hCX) (le_cT (by have := hscale K hK;omega))
  apply frame hA haf hq hr hm kb C₀ n p i b hi _ _ (kb*x) B _ le_rfl le_rfl
  intro aR
  have qmono : W5ak.HMono (QR aR (regW C₀ n p i)) := W5ak.hmono_and W5ak.hmono_true (W5ak.hmono_heapAt _ _)
  have ht := triple_pt hq hr hm C₀ n p i b aR B hi rf
  have hc := clamp_part hq hr hp hw hl C₀ n p i b aR B hi hpfit hcfit
  have h := pt_seq qmono.stableM ht hc
  apply pt_eq (pt_mono h (work_sum _ _ T F P K hW hM) (max_le le_rfl le_rfl))
  simp only [readsG,W5ak.encGtL_append,List.append_assoc,rT,rO,rL]

theorem reads_checked : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨_,_,_,a⟩ := phT_ex
  obtain ⟨_,_,f⟩ := afT_ex
  obtain ⟨_,_,q⟩ := quotT_ex
  obtain ⟨_,_,r⟩ := refsT_ex
  obtain ⟨_,_,m⟩ := remT_ex
  obtain ⟨_,_,p⟩ := remPT_ex
  obtain ⟨_,_,w⟩ := W5akC.wcT_ex
  obtain ⟨_,_,l⟩ := lkT_ex
  exact reads_components a f q r m p w l


end
end LinearQuerySynthesis.RandomSubcubic.ColTwin.A2Public
