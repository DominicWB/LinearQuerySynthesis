import LinearQuerySynthesis.RandomSubcubic.StageRecordPaths
import LinearQuerySynthesis.RandomSubcubic.ScheduledBank

/-! One explicit precision configuration for all selected-column and terminal
records. If 2^a bounds every dimension and L+1, the same configuration makes
both record tolerances eta=nu=2^(-a). The public mantissa and phase widths are
linear in a+K. No word, input unitary or sampled tape enters the schedule. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordPrecision
noncomputable section
open Matrix OracleRecords RecordHistory
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

def bits (a : ℕ) := 4*a+16
def S (a : ℕ) : ℝ := 2^a
def eps (a : ℕ) : ℝ := (1/2:ℝ)^a
def h (a : ℕ) : ℝ := eps (bits a)

def applyFields (C : Config) (a : ℕ) : Config :=
  { C with
    Bbits := bits a
    prec := 2*bits a
    rowBits := bits a
    zBits := bits a + 2*C.K
    Q := 2^(2*bits a) }

/-- These proved budgets depend on the fields used for record writing only.
Thus changing the unrelated compiler fields (J, d₀, common word width, ...) is harmless. -/
structure Values (C : Config) (a : ℕ) : Prop where
  bbits : C.Bbits = bits a
  prec : C.prec=2*bits a
  row : C.rowBits=bits a
  zbits : C.zBits=bits a+2*C.K
  q : C.Q=2^(2*bits a)
theorem fields (C : Config) (a : ℕ) : Values (applyFields C a) a := by
  constructor <;> dsimp only [applyFields]

theorem scheduled {C : Config} {a : ℕ} (v : Values C a) (C₀ n : ℕ) :
    Values (ScheduledBank.config C C₀ n) a := ⟨v.bbits,v.prec,v.row,v.zbits,v.q⟩

theorem configured {C : Config} {a : ℕ} (v : Values C a) (u n : ℕ) (g : ℕ→ℕ) :
    Values (PrecisionSchedule.configure C u n g) a := ⟨v.bbits,v.prec,v.row,v.zbits,v.q⟩

theorem root_input (u a : ℕ) (hu : bits a≤u) :
    0≤PrecisionSchedule.budget u 0 ∧ PrecisionSchedule.budget u 0 ≤ 2*h a := by
  simp only [PrecisionSchedule.budget,Nat.mul_zero,Nat.add_zero]
  have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) hu
  change 0 ≤ (1/2:ℝ)^u ∧ (1/2:ℝ)^u ≤ 2*(1/2:ℝ)^(bits a)
  exact ⟨by positivity, hh.trans (le_mul_of_one_le_left (by positivity) (by norm_num))⟩

private theorem spos (a : ℕ) : 0<S a := by unfold S; positivity
private theorem sone (a : ℕ) : 1≤S a := one_le_pow₀ (by norm_num)
private theorem epos (a : ℕ) : 0<eps a := by unfold eps; positivity
private theorem ele (a : ℕ) : eps a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
private theorem hpos (a : ℕ) : 0<h a := epos _
private theorem hle (a : ℕ) : h a ≤ 1/65536 := by
  have xx := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    (show 16≤bits a by unfold bits; omega)
  exact xx.trans_eq (by norm_num)
private theorem eps_inv (a : ℕ) : eps a = (S a)⁻¹ := by simp [eps,S,one_div]
private theorem cancel (a : ℕ) : (S a)^3*h a=eps a/65536 := by
  rw [eps_inv,h,eps_inv]; unfold S bits
  rw [show 4*a=a*4 by omega,pow_add,pow_mul]
  have hpos : (0:ℝ)<2^a := by positivity
  field_simp
  ring

/-- At least three powers of dimension slack in every linear and quadratic estimate. -/
private theorem grow (a : ℕ) : h a ≤ S a*h a ∧ S a*h a≤(S a)^2*h a ∧
    (S a)^2*h a≤(S a)^3*h a := by
  have s := sone a; have p := (hpos a).le
  have v1 : S a≤(S a)^2 := by nlinarith
  have v2 : (S a)^2≤(S a)^3 := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) s
  exact ⟨le_mul_of_one_le_left p s,mul_le_mul_of_nonneg_right v1 p,mul_le_mul_of_nonneg_right v2 p⟩

private theorem scaledPhase (a K : ℕ) :
    (4:ℝ)^K*(30*(1/2:ℝ)^(bits a+2*K)) = 30*h a := by
  rw [pow_add, pow_mul]
  change _=30*(1/2:ℝ)^(bits a)
  have hh : ((1/2:ℝ)^2)^K=(4^K : ℝ)⁻¹ := by
    rw [←inv_pow]; norm_num
  rw [hh]
  field_simp

private theorem phaseFacts (C : Config) (a : ℕ) (pub : Values C a) :
    7≤C.prec ∧ 1≤C.Bbits ∧ (C.Bbits-1:ℕ)*(Real.pi*(28*(1/2:ℝ)^C.prec))≤Real.pi/8 ∧
    28*(1/2:ℝ)^C.prec≤1/2 ∧
    Real.pi/2^C.Bbits+2*(C.Bbits-1:ℕ)*(Real.pi*(28*(1/2:ℝ)^C.prec))≤228*h a := by
  rw [pub.bbits,pub.prec]
  have hb : 16≤bits a := by unfold bits; omega
  have hx := hle a
  have h0 := hpos a
  have hsq : (1/2:ℝ)^(2*bits a)=h a *h a := by
    rw [two_mul,pow_add]; rfl
  have hn : (bits a-1 : ℕ) ≤ 2^(bits a) := (Nat.sub_le ..).trans Nat.lt_two_pow_self.le
  have hnR : ((bits a-1:ℕ):ℝ)≤S (bits a) := by unfold S; exact_mod_cast hn
  have hid : S (bits a)*h a=1 := by rw [h,eps_inv]; exact mul_inv_cancel₀ (spos _).ne'
  have hh := mul_le_mul_of_nonneg_right hnR h0.le
  rw [hid] at hh
  have hh' := mul_le_mul_of_nonneg_right hh h0.le
  rw [one_mul] at hh'
  have hpre : ((bits a-1:ℕ):ℝ)*(28*(h a*h a)) ≤28*h a := by linarith
  have hπ := Real.pi_pos
  have hn' := mul_le_mul_of_nonneg_left hpre hπ.le
  have ht : ((bits a-1:ℕ):ℝ)*(Real.pi*(28*(h a*h a))) ≤ Real.pi*(28*h a) := by linarith
  have hfield : Real.pi/2^(bits a)=Real.pi*h a := by rw [h,eps_inv]; rfl
  rw [hsq,hfield]
  have pre := mul_le_mul_of_nonneg_right (show h a ≤ 1 from hx.trans (by norm_num)) h0.le
  refine ⟨by omega,by omega, ht.trans ?_,by nlinarith,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hx hπ.le
    linarith
  · have hπ' := mul_le_mul_of_nonneg_right Real.pi_lt_four.le h0.le
    linarith

/-- Sqrt(2 times the number of possible outcomes / Q) is already below
2 S h; applies to either a terminal or a nonterminal column. -/
private theorem count_err (C : Config) (a count : ℕ) (pub : Values C a)
    (hc : (count:ℝ)≤2*(S a)^2) :
    Real.sqrt (2*(count:ℝ)/C.Q) ≤ 2*S a*h a := by
  have qpos : (0:ℝ)<C.Q := by rw [pub.q]; positivity
  apply (Real.sqrt_le_iff).2
  refine ⟨by have := spos a; have := hpos a; positivity,?_⟩
  rw [div_le_iff₀ qpos,pub.q]
  push_cast
  have hsq : (2:ℝ)^(2*bits a)=(S (bits a))^2 := by rw [Nat.mul_comm,pow_mul]; rfl
  rw [hsq]
  have hid : S (bits a)*h a=1 := by rw [h,eps_inv]; exact mul_inv_cancel₀ (spos _).ne'
  calc
    2*(count:ℝ) ≤ 4*(S a)^2 := by linarith
    _ = (2*S a*h a)^2*(S (bits a))^2 := by
      calc
        _ = 4*(S a)^2*(S (bits a)*h a)^2 := by rw [hid]; ring
        _ = _ := by ring

/-- Stage input budget for the actual all-depth precision schedule. -/
theorem incoming (C : Config) (u n a : ℕ) (step : ℕ → ℕ) (i : ℕ) (hu : bits a≤u) :
    0 ≤ StageRecordGood.eIn (PrecisionSchedule.configure C u n step) i (PrecisionSchedule.budget u) ∧
    StageRecordGood.eIn (PrecisionSchedule.configure C u n step) i (PrecisionSchedule.budget u) ≤ 2*h a := by
  have h1 := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    (show bits a ≤ u+5*(i+1) by omega)
  have h2 := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    (show bits a ≤ u+5*i+1 by omega)
  change 0≤((1/2:ℝ)^(u+5*(i+1))+(1/2:ℝ)^(u+5*i+1)/32) ∧ _ ≤ 2*(1/2:ℝ)^(bits a)
  constructor
  · positivity
  · change (1/2:ℝ)^(u+5*(i+1))+(1/2:ℝ)^(u+5*i+1)/32≤_
    have pp := hpos a; change 0<(1/2:ℝ)^(bits a) at pp
    linarith

theorem stage (C : Config) (a i : ℕ) (pub : Values C a) (hL : C.L+1≤2^a)
    (hd : dim C (i+1)≤2^a) {e : ℝ} (he : 0≤e) (he' : e≤2*h a) :
    StageRecordGood.Budget C i e (eps a) := by
  let s := C.drop (i+1)
  let d := dim C i
  have hl : (C.L:ℝ)+1≤S a := by unfold S; exact_mod_cast hL
  have hsum : (d:ℝ)+s ≤ S a := by unfold S; exact_mod_cast hd
  have ds0 : (0:ℝ)≤d := Nat.cast_nonneg _
  have ss0 : (0:ℝ)≤s := Nat.cast_nonneg _
  have hS := sone a
  have hP := hpos a
  have eP := epos a
  obtain ⟨g0,g1,g2⟩ := grow a
  have g3 := cancel a
  have le1 := ele a
  have hz := scaledPhase a C.K
  rw [← pub.zbits] at hz
  have hsmall : (C.L:ℝ)*e < 1 := by
    have hh := mul_le_mul (by linarith : (C.L:ℝ)≤S a) he' he (spos a).le
    linarith only [hh,g1,g2,g3,le1]
  have hphase : StageRecordGood.phaseError C i ≤30*S a*h a := by
    unfold StageRecordGood.phaseError
    rw [hz]
    have hh := mul_le_mul_of_nonneg_right (by linarith : (s:ℝ) ≤ S a) hP.le
    change (s:ℝ)*(30*h a) ≤ _
    linarith
  have herr : StageRecordGood.colError C i e ≤36*(S a)^3*h a := by
    have hL2 : ((C.L:ℝ)+1)^2 ≤ (S a)^2 := pow_le_pow_left₀ (by positivity) hl _
    have t1 := mul_le_mul hL2 he' he (sq_nonneg (S a))
    have t2 := mul_le_mul_of_nonneg_right (by linarith : 1+(s:ℝ)+d≤2*S a) hP.le
    have t3 : StageRecordGood.phaseError C i + (1+(s:ℝ)+d)*h a ≤32*(S a*h a) := by linarith
    have pn : 0≤StageRecordGood.phaseError C i := by unfold StageRecordGood.phaseError; positivity
    have nn : 0≤StageRecordGood.phaseError C i+(1+(s:ℝ)+d)*h a := by positivity
    have t4 := mul_le_mul hL2 t3 nn (sq_nonneg (S a))
    unfold StageRecordGood.colError
    rw [pub.row]
    change 2*((C.L:ℝ)+1)^2*e+((C.L:ℝ)+1)^2*(StageRecordGood.phaseError C i+(1+(s:ℝ)+d)*h a)≤_
    linarith only [t1,t4,g2]
  have hcnt : ((Fintype.card ((Fin (C.L+1)×Fin (dim C i)) ⊕ Unit)):ℝ) ≤2*(S a)^2 := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
    push_cast
    have h₁ := mul_le_mul hl (by linarith : (d:ℝ)≤S a) ds0 (spos a).le
    change ((C.L:ℝ)+1)*d+1≤_
    nlinarith only [h₁,hS,sq_nonneg (S a - 1)]
  have hf := phaseFacts C a pub
  have hs := count_err C a _ pub hcnt
  refine ⟨hsmall, by rw [pub.zbits]; unfold bits; omega, ?_, ?_,hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,?_,?_⟩
  · rw [hz]; linarith [hle a]
  · linarith only [hphase,g1,g2,g3,le1]
  · linarith only [herr,g3,le1]
  · unfold StageRecordGood.intervalError
    linarith only [hf.2.2.2.2,hs,herr,g0,g1,g2,g3,eP]

/-- Terminal precision uses the same public bits and outcomes; only the
label/record capacities, independent of the input matrix, remain to supply. -/
theorem terminal (C : Config) (a cut : ℕ) (pub : Values C a) (hd : C.d₀≤2^a)
    (hcut : C.d₀≤cut) (hlabel : 2*C.d₀≤2^C.K₁) (hrec : (C.Q+1)*(C.Q+1)*2^C.Bbits≤2^C.K₂)
    {e : ℝ} (he : 0≤e) (he' : e≤2*h a) : TerminalFamily.Budget C cut e (eps a) := by
  have hS := sone a; have hP := hpos a; have eP := epos a; have eLe := ele a
  have dc : (C.d₀:ℝ)≤S a := by unfold S; exact_mod_cast hd
  have hc : ((Fintype.card (Fin C.d₀ ⊕ Unit)):ℝ)≤2*(S a)^2 := by simp; nlinarith only [dc,hS,sq_nonneg (S a - 1)]
  have hs := count_err C a _ pub hc
  obtain ⟨g0,g1,g2⟩ := grow a
  have g3 := cancel a
  obtain ⟨p1,p2,p3,p4,p5⟩ := phaseFacts C a pub
  refine ⟨hcut,hlabel,hrec,he,by linarith [hle a],p1,p2,p3,p4,eP.le,?_⟩
  linarith only [p5,hs,he',g0,g1,g2,g3,eP]

/-- One target- and tape-independent set of record precisions works for all
stages of the dimension-reducing schedule. Outside the numerical record
writer, only the common capacity for labels and payloads remains to choose. -/
theorem numerical (C : Config) (C₀ n u a : ℕ) (hn : n≤a) (hu : bits a≤u)
    (v : Values C a) (hl : C.L+1≤2^a) :
    let D := ScheduledBank.config C C₀ n
    let E := PrecisionSchedule.configure D u n (ScheduledBank.steps D C₀)
    2*E.d₀≤2^E.K₁ → (E.Q+1)*(E.Q+1)*2^E.Bbits≤2^E.K₂ →
      TerminalFamily.Budget E PublicDepth.cutoff (PrecisionSchedule.budget u 0) (eps a) ∧
      ∀ i<E.J, StageRecordGood.Budget E i (StageRecordGood.eIn E i (PrecisionSchedule.budget u)) (eps a) := by
  let D := ScheduledBank.config C C₀ n
  let E := PrecisionSchedule.configure D u n (ScheduledBank.steps D C₀)
  dsimp only
  intro label rec
  have ev : Values E a := configured (scheduled v C₀ n) u n (ScheduledBank.steps D C₀)
  have hd : (2:ℕ)^n ≤ 2^a := Nat.pow_le_pow_right (by decide) hn
  constructor
  · apply terminal E a _ ev ((PublicDepth.bounded n _).trans hd)
      ((PublicDepth.terminal_range (ScheduledBank.pad C C₀ n) n).2) label rec
    · exact (root_input u a hu).1
    · exact (root_input u a hu).2
  · intro i hi
    apply stage E a i ev hl (((PublicDepth.stage (ScheduledBank.pad C C₀ n) n i hi).1).trans hd)
    · exact (incoming D u n a _ i hu).1
    · exact (incoming D u n a _ i hu).2

end
end LinearQuerySynthesis.RandomSubcubic.RecordPrecision
