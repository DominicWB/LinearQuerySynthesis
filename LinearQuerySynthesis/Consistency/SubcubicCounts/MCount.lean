import LinearQuerySynthesis.Consistency.SubcubicCounts.MGateCount
import LinearQuerySynthesis.Consistency.SubcubicSchedule

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.MCount` (`FrontBound`, `polyN_le_two_pow`, `envelope_le_two_pow`, `evalWidth_le`, `cost_mono`, `sum_real`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

/-- The conclusion of `front_count` for one formula `f` with coefficient bounds `cf, S`. -/
def FrontBound (γ : ℝ) {x : ℝ} (f : Fixed x) (cf S : ℕ) : Prop :=
  ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ),
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      LegalTape C₀ n p r tape → ∀ i<(final C₀ n p).J,
      Certified (frame f cf S C₀ n p X tape i).F.K ∧
      (((frame f cf S C₀ n p X tape i).front.length : ℕ):ℝ)≤envelope K c γ n p r

namespace GateCount

/-! ### Arithmetic -/

/-- A polynomial in `1+n+p+r` is at most `2^(M(1+n+p+r))`. -/
theorem polyN_le_two_pow {f : ℕ → ℕ → ℕ → ℕ} (hf : PolyN f) :
    ∃ M : ℕ, ∀ n p r, f n p r ≤ 2^(M*(1+n+p+r)) := by
  obtain ⟨K,c,h⟩ := hf
  refine ⟨K+c,fun n p r => (h n p r).trans ?_⟩
  have s : 1+n+p+r ≤ 2^(1+n+p+r) := Nat.lt_two_pow_self.le
  have k : K ≤ 2^K := Nat.lt_two_pow_self.le
  calc K*(1+n+p+r)^c ≤ 2^K*(2^(1+n+p+r))^c := Nat.mul_le_mul k (Nat.pow_le_pow_left s c)
    _ = 2^(K+(1+n+p+r)*c) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2^((K+c)*(1+n+p+r)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have e1 : K ≤ K*(1+n+p+r) := Nat.le_mul_of_pos_right K (by omega)
        calc K+(1+n+p+r)*c ≤ K*(1+n+p+r)+c*(1+n+p+r) := Nat.add_le_add e1 (Nat.mul_comm _ _).le
          _ = (K+c)*(1+n+p+r) := (Nat.add_mul _ _ _).symm

/-- The envelope is at most `2^(M(1+n+p+r))` with `M = ⌈K⌉ + ⌈9/4+γ⌉ + c`. -/
theorem envelope_le_two_pow (K : ℝ) (c : ℕ) (γ : ℝ) (n p r : ℕ) :
    envelope K c γ n p r ≤ (2:ℝ)^((⌈K⌉₊+⌈9/4+γ⌉₊+c)*(1+n+p+r)) := by
  have h1 : K ≤ (2:ℝ)^⌈K⌉₊ :=
    (Nat.le_ceil K).trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=⌈K⌉₊)).le)
  have h2 : ((2:ℝ)^n)^(9/4+γ) ≤ (2:ℝ)^(n*⌈9/4+γ⌉₊) := by
    calc ((2:ℝ)^n)^(9/4+γ) ≤ ((2:ℝ)^n)^((⌈9/4+γ⌉₊ : ℕ):ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (Nat.le_ceil _)
      _ = (2:ℝ)^(n*⌈9/4+γ⌉₊) := by rw [Real.rpow_natCast, ← pow_mul]
  have h3 : (((1+n+p+r : ℕ):ℝ))^c ≤ (2:ℝ)^((1+n+p+r)*c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast (Nat.lt_two_pow_self (n:=1+n+p+r)).le) c
  have X0 : (0:ℝ) ≤ ((2:ℝ)^n)^(9/4+γ) := Real.rpow_nonneg (pow_nonneg (by norm_num) _) _
  have Y0 : (0:ℝ) ≤ (((1+n+p+r : ℕ):ℝ))^c := pow_nonneg (Nat.cast_nonneg _) _
  have ex : ⌈K⌉₊+n*⌈9/4+γ⌉₊+(1+n+p+r)*c ≤ (⌈K⌉₊+⌈9/4+γ⌉₊+c)*(1+n+p+r) := by
    have e1 : ⌈K⌉₊ ≤ ⌈K⌉₊*(1+n+p+r) := Nat.le_mul_of_pos_right _ (by omega)
    have e2 : n*⌈9/4+γ⌉₊ ≤ ⌈9/4+γ⌉₊*(1+n+p+r) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    calc ⌈K⌉₊+n*⌈9/4+γ⌉₊+(1+n+p+r)*c ≤ ⌈K⌉₊*(1+n+p+r)+⌈9/4+γ⌉₊*(1+n+p+r)+c*(1+n+p+r) :=
          Nat.add_le_add (Nat.add_le_add e1 e2) (Nat.mul_comm _ _).le
      _ = _ := by ring
  unfold envelope
  calc K*((2:ℝ)^n)^(9/4+γ)*(((1+n+p+r : ℕ):ℝ))^c
        ≤ (2:ℝ)^⌈K⌉₊*(2:ℝ)^(n*⌈9/4+γ⌉₊)*(2:ℝ)^((1+n+p+r)*c) :=
          mul_le_mul (mul_le_mul h1 h2 X0 (by positivity)) h3 Y0 (by positivity)
    _ = (2:ℝ)^(⌈K⌉₊+n*⌈9/4+γ⌉₊+(1+n+p+r)*c) := by rw [pow_add, pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) ex

/-- The evaluator's field width `3 + ⌈log₂(k+g+1)⌉` is linear in `s` when `k+1` and `g` are
at most `2^(M s)`. -/
theorem evalWidth_le {k g M₁ M₂ s : ℕ} (hs : 1 ≤ s) (hk : k+1 ≤ 2^(M₁*s)) (hg : g ≤ 2^(M₂*s)) :
    EvaluateBit.width k g ≤ 3+(M₁+M₂+1)*s := by
  unfold EvaluateBit.width
  have : Nat.clog 2 (k+g+1) ≤ (M₁+M₂+1)*s := by
    refine Nat.clog_le_of_le_pow ?_
    have a : 2^(M₁*s) ≤ 2^((M₁+M₂)*s) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    have b : 2^(M₂*s) ≤ 2^((M₁+M₂)*s) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    have c : 2^((M₁+M₂)*s+1) ≤ 2^((M₁+M₂+1)*s) :=
      Nat.pow_le_pow_right (by norm_num) (calc (M₁+M₂)*s+1 ≤ (M₁+M₂)*s+s := by omega
        _ = (M₁+M₂+1)*s := by ring)
    rw [pow_succ] at c
    omega
  omega

/-- The evaluation cost of `EvaluateBit.correct_cost` is monotone in the field width. -/
theorem cost_mono {k g w w' : ℕ} (h : w ≤ w') :
    (k+g+4)*cB w+g*(1024*(w+1)^3) ≤ (k+4)*cB w'+g*(cB w'+1024*(w'+1)^3) := by
  have c : cB w ≤ cB w' := by
    unfold cB; exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  have d : (w+1)^3 ≤ (w'+1)^3 := Nat.pow_le_pow_left (by omega) 3
  calc (k+g+4)*cB w+g*(1024*(w+1)^3) ≤ (k+g+4)*cB w'+g*(1024*(w'+1)^3) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ c) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ d))
    _ = (k+4)*cB w'+g*(cB w'+1024*(w'+1)^3) := by ring

/-- The level count of `gates_le` in the reals, with one bound per term. -/
theorem sum_real (G T J k k' wJ : ℕ) (fr py wd : ℕ → ℕ) (bT bF bP bW : ℝ)
    (hN : G ≤ T+∑ i ∈ Finset.range J, (fr i+py i+wd i+k)+(wJ+k'))
    (hT : (T:ℝ) ≤ bT) (hF : ∀ i<J, (fr i:ℝ) ≤ bF) (hP : ∀ i<J, (py i:ℝ) ≤ bP)
    (hW : ∀ i ≤ J, (wd i:ℝ) ≤ bW) (hwJ : wJ=wd J) :
    (G:ℝ) ≤ bT+(J:ℝ)*(bF+bP+bW+(k:ℝ))+(bW+(k':ℝ)) := by
  have h1 : (G:ℝ) ≤ (T:ℝ)+∑ i ∈ Finset.range J, ((fr i:ℝ)+(py i:ℝ)+(wd i:ℝ)+(k:ℝ))+((wJ:ℝ)+(k':ℝ)) := by
    exact_mod_cast hN
  have h2 : ∑ i ∈ Finset.range J, ((fr i:ℝ)+(py i:ℝ)+(wd i:ℝ)+(k:ℝ)) ≤
      ∑ _i ∈ Finset.range J, (bF+bP+bW+(k:ℝ)) :=
    Finset.sum_le_sum fun i hi => by
      have hi' := Finset.mem_range.mp hi
      linarith [hF i hi', hP i hi', hW i hi'.le]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 := hW J le_rfl
  subst hwJ
  linarith

end GateCount

open GateCount in
/--
 For a formula whose level fronts satisfy
the bound of `front_count` (`FrontBound`), the randomised oracle file of every legal tape is well
formed, has at most `envelope K c γ n p r` gates, and evaluating the written file at any address
returns the oracle bit `PhysicalBank.oracle` of `JointOutputSchedule.event` at a cost of at most
`envelope K c γ n p r`; `K, c` depend on `γ`, the formula and `C₀` only.
`oracle_synthesis_10-12-26.tex:2735-2740`.
-/
theorem count_eval_of {γ : ℝ} (hγ : -1/4 ≤ γ) {x : ℝ} (f : Fixed x) (cf S : ℕ)
    (hF : FrontBound γ f cf S) : ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ),
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 X.get → LegalTape C₀ n p r tape →
      let C := final C₀ n p
      let es := exponent C₀ n p
      let R := recipe f cf S C₀ n p X tape
      let gl := gateList C es X (bodies R) (terminal R)
      let G := gl.length
      let w := EvaluateBit.width (AssembledBit.K C+AssembledBit.A C) G
      WF (AssembledBit.K C+AssembledBit.A C) gl ∧
      (G:ℝ)≤envelope K c γ n p r ∧
      ∀ a, let ans := EvaluateBit.evaluate w G (encoded C es X (bodies R) (terminal R)).val (PublishedBit.cells a)
        ans.val=PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X tape a ∧
        (ans.cost:ℝ)≤envelope K c γ n p r := by
  intro C₀
  have h94 : (0:ℝ) ≤ 9/4+γ := by linarith
  have h2 : (2:ℝ) ≤ 9/4+γ := by linarith
  obtain ⟨K1,c1,h1⟩ := hF C₀
  obtain ⟨K2,c2,hp⟩ := payload_count f cf S C₀
  obtain ⟨K3,c3,ht⟩ := terminal_count f cf S C₀
  obtain ⟨Kw,cw,hw⟩ := width_quad C₀
  have PK := (words_polyN C₀).1
  have PA := (words_polyN C₀).2.2.1
  have PW := (words_polyN C₀).2.2.2.2.1
  have PJ := levels_polyN C₀
  /- the gate count -/
  have eT : Enveloped γ (fun n p r => K3*(((1+n+p+r : ℕ):ℝ))^c3) :=
    Poly.env h94 ⟨K3,c3,fun _ _ _ => le_rfl⟩
  have e1 : Enveloped γ (fun n p r => envelope K1 c1 γ n p r) := ⟨K1,c1,fun _ _ _ => le_rfl⟩
  have e2 : Enveloped γ (fun n p r => K2*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c2) :=
    Quad.env h2 ⟨K2,c2,fun _ _ _ => le_rfl⟩
  have e3 : Enveloped γ (fun n p r => Kw*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^cw) :=
    Quad.env h2 ⟨Kw,cw,fun _ _ _ => le_rfl⟩
  have e4 : Enveloped γ (fun n p _ =>
      ((30*AssembledBit.K (final C₀ n p)+4*AssembledBit.W (final C₀ n p)+12 : ℕ):ℝ)) :=
    Poly.env h94 ((((PolyN.const 30).mul PK).add ((PolyN.const 4).mul PW)).add (PolyN.const 12)).real
  have e5 : Enveloped γ (fun n p _ => ((9+AssembledBit.W (final C₀ n p)+132*(AssembledBit.W (final C₀ n p))^2+
      2*AssembledBit.K (final C₀ n p) : ℕ):ℝ)) :=
    Poly.env h94 ((((PolyN.const 9).add PW).add ((PolyN.const 132).mul (PW.pow 2))).add
      ((PolyN.const 2).mul PK)).real
  have eG := (eT.add (Enveloped.poly_mul PJ.real (fun _ _ _ => Nat.cast_nonneg _)
    (((e1.add e2).add e3).add e4))).add (e3.add e5)
  obtain ⟨KG,cG,-,KG0,-,hG⟩ := eG.raise 0 0
  have count : ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 X.get → LegalTape C₀ n p r tape →
      ((gateList (final C₀ n p) (exponent C₀ n p) X (bodies (recipe f cf S C₀ n p X tape))
        (terminal (recipe f cf S C₀ n p X tape))).length : ℝ) ≤ envelope KG cG γ n p r := by
    intro n p r X tape fits legal
    have N := gates_le f cf S C₀ n p X tape fits (fun i hi => (h1 n p r X tape legal i hi).1)
    refine le_trans ?_ (hG n p r)
    exact sum_real _ _ _ _ _ _ _ _ _ _ _ _ _ N (ht n p r X tape)
      (fun i hi => (h1 n p r X tape legal i hi).2) (fun i hi => hp n p r X tape legal i hi)
      (fun i hi => hw n p r i hi) rfl
  /- the width of the evaluator and the evaluation cost -/
  obtain ⟨M₁,hM₁⟩ := polyN_le_two_pow ((PK.add PA).add (PolyN.const 1))
  let M := M₁+(⌈KG⌉₊+⌈9/4+γ⌉₊+cG)+1
  have Pwm : PolyN (fun n p r => 3+M*(1+n+p+r)) := (PolyN.const 3).add ((PolyN.const M).mul PolyN.size)
  have PcB : PolyN (fun n p r => cB (3+M*(1+n+p+r))) :=
    PolyN.mono (fun _ _ _ => le_rfl) ((PolyN.const 4).mul ((((PolyN.const 2).mul Pwm).add (PolyN.const 1)).pow 2))
  have P1 : PolyN (fun n p r => (AssembledBit.K (final C₀ n p)+AssembledBit.A (final C₀ n p)+4)*
      cB (3+M*(1+n+p+r))) := ((PK.add PA).add (PolyN.const 4)).mul PcB
  have P2 : PolyN (fun n p r => cB (3+M*(1+n+p+r))+1024*(3+M*(1+n+p+r)+1)^3) :=
    PcB.add ((PolyN.const 1024).mul ((Pwm.add (PolyN.const 1)).pow 3))
  have eE := (Poly.env h94 P1.real).add (Enveloped.poly_mul P2.real (fun _ _ _ => Nat.cast_nonneg _)
    (⟨KG,cG,fun _ _ _ => le_rfl⟩ : Enveloped γ (fun n p r => envelope KG cG γ n p r)))
  obtain ⟨K,c,-,hK⟩ := Enveloped.common (⟨KG,cG,fun _ _ _ => le_rfl⟩ :
    Enveloped γ (fun n p r => envelope KG cG γ n p r)) eE
  refine ⟨K,c,fun n p r X tape fits legal => ?_⟩
  intro C es R gl G w
  have ct := fun i hi => (h1 n p r X tape legal i hi).1
  obtain ⟨wf,-,-,ev⟩ := file f cf S C₀ n p X tape fits ct
  have hc : (G:ℝ) ≤ envelope KG cG γ n p r := count n p r X tape fits legal
  refine ⟨wf,hc.trans (hK n p r).1,fun a => ?_⟩
  obtain ⟨v,co⟩ := ev a
  refine ⟨v,?_⟩
  have g2 : G ≤ 2^((⌈KG⌉₊+⌈9/4+γ⌉₊+cG)*(1+n+p+r)) := by
    have := hc.trans (envelope_le_two_pow KG cG γ n p r)
    exact_mod_cast this
  have ww : w ≤ 3+M*(1+n+p+r) := GateCount.evalWidth_le (by omega) (hM₁ n p r) g2
  have cn := co.trans (cost_mono (k:=AssembledBit.K C+AssembledBit.A C) (g:=G) ww)
  have cr : (((EvaluateBit.evaluate w G (encoded C es X (bodies R) (terminal R)).val
      (PublishedBit.cells a)).cost : ℕ):ℝ) ≤
      (((AssembledBit.K C+AssembledBit.A C+4)*cB (3+M*(1+n+p+r)) : ℕ):ℝ)+
        (G:ℝ)*((cB (3+M*(1+n+p+r))+1024*(3+M*(1+n+p+r)+1)^3 : ℕ):ℝ) := by
    exact_mod_cast cn
  refine cr.trans (le_trans ?_ (hK n p r).2)
  rw [mul_comm (G:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))

/-- **Gate-count and one-bit evaluation-cost bounds (`count_eval`)**: for the formula of `front_count`,
establishes well-formedness `WF`, gate count `G ≤ envelope`, exact oracle evaluation of `encoded`, and
evaluation cost `≤ envelope` (paired with the machine writer in `G6.classical_claim_machine`). -/
theorem count_eval (rank : RationalNineQuarters) (γ : ℝ) (hγ : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (cf S : ℕ), SameFormula.Works f ∧ ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ),
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 X.get → LegalTape C₀ n p r tape →
      let C := final C₀ n p
      let es := exponent C₀ n p
      let R := recipe f cf S C₀ n p X tape
      let gl := gateList C es X (bodies R) (terminal R)
      let G := gl.length
      let w := EvaluateBit.width (AssembledBit.K C+AssembledBit.A C) G
      WF (AssembledBit.K C+AssembledBit.A C) gl ∧
      (G:ℝ)≤envelope K c γ n p r ∧
      ∀ a, let ans := EvaluateBit.evaluate w G (encoded C es X (bodies R) (terminal R)).val (PublishedBit.cells a)
        ans.val=PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X tape a ∧
        (ans.cost:ℝ)≤envelope K c γ n p r := by
  obtain ⟨f,cf,S,wk,hF⟩ := front_count rank γ hγ
  exact ⟨f,cf,S,wk,count_eval_of (by linarith) f cf S hF⟩

/-- **Gate-count bound (`G ≤ envelope`)**: well-formedness and gate count from `count_eval`.
`oracle_synthesis_10-12-26.tex:2735-2740`: "its gate count ... at most C_γ N^{9/4+γ}(1+n+p+r_δ)^{c_γ}
... worst-case bounds over the compiler's random bits". -/
theorem gate_count (rank : RationalNineQuarters) (γ : ℝ) (hγ : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (cf S : ℕ), SameFormula.Works f ∧ ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ),
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 X.get → LegalTape C₀ n p r tape →
      let C := final C₀ n p
      let es := exponent C₀ n p
      let R := recipe f cf S C₀ n p X tape
      let gl := gateList C es X (bodies R) (terminal R)
      let G := gl.length
      WF (AssembledBit.K C+AssembledBit.A C) gl ∧
      (G:ℝ)≤envelope K c γ n p r := by
  obtain ⟨f,cf,S,wk,h⟩ := count_eval rank γ hγ
  refine ⟨f,cf,S,wk,fun C₀ => ?_⟩
  obtain ⟨K,c,hK⟩ := h C₀
  exact ⟨K,c,fun n p r X tape fits legal =>
    ⟨(hK n p r X tape fits legal).1,(hK n p r X tape fits legal).2.1⟩⟩

/-- **One-bit evaluation cost (`≤ envelope`)**: evaluation correctness and cost bound from `count_eval`
on `(encoded C es X (bodies R) (terminal R)).val` (matching `G6.classical_claim_machine`).
`oracle_synthesis_10-12-26.tex:2735-2740`: "the time to evaluate the explicit list at one input
... at most C_γ N^{9/4+γ}(1+n+p+r_δ)^{c_γ}". -/
theorem eval_cost (rank : RationalNineQuarters) (γ : ℝ) (hγ : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (cf S : ℕ), SameFormula.Works f ∧ ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ),
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 X.get → LegalTape C₀ n p r tape →
      let C := final C₀ n p
      let es := exponent C₀ n p
      let R := recipe f cf S C₀ n p X tape
      let gl := gateList C es X (bodies R) (terminal R)
      let G := gl.length
      let w := EvaluateBit.width (AssembledBit.K C+AssembledBit.A C) G
      ∀ a, let ans := EvaluateBit.evaluate w G (encoded C es X (bodies R) (terminal R)).val (PublishedBit.cells a)
        ans.val=PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X tape a ∧
        (ans.cost:ℝ)≤envelope K c γ n p r := by
  obtain ⟨f,cf,S,wk,h⟩ := count_eval rank γ hγ
  refine ⟨f,cf,S,wk,fun C₀ => ?_⟩
  obtain ⟨K,c,hK⟩ := h C₀
  exact ⟨K,c,fun n p r X tape fits legal => (hK n p r X tape fits legal).2.2⟩

end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
