import LinearQuerySynthesis.Consistency.SubcubicCounts.FrontBounds
import LinearQuerySynthesis.Consistency.SubcubicSchedule

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.FrontCount` (`QN`, `of_polyN`, `mono`, `add`, `polyN_mul`, `mul_polyN`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

namespace FrontCount

/-! ### `N^2 poly` in the natural numbers -/

/-- `f n p r ≤ K (1+n+p+r)^c (2^n)^2` with `K, c` independent of `n, p, r`. -/
def QN (f : ℕ → ℕ → ℕ → ℕ) : Prop := ∃ K c : ℕ, ∀ n p r, f n p r ≤ K*(1+n+p+r)^c*(2^n)^2

namespace QN
variable {f g : ℕ → ℕ → ℕ → ℕ}

theorem of_polyN (hf : PolyN f) : QN f := by
  obtain ⟨K,c,h⟩ := hf
  exact ⟨K,c,fun n p r => (h n p r).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.two_pow_pos n)))⟩

theorem mono (h : ∀ n p r, f n p r ≤ g n p r) (hg : QN g) : QN f := by
  obtain ⟨K,c,hc⟩ := hg
  exact ⟨K,c,fun n p r => (h n p r).trans (hc n p r)⟩

theorem add (hf : QN f) (hg : QN g) : QN (fun n p r => f n p r+g n p r) := by
  obtain ⟨K,c,hc⟩ := hf
  obtain ⟨L,d,hd⟩ := hg
  refine ⟨K+L,c+d,fun n p r => ?_⟩
  have ht : 1 ≤ 1+n+p+r := by omega
  have a : (1+n+p+r)^c ≤ (1+n+p+r)^(c+d) := Nat.pow_le_pow_right ht (Nat.le_add_right _ _)
  have b : (1+n+p+r)^d ≤ (1+n+p+r)^(c+d) := Nat.pow_le_pow_right ht (Nat.le_add_left _ _)
  calc f n p r+g n p r ≤ K*(1+n+p+r)^c*(2^n)^2+L*(1+n+p+r)^d*(2^n)^2 :=
        Nat.add_le_add (hc n p r) (hd n p r)
    _ ≤ K*(1+n+p+r)^(c+d)*(2^n)^2+L*(1+n+p+r)^(c+d)*(2^n)^2 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a))
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b))
    _ = (K+L)*(1+n+p+r)^(c+d)*(2^n)^2 := by ring

theorem polyN_mul (hf : PolyN f) (hg : QN g) : QN (fun n p r => f n p r*g n p r) := by
  obtain ⟨K,c,hc⟩ := hf
  obtain ⟨L,d,hd⟩ := hg
  exact ⟨K*L,c+d,fun n p r => (Nat.mul_le_mul (hc n p r) (hd n p r)).trans_eq (by ring)⟩

theorem mul_polyN (hf : QN f) (hg : PolyN g) : QN (fun n p r => f n p r*g n p r) := by
  obtain ⟨K,c,hc⟩ := hf
  obtain ⟨L,d,hd⟩ := hg
  exact ⟨K*L,c+d,fun n p r => (Nat.mul_le_mul (hc n p r) (hd n p r)).trans_eq (by ring)⟩

/-- Two factors, each at most `N = 2^n`. -/
theorem dd (hf : ∀ n p r, f n p r ≤ 2^n) (hg : ∀ n p r, g n p r ≤ 2^n) :
    QN (fun n p r => f n p r*g n p r) :=
  ⟨1,0,fun n p r => (Nat.mul_le_mul (hf n p r) (hg n p r)).trans_eq (by ring)⟩

/-- One factor at most `N = 2^n`. -/
theorem lin (hf : ∀ n p r, f n p r ≤ 2^n) : QN f :=
  ⟨1,0,fun n p r => calc f n p r ≤ 2^n := hf n p r
    _ ≤ 2^n*2^n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
    _ = 1*(1+n+p+r)^0*(2^n)^2 := by ring⟩

/-- Auxiliary specification `quad`. -/
theorem quad (hf : QN f) : Quad (fun n p r => (f n p r : ℝ)) := by
  obtain ⟨K,c,h⟩ := hf
  refine ⟨K,c,fun n p r => ?_⟩
  calc (f n p r : ℝ) ≤ ((K*(1+n+p+r)^c*(2^n)^2 : ℕ) : ℝ) := by exact_mod_cast h n p r
    _ = (K:ℝ)*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c := by push_cast; ring

end QN

/-! ### The public bounds are polynomial (times `N^2` for `EQ`) -/

section
variable (C₀ : ℕ)

theorem PbW : PolyN (fun n p _ => bW C₀ n p) := (words_polyN C₀).2.2.2.2.1

theorem PbQd : PolyN (fun n p _ => bQd C₀ n p) :=
  ((PolyN.const 11).mul ((PbW C₀).add (PolyN.const 1))).add (PolyN.const 1)

theorem PbTW : PolyN (fun n p _ => bTW n p) :=
  (((V_polyN.add (PolyN.const 2)).add ((PolyN.const 2).mul (((PolyN.const 2).mul V_polyN).add
    (PolyN.const 3)))).add ((PolyN.const 3).mul ((PolyN.const 4).mul U_polyN))).add (PolyN.const 10)

theorem Pbww : PolyN (fun n p _ => bww C₀ n p) :=
  (((U_polyN.add (PolyN.const 2)).add (U_polyN.add (G_polyN C₀))).add
    ((PolyN.const 2).mul (G_polyN C₀))).add (PolyN.const 4)

theorem PbKW (co : ℕ) : PolyN (fun n p _ => bKW C₀ n p co) :=
  (PolyN.const co).mul (((((PolyN.const 64).mul U_polyN).mul (U_polyN.add (G_polyN C₀))).add
    PolyN.var_n).add (PolyN.const 3))

theorem Pbtr : PolyN (fun n p _ => btr C₀ n p) :=
  ((((PolyN.const 4).mul U_polyN).mul (((((PolyN.const 4).mul U_polyN).add
    ((PolyN.const 2).mul (Pbww C₀))).add ((PolyN.const 2).mul U_polyN)).add (PolyN.const 6))).add
    PolyN.var_n).add (PolyN.const 5)

theorem PbV : PolyN (fun n p _ => bV C₀ n p) :=
  (U_polyN.add (((PolyN.const 32).mul U_polyN).mul (U_polyN.add (G_polyN C₀)))).add (PolyN.const 4)

theorem PEP : PolyN (fun n p r => EP n p (RecursiveTape.candidates C₀ n p r)) :=
  (((candidates_polyN C₀).mul ((PolyN.const 4).mul U_polyN)).add
    ((PolyN.const 3).mul U_polyN)).add (PolyN.const 2)

theorem Qn : QN (fun n _ _ => 2^n) := QN.lin fun _ _ _ => le_rfl

theorem Qnn : QN (fun n _ _ => 2^n*2^n) := QN.dd (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)

theorem Qsq : QN (fun n _ _ => (2^n)^2) := Qnn.mono fun _ _ _ => (sq _).le

theorem Qn2 : QN (fun n _ _ => 2^n*(2^n*2)) :=
  QN.mono (fun n _ _ => le_of_eq (by ring))
    (QN.polyN_mul (PolyN.const 2) Qnn : QN (fun n _ _ => 2*(2^n*2^n)))

theorem Q2nn : QN (fun n _ _ => 2*2^n*2^n) :=
  QN.mono (fun n _ _ => le_of_eq (by ring))
    (QN.polyN_mul (PolyN.const 2) Qnn : QN (fun n _ _ => 2*(2^n*2^n)))

theorem QbTcap : QN (fun n p _ => bTcap n p) :=
  let PX : PolyN (fun n p _ => (RecordRoot.V n p+1)+(2*RecordRoot.V n p+3)+1) :=
    ((V_polyN.add (PolyN.const 1)).add (((PolyN.const 2).mul V_polyN).add (PolyN.const 3))).add
      (PolyN.const 1)
  let B38 : QN (fun n p _ => 38*2^n*((RecordRoot.V n p+1)+(2*RecordRoot.V n p+3)+1)) :=
    QN.mul_polyN (QN.polyN_mul (PolyN.const 38) Qn) PX
  ((QN.of_polyN ((V_polyN.add (PolyN.const 1)).mul PbTW)).add
    ((QN.of_polyN (PolyN.const 2)).add (QN.polyN_mul ((PolyN.const 32).mul (PbTW.pow 2)) B38))).add
    (QN.of_polyN (PolyN.const 1))

theorem QbRF (co : ℕ) : QN (fun n p _ => bRF C₀ n p co) :=
  (QN.mul_polyN Qsq ((((PolyN.const 72).mul ((Pbww C₀).pow 2)).mul ((G_polyN C₀).add (PolyN.const 1))).add
    ((PolyN.const 6).mul (PbKW C₀ co)))).add
    (QN.polyN_mul ((PolyN.const 6).mul ((Pbtr C₀).pow 2)) (Qn.add (QN.of_polyN (PolyN.const 5))))

theorem QbMux : QN (fun n p _ => bMux C₀ n p) :=
  (QN.of_polyN ((PolyN.const 1).add ((((PolyN.const 2).mul V_polyN).add (PolyN.const 2)).add
    ((((PolyN.const 5).mul (((PolyN.const 4).mul V_polyN).add (PolyN.const 16))).add
      (PolyN.const 2)).add (Gbit_polyN C₀))))).add
    (QN.mul_polyN Q2nn (((PolyN.const 3).mul U_polyN).add ((PolyN.const 3).mul (G_polyN C₀))))

theorem QbGd : QN (fun n p _ => bGd C₀ n p) :=
  let PX : PolyN (fun n p _ => bV C₀ n p+ComplexStageSchedule.U n p+5) :=
    ((PbV C₀).add U_polyN).add (PolyN.const 5)
  ((((QN.mul_polyN Qn2 PX).add (QN.of_polyN (PolyN.const 3))).add
    (QN.polyN_mul ((PolyN.const 6).mul (PX.pow 2))
      ((QN.polyN_mul (PolyN.const 12) Qn2).add (QN.of_polyN (PolyN.const 1))))).add
    (QN.of_polyN (PolyN.const 1))).add (QN.mul_polyN Qn2 (U_polyN.add (PolyN.const 4)))

theorem Qbcap : QN (fun n p _ => bcap n p) :=
  let PX : PolyN (fun n p _ => 2*ComplexStageSchedule.U n p+9) :=
    ((PolyN.const 2).mul U_polyN).add (PolyN.const 9)
  (((QN.mul_polyN Qn2 PX).add (QN.of_polyN (PolyN.const 3))).add
    (QN.polyN_mul ((PolyN.const 6).mul (PX.pow 2))
      ((QN.polyN_mul (PolyN.const 12) Qn2).add (QN.of_polyN (PolyN.const 1))))).add
    (QN.of_polyN (PolyN.const 1))

theorem QEQ (co : ℕ) : QN (fun n p r => EQ C₀ n p (RecursiveTape.candidates C₀ n p r) co) :=
  let inner : QN (fun n p r => bTcap n p+2+RecursiveTape.candidates C₀ n p r*
      (bRF C₀ n p co+3*bMux C₀ n p)+(2^n*2^n+2^n*2^n)*(6*bKW C₀ n p co)+bGd C₀ n p) :=
    (((QbTcap.add (QN.of_polyN (PolyN.const 2))).add
      (QN.polyN_mul (candidates_polyN C₀) ((QbRF C₀ co).add (QN.polyN_mul (PolyN.const 3) (QbMux C₀))))).add
      (QN.mul_polyN (Qnn.add Qnn) ((PolyN.const 6).mul (PbKW C₀ co)))).add (QbGd C₀)
  (((QN.of_polyN (((PbQd C₀).add ((PolyN.const 2).add ((PolyN.const 42).mul ((PbQd C₀).pow 2)))).add
    (PolyN.const 1))).add inner).add
    (QN.of_polyN (((PbW C₀).add (PolyN.const 3)).add ((PolyN.const 132).mul ((PbW C₀).pow 2))))).add Qbcap

end

/-! ### Candidate lists of a legal tape -/

theorem seedsAt_le (R : ℕ) : ∀ (tape : List (List ℕ)) (j : ℕ), (∀ w ∈ tape, w.length=R) →
    (SampledCodeBank.seedsAt tape j).length ≤ R
  | [], _, _ => by simp [SampledCodeBank.seedsAt]
  | xs :: tp, j, h => by
    rw [SampledCodeBank.seedsAt]
    split
    · exact (h xs (by simp)).le
    · exact seedsAt_le R tp j (fun w hw => h w (by simp [hw]))

theorem ds_le {x : ℝ} (f : Fixed x) (cf S C₀ n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J)
    (tape : Pipeline.SeedPrefix) (legal : LegalTape C₀ n p r tape) (i : ℕ) :
    (frame f cf S C₀ n p X tape i).ds.length ≤ RecursiveTape.candidates C₀ n p r := by
  change ((SampledCodeBank.seedsAt tape _).map _).length ≤ _
  rw [List.length_map]
  exact seedsAt_le _ tape _ (fun w hw => (legal w hw).1)

end FrontCount

/--
**Front gate-list bound (`frame.front.length`) for one level**: certifies `frame.F.K` and bounds
the local arithmetic front gate list `frame.front.length` (before wire relocation and global
identifier emission, which are charged separately) by `envelope K c γ n p r`, matching the
scope of `oracle_synthesis_10-12-26.tex:2940` ("For each candidate, the only local arithmetic operations more expensive
than N^2 poly(n+p) are polynomially many products covered by Eq. (J.2)").
-/
theorem front_count (rank : RationalNineQuarters) (γ : ℝ) (hγ : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (cf S : ℕ), SameFormula.Works f ∧ ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ),
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      LegalTape C₀ n p r tape → ∀ i<(final C₀ n p).J,
      Certified (frame f cf S C₀ n p X tape i).F.K ∧
      (((frame f cf S C₀ n p X tape i).front.length : ℕ):ℝ)≤envelope K c γ n p r := by
  obtain ⟨f, cf, S, B, Bp, lk⟩ := ComplexStageExponent.linked rank γ hγ
  refine ⟨f, cf, S, SameFormula.works f, fun C₀ => ?_⟩
  have hE : Enveloped γ (fun n p r =>
      (FrontCount.EQ C₀ n p (RecursiveTape.candidates C₀ n p r)
        (ComplexStageSchedule.coeff (Rational.clear f.formula) cf S) : ℝ)+
      (FrontCount.EP n p (RecursiveTape.candidates C₀ n p r) : ℝ)*
      (2*((f.k*ComplexStageExponent.xsize n : ℕ):ℝ)^2*
        ((ComplexStageSchedule.coeff (Rational.clear f.formula) cf S*ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)+1+
        B*((ComplexStageExponent.xsize n : ℕ):ℝ)^(9/4+γ)*((ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)^3)) :=
    Enveloped.add ((FrontCount.QEQ C₀ _).quad.env (by linarith))
      (Enveloped.poly_mul (FrontCount.PEP C₀).real (fun _ _ _ => Nat.cast_nonneg _)
        (linked_enveloped hγ C₀ f.k _ B Bp.le))
  obtain ⟨K, c, hK⟩ := hE
  refine ⟨K, c, fun n p r X tape legal i hi => ?_⟩
  obtain ⟨ct, kc⟩ := lk C₀ n p i hi
  refine ⟨ct, le_trans ?_ (hK n p r)⟩
  let H := frame f cf S C₀ n p X tape i
  have hm := FrontCount.ds_le f cf S C₀ n p r X tape legal i
  have n1 : H.front.length ≤ FrontCount.EQ C₀ n p (RecursiveTape.candidates C₀ n p r)
      (ComplexStageSchedule.coeff (Rational.clear f.formula) cf S)+
      FrontCount.EP n p (RecursiveTape.candidates C₀ n p r)*H.F.K.cost :=
    (FrontCount.front_le H hi ct).trans (Nat.add_le_add
      (FrontCount.quad_le H hi _ (FrontCount.KW_le H hi) _ hm)
      (Nat.mul_le_mul_right _ (FrontCount.lin_le H hi _ hm)))
  have r1 : (H.front.length : ℝ) ≤ (FrontCount.EQ C₀ n p (RecursiveTape.candidates C₀ n p r)
      (ComplexStageSchedule.coeff (Rational.clear f.formula) cf S) : ℝ)+
      (FrontCount.EP n p (RecursiveTape.candidates C₀ n p r) : ℝ)*(H.F.K.cost : ℝ) := by
    exact_mod_cast n1
  exact r1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left kc (Nat.cast_nonneg _)))

end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
