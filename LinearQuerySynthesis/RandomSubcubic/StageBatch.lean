import LinearQuerySynthesis.RandomSubcubic.StageArithmetic
import LinearQuerySynthesis.RandomSubcubic.GateExponent

/-! Every multiplication slot in the concrete stage expands to four real
multiplications. The theorem bounds the *sum of the lengths of these
physical Boolean product lists*. Connecting their interfaces in a single
wire space and emitting the non-product instructions are separate costs. -/
namespace LinearQuerySynthesis.RandomSubcubic.StageBatch
open StageArithmetic Bilinear BilinearEmit Exponent Exec

private theorem loops {W : Type} {d s : ℕ} (K : Feedback.Kernel QArr)
    (fallback : Candidate W d s) (as : List (Candidate W d s)) (Z : QArr s s)
    (u depth bits P : ℕ) (ha : as.length ≤ P) (hu : u ≤ P) (hm : depth ≤ P) :
    4*(stage K fallback as Z u depth bits).2 ≤ (P+4)^3 := by
  let test := fun (a : Candidate W d s) => screen K a.coarse u
  have hs := (pick_spec test (1+2*(u.log2+1)) as (fun a _ => screen_calls K a.coarse u)).2
  have hz : (stage K fallback as Z u depth bits).2 ≤ as.length*(1+2*(u.log2+1))+(depth+3) := by
    simpa only [stage, Feedback.run_calls, test] using Nat.add_le_add_right hs (depth+3)
  have hlog : u.log2 ≤ P := (Nat.log2_le_self u).trans hu
  calc
    _ ≤ 4*(as.length*(1+2*(u.log2+1)) + (depth+3)) := Nat.mul_le_mul_left _ hz
    _ ≤ 4*(P*(1+2*(P+1)) + (P+3)) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (P^3)]

/-- A rank formula independent of the stage input covers every product
kernel called by screening and the feedback update, including on a failed
list. P bounds the candidate count, exponent, Horner depth and the operands'
bit widths including padding height. The operand wire maps are explicit
parameters; this result does not treat an unproved wire layout as compiled. -/
theorem product_lengths (externalRank : RationalNineQuarters) (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9/4+γ)) (C m s : ℕ) (K : ℝ),
      CoeffBound (Rational.clear f.formula) C m ∧ 1 ≤ m ∧ m ≤ 2^s ∧ 0 < K ∧
      ∀ {W : Type} {k b : ℕ} (fallback : Candidate W k b) (as : List (Candidate W k b))
        (Z : QArr b b) (u depth bits P d : ℕ),
        let J := 4*(stage (ExactQArr.fastKernel (Rational.clear f.formula) f.side) fallback as Z u depth bits).2
        ∀ (h w base : Fin J → ℕ) (a z : (i : Fin J) → Refs f.k (h i)),
          1 ≤ d → as.length ≤ P → u ≤ P → depth ≤ P →
          (∀ i, f.k^(h i) ≤ d*f.k) → (∀ i, w i+h i+1 ≤ P+4) →
          (∀ i, Smaller (a i) (base i)) → (∀ i, Smaller (z i) (base i)) →
          (∑ i : Fin J, ((GateExponent.exactList (Rational.clear f.formula) (h i)
            (base i) (w i) C s (a i) (z i)).length : ℝ))
            ≤ K*(d:ℝ)^(9/4+γ)*((P+4:ℕ):ℝ)^(6:ℕ) := by
  obtain ⟨f,C,m,s,K,hc,hm,hs,hK,hb⟩ := GateExponent.exact_batch externalRank γ hγ
  refine ⟨f,C,m,s,K,hc,hm,hs,hK,?_⟩
  intro W k b fallback as Z u depth bits P d
  dsimp only
  intro h w base a z hd ha hu ht hp hw had hzd
  have hj := loops (ExactQArr.fastKernel (Rational.clear f.formula) f.side)
    fallback as Z u depth bits P ha hu ht
  simpa only [Nat.cast_zero, add_zero] using hb d (P+4) 3 _ 0 h w base a z hd
    (by omega) hj (by omega) hp hw had hzd

end LinearQuerySynthesis.RandomSubcubic.StageBatch
