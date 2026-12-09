import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackArrays
import LinearQuerySynthesis.RandomSubcubic.Strassen

/-! One explicit public side and signed resource choice shared by every trace test
at this level and the rounded feedback. The constructor does not scan any matrix;
the declared maximum slot width may come from a common public row-depth bound. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexStageKernel
open ComplexWireChain ComplexFeedback ComplexFeedbackFull Bilinear BilinearEmit

structure Shape where
  d : ℕ
  s : ℕ
  eTest : ℕ
  eMixed : ℕ
  ePhase : ℕ
  vSlot : ℕ
  vPhase : ℕ
  u : ℕ
  m : ℕ

namespace Shape
def sideCap (A : Shape) := max 1 (side A.d A.s + side A.d A.s)
def c (A : Shape) := Nat.clog 2 (max 1 (side A.d A.s))
def e (A : Shape) := max A.eMixed A.ePhase
def v (A : Shape) := max A.vSlot A.vPhase

def w (A : Shape) := max (guard A.eTest A.vSlot A.c A.u) (guard A.e A.v A.c A.m)

def kernel (A : Shape) {k r : ℕ} (q : Scheme k r) (hk : 1<k) (hr : 0<r) (C S : ℕ) : Kernel :=
  ⟨k,r,q,Nat.zero_lt_of_lt hk,hr,Nat.clog k A.sideCap,C,A.w,S⟩

theorem valid (A : Shape) {k r C S : ℕ} (q : Scheme k r) (hk : 1<k) (hr : 0<r)
    (hq : TensorCertificate q) (hc : ∃ m, CoeffBound q C m ∧ 1≤m ∧ m≤2^S) :
    Certified (A.kernel q hk hr C S) := ⟨hq,hc⟩

theorem guards (A : Shape) {k r : ℕ} (q : Scheme k r) (hk : 1<k) (hr : 0<r) (C S : ℕ) :
    let K := A.kernel q hk hr C S
    side A.d A.s + side A.d A.s ≤ K.k^K.h ∧ A.s+A.s≤K.k^K.h ∧
    side A.d A.s ≤ 2^A.c ∧ A.s≤2^A.c ∧
    guard A.e A.v A.c A.m ≤ K.w ∧
    ∀ v≤A.vSlot, (A.u+1)*((A.eTest+A.eTest)+((v+v+A.c)+A.c)) ≤ K.w := by
  have hh : side A.d A.s+side A.d A.s ≤ k^Nat.clog k A.sideCap :=
    (Nat.le_max_right ..).trans (Nat.le_pow_clog hk A.sideCap)
  have hn : side A.d A.s≤2^A.c :=
    (Nat.le_max_right ..).trans (Nat.le_pow_clog (by decide) _)
  have hs : A.s≤side A.d A.s := by unfold side;omega
  exact ⟨hh,(Nat.add_le_add hs hs).trans hh,hn,hs.trans hn,Nat.le_max_right ..,
    fun v hv => (Nat.mul_le_mul_left (A.u+1) (by omega : (A.eTest+A.eTest)+((v+v+A.c)+A.c) ≤
      (A.eTest+A.eTest)+((A.vSlot+A.vSlot+A.c)+A.c))).trans (Nat.le_max_left ..)⟩

theorem padding (A : Shape) {k : ℕ} (hk : 1<k) :
    k^Nat.clog k A.sideCap ≤ k*max 1 (4*(A.d+A.s)) := by
  have hh : A.sideCap ≤ max 1 (4*(A.d+A.s)) :=
    max_le_max (le_refl _) (side_budget ..)
  by_cases hn : 1<A.sideCap
  · have g := Nat.pow_pred_clog_lt_self hk hn
    have hp := Nat.clog_pos hk hn
    have eq : Nat.clog k A.sideCap = (Nat.clog k A.sideCap).pred+1 := (Nat.succ_pred_eq_of_pos hp).symm
    conv_lhs => rw [eq,pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left k (g.le.trans hh)
  · have he : A.sideCap=1 := by unfold sideCap at *; omega
    simp [he]
    exact (show 1≤k by omega).trans (Nat.le_mul_of_pos_right _ (by omega))

/-- A release-local example: no fast-rank oracle is necessary to instantiate
the stage, though this formula has the exponent log₂ 7. -/
def strassen (A : Shape) := A.kernel Strassen.formula (by decide) (by decide) 1 3

theorem strassen_certified (A : Shape) : Certified A.strassen := by
  apply A.valid _ _ _ Strassen.certificate
  refine ⟨7,⟨?_,?_,?_,by decide,by decide⟩,by decide,by decide⟩ <;> decide +kernel

end Shape
end LinearQuerySynthesis.RandomSubcubic.ComplexStageKernel
