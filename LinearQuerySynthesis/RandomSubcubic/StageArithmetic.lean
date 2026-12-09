import LinearQuerySynthesis.RandomSubcubic.ExactQArr
import LinearQuerySynthesis.RandomSubcubic.TraceQC
import LinearQuerySynthesis.RandomSubcubic.Pipeline

/-!
# The multiplication loops of a randomised stage

The finite candidate list supplies two different arrays per word: the coarse
copy for the pass bit, and the full precision mixed matrix for feedback.
Every candidate is screened, and feedback is evaluated once on the first
passing candidate, or on a fixed fallback. The observable success flag is
not lost on the fallback. The power in the trace comparator uses repeated
squaring on stored arrays. The counter counts complex matrix products, not
list indexing, forming the candidate arrays, or emitting Boolean gates.
-/

namespace LinearQuerySynthesis.RandomSubcubic.StageArithmetic
open Exec Bilinear
open scoped Matrix

variable {s : ℕ}

/-- Read a public exponent in binary, from most significant digit to least.
Both components of the result are computed along one recursion. -/
def binaryPower (M : Feedback.Kernel QArr) (A : QArr s s) :
    ℕ → ℕ → QArr s s × ℕ
  | 0, _ => (QArr.ofMat 1, 0)
  | b+1, u =>
    let old := binaryPower M A b (u/2)
    let sq := Feedback.prod M old.1 old.1
    if u%2 = 0 then (sq.1, old.2 + sq.2)
    else
      let odd := Feedback.prod M sq.1 A
      (odd.1, old.2 + sq.2 + odd.2)

private theorem power_calls (M : Feedback.Kernel QArr) (A : QArr s s) (b u : ℕ) :
    (binaryPower M A b u).2 ≤ 2*b := by
  induction b generalizing u with
  | zero => simp [binaryPower]
  | succ b ih =>
    have hb := ih (u/2)
    by_cases h : u%2 = 0 <;> simp only [binaryPower, h, ite_true, ite_false, Feedback.prod] <;> omega

theorem power_value (A : QArr s s) (b u : ℕ) (hu : u < 2^b) :
    (binaryPower FeedbackM10b.qExact A b u).1.get = A.get^u := by
  induction b generalizing u with
  | zero =>
    have hz : u = 0 := by simpa using hu
    subst u
    simp [binaryPower]
  | succ b ih =>
    have hu' : u/2 < 2^b := by rw [pow_succ] at hu; omega
    have hv := ih (u/2) hu'
    simp only [FeedbackM10b.qExact] at hv
    by_cases even : u%2 = 0
    · have e : u/2+u/2 = u := by omega
      simp only [binaryPower, ite_eq_left even, Feedback.prod, FeedbackM10b.qExact, QArr.get_ofMat, hv]
      rw [← pow_add, e]
    · have e : u/2+u/2+1 = u := by omega
      simp only [binaryPower, ite_eq_right even, Feedback.prod, FeedbackM10b.qExact, QArr.get_ofMat, hv]
      rw [← pow_add, ← pow_succ, e]

private theorem ref_power (A : QArr s s) (u : ℕ) : (TraceQC.power A u).get = A.get^u := by
  induction u with
  | zero => simp [TraceQC.power]
  | succ u ih => simp only [TraceQC.power, QArr.get_ofMat, ih, pow_succ]

/-- Compute the Gram matrix once; every multiplication, including each
square, goes through the supplied kernel. -/
def screen (M : Feedback.Kernel QArr) (D : QArr s s) (u : ℕ) : Bool × ℕ :=
  let G := Feedback.prod M (QArr.ofMat D.getᴴ) D
  let X := binaryPower M G.1 (u.log2+1) u
  let t := ∑ i : Fin s, (X.1.get i i).re
  (Screen.accepts (2*u) t.num.toNat t.den, G.2 + X.2)

theorem screen_calls (M : Feedback.Kernel QArr) (D : QArr s s) (u : ℕ) :
    (screen M D u).2 ≤ 1+2*(u.log2+1) := by
  unfold screen
  exact Nat.add_le_add_left (power_calls _ _ _ _) 1

theorem screen_eq (D : QArr s s) (u : ℕ) :
    (screen FeedbackM10b.qExact D u).1 = TraceQC.accepts D u := by
  have hg : (Feedback.prod FeedbackM10b.qExact (QArr.ofMat D.getᴴ) D).1 =
      TraceQC.gram D := by simp [Feedback.prod, FeedbackM10b.qExact, TraceQC.gram]
  simp only [screen, hg, power_value _ _ _ (Nat.lt_log2_self),
    TraceQC.accepts, TraceQC.fraction, TraceQC.traceRat, ref_power]

/-- Worst-case loop: the tail is screened even when the head passes. -/
def pick {α : Type} (check : α → Bool × ℕ) : List α → Option α × ℕ
  | [] => (none,0)
  | a::as =>
    let h := check a
    let r := pick check as
    (if h.1 then some a else r.1, h.2+r.2)

theorem pick_spec {α : Type} (check : α → Bool × ℕ) (cap : ℕ) (as : List α)
    (h : ∀ a ∈ as, (check a).2 ≤ cap) :
    (pick check as).1 = Pipeline.firstPass (fun a => !(check a).1) as ∧
      (pick check as).2 ≤ as.length*cap := by
  induction as with
  | nil => simp [pick, Pipeline.firstPass]
  | cons a as ih =>
    obtain ⟨hv,hc⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    constructor
    · cases hb : (check a).1 <;> simp [pick, Pipeline.firstPass, hb, hv]
    · simpa only [pick, List.length_cons, Nat.succ_mul, Nat.add_comm (as.length*cap)] using
        Nat.add_le_add (h a (by simp)) hc

/-- Candidate data may be provided by a previous array circuit. Each selected
label still specifies the actual basis word. -/
structure Candidate (Word : Type) (d s : ℕ) where
  word : Word
  coarse : QArr s s
  full : Matrix (Fin d ⊕ Fin s) (Fin d ⊕ Fin s) QC

def stage {W : Type} {d s : ℕ} (M : Feedback.Kernel QArr)
    (fallback : Candidate W d s) (as : List (Candidate W d s))
    (Z : QArr s s) (u depth bits : ℕ) : (Option W × QArr d d) × ℕ :=
  let pv := pick (fun a => screen M a.coarse u) as
  let a := pv.1.getD fallback
  let y := Feedback.run M (QArr.ofMat a.full.toBlocks₁₁) (QArr.ofMat a.full.toBlocks₁₂)
      (QArr.ofMat a.full.toBlocks₂₁) (QArr.ofMat a.full.toBlocks₂₂) Z depth
  ((pv.1.map Candidate.word, QArr.ofMat (rndM bits y.1.get)), pv.2+y.2)

/-- Exact first-passing semantics on all lists, **including a complete miss**,
and a dimension-independent count of the matrix-product calls actually made.
All calls go through the same fast four-real-product kernel; the Boolean
wiring and the cost of array transport are not conclusions of this theorem. -/
theorem stage_spec {W : Type} {d s k r : ℕ} (q : Scheme k r) (hq : BaseIdentity q)
    (hk : 1 < k) (fallback : Candidate W d s) (as : List (Candidate W d s))
    (Z : QArr s s) (u depth bits : ℕ) :
    let picked := Pipeline.firstPass (fun a => !(TraceQC.accepts a.coarse u)) as
    let observed := stage (ExactQArr.fastKernel q hk) fallback as Z u depth bits
    observed.1 = (picked.map Candidate.word,
      (FeedbackM10b.eval bits depth (picked.getD fallback).full Z).1) ∧
      observed.2 ≤ as.length*(1+2*(u.log2+1)) + (depth+3) := by
  rw [ExactQArr.kernel_eq q hq hk]
  let chk := fun (a : Candidate W d s) => screen FeedbackM10b.qExact a.coarse u
  obtain ⟨hp, hc⟩ := pick_spec chk (1+2*(u.log2+1)) as
    (fun a _ => screen_calls _ a.coarse u)
  have he : (fun a => !(chk a).1) = (fun a => !(TraceQC.accepts a.coarse u)) := by
    funext a
    rw [show (chk a).1 = TraceQC.accepts a.coarse u from screen_eq _ _]
  rw [he] at hp
  dsimp only
  constructor
  · simp only [stage, show (fun (a : Candidate W d s) => screen FeedbackM10b.qExact a.coarse u) =
       chk from rfl, hp, FeedbackM10b.eval, FeedbackM10b.raw]
  · simpa only [stage, Feedback.run_calls, chk] using Nat.add_le_add_right hc (depth+3)

end LinearQuerySynthesis.RandomSubcubic.StageArithmetic
