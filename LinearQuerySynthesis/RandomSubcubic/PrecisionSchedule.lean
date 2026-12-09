import LinearQuerySynthesis.RandomSubcubic.GateBank
import LinearQuerySynthesis.RandomSubcubic.RecordHistory

/-! A concrete bit budget for every actual sampled-gate history. The
accuracy requested of the root matrix is 2^(-u-5J). Mixing the word exactly
before converting to dyadics costs an additional word-length term in local
working precision, rather than in the root input accuracy. -/
namespace LinearQuerySynthesis.RandomSubcubic.PrecisionSchedule
open Elem Exec OracleRecords RecordHistory
open scoped Matrix Matrix.Norms.L2Operator

def tol (u i : ℕ) := u+5*i+1
noncomputable def budget (u i : ℕ) : ℝ := (1/2:ℝ)^(u+5*i)

def configure (C : Config) (u n : ℕ) (length : ℕ → ℕ) : Config :=
  { C with tolerance := tol u, testBits := fun _ => n+10,
           mixBits := fun i => (tol u i+5)+n+length i+7 }

theorem shrink (u i : ℕ) :
    16*budget u (i+1)+(1/2:ℝ)^(tol u i) = budget u i := by
  unfold budget tol
  rw [show u+5*(i+1) = (u+5*i)+5 by omega, pow_add, pow_succ]
  ring

theorem small_test {s n : ℕ} (hs : s ≤ 2^n) {u : ℕ} (hu : 8 ≤ u) (i : ℕ) :
    (2*(s:ℝ))*(1/2:ℝ)^(n+10) +
      (budget u (i+1) + (1/2:ℝ)^(tol u i)/32) ≤ 1/64 := by
  have hu' : 8 ≤ u+5*(i+1) := by omega
  have h1 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hu'
  have ht : 8 ≤ tol u i := by unfold tol; omega
  have h2 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) ht
  have hs' : (s:ℝ) ≤ 2^n := by exact_mod_cast hs
  have h3 : (2*(s:ℝ))*(1/2:ℝ)^(n+10) ≤ 1/512 := calc
    _ ≤ (2*(2:ℝ)^n)*(1/2:ℝ)^(n+10) := by gcongr
    _ = _ := by rw [pow_add]; norm_num; simp only [one_div, inv_pow]; field_simp; norm_num
  unfold budget
  norm_num at h1 h2
  linarith

/-- All nontrivial local analytic premises of the reachable-state induction
are discharged for the concrete gate alphabet. The remaining inputs are the
root approximation, the public size/positivity conditions and the sampled lists.
No success or headroom of an intermediate array is assumed. -/
theorem actual_accuracy (C : Config) (u n : ℕ) (hu : 8 ≤ u) (length : ℕ → ℕ)
    (lists : ℕ → List (Code C)) (π : (i : ℕ) → Equiv.Perm (Split C i))
    (X : ArrayAt C C.J) (U : Mat C C.J) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (hx : ‖cm X.get-U‖ ≤ budget u C.J)
    (hd : ∀ i < C.J, dim C (i+1) ≤ 2^n)
    (hs : ∀ i < C.J, 0 < C.drop (i+1)) :
    let S := configure C u n length
    Accuracy (GateBank.bank S length lists π)
      (GateBank.mixer (C := S) length π) X U (budget u) := by
  let S := configure C u n length
  refine ⟨hx,hU,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · intro i _ w
    exact GateBank.mixer_unitary (C := S) length π i w
  · intro i hi
    have hl := Nat.clog_pos (b := 2) (by decide) (n := C.drop (i+1)+1) (by have := hs i hi; omega)
    change 4 * Nat.clog 2 (C.drop (i+1)+1) ≠ 0
    omega
  · intro i hi
    have hl : C.drop (i+1) ≤ dim C (i+1) := by change _ ≤ dim C i + _; omega
    exact small_test (hl.trans (hd i hi)) hu i
  · intro i hi
    exact (shrink u i).le
  · intro i A V reach _ good w A' choose
    have eq := (chosen_sound choose).2.1
    subst A'
    have hr := GateBank.working_accurate (C := S) length lists π i w A good
      (hd i reach.index_le) (n := n) (t := tol u i+5) (le_refl _)
    refine hr.trans_eq ?_
    change (1/2:ℝ)^(tol u i+5) = (1/2:ℝ)^(tol u i)/32
    rw [pow_add]; ring


end LinearQuerySynthesis.RandomSubcubic.PrecisionSchedule
