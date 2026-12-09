import LinearQuerySynthesis.RandomSubcubic.StageArithmetic
import LinearQuerySynthesis.Exec.RowCost

/-!
# Public dyadic widths for every exact stage, without enumerating histories

These are unconditional magnitude bounds, including on rejected candidate
lists. They require bounded stored arrays, not an accurate input path. Both
the denominator exponent and log magnitude grow only linearly in the degree
of the exact products before the next stage resets its storage precision.
-/

namespace LinearQuerySynthesis.RandomSubcubic.StageWidths
open Exec Matrix Bilinear
open scoped Matrix

/-- Common denominator divides 2^e, each complex norm is at most 2^v. -/
def Fits {a b : ℕ} (e v : ℕ) (A : Matrix (Fin a) (Fin b) QC) : Prop :=
  ∀ i j, Bd (2^e) (2^v) (A i j)

theorem Fits.weaken {a b e v f m : ℕ} {A : Matrix (Fin a) (Fin b) QC}
    (h : Fits e v A) (he : e ≤ f) (hv : v ≤ m) : Fits f m A :=
  fun i j => (h i j).mono (Nat.pow_dvd_pow _ he) (pow_le_pow_right₀ (by norm_num) hv)

theorem Fits.bits {a b e v : ℕ} {A : Matrix (Fin a) (Fin b) QC} (h : Fits e v A)
    (i : Fin a) (j : Fin b) : szC (A i j) ≤ 2*(v+2*e+2) := by
  have hh := (h i j).sz (Dm := 2^e) (Mm := 2^v) dvd_rfl (by positivity) (by simp)
  apply hh.trans
  unfold Zof
  rw [← pow_add, Nat.size_pow, Nat.size_pow]
  omega

/-- A published dyadic grid can be used directly by the integer kernel. -/
theorem round_on_grid {e : ℕ} {x : ℚ} (h : x.den ∣ 2^e) : rndQ e x = x := by
  obtain ⟨z,hz⟩ := h
  have den : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have xx : x * (x.den : ℚ) = x.num := (eq_div_iff den).mp (Rat.num_div_den x).symm
  have ee : (2:ℚ)^e = (x.den : ℚ)*z := by exact_mod_cast hz
  have hi : x*(2:ℚ)^e = ((x.num*(z:ℤ) : ℤ) : ℚ) := by
    rw [ee, ← mul_assoc, xx]; push_cast; rfl
  unfold rndQ
  rw [hi, Int.floor_intCast]
  exact (div_eq_iff (by positivity)).2 hi.symm

theorem fits_round {a b e v : ℕ} {A : Matrix (Fin a) (Fin b) QC} (h : Fits e v A) :
    rndM e A = A := by
  funext i j
  exact QC.ext (round_on_grid (h i j).1.1) (round_on_grid (h i j).1.2)

/-- No common-denominator scan: the three public dimensions fix the same
padding for all four real products, and the public grid exponents are used
directly. -/
def fixedMul {k r a b c : ℕ} (q : Scheme k r) (hk : 1 < k) (ea eb : ℕ)
    (A : QArr a b) (B : QArr b c) : QArr a c :=
  let d := max a (max b c)
  let h := Nat.clog k d
  have H : d ≤ k^h := Nat.le_pow_clog hk d
  DyadicM10b.arrayProduct q h ((Nat.le_max_left a _).trans H)
    (((Nat.le_max_right b c).trans (Nat.le_max_right a _)).trans H) ea eb A B

theorem fixedMul_get {k r a b c : ℕ} (q : Scheme k r) (hq : BaseIdentity q)
    (hk : 1 < k) {ea eb va vb : ℕ} (A : QArr a b) (B : QArr b c)
    (hA : Fits ea va A.get) (hB : Fits eb vb B.get) :
    (fixedMul q hk ea eb A B).get = A.get * B.get := by
  let d := max a (max b c)
  have H : d ≤ k^(Nat.clog k d) := Nat.le_pow_clog hk d
  apply DyadicM10b.arrayProduct_get_exact q hq _ _ _ _ _ _ _ _ (fits_round hA) (fits_round hB)
  exact ((Nat.le_max_left b c).trans (Nat.le_max_right a _)).trans H

theorem fits_mul {a b d e₁ e₂ v₁ v₂ c : ℕ} {A : Matrix (Fin a) (Fin b) QC}
    {B : Matrix (Fin b) (Fin d) QC} (hA : Fits e₁ v₁ A) (hB : Fits e₂ v₂ B)
    (hn : b ≤ 2^c) : Fits (e₁+e₂) (v₁+v₂+c) (A*B) := by
  intro i j
  have h := Bd.fin_sum (fun x => (hA i x).mul (hB x j))
  rw [Matrix.mul_apply, pow_add 2 e₁ e₂]
  apply h.mono dvd_rfl
  rw [pow_add, pow_add]
  have hb : (b : ℝ) ≤ 2^c := by exact_mod_cast hn
  calc
    (b : ℝ)*((2:ℝ)^v₁*2^v₂) ≤ 2^c*(2^v₁*2^v₂) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

theorem fits_add {a b e v : ℕ} {A B : Matrix (Fin a) (Fin b) QC}
    (hA : Fits e v A) (hB : Fits e v B) : Fits e (v+1) (A+B) := by
  intro i j
  apply ((hA i j).add (hB i j)).mono dvd_rfl
  rw [pow_succ]; linarith

private theorem fits_zero (a b e v : ℕ) : Fits e v (0 : Matrix (Fin a) (Fin b) QC) :=
  fun _ _ => ⟨DenC.zero _, by simp [QC.toC_zero]⟩

/-- A public width tag; its proof is erased at runtime. The stored arrays
need not be inspected to choose a denominator or magnitude exponent. -/
structure Tagged (a b : ℕ) where
  e : ℕ
  v : ℕ
  data : QArr a b
  bounded : Fits e v data.get

private theorem fixedMul_stored {k r a b c : ℕ} (q : Scheme k r) (hq : BaseIdentity q)
    (hk : 1 < k) (A : Tagged a b) (B : Tagged b c) :
    fixedMul q hk A.e B.e A.data B.data = QArr.ofMat (A.data.get * B.data.get) := by
  have H := fixedMul_get q hq hk A.data B.data A.bounded B.bounded
  rw [← H]
  unfold fixedMul DyadicM10b.arrayProduct
  dsimp only
  rw [QArr.get_ofMat]

/-- A feedback kernel using public exponents and rectangular fast products;
neither multiplication nor exponent selection calls the generic LCM routine. -/
def taggedKernel {k r : ℕ} (q : Scheme k r) (hq : BaseIdentity q) (hk : 1 < k) :
    Feedback.Kernel Tagged where
  zero := ⟨0,0,QArr.ofMat 0,by rw [QArr.get_ofMat]; exact fits_zero _ _ _ _⟩
  addRound := fun A B =>
    ⟨max A.e B.e, max A.v B.v+1, QArr.ofMat (A.data.get+B.data.get), by
      rw [QArr.get_ofMat]
      exact fits_add (A.bounded.weaken (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        (B.bounded.weaken (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
  mul := fun {a b c} A B =>
    ⟨A.e+B.e,A.v+B.v+(b.log2+1),fixedMul q hk A.e B.e A.data B.data, by
      rw [fixedMul_get q hq hk A.data B.data A.bounded B.bounded]
      exact fits_mul A.bounded B.bounded (Nat.lt_log2_self.le)⟩

theorem tagged_sim {k r : ℕ} (q : Scheme k r) (hq : BaseIdentity q) (hk : 1 < k) :
    Feedback.Sim (taggedKernel q hq hk) FeedbackM10b.qExact (fun A => A.data) where
  zero := by intro a b; rfl
  addRound := by intro a b A B; rfl
  mul := by intro a b c A B; exact fixedMul_stored q hq hk A B

theorem public_horner {k r s d : ℕ} (q : Scheme k r) (hq : BaseIdentity q) (hk : 1 < k)
    (A : Tagged d d) (B : Tagged d s) (C : Tagged s d) (D Z : Tagged s s) (m : ℕ) :
    (Feedback.run (taggedKernel q hq hk) A B C D Z m).1.data =
      (Feedback.run FeedbackM10b.qExact A.data B.data C.data D.data Z.data m).1 ∧
    (Feedback.run (taggedKernel q hq hk) A B C D Z m).2 = m+3 :=
  ⟨Feedback.run_sim (tagged_sim q hq hk) A B C D Z m, Feedback.run_calls _ _ _ _ _ _ _⟩

theorem fits_pow {s e v c : ℕ} {A : Matrix (Fin s) (Fin s) QC}
    (hA : Fits e v A) (hn : s ≤ 2^c) (u : ℕ) :
    Fits (u*e) (u*(v+c)) (A^u) := by
  induction u with
  | zero =>
    intro i j
    simpa only [zero_mul, pow_zero] using (one_entry_bd 1 i j)
  | succ u ih =>
    rw [pow_succ]
    convert fits_mul ih hA hn using 1 <;> ring

theorem fits_gram {s e v c : ℕ} {D : QArr s s} (hD : Fits e v D.get) (hs : s ≤ 2^c) :
    Fits (e+e) (v+v+c) (TraceQC.gram D).get := by
  rw [TraceQC.gram, QArr.get_ofMat]
  apply fits_mul _ hD hs
  exact fun i j => (hD j i).star

/-- Includes *every* shorter squared power, not just the final tested trace.
All numerators and denominators hence fit in linear degree times input width. -/
theorem screen_power_bits {s e v c k r : ℕ} (q : Scheme k r) (hq : BaseIdentity q)
    (hk : 1 < k) (D : QArr s s) (hD : Fits e v D.get) (hs : s ≤ 2^c)
    (b u : ℕ) (hu : u < 2^b) (i j : Fin s) :
    szC ((StageArithmetic.binaryPower (ExactQArr.fastKernel q hk) (TraceQC.gram D) b u).1.get i j)
      ≤ 2*(u*((v+v+c)+c)+2*(u*(e+e))+2) := by
  rw [ExactQArr.kernel_eq q hq hk, StageArithmetic.power_value _ _ _ hu]
  exact (fits_pow (fits_gram hD hs) hs u).bits i j

/-- Each iterate adds the fixed input C to X times its predecessor. Denominator
alignment adds no sum over entries; the additional bit is for the addition. -/
theorem fits_horner {s d ec ex vc vx c : ℕ} (C : QArr s d) (X : QArr s s)
    (hC : Fits ec vc C.get) (hX : Fits ex vx X.get) (hs : s ≤ 2^c) (m : ℕ) :
    Fits (m*ex+ec) (m*(vx+c+1)+vc) (Feedback.horner FeedbackM10b.qExact C X m).1.get := by
  induction m with
  | zero => simpa [Feedback.horner, FeedbackM10b.qExact] using fits_zero s d ec vc
  | succ m ih =>
    have hp := fits_mul hX ih hs
    have hh := fits_add (A := C.get) (hC.weaken (show ec ≤ ex+(m*ex+ec) by omega)
      (show vc ≤ vx+(m*(vx+c+1)+vc)+c by omega)) hp
    simp only [Feedback.horner, Feedback.prod, FeedbackM10b.qExact, QArr.get_ofMat]
    rw [show (m+1)*ex+ec = ex+(m*ex+ec) by ring,
      show (m+1)*(vx+c+1)+vc = (vx+(m*(vx+c+1)+vc)+c)+1 by ring]
    exact hh

/-- Every exact pre-rounding feedback entry has polynomial size, even when
the default candidate was selected on a failed seed. Unlike an error estimate
this needs no contraction or spectral premise. -/
theorem feedback_bits {s d e v c : ℕ} (A : QArr d d) (B : QArr d s)
    (C : QArr s d) (D Z : QArr s s) (m : ℕ) (hA : Fits e v A.get) (hB : Fits e v B.get)
    (hC : Fits e v C.get) (hD : Fits e v D.get) (hZ : Fits e v Z.get) (hs : s ≤ 2^c)
    (i j : Fin d) :
    szC ((Feedback.run FeedbackM10b.qExact A B C D Z m).1.get i j) ≤
      2*((m*(2*v+2*c+1)+3*v+2*c+1)+2*((2*m+3)*e)+2) := by
  let X := QArr.ofMat (D.get * Z.get)
  let BZ := QArr.ofMat (B.get * Z.get)
  have hX : Fits (e+e) (v+v+c) X.get := by simpa [X] using fits_mul hD hZ hs
  have hBZ : Fits (e+e) (v+v+c) BZ.get := by simpa [BZ] using fits_mul hB hZ hs
  have hH := fits_horner C X hC hX hs m
  have hp := fits_mul hBZ hH hs
  have add := fits_add (A := A.get) (hA.weaken
    (show e ≤ e+e+(m*(e+e)+e) by omega)
    (show v ≤ (v+v+c)+(m*(v+v+c+c+1)+v)+c by omega)) hp
  have ho := add.bits i j
  convert ho using 1
  · simp [Feedback.run, Feedback.prod, FeedbackM10b.qExact, X, BZ]
  · ring

end LinearQuerySynthesis.RandomSubcubic.StageWidths
