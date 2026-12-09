/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.WordCircuit
import LinearQuerySynthesis.Discretize

/-!
# Lemma D.1 as a word-lookup circuit

The two-query interval preparation on explicit registers, with target-independent gates:

* registers `PReg Tg K₁ K₂ Q = (Tg × (Lb × (Rc × Pd))) × Fin Q`: the logical target `Tg` (where the
  prepared label ends up), the label word `Lb`, the record word `Rc`, a padding word `Pd` and the
  offset register `Fin Q`;
* gates: the uniform preparation `U_Q` of the offset; the first lookup `t ↦ (x(t), R_{x(t)})` into
  `(Lb, Rc)`; subtraction of the left endpoint read from the record; `U_{d}†` controlled by the
  length field; the binary phase `e^{2πik/B}` controlled by the phase field; the second lookup
  `x ↦ R_x` into `(Pd, Rc)` (the label word is read, not written); and the exchange `decEquiv` of
  the label word with the logical target.

* `exists_unitary_col` (a Householder reflection): every unit vector is the column of a unitary;
  this gives the query-free `U_d` and the other fixed state preparations.
* `decEquiv`: the involution exchanging a logical value with its code in a word register.
* **`prepCirc_clean`**: on the clean input, with the oracle words of the interval data
  `(d_x, k_x)` and records decoded by the gates, the circuit prepares
  `∑_x e^{2πik_x/B} √(d_x/Q) |x⟩` in the logical target with every word and the offset clean.
  Empty intervals are allowed; `U_0` is never used.
* `prepCirc_isUnitary`, `prepCirc_queries` (two lookups).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix

/-! ### Unitaries with a prescribed column -/

section Householder

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

theorem conjTranspose_mul_apply_unit (A B : Matrix Z Unit ℂ) :
    (Aᴴ * B) () () = ∑ z, star (A z ()) * B z () := by
  simp [Matrix.mul_apply, conjTranspose_apply]

theorem unit_mat_ext {A B : Matrix Unit Unit ℂ} (h : A () () = B () ()) : A = B := by
  ext ⟨⟩ ⟨⟩; exact h

/-- **Every unit vector is a column of a unitary** (a phase times a Householder reflection). -/
theorem exists_unitary_col (z₀ : Z) (v : Matrix Z Unit ℂ) (hv : vᴴ * v = 1) :
    ∃ W ∈ unitaryGroup Z ℂ, W * ket z₀ = v := by
  set α := v z₀ ()
  have hv' : ∑ z, ‖v z ()‖ ^ 2 = 1 := by
    have := congrArg (fun A : Matrix Unit Unit ℂ => A () ()) hv
    simp only [conjTranspose_mul_apply_unit, Matrix.one_apply_eq] at this
    have e : ∀ z, star (v z ()) * v z () = ((‖v z ()‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
    simp only [e] at this
    exact_mod_cast this
  -- a unit phase making the overlap real and nonnegative
  obtain ⟨ω, hω, hωα⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ star ω * α = (‖α‖ : ℂ) := by
    by_cases h : α = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · refine ⟨α / (‖α‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 h)]
      · have hn : (‖α‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
          Complex.conj_mul', div_eq_iff hn]
        ring
  have hωω : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω]; simp
  set u : Matrix Z Unit ℂ := star ω • v with hu_def
  have hu : uᴴ * u = 1 := by
    rw [hu_def, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hv, smul_smul, star_star,
      mul_comm, hωω, one_smul]
  have hu0 : u z₀ () = (‖α‖ : ℂ) := by
    rw [hu_def, Matrix.smul_apply, smul_eq_mul]; exact hωα
  have hvω : ω • u = v := by rw [hu_def, smul_smul, mul_comm, hωω, one_smul]
  have hscal : ω • (1 : Matrix Z Z ℂ) ∈ unitaryGroup Z ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_comm, hωω, one_smul]
  by_cases hk : u = ket z₀
  · refine ⟨ω • 1, hscal, ?_⟩
    rw [Matrix.smul_mul, Matrix.one_mul, ← hk, hvω]
  · -- the Householder reflection about `w = e₀ - u`
    have hα1 : ‖α‖ < 1 := by
      have hle : ‖α‖ ^ 2 ≤ 1 := by
        rw [← hv']
        exact Finset.single_le_sum (f := fun z => ‖v z ()‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ z₀)
      have hle' : ‖α‖ ≤ 1 := by nlinarith [norm_nonneg α]
      rcases lt_or_eq_of_le hle' with h | h
      · exact h
      · exfalso; apply hk
        have hsum : ∑ z ∈ Finset.univ.erase z₀, ‖v z ()‖ ^ 2 = 0 := by
          have := Finset.sum_erase_add Finset.univ (fun z => ‖v z ()‖ ^ 2) (Finset.mem_univ z₀)
          rw [hv'] at this
          change _ + ‖α‖ ^ 2 = 1 at this
          rw [h] at this; linarith
        have hz : ∀ z, z ≠ z₀ → v z () = 0 := by
          intro z hz
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 hsum z
            (Finset.mem_erase.2 ⟨hz, Finset.mem_univ z⟩)
          simpa using this
        ext z ⟨⟩
        by_cases hz' : z = z₀
        · subst hz'; rw [hu0, h]; simp [ket]
        · simp [hu_def, hz z hz', ket, hz']
    set w : Matrix Z Unit ℂ := ket z₀ - u with hw_def
    have hww : (wᴴ * w) () () = ((2 - 2 * ‖α‖ : ℝ) : ℂ) := by
      have e1 : (wᴴ * w) = (ket z₀)ᴴ * ket z₀ - (ket z₀)ᴴ * u - uᴴ * ket z₀ + uᴴ * u := by
        rw [hw_def, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
      have e2 : ((ket z₀)ᴴ * u) () () = (‖α‖ : ℂ) := by
        rw [conjTranspose_mul_apply_unit, Finset.sum_eq_single z₀]
        · simp [ket, hu0]
        · intro z _ hz; simp [ket, hz]
        · simp
      have e3 : (uᴴ * ket z₀) () () = (‖α‖ : ℂ) := by
        rw [conjTranspose_mul_apply_unit, Finset.sum_eq_single z₀]
        · simp [ket, hu0, Complex.conj_ofReal]
        · intro z _ hz; simp [ket, hz]
        · simp
      rw [e1, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, ket_isometry, hu, e2, e3]
      simp; ring
    have hw0 : (wᴴ * ket z₀) () () = ((1 - ‖α‖ : ℝ) : ℂ) := by
      rw [conjTranspose_mul_apply_unit, Finset.sum_eq_single z₀]
      · simp [hw_def, ket, hu0, Complex.conj_ofReal]
      · intro z _ hz; simp [ket, hz]
      · simp
    have hpos : (0 : ℝ) < 2 - 2 * ‖α‖ := by linarith
    set c : ℂ := ((Real.sqrt (2 - 2 * ‖α‖) : ℝ) : ℂ)⁻¹ with hc_def
    have hcc : star c * c = ((2 - 2 * ‖α‖ : ℝ) : ℂ)⁻¹ := by
      rw [hc_def, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hpos.le]
    obtain ⟨ι, hι_def⟩ : ∃ ι : Matrix Z Unit ℂ, ι = c • w := ⟨_, rfl⟩
    have hι : ιᴴ * ι = 1 := by
      apply unit_mat_ext
      have : ((2 - 2 * ‖α‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [hι_def, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply,
        hww, hcc, smul_eq_mul, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ this
    have hmem : ω • (1 - (2 : ℂ) • (ι * ιᴴ)) ∈ unitaryGroup Z ℂ := by
      have e : ω • (1 - (2 : ℂ) • (ι * ιᴴ)) = (ω • (1 : Matrix Z Z ℂ)) * (1 - (2 : ℂ) • (ι * ιᴴ)) := by
        rw [smul_mul_assoc, Matrix.one_mul]
      rw [e]; exact Submonoid.mul_mem _ hscal (reflection_mem_unitaryGroup hι)
    refine ⟨ω • (1 - (2 : ℂ) • (ι * ιᴴ)), hmem, ?_⟩
    have h1 : ιᴴ * ket z₀ = (star c * ((1 - ‖α‖ : ℝ) : ℂ)) • (1 : Matrix Unit Unit ℂ) := by
      apply unit_mat_ext
      rw [hι_def, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_apply, hw0, smul_eq_mul,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hsc : (2 : ℂ) * (star c * ((1 - ‖α‖ : ℝ) : ℂ)) * c = 1 := by
      have e : (2 : ℂ) * (star c * ((1 - ‖α‖ : ℝ) : ℂ)) * c =
          ((2 - 2 * ‖α‖ : ℝ) : ℂ) * (star c * c) := by push_cast; ring
      rw [e, hcc]
      exact mul_inv_cancel₀ (by exact_mod_cast hpos.ne')
    have h2 : ((2 : ℂ) • (ι * ιᴴ)) * ket z₀ = w := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, Matrix.mul_one, hι_def, smul_smul,
        smul_smul, hsc, one_smul]
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, h2, hw_def, sub_sub_cancel, hvω]

end Householder

/-! ### Exchanging a logical value with its code -/

section Exchange

variable {Tg Lb : Type*} [DecidableEq Lb]

open Classical in
/-- The exchange of a logical value with the coded value in a word register:
`(t, code t') ↦ (t', code t)`, and the identity when the word is not a code. -/
noncomputable def decFun (code : Tg ↪ Lb) (p : Tg × Lb) : Tg × Lb :=
  if h : ∃ t, code t = p.2 then (h.choose, code p.1) else p

theorem decFun_decFun (code : Tg ↪ Lb) (p : Tg × Lb) : decFun code (decFun code p) = p := by
  classical
  unfold decFun
  by_cases h : ∃ t, code t = p.2
  · rw [dite_eq_left h]
    have h2 : ∃ t, code t = (h.choose, code p.1).2 := ⟨p.1, rfl⟩
    rw [dite_eq_left h2]
    ext
    · exact code.injective h2.choose_spec
    · exact h.choose_spec
  · rw [dite_eq_right h, dite_eq_right h]

/-- The exchange is an involution. -/
noncomputable def decEquiv (code : Tg ↪ Lb) : Equiv.Perm (Tg × Lb) where
  toFun := decFun code
  invFun := decFun code
  left_inv := decFun_decFun code
  right_inv := decFun_decFun code

theorem decEquiv_code (code : Tg ↪ Lb) (t t' : Tg) : decEquiv code (t, code t') = (t', code t) := by
  classical
  show decFun code (t, code t') = (t', code t)
  have h : ∃ s, code s = (t, code t').2 := ⟨t', rfl⟩
  rw [decFun, dite_eq_left h]
  ext
  · exact code.injective h.choose_spec
  · rfl

end Exchange

/-! ### The registers, lenses and gates of Lemma D.1 -/

section Prep

variable {T : Type*} {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {K₁ K₂ Q : ℕ}

/-- The control part: logical target, label word, record word, padding word. -/
abbrev PCtl (Tg : Type*) (K₁ K₂ : ℕ) :=
  Tg × ((Fin K₁ → ZMod 2) × ((Fin K₂ → ZMod 2) × (Fin K₁ → ZMod 2)))

/-- The registers of one interval preparation, with the offset register last. -/
abbrev PReg (Tg : Type*) (K₁ K₂ Q : ℕ) := PCtl Tg K₁ K₂ × Fin Q

/-- The clean scratch with logical target `t`. -/
def pClean [NeZero Q] (t : Tg) : PReg Tg K₁ K₂ Q := ((t, (0, (0, 0))), 0)

theorem pClean_injective [NeZero Q] :
    Function.Injective (pClean (Tg := Tg) (K₁ := K₁) (K₂ := K₂) (Q := Q)) := by
  intro t t' h; simpa [pClean] using h

def splitL (v : Fin (K₁ + K₂) → ZMod 2) : Fin K₁ → ZMod 2 := fun i => v (Fin.castAdd K₂ i)
def splitR (v : Fin (K₁ + K₂) → ZMod 2) : Fin K₂ → ZMod 2 := fun i => v (Fin.natAdd K₁ i)

@[simp] theorem splitL_append (a : Fin K₁ → ZMod 2) (b : Fin K₂ → ZMod 2) :
    splitL (Fin.append a b) = a := by funext i; simp [splitL]
@[simp] theorem splitR_append (a : Fin K₁ → ZMod 2) (b : Fin K₂ → ZMod 2) :
    splitR (Fin.append a b) = b := by funext i; simp [splitR]
@[simp] theorem append_split (v : Fin (K₁ + K₂) → ZMod 2) : Fin.append (splitL v) (splitR v) = v :=
  Fin.append_castAdd_natAdd
@[simp] theorem splitL_zero : splitL (0 : Fin (K₁ + K₂) → ZMod 2) = 0 := rfl
@[simp] theorem splitR_zero : splitR (0 : Fin (K₁ + K₂) → ZMod 2) = 0 := rfl
@[simp] theorem append_zero_zero :
    Fin.append (0 : Fin K₁ → ZMod 2) (0 : Fin K₂ → ZMod 2) = 0 := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
theorem append_add (a a' : Fin K₁ → ZMod 2) (b b' : Fin K₂ → ZMod 2) :
    Fin.append a b + Fin.append a' b' = Fin.append (a + a') (b + b') := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- The first lookup's target: the label and record words. -/
def lensLR : BitLens (PReg Tg K₁ K₂ Q) (K₁ + K₂) where
  get z := Fin.append z.1.2.1 z.1.2.2.1
  set z w := ((z.1.1, (splitL w, (splitR w, z.1.2.2.2))), z.2)
  get_set z w := by simp
  set_get z := by simp
  set_set z v w := by simp

/-- The second lookup's target: the padding and record words (the label word is read). -/
def lensPR : BitLens (PReg Tg K₁ K₂ Q) (K₁ + K₂) where
  get z := Fin.append z.1.2.2.2 z.1.2.2.1
  set z w := ((z.1.1, (z.1.2.1, (splitR w, splitL w))), z.2)
  get_set z w := by simp
  set_get z := by simp
  set_set z v w := by simp

/-- Subtraction of the left endpoint read from the record. -/
def subPerm [NeZero Q] (lF : (Fin K₂ → ZMod 2) → ℕ) : Equiv.Perm (PReg Tg K₁ K₂ Q) where
  toFun z := (z.1, z.2 - Fin.ofNat Q (lF z.1.2.2.1))
  invFun z := (z.1, z.2 + Fin.ofNat Q (lF z.1.2.2.1))
  left_inv z := by simp
  right_inv z := by simp

/-- The exchange of the label word with the logical target. -/
noncomputable def decPermFun (code : Tg ↪ (Fin K₁ → ZMod 2)) (z : PReg Tg K₁ K₂ Q) :
    PReg Tg K₁ K₂ Q :=
  (((decFun code (z.1.1, z.1.2.1)).1, ((decFun code (z.1.1, z.1.2.1)).2, z.1.2.2)), z.2)

theorem decPermFun_invol (code : Tg ↪ (Fin K₁ → ZMod 2)) (z : PReg Tg K₁ K₂ Q) :
    decPermFun code (decPermFun code z) = z := by
  obtain ⟨⟨t, lb, rest⟩, o⟩ := z
  have h := decFun_decFun code (t, lb)
  show (((decFun code (decFun code (t, lb))).1, ((decFun code (decFun code (t, lb))).2, rest)), o) = _
  rw [h]

noncomputable def decPerm (code : Tg ↪ (Fin K₁ → ZMod 2)) : Equiv.Perm (PReg Tg K₁ K₂ Q) where
  toFun := decPermFun code
  invFun := decPermFun code
  left_inv := decPermFun_invol code
  right_inv := decPermFun_invol code

open Classical in
/-- The exchange gate for an arbitrary code: the exchange when the code is injective (as it is for
the parameters used), the identity otherwise. A fixed gate in either case. -/
noncomputable def decGate (code : Tg → (Fin K₁ → ZMod 2)) :
    Matrix (PReg Tg K₁ K₂ Q) (PReg Tg K₁ K₂ Q) ℂ :=
  if h : Function.Injective code then permMat (decPerm ⟨code, h⟩) else 1

theorem decGate_eq (code : Tg → (Fin K₁ → ZMod 2)) (h : Function.Injective code) :
    decGate (K₂ := K₂) (Q := Q) code = permMat (decPerm ⟨code, h⟩) := by
  classical
  rw [decGate, dite_eq_left h]

theorem decGate_mem_unitaryGroup (code : Tg → (Fin K₁ → ZMod 2)) :
    decGate (K₂ := K₂) (Q := Q) code ∈ unitaryGroup _ ℂ := by
  classical
  unfold decGate
  split_ifs
  · exact permMat_mem_unitaryGroup _
  · exact Submonoid.one_mem _

/-- **Lemma D.1 as a circuit**: uniform offset, first lookup, subtraction, `U_d†`, phase, second
lookup, exchange of the label into the logical target. -/
noncomputable def prepCirc [NeZero Q] (B : ℕ) (U : ℕ → Matrix (Fin Q) (Fin Q) ℂ)
    (lF dF : (Fin K₂ → ZMod 2) → ℕ) (kF : (Fin K₂ → ZMod 2) → ℤ) (code : Tg → (Fin K₁ → ZMod 2))
    (t₁ t₂ : T) : WCirc T (K₁ + K₂) (PReg Tg K₁ K₂ Q) :=
  .seq (.gate (ctrl fun _ => U Q))
    (.seq (.look t₁ lensLR)
      (.seq (.gate (permMat (subPerm lF)))
        (.seq (.gate (ctrl fun c => (U (dF c.2.2.1))ᴴ))
          (.seq (.gate (ctrl fun c => binPhase B (kF c.2.2.1) • (1 : Matrix (Fin Q) (Fin Q) ℂ)))
            (.seq (.look t₂ lensPR) (.gate (decGate code)))))))

theorem prepCirc_queries [NeZero Q] (B : ℕ) (U : ℕ → Matrix (Fin Q) (Fin Q) ℂ)
    (lF dF : (Fin K₂ → ZMod 2) → ℕ) (kF : (Fin K₂ → ZMod 2) → ℤ) (code : Tg → (Fin K₁ → ZMod 2))
    (t₁ t₂ : T) : (prepCirc B U lF dF kF code t₁ t₂).queries = 2 := by
  simp [prepCirc]

theorem binPhase_smul_mem_unitaryGroup (B : ℕ) (k : ℤ) :
    binPhase B k • (1 : Matrix (Fin Q) (Fin Q) ℂ) ∈ unitaryGroup _ ℂ := by
  have hc : star (binPhase B k) * binPhase B k = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_binPhase]; simp
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, hc, one_smul]

theorem prepCirc_isUnitary [NeZero Q] (B : ℕ) {U : ℕ → Matrix (Fin Q) (Fin Q) ℂ}
    (hU : ∀ d, U d ∈ unitaryGroup _ ℂ) (lF dF : (Fin K₂ → ZMod 2) → ℕ)
    (kF : (Fin K₂ → ZMod 2) → ℤ) (code : Tg → (Fin K₁ → ZMod 2)) (t₁ t₂ : T) :
    (prepCirc B U lF dF kF code t₁ t₂).IsUnitary := by
  refine ⟨ctrl_mem_unitaryGroup fun _ => hU Q, trivial, permMat_mem_unitaryGroup _,
    ctrl_mem_unitaryGroup fun c => ?_, ctrl_mem_unitaryGroup fun c => binPhase_smul_mem_unitaryGroup B _,
    trivial, decGate_mem_unitaryGroup _⟩
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem (hU _)

/-! ### Intervals for a family of lengths -/

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (e : X ≃ Fin n)

theorem sum_comp_symm (d : X → ℕ) : ∑ i : Fin n, d (e.symm i) = ∑ x, d x :=
  Equiv.sum_comp e.symm d

theorem sum_comp_equivFin (d : X → ℕ) :
    ∑ i : Fin (Fintype.card X), d ((Fintype.equivFin X).symm i) = ∑ x, d x :=
  Equiv.sum_comp (Fintype.equivFin X).symm d

/-- The intervals `[l_x, l_x + d_x)` cut out of `Fin Q`, in the order of the enumeration `e`. -/
def ivEquiv (d : X → ℕ) (hd : ∑ x, d x = Q) :
    (Σ i : Fin n, Fin (d (e.symm i))) ≃ Fin Q :=
  finSigmaFinEquiv.trans (finCongr (by rw [sum_comp_symm, hd]))

/-- The label whose interval contains `t`. -/
def ivLabel (d : X → ℕ) (hd : ∑ x, d x = Q) (t : Fin Q) : X :=
  e.symm ((ivEquiv e d hd).symm t).1

/-- The left endpoint `l_i = ∑_{j<i} d_j` in the order of `e`. -/
def ivLeft (d : X → ℕ) (i : Fin n) : ℕ :=
  ∑ j : Fin i, d (e.symm (Fin.castLE i.2.le j))

theorem ivEquiv_val (d : X → ℕ) (hd : ∑ x, d x = Q)
    (p : Σ i : Fin n, Fin (d (e.symm i))) :
    ((ivEquiv e d hd p : Fin Q) : ℕ) = ivLeft e d p.1 + p.2 := by
  simp [ivEquiv, ivLeft, finSigmaFinEquiv_apply]

theorem ivLabel_ivEquiv (d : X → ℕ) (hd : ∑ x, d x = Q)
    (p : Σ i : Fin n, Fin (d (e.symm i))) :
    ivLabel e d hd (ivEquiv e d hd p) = e.symm p.1 := by
  simp [ivLabel]

/-! ### The clean action -/

theorem ket_sum_fin [NeZero Q] {d : ℕ} (hdQ : d ≤ Q) :
    ∑ v : Fin d, ket (Fin.castLE hdQ v) = ((Real.sqrt d : ℝ) : ℂ) • uState Q d hdQ := by
  rw [uState, smul_smul]
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0; simp
  · rw [mul_inv_cancel₀, one_smul]
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hpos)).ne'

theorem d_le_sum' (d : X → ℕ) (hd : ∑ x, d x = Q) (x : X) : d x ≤ Q :=
  hd ▸ Finset.single_le_sum (fun y _ => Nat.zero_le (d y)) (Finset.mem_univ x)

theorem word_add_self {K : ℕ} (w : Fin K → ZMod 2) : w + w = 0 := by
  have := word_add_add_self 0 w; rwa [zero_add] at this

/-- **Lemma D.1, exact clean action**: with the oracle words of the interval data
`(d, k)` and records decoded by the gates, the circuit maps the clean scratch to
`∑_x e^{2πik_x/B} √(d_x/Q) |lg x⟩` with every word and the offset clean. -/
theorem prepCirc_clean [NeZero Q] (B : ℕ) {U : ℕ → Matrix (Fin Q) (Fin Q) ℂ}
    (hU : ∀ d, U d ∈ unitaryGroup _ ℂ)
    (hU' : ∀ d (_ : 0 < d) (hdQ : d ≤ Q), U d * ket (0 : Fin Q) = uState Q d hdQ)
    {lF dF : (Fin K₂ → ZMod 2) → ℕ} {kF : (Fin K₂ → ZMod 2) → ℤ} (code : Tg → (Fin K₁ → ZMod 2))
    (hinj : Function.Injective code) {tg₀ : Tg} (hc₀ : code tg₀ = 0) (t₁ t₂ : T) (lg : X → Tg) (d : X → ℕ) (hd : ∑ x, d x = Q)
    (k : X → ℤ) (r : X → Fin K₂ → ZMod 2)
    (hl : ∀ x, lF (r x) = ivLeft e d (e x)) (hdr : ∀ x, dF (r x) = d x)
    (hk : ∀ x, kF (r x) = k x) (G : T → PReg Tg K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((tg₀, (0, (0, 0))), t) =
      Fin.append (code (lg (ivLabel e d hd t))) (r (ivLabel e d hd t)))
    (h₂ : ∀ x, G t₂ ((tg₀, (code (lg x), (0, 0))), 0) = Fin.append 0 (r x)) :
    (prepCirc B U lF dF kF code t₁ t₂).evalW G * ket (pClean tg₀) =
      ∑ x, (binPhase B (k x) * ((Real.sqrt ((d x : ℝ) / Q) : ℝ) : ℂ)) • ket (pClean (lg x)) := by
  obtain ⟨cQ, hcQ⟩ : ∃ cQ : ℂ, cQ = ((Real.sqrt Q : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  -- step 1: the uniform offset
  have s1 : ctrl (fun _ : PCtl Tg K₁ K₂ => U Q) * ket (pClean (K₁ := K₁) (K₂ := K₂) (Q := Q) tg₀) =
      cQ • ∑ t : Fin Q, ket (((tg₀, (0, (0, 0))) : PCtl Tg K₁ K₂), t) := by
    rw [pClean, ket_pair, ctrl_mul_ketC, hU' Q (NeZero.pos Q) le_rfl, uState, ketC_smul, ketC_sum,
      ← hcQ]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ket_pair]; rfl
  -- step 2: the first lookup
  have s2 : permMat (lensLR.xorEquiv (G t₁)) *
      (cQ • ∑ t : Fin Q, ket (((tg₀, (0, (0, 0))) : PCtl Tg K₁ K₂), t)) =
      cQ • ∑ t : Fin Q, ket (((tg₀, (code (lg (ivLabel e d hd t)), (r (ivLabel e d hd t), 0))) :
        PCtl Tg K₁ K₂), t) := by
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [permMat_mul_ket]
    congr 1
    show lensLR.xorFun (G t₁) (((tg₀, (0, (0, 0))) : PCtl Tg K₁ K₂), t) = _
    simp only [BitLens.xorFun, lensLR]
    have e0 : (((tg₀, (splitL (0 : Fin (K₁ + K₂) → ZMod 2), (splitR (0 : Fin (K₁ + K₂) → ZMod 2),
        (0 : Fin K₁ → ZMod 2)))), t) : PReg Tg K₁ K₂ Q) = ((tg₀, (0, (0, 0))), t) := rfl
    rw [e0, h₁ t]
    simp
  -- step 3: subtraction, regrouped by intervals
  have s3 : permMat (subPerm lF) * (cQ • ∑ t : Fin Q,
      ket (((tg₀, (code (lg (ivLabel e d hd t)), (r (ivLabel e d hd t), 0))) : PCtl Tg K₁ K₂), t)) =
      cQ • ∑ i : Fin n, ketC (((tg₀, (code (lg (e.symm i)),
        (r (e.symm i), 0))) : PCtl Tg K₁ K₂))
        (∑ v : Fin (d (e.symm i)),
          ket (Fin.castLE (d_le_sum' d hd (e.symm i)) v)) := by
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    simp only [permMat_mul_ket]
    rw [← (ivEquiv e d hd).sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ketC_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ivLabel_ivEquiv, ← ket_pair]
    congr 1
    simp only [subPerm, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
    have hval : ((ivEquiv e d hd ⟨i, v⟩ : Fin Q) : ℕ) = ivLeft e d i + v := ivEquiv_val e d hd ⟨i, v⟩
    have hli : lF (r (e.symm i)) = ivLeft e d i := by
      rw [hl]; simp
    have hlt : ivLeft e d i + v < Q := by rw [← hval]; exact (ivEquiv e d hd ⟨i, v⟩).2
    ext
    rw [hli, Fin.sub_val_of_le]
    · rw [hval]; simp only [Fin.val_castLE]
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Fin.le_def, hval, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  -- step 4: `U_{d_x}†`
  have s4 : ∀ i : Fin n, ctrl (fun c : PCtl Tg K₁ K₂ => (U (dF c.2.2.1))ᴴ) *
      ketC (((tg₀, (code (lg (e.symm i)), (r (e.symm i), 0))) :
        PCtl Tg K₁ K₂))
        (∑ v : Fin (d (e.symm i)),
          ket (Fin.castLE (d_le_sum' d hd (e.symm i)) v)) =
      ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) •
        ket ((((tg₀, (code (lg (e.symm i)), (r (e.symm i),
          0))) : PCtl Tg K₁ K₂)), (0 : Fin Q)) := by
    intro i
    rw [ctrl_mul_ketC, ket_sum_fin, Matrix.mul_smul]
    simp only [hdr]
    rcases Nat.eq_zero_or_pos (d (e.symm i)) with h0 | hpos
    · have hz : uState Q (d (e.symm i))
          (d_le_sum' d hd (e.symm i)) = uState Q (d (e.symm i))
          (d_le_sum' d hd (e.symm i)) := rfl
      simp [h0, ketC_zero]
    · rw [← hU' _ hpos, ← Matrix.mul_assoc]
      have hUU : (U (d (e.symm i)))ᴴ * U (d (e.symm i)) = 1 := by
        simpa [star_eq_conjTranspose] using (hU (d (e.symm i))).1
      rw [hUU, Matrix.one_mul, ketC_smul, ← ket_pair]
  -- steps 5 to 7: phase, second lookup, exchange
  have s5 : ∀ x : X, permMat (decPerm (K₂ := K₂) (Q := Q) ⟨code, hinj⟩) *
      (permMat (lensPR.xorEquiv (G t₂)) *
      (ctrl (fun c : PCtl Tg K₁ K₂ => binPhase B (kF c.2.2.1) • (1 : Matrix (Fin Q) (Fin Q) ℂ)) *
        ket ((((tg₀, (code (lg x), (r x, 0))) : PCtl Tg K₁ K₂)), (0 : Fin Q)))) =
      binPhase B (k x) • ket (pClean (lg x)) := by
    intro x
    rw [ket_pair, ctrl_mul_ketC, Matrix.smul_mul, Matrix.one_mul, ketC_smul, ← ket_pair,
      Matrix.mul_smul, Matrix.mul_smul, permMat_mul_ket, permMat_mul_ket]
    simp only [hk]
    congr 2
    show decPermFun ⟨code, hinj⟩ (lensPR.xorFun (G t₂) (((tg₀, (code (lg x), (r x, 0))) :
      PCtl Tg K₁ K₂), (0 : Fin Q))) = _
    simp only [BitLens.xorFun, lensPR]
    have e0 : (((tg₀, (code (lg x), (splitR (0 : Fin (K₁ + K₂) → ZMod 2),
        splitL (0 : Fin (K₁ + K₂) → ZMod 2)))), (0 : Fin Q)) : PReg Tg K₁ K₂ Q) =
        ((tg₀, (code (lg x), (0, 0))), 0) := rfl
    rw [e0, h₂ x, word_add_self]
    simp only [splitL_zero, splitR_zero]
    show (((decFun ⟨code, hinj⟩ (tg₀, code (lg x))).1, ((decFun ⟨code, hinj⟩ (tg₀, code (lg x))).2,
      _)), _) = _
    have := decEquiv_code ⟨code, hinj⟩ tg₀ (lg x)
    change decFun ⟨code, hinj⟩ (tg₀, code (lg x)) = (lg x, code tg₀) at this
    rw [this, hc₀]; rfl
  -- assemble
  simp only [prepCirc, WCirc.evalW, Matrix.mul_assoc, decGate_eq code hinj]
  rw [s1, s2, s3, Matrix.mul_smul, Matrix.mul_sum]
  simp only [s4, Matrix.mul_smul, Matrix.mul_sum, s5]
  rw [Finset.smul_sum, ← Equiv.sum_comp e.symm
    (fun x => (binPhase B (k x) * ((Real.sqrt ((d x : ℝ) / Q) : ℝ) : ℂ)) • ket (pClean (lg x)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  rw [Real.sqrt_div (Nat.cast_nonneg _), hcQ]; push_cast; ring

end Prep

end LinearQuerySynthesis
