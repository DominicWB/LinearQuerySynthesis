/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PrepF

/-!
# The flagged interval preparation with rotation workspace (Appendix H.4)

`prepCircG` (Lemma D.1 with a flag qubit) acts on the offset and a flag, and its phase gate is the
exact scalar `e^{2πik/B}`. The elementary circuit of Appendix H.4 implements both the interval
unitary and the record-dependent phase with coefficient rotations, which use a workspace beside
the flag and leave a small amplitude in it. Here the flag is replaced by an arbitrary register `F`
(the flag and the workspace) with a clean value `f₀`, the interval unitaries `U w` and the phase
gates `Φ w` are arbitrary unitaries read from the record word, and the errors of both are charged
on the clean input only, at the record words of nonempty labels.

* `XReg`, `xClean`, `lensLRx`, `lensPRx`, `subPermx`, `decGatex`: as in `GatePrep.lean`, with the
  flag register `F`.
* **`prepCircX`**: uniform offset, first lookup, subtraction, `U†` read from the record word, the
  phase gate `Φ` read from the record word, second lookup, exchange (`prepCircX_queries`: two
  queries; `prepCircX_isUnitary`).
* **`prepCircX_approx`**: if `U(r_x)|0, f₀⟩` is within `ε_U` of the uniform interval state with
  clean `F`, and `Φ(r_x)|0, f₀⟩` within `ε_Φ` of `e^{iφ_x}|0, f₀⟩`, for every nonempty label `x`,
  then the circuit maps the clean scratch to within `ε_U + ε_Φ` of
  `∑_x e^{iφ_x} √(d_x/Q) |lg x⟩` with every register clean. The workspace need not be reset
  exactly: its leakage is part of the two errors. The branches of different labels are orthogonal,
  so each error is the largest branch error in square mean.
* `PrepFamX`: the record words and the gates of such a preparation, with the two clean-input
  errors at the record word of every record of a nonempty interval; `stdPrepS`,
  **`stdPrepS_cleanR`**: with the words of valid records it maps the clean scratch to within
  `ε_U + ε_Φ` of `∑_x recAmp x |lg x⟩`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace PrepX

open Matrix

section Circuit

variable {T : Type*} {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {K₁ K₂ Q : ℕ}
  {F : Type*} [Fintype F] [DecidableEq F]

/-- The registers of the preparation: the control part, the offset and the flag register `F`. -/
abbrev XReg (Tg : Type*) (K₁ K₂ Q : ℕ) (F : Type*) := PCtl Tg K₁ K₂ × (Fin Q × F)

/-- The clean scratch with logical target `t` and clean flag register `f₀`. -/
def xClean [NeZero Q] (f₀ : F) (t : Tg) : XReg Tg K₁ K₂ Q F := ((t, (0, (0, 0))), (0, f₀))

omit [Fintype Tg] [DecidableEq Tg] [Fintype F] [DecidableEq F] in
theorem xClean_injective [NeZero Q] (f₀ : F) :
    Function.Injective (xClean (Tg := Tg) (K₁ := K₁) (K₂ := K₂) (Q := Q) f₀) := by
  intro t t' h; simpa [xClean] using h

/-- The first lookup's target: the label and record words. -/
def lensLRx : BitLens (XReg Tg K₁ K₂ Q F) (K₁ + K₂) where
  get z := Fin.append z.1.2.1 z.1.2.2.1
  set z w := ((z.1.1, (splitL w, (splitR w, z.1.2.2.2))), z.2)
  get_set z w := by simp
  set_get z := by simp
  set_set z v w := by simp

/-- The second lookup's target: the padding and record words. -/
def lensPRx : BitLens (XReg Tg K₁ K₂ Q F) (K₁ + K₂) where
  get z := Fin.append z.1.2.2.2 z.1.2.2.1
  set z w := ((z.1.1, (z.1.2.1, (splitR w, splitL w))), z.2)
  get_set z w := by simp
  set_get z := by simp
  set_set z v w := by simp

/-- Subtraction of the left endpoint read from the record (the flag register is untouched). -/
def subPermx [NeZero Q] (lF : (Fin K₂ → ZMod 2) → ℕ) : Equiv.Perm (XReg Tg K₁ K₂ Q F) where
  toFun z := (z.1, (z.2.1 - Fin.ofNat Q (lF z.1.2.2.1), z.2.2))
  invFun z := (z.1, (z.2.1 + Fin.ofNat Q (lF z.1.2.2.1), z.2.2))
  left_inv z := by simp
  right_inv z := by simp

/-- The exchange of the label word with the logical target. -/
noncomputable def decPermFunx (code : Tg ↪ (Fin K₁ → ZMod 2)) (z : XReg Tg K₁ K₂ Q F) :
    XReg Tg K₁ K₂ Q F :=
  (((decFun code (z.1.1, z.1.2.1)).1, ((decFun code (z.1.1, z.1.2.1)).2, z.1.2.2)), z.2)

omit [Fintype Tg] [DecidableEq Tg] [Fintype F] [DecidableEq F] in
theorem decPermFunx_invol (code : Tg ↪ (Fin K₁ → ZMod 2)) (z : XReg Tg K₁ K₂ Q F) :
    decPermFunx code (decPermFunx code z) = z := by
  obtain ⟨⟨t, lb, rest⟩, o⟩ := z
  have h := decFun_decFun code (t, lb)
  show (((decFun code (decFun code (t, lb))).1, ((decFun code (decFun code (t, lb))).2, rest)), o)
    = _
  rw [h]

noncomputable def decPermx (code : Tg ↪ (Fin K₁ → ZMod 2)) : Equiv.Perm (XReg Tg K₁ K₂ Q F) where
  toFun := decPermFunx code
  invFun := decPermFunx code
  left_inv := decPermFunx_invol code
  right_inv := decPermFunx_invol code

open Classical in
/-- The exchange gate (the identity for a non-injective code). -/
noncomputable def decGatex (code : Tg → (Fin K₁ → ZMod 2)) :
    Matrix (XReg Tg K₁ K₂ Q F) (XReg Tg K₁ K₂ Q F) ℂ :=
  if h : Function.Injective code then permMat (decPermx ⟨code, h⟩) else 1

theorem decGatex_eq (code : Tg → (Fin K₁ → ZMod 2)) (h : Function.Injective code) :
    decGatex (K₂ := K₂) (Q := Q) (F := F) code = permMat (decPermx ⟨code, h⟩) := by
  classical
  rw [decGatex, dite_eq_left h]

theorem decGatex_mem_unitaryGroup (code : Tg → (Fin K₁ → ZMod 2)) :
    decGatex (K₂ := K₂) (Q := Q) (F := F) code ∈ unitaryGroup _ ℂ := by
  classical
  unfold decGatex
  split_ifs
  · exact permMat_mem_unitaryGroup _
  · exact Submonoid.one_mem _

/-- **The flagged preparation with a flag register**: uniform offset, first lookup, subtraction of
the left end, `U†` read from the record word, the phase gate `Φ` read from the record word,
second lookup, exchange. -/
noncomputable def prepCircX [NeZero Q] (Had : Matrix (Fin Q × F) (Fin Q × F) ℂ)
    (U Φ : (Fin K₂ → ZMod 2) → Matrix (Fin Q × F) (Fin Q × F) ℂ)
    (lF : (Fin K₂ → ZMod 2) → ℕ) (code : Tg → (Fin K₁ → ZMod 2)) (t₁ t₂ : T) :
    WCirc T (K₁ + K₂) (XReg Tg K₁ K₂ Q F) :=
  .seq (.gate (ctrl fun _ => Had))
    (.seq (.look t₁ lensLRx)
      (.seq (.gate (permMat (subPermx lF)))
        (.seq (.gate (ctrl fun c => (U c.2.2.1)ᴴ))
          (.seq (.gate (ctrl fun c => Φ c.2.2.1))
            (.seq (.look t₂ lensPRx) (.gate (decGatex code)))))))

theorem prepCircX_queries [NeZero Q] (Had : Matrix (Fin Q × F) (Fin Q × F) ℂ)
    (U Φ : (Fin K₂ → ZMod 2) → Matrix (Fin Q × F) (Fin Q × F) ℂ)
    (lF : (Fin K₂ → ZMod 2) → ℕ) (code : Tg → (Fin K₁ → ZMod 2)) (t₁ t₂ : T) :
    (prepCircX Had U Φ lF code t₁ t₂).queries = 2 := by
  simp [prepCircX]

theorem prepCircX_isUnitary [NeZero Q] {Had : Matrix (Fin Q × F) (Fin Q × F) ℂ}
    (hHad : Had ∈ unitaryGroup _ ℂ) {U Φ : (Fin K₂ → ZMod 2) → Matrix (Fin Q × F) (Fin Q × F) ℂ}
    (hU : ∀ w, U w ∈ unitaryGroup _ ℂ) (hΦ : ∀ w, Φ w ∈ unitaryGroup _ ℂ)
    (lF : (Fin K₂ → ZMod 2) → ℕ) (code : Tg → (Fin K₁ → ZMod 2)) (t₁ t₂ : T) :
    (prepCircX Had U Φ lF code t₁ t₂).IsUnitary := by
  refine ⟨ctrl_mem_unitaryGroup fun _ => hHad, trivial, permMat_mem_unitaryGroup _,
    ctrl_mem_unitaryGroup fun c => ?_, ctrl_mem_unitaryGroup fun c => hΦ _,
    trivial, decGatex_mem_unitaryGroup _⟩
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem (hU _)

theorem prepCircX_tagsIn [NeZero Q] (Had : Matrix (Fin Q × F) (Fin Q × F) ℂ)
    (U Φ : (Fin K₂ → ZMod 2) → Matrix (Fin Q × F) (Fin Q × F) ℂ)
    (lF : (Fin K₂ → ZMod 2) → ℕ) (code : Tg → (Fin K₁ → ZMod 2)) (t₁ t₂ : T) :
    (prepCircX Had U Φ lF code t₁ t₂).TagsIn fun t => t = t₁ ∨ t = t₂ :=
  ⟨trivial, Or.inl rfl, trivial, trivial, trivial, Or.inr rfl, trivial⟩

/-- The uniform interval state with a clean flag register. -/
noncomputable def uStateX (Q d : ℕ) [NeZero Q] (f₀ : F) (hdQ : d ≤ Q) :
    Matrix (Fin Q × F) Unit ℂ :=
  ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ∑ v : Fin d, ket (Fin.castLE hdQ v, f₀)

omit [Fintype F] in
theorem ket_sum_finX [NeZero Q] {d : ℕ} (f₀ : F) (hdQ : d ≤ Q) :
    ∑ v : Fin d, ket (Fin.castLE hdQ v, f₀) = ((Real.sqrt d : ℝ) : ℂ) • uStateX Q d f₀ hdQ := by
  rw [uStateX, smul_smul]
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0; simp
  · rw [mul_inv_cancel₀, one_smul]
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hpos)).ne'

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (e : X ≃ Fin n)

/-- **Lemma D.1 with approximate interval unitaries and phases on a flag register**: if, for every
nonempty label `x`, the interval unitary read from its record maps `|0, f₀⟩` to within `ε_U` of
the uniform interval state with clean `F`, and the phase gate read from its record maps `|0, f₀⟩`
to within `ε_Φ` of `e^{iφ_x}|0, f₀⟩`, the two-lookup circuit maps the clean scratch to within
`ε_U + ε_Φ` of `∑_x e^{iφ_x} √(d_x/Q) |lg x⟩` with every word, the offset and `F` clean. -/
theorem prepCircX_approx [NeZero Q] {f₀ : F} {Had : Matrix (Fin Q × F) (Fin Q × F) ℂ}
    (hHad : Had * ket ((0 : Fin Q), f₀) =
      ((Real.sqrt Q : ℝ) : ℂ)⁻¹ • ∑ t : Fin Q, ket (t, f₀))
    {U Φ : (Fin K₂ → ZMod 2) → Matrix (Fin Q × F) (Fin Q × F) ℂ}
    (hU : ∀ w, U w ∈ unitaryGroup _ ℂ) (hΦ : ∀ w, Φ w ∈ unitaryGroup _ ℂ)
    {lF : (Fin K₂ → ZMod 2) → ℕ} (code : Tg → (Fin K₁ → ZMod 2))
    (hinj : Function.Injective code) {tg₀ : Tg} (hc₀ : code tg₀ = 0) (t₁ t₂ : T) {lg : X → Tg}
    (hlg : Function.Injective lg) (d : X → ℕ) (hd : ∑ x, d x = Q)
    (ph : X → ℂ) (r : X → Fin K₂ → ZMod 2)
    (hl : ∀ x, lF (r x) = ivLeft e d (e x)) {εU εΦ : ℝ} (hεU : 0 ≤ εU) (hεΦ : 0 ≤ εΦ)
    (hUx : ∀ x, 0 < d x →
      ‖U (r x) * ket ((0 : Fin Q), f₀) - uStateX Q (d x) f₀ (d_le_sum' d hd x)‖ ≤ εU)
    (hΦx : ∀ x, 0 < d x → ‖Φ (r x) * ket ((0 : Fin Q), f₀) - ph x • ket ((0 : Fin Q), f₀)‖ ≤ εΦ)
    (G : T → XReg Tg K₁ K₂ Q F → Fin (K₁ + K₂) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((tg₀, (0, (0, 0))), (t, f₀)) =
      Fin.append (code (lg (ivLabel e d hd t))) (r (ivLabel e d hd t)))
    (h₂ : ∀ x, G t₂ ((tg₀, (code (lg x), (0, 0))), (0, f₀)) = Fin.append 0 (r x)) :
    ‖(prepCircX Had U Φ lF code t₁ t₂).evalW G * ket (xClean f₀ tg₀) -
      ∑ x, (ph x * ((Real.sqrt ((d x : ℝ) / Q) : ℝ) : ℂ)) • ket (xClean f₀ (lg x))‖ ≤ εU + εΦ := by
  obtain ⟨cQ, hcQ⟩ : ∃ cQ : ℂ, cQ = ((Real.sqrt Q : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  rw [← hcQ] at hHad
  -- the controls of the branches
  set cc : Fin n → PCtl Tg K₁ K₂ := fun i => (tg₀, (code (lg (e.symm i)), (r (e.symm i), 0)))
    with hcc
  have hcc_inj : Function.Injective cc := by
    intro i i' h
    have h2 : code (lg (e.symm i)) = code (lg (e.symm i')) := congrArg (fun z => z.2.1) h
    exact e.symm.injective (hlg (hinj h2))
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hcQn : ‖cQ‖ ^ 2 = 1 / Q := by
    rw [hcQ, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hQ.le, one_div]
  -- step 1: the uniform offset
  have s1 : ctrl (fun _ : PCtl Tg K₁ K₂ => Had) *
      ket (xClean (K₁ := K₁) (K₂ := K₂) (Q := Q) f₀ tg₀) =
      cQ • ∑ t : Fin Q, ket (((tg₀, (0, (0, 0))) : PCtl Tg K₁ K₂), (t, f₀)) := by
    rw [xClean, ket_pair, ctrl_mul_ketC, hHad, ketC_smul, ketC_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ket_pair]
  -- step 2: the first lookup
  have s2 : permMat (lensLRx.xorEquiv (G t₁)) *
      (cQ • ∑ t : Fin Q, ket (((tg₀, (0, (0, 0))) : PCtl Tg K₁ K₂), (t, f₀))) =
      cQ • ∑ t : Fin Q, ket (((tg₀, (code (lg (ivLabel e d hd t)), (r (ivLabel e d hd t), 0))) :
        PCtl Tg K₁ K₂), (t, f₀)) := by
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [permMat_mul_ket]
    congr 1
    show lensLRx.xorFun (G t₁) (((tg₀, (0, (0, 0))) : PCtl Tg K₁ K₂), (t, f₀)) = _
    simp only [BitLens.xorFun, lensLRx]
    have e0 : (((tg₀, (splitL (0 : Fin (K₁ + K₂) → ZMod 2), (splitR (0 : Fin (K₁ + K₂) → ZMod 2),
        (0 : Fin K₁ → ZMod 2)))), (t, f₀)) : XReg Tg K₁ K₂ Q F) = ((tg₀, (0, (0, 0))), (t, f₀)) :=
      rfl
    rw [e0, h₁ t]
    simp
  -- step 3: subtraction, regrouped by intervals
  have s3 : permMat (subPermx lF) * (cQ • ∑ t : Fin Q,
      ket (((tg₀, (code (lg (ivLabel e d hd t)), (r (ivLabel e d hd t), 0))) : PCtl Tg K₁ K₂),
        (t, f₀))) =
      cQ • ∑ i : Fin n, ketC (cc i)
        (∑ v : Fin (d (e.symm i)), ket (Fin.castLE (d_le_sum' d hd (e.symm i)) v, f₀)) := by
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    simp only [permMat_mul_ket]
    rw [← (ivEquiv e d hd).sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ketC_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ivLabel_ivEquiv, ← ket_pair]
    congr 1
    simp only [subPermx, Equiv.coe_fn_mk, Prod.mk.injEq, true_and, hcc]
    have hval : ((ivEquiv e d hd ⟨i, v⟩ : Fin Q) : ℕ) = ivLeft e d i + v :=
      ivEquiv_val e d hd ⟨i, v⟩
    have hli : lF (r (e.symm i)) = ivLeft e d i := by
      rw [hl]; simp
    have hlt : ivLeft e d i + v < Q := by rw [← hval]; exact (ivEquiv e d hd ⟨i, v⟩).2
    refine ⟨?_, by simp⟩
    ext
    rw [hli, Fin.sub_val_of_le]
    · rw [hval]; simp only [Fin.val_castLE]
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Fin.le_def, hval, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  -- step 4: `U†` on each branch, split into the ideal part and the error
  set δ : Fin n → Matrix (Fin Q × F) Unit ℂ := fun i =>
    (U (r (e.symm i)))ᴴ * uStateX Q (d (e.symm i)) f₀ (d_le_sum' d hd (e.symm i)) -
      ket ((0 : Fin Q), f₀) with hδ
  have s4 : ∀ i : Fin n, ctrl (fun c : PCtl Tg K₁ K₂ => (U c.2.2.1)ᴴ) * ketC (cc i)
      (∑ v : Fin (d (e.symm i)), ket (Fin.castLE (d_le_sum' d hd (e.symm i)) v, f₀)) =
      ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) • ket (cc i, ((0 : Fin Q), f₀)) +
        ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) • ketC (cc i) (δ i) := by
    intro i
    rw [ctrl_mul_ketC, ket_sum_finX, Matrix.mul_smul, ket_pair, ← ketC_smul, ← ketC_smul,
      ← ketC_add, ← smul_add]
    congr 2
    show (U (r (e.symm i)))ᴴ * uStateX Q (d (e.symm i)) f₀ (d_le_sum' d hd (e.symm i)) =
      ket ((0 : Fin Q), f₀) + ((U (r (e.symm i)))ᴴ *
        uStateX Q (d (e.symm i)) f₀ (d_le_sum' d hd (e.symm i)) - ket ((0 : Fin Q), f₀))
    abel
  -- the error of `U†` has norm at most `ε_U` on each nonempty branch
  have hδn : ∀ i, 0 < d (e.symm i) → ‖δ i‖ ≤ εU := by
    intro i hi
    have hUi := hU (r (e.symm i))
    have hUU : (U (r (e.symm i)))ᴴ * U (r (e.symm i)) = 1 := by
      simpa [star_eq_conjTranspose] using hUi.1
    have hUs : (U (r (e.symm i)))ᴴ ∈ unitaryGroup _ ℂ := by
      rw [← star_eq_conjTranspose]; exact Unitary.star_mem hUi
    have e1 : δ i = (U (r (e.symm i)))ᴴ * (uStateX Q (d (e.symm i)) f₀ (d_le_sum' d hd (e.symm i)) -
        U (r (e.symm i)) * ket ((0 : Fin Q), f₀)) := by
      rw [hδ, Matrix.mul_sub, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [e1, norm_unitary_mul hUs, norm_sub_rev]
    exact hUx _ hi
  -- the error of the phase on each branch
  set γ : Fin n → Matrix (Fin Q × F) Unit ℂ := fun i =>
    Φ (r (e.symm i)) * ket ((0 : Fin Q), f₀) - ph (e.symm i) • ket ((0 : Fin Q), f₀) with hγ
  have hγn : ∀ i, 0 < d (e.symm i) → ‖γ i‖ ≤ εΦ := fun i hi => hΦx _ hi
  -- branch sums of orthogonal errors
  have hsum : ∀ (y : Fin n → Matrix (Fin Q × F) Unit ℂ) {ε : ℝ}, 0 ≤ ε →
      (∀ i, 0 < d (e.symm i) → ‖y i‖ ≤ ε) →
      ‖cQ • ∑ i : Fin n, ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) • ketC (cc i) (y i)‖ ≤ ε := by
    intro y ε hε hy
    rw [Finset.smul_sum]
    simp only [smul_smul, ← ketC_smul]
    refine norm_sum_ketC_le cc hcc_inj _ hε ?_
    calc ∑ i, ‖(cQ * ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ)) • y i‖ ^ 2
        ≤ ∑ i : Fin n, (1 / Q) * (d (e.symm i) * ε ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, mul_pow, norm_mul, mul_pow, hcQn, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
          rcases Nat.eq_zero_or_pos (d (e.symm i)) with h0 | hpos
          · rw [h0]; simp
          · have := hy i hpos
            have h2 : ‖y i‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
            have : (0 : ℝ) ≤ 1 / Q * d (e.symm i) := by positivity
            nlinarith
      _ = ε ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum, sum_comp_symm e d, hd]
          field_simp
  have herrU := hsum δ hεU hδn
  have herrΦ := hsum γ hεΦ hγn
  -- the phase gate on the ideal branches
  set Φc : Matrix (XReg Tg K₁ K₂ Q F) (XReg Tg K₁ K₂ Q F) ℂ :=
    ctrl (fun c : PCtl Tg K₁ K₂ => Φ c.2.2.1) with hΦc
  have hΦcu : Φc ∈ unitaryGroup _ ℂ := ctrl_mem_unitaryGroup fun c => hΦ _
  have s5 : ∀ i : Fin n, Φc * ket (cc i, ((0 : Fin Q), f₀)) =
      ph (e.symm i) • ket (cc i, ((0 : Fin Q), f₀)) + ketC (cc i) (γ i) := by
    intro i
    rw [hΦc, ket_pair (cc i) ((0 : Fin Q), f₀), ctrl_mul_ketC, ← ketC_smul, ← ketC_add]
    congr 1
    show Φ (r (e.symm i)) * ket ((0 : Fin Q), f₀) =
      ph (e.symm i) • ket ((0 : Fin Q), f₀) + (Φ (r (e.symm i)) * ket ((0 : Fin Q), f₀) -
        ph (e.symm i) • ket ((0 : Fin Q), f₀))
    abel
  -- steps 6 and 7: second lookup, exchange
  set R : Matrix (XReg Tg K₁ K₂ Q F) (XReg Tg K₁ K₂ Q F) ℂ :=
    permMat (decPermx (K₂ := K₂) (Q := Q) (F := F) ⟨code, hinj⟩) *
      permMat (lensPRx.xorEquiv (G t₂)) with hR
  have hRu : R ∈ unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) (permMat_mem_unitaryGroup _)
  have s6 : ∀ x : X, R * ket ((((tg₀, (code (lg x), (r x, 0))) : PCtl Tg K₁ K₂)),
      ((0 : Fin Q), f₀)) = ket (xClean f₀ (lg x)) := by
    intro x
    rw [hR, Matrix.mul_assoc, permMat_mul_ket, permMat_mul_ket]
    congr 1
    show decPermFunx ⟨code, hinj⟩ (lensPRx.xorFun (G t₂) (((tg₀, (code (lg x), (r x, 0))) :
      PCtl Tg K₁ K₂), ((0 : Fin Q), f₀))) = _
    simp only [BitLens.xorFun, lensPRx]
    have e0 : (((tg₀, (code (lg x), (splitR (0 : Fin (K₁ + K₂) → ZMod 2),
        splitL (0 : Fin (K₁ + K₂) → ZMod 2)))), ((0 : Fin Q), f₀)) : XReg Tg K₁ K₂ Q F) =
        ((tg₀, (code (lg x), (0, 0))), (0, f₀)) := rfl
    rw [e0, h₂ x, word_add_self]
    simp only [splitL_zero, splitR_zero]
    show (((decFun ⟨code, hinj⟩ (tg₀, code (lg x))).1, ((decFun ⟨code, hinj⟩ (tg₀, code (lg x))).2,
      _)), _) = _
    have := decEquiv_code ⟨code, hinj⟩ tg₀ (lg x)
    change decFun ⟨code, hinj⟩ (tg₀, code (lg x)) = (lg x, code tg₀) at this
    rw [this, hc₀]; rfl
  -- assemble
  set A : Matrix (XReg Tg K₁ K₂ Q F) Unit ℂ :=
    cQ • ∑ i : Fin n, ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) • ket (cc i, ((0 : Fin Q), f₀)) with hA
  set E4 : Matrix (XReg Tg K₁ K₂ Q F) Unit ℂ :=
    cQ • ∑ i : Fin n, ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) • ketC (cc i) (δ i) with hE4
  set A' : Matrix (XReg Tg K₁ K₂ Q F) Unit ℂ :=
    cQ • ∑ i : Fin n, ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) • (ph (e.symm i) •
      ket (cc i, ((0 : Fin Q), f₀))) with hA'
  set Γ : Matrix (XReg Tg K₁ K₂ Q F) Unit ℂ :=
    cQ • ∑ i : Fin n, ((Real.sqrt (d (e.symm i)) : ℝ) : ℂ) • ketC (cc i) (γ i) with hΓ
  have hmain : (prepCircX Had U Φ lF code t₁ t₂).evalW G * ket (xClean f₀ tg₀) =
      R * (Φc * (A + E4)) := by
    simp only [prepCircX, WCirc.evalW, decGatex_eq code hinj]
    rw [hA, hE4, ← smul_add, ← Finset.sum_add_distrib]
    simp only [Matrix.mul_assoc]
    rw [s1, s2, s3, Matrix.mul_smul, Matrix.mul_sum]
    simp only [s4, hR, hΦc, Matrix.mul_assoc]
  have hphase : Φc * A = A' + Γ := by
    rw [hA, hA', hΓ, Matrix.mul_smul, Matrix.mul_sum, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, s5 i, smul_add]
  have hideal : R * A' =
      ∑ x, (ph x * ((Real.sqrt ((d x : ℝ) / Q) : ℝ) : ℂ)) • ket (xClean f₀ (lg x)) := by
    have s6' : ∀ i : Fin n, R * ket (cc i, ((0 : Fin Q), f₀)) =
        ket (xClean f₀ (lg (e.symm i))) := fun i => s6 (e.symm i)
    rw [hA', Matrix.mul_smul, Matrix.mul_sum]
    simp only [Matrix.mul_smul, s6']
    rw [Finset.smul_sum, ← Equiv.sum_comp e.symm
      (fun x => (ph x * ((Real.sqrt ((d x : ℝ) / Q) : ℝ) : ℂ)) • ket (xClean f₀ (lg x)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_smul]
    congr 1
    rw [Real.sqrt_div (Nat.cast_nonneg _), hcQ]; push_cast; ring
  have e_fin : (prepCircX Had U Φ lF code t₁ t₂).evalW G * ket (xClean f₀ tg₀) -
      ∑ x, (ph x * ((Real.sqrt ((d x : ℝ) / Q) : ℝ) : ℂ)) • ket (xClean f₀ (lg x)) =
      R * Γ + R * (Φc * E4) := by
    rw [hmain, Matrix.mul_add, hphase, Matrix.mul_add, Matrix.mul_add, ← hideal]
    abel
  rw [e_fin]
  refine (norm_add_le _ _).trans ?_
  rw [norm_unitary_mul hRu, norm_unitary_mul hRu, norm_unitary_mul hΦcu]
  linarith

end Circuit

/-! ### The data of a preparation with a flag register -/

section Fam

variable (KW Q B : ℕ) [NeZero Q] [NeZero B] (F : Type*) [Fintype F] [DecidableEq F]

/-- **The gates of a flagged interval preparation with a flag register**: the record word of a
record, the left end as decoded by the gates, the clean value of the flag register, the
uniform-offset gate, and the interval unitaries and phase gates read from the record word, unitary
for every word, with clean-input errors `ε_U` and `ε_Φ` at the record word of every record of a
nonempty interval. -/
structure PrepFamX where
  /-- The record word of a record. -/
  cw : RecT Q B → Fin KW → ZMod 2
  /-- The left end, as decoded by the gates. -/
  lF : (Fin KW → ZMod 2) → ℕ
  lF_cw : ∀ ρ, lF (cw ρ) = (ρ.1 : ℕ)
  /-- The clean value of the flag register. -/
  f₀ : F
  /-- The uniform-offset gate. -/
  had : Matrix (Fin Q × F) (Fin Q × F) ℂ
  had_mem : had ∈ unitaryGroup (Fin Q × F) ℂ
  had_ket : had * ket ((0 : Fin Q), f₀) =
    ((Real.sqrt Q : ℝ) : ℂ)⁻¹ • ∑ t : Fin Q, ket (t, f₀)
  /-- The interval unitaries, read from the record word. -/
  famU : (Fin KW → ZMod 2) → Matrix (Fin Q × F) (Fin Q × F) ℂ
  /-- The phase gates, read from the record word. -/
  famΦ : (Fin KW → ZMod 2) → Matrix (Fin Q × F) (Fin Q × F) ℂ
  famU_mem : ∀ w, famU w ∈ unitaryGroup (Fin Q × F) ℂ
  famΦ_mem : ∀ w, famΦ w ∈ unitaryGroup (Fin Q × F) ℂ
  /-- The clean-input error of the interval unitaries. -/
  εU : ℝ
  /-- The clean-input error of the phase gates. -/
  εΦ : ℝ
  εU_nonneg : 0 ≤ εU
  εΦ_nonneg : 0 ≤ εΦ
  famU_col : ∀ ρ : RecT Q B, 0 < (ρ.2.1 : ℕ) → ∀ hdQ : (ρ.2.1 : ℕ) ≤ Q,
    ‖famU (cw ρ) * ket ((0 : Fin Q), f₀) - uStateX Q ρ.2.1 f₀ hdQ‖ ≤ εU
  famΦ_col : ∀ ρ : RecT Q B, 0 < (ρ.2.1 : ℕ) →
    ‖famΦ (cw ρ) * ket ((0 : Fin Q), f₀) -
      binPhase B ((ρ.2.2 : ℕ) : ℤ) • ket ((0 : Fin Q), f₀)‖ ≤ εΦ

end Fam

section Prep

variable {T : Type*} {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {K₁ KW Q B : ℕ} [NeZero Q]
  [NeZero B] {F : Type*} [Fintype F] [DecidableEq F] {X : Type*} [Fintype X] [DecidableEq X]

/-- The first lookup's word at offset `t`: the label whose interval contains `t`, and its record
word. -/
def wordX₁ [Enum X] (P : PrepFamX KW Q B F) (code : Tg → Fin K₁ → ZMod 2) (r : Recs X)
    (lg : X → Tg) (t : Fin Q) : Fin (K₁ + KW) → ZMod 2 :=
  if h : ∑ x, r.len x = Q then
    Fin.append (code (lg (ivLabel Enum.equiv r.len h t)))
      (P.cw (recOfR Q B r (ivLabel Enum.equiv r.len h t)))
  else 0

/-- The second lookup's word at the label word `lb`. -/
def wordX₂ [Enum X] (P : PrepFamX KW Q B F) (dec : (Fin K₁ → ZMod 2) → X) (r : Recs X)
    (lb : Fin K₁ → ZMod 2) : Fin (K₁ + KW) → ZMod 2 :=
  Fin.append 0 (P.cw (recOfR Q B r (dec lb)))

/-- **The flagged preparation with a flag register.** -/
noncomputable def stdPrepS (P : PrepFamX KW Q B F) (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    WCirc T (K₁ + KW) (XReg Tg K₁ KW Q F) :=
  prepCircX P.had P.famU P.famΦ P.lF code t₁ t₂

omit [NeZero B] in
theorem stdPrepS_queries (P : PrepFamX KW Q B F) (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (stdPrepS P code t₁ t₂).queries = 2 :=
  prepCircX_queries _ _ _ _ _ _ _

omit [NeZero B] in
theorem stdPrepS_isUnitary (P : PrepFamX KW Q B F) (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (stdPrepS P code t₁ t₂).IsUnitary :=
  prepCircX_isUnitary P.had_mem P.famU_mem P.famΦ_mem _ _ _ _

omit [NeZero B] in
theorem stdPrepS_tagsIn (P : PrepFamX KW Q B F) (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (stdPrepS P code t₁ t₂).TagsIn fun t => t = t₁ ∨ t = t₂ :=
  prepCircX_tagsIn _ _ _ _ _ _ _

/-- **The flagged preparation with a flag register, from records**: with the words of valid
records `r` at the two lookups, the circuit maps the clean scratch to within `ε_U + ε_Φ` of
`∑_x e^{2πi k_x/B} √(d_x/Q) |lg x⟩` with every register clean. -/
theorem stdPrepS_cleanR [Enum X] (P : PrepFamX KW Q B F) (code : Tg → Fin K₁ → ZMod 2)
    (hinj : Function.Injective code) {tg₀ : Tg} (hc₀ : code tg₀ = 0) (t₁ t₂ : T) {r : Recs X}
    (hr : r.Valid Q B) {lg : X → Tg} (hlg : Function.Injective lg)
    {dec : (Fin K₁ → ZMod 2) → X} (hdec : ∀ x, dec (code (lg x)) = x)
    (G : T → XReg Tg K₁ KW Q F → Fin (K₁ + KW) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((tg₀, (0, (0, 0))), (t, P.f₀)) = wordX₁ P code r lg t)
    (h₂ : ∀ x, G t₂ ((tg₀, (code (lg x), (0, 0))), (0, P.f₀)) = wordX₂ P dec r (code (lg x))) :
    ‖(stdPrepS P code t₁ t₂).evalW G * ket (xClean P.f₀ tg₀) -
      ∑ x, recAmp Q B r x • ket (xClean P.f₀ (lg x))‖ ≤ P.εU + P.εΦ := by
  have hd := hr.1
  have hlen : ∀ x, ((recOfR Q B r x).2.1 : ℕ) = r.len x := by
    intro x
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (d_le_sum' _ hd x))
  have hph : ∀ x, ((recOfR Q B r x).2.2 : ℕ) = r.ph x := by
    intro x
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (hr.2 x)
  have h := prepCircX_approx (T := T) (lF := P.lF) Enum.equiv P.had_ket P.famU_mem P.famΦ_mem
    code hinj hc₀ t₁ t₂ hlg r.len hd (fun x => binPhase B ((r.ph x : ℕ) : ℤ))
    (fun x => P.cw (recOfR Q B r x)) ?_ P.εU_nonneg P.εΦ_nonneg ?_ ?_ G ?_ ?_
  · have e : ∀ x, (binPhase B ((r.ph x : ℕ) : ℤ) * ((Real.sqrt ((r.len x : ℝ) / Q) : ℝ) : ℂ)) =
        recAmp Q B r x := fun x => rfl
    simpa only [e, stdPrepS] using h
  · intro x
    rw [P.lF_cw]
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ivLeft_le _ _ hd _))
  · intro x hx
    have hc := P.famU_col (recOfR Q B r x) (by rw [hlen]; exact hx)
      (by rw [hlen]; exact d_le_sum' _ hd x)
    have hcongr : ∀ (d d' : ℕ), d = d' → ∀ (h1 : d ≤ Q) (h2 : d' ≤ Q),
        uStateX Q d P.f₀ h1 = uStateX Q d' P.f₀ h2 := by
      intro d d' h; subst h; intros; rfl
    rwa [hcongr _ _ (hlen x) _ (d_le_sum' _ hd x)] at hc
  · intro x hx
    have hc := P.famΦ_col (recOfR Q B r x) (by rw [hlen]; exact hx)
    rwa [hph x] at hc
  · intro t
    rw [h₁, wordX₁, dite_eq_left hd]
  · intro x
    rw [h₂, wordX₂, hdec]

end Prep

end PrepX

end Refined

end LinearQuerySynthesis
