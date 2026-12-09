/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.PrU2

/-!
# Gate-level interval preparations in elementary gates: the reflections and `U†`

For general parameters, as in `Elem/DenseU3.lean` (the reflection program `n0Prog` is reused).

* **`pN_impl`**: the negated reflection `-R₀` about the clean offset and flag, exactly.
* **`pR1_impl`**: `R₁ = Z` on the flag; **`pXf_impl`**: the flag flip; both exactly.
* **`pUG_impl`**: `ctrl U = X_f · A (-R₀) A† R₁ A` for the stored-angle `U = recUF`, within
  `6bη`; **`pUd_impl`**: `ctrl U†`, within `6bη`.
* **`pUdE_impl`**: `ctrl famE†` (the exact-angle family of `prepFamE`) by the same circuit,
  within `6bη + (3/2)(π + 1/8) 2^{-b}` (`famE_near`, `Impl.of_near`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section RGates

variable (pp : PPar)

/-- The width of the reflection program. -/
abbrev pNWd : ℕ := pp.q + 4

/-- The number of work wires of the reflection. -/
def pNG : ℕ := 2 + 6 * pNWd pp ^ 2 * (3 * pp.q + 7)

/-- The ancillas of the reflection: padding, work, the phase target. -/
abbrev PN0A := (Fin (pp.q + 1) × Fin (pNWd pp - 1)) ⊕ (Fin (pNG pp) ⊕ Unit)

variable (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P]

/-- The bits read: the offset, then the flag. -/
def pN0InF (i : Fin (pp.q + 1)) : PW WT pp ⊕ P :=
  if h : (i : ℕ) < pp.q then Sum.inl (Sum.inr (Sum.inl ⟨i, h⟩))
  else Sum.inl (Sum.inr (Sum.inr 0))

omit [DecidableEq P] [Fintype P] [Fintype WT] [DecidableEq WT] in
theorem pN0InF_inj : Function.Injective (pN0InF pp WT (P := P)) := by
  intro i i' h
  have := i.2
  have := i'.2
  unfold pN0InF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The bits read by the reflection. -/
def pN0In : Fin (pp.q + 1) ↪ PW WT pp ⊕ P := ⟨pN0InF pp WT, pN0InF_inj pp WT⟩

variable (pa : PN0A pp ↪ P)

/-- **The negated reflection `-R₀` in elementary gates.** -/
def pNC : ECirc (PW WT pp ⊕ P) :=
  wordPhaseC (pNWd pp) (pN0In pp WT) (fun p => Sum.inr (pa (Sum.inl p)))
    (fun g => Sum.inr (pa (Sum.inr (Sum.inl g)))) (Sum.inr (pa (Sum.inr (Sum.inr ()))))
    (Sum.inr (pa (Sum.inr (Sum.inr ())))) (n0Prog pp.q) (pp.q + 1 + 1, 0)

variable {pp WT}

variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

omit [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
theorem pN0_bits (y : PRg Tg pp) (u : ℕ) (hu : u < pp.q + 1) :
    bitsZ (fun i => (pEnc NT pp P).enc y (pN0In pp WT i)) u =
      if h : u < pp.q then ((natBits pp.q y.2.1.val ⟨u, h⟩).val : ℤ)
      else ((bz y.2.2).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  show (((pEnc NT pp P).enc y (pN0InF pp WT ⟨u, hu⟩)).val : ℤ) = _
  unfold pN0InF
  by_cases h : u < pp.q
  · simp only [h, dite_true]; rfl
  · simp only [h, dite_false]
    rw [pg_flag_bz]

/-- **The negated reflection about the clean offset and flag, exactly.** -/
theorem pN_impl [Nonempty Tg] : Impl (pEnc NT pp P) (ECirc.eval (pNC pp WT pa)) (pGN Tg pp) 0 := by
  have hinj : Function.Injective (Sum.elim (pN0In pp WT (P := P))
      (Sum.elim (fun p => (Sum.inr (pa (Sum.inl p)) : PW WT pp ⊕ P))
        (fun g => Sum.inr (pa (Sum.inr (Sum.inl g)))))) := by
    rintro (i | i | i) (i' | i' | i') h
    · rw [(pN0In pp WT).injective h]
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, pN0In, Function.Embedding.coeFn_mk,
      pN0InF] at h
    all_goals first | split_ifs at h | (simp at h; done) |
      (simp at h; rw [h])
  have ha : ∀ x, Sum.elim (pN0In pp WT (P := P))
      (Sum.elim (fun p => (Sum.inr (pa (Sum.inl p)) : PW WT pp ⊕ P))
        (fun g => Sum.inr (pa (Sum.inr (Sum.inl g))))) x ≠
        Sum.inr (pa (Sum.inr (Sum.inr ()))) := by
    rintro (i | i | i) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, pN0In, Function.Embedding.coeFn_mk, pN0InF] at h
    · split_ifs at h
    all_goals simp at h
  have hG : 2 + 6 * pNWd pp ^ 2 * letsSize (n0Prog pp.q) ≤ pNG pp := by
    rw [letsSize_n0Prog]; rfl
  have hGN : pGN Tg pp = diagonal fun y : PRg Tg pp =>
      sgn (if y.2 = ((0 : Fin pp.Qn), false) then 0 else 1) := rfl
  rw [hGN]
  refine Impl.of_wordPhase ((Classical.arbitrary Tg, (0, (0, 0))), (0, false))
    (by unfold pNWd; omega) hinj ha (n0Prog_ok _) hG (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) _ (fun y => ?_)
  set b := fun i => (pEnc NT pp P).enc y (pN0In pp WT i) with hb
  obtain ⟨hLets, h1⟩ := n0Prog_spec y.2.1.2 (bitsZ_bounds b)
    (fun j => by rw [zero_add, pN0_bits y j (by have := j.2; omega), dite_eq_left j.2])
  refine ⟨hLets, fun _ => ?_⟩
  dsimp only
  refine ⟨by simp [n0Prog], by unfold pNWd; omega, ?_, ?_⟩
  · rw [h1]; split_ifs <;> norm_num
  · rw [h1]
    have hf : bitsZ b pp.q = ((bz y.2.2).val : ℤ) := by
      rw [pN0_bits y _ (by omega), dite_eq_right (by omega)]
    rw [hf]
    have hy0 : y.2 = ((0 : Fin pp.Qn), false) ↔ y.2.1.val = 0 ∧ y.2.2 = false := by
      constructor
      · intro h; rw [h]; simp
      · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1) h2
    by_cases h : y.2.1.val = 0 ∧ y.2.2 = false
    · have h' : (y.2.1 : ℕ) = 0 ∧ ((bz y.2.2).val : ℤ) = 0 := ⟨h.1, (bz_val_eq_zero _).2 h.2⟩
      rw [ite_eq_left h', ite_eq_left (hy0.2 h)]; rfl
    · have h' : ¬ ((y.2.1 : ℕ) = 0 ∧ ((bz y.2.2).val : ℤ) = 0) := fun h' =>
        h ⟨h'.1, (bz_val_eq_zero _).1 h'.2⟩
      rw [ite_eq_right h', ite_eq_right (fun h'' => h (hy0.1 h''))]; rfl

/-- **`R₁ = Z` on the flag, exactly.** -/
theorem pR1_impl : Impl (pEnc NT pp P) (zW (pFlagW WT pp (P := P) 0)).eval (pGR₁ Tg pp) 0 := by
  have h := Impl.of_diag (E := pEnc NT pp P) (M := (zW (pFlagW WT pp (P := P) 0)).eval)
    (d := fun x => sgn (x (pFlagW WT pp (P := P) 0))) (ε := 0)
    (by rw [eval_zW, sub_self, norm_zero])
  have e1 : (fun y : PRg Tg pp => sgn ((pEnc NT pp P).enc y (pFlagW WT pp (P := P) 0))) =
      fun y => sgn (bz y.2.2) := by
    funext y; rw [pFlagW_zero, pg_flag_bz]
  rw [e1] at h
  exact h

/-- **The flag flip, exactly.** -/
theorem pXf_impl :
    Impl (pEnc NT pp P) (xW (pFlagW WT pp (P := P) 0)).eval (permMat (pFlipY Tg pp)) 0 := by
  rw [eval_xW]
  refine Impl.of_perm fun y => ?_
  rw [xPerm_apply]
  funext w
  by_cases hw : w = pFlagW WT pp (P := P) 0
  · subst hw
    rw [Function.update_self, pFlagW_zero, pg_flag_bz, pg_flag_bz]
    show bz y.2.2 + 1 = bz (!y.2.2)
    cases y.2.2 <;> decide
  · rw [Function.update_of_ne hw]
    exact pg_flag_rest (y := y) (y' := pFlipY Tg pp y) rfl rfl w fun j h =>
      hw (by rw [h, pFlagW_zero, Fin.fin_one_eq_zero j])

end RGates

/-! ### The interval unitary and its adjoint -/

section UGate

variable {pp : PPar} {WT : Type*} [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P] {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

theorem pGN_mem : pGN Tg pp ∈ unitaryGroup _ ℂ :=
  diagonal_mem_unitaryGroup_of fun y => by
    split_ifs <;> simp [sgn]

theorem pGR₁_mem : pGR₁ Tg pp ∈ unitaryGroup _ ℂ :=
  diagonal_mem_unitaryGroup_of fun y => by
    unfold sgn; split_ifs <;> simp

variable (pD : PDgA pp ↪ P) (pX : PXorA pp ↪ P) (pN : PN0A pp ↪ P)

variable (pp WT) in
/-- **The interval unitary `U` in elementary gates**: `A`, `R₁`, `A†`, `-R₀`, `A`, the flag
flip. -/
noncomputable def pUC (wd : ℝ → List OG) : ECirc (PW WT pp ⊕ P) :=
  pAC pp WT pD pX wd ++ zW (pFlagW WT pp (P := P) 0) ++ (pAC pp WT pD pX wd).adj ++
    pNC pp WT pN ++ pAC pp WT pD pX wd ++ xW (pFlagW WT pp (P := P) 0)

/-- **`U` controlled by the record**, within `6bη` (three attenuated preparations). -/
theorem pUG_impl [Nonempty Tg] (hp : pp.OK) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (pEnc NT pp P) (pUC pp WT pD pX pN wd).eval (ctrl fun c : PCt Tg pp => pU pp c.2.2.1)
      (6 * η * pp.b) := by
  have hA := pA_impl (NT := NT) pD pX hp hwd
  have hAd := Impl.adj_circ hA pGA_mem
  have hAm := norm_le_one_of_mem_unitaryGroup (pGA_mem (Tg := Tg) (pp := pp))
  have hm1 : pGR₁ Tg pp * pGA Tg pp ∈ unitaryGroup _ ℂ := Submonoid.mul_mem _ pGR₁_mem pGA_mem
  have hAs : (pGA Tg pp)ᴴ ∈ unitaryGroup _ ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem pGA_mem
  have hm2 : (pGA Tg pp)ᴴ * (pGR₁ Tg pp * pGA Tg pp) ∈ unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ hAs hm1
  have hm3 : pGN Tg pp * ((pGA Tg pp)ᴴ * (pGR₁ Tg pp * pGA Tg pp)) ∈ unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ pGN_mem hm2
  have hm4 : pGA Tg pp * (pGN Tg pp * ((pGA Tg pp)ᴴ * (pGR₁ Tg pp * pGA Tg pp))) ∈
      unitaryGroup _ ℂ := Submonoid.mul_mem _ pGA_mem hm3
  have h1 := Impl.append hA (pR1_impl (NT := NT) (pp := pp) (P := P)) hAm
  have h2 := Impl.append h1 hAd (norm_le_one_of_mem_unitaryGroup hm1)
  have h3 := Impl.append h2 (pN_impl (NT := NT) pN) (norm_le_one_of_mem_unitaryGroup hm2)
  have h4 := Impl.append h3 hA (norm_le_one_of_mem_unitaryGroup hm3)
  have h5 := Impl.append h4 (pXf_impl (NT := NT) (pp := pp) (P := P))
    (norm_le_one_of_mem_unitaryGroup hm4)
  have hU : ctrl (fun c : PCt Tg pp => pU pp c.2.2.1) =
      permMat (pFlipY Tg pp) *
        (pGA Tg pp * (pGN Tg pp * ((pGA Tg pp)ᴴ * (pGR₁ Tg pp * pGA Tg pp)))) := by
    rw [pCtrl_recU_eq]
    simp only [Matrix.mul_assoc]
  unfold pUC
  rw [hU]
  exact h5.mono (le_of_eq (by ring))

/-- **The gate `ctrl U†` for the stored-angle `U`**, within `6bη`. -/
theorem pUd_impl [Nonempty Tg] (hp : pp.OK) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (pEnc NT pp P) (pUC pp WT pD pX pN wd).adj.eval
      (ctrl fun c : PCt Tg pp => (pU pp c.2.2.1)ᴴ) (6 * η * pp.b) := by
  rw [← ctrl_conjTranspose]
  exact Impl.adj_circ (pUG_impl pD pX pN hp hwd) (ctrl_mem_unitaryGroup fun _ => gateU_mem _ _ _ _)

omit [Fintype WT] [DecidableEq WT] [Fintype P] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
/-- **A gate near an implemented gate is implemented**, the errors adding. -/
theorem Impl.of_gate_near {V Y : Type*} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
    {E : Enc Y V} {M : Matrix (St V) (St V) ℂ} {G G' : Matrix Y Y ℂ} {ε δ : ℝ}
    (h : Impl E M G ε) (hG : ‖G' - G‖ ≤ δ) : Impl E M G' (ε + δ) := by
  unfold Impl at h ⊢
  have e : M * E.emb - E.emb * G' = (M * E.emb - E.emb * G) - E.emb * (G' - G) := by
    rw [Matrix.mul_sub]; abel
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add h ?_)
  rw [Enc.norm_emb_mul]; exact hG

/-- The distance of the controlled adjoints is at most the largest distance of the blocks. -/
theorem ctrl_famE_near (pp : PPar) (Tg : Type*) [Fintype Tg] [DecidableEq Tg] :
    ‖ctrl (fun c : PCt Tg pp => (famE pp.q pp.K₂ pp.Kh pp.b pp.Bn c.2.2.1)ᴴ) -
      ctrl (fun c : PCt Tg pp => (pU pp c.2.2.1)ᴴ)‖ ≤
      3 / 2 * ((Real.pi + 1 / 8) / 2 ^ pp.b) := by
  have e : ctrl (fun c : PCt Tg pp => (famE pp.q pp.K₂ pp.Kh pp.b pp.Bn c.2.2.1)ᴴ) -
      ctrl (fun c : PCt Tg pp => (pU pp c.2.2.1)ᴴ) =
      ctrl (fun c : PCt Tg pp => (famE pp.q pp.K₂ pp.Kh pp.b pp.Bn c.2.2.1 - pU pp c.2.2.1)ᴴ) := by
    ext ⟨c, s⟩ ⟨c', s'⟩
    simp only [Matrix.sub_apply, ctrl_apply, conjTranspose_sub]
    split_ifs <;> simp
  rw [e]
  refine norm_ctrl_le (by positivity) fun c => ?_
  rw [norm_conjTranspose']
  exact famE_near pp.q pp.K₂ pp.Kh pp.b pp.Bn c.2.2.1

/-- **`ctrl famE†` by the circuit of `ctrl U†`**: within `6bη + (3/2)(π + 1/8) 2^{-b}`. -/
theorem pUdE_impl [Nonempty Tg] (hp : pp.OK) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (pEnc NT pp P) (pUC pp WT pD pX pN wd).adj.eval
      (ctrl fun c : PCt Tg pp => (famE pp.q pp.K₂ pp.Kh pp.b pp.Bn c.2.2.1)ᴴ)
      (6 * η * pp.b + 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ pp.b)) :=
  Impl.of_gate_near (pUd_impl pD pX pN hp hwd) (ctrl_famE_near pp Tg)

end UGate

end Elem

end LinearQuerySynthesis
