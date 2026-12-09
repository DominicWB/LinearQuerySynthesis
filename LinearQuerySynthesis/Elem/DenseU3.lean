/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DenseU2

/-!
# The interval unitary of Corollary D.2 in elementary gates, part 3: the reflections and `U†`

* `n0Prog`, **`n0Prog_spec`**: the bit `[V + f ≠ 0]` of the offset `V` and the flag `f`.
* **`nG_impl`**: the negated reflection `-R₀` about the clean offset and flag, exactly (a phase
  oracle).
* **`r1G_impl`**: `R₁ = Z` on the flag, exactly; **`xfG_impl`**: the flag flip, exactly.
* **`uG_impl`**: `ctrl U = X_f · A (-R₀) A† R₁ A`, within `6bη`;
  **`udG_impl`**: the gate `ctrl U†` of `prepG`, within `6bη`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The reflection program -/

section N0Prog

/-- **The reflection program** on the `q` offset bits (variables `0, …, q - 1`) and the flag
(variable `q`): variable `q + 1` is the offset `V`, `q + 2` is `[V + f ≠ 0]`. -/
def n0Prog (q : ℕ) : List WExp :=
  [binExp q 0, .add (.cst 1) (.sar (.sub (.add (.var (q + 1)) (.var q)) (.cst 1)) (q + 1))]

theorem n0Prog_ok (q : ℕ) : LetsOK (n0Prog q) (q + 1) := by
  refine letsOK_cons (binExp_varsLt (by omega)) (letsOK_cons ?_ (letsOK_nil _))
  simp only [WExp.VarsLt, true_and, and_true]
  omega

theorem letsSize_n0Prog (q : ℕ) : letsSize (n0Prog q) = 3 * q + 7 := by
  simp only [letsSize, n0Prog, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    WExp.size, binExp_size]
  ring

theorem inRange_n0_iff (q : ℕ) {x : ℤ} :
    InRange (q + 4) x ↔ -(8 * 2 ^ q) ≤ x ∧ x < 8 * 2 ^ q := by
  have : (2 : ℤ) ^ (q + 4 - 1) = 8 * 2 ^ q := by
    rw [show q + 4 - 1 = q + 3 by omega, pow_add]; ring
  rw [InRange, this]

/-- **The reflection program is in range and computes `[V + f ≠ 0]`.** -/
theorem n0Prog_spec {q V : ℕ} (hV : V < 2 ^ q) {v : ℕ → ℤ} (h01 : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (hVb : ∀ j : Fin q, v (0 + j) = ((natBits q V j).val : ℤ)) :
    LetsIn (q + 4) (n0Prog q) v (q + 1) ∧
      letsEval (n0Prog q) v (q + 1) (q + 1 + 1) = if V = 0 ∧ v q = 0 then 0 else 1 := by
  set F := letsEval (n0Prog q) v (q + 1) with hF
  have hok := n0Prog_ok q
  have hlen : (n0Prog q).length = 2 := rfl
  have hlt : ∀ u < q + 1, F u = v u := fun u hu => letsEval_lt _ _ _ hu
  have hfix : ∀ j (hj : j < 2), F (q + 1 + j) = ((n0Prog q)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => letsEval_fix _ _ _ hok j _
  have hp : (0 : ℤ) < 2 ^ q := by positivity
  have hVz : (V : ℤ) < 2 ^ q := by exact_mod_cast hV
  have hf := h01 q
  have e0 : F (q + 1) = V := by
    have h := hfix 0 (by omega)
    simp only [add_zero] at h
    rw [h]
    exact binExp_eval hV fun j => by rw [hlt (0 + j) (by have := j.2; omega)]; exact hVb j
  have hfq : F q = v q := hlt q (by omega)
  have h2 : (2 : ℤ) ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
  have hdc : ((V : ℤ) + v q - 1) / 2 ^ (q + 1) = if V = 0 ∧ v q = 0 then -1 else 0 := by
    split_ifs with h
    · rw [h.1, h.2]; simp only [Nat.cast_zero, zero_add, zero_sub]
      exact ediv_pow_neg_one (by rw [h2]; omega) (by omega)
    · refine Int.ediv_eq_zero_of_lt ?_ (by rw [h2]; omega)
      by_contra hc
      apply h
      constructor <;> omega
  have a0 : ((n0Prog q)[0]'(by rw [hlen]; omega)).AllIn (q + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : 0 + q ≤ q + 1)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hV h01 hVb)
  refine ⟨LetsIn_of_fix _ _ _ _ hok fun j hj => ?_, ?_⟩
  · rw [← hF]
    rw [hlen] at hj
    interval_cases j
    · exact a0
    · simp only [n0Prog, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
        inRange_n0_iff, e0, hfq, hdc]
      split_ifs <;> omega
  · rw [hfix 1 (by omega)]
    show 1 + (F (q + 1) + F q - 1) / 2 ^ (q + 1) = _
    rw [e0, hfq, hdc]
    split_ifs <;> simp

end N0Prog

/-! ### The reflections and the flag flip of Corollary D.2 -/

section RGates

variable (D e : ℕ) [NeZero D]

open _root_.LinearQuerySynthesis.Dense

/-- The width of the reflection program. -/
abbrev nWd : ℕ := q D e + 4

/-- The number of work wires of the reflection. -/
def nG : ℕ := 2 + 6 * nWd D e ^ 2 * (3 * q D e + 7)

/-- The ancillas of the reflection: padding, work, the phase target. -/
abbrev N0A := (Fin (q D e + 1) × Fin (nWd D e - 1)) ⊕ (Fin (nG D e) ⊕ Unit)

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The bits read: the offset, then the flag. -/
def n0InF (i : Fin (q D e + 1)) : DgW D e ⊕ P :=
  if h : (i : ℕ) < q D e then Sum.inl (Sum.inr (Sum.inl ⟨i, h⟩)) else Sum.inl (Sum.inr (Sum.inr 0))

omit [DecidableEq P] [Fintype P] [NeZero D] in
theorem n0InF_inj : Function.Injective (n0InF D e (P := P)) := by
  intro i i' h
  have := i.2
  have := i'.2
  unfold n0InF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The bits read by the reflection. -/
def n0In : Fin (q D e + 1) ↪ DgW D e ⊕ P := ⟨n0InF D e, n0InF_inj D e⟩

variable (pa : N0A D e ↪ P)

/-- **The negated reflection `-R₀` in elementary gates.** -/
def nC : ECirc (DgW D e ⊕ P) :=
  wordPhaseC (nWd D e) (n0In D e) (fun p => Sum.inr (pa (Sum.inl p)))
    (fun g => Sum.inr (pa (Sum.inr (Sum.inl g)))) (Sum.inr (pa (Sum.inr (Sum.inr ()))))
    (Sum.inr (pa (Sum.inr (Sum.inr ())))) (n0Prog (q D e)) (q D e + 1 + 1, 0)

variable {D e}

omit [DecidableEq P] in
theorem n0_bits (y : RegG D e) (u : ℕ) (hu : u < q D e + 1) :
    bitsZ (fun i => (dgEnc D e P).enc y (n0In D e i)) u =
      if h : u < q D e then ((natBits (q D e) y.2.1.val ⟨u, h⟩).val : ℤ)
      else ((bz y.2.2).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  show (((dgEnc D e P).enc y (n0InF D e ⟨u, hu⟩)).val : ℤ) = _
  unfold n0InF
  by_cases h : u < q D e
  · simp only [h, dite_true]; rfl
  · simp only [h, dite_false]
    rw [dg_flag_bz]

omit [NeZero D] in
theorem bz_val_eq_zero (f : Bool) : ((bz f).val : ℤ) = 0 ↔ f = false := by
  cases f <;> decide

/-- **The negated reflection about the clean offset and flag, exactly.** -/
theorem nG_impl : Impl (dgEnc D e P) (ECirc.eval (nC D e pa)) (GN D e) 0 := by
  have hinj : Function.Injective (Sum.elim (n0In D e (P := P))
      (Sum.elim (fun p => (Sum.inr (pa (Sum.inl p)) : DgW D e ⊕ P))
        (fun g => Sum.inr (pa (Sum.inr (Sum.inl g)))))) := by
    rintro (i | i | i) (i' | i' | i') h
    · rw [(n0In D e).injective h]
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, n0In, Function.Embedding.coeFn_mk,
      n0InF] at h
    all_goals first | split_ifs at h | (simp at h; done) |
      (simp at h; rw [h])
  have ha : ∀ x, Sum.elim (n0In D e (P := P))
      (Sum.elim (fun p => (Sum.inr (pa (Sum.inl p)) : DgW D e ⊕ P))
        (fun g => Sum.inr (pa (Sum.inr (Sum.inl g))))) x ≠ Sum.inr (pa (Sum.inr (Sum.inr ()))) := by
    rintro (i | i | i) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, n0In, Function.Embedding.coeFn_mk, n0InF] at h
    · split_ifs at h
    all_goals simp at h
  have hG : 2 + 6 * nWd D e ^ 2 * letsSize (n0Prog (q D e)) ≤ nG D e := by
    rw [letsSize_n0Prog]; rfl
  have hGN : GN D e = diagonal fun y : RegG D e =>
      sgn (if y.2 = ((0 : Fin (Qn D e)), false) then 0 else 1) := rfl
  rw [hGN]
  refine Impl.of_wordPhase ((0, (0, (0, 0))), (0, false)) (by unfold nWd; omega) hinj ha
    (n0Prog_ok _) hG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) _ (fun y => ?_)
  set b := fun i => (dgEnc D e P).enc y (n0In D e i) with hb
  obtain ⟨hLets, h1⟩ := n0Prog_spec y.2.1.2 (bitsZ_bounds b)
    (fun j => by rw [zero_add, n0_bits y j (by have := j.2; omega), dite_eq_left j.2])
  refine ⟨hLets, fun _ => ?_⟩
  dsimp only
  refine ⟨by simp [n0Prog], by unfold nWd; omega, ?_, ?_⟩
  · rw [h1]; split_ifs <;> norm_num
  · rw [h1]
    have hf : bitsZ b (q D e) = ((bz y.2.2).val : ℤ) := by
      rw [n0_bits y _ (by omega), dite_eq_right (by omega)]
    rw [hf]
    have hy0 : y.2 = ((0 : Fin (Qn D e)), false) ↔ y.2.1.val = 0 ∧ y.2.2 = false := by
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
theorem r1G_impl : Impl (dgEnc D e P) (zW (flagW D e (P := P) 0)).eval (GR₁ D e) 0 := by
  have h := Impl.of_diag (E := dgEnc D e P) (M := (zW (flagW D e (P := P) 0)).eval)
    (d := fun x => sgn (x (flagW D e (P := P) 0))) (ε := 0)
    (by rw [eval_zW, sub_self, norm_zero])
  have e1 : (fun y : RegG D e => sgn ((dgEnc D e P).enc y (flagW D e (P := P) 0))) =
      fun y => sgn (bz y.2.2) := by
    funext y; rw [flagW_zero, dg_flag_bz]
  rw [e1] at h
  exact h

/-- **The flag flip, exactly.** -/
theorem xfG_impl : Impl (dgEnc D e P) (xW (flagW D e (P := P) 0)).eval (permMat (flipY D e)) 0 := by
  rw [eval_xW]
  refine Impl.of_perm fun y => ?_
  rw [xPerm_apply]
  funext w
  by_cases hw : w = flagW D e (P := P) 0
  · subst hw
    rw [Function.update_self, flagW_zero, dg_flag_bz, dg_flag_bz]
    show bz y.2.2 + 1 = bz (!y.2.2)
    cases y.2.2 <;> decide
  · rw [Function.update_of_ne hw]
    exact dg_flag_rest (y := y) (y' := flipY D e y) rfl rfl w fun j h =>
      hw (by rw [h, flagW_zero, Fin.fin_one_eq_zero j])

end RGates

/-! ### The interval unitary and its adjoint -/

section UGate

variable {D e : ℕ} [NeZero D]

open _root_.LinearQuerySynthesis.Dense

variable {P : Type*} [Fintype P] [DecidableEq P]

omit [NeZero D] in
theorem GN_mem : GN D e ∈ unitaryGroup _ ℂ :=
  diagonal_mem_unitaryGroup_of fun y => by
    split_ifs <;> simp [sgn]

omit [NeZero D] in
theorem GR₁_mem : GR₁ D e ∈ unitaryGroup _ ℂ :=
  diagonal_mem_unitaryGroup_of fun y => by
    unfold sgn; split_ifs <;> simp

variable (pD : DgA D e ↪ P) (pX : XorA D e ↪ P) (pN : N0A D e ↪ P)

/-- **The interval unitary `U` in elementary gates**: `A`, `R₁`, `A†`, `-R₀`, `A`, the flag
flip. -/
noncomputable def uC (wd : ℝ → List OG) : ECirc (DgW D e ⊕ P) :=
  aC pD pX wd ++ zW (flagW D e (P := P) 0) ++ (aC pD pX wd).adj ++ nC D e pN ++ aC pD pX wd ++
    xW (flagW D e (P := P) 0)

/-- **`U` controlled by the record**, within `6bη` (three attenuated preparations). -/
theorem uG_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (dgEnc D e P) (uC pD pX pN wd).eval (ctrl fun c : DCtl D e => recU D e c.2.2.1)
      (6 * η * bF e) := by
  have hA := aG_impl pD pX hwd
  have hAd := Impl.adj_circ hA GA_mem
  have hAm := norm_le_one_of_mem_unitaryGroup (GA_mem (D := D) (e := e))
  have hm1 : GR₁ D e * GA D e ∈ unitaryGroup _ ℂ := Submonoid.mul_mem _ GR₁_mem GA_mem
  have hAs : (GA D e)ᴴ ∈ unitaryGroup _ ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem GA_mem
  have hm2 : (GA D e)ᴴ * (GR₁ D e * GA D e) ∈ unitaryGroup _ ℂ := Submonoid.mul_mem _ hAs hm1
  have hm3 : GN D e * ((GA D e)ᴴ * (GR₁ D e * GA D e)) ∈ unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ GN_mem hm2
  have hm4 : GA D e * (GN D e * ((GA D e)ᴴ * (GR₁ D e * GA D e))) ∈ unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ GA_mem hm3
  have h1 := Impl.append hA (r1G_impl (D := D) (e := e) (P := P)) hAm
  have h2 := Impl.append h1 hAd (norm_le_one_of_mem_unitaryGroup hm1)
  have h3 := Impl.append h2 (nG_impl pN) (norm_le_one_of_mem_unitaryGroup hm2)
  have h4 := Impl.append h3 hA (norm_le_one_of_mem_unitaryGroup hm3)
  have h5 := Impl.append h4 (xfG_impl (D := D) (e := e) (P := P))
    (norm_le_one_of_mem_unitaryGroup hm4)
  have hU : ctrl (fun c : DCtl D e => recU D e c.2.2.1) =
      permMat (flipY D e) * (GA D e * (GN D e * ((GA D e)ᴴ * (GR₁ D e * GA D e)))) := by
    rw [ctrl_recU_eq]
    simp only [Matrix.mul_assoc]
  unfold uC
  rw [hU]
  exact h5.mono (le_of_eq (by ring))

/-- **The gate `ctrl U†` of `prepG` in elementary gates**, within `6bη`. -/
theorem udG_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (dgEnc D e P) (uC pD pX pN wd).adj.eval (ctrl fun c : DCtl D e => (recU D e c.2.2.1)ᴴ)
      (6 * η * bF e) := by
  rw [← ctrl_conjTranspose]
  exact Impl.adj_circ (uG_impl pD pX pN hwd) (ctrl_mem_unitaryGroup fun _ => gateU_mem _ _ _ _)

end UGate

end Elem

end LinearQuerySynthesis
