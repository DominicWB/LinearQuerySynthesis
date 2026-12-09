/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DenseU3

/-!
# Corollary D.2 in elementary gates: assembly

The seven gates of `Dense.prepG` in elementary gates (`hadG_impl`, `lensL_enc`, `subG_impl`,
`udG_impl`, `phG_impl`, `lensP_enc`, `decG_impl`), on the register in binary with one pool of
clean wires, give an elementary word circuit `dOps` implementing `prepG` (**`dOps_wimpl`**, within
`6(e+6)η + 2(e+4)η` for rotation words within `η`). Compiled with one Boolean query per lookup
(`ecompile`, the tag on one address wire): `circE`, **`circE_impl`**.

* `prepG_evalW_err`: the word circuit `prepG` itself is within `(9/10)·2^{-e}` of the target
  (from `prepG_err910`).
* **`circE_err`**: for rotation words within `η` with `(8e + 44)η ≤ 2^{-e}/10`, the elementary
  circuit with the Boolean oracle `wordFn (gD y)` maps the clean wires with label `0` to within
  `2^{-e}` of `∑_x v_x |clean, x⟩`, for every unit vector `v` and every Gaussian-rational `y` within
  `2^{-e}/10` of it; two queries (`looks_circE`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

open _root_.LinearQuerySynthesis.Dense Exec

variable (D e : ℕ) [NeZero D]

/-! ### The pool and the elementary word circuit -/

/-- **The pool of clean wires**: the ancillas of every gate. -/
abbrev PoolD := DecA D ⊕ (SubA D e ⊕ (PhA D e ⊕ (DgA D e ⊕ (XorA D e ⊕ N0A D e))))

instance instDecidableEqPoolD : DecidableEq (PoolD D e) := inferInstance

instance instFintypePoolD : Fintype (PoolD D e) := inferInstance

/-- The wires of the elementary word circuit of Corollary D.2. -/
abbrev WD := DgW D e ⊕ PoolD D e

instance instDecidableEqWD : DecidableEq (WD D e) := instDecidableEqSum

instance instFintypeWD : Fintype (WD D e) := instFintypeSum _ _

def pDec : DecA D ↪ PoolD D e := ⟨Sum.inl, Sum.inl_injective⟩
def pSub : SubA D e ↪ PoolD D e := ⟨fun a => Sum.inr (Sum.inl a), fun a b h => by simpa using h⟩
def pPh : PhA D e ↪ PoolD D e :=
  ⟨fun a => Sum.inr (Sum.inr (Sum.inl a)), fun a b h => by simpa using h⟩
def pDg : DgA D e ↪ PoolD D e :=
  ⟨fun a => Sum.inr (Sum.inr (Sum.inr (Sum.inl a))), fun a b h => by simpa using h⟩
def pXor : XorA D e ↪ PoolD D e :=
  ⟨fun a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))), fun a b h => by simpa using h⟩
def pN0 : N0A D e ↪ PoolD D e :=
  ⟨fun a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))), fun a b h => by simpa using h⟩

/-- The width of the lookups. -/
abbrev KD : ℕ := K₁ D + (K₂ D e + Kx D e)

/-- **The elementary word circuit of Corollary D.2**, with rotation words `wd`: the Hadamards,
the first lookup, the subtraction, `U†`, the phase, the second lookup, the exchange. -/
noncomputable def dOps (wd : ℝ → List OG) : List (EOp Bool (KD D e) (WD D e)) :=
  EOps.ofCirc ((onWs (fun _ : Fin (q D e) => [OG.H])).map (offW D e)) ++
  ([EOp.look false (tgtL D e)] ++
  (EOps.ofCirc (subC D e (pSub D e)) ++
  (EOps.ofCirc (uC (pDg D e) (pXor D e) (pN0 D e) wd).adj ++
  (EOps.ofCirc (phC D e (pPh D e) wd) ++
  ([EOp.look true (tgtP D e)] ++
  EOps.ofCirc (decC D e (pDec D e)))))))

variable {D e}

/-- **The elementary word circuit implements `prepG`**, within `6(e+6)η + 2(e+4)η`. -/
theorem dOps_wimpl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    WImpl (dgEnc D e (PoolD D e)) (dOps D e wd) (prepG D e)
      (0 + (0 + (0 + (6 * η * bF e + (2 * η * bP e + (0 + 0)))))) :=
  .seq (.gate hadG_impl) (.seq (.look lensL_enc) (.seq (.gate (subG_impl (pSub D e)))
    (.seq (.gate (udG_impl (pDg D e) (pXor D e) (pN0 D e) hwd)) (.seq (.gate (phG_impl (pPh D e) hwd))
      (.seq (.look lensP_enc) (.gate (decG_impl (pDec D e))))))))

theorem prepG_isUnitary : (prepG D e).IsUnitary :=
  prepCircG_isUnitary _ (kronecker_mem_unitary (hadAt_mem _ _) (Submonoid.one_mem _))
    (fun _ => gateU_mem _ _ _ _) _ _ _ _ _

/-! ### The compiled circuit -/

/-- The address computation: the tag on one address wire. -/
def convD (t : Bool) : RCirc (CW (WD D e) (KD D e) Unit) :=
  if t then [RG.X (auxW (KD D e) ())] else []

/-- The address: the tag bit. -/
def αD (t : Bool) (_x : St (WD D e)) : St Unit := fun _ => if t then 1 else 0

omit [NeZero D] in
theorem convD_spec (t : Bool) : ConvSpec (convD (D := D) (e := e) t) (αD t) := by
  intro w x
  cases t
  · show RCirc.perm [] _ = _
    rw [RCirc.perm_nil]
    rfl
  · show RCirc.perm [RG.X (auxW (KD D e) ())] _ = _
    rw [RCirc.perm_cons, RCirc.perm_nil, one_mul, RG.perm_X]
    funext v
    rcases v with v | (k | a) | u
    · rfl
    · rfl
    · simp only [auxW, Function.update_self]; rfl
    · rfl

/-- **The word function of the Boolean oracle**: the words of the lookups of `prepG`, read at
the tag on the address wire and the register decoded from its wires. -/
noncomputable def gD (y : Fin D → QC) (p : St Unit × St (WD D e)) : Fin (KD D e) → ZMod 2 :=
  wordsG D e y (decide (p.1 () = 1)) ((dgEnc D e (PoolD D e)).dec p.2)

variable (D e) in
/-- **The circuit of Corollary D.2 in elementary gates**, with one Boolean query per lookup; it
does not depend on the vector. -/
noncomputable def circE (wd : ℝ → List OG) : List (EOp Unit 1 (CW (WD D e) (KD D e) Unit)) :=
  ecompile convD (dOps D e wd)

omit [NeZero D] in
/-- **Two queries.** -/
theorem looks_circE (wd : ℝ → List OG) : EOps.looks (circE D e wd) = 2 := by
  rw [circE, looks_ecompile]
  simp [dOps, EOps.looks_append, EOps.looks_ofCirc, EOps.looks]

/-- **The compiled circuit implements `prepG`** through the clean encoding, within
`6(e+6)η + 2(e+4)η`, with the Boolean oracle `wordFn (gD y)`. -/
theorem circE_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) (y : Fin D → QC) :
    Impl ((dgEnc D e (PoolD D e)).clean (K := KD D e) (A := Unit))
      (EOps.eval (qWord (wordFn (gD y))) (circE D e wd)) ((prepG D e).evalW (wordsG D e y))
      (6 * η * bF e + 2 * η * bP e) := by
  have h := ecompile_impl (dOps_wimpl hwd) prepG_isUnitary (conv := convD) convD_spec (gD y)
    (wordsG D e y) (fun t r => by
      show wordsG D e y (decide ((if t then (1 : ZMod 2) else 0) = 1))
        ((dgEnc D e (PoolD D e)).dec ((dgEnc D e (PoolD D e)).enc r)) = _
      rw [Enc.dec_enc]
      cases t <;> rfl)
  exact h.mono (le_of_eq (by ring))

/-! ### The end-to-end error -/

theorem Enc.emb_mul_ket {Y W : Type*} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (E : Enc Y W) (y : Y) : E.emb * ket y = ket (E.enc y) := by
  ext p u
  simp only [Enc.emb, basisEmb, ket, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **`prepG` itself is within `(9/10)·2^{-e}` of the target**, with clean workspace. -/
theorem prepG_evalW_err (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1) (y : Fin D → QC)
    (hy : ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2) :
    ‖(prepG D e).evalW (wordsG D e y) * ket (gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e)
        (Q := Qn D e) (0 : Fin D)) -
      ∑ x, v x • ket (gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) x)‖ ≤
      9 / 10 * (1 / 2 : ℝ) ^ e := by
  have h := prepG_err910 D e v hv y hy
  have h1 := compile_correct (wordsG D e y) (prepG D e)
  have e1 : ket (clG D e 0) = cleanEmb (T := Bool) (K := K₁ D + (K₂ D e + Kx D e)) *
      ket (gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) (0 : Fin D)) :=
    (cleanEmb_ketG D e _).symm
  have e2 : ∑ x, v x • ket (clG D e x) =
      cleanEmb (T := Bool) (K := K₁ D + (K₂ D e + Kx D e)) *
        ∑ x, v x • ket (gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) x) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, cleanEmb_ketG]
  rw [e1, e2, ← Matrix.mul_assoc, circG, oracleG, h1, Matrix.mul_assoc, ← Matrix.mul_sub,
    show cleanEmb (T := Bool) (K := K₁ D + (K₂ D e + Kx D e)) =
      basisEmb (cleanPt (T := Bool) (K := K₁ D + (K₂ D e + Kx D e)) (Y := RegG D e)) from rfl,
    norm_isometry_mul (basisEmb_isometry cleanPt_injective)] at h
  exact h

/-- The clean wires of the compiled circuit with logical target `x`. -/
noncomputable def clE (x : Fin D) : St (CW (WD D e) (KD D e) Unit) :=
  ((dgEnc D e (PoolD D e)).clean (K := KD D e) (A := Unit)).enc
    (gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) x)

theorem clE_injective : Function.Injective (clE (D := D) (e := e)) := fun x x' h => by
  have := Enc.enc_injective _ h
  simpa [gClean] using this

/-- **Corollary D.2 in elementary gates**: for rotation words within `η` with
`(8e + 44)η ≤ 2^{-e}/10`, the two-query elementary circuit maps the clean wires with label `0` to
within `2^{-e}` of `∑_x v_x |clean, x⟩` for every unit vector `v` and every Gaussian-rational `y`
within `2^{-e}/10` of it, the Boolean oracle being `wordFn (gD y)`. -/
theorem circE_err {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η)
    (hη : (8 * e + 44) * η ≤ (1 / 2 : ℝ) ^ e / 10) (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1)
    (y : Fin D → QC) (hy : ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2) :
    ‖EOps.eval (qWord (wordFn (gD y))) (circE D e wd) * ket (clE (D := D) (e := e) 0) -
      ∑ x, v x • ket (clE (D := D) (e := e) x)‖ ≤ (1 / 2 : ℝ) ^ e := by
  set E' := (dgEnc D e (PoolD D e)).clean (K := KD D e) (A := Unit) with hE'
  set M := EOps.eval (qWord (wordFn (gD y))) (circE D e wd) with hM
  set G := (prepG D e).evalW (wordsG D e y) with hG
  set g₀ := gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) (0 : Fin D) with hg₀
  set T := ∑ x, v x • ket (gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) x) with hT
  have hI := circE_impl (D := D) (e := e) hwd y
  rw [← hE', ← hM, ← hG] at hI
  have hη0 : 0 ≤ η := by
    obtain ⟨γ, hγ⟩ := hwd 0
    exact (norm_nonneg _).trans hγ
  have hk : ‖ket g₀‖ ≤ 1 := norm_le_one_of_isometry (ket_isometry _)
  have h1 : ‖M * E'.emb * ket g₀ - E'.emb * G * ket g₀‖ ≤ 6 * η * bF e + 2 * η * bP e := by
    rw [← Matrix.sub_mul]
    exact (norm_mul_le' _ _).trans (by
      have := mul_le_mul hI hk (norm_nonneg _) (hI.nonneg)
      simpa using this)
  have h2 : ‖E'.emb * G * ket g₀ - E'.emb * T‖ ≤ 9 / 10 * (1 / 2 : ℝ) ^ e := by
    rw [Matrix.mul_assoc, ← Matrix.mul_sub, Enc.emb, norm_isometry_mul (basisEmb_isometry
      E'.enc_injective)]
    exact prepG_evalW_err v hv y hy
  have e1 : M * ket (clE (D := D) (e := e) 0) = M * E'.emb * ket g₀ := by
    rw [Matrix.mul_assoc, Enc.emb_mul_ket]; rfl
  have e2 : ∑ x, v x • ket (clE (D := D) (e := e) x) = E'.emb * T := by
    rw [hT, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, Enc.emb_mul_ket]; rfl
  rw [e1, e2]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (M * E'.emb * ket g₀) (E'.emb * G * ket g₀)
    (E'.emb * T)
  have hb : 6 * η * bF e + 2 * η * bP e = (8 * e + 44) * η := by
    unfold bF bP; push_cast; ring
  linarith

end Elem

end LinearQuerySynthesis
