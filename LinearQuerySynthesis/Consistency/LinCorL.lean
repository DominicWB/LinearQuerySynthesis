import LinearQuerySynthesis.Consistency.LinUdL

/-! # Corollary D.2 with a linear number of wires (`cor42_elementary_linear`) -/

/-! Manuscript: oracle_synthesis_10-12-26.tex:1418-1422 (`cor:state`). -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC Refined LX

open _root_.LinearQuerySynthesis.Dense Exec

section Linear

variable {D e : ℕ} [NeZero D]

/-! ### The elementary word circuit on the linear pool -/

variable (D e) in
/-- **The elementary word circuit of Corollary D.2 on the linear pool**, from circuits of the
subtraction `cS`, of `ctrl U†` `cU`, of the phase `cP` and of the label exchange `cDec`: the
Hadamards, the first lookup, the subtraction, `U†`, the phase, the second lookup, the exchange
(`Elem.dOps`). -/
noncomputable def dOpsL (cS cU cP cDec : ECirc (WDL D e)) : List (EOp Bool (KD D e) (WDL D e)) :=
  EOps.ofCirc ((onWs (fun _ : Fin (q D e) => [OG.H])).map (offW D e)) ++
  ([EOp.look false (tgtL D e)] ++
  (EOps.ofCirc cS ++
  (EOps.ofCirc cU ++
  (EOps.ofCirc cP ++
  ([EOp.look true (tgtP D e)] ++
  EOps.ofCirc cDec)))))

variable {cS cU cP cDec : ECirc (WDL D e)} {η : ℝ}

/-- **The elementary word circuit implements `prepG`**, within `6(e+6)η + 2(e+4)η`
(`Elem.dOps_wimpl` with the linear gates). -/
theorem dOpsL_wimpl
    (hS : Impl (dgEnc D e (PoolDL D e)) cS.eval
      (permMat (subPermg (Tg := Fin D) (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e)
        (dLF D e))) 0)
    (hU : Impl (dgEnc D e (PoolDL D e)) cU.eval
      (ctrl fun c : DCtl D e => (recU D e c.2.2.1)ᴴ) (6 * η * bF e))
    (hP : Impl (dgEnc D e (PoolDL D e)) cP.eval
      (ctrl fun c : PCtl (Fin D) (K₁ D) (K₂ D e + Kx D e) =>
        binPhase (Bn e) (kFld (K₂ D e) (Qn D e) (Bn e) (splitL c.2.2.1)) •
          (1 : Matrix (Fin (Qn D e) × Bool) (Fin (Qn D e) × Bool) ℂ)) (2 * η * bP e))
    (hDec : Impl (dgEnc D e (PoolDL D e)) cDec.eval
      (decGateg (K₂ := K₂ D e + Kx D e) (Q := Qn D e) (code D)) 0) :
    WImpl (dgEnc D e (PoolDL D e)) (dOpsL D e cS cU cP cDec) (Dense.prepG D e)
      (0 + (0 + (0 + (6 * η * bF e + (2 * η * bP e + (0 + 0)))))) :=
  .seq (.gate hadG_impl) (.seq (.look lensL_enc) (.seq (.gate hS)
    (.seq (.gate hU) (.seq (.gate hP) (.seq (.look lensP_enc) (.gate hDec))))))

omit [NeZero D] in
theorem looks_dOpsL : EOps.looks (dOpsL D e cS cU cP cDec) = 2 := by
  simp [dOpsL, EOps.looks_append, EOps.looks_ofCirc, EOps.looks]

omit [NeZero D] in
theorem gates_dOpsL : EOps.gates (dOpsL D e cS cU cP cDec) =
    ((onWs (fun _ : Fin (q D e) => [OG.H])).map (offW D e (P := PoolDL D e))).length +
      cS.length + cU.length + cP.length + cDec.length := by
  simp only [dOpsL, EOps.gates_append, EOps.gates_ofCirc, EOps.gates]
  omega

/-! ### The compiled circuit -/

variable (D e) in
/-- The address computation: the tag on one address wire (`Elem.convD` on `WDL`). -/
def convDL (t : Bool) : RCirc (CW (WDL D e) (KD D e) Unit) :=
  if t then [RG.X (auxW (KD D e) ())] else []

variable (D e) in
/-- The address: the tag bit. -/
def αDL (t : Bool) (_x : St (WDL D e)) : St Unit := fun _ => if t then 1 else 0

omit [NeZero D] in
theorem convDL_spec (t : Bool) : ConvSpec (convDL D e t) (αDL D e t) := by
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

omit [NeZero D] in
theorem length_convDL (t : Bool) : (convDL D e t).length ≤ 1 := by
  unfold convDL; cases t <;> simp

/-- **The compiled circuit implements `prepG`** through the clean encoding, within
`6(e+6)η + 2(e+4)η`, with the Boolean oracle `wordFn (gDL y)` (`Elem.circE_impl`). -/
theorem circL_impl (hS : Impl (dgEnc D e (PoolDL D e)) cS.eval
      (permMat (subPermg (Tg := Fin D) (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e)
        (dLF D e))) 0)
    (hU : Impl (dgEnc D e (PoolDL D e)) cU.eval
      (ctrl fun c : DCtl D e => (recU D e c.2.2.1)ᴴ) (6 * η * bF e))
    (hP : Impl (dgEnc D e (PoolDL D e)) cP.eval
      (ctrl fun c : PCtl (Fin D) (K₁ D) (K₂ D e + Kx D e) =>
        binPhase (Bn e) (kFld (K₂ D e) (Qn D e) (Bn e) (splitL c.2.2.1)) •
          (1 : Matrix (Fin (Qn D e) × Bool) (Fin (Qn D e) × Bool) ℂ)) (2 * η * bP e))
    (hDec : Impl (dgEnc D e (PoolDL D e)) cDec.eval
      (decGateg (K₂ := K₂ D e + Kx D e) (Q := Qn D e) (code D)) 0) (y : Fin D → QC) :
    Impl ((dgEnc D e (PoolDL D e)).clean (K := KD D e) (A := Unit))
      (EOps.eval (qWord (wordFn (gDL y))) (ecompile (convDL D e) (dOpsL D e cS cU cP cDec)))
      ((Dense.prepG D e).evalW (wordsG D e y)) (6 * η * bF e + 2 * η * bP e) := by
  have h := ecompile_impl (dOpsL_wimpl hS hU hP hDec) prepG_isUnitary (conv := convDL D e)
    convDL_spec (gDL y) (wordsG D e y) (fun t r => by
      show wordsG D e y (decide ((if t then (1 : ZMod 2) else 0) = 1))
        ((dgEnc D e (PoolDL D e)).dec ((dgEnc D e (PoolDL D e)).enc r)) = _
      rw [Enc.dec_enc]
      cases t <;> rfl)
  exact h.mono (le_of_eq (by ring))

/-- **The end-to-end error** (`Elem.circE_err` on the linear pool): with the gates' errors summing
to at most `2^{-e}/10`, the compiled circuit maps the clean wires with label `0` to within
`2^{-e}` of `∑_x v_x |clean, x⟩`. -/
theorem circL_err (hS : Impl (dgEnc D e (PoolDL D e)) cS.eval
      (permMat (subPermg (Tg := Fin D) (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e)
        (dLF D e))) 0)
    (hU : Impl (dgEnc D e (PoolDL D e)) cU.eval
      (ctrl fun c : DCtl D e => (recU D e c.2.2.1)ᴴ) (6 * η * bF e))
    (hP : Impl (dgEnc D e (PoolDL D e)) cP.eval
      (ctrl fun c : PCtl (Fin D) (K₁ D) (K₂ D e + Kx D e) =>
        binPhase (Bn e) (kFld (K₂ D e) (Qn D e) (Bn e) (splitL c.2.2.1)) •
          (1 : Matrix (Fin (Qn D e) × Bool) (Fin (Qn D e) × Bool) ℂ)) (2 * η * bP e))
    (hDec : Impl (dgEnc D e (PoolDL D e)) cDec.eval
      (decGateg (K₂ := K₂ D e + Kx D e) (Q := Qn D e) (code D)) 0)
    (hη : (8 * e + 44) * η ≤ (1 / 2 : ℝ) ^ e / 10) (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1)
    (y : Fin D → QC) (hy : ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2) :
    ‖EOps.eval (qWord (wordFn (gDL y))) (ecompile (convDL D e) (dOpsL D e cS cU cP cDec)) *
        ket (clEL (D := D) (e := e) 0) - ∑ x, v x • ket (clEL (D := D) (e := e) x)‖ ≤
      (1 / 2 : ℝ) ^ e := by
  set E' := (dgEnc D e (PoolDL D e)).clean (K := KD D e) (A := Unit) with hE'
  set M := EOps.eval (qWord (wordFn (gDL y))) (ecompile (convDL D e) (dOpsL D e cS cU cP cDec))
    with hM
  set G := (Dense.prepG D e).evalW (wordsG D e y) with hG
  set g₀ := gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) (0 : Fin D) with hg₀
  set T := ∑ x, v x • ket (gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) x) with hT
  have hI := circL_impl hS hU hP hDec y
  rw [← hE', ← hM, ← hG] at hI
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
  have e1 : M * ket (clEL (D := D) (e := e) 0) = M * E'.emb * ket g₀ := by
    rw [Matrix.mul_assoc, Enc.emb_mul_ket]; rfl
  have e2 : ∑ x, v x • ket (clEL (D := D) (e := e) x) = E'.emb * T := by
    rw [hT, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, Enc.emb_mul_ket]; rfl
  rw [e1, e2]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (M * E'.emb * ket g₀) (E'.emb * G * ket g₀)
    (E'.emb * T)
  have hb : 6 * η * bF e + 2 * η * bP e = (8 * e + 44) * η := by
    unfold bF bP; push_cast; ring
  linarith

/-! ### The gate count -/

omit [NeZero D] in
/-- **The gate count of the compiled circuit**: the gates of the word circuit and two lookups. -/
theorem gates_circL_le :
    EOps.gates (ecompile (convDL D e) (dOpsL D e cS cU cP cDec)) ≤
      q D e + cS.length + cU.length + cP.length + cDec.length +
        2 * (2 * (19 * (3 * KD D e + 1) + 7 + KD D e)) := by
  have h := gates_ecompile_le (conv := convDL D e) (c := 1) length_convDL
    (dOpsL D e cS cU cP cDec)
  rw [looks_dOpsL, gates_dOpsL] at h
  have h0 := length_hadC (D := D) (e := e) (P := PoolDL D e)
  omega

omit [NeZero D] in
/-- **`KD ≤ 4 K₂`**: the width of the lookups. -/
theorem KD_le : KD D e ≤ 4 * K₂ D e := by
  have hg := K₂_ge D e
  have hKh := Kh_le_q (D := D) (e := e)
  have hq := two_q_le_K₂ (D := D) (e := e)
  show K₁ D + (K₂ D e + (Kh D e + bF e)) ≤ 4 * K₂ D e
  omega

omit [NeZero D] in
/-- **A linear gate count**: with the gate bounds of the four linear gates, at most
`10⁷ K₂ (L + 1)` gates. -/
theorem gates_circL_linear {L : ℕ} (hS : cS.length ≤ 20000 * K₂ D e)
    (hU : cU.length ≤ 1000000 * K₂ D e * (L + 1)) (hP : cP.length ≤ 1000000 * K₂ D e * (L + 1))
    (hDec : cDec.length ≤ lbsB (K₁ D)) :
    EOps.gates (ecompile (convDL D e) (dOpsL D e cS cU cP cDec)) ≤
      10 ^ 7 * K₂ D e * (L + 1) := by
  have h := gates_circL_le (D := D) (e := e) (cS := cS) (cU := cU) (cP := cP) (cDec := cDec)
  have hKD := KD_le (D := D) (e := e)
  have hg := K₂_ge D e
  have hq := two_q_le_K₂ (D := D) (e := e)
  have hb : lbsB (K₁ D) = 19 * (8 * (2 + 20 * (K₁ D + 2)) + 5 * (2 * K₁ D)) := rfl
  rw [hb] at hDec
  have e1 : 1000000 * K₂ D e * (L + 1) = 1000000 * (K₂ D e * (L + 1)) := by ring
  have e2 : 10 ^ 7 * K₂ D e * (L + 1) = 10000000 * (K₂ D e * (L + 1)) := by ring
  rw [e1] at hU hP
  rw [e2]
  have hX : K₂ D e ≤ K₂ D e * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
  generalize K₂ D e * (L + 1) = X at hU hP hX ⊢
  omega

/-! ### Corollary D.2 -/

/-- Auxiliary specification `cor42_elementary_linear`. -/
theorem cor42_elementary_linear (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), ∀ (D e : ℕ) [NeZero D],
    ∃ circ : List (EOp Unit 1 (CW (WDL D e) (KD D e) Unit)),
      EOps.looks circ = 2 ∧
      EOps.gates circ ≤
        10 ^ 7 * K₂ D e * (⌈c * (Real.logb 2 (10 * (8 * e + 44) * 2 ^ e) + 1) ^ k⌉₊ + 1) ∧
      Fintype.card (CW (WDL D e) (KD D e) Unit) ≤ 610 * K₂ D e ∧
      ∀ (v : Fin D → ℂ), ∑ x, ‖v x‖ ^ 2 = 1 → ∀ y : Fin D → QC,
        ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2 →
        ‖EOps.eval (qWord (wordFn (gDL y))) circ * ket (clEL (D := D) (e := e) 0) -
          ∑ x, v x • ket (clEL (D := D) (e := e) x)‖ ≤ (1 / 2 : ℝ) ^ e := by
  obtain ⟨c, k, hw⟩ := hRz.words
  refine ⟨c, k, fun D e _ => ?_⟩
  set η : ℝ := (1 / 2 : ℝ) ^ e / (10 * (8 * e + 44)) with hη
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ e := by positivity
  have hden : (0 : ℝ) < 10 * (8 * e + 44) := by positivity
  have hη0 : 0 < η := div_pos hp hden
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one hden]
    have : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (1 : ℝ) ≤ 10 * (8 * e + 44) := by have := (Nat.cast_nonneg e : (0 : ℝ) ≤ e); linarith
    linarith
  obtain ⟨wd, hok, hlen⟩ := hw η hη0 hη1
  have hinv : 1 / η = 10 * (8 * e + 44) * 2 ^ e := by
    rw [hη, one_div_div, div_eq_mul_inv, one_div, inv_pow, inv_inv]
  rw [hinv] at hlen
  have hK := (K₂_ge D e).1
  -- the four linear gates, each embedded into the pool `Fin (600 K₂)`
  obtain ⟨AS, _, hAS, hcS⟩ := subLG_lin (D := D) (e := e)
  obtain ⟨AU, _, hAU, hcU⟩ := udLG_lin (D := D) (e := e) hok hlen
  obtain ⟨AP, _, hAP, hcP⟩ := phLG_lin (D := D) (e := e) hok hlen
  obtain ⟨AD, _, hAD, hcD⟩ := decLG_lin (D := D) (e := e)
  obtain ⟨cS, lS, iS⟩ := hcS (PoolDL D e) (embFin (hAS.trans (by omega)))
  obtain ⟨cU, lU, iU⟩ := hcU (PoolDL D e) (embFin (hAU.trans (by omega)))
  obtain ⟨cP, lP, iP⟩ := hcP (PoolDL D e) (embFin (hAP.trans (by omega)))
  obtain ⟨cD, lD, iD⟩ := hcD (PoolDL D e) (embFin (hAD.trans (by omega)))
  refine ⟨ecompile (convDL D e) (dOpsL D e cS cU cP cD), ?_, gates_circL_linear lS lU lP lD,
    card_wiresL_le, fun v hv y hy => circL_err iS iU iP iD ?_ v hv y hy⟩
  · rw [looks_ecompile, looks_dOpsL]
  · apply le_of_eq
    rw [hη]
    have h8 : (8 * (e : ℝ) + 44) ≠ 0 := by positivity
    field_simp

omit [NeZero D] in
/-- The constants of `Elem.cor42_elementary` follow from the linear ones. -/
theorem lin_le_quartic (K ℓ : ℕ) (hK : 1 ≤ K) :
    10 ^ 7 * K * (ℓ + 1) ≤ 10 ^ 7 * (K + ℓ) ^ 4 ∧ 610 * K ≤ 4000 * K ^ 3 := by
  have h1 : K * (ℓ + 1) ≤ (K + ℓ) ^ 2 := by
    have : K ≤ K * K := Nat.le_mul_self K
    nlinarith
  have h2 : (K + ℓ) ^ 2 ≤ (K + ℓ) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : K ≤ K ^ 3 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 3 := Nat.pow_le_pow_right hK (by norm_num)
  constructor
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (h1.trans h2)
  · omega

/-- Auxiliary specification `cor42_elementary_some`. -/
theorem cor42_elementary_some (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), ∀ (D e : ℕ) [NeZero D],
    ∃ circ : List (EOp Unit 1 (CW (WDL D e) (KD D e) Unit)),
      EOps.looks circ = 2 ∧
      EOps.gates circ ≤
        10 ^ 7 * (K₂ D e + ⌈c * (Real.logb 2 (10 * (8 * e + 44) * 2 ^ e) + 1) ^ k⌉₊) ^ 4 ∧
      Fintype.card (CW (WDL D e) (KD D e) Unit) ≤ 4000 * K₂ D e ^ 3 ∧
      ∀ (v : Fin D → ℂ), ∑ x, ‖v x‖ ^ 2 = 1 → ∀ y : Fin D → QC,
        ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2 →
        ‖EOps.eval (qWord (wordFn (gDL y))) circ * ket (clEL (D := D) (e := e) 0) -
          ∑ x, v x • ket (clEL (D := D) (e := e) x)‖ ≤ (1 / 2 : ℝ) ^ e := by
  obtain ⟨c, k, h⟩ := cor42_elementary_linear hRz
  refine ⟨c, k, fun D e _ => ?_⟩
  obtain ⟨circ, hl, hg, hc, he⟩ := h D e
  have hb := lin_le_quartic (K₂ D e)
    ⌈c * (Real.logb 2 (10 * (8 * e + 44) * 2 ^ e) + 1) ^ k⌉₊ (by have := (K₂_ge D e).1; omega)
  exact ⟨circ, hl, hg.trans hb.1, hc.trans hb.2, he⟩

end Linear

end Elem

end LinearQuerySynthesis
