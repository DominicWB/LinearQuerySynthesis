/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.TerminalCircuitF
import LinearQuerySynthesis.Construction

/-!
# The recursive circuit with flagged preparations: the levels and the induction

The induction of `Construction.lean` for the circuit whose stages and terminal use the flagged
interval preparations of a `PrepFam` (`stageCF`, `termCF`) and explicit fixed gates. The
statement `LevelSpecF` is `LevelSpec` for words of `K₁ + KW` bits; the error and tolerance
schedule is the same.

* `stageCF_tagsIn`; `card_scrF_le`, `card_tregF_le`, `card_encRegF_le` (one more qubit per
  scratch, inside the same bit counts when `2Q ≤ 2^{KW}`);
* `levelSpecF_zero`, `levelSpecF_succ`, **`levelSpecF_chain`**.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section Tags

variable {T : Type*} [DecidableEq T] {M L s K₁ KW Q B : ℕ} [NeZero M] [NeZero Q] {κ CW CWr : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] (F : PrepFam KW Q B)

theorem stdPrepF_tagsIn' {Tg : Type*} [Fintype Tg] [DecidableEq Tg] (code : Tg → Fin K₁ → ZMod 2)
    {t₁ t₂ : T} {P : T → Prop} (h₁ : P t₁) (h₂ : P t₂) :
    (stdPrepF F code t₁ t₂).TagsIn P :=
  WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl; exacts [h₁, h₂])
    (stdPrepF_tagsIn F code t₁ t₂)

theorem unampInCF_tagsIn (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    {tc₁ tc₂ tr₁ tr₂ : T} {P : T → Prop} (h₁ : P tc₁) (h₂ : P tc₂) (h₃ : P tr₁) (h₄ : P tr₂) :
    (unampInCF (M := M) (s := s) (CW := CW) F codeC codeR tc₁ tc₂ tr₁ tr₂).TagsIn P :=
  ⟨⟨trivial, WCirc.tagsIn_lift _ (stdPrepF_tagsIn' F _ h₁ h₂)⟩, trivial,
    WCirc.tagsIn_adj (WCirc.tagsIn_lift _ (stdPrepF_tagsIn' F _ h₃ h₄)), trivial, trivial⟩

theorem unampOutCF_tagsIn (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    {tc₁ tc₂ tr₁ tr₂ : T} {P : T → Prop} (h₁ : P tc₁) (h₂ : P tc₂) (h₃ : P tr₁) (h₄ : P tr₂) :
    (unampOutCF (M := M) (s := s) (CW := CW) F codeC codeR tc₁ tc₂ tr₁ tr₂).TagsIn P :=
  ⟨⟨trivial, WCirc.tagsIn_lift _ (stdPrepF_tagsIn' F _ h₁ h₂)⟩, trivial,
    WCirc.tagsIn_adj (WCirc.tagsIn_lift _ (stdPrepF_tagsIn' F _ h₃ h₄)), trivial, trivial, trivial⟩

/-- A flagged stage reads only its own eight tags and its child's tags. -/
theorem stageCF_tagsIn (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) {tg : Fin 8 → T} (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) {child : WCirc T (K₁ + KW) CW}
    {P : T → Prop} (htg : ∀ k, P (tg k)) (hch : child.TagsIn P) :
    (stageCF (M := M) (s := s) F codeC codeR codeP tg a₀ idxEq cwr₀ child).TagsIn P :=
  ⟨ampC_tagsIn (unampInCF_tagsIn F codeC codeR (htg 0) (htg 1) (htg 2) (htg 3)) _ _,
    ⟨trivial, WCirc.tagsIn_lift _ hch, trivial⟩,
    WCirc.tagsIn_adj (ampC_tagsIn (unampOutCF_tagsIn F codeC codeR (htg 4) (htg 5) (htg 2)
      (htg 3)) _ _),
    htg 6, trivial, htg 7⟩

end Tags

section Widths

variable {M L s K₁ KW Q : ℕ} [NeZero M]

theorem card_scrF : Fintype.card (ScrF K₁ KW Q) = 2 ^ K₁ * (2 ^ KW * 2 ^ K₁) * (Q * 2) := by
  simp only [ScrF, Fintype.card_prod, card_word, Fintype.card_fin, Fintype.card_bool]

theorem card_scrF_le (hQ : 2 * Q ≤ 2 ^ KW) :
    Fintype.card (ScrF K₁ KW Q) ≤ 2 ^ (2 * K₁ + 2 * KW) := by
  rw [card_scrF]
  calc 2 ^ K₁ * (2 ^ KW * 2 ^ K₁) * (Q * 2) ≤ 2 ^ K₁ * (2 ^ KW * 2 ^ K₁) * 2 ^ KW :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ (2 * K₁ + 2 * KW) := by rw [two_mul, two_mul, pow_add, pow_add, pow_add]; ring

/-- The flagged terminal registers fit in `4K₁ + 2KW + 1` bits. -/
theorem card_tregF_le {d : ℕ} (hdL : d + L ≤ 2 ^ K₁) (hKT : 2 * d ≤ 2 ^ K₁)
    (hQ : 2 * Q ≤ 2 ^ KW) :
    Fintype.card (TRegF d L K₁ KW Q) ≤ 2 ^ (4 * K₁ + 2 * KW + 1) := by
  have h1 : Fintype.card (TRegF d L K₁ KW Q) =
      (d + L) * (d * 2 * 2 * Fintype.card (ScrF K₁ KW Q)) := by
    simp only [TRegF, TWF, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_bool]
  rw [h1]
  have h2 : d * 2 * 2 ≤ 2 ^ (K₁ + 1) := by rw [pow_succ]; omega
  calc (d + L) * (d * 2 * 2 * Fintype.card (ScrF K₁ KW Q))
      ≤ 2 ^ K₁ * (2 ^ (K₁ + 1) * 2 ^ (2 * K₁ + 2 * KW)) :=
        Nat.mul_le_mul hdL (Nat.mul_le_mul h2 (card_scrF_le hQ))
    _ = 2 ^ (4 * K₁ + 2 * KW + 1) := by rw [← pow_add, ← pow_add]; congr 1; ring

/-- The flagged encoder registers of one stage fit in `6K₁ + 4KW + 1 + K_M (L + 1)` bits. -/
theorem card_encRegF_le {κ : Type*} [Fintype κ] [DecidableEq κ] {d KM : ℕ}
    (hκ : Fintype.card κ = d) (hKC : 2 * (L + 1) * d ≤ 2 ^ K₁) (hKR : d + s + L ≤ 2 ^ K₁)
    (hQ : 2 * Q ≤ 2 ^ KW) (hM : M ≤ 2 ^ KM) :
    Fintype.card (EncReg M L s κ (WcTF K₁ KW Q) (ScrF K₁ KW Q)) ≤
      2 ^ (6 * K₁ + 4 * KW + 1 + KM * (L + 1)) := by
  have h1 : Fintype.card (EncReg M L s κ (WcTF K₁ KW Q) (ScrF K₁ KW Q)) =
      (d + s + L) * (M ^ (L + 1) * ((L + 1) * d * 2 * 2) *
        (Fintype.card (ScrF K₁ KW Q) * Fintype.card (ScrF K₁ KW Q))) := by
    rw [Fintype.card_congr' rfl]
    simp only [EncReg, WcTF, Grid, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_fun, ZMod.card, hκ]
    ring
  rw [h1]
  have hM' : M ^ (L + 1) ≤ 2 ^ (KM * (L + 1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hM _
  have h2 : (L + 1) * d * 2 * 2 ≤ 2 ^ (K₁ + 1) := by
    rw [pow_succ, show (L + 1) * d * 2 * 2 = 2 * (L + 1) * d * 2 by ring]
    exact Nat.mul_le_mul_right 2 hKC
  have hS := card_scrF_le (K₁ := K₁) hQ
  calc (d + s + L) * (M ^ (L + 1) * ((L + 1) * d * 2 * 2) *
        (Fintype.card (ScrF K₁ KW Q) * Fintype.card (ScrF K₁ KW Q)))
      ≤ 2 ^ K₁ * (2 ^ (KM * (L + 1)) * 2 ^ (K₁ + 1) *
        (2 ^ (2 * K₁ + 2 * KW) * 2 ^ (2 * K₁ + 2 * KW))) :=
        Nat.mul_le_mul hKR (Nat.mul_le_mul (Nat.mul_le_mul hM' h2) (Nat.mul_le_mul hS hS))
    _ = 2 ^ (6 * K₁ + 4 * KW + 1 + KM * (L + 1)) := by
        simp only [← pow_add]; congr 1; ring

end Widths

section Levels

variable (J L K₁ KW : ℕ)

/-- **The statement for one level of the flagged circuit**: `LevelSpec` for words of `K₁ + KW`
bits. -/
def LevelSpecF (i d : ℕ) (α : ℝ) (w : ℕ) (τ : ℝ) : Prop :=
  ∃ (V R RW : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V) (_ : Enum V) (_ : Fintype R)
    (_ : DecidableEq R) (_ : Fintype RW) (_ : DecidableEq RW) (idxEq : R ≃ (V ⊕ Fin L) × RW)
    (rw₀ : RW) (_ : V) (c : WCirc (Fin (J + 1) × Fin 8) (K₁ + KW) R)
    (wd : Matrix V V ℂ → Fin (J + 1) × Fin 8 → R → Fin (K₁ + KW) → ZMod 2),
    Fintype.card V = d ∧ Fintype.card R ≤ 2 ^ w ∧ c.IsUnitary ∧ c.TagsIn (fun t => t.1.val ≤ i) ∧
      c.queries = 26 * i + 106 ∧
      ∀ U ∈ unitaryGroup V ℂ, ∀ U' : Matrix V V ℂ, ‖U' - U‖ ≤ τ →
        ‖(Matrix.of fun a a' => c.evalW (wd U')
          (idxEq.symm (Sum.inl a, rw₀)) (idxEq.symm (Sum.inl a', rw₀))) - U‖ ≤ α

variable {J L K₁ KW}

/-- **The flagged terminal level**. -/
theorem levelSpecF_zero {Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : d < 256) {δ τ : ℝ} (hδ : 0 < δ) (hτ1 : τ ≤ 1) (hKT : 2 * d ≤ 2 ^ K₁)
    (hdL : d + L ≤ 2 ^ K₁) (h2Q : 2 * Q ≤ 2 ^ KW)
    (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q) (hBB : 2 * Real.pi / δ ≤ B) :
    LevelSpecF J L K₁ KW 0 d (ampLip 26 * (δ + τ / 2)) (4 * K₁ + 2 * KW + 1) τ := by
  have : NeZero d := ⟨by omega⟩
  have ht : ((0 : Fin (J + 1)), (0 : Fin 8)) ≠ ((0 : Fin (J + 1)), (1 : Fin 8)) := by
    simp [Prod.ext_iff]
  refine ⟨Fin d, TRegF d L K₁ KW Q, TWF d K₁ KW Q, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Equiv.refl _, tw₀F, 0,
    termCF F ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    fun U => termWordF F U ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)),
    Fintype.card_fin d, ?_, isUnitary_termCF F _ _ 26, ?_, ?_, ?_⟩
  · exact card_tregF_le hdL hKT h2Q
  · exact WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl <;> simp)
      (termCF_tagsIn F _ _ 26)
  · rw [queries_termCF]
  · intro U hU U' hUe
    have h := termCF_bound (L := L) F hd1 hd hU ((norm_nonneg _).trans hUe) hτ1 hUe hδ hKT hQ
      hBB ht
    rw [tPortMF, basisEmb_compress] at h
    refine h.trans ?_
    have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
    gcongr

/-- **One flagged stage** (Appendices D and E, with the input precision of Appendix E.6). -/
theorem levelSpecF_succ {P M Q B : ℕ} [NeZero M] [NeZero Q] [NeZero B] (F : PrepFam KW Q B)
    {i d s : ℕ} {α η δ τ τc : ℝ}
    {w KM : ℕ} (h : LevelSpecF J L K₁ KW i d α w τc) (hi : i + 1 ≤ J) (hd : 256 ≤ d + s)
    (hs : s = (d + s) / 128) (hP : P.Prime) (hsP : s < P) (hLP : L < P) (hM : L * (P - 1) < M)
    (hL1 : 1 ≤ L) (hLM : 2 * L < M) (hη : 0 < η) (hKC : 2 * (L + 1) * d ≤ 2 ^ K₁)
    (hKR : d + s + L ≤ 2 ^ K₁) (h2Q : 2 * Q ≤ 2 ^ KW) (hMK : M ≤ 2 ^ KM)
    (hδ : 0 < δ) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q) (hBB : 2 * Real.pi / δ ≤ B) (hα : 0 ≤ α)
    (hτ1 : τ ≤ 1 / 16) (hτc : 16 * τ ≤ τc) (hτ3 : 2 * ((L : ℝ) + 1) ^ 2 * τ ≤ 1 / 3)
    (hδτ : δ + 2 * ((L : ℝ) + 1) ^ 2 * τ ≤ η / 8) :
    LevelSpecF J L K₁ KW (i + 1) (d + s) (α + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η))
      (w + (6 * K₁ + 4 * KW + 1 + KM * (L + 1))) τ := by
  obtain ⟨V, R, RW, iV, jV, nV, eV, iR, jR, iW, jW, idxEq, rw₀, a₀, c, wd, hcard, hcR, hcU, hcT,
    hcq, hcb⟩ := h
  set tg : Fin 8 → Fin (J + 1) × Fin 8 := fun k => (⟨i + 1, by omega⟩, k) with htgdef
  have htg : Function.Injective tg := fun k k' hk => by
    simpa [htgdef] using congrArg Prod.snd hk
  refine ⟨V ⊕ Fin s, SRegF M L s K₁ KW Q V R,
    (((Grid M L × (Fin (L + 1) × V)) × WcTF K₁ KW Q) × (ScrF K₁ KW Q × Bool)) × R,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Equiv.prodAssoc _ _ _,
    (((tgt₀ a₀, wc₀F), (scr₀F, false)), childPort idxEq rw₀ a₀), Sum.inl a₀,
    stageCF (M := M) (s := s) F (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq rw₀ c,
    fun U' => stageWordF P F tg a₀ (permMat (robustPerm U')⁻¹ * U') (robustPerm U')
      (fun z => wd (feedback (permMat (robustPerm U')⁻¹ * U') (gridPhase P z))),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hcard]
  · have hE := card_encRegF_le (M := M) (L := L) (s := s) (K₁ := K₁) (KW := KW) (Q := Q)
      (κ := V) hcard hKC hKR h2Q hMK
    rw [show Fintype.card (SRegF M L s K₁ KW Q V R) =
        Fintype.card (EncReg M L s V (WcTF K₁ KW Q) (ScrF K₁ KW Q)) * Fintype.card R from
      Fintype.card_prod _ _, pow_add, mul_comm (2 ^ w)]
    exact Nat.mul_le_mul hE hcR
  · exact isUnitary_stageCF F _ _ _ tg a₀ idxEq rw₀ hcU
  · exact stageCF_tagsIn F _ _ _ a₀ idxEq rw₀ (fun k => le_refl _)
      (WCirc.tagsIn_mono (fun t ht => by omega) hcT)
  · rw [queries_stageCF, hcq]; ring
  · intro U hU U' hUe
    obtain ⟨π, hπ⟩ : ∃ π, π = robustPerm U' := ⟨_, rfl⟩
    beta_reduce
    rw [← hπ]
    have he0 : 0 ≤ τ := (norm_nonneg _).trans hUe
    have hVs : permMat π⁻¹ * U ∈ unitaryGroup (V ⊕ Fin s) ℂ :=
      Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hU
    have hD : ‖blkD (permMat π⁻¹ * U)‖ ≤ 1 / 2 := by
      rw [hπ]
      exact robustPerm_spec (norm_le_one_of_mem_unitaryGroup hU) hUe hτ1 (by rw [hcard]; exact hd)
        (by rw [hcard]; exact hs)
    have hVe : ‖permMat π⁻¹ * U' - permMat π⁻¹ * U‖ ≤ τ := by
      rw [← Matrix.mul_sub]
      exact norm_mul_le_of_norm_le_one
        (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) hUe
    have hKC' : Fintype.card (TgC L V) ≤ 2 ^ K₁ := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hcard]
      calc (L + 1) * d * 2 = 2 * (L + 1) * d := by ring
        _ ≤ 2 ^ K₁ := hKC
    have hKR' : Fintype.card (TgR L s V) ≤ 2 ^ K₁ := by
      simp only [Fintype.card_sum, Fintype.card_fin, hcard]; exact hKR
    have hchT : c.TagsIn fun t => t ∉ Set.range tg := WCirc.tagsIn_mono (fun t ht => by
      rintro ⟨k, rfl⟩
      simp only [htgdef] at ht
      omega) hcT
    have hchild : ∀ z : Grid M L, ‖(Matrix.of fun a a' =>
        c.evalW (wd (feedback (permMat π⁻¹ * U') (gridPhase P z))) (childPort idxEq rw₀ a)
          (childPort idxEq rw₀ a')) - feedback (permMat π⁻¹ * U) (gridPhase P z)‖ ≤ α := fun z =>
      hcb _ (feedback_mem_unitaryGroup hVs (gridPhase_mem_unitaryGroup P z) hD (by norm_num)) _
        ((feedback_perturbation hVs hD (gridPhase_mem_unitaryGroup P z) hVe hτ1).trans hτc)
    have hb := stageCF_bound (P := P) (M := M) (Q := Q) (B := B) F hP hsP hLP hM hL1 hLM hVs hD
      hη hKC' hKR' hδ hQ hBB he0 hVe hτ3 hδτ htg a₀ idxEq rw₀ hcU hchT
      (fun z => wd (feedback (permMat π⁻¹ * U') (gridPhase P z))) hα hchild π
    have hπU : permMat π * (permMat π⁻¹ * U) = U := by
      rw [← Matrix.mul_assoc, permMat_mul, mul_inv_cancel, permMat_one, Matrix.one_mul]
    rw [hπU] at hb
    refine le_of_eq_of_le ?_ hb
    congr 2
    rw [portInF, withZero_basisEmb, basisEmb_compress]
    rfl

/-- **The induction over the flagged stages**: as `levelSpec_chain`. -/
theorem levelSpecF_chain {D : ℕ → ℕ} {Nmax : ℕ} (hD0 : 1 ≤ D 0) (hD0' : D 0 < 256)
    (hstep : ∀ i < J, 256 ≤ D (i + 1) ∧ D (i + 1) = D i + D (i + 1) / 128)
    (hDmax : ∀ i ≤ J, D i ≤ Nmax) {P M Q B KM : ℕ} [NeZero M] [NeZero Q] [NeZero B]
    (F : PrepFam KW Q B)
    (hP : P.Prime) (hNP : Nmax < P) (hLP : L < P) (hM : L * (P - 1) < M) (hL1 : 1 ≤ L)
    (hLM : 2 * L < M) {η δ τ₀ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hτ₀ : 0 ≤ τ₀)
    (hτ1 : τ₀ ≤ 1 / 16) (hτ3 : 2 * ((L : ℝ) + 1) ^ 2 * τ₀ ≤ 1 / 3)
    (hδτ : δ + 2 * ((L : ℝ) + 1) ^ 2 * τ₀ ≤ η / 8)
    (hK : 2 * (L + 1) * Nmax ≤ 2 ^ K₁) (hK' : Nmax + L ≤ 2 ^ K₁)
    (h2Q : 2 * Q ≤ 2 ^ KW) (hMK : M ≤ 2 ^ KM) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) :
    ∀ i ≤ J, LevelSpecF J L K₁ KW i (D i)
      (ampLip 26 * (δ + τ₀ / 2) + i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)))
      (4 * K₁ + 2 * KW + 1 + i * (6 * K₁ + 4 * KW + 1 + KM * (L + 1))) (τ₀ * (1 / 16) ^ i) := by
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hLsq : (0 : ℝ) ≤ 2 * ((L : ℝ) + 1) ^ 2 := by positivity
  intro i
  induction i with
  | zero =>
    intro _
    have hKT : 2 * D 0 ≤ 2 ^ K₁ := by
      have := hDmax 0 (Nat.zero_le _)
      calc 2 * D 0 ≤ 2 * (L + 1) * Nmax := by nlinarith
        _ ≤ 2 ^ K₁ := hK
    have hdL : D 0 + L ≤ 2 ^ K₁ := le_trans (by have := hDmax 0 (Nat.zero_le _); omega) hK'
    simpa using levelSpecF_zero (J := J) (L := L) F hD0 hD0' hδ (by linarith) hKT hdL h2Q hQ hBB
  | succ i ih =>
    intro hi
    obtain ⟨h256, hDs⟩ := hstep i (by omega)
    have hDi := hDmax i (by omega)
    have hDi1 := hDmax (i + 1) hi
    have hα : 0 ≤ ampLip 26 * (δ + τ₀ / 2) + i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) := by
      positivity
    have hp1 : ((1 : ℝ) / 16) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hτle : τ₀ * (1 / 16) ^ (i + 1) ≤ τ₀ := mul_le_of_le_one_right hτ₀ hp1
    have h := levelSpecF_succ (P := P) (M := M) (Q := Q) (B := B) F (s := D (i + 1) / 128)
      (τ := τ₀ * (1 / 16) ^ (i + 1)) (ih (by omega)) hi (by rw [← hDs]; exact h256) (by rw [← hDs])
      hP (by have := Nat.div_le_self (D (i + 1)) 128; omega) hLP hM hL1 hLM hη
      (by calc 2 * (L + 1) * D i ≤ 2 * (L + 1) * Nmax := Nat.mul_le_mul_left _ hDi
              _ ≤ 2 ^ K₁ := hK)
      (by rw [← hDs]; omega) h2Q hMK hδ hQ hBB hα (hτle.trans hτ1)
      (le_of_eq (by rw [pow_succ]; ring))
      ((mul_le_mul_of_nonneg_left hτle hLsq).trans hτ3)
      (by have := mul_le_mul_of_nonneg_left hτle hLsq; linarith)
    rw [← hDs] at h
    convert h using 1
    · push_cast; ring
    · ring

end Levels

end LinearQuerySynthesis
