/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.TerminalCircuit
import LinearQuerySynthesis.Schedule

/-!
# The recursive circuit: the levels and the induction over the stages (Appendix E)

The circuit is built from the terminal upwards. Level `0` is the terminal circuit `termC 26` on
the dimension `d₀ < 256`; level `i + 1` is the stage circuit `stageC` whose child is the circuit of
level `i`. Every level uses the same fixed gates for every target: only the words read by its
lookups depend on the target.

* `stageC_tagsIn`: a stage reads only its own eight tags and its child's.
* `exists_rowPerm` (the moving-barrier lemma `lemma_2_1`): for a contraction `U` of dimension `d ≥ 256` and
  `s = ⌊d/128⌋` there is a permutation `π` of the indices with `‖D(P_π⁻¹ U)‖ ≤ 1/2`.
* `robustPerm`, `robustPerm_spec`: the row choice computed from the supplied
  matrix `U'` alone (rows passing the barrier certificate for the frame `(16/17) U'_{:,S}`); for
  **every** contraction `U` with `‖U' - U‖ ≤ e ≤ 1/16` it gives `‖D(P_π⁻¹ U)‖ ≤ 1/2`.
* `LevelSpec`: the statement proved for every level: one circuit, independent of the target, with
  the tags of the levels `≤ i`, `26 i + 106` lookups, and words `wd U'` computed from a supplied
  matrix `U'`, with the compressed block within `α` of `U` for **every** unitary `U` of the
  level's dimension and every `U'` with `‖U' - U‖ ≤ τ` (the input tolerance of the level).
* `levelSpec_zero`: the terminal level, with `α = L_{26} (δ + τ/2)`.
* **`levelSpec_succ`**: one stage, with `α ↦ α + 16(4^{-L} + η)` and tolerance `τ` when the child
  has tolerance `16τ` (`feedback_perturbation`). The words of the stage for `U'` are the stage
  words of `V' = P_π⁻¹ U'` (with the robust row choice `π` of `U'`) and, for the child, the words
  of the child's computed targets `F_{V'}(Z(z))`, read at the phase register.
* **`levelSpec_chain`**: along a dimension schedule `d_{i+1} = d_i + ⌊d_{i+1}/128⌋`, every level
  `i ≤ J` satisfies `LevelSpec` with `α_i = L_{26} (δ + τ₀/2) + 16 i (4^{-L} + η)` and tolerance
  `τ₀ 16^{-i}`.
* `card_treg_le`, `card_encReg_le`: the registers of the terminal and of one stage fit in
  `4K₁ + 2K₂ + 1` and `6K₁ + 4K₂ + 1 + K_M(L + 1)` bits (`M ≤ 2^{K_M}`), so level `i` fits in
  `4K₁ + 2K₂ + 1 + i(6K₁ + 4K₂ + 1 + K_M(L + 1))` bits.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section Tags

variable {T : Type*} [DecidableEq T] {M L s K₁ K₂ Q : ℕ} [NeZero M] [NeZero Q] {κ CW CWr : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] (B : ℕ) [NeZero B]

theorem stdPrep_tagsIn' {Tg : Type*} [Fintype Tg] [DecidableEq Tg] (code : Tg → Fin K₁ → ZMod 2)
    {t₁ t₂ : T} {P : T → Prop} (h₁ : P t₁) (h₂ : P t₂) :
    (stdPrep K₁ K₂ Q B code t₁ t₂).TagsIn P :=
  WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl; exacts [h₁, h₂])
    (stdPrep_tagsIn (B := B) code t₁ t₂)

theorem ampC_tagsIn {Y : Type*} [Fintype Y] [DecidableEq Y] {u : WCirc T (K₁ + K₂) Y} {P : T → Prop} (hu : u.TagsIn P)
    (r₀ r₁ : Matrix Y Y ℂ) : (ampC u r₀ r₁).TagsIn P :=
  ⟨hu, trivial, WCirc.tagsIn_adj hu, trivial, hu⟩

theorem unampInC_tagsIn (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    {tc₁ tc₂ tr₁ tr₂ : T} {P : T → Prop} (h₁ : P tc₁) (h₂ : P tc₂) (h₃ : P tr₁) (h₄ : P tr₂) :
    (unampInC (M := M) (s := s) (CW := CW) (K₂ := K₂) (Q := Q) B codeC codeR tc₁ tc₂ tr₁
      tr₂).TagsIn P :=
  ⟨⟨trivial, WCirc.tagsIn_lift _ (stdPrep_tagsIn' B _ h₁ h₂)⟩, trivial,
    WCirc.tagsIn_adj (WCirc.tagsIn_lift _ (stdPrep_tagsIn' B _ h₃ h₄)), trivial, trivial⟩

theorem unampOutC_tagsIn (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    {tc₁ tc₂ tr₁ tr₂ : T} {P : T → Prop} (h₁ : P tc₁) (h₂ : P tc₂) (h₃ : P tr₁) (h₄ : P tr₂) :
    (unampOutC (M := M) (s := s) (CW := CW) (K₂ := K₂) (Q := Q) B codeC codeR tc₁ tc₂ tr₁
      tr₂).TagsIn P :=
  ⟨⟨trivial, WCirc.tagsIn_lift _ (stdPrep_tagsIn' B _ h₁ h₂)⟩, trivial,
    WCirc.tagsIn_adj (WCirc.tagsIn_lift _ (stdPrep_tagsIn' B _ h₃ h₄)), trivial, trivial, trivial⟩

/-- A stage reads only its own eight tags and its child's tags. -/
theorem stageC_tagsIn (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) {tg : Fin 8 → T} (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) {child : WCirc T (K₁ + K₂) CW}
    {P : T → Prop} (htg : ∀ k, P (tg k)) (hch : child.TagsIn P) :
    (stageC (M := M) (s := s) (Q := Q) B codeC codeR codeP tg a₀ idxEq cwr₀ child).TagsIn P :=
  ⟨ampC_tagsIn (unampInC_tagsIn B codeC codeR (htg 0) (htg 1) (htg 2) (htg 3)) _ _,
    ⟨trivial, WCirc.tagsIn_lift _ hch, trivial⟩,
    WCirc.tagsIn_adj (ampC_tagsIn (unampOutC_tagsIn B codeC codeR (htg 4) (htg 5) (htg 2) (htg 3))
      _ _),
    htg 6, trivial, htg 7⟩

end Tags

section RowSelection

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ}

/-- **The row selection** (the moving-barrier lemma `lemma_2_1` with `s = ⌊d/128⌋`): a permutation `π` of the
indices of a contraction `U` with `‖D(P_π⁻¹ U)‖ ≤ 1/2`, where `D` is the block on the last `s`
indices. -/
theorem exists_rowPerm (U : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (hU : ‖U‖ ≤ 1)
    (hd : 256 ≤ Fintype.card κ + s) (hs : s = (Fintype.card κ + s) / 128) :
    ∃ π : Equiv.Perm (κ ⊕ Fin s), ‖blkD (permMat π⁻¹ * U)‖ ≤ 1 / 2 := by
  classical
  set Y : Matrix (κ ⊕ Fin s) (Fin s) ℂ := U.submatrix id Sum.inr with hYdef
  have hY : ‖Y‖ ≤ 1 := (norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU
  have hcard : Fintype.card (κ ⊕ Fin s) = Fintype.card κ + s := by simp
  obtain ⟨I, hIc, hI⟩ := rowSelection_quarter Y hY (by rw [hcard]; exact hd)
    (by rw [hcard, Fintype.card_fin]; exact hs)
  rw [Fintype.card_fin] at hIc
  have h1 : Fintype.card (Fin s) = Fintype.card {x // x ∈ I} := by
    rw [Fintype.card_fin, Fintype.card_coe, hIc]
  have h2 : Fintype.card κ = Fintype.card {x // x ∉ I} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hIc, hcard]; omega
  set e₁ := Fintype.equivOfCardEq h1
  set e₂ := Fintype.equivOfCardEq h2
  refine ⟨(Equiv.sumComm κ (Fin s)).trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ I))),
    ?_⟩
  have hb : blkD (permMat ((Equiv.sumComm κ (Fin s)).trans ((Equiv.sumCongr e₁ e₂).trans
      (Equiv.sumCompl (· ∈ I))))⁻¹ * U) = (restrictRows Y I).submatrix e₁ id := by
    ext a b
    simp only [blkD, toBlocks₂₂, Matrix.of_apply, permMat_mul_apply, inv_inv, restrictRows,
      Matrix.submatrix_apply, id, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, hYdef]
  rw [hb]
  exact (norm_submatrix_le _ e₁.injective Function.injective_id).trans (by linarith)

/-- The rows of a selected set `I` with `|I| = s`, enumerated. -/
noncomputable def rowsEquiv (I : Finset (κ ⊕ Fin s)) (hI : I.card = s) : Fin s ≃ {x // x ∈ I} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hI])

/-- The rows outside a selected set `I` with `|I| = s`, enumerated. -/
noncomputable def rowsCompl (I : Finset (κ ⊕ Fin s)) (hI : I.card = s) : κ ≃ {x // x ∉ I} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hI, Fintype.card_sum, Fintype.card_fin]
    omega)

/-- The permutation putting the rows of `I` on the last `s` indices. -/
noncomputable def permOfRows (I : Finset (κ ⊕ Fin s)) (hI : I.card = s) :
    Equiv.Perm (κ ⊕ Fin s) :=
  (Equiv.sumComm κ (Fin s)).trans ((Equiv.sumCongr (rowsEquiv I hI) (rowsCompl I hI)).trans
    (Equiv.sumCompl (· ∈ I)))

theorem blkD_permOfRows (U : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (I : Finset (κ ⊕ Fin s))
    (hI : I.card = s) :
    ‖blkD (permMat (permOfRows I hI)⁻¹ * U)‖ ≤ ‖restrictRows (U.submatrix id Sum.inr) I‖ := by
  have hb : blkD (permMat (permOfRows I hI)⁻¹ * U) =
      (restrictRows (U.submatrix id Sum.inr) I).submatrix (rowsEquiv I hI) id := by
    ext a b
    simp only [blkD, toBlocks₂₂, Matrix.of_apply, permMat_mul_apply, inv_inv, restrictRows,
      Matrix.submatrix_apply, id, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, permOfRows]
  rw [hb]
  exact norm_submatrix_le _ (Equiv.injective _) Function.injective_id

open Classical in
/-- **The robust row choice**, a function of the supplied matrix `U'` only: rows
`I` with `|I| = s` passing the barrier certificate `‖(16/17) U'_{I,S}‖² < 8s/d` of the moving-barrier lemma for
the rational frame `(16/17) U'_{:,S}`, put on the last `s` indices. -/
noncomputable def robustPerm (U' : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) : Equiv.Perm (κ ⊕ Fin s) :=
  if h : ∃ I : Finset (κ ⊕ Fin s), I.card = s ∧
      ‖restrictRows ((16 / 17 : ℂ) • U'.submatrix id Sum.inr) I‖ ^ 2 <
        8 * Fintype.card (Fin s) / Fintype.card (κ ⊕ Fin s) then
    permOfRows (Classical.choose h) (Classical.choose_spec h).1
  else 1

/-- **The robust row choice works for every nearby exact matrix**: if
`‖U' - U‖ ≤ e ≤ 1/16` for a contraction `U` of dimension `d ≥ 256` and `s = ⌊d/128⌋`, the row
choice of `U'` gives `‖D(P_π⁻¹ U)‖ ≤ 1/2`. -/
theorem robustPerm_spec {U U' : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1) {e : ℝ}
    (hUe : ‖U' - U‖ ≤ e) (he1 : e ≤ 1 / 16) (hd : 256 ≤ Fintype.card κ + s)
    (hs : s = (Fintype.card κ + s) / 128) :
    ‖blkD (permMat (robustPerm U')⁻¹ * U)‖ ≤ 1 / 2 := by
  have hY : ‖U.submatrix id Sum.inr‖ ≤ 1 :=
    (norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU
  have hYe : ‖U'.submatrix id Sum.inr - U.submatrix id Sum.inr‖ ≤ e := by
    have : U'.submatrix id Sum.inr - U.submatrix id Sum.inr = (U' - U).submatrix id Sum.inr := by
      ext a b; simp
    rw [this]; exact (norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe
  have hcard : Fintype.card (κ ⊕ Fin s) = Fintype.card κ + s := by simp
  have hs1 : 1 ≤ Fintype.card (Fin s) := by rw [Fintype.card_fin]; omega
  have h128 : 128 * Fintype.card (Fin s) ≤ Fintype.card (κ ⊕ Fin s) := by
    rw [Fintype.card_fin, hcard]; omega
  obtain ⟨hframe, key, -⟩ := robust_selection hY hYe he1 hs1 h128
  have hex : ∃ I : Finset (κ ⊕ Fin s), I.card = s ∧
      ‖restrictRows ((16 / 17 : ℂ) • U'.submatrix id Sum.inr) I‖ ^ 2 <
        8 * Fintype.card (Fin s) / Fintype.card (κ ⊕ Fin s) := by
    obtain ⟨I, hIc, hI⟩ := lemma_2_1 ((16 / 17 : ℂ) • U'.submatrix id Sum.inr) hframe hs1
      (by omega)
    exact ⟨I, by rw [hIc, Fintype.card_fin], hI⟩
  unfold robustPerm
  split_ifs with h
  · exact (blkD_permOfRows U _ _).trans (key _ (Classical.choose_spec h).2).le
  · exact absurd hex h

end RowSelection

section Widths

variable {M L s K₁ K₂ Q : ℕ} [NeZero M]

theorem card_scr : Fintype.card (Scr K₁ K₂ Q) = 2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q := by
  simp only [Scr, Fintype.card_prod, card_word, Fintype.card_fin]

theorem card_scr_le (hQ : Q ≤ 2 ^ K₂) : Fintype.card (Scr K₁ K₂ Q) ≤ 2 ^ (2 * K₁ + 2 * K₂) := by
  rw [card_scr]
  calc 2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * Q ≤ 2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁) * 2 ^ K₂ :=
        Nat.mul_le_mul_left _ hQ
    _ = 2 ^ (2 * K₁ + 2 * K₂) := by rw [two_mul, two_mul, pow_add, pow_add, pow_add]; ring

/-- The terminal registers fit in `4K₁ + 2K₂ + 1` bits. -/
theorem card_treg_le {d : ℕ} (hdL : d + L ≤ 2 ^ K₁) (hKT : 2 * d ≤ 2 ^ K₁) (hQ : Q ≤ 2 ^ K₂) :
    Fintype.card (TReg d L K₁ K₂ Q) ≤ 2 ^ (4 * K₁ + 2 * K₂ + 1) := by
  have h1 : Fintype.card (TReg d L K₁ K₂ Q) =
      (d + L) * (d * 2 * 2 * Fintype.card (Scr K₁ K₂ Q)) := by
    simp only [TReg, TW, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  rw [h1]
  have h2 : d * 2 * 2 ≤ 2 ^ (K₁ + 1) := by rw [pow_succ]; omega
  calc (d + L) * (d * 2 * 2 * Fintype.card (Scr K₁ K₂ Q))
      ≤ 2 ^ K₁ * (2 ^ (K₁ + 1) * 2 ^ (2 * K₁ + 2 * K₂)) :=
        Nat.mul_le_mul hdL (Nat.mul_le_mul h2 (card_scr_le hQ))
    _ = 2 ^ (4 * K₁ + 2 * K₂ + 1) := by rw [← pow_add, ← pow_add]; congr 1; ring

theorem card_grid : Fintype.card (Grid M L) = M ^ (L + 1) := by
  simp only [Grid, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]; ring

/-- The encoder registers of one stage fit in `6K₁ + 4K₂ + 1 + K_M (L + 1)` bits, where
`M ≤ 2^{K_M}`. -/
theorem card_encReg_le {κ : Type*} [Fintype κ] [DecidableEq κ] {d KM : ℕ}
    (hκ : Fintype.card κ = d) (hKC : 2 * (L + 1) * d ≤ 2 ^ K₁) (hKR : d + s + L ≤ 2 ^ K₁)
    (hQ : Q ≤ 2 ^ K₂) (hM : M ≤ 2 ^ KM) :
    Fintype.card (EncReg M L s κ (WcT K₁ K₂ Q) (Scr K₁ K₂ Q)) ≤
      2 ^ (6 * K₁ + 4 * K₂ + 1 + KM * (L + 1)) := by
  have h1 : Fintype.card (EncReg M L s κ (WcT K₁ K₂ Q) (Scr K₁ K₂ Q)) =
      (d + s + L) * (M ^ (L + 1) * ((L + 1) * d * 2 * 2) *
        (Fintype.card (Scr K₁ K₂ Q) * Fintype.card (Scr K₁ K₂ Q))) := by
    rw [Fintype.card_congr' rfl]
    simp only [EncReg, WcT, Grid, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_fun, ZMod.card, hκ]
    ring
  rw [h1]
  have hM' : M ^ (L + 1) ≤ 2 ^ (KM * (L + 1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hM _
  have h2 : (L + 1) * d * 2 * 2 ≤ 2 ^ (K₁ + 1) := by
    rw [pow_succ, show (L + 1) * d * 2 * 2 = 2 * (L + 1) * d * 2 by ring]
    exact Nat.mul_le_mul_right 2 hKC
  have hS := card_scr_le (K₁ := K₁) hQ
  calc (d + s + L) * (M ^ (L + 1) * ((L + 1) * d * 2 * 2) *
        (Fintype.card (Scr K₁ K₂ Q) * Fintype.card (Scr K₁ K₂ Q)))
      ≤ 2 ^ K₁ * (2 ^ (KM * (L + 1)) * 2 ^ (K₁ + 1) *
        (2 ^ (2 * K₁ + 2 * K₂) * 2 ^ (2 * K₁ + 2 * K₂))) :=
        Nat.mul_le_mul hKR (Nat.mul_le_mul (Nat.mul_le_mul hM' h2) (Nat.mul_le_mul hS hS))
    _ = 2 ^ (6 * K₁ + 4 * K₂ + 1 + KM * (L + 1)) := by
        simp only [← pow_add]; congr 1; ring

theorem le_rec_bound {Q B : ℕ} (hB : 0 < B) : Q ≤ (Q + 1) * (Q + 1) * B :=
  calc Q ≤ Q + 1 := Nat.le_succ Q
    _ ≤ (Q + 1) * (Q + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos Q)
    _ ≤ (Q + 1) * (Q + 1) * B := Nat.le_mul_of_pos_right _ hB

end Widths

section Levels

variable (J L K₁ K₂ : ℕ)

/-- **The statement for the circuit of one level** (level `0` is the terminal): a register `R`
of at most `2^w` states whose index register is `V ⊕ Fin L` with `|V| = d`, **one circuit** `c`
(the same for every target) with the tags of the levels `≤ i` and `26 i + 106` lookups, and for
every supplied matrix `U'` the words `wd U'`, such that the compressed block between the data
ports `|a⟩ ↦ idxEq⁻¹(a, rw₀)` is within `α` of `U` for every unitary `U` and every `U'` with
`‖U' - U‖ ≤ τ`. -/
def LevelSpec (i d : ℕ) (α : ℝ) (w : ℕ) (τ : ℝ) : Prop :=
  ∃ (V R RW : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V) (_ : Enum V) (_ : Fintype R)
    (_ : DecidableEq R) (_ : Fintype RW) (_ : DecidableEq RW) (idxEq : R ≃ (V ⊕ Fin L) × RW)
    (rw₀ : RW) (_ : V) (c : WCirc (Fin (J + 1) × Fin 8) (K₁ + K₂) R)
    (wd : Matrix V V ℂ → Fin (J + 1) × Fin 8 → R → Fin (K₁ + K₂) → ZMod 2),
    Fintype.card V = d ∧ Fintype.card R ≤ 2 ^ w ∧ c.IsUnitary ∧ c.TagsIn (fun t => t.1.val ≤ i) ∧
      c.queries = 26 * i + 106 ∧
      ∀ U ∈ unitaryGroup V ℂ, ∀ U' : Matrix V V ℂ, ‖U' - U‖ ≤ τ →
        ‖(Matrix.of fun a a' => c.evalW (wd U')
          (idxEq.symm (Sum.inl a, rw₀)) (idxEq.symm (Sum.inl a', rw₀))) - U‖ ≤ α

variable {J L K₁ K₂}

/-- **The terminal level**: the amplified terminal circuit with `q = 26`, with
input tolerance `τ ≤ 1`. -/
theorem levelSpec_zero {Q B : ℕ} [NeZero Q] [NeZero B] {d : ℕ} (hd1 : 1 ≤ d) (hd : d < 256)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ1 : τ ≤ 1) (hKT : 2 * d ≤ 2 ^ K₁) (hdL : d + L ≤ 2 ^ K₁)
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q) (hBB : 2 * Real.pi / δ ≤ B) :
    LevelSpec J L K₁ K₂ 0 d (ampLip 26 * (δ + τ / 2)) (4 * K₁ + 2 * K₂ + 1) τ := by
  have : NeZero d := ⟨by omega⟩
  have ht : ((0 : Fin (J + 1)), (0 : Fin 8)) ≠ ((0 : Fin (J + 1)), (1 : Fin 8)) := by
    simp [Prod.ext_iff]
  refine ⟨Fin d, TReg d L K₁ K₂ Q, TW d K₁ K₂ Q, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Equiv.refl _, tw₀, 0,
    termC B ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    fun U => termWord B U ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)),
    Fintype.card_fin d, ?_, isUnitary_termC B _ _ 26, ?_, ?_, ?_⟩
  · exact card_treg_le hdL hKT (le_trans (le_rec_bound (NeZero.pos B)) hrec)
  · exact WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl <;> simp)
      (termC_tagsIn B _ _ 26)
  · rw [queries_termC]
  · intro U hU U' hUe
    have h := termC_bound (L := L) hd1 hd hU ((norm_nonneg _).trans hUe) hτ1 hUe hδ hKT hrec hQ
      hBB ht
    rw [tPortM, basisEmb_compress] at h
    refine h.trans ?_
    have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
    gcongr

/-- **One stage** (Appendices D and E, with the input precision of Appendix E.6): from a level-`i`
circuit on dimension `d` with error `α` and tolerance `τ_c ≥ 16τ`, the stage circuit on dimension
`d + s` (`s = ⌊(d+s)/128⌋`, `d + s ≥ 256`) has error `α + 16(4^{-L} + η)` and tolerance `τ`,
when `τ ≤ 1/16` and `δ + 2(L+1)² τ ≤ η/8`. -/
theorem levelSpec_succ {P M Q B : ℕ} [NeZero M] [NeZero Q] [NeZero B] {i d s : ℕ} {α η δ τ τc : ℝ}
    {w KM : ℕ} (h : LevelSpec J L K₁ K₂ i d α w τc) (hi : i + 1 ≤ J) (hd : 256 ≤ d + s)
    (hs : s = (d + s) / 128) (hP : P.Prime) (hsP : s < P) (hLP : L < P) (hM : L * (P - 1) < M)
    (hL1 : 1 ≤ L) (hLM : 2 * L < M) (hη : 0 < η) (hKC : 2 * (L + 1) * d ≤ 2 ^ K₁)
    (hKR : d + s + L ≤ 2 ^ K₁) (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (hMK : M ≤ 2 ^ KM)
    (hδ : 0 < δ) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q) (hBB : 2 * Real.pi / δ ≤ B) (hα : 0 ≤ α)
    (hτ1 : τ ≤ 1 / 16) (hτc : 16 * τ ≤ τc) (hτ3 : 2 * ((L : ℝ) + 1) ^ 2 * τ ≤ 1 / 3)
    (hδτ : δ + 2 * ((L : ℝ) + 1) ^ 2 * τ ≤ η / 8) :
    LevelSpec J L K₁ K₂ (i + 1) (d + s) (α + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η))
      (w + (6 * K₁ + 4 * K₂ + 1 + KM * (L + 1))) τ := by
  obtain ⟨V, R, RW, iV, jV, nV, eV, iR, jR, iW, jW, idxEq, rw₀, a₀, c, wd, hcard, hcR, hcU, hcT,
    hcq, hcb⟩ := h
  set tg : Fin 8 → Fin (J + 1) × Fin 8 := fun k => (⟨i + 1, by omega⟩, k) with htgdef
  have htg : Function.Injective tg := fun k k' hk => by
    simpa [htgdef] using congrArg Prod.snd hk
  refine ⟨V ⊕ Fin s, SReg M L s K₁ K₂ Q V R,
    (((Grid M L × (Fin (L + 1) × V)) × WcT K₁ K₂ Q) × (Scr K₁ K₂ Q × Bool)) × R,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Equiv.prodAssoc _ _ _,
    (((tgt₀ a₀, wc₀), (scr₀, false)), childPort idxEq rw₀ a₀), Sum.inl a₀,
    stageC (M := M) (s := s) (Q := Q) B (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq rw₀ c,
    fun U' => stageWord P B tg a₀ (permMat (robustPerm U')⁻¹ * U') (robustPerm U')
      (fun z => wd (feedback (permMat (robustPerm U')⁻¹ * U') (gridPhase P z))),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hcard]
  · have hE := card_encReg_le (M := M) (L := L) (s := s) (K₁ := K₁) (K₂ := K₂) (Q := Q)
      (κ := V) hcard hKC hKR (le_trans (le_rec_bound (NeZero.pos B)) hrec) hMK
    rw [show Fintype.card (SReg M L s K₁ K₂ Q V R) =
        Fintype.card (EncReg M L s V (WcT K₁ K₂ Q) (Scr K₁ K₂ Q)) * Fintype.card R from
      Fintype.card_prod _ _, pow_add, mul_comm (2 ^ w)]
    exact Nat.mul_le_mul hE hcR
  · exact isUnitary_stageC B _ _ _ tg a₀ idxEq rw₀ hcU
  · exact stageC_tagsIn B _ _ _ a₀ idxEq rw₀ (fun k => le_refl _)
      (WCirc.tagsIn_mono (fun t ht => by omega) hcT)
  · rw [queries_stageC, hcq]; ring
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
    have hb := stageC_bound (P := P) (M := M) (Q := Q) (B := B) hP hsP hLP hM hL1 hLM hVs hD hη
      hKC' hKR' hrec hδ hQ hBB he0 hVe hτ3 hδτ htg a₀ idxEq rw₀ hcU hchT
      (fun z => wd (feedback (permMat π⁻¹ * U') (gridPhase P z))) hα hchild π
    have hπU : permMat π * (permMat π⁻¹ * U) = U := by
      rw [← Matrix.mul_assoc, permMat_mul, mul_inv_cancel, permMat_one, Matrix.one_mul]
    rw [hπU] at hb
    refine le_of_eq_of_le ?_ hb
    congr 2
    rw [portIn, withZero_basisEmb, basisEmb_compress]
    rfl

/-- **The induction over the stages**: along a dimension schedule `d_{i+1} = d_i + ⌊d_{i+1}/128⌋`
(with `d_{i+1} ≥ 256` and `1 ≤ d_0 < 256`), every level `i ≤ J` satisfies `LevelSpec` with
`α_i = L_{26} (δ + τ₀/2) + 16 i (4^{-L} + η)` and input tolerance `τ₀ 16^{-i}`. -/
theorem levelSpec_chain {D : ℕ → ℕ} {Nmax : ℕ} (hD0 : 1 ≤ D 0) (hD0' : D 0 < 256)
    (hstep : ∀ i < J, 256 ≤ D (i + 1) ∧ D (i + 1) = D i + D (i + 1) / 128)
    (hDmax : ∀ i ≤ J, D i ≤ Nmax) {P M Q B KM : ℕ} [NeZero M] [NeZero Q] [NeZero B]
    (hP : P.Prime) (hNP : Nmax < P) (hLP : L < P) (hM : L * (P - 1) < M) (hL1 : 1 ≤ L)
    (hLM : 2 * L < M) {η δ τ₀ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hτ₀ : 0 ≤ τ₀)
    (hτ1 : τ₀ ≤ 1 / 16) (hτ3 : 2 * ((L : ℝ) + 1) ^ 2 * τ₀ ≤ 1 / 3)
    (hδτ : δ + 2 * ((L : ℝ) + 1) ^ 2 * τ₀ ≤ η / 8)
    (hK : 2 * (L + 1) * Nmax ≤ 2 ^ K₁) (hK' : Nmax + L ≤ 2 ^ K₁)
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (hMK : M ≤ 2 ^ KM) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) :
    ∀ i ≤ J, LevelSpec J L K₁ K₂ i (D i)
      (ampLip 26 * (δ + τ₀ / 2) + i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)))
      (4 * K₁ + 2 * K₂ + 1 + i * (6 * K₁ + 4 * K₂ + 1 + KM * (L + 1))) (τ₀ * (1 / 16) ^ i) := by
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
    simpa using levelSpec_zero (J := J) (L := L) hD0 hD0' hδ (by linarith) hKT hdL hrec hQ hBB
  | succ i ih =>
    intro hi
    obtain ⟨h256, hDs⟩ := hstep i (by omega)
    have hDi := hDmax i (by omega)
    have hDi1 := hDmax (i + 1) hi
    have hα : 0 ≤ ampLip 26 * (δ + τ₀ / 2) + i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) := by
      positivity
    have hp1 : ((1 : ℝ) / 16) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hτle : τ₀ * (1 / 16) ^ (i + 1) ≤ τ₀ := mul_le_of_le_one_right hτ₀ hp1
    have h := levelSpec_succ (P := P) (M := M) (Q := Q) (B := B) (s := D (i + 1) / 128)
      (τ := τ₀ * (1 / 16) ^ (i + 1)) (ih (by omega)) hi (by rw [← hDs]; exact h256) (by rw [← hDs]) hP
      (by have := Nat.div_le_self (D (i + 1)) 128; omega) hLP hM hL1 hLM hη
      (by calc 2 * (L + 1) * D i ≤ 2 * (L + 1) * Nmax := Nat.mul_le_mul_left _ hDi
              _ ≤ 2 ^ K₁ := hK)
      (by rw [← hDs]; omega) hrec hMK hδ hQ hBB hα (hτle.trans hτ1)
      (le_of_eq (by rw [pow_succ]; ring))
      ((mul_le_mul_of_nonneg_left hτle hLsq).trans hτ3)
      (by have := mul_le_mul_of_nonneg_left hτle hLsq; linarith)
    rw [← hDs] at h
    convert h using 1
    · push_cast; ring
    · ring

end Levels

end LinearQuerySynthesis
