/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Construction
import LinearQuerySynthesis.Exec.RowRecs

/-!
# The circuit proof for any evaluator meeting explicit tolerances

The recursive circuit does not depend on how its words were computed. Here the words of every
level are built from an **evaluator output**: at each stage the row permutation `π` and the records
of the column and row states, and for every phase point the child's output; at the terminal the
records of the columns. `Good` states the tolerances that such an output must meet, always for the
**exact** matrices along the permutations that the evaluator itself chose:

* at a stage with exact matrix `U` and the evaluator's permutation `π`, with `V = P_π⁻¹ U`:
  `‖D(V)‖ ≤ 1/2` (the contraction test), and valid records that prepare the column states of `V`
  and `V†` within `η/8` in `ℓ²` (`StageGood`);
* the child output at the phase point `z` is good for the exact child target `F_V(Z(z))`;
* at the terminal, valid records whose column `j` prepares `U_{:,j}/2` within `ν` (`TermGood`).

The two lookups of each preparation read the same records, so they are consistent by
construction. The row states do not depend on the target: their records are fixed (`discRecs` of
`rowState`), as in `oracle_synthesis`.

* `LevelSpecG`: one circuit for the level, whose compressed block is within `α` of `U` for every
  unitary `U` and **every** output good for `U`.
* `levelSpecG_zero`, `levelSpecG_succ`, **`levelSpecG_chain`**: the terminal, one stage, and the
  induction along the dimensions `d_{i+1} = d_i + s_{i+1}`, with error
  `L_{26} ν + 16 i (4^{-L} + η)`.
* `exOut`, `exTree`, **`exTree_good`**: the evaluator of `oracle_synthesis` (exact arithmetic on a
  supplied complex matrix, with the robust row choice) meets the tolerances when the supplied
  matrix is within `τ₀ 16^{-i}` of the exact one.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section Outputs

variable (M L : ℕ)

/-- **The evaluator's output for one stage** on the index type `Fin k ⊕ Fin s`: the row
permutation and the records of the column states of `V` and `V†` for every index and phase point.
(The row states do not depend on the target; their records are fixed, `discRecs` of `rowState`.) -/
structure StageOut (k s : ℕ) where
  /-- The row permutation. -/
  perm : Equiv.Perm (Fin k ⊕ Fin s)
  /-- The records of the column states of `V = P_π⁻¹ U`. -/
  colIn : (Fin k ⊕ Fin s) ⊕ Fin L → Grid M L → Recs ((Fin (L + 1) × Fin k) ⊕ Unit)
  /-- The records of the column states of `V†`. -/
  colOut : (Fin k ⊕ Fin s) ⊕ Fin L → Grid M L → Recs ((Fin (L + 1) × Fin k) ⊕ Unit)

/-- The evaluator's output for the terminal: the records of the terminal columns. -/
abbrev TermOut (d : ℕ) := Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)

/-- The dimensions of the levels: `d_0` and `d_{i+1} = d_i + s_{i+1}`. -/
def dimR (d₀ : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => d₀
  | i + 1 => dimR d₀ s i + s (i + 1)

theorem dimR_pos {d₀ : ℕ} (s : ℕ → ℕ) (hd0 : 1 ≤ d₀) (i : ℕ) : 1 ≤ dimR d₀ s i := by
  induction i with
  | zero => exact hd0
  | succ i ih => simp only [dimR]; omega

/-- **The evaluator's output for level `i`**: the terminal records at level `0`; at level `i + 1`
the stage output and, for every phase point, the output of level `i`. -/
def EvalTree (d₀ : ℕ) (s : ℕ → ℕ) : ℕ → Type
  | 0 => TermOut L d₀
  | i + 1 => StageOut M L (dimR d₀ s i) (s (i + 1)) × (Grid M L → EvalTree d₀ s i)

end Outputs

section Good

variable {M L : ℕ} [NeZero M] (P Q B : ℕ) (η ν : ℝ)

/-- The matrix of a stage on `Fin (k + s)` seen on `Fin k ⊕ Fin s` and permuted by the evaluator's
row choice, `V = P_π⁻¹ U`. -/
noncomputable def stageMat {k s : ℕ} (U : Matrix (Fin (k + s)) (Fin (k + s)) ℂ)
    (π : Equiv.Perm (Fin k ⊕ Fin s)) : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ :=
  permMat π⁻¹ * U.submatrix finSumFinEquiv finSumFinEquiv

/-- **The terminal tolerance**: valid records whose column `j` prepares `U_{:,j}/2` within `ν` on
the output labels. -/
def TermGood (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) (rt : TermOut L d) : Prop :=
  ∀ j, (rt (Sum.inl j)).Valid Q B ∧
    ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2

/-- **The stage tolerances**, for the exact `V = P_π⁻¹ U` with the evaluator's permutation `π`:
the contraction test `‖D(V)‖ ≤ 1/2`, and valid records preparing the column states of `V` and `V†`
within `η/8`. -/
def StageGood {k s : ℕ} (U : Matrix (Fin (k + s)) (Fin (k + s)) ℂ) (o : StageOut M L k s) : Prop :=
  ‖blkD (stageMat U o.perm)‖ ≤ 1 / 2 ∧
  (∀ x z, (o.colIn (Sum.inl x) z).Valid Q B ∧ ∑ ma : Fin (L + 1) × Fin k,
    ‖recAmp Q B (o.colIn (Sum.inl x) z) (Sum.inl ma) -
      colVec P (stageMat U o.perm) x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2) ∧
  (∀ x z, (o.colOut (Sum.inl x) z).Valid Q B ∧ ∑ ma : Fin (L + 1) × Fin k,
    ‖recAmp Q B (o.colOut (Sum.inl x) z) (Sum.inl ma) -
      colVec P (stageMat U o.perm)ᴴ x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2)

/-- **Good evaluator output** (the explicit tolerances): the stage tolerances at every stage for
the exact matrix along the evaluator's permutations, the children good for the exact child
targets `F_V(Z(z))`, and the terminal tolerance. -/
def Good (d₀ : ℕ) (s : ℕ → ℕ) :
    (i : ℕ) → Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ → EvalTree M L d₀ s i → Prop
  | 0, U, rt => TermGood (L := L) Q B ν d₀ U rt
  | i + 1, U, tr => StageGood P Q B η (s := s (i + 1)) U tr.1 ∧
      ∀ z, Good d₀ s i (feedback (stageMat U tr.1.perm) (gridPhase P z)) (tr.2 z)

end Good

section Levels

variable (J L K₁ K₂ : ℕ)

/-- **The statement for one level with any evaluator**: one circuit `c` (the same for every
target) on a register `R` of at most `2^w` states whose index register is `Fin d ⊕ Fin L`, with the
tags of the levels `≤ i` and `26 i + 106` lookups, and words `wd o` built from an evaluator output
`o`, such that the compressed block is within `α` of `U` for every unitary `U` and every output
`o` with `good U o`. The register is numbered, `encR : R ≃ Fin cR`, and the words are the given
function `W` of the output, the tag and the number of the register value: this is what the
executable oracle evaluates. -/
def LevelSpecG (i d : ℕ) (α : ℝ) (w : ℕ) (Tr : Type) (good : Matrix (Fin d) (Fin d) ℂ → Tr → Prop)
    (cR : ℕ) (W : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2) : Prop :=
  ∃ (R RW : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Fintype RW) (_ : DecidableEq RW)
    (idxEq : R ≃ (Fin d ⊕ Fin L) × RW) (rw₀ : RW) (c : WCirc (Fin (J + 1) × Fin 8) (K₁ + K₂) R)
    (wd : Tr → Fin (J + 1) × Fin 8 → R → Fin (K₁ + K₂) → ZMod 2) (encR : R ≃ Fin cR),
    Fintype.card R ≤ 2 ^ w ∧ c.IsUnitary ∧ c.TagsIn (fun t => t.1.val ≤ i) ∧
      c.queries = 26 * i + 106 ∧ (∀ o t y, wd o t y = W o t (encR y)) ∧
      ∀ U ∈ unitaryGroup (Fin d) ℂ, ∀ o : Tr, good U o →
        ‖(Matrix.of fun a a' => c.evalW (wd o) (idxEq.symm (Sum.inl a, rw₀))
          (idxEq.symm (Sum.inl a', rw₀))) - U‖ ≤ α

variable {J L K₁ K₂}

theorem LevelSpecG.mono {i d w w' : ℕ} {α α' : ℝ} {Tr : Type}
    {good : Matrix (Fin d) (Fin d) ℂ → Tr → Prop} {cR : ℕ}
    {W : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2}
    (h : LevelSpecG J L K₁ K₂ i d α w Tr good cR W)
    (hα : α ≤ α') (hw : w ≤ w') : LevelSpecG J L K₁ K₂ i d α' w' Tr good cR W := by
  obtain ⟨R, RW, iR, jR, iW, jW, idxEq, rw₀, c, wd, encR, h0, h1, h2, h3, hW, h4⟩ := h
  exact ⟨R, RW, iR, jR, iW, jW, idxEq, rw₀, c, wd, encR,
    h0.trans (Nat.pow_le_pow_right (by norm_num) hw), h1, h2, h3, hW,
    fun U hU o ho => (h4 U hU o ho).trans hα⟩

/-- **The terminal words on numbered registers**: the words of `termWordR` at the register value
with number `v` (and `0` for numbers out of range). -/
def termWordN {T : Type*} [DecidableEq T] (d L K₁ K₂ Q B : ℕ) [NeZero d] [NeZero Q] [NeZero B]
    (t₁ t₂ : T) (rt : TermOut L d) (t : T) (v : ℕ) : Fin (K₁ + K₂) → ZMod 2 :=
  if h : v < Enum.card (TReg d L K₁ K₂ Q) then
    termWordR (d := d) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) B rt t₁ t₂ t
      (Enum.equiv.symm ⟨v, h⟩)
  else 0

/-- The tags of the stage at level `i + 1`. -/
def tgAt (J i : ℕ) (k : Fin 8) : Fin (J + 1) × Fin 8 := (Fin.ofNat (J + 1) (i + 1), k)

theorem tgAt_injective (J i : ℕ) : Function.Injective (tgAt J i) := fun k k' hk => by
  simpa [tgAt] using congrArg Prod.snd hk

theorem tgAt_fst {J i : ℕ} (hi : i + 1 ≤ J) (k : Fin 8) : ((tgAt J i k).1 : ℕ) = i + 1 := by
  simp [tgAt, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)]

/-- The word function of a stage with the explicit row records does not depend on the child's
register beyond the child's words. -/
theorem stageWordR_unit {T : Type*} [DecidableEq T] {M L s K₁ K₂ Q : ℕ} [NeZero M] [NeZero Q]
    {κ CW : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ] (B : ℕ) [NeZero B]
    (tg : Fin 8 → T) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → Grid M L → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (rr : Grid M L × (Fin (L + 1) × κ) → Recs (TgR L s κ)) (π : Equiv.Perm (κ ⊕ Fin s))
    (Gch : Grid M L → T → CW → Fin (K₁ + K₂) → ZMod 2) (t : T)
    (y : SReg M L s K₁ K₂ Q κ CW) :
    stageWordR (Q := Q) B tg a₀ rcIn rcOut rr π Gch t y =
      stageWordR (CW := Unit) (Q := Q) B tg a₀ rcIn rcOut rr π (fun z t _ => Gch z t y.2) t
        (y.1, ()) := rfl

/-- **The stage words on numbered registers**: the register number `v` splits into the number of
the encoder registers, `v / cR`, and the number of the child's register, `v mod cR`; the words are
those of `stageWordR` with the executable row records and the child's words `Wc`. -/
def stageWordN {T : Type*} [DecidableEq T] (P M L s K₁ K₂ Q B : ℕ) [NeZero M] [NeZero Q]
    [NeZero B] {d : ℕ} [NeZero d] {Tr : Type} (tg : Fin 8 → T)
    (Wc : Tr → T → ℕ → Fin (K₁ + K₂) → ZMod 2) (cR : ℕ) (o : StageOut M L d s × (Grid M L → Tr))
    (t : T) (v : ℕ) : Fin (K₁ + K₂) → ZMod 2 :=
  if h : v / cR < Enum.card (EncReg M L s (Fin d) (WcT K₁ K₂ Q) (Scr K₁ K₂ Q)) then
    stageWordR (CW := Unit) (Q := Q) B tg (0 : Fin d) o.1.colIn o.1.colOut
      (fun t => Exec.rowRecsQ (s := s) P Q t) o.1.perm (fun z t _ => Wc (o.2 z) t (v % cR)) t
      (Enum.equiv.symm ⟨v / cR, h⟩, ())
  else 0

/-- **The terminal level for any evaluator**: the amplified terminal circuit with
`q = 26` and words from the terminal records; error `L_{26} ν` for records within `ν`. -/
theorem levelSpecG_zero {Q B : ℕ} [NeZero Q] [NeZero B] {d : ℕ} (hd1 : 1 ≤ d) (hd : d < 256)
    {ν : ℝ} (hν : 0 ≤ ν) (hKT : 2 * d ≤ 2 ^ K₁) (hdL : d + L ≤ 2 ^ K₁)
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) :
    LevelSpecG J L K₁ K₂ 0 d (ampLip 26 * ν) (4 * K₁ + 2 * K₂ + 1) (TermOut L d)
      (TermGood (L := L) Q B ν d) (Enum.card (TReg d L K₁ K₂ Q))
      (haveI : NeZero d := ⟨by omega⟩
       termWordN d L K₁ K₂ Q B ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8))) := by
  have : NeZero d := ⟨by omega⟩
  have ht : ((0 : Fin (J + 1)), (0 : Fin 8)) ≠ ((0 : Fin (J + 1)), (1 : Fin 8)) := by
    simp [Prod.ext_iff]
  refine ⟨TReg d L K₁ K₂ Q, TW d K₁ K₂ Q, inferInstance, inferInstance, inferInstance,
    inferInstance, Equiv.refl _, tw₀,
    termC B ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    fun rt => termWordR B rt ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)),
    Enum.equiv, ?_, isUnitary_termC B _ _ 26, ?_, ?_, ?_, ?_⟩
  · exact card_treg_le hdL hKT (le_trans (le_rec_bound (NeZero.pos B)) hrec)
  · exact WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl <;> simp)
      (termC_tagsIn B _ _ 26)
  · rw [queries_termC]
  · intro rt t y
    simp only [termWordN, dite_eq_left (Enum.equiv y).2, Fin.eta, Equiv.symm_apply_apply]
  · intro U hU rt hrt
    have h := termC_boundR (L := L) hd1 hd hU hKT hrec (fun j => (hrt j).1) hν (fun j => (hrt j).2)
      ht
    rw [tPortM, basisEmb_compress] at h
    exact h

/-- **One stage for any evaluator** (Appendices D and E): from a level-`i` circuit on dimension `d`
with error `α` for every output good for its target, the stage circuit on dimension `d + s` has
error `α + 16(4^{-L} + η)` for every stage output meeting the stage tolerances whose children are
good for the exact child targets. -/
theorem levelSpecG_succ {P M Q B : ℕ} [NeZero M] [NeZero Q] [NeZero B] {i d s : ℕ} {α η : ℝ}
    {w KM : ℕ} {Tr : Type} {good : Matrix (Fin d) (Fin d) ℂ → Tr → Prop} {cR : ℕ}
    {W : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2}
    (h : LevelSpecG J L K₁ K₂ i d α w Tr good cR W) (hi : i + 1 ≤ J) (hd1 : 1 ≤ d)
    (hP : P.Prime) (hsP : s < P) (hLP : L < P) (hM : L * (P - 1) < M)
    (hL1 : 1 ≤ L) (hLM : 2 * L < M) (hη : 0 < η) (hKC : 2 * (L + 1) * d ≤ 2 ^ K₁)
    (hKR : d + s + L ≤ 2 ^ K₁) (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (hMK : M ≤ 2 ^ KM)
    (hα : 0 ≤ α) {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ η / 8) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) :
    LevelSpecG J L K₁ K₂ (i + 1) (d + s) (α + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η))
      (w + (6 * K₁ + 4 * K₂ + 1 + KM * (L + 1))) (StageOut M L d s × (Grid M L → Tr))
      (fun U o => StageGood P Q B η U o.1 ∧
        ∀ z, good (feedback (stageMat U o.1.perm) (gridPhase P z)) (o.2 z))
      (Enum.card (EncReg M L s (Fin d) (WcT K₁ K₂ Q) (Scr K₁ K₂ Q)) * cR)
      (haveI : NeZero d := ⟨by omega⟩
       stageWordN P M L s K₁ K₂ Q B (d := d) (tgAt J i) W cR) := by
  have _ := hBB  -- not needed by this proof; kept in the statement
  obtain ⟨R, RW, iR, jR, iW, jW, idxEq, rw₀, c, wd, encR, hcR, hcU, hcT, hcq, hW, hcb⟩ := h
  have : NeZero d := ⟨by omega⟩
  set a₀ : Fin d := 0 with ha₀
  set tg : Fin 8 → Fin (J + 1) × Fin 8 := tgAt J i with htgdef
  have htg : Function.Injective tg := tgAt_injective J i
  have hcR0 : 0 < cR := by
    have := (encR (idxEq.symm (Sum.inl a₀, rw₀))).2; omega
  set e : Fin d ⊕ Fin s ≃ Fin (d + s) := finSumFinEquiv with he
  set rwS : (((Grid M L × (Fin (L + 1) × Fin d)) × WcT K₁ K₂ Q) × (Scr K₁ K₂ Q × Bool)) × R :=
    (((tgt₀ a₀, wc₀), (scr₀, false)), childPort idxEq rw₀ a₀) with hrwS
  set idxS : SReg M L s K₁ K₂ Q (Fin d) R ≃ (Fin (d + s) ⊕ Fin L) ×
      ((((Grid M L × (Fin (L + 1) × Fin d)) × WcT K₁ K₂ Q) × (Scr K₁ K₂ Q × Bool)) × R) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.sumCongr e (Equiv.refl _))
      (Equiv.refl _)) with hidxS
  refine ⟨SReg M L s K₁ K₂ Q (Fin d) R,
    (((Grid M L × (Fin (L + 1) × Fin d)) × WcT K₁ K₂ Q) × (Scr K₁ K₂ Q × Bool)) × R,
    inferInstance, inferInstance, inferInstance, inferInstance, idxS, rwS,
    stageC (M := M) (s := s) (Q := Q) B (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq rw₀ c,
    fun o => stageWordR B tg a₀ o.1.colIn o.1.colOut (fun t => Exec.rowRecsQ (s := s) P Q t)
      o.1.perm (fun z => wd (o.2 z)),
    (Equiv.prodCongr Enum.equiv encR).trans finProdFinEquiv,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hE := card_encReg_le (M := M) (L := L) (s := s) (K₁ := K₁) (K₂ := K₂) (Q := Q)
      (κ := Fin d) (Fintype.card_fin d) hKC hKR (le_trans (le_rec_bound (NeZero.pos B)) hrec)
      hMK
    rw [show Fintype.card (SReg M L s K₁ K₂ Q (Fin d) R) =
        Fintype.card (EncReg M L s (Fin d) (WcT K₁ K₂ Q) (Scr K₁ K₂ Q)) * Fintype.card R from
      Fintype.card_prod _ _, pow_add, mul_comm (2 ^ w)]
    exact Nat.mul_le_mul hE hcR
  · exact isUnitary_stageC B _ _ _ tg a₀ idxEq rw₀ hcU
  · exact stageC_tagsIn B _ _ _ a₀ idxEq rw₀ (fun k => le_of_eq (tgAt_fst hi k))
      (WCirc.tagsIn_mono (fun t ht => by omega) hcT)
  · rw [queries_stageC, hcq]; ring
  · intro o t y
    have hlt := (encR y.2).2
    have hv : ((((Equiv.prodCongr Enum.equiv encR).trans finProdFinEquiv) y : Fin _) : ℕ) =
        (encR y.2 : ℕ) + cR * (Enum.equiv y.1 : ℕ) := rfl
    have hdiv : (((Equiv.prodCongr Enum.equiv encR).trans finProdFinEquiv) y : ℕ) / cR =
        (Enum.equiv y.1 : ℕ) := by
      rw [hv, Nat.add_mul_div_left _ _ hcR0, Nat.div_eq_of_lt hlt, zero_add]
    have hmod : (((Equiv.prodCongr Enum.equiv encR).trans finProdFinEquiv) y : ℕ) % cR =
        (encR y.2 : ℕ) := by
      rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    beta_reduce
    rw [stageWordR_unit]
    unfold stageWordN
    rw [dite_eq_left (by rw [hdiv]; exact (Enum.equiv y.1).2)]
    have e1 : Enum.equiv.symm ⟨(((Equiv.prodCongr Enum.equiv encR).trans finProdFinEquiv) y : ℕ) /
        cR, by rw [hdiv]; exact (Enum.equiv y.1).2⟩ = y.1 := by
      apply Enum.equiv.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext hdiv
    rw [e1, hmod]
    congr 1
    funext z t' u
    exact hW _ _ _
  · intro U hU o ho
    obtain ⟨⟨hD, hIn, hOut⟩, hch⟩ := ho
    set π := o.1.perm with hπ
    set Ur : Matrix (Fin d ⊕ Fin s) (Fin d ⊕ Fin s) ℂ := U.submatrix e e with hUr
    have hUr' : Ur ∈ unitaryGroup (Fin d ⊕ Fin s) ℂ := WCirc.submatrix_equiv_mem_unitaryGroup hU e
    have hVs : permMat π⁻¹ * Ur ∈ unitaryGroup (Fin d ⊕ Fin s) ℂ :=
      Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hUr'
    have hKC' : Fintype.card (TgC L (Fin d)) ≤ 2 ^ K₁ := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      calc (L + 1) * d * 2 = 2 * (L + 1) * d := by ring
        _ ≤ 2 ^ K₁ := hKC
    have hKR' : Fintype.card (TgR L s (Fin d)) ≤ 2 ^ K₁ := by
      simp only [Fintype.card_sum, Fintype.card_fin]; exact hKR
    have hchT : c.TagsIn fun t => t ∉ Set.range tg := WCirc.tagsIn_mono (fun t ht => by
      rintro ⟨k, rfl⟩
      simp only [htgdef] at ht
      rw [tgAt_fst hi k] at ht
      omega) hcT
    have hchild : ∀ z : Grid M L, ‖(Matrix.of fun a a' =>
        c.evalW (wd (o.2 z)) (childPort idxEq rw₀ a) (childPort idxEq rw₀ a')) -
          feedback (permMat π⁻¹ * Ur) (gridPhase P z)‖ ≤ α := fun z =>
      hcb _ (feedback_mem_unitaryGroup hVs (gridPhase_mem_unitaryGroup P z) hD (by norm_num)) _
        (hch z)
    have hRows := Exec.rowRecsQ_good (P := P) (M := M) (L := L) (s := s) (κ := Fin d) (Q := Q)
      (B := B) hP hsP hLP hM (NeZero.pos B) hδ hδ8 (q_bound hδ hKR' hQ)
    have hb := stageC_boundR (P := P) (M := M) (Q := Q) (B := B) hP hsP hLP hM hL1 hLM hVs hD hη
      hKC' hKR' hrec (fun x z => (hIn x z).1) (fun x z => (hOut x z).1) (fun t => (hRows t).1)
      (fun x z => (hIn x z).2) (fun x z => (hOut x z).2) (fun t => (hRows t).2) htg a₀ idxEq rw₀
      hcU hchT (fun z => wd (o.2 z)) hα hchild π
    have hπU : permMat π * (permMat π⁻¹ * Ur) = Ur := by
      rw [← Matrix.mul_assoc, permMat_mul, mul_inv_cancel, permMat_one, Matrix.one_mul]
    rw [hπU] at hb
    refine le_trans (le_of_eq ?_) ((norm_submatrix_le _ e.symm.injective e.symm.injective).trans hb)
    congr 1
    rw [portIn, withZero_basisEmb, basisEmb_compress]
    ext a a'
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.submatrix_apply, hUr,
      Equiv.apply_symm_apply]
    rfl


/-- The numbers of register values of the levels: the terminal registers, and at each stage the
encoder registers times the child's register. -/
def cRB (M L K₁ K₂ Q : ℕ) [NeZero M] (d₀ : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => Enum.card (TReg d₀ L K₁ K₂ Q)
  | i + 1 => Enum.card (EncReg M L (s (i + 1)) (Fin (dimR d₀ s i)) (WcT K₁ K₂ Q) (Scr K₁ K₂ Q)) *
      cRB M L K₁ K₂ Q d₀ s i

/-- **The words of every level on numbered registers**, by recursion over the levels: the
terminal words, and at each stage the stage words with the child's words. Executable. -/
def WB (J P M L K₁ K₂ Q B : ℕ) [NeZero M] [NeZero Q] [NeZero B] (d₀ : ℕ) (hd0 : 1 ≤ d₀)
    (s : ℕ → ℕ) :
    (i : ℕ) → EvalTree M L d₀ s i → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2
  | 0 => haveI : NeZero d₀ := ⟨by omega⟩
      termWordN d₀ L K₁ K₂ Q B ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8))
  | i + 1 => haveI : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
      stageWordN P M L (s (i + 1)) K₁ K₂ Q B (d := dimR d₀ s i) (tgAt J i)
        (WB J P M L K₁ K₂ Q B d₀ hd0 s i) (cRB M L K₁ K₂ Q d₀ s i)

/-- **The induction over the stages for any evaluator**: along dimensions `d_{i+1} = d_i + s_{i+1}`
with `1 ≤ d_0 < 256`, every level `i ≤ J` satisfies `LevelSpecG` for the output trees `EvalTree`
and the tolerances `Good`, with error `L_{26} ν + 16 i (4^{-L} + η)`. No schedule condition is
needed here: the contraction test is part of the tolerances. -/
theorem levelSpecG_chain {d₀ : ℕ} {s : ℕ → ℕ} (hd0 : 1 ≤ d₀) (hd0' : d₀ < 256) {Nmax : ℕ}
    (hDmax : ∀ i ≤ J, dimR d₀ s i ≤ Nmax) {P M Q B KM : ℕ} [NeZero M] [NeZero Q] [NeZero B]
    (hP : P.Prime) (hNP : Nmax < P) (hLP : L < P) (hM : L * (P - 1) < M) (hL1 : 1 ≤ L)
    (hLM : 2 * L < M) {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν)
    (hK : 2 * (L + 1) * Nmax ≤ 2 ^ K₁) (hK' : Nmax + L ≤ 2 ^ K₁)
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (hMK : M ≤ 2 ^ KM) {δ : ℝ} (hδ : 0 < δ)
    (hδ8 : δ ≤ η / 8) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q) (hBB : 2 * Real.pi / δ ≤ B) :
    ∀ i ≤ J, LevelSpecG J L K₁ K₂ i (dimR d₀ s i)
      (ampLip 26 * ν + i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)))
      (4 * K₁ + 2 * K₂ + 1 + i * (6 * K₁ + 4 * K₂ + 1 + KM * (L + 1)))
      (EvalTree M L d₀ s i) (Good P Q B η ν d₀ s i) (cRB M L K₁ K₂ Q d₀ s i)
      (WB J P M L K₁ K₂ Q B d₀ hd0 s i) := by
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hdpos : ∀ i, 1 ≤ dimR d₀ s i := dimR_pos s hd0
  intro i
  induction i with
  | zero =>
    intro _
    have h0 := hDmax 0 (Nat.zero_le _)
    simp only [dimR] at h0
    have hKT : 2 * d₀ ≤ 2 ^ K₁ :=
      calc 2 * d₀ ≤ 2 * (L + 1) * Nmax := by nlinarith
        _ ≤ 2 ^ K₁ := hK
    have hdL : d₀ + L ≤ 2 ^ K₁ := le_trans (by omega) hK'
    exact (levelSpecG_zero (J := J) (L := L) (K₁ := K₁) (K₂ := K₂) (Q := Q) (B := B) hd0 hd0'
      hν hKT hdL hrec).mono (by simp) (by simp)
  | succ i ih =>
    intro hi
    have hDi := hDmax i (by omega)
    have hDi1 := hDmax (i + 1) hi
    simp only [dimR] at hDi1
    have hα : 0 ≤ ampLip 26 * ν + i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) := by positivity
    have h := levelSpecG_succ (P := P) (M := M) (Q := Q) (B := B) (s := s (i + 1)) (KM := KM)
      (ih (by omega)) hi (hdpos i) hP (by omega) hLP hM hL1 hLM hη
      (by calc 2 * (L + 1) * dimR d₀ s i ≤ 2 * (L + 1) * Nmax := Nat.mul_le_mul_left _ hDi
              _ ≤ 2 ^ K₁ := hK)
      (by omega) hrec hMK hα hδ hδ8 hQ hBB
    refine h.mono (le_of_eq ?_) (le_of_eq ?_)
    · push_cast; ring
    · ring

end Levels

section Exact

variable {M L : ℕ} [NeZero M] (P Q B : ℕ) [NeZero B]

/-- **The stage output of the evaluator of `oracle_synthesis`** for a supplied matrix `U'`: the
robust row choice of `U'`, and the records of Corollary D.2 of the column states
of `V' = P_π⁻¹ U'` and `V'†`, all computed exactly. -/
noncomputable def exOut {k s : ℕ} (U' : Matrix (Fin (k + s)) (Fin (k + s)) ℂ) :
    StageOut M L k s where
  perm := robustPerm (U'.submatrix finSumFinEquiv finSumFinEquiv)
  colIn i z := discRecs Q B
    (colVecI P (stageMat U' (robustPerm (U'.submatrix finSumFinEquiv finSumFinEquiv))) i z)
  colOut i z := discRecs Q B
    (colVecI P (stageMat U' (robustPerm (U'.submatrix finSumFinEquiv finSumFinEquiv)))ᴴ i z)

/-- **The evaluator of `oracle_synthesis`**: exact arithmetic on a supplied matrix; the children
are evaluated at the computed targets `F_{V'}(Z(z))`. -/
noncomputable def exTree (d₀ : ℕ) (s : ℕ → ℕ) :
    (i : ℕ) → Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ → EvalTree M L d₀ s i
  | 0, U' => Sum.elim (fun j => discRecs Q B (tVec U' j)) fun _ => ⟨fun _ => 0, fun _ => 0⟩
  | i + 1, U' => (exOut (M := M) (L := L) P Q B (s := s (i + 1)) U', fun z => exTree d₀ s i
      (feedback (stageMat U' (exOut (M := M) (L := L) P Q B (s := s (i + 1)) U').perm)
        (gridPhase P z)))

/-- **The evaluator of `oracle_synthesis` meets the tolerances** (Appendix E.6): along a schedule
with `d_{i+1} ≥ 256` and `s_{i+1} = ⌊d_{i+1}/128⌋`, for every unitary `U` of level `i` and every
supplied `U'` with `‖U' - U‖ ≤ τ₀ 16^{-i}`, the output `exTree U'` is good for `U`, with terminal
tolerance `ν = δ + τ₀/2`. -/
theorem exTree_good [NeZero Q] {d₀ : ℕ} {s : ℕ → ℕ} {J K₁ : ℕ} (hd0 : 1 ≤ d₀)
    (hstep : ∀ i < J, 256 ≤ dimR d₀ s (i + 1) ∧ s (i + 1) = dimR d₀ s (i + 1) / 128)
    {η δ τ₀ : ℝ} (hδ : 0 < δ) (hτ₀ : 0 ≤ τ₀) (hτ1 : τ₀ ≤ 1 / 16)
    (hτ3 : 2 * ((L : ℝ) + 1) ^ 2 * τ₀ ≤ 1 / 3) (hδτ : δ + 2 * ((L : ℝ) + 1) ^ 2 * τ₀ ≤ η / 8)
    (hK : ∀ i ≤ J, 2 * (L + 1) * dimR d₀ s i ≤ 2 ^ K₁) (hK' : ∀ i ≤ J, dimR d₀ s i + L ≤ 2 ^ K₁)
    (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q) (hBB : 2 * Real.pi / δ ≤ B) :
    ∀ i ≤ J, ∀ U ∈ unitaryGroup (Fin (dimR d₀ s i)) ℂ,
      ∀ U' : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ, ‖U' - U‖ ≤ τ₀ * (1 / 16) ^ i →
        Good (M := M) (L := L) P Q B η (δ + τ₀ / 2) d₀ s i U (exTree P Q B d₀ s i U') := by
  have hLsq : (0 : ℝ) ≤ 2 * ((L : ℝ) + 1) ^ 2 := by positivity
  intro i
  induction i with
  | zero =>
    intro _ U hU U' hUe
    have hUe' : ‖U' - U‖ ≤ τ₀ := by simpa using hUe
    have h0 := hK' 0 (Nat.zero_le _)
    simp only [dimR] at h0
    have hX : Fintype.card (Fin d₀ ⊕ Unit) ≤ 2 ^ K₁ := by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      have := hK 0 (Nat.zero_le _)
      simp only [dimR] at this
      nlinarith
    have : NeZero (dimR d₀ s 0) := ⟨by simp only [dimR]; omega⟩
    intro j
    exact discRecs_tVec_good (Q := Q) (B := B) hU hτ₀ (hτ1.trans (by norm_num)) hUe' hδ
      (q_bound hδ hX hQ) hBB j
  | succ i ih =>
    intro hi U hU U' hUe
    obtain ⟨h256, hsdef⟩ := hstep i (by omega)
    simp only [dimR] at h256 hsdef
    set τ := τ₀ * (1 / 16 : ℝ) ^ (i + 1) with hτdef
    have hp1 : ((1 : ℝ) / 16) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hτle : τ ≤ τ₀ := mul_le_of_le_one_right hτ₀ hp1
    have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hUe
    have hτ16 : 16 * τ = τ₀ * (1 / 16) ^ i := by rw [hτdef, pow_succ]; ring
    set e : Fin (dimR d₀ s i) ⊕ Fin (s (i + 1)) ≃ Fin (dimR d₀ s i + s (i + 1)) :=
      finSumFinEquiv with he
    set π := robustPerm (U'.submatrix e e) with hπ
    have hUr : U.submatrix e e ∈ unitaryGroup _ ℂ := WCirc.submatrix_equiv_mem_unitaryGroup hU e
    have hUre : ‖U'.submatrix e e - U.submatrix e e‖ ≤ τ := by
      exact (norm_submatrix_le (U' - U) e.injective e.injective).trans hUe
    have hD : ‖blkD (stageMat U π)‖ ≤ 1 / 2 :=
      robustPerm_spec (norm_le_one_of_mem_unitaryGroup hUr) hUre (hτle.trans hτ1)
        (by simp only [Fintype.card_fin]; exact h256) (by simp only [Fintype.card_fin]; exact hsdef)
    have hVs : stageMat U π ∈ unitaryGroup _ ℂ :=
      Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hUr
    have hVe : ‖stageMat U' π - stageMat U π‖ ≤ τ := by
      simp only [stageMat]
      rw [← Matrix.mul_sub]
      exact norm_mul_le_of_norm_le_one
        (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) hUre
    have hV' : (stageMat U π)ᴴ ∈ unitaryGroup _ ℂ := conjTranspose_mem_unitaryGroup hVs
    have hD' : ‖blkD (stageMat U π)ᴴ‖ ≤ 1 / 2 := by
      rw [blkD_conjTranspose, norm_conjTranspose']; exact hD
    have hVe' : ‖(stageMat U' π)ᴴ - (stageMat U π)ᴴ‖ ≤ τ := by
      rw [← Matrix.conjTranspose_sub, norm_conjTranspose']; exact hVe
    have hτ3' : 2 * ((L : ℝ) + 1) ^ 2 * τ ≤ 1 / 3 :=
      (mul_le_mul_of_nonneg_left hτle hLsq).trans hτ3
    have hδτ' : δ + 2 * ((L : ℝ) + 1) ^ 2 * τ ≤ η / 8 := by
      have := mul_le_mul_of_nonneg_left hτle hLsq; linarith
    have hKCk : Fintype.card ((Fin (L + 1) × Fin (dimR d₀ s i)) ⊕ Unit) ≤ 2 ^ K₁ := by
      have h1 := hK i (by omega)
      have h2 : 1 ≤ dimR d₀ s i := dimR_pos s hd0 i
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
      nlinarith
    have : Nonempty (Fin (dimR d₀ s i)) := ⟨⟨0, dimR_pos s hd0 i⟩⟩
    refine ⟨⟨hD, fun x z => ?_, fun x z => ?_⟩, fun z => ?_⟩
    · exact discRecs_colVec_good (P := P) (M := M) (Q := Q) (B := B) hVs hD hτ0 hVe hτ3' hδ hδτ'
        (q_bound hδ hKCk hQ) hBB x z
    · exact discRecs_colVec_good (P := P) (M := M) (Q := Q) (B := B) hV' hD' hτ0 hVe' hτ3' hδ hδτ'
        (q_bound hδ hKCk hQ) hBB x z
    · exact ih (by omega) _ (feedback_mem_unitaryGroup hVs (gridPhase_mem_unitaryGroup P z) hD
        (by norm_num)) _ ((feedback_perturbation hVs hD (gridPhase_mem_unitaryGroup P z) hVe
          (hτle.trans hτ1)).trans (le_of_eq hτ16))

end Exact

end LinearQuerySynthesis
