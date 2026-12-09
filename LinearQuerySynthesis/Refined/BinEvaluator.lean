/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinStageCircuitF
import LinearQuerySynthesis.ConstructionF
import LinearQuerySynthesis.Evaluator

/-!
# The refined recursion for any evaluator meeting explicit tolerances

The induction of `Evaluator.lean` for the refined circuit: every stage is the flagged stage
`Refined.Bin.stageCF` on the binary grid, and the terminal is the flagged terminal `termCF`. The
words of every level are built from an **evaluator output**; `Good` states the tolerances that
such an output must meet, always for the exact matrices along the permutations that the evaluator
itself chose, and for the exact child targets `F_V(Z(z))` at **every** phase point `z` of every
stage, that is, along every addressed history.

* `enumPiEquiv`, `instEnumBGrid`: an explicit enumeration of the binary grid (mixed radix over its
  cyclic registers), so that register values are numbered as in `Evaluator.lean`.
* `bgridBits`, `card_bgrid`: the binary grid has `2^{e_* + m ∑_u e_u}` points;
  `card_encRegF_le`: the encoder registers of one refined stage fit in
  `6K₁ + 4KW + 1 + e_* + m ∑_u e_u` bits.
* `levelSpecGF_zero`: the flagged terminal for any evaluator, error `L_{26} ν`.
* `StageOut`, `EvalTree`, `StageGood`, `Good`: the evaluator outputs and their tolerances on the
  binary grid. The stage of `i + 1` eliminates `s_{i+1}` coordinates with the labels of the code
  `Kf s_{i+1}`. The erasure (row) records are a fixed family `RR` with its own tolerance.
* **`levelSpecG_succ`**: one refined stage for any evaluator, adding `16(4^{-L} + η)`.
* `cRB`, `WB`, **`levelSpecG_chain`**: the numbered words of every level and the induction, with
  error `L_{26} ν + 16 i (4^{-L} + η)`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

open Matrix

section EnumPi

universe u

/-- Mixed-radix enumeration of the dependent functions on `Fin L`. -/
def enumPiEquiv : (L : ℕ) → (β : Fin L → Type u) → (inst : ∀ u, Enum (β u)) →
    ((u : Fin L) → β u) ≃ Fin (∏ u : Fin L, @Enum.card (β u) (inst u))
  | 0, β, _ => (Equiv.ofUnique ((u : Fin 0) → β u) (Fin 1)).trans (finCongr (by simp))
  | L + 1, β, inst => (Fin.consEquiv β).symm.trans
      ((Equiv.prodCongr (inst 0).equiv (enumPiEquiv L (fun u => β u.succ) fun u => inst u.succ)).trans
        (finProdFinEquiv.trans
          (finCongr (Fin.prod_univ_succ (fun u => @Enum.card (β u) (inst u))).symm)))

instance instEnumPiFin {L : ℕ} {β : Fin L → Type u} [inst : ∀ u, Enum (β u)] :
    Enum ((u : Fin L) → β u) :=
  ⟨_, enumPiEquiv L β inst⟩

/-- The explicit enumeration of the binary grid. -/
instance instEnumBGrid (L m : ℕ) : Enum (BGrid L m) := Enum.instProd

end EnumPi

section Widths

/-- The number of bits of the binary grid: `e_* + m ∑_{u ≤ L} e_u`. -/
def bgridBits (L m : ℕ) : ℕ := estar L + m * ∑ u : Fin L, eu L (u + 1)

theorem card_bgrid (L m : ℕ) : Fintype.card (BGrid L m) = 2 ^ bgridBits L m := by
  simp only [BGrid, Fintype.card_prod, ZMod.card, Fintype.card_pi, bgridBits]
  rw [pow_add]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

end Widths

namespace Bin

section Tags

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q B : ℕ} [NeZero Q] {κ CW CWr : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] (F : PrepFam KW Q B)

theorem unampInCF_tagsIn (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    {tc₁ tc₂ tr₁ tr₂ : T} {P : T → Prop} (h₁ : P tc₁) (h₂ : P tc₂) (h₃ : P tr₁) (h₄ : P tr₂) :
    (unampInCF (nR := nR) (s := s) (CW := CW) F codeC codeR tc₁ tc₂ tr₁ tr₂).TagsIn P :=
  ⟨⟨trivial, WCirc.tagsIn_lift _ (stdPrepF_tagsIn' F _ h₁ h₂)⟩, trivial,
    WCirc.tagsIn_adj (WCirc.tagsIn_lift _ (stdPrepF_tagsIn' F _ h₃ h₄)), trivial, trivial⟩

theorem unampOutCF_tagsIn (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    {tc₁ tc₂ tr₁ tr₂ : T} {P : T → Prop} (h₁ : P tc₁) (h₂ : P tc₂) (h₃ : P tr₁) (h₄ : P tr₂) :
    (unampOutCF (nR := nR) (s := s) (CW := CW) F codeC codeR tc₁ tc₂ tr₁ tr₂).TagsIn P :=
  ⟨⟨trivial, WCirc.tagsIn_lift _ (stdPrepF_tagsIn' F _ h₁ h₂)⟩, trivial,
    WCirc.tagsIn_adj (WCirc.tagsIn_lift _ (stdPrepF_tagsIn' F _ h₃ h₄)), trivial, trivial, trivial⟩

/-- A refined stage reads only its own eight tags and its child's tags. -/
theorem stageCF_tagsIn (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) {tg : Fin 8 → T} (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) {child : WCirc T (K₁ + KW) CW}
    {P : T → Prop} (htg : ∀ k, P (tg k)) (hch : child.TagsIn P) :
    (stageCF (nR := nR) (s := s) F codeC codeR codeP tg a₀ idxEq cwr₀ child).TagsIn P :=
  ⟨ampC_tagsIn (unampInCF_tagsIn F codeC codeR (htg 0) (htg 1) (htg 2) (htg 3)) _ _,
    ⟨trivial, WCirc.tagsIn_lift _ hch, trivial⟩,
    WCirc.tagsIn_adj (ampC_tagsIn (unampOutCF_tagsIn F codeC codeR (htg 4) (htg 5) (htg 2)
      (htg 3)) _ _),
    htg 6, trivial, htg 7⟩

end Tags

section Widths

variable {L nR s K₁ KW Q : ℕ}

/-- The encoder registers of one refined stage fit in `6K₁ + 4KW + 1 + e_* + m ∑_u e_u` bits. -/
theorem card_encRegF_le {κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (hκ : Fintype.card κ = d) (hKC : 2 * (L + 1) * d ≤ 2 ^ K₁) (hKR : d + s + L ≤ 2 ^ K₁)
    (hQ : 2 * Q ≤ 2 ^ KW) :
    Fintype.card (EncReg L nR s κ (WcTF K₁ KW Q) (ScrF K₁ KW Q)) ≤
      2 ^ (6 * K₁ + 4 * KW + 1 + bgridBits L nR) := by
  have h1 : Fintype.card (EncReg L nR s κ (WcTF K₁ KW Q) (ScrF K₁ KW Q)) =
      (d + s + L) * (Fintype.card (BGrid L nR) * ((L + 1) * d * 2 * 2) *
        (Fintype.card (ScrF K₁ KW Q) * Fintype.card (ScrF K₁ KW Q))) := by
    have e : Fintype.card (EncReg L nR s κ (WcTF K₁ KW Q) (ScrF K₁ KW Q)) =
        (d + s + L) * (((Fintype.card (BGrid L nR) * ((L + 1) * d)) *
          (2 * Fintype.card (ScrF K₁ KW Q))) * (Fintype.card (ScrF K₁ KW Q) * 2)) := by
      simp only [EncReg, WcTF, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_bool, hκ]
    rw [e]
    ring
  rw [h1, card_bgrid]
  have h2 : (L + 1) * d * 2 * 2 ≤ 2 ^ (K₁ + 1) := by
    rw [pow_succ, show (L + 1) * d * 2 * 2 = 2 * (L + 1) * d * 2 by ring]
    exact Nat.mul_le_mul_right 2 hKC
  have hS := card_scrF_le (K₁ := K₁) hQ
  calc (d + s + L) * (2 ^ bgridBits L nR * ((L + 1) * d * 2 * 2) *
        (Fintype.card (ScrF K₁ KW Q) * Fintype.card (ScrF K₁ KW Q)))
      ≤ 2 ^ K₁ * (2 ^ bgridBits L nR * 2 ^ (K₁ + 1) *
        (2 ^ (2 * K₁ + 2 * KW) * 2 ^ (2 * K₁ + 2 * KW))) :=
        Nat.mul_le_mul hKR (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2) (Nat.mul_le_mul hS hS))
    _ = 2 ^ (6 * K₁ + 4 * KW + 1 + bgridBits L nR) := by
        simp only [← pow_add]; congr 1; ring

end Widths

section Terminal

variable {J L K₁ KW : ℕ}

/-- **The flagged terminal words on numbered registers**: the words of `termWordRF` at the
register value with number `v` (and `0` for numbers out of range). -/
def termWordNF {T : Type*} [DecidableEq T] {Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B)
    (d L K₁ : ℕ) [NeZero d] (t₁ t₂ : T) (rt : TermOut L d) (t : T) (v : ℕ) :
    Fin (K₁ + KW) → ZMod 2 :=
  if h : v < Enum.card (TRegF d L K₁ KW Q) then
    termWordRF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) F rt t₁ t₂ t
      (Enum.equiv.symm ⟨v, h⟩)
  else 0

/-- **The flagged terminal level for any evaluator**: the amplified flagged terminal circuit with
`q = 26` and words from the terminal records; error `L_{26} ν` for records within `ν`. -/
theorem levelSpecGF_zero {Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : d < 256) {ν : ℝ} (hν : 0 ≤ ν) (hKT : 2 * d ≤ 2 ^ K₁)
    (hdL : d + L ≤ 2 ^ K₁) (h2Q : 2 * Q ≤ 2 ^ KW) :
    LevelSpecG J L K₁ KW 0 d (ampLip 26 * ν) (4 * K₁ + 2 * KW + 1) (TermOut L d)
      (TermGood (L := L) Q B ν d) (Enum.card (TRegF d L K₁ KW Q))
      (haveI : NeZero d := ⟨by omega⟩
       termWordNF F d L K₁ ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8))) := by
  have : NeZero d := ⟨by omega⟩
  have ht : ((0 : Fin (J + 1)), (0 : Fin 8)) ≠ ((0 : Fin (J + 1)), (1 : Fin 8)) := by
    simp [Prod.ext_iff]
  refine ⟨TRegF d L K₁ KW Q, TWF d K₁ KW Q, inferInstance, inferInstance, inferInstance,
    inferInstance, Equiv.refl _, tw₀F,
    termCF F ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    fun rt => termWordRF F rt ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)),
    Enum.equiv, ?_, isUnitary_termCF F _ _ 26, ?_, ?_, ?_, ?_⟩
  · exact card_tregF_le hdL hKT h2Q
  · exact WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl <;> simp)
      (termCF_tagsIn F _ _ 26)
  · rw [queries_termCF]
  · intro rt t y
    simp only [termWordNF, dite_eq_left (Enum.equiv y).2, Fin.eta, Equiv.symm_apply_apply]
  · intro U hU rt hrt
    have h := termCF_boundR (L := L) F hd1 hd hU hKT (fun j => (hrt j).1) hν (fun j => (hrt j).2) ht
    rw [tPortMF, basisEmb_compress] at h
    exact h

end Terminal

section Outputs

variable (L nR : ℕ)

/-- **The evaluator's output for one refined stage** on the index type `Fin k ⊕ Fin s`: the row
permutation and the records of the column states of `V` and `V†` for every index and every point
of the binary grid. -/
structure StageOut (k s : ℕ) where
  /-- The row permutation. -/
  perm : Equiv.Perm (Fin k ⊕ Fin s)
  /-- The records of the column states of `V = P_π⁻¹ U`. -/
  colIn : (Fin k ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × Fin k) ⊕ Unit)
  /-- The records of the column states of `V†`. -/
  colOut : (Fin k ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × Fin k) ⊕ Unit)

/-- **The evaluator's output for level `i`**: the terminal records at level `0`; at level `i + 1`
the stage output and, for every point of the binary grid, the output of level `i`. -/
def EvalTree (d₀ : ℕ) (s : ℕ → ℕ) : ℕ → Type
  | 0 => TermOut L d₀
  | i + 1 => StageOut L nR (dimR d₀ s i) (s (i + 1)) × (BGrid L nR → EvalTree d₀ s i)

end Outputs

section Good

variable {L nR : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] (Q B : ℕ) (η ν : ℝ)

/-- **The stage tolerances** on the binary grid, for the exact `V = P_π⁻¹ U` with the
evaluator's permutation `π` and the code `K` of the stage: the contraction test `‖D(V)‖ ≤ 1/2`, and
valid records preparing the column states of `V` and `V†` within `η/8`. -/
def StageGood {k s : ℕ} (K : Code 𝔽 s nR) (U : Matrix (Fin (k + s)) (Fin (k + s)) ℂ)
    (o : StageOut L nR k s) : Prop :=
  ‖blkD (stageMat U o.perm)‖ ≤ 1 / 2 ∧
  (∀ x z, (o.colIn (Sum.inl x) z).Valid Q B ∧ ∑ ma : Fin (L + 1) × Fin k,
    ‖recAmp Q B (o.colIn (Sum.inl x) z) (Sum.inl ma) -
      colVec K (stageMat U o.perm) x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2) ∧
  (∀ x z, (o.colOut (Sum.inl x) z).Valid Q B ∧ ∑ ma : Fin (L + 1) × Fin k,
    ‖recAmp Q B (o.colOut (Sum.inl x) z) (Sum.inl ma) -
      colVec K (stageMat U o.perm)ᴴ x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2)

/-- **Good evaluator output** on the binary grid: the stage tolerances at every stage for the exact
matrix along the evaluator's permutations, with the code `Kf s` of a stage that eliminates `s`
coordinates; the children good for the exact child targets `F_V(Z(z))` at **every** point `z` of
the grid, that is, along every addressed history; and the terminal tolerance. -/
def Good (Kf : (s : ℕ) → Code 𝔽 s nR) (d₀ : ℕ) (s : ℕ → ℕ) :
    (i : ℕ) → Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ → EvalTree L nR d₀ s i → Prop
  | 0, U, rt => TermGood (L := L) Q B ν d₀ U rt
  | i + 1, U, tr => StageGood Q B η (Kf (s (i + 1))) U tr.1 ∧
      ∀ z, Good Kf d₀ s i (feedback (stageMat U tr.1.perm)
        (binPhase (Kf (s (i + 1))).coord (Kf (s (i + 1))).α z)) (tr.2 z)

end Good

section Words

variable {KW Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B)

/-- The word function of a refined stage depends on the child's register only through the
child's words. -/
theorem stageWordRF_unit {T : Type*} [DecidableEq T] {L nR s K₁ : ℕ} {κ CW : Type*} [Fintype κ]
    [DecidableEq κ] [Nonempty κ] [Enum κ] (tg : Fin 8 → T) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)) (π : Equiv.Perm (κ ⊕ Fin s))
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) (t : T)
    (y : SRegF L nR s K₁ KW Q κ CW) :
    stageWordRF F tg a₀ rcIn rcOut rr π Gch t y =
      stageWordRF (CW := Unit) F tg a₀ rcIn rcOut rr π (fun z t _ => Gch z t y.2) t
        (y.1, ()) := rfl

/-- **The refined stage words on numbered registers**: the register number `v` splits into the
number of the encoder registers, `v / cR`, and the number of the child's register, `v mod cR`;
the words are those of `stageWordRF` with the erasure records `rr` and the child's words `Wc`. -/
def stageWordNF {T : Type*} [DecidableEq T] (L nR s K₁ : ℕ) {d : ℕ} [NeZero d] {Tr : Type}
    (tg : Fin 8 → T) (rr : BGrid L nR × (Fin (L + 1) × Fin d) → Recs (TgR L s (Fin d)))
    (Wc : Tr → T → ℕ → Fin (K₁ + KW) → ZMod 2) (cR : ℕ)
    (o : StageOut L nR d s × (BGrid L nR → Tr)) (t : T) (v : ℕ) : Fin (K₁ + KW) → ZMod 2 :=
  if h : v / cR < Enum.card (EncReg L nR s (Fin d) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) then
    stageWordRF (CW := Unit) F tg (0 : Fin d) o.1.colIn o.1.colOut rr o.1.perm
      (fun z t _ => Wc (o.2 z) t (v % cR)) t (Enum.equiv.symm ⟨v / cR, h⟩, ())
  else 0

end Words

section Levels

variable {J L K₁ KW : ℕ}

/-- **One refined stage for any evaluator** (Appendices D and E on the binary grid): from a
level-`i` circuit on dimension `d` with error `α` for every output good for its target, the stage
circuit on dimension `d + s` has error `α + 16(4^{-L} + η)` for every stage output meeting the
stage tolerances whose children are good for the exact child targets at every phase point. The
erasure records `rr` are fixed, with their own tolerance. -/
theorem levelSpecG_succ {Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) {𝔽 : Type*}
    [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2] {nR : ℕ} {i d s : ℕ} {α η : ℝ} {w : ℕ} {Tr : Type}
    {good : Matrix (Fin d) (Fin d) ℂ → Tr → Prop} {cR : ℕ}
    {W : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + KW) → ZMod 2}
    (h : LevelSpecG J L K₁ KW i d α w Tr good cR W) (hi : i + 1 ≤ J) (hd1 : 1 ≤ d)
    {K : Code 𝔽 s nR} (hK : K.Valid) (hL1 : 1 ≤ L) (hη : 0 < η)
    (hKC : 2 * (L + 1) * d ≤ 2 ^ K₁) (hKR : d + s + L ≤ 2 ^ K₁) (h2Q : 2 * Q ≤ 2 ^ KW)
    (hα : 0 ≤ α) {rr : BGrid L nR × (Fin (L + 1) × Fin d) → Recs (TgR L s (Fin d))}
    (hvR : ∀ t, (rr t).Valid Q B)
    (haR : ∀ t, ∑ y, ‖recAmp Q B (rr t) y - rowState (s := s) K t y‖ ^ 2 ≤ (η / 8) ^ 2) :
    LevelSpecG J L K₁ KW (i + 1) (d + s) (α + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η))
      (w + (6 * K₁ + 4 * KW + 1 + bgridBits L nR)) (StageOut L nR d s × (BGrid L nR → Tr))
      (fun U o => StageGood Q B η K U o.1 ∧
        ∀ z, good (feedback (stageMat U o.1.perm) (binPhase K.coord K.α z)) (o.2 z))
      (Enum.card (EncReg L nR s (Fin d) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) * cR)
      (haveI : NeZero d := ⟨by omega⟩
       stageWordNF F L nR s K₁ (d := d) (tgAt J i) rr W cR) := by
  obtain ⟨R, RW, iR, jR, iW, jW, idxEq, rw₀, c, wd, encR, hcR, hcU, hcT, hcq, hW, hcb⟩ := h
  have : NeZero d := ⟨by omega⟩
  set a₀ : Fin d := 0 with ha₀
  set tg : Fin 8 → Fin (J + 1) × Fin 8 := tgAt J i with htgdef
  have htg : Function.Injective tg := tgAt_injective J i
  have hcR0 : 0 < cR := by
    have := (encR (idxEq.symm (Sum.inl a₀, rw₀))).2; omega
  set e : Fin d ⊕ Fin s ≃ Fin (d + s) := finSumFinEquiv with he
  set rwS : (((BGrid L nR × (Fin (L + 1) × Fin d)) × WcTF K₁ KW Q) × (ScrF K₁ KW Q × Bool)) × R :=
    (((tgt₀ a₀, wc₀F), (scr₀F, false)), childPort idxEq rw₀ a₀) with hrwS
  set idxS : SRegF L nR s K₁ KW Q (Fin d) R ≃ (Fin (d + s) ⊕ Fin L) ×
      ((((BGrid L nR × (Fin (L + 1) × Fin d)) × WcTF K₁ KW Q) × (ScrF K₁ KW Q × Bool)) × R) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.sumCongr e (Equiv.refl _))
      (Equiv.refl _)) with hidxS
  refine ⟨SRegF L nR s K₁ KW Q (Fin d) R,
    (((BGrid L nR × (Fin (L + 1) × Fin d)) × WcTF K₁ KW Q) × (ScrF K₁ KW Q × Bool)) × R,
    inferInstance, inferInstance, inferInstance, inferInstance, idxS, rwS,
    stageCF (nR := nR) (s := s) F (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq rw₀ c,
    fun o => stageWordRF F tg a₀ o.1.colIn o.1.colOut rr o.1.perm (fun z => wd (o.2 z)),
    (Equiv.prodCongr Enum.equiv encR).trans finProdFinEquiv,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hE := card_encRegF_le (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q)
      (κ := Fin d) (Fintype.card_fin d) hKC hKR h2Q
    rw [show Fintype.card (SRegF L nR s K₁ KW Q (Fin d) R) =
        Fintype.card (EncReg L nR s (Fin d) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) * Fintype.card R from
      Fintype.card_prod _ _, pow_add, mul_comm (2 ^ w)]
    exact Nat.mul_le_mul hE hcR
  · exact isUnitary_stageCF F _ _ _ tg a₀ idxEq rw₀ hcU
  · exact stageCF_tagsIn F _ _ _ a₀ idxEq rw₀ (fun k => le_of_eq (tgAt_fst hi k))
      (WCirc.tagsIn_mono (fun t ht => by omega) hcT)
  · rw [queries_stageCF, hcq]; ring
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
    rw [stageWordRF_unit]
    unfold stageWordNF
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
    have hchild : ∀ z : BGrid L nR, ‖(Matrix.of fun a a' =>
        c.evalW (wd (o.2 z)) (childPort idxEq rw₀ a) (childPort idxEq rw₀ a')) -
          feedback (permMat π⁻¹ * Ur) (binPhase K.coord K.α z)‖ ≤ α := fun z =>
      hcb _ (feedback_mem_unitaryGroup hVs (binPhase_mem_unitaryGroup K z) hD (by norm_num)) _
        (hch z)
    have hb := stageCF_boundR F hK hL1 hVs hD hη hKC' hKR' (fun x z => (hIn x z).1)
      (fun x z => (hOut x z).1) hvR (fun x z => (hIn x z).2) (fun x z => (hOut x z).2) haR htg
      a₀ idxEq rw₀ hcU hchT (fun z => wd (o.2 z)) hα hchild π
    have hπU : permMat π * (permMat π⁻¹ * Ur) = Ur := by
      rw [← Matrix.mul_assoc, permMat_mul, mul_inv_cancel, permMat_one, Matrix.one_mul]
    rw [hπU] at hb
    refine le_trans (le_of_eq ?_) ((norm_submatrix_le _ e.symm.injective e.symm.injective).trans hb)
    congr 1
    rw [portInF, withZero_basisEmb, basisEmb_compress]
    ext a a'
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.submatrix_apply, hUr,
      Equiv.apply_symm_apply]
    rfl

/-- The numbers of register values of the refined levels: the flagged terminal registers, and at
each stage the encoder registers times the child's register. -/
def cRB (L nR K₁ KW Q : ℕ) (d₀ : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => Enum.card (TRegF d₀ L K₁ KW Q)
  | i + 1 => Enum.card (EncReg L nR (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q) (ScrF K₁ KW Q)) *
      cRB L nR K₁ KW Q d₀ s i

/-- **The words of every refined level on numbered registers**, by recursion over the levels:
the flagged terminal words, and at each stage the stage words with the erasure records `RR` of the
stage and the child's words. -/
def WB (J : ℕ) {Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) (L nR K₁ : ℕ) (d₀ : ℕ)
    (hd0 : 1 ≤ d₀) (s : ℕ → ℕ)
    (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))) :
    (i : ℕ) → EvalTree L nR d₀ s i → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + KW) → ZMod 2
  | 0 => haveI : NeZero d₀ := ⟨by omega⟩
      termWordNF F d₀ L K₁ ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8))
  | i + 1 => haveI : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
      stageWordNF F L nR (s (i + 1)) K₁ (d := dimR d₀ s i) (tgAt J i) (RR (s (i + 1)) (dimR d₀ s i))
        (WB J F L nR K₁ d₀ hd0 s RR i) (cRB L nR K₁ KW Q d₀ s i)

/-- **The induction over the refined stages for any evaluator**: along dimensions
`d_{i+1} = d_i + s_{i+1}` with `1 ≤ d_0 < 256`, every level `i ≤ J` satisfies `LevelSpecG` for the
output trees `EvalTree` on the binary grid and the tolerances `Good`, with error
`L_{26} ν + 16 i (4^{-L} + η)`, given valid codes for the stages and erasure records within
`η/8` of the row states. -/
theorem levelSpecG_chain {Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) {𝔽 : Type*}
    [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2] {nR : ℕ} {d₀ : ℕ} {s : ℕ → ℕ} (hd0 : 1 ≤ d₀)
    (hd0' : d₀ < 256) {Nmax : ℕ} (hDmax : ∀ i ≤ J, dimR d₀ s i ≤ Nmax)
    (Kf : (s : ℕ) → Code 𝔽 s nR) (hKf : ∀ i, i + 1 ≤ J → (Kf (s (i + 1))).Valid) (hL1 : 1 ≤ L)
    {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) (hK : 2 * (L + 1) * Nmax ≤ 2 ^ K₁)
    (hK' : Nmax + L ≤ 2 ^ K₁) (h2Q : 2 * Q ≤ 2 ^ KW)
    (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))
    (hRR : ∀ i, i + 1 ≤ J → ∀ t, (RR (s (i + 1)) (dimR d₀ s i) t).Valid Q B ∧
      ∑ y, ‖recAmp Q B (RR (s (i + 1)) (dimR d₀ s i) t) y -
        rowState (s := s (i + 1)) (Kf (s (i + 1))) t y‖ ^ 2 ≤ (η / 8) ^ 2) :
    ∀ i ≤ J, LevelSpecG J L K₁ KW i (dimR d₀ s i)
      (ampLip 26 * ν + i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)))
      (4 * K₁ + 2 * KW + 1 + i * (6 * K₁ + 4 * KW + 1 + bgridBits L nR))
      (EvalTree L nR d₀ s i) (Good Q B η ν Kf d₀ s i) (cRB L nR K₁ KW Q d₀ s i)
      (WB J F L nR K₁ d₀ hd0 s RR i) := by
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
    exact (levelSpecGF_zero (J := J) (L := L) (K₁ := K₁) (KW := KW) F hd0 hd0' hν hKT hdL
      h2Q).mono (by simp) (by simp)
  | succ i ih =>
    intro hi
    have hDi := hDmax i (by omega)
    have hDi1 := hDmax (i + 1) hi
    simp only [dimR] at hDi1
    have hα : 0 ≤ ampLip 26 * ν + i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) := by positivity
    have h := levelSpecG_succ (Q := Q) (B := B) F (s := s (i + 1)) (ih (by omega)) hi (hdpos i)
      (hKf i hi) hL1 hη
      (by calc 2 * (L + 1) * dimR d₀ s i ≤ 2 * (L + 1) * Nmax := Nat.mul_le_mul_left _ hDi
              _ ≤ 2 ^ K₁ := hK)
      (by omega) h2Q hα (fun t => (hRR i hi t).1) (fun t => (hRR i hi t).2)
    refine h.mono (le_of_eq ?_) (le_of_eq ?_)
    · push_cast; ring
    · ring

end Levels

end Bin

end Refined

end LinearQuerySynthesis
