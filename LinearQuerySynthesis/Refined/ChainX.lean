/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.TermX
import LinearQuerySynthesis.Refined.StageLoc
import LinearQuerySynthesis.Refined.IvBin

/-!
# The refined circuit with coefficient preparations for any evaluator (Appendix H.4)

The recursion of `BinEvaluator.lean` for the circuit of Appendix H.4: every stage is the stage with
local reflections `stageCL` and the terminal is `termCX`, both with the preparations of a
`PrepFamX`. The words of every level are those of the evaluator's records, and they are written as
the words `OW.wordW` of the wire oracle at the fields of the register: the local field of the level
of the lookup (its index, degree, output index, offset and label word) and the grid points of the
levels (the retained phase history).

* `wordX₁_eq`, `wordX₂_eq`: with the same record words, the words of a `PrepFamX` are those of a
  `PrepFam`.
* `idxOf_enum`, `colOf_enum`: the index and the column read back from their numbers.
* `offS`, `labS`, **`stageWordRX_site`**: the word of a site of the stage is `OW.stageW` at the local
  fields of the register; **`termWordRX_site`**: the terminal words are `OW.termW`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix PrepX

/-! ### The words of a `PrepFamX` with the record words of a `PrepFam` -/

section Words

variable {T Tg : Type*} {K₁ KW Q B : ℕ} [NeZero Q] [NeZero B] {F' : Type*} [Fintype F']
  [DecidableEq F'] {X : Type*} [Fintype X] [DecidableEq X] [Enum X]
  (P : PrepFamX KW Q B F') (F : PrepFam KW Q B)

theorem wordX₁_eq (h : P.cw = F.cw) (code : Tg → Fin K₁ → ZMod 2) (r : Recs X) (lg : X → Tg)
    (t : Fin Q) : wordX₁ P code r lg t = wordF₁ F code r lg t := by
  unfold wordX₁ wordF₁; rw [h]

theorem wordX₂_eq (h : P.cw = F.cw) (dec : (Fin K₁ → ZMod 2) → X) (r : Recs X)
    (lb : Fin K₁ → ZMod 2) : wordX₂ P dec r lb = wordF₂ F dec r lb := by
  unfold wordX₂ wordF₂; rw [h]

end Words

/-! ### Numbers of the index and the column -/

section Numbers

theorem idxOf_enum {d s L : ℕ} (y : (Fin d ⊕ Fin s) ⊕ Fin L)
    (h : (Enum.equiv y : ℕ) < d + s + L) : OW.idxOf d s L (Enum.equiv y) h = y := by
  rcases y with (a | b) | c
  · have e : (Enum.equiv (Sum.inl (Sum.inl a) : (Fin d ⊕ Fin s) ⊕ Fin L) : ℕ) = a := rfl
    simp only [OW.idxOf, e, dite_eq_left a.2]
  · have e : (Enum.equiv (Sum.inl (Sum.inr b) : (Fin d ⊕ Fin s) ⊕ Fin L) : ℕ) = d + b := rfl
    simp only [OW.idxOf, e]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 2; ext; simp
  · have e : (Enum.equiv (Sum.inr c : (Fin d ⊕ Fin s) ⊕ Fin L) : ℕ) = d + s + c := rfl
    simp only [OW.idxOf, e]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1; ext; simp

theorem enum_idx_lt {d s L : ℕ} (y : (Fin d ⊕ Fin s) ⊕ Fin L) :
    (Enum.equiv y : ℕ) < d + s + L := (Enum.equiv y).2

theorem colOf_enum {d L : ℕ} (y : Fin d ⊕ Fin L) (h : (Enum.equiv y : ℕ) < d + L) :
    OW.colOf d L (Enum.equiv y) h = y := by
  rcases y with a | c
  · have e : (Enum.equiv (Sum.inl a : Fin d ⊕ Fin L) : ℕ) = a := rfl
    simp only [OW.colOf, e, dite_eq_left a.2]
  · have e : (Enum.equiv (Sum.inr c : Fin d ⊕ Fin L) : ℕ) = d + c := rfl
    simp only [OW.colOf, e]
    rw [dite_eq_right (by omega)]
    congr 1; ext; simp

end Numbers

/-! ### The words of a site at the local fields -/

section Site

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q B : ℕ} [NeZero Q] [NeZero B] {F' : Type*}
  [Fintype F'] [DecidableEq F'] {d : ℕ} [NeZero d] {CW : Type*}
  (P : PrepFamX KW Q B F') (F : PrepFam KW Q B)

/-- The offset read by a site of kind `c`: the row scratch for the erasure records (`c = 2, 3`),
the column scratch otherwise. -/
def offS (c : Fin 8) (y : SRegX L nR s K₁ KW Q F' (Fin d) CW) : Fin Q :=
  if c = 2 ∨ c = 3 then y.1.2.2.1.2.1 else y.1.2.1.2.2.2.1

/-- The label word read by a site of kind `c`. -/
def labS (c : Fin 8) (y : SRegX L nR s K₁ KW Q F' (Fin d) CW) : Fin K₁ → ZMod 2 :=
  if c = 2 ∨ c = 3 then y.1.2.2.1.1.1 else y.1.2.1.2.2.1.1

/-- **The word of a site of the stage at the local fields**: with the same record words, the word
that the stage reads at a lookup of kind `c` is `OW.stageW` at the phase register, the number of the
index, the degree and output index, and the offset and label word of the scratch the kind reads. -/
theorem stageWordRX_site (hcw : P.cw = F.cw) {tg : Fin 8 → T} (htg : Function.Injective tg)
    (o : StageOut L nR d s)
    (rr : BGrid L nR × (Fin (L + 1) × Fin d) → Recs (TgR L s (Fin d)))
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) (c : Fin 8)
    (y : SRegX L nR s K₁ KW Q F' (Fin d) CW) :
    stageWordRX P tg (0 : Fin d) o.colIn o.colOut rr o.perm Gch (tg c) y =
      OW.stageW F L nR K₁ o rr y.1.2.1.1.1 (Enum.equiv y.1.1) y.1.2.1.1.2.1 y.1.2.1.1.2.2
        (offS c y) (labS c y) c := by
  have hm : (y.1.2.1.1.2.1 : ℕ) < L + 1 := y.1.2.1.1.2.1.2
  have ha : (y.1.2.1.1.2.2 : ℕ) < d := y.1.2.1.1.2.2.2
  have hx := enum_idx_lt y.1.1
  have htg' : ∀ k k' : Fin 8, (tg k = tg k') ↔ k = k' := fun k k' => htg.eq_iff
  fin_cases c <;>
    simp [stageWordRX, OW.stageW, stageWordRF, htg', offS, labS, OW.scrOf, hm, ha, hx,
      idxOf_enum, wordX₁_eq P F hcw, wordX₂_eq P F hcw]

end Site

/-- **The terminal words at the local fields**: the words of the terminal at a lookup of kind `c`
are `OW.termW` at the number of the index, the offset and the label word of the scratch. -/
theorem termWordRX_site {J d₀ L K₁ KW Q B : ℕ} [NeZero d₀] [NeZero Q] [NeZero B] {F' : Type*}
    [Fintype F'] [DecidableEq F'] (P : PrepFamX KW Q B F') (F : PrepFam KW Q B)
    (hcw : P.cw = F.cw) (hd0 : 1 ≤ d₀) (rt : TermOut L d₀) (c : Fin 8)
    (y : TRegX d₀ L K₁ KW Q F') :
    termWordRX P rt ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8))
        ((0 : Fin (J + 1)), c) y =
      OW.termW F L K₁ d₀ hd0 rt (Enum.equiv y.1) y.2.2.2.1 y.2.2.1.1 c := by
  have hx : (Enum.equiv y.1 : ℕ) < d₀ + L := (Enum.equiv y.1).2
  simp only [termWordRX, OW.termW, termWordRF, dite_eq_left hx, colOf_enum, OW.scrOf,
    Prod.mk.injEq, true_and, wordX₁_eq P F hcw, wordX₂_eq P F hcw]

/-! ### The circuits of the levels -/

section Tags

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q B : ℕ} [NeZero Q] {F' κ CW CWr : Type*} [Fintype F']
  [DecidableEq F'] [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW]
  (P : PrepFamX KW Q B F')

theorem stdPrepS_tagsIn' {Tg : Type*} [Fintype Tg] [DecidableEq Tg]
    (code : Tg → Fin K₁ → ZMod 2) {t₁ t₂ : T} {p : T → Prop} (h₁ : p t₁) (h₂ : p t₂) :
    (stdPrepS P code t₁ t₂).TagsIn p :=
  WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl; exacts [h₁, h₂])
    (stdPrepS_tagsIn P code t₁ t₂)

theorem unampInCX_tagsIn (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    {tc₁ tc₂ tr₁ tr₂ : T} {p : T → Prop} (h₁ : p tc₁) (h₂ : p tc₂) (h₃ : p tr₁) (h₄ : p tr₂) :
    (unampInCX (nR := nR) (s := s) (CW := CW) P codeC codeR tc₁ tc₂ tr₁ tr₂).TagsIn p :=
  ⟨⟨trivial, WCirc.tagsIn_lift _ (stdPrepS_tagsIn' P _ h₁ h₂)⟩, trivial,
    WCirc.tagsIn_adj (WCirc.tagsIn_lift _ (stdPrepS_tagsIn' P _ h₃ h₄)), trivial, trivial⟩

theorem unampOutCX_tagsIn (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    {tc₁ tc₂ tr₁ tr₂ : T} {p : T → Prop} (h₁ : p tc₁) (h₂ : p tc₂) (h₃ : p tr₁) (h₄ : p tr₂) :
    (unampOutCX (nR := nR) (s := s) (CW := CW) P codeC codeR tc₁ tc₂ tr₁ tr₂).TagsIn p :=
  ⟨⟨trivial, WCirc.tagsIn_lift _ (stdPrepS_tagsIn' P _ h₁ h₂)⟩, trivial,
    WCirc.tagsIn_adj (WCirc.tagsIn_lift _ (stdPrepS_tagsIn' P _ h₃ h₄)), trivial, trivial,
    trivial⟩

/-- A stage with local reflections reads only its own eight tags and its child's tags. -/
theorem stageCL_tagsIn (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) {tg : Fin 8 → T} (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) {child : WCirc T (K₁ + KW) CW}
    {p : T → Prop} (htg : ∀ k, p (tg k)) (hch : child.TagsIn p) :
    (stageCL (nR := nR) (s := s) P codeC codeR codeP tg a₀ idxEq child).TagsIn p :=
  ⟨ampC_tagsIn (unampInCX_tagsIn P codeC codeR (htg 0) (htg 1) (htg 2) (htg 3)) _ _,
    ⟨trivial, WCirc.tagsIn_lift _ hch, trivial⟩,
    WCirc.tagsIn_adj (ampC_tagsIn (unampOutCX_tagsIn P codeC codeR (htg 4) (htg 5) (htg 2)
      (htg 3)) _ _),
    htg 6, trivial, htg 7⟩

end Tags

/-! ### The level specification with the words of the wire oracle -/

/-- The local fields of a lookup: the number of the index, the degree, the output index, the offset
and the label word. -/
abbrev LocX (K₁ Q : ℕ) := ℕ × ℕ × ℕ × Fin Q × (Fin K₁ → ZMod 2)

section Spec

variable (J L nR K₁ KW : ℕ) {Q B : ℕ} [NeZero Q] [NeZero B] {F' : Type} [Fintype F']
  [DecidableEq F'] (P : PrepFamX KW Q B F') (F : PrepFam KW Q B) (d₀ : ℕ) (hd0 : 1 ≤ d₀)
  (s : ℕ → ℕ) (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- **The level specification of the circuit of Appendix H.4**: one circuit `c` on a register `R`
(its index on `Fin d ⊕ Fin L`, the clean rest `rw₀`), words `wd o` from an evaluator output `o`,
the grid points `hist y` of the levels and the local fields `loc t y` of a lookup `t` read from the
register, such that the circuit is unitary, reads the tags of the levels up to `i`, makes
`26 i + 106` queries, its words are those of `OW.wordW` at the fields of the register, and its
compressed block is within `α` of `U` for every unitary `U` and every output good for `U`. -/
def LevelSpecX (i d : ℕ) (α : ℝ) (good : Matrix (Fin d) (Fin d) ℂ → EvalTree L nR d₀ s i → Prop) :
    Prop :=
  ∃ (R RW : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Fintype RW) (_ : DecidableEq RW)
    (idxEq : R ≃ (Fin d ⊕ Fin L) × RW) (rw₀ : RW) (c : WCirc (Fin (J + 1) × Fin 8) (K₁ + KW) R)
    (wd : EvalTree L nR d₀ s i → Fin (J + 1) × Fin 8 → R → Fin (K₁ + KW) → ZMod 2)
    (hist : R → ℕ → BGrid L nR) (loc : Fin (J + 1) × Fin 8 → R → LocX K₁ Q),
    c.IsUnitary ∧ c.TagsIn (fun t => t.1.val ≤ i) ∧ c.queries = 26 * i + 106 ∧
    (∀ t y, (t.1 : ℕ) ≤ i → (loc t y).1 < 2 ^ K₁ ∧ (loc t y).2.1 < 2 ^ K₁ ∧
      (loc t y).2.2.1 < 2 ^ K₁) ∧
    (∀ o t y, (t.1 : ℕ) ≤ i → wd o t y = OW.wordW F L nR K₁ d₀ hd0 s RR (hist y) (loc t y).1
      (loc t y).2.1 (loc t y).2.2.1 (loc t y).2.2.2.1 (loc t y).2.2.2.2 t.2 t.1 i o) ∧
    ∀ U ∈ unitaryGroup (Fin d) ℂ, ∀ o, good U o →
      ‖(Matrix.of fun a a' => c.evalW (wd o) (idxEq.symm (Sum.inl a, rw₀))
        (idxEq.symm (Sum.inl a', rw₀))) - U‖ ≤ α

variable {J L nR K₁ KW P F d₀ hd0 s RR}

theorem LevelSpecX.mono {i d : ℕ} {α α' : ℝ}
    {good : Matrix (Fin d) (Fin d) ℂ → EvalTree L nR d₀ s i → Prop}
    (h : LevelSpecX J L nR K₁ KW F d₀ hd0 s RR i d α good) (hα : α ≤ α') :
    LevelSpecX J L nR K₁ KW F d₀ hd0 s RR i d α' good := by
  obtain ⟨R, RW, iR, jR, iW, jW, idxEq, rw₀, c, wd, hist, loc, h1, h2, h3, h0, h4, h5⟩ := h
  exact ⟨R, RW, iR, jR, iW, jW, idxEq, rw₀, c, wd, hist, loc, h1, h2, h3, h0, h4,
    fun U hU o ho => (h5 U hU o ho).trans hα⟩

/-- **The terminal level**: `termCX` with `26` rounds and the words of the terminal records; error
`L_{26} (ν + ε_U + ε_Φ)` for records within `ν`. -/
theorem levelSpecX_zero (hcw : P.cw = F.cw) (hd1 : 1 ≤ d₀) (hd : d₀ < 256) {ν : ℝ}
    (hν : 0 ≤ ν) (hKT : 2 * d₀ ≤ 2 ^ K₁) (hdL : d₀ + L ≤ 2 ^ K₁) :
    LevelSpecX J L nR K₁ KW F d₀ hd0 s RR 0 d₀ (ampLip 26 * (ν + (P.εU + P.εΦ)))
      (TermGood (L := L) Q B ν d₀) := by
  have : NeZero d₀ := ⟨by omega⟩
  have ht : ((0 : Fin (J + 1)), (0 : Fin 8)) ≠ ((0 : Fin (J + 1)), (1 : Fin 8)) := by
    simp [Prod.ext_iff]
  refine ⟨TRegX d₀ L K₁ KW Q F', TWX d₀ K₁ KW Q F', inferInstance, inferInstance, inferInstance,
    inferInstance, Equiv.refl _, tw₀X P.f₀,
    termCX P ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    fun rt => termWordRX P rt ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)),
    fun _ _ => 0, fun _ y => ((Enum.equiv y.1 : ℕ), 0, 0, y.2.2.2.1, y.2.2.1.1),
    isUnitary_termCX P _ _ 26, ?_, ?_, ?_, ?_, ?_⟩
  · exact WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl <;> simp)
      (termCX_tagsIn P _ _ 26)
  · rw [queries_termCX]
  · intro t y _
    beta_reduce
    have hx : (Enum.equiv y.1 : ℕ) < d₀ + L := (Enum.equiv y.1).2
    exact ⟨by omega, by positivity, by positivity⟩
  · intro rt t y ht0
    obtain ⟨j, k⟩ := t
    have hj : j = 0 := Fin.ext (by simpa using ht0)
    subst hj
    simp only [OW.wordW, Fin.val_zero, ite_true]
    exact termWordRX_site P F hcw hd0 rt k y
  · intro U hU rt hrt
    have h := termCX_boundR (L := L) P hd1 hd hU hKT (fun j => (hrt j).1) hν (fun j => (hrt j).2) ht
    rw [tPortMX, basisEmb_compress] at h
    exact h

/-- **One stage of the circuit of Appendix H.4 for any evaluator**: from a level-`i` circuit with
error `α` for every output good for its target, the stage with local reflections `stageCL` has error
`α + 16(4^{-L} + η + 8(ε_U + ε_Φ))` for every stage output meeting the stage tolerances whose
children are good for the exact child targets at every phase point; its words are those of
`OW.wordW` at the fields of the register. -/
theorem levelSpecX_succ (hcw : P.cw = F.cw) {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2]
    {i : ℕ} {α η : ℝ}
    {good : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ → EvalTree L nR d₀ s i → Prop}
    (h : LevelSpecX J L nR K₁ KW F d₀ hd0 s RR i (dimR d₀ s i) α good) (hi : i + 1 ≤ J)
    {K : Code 𝔽 (s (i + 1)) nR} (hK : K.Valid) (hL1 : 1 ≤ L) (hη : 0 < η)
    (hKC : 2 * (L + 1) * dimR d₀ s i ≤ 2 ^ K₁) (hKR : dimR d₀ s i + s (i + 1) + L ≤ 2 ^ K₁)
    (hα : 0 ≤ α) (hvR : ∀ t, (RR (s (i + 1)) (dimR d₀ s i) t).Valid Q B)
    (haR : ∀ t, ∑ y, ‖recAmp Q B (RR (s (i + 1)) (dimR d₀ s i) t) y -
      rowState (s := s (i + 1)) K t y‖ ^ 2 ≤ (η / 8) ^ 2) :
    LevelSpecX J L nR K₁ KW F d₀ hd0 s RR (i + 1) (dimR d₀ s (i + 1))
      (α + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * (P.εU + P.εΦ))))
      (fun U o => StageGood Q B η K U o.1 ∧
        ∀ z, good (feedback (stageMat U o.1.perm) (binPhase K.coord K.α z)) (o.2 z)) := by
  obtain ⟨R, RW, iR, jR, iW, jW, idxEq, rw₀, c, wd, hist, loc, hcU, hcT, hcq, hrg, hW, hcb⟩ := h
  have hd1 : 1 ≤ dimR d₀ s i := dimR_pos s hd0 i
  have : NeZero (dimR d₀ s i) := ⟨by omega⟩
  set a₀ : Fin (dimR d₀ s i) := 0 with ha₀
  set tg : Fin 8 → Fin (J + 1) × Fin 8 := tgAt J i with htgdef
  have htg : Function.Injective tg := tgAt_injective J i
  have htg1 : ∀ k, ((tg k).1 : ℕ) = i + 1 := fun k => tgAt_fst hi k
  set e : Fin (dimR d₀ s i) ⊕ Fin (s (i + 1)) ≃ Fin (dimR d₀ s (i + 1)) := finSumFinEquiv
    with he
  set rwS : (((BGrid L nR × (Fin (L + 1) × Fin (dimR d₀ s i))) × WcTX K₁ KW Q F') ×
      (ScrX K₁ KW Q F' × Bool)) × R :=
    (((tgt₀ a₀, wc₀X P.f₀), (scr₀X P.f₀, false)), childPort idxEq rw₀ a₀) with hrwS
  set idxS : SRegX L nR (s (i + 1)) K₁ KW Q F' (Fin (dimR d₀ s i)) R ≃ (Fin (dimR d₀ s (i + 1)) ⊕ Fin L) ×
      ((((BGrid L nR × (Fin (L + 1) × Fin (dimR d₀ s i))) × WcTX K₁ KW Q F') × (ScrX K₁ KW Q F' × Bool)) × R) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.sumCongr e (Equiv.refl _))
      (Equiv.refl _)) with hidxS
  refine ⟨SRegX L nR (s (i + 1)) K₁ KW Q F' (Fin (dimR d₀ s i)) R,
    (((BGrid L nR × (Fin (L + 1) × Fin (dimR d₀ s i))) × WcTX K₁ KW Q F') × (ScrX K₁ KW Q F' × Bool)) × R,
    inferInstance, inferInstance, inferInstance, inferInstance, idxS, rwS,
    stageCL (nR := nR) (s := s (i + 1)) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq c,
    fun o => stageWordRX P tg a₀ o.1.colIn o.1.colOut (RR (s (i + 1)) (dimR d₀ s i)) o.1.perm
      (fun z => wd (o.2 z)),
    fun y l => if l = i + 1 then y.1.2.1.1.1 else hist y.2 l,
    fun t y => if (t.1 : ℕ) = i + 1 then
      ((Enum.equiv y.1.1 : ℕ), (y.1.2.1.1.2.1 : ℕ), (y.1.2.1.1.2.2 : ℕ), offS t.2 y, labS t.2 y)
      else loc t y.2,
    isUnitary_stageCL P _ _ _ tg a₀ idxEq hcU, ?_, ?_, ?_, ?_, ?_⟩
  · exact stageCL_tagsIn P _ _ _ a₀ idxEq (fun k => le_of_eq (htg1 k))
      (WCirc.tagsIn_mono (fun t ht => by omega) hcT)
  · rw [queries_stageCL, hcq]; ring
  · intro t y ht
    beta_reduce
    by_cases hti : (t.1 : ℕ) = i + 1
    · simp only [hti, ite_true]
      have hx : (Enum.equiv y.1.1 : ℕ) < dimR d₀ s i + s (i + 1) + L := (Enum.equiv y.1.1).2
      have hm : (y.1.2.1.1.2.1 : ℕ) < L + 1 := y.1.2.1.1.2.1.2
      have ha : (y.1.2.1.1.2.2 : ℕ) < dimR d₀ s i := y.1.2.1.1.2.2.2
      refine ⟨by omega, by omega, by omega⟩
    · simp only [hti, ite_false]
      exact hrg t y.2 (by omega)
  · intro o t y ht
    beta_reduce
    rcases Nat.lt_or_ge (t.1 : ℕ) (i + 1) with hlt | hge
    · -- a lookup of the child
      have hne : ∀ k, t ≠ tg k := fun k hk => by
        have := htg1 k; rw [← hk] at this; omega
      have hti : ¬ ((t.1 : ℕ) = i + 1) := by omega
      have hL : stageWordRX P tg a₀ o.1.colIn o.1.colOut (RR (s (i + 1)) (dimR d₀ s i)) o.1.perm
          (fun z => wd (o.2 z)) t y = wd (o.2 y.1.2.1.1.1) t y.2 := by
        simp only [stageWordRX, hne, ite_false]
      rw [hL, hW (o.2 y.1.2.1.1.1) t y.2 (by omega)]
      simp only [hti, ite_false]
      have hji : t.1.val ≠ i + 1 := hti
      simp only [OW.wordW, hji, ite_false]
      refine OW.wordW_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun l h1 h2 h3 => ?_
      have hl : l ≠ i + 1 := by omega
      simp only [hl, ite_false]
    · -- a lookup of the stage
      have hti : (t.1 : ℕ) = i + 1 := by omega
      have htt : t = tg t.2 := by
        refine Prod.ext (Fin.ext ?_) rfl
        rw [htg1, hti]
      rw [htt]
      have e1 := stageWordRX_site P F hcw htg o.1 (RR (s (i + 1)) (dimR d₀ s i)) (fun z => wd (o.2 z)) t.2 y
      rw [e1]
      have e2 : ((tg t.2).1 : ℕ) = i + 1 := htg1 t.2
      simp only [e2, ite_true]
      simp only [OW.wordW, ite_true]
      rfl
  · intro U hU o ho
    obtain ⟨⟨hD, hIn, hOut⟩, hch⟩ := ho
    have hVs : stageMat U o.1.perm ∈
        unitaryGroup (Fin (dimR d₀ s i) ⊕ Fin (s (i + 1))) ℂ :=
      Submonoid.mul_mem _ (permMat_mem_unitaryGroup _)
        (WCirc.submatrix_equiv_mem_unitaryGroup hU _)
    have hKC' : Fintype.card (TgC L (Fin (dimR d₀ s i))) ≤ 2 ^ K₁ := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      calc (L + 1) * dimR d₀ s i * 2 = 2 * (L + 1) * dimR d₀ s i := by ring
        _ ≤ 2 ^ K₁ := hKC
    have hKR' : Fintype.card (TgR L (s (i + 1)) (Fin (dimR d₀ s i))) ≤ 2 ^ K₁ := by
      simp only [Fintype.card_sum, Fintype.card_fin]; exact hKR
    have hchT : c.TagsIn fun t => t ∉ Set.range tg := WCirc.tagsIn_mono (fun t ht => by
      rintro ⟨k, rfl⟩
      have := htg1 k
      omega) hcT
    have hchild : ∀ z : BGrid L nR, ‖(Matrix.of fun a a' =>
        c.evalW (wd (o.2 z)) (childPort idxEq rw₀ a) (childPort idxEq rw₀ a')) -
          feedback (stageMat U o.1.perm) (binPhase K.coord K.α z)‖ ≤ α := fun z =>
      hcb (feedback (stageMat U o.1.perm) (binPhase K.coord K.α z))
        (feedback_mem_unitaryGroup hVs (binPhase_mem_unitaryGroup K z) hD (by norm_num)) (o.2 z)
        (hch z)
    have hb := stageCL_boundR P hK hL1 hVs hD hη hKC' hKR' (fun x z => (hIn x z).1)
      (fun x z => (hOut x z).1) hvR (fun x z => (hIn x z).2) (fun x z => (hOut x z).2) haR htg
      a₀ idxEq rw₀ hcU hchT (fun z => wd (o.2 z)) hα hchild o.1.perm
    have hπU : permMat o.1.perm * stageMat U o.1.perm = U.submatrix e e := by
      show permMat o.1.perm * (permMat o.1.perm⁻¹ * U.submatrix e e) = U.submatrix e e
      rw [← Matrix.mul_assoc, permMat_mul, mul_inv_cancel, permMat_one, Matrix.one_mul]
    rw [hπU] at hb
    refine le_trans (le_of_eq ?_) ((norm_submatrix_le _ e.symm.injective e.symm.injective).trans hb)
    congr 1
    rw [portInX, withZero_basisEmb, basisEmb_compress]
    ext a a'
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rfl

/-- **The induction over the stages of the circuit of Appendix H.4 for any evaluator**: along
dimensions `d_{i+1} = d_i + s_{i+1}` with `1 ≤ d_0 < 256`, every level `i ≤ J` satisfies
`LevelSpecX` for the output trees `EvalTree` and the tolerances `Good`, with error
`L_{26} (ν + ε) + 16 i (4^{-L} + η + 8 ε)`, `ε = ε_U + ε_Φ`, and the words of `OW.wordW`. -/
theorem levelSpecX_chain (hcw : P.cw = F.cw) {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2]
    (hd0' : d₀ < 256) {Nmax : ℕ} (hDmax : ∀ i ≤ J, dimR d₀ s i ≤ Nmax)
    (Kf : (s : ℕ) → Code 𝔽 s nR) (hKf : ∀ i, i + 1 ≤ J → (Kf (s (i + 1))).Valid) (hL1 : 1 ≤ L)
    {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) (hK : 2 * (L + 1) * Nmax ≤ 2 ^ K₁)
    (hK' : Nmax + L ≤ 2 ^ K₁)
    (hRR : ∀ i, i + 1 ≤ J → ∀ t, (RR (s (i + 1)) (dimR d₀ s i) t).Valid Q B ∧
      ∑ y, ‖recAmp Q B (RR (s (i + 1)) (dimR d₀ s i) t) y -
        rowState (s := s (i + 1)) (Kf (s (i + 1))) t y‖ ^ 2 ≤ (η / 8) ^ 2) :
    ∀ i ≤ J, LevelSpecX J L nR K₁ KW F d₀ hd0 s RR i (dimR d₀ s i)
      (ampLip 26 * (ν + (P.εU + P.εΦ)) +
        i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * (P.εU + P.εΦ)))))
      (Good Q B η ν Kf d₀ s i) := by
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hε : 0 ≤ P.εU + P.εΦ := add_nonneg P.εU_nonneg P.εΦ_nonneg
  intro i
  induction i with
  | zero =>
    intro _
    have h0 := hDmax 0 (Nat.zero_le _)
    simp only [dimR] at h0
    have hKT : 2 * d₀ ≤ 2 ^ K₁ :=
      calc 2 * d₀ ≤ 2 * (L + 1) * Nmax := by nlinarith
        _ ≤ 2 ^ K₁ := hK
    exact (levelSpecX_zero (J := J) (L := L) (nR := nR) (K₁ := K₁) (KW := KW) (P := P) (F := F)
      (d₀ := d₀) (hd0 := hd0) (s := s) (RR := RR) hcw hd0 hd0' hν hKT
      (le_trans (by omega) hK')).mono (by simp)
  | succ i ih =>
    intro hi
    have hDi := hDmax i (by omega)
    have hDi1 := hDmax (i + 1) hi
    simp only [dimR] at hDi1
    have hα : 0 ≤ ampLip 26 * (ν + (P.εU + P.εΦ)) +
        i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * (P.εU + P.εΦ)))) := by positivity
    have h := levelSpecX_succ (P := P) (F := F) hcw (ih (by omega)) hi (hKf i hi) hL1 hη
      (by calc 2 * (L + 1) * dimR d₀ s i ≤ 2 * (L + 1) * Nmax := Nat.mul_le_mul_left _ hDi
              _ ≤ 2 ^ K₁ := hK)
      (by omega) hα (fun t => (hRR i hi t).1) (fun t => (hRR i hi t).2)
    refine h.mono (le_of_eq ?_)
    push_cast
    ring

end Spec

/-! ### The parameters of Theorem A.2 -/

section Top

variable (n p r : ℕ)

/-- **The coefficient preparations of the circuit** at the parameters of Theorem A.2: the family
`IvB.famXW` on the words of the wire oracle. -/
noncomputable def famXP : PrepFamX (OW.KWW n p r) (Prm.Q n p) (Prm.B n p) (IvC.FW r) :=
  IvB.famXW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.hKh n p)

theorem famXP_cw : (famXP n p r).cw = (OW.famW n p r).cw := rfl

theorem famXP_err : (famXP n p r).εU + (famXP n p r).εΦ = 32 * (1 / 2 ^ r) :=
  IvB.famXW_err _ _ _ _ _

/-- **The circuit of Appendix H.4 at the parameters of Theorem A.2, for any evaluator**: at the top
level `J`, error `L_{26} (ν + 32·2^{-r}) + 16 J (4^{-L} + η + 256·2^{-r})` for every output good at
the top, with the words of `OW.wordW` for the family `OW.famW n p r` of the wire oracle. -/
theorem levelSpecX_top :
    LevelSpecX (Prm.J n) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (OW.KWW n p r) (OW.famW n p r)
      (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p) (Prm.J n)
      (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))
      (ampLip 26 * (Prm.ν n p + 32 * (1 / 2 ^ r)) +
        Prm.J n * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) + (Prm.η n p + 8 * (32 * (1 / 2 ^ r))))))
      (Good (Prm.Q n p) (Prm.B n p) (Prm.η n p) (Prm.ν n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.s n)
        (Prm.J n)) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hc := levelSpecX_chain (J := Prm.J n) (L := Prm.L n p) (nR := fieldDeg n)
    (K₁ := Prm.K₁ n p) (KW := OW.KWW n p r) (P := famXP n p r) (F := OW.famW n p r)
    (d₀ := Prm.d₀ n) (hd0 := h.hd0) (s := Prm.s n) (RR := PrmB.RR n p) (famXP_cw n p r)
    (𝔽 := Fld n) h.hd0' (Nmax := 2 ^ n) h.hDmax (PrmB.Kf n) (fun i hi => PrmB.Kf_valid n hi)
    h.hL1 h.hη hν h.hK h.hK' (fun i hi t => PrmB.RR_good n p hi t) (Prm.J n) le_rfl
  rw [famXP_err] at hc
  exact hc

end Top

end Bin

end Refined

end LinearQuerySynthesis
