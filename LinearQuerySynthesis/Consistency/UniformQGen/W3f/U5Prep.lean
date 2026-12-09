import LinearQuerySynthesis.Consistency.UniformQGen.W3f.U5Port
import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.U5Prep

/-!
# Numbered, counted generators of the unamplified encoders `unInOpsG` / `unOutOpsG` (with the preparations `pOpsW` of the column and row words)

* `prepN`: the canonical preparation (`pOpsW` with the ancillas `refl`, compiled as
  `CopyW.pOpsW0`) on the numbers `νP` of its wires, then the numbered exchange `exN`.
  **`pOpsW_num`**: every numbered preparation is `prepN` of the numbers of its wires (any
  numbering; through `NatW.pOpsW_relabel`).
* `mixXN`, `decXN`, `g4XN`: the canonical exchanges and degree test on numbers; `lpMixC_num`,
  `lpDecC_num`, `g4X_num`.
* `colXN`, `rowXN`; **`colPX_num`**, **`rowOpsX_num`**.
* `unInXN`, `unOutXN`; **`unInOpsG_num`**, **`unOutOpsG_num`**: for every numbering `ν` of the
  stage wires the numbered encoder is the numbered transforms `c₅`, `c₂` (`c₆`), the numbered
  preparations and the numbered degree test.
* `unInXC`, `unOutXC` (counted, from the counted transforms), `_val`, **`unInXC_cost_le`**,
  **`unOutXC_cost_le`**: for transforms of at most `qq` gates (`2 qq` for `c₆`), at most
  `unInBq qq + 4` (`+ 2 qq`) entries, each charged `emit b + c0Lin · arith b`, plus the cost of the
  counted transforms.
-/

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Elem Elem.GenQ NatW NumL PrepGW

/-! ### The preparation -/

section Prep

variable (K₁ q Kh r β : ℕ) (WT : Type*) [Fintype WT] [DecidableEq WT] {T : Type}



theorem length_prepN_le (νP : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ) (exN : ECirc ℕ)
    (t₁ t₂ : T) : (prepN K₁ q Kh r β WT νP exN t₁ t₂).length ≤
      prepGW K₁ q Kh r β + 2 + exN.length := by
  rw [prepN, List.length_append, List.length_map, length_nofCirc, CopyW.pOpsW0_eq,
    length_eq_gates_add_looks, pOpsW_looks]
  have h := gates_pOpsW_le (Function.Embedding.refl (PrepA K₁ q Kh r β))
    ([] : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ PrepA K₁ q Kh r β)) t₁ t₂
  simp only [List.length_nil, add_zero] at h
  omega

end Prep

/-! ### The exchanges and the degree test -/

section Lin

/-- The numbered mixed exchange: the canonical one on the numbers `νM` of its wires. -/
def mixXN (pp : PPar) (mX mY ℓ cY D : ℕ) (νM : PW (MixW mX mY) pp ⊕ LX.LPMixA pp mX mY ℓ → ℕ) :
    ECirc ℕ :=
  ECirc.map νM (LX.lpMixC pp mX mY ℓ cY D (Function.Embedding.refl _))

/-- The numbered label exchange. -/
def decXN (pp : PPar) (D : ℕ) (νD : PW (Fin pp.K₁) pp ⊕ LX.LPDecA pp → ℕ) : ECirc ℕ :=
  ECirc.map νD (LX.lpDecC pp D (Function.Embedding.refl _))

/-- The numbered degree test. -/
def g4XN (K₁ q Kh r β L nR mb : ℕ) (νG : EWX K₁ q Kh r β L nR mb ⊕ LX.LDtA (estar L) mb → ℕ) :
    ECirc ℕ :=
  ECirc.map νG (dtCX K₁ q Kh r β L nR mb (Function.Embedding.refl _))

variable {P : Type*} [Fintype P] [DecidableEq P]

theorem lpMixC_num (pp : PPar) (mX mY ℓ cY D : ℕ) (pa : LX.LPMixA pp mX mY ℓ ↪ P)
    (ν : PW (MixW mX mY) pp ⊕ P → ℕ) :
    ECirc.map ν (LX.lpMixC pp mX mY ℓ cY D pa) = mixXN pp mX mY ℓ cY D (ν ∘ pwE pa) := by
  rw [mixXN, ← GenQX.emap_map, lpMixC_relabel]
  rfl

theorem lpDecC_num (pp : PPar) (D : ℕ) (pa : LX.LPDecA pp ↪ P) (ν : PW (Fin pp.K₁) pp ⊕ P → ℕ) :
    ECirc.map ν (LX.lpDecC pp D pa) = decXN pp D (ν ∘ pwE pa) := by
  rw [decXN, ← GenQX.emap_map, lpDecC_relabel]
  rfl

theorem lpDecC_numW (K₁ q Kh r β D : ℕ) (pa : LX.LPDecA (ppW K₁ q Kh r β) ↪ P)
    (ν : PW (Fin K₁) (ppW K₁ q Kh r β) ⊕ P → ℕ) :
    ECirc.map ν (LX.lpDecC (ppW K₁ q Kh r β) D pa) = decXN (ppW K₁ q Kh r β) D (ν ∘ pwE pa) :=
  lpDecC_num _ _ _ _

theorem dtCX_num (K₁ q Kh r β L nR mb : ℕ) (pd : LX.LDtA (estar L) mb ↪ P)
    (ν : EWX K₁ q Kh r β L nR mb ⊕ P → ℕ) :
    ECirc.map ν (dtCX K₁ q Kh r β L nR mb pd) = g4XN K₁ q Kh r β L nR mb (ν ∘ pwE pd) := by
  rw [g4XN, ← GenQX.emap_map, dtCX_relabel]
  rfl

theorem length_mixXN_le (pp : PPar) (mX mY ℓ cY D : ℕ)
    (νM : PW (MixW mX mY) pp ⊕ LX.LPMixA pp mX mY ℓ → ℕ) :
    (mixXN pp mX mY ℓ cY D νM).length ≤ LX.lmixB pp mX mY ℓ := by
  rw [mixXN, ECirc.length_map]
  exact LX.length_lpMixC_le _ _ _ _ _ _ _

theorem length_decXN_le (pp : PPar) (D : ℕ) (νD : PW (Fin pp.K₁) pp ⊕ LX.LPDecA pp → ℕ) :
    (decXN pp D νD).length ≤ LX.ldecB pp := by
  rw [decXN, ECirc.length_map]
  exact LX.length_lpDecC_le _ _ _

theorem length_g4XN_le (K₁ q Kh r β L nR mb : ℕ)
    (νG : EWX K₁ q Kh r β L nR mb ⊕ LX.LDtA (estar L) mb → ℕ) :
    (g4XN K₁ q Kh r β L nR mb νG).length ≤ LX.ldtB (estar L) mb := by
  rw [g4XN, ECirc.length_map]
  unfold dtCX
  exact LX.length_lowerLPerm_le _ _ _ _ _ _ _ _ _ _ _ (LX.ldtG_bound _ _ _ _)
    (LX.ldtG_bound _ _ _ _)

end Lin

/-! ### The column and row preparations, the degree test of a stage -/

section Stage

variable (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP) {T : Type}

/-- **The numbered column preparation.** -/
def colXN (νP : XWg K₁ q Kh r β (MixW mb K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νM : PW (MixW mb K₁) (ppW K₁ q Kh r β) ⊕
      LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) → ℕ) (t₁ t₂ : T) : List (NOp T) :=
  prepN K₁ q Kh r β (MixW mb K₁) νP
    (mixXN (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) (Enum.card κ) (Enum.card (TgC L κ)) νM)
    t₁ t₂

/-- **The numbered row preparation.** -/
def rowXN (νP : XWg K₁ q Kh r β (Fin K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νD : PW (Fin K₁) (ppW K₁ q Kh r β) ⊕ LX.LPDecA (ppW K₁ q Kh r β) → ℕ) (t₁ t₂ : T) :
    List (NOp T) :=
  prepN K₁ q Kh r β (Fin K₁) νP (decXN (ppW K₁ q Kh r β) (Enum.card (TgR L s κ)) νD) t₁ t₂

/-- The numbers of the column preparation's wires. -/
def nuPc (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) :
    XWg K₁ q Kh r β (MixW mb K₁) (PrepA K₁ q Kh r β) → ℕ :=
  ν ∘ ιCX K₁ q Kh r β L nR mb Wch WP ∘ xwE (pxPr ιS)

/-- The numbers of the mixed exchange's wires. -/
def nuMx (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) :
    PW (MixW mb K₁) (ppW K₁ q Kh r β) ⊕ LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) →
      ℕ :=
  ν ∘ ιCX K₁ q Kh r β L nR mb Wch WP ∘ Sum.inl ∘ pwE (pxMx ιS)

/-- The numbers of the row preparation's wires. -/
def nuPr (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) :
    XWg K₁ q Kh r β (Fin K₁) (PrepA K₁ q Kh r β) → ℕ :=
  ν ∘ ιRX K₁ q Kh r β L nR mb Wch WP ∘ xwE (pxPr ιS)

/-- The numbers of the label exchange's wires. -/
def nuDc (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) :
    PW (Fin K₁) (ppW K₁ q Kh r β) ⊕ LX.LPDecA (ppW K₁ q Kh r β) → ℕ :=
  ν ∘ ιRX K₁ q Kh r β L nR mb Wch WP ∘ Sum.inl ∘ pwE (pxDc ιS)

/-- The numbers of the degree test's wires. -/
def nuDt (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) :
    EWX K₁ q Kh r β L nR mb ⊕ LX.LDtA (estar L) mb → ℕ :=
  ν ∘ ιEnc0 K₁ q Kh r β L nR mb Wch WP ∘ pwE (pxDt ιS)

/-- **`colPX`, numbered**, for every numbering `ν`. -/
theorem colPX_num (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) (t₁ t₂ : T) :
    (colPX K₁ q Kh r β L nR mb κ Wch WP ιS t₁ t₂).map (EOp.num ν) =
      colXN K₁ q Kh r β L mb κ (nuPc K₁ q Kh r β L nR mb Wch WP ιS ν)
        (nuMx K₁ q Kh r β L nR mb Wch WP ιS ν) t₁ t₂ := by
  unfold colPX
  rw [map_num_map, pOpsW_num, lpMixC_num]
  rfl

/-- **`rowOpsX`, numbered**, for every numbering `ν`. -/
theorem rowOpsX_num (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) (t₁ t₂ : T) :
    (rowOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS t₁ t₂).map (EOp.num ν) =
      rowXN K₁ q Kh r β L s κ (nuPr K₁ q Kh r β L nR mb Wch WP ιS ν)
        (nuDc K₁ q Kh r β L nR mb Wch WP ιS ν) t₁ t₂ := by
  unfold rowOpsX
  rw [map_num_map, pOpsW_num, lpDecC_numW]
  rfl

/-- **`g4X`, numbered**, for every numbering `ν`. -/
theorem g4X_num (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) :
    ECirc.map ν (g4X K₁ q Kh r β L nR mb Wch WP ιS) =
      g4XN K₁ q Kh r β L nR mb (nuDt K₁ q Kh r β L nR mb Wch WP ιS ν) := by
  unfold g4X
  rw [GenQX.emap_map, dtCX_num]
  rfl

theorem length_colXN_le (νP : XWg K₁ q Kh r β (MixW mb K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νM : PW (MixW mb K₁) (ppW K₁ q Kh r β) ⊕
      LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) → ℕ) (t₁ t₂ : T) :
    (colXN K₁ q Kh r β L mb κ νP νM t₁ t₂).length ≤
      prepGW K₁ q Kh r β + 2 + LX.lmixB (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) :=
  (length_prepN_le _ _ _ _ _ _ _ _ _ _).trans
    (Nat.add_le_add_left (length_mixXN_le _ _ _ _ _ _ _) _)

theorem length_rowXN_le (νP : XWg K₁ q Kh r β (Fin K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νD : PW (Fin K₁) (ppW K₁ q Kh r β) ⊕ LX.LPDecA (ppW K₁ q Kh r β) → ℕ) (t₁ t₂ : T) :
    (rowXN K₁ q Kh r β L s κ νP νD t₁ t₂).length ≤
      prepGW K₁ q Kh r β + 2 + LX.ldecB (ppW K₁ q Kh r β) :=
  (length_prepN_le _ _ _ _ _ _ _ _ _ _).trans (Nat.add_le_add_left (length_decXN_le _ _ _) _)

end Stage

/-! ### The unamplified encoders -/

section Enc

variable {T : Type}

/-- **The numbered input encoder**: `c₅`, the column preparation, `c₂`, the row preparation's
adjoint, the degree test, `c₅`, all numbered. -/
def unInXN (c5N c2N : ECirc ℕ) (colN rowN : List (NOp T)) (g4N : ECirc ℕ) : List (NOp T) :=
  (nofCirc c5N ++ colN) ++ (nofCirc c2N ++ (nadjL rowN ++ (nofCirc g4N ++ nofCirc c5N)))

/-- **The numbered output encoder**: as the input encoder, then `c₆`. -/
def unOutXN (c5N c2N c6N : ECirc ℕ) (colN rowN : List (NOp T)) (g4N : ECirc ℕ) :
    List (NOp T) :=
  (nofCirc c5N ++ colN) ++
    (nofCirc c2N ++ (nadjL rowN ++ (nofCirc g4N ++ (nofCirc c5N ++ nofCirc c6N))))

theorem length_unInXN (c5N c2N : ECirc ℕ) (colN rowN : List (NOp T)) (g4N : ECirc ℕ) :
    (unInXN c5N c2N colN rowN g4N).length =
      2 * c5N.length + c2N.length + colN.length + rowN.length + g4N.length := by
  simp only [unInXN, List.length_append, length_nofCirc, length_nadjL]
  omega

theorem length_unOutXN (c5N c2N c6N : ECirc ℕ) (colN rowN : List (NOp T)) (g4N : ECirc ℕ) :
    (unOutXN c5N c2N c6N colN rowN g4N).length =
      2 * c5N.length + c2N.length + c6N.length + colN.length + rowN.length + g4N.length := by
  simp only [unOutXN, List.length_append, length_nofCirc, length_nadjL]
  omega

variable (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP)

/-- **`unInOpsG`, numbered**: for every numbering `ν` of the stage wires, the numbered input
encoder is the numbered transforms, preparations and degree test. -/
theorem unInOpsG_num (ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ)
    (c₅ c₂ : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP)) (tc₁ tc₂ tr₁ tr₂ : T) :
    (unInOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ tc₁ tc₂ tr₁ tr₂).map (EOp.num ν) =
      unInXN (ECirc.map ν c₅) (ECirc.map ν c₂)
        (colXN K₁ q Kh r β L mb κ (nuPc K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))
          (nuMx K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl)) tc₁ tc₂)
        (rowXN K₁ q Kh r β L s κ (nuPr K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))
          (nuDc K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl)) tr₁ tr₂)
        (g4XN K₁ q Kh r β L nR mb (nuDt K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))) := by
  unfold unInOpsG liftQ
  simp only [List.map_append, map_num_map, map_num_ofCirc, map_num_adj, colPX_num, rowOpsX_num,
    g4X_num]
  rfl

/-- **`unOutOpsG`, numbered**, for every numbering `ν`. -/
theorem unOutOpsG_num (ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ)
    (c₅ c₂ c₆ : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP)) (tc₁ tc₂ tr₁ tr₂ : T) :
    (unOutOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ c₆ tc₁ tc₂ tr₁ tr₂).map (EOp.num ν) =
      unOutXN (ECirc.map ν c₅) (ECirc.map ν c₂) (ECirc.map ν c₆)
        (colXN K₁ q Kh r β L mb κ (nuPc K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))
          (nuMx K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl)) tc₁ tc₂)
        (rowXN K₁ q Kh r β L s κ (nuPr K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))
          (nuDc K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl)) tr₁ tr₂)
        (g4XN K₁ q Kh r β L nR mb (nuDt K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))) := by
  unfold unOutOpsG liftQ
  simp only [List.map_append, map_num_map, map_num_ofCirc, map_num_adj, colPX_num, rowOpsX_num,
    g4X_num]
  rfl

/-- **The counted input encoder**: the counted transforms `c5C`, `c2C`, then the encoder written
on the numbers `νPc`, `νMx`, `νPr`, `νDc`, `νDt` of the wires of its preparations and degree
test. -/
def unInXC (cm : CostIface) (b : ℕ)
    (νPc : XWg K₁ q Kh r β (MixW mb K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νMx : PW (MixW mb K₁) (ppW K₁ q Kh r β) ⊕
      LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) → ℕ)
    (νPr : XWg K₁ q Kh r β (Fin K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νDc : PW (Fin K₁) (ppW K₁ q Kh r β) ⊕ LX.LPDecA (ppW K₁ q Kh r β) → ℕ)
    (νDt : EWX K₁ q Kh r β L nR mb ⊕ LX.LDtA (estar L) mb → ℕ) (tc₁ tc₂ tr₁ tr₂ : T)
    (c5C c2C : Exec.Cnt (ECirc ℕ)) : Exec.Cnt (List (NOp T)) :=
  emitAfter cm b c0Lin ⟨(c5C.val, c2C.val), c5C.cost + c2C.cost⟩ fun p =>
    unInXN p.1 p.2 (colXN K₁ q Kh r β L mb κ νPc νMx tc₁ tc₂)
      (rowXN K₁ q Kh r β L s κ νPr νDc tr₁ tr₂) (g4XN K₁ q Kh r β L nR mb νDt)

/-- **The counted output encoder.** -/
def unOutXC (cm : CostIface) (b : ℕ)
    (νPc : XWg K₁ q Kh r β (MixW mb K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νMx : PW (MixW mb K₁) (ppW K₁ q Kh r β) ⊕
      LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) → ℕ)
    (νPr : XWg K₁ q Kh r β (Fin K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νDc : PW (Fin K₁) (ppW K₁ q Kh r β) ⊕ LX.LPDecA (ppW K₁ q Kh r β) → ℕ)
    (νDt : EWX K₁ q Kh r β L nR mb ⊕ LX.LDtA (estar L) mb → ℕ) (tc₁ tc₂ tr₁ tr₂ : T)
    (c5C c2C c6C : Exec.Cnt (ECirc ℕ)) : Exec.Cnt (List (NOp T)) :=
  emitAfter cm b c0Lin ⟨(c5C.val, c2C.val, c6C.val), c5C.cost + c2C.cost + c6C.cost⟩ fun p =>
    unOutXN p.1 p.2.1 p.2.2 (colXN K₁ q Kh r β L mb κ νPc νMx tc₁ tc₂)
      (rowXN K₁ q Kh r β L s κ νPr νDc tr₁ tr₂) (g4XN K₁ q Kh r β L nR mb νDt)

theorem unInXC_val (cm : CostIface) (b : ℕ)
    (νPc : XWg K₁ q Kh r β (MixW mb K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νMx : PW (MixW mb K₁) (ppW K₁ q Kh r β) ⊕
      LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) → ℕ)
    (νPr : XWg K₁ q Kh r β (Fin K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νDc : PW (Fin K₁) (ppW K₁ q Kh r β) ⊕ LX.LPDecA (ppW K₁ q Kh r β) → ℕ)
    (νDt : EWX K₁ q Kh r β L nR mb ⊕ LX.LDtA (estar L) mb → ℕ) (tc₁ tc₂ tr₁ tr₂ : T)
    (c5C c2C : Exec.Cnt (ECirc ℕ)) :
    (unInXC K₁ q Kh r β L nR mb s κ cm b νPc νMx νPr νDc νDt tc₁ tc₂ tr₁ tr₂ c5C c2C).val =
      unInXN c5C.val c2C.val (colXN K₁ q Kh r β L mb κ νPc νMx tc₁ tc₂)
        (rowXN K₁ q Kh r β L s κ νPr νDc tr₁ tr₂) (g4XN K₁ q Kh r β L nR mb νDt) := rfl

theorem unOutXC_val (cm : CostIface) (b : ℕ)
    (νPc : XWg K₁ q Kh r β (MixW mb K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νMx : PW (MixW mb K₁) (ppW K₁ q Kh r β) ⊕
      LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) → ℕ)
    (νPr : XWg K₁ q Kh r β (Fin K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νDc : PW (Fin K₁) (ppW K₁ q Kh r β) ⊕ LX.LPDecA (ppW K₁ q Kh r β) → ℕ)
    (νDt : EWX K₁ q Kh r β L nR mb ⊕ LX.LDtA (estar L) mb → ℕ) (tc₁ tc₂ tr₁ tr₂ : T)
    (c5C c2C c6C : Exec.Cnt (ECirc ℕ)) :
    (unOutXC K₁ q Kh r β L nR mb s κ cm b νPc νMx νPr νDc νDt tc₁ tc₂ tr₁ tr₂ c5C c2C c6C).val =
      unOutXN c5C.val c2C.val c6C.val (colXN K₁ q Kh r β L mb κ νPc νMx tc₁ tc₂)
        (rowXN K₁ q Kh r β L s κ νPr νDc tr₁ tr₂) (g4XN K₁ q Kh r β L nR mb νDt) := rfl

/-- **Counted `unInOpsG`, value**: from the numbered transforms, the numbered encoder. -/
theorem unInXC_val_num (cm : CostIface) (b : ℕ) (ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ)
    (c₅ c₂ : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP)) (tc₁ tc₂ tr₁ tr₂ : T)
    (c5C c2C : Exec.Cnt (ECirc ℕ)) (h5 : c5C.val = ECirc.map ν c₅)
    (h2 : c2C.val = ECirc.map ν c₂) :
    (unInXC K₁ q Kh r β L nR mb s κ cm b (nuPc K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))
        (nuMx K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))
        (nuPr K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))
        (nuDc K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))
        (nuDt K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl)) tc₁ tc₂ tr₁ tr₂ c5C c2C).val =
      (unInOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ tc₁ tc₂ tr₁ tr₂).map (EOp.num ν) := by
  rw [unInXC_val, h5, h2, unInOpsG_num]

/-- **Counted `unOutOpsG`, value.** -/
theorem unOutXC_val_num (cm : CostIface) (b : ℕ) (ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ)
    (c₅ c₂ c₆ : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP)) (tc₁ tc₂ tr₁ tr₂ : T)
    (c5C c2C c6C : Exec.Cnt (ECirc ℕ)) (h5 : c5C.val = ECirc.map ν c₅)
    (h2 : c2C.val = ECirc.map ν c₂) (h6 : c6C.val = ECirc.map ν c₆) :
    (unOutXC K₁ q Kh r β L nR mb s κ cm b (nuPc K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))
        (nuMx K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))
        (nuPr K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))
        (nuDc K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl))
        (nuDt K₁ q Kh r β L nR mb Wch WP ιS (ν ∘ poolInl)) tc₁ tc₂ tr₁ tr₂ c5C c2C c6C).val =
      (unOutOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ c₆ tc₁ tc₂ tr₁ tr₂).map
        (EOp.num ν) := by
  rw [unOutXC_val, h5, h2, h6, unOutOpsG_num]

/-- **Counted `unInOpsG`, cost**: for transforms of at most `qq` entries, at most
`unInBq qq + 4` written entries (the gate bound of the package's `gates_unInOpsG_le` and the four
lookups), plus the cost of the counted transforms. -/
theorem unInXC_cost_le (cm : CostIface) (b qq : ℕ)
    (νPc : XWg K₁ q Kh r β (MixW mb K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νMx : PW (MixW mb K₁) (ppW K₁ q Kh r β) ⊕
      LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) → ℕ)
    (νPr : XWg K₁ q Kh r β (Fin K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νDc : PW (Fin K₁) (ppW K₁ q Kh r β) ⊕ LX.LPDecA (ppW K₁ q Kh r β) → ℕ)
    (νDt : EWX K₁ q Kh r β L nR mb ⊕ LX.LDtA (estar L) mb → ℕ) (tc₁ tc₂ tr₁ tr₂ : T)
    (c5C c2C : Exec.Cnt (ECirc ℕ)) (h5 : c5C.val.length ≤ qq) (h2 : c2C.val.length ≤ qq) :
    (unInXC K₁ q Kh r β L nR mb s κ cm b νPc νMx νPr νDc νDt tc₁ tc₂ tr₁ tr₂ c5C c2C).cost ≤
      c5C.cost + c2C.cost +
        (unInBq K₁ q Kh r β L nR mb qq + 4) * (cm.emit b + c0Lin * cm.arith b) := by
  apply emitAfter_cost_le
  dsimp only
  rw [length_unInXN]
  have hc := length_colXN_le K₁ q Kh r β L mb κ νPc νMx tc₁ tc₂
  have hr := length_rowXN_le K₁ q Kh r β L s κ νPr νDc tr₁ tr₂
  have hg := length_g4XN_le K₁ q Kh r β L nR mb νDt
  unfold unInBq
  omega

/-- **Counted `unOutOpsG`, cost**: for transforms `c₅`, `c₂` of at most `qq` entries and `c₆` of
at most `2 qq`, at most `unInBq qq + 2 qq + 4` written entries. -/
theorem unOutXC_cost_le (cm : CostIface) (b qq : ℕ)
    (νPc : XWg K₁ q Kh r β (MixW mb K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νMx : PW (MixW mb K₁) (ppW K₁ q Kh r β) ⊕
      LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) → ℕ)
    (νPr : XWg K₁ q Kh r β (Fin K₁) (PrepA K₁ q Kh r β) → ℕ)
    (νDc : PW (Fin K₁) (ppW K₁ q Kh r β) ⊕ LX.LPDecA (ppW K₁ q Kh r β) → ℕ)
    (νDt : EWX K₁ q Kh r β L nR mb ⊕ LX.LDtA (estar L) mb → ℕ) (tc₁ tc₂ tr₁ tr₂ : T)
    (c5C c2C c6C : Exec.Cnt (ECirc ℕ)) (h5 : c5C.val.length ≤ qq) (h2 : c2C.val.length ≤ qq)
    (h6 : c6C.val.length ≤ 2 * qq) :
    (unOutXC K₁ q Kh r β L nR mb s κ cm b νPc νMx νPr νDc νDt tc₁ tc₂ tr₁ tr₂ c5C c2C c6C).cost ≤
      c5C.cost + c2C.cost + c6C.cost +
        (unInBq K₁ q Kh r β L nR mb qq + 2 * qq + 4) * (cm.emit b + c0Lin * cm.arith b) := by
  apply emitAfter_cost_le
  dsimp only
  rw [length_unOutXN]
  have hc := length_colXN_le K₁ q Kh r β L mb κ νPc νMx tc₁ tc₂
  have hr := length_rowXN_le K₁ q Kh r β L s κ νPr νDc tr₁ tr₂
  have hg := length_g4XN_le K₁ q Kh r β L nR mb νDt
  unfold unInBq
  omega

end Enc

end GenA2

end RS

end Refined

end LinearQuerySynthesis

