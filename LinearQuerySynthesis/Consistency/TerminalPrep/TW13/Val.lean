import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4PermA
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinLibD
import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.U1Stmt
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`encC_append`, `emap_append`, `encNLU_nofCirc`, `prtOff`, `prtSub`, `prtFlip`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW NatW

namespace TW13

theorem encC_append (a b : List (EG ℕ)) : encC (a ++ b) = encC a ++ encC b := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.encC_append, *]

theorem emap_append {W : Type*} (ν : W → ℕ) (a b : ECirc W) :
    ECirc.map ν (a ++ b) = ECirc.map ν a ++ ECirc.map ν b := by
  simp [ECirc.map]

export _root_.LinearQuerySynthesis.IBC.LP (encNLU_append)

theorem encNLU_nofCirc {T : Type} (tg : T → ℤ) (c : List (EG ℕ)) :
    encNLU tg (nofCirc c : List (NOp T)) = encC c := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [nofCirc, List.map_cons, encNLU, List.flatMap_cons, encC] at ih ⊢
    rw [ih]; rfl

export _root_.LinearQuerySynthesis.TwinLX.TW4 (ecirc_map_map)

section Parts

variable (K₁ q Kh r β : ℕ) (WT : Type) [Fintype WT] [DecidableEq WT]
  (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ)

-- prtOff prtSub prtFlip prtCr prtHh prtNi prtRu prtPh
/-- The Hadamards on the offset wires. -/
noncomputable def prtOff : List ℤ :=
  encC (ECirc.map (fun j => ν (Sum.inl (pOffW WT (ppW K₁ q Kh r β) j))) (onWs fun _ : Fin q => [OG.H]))

/-- The subtraction exchange. -/
noncomputable def prtSub : List ℤ :=
  encC (ECirc.map (ν ∘ Sum.inl) (CopyW.pSubWC0 K₁ q Kh r β WT (paS (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

/-- The flag flip. -/
noncomputable def prtFlip : List ℤ := encC (ECirc.map ν (PrepGW.flipC K₁ Kh β WT (PrepA K₁ q Kh r β)))

/-- The coefficient rotation. -/
noncomputable def prtCr : List ℤ :=
  encC (ECirc.map ν (CopyW.crC0 K₁ q Kh r β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

/-- The Hadamards on the low offset bits (with the mask exchange). -/
noncomputable def prtHh : List ℤ :=
  encC (ECirc.map ν (CopyW.hhC0 K₁ q Kh r β WT (paX (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

/-- The first reflection `-R_ι`. -/
noncomputable def prtNi : List ℤ :=
  encC (ECirc.map ν (nRιC K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))
    (paR (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

/-- The second reflection `R_υ`. -/
noncomputable def prtRu : List ℤ :=
  encC (ECirc.map ν (rυC K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))
    (paR (Function.Embedding.refl (PrepA K₁ q Kh r β)))))

/-- The phase gate. -/
noncomputable def prtPh : List ℤ :=
  encC (ECirc.map ν (CopyW.phC0 K₁ q Kh r β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))))


/-- The adjoint coefficient rotation. -/
noncomputable def prtCrA : List ℤ :=
  encC (ECirc.map ν (ECirc.adj (CopyW.crC0 K₁ q Kh r β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))))

/-- The first lookup's targets, numbered. -/
noncomputable def tgtL : List ℕ := List.ofFn fun j => ν (Sum.inl (pTgtL WT (ppW K₁ q Kh r β) j))

/-- The second lookup's targets, numbered. -/
noncomputable def tgtP : List ℕ := List.ofFn fun j => ν (Sum.inl (pTgtP WT (ppW K₁ q Kh r β) j))

/-- **The parts of the canonical preparation**, in order. -/
noncomputable def prepParts {T : Type} (tg : T → ℤ) (t₁ t₂ : T) : List ℤ :=
  prtOff K₁ q Kh r β WT ν ++ (encNU tg (.look t₁ (tgtL K₁ q Kh r β WT ν)) ++ (prtSub K₁ q Kh r β WT ν ++
  (prtFlip K₁ q Kh r β WT ν ++ (prtCrA K₁ q Kh r β WT ν ++ (prtHh K₁ q Kh r β WT ν ++
  (prtNi K₁ q Kh r β WT ν ++ (prtHh K₁ q Kh r β WT ν ++ (prtCr K₁ q Kh r β WT ν ++
  (prtRu K₁ q Kh r β WT ν ++ (prtCrA K₁ q Kh r β WT ν ++ (prtHh K₁ q Kh r β WT ν ++
  (prtPh K₁ q Kh r β WT ν ++ encNU tg (.look t₂ (tgtP K₁ q Kh r β WT ν))))))))))))))

-- prep_split udC0_split
theorem prep_split {T : Type} (tg : T → ℤ) (t₁ t₂ : T) :
    encNLU tg ((CopyW.pOpsW0 K₁ q Kh r β WT (Function.Embedding.refl (PrepA K₁ q Kh r β))
      ([] : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ PrepA K₁ q Kh r β)) t₁ t₂).map (EOp.num ν)) =
    encC (ECirc.map (fun j => ν (Sum.inl (pOffW WT (ppW K₁ q Kh r β) j))) (onWs fun _ : Fin q => [OG.H])) ++
    (encNU tg (.look t₁ (List.ofFn fun j => ν (Sum.inl (pTgtL WT (ppW K₁ q Kh r β) j)))) ++
    (encC (ECirc.map (ν ∘ Sum.inl) (CopyW.pSubWC0 K₁ q Kh r β WT
      (paS (Function.Embedding.refl (PrepA K₁ q Kh r β))))) ++
    (encC (ECirc.map ν (CopyW.udC0 K₁ q Kh r β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))
      (paR (Function.Embedding.refl (PrepA K₁ q Kh r β))) (paX (Function.Embedding.refl (PrepA K₁ q Kh r β))))) ++
    (encC (ECirc.map ν (CopyW.phC0 K₁ q Kh r β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))) ++
    encNU tg (.look t₂ (List.ofFn fun j => ν (Sum.inl (pTgtP WT (ppW K₁ q Kh r β) j)))))))) := by
  simp only [CopyW.pOpsW0, List.map_append, map_num_ofCirc, List.map_cons, List.map_nil, EOp.num,
    encNLU_append, encNLU_nofCirc, ecirc_map_map]
  simp [encNLU, encC, ECirc.map, Function.comp_def]

theorem udC0_split :
    encC (ECirc.map ν (CopyW.udC0 K₁ q Kh r β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))
      (paR (Function.Embedding.refl (PrepA K₁ q Kh r β))) (paX (Function.Embedding.refl (PrepA K₁ q Kh r β))))) =
    encC (ECirc.map ν (PrepGW.flipC K₁ Kh β WT (PrepA K₁ q Kh r β))) ++
    (encC (ECirc.map ν (ECirc.adj (CopyW.crC0 K₁ q Kh r β WT (paG (Function.Embedding.refl _))))) ++
    (encC (ECirc.map ν (CopyW.hhC0 K₁ q Kh r β WT (paX (Function.Embedding.refl (PrepA K₁ q Kh r β))))) ++
    (encC (ECirc.map ν (nRιC K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))
      (paR (Function.Embedding.refl (PrepA K₁ q Kh r β))))) ++
    (encC (ECirc.map ν (CopyW.hhC0 K₁ q Kh r β WT (paX (Function.Embedding.refl (PrepA K₁ q Kh r β))))) ++
    (encC (ECirc.map ν (CopyW.crC0 K₁ q Kh r β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))))) ++
    (encC (ECirc.map ν (rυC K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β)))
      (paR (Function.Embedding.refl (PrepA K₁ q Kh r β))))) ++
    (encC (ECirc.map ν (ECirc.adj (CopyW.crC0 K₁ q Kh r β WT (paG (Function.Embedding.refl _))))) ++
    encC (ECirc.map ν (CopyW.hhC0 K₁ q Kh r β WT (paX (Function.Embedding.refl (PrepA K₁ q Kh r β)))))))))))) := by
  simp only [CopyW.udC0, emap_append, encC_append, List.append_assoc]


theorem prepParts_eq {T : Type} (tg : T → ℤ) (t₁ t₂ : T) :
    encNLU tg ((CopyW.pOpsW0 K₁ q Kh r β WT (Function.Embedding.refl (PrepA K₁ q Kh r β))
      ([] : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ PrepA K₁ q Kh r β)) t₁ t₂).map (EOp.num ν)) =
    prepParts K₁ q Kh r β WT ν tg t₁ t₂ := by
  rw [prep_split, udC0_split]
  simp only [prepParts, prtOff, prtSub, prtFlip, prtCrA, prtCr, prtHh, prtNi, prtRu, prtPh, tgtL, tgtP,
    List.append_assoc]

end Parts

/-! ### The terminal's preparation -/

section Trm

variable (K₁ q Kh r β d : ℕ)

/-- The numbering of the canonical preparation's wires inside the terminal. -/
def nuP (ν : TWqX K₁ q Kh r β → ℕ) : XWg K₁ q Kh r β (MixW K₁ 0) (PrepA K₁ q Kh r β) → ℕ :=
  ν ∘ ιTX K₁ q Kh r β (TPoolX K₁ q Kh r β) ∘ Sum.map (Sum.map id (tpPrX K₁ q Kh r β)) id

/-- The numbering of the mixed exchange's local wires inside the terminal. -/
def nuM (ν : TWqX K₁ q Kh r β → ℕ) :
    LocW (lpMixWd (ppW K₁ q Kh r β) K₁ 0) (pMixN (ppW K₁ q Kh r β) K₁ 0) 1
      (lpMixG (ppW K₁ q Kh r β) K₁ 0 (tLX K₁)) → ℕ :=
  ν ∘ ιTX K₁ q Kh r β (TPoolX K₁ q Kh r β) ∘ Sum.inl ∘
    Sum.elim (lpMixIn (ppW K₁ q Kh r β) K₁ 0) (Sum.inr ∘ tpMxX K₁ q Kh r β)

/-- The mixed exchange of the terminal's preparation, numbered. -/
noncomputable def mixPart (ν : TWqX K₁ q Kh r β → ℕ) : List ℤ :=
  encC (ECirc.map (nuM K₁ q Kh r β ν)
    (lpermCan (lpMixWd (ppW K₁ q Kh r β) K₁ 0) (pMixN (ppW K₁ q Kh r β) K₁ 0) 1
      (lpMixG (ppW K₁ q Kh r β) K₁ 0 (tLX K₁)) (.inr (.inr (.inr ⟨0, lpMixG_pos _ _ _ _⟩)))
      (lmixProg K₁ 0 K₁ (tLX K₁) 1 (d * 1 * 2)) (lmixProg K₁ 0 K₁ (tLX K₁) 1 (d * 1 * 2))
      (lmixO K₁ 0 K₁ (tLX K₁)) (lmixO K₁ 0 K₁ (tLX K₁))))

/-- **The value of the terminal's column preparation**, for every numbering `ν`: the parts of the
canonical preparation at `nuP ν`, then the mixed exchange at `nuM ν`. -/
theorem tPrep_val {T : Type} (tg : T → ℤ) (t₁ t₂ : T) (ν : TWqX K₁ q Kh r β → ℕ) :
    encNLU tg ((RS.tPrepOpsX K₁ q Kh r β d t₁ t₂).map (EOp.num ν)) =
      prepParts K₁ q Kh r β (MixW K₁ 0) (nuP K₁ q Kh r β ν) tg t₁ t₂ ++ mixPart K₁ q Kh r β d ν := by
  rw [RS.tPrepOpsX, map_num_map, pOpsW_num, prepN, encNLU_append, encNLU_nofCirc, ← prepParts_eq]
  refine congrArg₂ (· ++ ·) rfl ?_
  rw [mixPart, lpMixC_eq, ecirc_map_map]
  rfl

end Trm

/--  **`PrepLeaf`'s value** at the numberings `νTP`, `νTM`. -/
theorem prepLeaf_val (n p : ℕ) :
    encNLU tgP ((RS.tPrepOpsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
        (Prm.d₀ n) ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) ((0 : Fin (Prm.J n + 1)), (1 : Fin 8))).map
          (EOp.num (νT n p))) =
      prepParts (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0)
          (νTP n p) tgP ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) ++
        mixPart (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n) (νT n p) :=
  tPrep_val _ _ _ _ _ _ _ _ _ _

theorem nuM_eq (n p : ℕ) :
    nuM (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (νT n p) = νTM n p := rfl

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
