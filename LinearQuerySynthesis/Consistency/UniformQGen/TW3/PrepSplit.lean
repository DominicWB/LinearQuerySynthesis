import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafDecV

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
**`prep_split`**: the encoded numbered gate list of `CopyW.pOpsW0 … (refl _) [] t₁ t₂` is the
concatenation of the encoded numbered parts: the Hadamards on the offset, the first lookup, the
subtraction exchange, the adjoint of the interval unitary (`udC0`, nine parts, **`udC0_split`**), the
phase gate and the second lookup.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

theorem tw3_encC_append (a b : List (EG ℕ)) : encC (a ++ b) = encC a ++ encC b := by
  simp [encC, List.flatMap_append]

theorem emap_append {W : Type*} (ν : W → ℕ) (a b : ECirc W) :
    ECirc.map ν (a ++ b) = ECirc.map ν a ++ ECirc.map ν b := by
  simp [ECirc.map]

section Split

variable (K₁ q Kh r β : ℕ) (WT : Type) [Fintype WT] [DecidableEq WT]
  (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ)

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
    tw3_encNLU_append, encNLU_nofCirc, ecirc_map_map]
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
  simp only [CopyW.udC0, emap_append, tw3_encC_append, List.append_assoc]

end Split

end GenA2

end RS

end Refined

end LinearQuerySynthesis
