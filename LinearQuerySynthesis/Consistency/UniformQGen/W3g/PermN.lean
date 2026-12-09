import LinearQuerySynthesis.Consistency.UniformQGen.W3g.NumCore
import LinearQuerySynthesis.Refined.StgW5

/-!
`RS.permX … ιS t₁ t₂` (Refined/StgW5.lean:174) is the row permutation of a stage: a lookup of tag
`t₁` into the label and record words, the linear label exchange `LX.lpDecC pp D (pxDc ιS)` on the
row sub-register and its pool, a lookup of tag `t₂`, placed on the stage wires by `ιRX`. The pool
wires of the label exchange are the abstract shared pool `WP`; its numbered image is the exchange on
its own ancillas `LX.LPDecA pp` (a concrete type), numbered.

* `lwordPos_map`, **`lwordPermRC_map`**: naturality of the permutation circuit of two let-programs
  under an injective relabelling (from `GenQX.permRC_map`).
* **`lpDecRC_pool`**, **`lpDecC_pool`**: the label exchange with pool wires `pa` is the exchange on
  its own ancillas, relabelled by `Sum.map id pa`.
* **`permN`**: the row permutation on numbers (two lookups into the numbers `tgtN`, the label
  exchange numbered by `gN`). Computable.
* **`permX_num`**: for every numbering `ν` of the stage wires, the numbered row permutation is
  `permN` of the numbers of its lookup targets and of the label-exchange wires.
* **`permC`**, `permC_val`, **`permC_cost_le`**: the counted generator; at most `ldecB pp + 2`
  entries, each charged `emit b + c₀ arith b`.
-/

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Elem Elem.GenQ SLC NumL PrepX PrepG PrepGW Bin

/-! ### Naturality of the permutation circuit of two let-programs -/

section Nat

variable {W W' : Type*}

theorem lwordPos_map (F : W → W') (Wd K : ℕ) {n G : ℕ}
    (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → W) (dflt : W) (s : ℕ) :
    F (LX.lwordPos Wd K f dflt s) = LX.lwordPos Wd K (F ∘ f) (F dflt) s := by
  unfold LX.lwordPos
  split_ifs <;> rfl

theorem comp_lwordPos (F : W → W') (Wd K : ℕ) {n G : ℕ} (inW : Fin (n * K) → W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W) :
    F ∘ LX.lwordPos Wd K (Sum.elim inW (Sum.elim pad work)) dflt =
      LX.lwordPos Wd K (Sum.elim (F ∘ inW) (Sum.elim (F ∘ pad) (F ∘ work))) (F dflt) := by
  funext s
  rw [Function.comp_apply, lwordPos_map F]
  congr 1
  funext x
  rcases x with a | b | c <;> rfl

variable [DecidableEq W] [Fintype W] [DecidableEq W'] [Fintype W']

omit [DecidableEq W] [Fintype W] [DecidableEq W'] [Fintype W'] in
/-- **Naturality of the permutation circuit of two let-programs** under an injective relabelling. -/
theorem lwordPermRC_map {F : W → W'} (hF : Function.Injective F) (Wd K : ℕ) {n G : ℕ}
    (inW outW : Fin (n * K) ↪ W) (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W)
    (xsF xsI : List LX.LE) (oF oI : Fin (n * K) → ℕ × ℕ) :
    (LX.lwordPermRC Wd K inW outW pad work dflt xsF xsI oF oI).map (RG.map F) =
      LX.lwordPermRC Wd K (inW.trans ⟨F, hF⟩) (outW.trans ⟨F, hF⟩) (F ∘ pad) (F ∘ work) (F dflt)
        xsF xsI oF oI := by
  unfold LX.lwordPermRC
  rw [GenQX.permRC_map F hF, comp_lwordPos, comp_lwordPos]
  rfl

end Nat

/-! ### The label exchange is the exchange on its own ancillas, relabelled -/

section Pool

variable (pp : PPar) {P : Type*} [Fintype P] [DecidableEq P] (D : ℕ)

omit [Fintype P] [DecidableEq P] in
theorem sumMap_injective (pa : LX.LPDecA pp ↪ P) :
    Function.Injective (Sum.map id pa : PW (Fin pp.K₁) pp ⊕ LX.LPDecA pp → PW (Fin pp.K₁) pp ⊕ P) :=
  Sum.map_injective.2 ⟨Function.injective_id, pa.injective⟩

omit [Fintype P] [DecidableEq P] in
/-- **The label exchange with pool wires `pa` is the exchange on its own ancillas, relabelled.** -/
theorem lpDecRC_pool (pa : LX.LPDecA pp ↪ P) :
    (LX.lpDecRC pp D (Function.Embedding.refl (LX.LPDecA pp))).map (RG.map (Sum.map id pa)) =
      LX.lpDecRC pp D pa := by
  unfold LX.lpDecRC
  rw [lwordPermRC_map (sumMap_injective pp pa)]
  congr 1
  · ext q
    simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, LX.lpDecIn, pDecIn]
    unfold pDecInF
    split_ifs <;> rfl

omit [Fintype P] in
theorem lpDecC_pool (pa : LX.LPDecA pp ↪ P) :
    ECirc.map (Sum.map id pa) (LX.lpDecC pp D (Function.Embedding.refl (LX.LPDecA pp))) =
      LX.lpDecC pp D pa := by
  unfold LX.lpDecC
  rw [RCirc.lower_map (sumMap_injective pp pa), lpDecRC_pool]

end Pool

/-! ### The row permutation on numbers -/

/-- **The row permutation on numbers**: the lookup of tag `t₁` into the wires numbered `tgtN`, the
linear label exchange of `D` labels on its own ancillas numbered by `gN`, the lookup of tag `t₂`. -/
def permN {T : Type} (t₁ t₂ : T) (tgtN : List ℕ) (pp : PPar) (D : ℕ)
    (gN : PW (Fin pp.K₁) pp ⊕ LX.LPDecA pp → ℕ) : List (NOp T) :=
  .look t₁ tgtN ::
    (nofCirc (ECirc.map gN (LX.lpDecC pp D (Function.Embedding.refl (LX.LPDecA pp)))) ++
      [.look t₂ tgtN])

section Stage

variable (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP)

omit [Fintype κ] [DecidableEq κ] in
/-- **The numbered row permutation is `permN`** of the numbers of the lookup targets and of the
label-exchange wires (its ancillas through the pool embedding), for every numbering `ν`. -/
theorem permX_num {T : Type} (t₁ t₂ : T) (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) :
    (permX K₁ q Kh r β L nR mb s κ Wch WP ιS t₁ t₂).map (EOp.num ν) =
      permN t₁ t₂
        (List.ofFn fun i => ν (ιRX K₁ q Kh r β L nR mb Wch WP
          (Sum.inl (pTgtL (Fin K₁) (ppW K₁ q Kh r β) i))))
        (ppW K₁ q Kh r β) (Enum.card (TgR L s κ))
        (fun w => ν (ιRX K₁ q Kh r β L nR mb Wch WP (Sum.inl (Sum.map id (pxDc ιS) w)))) := by
  rw [permX, map_num_map, permOpsX, List.map_append, List.map_append, map_num_ofCirc,
    ← lpDecC_pool, GenQX.emap_map, GenQX.emap_map]
  rfl

end Stage

/-! ### Its length and the counted generator -/

theorem length_permN_le {T : Type} (t₁ t₂ : T) (tgtN : List ℕ) (pp : PPar) (D : ℕ)
    (gN : PW (Fin pp.K₁) pp ⊕ LX.LPDecA pp → ℕ) :
    (permN t₁ t₂ tgtN pp D gN).length ≤ LX.ldecB pp + 2 := by
  have h := LX.length_lpDecC_le pp D (Function.Embedding.refl (LX.LPDecA pp))
  simp only [permN, List.length_cons, List.length_append, length_nofCirc, ECirc.length_map,
    List.length_nil]
  omega

/-- **The counted row permutation**: the written list, `emit b + c₀ arith b` per entry (`c₀`: the
arithmetic of one position of the compiled let-programs, as in `Elem.GenQ.phaseN`). -/
def permC {T : Type} (cm : CostIface) (b c₀ : ℕ) (t₁ t₂ : T) (tgtN : List ℕ) (pp : PPar) (D : ℕ)
    (gN : PW (Fin pp.K₁) pp ⊕ LX.LPDecA pp → ℕ) : Exec.Cnt (List (NOp T)) :=
  emitA cm b c₀ (permN t₁ t₂ tgtN pp D gN)

theorem permC_val {T : Type} (cm : CostIface) (b c₀ : ℕ) (t₁ t₂ : T) (tgtN : List ℕ)
    (pp : PPar) (D : ℕ) (gN : PW (Fin pp.K₁) pp ⊕ LX.LPDecA pp → ℕ) :
    (permC cm b c₀ t₁ t₂ tgtN pp D gN).val = permN t₁ t₂ tgtN pp D gN := rfl

/-- **The value of the counted row permutation is the numbered `permX`.** -/
theorem permC_val_num (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Enum κ]
    (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
    (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP) {T : Type} (t₁ t₂ : T)
    (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) (cm : CostIface) (b c₀ : ℕ) :
    (permC cm b c₀ t₁ t₂
        (List.ofFn fun i => ν (ιRX K₁ q Kh r β L nR mb Wch WP
          (Sum.inl (pTgtL (Fin K₁) (ppW K₁ q Kh r β) i))))
        (ppW K₁ q Kh r β) (Enum.card (TgR L s κ))
        (fun w => ν (ιRX K₁ q Kh r β L nR mb Wch WP (Sum.inl (Sum.map id (pxDc ιS) w))))).val =
      (permX K₁ q Kh r β L nR mb s κ Wch WP ιS t₁ t₂).map (EOp.num ν) :=
  (permX_num K₁ q Kh r β L nR mb s κ Wch WP ιS t₁ t₂ ν).symm

/-- **The cost of the counted row permutation**: at most `ldecB pp + 2` written entries. -/
theorem permC_cost_le {T : Type} (cm : CostIface) (b c₀ : ℕ) (t₁ t₂ : T) (tgtN : List ℕ)
    (pp : PPar) (D : ℕ) (gN : PW (Fin pp.K₁) pp ⊕ LX.LPDecA pp → ℕ) :
    (permC cm b c₀ t₁ t₂ tgtN pp D gN).cost ≤ (LX.ldecB pp + 2) * (cm.emit b + c₀ * cm.arith b) := by
  rw [permC, emitA_cost]
  exact Nat.mul_le_mul_right _ (length_permN_le t₁ t₂ tgtN pp D gN)

end GenA2

end RS

end Refined

end LinearQuerySynthesis

