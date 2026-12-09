import LinearQuerySynthesis.Consistency.GenA2KillC5X
import LinearQuerySynthesis.Consistency.TerminalPrep.W3g.NumCore
/-!
# Naturality of the word constructors and of the gadget round

Relabelling the wires of a constructor of `Refined/Lin*.lean` along an embedding `F` is the same
constructor on the relabelled wires:

* `lwordPos_comp`, `lwordPermRC_map`, `lowerPerm_map`, `lwordBenRC_map`, `lwordActC_map`,
  `lwordPhaseC_map`;
* `adj_map` (proved here: the adjoint commutes with relabelling, any map);
* in `UniformQGen/W3f/NatLX.lean`: `lappEmb1_trans`, `lappEmb_trans`, **`lportC_map`**, **`lbinSwapC_map`**,
  and the canonical port test / binary exchange naturality **`port0_map`**, **`swp0_map`**;
* in `TerminalPrep/W3f/GadNat.lean:82,101`: the gadget-round naturality lemmas **`roundW_map`** and
  **`roundW_gψ`** (`hW`, `selHead`, `tailW`, `flipC`, `refl0W`, `refl1W`, `vW`).

Everything here is a `theorem` or a computable `def`.
-/

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace NatW

open Elem Elem.GenQ

section Gen

variable {W W' : Type*}

theorem comp_elim3 {A B C : Type*} (F : W → W') (a : A → W) (b : B → W) (c : C → W) :
    F ∘ Sum.elim a (Sum.elim b c) = Sum.elim (F ∘ a) (Sum.elim (F ∘ b) (F ∘ c)) := by
  funext x
  rcases x with x | x | x <;> rfl

theorem lwordPos_comp (F : W → W') (Wd K : ℕ) {n G : ℕ}
    (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → W) (dflt : W) :
    F ∘ LX.lwordPos Wd K f dflt = LX.lwordPos Wd K (F ∘ f) (F dflt) := by
  funext s
  simp only [Function.comp_apply, LX.lwordPos]
  split_ifs <;> rfl

theorem lwordPermRC_map (F : W ↪ W') (Wd K : ℕ) {n G : ℕ} (inW outW : Fin (n * K) ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W) (xsF xsI : List LX.LE)
    (oF oI : Fin (n * K) → ℕ × ℕ) :
    (LX.lwordPermRC Wd K inW outW pad work dflt xsF xsI oF oI).map (RG.map F) =
      LX.lwordPermRC Wd K (inW.trans F) (outW.trans F) (F ∘ pad) (F ∘ work) (F dflt) xsF xsI
        oF oI := by
  unfold LX.lwordPermRC
  rw [GenQX.permRC_map (⇑F) F.injective, lwordPos_comp, lwordPos_comp, comp_elim3, comp_elim3]
  rfl

theorem lwordBenRC_map (F : W ↪ W') (Wd K : ℕ) {n m G : ℕ} (inW : Fin (n * K) ↪ W)
    (outW : Fin m ↪ W) (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W)
    (xs : List LX.LE) (o : Fin m → ℕ × ℕ) :
    (LX.lwordBenRC Wd K inW outW pad work dflt xs o).map (RG.map F) =
      LX.lwordBenRC Wd K (inW.trans F) (outW.trans F) (F ∘ pad) (F ∘ work) (F dflt) xs o := by
  unfold LX.lwordBenRC
  rw [bennett_map, lwordPos_comp, comp_elim3, List.map_ofFn]
  rfl

theorem adj_map (f : W → W') (c : ECirc W) :
    ECirc.map f (ECirc.adj c) = ECirc.adj (ECirc.map f c) := by
  simp only [ECirc.adj, ECirc.map, List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun g _ => by cases g <;> rfl


variable [DecidableEq W] [DecidableEq W']

theorem lowerPerm_map (F : W ↪ W') (Wd K : ℕ) {n G : ℕ} (inW outW : Fin (n * K) ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W) (xsF xsI : List LX.LE)
    (oF oI : Fin (n * K) → ℕ × ℕ) :
    ECirc.map F (RCirc.lower (LX.lwordPermRC Wd K inW outW pad work dflt xsF xsI oF oI)) =
      RCirc.lower (LX.lwordPermRC Wd K (inW.trans F) (outW.trans F) (F ∘ pad) (F ∘ work)
        (F dflt) xsF xsI oF oI) := by
  rw [RCirc.lower_map F.injective, lwordPermRC_map]

theorem lwordActC_map (F : W ↪ W') (Wd K : ℕ) {n m G : ℕ} (inW : Fin (n * K) ↪ W)
    (outW : Fin m ↪ W) (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W)
    (xs : List LX.LE) (o : Fin m → ℕ × ℕ) (c : ECirc W) :
    ECirc.map F (LX.lwordActC Wd K inW outW pad work dflt xs o c) =
      LX.lwordActC Wd K (inW.trans F) (outW.trans F) (F ∘ pad) (F ∘ work) (F dflt) xs o
        (ECirc.map F c) := by
  unfold LX.lwordActC
  rw [map_append, map_append, RCirc.lower_map F.injective, lwordBenRC_map]

theorem lwordPhaseC_map (F : W ↪ W') (Wd K : ℕ) {n G : ℕ} (inW : Fin (n * K) ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt a : W) (xs : List LX.LE)
    (o : ℕ × ℕ) :
    ECirc.map F (LX.lwordPhaseC Wd K inW pad work dflt a xs o) =
      LX.lwordPhaseC Wd K (inW.trans F) (F ∘ pad) (F ∘ work) (F dflt) (F a) xs o := by
  unfold LX.lwordPhaseC
  rw [phaseC_map F.injective, lwordPos_comp, comp_elim3]
  rfl


end Gen


section Canon


end Canon

end NatW

end GenA2

end RS

end Refined

end LinearQuerySynthesis

