import LinearQuerySynthesis.Consistency.GenA2KillC5X
import LinearQuerySynthesis.Consistency.UniformQGen.W3g.NumCore
import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.NatLX

/-!
# Naturality of the word constructors and of the gadget round

Relabelling the wires of a constructor of `Refined/Lin*.lean` along an embedding `F` is the same
constructor on the relabelled wires:

* imported from `TerminalPrep/W3f/NatLX.lean`: `lwordPos_comp`, `lwordPermRC_map`, `lowerPerm_map`,
  `lwordBenRC_map`, `lwordActC_map`, `lwordPhaseC_map`, and `adj_map`;
* proved here: `lappEmb1_trans`, `lappEmb_trans`, **`lportC_map`**, **`lbinSwapC_map`** (and **`port0_map`**, **`swp0_map`** below);
* in `TerminalPrep/W3f/GadNat.lean:82,101`: the gadget-round naturality lemmas **`roundW_map`** and **`roundW_gψ`**.

The canonical port test and binary exchange (`port0`, `swp0`) are the constructors on the wires
`(Fin n ⊕ Fin K) ⊕ pool`; **`port0_map`**, **`swp0_map`**: every port test (exchange) is the
canonical one relabelled. Everything here is a `theorem` or a computable `def`.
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






theorem lappEmb1_trans {n K : ℕ} (ιz : Fin n ↪ W) (ιb : Fin K ↪ W) (hzb : ∀ i j, ιz i ≠ ιb j)
    (F : W ↪ W') (h' : ∀ i j, (ιz.trans F) i ≠ (ιb.trans F) j) :
    (LX.lappEmb1 ιz ιb hzb).trans F = LX.lappEmb1 (ιz.trans F) (ιb.trans F) h' := by
  ext d
  simp only [Function.Embedding.trans_apply, LX.lappEmb1, Function.Embedding.coeFn_mk, appF]
  split_ifs <;> rfl

theorem lappEmb_trans {K : ℕ} (ιa ιc : Fin K ↪ W) (hac : ∀ i j, ιa i ≠ ιc j)
    (F : W ↪ W') (h' : ∀ i j, (ιa.trans F) i ≠ (ιc.trans F) j) :
    (LX.lappEmb ιa ιc hac).trans F = LX.lappEmb (ιa.trans F) (ιc.trans F) h' := by
  ext d
  simp only [Function.Embedding.trans_apply, LX.lappEmb, Function.Embedding.coeFn_mk, appF]
  split_ifs <;> rfl

variable [DecidableEq W] [DecidableEq W']




/-- **Naturality of the linear port test.** -/
theorem lportC_map (F : W ↪ W') {n K : ℕ} (D : ℕ) (ιz : Fin n ↪ W) (ιb : Fin K ↪ W)
    (hzb : ∀ i j, ιz i ≠ ιb j) (pa : LX.LPtA n K ↪ W) (neg : Bool) :
    ECirc.map F (LX.lportC D ιz ιb hzb pa neg) =
      LX.lportC D (ιz.trans F) (ιb.trans F) (fun i j h => hzb i j (F.injective h))
        (pa.trans F) neg := by
  unfold LX.lportC
  rw [lwordPhaseC_map, lappEmb1_trans ιz ιb hzb F (fun i j h => hzb i j (F.injective h))]
  rfl

/-- **Naturality of the linear binary exchange.** -/
theorem lbinSwapC_map (F : W ↪ W') {K : ℕ} (D : ℕ) (ιa ιc : Fin K ↪ W)
    (hac : ∀ i j, ιa i ≠ ιc j) (pa : LX.LBsA K ↪ W) :
    ECirc.map F (LX.lbinSwapC D ιa ιc hac pa) =
      LX.lbinSwapC D (ιa.trans F) (ιc.trans F) (fun i j h => hac i j (F.injective h))
        (pa.trans F) := by
  unfold LX.lbinSwapC
  rw [lowerPerm_map, lappEmb_trans ιa ιc hac F (fun i j h => hac i j (F.injective h))]
  rfl

end Gen

/-! ### The canonical port test and binary exchange -/

section Canon

/-- The wires of a port test: the tested wires, the index wires, the pool. -/
abbrev PortW (n K : ℕ) := (Fin n ⊕ Fin K) ⊕ LX.LPtA n K

/-- **The canonical port test**, on its own wires (computable). -/
def port0 (D n K : ℕ) (neg : Bool) : ECirc (PortW n K) :=
  LX.lportC D ⟨fun i => .inl (.inl i), fun a b h => by simpa using h⟩
    ⟨fun j => .inl (.inr j), fun a b h => by simpa using h⟩ (fun _ _ h => by cases h)
    ⟨Sum.inr, Sum.inr_injective⟩ neg

/-- The wires of a port test among the wires `W`. -/
def portG {W : Type*} {n K : ℕ} (ιz : Fin n ↪ W) (ιb : Fin K ↪ W) (pa : LX.LPtA n K ↪ W) :
    PortW n K → W :=
  Sum.elim (Sum.elim ιz ιb) pa

theorem portG_inj {W : Type*} {n K : ℕ} (ιz : Fin n ↪ W) (ιb : Fin K ↪ W) (pa : LX.LPtA n K ↪ W)
    (hzb : ∀ i j, ιz i ≠ ιb j) (hzp : ∀ i a, ιz i ≠ pa a) (hbp : ∀ j a, ιb j ≠ pa a) :
    Function.Injective (portG ιz ιb pa) := by
  rintro ((x | x) | x) ((y | y) | y) h <;>
    simp only [portG, Sum.elim_inl, Sum.elim_inr] at h
  · rw [ιz.injective h]
  · exact absurd h (hzb x y)
  · exact absurd h (hzp x y)
  · exact absurd h.symm (hzb y x)
  · rw [ιb.injective h]
  · exact absurd h (hbp x y)
  · exact absurd h.symm (hzp y x)
  · exact absurd h.symm (hbp y x)
  · rw [pa.injective h]

/-- **Every port test is the canonical one, relabelled.** -/
theorem port0_map {W : Type*} [DecidableEq W] {n K : ℕ} (D : ℕ) (ιz : Fin n ↪ W)
    (ιb : Fin K ↪ W) (hzb : ∀ i j, ιz i ≠ ιb j) (pa : LX.LPtA n K ↪ W)
    (hzp : ∀ i a, ιz i ≠ pa a) (hbp : ∀ j a, ιb j ≠ pa a) (neg : Bool) :
    ECirc.map (portG ιz ιb pa) (port0 D n K neg) = LX.lportC D ιz ιb hzb pa neg := by
  exact lportC_map ⟨portG ιz ιb pa, portG_inj ιz ιb pa hzb hzp hbp⟩ D _ _ _ _ neg

/-- The wires of a binary exchange: the two blocks, the pool. -/
abbrev SwpW (K : ℕ) := (Fin K ⊕ Fin K) ⊕ LX.LBsA K

/-- **The canonical binary exchange**, on its own wires (computable). -/
def swp0 (D K : ℕ) : ECirc (SwpW K) :=
  LX.lbinSwapC D ⟨fun i => .inl (.inl i), fun a b h => by simpa using h⟩
    ⟨fun j => .inl (.inr j), fun a b h => by simpa using h⟩ (fun _ _ h => by cases h)
    ⟨Sum.inr, Sum.inr_injective⟩

/-- The wires of a binary exchange among the wires `W`. -/
def swpG {W : Type*} {K : ℕ} (ιa ιc : Fin K ↪ W) (pa : LX.LBsA K ↪ W) : SwpW K → W :=
  Sum.elim (Sum.elim ιa ιc) pa

theorem swpG_inj {W : Type*} {K : ℕ} (ιa ιc : Fin K ↪ W) (pa : LX.LBsA K ↪ W)
    (hac : ∀ i j, ιa i ≠ ιc j) (hap : ∀ i a, ιa i ≠ pa a) (hcp : ∀ j a, ιc j ≠ pa a) :
    Function.Injective (swpG ιa ιc pa) := by
  rintro ((x | x) | x) ((y | y) | y) h <;>
    simp only [swpG, Sum.elim_inl, Sum.elim_inr] at h
  · rw [ιa.injective h]
  · exact absurd h (hac x y)
  · exact absurd h (hap x y)
  · exact absurd h.symm (hac y x)
  · rw [ιc.injective h]
  · exact absurd h (hcp x y)
  · exact absurd h.symm (hap y x)
  · exact absurd h.symm (hcp y x)
  · rw [pa.injective h]

/-- **Every binary exchange is the canonical one, relabelled.** -/
theorem swp0_map {W : Type*} [DecidableEq W] {K : ℕ} (D : ℕ) (ιa ιc : Fin K ↪ W)
    (hac : ∀ i j, ιa i ≠ ιc j) (pa : LX.LBsA K ↪ W) (hap : ∀ i a, ιa i ≠ pa a)
    (hcp : ∀ j a, ιc j ≠ pa a) :
    ECirc.map (swpG ιa ιc pa) (swp0 D K) = LX.lbinSwapC D ιa ιc hac pa := by
  exact lbinSwapC_map ⟨swpG ιa ιc pa, swpG_inj ιa ιc pa hac hap hcp⟩ D _ _ _ _

end Canon

end NatW

end GenA2

end RS

end Refined

end LinearQuerySynthesis

