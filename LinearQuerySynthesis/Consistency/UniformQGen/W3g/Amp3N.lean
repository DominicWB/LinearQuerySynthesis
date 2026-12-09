import LinearQuerySynthesis.Consistency.UniformQGen.W3g.NumCore

/-!
* **`amp3N`**: the same circuit on numbers: the written call `opsN`, the ancilla numbers `h0`, `h1`,
  the number `rkN` of tested wires, the positions `posN`, the target `tgtN`. Computable.
* **`amp3OpsP_num`**: for every injective numbering `ν` of `X ⊕ Sc dW`, the numbered three-call
  circuit is `amp3N` of the numbered call, `rk dW`, `ν ∘ rPosP dW eR`, `ν (rTgt dW)` and the two
  ancilla numbers.
* **`amp3C`**, `amp3C_val`, **`amp3C_cost_le`**: the counted generator: the counted input call, then
  every written entry charged `emit b + c₀ arith b`; at most `3 |ops| + 608 rk + 546` entries
  (`length_amp3N`: exactly `3 |ops| + 6` plus the two phase oracles).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Elem Elem.GenQ SLC NumL

/-! ### The circuit on numbers -/

/-- **The three-call circuit on numbers**: the call `opsN` followed by the Hadamards on the ancillas
`h0`, `h1`; the reflection (the phase oracle of the zero test of the `rkN` tested wires at the
positions `posN`, target `tgtN`); the adjoint call; the negated reflection; the call. -/
def amp3N {T : Type} (opsN : List (NOp T)) (rkN : ℕ) (posN : ℕ → ℕ) (tgtN h0 h1 : ℕ) :
    List (NOp T) :=
  (opsN ++ nofCirc [EG.H h0, EG.H h1]) ++
    nofCirc (phaseC posN rkN (ztG rkN rkN) (rkN + 2 * rkN) tgtN) ++
    nadjL (opsN ++ nofCirc [EG.H h0, EG.H h1]) ++
    nofCirc (phaseC posN rkN (ztG rkN rkN ++ [Gt.not (rkN + 2 * rkN)]) (rkN + (2 * rkN + 1)) tgtN) ++
    (opsN ++ nofCirc [EG.H h0, EG.H h1])

section Num

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (dW : Fin n ↪ X)
  (eR : RIn dW ≃ Fin (rk dW))

theorem map_num_amp3Call {T : Type} {K : ℕ} (ν : X ⊕ Sc dW → ℕ) (ops : List (EOp T K X)) :
    (amp3Call dW ops).map (EOp.num ν) =
      ops.map (EOp.num (ν ∘ Sum.inl)) ++
        nofCirc [EG.H (ν (.inr (.inl 0))), EG.H (ν (.inr (.inl 1)))] := by
  rw [amp3Call, List.map_append, map_num_map, map_num_ofCirc]
  rfl

/-- **The numbered three-call circuit is `amp3N` of the numbered call**, for every injective
numbering `ν` of its wires. -/
theorem amp3OpsP_num {T : Type} {K : ℕ} {ν : X ⊕ Sc dW → ℕ} (hν : Function.Injective ν)
    (ops : List (EOp T K X)) :
    (amp3OpsP dW eR ops).map (EOp.num ν) =
      amp3N (ops.map (EOp.num (ν ∘ Sum.inl))) (rk dW) (ν ∘ rPosP dW eR) (ν (rTgt dW))
        (ν (.inr (.inl 0))) (ν (.inr (.inl 1))) := by
  rw [amp3OpsP, amp3N, List.map_append, List.map_append, List.map_append, List.map_append,
    map_num_amp3Call, map_num_ofCirc, map_num_adj, map_num_amp3Call, map_num_ofCirc,
    refl0P, refl1P, phaseC_map hν, phaseC_map hν]

end Num

/-! ### Its length -/

theorem length_amp3N {T : Type} (opsN : List (NOp T)) (rkN : ℕ) (posN : ℕ → ℕ) (tgtN h0 h1 : ℕ) :
    (amp3N opsN rkN posN tgtN h0 h1).length =
      3 * opsN.length + 6 + (phaseC posN rkN (ztG rkN rkN) (rkN + 2 * rkN) tgtN).length +
        (phaseC posN rkN (ztG rkN rkN ++ [Gt.not (rkN + 2 * rkN)]) (rkN + (2 * rkN + 1))
          tgtN).length := by
  simp only [amp3N, List.length_append, length_nadjL, length_nofCirc, List.length_cons,
    List.length_nil]
  omega

theorem length_amp3N_le {T : Type} (opsN : List (NOp T)) (rkN : ℕ) (posN : ℕ → ℕ)
    (tgtN h0 h1 : ℕ) :
    (amp3N opsN rkN posN tgtN h0 h1).length ≤ 3 * opsN.length + 608 * rkN + 546 := by
  have h1 := length_phaseC_le' posN rkN (ztG rkN rkN) (rkN + 2 * rkN) tgtN
  have h2 := length_phaseC_le' posN rkN (ztG rkN rkN ++ [Gt.not (rkN + 2 * rkN)])
    (rkN + (2 * rkN + 1)) tgtN
  rw [length_ztG] at h1
  rw [List.length_append, length_ztG, List.length_singleton] at h2
  rw [length_amp3N]
  omega

/-! ### The counted generator -/

/-- **The counted three-call circuit**: the counted call `opsC`, then the written circuit `amp3N`,
`emit b + c₀ arith b` per entry (`c₀`: the arithmetic of one position `posN`, a comparison with
`rkN`, a subtraction and the offsets of the numbering). -/
def amp3C {T : Type} (cm : CostIface) (b c₀ : ℕ) (opsC : Exec.Cnt (List (NOp T))) (rkN : ℕ)
    (posN : ℕ → ℕ) (tgtN h0 h1 : ℕ) : Exec.Cnt (List (NOp T)) :=
  emitAfter cm b c₀ opsC fun ops => amp3N ops rkN posN tgtN h0 h1

theorem amp3C_val {T : Type} (cm : CostIface) (b c₀ : ℕ) (opsC : Exec.Cnt (List (NOp T)))
    (rkN : ℕ) (posN : ℕ → ℕ) (tgtN h0 h1 : ℕ) :
    (amp3C cm b c₀ opsC rkN posN tgtN h0 h1).val = amp3N opsC.val rkN posN tgtN h0 h1 := rfl

/-- **The value of the counted generator is the numbered three-call circuit**, when the counted
input is the numbered call. -/
theorem amp3C_val_num {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (dW : Fin n ↪ X)
    (eR : RIn dW ≃ Fin (rk dW)) {T : Type} {K : ℕ} {ν : X ⊕ Sc dW → ℕ}
    (hν : Function.Injective ν) (ops : List (EOp T K X)) (cm : CostIface) (b c₀ : ℕ)
    (opsC : Exec.Cnt (List (NOp T))) (hops : opsC.val = ops.map (EOp.num (ν ∘ Sum.inl))) :
    (amp3C cm b c₀ opsC (rk dW) (ν ∘ rPosP dW eR) (ν (rTgt dW)) (ν (.inr (.inl 0)))
        (ν (.inr (.inl 1)))).val = (amp3OpsP dW eR ops).map (EOp.num ν) := by
  rw [amp3C_val, hops, amp3OpsP_num dW eR hν]

/-- **The cost**: the counted call, and at most `3 |ops| + 608 rkN + 546` written entries. -/
theorem amp3C_cost_le {T : Type} (cm : CostIface) (b c₀ : ℕ) (opsC : Exec.Cnt (List (NOp T)))
    (rkN : ℕ) (posN : ℕ → ℕ) (tgtN h0 h1 : ℕ) :
    (amp3C cm b c₀ opsC rkN posN tgtN h0 h1).cost ≤
      opsC.cost + (3 * opsC.val.length + 608 * rkN + 546) * (cm.emit b + c₀ * cm.arith b) :=
  emitAfter_cost_le cm b c₀ opsC _ (length_amp3N_le _ _ _ _ _ _)

end GenA2

end RS

end Refined

end LinearQuerySynthesis

