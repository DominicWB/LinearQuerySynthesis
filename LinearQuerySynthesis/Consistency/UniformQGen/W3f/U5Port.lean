import LinearQuerySynthesis.Consistency.UniformQGen.W3f.Copies
import LinearQuerySynthesis.Consistency.GenA2ExDefs

/-!
# Numbered, counted generators of the port tests, the amplification round, the exchange with the child and the child call

* `cN`: a `def` Lean compiles, the component on wire numbers. A component built from a
  wire-polymorphic constructor is the canonical constructor (`NatW.port0`, `NatW.swp0`: the
  constructor on its own wires) relabelled by the numbers of its wires, `νw`; an operation list is
  written as entries `NOp T` (`NumL.nofCirc`, `NumL.nadjL`).
* `c_num`: the numbered component is `cN` of the numbers of its wires, for **every** numbering
  `ν` (no injectivity needed; the schema's `hν` is not used).
* `cC cm b`, `cC_val`, `cC_cost_le`: the counted program writing `cN`; each written entry charged
  `cm.emit b + c0Lin · cm.arith b`, plus the counted cost of the inputs (`emitA`, `emitAfter`).

The per-entry constant `c0Lin` bounds the arithmetic per emitted entry (computing the wire
position and number of a canonical constructor gate); no proof depends on its concrete value.
-/

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Elem Elem.GenQ NatW NumL

/-- Auxiliary specification `c0Lin`. -/
def c0Lin : ℕ := 16

/-! ### The port tests -/

section Port

/-- **The numbered output-port test** on `n` tested wires, the numbers `νw` of its wires. -/
def rOutXN (n : ℕ) (νw : PortW n 0 → ℕ) : ECirc ℕ := ECirc.map νw (port0 1 n 0 false)

/-- **The numbered input-port test** on `n` tested wires and `K` index wires, `D` labels. -/
def rInXN (D n K : ℕ) (νw : PortW n K → ℕ) : ECirc ℕ := ECirc.map νw (port0 D n K true)

theorem length_rOutXN_le (n : ℕ) (νw : PortW n 0 → ℕ) : (rOutXN n νw).length ≤ LX.lportB n 0 := by
  rw [rOutXN, ECirc.length_map]
  exact LX.length_lportC_le _ _ _ _ _ _

theorem length_rInXN_le (D n K : ℕ) (νw : PortW n K → ℕ) :
    (rInXN D n K νw).length ≤ LX.lportB n K := by
  rw [rInXN, ECirc.length_map]
  exact LX.length_lportC_le _ _ _ _ _ _

/-- The size of a port test is a parameter: any equal size gives the same list (for a computed
size, e.g. `Explicit.subList`). -/
theorem rOutXN_cast {n n' : ℕ} (h : n = n') (νw : PortW n 0 → ℕ) :
    rOutXN n νw = rOutXN n' (νw ∘ cast (congrArg (fun m => PortW m 0) h.symm)) := by
  subst h
  rfl

theorem rInXN_cast (D : ℕ) {n n' K : ℕ} (h : n = n') (νw : PortW n K → ℕ) :
    rInXN D n K νw = rInXN D n' K (νw ∘ cast (congrArg (fun m => PortW m K) h.symm)) := by
  subst h
  rfl

/-- The counted output-port test. -/
def rOutXC (cm : CostIface) (b n : ℕ) (νw : PortW n 0 → ℕ) : Exec.Cnt (ECirc ℕ) :=
  emitA cm b c0Lin (rOutXN n νw)

/-- The counted input-port test. -/
def rInXC (cm : CostIface) (b D n K : ℕ) (νw : PortW n K → ℕ) : Exec.Cnt (ECirc ℕ) :=
  emitA cm b c0Lin (rInXN D n K νw)

theorem rOutXC_val (cm : CostIface) (b n : ℕ) (νw : PortW n 0 → ℕ) :
    (rOutXC cm b n νw).val = rOutXN n νw := rfl

theorem rInXC_val (cm : CostIface) (b D n K : ℕ) (νw : PortW n K → ℕ) :
    (rInXC cm b D n K νw).val = rInXN D n K νw := rfl

theorem rOutXC_cost_le (cm : CostIface) (b n : ℕ) (νw : PortW n 0 → ℕ) :
    (rOutXC cm b n νw).cost ≤ LX.lportB n 0 * (cm.emit b + c0Lin * cm.arith b) := by
  rw [rOutXC, emitA_cost]
  exact Nat.mul_le_mul_right _ (length_rOutXN_le n νw)

theorem rInXC_cost_le (cm : CostIface) (b D n K : ℕ) (νw : PortW n K → ℕ) :
    (rInXC cm b D n K νw).cost ≤ LX.lportB n K * (cm.emit b + c0Lin * cm.arith b) := by
  rw [rInXC, emitA_cost]
  exact Nat.mul_le_mul_right _ (length_rInXN_le D n K νw)

variable (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP)

/-- The wires of the output-port test among the encoder wires and the pool. -/
noncomputable def gOut : PortW (nOutX K₁ q Kh r β L nR mb) 0 → EWX K₁ q Kh r β L nR mb ⊕ WP :=
  portG (Explicit.ιTestX K₁ q Kh r β L nR mb WP (frOutX K₁ q Kh r β L nR mb)) ιNone
    (ptEmbX (pxTo ιS))

/-- The wires of the input-port test among the encoder wires and the pool. -/
noncomputable def gIn : PortW (nInX K₁ q Kh r β L nR mb) K₁ → EWX K₁ q Kh r β L nR mb ⊕ WP :=
  portG (Explicit.ιTestX K₁ q Kh r β L nR mb WP (frInX K₁ q Kh r β L nR mb))
    (ιIdxX K₁ q Kh r β L nR mb WP) (ptEmbX (pxTi ιS))

/-- The size of the output-port test, computed: the tested wires listed in the order of the
enumeration (`Explicit.subList`); with `rOutXN_cast` the generator runs at this size. -/
theorem nOutX_eq_subList :
    nOutX K₁ q Kh r β L nR mb = (Explicit.subList
      (fun w : EWX K₁ q Kh r β L nR mb => frOutX K₁ q Kh r β L nR mb w = false)).length := by
  convert Explicit.card_subList
    (fun w : EWX K₁ q Kh r β L nR mb => frOutX K₁ q Kh r β L nR mb w = false)

/-- The size of the input-port test, computed. -/
theorem nInX_eq_subList :
    nInX K₁ q Kh r β L nR mb = (Explicit.subList
      (fun w : EWX K₁ q Kh r β L nR mb => frInX K₁ q Kh r β L nR mb w = false)).length := by
  convert Explicit.card_subList
    (fun w : EWX K₁ q Kh r β L nR mb => frInX K₁ q Kh r β L nR mb w = false)

/-- **`rOutX`, numbered**: for every numbering `ν` of the stage wires, the numbered output-port
reflection is the canonical port test on the numbers of its wires. -/
theorem rOutX_num (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) :
    ECirc.map ν (Explicit.rOutX K₁ q Kh r β L nR mb Wch WP ιS) =
      rOutXN (nOutX K₁ q Kh r β L nR mb)
        (ν ∘ ιEnc0 K₁ q Kh r β L nR mb Wch WP ∘ gOut K₁ q Kh r β L nR mb WP ιS) := by
  unfold Explicit.rOutX Explicit.rOutCX
  rw [GenQX.emap_map, ← port0_map 1 _ _ (Explicit.ιTestX_ne_none _) _
    (fun _ _ h => by cases h) (fun j => Fin.elim0 j) false, GenQX.emap_map]
  rfl

/-- **`rInX`, numbered**, for every numbering `ν`. -/
theorem rInX_num (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) :
    ECirc.map ν (Explicit.rInX K₁ q Kh r β L nR mb s κ Wch WP ιS) =
      rInXN (Enum.card (κ ⊕ Fin s)) (nInX K₁ q Kh r β L nR mb) K₁
        (ν ∘ ιEnc0 K₁ q Kh r β L nR mb Wch WP ∘ gIn K₁ q Kh r β L nR mb WP ιS) := by
  unfold Explicit.rInX Explicit.rInCX
  rw [GenQX.emap_map, ← port0_map _ _ _ Explicit.ιTestX_ne_idx _
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) true, GenQX.emap_map]
  rfl

/-- The schema's form (`hν` injective) of `rOutX_num`. -/
theorem rOutX_num_inj {ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ} (_hν : Function.Injective ν) :
    ECirc.map ν (Explicit.rOutX K₁ q Kh r β L nR mb Wch WP ιS) =
      rOutXN (nOutX K₁ q Kh r β L nR mb)
        (ν ∘ ιEnc0 K₁ q Kh r β L nR mb Wch WP ∘ gOut K₁ q Kh r β L nR mb WP ιS) :=
  rOutX_num K₁ q Kh r β L nR mb Wch WP ιS ν

/-- **Counted `rOutX`**: value the numbered reflection, cost at most `lportB nOut 0` entries. -/
theorem rOutXC_val_num (cm : CostIface) (b : ℕ) (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) :
    (rOutXC cm b (nOutX K₁ q Kh r β L nR mb)
        (ν ∘ ιEnc0 K₁ q Kh r β L nR mb Wch WP ∘ gOut K₁ q Kh r β L nR mb WP ιS)).val =
      ECirc.map ν (Explicit.rOutX K₁ q Kh r β L nR mb Wch WP ιS) :=
  (rOutX_num K₁ q Kh r β L nR mb Wch WP ιS ν).symm

/-- **Counted `rInX`**: value the numbered reflection. -/
theorem rInXC_val_num (cm : CostIface) (b : ℕ) (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) :
    (rInXC cm b (Enum.card (κ ⊕ Fin s)) (nInX K₁ q Kh r β L nR mb) K₁
        (ν ∘ ιEnc0 K₁ q Kh r β L nR mb Wch WP ∘ gIn K₁ q Kh r β L nR mb WP ιS)).val =
      ECirc.map ν (Explicit.rInX K₁ q Kh r β L nR mb s κ Wch WP ιS) :=
  (rInX_num K₁ q Kh r β L nR mb s κ Wch WP ιS ν).symm

end Port

/-! ### One round of amplification -/

section Amp

variable {T : Type}

/-- **The numbered amplification round**: the numbered encoder `uN`, the numbered port tests. -/
def ampXN (uN : List (NOp T)) (rOutN rInN : ECirc ℕ) : List (NOp T) :=
  uN ++ (nofCirc rOutN ++ (nadjL uN ++ (nofCirc rInN ++ uN)))

theorem length_ampXN (uN : List (NOp T)) (rOutN rInN : ECirc ℕ) :
    (ampXN uN rOutN rInN).length = 3 * uN.length + (rOutN.length + rInN.length) := by
  simp only [ampXN, List.length_append, length_nofCirc, length_nadjL]
  omega

/-- **The counted amplification round**: the counted encoder `uC`, then the round written. -/
def ampXC (cm : CostIface) (b nO nI K D : ℕ) (νo : PortW nO 0 → ℕ) (νi : PortW nI K → ℕ)
    (uC : Exec.Cnt (List (NOp T))) : Exec.Cnt (List (NOp T)) :=
  emitAfter cm b c0Lin uC fun uN => ampXN uN (rOutXN nO νo) (rInXN D nI K νi)

theorem ampXC_val (cm : CostIface) (b nO nI K D : ℕ) (νo : PortW nO 0 → ℕ)
    (νi : PortW nI K → ℕ) (uC : Exec.Cnt (List (NOp T))) :
    (ampXC cm b nO nI K D νo νi uC).val = ampXN uC.val (rOutXN nO νo) (rInXN D nI K νi) := rfl

theorem ampXC_cost_le (cm : CostIface) (b nO nI K D : ℕ) (νo : PortW nO 0 → ℕ)
    (νi : PortW nI K → ℕ) (uC : Exec.Cnt (List (NOp T))) :
    (ampXC cm b nO nI K D νo νi uC).cost ≤
      uC.cost + (3 * uC.val.length + (LX.lportB nO 0 + LX.lportB nI K)) *
        (cm.emit b + c0Lin * cm.arith b) := by
  apply emitAfter_cost_le
  rw [length_ampXN]
  have h1 := length_rOutXN_le nO νo
  have h2 := length_rInXN_le D nI K νi
  omega

variable (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP)

/-- **`ampOpsX`, numbered**: for every numbering `ν` of the stage wires, the numbered round is the
round of the numbered encoder and the numbered port tests. -/
theorem ampOpsX_num (ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ)
    (u : List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP))) :
    (Explicit.ampOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS u).map (EOp.num ν) =
      ampXN (u.map (EOp.num ν))
        (rOutXN (nOutX K₁ q Kh r β L nR mb)
          (ν ∘ poolInl ∘ ιEnc0 K₁ q Kh r β L nR mb Wch WP ∘ gOut K₁ q Kh r β L nR mb WP ιS))
        (rInXN (Enum.card (κ ⊕ Fin s)) (nInX K₁ q Kh r β L nR mb) K₁
          (ν ∘ poolInl ∘ ιEnc0 K₁ q Kh r β L nR mb Wch WP ∘ gIn K₁ q Kh r β L nR mb WP ιS)) := by
  unfold Explicit.ampOpsX liftQ
  simp only [List.map_append, map_num_map, map_num_ofCirc, map_num_adj, rOutX_num, rInX_num]
  rfl

/-- **Counted `ampOpsX`**: value the numbered round of the counted encoder's value. -/
theorem ampXC_val_num (cm : CostIface) (b : ℕ) (ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ)
    (u : List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP)))
    (uC : Exec.Cnt (List (NOp T))) (hu : uC.val = u.map (EOp.num ν)) :
    (ampXC cm b (nOutX K₁ q Kh r β L nR mb) (nInX K₁ q Kh r β L nR mb) K₁ (Enum.card (κ ⊕ Fin s))
        (ν ∘ poolInl ∘ ιEnc0 K₁ q Kh r β L nR mb Wch WP ∘ gOut K₁ q Kh r β L nR mb WP ιS)
        (ν ∘ poolInl ∘ ιEnc0 K₁ q Kh r β L nR mb Wch WP ∘ gIn K₁ q Kh r β L nR mb WP ιS)
        uC).val =
      (Explicit.ampOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS u).map (EOp.num ν) := by
  rw [ampXC_val, hu, ampOpsX_num]

end Amp

/-! ### The exchange with the child and the child call -/

section Child

/-- **The numbered binary exchange**: the canonical exchange on the numbers `νw` of its wires. -/
def swXN (D K : ℕ) (νw : SwpW K → ℕ) : ECirc ℕ := ECirc.map νw (swp0 D K)

theorem length_swXN_le (D K : ℕ) (νw : SwpW K → ℕ) : (swXN D K νw).length ≤ LX.lbsB K := by
  rw [swXN, ECirc.length_map]
  exact LX.length_lbinSwapC_le _ _ _ _ _

/-- The counted binary exchange. -/
def swXC (cm : CostIface) (b D K : ℕ) (νw : SwpW K → ℕ) : Exec.Cnt (ECirc ℕ) :=
  emitA cm b c0Lin (swXN D K νw)

theorem swXC_val (cm : CostIface) (b D K : ℕ) (νw : SwpW K → ℕ) :
    (swXC cm b D K νw).val = swXN D K νw := rfl

theorem swXC_cost_le (cm : CostIface) (b D K : ℕ) (νw : SwpW K → ℕ) :
    (swXC cm b D K νw).cost ≤ LX.lbsB K * (cm.emit b + c0Lin * cm.arith b) := by
  rw [swXC, emitA_cost]
  exact Nat.mul_le_mul_right _ (length_swXN_le D K νw)

variable {T : Type}

/-- **The numbered child call**: the exchange, the numbered child, the exchange. -/
def chXN (swN : ECirc ℕ) (eChN : List (NOp T)) : List (NOp T) :=
  nofCirc swN ++ (eChN ++ nofCirc swN)

theorem length_chXN (swN : ECirc ℕ) (eChN : List (NOp T)) :
    (chXN swN eChN).length = 2 * swN.length + eChN.length := by
  simp only [chXN, List.length_append, length_nofCirc]
  omega

/-- **The counted child call**: the counted child `eChC`, then the call written. -/
def chXC (cm : CostIface) (b D K : ℕ) (νw : SwpW K → ℕ) (eChC : Exec.Cnt (List (NOp T))) :
    Exec.Cnt (List (NOp T)) :=
  emitAfter cm b c0Lin eChC (chXN (swXN D K νw))

theorem chXC_val (cm : CostIface) (b D K : ℕ) (νw : SwpW K → ℕ)
    (eChC : Exec.Cnt (List (NOp T))) : (chXC cm b D K νw eChC).val = chXN (swXN D K νw) eChC.val :=
  rfl

theorem chXC_cost_le (cm : CostIface) (b D K : ℕ) (νw : SwpW K → ℕ)
    (eChC : Exec.Cnt (List (NOp T))) :
    (chXC cm b D K νw eChC).cost ≤
      eChC.cost + (2 * LX.lbsB K + eChC.val.length) * (cm.emit b + c0Lin * cm.arith b) := by
  apply emitAfter_cost_le
  rw [length_chXN]
  have h := length_swXN_le D K νw
  omega

variable (K₁ q Kh r β L nR mb : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP)
  {CW : Type*} [Fintype CW] [DecidableEq CW] {Ech : Enc CW Wch} {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

/-- The wires of the exchange with the child among the stage wires. -/
def gSw (ci : ChildIdxE Ech idxEq K₁) : SwpW K₁ → StW0X K₁ q Kh r β L nR mb Wch WP :=
  swpG (wKapE K₁ q Kh r β L nR mb Wch WP) (wChI K₁ q Kh r β L nR mb WP ci)
    ⟨fun a => wPool ((pxBs ιS) a), fun a b e => by simpa [wPool] using e⟩

/-- **`swX`, numbered**, for every numbering `ν` of the stage wires. -/
theorem swX_num (ν : StW0X K₁ q Kh r β L nR mb Wch WP → ℕ) (ci : ChildIdxE Ech idxEq K₁) :
    ECirc.map ν (swX K₁ q Kh r β L nR mb κ Wch WP ιS ci) =
      swXN (Enum.card κ) K₁ (ν ∘ gSw K₁ q Kh r β L nR mb κ Wch WP ιS ci) := by
  unfold swX
  rw [← swp0_map _ _ _ (wKapE_ne_wChI ci) _ (fun _ _ h => by cases h) (fun _ _ h => by cases h),
    GenQX.emap_map]
  rfl

/-- **`chOpsX`, numbered**, for every numbering `ν` of the stage wires: the exchange on the
numbers of its wires, the child numbered through the child's wires. -/
theorem chOpsX_num (ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ) (ci : ChildIdxE Ech idxEq K₁)
    (eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    (chOpsX K₁ q Kh r β L nR mb κ Wch WP ιS ci eCh).map (EOp.num ν) =
      chXN (swXN (Enum.card κ) K₁ (ν ∘ poolInl ∘ gSw K₁ q Kh r β L nR mb κ Wch WP ιS ci))
        (eCh.map (EOp.num (ν ∘ ιChX K₁ q Kh r β L nR mb
          (Function.Embedding.refl (WP ⊕ QA r L))))) := by
  unfold chOpsX liftQ
  simp only [List.map_append, map_num_map, map_num_ofCirc, swX_num]
  rfl

/-- **Counted `chOpsX`**: value the numbered child call. -/
theorem chXC_val_num (cm : CostIface) (b : ℕ) (ν : StWqX K₁ q Kh r β L nR mb Wch WP → ℕ)
    (ci : ChildIdxE Ech idxEq K₁)
    (eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L))))
    (eChC : Exec.Cnt (List (NOp T)))
    (he : eChC.val = eCh.map (EOp.num (ν ∘ ιChX K₁ q Kh r β L nR mb
      (Function.Embedding.refl (WP ⊕ QA r L))))) :
    (chXC cm b (Enum.card κ) K₁ (ν ∘ poolInl ∘ gSw K₁ q Kh r β L nR mb κ Wch WP ιS ci) eChC).val =
      (chOpsX K₁ q Kh r β L nR mb κ Wch WP ιS ci eCh).map (EOp.num ν) := by
  rw [chXC_val, he, chOpsX_num]

end Child

end GenA2

end RS

end Refined

end LinearQuerySynthesis

