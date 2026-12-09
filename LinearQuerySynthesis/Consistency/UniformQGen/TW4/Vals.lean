import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
The encoded values of the stubs `amp_twin` and `ch_twin`, split into the pieces their twins write (unpadded, `encNLU`):

* **`ampE_val`**: `u`, the output-port test, the adjoint of `u`, the input-port test, `u`
 (`ampOpsX_num` at `ν = num`);
* **`chE_val`**: the binary exchange, the child, the binary exchange (`chOpsX_num`).

The port tests and the exchange are numbered by the functions `νO`, `νI`, `tw4_νS` whose tables are
TwinNum's `gOutT`, `gInT`, `gSwT` (`gOutT_eq`, `gInT_eq`, `gSwT_eq`, by definition).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW NumL TwinLX

noncomputable section

section Vals

variable (n p i : ℕ)

/-- The tested wires of the output-port test. -/
abbrev nO : ℕ := nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
  (fieldDeg n) (Prm.K₁ n p)

/-- The tested wires of the input-port test. -/
abbrev nI : ℕ := nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
  (fieldDeg n) (Prm.K₁ n p)

/-- The labels of the input-port test of stage `i + 1`. -/
abbrev DIn : ℕ := Enum.card (Fin (dimR (Prm.d₀ n) (Prm.s n) i) ⊕ Fin (Prm.s n (i + 1)))

/-- The numbering of the output-port test of stage `i + 1`. -/
abbrev νO : PortW (nO n p) 0 → ℕ :=
  (num : WL n p (i + 1) → ℕ) ∘ poolInl ∘
    ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) ∘
    gOut (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p)

/-- The numbering of the input-port test of stage `i + 1`. -/
abbrev νI : PortW (nI n p) (Prm.K₁ n p) → ℕ :=
  (num : WL n p (i + 1) → ℕ) ∘ poolInl ∘
    ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) ∘
    gIn (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WPE n p) (ιSE n p)

/-- The numbering of the binary exchange with the child of stage `i + 1`. -/
abbrev tw4_νS (hi : i ≤ Prm.J n) : SwpW (Prm.K₁ n p) → ℕ :=
  (num : WL n p (i + 1) → ℕ) ∘ poolInl ∘
    gSw (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i) (WPE n p) (ιSE n p) (ciE n p i hi)

theorem gOutT_eq : gOutT n p i = encL ((Enum.labels (PortW (nO n p) 0)).map (νO n p i)) := rfl

theorem gInT_eq : gInT n p i = encL ((Enum.labels (PortW (nI n p) (Prm.K₁ n p))).map (νI n p i)) := rfl

theorem gSwT_eq (hi : i ≤ Prm.J n) :
    gSwT n p i hi = encL ((Enum.labels (SwpW (Prm.K₁ n p))).map (tw4_νS n p i hi)) := rfl

end Vals

section Enc

variable {T : Type}

theorem encNLU_append (tg : T → ℤ) (l l' : List (NOp T)) :
    encNLU tg (l ++ l') = encNLU tg l ++ encNLU tg l' := by
  simp [encNLU, List.flatMap_append]

theorem tw4_encNLU_nofCirc (tg : T → ℤ) (c : ECirc ℕ) : encNLU tg (nofCirc c : List (NOp T)) = encCz 0 c := by
  simp [encNLU, nofCirc, encCz, encNU, List.flatMap_map]

theorem nadjL_eq (l : List (NOp T)) : nadjL l = nopAdjL l := by
  have : (nadj : NOp T → NOp T) = nopAdj := by
    funext o; cases o <;> rfl
  simp [nadjL, nopAdjL, this]

theorem length_le_encNLU (tg : T → ℤ) (l : List (NOp T)) : l.length ≤ (encNLU tg l).length := by
  induction l with
  | nil => simp
  | cons o l ih =>
    have : 1 ≤ (encNU tg o).length := by cases o with
      | g e => cases e <;> simp [encNU, IBC.LP.encG]
      | look t tgt => simp [encNU]
    simp only [encNLU, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

end Enc

section Amp

variable (n p i : ℕ)

/-- **The value of T-amp**: `u`, the output-port test, the adjoint of `u`, the input-port test,
`u`. -/
theorem ampE_val (u : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))) :
    encNLU tgP ((ampE n p i u).map (EOp.num num)) =
      encNLU tgP (u.map (EOp.num num)) ++
        (encCz 0 (ECirc.map (νO n p i) (port0 1 (nO n p) 0 false)) ++
          (encNLU tgP (nopAdjL (u.map (EOp.num num))) ++
            (encCz 0 (ECirc.map (νI n p i) (port0 (DIn n i) (nI n p) (Prm.K₁ n p) true)) ++
              encNLU tgP (u.map (EOp.num num))))) := by
  have h : (ampE n p i u).map (EOp.num num) = ampXN (u.map (EOp.num num))
      (rOutXN (nO n p) (νO n p i)) (rInXN (DIn n i) (nI n p) (Prm.K₁ n p) (νI n p i)) :=
    ampOpsX_num (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
      (WPE n p) (ιSE n p) num u
  rw [h]
  simp only [ampXN, encNLU_append, tw4_encNLU_nofCirc, nadjL_eq, rOutXN, rInXN]

/-- **The value of T-ch**: the binary exchange, the child, the binary exchange. -/
theorem chE_val (hi : i ≤ Prm.J n) (eo : List (EOp (TgE n) (KE n p) (WL n p i))) :
    encNLU tgP ((chE n p i hi eo).map (EOp.num num)) =
      encCz 0 (ECirc.map (tw4_νS n p i hi)
          (swp0 (Enum.card (Fin (dimR (Prm.d₀ n) (Prm.s n) i))) (Prm.K₁ n p))) ++
        (encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w))) ++
          encCz 0 (ECirc.map (tw4_νS n p i hi)
            (swp0 (Enum.card (Fin (dimR (Prm.d₀ n) (Prm.s n) i))) (Prm.K₁ n p)))) := by
  have h : (chE n p i hi eo).map (EOp.num num) = chXN
      (swXN (Enum.card (Fin (dimR (Prm.d₀ n) (Prm.s n) i))) (Prm.K₁ n p) (tw4_νS n p i hi))
      (eo.map (EOp.num fun w => num (ιChL n p i w))) :=
    chOpsX_num (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i) (WPE n p) (ιSE n p)
      num (ciE n p i hi) eo
  rw [h]
  simp only [chXN, encNLU_append, tw4_encNLU_nofCirc, swXN]

end Amp

end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
