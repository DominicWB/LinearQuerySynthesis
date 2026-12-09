import LinearQuerySynthesis.Consistency.UniformQGen.W3h.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.W3f.U5Prep
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinIfaceDefs

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
At the canonical numbering `num` of the stage wires `WL n p (i + 1)`, `unInOpsG_num` and
`unOutOpsG_num` split the numbered encoders into the numbered transforms and three leaves:

* `colE n p i t₁ t₂`: the numbered column preparation (`colXN`), tags `t₁ t₂`;
* `rowE n p i t₁ t₂`: the numbered row preparation (`rowXN`), tags `t₁ t₂` (written adjoint);
* `g4E n p i`: the numbered degree test (`g4XN`), a numbered circuit.

**`unInE_num`**, **`unOutE_num`**: the numbered encoders are `unInXN` / `unOutXN` of these.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL

noncomputable section

variable (n p i : ℕ)

/-- **The numbered column preparation** of stage `i + 1`, tags `t₁ t₂`. -/
def colE (t₁ t₂ : TgE n) : List (NOp (TgE n)) :=
  colXN (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (Prm.K₁ n p)
    (Fin (dimR (Prm.d₀ n) (Prm.s n) i))
    (nuPc (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl))
    (nuMx (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl)) t₁ t₂

/-- **The numbered row preparation** of stage `i + 1`, tags `t₁ t₂` (before the adjoint). -/
def rowE (t₁ t₂ : TgE n) : List (NOp (TgE n)) :=
  rowXN (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (Prm.s n (i + 1))
    (Fin (dimR (Prm.d₀ n) (Prm.s n) i))
    (nuPr (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl))
    (nuDc (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl)) t₁ t₂

/-- **The numbered degree test** of stage `i + 1`. -/
def g4E : ECirc ℕ :=
  g4XN (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
    (Prm.K₁ n p)
    (nuDt (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl))

/-- **The numbered input encoder** of stage `i + 1`. -/
theorem unInE_num (c₅ c₂ : ECirc (WL n p (i + 1))) :
    (unInE n p i c₅ c₂).map (EOp.num num) =
      unInXN (ECirc.map num c₅) (ECirc.map num c₂)
        (colE n p i (tgAt (Prm.J n) i 0) (tgAt (Prm.J n) i 1))
        (rowE n p i (tgAt (Prm.J n) i 2) (tgAt (Prm.J n) i 3)) (g4E n p i) :=
  unInOpsG_num (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
    (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i) (WPE n p) (ιSE n p)
    num c₅ c₂ _ _ _ _

/-- **The numbered output encoder** of stage `i + 1`. -/
theorem unOutE_num (c₅ c₂ c₆ : ECirc (WL n p (i + 1))) :
    (unOutE n p i c₅ c₂ c₆).map (EOp.num num) =
      unOutXN (ECirc.map num c₅) (ECirc.map num c₂) (ECirc.map num c₆)
        (colE n p i (tgAt (Prm.J n) i 4) (tgAt (Prm.J n) i 5))
        (rowE n p i (tgAt (Prm.J n) i 2) (tgAt (Prm.J n) i 3)) (g4E n p i) :=
  unOutOpsG_num (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
    (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i) (WPE n p) (ιSE n p)
    num c₅ c₂ c₆ _ _ _ _

/--  `NumL.nadjL` is `nopAdjL`. -/
theorem nadjL_eq_nopAdjL {T : Type} (l : List (NOp T)) : nadjL l = nopAdjL l := by
  have : (nadj : NOp T → NOp T) = nopAdj := by
    funext o; cases o <;> rfl
  rw [nadjL, nopAdjL, this]

/-- The tag number of `tgAt J i k` at a level `i + 1 ≤ J`. -/
theorem tw3_tgP_tgAt {J i : ℕ} (hi : i + 1 ≤ J) (k : Fin 8) : tgP (tgAt J i k) = 8 * ((i + 1 : ℕ) : ℤ) + (k : ℤ) := by
  simp only [tgP, tgAt, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]

end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
