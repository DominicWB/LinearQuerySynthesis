import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.TrmIface
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Cards

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`νA n p = νT n p ∘ ιAt … (tpAtX …)` on the attenuation register `AtW r` (`r = rCh n p`), in closed
form: the flag is `2 K₁ + 1`; the pool wires (gadget workspace `j`, target, coefficient output `j`, work
wire `g`) are `base + j`, `base + 10 r + 13`, `base + 10 r + 14 + j`, `base + 12 r + 18 + g` with
`base = card (WRE n p 0) + card TPoolX - card (AtP r) - card (GvP K₁ r)`. Every number is below
`card (WRE n p 0) + card TPoolX ≤ 2^22 (n + p + 1)`.
-/

namespace LinearQuerySynthesis.Refined.RS.GenA2

namespace TW15

open IBC IBC.LP Elem Elem.GenQ NumL Explicit PrepGW NatW Bin

noncomputable section

variable (n p : ℕ)

/-- The numbering of the attenuation wires. -/
def νA : AtW (rCh n p) → ℕ :=
  νT n p ∘ ιAt (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (Prm.D n p + 3)
    (tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))

theorem νA_injective : Function.Injective (νA n p) :=
  (νT_injective n p).comp (Function.Embedding.injective _)

/-- The card of the terminal wires. -/
def cWn : ℕ := Enum.card (WRE n p 0)

/-- The card of the terminal pool. -/
def cTn : ℕ := Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))

/-- The number of the first attenuation pool wire. -/
def baseN : ℕ := cWn n p + cTn n p - (16 * rCh n p + 36) - (179 * Prm.K₁ n p + 191 * rCh n p + 742)

theorem card_AtP (r : ℕ) : Enum.card (AtP r) = 16 * r + 36 := by
  simp only [Enum.card_sum, Enum.card_fin]
  simp only [CoefG.nW, gAt]
  omega

theorem card_GvP (K r : ℕ) : Enum.card (GvP K r) = 179 * K + 191 * r + 742 := by
  simp only [Enum.card_sum, Enum.card_fin, Enum.card_prod]
  simp only [CoefG.nW, gGv]
  omega

theorem νT_inl (x : TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) :
    νT n p (Sum.inl x) = num x := by
  have e : νT n p (Sum.inl x) = num (Sum.inl (show WRE n p 0 from x) : WL n p 0) := rfl
  rw [e, @num_inl (WRE n p 0) (WPE n p ⊕ QA (rCh n p) (Prm.L n p)) _ _ x]
  rfl

theorem νT_inr (q : TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) :
    νT n p (Sum.inr q) = cWn n p + num q := by
  have e : νT n p (Sum.inr q) = num (Sum.inr (Sum.inl (Sum.inl q)) : WL n p 0) := rfl
  rw [e]
  simp only [num_inr, num_inl]
  rfl

theorem cTn_eq : cTn n p =
      Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) +
      (Enum.card (LX.LPMixA (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (Prm.K₁ n p) 0 (tLX (Prm.K₁ n p))) +
      (Enum.card (LX.LBsA (Prm.K₁ n p)) +
      (Enum.card (LX.LPtA (nWTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (Prm.K₁ n p)) + (Enum.card (AtP (rCh n p)) + Enum.card (GvP (Prm.K₁ n p) (rCh n p)))))) := rfl

theorem num_tpAtX_eq (a : AtP (rCh n p)) :
    num (tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) a) =
      Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) +
      (Enum.card (LX.LPMixA (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (Prm.K₁ n p) 0 (tLX (Prm.K₁ n p))) +
      (Enum.card (LX.LBsA (Prm.K₁ n p)) +
      (Enum.card (LX.LPtA (nWTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (Prm.K₁ n p)) + num a))) := by
  have e0 : tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) a =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) := rfl
  rw [e0]
  simp only [num_inr, num_inl]

theorem num_tpAtX_add (a : AtP (rCh n p)) :
    num (tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) a) +
      Enum.card (AtP (rCh n p)) + Enum.card (GvP (Prm.K₁ n p) (rCh n p)) = cTn n p + num a := by
  rw [num_tpAtX_eq, cTn_eq]
  omega

theorem num_tpAtX (a : AtP (rCh n p)) :
    num (tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) a) + cWn n p =
      baseN n p + num a := by
  have h := num_tpAtX_add n p a
  have h3 : num a ≤ num (tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) a) := by
    rw [num_tpAtX_eq]; omega
  rw [card_AtP, card_GvP] at h
  unfold baseN
  omega

theorem νA_pool (a : AtP (rCh n p)) (w : AtW (rCh n p))
    (hw : ιAtF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (Prm.D n p + 3)
      (tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) w =
      Sum.inr (tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) a)) :
    νA n p w = baseN n p + num a := by
  have e : νA n p w = νT n p (Sum.inr (tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) a)) := by
    show νT n p (ιAtF _ _ _ _ _ w) = _
    rw [hw]
  rw [e, νT_inr, ← num_tpAtX]
  omega

/-! ### The five kinds of wires -/

theorem νA_flag : νA n p (atFlag (rCh n p)) = 2 * Prm.K₁ n p + 1 := by
  have e : νA n p (atFlag (rCh n p)) = νT n p (Sum.inl (Sum.inr (Sum.inl (Sum.inr 0)))) := rfl
  rw [e, νT_inl]
  simp only [num_inr, num_inl, num_fin, Fin.val_zero]
  simp only [Enum.card_sum, Enum.card_fin]
  omega

theorem νA_gw (j : Fin (CoefG.nW (rCh n p))) : νA n p (atGw (rCh n p) j) = baseN n p + j := by
  rw [νA_pool n p (.inl (.inl j)) _ rfl]
  simp only [num_inl, num_fin]

theorem νA_tgt : νA n p (atTgt (rCh n p)) = baseN n p + (10 * rCh n p + 13) := by
  rw [νA_pool n p (.inl (.inr 0)) _ rfl]
  simp only [num_inl, num_inr, num_fin, Fin.val_zero]
  simp only [Enum.card_fin]
  simp only [CoefG.nW]

theorem νA_out (j : Fin (2 * rCh n p + 4)) :
    νA n p (atOut (rCh n p) j) = baseN n p + (10 * rCh n p + 14 + j) := by
  rw [νA_pool n p (.inr (.inl j)) _ rfl]
  simp only [num_inl, num_inr, num_fin]
  simp only [Enum.card_fin, Enum.card_sum]
  simp only [CoefG.nW]

theorem νA_work (g : Fin (gAt (rCh n p))) :
    νA n p (atWork (rCh n p) g) = baseN n p + (12 * rCh n p + 18 + g) := by
  rw [νA_pool n p (.inr (.inr g)) _ rfl]
  simp only [num_inr, num_fin]
  simp only [Enum.card_fin, Enum.card_sum]
  simp only [CoefG.nW]
  omega

end

end TW15

end LinearQuerySynthesis.Refined.RS.GenA2
