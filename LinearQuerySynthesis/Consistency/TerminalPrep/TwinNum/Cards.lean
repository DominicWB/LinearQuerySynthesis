import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Arith
import LinearQuerySynthesis.Consistency.TerminalPrep.W3j.Iface
import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.Copies
import LinearQuerySynthesis.Consistency.GenA2ExDefs
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
Every card the chain's numbers need, as an explicit polynomial in the parameters
(`K₁ q Kh r β L nR mb`), `estar L`, `eSF L = ∑_{u < L} e_{u+1}` and `2^Kh`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

open Elem Elem.GenQ NatW PrepGW Bin

/-- `∑_{u < L} e_{u+1}`. -/
def eSF (L : ℕ) : ℕ := ∑ u ∈ Finset.range L, eu L (u + 1)

def kwF (q h r β : ℕ) : ℕ := 2 * q + 2 + β + h + 4 * r + 8
def swxF (K q h r β : ℕ) : ℕ := 2 * K + kwF q h r β + q + r + 3
def ewxF (K q h r β L nR mb : ℕ) : ℕ :=
  2 * K + mb + estar L + nR * eSF L + 2 * swxF K q h r β + 2
def twrxF (K q h r β : ℕ) : ℕ := 2 * K + 2 + swxF K q h r β
def nwtF (K q h r β : ℕ) : ℕ := K + 2 + swxF K q h r β
def qaF (r L : ℕ) : ℕ := 9 * estar L + 12 * r + 18
def prepF (q h r : ℕ) : ℕ := 1140 + 292 * r + 308 * q + 3 * h + 48 * 2 ^ h
def mixF (K mX mY l : ℕ) : ℕ := (mX + mY + K + 4) + 2 + (55 + 42 * l) * (mX + mY + K + 4)
def bsF (K : ℕ) : ℕ := 22 * K + 46
def ptF (n K : ℕ) : ℕ := 46 * n + 46 * K + 144
def atF (r : ℕ) : ℕ := 16 * r + 36
def gvF (K r : ℕ) : ℕ := 179 * K + 191 * r + 742
def dtF (E mb : ℕ) : ℕ := 118 * E + 118 * mb + 474
def tpoolF (K q h r β : ℕ) : ℕ :=
  prepF q h r + mixF K K 0 (min 8 K) + bsF K + ptF (nwtF K q h r β) K + atF r + gvF K r
def nOutF (K q h r β L nR mb : ℕ) : ℕ := ewxF K q h r β L nR mb - estar L - nR * eSF L - K
def nInF (K q h r β L nR mb : ℕ) : ℕ := ewxF K q h r β L nR mb - K

variable (K₁ q Kh r β L nR mb : ℕ)

theorem card_sigma : Enum.card ((u : Fin L) × Fin nR × Fin (eu L (↑u + 1))) = nR * eSF L := by
  show (∑ u : Fin L, Enum.card (Fin nR × Fin (eu L (↑u + 1)))) = _
  simp only [Enum.card_prod, Enum.card_fin, eSF, Finset.mul_sum]
  exact Fin.sum_univ_eq_sum_range (fun u => nR * eu L (u + 1)) L


theorem card_KW : CoefW.KW q Kh r β = kwF q Kh r β := by
  simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, kwF]; ring


theorem card_EWX : Enum.card (EWX K₁ q Kh r β L nR mb) = ewxF K₁ q Kh r β L nR mb := by
  simp only [Enum.card_sum, Enum.card_fin]
  rw [card_sigma]
  simp only [card_KW, ewxF, swxF, kwF]
  omega

theorem card_TWrX : Enum.card (TWrX K₁ q Kh r β) = twrxF K₁ q Kh r β := by
  simp only [Enum.card_sum, Enum.card_fin]
  simp only [card_KW, twrxF, swxF, kwF]
  omega

theorem card_TWkX : Fintype.card (TWkX K₁ q Kh r β) = nwtF K₁ q Kh r β := by
  rw [Enum.card_eq]
  simp only [Enum.card_sum, Enum.card_fin]
  simp only [card_KW, nwtF, swxF, kwF]
  omega

theorem card_QA : Enum.card (QA r L) = qaF r L := by
  simp only [Enum.card_sum, Enum.card_fin]
  simp only [GradG.gW, CoefG.nW, qaF]
  omega

theorem card_PrepA : Enum.card (PrepA K₁ q Kh r β) = prepF q Kh r := by
  simp only [Enum.card_sum, Enum.card_fin, Enum.card_prod, Enum.card_unit]
  simp only [PrepGW.gPh, PrepGW.crWd, PrepGW.gCr, gNι, gNυ, LHh.lXG, sWd, sG, prepF]
  omega

theorem card_LDtA (k : ℕ) : Enum.card (LX.LDtA k mb) = dtF k mb := by
  simp only [Enum.card_sum, Enum.card_fin, Enum.card_prod]
  simp only [LX.ldtG, dtF]
  omega

theorem card_LPMixA (pp : PPar) (mX mY l : ℕ) :
    Enum.card (LX.LPMixA pp mX mY l) = mixF pp.K₁ mX mY l := by
  simp only [Enum.card_sum, Enum.card_fin, Enum.card_prod]
  simp only [pMixN, LX.lpMixWd, LX.lpMixG, mixF]
  omega

theorem card_LPDecA (pp : PPar) : Enum.card (LX.LPDecA pp) = bsF pp.K₁ := by
  simp only [Enum.card_sum, Enum.card_fin, Enum.card_prod]
  simp only [LX.lpDecG, bsF]
  omega

theorem card_LBsA (K : ℕ) : Enum.card (LX.LBsA K) = bsF K := by
  simp only [Enum.card_sum, Enum.card_fin, Enum.card_prod]
  simp only [LX.lbsG, bsF]
  omega

theorem card_LPtA (m K : ℕ) : Enum.card (LX.LPtA m K) = ptF m K := by
  simp only [Enum.card_sum, Enum.card_fin, Enum.card_prod, Enum.card_unit]
  simp only [LX.lptG, ptF]
  omega

theorem card_TPoolX : Enum.card (TPoolX K₁ q Kh r β) = tpoolF K₁ q Kh r β := by
  show Enum.card (PrepA K₁ q Kh r β) + (Enum.card (LX.LPMixA (ppW K₁ q Kh r β) K₁ 0 (tLX K₁)) +
    (Enum.card (LX.LBsA K₁) + (Enum.card (LX.LPtA (nWTX K₁ q Kh r β) K₁) +
    (Enum.card (AtP r) + Enum.card (GvP K₁ r))))) = _
  rw [card_PrepA, card_LPMixA, card_LBsA, card_LPtA, nWTX, card_TWkX]
  simp only [Enum.card_sum, Enum.card_fin, Enum.card_prod]
  simp only [CoefG.nW, gAt, gGv, tpoolF, atF, gvF, tLX]
  omega

/-- The cards of the seven parts of the stage pool. -/
def stPartsF (K q h r L mb nO nI : ℕ) : List ℕ :=
  [dtF (estar L) mb, prepF q h r, mixF K mb K (Nat.clog 2 (L + 1)), bsF K, bsF K, ptF nO 0, ptF nI K]

theorem card_StPoolX : Enum.card (StPoolX K₁ q Kh r β L nR mb) =
    (stPartsF K₁ q Kh r L mb (nOutX K₁ q Kh r β L nR mb) (nInX K₁ q Kh r β L nR mb)).sum := by
  show Enum.card (LX.LDtA (estar L) mb) + (Enum.card (PrepA K₁ q Kh r β) +
    (Enum.card (LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1))) +
    (Enum.card (LX.LPDecA (ppW K₁ q Kh r β)) + (Enum.card (LX.LBsA K₁) +
    (Enum.card (LX.LPtA (nOutX K₁ q Kh r β L nR mb) 0) +
      Enum.card (LX.LPtA (nInX K₁ q Kh r β L nR mb) K₁)))))) = _
  rw [card_LDtA, card_PrepA, card_LPMixA, card_LPDecA, card_LBsA, card_LPtA, card_LPtA]
  simp only [stPartsF, List.sum_cons, List.sum_nil]
  rfl

theorem card_nIn : nInX K₁ q Kh r β L nR mb = nInF K₁ q Kh r β L nR mb := by
  unfold nInX
  rw [Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_sum_type, frInX, Bool.true_eq_false, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  simp only [Enum.card_eq, Enum.card_fin]
  simp only [Enum.card_sum, Enum.card_fin, mul_zero, zero_add]
  rw [card_sigma]
  simp only [card_KW, nInF, ewxF, swxF, kwF]
  omega

theorem card_nOut : nOutX K₁ q Kh r β L nR mb = nOutF K₁ q Kh r β L nR mb := by
  unfold nOutX
  rw [Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_sum_type, frOutX, Bool.true_eq_false, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  simp only [Enum.card_eq, Enum.card_fin]
  simp only [Enum.card_sum, Enum.card_fin, mul_zero, zero_add]
  simp only [card_KW, nOutF, ewxF, swxF, kwF]
  omega

/-! ### At the chain's parameters -/

section Chain

variable (n p : ℕ)

/-- `ewxF` at the chain's parameters. -/
abbrev ewxN : ℕ := ewxF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
  (fieldDeg n) (Prm.K₁ n p)
abbrev twrxN : ℕ := twrxF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
abbrev tpoolN : ℕ := tpoolF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
abbrev nOutN : ℕ := nOutF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
  (fieldDeg n) (Prm.K₁ n p)
abbrev nInN : ℕ := nInF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
  (fieldDeg n) (Prm.K₁ n p)
abbrev stPartsN : List ℕ := stPartsF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.L n p)
  (Prm.K₁ n p) (nOutN n p) (nInN n p)
abbrev wpeN : ℕ := tpoolN n p + (stPartsN n p).sum
abbrev qaN : ℕ := qaF (rCh n p) (Prm.L n p)
abbrev kmN : ℕ := Prm.K₁ n p + kwF (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)

theorem card_EWXE : Enum.card (EWXE n p) = ewxN n p := card_EWX ..

theorem card_WRE : ∀ i, Enum.card (WRE n p i) = i * ewxN n p + twrxN n p
  | 0 => by
    show Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) = _
    rw [card_TWrX]; ring
  | i + 1 => by
    show Enum.card (EWX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p)) + Enum.card (WRE n p i) = _
    rw [card_EWX, card_WRE i]; ring

theorem card_WPE : Enum.card (WPE n p) = wpeN n p := by
  show Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) +
    Enum.card (StPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p)) = _
  rw [card_TPoolX, card_StPoolX, card_nOut, card_nIn]


end Chain

end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis
