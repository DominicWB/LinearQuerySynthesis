import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.P_TW11Nu
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.P_TW11Npi
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.P_TW11Poly

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
The tables are runs (`tabc_runs`, `tabr_runs`, P_TW11Nu); their starts and lengths are expressions in
`n, p, i` and the scalar vector `prmV` (`Rc`, `Rr`); every entry is a number of a wire of
`WL n p (i + 1)`, below its card, which is at most `100000 (33000 (n + p + 1))^3` (`cardWL_le`).
`npi_of_runs` concludes.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW11

open IBC IBC.LP IBC.LP.TW11 Elem Elem.GenQ NatW PrepGW PrepG

/-! ### The scalars as expressions -/

/-- `K₁`, `qQ`, `Kh`, `rCh`, `D`, `fieldDeg n`, `estar L`, `|EWXE|`, `|WRE 0|`, `|TPoolX|`, `∑ e_u`, `|LDtA|`,
`|PrepA|`, `i`. -/
def eK : Ex := sv 2
def eQ : Ex := sv 4
def eH : Ex := sv 5
def eR : Ex := sv 6
def eD : Ex := sv 3
def eNR : Ex := sv 9
def eE : Ex := sv 10
def eEw : Ex := sv 11
def eW0 : Ex := sv 12
def eTp : Ex := sv 13
def eS : Ex := sv 20
def eDt : Ex := sv 21
def ePr : Ex := sv 22
def eI : Ex := .v 2

/-- `|GW| = estar L + nR ∑ e_u`. -/
def eG : Ex := .add eE (.mul eNR eS)
/-- `KW = 2 q + 2 + β + Kh + 4 r + 8`, `β = D + 3`. -/
def eKW : Ex := .add (.add (.add (.add (.add (.mul (.c 2) eQ) (.c 2)) (.add eD (.c 3))) eH) (.mul (.c 4) eR)) (.c 8)
def eOE : Ex := .add eK eG
def eOCS : Ex := .add (.add (.add eOE eK) eK) (.c 1)
def eSWX : Ex := .add (.add eK (.add eKW eK)) (.add eQ (.add (.add (.c 1) eR) (.add (.c 1) (.c 1))))
def eORS : Ex := .add eOCS eSWX
def eOPrep : Ex := .add (.add (.mul (.add eI (.c 1)) eEw) eW0) (.add eTp eDt)

def scrRunsE (B K KW q r : Ex) : List (Ex × Ex) :=
  [(B, K), (.add B K, KW), (.add (.add B K) KW, K), (.add (.add (.add B K) KW) K, q),
    (.add (.add (.add (.add (.add B K) KW) K) q) (.add (.add (.c 1) r) (.c 1)), .c 1)]

def wswRunsE (B K KW q r : Ex) : List (Ex × Ex) :=
  [(.add (.add (.add (.add B K) KW) K) q, .c 1),
    (.add (.add (.add (.add (.add B K) KW) K) q) (.c 1), r),
    (.add (.add (.add (.add (.add B K) KW) K) q) (.add (.c 1) r), .c 1)]

/-- **The runs of `nuPcT`**, as expressions. -/
def Rc : List (Ex × Ex) :=
  [(eOE, eK), (.add eOE eK, eK), (.add (.add eOE eK) eK, .c 1)] ++ scrRunsE eOCS eK eKW eQ eR ++
    [(eOPrep, ePr)] ++ wswRunsE eOCS eK eKW eQ eR

/-- **The runs of `nuPrT`**, as expressions. -/
def Rr : List (Ex × Ex) :=
  [(.c 0, eK)] ++ scrRunsE eORS eK eKW eQ eR ++ [(eOPrep, ePr)] ++ wswRunsE eORS eK eKW eQ eR

/-! ### The expressions evaluate to the runs -/

section Eval

variable (n p i : ℕ)

theorem cardWRE_eq : ∀ i, Enum.card (WRE n p i) = i * Enum.card (EWXE n p) + Enum.card (WRE n p 0)
  | 0 => by simp
  | i + 1 => by
    show Enum.card (EWXE n p) + Enum.card (WRE n p i) = _
    rw [cardWRE_eq i]; ring

theorem gN_eq : gN n p = estar (Prm.L n p) + fieldDeg n * (eusL (Prm.L n p)).sum := by
  rw [gN, TNC.card_GW, TNC.eSF, eusL, TNA.list_sum_map_range]

theorem kwN_eq : kwN n p = 2 * Prm.qQ n p + 2 + (Prm.D n p + 3) + Prm.Kh n p + 4 * rCh n p + 8 :=
  TNC.card_KW ..

theorem colRuns_eq : colRuns n p i = Rc.map fun r => (r.1.ev (σE n p i), r.2.ev (σE n p i)) := by
  simp only [colRuns, oCS, oE, oPrep, prepN, gN_eq, kwN_eq, cardWRE_eq n p (i + 1)]
  rfl

theorem rowRuns_eq : rowRuns n p i = Rr.map fun r => (r.1.ev (σE n p i), r.2.ev (σE n p i)) := by
  simp only [rowRuns, oRS, swxN, oCS, oE, oPrep, prepN, gN_eq, kwN_eq, cardWRE_eq n p (i + 1)]
  rfl

theorem νc_lt (w) : νc n p i w < Enum.card (WL n p (i + 1)) := by
  unfold νc nuPc; exact num_lt _

theorem νr_lt (w) : νr n p i w < Enum.card (WL n p (i + 1)) := by
  unfold νr nuPr; exact num_lt _

end Eval

theorem cardWL_poly (n p i : ℕ) (hi : i ≤ Prm.J n) :
    Enum.card (WL n p (i + 1)) ≤ (100000 * 33000 ^ 3) * (n + p + 1) ^ 3 := by
  have := cardWL_le n p i hi
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **Iface3 `nuPcT_twin`.** -/
theorem nuPcT_twin : NPITwin fun n p i _ => nuPcT n p i :=
  npi_of_runs prmV_twin Rc (fun n p i => (Enum.labels (XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (MixW (Prm.K₁ n p) (Prm.K₁ n p))
      (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))).map (νc n p i))
    (by decide) (by decide) (fun n p i _ => by rw [tabc_runs, colRuns_eq])
    (fun n p i => Enum.card (WL n p (i + 1)))
    (fun n p i _ x hx => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx; exact νc_lt n p i w)
    _ _ cardWL_poly

/-- **Iface3 `nuPrT_twin`.** -/
theorem nuPrT_twin : NPITwin fun n p i _ => nuPrT n p i :=
  npi_of_runs prmV_twin Rr (fun n p i => (Enum.labels (XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Fin (Prm.K₁ n p))
      (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))).map (νr n p i))
    (by decide) (by decide) (fun n p i _ => by rw [tabr_runs, rowRuns_eq])
    (fun n p i => Enum.card (WL n p (i + 1)))
    (fun n p i _ x hx => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx; exact νr_lt n p i w)
    _ _ cardWL_poly

end TW11

end GenA2

end RS

end Refined

end LinearQuerySynthesis

