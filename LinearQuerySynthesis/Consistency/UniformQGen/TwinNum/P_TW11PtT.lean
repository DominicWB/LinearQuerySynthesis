import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.P_TW11Pt
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.P_TW11NuT

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-!
`specC`, `specR`: `νc`, `νr` satisfy `NuSpec` (scratch at `oCS`, `oRS`; ancillas at `oPrep`). Each table's
runs (`pt*_eq`, e.g. `ptOff_eq` in `P_TW11Pt`) are expressions in the scalars (`Rpt* eB`, `eB = eOCS` or `eORS`), every entry
is a wire number of `WL n p (i + 1)` (`pt*_mem`, e.g. `ptOff_mem`); `tab_twin` concludes (through `npi_of_runs`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW11

open IBC IBC.LP IBC.LP.TW11 Elem Elem.GenQ NatW PrepGW PrepG TwinRC TwinLX LX CopyW

/-! ### The two numberings satisfy `NuSpec` -/

theorem specC (n p i : ℕ) :
    NuSpec (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (MixW (Prm.K₁ n p) (Prm.K₁ n p))
      (νc n p i) (oCS n p) (oPrep n p i) where
  lab j := νc_w1 n p i j
  rcd j := νc_w2 n p i j
  pad j := νc_w3 n p i j
  off j := νc_o n p i j
  flag u := νc_f n p i u
  br u := νc_b n p i u
  int j := νc_g n p i j
  fail u := νc_c n p i u
  pool a := νc_a n p i a

theorem specR (n p i : ℕ) :
    NuSpec (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Fin (Prm.K₁ n p))
      (νr n p i) (oRS n p) (oPrep n p i) where
  lab j := νr_w1 n p i j
  rcd j := νr_w2 n p i j
  pad j := νr_w3 n p i j
  off j := νr_o n p i j
  flag u := νr_f n p i u
  br u := νr_b n p i u
  int j := νr_g n p i j
  fail u := νr_c n p i u
  pool a := νr_a n p i a

/-! ### Every entry is a number of a wire -/

section Mem

variable {K q Kh r β : ℕ} {WT : Type} [Fintype WT] [DecidableEq WT]
  {ν : XWg K q Kh r β WT (PrepA K q Kh r β) → ℕ}

/-- A table whose entries are values of `ν`. -/
def NuTab (ν : XWg K q Kh r β WT (PrepA K q Kh r β) → ℕ) (t : List ℤ) : Prop := ∀ z ∈ t, ∃ w, z = (ν w : ℤ)

macro "tw11_memF" : tactic => `(tactic| (
    intro z hz
    obtain ⟨x, hx, e1⟩ := List.mem_map.1 hz
    obtain ⟨j, e2⟩ := List.mem_ofFn.1 hx
    exact ⟨_, e1.symm.trans (congrArg (fun y : ℕ => (y : ℤ)) e2.symm)⟩))

macro "tw11_memR" : tactic => `(tactic| (
    intro z hz
    obtain ⟨x, hx, e1⟩ := List.mem_map.1 hz
    obtain ⟨i, _, hx2⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, _, e2⟩ := List.mem_map.1 hx2
    exact ⟨_, e1.symm.trans (congrArg (fun y : ℕ => (y : ℤ)) e2.symm)⟩))

macro "tw11_memL" : tactic => `(tactic| (
    intro z hz
    obtain ⟨x, hx, e1⟩ := List.mem_map.1 hz
    obtain ⟨a, _, e2⟩ := List.mem_map.1 hx
    exact ⟨_, e1.symm.trans (congrArg (fun y : ℕ => (y : ℤ)) e2.symm)⟩))

theorem ptOff_mem : NuTab ν (ptOff K q Kh r β WT ν) := by unfold ptOff; tw11_memF
theorem ptTgL_mem : NuTab ν (ptTgL K q Kh r β WT ν) := by unfold ptTgL; tw11_memF
theorem ptTgP_mem : NuTab ν (ptTgP K q Kh r β WT ν) := by unfold ptTgP; tw11_memF
theorem ptSub_mem : NuTab ν (ptSub K q Kh r β WT ν) := by unfold ptSub; tw11_memL
theorem ptXor_mem : NuTab ν (ptXor K q Kh r β WT ν) := by unfold ptXor; tw11_memL
theorem ptCrD_mem : NuTab ν (ptCrD K q Kh r β WT ν) := by unfold ptCrD; tw11_memF
theorem ptCrP_mem : NuTab ν (ptCrP K q Kh r β WT ν) := by unfold ptCrP; tw11_memR
theorem ptCrW_mem : NuTab ν (ptCrW K q Kh r β WT ν) := by unfold ptCrW; tw11_memF
theorem ptPo_mem : NuTab ν (ptPo K q Kh r β WT ν) := by unfold ptPo; tw11_memF
theorem ptPhD_mem : NuTab ν (ptPhD K q Kh r β WT ν) := by unfold ptPhD; tw11_memF
theorem ptPhP_mem : NuTab ν (ptPhP K q Kh r β WT ν) := by unfold ptPhP; tw11_memR
theorem ptPhW_mem : NuTab ν (ptPhW K q Kh r β WT ν) := by unfold ptPhW; tw11_memF
theorem ptRwC_mem : NuTab ν (ptRwC K q Kh r β WT ν) := by unfold ptRwC tblC; tw11_memF
theorem ptRwG_mem : NuTab ν (ptRwG K q Kh r β WT ν) := by unfold ptRwG tblG; tw11_memF
theorem ptNiD_mem : NuTab ν (ptNiD K q Kh r β WT ν) := by unfold ptNiD; tw11_memF
theorem ptNiP_mem : NuTab ν (ptNiP K q Kh r β WT ν) := by unfold ptNiP; tw11_memR
theorem ptNiW_mem : NuTab ν (ptNiW K q Kh r β WT ν) := by unfold ptNiW; tw11_memF
theorem ptRuD_mem : NuTab ν (ptRuD K q Kh r β WT ν) := by unfold ptRuD; tw11_memF
theorem ptRuP_mem : NuTab ν (ptRuP K q Kh r β WT ν) := by unfold ptRuP; tw11_memR
theorem ptRuW_mem : NuTab ν (ptRuW K q Kh r β WT ν) := by unfold ptRuW; tw11_memF
theorem ptScal_mem : NuTab ν (ptScal K q Kh r β WT ν) := by
  intro z hz
  unfold ptScal at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

end Mem

/-! ### The generic table twin -/

theorem npi_congr {v v' : (n p i : ℕ) → i ≤ Prm.J n → List ℤ} (h : NPITwin v)
    (e : ∀ n p i hi, v n p i hi = v' n p i hi) : NPITwin v' := by
  obtain ⟨T, C, j, hT⟩ := h
  exact ⟨T, C, j, fun n p i hi => (hT n p i hi).mono (fun _ _ _ h => h) (fun _ _ _ _ => e n p i hi)
    (fun _ => le_rfl) (fun _ => le_rfl)⟩

/-- **A table of runs whose entries are wire numbers of stage `i + 1` is an `NPITwin`.** -/
theorem tab_twin (R : List (Ex × Ex)) (f : ℕ → ℕ → ℕ → List ℤ)
    (hleaf : ∀ r ∈ R, ∀ j ∈ r.1.leaves ++ r.2.leaves, LeafOK j)
    (hlit : ∀ r ∈ R, r.1.lit ≤ 255 ∧ r.2.lit ≤ 255)
    (hval : ∀ n p i, i ≤ Prm.J n →
      f n p i = encL (runsN (R.map fun r => (r.1.ev (σE n p i), r.2.ev (σE n p i)))))
    (hlt : ∀ n p i, i ≤ Prm.J n → ∀ z ∈ f n p i, ∃ x : ℕ, z = (x : ℤ) ∧ x < Enum.card (WL n p (i + 1))) :
    NPITwin (fun n p i _ => f n p i) := by
  refine npi_congr (npi_of_runs prmV_twin R (fun n p i => runsN (R.map fun r => (r.1.ev (σE n p i), r.2.ev (σE n p i))))
    hleaf hlit (fun _ _ _ _ => rfl) (fun n p i => Enum.card (WL n p (i + 1))) (fun n p i hi x hx => ?_)
    _ _ cardWL_poly) (fun n p i hi => (hval n p i hi).symm)
  obtain ⟨y, hy, hlt'⟩ := hlt n p i hi (x : ℤ) (by rw [hval n p i hi]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
  have : x = y := by exact_mod_cast hy
  rw [this]; exact hlt'

theorem memC {t : ℕ → ℕ → ℕ → List ℤ} (h : ∀ n p i, NuTab (νc n p i) (t n p i)) :
    ∀ n p i, i ≤ Prm.J n → ∀ z ∈ t n p i, ∃ x : ℕ, z = (x : ℤ) ∧ x < Enum.card (WL n p (i + 1)) := by
  intro n p i _ z hz
  obtain ⟨w, rfl⟩ := h n p i z hz
  exact ⟨_, rfl, νc_lt n p i w⟩

theorem memR {t : ℕ → ℕ → ℕ → List ℤ} (h : ∀ n p i, NuTab (νr n p i) (t n p i)) :
    ∀ n p i, i ≤ Prm.J n → ∀ z ∈ t n p i, ∃ x : ℕ, z = (x : ℤ) ∧ x < Enum.card (WL n p (i + 1)) := by
  intro n p i _ z hz
  obtain ⟨w, rfl⟩ := h n p i z hz
  exact ⟨_, rfl, νr_lt n p i w⟩

/-! ### The runs as expressions -/

local infixl:65 " +ₑ " => Ex.add
local infixl:70 " *ₑ " => Ex.mul
local infixl:65 " -ₑ " => Ex.sub
local notation "ℓ" k => Ex.c k

def eKR : Ex := (eQ +ₑ ℓ 1) +ₑ ((eQ +ₑ ℓ 1) +ₑ (eD +ₑ ℓ 3))
def eCOff : Ex := eKR +ₑ eH
def egPh : Ex := (ℓ 2) +ₑ (ℓ 48) *ₑ (eR +ₑ ℓ 4)
def ecrWd : Ex := (ℓ 2) *ₑ eQ +ₑ (ℓ 2) *ₑ eR +ₑ ℓ 7
def egCr : Ex := (ℓ 2) +ₑ (ℓ 100) *ₑ ecrWd
def egNι : Ex := (ℓ 2) +ₑ (ℓ 13) *ₑ ((eQ +ₑ (eR +ₑ ℓ 2) +ₑ ℓ 1) +ₑ ℓ 2)
def egNυ : Ex := (ℓ 2) +ₑ (ℓ 20) *ₑ (((eR +ₑ ℓ 2) +ₑ ℓ 1) +ₑ ℓ 2)
def ew1 : Ex := ((eQ +ₑ (eR +ₑ ℓ 2) +ₑ ℓ 1) +ₑ ℓ 2) -ₑ (eQ +ₑ (eR +ₑ ℓ 2) +ₑ ℓ 1)
def ew2 : Ex := (((eR +ₑ ℓ 2) +ₑ ℓ 1) +ₑ ℓ 2) -ₑ ((eR +ₑ ℓ 2) +ₑ ℓ 1)
def ewPh : Ex := (eR +ₑ ℓ 4) -ₑ (eR +ₑ ℓ 2)
def ewCr : Ex := ecrWd -ₑ ((ℓ 2) *ₑ eQ +ₑ (ℓ 2) *ₑ eR +ₑ ℓ 5)
def e9r : Ex := (ℓ 9) *ₑ eR +ₑ ℓ 11
def e2r4 : Ex := (ℓ 2) *ₑ eR +ₑ ℓ 4
def eGPA : Ex := e9r +ₑ (e2r4 +ₑ ((ℓ 2) *ₑ ewPh +ₑ (egPh +ₑ ((ℓ 1) *ₑ ewCr +ₑ egCr))))
def eRPA : Ex := ((ℓ 1) *ₑ ew1 +ₑ egNι) +ₑ (((ℓ 1) *ₑ ew2 +ₑ egNυ) +ₑ ℓ 1)
def eSUB : Ex := (ℓ 2) *ₑ eQ +ₑ ((ℓ 2) *ₑ ((eQ +ₑ ℓ 3) -ₑ eQ) +ₑ ((ℓ 2) +ₑ (ℓ 12) *ₑ (eQ +ₑ ℓ 3)))
def eXOR : Ex := ePr -ₑ (eGPA +ₑ (eRPA +ₑ eSUB))

/-- `B + K + KW + K`, the offset's start. -/
def eO1 (eB : Ex) : Ex := eB +ₑ eK +ₑ eKW +ₑ eK
def eWp (eB : Ex) : Ex := eO1 eB +ₑ eQ
def eFp (eB : Ex) : Ex := eWp eB +ₑ ((ℓ 1) +ₑ eR +ₑ ℓ 1)

def RptOff (eB : Ex) : List (Ex × Ex) := [(eO1 eB, eQ)]
def RptTgL (eB : Ex) : List (Ex × Ex) := [(eB, eK), (eB +ₑ eK, eKW)]
def RptTgP (eB : Ex) : List (Ex × Ex) := [(eB +ₑ eK +ₑ eKW, eK), (eB +ₑ eK, eKW)]
def RptSub (eB : Ex) : List (Ex × Ex) :=
  [(eB +ₑ eK, eQ), (eO1 eB, eQ), (eOPrep +ₑ (eGPA +ₑ (eRPA +ₑ eXOR)), eSUB)]
def RptXor (eB : Ex) : List (Ex × Ex) :=
  [(eB +ₑ eK +ₑ eKR, eH), (eO1 eB, eQ), (eOPrep +ₑ (eGPA +ₑ eRPA), eXOR)]
def RptCrD (eB : Ex) : List (Ex × Ex) :=
  [(eB +ₑ eK +ₑ (eQ +ₑ ℓ 1), eQ +ₑ ℓ 1), (eO1 eB, eQ), (eB +ₑ eK +ₑ eCOff, e2r4)]
def RptCrP : List (Ex × Ex) := [(eOPrep +ₑ (e9r +ₑ (e2r4 +ₑ ((ℓ 2) *ₑ ewPh +ₑ egPh))), (ℓ 1) *ₑ ewCr)]
def RptCrW : List (Ex × Ex) :=
  [(eOPrep +ₑ (e9r +ₑ (e2r4 +ₑ ((ℓ 2) *ₑ ewPh +ₑ (egPh +ₑ (ℓ 1) *ₑ ewCr)))), egCr)]
def RptPo : List (Ex × Ex) := [(eOPrep +ₑ e9r, e2r4)]
def RptPhD (eB : Ex) : List (Ex × Ex) := [(eB +ₑ eK +ₑ (eCOff +ₑ (ℓ 2) *ₑ (eR +ₑ ℓ 2)), e2r4)]
def RptPhP : List (Ex × Ex) := [(eOPrep +ₑ (e9r +ₑ e2r4), (ℓ 2) *ₑ ewPh)]
def RptPhW : List (Ex × Ex) := [(eOPrep +ₑ (e9r +ₑ (e2r4 +ₑ (ℓ 2) *ₑ ewPh)), egPh)]
def RptRwC (eB : Ex) : List (Ex × Ex) := [(eOPrep +ₑ e9r, e2r4), (eFp eB, ℓ 1)]
def RptRwG (eB : Ex) : List (Ex × Ex) :=
  [(eWp eB, ℓ 1), (eWp eB +ₑ ℓ 1, eR), (eWp eB +ₑ ((ℓ 1) +ₑ eR), ℓ 1), (eOPrep, e9r)]
def RptNiD (eB : Ex) : List (Ex × Ex) :=
  [(eO1 eB, eQ), (eWp eB, ℓ 1), (eWp eB +ₑ ℓ 1, eR), (eWp eB +ₑ ((ℓ 1) +ₑ eR), ℓ 1), (eFp eB, ℓ 1)]
def RptNiP : List (Ex × Ex) := [(eOPrep +ₑ eGPA, (ℓ 1) *ₑ ew1)]
def RptNiW : List (Ex × Ex) := [(eOPrep +ₑ (eGPA +ₑ (ℓ 1) *ₑ ew1), egNι)]
def RptRuD (eB : Ex) : List (Ex × Ex) :=
  [(eWp eB, ℓ 1), (eWp eB +ₑ ℓ 1, eR), (eWp eB +ₑ ((ℓ 1) +ₑ eR), ℓ 1), (eFp eB, ℓ 1)]
def RptRuP : List (Ex × Ex) := [(eOPrep +ₑ (eGPA +ₑ ((ℓ 1) *ₑ ew1 +ₑ egNι)), (ℓ 1) *ₑ ew2)]
def RptRuW : List (Ex × Ex) := [(eOPrep +ₑ (eGPA +ₑ ((ℓ 1) *ₑ ew1 +ₑ egNι +ₑ (ℓ 1) *ₑ ew2)), egNυ)]
def RptScal (eB : Ex) : List (Ex × Ex) :=
  [(eFp eB, ℓ 1), (eOPrep +ₑ (eGPA +ₑ ((ℓ 1) *ₑ ew1 +ₑ egNι +ₑ ((ℓ 1) *ₑ ew2 +ₑ egNυ))), ℓ 1), (eFp eB, ℓ 1)]

/-! ### Normalising the runs -/

section Norm

variable (n p : ℕ)

theorem KW_eq : CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) =
    2 * Prm.qQ n p + 2 + (Prm.D n p + 3) + Prm.Kh n p + 4 * rCh n p + 8 := TNC.card_KW ..

theorem cardWRE_succ (i : ℕ) : Enum.card (WRE n p (i + 1)) =
    (i + 1) * Enum.card (EWXE n p) + Enum.card (WRE n p 0) := cardWRE_eq n p (i + 1)

theorem cardX_eq (K q Kh r β : ℕ) : Enum.card (LHh.LXorA (ppW K q Kh r β)) =
    Enum.card (PrepA K q Kh r β) - (Enum.card (GPA q r) + (Enum.card (RPA q r) + Enum.card (PSubWA q))) := by
  have : Enum.card (PrepA K q Kh r β) =
      Enum.card (GPA q r) + (Enum.card (RPA q r) + (Enum.card (LHh.LXorA (ppW K q Kh r β)) +
        Enum.card (PSubWA q))) := rfl
  omega

end Norm

/-- Normalise a run list of a table to its expressions: unfold the starts, rewrite `|GW|`, `KW`,
`|WRE (i + 1)|`, `|LXorA|`, then compare definitionally. -/
macro "tw11_norm" : tactic => `(tactic| (
    simp only [oCS, oE, oRS, swxN, oPrep, prepN, gN_eq, KW_eq, cardWRE_succ, cardX_eq, fpos, wpos]
    rfl))

/-! ### The twins -/

/-- **Iface4 `ptOff_twin`.** -/
theorem ptOff_twin : tabsOfQ ptOff :=
  ⟨tab_twin (RptOff eOCS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptOff_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptOff_mem),
    tab_twin (RptOff eORS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptOff_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptOff_mem)⟩

/-- **Iface4 `ptTgL_twin`.** -/
theorem ptTgL_twin : tabsOfQ ptTgL :=
  ⟨tab_twin (RptTgL eOCS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptTgL_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptTgL_mem),
    tab_twin (RptTgL eORS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptTgL_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptTgL_mem)⟩

/-- **Iface4 `ptTgP_twin`.** -/
theorem ptTgP_twin : tabsOfQ ptTgP :=
  ⟨tab_twin (RptTgP eOCS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptTgP_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptTgP_mem),
    tab_twin (RptTgP eORS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptTgP_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptTgP_mem)⟩

/-- **Iface4 `ptSub_twin`.** -/
theorem ptSub_twin : tabsOfQ ptSub :=
  ⟨tab_twin (RptSub eOCS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptSub_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptSub_mem),
    tab_twin (RptSub eORS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptSub_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptSub_mem)⟩

/-- **Iface4 `ptXor_twin`.** -/
theorem ptXor_twin : tabsOfQ ptXor :=
  ⟨tab_twin (RptXor eOCS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptXor_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptXor_mem),
    tab_twin (RptXor eORS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptXor_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptXor_mem)⟩

/-- **Iface4 `ptCrD_twin`.** -/
theorem ptCrD_twin : tabsOfQ ptCrD :=
  ⟨tab_twin (RptCrD eOCS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptCrD_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptCrD_mem),
    tab_twin (RptCrD eORS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptCrD_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptCrD_mem)⟩

/-- **Iface4 `ptCrP_twin`.** -/
theorem ptCrP_twin : tabsOfQ ptCrP :=
  ⟨tab_twin RptCrP _ (by decide) (by decide)
      (fun n p i _ => by rw [ptCrP_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptCrP_mem),
    tab_twin RptCrP _ (by decide) (by decide)
      (fun n p i _ => by rw [ptCrP_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptCrP_mem)⟩

/-- **Iface4 `ptCrW_twin`.** -/
theorem ptCrW_twin : tabsOfQ ptCrW :=
  ⟨tab_twin RptCrW _ (by decide) (by decide)
      (fun n p i _ => by rw [ptCrW_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptCrW_mem),
    tab_twin RptCrW _ (by decide) (by decide)
      (fun n p i _ => by rw [ptCrW_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptCrW_mem)⟩

/-- **Iface4 `ptPo_twin`.** -/
theorem ptPo_twin : tabsOfQ ptPo :=
  ⟨tab_twin RptPo _ (by decide) (by decide)
      (fun n p i _ => by rw [ptPo_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptPo_mem),
    tab_twin RptPo _ (by decide) (by decide)
      (fun n p i _ => by rw [ptPo_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptPo_mem)⟩

/-- **Iface4 `ptPhD_twin`.** -/
theorem ptPhD_twin : tabsOfQ ptPhD :=
  ⟨tab_twin (RptPhD eOCS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptPhD_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptPhD_mem),
    tab_twin (RptPhD eORS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptPhD_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptPhD_mem)⟩

/-- **Iface4 `ptPhP_twin`.** -/
theorem ptPhP_twin : tabsOfQ ptPhP :=
  ⟨tab_twin RptPhP _ (by decide) (by decide)
      (fun n p i _ => by rw [ptPhP_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptPhP_mem),
    tab_twin RptPhP _ (by decide) (by decide)
      (fun n p i _ => by rw [ptPhP_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptPhP_mem)⟩

/-- **Iface4 `ptPhW_twin`.** -/
theorem ptPhW_twin : tabsOfQ ptPhW :=
  ⟨tab_twin RptPhW _ (by decide) (by decide)
      (fun n p i _ => by rw [ptPhW_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptPhW_mem),
    tab_twin RptPhW _ (by decide) (by decide)
      (fun n p i _ => by rw [ptPhW_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptPhW_mem)⟩

/-- **Iface4 `ptRwC_twin`.** -/
theorem ptRwC_twin : tabsOfQ ptRwC :=
  ⟨tab_twin (RptRwC eOCS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptRwC_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptRwC_mem),
    tab_twin (RptRwC eORS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptRwC_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptRwC_mem)⟩

/-- **Iface4 `ptRwG_twin`.** -/
theorem ptRwG_twin : tabsOfQ ptRwG :=
  ⟨tab_twin (RptRwG eOCS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptRwG_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptRwG_mem),
    tab_twin (RptRwG eORS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptRwG_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptRwG_mem)⟩

/-- **Iface4 `ptNiD_twin`.** -/
theorem ptNiD_twin : tabsOfQ ptNiD :=
  ⟨tab_twin (RptNiD eOCS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptNiD_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptNiD_mem),
    tab_twin (RptNiD eORS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptNiD_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptNiD_mem)⟩

/-- **Iface4 `ptNiP_twin`.** -/
theorem ptNiP_twin : tabsOfQ ptNiP :=
  ⟨tab_twin RptNiP _ (by decide) (by decide)
      (fun n p i _ => by rw [ptNiP_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptNiP_mem),
    tab_twin RptNiP _ (by decide) (by decide)
      (fun n p i _ => by rw [ptNiP_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptNiP_mem)⟩

/-- **Iface4 `ptNiW_twin`.** -/
theorem ptNiW_twin : tabsOfQ ptNiW :=
  ⟨tab_twin RptNiW _ (by decide) (by decide)
      (fun n p i _ => by rw [ptNiW_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptNiW_mem),
    tab_twin RptNiW _ (by decide) (by decide)
      (fun n p i _ => by rw [ptNiW_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptNiW_mem)⟩

/-- **Iface4 `ptRuD_twin`.** -/
theorem ptRuD_twin : tabsOfQ ptRuD :=
  ⟨tab_twin (RptRuD eOCS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptRuD_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptRuD_mem),
    tab_twin (RptRuD eORS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptRuD_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptRuD_mem)⟩

/-- **Iface4 `ptRuP_twin`.** -/
theorem ptRuP_twin : tabsOfQ ptRuP :=
  ⟨tab_twin RptRuP _ (by decide) (by decide)
      (fun n p i _ => by rw [ptRuP_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptRuP_mem),
    tab_twin RptRuP _ (by decide) (by decide)
      (fun n p i _ => by rw [ptRuP_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptRuP_mem)⟩

/-- **Iface4 `ptRuW_twin`.** -/
theorem ptRuW_twin : tabsOfQ ptRuW :=
  ⟨tab_twin RptRuW _ (by decide) (by decide)
      (fun n p i _ => by rw [ptRuW_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptRuW_mem),
    tab_twin RptRuW _ (by decide) (by decide)
      (fun n p i _ => by rw [ptRuW_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptRuW_mem)⟩

/-- **Iface4 `ptScal_twin`.** -/
theorem ptScal_twin : tabsOfQ ptScal :=
  ⟨tab_twin (RptScal eOCS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptScal_eq (specC n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memC fun _ _ _ => ptScal_mem),
    tab_twin (RptScal eORS) _ (by decide) (by decide)
      (fun n p i _ => by rw [ptScal_eq (specR n p i)]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm)
      (memR fun _ _ _ => ptScal_mem)⟩

end TW11

end GenA2

end RS

end Refined

end LinearQuerySynthesis

