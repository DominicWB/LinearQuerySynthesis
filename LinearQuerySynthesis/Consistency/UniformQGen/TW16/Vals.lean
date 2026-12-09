import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.TrmIface
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.P_TW11Lab
import LinearQuerySynthesis.Elem.CountE

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* **`tsw_val`**: the numbered binary exchange `tswCX` of the terminal is the canonical exchange
 `swp0 d₀ K₁` numbered by `νS n p = νT n p ∘ swpG …` (`lbinSwapC_map` through `swp0_map`);
* **`tr_val`**: the numbered reflection `Explicit.trCX … neg` is the canonical port test
 `port0 d₀ nW K₁ neg` numbered by `νP n p = νT n p ∘ portG …` (`lportC_map` through `port0_map`);
* the two tables `swT n p`, `ptT n p` (`νS`, `νP` in the enumeration order of `SwpW K₁`,
 `PortW nW K₁`, the inputs of TwinLX's `swp0_twin`, `port0_twin`) in closed form: three runs each
 (`swT_eq`, `ptT_eq`), with the run starts and lengths as cards (`cTW`, `cPrep`, `cMix`, `cBs`,
 `cPt`) and these cards in closed form (`cMix_eq`, `nW_eq`, `cPt_eq`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL NatW TwinLX TW11 PrepGW

noncomputable section

section Gen

theorem encCz_zero (c : ECirc ℕ) : encCz 0 c = encC c := by
  simp [encCz, encC]

theorem num_equivFinE_symm {X : Type*} [Fintype X] [Enum X] (i : Fin (Fintype.card X)) :
    num ((Explicit.equivFinE X).symm i) = (i : ℕ) := by
  unfold num Explicit.equivFinE
  simp

end Gen

variable (n p : ℕ)

/-! ### The numberings -/

/-- The pool wires of the binary exchange among the terminal's wires. -/
def pbT : LX.LBsA (Prm.K₁ n p) ↪ TWqX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) :=
  ⟨fun a => .inr (tpBsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) a),
    fun a b e => by simpa using e⟩

/-- The pool wires of the port test among the terminal's wires. -/
def ppT : LX.LPtA (nWTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) ↪
    TWqX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) :=
  ⟨fun a => .inr (tpPtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) a),
    fun a b e => by simpa using e⟩

/-- **The numbering of the binary exchange's own wires** (`SwpW K₁`). -/
def νS : SwpW (Prm.K₁ n p) → ℕ :=
  νT n p ∘ swpG (ιOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
    (ιIdxTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
    (pbT n p)

/-- **The numbering of the port test's own wires** (`PortW nW K₁`). -/
def νP : PortW (nWTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) → ℕ :=
  νT n p ∘ portG (Explicit.ιWkX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
    (ιIdxTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
    (ppT n p)

/-- **The table of the binary exchange**: `νS` in the enumeration order of `SwpW K₁`. -/
def swT : List ℤ := encL ((Enum.labels (SwpW (Prm.K₁ n p))).map (νS n p))

/-- **The table of the port test**: `νP` in the enumeration order of `PortW nW K₁`. -/
def ptT : List ℤ :=
  encL ((Enum.labels (PortW (nWTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    (Prm.K₁ n p))).map (νP n p))

/-! ### The two values -/

/-- **The value of `TswLeaf`**: the canonical binary exchange numbered by `νS`. -/
theorem tsw_val :
    encC (ECirc.map (νT n p)
      (RS.tswCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
        (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (tpBsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))) =
      encCz 0 (ECirc.map (νS n p) (swp0 (Prm.d₀ n) (Prm.K₁ n p))) := by
  have e : RS.tswCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
      (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (tpBsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) =
      LX.lbinSwapC (Prm.d₀ n) (ιOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
          (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        (ιIdxTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
          (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        ιOutX_ne_ιIdxTX (pbT n p) := rfl
  rw [e, ← swp0_map (Prm.d₀ n) _ _ ιOutX_ne_ιIdxTX (pbT n p) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h), ECirc.map_map, encCz_zero]
  rfl

/-- **The value of `TrLeaf`**: the canonical port test numbered by `νP`. -/
theorem tr_val (neg : Bool) :
    encC (ECirc.map (νT n p)
      (Explicit.trCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
        (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (tpPtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) neg)) =
      encCz 0 (ECirc.map (νP n p)
        (port0 (Prm.d₀ n) (nWTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
          (Prm.K₁ n p) neg)) := by
  have e : Explicit.trCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
      (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (tpPtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) neg =
      LX.lportC (Prm.d₀ n) (Explicit.ιWkX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
          (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        (ιIdxTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
          (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        Explicit.ιWkX_ne_idx (ppT n p) neg := rfl
  rw [e, ← port0_map (Prm.d₀ n) _ _ Explicit.ιWkX_ne_idx (ppT n p) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) neg, ECirc.map_map, encCz_zero]
  rfl

/-! ### The cards -/

/-- The terminal wires. -/
def cTW : ℕ := Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))

/-- The preparation's part of the pool. -/
def cPrep : ℕ := Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))

/-- The tag exchange's part of the pool. -/
def cMix : ℕ := Enum.card (LX.LPMixA (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
  (Prm.K₁ n p) 0 (tLX (Prm.K₁ n p)))

/-- The binary exchange's part of the pool. -/
def cBs : ℕ := Enum.card (LX.LBsA (Prm.K₁ n p))

/-- The tested wires of the port test. -/
abbrev nW : ℕ := nWTX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)

/-- The port test's part of the pool. -/
def cPt : ℕ := Enum.card (LX.LPtA (nW n p) (Prm.K₁ n p))

theorem cMix_eq : cMix n p = (56 + 42 * (Prm.K₁ n p - (Prm.K₁ n p - 8))) * (Prm.K₁ n p + Prm.K₁ n p + 4) + 2 := by
  simp only [cMix, Enum.card_sum, Enum.card_fin, Enum.card_prod]
  simp only [pMixN, LX.lpMixWd, LX.lpMixG, tLX]
  have : min 8 (Prm.K₁ n p) = Prm.K₁ n p - (Prm.K₁ n p - 8) := by omega
  rw [this]
  show _ = _
  ring_nf
  omega

theorem cTW_eq : cTW n p = Prm.K₁ n p + nW n p := by
  show Prm.K₁ n p + _ = Prm.K₁ n p + Fintype.card _
  rw [Enum.card_eq]

theorem nW_eq : nW n p = cTW n p - Prm.K₁ n p := by
  rw [cTW_eq]; omega

theorem cPt_eq : cPt n p = 46 * cTW n p + 144 := by
  rw [cTW_eq]
  simp only [cPt, Enum.card_sum, Enum.card_fin, Enum.card_prod, Enum.card_unit]
  simp only [LX.lptG]
  omega

/-! ### The tables in closed form -/

theorem card_WRE0 : Enum.card (WRE n p 0) = cTW n p := rfl

theorem νT_inr (t : TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) :
    νT n p (Sum.inr t) = cTW n p + num t := by
  rw [show νT n p (Sum.inr t) = num (Sum.inr (Sum.inl (Sum.inl t)) : WL n p 0) from rfl, num_inr,
    num_inl, num_inl, card_WRE0]

/-- The start of the binary exchange's pool in the terminal's numbering. -/
def oBs : ℕ := cTW n p + (cPrep n p + cMix n p)

/-- The start of the port test's pool in the terminal's numbering. -/
def oPt : ℕ := cTW n p + (cPrep n p + (cMix n p + cBs n p))

theorem swT_eq : swT n p =
    encL (List.range' (Prm.K₁ n p) (Prm.K₁ n p) ++ List.range' 0 (Prm.K₁ n p) ++
      List.range' (oBs n p) (cBs n p)) := by
  unfold swT
  rw [show Enum.labels (SwpW (Prm.K₁ n p)) =
      (Enum.labels (Fin (Prm.K₁ n p) ⊕ Fin (Prm.K₁ n p))).map Sum.inl ++
        (Enum.labels (LX.LBsA (Prm.K₁ n p))).map Sum.inr from labels_sum,
    labels_sum (A := Fin (Prm.K₁ n p)) (B := Fin (Prm.K₁ n p)), labels_fin]
  simp only [List.map_append, List.map_map]
  rw [tab_fin_of (νS n p ∘ Sum.inl ∘ Sum.inl) (Prm.K₁ n p) (fun j => rfl),
    tab_fin_of (νS n p ∘ Sum.inl ∘ Sum.inr) 0 (fun j => by
      show (j : ℕ) = 0 + (j : ℕ)
      omega),
    tab_num_of (νS n p ∘ Sum.inr) (oBs n p) (fun a => by
      have e : (νS n p ∘ Sum.inr) a =
          νT n p (Sum.inr (tpBsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) a)) := rfl
      rw [e, νT_inr]
      have e2 : num (tpBsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) a) =
          cPrep n p + (cMix n p + num a) := by
        show num (Sum.inr (Sum.inr (Sum.inl a)) :
          TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) = _
        simp only [num_inr, num_inl]
        rfl
      rw [e2, show oBs n p = cTW n p + (cPrep n p + cMix n p) from rfl]
      omega)]
  rfl

theorem ptT_eq : ptT n p =
    encL (List.range' (Prm.K₁ n p) (nW n p) ++ List.range' 0 (Prm.K₁ n p) ++
      List.range' (oPt n p) (cPt n p)) := by
  unfold ptT
  rw [show Enum.labels (PortW (nW n p) (Prm.K₁ n p)) =
      (Enum.labels (Fin (nW n p) ⊕ Fin (Prm.K₁ n p))).map Sum.inl ++
        (Enum.labels (LX.LPtA (nW n p) (Prm.K₁ n p))).map Sum.inr from labels_sum,
    labels_sum (A := Fin (nW n p)) (B := Fin (Prm.K₁ n p)), labels_fin, labels_fin]
  simp only [List.map_append, List.map_map]
  rw [tab_fin_of (νP n p ∘ Sum.inl ∘ Sum.inl) (Prm.K₁ n p) (fun j => by
      show Prm.K₁ n p + num ((Explicit.equivFinE _).symm j) = Prm.K₁ n p + (j : ℕ)
      rw [num_equivFinE_symm]),
    tab_fin_of (νP n p ∘ Sum.inl ∘ Sum.inr) 0 (fun j => by
      show (j : ℕ) = 0 + (j : ℕ)
      omega),
    tab_num_of (νP n p ∘ Sum.inr) (oPt n p) (fun a => by
      have e : (νP n p ∘ Sum.inr) a =
          νT n p (Sum.inr (tpPtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) a)) := rfl
      rw [e, νT_inr]
      have e2 : num (tpPtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) a) =
          cPrep n p + (cMix n p + (cBs n p + num a)) := by
        show num (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))) :
          TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) = _
        simp only [num_inr, num_inl]
        rfl
      rw [e2, show oPt n p = cTW n p + (cPrep n p + (cMix n p + cBs n p)) from rfl]
      omega)]
  rfl

theorem swT_length : (swT n p).length = Prm.K₁ n p + Prm.K₁ n p + cBs n p := by
  rw [swT_eq]; simp only [encL, List.length_map, List.length_append, List.length_range']

theorem ptT_length : (ptT n p).length = nW n p + Prm.K₁ n p + cPt n p := by
  rw [ptT_eq]; simp only [encL, List.length_map, List.length_append, List.length_range']

end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
