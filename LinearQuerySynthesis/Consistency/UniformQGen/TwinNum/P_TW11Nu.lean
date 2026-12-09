import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Iface4D
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.P_TW11Lab

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-!
`νc n p i w`, `νr n p i w` for every constructor of the preparation's wires
`XWg … WT (PrepA …) = ((PW WT pp ⊕ PrepA) ⊕ WSW r)`, as a start plus a local index, and the two
tables `nuPcT`, `nuPrT` as runs (`colRuns`, `rowRuns`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW11

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW PrepG

/-! ### The labels of the preparation's wires -/

theorem labels_XW (WT : Type) [Enum WT] (pp : PPar) (P : Type) [Enum P] (r : ℕ) :
    Enum.labels (XW WT pp P r) =
      (Enum.labels WT).map (fun w => Sum.inl (Sum.inl (Sum.inl (Sum.inl w)))) ++
      ((List.finRange pp.K₁).map (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl j))))) ++
      ((List.finRange pp.KW).map (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))))) ++
      ((List.finRange pp.K₁).map (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr j)))))) ++
      ((List.finRange pp.q).map (fun j => Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))) ++
      ((List.finRange 1).map (fun j => Sum.inl (Sum.inl (Sum.inr (Sum.inr j)))) ++
      ((Enum.labels P).map (fun a => Sum.inl (Sum.inr a)) ++
      ((List.finRange 1).map (fun j => Sum.inr (Sum.inl (Sum.inl j))) ++
      ((List.finRange r).map (fun j => Sum.inr (Sum.inl (Sum.inr j))) ++
      (List.finRange 1).map (fun j => Sum.inr (Sum.inr j)))))))))) := by
  simp only [XW, PW, WSW, labels_sum, labels_fin, List.map_append, List.map_map, List.append_assoc,
    Function.comp_def]

theorem labels_MixW (mX mY : ℕ) :
    Enum.labels (MixW mX mY) =
      (List.finRange mX).map (fun j => Sum.inl (Sum.inl j)) ++
      ((List.finRange mY).map (fun j => Sum.inl (Sum.inr j)) ++ (List.finRange 1).map Sum.inr) := by
  simp only [MixW, labels_sum, labels_fin, List.map_append, List.map_map, List.append_assoc,
    Function.comp_def]

/-! ### Offsets -/

section Off

variable (n p : ℕ)

/-- The grid wires' card. -/
noncomputable abbrev gN : ℕ := Enum.card (GridQ.GW (Prm.L n p) (fieldDeg n))

/-- The record width. -/
abbrev kwN : ℕ := CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)

/-- The start of the degree wires. -/
noncomputable abbrev oE : ℕ := Prm.K₁ n p + gN n p

/-- The start of the column scratch. -/
noncomputable abbrev oCS : ℕ := oE n p + Prm.K₁ n p + Prm.K₁ n p + 1

/-- The card of a scratch. -/
abbrev swxN : ℕ := Prm.K₁ n p + (kwN n p + Prm.K₁ n p) + (Prm.qQ n p + (1 + rCh n p + (1 + 1)))

/-- The start of the row scratch. -/
noncomputable abbrev oRS : ℕ := oCS n p + swxN n p

/-- The start of the preparation's ancillas in `WL n p (i + 1)`. -/
noncomputable abbrev oPrep (i : ℕ) : ℕ :=
  Enum.card (WRE n p (i + 1)) +
    (Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) +
      Enum.card (LX.LDtA (estar (Prm.L n p)) (Prm.K₁ n p)))

/-- The card of the preparation's ancillas. -/
noncomputable abbrev prepN : ℕ :=
  Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))

/-- The runs of a scratch at `B`: the words, the offset and the flag. -/
def scrRuns (B K KW q r : ℕ) : List (ℕ × ℕ) :=
  [(B, K), (B + K, KW), (B + K + KW, K), (B + K + KW + K, q), (B + K + KW + K + q + (1 + r + 1), 1)]

/-- The runs of a scratch at `B`: the workspace (branch bit, integer, failure bit). -/
def wswRuns (B K KW q r : ℕ) : List (ℕ × ℕ) :=
  [(B + K + KW + K + q, 1), (B + K + KW + K + q + 1, r), (B + K + KW + K + q + (1 + r), 1)]

/-- **The runs of `nuPcT`.** -/
noncomputable def colRuns (i : ℕ) : List (ℕ × ℕ) :=
  [(oE n p, Prm.K₁ n p), (oE n p + Prm.K₁ n p, Prm.K₁ n p), (oE n p + Prm.K₁ n p + Prm.K₁ n p, 1)] ++
    scrRuns (oCS n p) (Prm.K₁ n p) (kwN n p) (Prm.qQ n p) (rCh n p) ++
    [(oPrep n p i, prepN n p)] ++ wswRuns (oCS n p) (Prm.K₁ n p) (kwN n p) (Prm.qQ n p) (rCh n p)

/-- **The runs of `nuPrT`.** -/
noncomputable def rowRuns (i : ℕ) : List (ℕ × ℕ) :=
  [(0, Prm.K₁ n p)] ++ scrRuns (oRS n p) (Prm.K₁ n p) (kwN n p) (Prm.qQ n p) (rCh n p) ++
    [(oPrep n p i, prepN n p)] ++ wswRuns (oRS n p) (Prm.K₁ n p) (kwN n p) (Prm.qQ n p) (rCh n p)

end Off

/-! ### `νc` pointwise -/

section Col

variable (n p i : ℕ)

theorem νc_d1 (j : Fin (Prm.K₁ n p)) :
    νc n p i (.inl (.inl (.inl (.inl (.inl (.inl j)))))) = oE n p + j := by
  have e : νc n p i (.inl (.inl (.inl (.inl (.inl (.inl j)))))) = Prm.K₁ n p + (gN n p + j) := rfl
  rw [e]; simp only [oE, oCS, oRS, swxN, oPrep] at *; omega

theorem νc_d2 (j : Fin (Prm.K₁ n p)) :
    νc n p i (.inl (.inl (.inl (.inl (.inl (.inr j)))))) = oE n p + Prm.K₁ n p + j := by
  have e : νc n p i (.inl (.inl (.inl (.inl (.inl (.inr j)))))) =
      Prm.K₁ n p + (gN n p + (Prm.K₁ n p + j)) := rfl
  rw [e]; simp only [oE, oCS, oRS, swxN, oPrep] at *; omega

theorem νc_d3 (u : Fin 1) :
    νc n p i (.inl (.inl (.inl (.inl (.inr u))))) = oE n p + Prm.K₁ n p + Prm.K₁ n p + (u : ℕ) := by
  have e : νc n p i (.inl (.inl (.inl (.inl (.inr u))))) =
      Prm.K₁ n p + ((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) + 0) := rfl
  rw [e, Fin.fin_one_eq_zero u]; simp only [Fin.val_zero, oE, oCS, oRS, swxN] at *; omega

theorem νc_w1 (j : Fin (Prm.K₁ n p)) :
    νc n p i (.inl (.inl (.inl (.inr (.inl j))))) = oCS n p + j := by
  have e : νc n p i (.inl (.inl (.inl (.inr (.inl j))))) =
      Prm.K₁ n p + ((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) + (1 + j)) := rfl
  rw [e]; simp only [oE, oCS, oRS, swxN, oPrep] at *; omega

theorem νc_w2 (j : Fin (kwN n p)) :
    νc n p i (.inl (.inl (.inl (.inr (.inr (.inl j)))))) = oCS n p + Prm.K₁ n p + j := by
  have e : νc n p i (.inl (.inl (.inl (.inr (.inr (.inl j)))))) =
      Prm.K₁ n p + ((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) + (1 + (Prm.K₁ n p + j))) := rfl
  rw [e]; simp only [oE, oCS, oRS, swxN, oPrep] at *; omega

theorem νc_w3 (j : Fin (Prm.K₁ n p)) :
    νc n p i (.inl (.inl (.inl (.inr (.inr (.inr j)))))) = oCS n p + Prm.K₁ n p + kwN n p + j := by
  have e : νc n p i (.inl (.inl (.inl (.inr (.inr (.inr j)))))) =
      Prm.K₁ n p + ((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) +
        (1 + (Prm.K₁ n p + (kwN n p + j)))) := rfl
  rw [e]; simp only [oE, oCS, oRS, swxN, oPrep] at *; omega

theorem νc_o (j : Fin (Prm.qQ n p)) :
    νc n p i (.inl (.inl (.inr (.inl j)))) = oCS n p + Prm.K₁ n p + kwN n p + Prm.K₁ n p + j := by
  have e : νc n p i (.inl (.inl (.inr (.inl j)))) =
      Prm.K₁ n p + ((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) +
        (1 + ((Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + j))) := rfl
  rw [e]; simp only [oE, oCS, oRS, swxN, oPrep] at *; omega

theorem νc_f (u : Fin 1) :
    νc n p i (.inl (.inl (.inr (.inr u)))) =
      oCS n p + Prm.K₁ n p + kwN n p + Prm.K₁ n p + Prm.qQ n p + (1 + rCh n p + 1) + (u : ℕ) := by
  have e : νc n p i (.inl (.inl (.inr (.inr u)))) =
      Prm.K₁ n p + ((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) +
        (1 + ((Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (Prm.qQ n p + ((1 + rCh n p) + (1 + 0)))))) := rfl
  rw [e, Fin.fin_one_eq_zero u]; simp only [Fin.val_zero, oE, oCS, oRS, swxN] at *; omega

theorem νc_a (a : PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) :
    νc n p i (.inl (.inr a)) = oPrep n p i + num a := by
  have e1 : νc n p i (.inl (.inr a)) =
      num (Sum.inr (Sum.inl (pxPr (ιSE n p) a)) : WL n p (i + 1)) := rfl
  rw [e1]
  simp only [num_inr, num_inl, pxPr, ιSE, Function.Embedding.coeFn_mk, oPrep]
  omega

theorem νc_b (u : Fin 1) :
    νc n p i (.inr (.inl (.inl u))) = oCS n p + Prm.K₁ n p + kwN n p + Prm.K₁ n p + Prm.qQ n p + (u : ℕ) := by
  have e : νc n p i (.inr (.inl (.inl u))) =
      Prm.K₁ n p + ((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) +
        (1 + ((Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (Prm.qQ n p + 0)))) := rfl
  rw [e, Fin.fin_one_eq_zero u]; simp only [Fin.val_zero, oE, oCS, oRS, swxN] at *; omega

theorem νc_g (j : Fin (rCh n p)) :
    νc n p i (.inr (.inl (.inr j))) = oCS n p + Prm.K₁ n p + kwN n p + Prm.K₁ n p + Prm.qQ n p + 1 + j := by
  have e : νc n p i (.inr (.inl (.inr j))) =
      Prm.K₁ n p + ((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) +
        (1 + ((Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (Prm.qQ n p + (1 + j))))) := rfl
  rw [e]; simp only [oE, oCS, oRS, swxN, oPrep] at *; omega

theorem νc_c (u : Fin 1) :
    νc n p i (.inr (.inr u)) = oCS n p + Prm.K₁ n p + kwN n p + Prm.K₁ n p + Prm.qQ n p + (1 + rCh n p) + (u : ℕ) := by
  have e : νc n p i (.inr (.inr u)) =
      Prm.K₁ n p + ((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) +
        (1 + ((Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (Prm.qQ n p + ((1 + rCh n p) + 0))))) := rfl
  rw [e, Fin.fin_one_eq_zero u]; simp only [Fin.val_zero, oE, oCS, oRS, swxN] at *; omega

/-- **`nuPcT` as runs.** -/
theorem tabc_runs :
    (Enum.labels (XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (MixW (Prm.K₁ n p) (Prm.K₁ n p))
      (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))).map (νc n p i) =
      runsN (colRuns n p i) := by
  rw [labels_XW, labels_MixW]
  simp only [List.map_append, List.map_map, colRuns, scrRuns, wswRuns, List.cons_append,
    List.nil_append, runsN_cons, runsN_nil, List.append_nil, List.append_assoc]
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νc_d1 n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νc_d2 n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νc_d3 n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νc_w1 n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νc_w2 n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νc_w3 n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νc_o n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νc_f n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_num_of _ _ (fun a => νc_a n p i a)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νc_b n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νc_g n p i j)) ?_
  exact tab_fin_of _ _ (fun j => νc_c n p i j)

/-- **Iface3 `nuPcT`, as runs.** -/
theorem nuPcT_runs : nuPcT n p i = encL (runsN (colRuns n p i)) := by
  rw [← tabc_runs]
  rfl

end Col

section Row

variable (n p i : ℕ)

theorem νr_x (j : Fin (Prm.K₁ n p)) :
    νr n p i (.inl (.inl (.inl (.inl j)))) = (j : ℕ) := by
  rfl

theorem νr_w1 (j : Fin (Prm.K₁ n p)) :
    νr n p i (.inl (.inl (.inl (.inr (.inl j))))) = oRS n p + j := by
  have e : νr n p i (.inl (.inl (.inl (.inr (.inl j))))) = Prm.K₁ n p + (((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) + (1 + swxN n p)) + j) := rfl
  rw [e]; simp only [oE, oCS, oRS, swxN, oPrep] at *; omega

theorem νr_w2 (j : Fin (kwN n p)) :
    νr n p i (.inl (.inl (.inl (.inr (.inr (.inl j)))))) = oRS n p + Prm.K₁ n p + j := by
  have e : νr n p i (.inl (.inl (.inl (.inr (.inr (.inl j)))))) = Prm.K₁ n p + (((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) + (1 + swxN n p)) + (Prm.K₁ n p + j)) := rfl
  rw [e]; simp only [oE, oCS, oRS, swxN, oPrep] at *; omega

theorem νr_w3 (j : Fin (Prm.K₁ n p)) :
    νr n p i (.inl (.inl (.inl (.inr (.inr (.inr j)))))) = oRS n p + Prm.K₁ n p + kwN n p + j := by
  have e : νr n p i (.inl (.inl (.inl (.inr (.inr (.inr j)))))) = Prm.K₁ n p + (((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) + (1 + swxN n p)) + (Prm.K₁ n p + (kwN n p + j))) := rfl
  rw [e]; simp only [oE, oCS, oRS, swxN, oPrep] at *; omega

theorem νr_o (j : Fin (Prm.qQ n p)) :
    νr n p i (.inl (.inl (.inr (.inl j)))) = oRS n p + Prm.K₁ n p + kwN n p + Prm.K₁ n p + j := by
  have e : νr n p i (.inl (.inl (.inr (.inl j)))) = Prm.K₁ n p + (((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) + (1 + swxN n p)) + ((Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + j)) := rfl
  rw [e]; simp only [oE, oCS, oRS, swxN, oPrep] at *; omega

theorem νr_f (u : Fin 1) :
    νr n p i (.inl (.inl (.inr (.inr u)))) = oRS n p + Prm.K₁ n p + kwN n p + Prm.K₁ n p + Prm.qQ n p + (1 + rCh n p + 1) + (u : ℕ) := by
  have e : νr n p i (.inl (.inl (.inr (.inr u)))) = Prm.K₁ n p + (((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) + (1 + swxN n p)) + ((Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (Prm.qQ n p + ((1 + rCh n p) + (1 + 0))))) := rfl
  rw [e, Fin.fin_one_eq_zero u]; simp only [Fin.val_zero, oE, oCS, oRS, swxN] at *; omega

theorem νr_b (u : Fin 1) :
    νr n p i (.inr (.inl (.inl u))) = oRS n p + Prm.K₁ n p + kwN n p + Prm.K₁ n p + Prm.qQ n p + (u : ℕ) := by
  have e : νr n p i (.inr (.inl (.inl u))) = Prm.K₁ n p + (((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) + (1 + swxN n p)) + ((Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (Prm.qQ n p + 0))) := rfl
  rw [e, Fin.fin_one_eq_zero u]; simp only [Fin.val_zero, oE, oCS, oRS, swxN] at *; omega

theorem νr_g (j : Fin (rCh n p)) :
    νr n p i (.inr (.inl (.inr j))) = oRS n p + Prm.K₁ n p + kwN n p + Prm.K₁ n p + Prm.qQ n p + 1 + j := by
  have e : νr n p i (.inr (.inl (.inr j))) = Prm.K₁ n p + (((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) + (1 + swxN n p)) + ((Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (Prm.qQ n p + (1 + j)))) := rfl
  rw [e]; simp only [oE, oCS, oRS, swxN, oPrep] at *; omega

theorem νr_c (u : Fin 1) :
    νr n p i (.inr (.inr u)) = oRS n p + Prm.K₁ n p + kwN n p + Prm.K₁ n p + Prm.qQ n p + (1 + rCh n p) + (u : ℕ) := by
  have e : νr n p i (.inr (.inr u)) = Prm.K₁ n p + (((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) + (1 + swxN n p)) + ((Prm.K₁ n p + (kwN n p + Prm.K₁ n p)) + (Prm.qQ n p + ((1 + rCh n p) + 0)))) := rfl
  rw [e, Fin.fin_one_eq_zero u]; simp only [Fin.val_zero, oE, oCS, oRS, swxN] at *; omega

theorem νr_a (a : PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) :
    νr n p i (.inl (.inr a)) = oPrep n p i + num a := by
  have e1 : νr n p i (.inl (.inr a)) =
      num (Sum.inr (Sum.inl (pxPr (ιSE n p) a)) : WL n p (i + 1)) := rfl
  rw [e1]
  simp only [num_inr, num_inl, pxPr, ιSE, Function.Embedding.coeFn_mk, oPrep]
  omega

/-- **`nuPrT` as runs.** -/
theorem tabr_runs :
    (Enum.labels (XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Fin (Prm.K₁ n p))
      (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))).map (νr n p i) =
      runsN (rowRuns n p i) := by
  rw [labels_XW, labels_fin]
  simp only [List.map_append, List.map_map, rowRuns, scrRuns, wswRuns, List.cons_append,
    List.nil_append, runsN_cons, runsN_nil, List.append_nil, List.append_assoc]
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => (νr_x n p i j).trans (Nat.zero_add _).symm)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νr_w1 n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νr_w2 n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νr_w3 n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νr_o n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νr_f n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_num_of _ _ (fun a => νr_a n p i a)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νr_b n p i j)) ?_
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ (fun j => νr_g n p i j)) ?_
  exact tab_fin_of _ _ (fun j => νr_c n p i j)

/-- **Iface3 `nuPrT`, as runs.** -/
theorem nuPrT_runs : nuPrT n p i = encL (runsN (rowRuns n p i)) := by
  rw [← tabr_runs]
  rfl

end Row

end TW11

end GenA2

end RS

end Refined

end LinearQuerySynthesis
