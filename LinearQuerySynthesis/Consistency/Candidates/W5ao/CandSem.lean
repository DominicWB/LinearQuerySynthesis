import LinearQuerySynthesis.Consistency.Candidates.W5ao.PureC
import LinearQuerySynthesis.Consistency.Candidates.W5ao.PfMisc2
set_option autoImplicit false

/-!
`front_eq`, `port_eq`: the gates and the port of a candidate from the zeroed circuit `gsC` and the
corner words; `corner_enc`, `full_enc`: the corner words and the full words as words of the zeroed
circuit at the variables `usC` (`slotList`) and `usF` (a range).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open Elem WordNumerics SLC IBC.LP OracleRecords

variable {Cf : Config} (L : WiredRowsCandidate.Layout Cf)

/-- The zeroed let-program of the candidate. -/
def zesC : List WExp := (WiredRowsFinish.complete L.d L.b L.E L.rs).map zeroCst

/-- The zeroed word circuit, compiled in place. -/
def compC : List Gt × (ℕ → List ℕ) :=
  SLC.comp L.W L.z₀ L.z₁ L.base L.pins (WiredRows.cells L.d L.d) (letsProg (WiredRows.cells L.d L.d) (zesC L))

/-- The word of a variable. -/
def wordC (u : ℕ) : List ℕ := (compC L).2 (letsReg (WiredRows.cells L.d L.d) (zesC L) u)

/-- The row map of the candidate, as numbers. -/
def rowsC : List ℕ := List.ofFn fun x : Fin L.s => ((WiredRowsPort.row L.bank L.level x : Fin L.d) : ℕ)

/-- The variables of the corner words. -/
def usC : List ℕ := slotList L.s L.d L.rs.length (dim Cf L.level) (rowsC L)

/-- The variables of the full words. -/
def usF : List ℕ := (List.range (L.d * L.d + L.d * L.d)).map ((L.rs.length + 1) * (L.d * L.d * 4) + ·)

theorem front_eq : L.front = patch (finBit L.W L.b) 0 (compC L).1 ++
    WiredRowsGaussian.gates L.s L.V (L.base + (compC L).1.length) L.z₀ L.z₁ L.corner := by
  have h := (portList_patch L.W L.b L.E L.base L.z₀ L.z₁ L.pins L.rs).1
  have hr : L.rowG = patch (finBit L.W L.b) 0 (compC L).1 := h
  rw [WiredRowsCandidate.Layout.front, WiredRowsCandidate.Layout.gaussG, hr, patch_length]

theorem port_eq : L.P = WiredRowsGaussian.port L.s L.V (L.base + (compC L).1.length) L.z₀ L.z₁ L.corner := by
  have h := (portList_patch L.W L.b L.E L.base L.z₀ L.z₁ L.pins L.rs).1
  have hr : L.rowG = patch (finBit L.W L.b) 0 (compC L).1 := h
  rw [WiredRowsCandidate.Layout.P, hr, patch_length]

theorem full_eq (x y : Fin L.d) (c : Fin 2) :
    L.full x y c = wordC L (L.rs.length * WiredRows.cells L.d L.d + WiredRows.cells L.d L.d +
      (WiredRowsFinish.index L.d L.d (x, y, c) : ℕ)) := by
  rw [WiredRowsCandidate.Layout.full, WiredRowsPort.wires]
  exact (portList_patch L.W L.b L.E L.base L.z₀ L.z₁ L.pins L.rs).2 _

theorem rowsC_getD (i : ℕ) (hi : i < L.s) :
    (rowsC L).getD i 0 = ((WiredRowsPort.row L.bank L.level ⟨i, hi⟩ : Fin L.d) : ℕ) := by
  simp [rowsC, List.getD_eq_getElem?_getD, hi]

theorem rowsC_length : (rowsC L).length = L.s := List.length_ofFn

theorem col_val (j : Fin L.s) : ((WiredRowsPort.col Cf L.level j : Fin L.d) : ℕ) = dim Cf L.level + j := by
  simp [WiredRowsPort.col]

theorem slotList_getD (s d nG dimL : ℕ) (rows : List ℕ) (i j k : ℕ) (hi : i < s) (hj : j < s) (hk : k < 2) :
    (slotList s d nG dimL rows).getD (i * (s * 2) + (j * 2 + k)) 0 =
      (nG + 1) * (d * d * 4) + (d + d) * rows.getD i 0 + ((dimL + j) + (dimL + j)) + k := by
  rw [slotList, flatMap_range_getD _ (s * 2) 0 s (fun i _ => by
    rw [flatMap_range_length _ 2 s (fun _ _ => rfl)]) i _ hi (by omega),
    flatMap_range_getD _ 2 0 s (fun _ _ => rfl) j k hj hk]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp

theorem slotList_length (s d nG dimL : ℕ) (rows : List ℕ) :
    (slotList s d nG dimL rows).length = s * (s * 2) := by
  rw [slotList, flatMap_range_length _ (s * 2) s (fun i _ => flatMap_range_length _ 2 s (fun _ _ => rfl))]

/-- **The corner words** are the shifted words of the zeroed circuit at the variables `usC`. -/
theorem corner_enc : HornerTwin.encAP L.corner =
    encWords (L.s * (L.s * 2)) (fun q => sarW (wordC L ((usC L).getD q 0)) (L.b - L.e)) := by
  refine (encAP_eq _ _ (fun i j k => ?_)).symm.symm
  rw [usC, slotList_getD _ _ _ _ _ _ _ _ i.2 j.2 k.2, WiredRowsCandidate.Layout.corner, full_eq,
    rowsC_getD L i i.2, index_val, col_val]
  congr 2
  simp only [WiredRows.cells]
  ring

theorem usC_length : (usC L).length = L.s * (L.s * 2) := slotList_length _ _ _ _ _

theorem usC_lt (u : ℕ) (hu : u ∈ usC L) : u < WiredRows.cells L.d L.d + (zesC L).length := by
  have hz : (zesC L).length = L.rs.length * WiredRows.cells L.d L.d + L.d * (L.d * 2) := by
    simp [zesC, WiredRowsFinish.complete, WiredRowsFinish.finBlock]
  rw [hz]
  simp only [usC, slotList, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hu
  obtain ⟨i, hi, j, hj, hu⟩ := hu
  have hr : (rowsC L).getD i 0 < L.d := by rw [rowsC_getD L i hi]; exact Fin.isLt _
  have hc : dim Cf L.level + j < L.d := by have := (WiredRowsPort.col Cf L.level ⟨j, hj⟩).isLt; rw [col_val] at this; exact this
  have h1 : (L.d + L.d) * (rowsC L).getD i 0 + 2 * L.d ≤ L.d * (L.d * 2) := by nlinarith
  simp only [WiredRows.cells] at *
  rcases hu with rfl | rfl <;> nlinarith

/-- **The full words** are the words of the zeroed circuit at the variables `usF`. -/
theorem full_enc (V' : ℕ) : HornerTwin.encAP (fun x y c => WiredScreen.resize (L.full x y c) V') =
    encWords (L.d * (L.d * 2)) (fun q => WiredScreen.resize (wordC L ((usF L).getD q 0)) V') := by
  refine encAP_eq _ _ (fun i j k => ?_)
  have hq : i * (L.d * 2) + (j * 2 + k) < L.d * L.d + L.d * L.d := by
    have := i.2; have := j.2; have := k.2; nlinarith
  rw [usF, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq, Option.map_some,
    Option.getD_some, full_eq, index_val]
  congr 2
  simp only [WiredRows.cells]
  ring

theorem usF_lt (u : ℕ) (hu : u ∈ usF L) : u < WiredRows.cells L.d L.d + (zesC L).length := by
  have hz : (zesC L).length = L.rs.length * WiredRows.cells L.d L.d + L.d * (L.d * 2) := by
    simp [zesC, WiredRowsFinish.complete, WiredRowsFinish.finBlock]
  rw [hz]
  simp only [usF, List.mem_map, List.mem_range] at hu
  obtain ⟨q, hq, rfl⟩ := hu
  simp only [WiredRows.cells]
  nlinarith

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
