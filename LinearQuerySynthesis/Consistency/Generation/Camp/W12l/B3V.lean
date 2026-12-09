import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.BlocksV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1w.B3

set_option autoImplicit false

/-!
`b3V` proves the V block B3 (`TableStmtV`). The program `tabP` and the loop `table_core` are the (imported):
`table_core` is width-generic and takes the source template's bound `tS.Lt ES [q] Z` as a hypothesis.
`tableStmt_sok` derived that bound from `EnvOKA` at `Z ≥ c₀ Tb`; `tableStmt_sokV` takes it from the block's
hypothesis (in the composition: `SrcInL` at `c · Zw ≤ Z`), and reads the compile state from `EncV`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 IBC.W1k.W1wB3 IBC.W1k.W1wB5

/-- **B3V from stage `j`'s inputs alone.** -/
theorem tableStmt_sokV {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {j : ℕ} (hj : j < 4)
    (hD : SOKV Bd (SS j) T (Ds j)) : TableStmtV T SS Ds j := by
  refine ⟨tabP j T (Ds j).tS, Kb (Ds j).tS + 20, 0, ?_⟩
  intro n p Uin hA Z _ hbig hLt s hs
  obtain ⟨⟨e0, e1, e2, e3, e5, e6, hRows, hvm⟩, hBase⟩ := hs
  have hZ : 9 ≤ Z := Z_ge hbig
  have hbig' := hbig
  unfold stH₁ TStage.sz at hbig'
  obtain ⟨f1, f2, f3⟩ := stH_bounds (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))
    (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))
  obtain ⟨-, g2, -⟩ := stH_bounds ((SS j).W n p Uin) ((SS j).nIn n p Uin) ((SS j).prog n p Uin)
  obtain ⟨-, hnv, -⟩ := fin1_eq n p (RS.rCh n p) Uin
  have hkk := fin1_k n p (RS.rCh n p) Uin
  have hW1 := hD.W n p Uin hA
  have hWh : 1 ≤ PrmB.Wh n p := WireM.Wh_pos
  -- the layout
  have hgk : Lay.gB T (Lay.kS j) + 2 + 2 * T ≤ Lay.aL T := by
    unfold Lay.aL Lay.gB Lay.kS
    have : (4 + 3 * j) * (2 + 2 * T) + (2 + 2 * T) ≤ 29 * (2 + 2 * T) := by
      have e : (4 + 3 * j) * (2 + 2 * T) + (2 + 2 * T) = (5 + 3 * j) * (2 + 2 * T) := by ring
      rw [e]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hg : 8 ≤ Lay.gB T (Lay.kS j) := by unfold Lay.gB; omega
  obtain ⟨hcore, hfr, harr, hout, hcost⟩ := table_core j (Lay.gB T (Lay.kS j)) T (Ds j).tS ((Ds j).ES n p Uin) s Z
    ((SS j).W n p Uin) ((SS j).nIn n p Uin) (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
    (WireP.nIn n p (RS.rCh n p)) (fin1 n p (RS.rCh n p) Uin).2.2.2.2 (fin1 n p (RS.rCh n p) Uin).1
    (fin1 n p (RS.rCh n p) Uin).2.1 (fin1 n p (RS.rCh n p) Uin).2.2.1 ((SS j).src n p Uin)
    (hBase.2.2.2.1 j hj).1 (hBase.2.2.2.1 j hj).2.1 e1 e2 (hBase.2.2.1 1 (by norm_num))
    (hBase.2.2.2.2.2.2 j hj).2 hRows hvm (fin1_rows hA) hj hg hZ (by omega) hLt (hD.srcEval n p Uin hA)
    (fun q hq => fin1_vm_lt hA (hD.srcLt n p Uin hA q hq))
    (fun q hq => by have := hD.srcLt n p Uin hA q hq; omega) hWh hW1 (by omega) (by rw [hnv]; omega)
    (by omega) (by rw [hkk]; omega)
  unfold tabP
  refine ⟨⟨hcore, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hout, ?_, ?_⟩, hcost⟩
  · rw [hfr Lay.bF (by unfold Lay.bF; omega)]; exact e0
  · rw [hfr (Lay.bF + 1) (by unfold Lay.bF; omega)]; exact e1
  · rw [hfr (Lay.bF + 2) (by unfold Lay.bF; omega)]; exact e2
  · rw [hfr (Lay.bF + 3) (by unfold Lay.bF; omega)]; exact e3
  · rw [hfr (Lay.bF + 5) (by unfold Lay.bF; omega)]; exact e5
  · rw [hfr (Lay.bF + 6) (by unfold Lay.bF; omega)]; exact e6
  · exact rows_congr (harr 1 (by unfold Lay.aX; omega)) hRows
  · intro i; rw [harr 2 (by unfold Lay.aX; omega)]; exact hvm i
  · intro r hr _; exact hfr r (by omega)
  · intro A _ hA'; exact harr A hA'

/-- **B3V.** -/
theorem b3V : ∀ Bd T SS Ds Dc, HypsV Bd T SS Ds Dc → ∀ j < 4, TableStmtV T SS Ds j :=
  fun _ _ _ _ _ hH j hj => tableStmt_sokV hj (hH.2 j hj)

end W12l

end IBC

end LinearQuerySynthesis

