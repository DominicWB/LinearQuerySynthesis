import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E4
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassB
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Stmt
set_option autoImplicit false

/-!
`regP` = pass A copied to the heap (`matP`), then pass B. `lletsReg_twinX`: explicit constants (work
`32 (nIn + L + 1)`, width `32`); `lletsReg_twin: LLetsRegTwin` (the exported statement of
`P_TW19Stmt.lean`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX
open TW9 (V isTwin_of natAbs_lt')

/-- A list copied to the heap at its old length. -/
theorem heapAt_matMem : type_of% @_root_.LinearQuerySynthesis.TwinRC.heapAt_matNew :=
  @_root_.LinearQuerySynthesis.TwinRC.heapAt_matNew

/-- Heap facts survive the copy. -/
theorem heapAt_matMem_of {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (P : LProg) (env : List ℤ)
    (v : List ℤ) : HeapAt (matMem m (P.run env m) v) a l := by
  obtain ⟨t, ht⟩ := run_hprefix P env m
  exact TW9.HeapAt.mono' h ⟨t ++ v, by simp [matMem, ht]⟩

section Reg

variable (nIn : ℕ) (xs : List LE) (a : ℕ)

theorem length_curL : (encL (curL nIn xs)).length = (toks xs).length + 1 := by simp [curL, encL]

/-- The precondition of the compiler twins. -/
def PreL (ys : List ℤ) (m : Mem) : Prop :=
  ys = [(nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] ∧ HeapAt m a (encLEs xs) ∧ LLetsOK xs nIn

theorem passA_twinL :
    IsTwin passA 3 (PreL nIn xs a) (fun _ _ => encL (curL nIn xs)) (fun _ => WA nIn xs) (fun _ => 8) :=
  (passA_twin nIn xs a).mono (fun _ _ _ hp => ⟨hp.1, hp.2.1⟩) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => le_refl _)

/-- The precondition of pass B after the copy, from the precondition of the compiler. -/
theorem preB_of (ys : List ℤ) (m : Mem) (hp : PreL nIn xs a ys m) :
    ∃ hC, ys ++ matEnv (passA.run ys m) (encL (curL nIn xs)) = psB0 nIn xs a hC ∧
      HeapB nIn xs a hC (matMem m (passA.run ys m) (encL (curL nIn xs))) := by
  obtain ⟨rfl, hH, hok⟩ := hp
  refine ⟨(passA.run _ m).heap.length, by simp [matEnv, psB0], heapAt_matMem_of hH _ _ _,
    heapAt_matMem _ _ _, hok⟩

/-- **The register table**, explicit constants (work `32 (nIn + L + 1)`, width `8`). -/
theorem lletsReg_twinX8 :
    IsTwin regP 3 (PreL nIn xs a) (fun _ _ => encL (regL nIn xs))
      (fun _ => 32 * (nIn + (encLEs xs).length + 1)) (fun _ => 8) := by
  have hL := length_encLEs xs
  have h := IsTwin.mat (passA_twinL nIn xs a) (isTwin_ex fun hC => passB_twin nIn xs a hC)
    (fun ys m _ hp => preB_of nIn xs a ys m hp) (fun _ => 32 * (nIn + (encLEs xs).length + 1)) (fun _ => 8)
    (fun ys m _ _ => by rw [length_curL]; unfold WA WBw; omega) (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)
  exact h

/-- **The register table**, explicit constants (work `32 (nIn + L + 1)`, width `32`). -/
theorem lletsReg_twinX :
    IsTwin regP 3 (PreL nIn xs a) (fun _ _ => encL (regL nIn xs))
      (fun _ => 32 * (nIn + (encLEs xs).length + 1)) (fun _ => 32) :=
  (lletsReg_twinX8 nIn xs a).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => by norm_num)

end Reg

/-- **The register table of a let-program, as a twin** (`P_TW19Stmt.lean`). -/
theorem lletsReg_twin : LLetsRegTwin :=
  ⟨regP, 32, fun nIn xs a => lletsReg_twinX nIn xs a⟩

end TW19

end TwinLX

end LinearQuerySynthesis

