import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassCT
set_option autoImplicit false

/-! `lletsP` = pass A copied to the heap, pass B copied to the heap, pass C. -/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX
open TW9 (V isTwin_of natAbs_lt')

theorem cls_le (t : Tok) : cls t ≤ 1 := by unfold cls; split_ifs <;> omega

theorem scls_le : ∀ ts : List Tok, scls ts ≤ ts.length
  | [] => le_refl _
  | t :: ts => by rw [scls_cons, List.length_cons]; have := cls_le t; have := scls_le ts; omega

theorem length_le_toks (xs : List LE) : xs.length ≤ (toks xs).length := by
  have := scls_le (toks xs); rw [scls_toks] at this; exact this

section Main

variable (nIn : ℕ) (xs : List LE) (a : ℕ)

theorem length_regL : (encL (regL nIn xs)).length = xs.length := by simp [regL, encL]

/-- The precondition of pass C after the copy of the register table. -/
theorem preC_of (ys : List ℤ) (m : Mem) (hp : ∃ hC, ys = psB0 nIn xs a hC ∧ HeapB nIn xs a hC m) :
    ∃ hC hE, ys ++ matEnv (passB.run ys m) (encL (regL nIn xs)) = psC0 nIn xs a hC hE ∧
      HeapC nIn xs a hC hE (matMem m (passB.run ys m) (encL (regL nIn xs))) := by
  obtain ⟨hC, rfl, hH, hCH, hok⟩ := hp
  refine ⟨hC, (passB.run _ m).heap.length, by simp [matEnv, psC0], ⟨heapAt_matMem_of hH _ _ _,
    heapAt_matMem_of hCH _ _ _, hok⟩, heapAt_matMem _ _ _⟩

/-- Pass B copied to the heap, then pass C. -/
theorem passBC_twin :
    IsTwin (matP 6 (shiftP passB 6 1) passC) 6 (fun ys m => ∃ hC, ys = psB0 nIn xs a hC ∧ HeapB nIn xs a hC m)
      (fun _ _ => encLIs (lletsProg nIn xs))
      (fun _ => WBw xs + 7 * xs.length + WCw xs + 10) (fun _ => 8) :=
  IsTwin.mat (isTwin_ex fun hC => passB_twin nIn xs a hC)
    (isTwin_ex fun hC => isTwin_ex fun hE => passC_twin nIn xs a hC hE)
    (fun ys m _ hp => preC_of nIn xs a ys m hp) _ _
    (fun ys m _ _ => by rw [length_regL]) (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)

/-- **The let-program compiler**, explicit constants (work `64 (nIn + L + 1)`, width `8`). -/
theorem lletsProg_twinX :
    IsTwin lletsP 3 (PreL nIn xs a) (fun _ _ => encLIs (lletsProg nIn xs))
      (fun _ => 64 * (nIn + (encLEs xs).length + 1)) (fun _ => 8) := by
  have hL := length_encLEs xs
  have hx := length_le_toks xs
  exact IsTwin.mat (passA_twinL nIn xs a) (passBC_twin nIn xs a)
    (fun ys m _ hp => preB_of nIn xs a ys m hp) _ _
    (fun ys m _ _ => by rw [length_curL]; unfold WA WBw WCw; omega) (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)

end Main

/--  **The let-program compiler** `lletsProg nIn xs`. -/
theorem lletsProg_twin : ∃ (T : LProg) (C : ℕ), ∀ (nIn : ℕ) (xs : List LE) (a : ℕ),
    IsTwin T 3 (fun ys m => ys = [(nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] ∧
        HeapAt m a (encLEs xs) ∧ LLetsOK xs nIn)
      (fun _ _ => encLIs (lletsProg nIn xs))
      (fun _ => C * (nIn + (encLEs xs).length + 1)) (fun _ => C) :=
  ⟨lletsP, 64, fun nIn xs a => (lletsProg_twinX nIn xs a).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => by norm_num)⟩

end TW19

end TwinLX

end LinearQuerySynthesis

