import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.PatchL
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivMain

set_option autoImplicit false

/-!
The division constants `2^d m`, `⌈(2^(5d) + m - 1)/m⌉`, `2^d` (and `m`, `1`, `0`) are never held: the
programs are compiled with zeroed constants and patched from bits computed bit-serially (halving for
`2^s x`, long division of `5d` ones by `m` plus a carry pass for `K`), every intermediate value at most
`2m + 2`, so the fit width is `(4m + d + 2).size + C`. `m = 0` is allowed (then `K = 0`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace DivZ

open IBC IBC.LP SLC TwinRC RecordRoot

theorem ok_quot (d m : ℕ) : LetsOK [SignedDivision.divExpr d m 0] 1 := by
  intro j hj
  have : j = 0 := by simpa using hj
  subst this
  exact WExp.varsLt_divE (e := .var 0) (by change 0 < 1 + 0; decide) _ _ _

theorem ok_rem (d m : ℕ) : LetsOK (AddressKernel.program d m m 1) 1 := by
  intro j hj
  have lim : j < 4 := hj
  interval_cases j
  · exact WExp.varsLt_divE (e := .var 0) (by decide : 0 < 1) _ _ _
  · exact WExp.varsLt_divE (e := .var 0) (by decide : 0 < 2) _ _ _
  · exact ⟨show 0 < 3 by decide, show 2 < 3 by decide, trivial⟩
  · exact WExp.varsLt_geZ ⟨trivial, show 1 < 4 by decide⟩

theorem lenE_quot (d m : ℕ) :
    (TwinLX.encLEs (([SignedDivision.divExpr d m 0].map RowsTwin.zeroCst).map Refined.LX.LE.e)).length = 32 := by
  rw [← eq_out d m _ rfl, List.length_map]; rfl

theorem lenE_rem (d m : ℕ) :
    (TwinLX.encLEs (((AddressKernel.program d m m 1).map RowsTwin.zeroCst).map Refined.LX.LE.e)).length =
      104 := by
  rw [← er_out d m _ rfl, List.length_map]; rfl

/-!  ## The four statements, from the interface statements they use -/

/-- **`quotPrim_twin_of`** (conditional twin for the division primitive `WiredPhaseQuot.prim d m`). -/
theorem quotPrim_twin_of (hwp : wcirc_patch_stmt) (hwc : type_of% @GateTwin.wcircLets_twin)
    (hpl : patchL_twin_stmt) :
    ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
      IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
        (fun _ _ => encGtL (WiredPhaseQuot.prim d m))
        (fun _ => C * (d + 1) ^ 2) (fun _ => (4 * m + d + 2).size + C) :=
  prim_gen hwp hwc hpl (fun d m => [SignedDivision.divExpr d m 0]) eqP bqP 66 32 700 eq_pt lenE_quot bq_pt ok_quot

/-- **`quotOut_twin_of`** (conditional twin for the output word `WiredPhaseQuot.out d m`). -/
theorem quotOut_twin_of (hwz : wout_zeroCst_stmt) (hlo : TwinLX.lprogOut_twin_statement)
    (hpm : type_of% @GateTwin.lletsProg_map_e) (hrm : type_of% @GateTwin.lletsReg_map_e)
    (hom : type_of% @GateTwin.lletsOK_map_e) (hwm : type_of% @GateTwin.lwout_map_w) :
    ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
      IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
        (fun _ _ => encL (WiredPhaseQuot.out d m))
        (fun _ => C * (d + 1) ^ 3) (fun _ => (4 * m + d + 2).size + C) :=
  out_gen hwz hlo hpm hrm hom hwm (fun d m => [SignedDivision.divExpr d m 0]) 1 eqP 66 32 eq_pt lenE_quot ok_quot
    (fun _ _ => by simp)

/-- **`remBody_twin_of`** (conditional twin for the address kernel `RecordRoot.remBody d m`). -/
theorem remBody_twin_of (hwp : wcirc_patch_stmt) (hwc : type_of% @GateTwin.wcircLets_twin)
    (hpl : patchL_twin_stmt) :
    ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
      IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
        (fun _ _ => encGtL (remBody d m))
        (fun _ => C * (d + 1) ^ 2) (fun _ => (4 * m + d + 2).size + C) :=
  prim_gen hwp hwc hpl (fun d m => AddressKernel.program d m m 1) erP brP 210 104 1700 er_pt lenE_rem br_pt ok_rem

/-- **`remOut_twin_of`** (conditional twin for the output word `AddressKernel.output d m m 1 3`). -/
theorem remOut_twin_of (hwz : wout_zeroCst_stmt) (hlo : TwinLX.lprogOut_twin_statement)
    (hpm : type_of% @GateTwin.lletsProg_map_e) (hrm : type_of% @GateTwin.lletsReg_map_e)
    (hom : type_of% @GateTwin.lletsOK_map_e) (hwm : type_of% @GateTwin.lwout_map_w) :
    ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
      IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
        (fun _ _ => encL (AddressKernel.output d m m 1 3))
        (fun _ => C * (d + 1) ^ 3) (fun _ => (4 * m + d + 2).size + C) :=
  out_gen hwz hlo hpm hrm hom hwm (fun d m => AddressKernel.program d m m 1) 3 erP 210 104 er_pt lenE_rem ok_rem
    (fun _ _ => by simp [AddressKernel.program])

/-!  ## The interface statements, from the interface statements of the other units -/

theorem check_quotPrim_twin : ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
      (fun _ _ => encGtL (WiredPhaseQuot.prim d m))
      (fun _ => C * (d + 1) ^ 2) (fun _ => (4 * m + d + 2).size + C) :=
  quotPrim_twin_of wcirc_patch_pf GateTwin.wcircLets_twin patchL_twin_pf

theorem check_quotOut_twin : ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
      (fun _ _ => encL (WiredPhaseQuot.out d m))
      (fun _ => C * (d + 1) ^ 3) (fun _ => (4 * m + d + 2).size + C) :=
  quotOut_twin_of wout_zeroCst_pf (TwinLX.TW9.lprogOut_twin_of TwinLX.TW19.lletsProg_twin TwinLX.TW19.lletsReg_twin) GateTwin.lletsProg_map_e GateTwin.lletsReg_map_e
    GateTwin.lletsOK_map_e GateTwin.lwout_map_w

theorem check_remBody_twin : ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
      (fun _ _ => encGtL (remBody d m))
      (fun _ => C * (d + 1) ^ 2) (fun _ => (4 * m + d + 2).size + C) :=
  remBody_twin_of wcirc_patch_pf GateTwin.wcircLets_twin patchL_twin_pf

theorem check_remOut_twin : ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
      (fun _ _ => encL (AddressKernel.output d m m 1 3))
      (fun _ => C * (d + 1) ^ 3) (fun _ => (4 * m + d + 2).size + C) :=
  remOut_twin_of wout_zeroCst_pf (TwinLX.TW9.lprogOut_twin_of TwinLX.TW19.lletsProg_twin TwinLX.TW19.lletsReg_twin) GateTwin.lletsProg_map_e GateTwin.lletsReg_map_e
    GateTwin.lletsOK_map_e GateTwin.lwout_map_w

/-! The four restatements have exactly the target types (reducible defeq). -/

example : (type_of% @check_quotPrim_twin) = (FrontTwin.quotPrim_twin_stmt) := by with_reducible rfl
example : (type_of% @check_quotOut_twin) = (FrontTwin.quotOut_twin_stmt) := by with_reducible rfl
example : (type_of% @check_remBody_twin) = (FrontTwin.remBody_twin_stmt) := by with_reducible rfl
example : (type_of% @check_remOut_twin) = (FrontTwin.remOut_twin_stmt) := by with_reducible rfl

end DivZ

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

