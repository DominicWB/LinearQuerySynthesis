import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.REVar
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.RECst
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.REBin
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.RESar
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.RESumF
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.RESumE
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.REIte
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.RELet

set_option autoImplicit false

/-!  # The expression nodes of the two-width compiler, assembled -/

/-! ## Section definitions (`re_specV`) -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

namespace HV

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

/-- **Every expression node meets its two-width specification.** -/
theorem re_specV (H : HypV Y F Zb KN KZ KB) :
    ∀ (x : RT.RE) (L d : ℕ), RESpecV Y F Zb (KX KN KZ KB) x L d (codeRE Y x L d)
  | .var a, L, d => re_varV H a L d
  | .cst z, L, d => re_cstV H z L d
  | .add x y, L, d => re_addV H x y (re_specV H x) (re_specV H y) L d
  | .sub x y, L, d => re_subV H x y (re_specV H x) (re_specV H y) L d
  | .mul x y, L, d => re_mulV H x y (re_specV H x) (re_specV H y) L d
  | .sar x c, L, d => re_sarV H x c (re_specV H x) L d
  | .sumE m t, L, d => re_sumEV H m t (re_specV H t) L d
  | .sumF m t, L, d => re_sumFV H m t (re_specV H t) L d
  | .ite c x y a b, L, d => re_iteV H c x y a b (re_specV H a) (re_specV H b) L d
  | .letN a t, L, d => re_letNV H a t (re_specV H t) L d

end HV

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

