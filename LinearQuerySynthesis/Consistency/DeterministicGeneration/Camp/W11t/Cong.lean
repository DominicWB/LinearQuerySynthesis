import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11t.SrdLtY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.TwoW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb

set_option autoImplicit false

/-!
# The wide constants of `progRBX` are the same in `envWRD` and in `envWRBb`

Generic: `xp_bg_cong`: two environments with the same parameters, integer parameters and integer tables, and the
same number tables on a mask `st` that the template's every number template respects, have the same `xpBg`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11t

open Gen Refined Refined.RT Refined.YGen Refined.WRowBT IBC.D12 IBC.D12.W12d

/-! ## Masks on every number template (inside the constants too) -/

/-- Every number template of an integer template reads only number tables in `st`. -/
def zeT (st : ℕ → Bool) : ZE → Bool
  | .ofN a => neOK (fun _ => true) st a
  | .prm _ => true
  | .tab _ a => neOK (fun _ => true) st a
  | .add a b => zeT st a && zeT st b
  | .sub a b => zeT st a && zeT st b
  | .mul a b => zeT st a && zeT st b
  | .ite _ x y a b => neOK (fun _ => true) st x && neOK (fun _ => true) st y && zeT st a && zeT st b

/-- Every number template of an expression template (constants included) reads only number tables in `st`. -/
def reT (st : ℕ → Bool) : RE → Bool
  | .var a => neOK (fun _ => true) st a
  | .cst z => zeT st z
  | .add x y => reT st x && reT st y
  | .sub x y => reT st x && reT st y
  | .mul x y => reT st x && reT st y
  | .sar x c => reT st x && neOK (fun _ => true) st c
  | .sumE m t => neOK (fun _ => true) st m && reT st t
  | .sumF m t => neOK (fun _ => true) st m && reT st t
  | .ite _ x y a b => neOK (fun _ => true) st x && neOK (fun _ => true) st y && reT st a && reT st b
  | .letN a t => neOK (fun _ => true) st a && reT st t

/-- The same for an entry template. -/
def xtT (st : ℕ → Bool) : XT → Bool
  | .e t => reT st t
  | .div a c => neOK (fun _ => true) st a && neOK (fun _ => true) st c
  | .sqrt a => neOK (fun _ => true) st a
  | .ite _ x y a b => neOK (fun _ => true) st x && neOK (fun _ => true) st y && xtT st a && xtT st b

/-- The same for a program template. -/
def xpT (st : ℕ → Bool) : XP → Bool
  | .nil => true
  | .one t => xtT st t
  | .app p q => xpT st p && xpT st q
  | .ofFn m t => neOK (fun _ => true) st m && xtT st t
  | .loop m q => neOK (fun _ => true) st m && xpT st q
  | .letN a q => neOK (fun _ => true) st a && xpT st q

/-! ## Congruence -/

section Cong

variable {st : ℕ → Bool} {E E' : Env} (hen : E.en = E'.en) (hez : E.ez = E'.ez) (htz : E.tz = E'.tz)
  (htn : ∀ t, st t = true → E.tn t = E'.tn t)

include hen htn in
theorem ne_eval_cong (ctx : List ℕ) : ∀ a : NE, neOK (fun _ => true) st a = true →
    a.eval E ctx = a.eval E' ctx
  | .lit _, _ => rfl
  | .prm i, _ => by simp only [NE.eval, hen]
  | .lv _, _ => rfl
  | .tab t a, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval, htn t h.1, ne_eval_cong ctx a h.2]
  | .add a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval, ne_eval_cong ctx a h.1, ne_eval_cong ctx b h.2]
  | .sub a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval, ne_eval_cong ctx a h.1, ne_eval_cong ctx b h.2]
  | .mul a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval, ne_eval_cong ctx a h.1, ne_eval_cong ctx b h.2]
  | .div a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval, ne_eval_cong ctx a h.1, ne_eval_cong ctx b h.2]
  | .mod a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval, ne_eval_cong ctx a h.1, ne_eval_cong ctx b h.2]
  | .min a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval, ne_eval_cong ctx a h.1, ne_eval_cong ctx b h.2]
  | .ite _ x y a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval, ne_eval_cong ctx x h.1.1.1, ne_eval_cong ctx y h.1.1.2, ne_eval_cong ctx a h.1.2,
      ne_eval_cong ctx b h.2]

include hen htn in
theorem ne_lt_cong (ctx : List ℕ) (Z : ℕ) : ∀ a : NE, neOK (fun _ => true) st a = true →
    (a.Lt E ctx Z ↔ a.Lt E' ctx Z)
  | .lit _, _ => Iff.rfl
  | .prm i, _ => by simp only [NE.Lt, hen]
  | .lv _, _ => Iff.rfl
  | .tab t a, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.Lt, htn t h.1, ne_eval_cong hen htn ctx a h.2, ne_lt_cong ctx Z a h.2]
  | .add a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.Lt, ne_eval_cong hen htn ctx a h.1, ne_eval_cong hen htn ctx b h.2, ne_lt_cong ctx Z a h.1,
      ne_lt_cong ctx Z b h.2]
  | .sub a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.Lt, ne_eval_cong hen htn ctx a h.1, ne_eval_cong hen htn ctx b h.2, ne_lt_cong ctx Z a h.1,
      ne_lt_cong ctx Z b h.2]
  | .mul a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.Lt, ne_eval_cong hen htn ctx a h.1, ne_eval_cong hen htn ctx b h.2, ne_lt_cong ctx Z a h.1,
      ne_lt_cong ctx Z b h.2]
  | .div a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.Lt, ne_eval_cong hen htn ctx a h.1, ne_eval_cong hen htn ctx b h.2, ne_lt_cong ctx Z a h.1,
      ne_lt_cong ctx Z b h.2]
  | .mod a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.Lt, ne_eval_cong hen htn ctx a h.1, ne_eval_cong hen htn ctx b h.2, ne_lt_cong ctx Z a h.1,
      ne_lt_cong ctx Z b h.2]
  | .min a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.Lt, ne_eval_cong hen htn ctx a h.1, ne_eval_cong hen htn ctx b h.2, ne_lt_cong ctx Z a h.1,
      ne_lt_cong ctx Z b h.2]
  | .ite _ x y a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.Lt, ne_lt_cong ctx Z x h.1.1.1, ne_lt_cong ctx Z y h.1.1.2, ne_lt_cong ctx Z a h.1.2,
      ne_lt_cong ctx Z b h.2]

include hen hez htz htn in
theorem ze_eval_cong (ctx : List ℕ) : ∀ z : ZE, zeT st z = true → z.eval E ctx = z.eval E' ctx
  | .ofN a, h => by
    simp only [zeT] at h
    simp only [ZE.eval, ne_eval_cong hen htn ctx a h]
  | .prm i, _ => by simp only [ZE.eval, hez]
  | .tab t a, h => by
    simp only [zeT] at h
    simp only [ZE.eval, htz, ne_eval_cong hen htn ctx a h]
  | .add a b, h => by
    simp only [zeT, Bool.and_eq_true] at h
    simp only [ZE.eval, ze_eval_cong ctx a h.1, ze_eval_cong ctx b h.2]
  | .sub a b, h => by
    simp only [zeT, Bool.and_eq_true] at h
    simp only [ZE.eval, ze_eval_cong ctx a h.1, ze_eval_cong ctx b h.2]
  | .mul a b, h => by
    simp only [zeT, Bool.and_eq_true] at h
    simp only [ZE.eval, ze_eval_cong ctx a h.1, ze_eval_cong ctx b h.2]
  | .ite _ x y a b, h => by
    simp only [zeT, Bool.and_eq_true] at h
    simp only [ZE.eval, ne_eval_cong hen htn ctx x h.1.1.1, ne_eval_cong hen htn ctx y h.1.1.2,
      ze_eval_cong ctx a h.1.2, ze_eval_cong ctx b h.2]

include hen hez htz htn in
theorem ze_lt_cong (ctx : List ℕ) (Z : ℕ) : ∀ z : ZE, zeT st z = true → (z.Lt E ctx Z ↔ z.Lt E' ctx Z)
  | .ofN a, h => by
    simp only [zeT] at h
    simp only [ZE.Lt, ne_lt_cong hen htn ctx Z a h]
  | .prm i, _ => by simp only [ZE.Lt, hez]
  | .tab t a, h => by
    simp only [zeT] at h
    simp only [ZE.Lt, htz, ne_eval_cong hen htn ctx a h, ne_lt_cong hen htn ctx Z a h]
  | .add a b, h => by
    simp only [zeT, Bool.and_eq_true] at h
    simp only [ZE.Lt, ze_eval_cong hen hez htz htn ctx a h.1, ze_eval_cong hen hez htz htn ctx b h.2,
      ze_lt_cong ctx Z a h.1, ze_lt_cong ctx Z b h.2]
  | .sub a b, h => by
    simp only [zeT, Bool.and_eq_true] at h
    simp only [ZE.Lt, ze_eval_cong hen hez htz htn ctx a h.1, ze_eval_cong hen hez htz htn ctx b h.2,
      ze_lt_cong ctx Z a h.1, ze_lt_cong ctx Z b h.2]
  | .mul a b, h => by
    simp only [zeT, Bool.and_eq_true] at h
    simp only [ZE.Lt, ze_eval_cong hen hez htz htn ctx a h.1, ze_eval_cong hen hez htz htn ctx b h.2,
      ze_lt_cong ctx Z a h.1, ze_lt_cong ctx Z b h.2]
  | .ite _ x y a b, h => by
    simp only [zeT, Bool.and_eq_true] at h
    simp only [ZE.Lt, ne_lt_cong hen htn ctx Z x h.1.1.1, ne_lt_cong hen htn ctx Z y h.1.1.2,
      ze_lt_cong ctx Z a h.1.2, ze_lt_cong ctx Z b h.2]

include hen hez htz htn in
theorem re_bg_cong (Zs : ℕ) : ∀ (t : RE) (ctx : List ℕ), reT st t = true →
    reBg E Zs ctx t = reBg E' Zs ctx t
  | .var _, _, _ => rfl
  | .cst z, ctx, h => by
    simp only [reT] at h
    have hz := ze_lt_cong hen hez htz htn ctx Zs z h
    simp only [reBg]
    by_cases h1 : z.Lt E ctx Zs
    · have h2 : z.Lt E' ctx Zs := hz.1 h1
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ z.Lt E' ctx Zs := fun h2 => h1 (hz.2 h2)
      simp only [h1, h2, ↓reduceIte]
  | .add x y, ctx, h => by
    simp only [reT, Bool.and_eq_true] at h
    simp only [reBg, re_bg_cong Zs x ctx h.1, re_bg_cong Zs y ctx h.2]
  | .sub x y, ctx, h => by
    simp only [reT, Bool.and_eq_true] at h
    simp only [reBg, re_bg_cong Zs x ctx h.1, re_bg_cong Zs y ctx h.2]
  | .mul x y, ctx, h => by
    simp only [reT, Bool.and_eq_true] at h
    simp only [reBg, re_bg_cong Zs x ctx h.1, re_bg_cong Zs y ctx h.2]
  | .sar x _, ctx, h => by
    simp only [reT, Bool.and_eq_true] at h
    simp only [reBg, re_bg_cong Zs x ctx h.1]
  | .sumE m t, ctx, h => by
    simp only [reT, Bool.and_eq_true] at h
    simp only [reBg, ne_eval_cong hen htn ctx m h.1]
    congr 1
    exact List.map_congr_left fun r _ => re_bg_cong Zs t (ctx ++ [r]) h.2
  | .sumF m t, ctx, h => by
    simp only [reT, Bool.and_eq_true] at h
    simp only [reBg, ne_eval_cong hen htn ctx m h.1]
    congr 1
    exact List.map_congr_left fun r _ => re_bg_cong Zs t (ctx ++ [r]) h.2
  | .ite _ x y a b, ctx, h => by
    simp only [reT, Bool.and_eq_true] at h
    simp only [reBg, ne_eval_cong hen htn ctx x h.1.1.1, ne_eval_cong hen htn ctx y h.1.1.2,
      re_bg_cong Zs a ctx h.1.2, re_bg_cong Zs b ctx h.2]
  | .letN a t, ctx, h => by
    simp only [reT, Bool.and_eq_true] at h
    simp only [reBg, ne_eval_cong hen htn ctx a h.1, re_bg_cong Zs t _ h.2]

include hen hez htz htn in
theorem xt_bg_cong (Zs : ℕ) : ∀ (t : XT) (ctx : List ℕ), xtT st t = true →
    xtBg E Zs ctx t = xtBg E' Zs ctx t
  | .e t, ctx, h => by
    simp only [xtT] at h
    simp only [xtBg, re_bg_cong hen hez htz htn Zs t ctx h]
  | .div _ _, _, _ => rfl
  | .sqrt _, _, _ => rfl
  | .ite _ x y a b, ctx, h => by
    simp only [xtT, Bool.and_eq_true] at h
    simp only [xtBg, ne_eval_cong hen htn ctx x h.1.1.1, ne_eval_cong hen htn ctx y h.1.1.2,
      xt_bg_cong Zs a ctx h.1.2, xt_bg_cong Zs b ctx h.2]

include hen hez htz htn in
/-- **Congruence of the count of wide constants.** -/
theorem xp_bg_cong (Zs : ℕ) : ∀ (q : XP) (ctx : List ℕ), xpT st q = true →
    xpBg E Zs ctx q = xpBg E' Zs ctx q
  | .nil, _, _ => rfl
  | .one t, ctx, h => by
    simp only [xpT] at h
    simp only [xpBg, xt_bg_cong hen hez htz htn Zs t ctx h]
  | .app p q, ctx, h => by
    simp only [xpT, Bool.and_eq_true] at h
    simp only [xpBg, xp_bg_cong Zs p ctx h.1, xp_bg_cong Zs q ctx h.2]
  | .ofFn m t, ctx, h => by
    simp only [xpT, Bool.and_eq_true] at h
    simp only [xpBg, ne_eval_cong hen htn ctx m h.1]
    congr 1
    exact List.map_congr_left fun u _ => xt_bg_cong hen hez htz htn Zs t (ctx ++ [u]) h.2
  | .loop m q, ctx, h => by
    simp only [xpT, Bool.and_eq_true] at h
    simp only [xpBg, ne_eval_cong hen htn ctx m h.1]
    congr 1
    exact List.map_congr_left fun u _ => xp_bg_cong Zs q (ctx ++ [u]) h.2
  | .letN a q, ctx, h => by
    simp only [xpT, Bool.and_eq_true] at h
    simp only [xpBg, ne_eval_cong hen htn ctx a h.1, xp_bg_cong Zs q _ h.2]

end Cong

/-! ## `envWRD` and `envWRBb` -/

/-- The number tables other than `5`, `6`. -/
def stX (t : ℕ) : Bool := t != 5 && t != 6

/-- **The bit-level row template reads no number table `5` or `6`, also not inside its constants.** -/
theorem progRBX_xpT : xpT stX progRBX = true := by decide +kernel

/--
 **The wide constants of `progRBX` in the Boolean-block row stage's environment are those in the base environment**, at every
index width and context.
-/
theorem xpBg_envWRD_eq (n p r Zs : ℕ) (ctx : List ℕ) :
    xpBg (RowDY.envWRD n p r) Zs ctx progRBX = xpBg (envWRBb n p r) Zs ctx progRBX :=
  xp_bg_cong (st := stX) (E := RowDY.envWRD n p r) (E' := envWRBb n p r) rfl rfl rfl
    (fun t ht => by
      simp only [stX, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
      funext y
      exact RowDY.tnRDb_of n p r ht.1 ht.2 y)
    Zs progRBX ctx progRBX_xpT


end W11t

end D11G

end IBC

end LinearQuerySynthesis
