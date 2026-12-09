import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCdA
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.RowLtV
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11t.GDC
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.TwoW

set_option autoImplicit false

/-!
# The two-width bound of a Boolean-block template from a restriction (`ypLtV_of_restrZ`)

* **`ypLtV_of_restrZ`**: `ypOK sn st sz q → ypLtV E Zb Zb ctx q → ypLtV (restrZ sn st sz E) Zs Zs ctx q →
 ypLtV E Zs Zb ctx q`.

Both hypotheses are one-width bounds, which `progRDY_ltV` (`YCdA.lean`) gives from crude bounds: the first
with all of `E` at the wide width, the second with only the masked numbers at the index width.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11t

open Gen Refined Refined.RT Refined.YGen IBC.D12 IBC.D12.W12d

/-! ## The restriction keeping some integer tables -/

/-- **The restriction** to the masked parameters, number tables and integer tables (integer parameters zero). -/
def restrZ (sn st sz : ℕ → Bool) (E : Env) : Env :=
  { en := fun i => if sn i then E.en i else 0,
    tn := fun t i => if st t then E.tn t i else 0,
    tz := fun t i => if sz t then E.tz t i else 0,
    tnB := E.tnB }

variable {sn st sz : ℕ → Bool} {E : Env}

theorem ne_eval_restrZ (ctx : List ℕ) : ∀ a : NE, neOK sn st a = true →
    a.eval (restrZ sn st sz E) ctx = a.eval E ctx
  | .lit _, _ => rfl
  | .prm i, h => by
    simp only [neOK] at h
    simp only [NE.eval, restrZ, h, ite_true]
  | .lv _, _ => rfl
  | .tab t a, h => by
    simp only [neOK, Bool.and_eq_true] at h
    show (if st t then E.tn t (a.eval (restrZ sn st sz E) ctx) else 0) = E.tn t (a.eval E ctx)
    rw [ite_eq_left h.1, ne_eval_restrZ ctx a h.2]
  | .add a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]; rw [ne_eval_restrZ ctx a h.1, ne_eval_restrZ ctx b h.2]
  | .sub a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]; rw [ne_eval_restrZ ctx a h.1, ne_eval_restrZ ctx b h.2]
  | .mul a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]; rw [ne_eval_restrZ ctx a h.1, ne_eval_restrZ ctx b h.2]
  | .div a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]; rw [ne_eval_restrZ ctx a h.1, ne_eval_restrZ ctx b h.2]
  | .mod a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]; rw [ne_eval_restrZ ctx a h.1, ne_eval_restrZ ctx b h.2]
  | .min a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]; rw [ne_eval_restrZ ctx a h.1, ne_eval_restrZ ctx b h.2]
  | .ite c x y a b, h => by
    simp only [neOK, Bool.and_eq_true] at h
    simp only [NE.eval]
    rw [ne_eval_restrZ ctx x h.1.1.1, ne_eval_restrZ ctx y h.1.1.2, ne_eval_restrZ ctx a h.1.2,
      ne_eval_restrZ ctx b h.2]

theorem ne_lt_restrZ (ctx : List ℕ) (Z : ℕ) : ∀ a : NE, neOK sn st a = true →
    a.Lt (restrZ sn st sz E) ctx Z → a.Lt E ctx Z
  | .lit _, _, h => h
  | .prm i, hok, h => by
    simp only [neOK] at hok
    simp only [NE.Lt, restrZ, hok, ite_true] at h ⊢; exact h
  | .lv _, _, h => h
  | .tab t a, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    refine ⟨ne_lt_restrZ ctx Z a hok.2 h.1, ?_⟩
    have h2 : (if st t then E.tn t (a.eval (restrZ sn st sz E) ctx) else 0) < 2 ^ Z := h.2
    rwa [ite_eq_left hok.1, ne_eval_restrZ ctx a hok.2] at h2
  | .add a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    rw [ne_eval_restrZ ctx a hok.1, ne_eval_restrZ ctx b hok.2] at h
    exact ⟨ne_lt_restrZ ctx Z a hok.1 h.1, ne_lt_restrZ ctx Z b hok.2 h.2.1, h.2.2⟩
  | .sub a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    rw [ne_eval_restrZ ctx a hok.1, ne_eval_restrZ ctx b hok.2] at h
    exact ⟨ne_lt_restrZ ctx Z a hok.1 h.1, ne_lt_restrZ ctx Z b hok.2 h.2.1, h.2.2⟩
  | .mul a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    rw [ne_eval_restrZ ctx a hok.1, ne_eval_restrZ ctx b hok.2] at h
    exact ⟨ne_lt_restrZ ctx Z a hok.1 h.1, ne_lt_restrZ ctx Z b hok.2 h.2.1, h.2.2⟩
  | .div a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    rw [ne_eval_restrZ ctx a hok.1, ne_eval_restrZ ctx b hok.2] at h
    exact ⟨ne_lt_restrZ ctx Z a hok.1 h.1, ne_lt_restrZ ctx Z b hok.2 h.2.1, h.2.2⟩
  | .mod a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    rw [ne_eval_restrZ ctx a hok.1, ne_eval_restrZ ctx b hok.2] at h
    exact ⟨ne_lt_restrZ ctx Z a hok.1 h.1, ne_lt_restrZ ctx Z b hok.2 h.2.1, h.2.2⟩
  | .min a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    rw [ne_eval_restrZ ctx a hok.1, ne_eval_restrZ ctx b hok.2] at h
    exact ⟨ne_lt_restrZ ctx Z a hok.1 h.1, ne_lt_restrZ ctx Z b hok.2 h.2.1, h.2.2⟩
  | .ite _ x y a b, hok, h => by
    simp only [neOK, Bool.and_eq_true] at hok
    simp only [NE.Lt] at h ⊢
    exact ⟨ne_lt_restrZ ctx Z x hok.1.1.1 h.1, ne_lt_restrZ ctx Z y hok.1.1.2 h.2.1,
      ne_lt_restrZ ctx Z a hok.1.2 h.2.2.1, ne_lt_restrZ ctx Z b hok.2 h.2.2.2⟩

/-! ## Integer templates read at the index width -/

/-- An integer template reads no integer parameter, only masked integer tables, and masked numbers. -/
def zeOK (sn st sz : ℕ → Bool) : ZE → Bool
  | .ofN a => neOK sn st a
  | .prm _ => false
  | .tab t a => sz t && neOK sn st a
  | .add a b => zeOK sn st sz a && zeOK sn st sz b
  | .sub a b => zeOK sn st sz a && zeOK sn st sz b
  | .mul a b => zeOK sn st sz a && zeOK sn st sz b
  | .ite _ x y a b => neOK sn st x && neOK sn st y && zeOK sn st sz a && zeOK sn st sz b

theorem ze_eval_restrZ (ctx : List ℕ) : ∀ z : ZE, zeOK sn st sz z = true →
    z.eval (restrZ sn st sz E) ctx = z.eval E ctx
  | .ofN a, h => by
    simp only [zeOK] at h
    simp only [ZE.eval]; rw [ne_eval_restrZ ctx a h]
  | .prm _, h => by simp [zeOK] at h
  | .tab t a, h => by
    simp only [zeOK, Bool.and_eq_true] at h
    show (if sz t then E.tz t (a.eval (restrZ sn st sz E) ctx) else 0) = E.tz t (a.eval E ctx)
    rw [ite_eq_left h.1, ne_eval_restrZ ctx a h.2]
  | .add a b, h => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.eval]; rw [ze_eval_restrZ ctx a h.1, ze_eval_restrZ ctx b h.2]
  | .sub a b, h => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.eval]; rw [ze_eval_restrZ ctx a h.1, ze_eval_restrZ ctx b h.2]
  | .mul a b, h => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.eval]; rw [ze_eval_restrZ ctx a h.1, ze_eval_restrZ ctx b h.2]
  | .ite c x y a b, h => by
    simp only [zeOK, Bool.and_eq_true] at h
    simp only [ZE.eval]
    rw [ne_eval_restrZ ctx x h.1.1.1, ne_eval_restrZ ctx y h.1.1.2, ze_eval_restrZ ctx a h.1.2,
      ze_eval_restrZ ctx b h.2]

theorem ze_lt_restrZ (ctx : List ℕ) (Z : ℕ) : ∀ z : ZE, zeOK sn st sz z = true →
    z.Lt (restrZ sn st sz E) ctx Z → z.Lt E ctx Z
  | .ofN a, hok, h => by
    simp only [zeOK] at hok
    simp only [ZE.Lt] at h ⊢
    exact ne_lt_restrZ ctx Z a hok h
  | .prm _, hok, _ => by simp [zeOK] at hok
  | .tab t a, hok, h => by
    simp only [zeOK, Bool.and_eq_true] at hok
    simp only [ZE.Lt] at h ⊢
    refine ⟨ne_lt_restrZ ctx Z a hok.2 h.1, ?_⟩
    have h2 : (if sz t then E.tz t (a.eval (restrZ sn st sz E) ctx) else 0).natAbs < 2 ^ Z := h.2
    rwa [ite_eq_left hok.1, ne_eval_restrZ ctx a hok.2] at h2
  | .add a b, hok, h => by
    simp only [zeOK, Bool.and_eq_true] at hok
    simp only [ZE.Lt] at h ⊢
    rw [ze_eval_restrZ ctx a hok.1, ze_eval_restrZ ctx b hok.2] at h
    exact ⟨ze_lt_restrZ ctx Z a hok.1 h.1, ze_lt_restrZ ctx Z b hok.2 h.2.1, h.2.2⟩
  | .sub a b, hok, h => by
    simp only [zeOK, Bool.and_eq_true] at hok
    simp only [ZE.Lt] at h ⊢
    rw [ze_eval_restrZ ctx a hok.1, ze_eval_restrZ ctx b hok.2] at h
    exact ⟨ze_lt_restrZ ctx Z a hok.1 h.1, ze_lt_restrZ ctx Z b hok.2 h.2.1, h.2.2⟩
  | .mul a b, hok, h => by
    simp only [zeOK, Bool.and_eq_true] at hok
    simp only [ZE.Lt] at h ⊢
    rw [ze_eval_restrZ ctx a hok.1, ze_eval_restrZ ctx b hok.2] at h
    exact ⟨ze_lt_restrZ ctx Z a hok.1 h.1, ze_lt_restrZ ctx Z b hok.2 h.2.1, h.2.2⟩
  | .ite _ x y a b, hok, h => by
    simp only [zeOK, Bool.and_eq_true] at hok
    simp only [ZE.Lt] at h ⊢
    exact ⟨ne_lt_restrZ ctx Z x hok.1.1.1 h.1, ne_lt_restrZ ctx Z y hok.1.1.2 h.2.1,
      ze_lt_restrZ ctx Z a hok.1.2 h.2.2.1, ze_lt_restrZ ctx Z b hok.2 h.2.2.2⟩

/-! ## Argument lists, gadgets, entries, programs -/

/-- The masks of an argument list. -/
def atOK (sn st sz : ℕ → Bool) : AT → Bool
  | .nil => true
  | .one x q => neOK sn st x && neOK sn st q
  | .app a b => atOK sn st sz a && atOK sn st sz b
  | .ofFn k x q => neOK sn st k && neOK sn st x && neOK sn st q
  | .loop k a => neOK sn st k && atOK sn st sz a
  | .loopIf k c a => neOK sn st k && zeOK sn st sz c && atOK sn st sz a

theorem at_eval_restrZ : ∀ (a : AT) (ctx : List ℕ), atOK sn st sz a = true →
    a.eval (restrZ sn st sz E) ctx = a.eval E ctx
  | .nil, _, _ => rfl
  | .one x q, ctx, h => by
    simp only [atOK, Bool.and_eq_true] at h
    simp only [AT.eval]; rw [ne_eval_restrZ ctx x h.1, ne_eval_restrZ ctx q h.2]
  | .app a b, ctx, h => by
    simp only [atOK, Bool.and_eq_true] at h
    simp only [AT.eval]; rw [at_eval_restrZ a ctx h.1, at_eval_restrZ b ctx h.2]
  | .ofFn k x q, ctx, h => by
    simp only [atOK, Bool.and_eq_true] at h
    simp only [AT.eval]
    rw [ne_eval_restrZ ctx k h.1.1]
    congr 1
    funext u
    rw [ne_eval_restrZ _ x h.1.2, ne_eval_restrZ _ q h.2]
  | .loop k a, ctx, h => by
    simp only [atOK, Bool.and_eq_true] at h
    simp only [AT.eval]
    rw [ne_eval_restrZ ctx k h.1]
    congr 1
    funext u
    rw [at_eval_restrZ a _ h.2]
  | .loopIf k c a, ctx, h => by
    simp only [atOK, Bool.and_eq_true] at h
    simp only [AT.eval]
    rw [ne_eval_restrZ ctx k h.1.1]
    have hc : ∀ u, ZE.eval (restrZ sn st sz E) (ctx ++ [u]) c = ZE.eval E (ctx ++ [u]) c :=
      fun u => ze_eval_restrZ _ c h.1.2
    simp only [hc]
    congr 1
    funext u
    rw [at_eval_restrZ a _ h.2]

theorem at_ltV_restrZ (Z : ℕ) : ∀ (a : AT) (ctx : List ℕ), atOK sn st sz a = true →
    atLtV (restrZ sn st sz E) Z ctx a → atLtV E Z ctx a
  | .nil, _, _, _ => trivial
  | .one x q, ctx, hok, h => by
    simp only [atOK, Bool.and_eq_true] at hok
    simp only [atLtV] at h ⊢
    exact ⟨ne_lt_restrZ ctx Z x hok.1 h.1, ne_lt_restrZ ctx Z q hok.2 h.2⟩
  | .app a b, ctx, hok, h => by
    simp only [atOK, Bool.and_eq_true] at hok
    simp only [atLtV] at h ⊢
    exact ⟨at_ltV_restrZ Z a ctx hok.1 h.1, at_ltV_restrZ Z b ctx hok.2 h.2⟩
  | .ofFn k x q, ctx, hok, h => by
    simp only [atOK, Bool.and_eq_true] at hok
    simp only [atLtV] at h ⊢
    refine ⟨ne_lt_restrZ ctx Z k hok.1.1 h.1, fun u hu => ?_⟩
    have hu' : u < k.eval (restrZ sn st sz E) ctx := by rw [ne_eval_restrZ ctx k hok.1.1]; exact hu
    exact ⟨ne_lt_restrZ _ Z x hok.1.2 (h.2 u hu').1, ne_lt_restrZ _ Z q hok.2 (h.2 u hu').2⟩
  | .loop k a, ctx, hok, h => by
    simp only [atOK, Bool.and_eq_true] at hok
    simp only [atLtV] at h ⊢
    refine ⟨ne_lt_restrZ ctx Z k hok.1 h.1, fun u hu => ?_⟩
    have hu' : u < k.eval (restrZ sn st sz E) ctx := by rw [ne_eval_restrZ ctx k hok.1]; exact hu
    exact at_ltV_restrZ Z a _ hok.2 (h.2 u hu')
  | .loopIf k c a, ctx, hok, h => by
    simp only [atOK, Bool.and_eq_true] at hok
    simp only [atLtV] at h ⊢
    refine ⟨ne_lt_restrZ ctx Z k hok.1.1 h.1, fun u hu => ?_⟩
    have hu' : u < k.eval (restrZ sn st sz E) ctx := by rw [ne_eval_restrZ ctx k hok.1.1]; exact hu
    exact ⟨ze_lt_restrZ _ Z c hok.1.2 (h.2 u hu').1, at_ltV_restrZ Z a _ hok.2 (h.2 u hu').2⟩

/-- The masks of a gadget call with one output. -/
def g1OK (sn st sz : ℕ → Bool) : G1 → Bool
  | .eqC B x => neOK sn st B && neOK sn st x
  | .xorR k => neOK sn st k
  | .cand m => neOK sn st m
  | .selS t => neOK sn st t
  | .fsq m rt h => neOK sn st m && zeOK sn st sz rt && neOK sn st h
  | .subsF B idx k c => neOK sn st B && neOK sn st idx && neOK sn st k && zeOK sn st sz c
  | .lin c K cond => zeOK sn st sz c && neOK sn st K && zeOK sn st sz cond
  | .norR m => neOK sn st m
  | .addsF e k c => neOK sn st e && neOK sn st k && zeOK sn st sz c
  | .leC B x => neOK sn st B && neOK sn st x
  | .addNor e => neOK sn st e
  | .andR k => neOK sn st k
  | .orR k => neOK sn st k
  | _ => true

/-- The masks of a gadget call with an output word. -/
def gcOK (sn st sz : ℕ → Bool) : GC → Bool
  | .nil => true
  | .fmul m rd => neOK sn st m && zeOK sn st sz rd
  | .faddMul m rd => neOK sn st m && zeOK sn st sz rd
  | .incR B => neOK sn st B
  | .negR e => neOK sn st e
  | .sumExt B s l => neOK sn st B && neOK sn st s && neOK sn st l

theorem g1_pv_restrZ (ctx : List ℕ) : ∀ g : G1, g1OK sn st sz g = true →
    g.pv (restrZ sn st sz E) ctx = g.pv E ctx := by
  intro g hok
  have e := fun (a : NE) (h : neOK sn st a = true) => ne_eval_restrZ (sz := sz) (E := E) ctx a h
  cases g with
  | eqC B x =>
    simp only [g1OK, Bool.and_eq_true] at hok
    simp only [G1.pv, e B hok.1, e x hok.2]
  | xorR k => simp only [G1.pv, e k hok]
  | cand m => simp only [G1.pv, e m hok]
  | selS t => simp only [G1.pv, e t hok]
  | fsq m rt hh =>
    simp only [g1OK, Bool.and_eq_true] at hok
    simp only [G1.pv, e m hok.1.1, e hh hok.2]
  | subsF B idx k c =>
    simp only [g1OK, Bool.and_eq_true] at hok
    simp only [G1.pv, e B hok.1.1.1, e idx hok.1.1.2, e k hok.1.2]
  | lin c K cond =>
    simp only [g1OK, Bool.and_eq_true] at hok
    simp only [G1.pv, e K hok.1.2]
  | norR m => simp only [G1.pv, e m hok]
  | addsF e' k c =>
    simp only [g1OK, Bool.and_eq_true] at hok
    simp only [G1.pv, e e' hok.1.1, e k hok.1.2]
  | leC B x =>
    simp only [g1OK, Bool.and_eq_true] at hok
    simp only [G1.pv, e B hok.1, e x hok.2]
  | addNor e' => simp only [G1.pv, e e' hok]
  | andR k => simp only [G1.pv, e k hok]
  | orR k => simp only [G1.pv, e k hok]
  | k0 => rfl
  | k1 => rfl
  | nt0 => rfl
  | an01 => rfl
  | anNt => rfl
  | mx012 => rfl
  | mxNw => rfl

theorem gc_pv_restrZ (ctx : List ℕ) : ∀ g : GC, gcOK sn st sz g = true →
    g.pv (restrZ sn st sz E) ctx = g.pv E ctx := by
  intro g hok
  have e := fun (a : NE) (h : neOK sn st a = true) => ne_eval_restrZ (sz := sz) (E := E) ctx a h
  cases g with
  | nil => rfl
  | fmul m rd =>
    simp only [gcOK, Bool.and_eq_true] at hok
    simp only [GC.pv, e m hok.1]
  | faddMul m rd =>
    simp only [gcOK, Bool.and_eq_true] at hok
    simp only [GC.pv, e m hok.1]
  | incR B => simp only [GC.pv, e B hok]
  | negR e' => simp only [GC.pv, e e' hok]
  | sumExt B s' l =>
    simp only [gcOK, Bool.and_eq_true] at hok
    simp only [GC.pv, e B hok.1.1, e s' hok.1.2, e l hok.2]

theorem g1_ltV_restrZ (Z : ℕ) (ctx : List ℕ) : ∀ g : G1, g1OK sn st sz g = true →
    g1LtV (restrZ sn st sz E) Z ctx g → g1LtV E Z ctx g := by
  intro g hok h
  cases g with
  | eqC B x =>
    simp only [g1OK, Bool.and_eq_true] at hok
    exact ⟨ne_lt_restrZ ctx Z B hok.1 h.1, ne_lt_restrZ ctx Z x hok.2 h.2⟩
  | xorR k => exact ne_lt_restrZ ctx Z k hok h
  | cand m => exact ne_lt_restrZ ctx Z m hok h
  | selS t => exact ne_lt_restrZ ctx Z t hok h
  | fsq m rt hh =>
    simp only [g1OK, Bool.and_eq_true] at hok
    refine ⟨ne_lt_restrZ ctx Z m hok.1.1 h.1, ne_lt_restrZ ctx Z hh hok.2 h.2.1, fun u hu => ?_⟩
    have hu' : u < m.eval (restrZ sn st sz E) ctx := by rw [ne_eval_restrZ ctx m hok.1.1]; exact hu
    have := h.2.2 u hu'
    rw [ne_eval_restrZ ctx hh hok.2] at this
    exact ze_lt_restrZ _ Z rt hok.1.2 this
  | subsF B idx k c =>
    simp only [g1OK, Bool.and_eq_true] at hok
    refine ⟨ne_lt_restrZ ctx Z B hok.1.1.1 h.1, ne_lt_restrZ ctx Z idx hok.1.1.2 h.2.1,
      ne_lt_restrZ ctx Z k hok.1.2 h.2.2.1, fun u hu => ?_⟩
    have hu' : u < k.eval (restrZ sn st sz E) ctx := by rw [ne_eval_restrZ ctx k hok.1.2]; exact hu
    exact ze_lt_restrZ _ Z c hok.2 (h.2.2.2 u hu')
  | lin c K cond =>
    simp only [g1OK, Bool.and_eq_true] at hok
    refine ⟨ze_lt_restrZ ctx Z c hok.1.1 h.1, ne_lt_restrZ ctx Z K hok.1.2 h.2.1, fun q hq => ?_⟩
    have hq' : q < K.eval (restrZ sn st sz E) ctx := by rw [ne_eval_restrZ ctx K hok.1.2]; exact hq
    exact ze_lt_restrZ _ Z cond hok.2 (h.2.2 q hq')
  | norR m => exact ne_lt_restrZ ctx Z m hok h
  | addsF e k c =>
    simp only [g1OK, Bool.and_eq_true] at hok
    refine ⟨ne_lt_restrZ ctx Z e hok.1.1 h.1, ne_lt_restrZ ctx Z k hok.1.2 h.2.1, fun u hu => ?_⟩
    have hu' : u < k.eval (restrZ sn st sz E) ctx := by rw [ne_eval_restrZ ctx k hok.1.2]; exact hu
    exact ze_lt_restrZ _ Z c hok.2 (h.2.2 u hu')
  | leC B x =>
    simp only [g1OK, Bool.and_eq_true] at hok
    exact ⟨ne_lt_restrZ ctx Z B hok.1 h.1, ne_lt_restrZ ctx Z x hok.2 h.2⟩
  | addNor e => exact ne_lt_restrZ ctx Z e hok h
  | andR k => exact ne_lt_restrZ ctx Z k hok h
  | orR k => exact ne_lt_restrZ ctx Z k hok h
  | k0 => trivial
  | k1 => trivial
  | nt0 => trivial
  | an01 => trivial
  | anNt => trivial
  | mx012 => trivial
  | mxNw => trivial

theorem gc_ltV_restrZ (Z : ℕ) (ctx : List ℕ) : ∀ g : GC, gcOK sn st sz g = true →
    gcLtV (restrZ sn st sz E) Z ctx g → gcLtV E Z ctx g := by
  intro g hok h
  cases g with
  | nil => trivial
  | fmul m rd =>
    simp only [gcOK, Bool.and_eq_true] at hok
    refine ⟨ne_lt_restrZ ctx Z m hok.1 h.1, fun d hd hh hhh => ?_⟩
    rw [← ne_eval_restrZ (sz := sz) ctx m hok.1] at hd hhh
    exact ze_lt_restrZ _ Z rd hok.2 (h.2 d hd hh hhh)
  | faddMul m rd =>
    simp only [gcOK, Bool.and_eq_true] at hok
    refine ⟨ne_lt_restrZ ctx Z m hok.1 h.1, fun d hd hh hhh => ?_⟩
    rw [← ne_eval_restrZ (sz := sz) ctx m hok.1] at hd hhh
    exact ze_lt_restrZ _ Z rd hok.2 (h.2 d hd hh hhh)
  | incR B => exact ne_lt_restrZ ctx Z B hok h
  | negR e => exact ne_lt_restrZ ctx Z e hok h
  | sumExt B s l =>
    simp only [gcOK, Bool.and_eq_true] at hok
    exact ⟨ne_lt_restrZ ctx Z B hok.1.1 h.1, ne_lt_restrZ ctx Z s hok.1.2 h.2.1,
      ne_lt_restrZ ctx Z l hok.2 h.2.2⟩

/-! ### Word entries: the constants at the wide width from the one-width bound in `E` -/

theorem re_ltV2 (Zs Zb : ℕ) : ∀ (t : RT.RE) (ctx : List ℕ), reOK sn st t = true →
    reLtV E Zb Zb ctx t → reLtV (restrZ sn st sz E) Zs Zs ctx t → reLtV E Zs Zb ctx t
  | .var a, ctx, hok, _, h2 => by
    simp only [reOK] at hok
    simp only [reLtV] at h2 ⊢
    exact ne_lt_restrZ ctx Zs a hok h2
  | .cst z, ctx, _, h1, _ => by
    simp only [reLtV] at h1 ⊢; exact h1
  | .add x y, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [reLtV] at h1 h2 ⊢
    exact ⟨re_ltV2 Zs Zb x ctx hok.1 h1.1 h2.1, re_ltV2 Zs Zb y ctx hok.2 h1.2 h2.2⟩
  | .sub x y, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [reLtV] at h1 h2 ⊢
    exact ⟨re_ltV2 Zs Zb x ctx hok.1 h1.1 h2.1, re_ltV2 Zs Zb y ctx hok.2 h1.2 h2.2⟩
  | .mul x y, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [reLtV] at h1 h2 ⊢
    exact ⟨re_ltV2 Zs Zb x ctx hok.1 h1.1 h2.1, re_ltV2 Zs Zb y ctx hok.2 h1.2 h2.2⟩
  | .sar x c, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [reLtV] at h1 h2 ⊢
    exact ⟨re_ltV2 Zs Zb x ctx hok.1 h1.1 h2.1, ne_lt_restrZ ctx Zs c hok.2 h2.2⟩
  | .sumE m t, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [reLtV] at h1 h2 ⊢
    refine ⟨ne_lt_restrZ ctx Zs m hok.1 h2.1, fun r hr => ?_⟩
    have hr' : r < m.eval (restrZ sn st sz E) ctx := by rw [ne_eval_restrZ ctx m hok.1]; exact hr
    exact re_ltV2 Zs Zb t (ctx ++ [r]) hok.2 (h1.2 r hr) (h2.2 r hr')
  | .sumF m t, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [reLtV] at h1 h2 ⊢
    refine ⟨ne_lt_restrZ ctx Zs m hok.1 h2.1, fun r hr => ?_⟩
    have hr' : r < m.eval (restrZ sn st sz E) ctx := by rw [ne_eval_restrZ ctx m hok.1]; exact hr
    exact re_ltV2 Zs Zb t (ctx ++ [r]) hok.2 (h1.2 r hr) (h2.2 r hr')
  | .ite _ x y a b, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [reLtV] at h1 h2 ⊢
    exact ⟨ne_lt_restrZ ctx Zs x hok.1.1.1 h2.1, ne_lt_restrZ ctx Zs y hok.1.1.2 h2.2.1,
      re_ltV2 Zs Zb a ctx hok.1.2 h1.2.2.1 h2.2.2.1, re_ltV2 Zs Zb b ctx hok.2 h1.2.2.2 h2.2.2.2⟩
  | .letN a t, ctx, hok, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hok
    simp only [reLtV] at h1 h2 ⊢
    rw [ne_eval_restrZ ctx a hok.1] at h2
    exact ⟨ne_lt_restrZ ctx Zs a hok.1 h2.1, re_ltV2 Zs Zb t _ hok.2 h1.2 h2.2⟩

theorem xt_ltV2 (Zs Zb : ℕ) : ∀ (t : RT.XT) (ctx : List ℕ), xtOK sn st t = true →
    xtLtV E Zb Zb ctx t → xtLtV (restrZ sn st sz E) Zs Zs ctx t → xtLtV E Zs Zb ctx t
  | .e t, ctx, hok, h1, h2 => by
    simp only [xtOK] at hok
    simp only [xtLtV] at h1 h2 ⊢
    exact re_ltV2 Zs Zb t ctx hok h1 h2
  | .div a c, ctx, hok, _, h2 => by
    simp only [xtOK, Bool.and_eq_true] at hok
    simp only [xtLtV] at h2 ⊢
    exact ⟨ne_lt_restrZ ctx Zs a hok.1 h2.1, ne_lt_restrZ ctx Zs c hok.2 h2.2⟩
  | .sqrt a, ctx, hok, _, h2 => by
    simp only [xtOK] at hok
    simp only [xtLtV] at h2 ⊢
    exact ne_lt_restrZ ctx Zs a hok h2
  | .ite _ x y a b, ctx, hok, h1, h2 => by
    simp only [xtOK, Bool.and_eq_true] at hok
    simp only [xtLtV] at h1 h2 ⊢
    exact ⟨ne_lt_restrZ ctx Zs x hok.1.1.1 h2.1, ne_lt_restrZ ctx Zs y hok.1.1.2 h2.2.1,
      xt_ltV2 Zs Zb a ctx hok.1.2 h1.2.2.1 h2.2.2.1, xt_ltV2 Zs Zb b ctx hok.2 h1.2.2.2 h2.2.2.2⟩

/--  The masks of an entry template (`xtOK` for a word entry: the numbers outside `.cst`). -/
def ytOK (sn st sz : ℕ → Bool) : YT → Bool
  | .wd t => xtOK sn st t
  | .bc1 a g => atOK sn st sz a && g1OK sn st sz g
  | .bcE a g => atOK sn st sz a && gcOK sn st sz g
  | .bcH a g h => atOK sn st sz a && gcOK sn st sz g && neOK sn st h
  | .raw a k => atOK sn st sz a && neOK sn st k
  | .ite _ x y a b => neOK sn st x && neOK sn st y && ytOK sn st sz a && ytOK sn st sz b

/-- The masks of a program template. -/
def ypOK (sn st sz : ℕ → Bool) : YP → Bool
  | .nil => true
  | .one t => ytOK sn st sz t
  | .app p q => ypOK sn st sz p && ypOK sn st sz q
  | .ofFn m t => neOK sn st m && ytOK sn st sz t
  | .loop m q => neOK sn st m && ypOK sn st sz q
  | .letN a q => neOK sn st a && ypOK sn st sz q

theorem yt_ltV (Zs Zb : ℕ) : ∀ (t : YT) (ctx : List ℕ), ytOK sn st sz t = true →
    ytLtV E Zb Zb ctx t → ytLtV (restrZ sn st sz E) Zs Zs ctx t → ytLtV E Zs Zb ctx t
  | .wd t, ctx, hok, h1, h2 => by
    simp only [ytOK] at hok
    simp only [ytLtV] at h1 h2 ⊢
    exact xt_ltV2 Zs Zb t ctx hok h1 h2
  | .bc1 a g, ctx, hok, _, h2 => by
    simp only [ytOK, Bool.and_eq_true] at hok
    simp only [ytLtV] at h2 ⊢
    rw [at_eval_restrZ a ctx hok.1, g1_pv_restrZ ctx g hok.2] at h2
    exact ⟨at_ltV_restrZ Zs a ctx hok.1 h2.1, g1_ltV_restrZ Zs ctx g hok.2 h2.2.1, h2.2.2⟩
  | .bcE a g, ctx, hok, _, h2 => by
    simp only [ytOK, Bool.and_eq_true] at hok
    simp only [ytLtV] at h2 ⊢
    rw [at_eval_restrZ a ctx hok.1, gc_pv_restrZ ctx g hok.2] at h2
    exact ⟨at_ltV_restrZ Zs a ctx hok.1 h2.1, gc_ltV_restrZ Zs ctx g hok.2 h2.2.1, h2.2.2⟩
  | .bcH a g hh, ctx, hok, _, h2 => by
    simp only [ytOK, Bool.and_eq_true] at hok
    simp only [ytLtV] at h2 ⊢
    rw [at_eval_restrZ a ctx hok.1.1, gc_pv_restrZ ctx g hok.1.2] at h2
    exact ⟨at_ltV_restrZ Zs a ctx hok.1.1 h2.1, gc_ltV_restrZ Zs ctx g hok.1.2 h2.2.1,
      ne_lt_restrZ ctx Zs hh hok.2 h2.2.2.1, h2.2.2.2⟩
  | .raw a k, ctx, hok, _, h2 => by
    simp only [ytOK, Bool.and_eq_true] at hok
    simp only [ytLtV] at h2 ⊢
    rw [at_eval_restrZ a ctx hok.1, ne_eval_restrZ ctx k hok.2] at h2
    exact ⟨at_ltV_restrZ Zs a ctx hok.1 h2.1, ne_lt_restrZ ctx Zs k hok.2 h2.2.1, h2.2.2⟩
  | .ite _ x y a b, ctx, hok, h1, h2 => by
    simp only [ytOK, Bool.and_eq_true] at hok
    simp only [ytLtV] at h1 h2 ⊢
    exact ⟨ne_lt_restrZ ctx Zs x hok.1.1.1 h2.1, ne_lt_restrZ ctx Zs y hok.1.1.2 h2.2.1,
      yt_ltV Zs Zb a ctx hok.1.2 h1.2.2.1 h2.2.2.1, yt_ltV Zs Zb b ctx hok.2 h1.2.2.2 h2.2.2.2⟩

/-- **The two-width bound of a template with Boolean blocks from two one-width bounds**: the template at the
wide width in `E`, and at the index width in the restriction of `E` to the masked numbers and integer tables. -/
theorem ypLtV_of_restrZ (Zs Zb : ℕ) : ∀ (q : YP) (ctx : List ℕ), ypOK sn st sz q = true →
    ypLtV E Zb Zb ctx q → ypLtV (restrZ sn st sz E) Zs Zs ctx q → ypLtV E Zs Zb ctx q
  | .nil, _, _, _, _ => trivial
  | .one t, ctx, hok, h1, h2 => by
    simp only [ypOK] at hok
    simp only [ypLtV] at h1 h2 ⊢
    exact yt_ltV Zs Zb t ctx hok h1 h2
  | .app p q, ctx, hok, h1, h2 => by
    simp only [ypOK, Bool.and_eq_true] at hok
    simp only [ypLtV] at h1 h2 ⊢
    exact ⟨ypLtV_of_restrZ Zs Zb p ctx hok.1 h1.1 h2.1, ypLtV_of_restrZ Zs Zb q ctx hok.2 h1.2 h2.2⟩
  | .ofFn m t, ctx, hok, h1, h2 => by
    simp only [ypOK, Bool.and_eq_true] at hok
    simp only [ypLtV] at h1 h2 ⊢
    refine ⟨ne_lt_restrZ ctx Zs m hok.1 h2.1, fun u hu => ?_⟩
    have hu' : u < m.eval (restrZ sn st sz E) ctx := by rw [ne_eval_restrZ ctx m hok.1]; exact hu
    exact yt_ltV Zs Zb t (ctx ++ [u]) hok.2 (h1.2 u hu) (h2.2 u hu')
  | .loop m q, ctx, hok, h1, h2 => by
    simp only [ypOK, Bool.and_eq_true] at hok
    simp only [ypLtV] at h1 h2 ⊢
    refine ⟨ne_lt_restrZ ctx Zs m hok.1 h2.1, fun u hu => ?_⟩
    have hu' : u < m.eval (restrZ sn st sz E) ctx := by rw [ne_eval_restrZ ctx m hok.1]; exact hu
    exact ypLtV_of_restrZ Zs Zb q (ctx ++ [u]) hok.2 (h1.2 u hu) (h2.2 u hu')
  | .letN a q, ctx, hok, h1, h2 => by
    simp only [ypOK, Bool.and_eq_true] at hok
    simp only [ypLtV] at h1 h2 ⊢
    rw [ne_eval_restrZ ctx a hok.1] at h2
    exact ⟨ne_lt_restrZ ctx Zs a hok.1 h2.1, ypLtV_of_restrZ Zs Zb q _ hok.2 h1.2 h2.2⟩

/-- The restriction is bounded by the bound of the masked numbers and integer tables. -/
theorem envB_restrZ {M : ℕ} (hn : ∀ i, sn i = true → E.en i ≤ M) (ht : ∀ t, st t = true → ∀ i, E.tn t i ≤ M)
    (hz : ∀ t, sz t = true → ∀ i, (E.tz t i).natAbs ≤ M) : EnvB (restrZ sn st sz E) M := by
  refine ⟨⟨fun i => ?_, fun t i => ?_⟩, fun _ => by simp [restrZ], fun t i => ?_⟩
  · simp only [restrZ]; split_ifs with h
    · exact hn i h
    · exact Nat.zero_le _
  · simp only [restrZ]; split_ifs with h
    · exact ht t h i
    · exact Nat.zero_le _
  · simp only [restrZ]; split_ifs with h
    · exact hz t h i
    · simp

end W11t

end D11G

end IBC

end LinearQuerySynthesis
