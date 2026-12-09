import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Core
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Block

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen
open W11aeT BCY

def argsOf (y : CSY) (args : List (ℕ × ℕ)) : List (ℕ × ℕ) := args.map fun a => (y.vm a.1, a.2)

def result (F : Fx) (y : CSY) (args : List (ℕ × ℕ)) (gs : List Gt) (os : List ℕ) :=
  YC.ycompIns F.W F.z0 F.z1 y.k y.R y.c (.bc (argsOf y args) gs os)

theorem next_block (F : Fx) (y : CSY) (args : List (ℕ × ℕ)) (gs : List Gt) (os : List ℕ) :
    y.next F [.bc args gs os] = ⟨y.k + (result F y args gs os).1.length,
      Function.update y.R y.nv (result F y args gs os).2.1, Function.update y.vm y.t y.nv,
      y.t + 1, y.nv + 1, (result F y args gs os).2.2⟩ := by
  simp [CSY.next, CSY.gs, CSY.gc, CSY.lc, CSY.ins, result, argsOf, YC.yletsComp, YC.YE.comp, ycompC]

theorem reads {F : Fx} {y : CSY} {args : List (ℕ × ℕ)} {gs : List Gt} {os : List ℕ}
    (hy : GoodY F y) (hok : YC.YLetsOK [.bc args gs os] y.t) :
    YC.YIns.Reads y.nv (.bc (argsOf y args) gs os) := by
  have v : (YC.YE.bc args gs os).VarsLt y.t := hok 0 (by simp)
  obtain ⟨ha, hg, ho⟩ := v
  refine ⟨?_, by simpa [argsOf] using hg, by simpa [argsOf] using ho⟩
  intro pr hp
  obtain ⟨a, hm, rfl⟩ := List.mem_map.1 hp
  exact hy.good.vm a.1 (ha a hm)

theorem good_block {F : Fx} {y : CSY} {args : List (ℕ × ℕ)} {gs : List Gt} {os : List ℕ}
    (hy : GoodY F y)
    (hw : ∀ x ∈ (result F y args gs os).2.1, x < y.k + (result F y args gs os).1.length)
    (hca : BCY.CacheOK (F.Z+1) (y.k + (result F y args gs os).1.length) (result F y args gs os).2.2) :
    GoodY F (y.next F [.bc args gs os]) := by
  have hold := hy.good
  rw [next_block]
  refine ⟨⟨?_, ?_, by exact hold.z0.trans_le (Nat.le_add_right _ _),
    by exact hold.z1.trans_le (Nat.le_add_right _ _)⟩, (BCYc.cacheOK_iff _ _ _).1 hca |>.2⟩
  · intro u hu
    change Function.update y.vm y.t y.nv u < y.nv + 1
    by_cases h : u = y.t
    · simp [h]
    · rw [Function.update_of_ne h]; exact Nat.lt_succ_of_lt (hold.vm u (by change u < y.t; change u < y.t+1 at hu; omega))
  · intro l hl x hx
    change x ∈ Function.update y.R y.nv (result F y args gs os).2.1 l at hx
    by_cases h : l = y.nv
    · subst l; rw [Function.update_self] at hx; exact hw x hx
    · rw [Function.update_of_ne h] at hx
      exact (hold.below l (by change l < y.nv; change l < y.nv+1 at hl; omega) x hx).trans_le (Nat.le_add_right _ _)

theorem core_for_entry {Y : Lay} {F : Fx} {y : CSY} {s : St} {args : List (ℕ × ℕ)} {gs : List Gt}
    {os : List ℕ} {a b : ℕ}
    (hb4 : 4 ≤ b) (hroom : CacheRoom Y) (hga : 3 ≤ Y.g) (ha : Y.a ≤ a)
    (hbZ : b + 24 < 2 ^ (F.Z + 1)) (haZ : a + 9 < 2 ^ (F.Z + 1))
    (hy : GoodY F y) (hfit : FitY F y) (hr : RelY Y F (BCYc.crY Y F) y s)
    (hok : YC.YLetsOK [.bc args gs os] y.t) (hosW : os.length ≤ F.W)
    (hngZ : args.length + gs.length < 2 ^ F.Z)
    (hk : s.reg b = y.k) (hW : s.reg (b+1) = F.W) (hz : s.reg (b+2) = F.z0)
    (hm : s.reg (b+5) = y.nv) (hna : s.reg (b+9) = args.length) (hng : s.reg (b+10) = gs.length)
    (hno : s.reg (b+11) = os.length) (haw : LSt s a 0 (ATY.awOf F y.cs args))
    (hg : GSt s (a+1) args.length gs) (hos : LSt s (a+4) 0 os) :
    ∃ s', Step (BCYc.coreP b a (Y.a-6)) s s' (208 * (args.length + gs.length + F.W + 1) * U (F.Z+2) F.v) ∧
      s'.out = s.out ++ tp F (result F y args gs os).1 ∧
      s'.reg b = ((y.k + (result F y args gs os).1.length : ℕ) : ℤ) ∧
      Word s' (y.nv * F.W) (result F y args gs os).2.1 ∧ (result F y args gs os).2.1.length = F.W ∧
      GoodY F (y.next F [.bc args gs os]) ∧ BCYc.crY Y F (result F y args gs os).2.2 (cArr Y s') ∧
      (∀ i, (i < y.nv * F.W ∨ y.nv * F.W + F.W ≤ i) → s'.arr 1 i = s.arr 1 i) ∧
      (∀ A, A ≠ 1 → (A < Y.a-6 ∨ Y.a-6+4 < A) → (A < a+5 ∨ a+9 < A) → s'.arr A = s.arr A) ∧
      ∀ r, r ≠ b → (r < b+12 ∨ b+25 ≤ r) → s'.reg r = s.reg r := by
  obtain ⟨ca, cf⟩ := (BCYc.crY_iff ..).1 hr.cache
  have co := (BCYc.cacheOK_iff (F.Z+1) y.k y.c).2 ⟨cf, hy.cache⟩
  have fit : y.k + (y.nv + 2) * (F.W + 1) < 2 ^ F.Z := hfit.1
  have hpow : 2 ^ (F.Z+1) = 2 ^ F.Z * 2 := pow_succ _ _
  have len : (argsOf y args).length = args.length := List.length_map _
  have aw : ATY.awOf F y.cs args = awR F.z0 y.R (argsOf y args) := by
    simp [awR, argsOf, ATY.awOf, CSY.cs, List.map_map, Function.comp_def]
  rw [aw] at haw
  unfold CacheRoom at hroom
  obtain ⟨s', st, tap, kr, wo, le, bd, cb, co', win, ar, rr⟩ :=
    BCYc.coreP_spec (Z := F.Z+1) (b := b) (c := Y.a-6) (a := a) (z1 := F.z1) (k := y.k) (m := y.nv)
      hb4 (by omega) (by omega) hbZ haZ (reads hy hok) hy.good.below hy.good.z0 hosW
      (by rw [len,hpow]; omega) (by omega) (by omega) co (BCYc.ECtx.up hr.rel.ectx (by omega))
      hk hW hz hm (by simpa [len] using hna) hng hno haw (by simpa [len] using hg) hos ca
  exact ⟨s', by simpa [len] using st, tap, kr, wo, le, good_block hy bd co',
    (BCYc.crY_iff ..).2 ⟨cb, ((BCYc.cacheOK_iff ..).1 co').1⟩, win, ar, rr⟩

end LinearQuerySynthesis.IBC.D11G.GY.Block
