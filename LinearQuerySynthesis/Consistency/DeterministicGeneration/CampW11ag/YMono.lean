import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.ZeroW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD4
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EVC2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.DefsV

set_option autoImplicit false

/-!
# The template cost model `ycm` is width-monotone

* **`ypLtV_mono`**: the two-width bound survives larger widths (`XT` word-expression case via
 `xtLtV_mono`; Boolean-block case via `atLtV_mono`, `g1LtV_mono`, `gcLtV_mono`, `ytLtV_mono`);
* **`ypBg_anti`**: a larger index width has no more wide constants (`XT` word-expression case via
 `xtBg_anti`; Boolean blocks introduce no wide constants);
* **`ypBg_zeroW`**: no wide constant occurs at any width `Z ≥ Zb` once the bound holds at `(Zs, Zb)`
 for any `Zs` (`XT` word-expression case via `xtBg_zeroW` in `CampW11ag/ZeroW.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11ag

open Gen Refined Refined.YGen D12 W12l D11G

/-! ### The two-width bound -/

theorem atLtV_mono {E : Env} {Zs Zs' : ℕ} (hs : Zs ≤ Zs') :
    ∀ (ctx : List ℕ) (a : AT), atLtV E Zs ctx a → atLtV E Zs' ctx a
  | _, .nil, _ => trivial
  | _, .one _ _, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2⟩
  | ctx, .app a c, h => ⟨atLtV_mono hs ctx a h.1, atLtV_mono hs ctx c h.2⟩
  | _, .ofFn _ _ _, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, fun u hu =>
      ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) (h.2 u hu).1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) (h.2 u hu).2⟩⟩
  | _, .loop _ a, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, fun u hu => atLtV_mono hs _ a (h.2 u hu)⟩
  | _, .loopIf _ _ a, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, fun u hu =>
      ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ze_lt_mono (pow_mono' hs) (h.2 u hu).1, atLtV_mono hs _ a (h.2 u hu).2⟩⟩

theorem g1LtV_mono {E : Env} {Zs Zs' : ℕ} (hs : Zs ≤ Zs') (ctx : List ℕ) :
    ∀ g : G1, g1LtV E Zs ctx g → g1LtV E Zs' ctx g
  | .k0, _ => trivial
  | .k1, _ => trivial
  | .nt0, _ => trivial
  | .an01, _ => trivial
  | .anNt, _ => trivial
  | .mx012, _ => trivial
  | .mxNw, _ => trivial
  | .eqC _ _, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2⟩
  | .xorR _, h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h
  | .cand _, h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h
  | .selS _, h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h
  | .fsq _ _ _, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2.1,
      fun u hu => _root_.LinearQuerySynthesis.IBC.D12.W12b.ze_lt_mono (pow_mono' hs) (h.2.2 u hu)⟩
  | .subsF _ _ _ _, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2.1,
      _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2.2.1, fun u hu => _root_.LinearQuerySynthesis.IBC.D12.W12b.ze_lt_mono (pow_mono' hs) (h.2.2.2 u hu)⟩
  | .lin _ _ _, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ze_lt_mono (pow_mono' hs) h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2.1,
      fun q hq => _root_.LinearQuerySynthesis.IBC.D12.W12b.ze_lt_mono (pow_mono' hs) (h.2.2 q hq)⟩
  | .norR _, h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h
  | .addsF _ _ _, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2.1,
      fun u hu => _root_.LinearQuerySynthesis.IBC.D12.W12b.ze_lt_mono (pow_mono' hs) (h.2.2 u hu)⟩
  | .leC _ _, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2⟩
  | .addNor _, h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h
  | .andR _, h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h
  | .orR _, h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h

theorem gcLtV_mono {E : Env} {Zs Zs' : ℕ} (hs : Zs ≤ Zs') (ctx : List ℕ) :
    ∀ g : GC, gcLtV E Zs ctx g → gcLtV E Zs' ctx g
  | .nil, _ => trivial
  | .fmul _ _, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1,
      fun d hd k hk => _root_.LinearQuerySynthesis.IBC.D12.W12b.ze_lt_mono (pow_mono' hs) (h.2 d hd k hk)⟩
  | .faddMul _ _, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1,
      fun d hd k hk => _root_.LinearQuerySynthesis.IBC.D12.W12b.ze_lt_mono (pow_mono' hs) (h.2 d hd k hk)⟩
  | .incR _, h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h
  | .negR _, h => _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h
  | .sumExt _ _ _, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2.1,
      _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2.2⟩

theorem ytLtV_mono {E : Env} {Zs Zb Zs' Zb' : ℕ} (hs : Zs ≤ Zs') (hb : Zb ≤ Zb') :
    ∀ (ctx : List ℕ) (t : YT), ytLtV E Zs Zb ctx t → ytLtV E Zs' Zb' ctx t
  | ctx, .wd t, h => xtLtV_mono hs hb ctx t h
  | ctx, .bc1 a g, h => ⟨atLtV_mono hs ctx a h.1, g1LtV_mono hs ctx g h.2.1,
      lt_of_lt_of_le h.2.2 (pow_mono' hs)⟩
  | ctx, .bcE a g, h => ⟨atLtV_mono hs ctx a h.1, gcLtV_mono hs ctx g h.2.1,
      lt_of_lt_of_le h.2.2 (pow_mono' hs)⟩
  | ctx, .bcH a g _, h => ⟨atLtV_mono hs ctx a h.1, gcLtV_mono hs ctx g h.2.1,
      _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2.2.1, lt_of_lt_of_le h.2.2.2 (pow_mono' hs)⟩
  | ctx, .raw a _, h => ⟨atLtV_mono hs ctx a h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2.1,
      lt_of_lt_of_le h.2.2 (pow_mono' hs)⟩
  | ctx, .ite _ _ _ a c, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, _root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.2.1,
      ytLtV_mono hs hb ctx a h.2.2.1, ytLtV_mono hs hb ctx c h.2.2.2⟩

/-- **The two-width bound of a template survives larger widths** (any context). -/
theorem ypLtV_mono {E : Env} {Zs Zb Zs' Zb' : ℕ} (hs : Zs ≤ Zs') (hb : Zb ≤ Zb') :
    ∀ (ctx : List ℕ) (q : YP), ypLtV E Zs Zb ctx q → ypLtV E Zs' Zb' ctx q
  | _, .nil, _ => trivial
  | ctx, .one t, h => ytLtV_mono hs hb ctx t h
  | ctx, .app p q, h => ⟨ypLtV_mono hs hb ctx p h.1, ypLtV_mono hs hb ctx q h.2⟩
  | _, .ofFn _ t, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, fun u hu => ytLtV_mono hs hb _ t (h.2 u hu)⟩
  | _, .loop _ q, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, fun u hu => ypLtV_mono hs hb _ q (h.2 u hu)⟩
  | _, .letN _ q, h => ⟨_root_.LinearQuerySynthesis.IBC.D12.W12b.ne_lt_mono (pow_mono' hs) h.1, ypLtV_mono hs hb _ q h.2⟩

/-! ### The wide constants -/

theorem ytBg_anti (E : Env) {Zs Zs' : ℕ} (h : Zs ≤ Zs') :
    ∀ (ctx : List ℕ) (t : YT), ytBg E Zs' ctx t ≤ ytBg E Zs ctx t
  | ctx, .wd t => by simp only [ytBg]; exact _root_.LinearQuerySynthesis.IBC.D12.W12b.xtBg_anti E h ctx t
  | _, .bc1 _ _ => Nat.le_of_eq rfl
  | _, .bcE _ _ => Nat.le_of_eq rfl
  | _, .bcH _ _ _ => Nat.le_of_eq rfl
  | _, .raw _ _ => Nat.le_of_eq rfl
  | ctx, .ite c x y a b => by
    simp only [ytBg]
    by_cases hc : c.test (NE.eval E ctx x) (NE.eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; exact ytBg_anti E h ctx a
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact ytBg_anti E h ctx b

/-- **A larger index width has no more wide constants** (any context). -/
theorem ypBg_anti (E : Env) {Zs Zs' : ℕ} (h : Zs ≤ Zs') :
    ∀ (ctx : List ℕ) (q : YP), ypBg E Zs' ctx q ≤ ypBg E Zs ctx q
  | _, .nil => Nat.le_of_eq rfl
  | ctx, .one t => ytBg_anti E h ctx t
  | ctx, .app p q => by
    have := ypBg_anti E h ctx p; have := ypBg_anti E h ctx q; simp only [ypBg]; omega
  | ctx, .ofFn m t => by
    simp only [ypBg]
    exact List.sum_le_sum (fun u _ => ytBg_anti E h (ctx ++ [u]) t)
  | ctx, .loop m q => by
    simp only [ypBg]
    exact List.sum_le_sum (fun u _ => ypBg_anti E h (ctx ++ [u]) q)
  | ctx, .letN a q => ypBg_anti E h _ q

theorem ytBg_zeroW {E : Env} {Zs Zb Z : ℕ} (h : Zb ≤ Z) :
    ∀ (ctx : List ℕ) (t : YT), ytLtV E Zs Zb ctx t → ytBg E Z ctx t = 0
  | ctx, .wd t, hh => xtBg_zeroW h ctx t hh
  | _, .bc1 _ _, _ => rfl
  | _, .bcE _ _, _ => rfl
  | _, .bcH _ _ _, _ => rfl
  | _, .raw _ _, _ => rfl
  | ctx, .ite c x y a b, hh => by
    simp only [ytBg]
    split
    · exact ytBg_zeroW h ctx a hh.2.2.1
    · exact ytBg_zeroW h ctx b hh.2.2.2

/-- **No wide constant at any width `Z ≥ Zb`** once the two-width bound holds at `(Zs, Zb)`, any `Zs`, any
context. -/
theorem ypBg_zeroW {E : Env} {Zs Zb Z : ℕ} (h : Zb ≤ Z) :
    ∀ (ctx : List ℕ) (q : YP), ypLtV E Zs Zb ctx q → ypBg E Z ctx q = 0
  | _, .nil, _ => rfl
  | ctx, .one t, hh => ytBg_zeroW h ctx t hh
  | ctx, .app p q, hh => by simp only [ypBg, ypBg_zeroW h ctx p hh.1, ypBg_zeroW h ctx q hh.2]
  | _, .ofFn _ t, hh => by
    simp only [ypBg]
    refine List.sum_eq_zero (fun x hx => ?_)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    exact ytBg_zeroW h _ t (hh.2 u (List.mem_range.1 hu))
  | _, .loop _ q, hh => by
    simp only [ypBg]
    refine List.sum_eq_zero (fun x hx => ?_)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    exact ypBg_zeroW h _ q (hh.2 u (List.mem_range.1 hu))
  | _, .letN _ q, hh => ypBg_zeroW h _ q hh.2

/-! ### The target -/

/-- **`W11ag.ycm_mono`: the Boolean-block template cost model `ycm` is width-monotone (`YMonoY ycm`).** -/
theorem ycm_mono : YMonoY ycm := by
  refine ⟨?_, ?_, ?_⟩
  · intro E q Zs Zb Zs' Zb' hs hb h
    exact ypLtV_mono hs hb [] q h
  · intro E q Zs Zs' hs
    exact ypBg_anti E hs [] q
  · intro E q Zs Zb Zs' h hb
    exact ypBg_zeroW hb [] q h

end W11ag

end IBC

end LinearQuerySynthesis
