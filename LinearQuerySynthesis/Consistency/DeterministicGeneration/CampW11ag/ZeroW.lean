import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD4
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EVC2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.DefsV

set_option autoImplicit false

/-! # No wide constant once the constants' width is reached, at any index width -/

namespace LinearQuerySynthesis

namespace IBC

namespace W11ag

open Gen Refined D12 W12l

/--  `reBg_zero` at any index width `Zs` of the bound and any width `Z ≥ Zb` of the count. -/
theorem reBg_zeroW {E : Env} {Zs Zb Z : ℕ} (h : Zb ≤ Z) :
    ∀ (ctx : List ℕ) (t : RT.RE), reLtV E Zs Zb ctx t → reBg E Z ctx t = 0
  | _, .var _, _ => by simp only [reBg]
  | ctx, .cst z, hz => by
    have hz' := _root_.LinearQuerySynthesis.IBC.D12.W12b.ze_lt_mono (pow_mono' h) hz
    simp only [reBg, hz', ↓reduceIte]
  | ctx, .add x y, hh => by simp only [reBg, reBg_zeroW h ctx x hh.1, reBg_zeroW h ctx y hh.2]
  | ctx, .sub x y, hh => by simp only [reBg, reBg_zeroW h ctx x hh.1, reBg_zeroW h ctx y hh.2]
  | ctx, .mul x y, hh => by simp only [reBg, reBg_zeroW h ctx x hh.1, reBg_zeroW h ctx y hh.2]
  | ctx, .sar x _, hh => by simp only [reBg]; exact reBg_zeroW h ctx x hh.1
  | ctx, .sumE _ t, hh => by
    simp only [reBg]
    refine List.sum_eq_zero (fun x hx => ?_)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact reBg_zeroW h _ t (hh.2 r (List.mem_range.1 hr))
  | ctx, .sumF _ t, hh => by
    simp only [reBg]
    refine List.sum_eq_zero (fun x hx => ?_)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact reBg_zeroW h _ t (hh.2 r (List.mem_range.1 hr))
  | ctx, .ite c x y a b, hh => by
    simp only [reBg]
    split
    · exact reBg_zeroW h ctx a hh.2.2.1
    · exact reBg_zeroW h ctx b hh.2.2.2
  | _, .letN _ t, hh => by simp only [reBg]; exact reBg_zeroW h _ t hh.2

/--  `xtBg_zero` at any index width `Zs` of the bound and any width `Z ≥ Zb` of the count. -/
theorem xtBg_zeroW {E : Env} {Zs Zb Z : ℕ} (h : Zb ≤ Z) :
    ∀ (ctx : List ℕ) (t : RT.XT), xtLtV E Zs Zb ctx t → xtBg E Z ctx t = 0
  | ctx, .e t, hh => by simp only [xtBg]; exact reBg_zeroW h ctx t hh
  | _, .div _ _, _ => by simp only [xtBg]
  | _, .sqrt _, _ => by simp only [xtBg]
  | ctx, .ite c x y a b, hh => by
    simp only [xtBg]
    split
    · exact xtBg_zeroW h ctx a hh.2.2.1
    · exact xtBg_zeroW h ctx b hh.2.2.2

end W11ag

end IBC

end LinearQuerySynthesis
