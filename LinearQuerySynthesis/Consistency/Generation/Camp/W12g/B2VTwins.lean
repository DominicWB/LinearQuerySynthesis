import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VKinds
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aWord
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.MulP

set_option autoImplicit false

/-!
# Nine non-constant word-arithmetic machine twins (`TwAddW` through `TwSqrt`)

Defines the nine two-width twin predicates and proves each existence witness from the underlying
`B1a.*_core` (addition, subtraction, replication, shift) and `B1b.*_explicit` (multiplication,
division, square root) lemmas.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace B2V

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- Machine-twin predicate for word-addition gates (`addWC`). -/
def TwAddW (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v k c oa ob : ℕ) (as bs : List ℕ), as.length = bs.length → b + a < 2 ^ Z →
      k + 5 * as.length < 2 ^ Z → c < 2 ^ Z → oa + as.length < 2 ^ Z → ob + bs.length < 2 ^ Z →
      (∀ x ∈ as, x < 2 ^ Z) → (∀ x ∈ bs, x < 2 ^ Z) →
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = c ∧ s.reg (b + 2) = as.length ∧
          s.reg (b + 3) = oa ∧ s.reg (b + 4) = ob ∧ Word s oa as ∧ Word s ob bs)
        (P b a) (addWC k as bs c) id 0 (fun _ => [])
        (K * ((addWC k as bs c).val.length + as.length + 1) * (v + cB Z))

/-- Existence witness for `TwAddW` via `B1a.twin_addWC_core`. -/
theorem twAddW_ex : ∃ (P : ℕ → ℕ → Prog) (K : ℕ), TwAddW P K := by
  exact ⟨fun b _ => B1a.addWP b, 500, B1a.twin_addWC_core⟩

/-- Machine-twin predicate for word-addition output wires (`addSumC`). -/
def TwAddS (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v k c oa ob o : ℕ) (as bs : List ℕ), as.length = bs.length → b + a < 2 ^ Z →
      k + 5 * as.length < 2 ^ Z → c < 2 ^ Z → oa + as.length ≤ o → ob + bs.length ≤ o →
      o + as.length + 1 < 2 ^ Z → (∀ x ∈ as, x < 2 ^ Z) → (∀ x ∈ bs, x < 2 ^ Z) →
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = c ∧ s.reg (b + 2) = as.length ∧
          s.reg (b + 3) = oa ∧ s.reg (b + 4) = ob ∧ s.reg (b + 5) = o ∧ Word s oa as ∧ Word s ob bs)
        (P b a) (addSumC k as bs c) (fun _ => []) o id
        (K * (as.length + 1) * (v + cB Z))

/-- Existence witness for `TwAddS` via `B1a.twin_addSumC_core`. -/
theorem twAddS_ex : ∃ (P : ℕ → ℕ → Prog) (K : ℕ), TwAddS P K := by
  exact ⟨fun b _ => B1a.addSumP b, 500, fun b a hb ha Z v k c _ _ o as bs hl hba hk _ _ _ hon _ _ =>
    B1a.twin_pre_mono (B1a.twin_addSumC_core b a hb ha Z v k c o as bs hl hba hk (by omega))
      (fun _ h => ⟨h.1, h.2.2.1, h.2.2.2.2.2.1⟩)⟩

/-- Machine-twin predicate for word-subtraction gates (`subGC`). -/
def TwSubG (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v k z1 oa ob : ℕ) (as bs : List ℕ), as.length = bs.length → b + a < 2 ^ Z →
      k + 6 * as.length + 1 < 2 ^ Z → z1 < 2 ^ Z → oa + as.length < 2 ^ Z → ob + bs.length < 2 ^ Z →
      (∀ x ∈ as, x < 2 ^ Z) → (∀ x ∈ bs, x < 2 ^ Z) →
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = z1 ∧ s.reg (b + 2) = as.length ∧
          s.reg (b + 3) = oa ∧ s.reg (b + 4) = ob ∧ Word s oa as ∧ Word s ob bs)
        (P b a) (subGC k as bs z1) id 0 (fun _ => [])
        (K * ((subGC k as bs z1).val.length + as.length + 1) * (v + cB Z))

/-- Existence witness for `TwSubG` via `B1a.twin_subGC_core`. -/
theorem twSubG_ex : ∃ (P : ℕ → ℕ → Prog) (K : ℕ), TwSubG P K := by
  exact ⟨B1a.subGP, 500, B1a.twin_subGC_core⟩

/-- Machine-twin predicate for word-subtraction output wires (`subOutC`). -/
def TwSubO (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v k z1 oa ob o : ℕ) (as bs : List ℕ), as.length = bs.length → b + a < 2 ^ Z →
      k + 6 * as.length + 1 < 2 ^ Z → z1 < 2 ^ Z → oa + as.length ≤ o → ob + bs.length ≤ o →
      o + as.length + 1 < 2 ^ Z → (∀ x ∈ as, x < 2 ^ Z) → (∀ x ∈ bs, x < 2 ^ Z) →
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = z1 ∧ s.reg (b + 2) = as.length ∧
          s.reg (b + 3) = oa ∧ s.reg (b + 4) = ob ∧ s.reg (b + 5) = o ∧ Word s oa as ∧ Word s ob bs)
        (P b a) (subOutC k as bs z1) (fun _ => []) o id
        (K * (as.length + 1) * (v + cB Z))

/-- Existence witness for `TwSubO` via `B1a.twin_subOutC_core`. -/
theorem twSubO_ex : ∃ (P : ℕ → ℕ → Prog) (K : ℕ), TwSubO P K := by
  exact ⟨fun b _ => B1a.subOutP b, 500, fun b a hb ha Z v k z1 _ _ o as bs hl hba hk _ _ _ hon _ _ =>
    B1a.twin_pre_mono (B1a.twin_subOutC_core b a hb ha Z v k z1 o as bs hl hba hk (by omega))
      (fun _ h => ⟨h.1, h.2.2.1, h.2.2.2.2.2.1⟩)⟩

/-- Machine-twin predicate for wire replication (`repC`). -/
def TwRep (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v m x o : ℕ), b + a < 2 ^ Z → m < 2 ^ Z → x < 2 ^ Z → o + m < 2 ^ Z →
      Twin Z b a v (fun s => s.reg (b + 1) = m ∧ s.reg (b + 2) = x ∧ s.reg (b + 3) = o)
        (P b a) (repC m x) (fun _ => []) o id (K * (m + 1) * (v + cB Z))

/-- Existence witness for `TwRep` via `B1a.twin_repC_core`. -/
theorem twRep_ex : ∃ (P : ℕ → ℕ → Prog) (K : ℕ), TwRep P K := by
  exact ⟨fun b _ => B1a.repP b, 500, fun b a hb ha Z v m x o hba _ hx hom =>
    B1a.twin_repC_core b a hb ha Z v m x o hba hx hom⟩

/-- Machine-twin predicate for arithmetic right shift (`sarWC`). -/
def TwSar (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v c oa o : ℕ) (as : List ℕ), b + a < 2 ^ Z → c < 2 ^ Z → oa + as.length ≤ o →
      o + as.length + 1 < 2 ^ Z → (∀ x ∈ as, x < 2 ^ Z) →
      Twin Z b a v (fun s => s.reg (b + 1) = c ∧ s.reg (b + 2) = as.length ∧ s.reg (b + 3) = oa ∧
          s.reg (b + 4) = o ∧ Word s oa as)
        (P b a) (sarWC as c) (fun _ => []) o id (K * (as.length + 1) * (v + cB Z))

/-- Existence witness for `TwSar` via `B1a.twin_sarWC_core`. -/
theorem twSar_ex : ∃ (P : ℕ → ℕ → Prog) (K : ℕ), TwSar P K := by
  exact ⟨fun b _ => B1a.sarP b, 500, fun b a hb ha Z v c oa o as hba hc hoa hon has =>
    B1a.twin_sarWC_core b a hb ha Z v c oa o as hba (by have := B1a.pow_succ' Z; omega) hoa (by omega) has⟩

/-- Machine-twin predicate for word multiplication (`mulGC`). -/
def TwMul (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v W z0 k oa ob o : ℕ) (as bs : List ℕ), as.length = W → bs.length = W → b + a < 2 ^ Z →
      k + (mulGC W z0 k as bs).val.1.length + 4 * W + 4 < 2 ^ Z → z0 < 2 ^ Z → oa + W ≤ o → ob + W ≤ o → o + W + 1 < 2 ^ Z →
      (∀ x ∈ as, x < 2 ^ Z) → (∀ x ∈ bs, x < 2 ^ Z) →
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = W ∧ s.reg (b + 2) = z0 ∧
          s.reg (b + 3) = oa ∧ s.reg (b + 4) = ob ∧ s.reg (b + 5) = o ∧ Word s oa as ∧ Word s ob bs)
        (P b a) (mulGC W z0 k as bs) Prod.fst o Prod.snd
        (K * ((mulGC W z0 k as bs).val.1.length + W + 1) * (v + cB Z))

/-- Existence witness for `TwMul` via `B1b.twin_mulGC_explicit`. -/
theorem twMul_ex : ∃ (P : ℕ → ℕ → Prog) (K : ℕ), TwMul P K := by
  refine ⟨B1b.mulP, 5100, fun b a hb ha Z v W z0 k oa ob o as bs hW hWb hba hk hz0 hoa hob ho has hbs => ?_⟩
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  exact B1b.twin_mulGC_explicit b a hb ha Z v W z0 k oa ob o as bs hW hWb hba (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun x hx => by have := has x hx; omega) (fun x hx => by have := hbs x hx; omega)

/-- Machine-twin predicate for unsigned word division (`GenX.udivC`). -/
def TwDiv (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v k oa ob o : ℕ) (as bs : List ℕ), as.length = bs.length → b + a < 2 ^ Z →
      k + (GenX.udivC k as bs).val.1.length + 4 * as.length + 4 < 2 ^ Z →
      oa + as.length ≤ o → ob + bs.length ≤ o → o + as.length + 1 < 2 ^ Z →
      (∀ x ∈ as, x < 2 ^ Z) → (∀ x ∈ bs, x < 2 ^ Z) →
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = as.length ∧ s.reg (b + 2) = oa ∧
          s.reg (b + 3) = ob ∧ s.reg (b + 4) = o ∧ Word s oa as ∧ Word s ob bs)
        (P b a) (GenX.udivC k as bs) Prod.fst o Prod.snd
        (K * ((GenX.udivC k as bs).val.1.length + as.length + 1) * (v + cB Z))

/-- Existence witness for `TwDiv` via `B1b.twin_udivC_explicit`. -/
theorem twDiv_ex : ∃ (P : ℕ → ℕ → Prog) (K : ℕ), TwDiv P K := by
  refine ⟨B1b.divP, 9000, fun b a hb ha Z v k oa ob o as bs hl hba hk hoa hob ho has hbs => ?_⟩
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  exact B1b.twin_udivC_explicit b a hb ha Z v k oa ob o as bs hl hba (by omega) hoa (by omega) (by omega)
    (fun x hx => by have := has x hx; omega) (fun x hx => by have := hbs x hx; omega)

/-- Machine-twin predicate for unsigned word square root (`GenX.usqrtC`). -/
def TwSqrt (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v k oa o : ℕ) (as : List ℕ), b + a < 2 ^ Z →
      k + (GenX.usqrtC k as).val.1.length + 4 * as.length + 4 < 2 ^ Z →
      oa + as.length ≤ o → o + as.length + 1 < 2 ^ Z → (∀ x ∈ as, x < 2 ^ Z) →
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = as.length ∧ s.reg (b + 2) = oa ∧
          s.reg (b + 3) = o ∧ Word s oa as)
        (P b a) (GenX.usqrtC k as) Prod.fst o Prod.snd
        (K * ((GenX.usqrtC k as).val.1.length + as.length + 1) * (v + cB Z))

/-- Existence witness for `TwSqrt` via `B1b.twin_usqrtC_explicit`. -/
theorem twSqrt_ex : ∃ (P : ℕ → ℕ → Prog) (K : ℕ), TwSqrt P K := by
  refine ⟨B1b.sqrtP, 24000, fun b a hb ha Z v k oa o as hba hk hoa ho has => ?_⟩
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Z
  exact B1b.twin_usqrtC_explicit b a hb ha Z v k oa o as hba (by omega) (by omega) (by omega)
    (fun x hx => by have := has x hx; omega)

end B2V

end IBC

end LinearQuerySynthesis

