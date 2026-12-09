import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.HwStage
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.RowRefs
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.WW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.RowBnd

set_option autoImplicit false

/-!
# The numbers read outside `.cst` by the row stage are polynomial

For the cut environment `envWRBb n p r` of the row stage, every parameter and number-table entry in the masks
`snR`, `stR` (`RowRefs.lean`: the numbers that the natural-number templates of `progRBX` read outside `.cst`)
is at most `Λ^5000` whenever the basic sizes (`J, L, K₁, q, β, K_h, D, m, e_*, r, jW, N = 2^n` and the level
dimensions) are at most `Λ = 2^Lg`, `Lg ≥ 2000`. All of them are polynomials in these sizes (word lengths, loop
counts, positions of words in the stage program); no power of two, root or multiplier is among them.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Gen Refined Refined.Bin Refined.WRowBT

/-! ### Recursive offsets -/

theorem oRd_le_mul (D : DecC.DPar) {B : ℕ} (h : ∀ j, D.nRd j ≤ B) : ∀ j, D.oRd j ≤ j * B := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1k.oRd_le_of, *]

theorem oc_le_add (n p r : ℕ) {B : ℕ} (h : ∀ i < Prm.J n, WireR.nE n p r i ≤ B) :
    ∀ i, i ≤ Prm.J n → WireR.oc n p r i ≤ WireR.oc n p r 0 + i * B
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := oc_le_add n p r h i (by omega)
    have := h i (by omega)
    show WireR.oc n p r i + WireR.nE n p r i ≤ _
    rw [Nat.succ_mul]; omega

/-! ### The basic sizes -/

/-- **The basic sizes are at most `Λ = 2^Lg`.** -/
structure Atoms (n p r Λ Lg : ℕ) : Prop where
  hΛ : Λ = 2 ^ Lg
  h2 : 2 ≤ Λ
  hLg : 2000 ≤ Lg
  J : Prm.J n ≤ Λ
  L : Prm.L n p ≤ Λ
  K1 : Prm.K₁ n p ≤ Λ
  q : Prm.qQ n p ≤ Λ
  b : Prm.bB n p ≤ Λ
  Kh : Prm.Kh n p ≤ Λ
  D : Prm.D n p ≤ Λ
  m : fieldDeg n ≤ Λ
  es : estar (Prm.L n p) ≤ Λ
  r : r ≤ Λ
  jW : OW.jW n ≤ Λ
  N : 2 ^ n ≤ Λ

variable {n p r Λ Lg : ℕ}

theorem K2r_le (A : Atoms n p r Λ Lg) : WireR.K2r n p r ≤ Λ ^ 50 := by
  obtain ⟨hΛ, h2, hLg, hJ, hL, hK1, hq, hb, hKh, hD, hm, hes, hr, hjW, hN⟩ := A
  lbK

theorem tDw_le (A : Atoms n p r Λ Lg) : WireR.tDw n p r ≤ Λ ^ 100 := by
  have hK2 := K2r_le A
  obtain ⟨hΛ, h2, hLg, hJ, hL, hK1, hq, hb, hKh, hD, hm, hes, hr, hjW, hN⟩ := A
  lbK

theorem WWrS_le (A : Atoms n p r Λ Lg) : WireRS.WWrS n p r ≤ Λ ^ 200 := by
  have htD := tDw_le A
  obtain ⟨hΛ, h2, hLg, hJ, hL, hK1, hq, hb, hKh, hD, hm, hes, hr, hjW, hN⟩ := A
  rw [WWrS_eq]
  lbK

theorem KMr_le (A : Atoms n p r Λ Lg) : WireR.KMr n p r ≤ Λ ^ 50 := by
  obtain ⟨hΛ, h2, hLg, hJ, hL, hK1, hq, hb, hKh, hD, hm, hes, hr, hjW, hN⟩ := A
  lbK

theorem gB_le (A : Atoms n p r Λ Lg) {i : ℕ} (hi : i ≤ Prm.J n) : WireR.gB n p r i ≤ Λ ^ 100 := by
  have hKM := KMr_le A
  obtain ⟨hΛ, h2, hLg, hJ, hL, hK1, hq, hb, hKh, hD, hm, hes, hr, hjW, hN⟩ := A
  have hi' : i ≤ Λ := hi.trans hJ
  lbK

/-! ### The decoder of a level -/

theorem s_le (A : Atoms n p r Λ Lg) {i : ℕ} (hi : i < Prm.J n) : Prm.s n (i + 1) ≤ Λ := by
  have := AddrR.kL_le n hi
  have := A.N
  show AddrR.sL n i ≤ Λ
  omega

theorem kL_le' (A : Atoms n p r Λ Lg) {i : ℕ} (hi : i < Prm.J n) : AddrC.kL n i ≤ Λ := by
  have := AddrR.kL_le n hi
  have := A.N
  show AddrR.kL n i ≤ Λ
  omega

theorem nRd_le (A : Atoms n p r Λ Lg) (W : ℕ) {i : ℕ} (hi : i < Prm.J n) (j : ℕ) :
    (AddrR.dP n p W i).nRd j ≤ Λ ^ 100 := by
  have hs : (AddrR.dP n p W i).s ≤ Λ := s_le A hi
  have hm : (AddrR.dP n p W i).m ≤ Λ := A.m
  have htt : (AddrR.dP n p W i).tt j ≤ Λ := (min_le_left _ _).trans hs
  have hΛ := A.hΛ
  have h2 := A.h2
  have hLg := A.hLg
  lbK

theorem oRdL_le (A : Atoms n p r Λ Lg) (W : ℕ) {i : ℕ} (hi : i < Prm.J n) {j : ℕ} (hj : j ≤ Prm.L n p + 1) :
    (AddrR.dP n p W i).oRd j ≤ Λ ^ 102 := by
  have h1 := oRd_le_mul (AddrR.dP n p W i) (nRd_le A W hi) j
  have hj' : j ≤ Λ ^ 2 := by
    have := A.L; have := A.h2
    have : 2 * Λ ≤ Λ * Λ := Nat.mul_le_mul_right _ this
    rw [pow_two]; omega
  have h3 : j * Λ ^ 100 ≤ Λ ^ 2 * Λ ^ 100 := Nat.mul_le_mul_right _ hj'
  have h4 : Λ ^ 2 * Λ ^ 100 ≤ Λ ^ 102 := by
    rw [← pow_add]
  omega

theorem nLev_le (A : Atoms n p r Λ Lg) (W : ℕ) {i : ℕ} (hi : i < Prm.J n) :
    (AddrR.dP n p W i).nLev ≤ Λ ^ 200 := by
  have hs : (AddrR.dP n p W i).s ≤ Λ := s_le A hi
  have hm : (AddrR.dP n p W i).m ≤ Λ := A.m
  have hLL : (AddrR.dP n p W i).L ≤ Λ := A.L
  have hR : (AddrR.dP n p W i).oRd ((AddrR.dP n p W i).L + 1) ≤ Λ ^ 102 := oRdL_le A W hi le_rfl
  have hΛ := A.hΛ
  have h2 := A.h2
  have hLg := A.hLg
  lbK

/-! ### The row-word block of a level -/

theorem nRWL_le (A : Atoms n p r Λ Lg) {i : ℕ} (hi : i < Prm.J n) : WireR.nRWL n p r i ≤ Λ ^ 200 := by
  have hk : (WireR.rP n p r 0 i).k ≤ Λ := kL_le' A hi
  have hs : (WireR.rP n p r 0 i).s ≤ Λ := s_le A hi
  have hLL : (WireR.rP n p r 0 i).L ≤ Λ := A.L
  have hqq : (WireR.rP n p r 0 i).qQ ≤ Λ := A.q
  have hbF : (WireR.rP n p r 0 i).bF ≤ Λ := by show 1 ≤ Λ; have := A.h2; omega
  obtain ⟨hΛ, h2, hLg, hJ, hL, hK1, hq, hb, hKh, hD, hm, hes, hr, hjW, hN⟩ := A
  unfold WireR.nRWL RwW.nRW
  lbK

theorem nE_le (A : Atoms n p r Λ Lg) {i : ℕ} (hi : i < Prm.J n) : WireR.nE n p r i ≤ Λ ^ 500 := by
  have h1 := nLev_le A 0 hi
  have h2 := nRWL_le A hi
  have hΛ := A.hΛ
  have h2' := A.h2
  have hLg := A.hLg
  lbK

theorem oc_le (A : Atoms n p r Λ Lg) {i : ℕ} (hi : i ≤ Prm.J n) : WireR.oc n p r i ≤ Λ ^ 1000 := by
  have h1 := oc_le_add n p r (fun i hi => nE_le A hi) i hi
  have h0 : WireR.oc n p r 0 = WireR.gB n p r (Prm.J n) + 3 := rfl
  have hg := gB_le A (i := Prm.J n) le_rfl
  have hi' : i ≤ Λ := hi.trans A.J
  have hΛ := A.hΛ
  have h2 := A.h2
  have hLg := A.hLg
  have hP : Λ ^ 500 ≤ Λ ^ 500 := le_rfl
  have h3 : WireR.oc n p r 0 + i * Λ ^ 500 ≤ Λ ^ 1000 := by rw [h0]; lbK
  omega

/-! ### The entries of the masked tables -/

theorem getD_le_of {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) (j : ℕ) : l.getD j 0 ≤ M  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.AsmT.getD_le_of, *]

theorem decNums_le (A : Atoms n p r Λ Lg) {i : ℕ} (hi : i < Prm.J n) :
    ∀ x ∈ decNums n p r i, x ≤ Λ ^ 5000 := by
  have hW := WWrS_le A
  have hs : (Dl n p r i).s ≤ Λ := s_le A hi
  have hLL : (Dl n p r i).L ≤ Λ := A.L
  have hm : (Dl n p r i).m ≤ Λ := A.m
  have hes : (Dl n p r i).es ≤ Λ := A.es
  have hgB := gB_le A (i := i) hi.le
  have hoc := oc_le A (i := i) hi.le
  have hR : (Dl n p r i).oRd ((Dl n p r i).L + 1) ≤ Λ ^ 102 := oRdL_le A _ hi le_rfl
  have hΛ := A.hΛ
  have h2 := A.h2
  have hLg := A.hLg
  simp only [decNums, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  repeat' refine And.intro ?_ ?_
  all_goals lbK

theorem rowNums_le (A : Atoms n p r Λ Lg) {i : ℕ} (hi : i < Prm.J n) :
    ∀ j ∈ JR, (rowNums n p r i).getD j 0 ≤ Λ ^ 5000 := by
  have hRW : (Rl n p r i).W ≤ Λ ^ 200 := WWrS_le A
  have hRk : (Rl n p r i).k ≤ Λ := kL_le' A hi
  have hRs : (Rl n p r i).s ≤ Λ := s_le A hi
  have hRL : (Rl n p r i).L ≤ Λ := A.L
  have hRq : (Rl n p r i).qQ ≤ Λ := A.q
  have hRK1 : (Rl n p r i).K₁ ≤ Λ := A.K1
  have hRK2 : (Rl n p r i).K₂ ≤ Λ ^ 50 := K2r_le A
  have hRKh : (Rl n p r i).Kh ≤ Λ := A.Kh
  have hRbF : (Rl n p r i).bF ≤ Λ := by show 1 ≤ Λ; have := A.h2; omega
  have hRtD : (Rl n p r i).tD ≤ Λ ^ 100 := tDw_le A
  have hs : (Dl n p r i).s ≤ Λ := s_le A hi
  have hLL : (Dl n p r i).L ≤ Λ := A.L
  have hm : (Dl n p r i).m ≤ Λ := A.m
  have hoc := oc_le A (i := i) hi.le
  have hR : (Dl n p r i).oRd ((Dl n p r i).L + 1) ≤ Λ ^ 102 := oRdL_le A _ hi le_rfl
  have hLev : (AddrR.dP n p 0 i).nLev ≤ Λ ^ 200 := nLev_le A 0 hi
  have hΛ := A.hΛ
  have h2 := A.h2
  have hLg := A.hLg
  intro j hj
  simp only [JR, List.mem_cons, List.mem_nil_iff, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [rowNums, RowT.prms, List.getD_cons_succ, List.getD_cons_zero]
  all_goals lbK

end W12d

end D12

end IBC

end LinearQuerySynthesis
