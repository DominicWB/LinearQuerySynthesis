import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11j.RDLen
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11f.Count
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10f.TableRB
import LinearQuerySynthesis.Refined.LinW
import LinearQuerySynthesis.Refined.DecSize
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11a.Y
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowBounds
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements

/-!
Proved from stronger forms:

* **`WireRD.sum_sL_sq_le`**: the label counts of the levels satisfy `∑_i (s_i + 1)² ≤ 3 N² + J`
 (`∑_i s_i ≤ N`: `PrmB.sum_s_eq`, `Prm.dimR_top`);
* **`WireRD.ylcost_progRD_le`**: at every precision `r` and word length `WWrS`, the cost of the row-stage
 program is at most `c (3 (3 K₁ + 1)) + J c (1200 N + 9910 V + 3098) + c (J + 2) + ∑_i ylcost(LevD_i)`,
 `c = 30 W² + 32 W + 2`;
* **`WireRD.circRD_H26_K`**: at `rCh`, for every `n` (also `n = 0`),
 `|circRD n p (rCh n p)| ≤ 857359105744134400022488578 · N² (L + 1) (n + p + 1)²`.

Method: the circuit has at most `2 + ylcost` gates for every `n`, `p`, `r`; `W = WWrS ≤ 701 V`, `V ≤ 16511 b` at `rCh`, so
`c ≤ 64 W² = O(b²)`; the word nodes are
`O(J N + J V + K₁) = O(N² (L + 1))` since `J ≤ 180 n`, `n b ≤ 3 N² (L + 1)` (`p ≤ 2 (L + 1)`); the decoders by
`decoders_cost` (summing `DecC.DPar.LevD_cost` at `s_{i+1}`, `m + 1 ≤ n + 2`): `K₁D (3N² + J)(L+1)(n+2)²` is
`O(N² (L + 1) b²)` and `K₂D J (L+1)(n+2)³ = O(N (L + 1))` by `(n + 2)⁵ ≤ 7776 N`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LinearQuerySynthesis


namespace Refined

/-!  ## The decoders and the row stage -/

namespace WireRD

open SLC SLC.WExp XC Exec Bin YC

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-! ### The label counts of the levels -/

/-- `∑_{i<J} f_i² ≤ (∑_{i<J} f_i)²`. -/
private theorem sum_sq_le_sq_sum (f : ℕ → ℕ) :
    ∀ J, ∑ i ∈ Finset.range J, f i ^ 2 ≤ (∑ i ∈ Finset.range J, f i) ^ 2
  | 0 => by simp
  | J + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h := sum_sq_le_sq_sum f J
    nlinarith [Nat.zero_le (∑ i ∈ Finset.range J, f i), Nat.zero_le (f J)]

/-- **The labels of the levels number at most `N` in all**: `∑_{i<J} s_{i+1} = d_J - d_0 ≤ 2ⁿ`
(`PrmB.sum_s_eq`, `Prm.dimR_top`). -/
theorem sum_sL_le (n : ℕ) : ∑ i ∈ Finset.range (Prm.J n), AddrR.sL n i ≤ 2 ^ n := by
  have h := Bin.PrmB.sum_s_eq n (Prm.J n)
  rw [Prm.dimR_top] at h
  show ∑ i ∈ Finset.range (Prm.J n), Prm.s n (i + 1) ≤ 2 ^ n
  omega

/-- **`∑_i (s_i + 1)² ≤ 3 N² + J`** over the levels (from `∑_i s_i ≤ N`). -/
theorem sum_sL_sq_le (n : ℕ) :
    ∑ i ∈ Finset.range (Prm.J n), (AddrR.sL n i + 1) ^ 2 ≤ 3 * (2 ^ n) ^ 2 + Prm.J n := by
  have hS := sum_sL_le n
  have e : ∀ i ∈ Finset.range (Prm.J n),
      (AddrR.sL n i + 1) ^ 2 = AddrR.sL n i ^ 2 + 2 * AddrR.sL n i + 1 := fun i _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have h1 := sum_sq_le_sq_sum (AddrR.sL n) (Prm.J n)
  have h2 : (∑ i ∈ Finset.range (Prm.J n), AddrR.sL n i) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hS 2
  have h3 : 2 ^ n ≤ (2 ^ n) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

/-! ### The decoders -/

/--
 **The decoders of all levels** (`oracle_synthesis_10-12-26.tex:2659`, "the smaller
individual decoders may be costed at the geometrically decreasing $s$"): `LevD_cost` at the labels
`s_{i+1}` of level `i + 1`, whose sum is at most `N` (`Refined.Bin.PrmB.sum_s_eq`, `Refined/ChainWord.lean:424`, `dimR` telescopes to `2^n`), so
`∑_i (s_i + 1)² ≤ 3 N² + J`; `m + 1 ≤ n + 2`.
-/
theorem decoders_cost (n p r W : ℕ) :
    ∑ i ∈ Finset.range (Prm.J n),
        ylcost W ((AddrR.dP n p W i).LevD (WireR.gB n p r i) (WireR.oDe n p r i)) ≤
      DecC.DPar.K1D * ((3 * (2 ^ n) ^ 2 + Prm.J n) * (Prm.L n p + 1) * (n + 2) ^ 2) +
        DecC.DPar.K2D * (Prm.J n * (Prm.L n p + 1) * (n + 2) ^ 3) := by
  have hper : ∀ i ∈ Finset.range (Prm.J n),
      ylcost W ((AddrR.dP n p W i).LevD (WireR.gB n p r i) (WireR.oDe n p r i)) ≤
        DecC.DPar.K1D * ((Prm.L n p + 1) * (n + 2) ^ 2) * (AddrR.sL n i + 1) ^ 2 +
          DecC.DPar.K2D * ((Prm.L n p + 1) * (n + 2) ^ 3) := by
    intro i _
    have h := DecC.DPar.LevD_cost (AddrR.dP n p W i) W (WireR.gB n p r i) (WireR.oDe n p r i)
      (fun _ => rfl) rfl
    have hm : (AddrR.dP n p W i).m + 1 ≤ n + 2 := WireRB.dec_m_le n p W i
    have h2 : ((AddrR.dP n p W i).m + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left hm 2
    have h3 : ((AddrR.dP n p W i).m + 1) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left hm 3
    have hs : (AddrR.dP n p W i).s = AddrR.sL n i := rfl
    have hL : (AddrR.dP n p W i).L = Prm.L n p := rfl
    rw [hs, hL] at h
    calc _ ≤ _ := h
      _ ≤ DecC.DPar.K1D * ((AddrR.sL n i + 1) ^ 2 * (Prm.L n p + 1) * (n + 2) ^ 2) +
            DecC.DPar.K2D * ((Prm.L n p + 1) * (n + 2) ^ 3) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3))
      _ = _ := by ring
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hq := sum_sL_sq_le n
  calc DecC.DPar.K1D * ((Prm.L n p + 1) * (n + 2) ^ 2) *
          ∑ i ∈ Finset.range (Prm.J n), (AddrR.sL n i + 1) ^ 2 +
        Prm.J n * (DecC.DPar.K2D * ((Prm.L n p + 1) * (n + 2) ^ 3)) ≤
      DecC.DPar.K1D * ((Prm.L n p + 1) * (n + 2) ^ 2) * (3 * (2 ^ n) ^ 2 + Prm.J n) +
        Prm.J n * (DecC.DPar.K2D * ((Prm.L n p + 1) * (n + 2) ^ 3)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _
    _ = _ := by ring

/-! ### The cost of the row-stage program -/

/--  Word entries cost at most `30 W² + 32 W + 2` per node. -/
theorem ylcost_map_x_le (W : ℕ) (xs : List XE) :
    ylcost W (xs.map YE.x) ≤ (30 * W ^ 2 + 32 * W + 2) * xletsSize xs := by
  rw [ylcost_map_x]
  have h := XC.xletsMul_le_size xs
  have e : (30 * W ^ 2 + 32 * W + 2) * xletsSize xs =
      30 * W ^ 2 * xletsSize xs + 32 * W * xletsSize xs + 2 * xletsSize xs := by ring
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) (Nat.mul_le_mul_left _ h)

/-- **The block of level `i + 1`**: its decoder, and at most `(30 W² + 32 W + 2)(1200 N + 9910 V + 3098)` for
the four target words, the linear-size row-word block (`WireRB.rowBS_size_le`), and the selection word. -/
theorem ylcost_blkWD_le (n p r W i : ℕ) (hi : i < Prm.J n) :
    ylcost W (blkWD n p r W i) ≤
      (30 * W ^ 2 + 32 * W + 2) * (1200 * 2 ^ n + 9910 * WireM.V n p r + 3098) +
        ylcost W ((AddrR.dP n p W i).LevD (WireR.gB n p r i) (WireR.oDe n p r i)) := by
  have hrow := WireRB.rowBS_size_le n p r W i hi
  have h4 := WireRB.pre4_size n p r W i
  have h5 := WireRB.sel_size n p r W i
  have a1 := ylcost_append W
    ([XE.e (WireR.vrE n p r W i), XE.e (WireR.mrE n p r i), XE.e (WireR.arE n p r i),
      XE.e (WireR.qrE n p r i)].map YE.x)
    ((AddrR.dP n p W i).LevD (WireR.gB n p r i) (WireR.oDe n p r i) ++
      (WireRS.rowBS n p r W i ++ [XE.e (WireR.selE n p r W i)]).map YE.x)
  have a2 := ylcost_append W ((AddrR.dP n p W i).LevD (WireR.gB n p r i) (WireR.oDe n p r i))
    ((WireRS.rowBS n p r W i ++ [XE.e (WireR.selE n p r W i)]).map YE.x)
  have c1 := (ylcost_map_x_le W [XE.e (WireR.vrE n p r W i), XE.e (WireR.mrE n p r i),
    XE.e (WireR.arE n p r i), XE.e (WireR.qrE n p r i)]).trans (Nat.mul_le_mul_left _ h4)
  have c2 := ylcost_map_x_le W (WireRS.rowBS n p r W i ++ [XE.e (WireR.selE n p r W i)])
  rw [xletsSize_append] at c2
  have hm : (30 * W ^ 2 + 32 * W + 2) * 64 + (30 * W ^ 2 + 32 * W + 2) *
      (xletsSize (WireRS.rowBS n p r W i) + xletsSize [XE.e (WireR.selE n p r W i)]) ≤
      (30 * W ^ 2 + 32 * W + 2) * (1200 * 2 ^ n + 9910 * WireM.V n p r + 3098) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold blkWD
  omega

/-- The blocks of the levels below `j ≤ J`. -/
theorem ylcost_blksWD_le (n p r W : ℕ) : ∀ j, j ≤ Prm.J n →
    ylcost W (blksWD n p r W j) ≤
      j * ((30 * W ^ 2 + 32 * W + 2) * (1200 * 2 ^ n + 9910 * WireM.V n p r + 3098)) +
        ∑ i ∈ Finset.range j,
          ylcost W ((AddrR.dP n p W i).LevD (WireR.gB n p r i) (WireR.oDe n p r i))
  | 0, _ => by simp [blksWD, ylcost, ylcostAux]
  | j + 1, hj => by
    have ih := ylcost_blksWD_le n p r W j (by omega)
    have h1 := ylcost_blkWD_le n p r W j (by omega)
    have h2 := ylcost_append W (blksWD n p r W j) (blkWD n p r W j)
    rw [blksWD, Finset.sum_range_succ, Nat.succ_mul]
    omega

/-- **The cost of the row-stage program with the Boolean-block decoder**, at every precision `r`: the three
label words, the `J` level blocks (their decoders and `O(N + V)` word nodes each) and the output word, at
`c = 30 W² + 32 W + 2` per word node, `W = WWrS`. -/
theorem ylcost_progRD_le (n p r : ℕ) :
    ylcost (WireRS.WWrS n p r) (progRD n p r) ≤
      (30 * WireRS.WWrS n p r ^ 2 + 32 * WireRS.WWrS n p r + 2) * (3 * (3 * Prm.K₁ n p + 1)) +
        Prm.J n * ((30 * WireRS.WWrS n p r ^ 2 + 32 * WireRS.WWrS n p r + 2) *
          (1200 * 2 ^ n + 9910 * WireM.V n p r + 3098)) +
        (30 * WireRS.WWrS n p r ^ 2 + 32 * WireRS.WWrS n p r + 2) * (Prm.J n + 2) +
        ∑ i ∈ Finset.range (Prm.J n), ylcost (WireRS.WWrS n p r)
          ((AddrR.dP n p (WireRS.WWrS n p r) i).LevD (WireR.gB n p r i) (WireR.oDe n p r i)) := by
  have a1 := ylcost_append (WireRS.WWrS n p r)
    ([XE.e (WireR.preN n p r), XE.e (WireR.preM n p r), XE.e (WireR.preA n p r)].map YE.x)
    (blksWD n p r (WireRS.WWrS n p r) (Prm.J n) ++ [YE.x (XE.e (WireR.finE n p r))])
  have a2 := ylcost_append (WireRS.WWrS n p r) (blksWD n p r (WireRS.WWrS n p r) (Prm.J n))
    [YE.x (XE.e (WireR.finE n p r))]
  have c1 := ylcost_map_x_le (WireRS.WWrS n p r)
    [XE.e (WireR.preN n p r), XE.e (WireR.preM n p r), XE.e (WireR.preA n p r)]
  rw [WireRB.pre3_size n p r] at c1
  have c3 := ylcost_map_x_le (WireRS.WWrS n p r) [XE.e (WireR.finE n p r)]
  rw [WireRB.fin_size n p r] at c3
  have e3 : [XE.e (WireR.finE n p r)].map YE.x = [YE.x (XE.e (WireR.finE n p r))] := rfl
  rw [e3] at c3
  have hb := ylcost_blksWD_le n p r (WireRS.WWrS n p r) (Prm.J n) le_rfl
  unfold progRD
  omega

/-! ### Eq. (H.26), second term -/

/-- The arithmetic of the row stage at `rCh` (`b = n + p + 1`, `Y = N² (L + 1)`): `c ≤ 64 W² = O(b²)`, word
nodes `O(Y)` (`n b ≤ 3 Y` since `p ≤ 2 (L + 1)`), decoders `O(Y b²)`. -/
private theorem arithRD {N L n p J K V W G D : ℕ}
    (hnN : n + 1 ≤ N) (hpL : p ≤ 2 * (L + 1)) (hJ : J ≤ 180 * n) (hQ : (n + 2) ^ 5 ≤ 7776 * N)
    (hK : K ≤ V) (hV : V ≤ 16511 * (n + p + 1)) (hW : W ≤ 701 * V) (hW1 : 1 ≤ W)
    (hG : G ≤ 2 + ((30 * W ^ 2 + 32 * W + 2) * (3 * (3 * K + 1)) +
      J * ((30 * W ^ 2 + 32 * W + 2) * (1200 * N + 9910 * V + 3098)) +
      (30 * W ^ 2 + 32 * W + 2) * (J + 2) + D))
    (hD : D ≤ 128 * ((3 * N ^ 2 + J) * (L + 1) * (n + 2) ^ 2) + 16 * (J * (L + 1) * (n + 2) ^ 3)) :
    G ≤ 857359105744134400022488578 * (N ^ 2 * (L + 1) * (n + p + 1) ^ 2) := by
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hNY : N ^ 2 ≤ N ^ 2 * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hLY : L + 1 ≤ N ^ 2 * (L + 1) := Nat.le_mul_of_pos_left _ hN2
  have hB1 : 1 ≤ (n + p + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hbY : n + p + 1 ≤ 3 * (N ^ 2 * (L + 1)) := by omega
  have hnb : n * (n + p + 1) ≤ 3 * (N ^ 2 * (L + 1)) := by
    have e : n * (n + p + 1) = n * (n + 1) + n * p := by ring
    have h1 : n * (n + 1) ≤ N * N := Nat.mul_le_mul (by omega) hnN
    have h2 : n * p ≤ N * (2 * (L + 1)) := Nat.mul_le_mul (by omega) hpL
    have h3 : N * (2 * (L + 1)) ≤ 2 * (N ^ 2 * (L + 1)) := by
      calc N * (2 * (L + 1)) = 2 * (N * (L + 1)) := by ring
        _ ≤ 2 * (N ^ 2 * (L + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hNN)
    have h4 : N * N = N ^ 2 := by ring
    omega
  have hJN : J * N ≤ 180 * (N ^ 2 * (L + 1)) := by
    calc J * N ≤ (180 * N) * N := Nat.mul_le_mul_right _ (by omega)
      _ = 180 * N ^ 2 := by ring
      _ ≤ 180 * (N ^ 2 * (L + 1)) := Nat.mul_le_mul_left _ hNY
  have hJV : J * V ≤ 8915940 * (N ^ 2 * (L + 1)) := by
    calc J * V ≤ (180 * n) * (16511 * (n + p + 1)) := Nat.mul_le_mul hJ hV
      _ = 2971980 * (n * (n + p + 1)) := by ring
      _ ≤ 2971980 * (3 * (N ^ 2 * (L + 1))) := Nat.mul_le_mul_left _ hnb
      _ = 8915940 * (N ^ 2 * (L + 1)) := by ring
  have hT : 3 * (3 * K + 1) + J * (1200 * N + 9910 * V + 3098) + (J + 2) ≤
      100000000000 * (N ^ 2 * (L + 1)) := by
    have e : J * (1200 * N + 9910 * V + 3098) = 1200 * (J * N) + 9910 * (J * V) + 3098 * J := by ring
    rw [e]
    omega
  have hc : 30 * W ^ 2 + 32 * W + 2 ≤ 8573591057441344 * (n + p + 1) ^ 2 := by
    have h1 : W ≤ 11574211 * (n + p + 1) := by omega
    have h2 : W ^ 2 ≤ 133962360272521 * (n + p + 1) ^ 2 := by
      calc W ^ 2 ≤ (11574211 * (n + p + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 133962360272521 * (n + p + 1) ^ 2 := by ring
    have h3 : W ≤ W ^ 2 := Nat.le_self_pow (by norm_num) W
    have h4 : 1 ≤ W ^ 2 := Nat.one_le_pow _ _ hW1
    omega
  have hwords : (30 * W ^ 2 + 32 * W + 2) * (3 * (3 * K + 1)) +
      J * ((30 * W ^ 2 + 32 * W + 2) * (1200 * N + 9910 * V + 3098)) +
      (30 * W ^ 2 + 32 * W + 2) * (J + 2) ≤
      857359105744134400000000000 * (N ^ 2 * (L + 1) * (n + p + 1) ^ 2) := by
    have e : (30 * W ^ 2 + 32 * W + 2) * (3 * (3 * K + 1)) +
        J * ((30 * W ^ 2 + 32 * W + 2) * (1200 * N + 9910 * V + 3098)) +
        (30 * W ^ 2 + 32 * W + 2) * (J + 2) =
        (30 * W ^ 2 + 32 * W + 2) *
          (3 * (3 * K + 1) + J * (1200 * N + 9910 * V + 3098) + (J + 2)) := by ring
    rw [e]
    calc _ ≤ (8573591057441344 * (n + p + 1) ^ 2) * (100000000000 * (N ^ 2 * (L + 1))) :=
          Nat.mul_le_mul hc hT
      _ = 857359105744134400000000000 * (N ^ 2 * (L + 1) * (n + p + 1) ^ 2) := by ring
  have hdec : D ≤ 22488576 * (N ^ 2 * (L + 1) * (n + p + 1) ^ 2) := by
    have h2 : (n + 2) ^ 2 ≤ 4 * (n + p + 1) ^ 2 := by
      calc (n + 2) ^ 2 ≤ (2 * (n + p + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * (n + p + 1) ^ 2 := by ring
    have hJN2 : 3 * N ^ 2 + J ≤ 183 * N ^ 2 := by omega
    have d1 : 128 * ((3 * N ^ 2 + J) * (L + 1) * (n + 2) ^ 2) ≤
        93696 * (N ^ 2 * (L + 1) * (n + p + 1) ^ 2) := by
      calc 128 * ((3 * N ^ 2 + J) * (L + 1) * (n + 2) ^ 2) ≤
            128 * ((183 * N ^ 2) * (L + 1) * (4 * (n + p + 1) ^ 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hJN2) h2)
        _ = 93696 * (N ^ 2 * (L + 1) * (n + p + 1) ^ 2) := by ring
    have hJ3 : J * (n + 2) ^ 3 ≤ 1399680 * N := WireRB.J_pow_le (k := 3) (by norm_num) hQ hJ
    have d2 : 16 * (J * (L + 1) * (n + 2) ^ 3) ≤ 22394880 * (N ^ 2 * (L + 1) * (n + p + 1) ^ 2) := by
      calc 16 * (J * (L + 1) * (n + 2) ^ 3) = 16 * (L + 1) * (J * (n + 2) ^ 3) := by ring
        _ ≤ 16 * (L + 1) * (1399680 * N) := Nat.mul_le_mul_left _ hJ3
        _ = 22394880 * (N * (L + 1)) := by ring
        _ ≤ 22394880 * (N ^ 2 * (L + 1) * (n + p + 1) ^ 2) := by
          apply Nat.mul_le_mul_left
          calc N * (L + 1) ≤ N ^ 2 * (L + 1) := Nat.mul_le_mul_right _ hNN
            _ ≤ N ^ 2 * (L + 1) * (n + p + 1) ^ 2 := Nat.le_mul_of_pos_right _ hB1
    omega
  have hYB : 1 ≤ N ^ 2 * (L + 1) * (n + p + 1) ^ 2 := Nat.mul_pos (by omega) hB1
  omega

/-- `p ≤ 2 (L + 1)` (`L = ⌊(p + 10 + c_J)/2⌋`). -/
private theorem p_le_L (n p : ℕ) : p ≤ 2 * (Prm.L n p + 1) := by
  unfold Prm.L; omega

/-- `K₁ ≤ V` at every precision. -/
private theorem K₁_le_V (n p r : ℕ) : Prm.K₁ n p ≤ WireM.V n p r := by
  obtain ⟨-, -, -, -, -, hK₁, -⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  omega

/-- `V ≤ 16511 (n + p + 1)` at the precision `rCh` (`rCh ≤ 2n + 3p + 127`). -/
private theorem V_rCh_le (n p : ℕ) : WireM.V n p (RS.rCh n p) ≤ 16511 * (n + p + 1) := by
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have hV : WireM.V n p (RS.rCh n p) = GateX.U n p + RS.rCh n p := rfl
  have hr := RS.rCh_le n p
  omega

/-- The row word length is positive. -/
private theorem WWrS_pos (n p r : ℕ) : 1 ≤ WireRS.WWrS n p r := by
  have hWe := WireRS.WWrS_eq n p r
  omega

/-- **STRONGER FORM of `circRD_H26` (explicit constant, every `n`, also `n = 0`)**: the row stage with the
Boolean-block decoder at the precision `rCh` has at most `857359105744134400022488578 · N² (L + 1) (n + p + 1)²`
gates, the second term of Eq. (H.26) alone. -/
theorem circRD_H26_K (n p : ℕ) :
    (circRD n p (RS.rCh n p)).length ≤
      857359105744134400022488578 * ((2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2) :=
  arithRD (N := 2 ^ n) (L := Prm.L n p) (n := n) (p := p) (J := Prm.J n) (K := Prm.K₁ n p)
    (V := WireM.V n p (RS.rCh n p)) (W := WireRS.WWrS n p (RS.rCh n p))
    Nat.lt_two_pow_self (p_le_L n p) (Prm.J_le n) (WireRB.pow5_le n) (K₁_le_V n p (RS.rCh n p))
    (V_rCh_le n p) (WireRS.WWrS_le_V n p (RS.rCh n p)) (WWrS_pos n p (RS.rCh n p))
    ((circRD_length_le n p (RS.rCh n p)).trans (Nat.add_le_add_left (ylcost_progRD_le n p (RS.rCh n p)) 2))
    (decoders_cost n p (RS.rCh n p) (WireRS.WWrS n p (RS.rCh n p)))

/--
 **The row stage within the second term of Eq. (H.26) alone**
(`oracle_synthesis_10-12-26.tex:2645`, Eq. (H.26), "the second allows for all retained degrees and for decoding"):
`|circRD| ≤ K N² (L + 1) b²`, `b = n + p + 1`, at the precision `rCh`. The decoders by `decoders_cost`
(`J (n+2)³ = O(N²)`); the other words: `J (1200 N + 9910 V + 3098)` nodes (`rowBS_size_le`,
`pre4_size`, `sel_size`) at most `30 WWrS² + 32 WWrS + 2 = O(b²)` gates each (`ylcost_map_x`,
`WWrS ≤ 701 V`, `V ≤ 16511 b` at `rCh`), `J N b² ≤ N² b²` and `J V b² = O(n b³)`,
`n b ≤ C N² (L + 1)` since `p ≤ 2 (L + 1)`.
-/
theorem circRD_H26 : ∃ K : ℕ, ∀ n p : ℕ, 1 ≤ n →
    (circRD n p (RS.rCh n p)).length ≤ K * ((2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2) := by
  exact ⟨_, fun n p _ => circRD_H26_K n p⟩

end WireRD

end Refined

end LinearQuerySynthesis
