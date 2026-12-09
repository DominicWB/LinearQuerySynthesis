import LinearQuerySynthesis.Refined.LevelSize
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements

/-! Supporting definitions and lemmas (`sum_range_mul_mod`, `sum_range_mul_div`, `gSz`, `adEnt_size`, `sum_gSz`, `adP_size_eq`, ...). -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace UC3W12h

open SLC SLC.WExp XC Exec Bin ChainC

/-! ### Sums over blocks -/

/-- A sum over `J` blocks of length `k` of a function of the position in the block. -/
theorem sum_range_mul_mod (g : ℕ → ℕ) (k : ℕ) :
    ∀ J, ∑ q ∈ Finset.range (J * k), g (q % k) = J * ∑ t ∈ Finset.range k, g t
  := by
    solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.SelC.sum_mod_range, *]

/-- A sum over `K` blocks of length `m` of a function of the block index. -/
theorem sum_range_mul_div (g : ℕ → ℕ) {m : ℕ} (hm : 0 < m) :
    ∀ K, ∑ t ∈ Finset.range (K * m), g (t / m) = m * ∑ u ∈ Finset.range K, g u
  | 0 => by simp
  | K + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul_div g hm K, Finset.sum_range_succ,
      Nat.mul_add]
    congr 1
    have h : ∀ t ∈ Finset.range m, g ((K * m + t) / m) = g K := fun t ht => by
      rw [Finset.mem_range] at ht
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt ht, Nat.zero_add]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### The inputs of the chain of the first stage -/

section AdP

variable (n p r : ℕ)

/-- The size of the entry of grid word `t` of a level: a bit field of `e_*` bits (`t = 0`) or of
`e_{u+1}` bits, `u = ⌊(t - 1)/m⌋`. -/
def gSz (t : ℕ) : ℕ :=
  if t = 0 then 3 * estar (Prm.L n p) + 1
  else 3 * eu (Prm.L n p) ((t - 1) / fieldDeg n + 1) + 1

theorem adEnt_size (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) (q : ℕ) :
    (WireP.adEnt n p r M q).size =
      if q < Prm.J n * WireP.nZ n p then gSz n p (q % WireP.nZ n p) else 1 := by
  unfold WireP.adEnt
  split_ifs with h
  · show (WireP.gwE n p r _ _).size = _
    unfold WireP.gwE gSz
    split_ifs <;> exact WireM.fldE_size _ _
  · rfl

/-- **The grid words of one level**: their sizes sum to `3 e_* + 1 + 3 m Σ_{u<L} e_{u+1} + L m`
(three times the grid register `bgridBits L m`, plus one per word). -/
theorem sum_gSz : ∑ t ∈ Finset.range (WireP.nZ n p), gSz n p t =
    3 * estar (Prm.L n p) + 1 +
      (3 * (fieldDeg n * ∑ u ∈ Finset.range (Prm.L n p), eu (Prm.L n p) (u + 1)) +
        Prm.L n p * fieldDeg n) := by
  have hm : 0 < fieldDeg n := by unfold fieldDeg; omega
  have hnZ : WireP.nZ n p = Prm.L n p * fieldDeg n + 1 := by
    have : WireP.nZ n p = 1 + Prm.L n p * fieldDeg n := rfl
    omega
  rw [hnZ, Finset.sum_range_succ']
  have e1 : ∀ i ∈ Finset.range (Prm.L n p * fieldDeg n), gSz n p (i + 1) =
      3 * eu (Prm.L n p) (i / fieldDeg n + 1) + 1 := fun i _ => by
    rw [gSz, ite_eq_right (show ¬ (i + 1 = 0) by omega), Nat.add_sub_cancel]
  have e3 : ∑ i ∈ Finset.range (Prm.L n p * fieldDeg n), eu (Prm.L n p) (i / fieldDeg n + 1) =
      fieldDeg n * ∑ u ∈ Finset.range (Prm.L n p), eu (Prm.L n p) (u + 1) :=
    sum_range_mul_div (fun u => eu (Prm.L n p) (u + 1)) hm (Prm.L n p)
  have e2 : gSz n p 0 = 3 * estar (Prm.L n p) + 1 := by unfold gSz; simp
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, e3, Finset.sum_const,
    Finset.card_range, smul_eq_mul, Nat.mul_one, e2]
  ring

/-- **The exact size of the inputs of the chain**: `J` levels of grid words and the `2 N²` words of
the top matrix (one constant each). -/
theorem adP_size_eq (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    xletsSize (WireP.adP n p r M) =
      Prm.J n * ∑ t ∈ Finset.range (WireP.nZ n p), gSz n p t + 2 * (2 ^ n * 2 ^ n) := by
  have hnCh : AddrP.nCh n p = Prm.J n * WireP.nZ n p + 2 * (2 ^ n * 2 ^ n) := by
    show inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n) = _
    unfold inCh
    rw [Prm.dimR_top]
  have h1 : xletsSize (WireP.adP n p r M) =
      ∑ q ∈ Finset.range (AddrP.nCh n p), (WireP.adEnt n p r M q).size := by
    unfold WireP.adP
    rw [xletsSize_ofFn]
    exact Fin.sum_univ_eq_sum_range (fun q => (WireP.adEnt n p r M q).size) _
  have h2 : ∀ q ∈ Finset.range (Prm.J n * WireP.nZ n p), (WireP.adEnt n p r M q).size =
      gSz n p (q % WireP.nZ n p) := fun q hq => by
    rw [adEnt_size, ite_eq_left (Finset.mem_range.1 hq)]
  have h3 : ∀ q ∈ Finset.range (2 * (2 ^ n * 2 ^ n)),
      (WireP.adEnt n p r M (Prm.J n * WireP.nZ n p + q)).size = 1 := fun q _ => by
    rw [adEnt_size,
      ite_eq_right (show ¬ (Prm.J n * WireP.nZ n p + q < Prm.J n * WireP.nZ n p) by omega)]
  rw [h1, hnCh, Finset.sum_range_add, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3,
    sum_range_mul_mod (gSz n p) (WireP.nZ n p) (Prm.J n), Finset.sum_const, Finset.card_range,
    smul_eq_mul, Nat.mul_one]

/-- **The inputs of the chain have size at most `J (3 e_* + 7 L m + 1) + 2 N²`.** -/
theorem adP_size_le (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    xletsSize (WireP.adP n p r M) ≤
      Prm.J n * (3 * estar (Prm.L n p) + 7 * (Prm.L n p * fieldDeg n) + 1) +
        2 * (2 ^ n * 2 ^ n) := by
  rw [adP_size_eq, sum_gSz]
  have hs : ∑ u ∈ Finset.range (Prm.L n p), eu (Prm.L n p) (u + 1) < 2 * Prm.L n p := by
    rw [← Fin.sum_univ_eq_sum_range (fun u => eu (Prm.L n p) (u + 1)) (Prm.L n p)]
    exact GridQ.sum_fin_eu_lt (Prm.L n p) (Prm.ok n p).hL1
  have hms : fieldDeg n * ∑ u ∈ Finset.range (Prm.L n p), eu (Prm.L n p) (u + 1) ≤
      2 * (Prm.L n p * fieldDeg n) := by
    calc fieldDeg n * ∑ u ∈ Finset.range (Prm.L n p), eu (Prm.L n p) (u + 1) ≤
          fieldDeg n * (2 * Prm.L n p) := Nat.mul_le_mul_left _ hs.le
      _ = 2 * (Prm.L n p * fieldDeg n) := by ring
  have hin : 3 * estar (Prm.L n p) + 1 +
      (3 * (fieldDeg n * ∑ u ∈ Finset.range (Prm.L n p), eu (Prm.L n p) (u + 1)) +
        Prm.L n p * fieldDeg n) ≤
      3 * estar (Prm.L n p) + 7 * (Prm.L n p * fieldDeg n) + 1 := by omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hin) _

end AdP

/-! ### Arithmetic -/

/-- The arithmetic of the first stage: decoder, inputs of the chain, chain. -/
theorem arith_prog {N p n J L m es U Sd Sa Sc : ℕ} (hnN : n + 1 ≤ N) (hJ : J ≤ 180 * n)
    (hL : L ≤ 191 * (n + p + 1)) (hm : m ≤ n + 1) (hes : es ≤ 383 * (n + p + 1))
    (hU : U = 16384 * (n + p + 1)) (hd : Sd ≤ 5 * (3 * U + 6))
    (ha : Sa ≤ J * (3 * es + 7 * (L * m) + 1) + 2 * (N * N))
    (hc : Sc ≤ 415552 * N ^ 3 + 38 * N * (1 + L * m + es + 1)) :
    Sd + (Sa + Sc) ≤ 1800000 * ((N * N) * (N + p)) := by
  have hN1 : 1 ≤ N := by omega
  have hP1 : 1 ≤ N + p := by omega
  have hQ : N + p ≤ N * (N + p) := Nat.le_mul_of_pos_left _ hN1
  have hZ : N * (N + p) ≤ N * (N * (N + p)) := Nat.le_mul_of_pos_left _ hN1
  have hA : L * m ≤ 191 * (N * (N + p)) := by
    calc L * m ≤ (191 * (N + p)) * N := Nat.mul_le_mul (by omega) (by omega)
      _ = 191 * (N * (N + p)) := by ring
  have hin : 3 * es + 7 * (L * m) + 1 ≤ 2487 * (N * (N + p)) := by omega
  have hJa : J * (3 * es + 7 * (L * m) + 1) ≤ 447660 * (N * (N * (N + p))) := by
    calc J * (3 * es + 7 * (L * m) + 1) ≤ (180 * N) * (2487 * (N * (N + p))) :=
          Nat.mul_le_mul (by omega) hin
      _ = 447660 * (N * (N * (N + p))) := by ring
  have hNN : N * N ≤ N * (N * (N + p)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hP1)
  have hN3 : N ^ 3 ≤ N * (N * (N + p)) := by
    calc N ^ 3 = N * (N * N) := by ring
      _ ≤ N * (N * (N + p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hc2 : 38 * N * (1 + L * m + es + 1) ≤ 21888 * (N * (N * (N + p))) := by
    calc 38 * N * (1 + L * m + es + 1) ≤ 38 * N * (576 * (N * (N + p))) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 21888 * (N * (N * (N + p))) := by ring
  have e : (N * N) * (N + p) = N * (N * (N + p)) := by ring
  rw [e]
  omega

/-- The arithmetic of the permutation stage. -/
theorem arith_permQ {N p n J K S : ℕ} (hnN : n + 1 ≤ N) (hJ : J ≤ 180 * n)
    (hK : K ≤ 195 * (n + p + 1))
    (hS : S ≤ J * ((2 * N + 5) * (3 * N + 7 * K + 8) + 128) + (J + 2)) :
    S ≤ 1800000 * ((N * N) * (N + p)) := by
  have hN1 : 1 ≤ N := by omega
  have hP1 : 1 ≤ N + p := by omega
  have hQ : N + p ≤ N * (N + p) := Nat.le_mul_of_pos_left _ hN1
  have hZ : N * (N + p) ≤ N * (N * (N + p)) := Nat.le_mul_of_pos_left _ hN1
  have h1 : (2 * N + 5) * (3 * N + 7 * K + 8) ≤ 9632 * (N * (N + p)) := by
    calc (2 * N + 5) * (3 * N + 7 * K + 8) ≤ (7 * N) * (1376 * (N + p)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 9632 * (N * (N + p)) := by ring
  have h2 : J * ((2 * N + 5) * (3 * N + 7 * K + 8) + 128) ≤ 1756800 * (N * (N * (N + p))) := by
    calc J * ((2 * N + 5) * (3 * N + 7 * K + 8) + 128) ≤
          (180 * N) * (9760 * (N * (N + p))) := Nat.mul_le_mul (by omega) (by omega)
      _ = 1756800 * (N * (N * (N + p))) := by ring
  have hNZ : N ≤ N * (N * (N + p)) := Nat.le_mul_of_pos_right _ (by omega)
  have e : (N * N) * (N + p) = N * (N * (N + p)) := by ring
  rw [e]
  omega

/-- From a word length `O(n + p + 1)` and a program size `O(N² (N + p))` to the table form. -/
theorem table_of {n p W S G c : ℕ} (hW : W ≤ 11182 * (n + p + 1))
    (hG : G ≤ 2 + 32 * W ^ 2 * S) (hS : S ≤ c * ((2 ^ n * 2 ^ n) * (2 ^ n + p))) :
    G ≤ (32 * 11182 ^ 2 * c + 2) * IBC.SA2 n p := by
  have hW2 : W ^ 2 ≤ 11182 ^ 2 * (n + p + 1) ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hW 2
  have e : IBC.SA2 n p = (2 ^ n * 2 ^ n) * (2 ^ n + p) * (n + p + 1) ^ 2 := by
    unfold IBC.SA2; ring
  rw [e]
  generalize hY : (2 ^ n * 2 ^ n) * (2 ^ n + p) * (n + p + 1) ^ 2 = Y
  have hY1 : 1 ≤ Y := by rw [← hY]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have h1 : 32 * W ^ 2 * S ≤ (32 * 11182 ^ 2 * c) * Y := by
    calc 32 * W ^ 2 * S ≤ 32 * (11182 ^ 2 * (n + p + 1) ^ 2) *
          (c * ((2 ^ n * 2 ^ n) * (2 ^ n + p))) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hW2) hS
      _ = (32 * 11182 ^ 2 * c) * ((2 ^ n * 2 ^ n) * (2 ^ n + p) * (n + p + 1) ^ 2) := by ring
      _ = (32 * 11182 ^ 2 * c) * Y := by rw [hY]
  rw [Nat.add_mul]
  omega

/-! ### The permutation stage -/

/-- The exact identity input: entries `1` and `0` at the precision `2^{-800(n+p+1)}`. -/
def idIn (n p : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) :=
  fun i j => if i = j then ⟨2 ^ Prm.inExp n p, 0⟩ else ⟨0, 0⟩

/-- The identity input is admissible (it is the identity matrix exactly). -/
theorem idIn_adm (n p : ℕ) : AddrP.Adm n p (idIn n p) := by
  refine ⟨1, fun i j => ?_⟩
  have h : (idIn n p i j).toC =
      ((1 : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j := by
    apply Complex.ext
    · rw [DyC.toC_re]
      by_cases hij : i = j
      · subst hij
        simp [idIn]
      · simp [idIn, hij, Matrix.one_apply_ne hij]
    · rw [DyC.toC_im]
      by_cases hij : i = j
      · subst hij
        simp [idIn]
      · simp [idIn, hij, Matrix.one_apply_ne hij]
  rw [h, sub_self, norm_zero]
  positivity

/-- The gates of the permutation stage: `2 + 32 W_h² · size` (from `WireQ.stage_circuitQ` at the
admissible input `idIn`; the stage does not depend on the input). -/
theorem circQ_le (n p : ℕ) :
    (WireQ.circQ n p).length ≤ 2 + 32 * WireQ.Wq n p ^ 2 * xletsSize (WireQ.progQ n p) :=
  (WireQ.stage_circuitQ (n := n) (p := p) (r := 0) (Uin := idIn n p) (fun _ => 0)
    (idIn_adm n p)).2.2.2

/-- **The permutation program has size `O(N² (N + p))`.** -/
theorem progQ_size_table (n p : ℕ) :
    xletsSize (WireQ.progQ n p) ≤ 1800000 * ((2 ^ n * 2 ^ n) * (2 ^ n + p)) := by
  have hS : xletsSize (WireQ.progQ n p) ≤
      Prm.J n * ((2 * 2 ^ n + 5) * (3 * 2 ^ n + 7 * Prm.K₁ n p + 8) + 128) + (Prm.J n + 2) :=
    WireQ.progQ_size n p
  exact arith_permQ (N := 2 ^ n) (n := n) (p := p) Nat.lt_two_pow_self (Prm.J_le n)
    (GateX.K₁_le n p) hS

/-! ### The first stage -/

/-- The gates of the first stage: `2 + 32 W_h² · size` (`WireP.prog_circuit`). -/
theorem gates1_le {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (hA : AddrP.Adm n p Uin) :
    (WireM.gates1 n p r Uin).length ≤
      2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (WireP.prog n p r (AddrP.Mtop n p Uin)) := by
  have h := (WireP.prog_circuit (r := r) (fun _ => 0) hA).2.2
  simp only [WireM.gates1, List.length_map]
  exact h

/-- **The first-stage program has size `O(N² (N + p))`.** -/
theorem prog_size_table (n p r : ℕ) (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    xletsSize (WireP.prog n p r M) ≤ 1800000 * ((2 ^ n * 2 ^ n) * (2 ^ n + p)) := by
  have hP : xletsSize (WireP.prog n p r M) = xletsSize (WireP.decP n p r) +
      (xletsSize (WireP.adP n p r M) + xletsSize (AddrP.chainP n p)) := by
    simp only [WireP.prog, xletsSize_append, xletsSize_map_shift]
  have hc : xletsSize (AddrP.chainP n p) ≤
      415552 * (2 ^ n) ^ 3 + 38 * 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) :=
    (ChainC.chain_size (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
      (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n)).trans (PrmB.history_sum_le n p)
  have hm : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  rw [hP]
  exact arith_prog (N := 2 ^ n) (n := n) (p := p) Nat.lt_two_pow_self (Prm.J_le n) (GateX.L_le n p)
    hm (GateX.es_le n p) rfl
    (WireM.decP_size n p r) (adP_size_le n p r M) hc

end UC3W12h

end Refined

end LinearQuerySynthesis
