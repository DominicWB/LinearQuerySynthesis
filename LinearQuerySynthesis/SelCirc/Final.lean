/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SelCirc.Size

/-!
# The row-selection stage as a generated Boolean circuit

**`stage_circuit`**: for a frame `X` of a contraction with `128 s ≤ d`, a scan order listing
every row once and a positive frame denominator `D_X`, the straight-line circuit generated from the
stage program (`stagePar d s D_X`, word width `W = 5E₁ + 4` with `E₁ = size M`):

* is well formed on its `2 d s W` input wires (the frame numerators, `W`-bit words);
* holds, on the index word of step `j`, the scan position of the `j`-th row of `selRows`
  (**the same ordered rows as the evaluator**);
* holds, on the destination word of row `r`, the position of `row r` in the stage order (the
  unselected rows in scan order, then the selected rows), that is **the evaluator's permutation**;
* has at most `2 + 3840 W² (K + 1)(d + s + 1)⁴` gates, `K = selDbl d = O(log d)`;
* costs at most `#gates · (2 size(#wires) + 2)` bit operations to write, wire numbers included.

`exec_stage_circuit` instantiates it with the evaluator's frame `(16/17) V'_{:,S}` of a supplied
matrix and the scan order of `Fin k ⊕ Fin s`: the circuit computes `execRows V'` and the list
`permList` of `execPerm V'`, under the hypotheses of `execPerm_spec`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace SelC

open SLC SLC.WExp Exec

/-- The parameters of a stage before the word sizes. -/
def basePar (n s DX : ℕ) : Par := ⟨n, s, selDbl n, selBits n, DX, 0, 0⟩

/-- **The stage parameters**: `d` rows, `s` steps, frame denominator `D_X`, the evaluator's
precision, `E₁ = size M` and `W = 5E₁ + 4`. -/
def stagePar (n s DX : ℕ) : Par :=
  ⟨n, s, selDbl n, selBits n, DX, 5 * (basePar n s DX).Mb.size + 4, (basePar n s DX).Mb.size⟩

theorem stagePar_Mb (n s DX : ℕ) : (stagePar n s DX).Mb = (basePar n s DX).Mb := rfl

theorem stagePar_ranges (n s DX : ℕ) : (stagePar n s DX).Ranges :=
  ⟨by rw [stagePar_Mb]; exact Nat.lt_size_self _, rfl⟩

/-- The word width is `5 size M + 4`. -/
theorem stagePar_W (n s DX : ℕ) :
    (stagePar n s DX).W = 5 * (basePar n s DX).Mb.size + 4 := rfl

/-! ### The word width -/

theorem size_sq_le (a : ℕ) : (a ^ 2).size ≤ 2 * a.size := by
  rw [sq]; have := size_mul_le a a; omega

theorem size_cube_le (a : ℕ) : (a ^ 3).size ≤ 3 * a.size := by
  rw [show a ^ 3 = a * a * a by ring]
  have := size_mul_le (a * a) a
  have := size_mul_le a a
  omega

theorem size_two_pow_add_one (K : ℕ) : (2 ^ K + 1).size ≤ K + 2 := by
  rw [Nat.size_le]
  have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  rw [pow_succ, pow_succ]; omega

/-- **The word width is linear in the bit lengths**: `W ≤ 5(6 + 2 size(d+s+1) + 3(S + 11)) + 4`
with `S = size d + size s + 2 size D_X + 2K + 2b + 12`, `K = selDbl d`, `b = selBits d`: so
`W = O(log d + log D_X)` and the gate count is `d⁴ poly(n + p)`. -/
theorem stagePar_W_le (n s DX : ℕ) :
    (stagePar n s DX).W ≤ 5 * (6 + 2 * (n + s + 1).size + 3 * ((n.size + s.size + 2 * DX.size +
      2 * selDbl n + 2 * selBits n + 12) + 11)) + 4 := by
  rw [stagePar_W]
  set S := n.size + s.size + 2 * DX.size + 2 * selDbl n + 2 * selBits n + 12 with hS
  have hn : (basePar n s DX).n.size = n.size := rfl
  have hs : (basePar n s DX).s.size = s.size := rfl
  have hD : (basePar n s DX).DX.size = DX.size := rfl
  have hK : (basePar n s DX).K = selDbl n := rfl
  have hb : (basePar n s DX).b = selBits n := rfl
  set P := basePar n s DX
  have kκ : (2 ^ P.K + 1).size ≤ P.K + 2 := size_two_pow_add_one _
  have kβ : (2 ^ P.b).size = P.b + 1 := Nat.size_pow
  have k2 : (2 : ℕ).size = 2 := by decide
  have kκ2 := size_sq_le (2 ^ P.K + 1)
  have kββ := size_mul_le (2 ^ P.b) (2 ^ P.b)
  have kDD := size_mul_le P.DX P.DX
  -- every summand of `g + 1` has at most `S` bits
  have t1 : (2 * P.n * (P.DX * P.DX)).size ≤ S := by
    have := size_mul_le (2 * P.n) (P.DX * P.DX)
    have := size_mul_le 2 P.n
    omega
  have t2 : (2 * (2 ^ P.K + 1) * 2 ^ P.b).size ≤ S := by
    have := size_mul_le (2 * (2 ^ P.K + 1)) (2 ^ P.b)
    have := size_mul_le 2 (2 ^ P.K + 1)
    omega
  have t3 : ((2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b)).size ≤ S := by
    have := size_mul_le ((2 ^ P.K + 1) ^ 2) (2 ^ P.b * 2 ^ P.b)
    omega
  have t4 : (2 * P.s * (2 ^ P.K + 1) * 2 ^ P.b).size ≤ S := by
    have := size_mul_le (2 * P.s * (2 ^ P.K + 1)) (2 ^ P.b)
    have := size_mul_le (2 * P.s) (2 ^ P.K + 1)
    have := size_mul_le 2 P.s
    omega
  have t5 : (P.s * 2 * ((2 ^ P.K + 1) * 2 ^ P.b) * P.DX).size ≤ S := by
    have := size_mul_le (P.s * 2 * ((2 ^ P.K + 1) * 2 ^ P.b)) P.DX
    have := size_mul_le (P.s * 2) ((2 ^ P.K + 1) * 2 ^ P.b)
    have := size_mul_le P.s 2
    have := size_mul_le (2 ^ P.K + 1) (2 ^ P.b)
    omega
  have t6 : (P.s * 2 * ((2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b)) * P.DX).size ≤ S := by
    have := size_mul_le (P.s * 2 * ((2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b))) P.DX
    have := size_mul_le (P.s * 2) ((2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b))
    have := size_mul_le P.s 2
    have := size_mul_le ((2 ^ P.K + 1) ^ 2) (2 ^ P.b * 2 ^ P.b)
    omega
  have t7 : ((2 ^ P.K + 1) * (2 ^ P.b * (P.DX * P.DX))).size ≤ S := by
    have := size_mul_le (2 ^ P.K + 1) (2 ^ P.b * (P.DX * P.DX))
    have := size_mul_le (2 ^ P.b) (P.DX * P.DX)
    omega
  have t8 : ((2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b * (P.DX * P.DX))).size ≤ S := by
    have := size_mul_le ((2 ^ P.K + 1) ^ 2) (2 ^ P.b * 2 ^ P.b * (P.DX * P.DX))
    have := size_mul_le (2 ^ P.b * 2 ^ P.b) (P.DX * P.DX)
    omega
  have t9 : P.n.size ≤ S := by omega
  have t10 : (1 : ℕ).size ≤ S := by
    have : (1 : ℕ).size = 1 := by decide
    omega
  have t11 : P.DX.size ≤ S := by omega
  -- a sum of twelve summands has at most `S + 11` bits
  have hadd : ∀ x y i : ℕ, x.size ≤ S + i → y.size ≤ S → (x + y).size ≤ S + (i + 1) :=
    fun x y i hx hy => (size_add_le x y).trans (by
      have : max x.size y.size ≤ S + i := max_le hx (hy.trans (by omega))
      omega)
  have hg : (P.g + 1).size ≤ S + 11 := by
    unfold Par.g Par.G
    exact hadd _ _ _ (hadd _ _ _ (hadd _ _ _ (hadd _ _ _ (hadd _ _ _ (hadd _ _ _ (hadd _ _ _
      (hadd _ _ _ (hadd _ _ _ (hadd _ _ _ (hadd _ _ 0 (by simpa using t1) t2) t3) t4) t5) t6) t7) t8)
      t9) t10) t11) t10
  have hM : P.Mb.size ≤ 6 + 2 * (n + s + 1).size + 3 * (S + 11) := by
    unfold Par.Mb
    have h1 := size_mul_le 32 ((P.n + P.s + 1) ^ 2 * (P.g + 1) ^ 3)
    have h2 := size_mul_le ((P.n + P.s + 1) ^ 2) ((P.g + 1) ^ 3)
    have h3 := size_sq_le (P.n + P.s + 1)
    have h4 := size_cube_le (P.g + 1)
    have h5 : (32 : ℕ).size = 6 := by decide
    have h6 : (P.n + P.s + 1).size = (n + s + 1).size := rfl
    omega
  omega

theorem le_two_pow_W {P : Par} (hr : P.Ranges) {a : ℕ} (h : a ≤ P.Mb) : a < 2 ^ (P.W - 1) :=
  lt_of_le_of_lt h (lt_of_lt_of_le hr.hMb (Nat.pow_le_pow_right (by norm_num)
    (by rw [hr.hW]; omega)))

/-- **The hypotheses of the stage hold with the chosen word sizes.** -/
theorem stagePar_valid {n s DX : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {X : Matrix ρ (Fin s) QC} {rows : List ρ} (hX : ‖cm X‖ ≤ 1) (hs1 : 1 ≤ s) (h128 : 128 * s ≤ n)
    (hcard : Fintype.card ρ = n) (hrl : rows.length = n) (hnd : rows.Nodup) (hall : ∀ i, i ∈ rows)
    (hDX : 0 < DX) : (stagePar n s DX).Valid X rows := by
  have hr := stagePar_ranges n s DX
  set P := stagePar n s DX with hP
  obtain ⟨hg, hbg, hLg, -, -⟩ := Par.g_facts (P := P)
  obtain ⟨b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := Par.basic (P := P)
  have hE1 : 2 * (P.L * P.L) * 2 ^ P.b < 2 ^ P.E1 := by
    have h1 : 2 * (P.L * P.L) * 2 ^ P.b ≤ 2 * (P.g * P.g * P.g) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hLg hLg) hbg
      have e : 2 * (P.L * P.L) * 2 ^ P.b = 2 * (P.L * P.L * 2 ^ P.b) := by ring
      omega
    have h2 := Par.mono b3 c3
    have : 2 * (P.g * P.g * P.g) ≤ P.Mb := by unfold Par.Mb; omega
    exact lt_of_le_of_lt (h1.trans this) hr.hMb
  have hWt : 18 * P.s * (2 ^ P.K + 1) ^ 2 * (P.DX * P.DX) * 2 ^ P.b * 2 ^ P.b + 1 <
      2 ^ (P.W - 1) := by
    apply le_two_pow_W hr
    have h1 : (2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b * (P.DX * P.DX)) ≤ P.g := by
      unfold Par.g Par.G; omega
    have e : 18 * P.s * (2 ^ P.K + 1) ^ 2 * (P.DX * P.DX) * 2 ^ P.b * 2 ^ P.b =
        18 * (P.s * ((2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b * (P.DX * P.DX)))) := by ring
    have h2 : P.s * ((2 ^ P.K + 1) ^ 2 * (2 ^ P.b * 2 ^ P.b * (P.DX * P.DX))) ≤
        (P.n + P.s + 1) ^ 2 * (P.g + 1) ^ 3 := Nat.mul_le_mul b2 (h1.trans c1)
    have h3 := Par.mono b3 c4
    rw [e]; unfold Par.Mb; omega
  have hWn : P.n < 2 ^ (P.W - 1) := by
    apply le_two_pow_W hr
    have := Par.mono b1 c4
    unfold Par.Mb; omega
  exact ⟨hX, hs1, h128, hcard, hrl, hnd, hall, rfl, rfl, hDX, hE1, hWt, hWn⟩

theorem idxI_lt (P : Par) {j : ℕ} (hj : j < P.s) : P.idxI j < P.nIn + P.total := by
  have h1 : (j + 1) * P.SZ ≤ P.s * P.SZ := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at h1
  obtain ⟨-, -, -, -, -, -, -, -, h9, h10, -, -⟩ := P.offs_facts
  unfold Par.idxI Par.sb Par.total; omega

theorem dI_lt (P : Par) {r : ℕ} (hr : r < P.n) : P.dI r < P.nIn + P.total := by
  unfold Par.dI Par.total; omega

/-- **The row-selection stage as a generated straight-line circuit.** The circuit chooses the
same ordered rows as `selRows`, outputs the stage permutation, has `d⁴ poly(n + p)` gates, and
is written in `d⁴ poly(n + p)` bit operations, wire numbers included. -/
theorem stage_circuit {n s DX : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {X : Matrix ρ (Fin s) QC} {rows : List ρ} {dflt : ρ} (hX : ‖cm X‖ ≤ 1) (hs1 : 1 ≤ s)
    (h128 : 128 * s ≤ n) (hcard : Fintype.card ρ = n) (hrl : rows.length = n) (hnd : rows.Nodup)
    (hall : ∀ i, i ∈ rows) (hDX : 0 < DX) {x : ℕ → ℤ}
    (hx : (stagePar n s DX).FrameIn X rows dflt x) :
    WF ((stagePar n s DX).nIn * (stagePar n s DX).W)
        (wcirc (stagePar n s DX).W (stagePar n s DX).nIn
          (letsProg (stagePar n s DX).nIn (stagePar n s DX).prog)) ∧
      (∀ j < s, Holds (run (inBits (stagePar n s DX).W (stagePar n s DX).nIn x)
          ((stagePar n s DX).nIn * (stagePar n s DX).W)
          (wcirc (stagePar n s DX).W (stagePar n s DX).nIn
            (letsProg (stagePar n s DX).nIn (stagePar n s DX).prog)))
        (wout (stagePar n s DX).W (stagePar n s DX).nIn
          (letsProg (stagePar n s DX).nIn (stagePar n s DX).prog)
          (letsReg (stagePar n s DX).nIn (stagePar n s DX).prog ((stagePar n s DX).idxI j)))
        (stagePar n s DX).W ((stagePar n s DX).pos x j)) ∧
      (List.range s).map (fun j => rows.getD ((stagePar n s DX).pos x j) dflt) =
        selRows X rows dflt n s ∧
      (∀ r < n, ∃ t < n, Holds (run (inBits (stagePar n s DX).W (stagePar n s DX).nIn x)
          ((stagePar n s DX).nIn * (stagePar n s DX).W)
          (wcirc (stagePar n s DX).W (stagePar n s DX).nIn
            (letsProg (stagePar n s DX).nIn (stagePar n s DX).prog)))
        (wout (stagePar n s DX).W (stagePar n s DX).nIn
          (letsProg (stagePar n s DX).nIn (stagePar n s DX).prog)
          (letsReg (stagePar n s DX).nIn (stagePar n s DX).prog ((stagePar n s DX).dI r)))
        (stagePar n s DX).W t ∧
        (permRows rows (selRows X rows dflt n s)).getD t dflt = rows.getD r dflt) ∧
      (wcirc (stagePar n s DX).W (stagePar n s DX).nIn
          (letsProg (stagePar n s DX).nIn (stagePar n s DX).prog)).length ≤
        2 + 3840 * (stagePar n s DX).W ^ 2 * ((selDbl n + 1) * (n + s + 1) ^ 4) ∧
      writeCost (wcirc (stagePar n s DX).W (stagePar n s DX).nIn
          (letsProg (stagePar n s DX).nIn (stagePar n s DX).prog)) ≤
        (wcirc (stagePar n s DX).W (stagePar n s DX).nIn
          (letsProg (stagePar n s DX).nIn (stagePar n s DX).prog)).length *
          (2 * ((stagePar n s DX).nIn * (stagePar n s DX).W +
            (wcirc (stagePar n s DX).W (stagePar n s DX).nIn
              (letsProg (stagePar n s DX).nIn (stagePar n s DX).prog)).length).size + 2) := by
  set P := stagePar n s DX with hP
  have hv : P.Valid X rows := stagePar_valid hX hs1 h128 hcard hrl hnd hall hDX
  have hr := stagePar_ranges n s DX
  obtain ⟨hWF, hHolds, hlen⟩ := Par.circuit hv hr hx
  refine ⟨hWF, fun j hj => ?_, Par.chosen_rows hv hx, fun r hr' => ?_, ?_, writeCost_le hWF⟩
  · have := hHolds _ (idxI_lt P hj)
    rwa [(Par.pos_spec hv hx hj).2.2.1] at this
  · obtain ⟨h0, hlt, hget⟩ := Par.dest_spec hv hx hr'
    refine ⟨(P.V x (P.dI r)).toNat, hlt, ?_, hget⟩
    have := hHolds _ (dI_lt P hr')
    rwa [show P.V x (P.dI r) = ((P.V x (P.dI r)).toNat : ℤ) from (Int.toNat_of_nonneg h0).symm]
      at this
  · exact hlen.trans P.gates_le

/-! ### The evaluator's stage of a supplied matrix -/

variable {k s : ℕ}

/-- **The stage circuit of the evaluator's row choice** (`execRows`, `execPerm`): under the
hypotheses of `execPerm_spec`, the circuit generated for the frame `(16/17) V'_{:,S}` (inputs: its
numerators over `D_X`) chooses the rows `execRows V'` in order and outputs, for every row, its
position in `permList (execRows V')`, the list of the permutation `execPerm V'`; `d⁴ poly(n+p)`
gates, written in `d⁴ poly(n+p)` bit operations. -/
theorem exec_stage_circuit (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (dflt : Fin k ⊕ Fin s) (hd : 256 ≤ k + s) (hs : s = (k + s) / 128)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1) {e : ℝ}
    (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16) {DX : ℕ} (hDX : 0 < DX) {x : ℕ → ℤ}
    (hx : (stagePar (k + s) s DX).FrameIn (execFrame V') (allRows k s) dflt x) :
    (List.range s).map (fun j => (allRows k s).getD ((stagePar (k + s) s DX).pos x j) dflt) =
        execRows V' dflt ∧
      (∀ j < s, Holds (run (inBits (stagePar (k + s) s DX).W (stagePar (k + s) s DX).nIn x)
          ((stagePar (k + s) s DX).nIn * (stagePar (k + s) s DX).W)
          (wcirc (stagePar (k + s) s DX).W (stagePar (k + s) s DX).nIn
            (letsProg (stagePar (k + s) s DX).nIn (stagePar (k + s) s DX).prog)))
        (wout (stagePar (k + s) s DX).W (stagePar (k + s) s DX).nIn
          (letsProg (stagePar (k + s) s DX).nIn (stagePar (k + s) s DX).prog)
          (letsReg (stagePar (k + s) s DX).nIn (stagePar (k + s) s DX).prog
            ((stagePar (k + s) s DX).idxI j)))
        (stagePar (k + s) s DX).W ((stagePar (k + s) s DX).pos x j)) ∧
      (∀ r < k + s, ∃ t < k + s, Holds
          (run (inBits (stagePar (k + s) s DX).W (stagePar (k + s) s DX).nIn x)
            ((stagePar (k + s) s DX).nIn * (stagePar (k + s) s DX).W)
            (wcirc (stagePar (k + s) s DX).W (stagePar (k + s) s DX).nIn
              (letsProg (stagePar (k + s) s DX).nIn (stagePar (k + s) s DX).prog)))
          (wout (stagePar (k + s) s DX).W (stagePar (k + s) s DX).nIn
            (letsProg (stagePar (k + s) s DX).nIn (stagePar (k + s) s DX).prog)
            (letsReg (stagePar (k + s) s DX).nIn (stagePar (k + s) s DX).prog
              ((stagePar (k + s) s DX).dI r)))
          (stagePar (k + s) s DX).W t ∧
        (permList (execRows V' dflt)).getD t dflt = (allRows k s).getD r dflt) ∧
      (wcirc (stagePar (k + s) s DX).W (stagePar (k + s) s DX).nIn
          (letsProg (stagePar (k + s) s DX).nIn (stagePar (k + s) s DX).prog)).length ≤
        2 + 3840 * (stagePar (k + s) s DX).W ^ 2 * ((selDbl (k + s) + 1) * (k + s + s + 1) ^ 4) := by
  have hcard : Fintype.card (Fin k ⊕ Fin s) = k + s := by simp
  have hs1 : 1 ≤ s := by omega
  have h128 : 128 * s ≤ k + s := by omega
  -- the frame is a contraction (as in `execPerm_spec`)
  have hY : ‖U.submatrix id Sum.inr‖ ≤ 1 :=
    (norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU
  have hYe : ‖(cm V').submatrix id Sum.inr - U.submatrix id Sum.inr‖ ≤ e := by
    have : (cm V').submatrix id Sum.inr - U.submatrix id Sum.inr =
        (cm V' - U).submatrix id Sum.inr := by ext a b; simp
    rw [this]; exact (norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe
  have hs1' : 1 ≤ Fintype.card (Fin s) := by rw [Fintype.card_fin]; exact hs1
  have h128' : 128 * Fintype.card (Fin s) ≤ Fintype.card (Fin k ⊕ Fin s) := by
    rw [Fintype.card_fin, hcard]; exact h128
  obtain ⟨hframe, -, -⟩ := robust_selection hY hYe he1 hs1' h128'
  have hX : ‖cm (execFrame V')‖ ≤ 1 := by rw [cm_execFrame]; exact hframe
  have hrl : (allRows k s).length = k + s := by simp [allRows]
  obtain ⟨-, hidx, hrows, hdest, hlen, -⟩ := stage_circuit (dflt := dflt) hX hs1 h128 hcard hrl
    nodup_allRows mem_allRows hDX hx
  have e : permRows (allRows k s) (selRows (execFrame V') (allRows k s) dflt (k + s) s) =
      permList (execRows V' dflt) := by
    unfold permRows permList execRows
    congr 1
    apply List.filter_congr
    intro y _
    simp only [List.contains_eq_mem]
    by_cases hy : y ∈ selRows (execFrame V') (allRows k s) dflt (k + s) s <;> simp [hy]
  rw [e] at hdest
  exact ⟨hrows, hidx, hdest, hlen⟩

end SelC

end LinearQuerySynthesis
