/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SelCirc.Final

/-!
# The evaluator's stage on the numerators of the supplied matrix

The evaluator's matrices are dyadic: their entries have denominators dividing `2^{e_V}`. The frame
`(16/17) V'_{:,S}` then has the common denominator `D_X = 17·2^{e_V}` and the integer numerators
`16·2^{e_V}·V'_{r,S}` (`frameNum`), so the stage circuit needs no hypothesis on its input words.

* `frameNum_in`: these numerators are input words for the frame (`FrameIn`).
* `selDbl_le`, `selBits_le`: the evaluator's precisions are `O(log d)`.
* `stage_gates_le`: the stage circuit has at most `2^32 (t + 1)³ (d + s + 1)⁴` gates, where
  `t = size(d + s + 1) + size D_X`.
* **`exec_stage_bits`**: on the numerators of a supplied dyadic matrix, the generated circuit
  chooses the rows `execRows V'` in order, outputs the list of the permutation `execPerm V'`, has at
  most `2^32 (size(d + s + 1) + e_V + 6)³ (d + s + 1)⁴` gates, and is written in at most
  `#gates · (2 size(#wires) + 2)` bit operations.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace SelC

open SLC SLC.WExp Exec

/-- The generated circuit of a stage. -/
def stageCirc (P : Par) : List Gt := wcirc P.W P.nIn (letsProg P.nIn P.prog)

/-- The output wires of variable `u` of a stage. -/
def stageWord (P : Par) (u : ℕ) : List ℕ := wout P.W P.nIn (letsProg P.nIn P.prog) (letsReg P.nIn P.prog u)

/-! ### The input words -/

variable {k s : ℕ}

/-- The input words of the evaluator's stage: word `2(r s + a) + q` holds
`16·2^{e_V}·(re, im)_q V'(row r, inr a)`. -/
def frameNum (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (dflt : Fin k ⊕ Fin s) (eV : ℕ)
    (u : ℕ) : ℤ :=
  if h : 0 < s then
    ⌊(16 * 2 ^ eV : ℚ) * (if u % 2 = 0 then
      (V' ((allRows k s).getD (u / (2 * s)) dflt) (Sum.inr ⟨u / 2 % s, Nat.mod_lt _ h⟩)).re else
      (V' ((allRows k s).getD (u / (2 * s)) dflt) (Sum.inr ⟨u / 2 % s, Nat.mod_lt _ h⟩)).im)⌋
  else 0

theorem floor_den_dvd {q : ℚ} {D : ℕ} (h : q.den ∣ D) : ((⌊(D : ℚ) * q⌋ : ℤ) : ℚ) = D * q := by
  obtain ⟨c, hc⟩ := h
  have e : (D : ℚ) * q = ((c * q.num : ℤ) : ℚ) := by
    rw [hc]; push_cast
    have := Rat.mul_den_eq_num q
    calc ((q.den : ℚ) * c) * q = c * (q * q.den) := by ring
      _ = c * q.num := by rw [this]
  rw [e, Int.floor_intCast]

/-- **The numerators of a dyadic matrix are input words for its frame**, with `D_X = 17·2^{e_V}`. -/
theorem frameNum_in (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (dflt : Fin k ⊕ Fin s)
    {eV : ℕ} (hs1 : 1 ≤ s) (hden : ∀ i j, DenC (2 ^ eV) (V' i j)) :
    (stagePar (k + s) s (17 * 2 ^ eV)).FrameIn (execFrame V') (allRows k s) dflt
      (frameNum V' dflt eV) := by
  intro r _ a
  have hs : 0 < s := hs1
  have h16 : ∀ q : ℚ, q.den ∣ 2 ^ eV → ((⌊(16 * 2 ^ eV : ℚ) * q⌋ : ℤ) : ℚ) = 16 * 2 ^ eV * q := by
    intro q hq
    have := floor_den_dvd (D := 16 * 2 ^ eV) (hq.trans (Dvd.intro_left 16 rfl))
    push_cast at this
    exact this
  have key : ∀ a : Fin s, ((frameNum V' dflt eV (mI s r a 0) : ℤ) : ℚ) =
      (execFrame V' ((allRows k s).getD r dflt) a).re * ((17 * 2 ^ eV : ℕ) : ℚ) ∧
      ((frameNum V' dflt eV (mI s r a 1) : ℤ) : ℚ) =
      (execFrame V' ((allRows k s).getD r dflt) a).im * ((17 * 2 ^ eV : ℕ) : ℚ) := by
    intro a
    have d0 := dec_mI (s := s) (a := r) (p := 0) a.2 (by norm_num)
    have d1 := dec_mI (s := s) (a := r) (p := 1) a.2 (by norm_num)
    have ha0 : (⟨mI s r a 0 / 2 % s, Nat.mod_lt _ hs⟩ : Fin s) = a := Fin.ext d0.2.1
    have ha1 : (⟨mI s r a 1 / 2 % s, Nat.mod_lt _ hs⟩ : Fin s) = a := Fin.ext d1.2.1
    have hre : (execFrame V' ((allRows k s).getD r dflt) a).re =
        16 / 17 * (V' ((allRows k s).getD r dflt) (Sum.inr a)).re := by
      simp [execFrame, QC.ofQ_mul]
    have him : (execFrame V' ((allRows k s).getD r dflt) a).im =
        16 / 17 * (V' ((allRows k s).getD r dflt) (Sum.inr a)).im := by
      simp [execFrame, QC.ofQ_mul]
    rw [hre, him]
    unfold frameNum
    rw [dite_eq_left hs, dite_eq_left hs, d0.1, d1.1, ha0, ha1,
      ite_eq_left d0.2.2,
      ite_eq_right (by rw [d1.2.2]; norm_num), h16 _ (hden _ _).1, h16 _ (hden _ _).2]
    push_cast
    constructor <;> ring
  exact key a

/-! ### The gate count in the bit lengths -/

theorem clog_le_size (n : ℕ) : Nat.clog 2 n ≤ n.size :=
  Nat.clog_le_of_le_pow (Nat.lt_size_self n).le

theorem size_two_mul_add_one_le (c : ℕ) : (2 * c + 1).size ≤ c + 1 := by
  rw [Nat.size_le]
  induction c with
  | zero => norm_num
  | succ c ih => rw [pow_succ]; omega

theorem selDbl_le (n : ℕ) : selDbl n ≤ 2 * n.size + 1 := by
  unfold selDbl
  have h1 := clog_le_size (n * (2 * Nat.clog 2 n + 1))
  have h2 := size_mul_le n (2 * Nat.clog 2 n + 1)
  have h3 := size_two_mul_add_one_le (Nat.clog 2 n)
  have h4 := clog_le_size n
  omega

theorem selBits_le (n : ℕ) : selBits n ≤ 12 * n.size + 9 := by
  unfold selBits
  have := selDbl_le n
  have := clog_le_size n
  omega

theorem size_le_of_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h

/-- **The word width in the bit lengths**: `W ≤ 490 t + 679`, `t = size(d + s + 1) + size D_X`. -/
theorem stagePar_W_le' (n s DX : ℕ) :
    (stagePar n s DX).W ≤ 490 * ((n + s + 1).size + DX.size) + 679 := by
  have h := stagePar_W_le n s DX
  have h1 := selDbl_le n
  have h2 := selBits_le n
  have h3 : n.size ≤ (n + s + 1).size := size_le_of_le (by omega)
  have h4 : s.size ≤ (n + s + 1).size := size_le_of_le (by omega)
  omega

/-- **The gate count of a stage**: at most `2^32 (t + 1)³ (d + s + 1)⁴` gates,
`t = size(d + s + 1) + size D_X`. -/
theorem stage_gates_le (n s DX : ℕ) :
    2 + 3840 * (stagePar n s DX).W ^ 2 * ((selDbl n + 1) * (n + s + 1) ^ 4) ≤
      2 ^ 32 * ((n + s + 1).size + DX.size + 1) ^ 3 * (n + s + 1) ^ 4 := by
  set t := (n + s + 1).size + DX.size with ht
  have hW : (stagePar n s DX).W ≤ 679 * (t + 1) := by
    have := stagePar_W_le' n s DX; omega
  have hK : selDbl n + 1 ≤ 2 * (t + 1) := by
    have := selDbl_le n
    have : n.size ≤ (n + s + 1).size := size_le_of_le (by omega)
    omega
  have hN : 1 ≤ (n + s + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hT : 1 ≤ (t + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hW2 : (stagePar n s DX).W ^ 2 ≤ (679 * (t + 1)) ^ 2 := Nat.pow_le_pow_left hW 2
  calc 2 + 3840 * (stagePar n s DX).W ^ 2 * ((selDbl n + 1) * (n + s + 1) ^ 4)
      ≤ 2 + 3840 * (679 * (t + 1)) ^ 2 * ((2 * (t + 1)) * (n + s + 1) ^ 4) := by
        gcongr
    _ = 2 + 3540794880 * ((t + 1) ^ 3 * (n + s + 1) ^ 4) := by ring
    _ ≤ 2 ^ 32 * ((t + 1) ^ 3 * (n + s + 1) ^ 4) := by
        have : 1 ≤ (t + 1) ^ 3 * (n + s + 1) ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
        omega
    _ = 2 ^ 32 * (t + 1) ^ 3 * (n + s + 1) ^ 4 := by ring

theorem size_seventeen_mul_pow (e : ℕ) : (17 * 2 ^ e).size = e + 5 := by
  rw [← Nat.shiftLeft_eq, Nat.size_shiftLeft (by norm_num)]
  have : (17 : ℕ).size = 5 := by decide
  omega

/-- **The row-selection stage of the evaluator on the numerators of a supplied dyadic matrix.**
Under the hypotheses of `execPerm_spec`, for a matrix `V'` with denominators dividing `2^{e_V}`,
the circuit generated for `d = k + s` rows and `D_X = 17·2^{e_V}`, run on the numerators
`frameNum V'`:

* holds on the index word of step `j` the scan position of the `j`-th row of `execRows V'`;
* holds on the destination word of row `r` its position in `permList (execRows V')`, the list of the
  permutation `execPerm V'`;
* has at most `2^32 (size(d + s + 1) + e_V + 6)³ (d + s + 1)⁴` gates: `d⁴ poly(n + p)`;
* is written in `#gates · (2 size(#wires) + 2)` bit operations, wire numbers included. -/
theorem exec_stage_bits (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (dflt : Fin k ⊕ Fin s) (hd : 256 ≤ k + s) (hs : s = (k + s) / 128)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1) {e : ℝ}
    (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16) {eV : ℕ} (hden : ∀ i j, DenC (2 ^ eV) (V' i j)) :
    (List.range s).map (fun j => (allRows k s).getD
        ((stagePar (k + s) s (17 * 2 ^ eV)).pos (frameNum V' dflt eV) j) dflt) =
        execRows V' dflt ∧
      (∀ j < s, Holds (run (inBits (stagePar (k + s) s (17 * 2 ^ eV)).W
          (stagePar (k + s) s (17 * 2 ^ eV)).nIn (frameNum V' dflt eV))
          ((stagePar (k + s) s (17 * 2 ^ eV)).nIn * (stagePar (k + s) s (17 * 2 ^ eV)).W)
          (stageCirc (stagePar (k + s) s (17 * 2 ^ eV))))
        (stageWord (stagePar (k + s) s (17 * 2 ^ eV)) ((stagePar (k + s) s (17 * 2 ^ eV)).idxI j))
        (stagePar (k + s) s (17 * 2 ^ eV)).W
        ((stagePar (k + s) s (17 * 2 ^ eV)).pos (frameNum V' dflt eV) j)) ∧
      (∀ r < k + s, ∃ t < k + s, Holds (run (inBits (stagePar (k + s) s (17 * 2 ^ eV)).W
          (stagePar (k + s) s (17 * 2 ^ eV)).nIn (frameNum V' dflt eV))
          ((stagePar (k + s) s (17 * 2 ^ eV)).nIn * (stagePar (k + s) s (17 * 2 ^ eV)).W)
          (stageCirc (stagePar (k + s) s (17 * 2 ^ eV))))
        (stageWord (stagePar (k + s) s (17 * 2 ^ eV)) ((stagePar (k + s) s (17 * 2 ^ eV)).dI r))
        (stagePar (k + s) s (17 * 2 ^ eV)).W t ∧
        (permList (execRows V' dflt)).getD t dflt = (allRows k s).getD r dflt) ∧
      (stageCirc (stagePar (k + s) s (17 * 2 ^ eV))).length ≤
        2 ^ 32 * ((k + s + s + 1).size + eV + 6) ^ 3 * (k + s + s + 1) ^ 4 ∧
      writeCost (stageCirc (stagePar (k + s) s (17 * 2 ^ eV))) ≤
        (stageCirc (stagePar (k + s) s (17 * 2 ^ eV))).length *
          (2 * ((stagePar (k + s) s (17 * 2 ^ eV)).nIn * (stagePar (k + s) s (17 * 2 ^ eV)).W +
            (stageCirc (stagePar (k + s) s (17 * 2 ^ eV))).length).size + 2) := by
  have hs1 : 1 ≤ s := by omega
  have hx := frameNum_in V' dflt hs1 hden
  obtain ⟨hrows, hidx, hdest, hlen⟩ := exec_stage_circuit V' dflt hd hs hU hUe he1
    (Nat.mul_pos (by norm_num) (Nat.two_pow_pos eV)) hx
  -- well-formedness, for the writing cost
  have hcard : Fintype.card (Fin k ⊕ Fin s) = k + s := by simp
  have hY : ‖U.submatrix id Sum.inr‖ ≤ 1 :=
    (norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU
  have hYe : ‖(cm V').submatrix id Sum.inr - U.submatrix id Sum.inr‖ ≤ e := by
    have : (cm V').submatrix id Sum.inr - U.submatrix id Sum.inr =
        (cm V' - U).submatrix id Sum.inr := by ext a b; simp
    rw [this]; exact (norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe
  have hs1' : 1 ≤ Fintype.card (Fin s) := by rw [Fintype.card_fin]; exact hs1
  have h128' : 128 * Fintype.card (Fin s) ≤ Fintype.card (Fin k ⊕ Fin s) := by
    rw [Fintype.card_fin, hcard]; omega
  obtain ⟨hframe, -, -⟩ := robust_selection hY hYe he1 hs1' h128'
  have hX : ‖cm (execFrame V')‖ ≤ 1 := by rw [cm_execFrame]; exact hframe
  have hrl : (allRows k s).length = k + s := by simp [allRows]
  obtain ⟨-, -, -, -, -, hwc⟩ := stage_circuit (dflt := dflt) hX hs1 (by omega) hcard hrl
    nodup_allRows mem_allRows (Nat.mul_pos (by norm_num) (Nat.two_pow_pos eV)) hx
  refine ⟨hrows, hidx, hdest, ?_, hwc⟩
  refine hlen.trans ((stage_gates_le (k + s) s (17 * 2 ^ eV)).trans (le_of_eq ?_))
  rw [size_seventeen_mul_pow]
  ring

end SelC

end LinearQuerySynthesis
