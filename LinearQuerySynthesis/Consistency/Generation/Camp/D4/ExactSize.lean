import LinearQuerySynthesis.Refined.GenXCost
import LinearQuerySynthesis.Refined.WireFull

/-!
# Standalone check: the exact size of a compiled stage

The word compiler `XC.xcomp` at one word length `W` emits a number of gates that depends only on the
instructions: `W` for a constant, `5W` for a sum, `6W` for a difference, `W(W+1)/2 + 5W²` for a
product (`mulCostAux W 0 W`), none for a shift, `W + 2 + W(8W + 5)` for a quotient and
`2 + m(9m + 21)`, `m = ⌈W/2⌉`, for a square root.

* **`xwcirc_length`**: the exact number of gates of a compiled word program;
* **`circT_length`**: the exact size of the terminal stage of the wire oracle;
* **`circT_length_ge`**, **`oracleCircW_gates_ge`**: the terminal stage contains a product at the
  word length `W_T ≥ (prec + 3)(b_B + 1) ≥ 2p²`, so the circuit `WireM.oracleCircW n p r U_in` has
  at least `20 p⁴` gates, for every `n`, `r` and every input matrix;
* **`oracleCircW_not_table`**: no constant `C` bounds the size of `oracleCircW` by
  `C N² (N + p + 1) (n + p + 1)²` (Eq. (A.9) of the manuscript), already at `n = 0`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace XC

open SLC

/-! ### The product -/

/-- The gates of the rows `j, …, j + m - 1` of the schoolbook product at word length `W`. -/
def mulCostAux (W : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | j, m + 1 => (W - j) + 5 * W + mulCostAux W (j + 1) m

theorem mulCostAux_ge (W : ℕ) : ∀ (m j : ℕ), 5 * W * m ≤ mulCostAux W j m
  | 0, _ => by simp [mulCostAux]
  | m + 1, j => by
    have := mulCostAux_ge W m (j + 1)
    simp only [mulCostAux]
    have e : 5 * W * (m + 1) = 5 * W * m + 5 * W := by ring
    omega

theorem mulCostAux_le (W : ℕ) : ∀ (m j : ℕ), mulCostAux W j m ≤ 6 * W * m
  | 0, _ => by simp [mulCostAux]
  | m + 1, j => by
    have := mulCostAux_le W m (j + 1)
    simp only [mulCostAux]
    have e : 6 * W * (m + 1) = 6 * W * m + 6 * W := by ring
    omega

theorem mulAux_length {W z0 : ℕ} {as : List ℕ} (has : as.length = W) :
    ∀ (bs : List ℕ) (k : ℕ) (acc : List ℕ) (j : ℕ), acc.length = W → j + bs.length ≤ W →
      (mulAux W z0 as k acc j bs).1.length = mulCostAux W j bs.length ∧
        (mulAux W z0 as k acc j bs).2.length = W
  | [], k, acc, j, hacc, _ => by simp [mulAux, mulCostAux, hacc]
  | b :: bs, k, acc, j, hacc, hj => by
    have hjW : j ≤ W := by simp only [List.length_cons] at hj; omega
    have h1 := mulStep_length (W := W) (z0 := z0) (as := as) k (acc := acc) (j := j) (b := b) has
      hacc hjW
    have h2 : (mulStep W z0 as k acc j b).2.length = W := by
      simp only [mulStep]
      rw [addSum_length _ _ _ _ (by simp [hacc]; omega), hacc]
    obtain ⟨g1, g2⟩ := mulAux_length (z0 := z0) has bs (k + (mulStep W z0 as k acc j b).1.length)
      (mulStep W z0 as k acc j b).2 (j + 1) h2 (by simp only [List.length_cons] at hj; omega)
    refine ⟨?_, ?_⟩
    · simp only [mulAux, List.length_append, List.length_cons, mulCostAux]
      rw [g1, h1]
    · simp only [mulAux]; exact g2

/-! ### The quotient and the square root -/

theorem loopG_length (one : ℕ) (nbs : List ℕ) : ∀ (as : List ℕ) (k : ℕ) (rs : List ℕ),
    nbs.length = rs.length → (loopG k one nbs rs as).length = as.length * (8 * rs.length + 5)
  := by
    solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.GenX.loopG_length, *]

theorem loopQ_length (one : ℕ) (nbs : List ℕ) : ∀ (as : List ℕ) (k : ℕ) (rs qs : List ℕ),
    nbs.length = rs.length → (loopQ k one nbs rs qs as).length = qs.length + as.length
  := by
    solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.GenX.loopQ_length, *]



theorem sqStepG_length {k lo hi one zr : ℕ} {rs qs : List ℕ} (h : qs.length ≤ rs.length) :
    (sqStepG k lo hi one zr rs qs).length = 9 * rs.length + 12  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.GenX.sqStepG_length, *]

theorem sqStepR_length {k lo hi one : ℕ} {rs : List ℕ} :
    (sqStepR k lo hi one rs).length = rs.length  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.GenX.sqStepR_length, *]

theorem sqLoop_length (one zr : ℕ) : ∀ (ps : List (ℕ × ℕ)) (k : ℕ) (rs qs : List ℕ),
    qs.length ≤ rs.length → (ps ≠ [] → 1 ≤ qs.length) →
      (sqLoopG k one zr rs qs ps).length = ps.length * (9 * rs.length + 12) ∧
        (sqLoopQ k one zr rs qs ps).length = qs.length
  | [], k, rs, qs, _, _ => by simp [sqLoopG, sqLoopQ]
  | p :: ps, k, rs, qs, h, h1 => by
    have hq : 1 ≤ qs.length := h1 (by simp)
    have hQ : (sqStepQ k p.1 p.2 one rs qs).length = qs.length := by
      simp only [sqStepQ, List.length_cons, List.length_dropLast]; omega
    obtain ⟨g1, g2⟩ := sqLoop_length one zr ps (k + (9 * rs.length + 12))
      (sqStepR k p.1 p.2 one rs) (sqStepQ k p.1 p.2 one rs qs)
      (by rw [hQ, sqStepR_length]; exact h) (fun _ => by rw [hQ]; exact hq)
    refine ⟨?_, ?_⟩
    · simp only [sqLoopG, List.length_append, List.length_cons]
      rw [sqStepG_length h, g1, sqStepR_length]
      ring
    · simp only [sqLoopQ]; rw [g2, hQ]

theorem usqrt_length (k : ℕ) (as : List ℕ) :
    (usqrtG k as).length = 2 + (as.length + 1) / 2 * (9 * ((as.length + 1) / 2) + 21) ∧
      (usqrtQ k as).length = (as.length + 1) / 2 := by
  obtain ⟨g1, g2⟩ := sqLoop_length k (k + 1) (pairsOf (k + 1) as).reverse (k + 2)
    (List.replicate ((as.length + 1) / 2 + 1) (k + 1))
    (List.replicate ((as.length + 1) / 2) (k + 1)) (by simp) (fun hne => by
      have hl : (pairsOf (k + 1) as).reverse.length ≠ 0 := by
        intro h0; exact hne (List.length_eq_zero_iff.1 h0)
      rw [List.length_reverse, pairsOf_length] at hl
      simp only [List.length_replicate]; omega)
  refine ⟨?_, ?_⟩
  · simp only [usqrtG, List.length_append, List.length_cons, List.length_nil]
    rw [g1, List.length_reverse, pairsOf_length, List.length_replicate]
    ring
  · simp only [usqrtQ]; rw [g2, List.length_replicate]

/-! ### The exact size of a compiled program -/

/-- **The number of gates of one instruction** compiled at word length `W`. -/
def insCost (W : ℕ) : XIns → ℕ
  | .w (.cst _) => W
  | .w (.add _ _) => 5 * W
  | .w (.sub _ _) => 6 * W
  | .w (.mul _ _) => mulCostAux W 0 W
  | .w (.sar _ _) => 0
  | .div _ _ => W + 2 + W * (8 * W + 5)
  | .sqrt _ => 2 + (W + 1) / 2 * (9 * ((W + 1) / 2) + 21)

/-- The number of gates of a program compiled at word length `W`. -/
def progCost (W : ℕ) (prog : List XIns) : ℕ := (prog.map (insCost W)).sum

theorem xcompIns_length {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W)
    (ins : XIns) :
    (xcompIns W z0 z1 k R ins).1.length = insCost W ins ∧
      (xcompIns W z0 z1 k R ins).2.length = W := by
  rcases ins with (c | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, c⟩) | ⟨i, j⟩ | i
  · simp [xcompIns, compIns, insCost, natG_length]
  · have hl : (R i).length = (R j).length := by rw [hR i, hR j]
    simp only [xcompIns, compIns, insCost]
    rw [addW_length _ _ _ _ hl, addSum_length _ _ _ _ hl, hR i]
    exact ⟨rfl, rfl⟩
  · have hl : (R i).length = (R j).length := by rw [hR i, hR j]
    simp only [xcompIns, compIns, insCost]
    rw [subG_length _ _ _ _ hl, subOut, addSum_length _ _ _ _ (by simp [hl]), hR i, hR j]
    exact ⟨rfl, rfl⟩
  · have := mulAux_length (W := W) (z0 := z0) (hR i) (R j) k (List.replicate W z0) 0 (by simp)
      (by rw [hR j]; omega)
    rw [hR j] at this
    simpa only [xcompIns, compIns, insCost, mulG] using this
  · simp [xcompIns, compIns, insCost, sarW_length, hR i]
  · simp only [xcompIns, insCost]
    rw [_root_.LinearQuerySynthesis.Refined.GenX.udivG_length, _root_.LinearQuerySynthesis.Refined.GenX.udivQ_length, hR i, hR j]
    exact ⟨rfl, rfl⟩
  · obtain ⟨g1, g2⟩ := usqrt_length k (R i)
    simp only [xcompIns, insCost, List.length_append, List.length_replicate]
    rw [g1, g2, hR i]
    refine ⟨rfl, ?_⟩
    omega

/-- **The exact number of gates of the compiler**: the sum of the costs of the instructions. -/
theorem xcomp_length {W z0 z1 : ℕ} : ∀ (prog : List XIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → (xcomp W z0 z1 k R n prog).1.length = progCost W prog
  | [], _, _, _, _ => by simp [xcomp, progCost]
  | ins :: is, k, R, n, hR => by
    obtain ⟨h1, h2⟩ := xcompIns_length (z0 := z0) (z1 := z1) (k := k) hR ins
    have hR' : ∀ i, (Function.update R n (xcompIns W z0 z1 k R ins).2 i).length = W := by
      intro i
      by_cases hi : i = n
      · subst hi; rw [Function.update_self]; exact h2
      · rw [Function.update_of_ne hi]; exact hR i
    have := xcomp_length (z0 := z0) (z1 := z1) is (k + (xcompIns W z0 z1 k R ins).1.length)
      (Function.update R n (xcompIns W z0 z1 k R ins).2) (n + 1) hR'
    simp only [xcomp, List.length_append, progCost, List.map_cons, List.sum_cons]
    rw [this, h1]
    rfl

/-- **The exact number of gates of the circuit of a word program.** -/
theorem xwcirc_length (W nIn : ℕ) (prog : List XIns) :
    (xwcirc W nIn prog).length = 2 + progCost W prog := by
  simp only [xwcirc, List.length_cons]
  rw [xcomp_length prog _ _ _ (fun i => by simp [inWords])]
  omega

/-- A let-program ending with a product ends with a product instruction. -/
theorem xletsComp_mul_last (a b : WExp) : ∀ (xs : List XE) (env : ℕ → ℕ) (t n : ℕ),
    ∃ (P : List XIns) (i j : ℕ),
      (xletsComp (xs ++ [XE.e (WExp.mul a b)]) env t n).1 = P ++ [XIns.w (WIns.mul i j)]
  | [], env, t, n => by
    refine ⟨((a.comp env n).1 ++ (b.comp env (n + (a.comp env n).1.length)).1).map XIns.w,
      (a.comp env n).2, (b.comp env (n + (a.comp env n).1.length)).2, ?_⟩
    simp [xletsComp, XE.comp, WExp.comp]
  | x :: xs, env, t, n => by
    obtain ⟨P, i, j, h⟩ := xletsComp_mul_last a b xs (Function.update env t (x.comp env n).2)
      (t + 1) (n + (x.comp env n).1.length)
    refine ⟨(x.comp env n).1 ++ P, i, j, ?_⟩
    simp only [List.cons_append, xletsComp]
    rw [h, List.append_assoc]

/-- A compiled let-program ending with a product has at least `5W²` gates. -/
theorem xwcirc_mul_ge (W nIn : ℕ) (xs : List XE) (a b : WExp) :
    5 * W * W ≤ (xwcirc W nIn (xletsProg nIn (xs ++ [XE.e (WExp.mul a b)]))).length := by
  obtain ⟨P, i, j, h⟩ := xletsComp_mul_last a b xs id nIn nIn
  rw [xwcirc_length, xletsProg, h]
  simp only [progCost, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, insCost]
  have := mulCostAux_ge W W 0
  omega

end XC

/-! ### The terminal stage of the wire oracle -/

namespace WireT

open SLC XC Bin

variable (n p r : ℕ)

/-- **The exact size of the terminal stage.** -/
theorem circT_length :
    (circT n p r).length =
      2 + progCost (WT n p r) (xletsProg (nT n p r) (progT n p r)) :=
  xwcirc_length _ _ _

theorem WT_ge_sq : 2 * (p * p) ≤ WT n p r := by
  have hD : p + 94 ≤ Prm.D n p := by unfold Prm.D; omega
  have h1 : 2 * p ≤ Prm.prec n p + 3 := by unfold Prm.prec; omega
  have h2 : p ≤ Prm.bB n p + 1 := by unfold Prm.bB; omega
  have h3 : 2 * p * p ≤ (Prm.prec n p + 3) * (Prm.bB n p + 1) := Nat.mul_le_mul h1 h2
  have e : 2 * p * p = 2 * (p * p) := by ring
  unfold WT
  omega

/-- **The terminal stage has at least `20 p⁴` gates.** -/
theorem circT_length_ge : 20 * p ^ 4 ≤ (circT n p r).length := by
  have h := xwcirc_mul_ge (WT n p r) (nT n p r)
    (List.ofFn (fun u : Fin 4 => XE.e (preW n p r u)) ++ blkT n p r)
    (WExp.mul (WExp.var (KMt n p r)) (WExp.var (nT n p r))) (WExp.var (selT n p r))
  have e : List.ofFn (fun u : Fin 4 => XE.e (preW n p r u)) ++ blkT n p r ++
      [XE.e (WExp.mul (WExp.mul (WExp.var (KMt n p r)) (WExp.var (nT n p r)))
        (WExp.var (selT n p r)))] = progT n p r := by
    simp only [progT, finW, List.append_assoc]
  rw [e] at h
  have hW := WT_ge_sq n p r
  have h4 : (2 * (p * p)) * (2 * (p * p)) ≤ WT n p r * WT n p r := Nat.mul_le_mul hW hW
  have e4 : 20 * p ^ 4 = 5 * ((2 * (p * p)) * (2 * (p * p))) := by ring
  have e5 : 5 * WT n p r * WT n p r = 5 * (WT n p r * WT n p r) := by ring
  unfold circT
  omega

end WireT

namespace WireM

open Bin

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-- **The circuit of the wire oracle has at least `20 p⁴` gates**, for every `n`, every coefficient
precision `r` and every input matrix. -/
theorem oracleCircW_gates_ge : 20 * p ^ 4 ≤ (oracleCircW n p r Uin).gates.length := by
  have h := WireT.circT_length_ge n p r
  simp only [oracleCircW, gT, List.length_append, List.length_map]
  omega

/-- **The size of `oracleCircW` is not of the form of Eq. (A.9)**: for every constant `C` there is
a `p` such that at `n = 0`, for every coefficient precision and every input matrix, the circuit has
more than `C N² (N + p + 1) (n + p + 1)²` gates. -/
theorem oracleCircW_not_table (C : ℕ) :
    ∃ p : ℕ, ∀ (r : ℕ) (Uin : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) (DyC (Prm.inExp 0 p))),
      C * ((2 ^ 0) ^ 2 * (2 ^ 0 + p + 1) * (0 + p + 1) ^ 2) <
        (oracleCircW 0 p r Uin).gates.length := by
  refine ⟨C + 2, fun r Uin => ?_⟩
  have h := oracleCircW_gates_ge (n := 0) (p := C + 2) (r := r) (Uin := Uin)
  refine lt_of_lt_of_le ?_ h
  have e : C * ((2 ^ 0) ^ 2 * (2 ^ 0 + (C + 2) + 1) * (0 + (C + 2) + 1) ^ 2) =
      C * ((C + 4) * (C + 3) ^ 2) := by ring
  rw [e]
  nlinarith [sq_nonneg (C : ℤ), Nat.zero_le C, mul_pos (Nat.succ_pos C) (Nat.succ_pos C),
    Nat.zero_le (C ^ 2), Nat.zero_le (C ^ 3), Nat.zero_le (C ^ 4)]

/-- Auxiliary specification `oracleCircW_not_table_one`. -/
theorem oracleCircW_not_table_one (C : ℕ) :
    ∃ p : ℕ, ∀ (r : ℕ) (Uin : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) (DyC (Prm.inExp 1 p))),
      C * ((2 ^ 1) ^ 2 * (2 ^ 1 + p) * (1 + p + 1) ^ 2) < (oracleCircW 1 p r Uin).gates.length := by
  refine ⟨C + 8, fun r Uin => ?_⟩
  have h := oracleCircW_gates_ge (n := 1) (p := C + 8) (r := r) (Uin := Uin)
  refine lt_of_lt_of_le ?_ h
  have e : C * ((2 ^ 1) ^ 2 * (2 ^ 1 + (C + 8)) * (1 + (C + 8) + 1) ^ 2) = 4 * C * (C + 10) ^ 3 := by
    ring
  rw [e]
  have a : 4 * (C + 10) ≤ 5 * (C + 8) := by omega
  have b : (4 * (C + 10)) ^ 3 ≤ (5 * (C + 8)) ^ 3 := Nat.pow_le_pow_left a 3
  rw [mul_pow, mul_pow] at b
  norm_num at b
  obtain ⟨y, hy⟩ : ∃ y, (C + 8) ^ 3 = y := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, (C + 10) ^ 3 = z := ⟨_, rfl⟩
  rw [hy, hz] at b
  have hy1 : 1 ≤ y := by rw [← hy]; exact Nat.one_le_pow _ _ (by omega)
  have e4 : (C + 8) ^ 4 = (C + 8) * y := by rw [← hy]; ring
  rw [hz, e4]
  have d : 4 * C * (64 * z) ≤ 4 * C * (125 * y) := Nat.mul_le_mul_left _ b
  nlinarith [d, hy1]

end WireM

end Refined

end LinearQuerySynthesis

