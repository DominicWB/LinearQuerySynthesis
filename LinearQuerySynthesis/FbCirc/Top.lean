/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Size

/-!
# Two stages with the evaluator's parameters and the word size chosen

`FbC.evalF k₂ s₂ s e_V K L P t`: the program of two stages for a supplied matrix of dimension
`k₂ + s₂ + s` with denominators `2^{e_V}`, the grid `M = 2^K` of length `L`, the frequency modulus
`P` and the target accuracy `2^{-t}`, with the evaluator's precision parameters
(`stepBits`, `phaseBits`, `stepIters`) and the word size `E₁ = size(M₁ + M₂ + Q)`, `W = 5E₁ + 4`
(both selectors' static bounds and the bound `Q` of the feedback words).

**`two_stage_circuit_evalF`**: under the hypotheses of `reduceStep_spec` at both levels
(`V` within `e` of a unitary, `16e + 2^{-t} ≤ 1/16`, `d ≥ 256`, `s = ⌊d/128⌋`, the same for
`k = k₂ + s₂`), the generated Boolean circuit is well formed, holds every program word on its
output wires, its first selector lists `execRows V`, its child words are the numerators of
`childQ V (execPerm V) K P t z`, its second selector — reading the child words — lists `execRows`
of the child, and it has at most
`2 + 6W²(640((K₁+1)(d+s+1)⁴ + (K₂+1)(k+s₂+1)⁴) + 32(n_I+3)(d+1)³ + s(7K+4)(3L+5))` gates.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC Matrix

namespace FPar

variable (F : FPar)

theorem d_pos_of {u : ℕ} (h : u < 2 * (F.d * F.d)) : 0 < F.d := by
  by_contra hd
  have : F.d = 0 := by omega
  rw [this] at h; omega

/-- **The input words** of a supplied matrix and a grid point: the numerators of `V` at scale
`2^{e_V}` (`u = 2(i d + j) + q`), then `z₀`, then `z_l`. -/
def inputOf (V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC) (z : Grid (2 ^ F.K) F.L)
    (u : ℕ) : ℤ :=
  if h : u < 2 * (F.d * F.d) then
    numQ F.eV (part (u % 2) (V (finSumFinEquiv.symm ⟨u / 2 / F.d, (dec2 h (F.d_pos_of h)).1⟩)
      (finSumFinEquiv.symm ⟨u / 2 % F.d, (dec2 h (F.d_pos_of h)).2.1⟩)))
  else if u = 2 * (F.d * F.d) then ((z.1.val : ℕ) : ℤ)
  else if h2 : u - (2 * (F.d * F.d) + 1) < F.L then ((z.2 ⟨u - (2 * (F.d * F.d) + 1), h2⟩).val : ℤ)
  else 0

/-- The input words of a matrix with denominators dividing `2^{e_V}` hold `V` and `z`. -/
theorem input_inputOf {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
    (hden : ∀ a b, DenC (2 ^ F.eV) (V a b)) (z : Grid (2 ^ F.K) F.L) :
    F.Input (F.inputOf V z) V z := by
  refine ⟨fun i j => ?_, ?_, fun l => ?_⟩
  · have hi : (i : ℕ) < F.d := i.2
    have hj : (j : ℕ) < F.d := j.2
    have key : ∀ q < 2, ((F.inputOf V z (F.vI i j q) : ℤ) : ℚ) =
        part q (V (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) * 2 ^ F.eV := by
      intro q hq
      have hlt : F.vI i j q < 2 * (F.d * F.d) := by
        have := idx_lt hi hj; unfold vI; omega
      have hd : 0 < F.d := F.d_pos_of hlt
      have e0 : F.vI i j q / 2 / F.d = i := by
        unfold vI
        rw [show (2 * (↑i * F.d + ↑j) + q) / 2 = ↑i * F.d + ↑j by omega, Nat.add_comm,
          Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj, zero_add]
      have e1 : F.vI i j q / 2 % F.d = j := by
        unfold vI
        rw [show (2 * (↑i * F.d + ↑j) + q) / 2 = ↑i * F.d + ↑j by omega, Nat.add_comm,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      have e2 : F.vI i j q % 2 = q := by unfold vI; omega
      unfold inputOf
      rw [dite_eq_left hlt]
      have hi' : (⟨F.vI i j q / 2 / F.d, (dec2 hlt (F.d_pos_of hlt)).1⟩ : Fin (F.k + F.s)) = i :=
        Fin.ext e0
      have hj' : (⟨F.vI i j q / 2 % F.d, (dec2 hlt (F.d_pos_of hlt)).2.1⟩ : Fin (F.k + F.s)) = j :=
        Fin.ext e1
      have hden' := hden (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
      have hp : (part q (V (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))).den ∣ 2 ^ F.eV := by
        unfold part; split_ifs
        · exact hden'.1
        · exact hden'.2
      rw [hi', hj', e2]
      exact numQ_eq hp
    exact ⟨key 0 (by norm_num), key 1 (by norm_num)⟩
  · unfold inputOf zI0
    rw [dite_eq_right (by omega), ite_eq_left rfl]
  · unfold inputOf zIl
    have hl : 2 * (F.d * F.d) + 1 + (l : ℕ) - (2 * (F.d * F.d) + 1) < F.L := by
      have := l.2; omega
    rw [dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left hl]
    have e : (⟨2 * (F.d * F.d) + 1 + (l : ℕ) - (2 * (F.d * F.d) + 1), hl⟩ : Fin F.L) = l :=
      Fin.ext (by simp)
    rw [e]

end FPar

/-- The parameters before the word size. -/
def basePar (k2 s2 s eV K L Pm t : ℕ) : FPar :=
  ⟨k2, s2, s, eV, stepBits (k2 + s2) s t, phaseBits s K t, stepIters t, K, L, Pm, 0, 0⟩

/-- The word-size parameter `E₁ = size(M₁ + M₂ + Q)`. -/
@[irreducible] def wE1 (k2 s2 s eV K L Pm t : ℕ) : ℕ :=
  ((basePar k2 s2 s eV K L Pm t).P1.Mb + (basePar k2 s2 s eV K L Pm t).P2.Mb +
    (basePar k2 s2 s eV K L Pm t).QB).size

/-- **The parameters of two stages** with the evaluator's precision and the word size chosen. -/
def evalF (k2 s2 s eV K L Pm t : ℕ) : FPar :=
  ⟨k2, s2, s, eV, stepBits (k2 + s2) s t, phaseBits s K t, stepIters t, K, L, Pm,
    5 * wE1 k2 s2 s eV K L Pm t + 4, wE1 k2 s2 s eV K L Pm t⟩

variable (k2 s2 s eV K L Pm t : ℕ)

theorem wE1_eq : wE1 k2 s2 s eV K L Pm t =
    ((basePar k2 s2 s eV K L Pm t).P1.Mb + (basePar k2 s2 s eV K L Pm t).P2.Mb +
      (basePar k2 s2 s eV K L Pm t).QB).size := by
  unfold wE1; rfl

theorem evalF_E1 : (evalF k2 s2 s eV K L Pm t).E1 = wE1 k2 s2 s eV K L Pm t := rfl

theorem evalF_W : (evalF k2 s2 s eV K L Pm t).W = 5 * wE1 k2 s2 s eV K L Pm t + 4 := rfl

theorem evalF_P1_Mb : (evalF k2 s2 s eV K L Pm t).P1.Mb = (basePar k2 s2 s eV K L Pm t).P1.Mb := rfl

theorem evalF_P2_Mb : (evalF k2 s2 s eV K L Pm t).P2.Mb = (basePar k2 s2 s eV K L Pm t).P2.Mb := rfl

theorem evalF_QB : (evalF k2 s2 s eV K L Pm t).QB = (basePar k2 s2 s eV K L Pm t).QB := rfl

theorem evalF_sum_lt : (basePar k2 s2 s eV K L Pm t).P1.Mb + (basePar k2 s2 s eV K L Pm t).P2.Mb +
    (basePar k2 s2 s eV K L Pm t).QB < 2 ^ (evalF k2 s2 s eV K L Pm t).E1 := by
  rw [evalF_E1, wE1_eq]; exact Nat.lt_size_self _

theorem evalF_ranges1 : (evalF k2 s2 s eV K L Pm t).P1.Ranges :=
  ⟨by change _ < 2 ^ (evalF k2 s2 s eV K L Pm t).E1
      rw [evalF_P1_Mb]; have := evalF_sum_lt k2 s2 s eV K L Pm t; omega, rfl⟩

theorem evalF_ranges2 : (evalF k2 s2 s eV K L Pm t).P2.Ranges :=
  ⟨by change _ < 2 ^ (evalF k2 s2 s eV K L Pm t).E1
      rw [evalF_P2_Mb]; have := evalF_sum_lt k2 s2 s eV K L Pm t; omega, rfl⟩

theorem evalF_QB_lt : (evalF k2 s2 s eV K L Pm t).QB < 2 ^ ((evalF k2 s2 s eV K L Pm t).W - 1) := by
  rw [evalF_QB]
  have h1 := evalF_sum_lt k2 s2 s eV K L Pm t
  have h2 : 2 ^ (evalF k2 s2 s eV K L Pm t).E1 ≤ 2 ^ ((evalF k2 s2 s eV K L Pm t).W - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by rw [evalF_E1, evalF_W]; omega)
  omega

/-- The word size: `E₁ ≤ size M₁ + size M₂ + size Q + 2`. -/
theorem evalF_E1_le : (evalF k2 s2 s eV K L Pm t).E1 ≤
    (basePar k2 s2 s eV K L Pm t).P1.Mb.size + (basePar k2 s2 s eV K L Pm t).P2.Mb.size +
      (basePar k2 s2 s eV K L Pm t).QB.size + 2 := by
  rw [evalF_E1, wE1_eq]
  set a := (basePar k2 s2 s eV K L Pm t).P1.Mb
  set b := (basePar k2 s2 s eV K L Pm t).P2.Mb
  set c := (basePar k2 s2 s eV K L Pm t).QB
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have hc := Nat.lt_size_self c
  have e : 2 ^ (a.size + b.size + c.size + 2) = 2 ^ a.size * 2 ^ b.size * 2 ^ c.size * 4 := by
    rw [pow_add, pow_add, pow_add]; norm_num
  rw [e]
  have h1 : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b.size := Nat.one_le_two_pow
  have h3 : 1 ≤ 2 ^ c.size := Nat.one_le_two_pow
  set P := 2 ^ a.size * 2 ^ b.size * 2 ^ c.size with hP
  have hA : 2 ^ a.size ≤ P :=
    calc 2 ^ a.size = 2 ^ a.size * 1 * 1 := by ring
      _ ≤ P := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2) h3
  have hB : 2 ^ b.size ≤ P :=
    calc 2 ^ b.size = 1 * 2 ^ b.size * 1 := by ring
      _ ≤ P := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h3
  have hC : 2 ^ c.size ≤ P :=
    calc 2 ^ c.size = 1 * 1 * 2 ^ c.size := by ring
      _ ≤ P := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl
  omega

/-- **Two consecutive row-selection stages as one Boolean circuit, with the evaluator's
parameters**: the second stage reads the child matrix produced by the first. -/
theorem two_stage_circuit_evalF {x : ℕ → ℤ}
    {V : Matrix (Fin (evalF k2 s2 s eV K L Pm t).k ⊕ Fin s) (Fin (evalF k2 s2 s eV K L Pm t).k ⊕ Fin s) QC}
    {z : Grid (2 ^ K) L} (hx : (evalF k2 s2 s eV K L Pm t).Input x V z)
    (dflt : Fin (evalF k2 s2 s eV K L Pm t).k ⊕ Fin s) (dflt2 : Fin k2 ⊕ Fin s2)
    (hd : 256 ≤ k2 + s2 + s) (hs : s = (k2 + s2 + s) / 128)
    (hd2 : 256 ≤ k2 + s2) (hs2 : s2 = (k2 + s2) / 128)
    {U : Matrix (Fin (evalF k2 s2 s eV K L Pm t).k ⊕ Fin s) (Fin (evalF k2 s2 s eV K L Pm t).k ⊕ Fin s) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) {e : ℝ} (hUe : ‖cm V - U‖ ≤ e)
    (he : 16 * e + (1 / 2 : ℝ) ^ t ≤ 1 / 16) (hPm : 0 < Pm) :
    let F := evalF k2 s2 s eV K L Pm t
    WF (F.nIn0 * F.W) (wcirc F.W F.nIn0 (letsProg F.nIn0 F.prog)) ∧
      (∀ u < F.nIn0 + F.prog.length,
        Holds (run (inBits F.W F.nIn0 x) (F.nIn0 * F.W) (wcirc F.W F.nIn0 (letsProg F.nIn0 F.prog)))
          (wout F.W F.nIn0 (letsProg F.nIn0 F.prog) (letsReg F.nIn0 F.prog u)) F.W
          (letsEval F.prog x F.nIn0 u)) ∧
      (List.range s).map (fun j => (allRows F.k s).getD
        (F.idx1 (letsEval F.prog x F.nIn0) j) dflt) = execRows V dflt ∧
      F.InC (letsEval F.prog x F.nIn0) (childQ V (execPerm V dflt) K Pm t z).get ∧
      (List.range s2).map (fun j => (allRows k2 s2).getD
        (F.idx2 (letsEval F.prog x F.nIn0) j) dflt2) =
        execRows (F.view2 (childQ V (execPerm V dflt) K Pm t z).get) dflt2 ∧
      (wcirc F.W F.nIn0 (letsProg F.nIn0 F.prog)).length ≤ 2 + 6 * F.W ^ 2 *
        (640 * ((F.P1.K + 1) * (F.d + s + 1) ^ 4 + (F.P2.K + 1) * (F.k + s2 + 1) ^ 4) +
          32 * (F.nI + 3) * (F.d + 1) ^ 3 + s * F.Phs * (3 * L + 5)) := by
  intro F
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := FPar.two_stage_circuit F hx dflt dflt2
    (evalF_ranges1 k2 s2 s eV K L Pm t) (evalF_ranges2 k2 s2 s eV K L Pm t) hd hs hd2 hs2 hU hUe he
    rfl rfl rfl hPm (evalF_QB_lt k2 s2 s eV K L Pm t)
  refine ⟨h1, h2, h3, h4, h5, h6.trans ?_⟩
  have hs2k : F.s2 ≤ F.k := by show s2 ≤ k2 + s2; omega
  have := F.letsSize_prog_le hs2k
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) 2

end FbC

end LinearQuerySynthesis
