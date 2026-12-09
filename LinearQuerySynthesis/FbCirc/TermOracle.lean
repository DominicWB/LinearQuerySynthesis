/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.TermCirc

/-!
# One oracle bit from a raw address, with the terminal records

`Prm.oprog2 W E₁ U_in`: the program `oprog` of the permutation bits, followed by the terminal block
`TmC.Term` (on the register number and tag fields of the decoder, the child words of the block of
transition `0` — or the supplied matrix when `J = 0` — and the mask bits) and a final word
`(out + [τ < 8(J+1)] T) mod 2` combining the output `out` of `oprog` with the parity `T` of the
terminal block.

* `chain_bot`: along the chain, the child words of the block of transition `0` hold the matrix of
  level `0` along the path (`botM`), whose norm is at most `17/16`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-! ### The program -/

/-- The parameters of the terminal block. -/
def tP (W : ℕ) : TmC.TPar where
  W := W
  A := Aw n p
  d := dimL n 0
  cR0 := cR n p 0
  cTW := Enum.card (TW (dimL n 0) (K₁ n p) (K₂ n p) (Q n p))
  eSc := 2 * K₁ n p + K₂ n p + qQ n p
  qQ := qQ n p
  eLb := qQ n p + K₂ n p + K₁ n p
  E := eLev n p 0
  prec := prec n p
  bB := bB n p
  K₁ := K₁ n p
  K₂ := K₂ n p
  Kh := Kh n p
  bF := bF n p

/-- The matrix sources of the terminal block: the supplied matrix if `J = 0`, else the child
words of the block of transition `0`. -/
def msrc0 (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (u : ℕ) : WExp :=
  if J n = 0 then vtop n p Uin u
  else if u < 2 * (dimL n 0 * dimL n 0) then var (bposF n p W E1 0 + (trF n p W E1 0).oF + u)
  else cst 0

/-- The start of the terminal block. -/
abbrev oT2 (W E1 : ℕ) : ℕ := widthX n p + (nDec n p + bLen n p W E1 (J n) + nOut n p)

/-- The position of the terminal parity. -/
abbrev tPos (W E1 : ℕ) : ℕ := (tP n p W).oT (oT2 n p W E1) + 2

/-- The final word: `(out + [τ < 8(J+1)] T) mod 2`. -/
def finE (W E1 : ℕ) : WExp :=
  sub (add (var (outPos n p W E1)) (mul (var (dV n p)) (var (tPos n p W E1))))
    (mul (cst 2) (sar (add (var (outPos n p W E1)) (mul (var (dV n p)) (var (tPos n p W E1)))) 1))

/-- **The program of one oracle bit with the terminal records.** -/
def oprog2 (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : List WExp :=
  oprog n p W E1 Uin ++
    (tP n p W).Term (dR n p) (dT1 n p) (dT2 n p) (msrc0 n p W E1 Uin) (oT2 n p W E1) ++
    [finE n p W E1]

/-- The position of the output word. -/
abbrev outPos2 (W E1 : ℕ) : ℕ := oT2 n p W E1 + (tP n p W).nTerm

theorem oprog2_length (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    (oprog2 n p W E1 Uin).length = nDec n p + bLen n p W E1 (J n) + nOut n p + (tP n p W).nTerm + 1 := by
  simp only [oprog2, List.length_append, oprog_length, TmC.TPar.Term_length, List.length_singleton]

theorem outPos2_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    outPos2 n p W E1 = widthX n p + (oprog2 n p W E1 Uin).length - 1 := by
  rw [oprog2_length]; unfold outPos2 oT2; omega

/-! ### Well-formedness -/

theorem child0_lt (W E1 : ℕ) (hJ : 1 ≤ J n) {u : ℕ} (hu : u < 2 * (dimL n 0 * dimL n 0)) :
    bposF n p W E1 0 + (trF n p W E1 0).oF + u < oOf n p W E1 := by
  have h1 := (bAt_bounds n p W E1 (J n) (bStart n p) 0 (by omega)).2
  have h2 : (trF n p W E1 0).o2 = (trF n p W E1 0).oF + 2 * (dimL n 0 * dimL n 0) := rfl
  unfold bposF oOf; omega

theorem msrc0_vars (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (u : ℕ) :
    (msrc0 n p W E1 Uin u).VarsLt (oT2 n p W E1) := by
  unfold msrc0
  split_ifs with h0 h1
  · trivial
  · show _ < _
    have := child0_lt n p W E1 (by omega) h1
    unfold oOf bStart at this; unfold oT2; omega
  · trivial

theorem msrc0_size (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (u : ℕ) :
    (msrc0 n p W E1 Uin u).size ≤ 1 := by
  unfold msrc0 vtop; split_ifs <;> simp [size]

theorem tP_bB : 1 ≤ (tP n p 0).bB := by show 1 ≤ bB n p; unfold bB; omega
theorem tP_bF : 1 ≤ (tP n p 0).bF := by show 1 ≤ bF n p; unfold bF; omega

/-- **The program reads only earlier words.** -/
theorem oprog2_ok (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    LetsOK (oprog2 n p W E1 Uin) (widthX n p) := by
  have hdec : ∀ k, k < nDec n p → widthX n p + k < oT2 n p W E1 := fun k hk => by unfold oT2; omega
  unfold oprog2
  refine LetsOK_append (LetsOK_append (oprog_ok n p W E1 Uin) ?_) ?_
  · rw [oprog_length]
    refine FPar.letsOK_eq (TmC.TPar.Term_ok (tP n p W) ?_ ?_ ?_ (msrc0_vars n p W E1 Uin) ?_
      (tP_bB n p) (tP_bF n p)) (by unfold oT2; omega)
    · have := hdec 6 (by unfold nDec; omega); unfold dR; omega
    · have := hdec 3 (by unfold nDec; omega); unfold dT1; omega
    · have := hdec 4 (by unfold nDec; omega); unfold dT2; omega
    · show K₁ n p + K₂ n p + Kh n p + bF n p ≤ oT2 n p W E1
      unfold oT2 widthX Kx; omega
  · rw [List.length_append, oprog_length, TmC.TPar.Term_length]
    intro j hj
    simp only [List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [List.getElem_singleton, finE, VarsLt]
    have hO : outPos n p W E1 < oT2 n p W E1 := by unfold outPos oOf oT2 bStart nOut; omega
    have hV : dV n p < oT2 n p W E1 := by have := hdec 2 (by unfold nDec; omega); unfold dV; omega
    have hT : tPos n p W E1 < oT2 n p W E1 + (tP n p W).nTerm := by
      unfold tPos TmC.TPar.oT TmC.TPar.nTerm; omega
    simp only [oT2] at hO hV hT
    refine ⟨⟨by omega, by omega, by omega⟩, trivial, ⟨by omega, by omega, by omega⟩⟩

/-! ### The matrix of level `0` along the path -/

variable {n p}

/-- **The child words of the last block hold the matrix of level `0`**, of norm at most `17/16`. -/
theorem chain_bot {W E1 : ℕ} {G : ℕ → ℤ} {b : ℕ → ℕ} :
    ∀ c ≤ J n, 1 ≤ c → ∀ (bb : ℕ) (Uq : Matrix (Fin (dimL n c)) (Fin (dimL n c)) QC),
      ChainOK n p W E1 (gridOf n p b) G c bb Uq →
      RepV G (fun u => var (bAt n p W E1 c bb 0 + (trF n p W E1 0).oF + u)) (dimL n 0)
        (botM n p b c Uq) (eLev n p 0) ∧ ‖cm (botM n p b c Uq)‖ ≤ 17 / 16 := by
  intro c
  induction c with
  | zero => intro _ h; omega
  | succ c ih =>
    intro hc _ bb Uq hch
    obtain ⟨⟨U, e, S⟩, hch'⟩ := hch
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · subst h0
      have hcJ : 0 < J n := by omega
      set F := trF n p W E1 0 with hF
      refine ⟨fun a c' => ?_, S.normCh⟩
      have ha : (a : ℕ) < F.k := a.2
      have hc' : (c' : ℕ) < F.k := c'.2
      obtain ⟨h0, h1⟩ := S.inC a c'
      have hbS : F.bS = eLev n p 0 := (eLev_lt n p hcJ).symm
      have hbb : bAt n p W E1 1 bb 0 = bb := bAt_self n p W E1 0 bb
      have hpos : ∀ q, bAt n p W E1 1 bb 0 + F.oF + (2 * (a * dimL n 0 + c') + q) = F.fI a c' q + bb := by
        intro q; rw [hbb]; unfold FPar.fI; show _ = F.oF + (2 * (a * (dimL n 0 + 0) + c') + q) + bb; ring
      refine ⟨?_, ?_⟩
      · show ((G (bAt n p W E1 1 bb 0 + F.oF + (2 * (a * dimL n 0 + c') + 0)) : ℤ) : ℚ) = _
        rw [hpos 0, ← hbS]
        exact h0
      · show ((G (bAt n p W E1 1 bb 0 + F.oF + (2 * (a * dimL n 0 + c') + 1)) : ℤ) : ℚ) = _
        rw [hpos 1, ← hbS]
        exact h1
    · have := ih (by omega) hpos (bb + (trF n p W E1 c).o2) _ hch'
      rw [bAt_ne n p W E1 c bb (show 0 ≠ c by omega)]
      exact this

theorem bot_zero {G : ℕ → ℤ} {b : ℕ → ℕ} {vsrc : ℕ → WExp} :
    ∀ (c : ℕ), c = 0 → ∀ (Uq : Matrix (Fin (dimL n c)) (Fin (dimL n c)) QC),
      RepV G vsrc (dimL n c) Uq (eLev n p c) → ‖cm Uq‖ ≤ 17 / 16 →
      RepV G vsrc (dimL n 0) (botM n p b c Uq) (eLev n p 0) ∧ ‖cm (botM n p b c Uq)‖ ≤ 17 / 16 := by
  intro c hc; subst hc; intro Uq h1 h2; exact ⟨h1, h2⟩

variable (n p)

/-- The numerators of the supplied matrix at the top level are the constants `vtop`. -/
theorem top_rep (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (G : ℕ → ℤ) :
    RepV G (vtop n p Uin) (dimL n (J n)) (toTopQ n (inQC n p Uin)) (eLev n p (J n)) := by
  have hE : eLev n p (J n) = inExp n p := by unfold eLev; rw [ite_eq_left rfl]
  rw [hE]
  intro i j
  have hi : (i : ℕ) < dimL n (J n) := i.2
  have hj : (j : ℕ) < dimL n (J n) := j.2
  have hd := dimJ_pos n
  have key : ∀ q < 2, (((vtop n p Uin (2 * (i * dimL n (J n) + j) + q)).eval G : ℤ) : ℚ) =
      part q (toTopQ n (inQC n p Uin) i j) * 2 ^ inExp n p := by
    intro q hq
    have hlt : 2 * (i * dimL n (J n) + j) + q < 2 * (dimL n (J n) * dimL n (J n)) := by
      have := idx_lt hi hj; omega
    have e0 : (2 * (i * dimL n (J n) + j) + q) / 2 / dimL n (J n) = i := by
      rw [show (2 * (↑i * dimL n (J n) + ↑j) + q) / 2 = ↑i * dimL n (J n) + ↑j by omega,
        Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj, zero_add]
    have e1 : (2 * (i * dimL n (J n) + j) + q) / 2 % dimL n (J n) = j := by
      rw [show (2 * (↑i * dimL n (J n) + ↑j) + q) / 2 = ↑i * dimL n (J n) + ↑j by omega,
        Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have e2 : (2 * (i * dimL n (J n) + j) + q) % 2 = q := by omega
    simp only [vtop, eval]
    unfold topV
    rw [dite_eq_left hlt]
    have hi' : (⟨(2 * (i * dimL n (J n) + j) + q) / 2 / dimL n (J n),
        (dec2 hlt (dimJ_pos n)).1⟩ : Fin (dimL n (J n))) = i := Fin.ext e0
    have hj' : (⟨(2 * (i * dimL n (J n) + j) + q) / 2 % dimL n (J n),
        (dec2 hlt (dimJ_pos n)).2.1⟩ : Fin (dimL n (J n))) = j := Fin.ext e1
    rw [hi', hj', e2]
    have hden := DyC.denC_toQC (Uin (topEquiv n i) (topEquiv n j))
    have hp : (part q (toTopQ n (inQC n p Uin) i j)).den ∣ 2 ^ inExp n p := by
      unfold part; split_ifs
      · exact hden.1
      · exact hden.2
    exact numQ_eq hp
  exact ⟨key 0 (by norm_num), key 1 (by norm_num)⟩

/-- The supplied matrix at the top level is within `τ₀ 17^{-J}` of a unitary. -/
theorem top_norm (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    ‖cm (toTopQ n (inQC n p Uin)) - toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      τ₀ n p * (1 / 17) ^ J n := by
  have hnorm : ‖cm (inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      (1 / 2 : ℝ) ^ (799 * (n + p + 1)) :=
    entry_tol fun i j => by rw [Matrix.sub_apply]; exact hU i j
  have htop : cm (toTopQ n (inQC n p Uin)) - toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm (inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix (topEquiv n)
        (topEquiv n) := by
    ext i j; rfl
  rw [htop]
  exact ((norm_submatrix_le _ (topEquiv n).injective (topEquiv n).injective).trans
    hnorm).trans (ok n p).htol17

theorem top_norm' (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    ‖cm (toTopQ n (inQC n p Uin))‖ ≤ 17 / 16 := by
  have h1 := top_norm n p Uin U hU
  have hUt : toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈ unitaryGroup _ ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  have h2 := norm_le_one_of_mem_unitaryGroup hUt
  have h3 : τ₀ n p * (1 / 17 : ℝ) ^ J n ≤ 1 / 16 := by
    have : (1 / 17 : ℝ) ^ J n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := (ok n p).hτ₀
    have := (ok n p).hτ1
    nlinarith
  have := norm_sub_norm_le (cm (toTopQ n (inQC n p Uin)))
    (toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
  linarith

/-! ### Entries and masses of a matrix of norm at most `17/16` -/

theorem entry_norm_le {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : ‖X i j‖ ≤ ‖X‖ := by
  have h1 := sum_colEntry_normSq_le X j
  have h2 : ‖X i j‖ ^ 2 ≤ ∑ i', ‖X i' j‖ ^ 2 :=
    Finset.single_le_sum (f := fun i' => ‖X i' j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 (h2.trans h1)

theorem num_bd {d E : ℕ} {Uq : Matrix (Fin d) (Fin d) QC} (hn : ‖cm Uq‖ ≤ 17 / 16) (i j : Fin d)
    {x : ℤ} {q : ℕ} (hq : q < 2) (hx : ((x : ℤ) : ℚ) = part q (Uq i j) * 2 ^ E) :
    x.natAbs ≤ 2 ^ (E + 1) := by
  have _ := hq  -- not needed by this proof; kept in the statement
  have he := (entry_norm_le (cm Uq) i j).trans hn
  have hpart : |(part q (Uq i j) : ℝ)| ≤ 17 / 16 := by
    have hc : cm Uq i j = QC.toC (Uq i j) := rfl
    rw [hc] at he
    unfold part
    split_ifs
    · have := Complex.abs_re_le_norm (QC.toC (Uq i j))
      simp only [QC.toC_re] at this
      linarith
    · have := Complex.abs_im_le_norm (QC.toC (Uq i j))
      simp only [QC.toC_im] at this
      linarith
  have hxr : ((x : ℤ) : ℝ) = (part q (Uq i j) : ℝ) * 2 ^ E := by exact_mod_cast hx
  have h2 : |((x : ℤ) : ℝ)| ≤ 17 / 16 * 2 ^ E := by
    rw [hxr, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ E)]
    exact mul_le_mul_of_nonneg_right hpart (by positivity)
  have h3 : |((x : ℤ) : ℝ)| ≤ ((2 ^ (E + 1) : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ]
    nlinarith [(by positivity : (0 : ℝ) < 2 ^ E)]
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at h3
  exact_mod_cast h3

theorem col_mass_le {d : ℕ} {Uq : Matrix (Fin d) (Fin d) QC} (hn : ‖cm Uq‖ ≤ 17 / 16) (j : Fin d) :
    ∑ i, QC.normSq (Uq i j) / 4 ≤ 1 := by
  have h1 := sum_colEntry_normSq_le (cm Uq) j
  have h2 : ‖cm Uq‖ ^ 2 ≤ (17 / 16) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have e : ∀ i, ‖cm Uq i j‖ ^ 2 = ((QC.normSq (Uq i j) : ℚ) : ℝ) := fun i => by
    have hc : cm Uq i j = QC.toC (Uq i j) := rfl
    rw [hc, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [QC.toC_re, QC.toC_im, QC.normSq]
    push_cast; ring
  simp only [e] at h1
  have h3 : ((∑ i, QC.normSq (Uq i j) : ℚ) : ℝ) ≤ (((17 / 16) ^ 2 : ℚ) : ℝ) := by
    push_cast; linarith
  have h4 : (∑ i, QC.normSq (Uq i j) : ℚ) ≤ (17 / 16) ^ 2 := Rat.cast_le.1 h3
  rw [← Finset.sum_div]
  rw [div_le_one (by norm_num)]
  linarith

/-! ### The values along the address -/

/-- The word-size conditions of the terminal block. -/
def TermW (W : ℕ) : Prop :=
  Aw n p + qQ n p + 4 < W - 1 ∧
  2 * (eLev n p 0 + 1) + (prec n p + 3) * (bB n p + 1) + 8 < W - 1 ∧
  3 * GtC.Ks (qQ n p) (bF n p) + (GtC.pF (bF n p) + 3) * (bF n p + 1) + 8 < W - 1 ∧
  41 * (tP n p 0).V0 + dimL n 0 + K₁ n p + K₂ n p + Kh n p + bF n p + 10 < W - 1

/-- The values of `oprog2` below the terminal block are those of `oprog`. -/
theorem G2_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) {u : ℕ} (hu : u < oT2 n p W E1) :
    letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) u =
      letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) u := by
  unfold oprog2
  rw [letsEval_append, letsEval_append, letsEval_lt _ _ _ (by
      rw [List.length_append, oprog_length]; unfold oT2 at hu; omega),
    letsEval_lt _ _ _ (by rw [oprog_length]; unfold oT2 at hu; omega)]

/-- The matrix of level `0` of an address. -/
abbrev mat0 (b : ℕ → ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    Matrix (Fin (dimL n 0)) (Fin (dimL n 0)) QC :=
  botM n p b (J n) (toTopQ n (inQC n p Uin))

/-- **The sources of the terminal block hold the matrix of level `0`.** -/
theorem mat0_facts {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    RepV (letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)) (msrc0 n p W E1 Uin) (dimL n 0)
        (mat0 n p (bitsOf n p a) Uin) (eLev n p 0) ∧ ‖cm (mat0 n p (bitsOf n p a) Uin)‖ ≤ 17 / 16 := by
  obtain ⟨-, -, -, hch, -, -⟩ := oprog_setup n p hR hW Uin U hU a
  by_cases hJ : J n = 0
  · have hm : msrc0 n p W E1 Uin = vtop n p Uin := funext fun u => by simp [msrc0, hJ]
    rw [hm]
    exact bot_zero (J n) hJ _ (top_rep n p Uin _) (top_norm' n p Uin U hU)
  · obtain ⟨h1, h2⟩ := chain_bot (J n) le_rfl (by omega) (bStart n p) _ hch
    refine ⟨fun i c => ?_, h2⟩
    obtain ⟨e0, e1⟩ := h1 i c
    have hi : (i : ℕ) < dimL n 0 := i.2
    have hc : (c : ℕ) < dimL n 0 := c.2
    have hlt := idx_lt hi hc
    constructor
    · rw [show msrc0 n p W E1 Uin (2 * (i * dimL n 0 + c)) =
          var (bposF n p W E1 0 + (trF n p W E1 0).oF + 2 * (i * dimL n 0 + c)) by
        unfold msrc0; rw [ite_eq_right hJ, ite_eq_left (by omega)]]
      exact e0
    · rw [show msrc0 n p W E1 Uin (2 * (i * dimL n 0 + c) + 1) =
          var (bposF n p W E1 0 + (trF n p W E1 0).oF + (2 * (i * dimL n 0 + c) + 1)) by
        unfold msrc0; rw [ite_eq_right hJ, ite_eq_left (by omega)]]
      exact e1

/-- The numerators of the matrix of level `0`, as read by the terminal block. -/
def Xn0 (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (G : ℕ → ℤ)
    (q i c : ℕ) : ℤ :=
  (msrc0 n p W E1 Uin (2 * (i * dimL n 0 + c) + q)).eval G

theorem cTW_eq : Enum.card (TW (dimL n 0) (K₁ n p) (K₂ n p) (Q n p)) =
    dimL n 0 * 2 * 2 * (2 ^ K₁ n p * (2 ^ K₂ n p * 2 ^ K₁ n p) * Q n p) := rfl

theorem cR0_eq : cR n p 0 = (dimL n 0 + L n p) * Enum.card (TW (dimL n 0) (K₁ n p) (K₂ n p) (Q n p)) :=
  rfl

theorem cTW_pos : 0 < Enum.card (TW (dimL n 0) (K₁ n p) (K₂ n p) (Q n p)) := by
  rw [cTW_eq]
  have := dimR_pos (s n) (ok n p).hd0 0
  have : 0 < Q n p := by unfold Q; positivity
  positivity

theorem cTW_le : Enum.card (TW (dimL n 0) (K₁ n p) (K₂ n p) (Q n p)) ≤ cR n p 0 := by
  rw [cR0_eq]
  have : 1 ≤ dimL n 0 := dimR_pos (s n) (ok n p).hd0 0
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem d_le_cTW : dimL n 0 ≤ Enum.card (TW (dimL n 0) (K₁ n p) (K₂ n p) (Q n p)) := by
  rw [cTW_eq]
  have : 0 < Q n p := by unfold Q; positivity
  have h1 : 1 ≤ 2 * 2 * (2 ^ K₁ n p * (2 ^ K₂ n p * 2 ^ K₁ n p) * Q n p) :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  calc dimL n 0 = dimL n 0 * 1 := by ring
    _ ≤ dimL n 0 * (2 * 2 * (2 ^ K₁ n p * (2 ^ K₂ n p * 2 ^ K₁ n p) * Q n p)) :=
        Nat.mul_le_mul_left _ h1
    _ = _ := by ring

/-- The mass of the selected column is at most `1`. -/
theorem msG_sum_le (W : ℕ) {Xn Yn : ℕ → ℕ → ℤ} {r : ℕ}
    {Uq : Matrix (Fin (dimL n 0)) (Fin (dimL n 0)) QC} (hn : ‖cm Uq‖ ≤ 17 / 16)
    (hrep : ∀ i c : Fin (dimL n 0), ((Xn i c : ℤ) : ℚ) = (Uq i c).re * 2 ^ eLev n p 0 ∧
      ((Yn i c : ℤ) : ℚ) = (Uq i c).im * 2 ^ eLev n p 0) :
    ∑ i, (tP n p W).msG Xn Yn r i ≤ 1 := by
  by_cases hc : (tP n p W).cOf r < dimL n 0
  · have e : ∀ i : Fin (tP n p W).d, (tP n p W).msG Xn Yn r i =
        QC.normSq (Uq i ⟨(tP n p W).cOf r, hc⟩) / 4 := fun i => by
      have hc' : (tP n p W).cOf r < (tP n p W).d := hc
      unfold TmC.TPar.msG TmC.TPar.xsel
      rw [ite_eq_left hc', ite_eq_left hc']
      obtain ⟨h1, h2⟩ := hrep i ⟨(tP n p W).cOf r, hc⟩
      simp only at h1 h2
      rw [h1, h2]
      unfold QC.normSq
      have h4 : (4 : ℚ) ^ ((tP n p W).E + 1) = (2 ^ eLev n p 0) ^ 2 * 4 := by
        show (4 : ℚ) ^ (eLev n p 0 + 1) = _
        rw [pow_succ, ← pow_mul, mul_comm (eLev n p 0) 2, pow_mul]; norm_num
      rw [h4]
      field_simp
    simp only [e]
    exact col_mass_le hn _
  · have e : ∀ i : Fin (tP n p W).d, (tP n p W).msG Xn Yn r i = 0 := fun i => by
      have hc' : ¬ (tP n p W).cOf r < (tP n p W).d := hc
      unfold TmC.TPar.msG TmC.TPar.xsel
      rw [ite_eq_right hc', ite_eq_right hc']; simp
    simp only [e, Finset.sum_const_zero]
    norm_num

theorem FF_le (W : ℕ) {Xn Yn : ℕ → ℕ → ℤ} {r : ℕ} (h : ∑ i, (tP n p W).msG Xn Yn r i ≤ 1) :
    (tP n p W).FF Xn Yn r (tP n p W).d ≤ 2 ^ (tP n p W).qQ := by
  unfold TmC.TPar.FF TermS.cumF
  rw [TermS.cumM_d]
  have h0 : (0 : ℚ) ≤ ((2 ^ (tP n p W).qQ : ℕ) : ℚ) := by positivity
  calc ⌊((2 ^ (tP n p W).qQ : ℕ) : ℚ) * ∑ i, (tP n p W).msG Xn Yn r i⌋₊
      ≤ ⌊((2 ^ (tP n p W).qQ : ℕ) : ℚ)⌋₊ := by
        apply Nat.floor_le_floor
        calc ((2 ^ (tP n p W).qQ : ℕ) : ℚ) * ∑ i, (tP n p W).msG Xn Yn r i
            ≤ ((2 ^ (tP n p W).qQ : ℕ) : ℚ) * 1 := mul_le_mul_of_nonneg_left h h0
          _ = _ := mul_one _
    _ = 2 ^ (tP n p W).qQ := Nat.floor_natCast _

/-- **The inputs of the terminal block along an address.** -/
theorem tIn {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    let G := letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p)
    (tP n p W).TIn (dR n p) (dT1 n p) (dT2 n p) (msrc0 n p W E1 Uin) (oT2 n p W E1) G
      (vN n p (bitsOf n p a) % cRTop n p) (Xn0 n p W E1 Uin G 0) (Xn0 n p W E1 Uin G 1) := by
  intro G
  have hag : ∀ u < oT2 n p W E1, G u = letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) u :=
    fun u hu => G2_eq n p W E1 Uin a hu
  obtain ⟨hin, hvN, D, -, -, -⟩ := oprog_setup n p hR hW Uin U hU a
  obtain ⟨hrep, hnorm⟩ := mat0_facts n p hR hW Uin U hU a
  have hfix : IsFix (oprog2 n p W E1 Uin) G (widthX n p) := isFix_letsEval (oprog2_ok n p W E1 Uin) _
  have hdec : ∀ k, k < nDec n p → widthX n p + k < oT2 n p W E1 := fun k hk => by unfold oT2; omega
  have hmeq : ∀ u, (msrc0 n p W E1 Uin u).eval G =
      (msrc0 n p W E1 Uin u).eval (letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)) := fun u =>
    eval_congr (msrc0_vars n p W E1 Uin u) hag
  have hrep' : ∀ i c : Fin (dimL n 0), ((Xn0 n p W E1 Uin G 0 i c : ℤ) : ℚ) =
      (mat0 n p (bitsOf n p a) Uin i c).re * 2 ^ eLev n p 0 ∧
      ((Xn0 n p W E1 Uin G 1 i c : ℤ) : ℚ) = (mat0 n p (bitsOf n p a) Uin i c).im * 2 ^ eLev n p 0 :=
    fun i c => by
      unfold Xn0
      rw [hmeq, hmeq, Nat.add_zero]
      exact hrep i c
  have hd0 := dimR_pos (s n) (ok n p).hd0 0
  have hb : ∀ q < 2, ∀ i c, i < dimL n 0 → c < dimL n 0 →
      (Xn0 n p W E1 Uin G q i c).natAbs ≤ 2 ^ (eLev n p 0 + 1) := fun q hq i c hi hc => by
    rcases (show q = 0 ∨ q = 1 by omega) with h | h
    · subst h
      exact num_bd hnorm ⟨i, hi⟩ ⟨c, hc⟩ (q := 0) (by norm_num) (hrep' ⟨i, hi⟩ ⟨c, hc⟩).1
    · subst h
      exact num_bd hnorm ⟨i, hi⟩ ⟨c, hc⟩ (q := 1) (by norm_num) (hrep' ⟨i, hi⟩ ⟨c, hc⟩).2
  obtain ⟨hW1, hW2, hW3, hW4⟩ := hWT
  have hτ := vN_lt n p D.bit
  refine ⟨?_, ?_, D.rlt, cR_pos n p 0, cR_le_Aw n p (Nat.zero_le _), cTW_pos n p,
    (cTW_le n p).trans (cR_le_Aw n p (Nat.zero_le _)),
    (d_le_cTW n p).trans ((cTW_le n p).trans (cR_le_Aw n p (Nat.zero_le _))), hd0,
    fun i c hi hc => rfl, fun i c hi hc => rfl, hb 0 (by norm_num), hb 1 (by norm_num),
    FF_le n p W (msG_sum_le n p W hnorm hrep'), hW1, by show 7 ≤ prec n p; unfold prec; omega,
    by show 1 ≤ bB n p; unfold bB; omega, hW2, by show 1 ≤ bF n p; unfold bF; omega, hW3, ?_, ?_,
    ?_, ?_, msrc0_size n p W E1 Uin, hW4⟩
  · have := hfix.left.right
    rw [oprog_length] at this
    exact IsFix.congr_t this (by unfold oT2; omega)
  · rw [hag _ (by have := hdec 6 (by unfold nDec; omega); unfold dR; omega)]
    exact D.reg
  · rw [hag _ (by have := hdec 3 (by unfold nDec; omega); unfold dT1; omega), D.tag1]
    have : vN n p (bitsOf n p a) / (2 ^ n * cRTop n p) / 8 ≤ 2 ^ Aw n p :=
      (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  · rw [hag _ (by have := hdec 4 (by unfold nDec; omega); unfold dT2; omega), D.tag2]
    have : vN n p (bitsOf n p a) / (2 ^ n * cRTop n p) % 8 ≤ 2 ^ Aw n p :=
      (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  · intro m hm
    have hm' : m < widthX n p := by
      have : m < K₁ n p + (K₂ n p + Kx n p) := by
        show m < K₁ n p + (K₂ n p + (Kh n p + bF n p)); simp only [tP] at hm; omega
      unfold widthX; omega
    rw [hag _ (by unfold oT2; omega), hin m hm']
    simp only [inOf, dite_eq_left hm']
    have := ZMod.val_lt (a ⟨m, hm'⟩)
    omega
  · intro j hj
    have hd : 0 < dimL n 0 := hd0
    set i := j / 2 / dimL n 0
    set c := j / 2 % dimL n 0
    have hi : i < dimL n 0 := by
      show j / 2 / dimL n 0 < dimL n 0
      rw [Nat.div_lt_iff_lt_mul hd]; simp only [tP] at hj; omega
    have hc : c < dimL n 0 := Nat.mod_lt _ hd
    have hj' : j = 2 * (i * dimL n 0 + c) + j % 2 := by
      have := Nat.div_add_mod (j / 2) (dimL n 0)
      have := Nat.div_add_mod j 2
      show j = 2 * (j / 2 / dimL n 0 * dimL n 0 + j / 2 % dimL n 0) + j % 2
      rw [Nat.mul_comm (j / 2 / dimL n 0)]; omega
    have hval : ((msrc0 n p W E1 Uin j).eval G).natAbs ≤ 2 ^ (eLev n p 0 + 1) := by
      have := hb (j % 2) (Nat.mod_lt _ (by norm_num)) i c hi hc
      unfold Xn0 at this
      rwa [← hj'] at this
    unfold msrc0 at hval ⊢
    split_ifs at hval ⊢ with h0 h1
    · unfold vtop at hval ⊢; exact hval
    · exact hval
    · exact hval


/-! ### The terminal word of a tag of level `0` -/

variable {n p}

/-- The number of scratch values: `2^{2K₁ + K₂ + q}`. -/
theorem cScr_eq : Enum.card (Scr (K₁ n p) (K₂ n p) (Q n p)) = 2 ^ (2 * K₁ n p + K₂ n p + qQ n p) := by
  show 2 ^ K₁ n p * (2 ^ K₂ n p * 2 ^ K₁ n p) * 2 ^ qQ n p = _
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  ring

/-- **The fields of the terminal register** are those decoded by the terminal block. -/
theorem treg_dec (W : ℕ) (b : ℕ → ℕ) :
    ((Enum.equiv (Enum.equiv.symm ⟨vT n p b, vT_lt n p b⟩ :
        TReg (dimL n 0) (L n p) (K₁ n p) (K₂ n p) (Q n p)).1 : Fin _) : ℕ) =
        (tP n p W).cOf (vN n p b % cRTop n p) ∧
      ((Enum.equiv.symm ⟨vT n p b, vT_lt n p b⟩ :
        TReg (dimL n 0) (L n p) (K₁ n p) (K₂ n p) (Q n p)).2.2.2 : ℕ) =
        (tP n p W).tOf (vN n p b % cRTop n p) ∧
      bitsNat (Enum.equiv.symm ⟨vT n p b, vT_lt n p b⟩ :
        TReg (dimL n 0) (L n p) (K₁ n p) (K₂ n p) (Q n p)).2.2.1.1 =
        (tP n p W).lbOf (vN n p b % cRTop n p) := by
  have hv : vT n p b < Enum.card (TReg (dimL n 0) (L n p) (K₁ n p) (K₂ n p) (Q n p)) := vT_lt n p b
  obtain ⟨e1, e2, e3⟩ := TermS.dec_treg hv
  refine ⟨e1, e2.trans ?_, e3.trans ?_⟩
  · rw [cScr_eq]
    rfl
  · rw [cScr_eq, Nat.div_div_eq_div_mul]
    show _ = vT n p b % 2 ^ (2 * K₁ n p + K₂ n p + qQ n p) / 2 ^ (qQ n p + K₂ n p + K₁ n p)
    congr 1
    show 2 ^ qQ n p * (2 ^ K₂ n p * 2 ^ K₁ n p) = _
    rw [← pow_add, ← pow_add, Nat.add_assoc]

/-- **The masses of the column records** are those read by the terminal block. -/
theorem colMs_eq (W : ℕ) {Xn Yn : ℕ → ℕ → ℤ} {r : ℕ}
    {Uq : Matrix (Fin (dimL n 0)) (Fin (dimL n 0)) QC}
    (hrep : ∀ i c : Fin (dimL n 0), ((Xn i c : ℤ) : ℚ) = (Uq i c).re * 2 ^ eLev n p 0 ∧
      ((Yn i c : ℤ) : ℚ) = (Uq i c).im * 2 ^ eLev n p 0)
    (c : Fin (dimL n 0) ⊕ Fin (L n p)) (hc : ((Enum.equiv c : Fin _) : ℕ) = (tP n p W).cOf r) :
    TermS.colMs Uq c = (tP n p W).msG Xn Yn r := by
  rcases c with j | l
  · have hj : (tP n p W).cOf r = j := hc.symm
    have hcl : (tP n p W).cOf r < (tP n p W).d := by rw [hj]; exact j.2
    funext i
    show QC.normSq (Uq i j) / 4 = _
    unfold TmC.TPar.msG TmC.TPar.xsel
    rw [ite_eq_left hcl, ite_eq_left hcl, hj]
    obtain ⟨h1, h2⟩ := hrep i j
    rw [h1, h2]
    unfold QC.normSq
    have h4 : (4 : ℚ) ^ ((tP n p W).E + 1) = (2 ^ eLev n p 0) ^ 2 * 4 := by
      show (4 : ℚ) ^ (eLev n p 0 + 1) = _
      rw [pow_succ, ← pow_mul, mul_comm (eLev n p 0) 2, pow_mul]; norm_num
    rw [h4]
    field_simp
  · have hcl : ¬ (tP n p W).cOf r < (tP n p W).d := by
      have e : ((Enum.equiv (Sum.inr l : Fin (dimL n 0) ⊕ Fin (L n p)) : Fin _) : ℕ) =
          dimL n 0 + l := rfl
      show ¬ (tP n p W).cOf r < dimL n 0
      omega
    funext i
    show (0 : ℚ) = _
    unfold TmC.TPar.msG TmC.TPar.xsel
    rw [ite_eq_right hcl, ite_eq_right hcl]; simp

/-- **The phase residues of the column records** are those read by the terminal block. -/
theorem colPh_eq (W : ℕ) {Xn Yn : ℕ → ℕ → ℤ} {r : ℕ}
    {Uq : Matrix (Fin (dimL n 0)) (Fin (dimL n 0)) QC}
    (hrep : ∀ i c : Fin (dimL n 0), ((Xn i c : ℤ) : ℚ) = (Uq i c).re * 2 ^ eLev n p 0 ∧
      ((Yn i c : ℤ) : ℚ) = (Uq i c).im * 2 ^ eLev n p 0)
    (c : Fin (dimL n 0) ⊕ Fin (L n p)) (hc : ((Enum.equiv c : Fin _) : ℕ) = (tP n p W).cOf r) :
    TermS.colPh (prec n p) (bB n p) Uq c = (tP n p W).phG Xn Yn r := by
  rcases c with j | l
  · have hj : (tP n p W).cOf r = j := hc.symm
    have hcl : (tP n p W).cOf r < (tP n p W).d := by rw [hj]; exact j.2
    funext i
    show angleIdx (prec n p) (bB n p) (Uq i j) = _
    unfold TmC.TPar.phG TmC.TPar.xsel
    rw [ite_eq_left hcl, ite_eq_left hcl, ite_eq_left hcl, hj]
    obtain ⟨h1, h2⟩ := hrep i j
    have hE : (0 : ℚ) < 2 ^ eLev n p 0 := by positivity
    have e : Uq i j = ⟨((Xn i j : ℤ) : ℚ) / 2 ^ (tP n p W).E, ((Yn i j : ℤ) : ℚ) / 2 ^ (tP n p W).E⟩ := by
      ext
      · show (Uq i j).re = ((Xn i j : ℤ) : ℚ) / 2 ^ eLev n p 0
        rw [h1]; field_simp
      · show (Uq i j).im = ((Yn i j : ℤ) : ℚ) / 2 ^ eLev n p 0
        rw [h2]; field_simp
    rw [e]
    rfl
  · have hcl : ¬ (tP n p W).cOf r < (tP n p W).d := by
      have e : ((Enum.equiv (Sum.inr l : Fin (dimL n 0) ⊕ Fin (L n p)) : Fin _) : ℕ) =
          dimL n 0 + l := rfl
      show ¬ (tP n p W).cOf r < dimL n 0
      omega
    funext i
    show (0 : ℕ) = _
    unfold TmC.TPar.phG
    rw [ite_eq_right hcl]

/-- `∑_m natBits_m(v) y_m = Σ_m bit_m(v) G(p + m)` when `G(p + m) = y_m`. -/
theorem sum_natBits (K v pp : ℕ) (G : ℕ → ℤ) (f : Fin K → ZMod 2)
    (hf : ∀ m : Fin K, G (pp + m) = ((f m).val : ℤ)) :
    ∑ m : Fin K, ((natBits K v m).val : ℤ) * (f m).val = TmC.TPar.bsum G v pp K := by
  unfold TmC.TPar.bsum
  rw [← Fin.sum_univ_eq_sum_range (fun m => ((v / 2 ^ m % 2 : ℕ) : ℤ) * G (pp + m)) K]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [natBits_apply, bits_mod _ _ _ m.2, hf m]

theorem bsum_zero (G : ℕ → ℤ) (pp K : ℕ) : TmC.TPar.bsum G 0 pp K = 0 := by
  unfold TmC.TPar.bsum; simp

/-- **The parity of a complete record word** with a mask. -/
theorem dot_four {K₁ K₂ K₃ K₄ : ℕ} (v₁ v₂ v₃ v₄ : ℕ) (y : Fin (K₁ + (K₂ + (K₃ + K₄))) → ZMod 2)
    (G : ℕ → ℤ) (hG : ∀ (m : ℕ) (hm : m < K₁ + (K₂ + (K₃ + K₄))), G m = ((y ⟨m, hm⟩).val : ℤ)) :
    ((dot (Fin.append (natBits K₁ v₁) (Fin.append (natBits K₂ v₂)
        (Fin.append (natBits K₃ v₃) (natBits K₄ v₄)))) y).val : ℤ) =
      (TmC.TPar.bsum G v₁ 0 K₁ + TmC.TPar.bsum G v₂ K₁ K₂ + TmC.TPar.bsum G v₃ (K₁ + K₂) K₃ +
        TmC.TPar.bsum G v₄ (K₁ + K₂ + K₃) K₄) % 2 := by
  unfold dot
  rw [val_sum_mul_zmod2]
  congr 1
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [sum_natBits K₁ v₁ 0 G _ (fun m => by
      rw [zero_add, hG m (by omega)]; rfl),
    sum_natBits K₂ v₂ K₁ G _ (fun m => by rw [hG _ (by omega)]; rfl),
    sum_natBits K₃ v₃ (K₁ + K₂) G _ (fun m => by rw [hG _ (by omega)]; congr 3; ext; simp; omega),
    sum_natBits K₄ v₄ (K₁ + K₂ + K₃) G _ (fun m => by rw [hG _ (by omega)]; congr 3; ext; simp; omega)]
  ring


/-- **The complete word of a tag of level `0`**: the complete word of the terminal records of the
matrix of level `0` along the path. -/
theorem wordX_term (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (b : ℕ → ℕ)
    {t : Fin (J n + 1) × Fin 8} (ht : (t.1 : ℕ) = 0) :
    WTopX n p (qEval n p (inQC n p Uin)) t (vN n p b % cRTop n p) =
      gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p)
        (termWordR (L := L n p) (K₁ := K₁ n p) (K₂ := K₂ n p) (Q := Q n p) (B n p)
          (termRecsQ (L := L n p) (Q n p) (prec n p) (bB n p) (mat0 n p b Uin))
          ((0 : Fin (J n + 1)), (0 : Fin 8)) ((0 : Fin (J n + 1)), (1 : Fin 8)) t
          (Enum.equiv.symm ⟨vT n p b, vT_lt n p b⟩)) := by
  unfold WTopX WTop qEval
  rw [← pathC_val]
  have h := pathC_term n p b ht (J n) le_rfl (toTopQ n (inQC n p Uin))
  rw [show cR n p (J n) = cRTop n p from rfl, Nat.mod_mod] at h
  rw [h]

/-- The label decoded from the label word is the label of the second word's index. -/
theorem decT_lab (W : ℕ) {r : ℕ} (w : Fin (K₁ n p) → ZMod 2) (hw : bitsNat w = (tP n p W).lbOf r) :
    decT (d := dimL n 0) w = (tP n p W).lab ((tP n p W).k2 r) := by
  rw [TermS.decT_eq]
  by_cases h : (tP n p W).lbOf r < 2 * (tP n p W).d ∧ (tP n p W).lbOf r % 2 = 0
  · have h1 : (tP n p W).lbOf r < 2 * dimL n 0 := h.1
    have h' : bitsNat w < 2 * dimL n 0 ∧ bitsNat w % 2 = 0 := by rw [hw]; exact ⟨h1, h.2⟩
    have h2 : (tP n p W).lbOf r / 2 < (tP n p W).d := by
      show (tP n p W).lbOf r / 2 < dimL n 0; omega
    have hk : (tP n p W).k2 r = (tP n p W).lbOf r / 2 := by unfold TmC.TPar.k2; rw [ite_eq_left h]
    rw [hk, (tP n p W).lab_lt h2, dite_eq_left h']
    congr 1
    exact Fin.ext (by simp only; rw [hw])
  · have h' : ¬ (bitsNat w < 2 * dimL n 0 ∧ bitsNat w % 2 = 0) := by rw [hw]; exact h
    have hk : (tP n p W).k2 r = (tP n p W).d := by unfold TmC.TPar.k2; rw [ite_eq_right h]
    rw [hk, (tP n p W).lab_d, dite_eq_right h']
    rfl

/-- **The first terminal word**, complete, at the terminal register of the address. -/
theorem word00 (W : ℕ) (b : ℕ → ℕ) (Uq : Matrix (Fin (dimL n 0)) (Fin (dimL n 0)) QC)
    {Xn Yn : ℕ → ℕ → ℤ}
    (hrep : ∀ i c : Fin (dimL n 0), ((Xn i c : ℤ) : ℚ) = (Uq i c).re * 2 ^ eLev n p 0 ∧
      ((Yn i c : ℤ) : ℚ) = (Uq i c).im * 2 ^ eLev n p 0)
    (hS : (tP n p W).FF Xn Yn (vN n p b % cRTop n p) (tP n p W).d ≤ 2 ^ (tP n p W).qQ)
    {ms : Fin (dimL n 0) → ℚ} {ph : Fin (dimL n 0) → ℕ} {x : Fin (dimL n 0) ⊕ Unit}
    (hms : ms = (tP n p W).msG Xn Yn (vN n p b % cRTop n p))
    (hph : ph = (tP n p W).phG Xn Yn (vN n p b % cRTop n p))
    (hx : x = (tP n p W).lab ((tP n p W).k1 Xn Yn (vN n p b % cRTop n p))) :
    gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p)
        (termWordR (L := L n p) (K₁ := K₁ n p) (K₂ := K₂ n p) (Q := Q n p) (B n p)
          (termRecsQ (L := L n p) (Q n p) (prec n p) (bB n p) Uq)
          ((0 : Fin (J n + 1)), (0 : Fin 8)) ((0 : Fin (J n + 1)), (1 : Fin 8))
          ((0 : Fin (J n + 1)), (0 : Fin 8))
          (Enum.equiv.symm ⟨vT n p b, vT_lt n p b⟩)) =
      Fin.append (natBits (K₁ n p) (TermS.codeOf x))
        (Fin.append (natBits (K₂ n p) (TermS.recIdx (Q n p) (B n p) (TermS.leftOf (Q n p) ms x)
            (TermS.lenOf (Q n p) ms x) (TermS.phOf ph x)))
          (Fin.append (natBits (Kh n p) (flagH (TermS.lenOf (Q n p) ms x)))
            (natBits (bF n p) (flagRes (bF n p) (TermS.lenOf (Q n p) ms x))))) := by
  subst hms hph hx
  obtain ⟨e1, e2, -⟩ := treg_dec (n := n) (p := p) W b
  unfold termWordR
  rw [ite_eq_left rfl, TermS.termRecsQ_col, colMs_eq W hrep _ e1, colPh_eq W hrep _ e1]
  have hm : ∀ i : Fin (dimL n 0), 0 ≤ (tP n p W).msG Xn Yn (vN n p b % cRTop n p) i := fun i => by
    unfold TmC.TPar.msG; positivity
  have hph' : ∀ i : Fin (dimL n 0), (tP n p W).phG Xn Yn (vN n p b % cRTop n p) i < B n p :=
    fun i => by
      have := TermS.colPh_lt (L := L n p) (prec n p) (bB n p) Uq
        (Enum.equiv.symm ⟨vT n p b, vT_lt n p b⟩ :
          TReg (dimL n 0) (L n p) (K₁ n p) (K₂ n p) (Q n p)).1 i
      rw [colPh_eq W hrep _ e1] at this
      exact this
  have hS' : TermS.cumF (Q n p) ((tP n p W).msG Xn Yn (vN n p b % cRTop n p)) (dimL n 0) ≤ Q n p :=
    hS
  obtain ⟨hk, hk1, hk2⟩ := (tP n p W).k1_spec Xn Yn (vN n p b % cRTop n p)
    (Nat.mod_lt _ (by positivity))
  have hl := (tP n p W).leftOf_lab Xn Yn (vN n p b % cRTop n p) hk
  have hn := (tP n p W).lenOf_lab Xn Yn (vN n p b % cRTop n p) hk
  have hpx : ∀ z : Fin (dimL n 0) ⊕ Unit,
      TermS.phOf ((tP n p W).phG Xn Yn (vN n p b % cRTop n p)) z < B n p := fun z => by
    rcases z with i | u
    · exact hph' i
    · exact NeZero.pos _
  have hx1 : TermS.leftOf (Q n p) ((tP n p W).msG Xn Yn (vN n p b % cRTop n p))
      ((tP n p W).lab ((tP n p W).k1 Xn Yn (vN n p b % cRTop n p))) ≤
      ((Enum.equiv.symm ⟨vT n p b, vT_lt n p b⟩ :
        TReg (dimL n 0) (L n p) (K₁ n p) (K₂ n p) (Q n p)).2.2.2 : ℕ) :=
    le_of_le_of_eq (hl.trans_le hk1) e2.symm
  have hx2 : ((Enum.equiv.symm ⟨vT n p b, vT_lt n p b⟩ :
        TReg (dimL n 0) (L n p) (K₁ n p) (K₂ n p) (Q n p)).2.2.2 : ℕ) <
      TermS.leftOf (Q n p) ((tP n p W).msG Xn Yn (vN n p b % cRTop n p))
        ((tP n p W).lab ((tP n p W).k1 Xn Yn (vN n p b % cRTop n p))) +
      TermS.lenOf (Q n p) ((tP n p W).msG Xn Yn (vN n p b % cRTop n p))
        ((tP n p W).lab ((tP n p W).k1 Xn Yn (vN n p b % cRTop n p))) := by
    have h1 : TermS.leftOf (2 ^ (tP n p W).qQ) ((tP n p W).msG Xn Yn (vN n p b % cRTop n p))
        ((tP n p W).lab ((tP n p W).k1 Xn Yn (vN n p b % cRTop n p))) +
        TermS.lenOf (2 ^ (tP n p W).qQ) ((tP n p W).msG Xn Yn (vN n p b % cRTop n p))
        ((tP n p W).lab ((tP n p W).k1 Xn Yn (vN n p b % cRTop n p))) =
        (tP n p W).FN Xn Yn (vN n p b % cRTop n p) ((tP n p W).k1 Xn Yn (vN n p b % cRTop n p)) := by
      rw [hl, hn]; omega
    exact (lt_of_eq_of_lt e2 hk2).trans_eq h1.symm
  rw [TermS.wordR₁_term (d := dimL n 0) (K₁ := K₁ n p) (K₂ := K₂ n p) (Q := Q n p) (B := B n p)
      hm hph' hS' _ _ hx1 hx2]
  exact TermS.gWord_rec _ (TermS.leftOf_le _ hm hS' _) (TermS.lenOf_le _ hm hS' _) (hpx _) (ok n p).hrec

/-- **The second terminal word**, complete, at the terminal register of the address. -/
theorem word01 (W : ℕ) (b : ℕ → ℕ) (Uq : Matrix (Fin (dimL n 0)) (Fin (dimL n 0)) QC)
    {Xn Yn : ℕ → ℕ → ℤ}
    (hrep : ∀ i c : Fin (dimL n 0), ((Xn i c : ℤ) : ℚ) = (Uq i c).re * 2 ^ eLev n p 0 ∧
      ((Yn i c : ℤ) : ℚ) = (Uq i c).im * 2 ^ eLev n p 0)
    (hS : (tP n p W).FF Xn Yn (vN n p b % cRTop n p) (tP n p W).d ≤ 2 ^ (tP n p W).qQ)
    {ms : Fin (dimL n 0) → ℚ} {ph : Fin (dimL n 0) → ℕ} {x : Fin (dimL n 0) ⊕ Unit}
    (hms : ms = (tP n p W).msG Xn Yn (vN n p b % cRTop n p))
    (hph : ph = (tP n p W).phG Xn Yn (vN n p b % cRTop n p))
    (hx : x = (tP n p W).lab ((tP n p W).k2 (vN n p b % cRTop n p))) :
    gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p)
        (termWordR (L := L n p) (K₁ := K₁ n p) (K₂ := K₂ n p) (Q := Q n p) (B n p)
          (termRecsQ (L := L n p) (Q n p) (prec n p) (bB n p) Uq)
          ((0 : Fin (J n + 1)), (0 : Fin 8)) ((0 : Fin (J n + 1)), (1 : Fin 8))
          ((0 : Fin (J n + 1)), (1 : Fin 8))
          (Enum.equiv.symm ⟨vT n p b, vT_lt n p b⟩)) =
      Fin.append (natBits (K₁ n p) 0)
        (Fin.append (natBits (K₂ n p) (TermS.recIdx (Q n p) (B n p) (TermS.leftOf (Q n p) ms x)
            (TermS.lenOf (Q n p) ms x) (TermS.phOf ph x)))
          (Fin.append (natBits (Kh n p) (flagH (TermS.lenOf (Q n p) ms x)))
            (natBits (bF n p) (flagRes (bF n p) (TermS.lenOf (Q n p) ms x))))) := by
  subst hms hph hx
  obtain ⟨e1, -, e3⟩ := treg_dec (n := n) (p := p) W b
  unfold termWordR
  rw [ite_eq_right (by simp), ite_eq_left rfl, TermS.termRecsQ_col, colMs_eq W hrep _ e1, colPh_eq W hrep _ e1]
  have hm : ∀ i : Fin (dimL n 0), 0 ≤ (tP n p W).msG Xn Yn (vN n p b % cRTop n p) i := fun i => by
    unfold TmC.TPar.msG; positivity
  have hph' : ∀ i : Fin (dimL n 0), (tP n p W).phG Xn Yn (vN n p b % cRTop n p) i < B n p :=
    fun i => by
      have := TermS.colPh_lt (L := L n p) (prec n p) (bB n p) Uq
        (Enum.equiv.symm ⟨vT n p b, vT_lt n p b⟩ :
          TReg (dimL n 0) (L n p) (K₁ n p) (K₂ n p) (Q n p)).1 i
      rw [colPh_eq W hrep _ e1] at this
      exact this
  have hS' : TermS.cumF (Q n p) ((tP n p W).msG Xn Yn (vN n p b % cRTop n p)) (dimL n 0) ≤ Q n p :=
    hS
  have hpx : ∀ z : Fin (dimL n 0) ⊕ Unit,
      TermS.phOf ((tP n p W).phG Xn Yn (vN n p b % cRTop n p)) z < B n p := fun z => by
    rcases z with i | u
    · exact hph' i
    · exact NeZero.pos _
  rw [TermS.wordR₂_term (d := dimL n 0) (K₁ := K₁ n p) (K₂ := K₂ n p) (Q := Q n p) (B := B n p)
      hm hph' hS', decT_lab W _ e3, natBits_zero_word (K₁ n p)]
  exact TermS.gWord_rec _ (TermS.leftOf_le _ hm hS' _) (TermS.lenOf_le _ hm hS' _) (hpx _) (ok n p).hrec

/-- **The other tags of level `0` have the zero word.** -/
theorem word0_other (b : ℕ → ℕ) (Uq : Matrix (Fin (dimL n 0)) (Fin (dimL n 0)) QC)
    {t : Fin (J n + 1) × Fin 8} (h0 : t ≠ ((0 : Fin (J n + 1)), (0 : Fin 8)))
    (h1 : t ≠ ((0 : Fin (J n + 1)), (1 : Fin 8))) :
    gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p)
        (termWordR (L := L n p) (K₁ := K₁ n p) (K₂ := K₂ n p) (Q := Q n p) (B n p)
          (termRecsQ (L := L n p) (Q n p) (prec n p) (bB n p) Uq)
          ((0 : Fin (J n + 1)), (0 : Fin 8)) ((0 : Fin (J n + 1)), (1 : Fin 8)) t
          (Enum.equiv.symm ⟨vT n p b, vT_lt n p b⟩)) = 0 := by
  unfold termWordR
  rw [ite_eq_right h0, ite_eq_right h1]
  simp [gWord]

/-- **The numerators read by the terminal block** are those of the matrix of level `0`. -/
theorem rep0 {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    ∀ i c : Fin (dimL n 0),
      ((Xn0 n p W E1 Uin (letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p)) 0 i c : ℤ) : ℚ) =
        (mat0 n p (bitsOf n p a) Uin i c).re * 2 ^ eLev n p 0 ∧
      ((Xn0 n p W E1 Uin (letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p)) 1 i c : ℤ) : ℚ) =
        (mat0 n p (bitsOf n p a) Uin i c).im * 2 ^ eLev n p 0 := by
  have hag : ∀ u < oT2 n p W E1, letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) u =
      letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) u := fun u hu => G2_eq n p W E1 Uin a hu
  have hmeq : ∀ u, (msrc0 n p W E1 Uin u).eval
      (letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p)) =
      (msrc0 n p W E1 Uin u).eval (letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)) :=
    fun u => eval_congr (msrc0_vars n p W E1 Uin u) hag
  obtain ⟨hrep, -⟩ := mat0_facts n p hR hW Uin U hU a
  intro i c
  unfold Xn0
  rw [hmeq, hmeq, Nat.add_zero]
  exact hrep i c


/-- **One oracle bit from a raw address, with the terminal records.** For a supplied matrix
within `2^{-800(n+p+1)}` of a unitary entrywise, word sizes with `Ranges` for every selector,
`W - 1 > 3A_w + 2` and the conditions `TermW` of the terminal block, and every address whose tag
number is out of range (padding), whose tag has field `6` or `7` (at any level), or whose tag is
of level `0` (`τ < 8`: the two terminal records and the other tags of the sites of level `0`),
the output word of `oprog2` is the oracle bit `oracleBitX U_in a`. -/
theorem oprog2_val {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2)
    (ha : (J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
      tauA n p a < 8) :
    letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos2 n p W E1) =
      ((oracleBitX n p Uin a).val : ℤ) := by
  have S := tIn n p hR hW hWT Uin U hU a
  dsimp only at S
  have hrep := rep0 hR hW Uin U hU a
  obtain ⟨hin, hvN, D, -, -, O⟩ := oprog_setup n p hR hW Uin U hU a
  set G := letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set G1 := letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) with hG1
  set b := bitsOf n p a with hb
  have hag : ∀ u < oT2 n p W E1, G u = G1 u := fun u hu => G2_eq n p W E1 Uin a hu
  have hdec : ∀ k, k < nDec n p → widthX n p + k < oT2 n p W E1 := fun k hk => by
    unfold oT2; omega
  -- the final word
  have hfin : G (outPos2 n p W E1) =
      (G1 (outPos n p W E1) + G1 (dV n p) * G (tPos n p W E1)) % 2 := by
    have hfix : IsFix ((oprog n p W E1 Uin ++ (tP n p W).Term (dR n p) (dT1 n p) (dT2 n p)
        (msrc0 n p W E1 Uin) (oT2 n p W E1)) ++ [finE n p W E1]) G (widthX n p) :=
      isFix_letsEval (oprog2_ok n p W E1 Uin) _
    have h := hfix.right 0 (by simp)
    rw [List.length_append, oprog_length, TmC.TPar.Term_length, Nat.add_zero] at h
    have e : outPos2 n p W E1 = widthX n p +
        (nDec n p + bLen n p W E1 (J n) + nOut n p + (tP n p W).nTerm) := by
      unfold outPos2 oT2; omega
    rw [e, h]
    simp only [List.getElem_cons_zero, finE, eval]
    rw [hag (outPos n p W E1) (by unfold outPos oOf bStart oT2 nOut; omega),
      hag (dV n p) (by have := hdec 2 (by unfold nDec; omega); unfold dV; omega), Int.emod_def]
    norm_num
  have hτA : tauA n p a = vN n p b / (2 ^ n * cRTop n p) := by unfold tauA; rw [← hvN]
  have htw := S.tw_val
  have hp1 : G (dT1 n p) = ((vN n p b / (2 ^ n * cRTop n p) / 8 : ℕ) : ℤ) := by
    rw [hag _ (by have := hdec 3 (by unfold nDec; omega); unfold dT1; omega)]; exact D.tag1
  have hp2 : G (dT2 n p) = ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) := by
    rw [hag _ (by have := hdec 4 (by unfold nDec; omega); unfold dT2; omega)]; exact D.tag2
  rw [hfin]
  by_cases hP : (J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7
  · -- padding and the permutation tags: the output of `oprog`
    have hO := oprog_val n p hR hW Uin U hU a hP
    rw [← hG1] at hO
    rw [hO]
    have hz : G1 (dV n p) * G (tPos n p W E1) = 0 := by
      rw [D.vld]
      by_cases hl : vN n p b / (2 ^ n * cRTop n p) < 8 * (J n + 1)
      · rw [ite_eq_left hl, one_mul, htw, hp2]
        have h67 : vN n p b / (2 ^ n * cRTop n p) % 8 = 6 ∨
            vN n p b / (2 ^ n * cRTop n p) % 8 = 7 := by
          rw [hτA] at hP; omega
        have hq0 : ¬ ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) = 0 := by omega
        have hq1 : ¬ ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) = 1 := by omega
        rw [ite_eq_right hq0, ite_eq_right hq1]; ring
      · rw [ite_eq_right hl, zero_mul]
    rw [hz, add_zero]
    have := ZMod.val_lt (oracleBitX n p Uin a)
    exact Int.emod_eq_of_lt (by positivity) (by omega)
  · -- the tags of level `0`
    have hτ8 : vN n p b / (2 ^ n * cRTop n p) < 8 := by rw [← hτA]; omega
    have hτ67 : vN n p b / (2 ^ n * cRTop n p) % 8 ≠ 6 ∧
        vN n p b / (2 ^ n * cRTop n p) % 8 ≠ 7 := by
      rw [← hτA]; omega
    -- the output of `oprog` is `0`
    have hω : G1 (oOf n p W E1 + 2 + J n) = ((0 : ℕ) : ℤ) := by
      rw [O.om]
      push_cast
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [O.wd (Finset.mem_range.1 hc), ite_eq_right (by unfold tauOf; omega), zero_mul]
    have hout : G1 (outPos n p W E1) = 0 := by
      show G1 (oOf n p W E1 + 4 + J n + K₁ n p) = 0
      rw [O.out, O.ps, Finset.sum_eq_zero fun m hm => by
        rw [O.bit hω (Finset.mem_range.1 hm)]; simp]
      simp
    have hvld : G1 (dV n p) = 1 := by rw [D.vld, ite_eq_left (by omega)]
    rw [hout, hvld, zero_add, one_mul, htw, hp1, hp2, Nat.div_eq_of_lt hτ8, Nat.mod_eq_of_lt hτ8]
    -- the oracle bit
    have hτ' : vN n p b / (2 ^ n * cRTop n p) < (J n + 1) * 8 := by omega
    unfold oracleBitX oracleOutX oracleN
    dsimp only
    rw [← hvN, dite_eq_left hτ']
    set t : Fin (J n + 1) × Fin 8 := Enum.equiv.symm ⟨vN n p b / (2 ^ n * cRTop n p), hτ'⟩ with ht
    obtain ⟨ht1, ht2⟩ := Enum.equiv_symm_prod (α := Fin (J n + 1)) (β := Fin 8) hτ'
    have ht1' : (t.1 : ℕ) = vN n p b / (2 ^ n * cRTop n p) / 8 := ht1
    have ht2' : (t.2 : ℕ) = vN n p b / (2 ^ n * cRTop n p) % 8 := ht2
    have ht0 : (t.1 : ℕ) = 0 := by rw [ht1']; omega
    rw [wordX_term Uin b ht0]
    have hmask : ∀ (m : ℕ) (hm : m < K₁ n p + (K₂ n p + (Kh n p + bF n p))),
        G m = (((fun i : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
          a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) i)) ⟨m, hm⟩).val : ℤ) := by
      intro m hm
      have hm' : m < widthX n p := by unfold widthX Kx; omega
      rw [hag _ (by unfold oT2 widthX Kx; omega), hin m hm']
      simp only [inOf, dite_eq_left hm']
      rfl
    have e0 : ((0 : Fin 8) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 8) : ℕ) = 1 := rfl
    have ef : ((0 : Fin (J n + 1)) : ℕ) = 0 := Fin.val_zero _
    rcases (show vN n p b / (2 ^ n * cRTop n p) = 0 ∨ vN n p b / (2 ^ n * cRTop n p) = 1 ∨
        (2 ≤ vN n p b / (2 ^ n * cRTop n p) ∧ vN n p b / (2 ^ n * cRTop n p) ≤ 5) by omega)
      with h0 | h1 | h25
    · -- the first terminal word
      have htt : t = ((0 : Fin (J n + 1)), (0 : Fin 8)) :=
        Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
      refine Eq.trans (b := G ((tP n p W).oT (oT2 n p W E1)) % 2) ?_ ?_
      · rw [h0]; norm_num
      · rw [htt, word00 W b _ hrep S.hS rfl rfl rfl,
          dot_four _ _ _ _ (fun i : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
            a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) i)) G hmask, S.P1_val]
        rfl
    · -- the second terminal word
      have htt : t = ((0 : Fin (J n + 1)), (1 : Fin 8)) :=
        Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
      refine Eq.trans (b := G ((tP n p W).oT (oT2 n p W E1) + 1) % 2) ?_ ?_
      · rw [h1]; norm_num
      · rw [htt, word01 W b _ hrep S.hS rfl rfl rfl,
          dot_four _ _ _ _ (fun i : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
            a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) i)) G hmask, S.P2_val, bsum_zero,
          zero_add]
        rfl
    · -- the other tags of level `0`
      have hne0 : t ≠ ((0 : Fin (J n + 1)), (0 : Fin 8)) := fun h => by
        have := congrArg (fun z : Fin (J n + 1) × Fin 8 => (z.2 : ℕ)) h
        simp only at this
        omega
      have hne1 : t ≠ ((0 : Fin (J n + 1)), (1 : Fin 8)) := fun h => by
        have := congrArg (fun z : Fin (J n + 1) × Fin 8 => (z.2 : ℕ)) h
        simp only at this
        omega
      rw [word0_other b _ hne0 hne1, dot_zero_left]
      have h0' : ((vN n p b / (2 ^ n * cRTop n p) : ℕ) : ℤ) ≠ 0 := by omega
      have h1' : ((vN n p b / (2 ^ n * cRTop n p) : ℕ) : ℤ) ≠ 1 := by omega
      rw [ite_eq_right h0', ite_eq_right h1']
      simp

end Prm

end LinearQuerySynthesis
