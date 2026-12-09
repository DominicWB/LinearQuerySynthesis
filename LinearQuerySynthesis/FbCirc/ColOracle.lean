/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.ColRange
import LinearQuerySynthesis.FbCirc.RowOracle

/-!
# One oracle bit from a raw address, with the column records at every level

`Prm.oprog4 W E₁ U_in`: the program `oprog3` (permutation bits, terminal records, row records),
followed, for every transition `c < J`, by a column block `Prm.colB` — the column-word block
`ClC.CPar.Col` of transition `c` (parameters `Prm.cP`) on the register number and the padded index
of the encoder register of level `c + 1` decoded from the address, the field of the tag, the
scanned words and the phase bits of the block of transition `c` of the chain — and a selection word
`[τ/8 = c+1]([τ mod 8 ∈ {0,4}] (P₁ - out₃) + [τ mod 8 ∈ {1,5}] (P₂ - out₃))`, and a final word
`(out₃ + Σ_c sel_c) mod 2`.

* `oprog4_ok`: the program reads only earlier words.
* `desc`: along the chain, the word of a column tag of level `c + 1` is the word at level `c + 1`
  of the evaluator's matrix of that level, whose block satisfies the setting of its transition.
* `col_setup`: for that matrix the column block of transition `c` meets the inputs `CIn2`, the
  specification `Spec` and the range conditions `CRg` (word exponent `vC`, phase error `εC`), and
  the masses of its records sum to at most `1`.
* `col_block`: its two parity words are the parities of the complete column words of the encoder
  register of the address with the mask.
* **`oprog4_val`**: on **every** address the output word of `oprog4` is the oracle bit
  `oracleBitX U_in a`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-! ### The parameters of the column blocks -/

/-- The column-word block of transition `c`. -/
def cP (W c : ℕ) : ClC.CPar where
  W := W
  k := dimL n c
  s := s n (c + 1)
  L := L n p
  K := KM n p
  eV := eLev n p (c + 1)
  bZ := bZ n p
  bR := bR n p
  qQ := qQ n p
  bB := bB n p
  prec := prec n p
  K₁ := K₁ n p
  K₂ := K₂ n p
  Kh := Kh n p
  bF := bF n p
  eSc := eScr n p
  Ps := 7 * KM n p + 4

/-- The number of words of the column block of transition `c`. -/
abbrev nCB (c : ℕ) : ℕ := (cP n p 0 c).nCol + 1

theorem nCol_eq (W c : ℕ) : (cP n p W c).nCol = (cP n p 0 c).nCol := rfl

/-- The scanned words of transition `c`. -/
abbrev pWc (W E1 c : ℕ) : ℕ :=
  bposF n p W E1 c + (trF n p W E1 c).oM + (trF n p W E1 c).d * (trF n p W E1 c).d

/-- The phase bits of transition `c`. -/
abbrev pBc (W E1 c : ℕ) : ℕ := bposF n p W E1 c + (trF n p W E1 c).oP + 2

/-- The kinds of the first and the second column word. -/
def kd1 (W : ℕ) : WExp := add (eqW W (var (dT2 n p)) (cst 0)) (eqW W (var (dT2 n p)) (cst 4))
def kd2 (W : ℕ) : WExp := add (eqW W (var (dT2 n p)) (cst 1)) (eqW W (var (dT2 n p)) (cst 5))

/-- The selection word of transition `c` (the column block at `o`). -/
def selC (W E1 c o : ℕ) : WExp :=
  mul (eqW W (var (dT1 n p)) (cst ((c + 1 : ℕ) : ℤ)))
    (add (mul (kd1 n p W) (sub (var ((cP n p W c).oT o)) (var (outPos3 n p W E1))))
      (mul (kd2 n p W) (sub (var ((cP n p W c).oT o + 1)) (var (outPos3 n p W E1)))))

/-- **The column block of transition `c`** at `o`. -/
def colB (W E1 c o : ℕ) : List WExp :=
  (cP n p W c).Col (dL n p c 2) (dL n p c 4) (dT2 n p) (pWc n p W E1 c) (pBc n p W E1 c) o ++
    [selC n p W E1 c o]

/-- The start of the column block of transition `c` relative to the first. -/
def oCl : ℕ → ℕ
  | 0 => 0
  | c + 1 => oCl c + nCB n p c

/-- The column blocks of the transitions below `c`. -/
def colsP (W E1 o : ℕ) : ℕ → List WExp
  | 0 => []
  | c + 1 => colsP W E1 o c ++ colB n p W E1 c (o + oCl n p c)

/-- The start of the column blocks. -/
abbrev oR4 (W E1 : ℕ) : ℕ := outPos3 n p W E1 + 1

/-- The position of the selection word of transition `c`. -/
abbrev selP4 (W E1 c : ℕ) : ℕ := oR4 n p W E1 + oCl n p c + (nCB n p c - 1)

/-- The sum `out₃ + Σ_c sel_c`. -/
def xE4 (W E1 : ℕ) : WExp :=
  add (var (outPos3 n p W E1)) (sumE ((List.range (J n)).map fun c => var (selP4 n p W E1 c)))

/-- The final word `(out₃ + Σ_c sel_c) mod 2`. -/
def fin4E (W E1 : ℕ) : WExp := sub (xE4 n p W E1) (mul (cst 2) (sar (xE4 n p W E1) 1))

/-- **The program of one oracle bit with all records.** -/
def oprog4 (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : List WExp :=
  oprog3 n p W E1 Uin ++ colsP n p W E1 (oR4 n p W E1) (J n) ++ [fin4E n p W E1]

/-- The position of the output word. -/
abbrev outPos4 (W E1 : ℕ) : ℕ := oR4 n p W E1 + oCl n p (J n)

/-! ### Lengths -/

theorem colB_length (W E1 c o : ℕ) : (colB n p W E1 c o).length = nCB n p c := by
  simp only [colB, List.length_append, ClC.CPar.Col_length, List.length_singleton]
  rfl

theorem colsP_length (W E1 o : ℕ) : ∀ c, (colsP n p W E1 o c).length = oCl n p c
  | 0 => rfl
  | c + 1 => by
    simp only [colsP, List.length_append, colsP_length W E1 o c, colB_length, oCl]

theorem oCl_mono : ∀ {i j : ℕ}, i ≤ j → oCl n p i ≤ oCl n p j
  | i, 0, h => by rw [Nat.le_zero.1 h]
  | i, j + 1, h => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := oCl_mono (i := i) (j := j) (by omega)
      simp only [oCl]; omega
    · rw [show i = j + 1 by omega]

theorem nCB_pos (c : ℕ) : 1 ≤ nCB n p c := by unfold nCB; omega

theorem oprog4_length (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    (oprog4 n p W E1 Uin).length = (oprog3 n p W E1 Uin).length + oCl n p (J n) + 1 := by
  simp only [oprog4, List.length_append, colsP_length, List.length_singleton]

theorem oR4_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    oR4 n p W E1 = widthX n p + (oprog3 n p W E1 Uin).length := by
  have := outPos3_eq n p W E1 Uin
  have : 0 < (oprog3 n p W E1 Uin).length := by rw [oprog3_length]; omega
  unfold oR4; omega

theorem outPos4_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    outPos4 n p W E1 = widthX n p + (oprog4 n p W E1 Uin).length - 1 := by
  rw [oprog4_length, outPos4, oR4_eq n p W E1 Uin]; omega

/-! ### Well-formedness -/

theorem oT2_le_oR4 (W E1 : ℕ) : oT2 n p W E1 < oR4 n p W E1 := by
  unfold oR4 outPos3 oR3 outPos2; omega

/-- The scanned words of transition `c` lie below the terminal block. -/
theorem pW_lt (W E1 : ℕ) {c : ℕ} (hc : c < J n) {p' c' q : ℕ} (hp : p' < (cP n p W c).d)
    (hc' : c' < (cP n p W c).d) (hq : q < 2) :
    (cP n p W c).wP (pWc n p W E1 c) p' c' q < oT2 n p W E1 := by
  have hd : (cP n p W c).d = (trF n p W E1 c).d := rfl
  rw [hd] at hp hc'
  have h1 := idx_lt hp hc'
  have h2 : (trF n p W E1 c).oP ≤ (trF n p W E1 c).o2 := by
    unfold FPar.o2 FPar.oF FPar.oH FPar.oN; omega
  have h3 := (bAt_bounds n p W E1 (J n) (bStart n p) c hc).2
  have h4 : (trF n p W E1 c).oP =
      (trF n p W E1 c).oM + 3 * ((trF n p W E1 c).d * (trF n p W E1 c).d) := rfl
  show bposF n p W E1 c + (trF n p W E1 c).oM + (trF n p W E1 c).d * (trF n p W E1 c).d +
    (2 * (p' * (cP n p W c).d + c') + q) < _
  rw [hd]
  have h5 : bposF n p W E1 c = bAt n p W E1 (J n) (bStart n p) c := rfl
  have h6 : bStart n p + bLen n p W E1 (J n) ≤ oT2 n p W E1 := by unfold bStart oT2; omega
  omega

/-- The phase bits of transition `c` lie below the terminal block. -/
theorem pB_lt (W E1 : ℕ) {c : ℕ} (hc : c < J n) {j i : ℕ} (hj : j < (cP n p W c).s)
    (hi : i < (cP n p W c).K) : (cP n p W c).bP (pBc n p W E1 c) j i < oT2 n p W E1 := by
  have hs : (cP n p W c).s = (trF n p W E1 c).s := rfl
  have hK : (cP n p W c).K = (trF n p W E1 c).K := rfl
  have hPs : (cP n p W c).Ps = (trF n p W E1 c).Phs := rfl
  rw [hs] at hj
  rw [hK] at hi
  have h1 := idx_lt hj (show i + 2 < (trF n p W E1 c).Phs by unfold FPar.Phs; omega)
  have h2 : (trF n p W E1 c).oN ≤ (trF n p W E1 c).o2 := by
    unfold FPar.o2 FPar.oF FPar.oH; omega
  have h3 := (bAt_bounds n p W E1 (J n) (bStart n p) c hc).2
  have h4 : (trF n p W E1 c).oN = (trF n p W E1 c).oP + (trF n p W E1 c).s * (trF n p W E1 c).Phs :=
    rfl
  show bposF n p W E1 c + (trF n p W E1 c).oP + 2 + (j * (cP n p W c).Ps + i) < _
  rw [hPs]
  have h5 : bposF n p W E1 c = bAt n p W E1 (J n) (bStart n p) c := rfl
  have h6 : bStart n p + bLen n p W E1 (J n) ≤ oT2 n p W E1 := by unfold bStart oT2; omega
  omega

theorem selC_vars (W E1 c o t : ℕ) (h1 : dT1 n p < t) (h2 : dT2 n p < t)
    (h3 : (cP n p W c).oT o + 1 < t) (h4 : outPos3 n p W E1 < t) :
    (selC n p W E1 c o).VarsLt t := by
  simp only [selC, kd1, kd2, eqW, geZ, VarsLt, and_true, true_and]
  omega

/-- **A column block is a let-program** at a start above the earlier records. -/
theorem colB_ok (W E1 : ℕ) {c o : ℕ} (hc : c < J n) (ho : oR4 n p W E1 ≤ o) :
    LetsOK (colB n p W E1 c o) o := by
  have ho' := oT2_le_oR4 n p W E1
  have h2 := dL_lt n p W E1 hc (k := 2) (by unfold LW; omega)
  have h4 := dL_lt n p W E1 hc (k := 4) (by unfold LW; omega)
  obtain ⟨t1, t2⟩ := dT_lt n p W E1
  have hK : K₁ n p + K₂ n p + Kh n p + bF n p ≤ oT2 n p W E1 := by
    unfold oT2 widthX Kx; omega
  unfold colB
  refine LetsOK_append ((cP n p W c).Col_ok (by omega) (by omega) (by omega)
    (fun p' hp c' hc' q hq => by have := pW_lt n p W E1 hc hp hc' hq; omega)
    (fun j hj i hi => by have := pB_lt n p W E1 hc hj hi; omega)
    (by show K₁ n p + K₂ n p + Kh n p + bF n p ≤ o; omega)
    (by show 1 ≤ bF n p; unfold bF; omega)) ?_
  rw [ClC.CPar.Col_length]
  intro j hj
  simp only [List.length_singleton] at hj
  have hj0 : j = 0 := by omega
  subst hj0
  simp only [List.getElem_singleton]
  refine selC_vars n p W E1 c o _ (by omega) (by omega) ?_ (by unfold oR4 at ho; omega)
  have : (cP n p W c).oT o + 2 = o + (cP n p W c).nCol := by
    simp only [ClC.CPar.oT, ClC.CPar.oG2, ClC.CPar.oG1, ClC.CPar.oR, ClC.CPar.nCol]; omega
  omega

/-- The column blocks below `c ≤ J` are a let-program. -/
theorem colsP_ok (W E1 : ℕ) {o : ℕ} (ho : oR4 n p W E1 ≤ o) :
    ∀ c ≤ J n, LetsOK (colsP n p W E1 o c) o
  | 0, _ => fun j hj => absurd hj (by simp [colsP])
  | c + 1, hc => by
    simp only [colsP]
    refine LetsOK_append (colsP_ok W E1 ho c (by omega)) ?_
    rw [colsP_length]
    exact colB_ok n p W E1 (by omega) (by omega)

/-- **The program reads only earlier words.** -/
theorem oprog4_ok (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    LetsOK (oprog4 n p W E1 Uin) (widthX n p) := by
  unfold oprog4
  refine LetsOK_append (LetsOK_append (oprog3_ok n p W E1 Uin) ?_) ?_
  · rw [← oR4_eq n p W E1 Uin]
    exact colsP_ok n p W E1 le_rfl (J n) le_rfl
  · rw [List.length_append, colsP_length, ← Nat.add_assoc, ← oR4_eq n p W E1 Uin]
    intro j hj
    simp only [List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [List.getElem_singleton, fin4E, xE4, VarsLt]
    have hs : (sumE ((List.range (J n)).map fun c => var (selP4 n p W E1 c))).VarsLt
        (oR4 n p W E1 + oCl n p (J n) + 0) := by
      refine varsLt_sumE _ fun e he => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      have hc' := List.mem_range.1 hc
      have h1 := oCl_mono n p (show c + 1 ≤ J n by omega)
      have h2 := nCB_pos n p c
      show selP4 n p W E1 c < _
      simp only [oCl] at h1
      unfold selP4; omega
    have ho : outPos3 n p W E1 < oR4 n p W E1 + oCl n p (J n) + 0 := by unfold oR4; omega
    exact ⟨⟨ho, hs⟩, trivial, ⟨ho, hs⟩⟩

/-! ### The path of a column tag -/

variable {n p}

/-- **The descent along the chain**: from level `j ≥ c + 1` the word of a tag of level `c + 1` is
the word at level `c + 1` of a matrix whose block (at the position of transition `c`) satisfies the
chain invariant. -/
theorem desc {W E1 : ℕ} {G : ℕ → ℤ} (b : ℕ → ℕ) {c : ℕ} {t : Fin (J n + 1) × Fin 8}
    (hti : t.1 = Fin.ofNat (J n + 1) (c + 1)) :
    ∀ j, c + 1 ≤ j → j ≤ J n → ∀ (bb : ℕ) (Uq : Matrix (Fin (dimL n j)) (Fin (dimL n j)) QC),
      ChainOK n p W E1 (gridOf n p b) G j bb Uq →
      ∃ Uq' : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC,
        ChainOK n p W E1 (gridOf n p b) G (c + 1) (bAt n p W E1 j bb c) Uq' ∧
        (pathC n p j Uq t (vN n p b % cRTop n p % cR n p j)).val =
          (pathC n p (c + 1) Uq' t (vN n p b % cRTop n p % cR n p (c + 1))).val := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro hj hjJ bb Uq hch
    by_cases hjc : j = c
    · subst hjc
      exact ⟨Uq, by rw [bAt_self]; exact hch, rfl⟩
    · obtain ⟨-, hch'⟩ := hch
      obtain ⟨Uq', h1, h2⟩ := ih (by omega) (by omega) _ _ hch'
      refine ⟨Uq', ?_, ?_⟩
      · rw [bAt_ne n p W E1 j bb (by omega)]; exact h1
      · have hne : t.1 ≠ Fin.ofNat (J n + 1) (j + 1) := fun h => by
          rw [hti] at h
          have := congrArg Fin.val h
          rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at this
          omega
        rw [pathC_desc n p b hne Uq, h2]

/-- **The word of a column tag** of level `c + 1` is the complete column word of the encoder
register of the address, for the matrix of level `c + 1` along the path. -/
theorem wordX_col (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (b : ℕ → ℕ)
    {c : ℕ} {t : Fin (J n + 1) × Fin 8} (hti : t.1 = Fin.ofNat (J n + 1) (c + 1))
    (ht : t.2 = 0 ∨ t.2 = 1 ∨ t.2 = 4 ∨ t.2 = 5)
    {Uq' : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC}
    (hpath : (pathC n p (J n) (toTopQ n (inQC n p Uin)) t
      (vN n p b % cRTop n p % cR n p (J n))).val =
      (pathC n p (c + 1) Uq' t (vN n p b % cRTop n p % cR n p (c + 1))).val) :
    WTopX n p (qEval n p (inQC n p Uin)) t (vN n p b % cRTop n p) =
      gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p)
        (colW n p c t.2 (yOf n p b c) Uq') := by
  unfold WTopX WTop qEval
  rw [← pathC_val]
  rw [show cR n p (J n) = cRTop n p from rfl, Nat.mod_mod] at hpath
  rw [hpath, pathC_col_top n p b hti ht Uq']

variable (n p)

/-! ### The program along an address -/

/-- The values of `oprog4` below the column blocks are those of `oprog3`. -/
theorem G4_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) {u : ℕ} (hu : u < oR4 n p W E1) :
    letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) u =
      letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) u := by
  rw [oR4_eq n p W E1 Uin] at hu
  unfold oprog4
  rw [letsEval_append, letsEval_append, letsEval_lt _ _ _ (by
      rw [List.length_append, colsP_length]; omega), letsEval_lt _ _ _ hu]

/-- The fixed point of the column blocks gives the fixed point of each. -/
theorem colsP_fix {W E1 o : ℕ} {G : ℕ → ℤ} :
    ∀ j, IsFix (colsP n p W E1 o j) G o → ∀ c < j,
      IsFix (colB n p W E1 c (o + oCl n p c)) G (o + oCl n p c)
  | 0, _, c, hc => absurd hc (Nat.not_lt_zero _)
  | j + 1, h, c, hc => by
    simp only [colsP] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc' | rfl
    · exact colsP_fix j h.left c hc'
    · have := h.right
      rw [colsP_length] at this
      exact this

/-- **The final word** is `(out₃ + Σ_c sel_c) mod 2`. -/
theorem fin4_val (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) :
    letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos4 n p W E1) =
      (letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos3 n p W E1) +
        ∑ c ∈ Finset.range (J n),
          letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) (selP4 n p W E1 c)) % 2 := by
  set G := letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p)
  have hfix : IsFix (oprog4 n p W E1 Uin) G (widthX n p) :=
    isFix_letsEval (oprog4_ok n p W E1 Uin) _
  unfold oprog4 at hfix
  have h := hfix.right 0 (by simp)
  rw [List.length_append, colsP_length, Nat.add_zero, ← Nat.add_assoc, ← oR4_eq n p W E1 Uin] at h
  rw [show outPos4 n p W E1 = oR4 n p W E1 + oCl n p (J n) from rfl, h]
  simp only [List.getElem_cons_zero, fin4E, xE4, eval]
  rw [eval_sumE, List.map_map, SelC.listSum_range, Int.emod_def]
  norm_num
  rfl

/-- The output word of `oprog3` is `0` or `1`. -/
theorem out3_01 (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) :
    letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos3 n p W E1) = 0 ∨
      letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos3 n p W E1) = 1 := by
  rw [fin3_val n p W E1 Uin a]
  exact Int.emod_two_eq_zero_or_one _

/-- The selection word of transition `c`. -/
theorem sel4_val {W E1 : ℕ} (hW : 3 * Aw n p + 2 < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) {G : ℕ → ℤ} {c o : ℕ}
    (hfix : IsFix (colB n p W E1 c o) G o)
    (h1 : 0 ≤ G (dT1 n p) ∧ G (dT1 n p) ≤ 2 ^ Aw n p)
    (h2 : 0 ≤ G (dT2 n p) ∧ G (dT2 n p) ≤ 2 ^ Aw n p) (hc : c < J n) :
    G (o + (nCB n p c - 1)) =
      (if G (dT1 n p) = ((c + 1 : ℕ) : ℤ) then 1 else 0) *
        (((if G (dT2 n p) = 0 then 1 else 0) + (if G (dT2 n p) = 4 then 1 else 0)) *
            (G ((cP n p W c).oT o) - G (outPos3 n p W E1)) +
          ((if G (dT2 n p) = 1 then 1 else 0) + (if G (dT2 n p) = 5 then 1 else 0)) *
            (G ((cP n p W c).oT o + 1) - G (outPos3 n p W E1))) := by
  have _ := Uin  -- not needed by this proof; kept in the statement
  have h := hfix.right 0 (by simp)
  simp only [ClC.CPar.Col_length, Nat.add_zero, List.getElem_singleton] at h
  have e : o + (nCB n p c - 1) = o + (cP n p W c).nCol := by
    unfold nCB; rw [nCol_eq n p W]; omega
  rw [e, h]
  have hJ : ((8 * (J n + 1) : ℕ) : ℤ) < ((2 ^ Aw n p : ℕ) : ℤ) := by exact_mod_cast J8_lt n p
  push_cast at hJ
  have hA : Aw n p < W - 1 := by omega
  have h3 : (2 : ℤ) ^ Aw n p < 2 ^ (W - 1) := pow_lt_pow_right₀ (by norm_num) hA
  have inr : ∀ {v : ℤ}, -(2 ^ Aw n p : ℤ) ≤ v → v ≤ 2 ^ Aw n p → InRange W v := fun h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hc' : ((c : ℕ) : ℤ) + 1 ≤ J n := by exact_mod_cast hc
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  have r1 : InRange W (G (dT1 n p) - ((c + 1 : ℕ) : ℤ)) := inr (by push_cast; linarith)
    (by push_cast; linarith)
  have r1' : InRange W (((c + 1 : ℕ) : ℤ) - G (dT1 n p)) := inr (by push_cast; linarith)
    (by push_cast; linarith)
  have rk : ∀ m : ℤ, 0 ≤ m → m ≤ 5 → InRange W (G (dT2 n p) - m) ∧ InRange W (m - G (dT2 n p)) :=
    fun m hm0 hm5 => ⟨inr (by linarith) (by linarith), inr (by linarith) (by linarith)⟩
  obtain ⟨r0, r0'⟩ := rk 0 le_rfl (by norm_num)
  obtain ⟨r4, r4'⟩ := rk 4 (by norm_num) (by norm_num)
  obtain ⟨r5, r5'⟩ := rk 5 (by norm_num) (by norm_num)
  obtain ⟨r6, r6'⟩ := rk 1 (by norm_num) (by norm_num)
  simp only [selC, kd1, kd2, eval]
  rw [eval_eqW (by simpa only [eval] using r1) (by simpa only [eval] using r1'),
    eval_eqW (by simpa only [eval] using r0) (by simpa only [eval] using r0'),
    eval_eqW (by simpa only [eval] using r4) (by simpa only [eval] using r4'),
    eval_eqW (by simpa only [eval] using r6) (by simpa only [eval] using r6'),
    eval_eqW (by simpa only [eval] using r5) (by simpa only [eval] using r5')]
  simp only [eval]
  rfl

/-! ### The column blocks along an address -/

/-- The bound exponent of the register fields of the column blocks. -/
def aC : ℕ := Aw n p + K₁ n p + qQ n p + 4

/-- The word exponent of the column blocks (`e_V ≤ 7T` at every level). -/
def vC : ℕ :=
  aC n p + 7 * Tb n p + 2 * bZ n p + 2 * bR n p + 2 * K₁ n p + eScr n p + qQ n p +
    K₂ n p + bB n p + bF n p + Kh n p + 10

/-- **The word-size conditions of the column blocks**: the block words, the register fields, the
angle blocks, and the crude bounds of the selection words and the final word. -/
def ColW (W : ℕ) : Prop :=
  vC n p * 20 < W - 1 ∧ aC n p + 4 < W - 1 ∧
    2 * (bR n p + 1) + (prec n p + 3) * (bB n p + 1) + 8 < W - 1 ∧
    (8 * vC n p + 3) * (2 * J n + 74) < W - 1

/-- The phase error of the column records of transition `c`. -/
noncomputable def εC (c : ℕ) : ℝ := (s n (c + 1) : ℝ) * ((4 : ℝ) ^ KM n p * (30 * (1 / 2) ^ bZ n p))

/-- The phase error and the rounding of the column records are within the evaluator's budget. -/
theorem εC_facts {c : ℕ} (hc : c < J n) : εC n p c ≤ 1 / 2 ∧
    ((L n p : ℝ) + 1) ^ 2 * (εC n p c + (1 + s n (c + 1) + dimL n c) * (1 / 2 : ℝ) ^ bR n p) ≤
      1 / 64 := by
  have h := ok n p
  have hd := h.hDmax (c + 1) (by omega)
  have hsd : s n (c + 1) + dimL n c ≤ 2 ^ n := by
    have : dimL n c + s n (c + 1) = dimL n (c + 1) := rfl
    simp only [dimL] at this hd ⊢; omega
  have hs : (s n (c + 1) : ℝ) ≤ 2 ^ n := by exact_mod_cast (show s n (c + 1) ≤ 2 ^ n by omega)
  have hZ := phase_budget (a := lam n p) (n := n) (K := KM n p) (D := Prm.D n p) h.hL2
  have hRd := round_budget (a := lam n p) (n := n) (D := Prm.D n p) (L := L n p)
    (x := s n (c + 1)) (y := dimL n c) h.hL2 hsd
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ Prm.D n p := by positivity
  have hu1 : (1 / 2 : ℝ) ^ Prm.D n p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hφ0 : (0 : ℝ) ≤ (4 : ℝ) ^ KM n p * (30 * (1 / 2) ^ bZ n p) := by positivity
  have hε : εC n p c ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ KM n p * (30 * (1 / 2) ^ bZ n p)) :=
    mul_le_mul_of_nonneg_right hs hφ0
  have hL1 : (1 : ℝ) ≤ ((L n p : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ L n p := Nat.cast_nonneg _
    nlinarith
  have hε0 : (0 : ℝ) ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ KM n p * (30 * (1 / 2) ^ bZ n p)) := by positivity
  have hεC0 : 0 ≤ εC n p c := by unfold εC; positivity
  have hL0 : (0 : ℝ) ≤ ((L n p : ℝ) + 1) ^ 2 := by positivity
  constructor
  · have : (2 : ℝ) ^ n * ((4 : ℝ) ^ KM n p * (30 * (1 / 2) ^ bZ n p)) ≤ (1 / 2) ^ Prm.D n p / 128 :=
      le_trans (le_mul_of_one_le_left hε0 hL1) hZ
    linarith
  · have e : ((L n p : ℝ) + 1) ^ 2 * (εC n p c + (1 + s n (c + 1) + dimL n c) * (1 / 2 : ℝ) ^ bR n p)
        = ((L n p : ℝ) + 1) ^ 2 * εC n p c +
          ((L n p : ℝ) + 1) ^ 2 * ((1 + s n (c + 1) + dimL n c) * (1 / 2 : ℝ) ^ bR n p) := by ring
    rw [e]
    have h1 : ((L n p : ℝ) + 1) ^ 2 * εC n p c ≤ (1 / 2) ^ Prm.D n p / 128 :=
      le_trans (mul_le_mul_of_nonneg_left hε hL0) hZ
    have hRd' : ((L n p : ℝ) + 1) ^ 2 * ((1 + (s n (c + 1) : ℝ) + (dimL n c : ℝ)) *
        (1 / 2 : ℝ) ^ bR n p) ≤ (1 / 2) ^ Prm.D n p / 128 := hRd
    linarith

omit n p in
/-- The norms of `W` or `W†`. -/
theorem sel_norms {k s : ℕ} {Wm : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (hN : ‖cm Wm‖ ≤ 17 / 16) (hD : ‖blkD (cm Wm)‖ ≤ 9 / 16) (κ : ℕ) :
    ‖cm (if κ < 4 then Wm else Wmᴴ)‖ ≤ 17 / 16 ∧
      ‖blkD (cm (if κ < 4 then Wm else Wmᴴ))‖ ≤ 9 / 16 ∧
      ‖blkC (cm (if κ < 4 then Wm else Wmᴴ))‖ ≤ 17 / 16 := by
  by_cases hκ : κ < 4
  · rw [ite_eq_left hκ]
    exact ⟨hN, hD, (norm_toBlocks₂₁_le _).trans hN⟩
  · rw [ite_eq_right hκ, ColS.cm_conjTranspose, ColS.blkD_conjTranspose, ColS.blkC_conjTranspose,
      norm_conjTranspose', norm_conjTranspose', norm_conjTranspose']
    exact ⟨hN, hD, (norm_toBlocks₁₂_le _).trans hN⟩

theorem keptMass_sum {L k : ℕ} (b : Fin k) :
    ∑ ma : Fin (L + 1) × Fin k, keptMass b ma ≤ 1 := by
  rw [Finset.sum_eq_single (((0 : Fin (L + 1)), b) : Fin (L + 1) × Fin k)]
  · unfold keptMass; simp; norm_num
  · intro ma _ hne
    unfold keptMass
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hne (Prod.ext (Fin.ext (by simpa using h1)) h2)
  · simp

omit n p in
theorem vp_aux {L k N K b : ℕ} (hk : k ≤ N) (hN : 1 ≤ N) (h : 2 * (L + 1) * N ≤ 2 ^ K) :
    (L + 1) * k * ((L + 1) * 2 ^ b) ≤ 2 ^ (K + K + b) := by
  have hD1 : (L + 1) * k ≤ 2 ^ K := by
    calc (L + 1) * k ≤ (L + 1) * N := Nat.mul_le_mul_left _ hk
      _ ≤ 2 * (L + 1) * N := by nlinarith
      _ ≤ _ := h
  have hD2 : L + 1 ≤ 2 ^ K := by
    calc L + 1 ≤ 2 * (L + 1) * N := by nlinarith
      _ ≤ _ := h
  calc (L + 1) * k * ((L + 1) * 2 ^ b) ≤ 2 ^ K * (2 ^ K * 2 ^ b) :=
        Nat.mul_le_mul hD1 (Nat.mul_le_mul_right _ hD2)
    _ = 2 ^ (K + K + b) := by rw [pow_add, pow_add]; ring

set_option maxHeartbeats 1000000 in
/-- **The setting of the column block of transition `c`** along an address: for the matrix
`U_q'` of level `c + 1` whose block (at the position of transition `c`) satisfies the chain
invariant, the block of `oprog4` meets the inputs `CIn2` and the specification `Spec` of
`ClC.CPar.Col` (scanned matrix `W` of the stage, phase point decoded from the address, column
records of `colRecsQ`), the masses sum to at most `1`, and the range conditions `CRg` hold with
word exponent `vC` and phase error `εC`. -/
theorem col_setup {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W) (hWC : ColW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) {c : ℕ} (hc : c < J n)
    {Uq' : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC}
    (hch : ChainOK n p W E1 (gridOf n p (bitsOf n p a))
      (letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)) (c + 1) (bposF n p W E1 c) Uq') :
    ∃ (cz : ℕ → ℕ) (S2 : (cP n p W c).CIn2 (dL n p c 2) (dL n p c 4) (dT2 n p) (pWc n p W E1 c)
        (pBc n p W E1 c) (oR4 n p W E1 + oCl n p c)
        (letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p))
        (qOf n p (bitsOf n p a) c) (qOf n p (bitsOf n p a) c / cLow n p c / cGrid n p)
        (vN n p (bitsOf n p a) / (2 ^ n * cRTop n p) % 8) (aC n p))
      (T : S2.toCIn.Spec (scW n p Uq') cz (P n p) (gridOf n p (bitsOf n p a) c)
        (yOf n p (bitsOf n p a) c).1),
      (∑ y, T.ms y ≤ 1) ∧ S2.CRg T (vC n p) (εC n p c) := by
  set G := letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set G0 := letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) with hG0
  set b := bitsOf n p a with hb
  set o := oR4 n p W E1 + oCl n p c with ho
  have hag : ∀ u < oT2 n p W E1, G u = G0 u := fun u hu => by
    rw [hG, G4_eq n p W E1 Uin a (by have := oT2_le_oR4 n p W E1; omega),
      G3_eq n p W E1 Uin a (by unfold oR3 outPos2; omega), G2_eq n p W E1 Uin a hu]
  obtain ⟨hin, hvN, D, -, -, -⟩ := oprog_setup n p hR hW Uin U hU a
  obtain ⟨⟨U', e', S⟩, -⟩ := hch
  -- the fixed point of the block
  have hfix : IsFix (oprog4 n p W E1 Uin) G (widthX n p) :=
    isFix_letsEval (oprog4_ok n p W E1 Uin) _
  unfold oprog4 at hfix
  have hfC := hfix.left.right
  rw [← oR4_eq n p W E1 Uin] at hfC
  have hfB := (colsP_fix n p (J n) hfC c hc).left
  -- the register fields
  have hlt : qOf n p b c < cE n p c := Nat.mod_lt _ (cE_pos n p c)
  obtain ⟨hρ, -, -⟩ := dec_reg n p hlt
  have hqv : G (dL n p c 2) = ((qOf n p b c : ℕ) : ℤ) := by
    rw [hag _ (dL_lt n p W E1 hc (by unfold LW; omega))]; exact D.L2 hc
  have hρv : G (dL n p c 4) = ((qOf n p b c / cLow n p c / cGrid n p : ℕ) : ℤ) := by
    rw [hag _ (dL_lt n p W E1 hc (by unfold LW; omega))]; exact D.L4 hc
  have hκv : G (dT2 n p) = ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) := by
    rw [hag _ (dT_lt n p W E1).2]; exact D.tag2
  have hA1 : 2 ^ Aw n p ≤ 2 ^ aC n p := Nat.pow_le_pow_right (by norm_num) (by unfold aC; omega)
  have hqA : qOf n p b c < 2 ^ aC n p := (D.qOf_lt c).trans_le hA1
  have hρA : qOf n p b c / cLow n p c / cGrid n p < 2 ^ aC n p :=
    lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) hqA
  have h16 : 16 ≤ 2 ^ aC n p := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ aC n p := Nat.pow_le_pow_right (by norm_num) (by unfold aC; omega)
  have hκA : vN n p b / (2 ^ n * cRTop n p) % 8 < 2 ^ aC n p :=
    lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by omega)
  have hDA : 2 * (cP n p W c).D + (cP n p W c).d + (cP n p W c).Q + 4 ≤ 2 ^ aC n p := by
    have h1 := (ok n p).hK
    have h2 := (ok n p).hDmax c (by omega)
    have h3 := (ok n p).hDmax (c + 1) (by omega)
    have hD2 : 2 * ((L n p + 1) * dimL n c) ≤ 2 ^ K₁ n p := by
      calc 2 * ((L n p + 1) * dimL n c) ≤ 2 * ((L n p + 1) * 2 ^ n) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
        _ = 2 * (L n p + 1) * 2 ^ n := by ring
        _ ≤ _ := h1
    have hd : dimL n c + s n (c + 1) ≤ 2 ^ K₁ n p := by
      have e : dimL n c + s n (c + 1) = dimL n (c + 1) := rfl
      have := (ok n p).hK'
      simp only [dimL] at e h3 ⊢; omega
    have e : 2 ^ aC n p = 2 ^ Aw n p * 2 ^ K₁ n p * 2 ^ qQ n p * 16 := by
      unfold aC; rw [pow_add, pow_add, pow_add]; norm_num
    have hXY : 1 ≤ 2 ^ K₁ n p * 2 ^ qQ n p := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h1' : 2 ^ K₁ n p ≤ 2 ^ K₁ n p * 2 ^ qQ n p := Nat.le_mul_of_pos_right _ (by positivity)
    have h2' : 2 ^ qQ n p ≤ 2 ^ K₁ n p * 2 ^ qQ n p := Nat.le_mul_of_pos_left _ (by positivity)
    have h3' : 2 ^ K₁ n p * 2 ^ qQ n p ≤ 2 ^ Aw n p * 2 ^ K₁ n p * 2 ^ qQ n p := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
    show 2 * ((L n p + 1) * dimL n c) + (dimL n c + s n (c + 1)) + 2 ^ qQ n p + 4 ≤ _
    rw [e]
    generalize 2 ^ K₁ n p * 2 ^ qQ n p = XY at *
    generalize 2 ^ Aw n p * 2 ^ K₁ n p * 2 ^ qQ n p = ZXY at *
    omega
  have : NeZero (cP n p W c).k := neZero_dimL n c
  have SC : (cP n p W c).CIn (dL n p c 2) (dL n p c 4) (dT2 n p) (pWc n p W E1 c) (pBc n p W E1 c) o G
      (qOf n p b c) (qOf n p b c / cLow n p c / cGrid n p) (vN n p b / (2 ^ n * cRTop n p) % 8)
      (aC n p) :=
    ⟨hfB, hqv, hρv, hκv, hqA, hρA, hκA, dimR_pos (s n) (ok n p).hd0 c, hDA, hWC.2.1⟩
  -- the data of the records
  set z := gridOf n p b c with hz
  set cz : ℕ → ℕ := fun j => if h : j < s n (c + 1) then
    (pairing (freqVec (M := 2 ^ KM n p) (L := L n p) (P n p) (⟨j, h⟩ : Fin (s n (c + 1)))) z).val
    else 0 with hczd
  have T : SC.Spec (scW n p Uq') cz (P n p) z (yOf n p b c).1 := by
    refine ⟨fun p' c' q hq => ?_, fun j hj i hi => ?_, fun j hj => ?_, ?_, ?_, ?_⟩
    · have hpos : (cP n p W c).wP (pWc n p W E1 c) p' c' q =
          (trF n p W E1 c).wI p' c' q + bposF n p W E1 c := by
        show bposF n p W E1 c + (trF n p W E1 c).oM + (trF n p W E1 c).d * (trF n p W E1 c).d +
            (2 * (p' * (cP n p W c).d + c') + q) =
          (trF n p W E1 c).oM + (trF n p W E1 c).d * (trF n p W E1 c).d +
            (2 * (p' * (trF n p W E1 c).d + c') + q) + bposF n p W E1 c
        have : (cP n p W c).d = (trF n p W E1 c).d := rfl
        rw [this]; ring
      have hlt' := pW_lt n p W E1 hc p'.2 c'.2 hq
      rw [hpos] at hlt' ⊢
      rw [hag _ hlt']
      obtain ⟨h0, h1⟩ := S.repW p' c'
      rcases two_cases hq with rfl | rfl
      · exact h0
      · exact h1
    · have hpos : (cP n p W c).bP (pBc n p W E1 c) j i =
          (trF n p W E1 c).bitI j i + bposF n p W E1 c := by
        show bposF n p W E1 c + (trF n p W E1 c).oP + 2 + (j * (cP n p W c).Ps + i) =
          (trF n p W E1 c).oP + j * (trF n p W E1 c).Phs + 2 + i + bposF n p W E1 c
        have : (cP n p W c).Ps = (trF n p W E1 c).Phs := rfl
        rw [this]; ring
      have hlt' := pB_lt n p W E1 hc hj hi
      rw [hpos] at hlt' ⊢
      rw [hag _ hlt']
      have hj' : j < s n (c + 1) := hj
      have hcz : FPar.loc G0 (bposF n p W E1 c) ((trF n p W E1 c).cI j) = ((cz j : ℕ) : ℤ) := by
        rw [(trF n p W E1 c).exp_val S.hf z S.hz hj, hczd]
        dsimp only
        rw [dite_eq_left hj']
        rfl
      exact (trF n p W E1 c).bit_val S.hf hj hi hcz
    · have hj' : j < s n (c + 1) := hj
      rw [hczd]; dsimp only; rw [dite_eq_left hj']; exact ZMod.val_lt _
    · show bR n p ≤ bZ n p; unfold bR bZ; omega
    · unfold phaseQ
      rw [QArr.get_ofMat]
      congr 1
      funext j
      have hj : (j : ℕ) < s n (c + 1) := j.2
      show _ = qpow (bZ n p) (rootQ (bZ n p) (KM n p)) (cz j)
      rw [hczd]
      dsimp only
      rw [dite_eq_left hj]
      rfl
    · exact hρ.symm
  -- the analytic facts
  obtain ⟨hVn, hDs, hCs⟩ := sel_norms S.normW S.blkD_le (vN n p b / (2 ^ n * cRTop n p) % 8)
  have hDs' : ‖blkD (cm ((cP n p W c).Vsel (vN n p b / (2 ^ n * cRTop n p) % 8) (scW n p Uq')))‖
      ≤ 9 / 16 := hDs
  have hCs' : ‖blkC (cm ((cP n p W c).Vsel (vN n p b / (2 ^ n * cRTop n p) % 8) (scW n p Uq')))‖
      ≤ 17 / 16 := hCs
  obtain ⟨hbZ9, hbZK⟩ := phase_bits (a := lam n p) (n := n) (K := KM n p) (D := Prm.D n p)
  have hZt : ‖cm (phaseQ (s := s n (c + 1)) (bZ n p) (KM n p) (P n p) z).get - gridPhase (P n p) z‖
      ≤ εC n p c := phaseQ_err hbZ9 hbZK (P n p) z
  obtain ⟨hεZ, hbud⟩ := εC_facts n p hc
  have hsum : ∑ y, T.ms y ≤ 1 := by
    show ∑ y, ColS.cMass (bR n p) (bZ n p) (KM n p) (P n p)
      ((cP n p W c).Vsel (vN n p b / (2 ^ n * cRTop n p) % 8) (scW n p Uq')) (yOf n p b c).1 z y ≤ 1
    rcases (yOf n p b c).1 with (b' | i) | l
    · exact keptMass_sum b'
    · exact ColS.colMassQ_sum_le hDs' hCs' (P n p) z hZt hεZ (bR n p) hbud i
    · simp [ColS.cMass]
  have S2 : (cP n p W c).CIn2 (dL n p c 2) (dL n p c 4) (dT2 n p) (pWc n p W E1 c)
      (pBc n p W E1 c) o G (qOf n p b c) (qOf n p b c / cLow n p c / cGrid n p)
      (vN n p b / (2 ^ n * cRTop n p) % 8) (aC n p) :=
    { toCIn := SC
      hS := T.FN_D_le hsum
      hgb := T.gv_bd hDs' hCs' hZt hεZ hbud
      hprec := by show 7 ≤ prec n p; unfold prec; omega
      hbB := by show 1 ≤ bB n p; unfold bB; omega
      hbF := by show 1 ≤ bF n p; unfold bF; omega
      hWang := by show bR n p + 1 + (prec n p + 3) * (bB n p + 1) + 4 < W - 1; have := hWC.2.2.1; omega
      hWgate := hWT.2.2.1 }
  -- the ranges
  have hmask1 : ∀ m < K₁ n p + K₂ n p + Kh n p + bF n p, (G m).natAbs ≤ 1 := by
    intro m hm
    have hm' : m < widthX n p := by unfold widthX Kx; omega
    rw [hag _ (by unfold oT2 widthX Kx; omega), hG0, hin m hm']
    simp only [inOf, dite_eq_left hm']
    have := ZMod.val_lt (a ⟨m, hm'⟩)
    rw [Int.natAbs_natCast]
    omega
  have hrec : ((cP n p W c).Q + 1) * ((cP n p W c).Q + 1) * 2 ^ (cP n p W c).bB ≤
      2 ^ (cP n p W c).K₂ := (ok n p).hrec
  have hVp : (cP n p W c).D * (((cP n p W c).L + 1) * 2 ^ (2 * (cP n p W c).bR + 3)) ≤
      2 ^ vC n p := by
    show (L n p + 1) * dimL n c * ((L n p + 1) * 2 ^ (2 * bR n p + 3)) ≤ 2 ^ vC n p
    exact (vp_aux ((ok n p).hDmax c (by omega)) Nat.one_le_two_pow (ok n p).hK).trans
      (Nat.pow_le_pow_right (by norm_num) (by unfold vC; omega))
  have hE := eLev_le n p (i := c + 1) (by omega)
  refine ⟨cz, S2, T, hsum, ?_⟩
  exact
    { hWn := S.normW
      hVn := hVn
      hD := hDs'
      hZt := hZt
      hεZ := hεZ
      hb := hbud
      hbZ9 := hbZ9
      hbZK := hbZK
      hVA := by unfold vC; omega
      hVe := by show eLev n p (c + 1) + bZ n p + 3 ≤ vC n p; unfold vC; omega
      hVz := by show 2 * bZ n p + 3 ≤ vC n p; unfold vC; omega
      hVp := hVp
      hVs := by show eScr n p + qQ n p + K₂ n p + bB n p + bF n p ≤ vC n p; unfold vC; omega
      hrec := hrec
      hmask := hmask1
      hK := by
        show K₁ n p + K₂ n p + Kh n p + bF n p ≤ 2 ^ vC n p
        exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by unfold vC; omega))
      hW := hWC.1
      hWa := hWC.2.2.1 }

set_option maxHeartbeats 1000000 in
/-- **The two column words of the block of transition `c`** along an address: for the matrix
`U_q'` of level `c + 1` whose block (at the position of transition `c`) satisfies the chain
invariant, the parities `P₁`, `P₂` of the column block are the parities of the complete column
words of the encoder register of the address with the mask. -/
theorem col_block {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W) (hWC : ColW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) {c : ℕ} (hc : c < J n)
    {Uq' : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC}
    (hch : ChainOK n p W E1 (gridOf n p (bitsOf n p a))
      (letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)) (c + 1) (bposF n p W E1 c) Uq') :
    letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p)
        ((cP n p W c).oT (oR4 n p W E1 + oCl n p c)) % 2 =
      ((dot (gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p)
        (wordR₁ (K₁ n p) (K₂ n p) (Q n p) (B n p) (codeCol (L := L n p) (0 : Fin (dimL n c)))
          (colRecsQ (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p)
            (colV n p (vN n p (bitsOf n p a) / (2 ^ n * cRTop n p) % 8) Uq')
            (yOf n p (bitsOf n p a) c).1 (yOf n p (bitsOf n p a) c).2.1.1.1)
          (lgC 0) (yOf n p (bitsOf n p a) c).2.1.2.2.2))
        (fun m : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
          a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) m))).val : ℤ) ∧
    letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p)
        ((cP n p W c).oT (oR4 n p W E1 + oCl n p c) + 1) % 2 =
      ((dot (gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p)
        (wordR₂ (K₁ n p) (K₂ n p) (Q n p) (B n p)
          (decCol (L := L n p) (K₁ := K₁ n p) (0 : Fin (dimL n c)))
          (colRecsQ (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p)
            (colV n p (vN n p (bitsOf n p a) / (2 ^ n * cRTop n p) % 8) Uq')
            (yOf n p (bitsOf n p a) c).1 (yOf n p (bitsOf n p a) c).2.1.1.1)
          (yOf n p (bitsOf n p a) c).2.1.2.2.1.1))
        (fun m : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
          a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) m))).val : ℤ) := by
  obtain ⟨cz, S2, T, hsum, -⟩ := col_setup n p hR hW hWT hWC Uin U hU a hc hch
  have : NeZero (cP n p W c).k := neZero_dimL n c
  set G := letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set G0 := letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) with hG0
  set b := bitsOf n p a with hb
  have hag : ∀ u < oT2 n p W E1, G u = G0 u := fun u hu => by
    rw [hG, G4_eq n p W E1 Uin a (by have := oT2_le_oR4 n p W E1; omega),
      G3_eq n p W E1 Uin a (by unfold oR3 outPos2; omega), G2_eq n p W E1 Uin a hu]
  obtain ⟨hin, -, -, -, -, -⟩ := oprog_setup n p hR hW Uin U hU a
  have hlt : qOf n p b c < cE n p c := Nat.mod_lt _ (cE_pos n p c)
  -- the mask
  have hmask : ∀ (m : ℕ) (hm : m < K₁ n p + (K₂ n p + (Kh n p + bF n p))),
      G m = (((fun m : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
        a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) m)) ⟨m, hm⟩).val : ℤ) := by
    intro m hm
    have hm' : m < widthX n p := by unfold widthX Kx; omega
    rw [hag _ (by unfold oT2 widthX Kx; omega), hG0, hin m hm']
    simp only [inOf, dite_eq_left hm']
    rfl
  -- the register fields of the words
  obtain ⟨ht, hlb⟩ := col_reg n p (c := c) (q := qOf n p b c) hlt
  have hrec : ((cP n p W c).Q + 1) * ((cP n p W c).Q + 1) * 2 ^ (cP n p W c).bB ≤
      2 ^ (cP n p W c).K₂ := (ok n p).hrec
  have r1 := ClC.CPar.CIn2.col_par1 S2 T hsum hrec
    (mk := fun m => a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) m)) hmask
    (yOf n p b c).2.1.2.2.2 ht
  have r2 := ClC.CPar.CIn2.col_par2 S2 T hsum hrec
    (mk := fun m => a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) m)) hmask
    (yOf n p b c).2.1.2.2.1.1 hlb
  exact ⟨r1, r2⟩

/-! ### The oracle bit at every address -/

theorem colW_1 (c : ℕ) (κ : Fin 8) (y : ERg n p c)
    (Uq : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC) (h : κ = 0 ∨ κ = 4) :
    colW n p c κ y Uq =
      wordR₁ (K₁ n p) (K₂ n p) (Q n p) (B n p) (codeCol (L := L n p) (0 : Fin (dimL n c)))
        (colRecsQ (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p)
          (colV n p (κ : ℕ) Uq) y.1 y.2.1.1.1) (lgC 0) y.2.1.2.2.2 := by
  unfold colW; exact ite_eq_left h

theorem colW_2 (c : ℕ) (κ : Fin 8) (y : ERg n p c)
    (Uq : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC) (h : ¬ (κ = 0 ∨ κ = 4)) :
    colW n p c κ y Uq =
      wordR₂ (K₁ n p) (K₂ n p) (Q n p) (B n p)
        (decCol (L := L n p) (K₁ := K₁ n p) (0 : Fin (dimL n c)))
        (colRecsQ (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p)
          (colV n p (κ : ℕ) Uq) y.1 y.2.1.1.1) y.2.1.2.2.1.1 := by
  unfold colW; exact ite_eq_right h

omit n p in
theorem sel_cancel1 (x y z : ℤ) (κ : ℕ) (h : κ = 0 ∨ κ = 4) :
    (x + (((if (κ : ℤ) = 0 then 1 else 0) + (if (κ : ℤ) = 4 then 1 else 0)) * (y - x) +
      ((if (κ : ℤ) = 1 then 1 else 0) + (if (κ : ℤ) = 5 then 1 else 0)) * (z - x))) % 2 =
      y % 2 := by
  rcases h with rfl | rfl <;> norm_num

omit n p in
theorem sel_cancel2 (x y z : ℤ) (κ : ℕ) (h : κ = 1 ∨ κ = 5) :
    (x + (((if (κ : ℤ) = 0 then 1 else 0) + (if (κ : ℤ) = 4 then 1 else 0)) * (y - x) +
      ((if (κ : ℤ) = 1 then 1 else 0) + (if (κ : ℤ) = 5 then 1 else 0)) * (z - x))) % 2 =
      z % 2 := by
  rcases h with rfl | rfl <;> norm_num

omit n p in
theorem sel_zero (x y z : ℤ) (κ : ℕ) (h0 : κ ≠ 0) (h1 : κ ≠ 1) (h4 : κ ≠ 4) (h5 : κ ≠ 5) :
    ((if (κ : ℤ) = 0 then 1 else 0) + (if (κ : ℤ) = 4 then 1 else 0)) * (y - x) +
      ((if (κ : ℤ) = 1 then 1 else 0) + (if (κ : ℤ) = 5 then 1 else 0)) * (z - x) = 0 := by
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  ring

/-- **One oracle bit from a raw address, with all the records.** For a supplied matrix within
`2^{-800(n+p+1)}` of a unitary entrywise, word sizes with `Ranges` for every selector,
`W - 1 > 3A_w + 2`, and the conditions `TermW`, `RowW`, `ColW` of the terminal block, the level
blocks and the column blocks, the output word of `oprog4` is the oracle bit `oracleBitX U_in a` at
**every** address `a` (every tag number, padding and defaults included). -/
theorem oprog4_val {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W) (hWR : RowW n p W) (hWC : ColW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos4 n p W E1) =
      ((oracleBitX n p Uin a).val : ℤ) := by
  obtain ⟨hin, hvN, D, hch, -, -⟩ := oprog_setup n p hR hW Uin U hU a
  set G := letsEval (oprog4 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set b := bitsOf n p a with hb
  have hag : ∀ u < oT2 n p W E1, G u = letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) u :=
    fun u hu => by
      rw [hG, G4_eq n p W E1 Uin a (by have := oT2_le_oR4 n p W E1; omega),
        G3_eq n p W E1 Uin a (by unfold oR3 outPos2; omega), G2_eq n p W E1 Uin a hu]
  have h3 : G (outPos3 n p W E1) =
      letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos3 n p W E1) :=
    G4_eq n p W E1 Uin a (by unfold oR4; omega)
  have hτA : tauA n p a = vN n p b / (2 ^ n * cRTop n p) := by unfold tauA; rw [← hvN]
  have hτ := vN_lt n p D.bit
  have hp1 : G (dT1 n p) = ((vN n p b / (2 ^ n * cRTop n p) / 8 : ℕ) : ℤ) := by
    rw [hag _ (dT_lt n p W E1).1]; exact D.tag1
  have hp2 : G (dT2 n p) = ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) := by
    rw [hag _ (dT_lt n p W E1).2]; exact D.tag2
  have hb1 : 0 ≤ G (dT1 n p) ∧ G (dT1 n p) ≤ 2 ^ Aw n p := by
    rw [hp1]
    have : vN n p b / (2 ^ n * cRTop n p) / 8 ≤ 2 ^ Aw n p :=
      (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  have hb2 : 0 ≤ G (dT2 n p) ∧ G (dT2 n p) ≤ 2 ^ Aw n p := by
    rw [hp2]
    have : vN n p b / (2 ^ n * cRTop n p) % 8 ≤ 2 ^ Aw n p :=
      (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  have hfix : IsFix (oprog4 n p W E1 Uin) G (widthX n p) :=
    isFix_letsEval (oprog4_ok n p W E1 Uin) _
  unfold oprog4 at hfix
  have hfC := hfix.left.right
  rw [← oR4_eq n p W E1 Uin] at hfC
  have hS : ∀ c < J n, G (selP4 n p W E1 c) =
      (if G (dT1 n p) = ((c + 1 : ℕ) : ℤ) then 1 else 0) *
        (((if G (dT2 n p) = 0 then 1 else 0) + (if G (dT2 n p) = 4 then 1 else 0)) *
            (G ((cP n p W c).oT (oR4 n p W E1 + oCl n p c)) - G (outPos3 n p W E1)) +
          ((if G (dT2 n p) = 1 then 1 else 0) + (if G (dT2 n p) = 5 then 1 else 0)) *
            (G ((cP n p W c).oT (oR4 n p W E1 + oCl n p c) + 1) - G (outPos3 n p W E1))) :=
    fun c hc => sel4_val n p hW Uin (colsP_fix n p (J n) hfC c hc) hb1 hb2 hc
  rw [hG, fin4_val n p W E1 Uin a, ← hG]
  by_cases hA : (J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
      tauA n p a < 8 ∨ tauA n p a % 8 = 2 ∨ tauA n p a % 8 = 3
  · -- the tags of `oprog3`: the column selection words vanish
    rw [h3, oprog3_val n p hR hW hWT hWR Uin U hU a hA]
    have hz : ∀ c ∈ Finset.range (J n), G (selP4 n p W E1 c) = 0 := by
      intro c hc
      have hc' := Finset.mem_range.1 hc
      rw [hS c hc', hp1, hp2]
      rw [hτA] at hA
      rcases hA with h | h | h | h | h | h
      · rw [ite_eq_right (by
          have : (J n + 1) * 8 / 8 ≤ vN n p b / (2 ^ n * cRTop n p) / 8 := Nat.div_le_div_right h
          rw [Nat.mul_div_cancel _ (by norm_num)] at this
          omega), zero_mul]
      · rw [sel_zero _ _ _ _ (by omega) (by omega) (by omega) (by omega), mul_zero]
      · rw [sel_zero _ _ _ _ (by omega) (by omega) (by omega) (by omega), mul_zero]
      · rw [ite_eq_right (by omega), zero_mul]
      · rw [sel_zero _ _ _ _ (by omega) (by omega) (by omega) (by omega), mul_zero]
      · rw [sel_zero _ _ _ _ (by omega) (by omega) (by omega) (by omega), mul_zero]
    rw [Finset.sum_eq_zero hz, add_zero]
    have := ZMod.val_lt (oracleBitX n p Uin a)
    exact Int.emod_eq_of_lt (by positivity) (by omega)
  · -- the column tags
    push Not at hA
    obtain ⟨hA1, h6, h7, hA4, h2', h3'⟩ := hA
    have hf : tauA n p a % 8 = 0 ∨ tauA n p a % 8 = 1 ∨ tauA n p a % 8 = 4 ∨
        tauA n p a % 8 = 5 := by omega
    rw [hτA] at hA1 hA4 hf
    set τ := vN n p b / (2 ^ n * cRTop n p) with hτdef
    have hlJ : τ / 8 ≤ J n := by
      have : τ / 8 < J n + 1 := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
      omega
    set c₀ := τ / 8 - 1 with hc₀
    have hc₀J : c₀ < J n := by omega
    -- the other selection words vanish
    have hz : ∀ c ∈ Finset.range (J n), c ≠ c₀ → G (selP4 n p W E1 c) = 0 := by
      intro c hc hne
      rw [hS c (Finset.mem_range.1 hc), hp1, ite_eq_right (by omega), zero_mul]
    rw [Finset.sum_eq_single c₀ hz (fun h => absurd (Finset.mem_range.2 hc₀J) h)]
    rw [hS c₀ hc₀J, hp1, ite_eq_left (by push_cast; omega), one_mul, hp2]
    -- the oracle bit
    have hτ' : τ < (J n + 1) * 8 := by omega
    unfold oracleBitX oracleOutX oracleN
    dsimp only
    rw [← hvN, dite_eq_left hτ']
    set t : Fin (J n + 1) × Fin 8 := Enum.equiv.symm ⟨τ, hτ'⟩ with ht
    obtain ⟨ht1, ht2⟩ := Enum.equiv_symm_prod (α := Fin (J n + 1)) (β := Fin 8) hτ'
    have ht1' : (t.1 : ℕ) = τ / 8 := ht1
    have ht2' : (t.2 : ℕ) = τ % 8 := ht2
    have hti : t.1 = Fin.ofNat (J n + 1) (c₀ + 1) := by
      apply Fin.ext
      rw [ht1', Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hk : ∀ (k : ℕ) (hk : k < 8), τ % 8 = k → t.2 = ⟨k, hk⟩ := fun k hk h => by
      apply Fin.ext; rw [ht2', h]
    have ht0145 : t.2 = 0 ∨ t.2 = 1 ∨ t.2 = 4 ∨ t.2 = 5 := by
      rcases hf with h | h | h | h
      · exact Or.inl (hk 0 (by norm_num) h)
      · exact Or.inr (Or.inl (hk 1 (by norm_num) h))
      · exact Or.inr (Or.inr (Or.inl (hk 4 (by norm_num) h)))
      · exact Or.inr (Or.inr (Or.inr (hk 5 (by norm_num) h)))
    obtain ⟨Uq', hch', hpath⟩ := desc b hti (J n) (by omega) le_rfl (bStart n p) _ hch
    have CB := col_block n p hR hW hWT hWC Uin U hU a hc₀J hch'
    rw [wordX_col Uin b hti ht0145 hpath]
    rcases hf with h | h | h | h
    · rw [colW_1 n p c₀ t.2 _ Uq' (Or.inl (hk 0 (by norm_num) h)), ht2', ← CB.1]
      exact sel_cancel1 _ _ _ _ (Or.inl h)
    · have hne : ¬ (t.2 = 0 ∨ t.2 = 4) := by
        rw [hk 1 (by norm_num) h]; decide
      rw [colW_2 n p c₀ t.2 _ Uq' hne, ht2', ← CB.2]
      exact sel_cancel2 _ _ _ _ (Or.inl h)
    · rw [colW_1 n p c₀ t.2 _ Uq' (Or.inr (hk 4 (by norm_num) h)), ht2', ← CB.1]
      exact sel_cancel1 _ _ _ _ (Or.inr h)
    · have hne : ¬ (t.2 = 0 ∨ t.2 = 4) := by
        rw [hk 5 (by norm_num) h]; decide
      rw [colW_2 n p c₀ t.2 _ Uq' hne, ht2', ← CB.2]
      exact sel_cancel2 _ _ _ _ (Or.inr h)

end Prm

end LinearQuerySynthesis
