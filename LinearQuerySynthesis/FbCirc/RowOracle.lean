/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.RowRange

/-!
# One oracle bit from a raw address, with the row records at every level

`Prm.oprog3 W E₁ U_in`: the program `oprog2` (permutation bits and terminal records), followed,
for every transition `i < J`, by a level block `Prm.lvB` — the frequency decoder `FqC.QPar.Dec`
on the grid digits of the encoder register of level `i + 1` decoded from the address, the row-word
block `RwC.RPar.Row` on the register number and the decoder outputs, and a selection word
`[τ/8 = i+1]([τ mod 8 = 2] (P₁ - out₂) + [τ mod 8 = 3] (P₂ - out₂))` (`out₂` the output word of
`oprog2`) — and a final word `(out₂ + Σ_i sel_i) mod 2`.

* `oprog3_ok`: the program reads only earlier words.
* `FN_eq_rF`: the floors computed by the row-word block from the decoder outputs are the floors of
  the row records `rowRecsQ` of the encoder register (both the accepted case, via
  `RowS.flI_good`, and the fallback, via `RowS.flI_bad`).
* **`LvIn.sel_val`, `LvIn.par1`, `LvIn.par2`**: at a fixed point of a level block whose inputs
  hold the decoded address fields, the selection word is
  `[τ/8 = i+1]([τ mod 8 = 2] (P₁ - out₂) + [τ mod 8 = 3] (P₂ - out₂))` with `P₁ mod 2`,
  `P₂ mod 2` the parities of the complete row words of the register with the mask.
* **`oprog3_val`**: on every address whose tag is out of range, has field `6` or `7`, is of level
  `0`, or is a row tag (field `2` or `3`) of any level, the output word of `oprog3` is the oracle
  bit `oracleBitX U_in a`.
-/

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-! ### The parameters of the level blocks -/

/-- The numerator bound of the frequency decoders: `2^{K₁ + 2K_M} ≥ (2L+2) P²`. -/
def aQ : ℕ := K₁ n p + 2 * KM n p

/-- The frequency decoder of transition `i` (the labels `Fin s_{i+1}`). -/
def qP (W i : ℕ) : FqC.QPar where
  W := W
  s := s n (i + 1)
  L := L n p
  P := P n p
  KM := KM n p
  A := aQ n p

/-- The bound of the words of the row-word blocks. -/
def aR : ℕ := Aw n p + K₁ n p + K₂ n p + Kh n p + bF n p

/-- The shift of the divisions of the row-word blocks. -/
def tR : ℕ := 2 * aR n p + 2

/-- The row-word block of transition `i`. -/
def rP (W i : ℕ) : RwC.RPar where
  W := W
  k := dimL n i
  s := s n (i + 1)
  L := L n p
  qQ := qQ n p
  B := B n p
  K₁ := K₁ n p
  K₂ := K₂ n p
  Kh := Kh n p
  bF := bF n p
  cWB := cWB n p
  cWc := cWc n p
  cMA := cMA n p i
  tD := tR n p

/-- The offset of the row-word block in the level block. -/
abbrev oRw (i : ℕ) : ℕ := (qP n p 0 i).nQ

/-- The number of words of the level block. -/
abbrev nLv (i : ℕ) : ℕ := (qP n p 0 i).nQ + (rP n p 0 i).nRow + 1

/-- The selection word of transition `i` (the row block at `o'`): the parity of the row word of
the tag minus the output word of `oprog2`, at the row tags of level `i + 1`. -/
def selE (W E1 i o' : ℕ) : WExp :=
  mul (eqW W (var (dT1 n p)) (cst ((i + 1 : ℕ) : ℤ)))
    (add (mul (eqW W (var (dT2 n p)) (cst 2))
        (sub (var ((rP n p W i).oP o')) (var (outPos2 n p W E1))))
      (mul (eqW W (var (dT2 n p)) (cst 3))
        (sub (var ((rP n p W i).oP o' + 1)) (var (outPos2 n p W E1)))))

/-- **The level block of transition `i`** at `o`: the frequency decoder on the grid digits, the
row-word block on the register number and the decoder outputs, and the selection word. -/
def lvB (W E1 i o : ℕ) : List WExp :=
  (qP n p W i).Dec (dL n p i 6) o ++
    (rP n p W i).Row (dL n p i 2) o (o + (qP n p W i).oFin) (o + (qP n p W i).oFin + s n (i + 1))
      (o + oRw n p i) ++
    [selE n p W E1 i (o + oRw n p i)]

/-- The start of the level block of transition `i` relative to the first. -/
def oLv : ℕ → ℕ
  | 0 => 0
  | i + 1 => oLv i + nLv n p i

/-- The level blocks of the transitions below `i`. -/
def rowsP (W E1 o : ℕ) : ℕ → List WExp
  | 0 => []
  | i + 1 => rowsP W E1 o i ++ lvB n p W E1 i (o + oLv n p i)

/-- The start of the level blocks. -/
abbrev oR3 (W E1 : ℕ) : ℕ := outPos2 n p W E1 + 1

/-- The position of the selection word of transition `i`. -/
abbrev selP (W E1 i : ℕ) : ℕ := oR3 n p W E1 + oLv n p i + (nLv n p i - 1)

/-- The sum `out₂ + Σ_i sel_i`. -/
def xE (W E1 : ℕ) : WExp :=
  add (var (outPos2 n p W E1)) (sumE ((List.range (J n)).map fun i => var (selP n p W E1 i)))

/-- The final word `(out₂ + Σ_i sel_i) mod 2`. -/
def fin3E (W E1 : ℕ) : WExp := sub (xE n p W E1) (mul (cst 2) (sar (xE n p W E1) 1))

/-- **The program of one oracle bit with the terminal records and the row records.** -/
def oprog3 (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : List WExp :=
  oprog2 n p W E1 Uin ++ rowsP n p W E1 (oR3 n p W E1) (J n) ++ [fin3E n p W E1]

/-- The position of the output word. -/
abbrev outPos3 (W E1 : ℕ) : ℕ := oR3 n p W E1 + oLv n p (J n)

/-! ### Lengths -/

theorem nQ_eq (W i : ℕ) : (qP n p W i).nQ = (qP n p 0 i).nQ := rfl
theorem nRow_eq (W i : ℕ) : (rP n p W i).nRow = (rP n p 0 i).nRow := rfl
theorem oFin_eq (W i : ℕ) : (qP n p W i).oFin = (qP n p 0 i).oFin := rfl

theorem lvB_length (W E1 i o : ℕ) : (lvB n p W E1 i o).length = nLv n p i := by
  simp only [lvB, List.length_append, FqC.QPar.Dec_length, RwC.RPar.Row_length,
    List.length_singleton]
  rfl

theorem rowsP_length (W E1 o : ℕ) : ∀ i, (rowsP n p W E1 o i).length = oLv n p i
  | 0 => rfl
  | i + 1 => by
    simp only [rowsP, List.length_append, rowsP_length W E1 o i, lvB_length, oLv]

theorem oLv_mono : ∀ {i j : ℕ}, i ≤ j → oLv n p i ≤ oLv n p j
  | i, 0, h => by rw [Nat.le_zero.1 h]
  | i, j + 1, h => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := oLv_mono (i := i) (j := j) (by omega)
      simp only [oLv]; omega
    · rw [show i = j + 1 by omega]

theorem nLv_pos (i : ℕ) : 1 ≤ nLv n p i := by unfold nLv; omega

theorem oprog3_length (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    (oprog3 n p W E1 Uin).length = (oprog2 n p W E1 Uin).length + oLv n p (J n) + 1 := by
  simp only [oprog3, List.length_append, rowsP_length, List.length_singleton]

theorem oR3_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    oR3 n p W E1 = widthX n p + (oprog2 n p W E1 Uin).length := by
  rw [oprog2_length]; unfold oR3 outPos2 oT2; omega

theorem outPos3_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    outPos3 n p W E1 = widthX n p + (oprog3 n p W E1 Uin).length - 1 := by
  rw [oprog3_length, outPos3, oR3_eq n p W E1 Uin]; omega

/-! ### Well-formedness -/

/-- The address-decoder words of transition `i < J` lie below the terminal block. -/
theorem dL_lt (W E1 : ℕ) {i k : ℕ} (hi : i < J n) (hk : k < LW n p) :
    dL n p i k < oT2 n p W E1 := by
  have h : (i + 1) * LW n p ≤ J n * LW n p := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at h
  unfold dL oT2 nDec; omega

theorem dT_lt (W E1 : ℕ) : dT1 n p < oT2 n p W E1 ∧ dT2 n p < oT2 n p W E1 := by
  unfold dT1 dT2 oT2 nDec; omega

theorem selE_vars (W E1 i o' t : ℕ) (h1 : dT1 n p < t) (h2 : dT2 n p < t)
    (h3 : (rP n p W i).oP o' + 1 < t) (h4 : outPos2 n p W E1 < t) :
    (selE n p W E1 i o').VarsLt t := by
  simp only [selE, eqW, geZ, VarsLt, and_true, true_and]
  omega

/-- **A level block is a let-program** at a start above the decoder. -/
theorem lvB_ok (W E1 : ℕ) {i o : ℕ} (hi : i < J n) (ho : oR3 n p W E1 ≤ o) :
    LetsOK (lvB n p W E1 i o) o := by
  have ho' : oT2 n p W E1 ≤ o := by unfold oR3 outPos2 at ho; omega
  have hL6 : dL n p i 6 + L n p < oT2 n p W E1 := by
    have := dL_lt n p W E1 hi (k := 6 + L n p) (by unfold LW; omega)
    unfold dL at this ⊢; omega
  have h2 := dL_lt n p W E1 hi (k := 2) (by unfold LW; omega)
  obtain ⟨t1, t2⟩ := dT_lt n p W E1
  have hK : K₁ n p + K₂ n p + Kh n p + bF n p ≤ oT2 n p W E1 := by
    unfold oT2 widthX Kx; omega
  have hnQ : (qP n p W i).nQ = (qP n p W i).oFin + s n (i + 1) + 1 := by
    simp only [FqC.QPar.nQ, FqC.QPar.oFin]; rfl
  unfold lvB
  refine LetsOK_append (LetsOK_append ((qP n p W i).Dec_ok (by simp only [qP]; omega)) ?_) ?_
  · rw [FqC.QPar.Dec_length]
    refine FPar.letsOK_eq ((rP n p W i).Row_ok (pq := dL n p i 2) (pm := o)
      (pu := o + (qP n p W i).oFin) (pok := o + (qP n p W i).oFin + s n (i + 1))
      (o := o + oRw n p i) (by unfold oRw; omega) (by unfold oRw; rw [← nQ_eq n p W]; omega)
      (by simp only [rP]; unfold oRw; rw [← nQ_eq n p W]; omega)
      (by unfold oRw; rw [← nQ_eq n p W]; omega) (by simp only [rP]; omega)
      (by show 1 ≤ bF n p; unfold bF; omega)) ?_
    rfl
  · rw [List.length_append, FqC.QPar.Dec_length, RwC.RPar.Row_length]
    intro j hj
    simp only [List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [List.getElem_singleton]
    have hP : (rP n p W i).oP (o + oRw n p i) + 1 <
        o + ((qP n p W i).nQ + (rP n p W i).nRow) + 0 := by
      simp only [RwC.RPar.oP, RwC.RPar.oG2, RwC.RPar.oG1, RwC.RPar.nRow, oRw]
      rw [nQ_eq n p W]; omega
    exact selE_vars n p W E1 i _ _ (by omega) (by omega) hP (by unfold oR3 at ho; omega)

/-- The level blocks below `i ≤ J` are a let-program. -/
theorem rowsP_ok (W E1 : ℕ) {o : ℕ} (ho : oR3 n p W E1 ≤ o) :
    ∀ i ≤ J n, LetsOK (rowsP n p W E1 o i) o
  | 0, _ => fun j hj => absurd hj (by simp [rowsP])
  | i + 1, hi => by
    simp only [rowsP]
    refine LetsOK_append (rowsP_ok W E1 ho i (by omega)) ?_
    rw [rowsP_length]
    exact lvB_ok n p W E1 (by omega) (by omega)

/-- **The program reads only earlier words.** -/
theorem oprog3_ok (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    LetsOK (oprog3 n p W E1 Uin) (widthX n p) := by
  unfold oprog3
  refine LetsOK_append (LetsOK_append (oprog2_ok n p W E1 Uin) ?_) ?_
  · rw [← oR3_eq n p W E1 Uin]
    exact rowsP_ok n p W E1 le_rfl (J n) le_rfl
  · rw [List.length_append, rowsP_length, ← Nat.add_assoc, ← oR3_eq n p W E1 Uin]
    intro j hj
    simp only [List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [List.getElem_singleton, fin3E, xE, VarsLt]
    have hs : (sumE ((List.range (J n)).map fun i => var (selP n p W E1 i))).VarsLt
        (oR3 n p W E1 + oLv n p (J n) + 0) := by
      refine varsLt_sumE _ fun e he => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
      have hi' := List.mem_range.1 hi
      have h1 := oLv_mono n p (show i + 1 ≤ J n by omega)
      have h2 := nLv_pos n p i
      show selP n p W E1 i < _
      simp only [oLv] at h1
      unfold selP; omega
    have ho : outPos2 n p W E1 < oR3 n p W E1 + oLv n p (J n) + 0 := by unfold oR3; omega
    exact ⟨⟨ho, hs⟩, trivial, ⟨ho, hs⟩⟩

/-! ### Facts on the parameters -/

theorem L_lt_M : L n p < M n p := by have := (ok n p).hLM; omega

theorem P_le_M : P n p ≤ M n p := by
  have h1 := (ok n p).hM
  have h2 := (ok n p).hL1
  have : P n p - 1 ≤ L n p * (P n p - 1) := Nat.le_mul_of_pos_left _ (by omega)
  have := (ok n p).hP.two_le
  omega

theorem two_le_P : 2 ≤ P n p := (ok n p).hP.two_le

theorem s_le_N {i : ℕ} (hi : i < J n) : s n (i + 1) ≤ 2 ^ n := by
  have h1 := (ok n 0).hstep i hi
  have h2 := dimL_le_top n (c := i + 1) (by omega)
  rw [h1.2]
  exact (Nat.div_le_self _ _).trans h2

theorem s_le_P {i : ℕ} (hi : i < J n) : s n (i + 1) ≤ P n p := by
  have := s_le_N n hi; have := (ok n p).hNP; omega

theorem X_eq (i : ℕ) : dimL n i + s n (i + 1) = dimL n (i + 1) := rfl

/-- The labels of the row records and one more fit in the label width. -/
theorem X_le_K1 {i : ℕ} (hi : i < J n) : dimL n i + s n (i + 1) + L n p + 1 ≤ 2 ^ K₁ n p := by
  rw [X_eq]
  have h1 := dimL_le_top n (c := i + 1) (by omega)
  have h2 := (ok n p).hK
  have h3 := (ok n p).hL1
  have h4 : 2 * 2 ^ n + 2 * L n p ≤ 2 * (L n p + 1) * 2 ^ n := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    nlinarith
  omega

theorem L2_le_K1 : 2 * L n p + 2 ≤ 2 ^ K₁ n p := by
  have h2 := (ok n p).hK
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have : 2 * (L n p + 1) ≤ 2 * (L n p + 1) * 2 ^ n := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem Q2_le_K2 : Q n p + 2 ≤ 2 ^ K₂ n p := by
  have h := (ok n p).hrec
  have hB : 0 < B n p := NeZero.pos _
  have hQ : 0 < Q n p := NeZero.pos _
  have : (Q n p + 1) * (Q n p + 1) ≤ (Q n p + 1) * (Q n p + 1) * B n p :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

theorem BQ_le_K2 : B n p * ((Q n p + 1) * (Q n p + 1)) ≤ 2 ^ K₂ n p := by
  have h := (ok n p).hrec
  rw [Nat.mul_comm]; exact h

theorem cE_split (i : ℕ) : cE n p i = Enum.card (TgR (L n p) (s n (i + 1)) (Fin (dimL n i))) *
    (cGrid n p * (cWB n p * cWc n p * cMA n p i)) := by
  simp only [cE, cGrid, cWB, cWc, cMA, ERg, EncReg, Enum.card_prod]; ring

theorem cLow_eq (i : ℕ) : cLow n p i = cWB n p * cWc n p * cMA n p i := rfl

theorem cMA_eq (i : ℕ) : cMA n p i = (L n p + 1) * dimL n i := rfl

theorem cLow_le_cE (i : ℕ) : cWB n p * cWc n p * cMA n p i ≤ cE n p i := by
  rw [← cLow_eq]; exact cLow_le n p i

theorem low_facts (i : ℕ) : 0 < cWB n p ∧ 0 < cWc n p ∧ 0 < cMA n p i ∧
    cWB n p ≤ cE n p i ∧ cWc n p ≤ cE n p i ∧ cMA n p i ≤ cE n p i := by
  have h := cLow_pos n p i
  rw [cLow_eq] at h
  have h1 : 0 < cWB n p := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right h)
  have h2 : 0 < cWc n p := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h)
  have h3 : 0 < cMA n p i := Nat.pos_of_mul_pos_left h
  have hl := cLow_le_cE n p i
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · calc cWB n p = cWB n p * 1 * 1 := by ring
      _ ≤ cWB n p * cWc n p * cMA n p i := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2) h3
      _ ≤ _ := hl
  · calc cWc n p = 1 * cWc n p * 1 := by ring
      _ ≤ cWB n p * cWc n p * cMA n p i := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h3
      _ ≤ _ := hl
  · calc cMA n p i = 1 * 1 * cMA n p i := by ring
      _ ≤ cWB n p * cWc n p * cMA n p i := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl
      _ ≤ _ := hl

theorem M_le_cE (i : ℕ) : M n p ≤ cE n p i := by
  rw [cE_split]
  have h1 : 1 ≤ Enum.card (TgR (L n p) (s n (i + 1)) (Fin (dimL n i))) := by
    show 1 ≤ dimL n i + s n (i + 1) + L n p
    have := dimR_pos (s n) (ok n p).hd0 i; simp only [dimL] at *; omega
  have h2 : M n p ≤ cGrid n p := by
    rw [cGrid_eq]
    exact Nat.le_self_pow (by omega) _
  have h3 := cLow_pos n p i
  rw [cLow_eq] at h3
  calc M n p = 1 * (M n p * 1) := by ring
    _ ≤ _ := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)

theorem aR_ge : Aw n p ≤ aR n p ∧ K₁ n p + K₂ n p ≤ aR n p ∧
    K₁ n p + K₂ n p + Kh n p + bF n p ≤ aR n p := by
  unfold aR; omega

/-! ### The floors of the row-word block are those of the row records -/

variable {n p}

theorem sum_mem_card {s : ℕ} (μ : Multiset (Fin s)) {u : ℕ → ℕ}
    (hu : ∀ j (hj : j < s), u j = if (⟨j, hj⟩ : Fin s) ∈ μ then 1 else 0) :
    ∑ j ∈ Finset.range s, u j = μ.toFinset.card := by
  rw [Finset.sum_range (fun j => u j)]
  have e : ∀ j : Fin s, u j = if j ∈ μ then 1 else 0 := fun j => by rw [hu j j.2]
  simp only [e, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext j; simp

/-- **The floors computed from the decoder outputs are the floors of the row records**: in the
accepted case `F_x = ⌊Q C_x / m⌋` (`RowS.flI_good`), else `F_x = Q [x > a]` (`RowS.flI_bad`). -/
theorem FN_eq_rF (W : ℕ) {i : ℕ} (b : ℕ → ℕ) {uN : ℕ → ℕ} {m₀ okN : ℕ}
    (hm0 : m₀ = ((-(yOf n p b i).2.1.1.1).1).val)
    (hok : okN = if (decodeQ (s := s n (i + 1)) (P n p) (-(yOf n p b i).2.1.1.1)).isSome then 1
      else 0)
    (hu : ∀ μ, decodeQ (s := s n (i + 1)) (P n p) (-(yOf n p b i).2.1.1.1) = some μ →
      ∀ j (hj : j < s n (i + 1)), uN j = if (⟨j, hj⟩ : Fin (s n (i + 1))) ∈ μ then 1 else 0)
    (x : ℕ) :
    RwC.RPar.FN (rP n p W i) (qOf n p b i) m₀ okN uN x = rF n p (yOf n p b i) x := by
  have hq : qOf n p b i < cE n p i := Nat.mod_lt _ (cE_pos n p i)
  obtain ⟨e1, e2, -, -⟩ := row_reg n p hq
  have hy : yOf n p b i = Enum.equiv.symm ⟨qOf n p b i, hq⟩ := rfl
  rw [← hy] at e1 e2
  set y := yOf n p b i with hydef
  set R := rP n p W i with hR
  set q := qOf n p b i with hqdef
  have em : ((y.2.1.1.2.1 : Fin (L n p + 1)) : ℕ) = RwC.RPar.mN R q := e1
  have ea : ((y.2.1.1.2.2 : Fin (dimL n i)) : ℕ) = RwC.RPar.aN R q := e2
  have hmL : RwC.RPar.mN R q ≤ L n p := by rw [← em]; have := (y.2.1.1.2.1).2; omega
  show RwC.RPar.FN R q m₀ okN uN x =
    RowS.flI (Q n p) (rowMassQ (s := s n (i + 1)) (P n p) y.2.1.1) x
  -- the fallback
  have hbadv : RowS.Bad (s := s n (i + 1)) (P n p) y.2.1.1 → RwC.RPar.gdN R q m₀ okN = 0 →
      RwC.RPar.FN R q m₀ okN uN x =
        RowS.flI (Q n p) (rowMassQ (s := s n (i + 1)) (P n p) y.2.1.1) x := by
    intro hbad hg
    unfold RwC.RPar.FN
    rw [ite_eq_right (by omega), RowS.flI_bad (P n p) hbad, ← ea]
    by_cases hx : ((y.2.1.1.2.2 : Fin (dimL n i)) : ℕ) < x
    · rw [ite_eq_left (by omega), ite_eq_left hx]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right hx]
  rcases hdec : decodeQ (s := s n (i + 1)) (P n p) (-y.2.1.1.1) with _ | μ
  · have hok0 : okN = 0 := by simp [hok, hdec]
    refine hbadv (fun μ h => ?_) (by unfold RwC.RPar.gdN; rw [ite_eq_right (by omega)])
    have := h.1
    rw [hdec] at this
    cases this
  · have hok1 : okN = 1 := by simp [hok, hdec]
    have hcard : Multiset.card μ = ((-y.2.1.1.1).1).val := card_of_decodeQ (P n p) (L_lt_M n p) hdec
    by_cases hgd : 1 ≤ RwC.RPar.mN R q ∧ m₀ = RwC.RPar.mN R q
    · have hg : RwC.RPar.gdN R q m₀ okN = 1 := by
        unfold RwC.RPar.gdN; rw [ite_eq_left ⟨hok1, hgd⟩]
      have hgood : RowS.Good (s := s n (i + 1)) (P n p) y.2.1.1 μ :=
        ⟨hdec, by rw [em]; omega, by rw [hcard, ← hm0, em]; exact hgd.2⟩
      unfold RwC.RPar.FN
      rw [ite_eq_left hg, RowS.flI_good (P n p) hgood, em]
      congr 2
      -- the prefix counts are the counts of the selected labels
      have hc : RwC.RPar.cN R uN = μ.toFinset.card := sum_mem_card μ (hu μ hdec)
      have hcm : μ.toFinset.card ≤ RwC.RPar.mN R q := by
        have := Multiset.toFinset_card_le μ
        rw [hcard, ← hm0, hgd.2] at this; exact this
      unfold RwC.RPar.CN RowS.CI
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold RwC.RPar.selN RowS.gI
      have hk : R.k = dimL n i := rfl
      have hs : R.s = s n (i + 1) := rfl
      rw [hc]
      simp only [hk, hs]
      generalize RwC.RPar.mN R q = mv at hcm hmL ⊢
      by_cases c1 : j < dimL n i
      · rw [ite_eq_left c1, dite_eq_left c1]
      rw [ite_eq_right c1, dite_eq_right c1]
      by_cases c2 : j < dimL n i + s n (i + 1)
      · rw [ite_eq_left c2, dite_eq_left c2, hu μ hdec (j - dimL n i) (by omega)]
      rw [ite_eq_right c2, dite_eq_right c2]
      by_cases c3 : j < dimL n i + s n (i + 1) + L n p
      · rw [ite_eq_left c3]
        by_cases c4 : j - (dimL n i + s n (i + 1)) < mv - μ.toFinset.card
        · rw [ite_eq_left c4, ite_eq_left (by push_cast; omega)]
        · rw [ite_eq_right c4, ite_eq_right (by push_cast; omega)]
      · rw [ite_eq_right c3, ite_eq_right (by push_cast; omega)]
    · have hg0 : RwC.RPar.gdN R q m₀ okN = 0 := by
        unfold RwC.RPar.gdN
        rw [ite_eq_right]
        intro h
        exact hgd h.2
      refine hbadv (fun μ' h => ?_) hg0
      obtain ⟨h1, h2, h3⟩ := h
      rw [hdec] at h1
      cases h1
      apply hgd
      have e3 : m₀ = Multiset.card μ := by rw [hm0, hcard]
      rw [e3, h3, em]
      exact ⟨by rw [← em]; omega, rfl⟩

/-! ### The level blocks along an address -/

variable (n p) in
/-- The word-size conditions of the level blocks. -/
def RowW (W : ℕ) : Prop :=
  2 * aQ n p + Nat.clog 2 (P n p) + 4 < W - 1 ∧
  25 * (aQ n p + Nat.clog 2 (P n p)) < W - 1 ∧
  3 * GtC.Ks (qQ n p) (bF n p) + (GtC.pF (bF n p) + 3) * (bF n p + 1) + 8 < W - 1 ∧
  tR n p * (11 * L n p + 26) < W - 1

/-- `AllIn` gives the range of the value. -/
theorem allIn_inRange {W : ℕ} {v : ℕ → ℤ} : ∀ {e : WExp}, e.AllIn W v → InRange W (e.eval v)
  | WExp.var _, h => h
  | WExp.cst _, h => h
  | WExp.add _ _, h => h.2.2
  | WExp.sub _ _, h => h.2.2
  | WExp.mul _ _, h => h.2.2
  | WExp.sar _ _, h => h.2

/-- A comparison word in range is `0` or `1`. -/
theorem geZ_01 {W : ℕ} {G : ℕ → ℤ} {e : WExp} (h : (geZ W e).AllIn W G) :
    (geZ W e).eval G = 0 ∨ (geZ W e).eval G = 1 := by
  have he : e.AllIn W G := h.2.1.1
  rw [eval_geZ G e (allIn_inRange he)]
  split_ifs <;> simp

/-- The masked bit sums are at most the number of bits. -/
theorem bsum_natAbs_le {G : ℕ → ℤ} {v pp K : ℕ} (hm : ∀ m < K, G (pp + m) = 0 ∨ G (pp + m) = 1) :
    (TmC.TPar.bsum G v pp K).natAbs ≤ K := by
  unfold TmC.TPar.bsum
  have h : ∀ m ∈ Finset.range K, |((v / 2 ^ m % 2 : ℕ) : ℤ) * G (pp + m)| ≤ 1 := by
    intro m hm'
    have hm'' := Finset.mem_range.1 hm'
    have hb := Nat.mod_lt (v / 2 ^ m) (show 0 < 2 by norm_num)
    have h0 : (0 : ℤ) ≤ ((v / 2 ^ m % 2 : ℕ) : ℤ) := by positivity
    have h1 : ((v / 2 ^ m % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (by omega : v / 2 ^ m % 2 ≤ 1)
    rcases hm m hm'' with h | h
    · rw [h, mul_zero, abs_zero]; norm_num
    · rw [h, mul_one, abs_of_nonneg h0]; exact h1
  have := Finset.abs_sum_le_sum_abs (fun m => ((v / 2 ^ m % 2 : ℕ) : ℤ) * G (pp + m))
    (Finset.range K)
  have h2 := Finset.sum_le_sum h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  have h3 : |∑ m ∈ Finset.range K, ((v / 2 ^ m % 2 : ℕ) : ℤ) * G (pp + m)| ≤ K := le_trans this h2
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  omega

variable (n p) in
theorem aR_pow : 2 ^ Aw n p ≤ 2 ^ aR n p := Nat.pow_le_pow_right (by norm_num) (aR_ge n p).1

variable (n p) in
/-- The inputs of the level block of transition `i` at `o` along the address bits `b`: a fixed
point whose decoder words hold the register number and the grid digits of the encoder register
of the address, the tag fields and the mask `y`. -/
structure LvIn (W E1 i o : ℕ) (G : ℕ → ℤ) (b : ℕ → ℕ)
    (y : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) → ZMod 2) : Prop where
  hi : i < J n
  fix : IsFix (lvB n p W E1 i o) G o
  hq : G (dL n p i 2) = ((qOf n p b i : ℕ) : ℤ)
  hqA : qOf n p b i < 2 ^ Aw n p
  hz0 : G (dL n p i 6) = ((((yOf n p b i).2.1.1.1).1.val : ℕ) : ℤ)
  hzl : ∀ l (hl : l < L n p),
    G (dL n p i (7 + l)) = (((((yOf n p b i).2.1.1.1).2 ⟨l, hl⟩).val : ℕ) : ℤ)
  hτ1 : 0 ≤ G (dT1 n p) ∧ G (dT1 n p) ≤ 2 ^ Aw n p
  hτ2 : 0 ≤ G (dT2 n p) ∧ G (dT2 n p) ≤ 2 ^ Aw n p
  hmask : ∀ (m : ℕ) (hm : m < K₁ n p + (K₂ n p + (Kh n p + bF n p))), G m = ((y ⟨m, hm⟩).val : ℤ)
  hout : G (outPos2 n p W E1) = 0 ∨ G (outPos2 n p W E1) = 1
  hW : RowW n p W

namespace LvIn

variable {W E1 i o : ℕ} {G : ℕ → ℤ} {b : ℕ → ℕ}
  {y : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) → ZMod 2} (S : LvIn n p W E1 i o G b y)
include S

/-- The grid point of the encoder register. -/
abbrev wG (_S : LvIn n p W E1 i o G b y) : Grid (M n p) (L n p) := (yOf n p b i).2.1.1.1

theorem fixD : IsFix ((qP n p W i).Dec (dL n p i 6) o) G o := S.fix.left.left

theorem fixR : IsFix ((rP n p W i).Row (dL n p i 2) o (o + (qP n p W i).oFin)
    (o + (qP n p W i).oFin + s n (i + 1)) (o + oRw n p i)) G (o + oRw n p i) := by
  have := S.fix.left.right
  rw [FqC.QPar.Dec_length] at this
  exact IsFix.congr_t this rfl

/-- **The frequency decoder's inputs.** -/
theorem qIn : (qP n p W i).QIn (dL n p i 6) o G where
  fix := S.fixD
  hz := fun c hc => by
    have hM : (qP n p W i).M = M n p := rfl
    rw [hM]
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · subst h0
      rw [Nat.add_zero, S.hz0]
      have := ZMod.val_lt ((yOf n p b i).2.1.1.1).1
      exact ⟨by positivity, by exact_mod_cast this⟩
    · have hl : c - 1 < L n p := by simp only [qP] at hc; omega
      rw [show dL n p i 6 + c = dL n p i (7 + (c - 1)) by unfold dL; omega, S.hzl _ hl]
      have := ZMod.val_lt (((yOf n p b i).2.1.1.1).2 ⟨c - 1, hl⟩)
      exact ⟨by positivity, by exact_mod_cast this⟩
  hP := two_le_P n p
  hPM := P_le_M n p
  hA1 := by
    show (L n p + 2) * 2 ^ KM n p ≤ 2 ^ (K₁ n p + 2 * KM n p)
    have h1 := L2_le_K1 n p
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
  hA2 := by
    show (2 * L n p + 2) * P n p * P n p ≤ 2 ^ (K₁ n p + 2 * KM n p)
    have h1 := L2_le_K1 n p
    have h2 := P_le_M n p
    rw [pow_add, show 2 * KM n p = KM n p + KM n p by ring, pow_add, Nat.mul_assoc]
    exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2)
  hW := S.hW.1

theorem sP : (qP n p W i).s ≤ (qP n p W i).P := s_le_P n p S.hi

theorem hWd : 25 * (qP n p W i).tq < (qP n p W i).W - 1 := S.hW.2.1

/-- The decoder words are in range. -/
theorem dec_allIn : ∀ ex ∈ (qP n p W i).Dec (dL n p i 6) o, ex.AllIn W G :=
  S.qIn.Dec_allIn S.sP S.hWd

/-- The membership words are `0` or `1`. -/
theorem u01 {j : ℕ} (hj : j < s n (i + 1)) :
    G (o + (qP n p W i).oFin + j) = 0 ∨ G (o + (qP n p W i).oFin + j) = 1 := by
  set R := qP n p W i
  have hu : R.oFin + j < R.nQ := by simp only [FqC.QPar.nQ, FqC.QPar.oFin, R, qP] at *; omega
  have hA := S.dec_allIn _ (List.mem_ofFn.2 ⟨⟨R.oFin + j, hu⟩, rfl⟩)
  have hv := S.qIn.atQ hu
  rw [← Nat.add_assoc] at hv
  rw [hv]
  have e : R.qE (dL n p i 6) o (R.oFin + j) = R.finE o j := by
    unfold FqC.QPar.qE
    rw [ite_eq_right (by simp only [FqC.QPar.nS0, FqC.QPar.oFin]; omega),
      ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have e2 : R.finE o j = geZ R.W (sub (sumE ((List.range R.L).map fun r =>
      var (R.rb o r + R.oCd + j * R.nC + R.L + 3))) (cst 1)) := by
    unfold FqC.QPar.finE; rw [ite_eq_left (by simp only [R, qP]; omega)]
  simp only at hA
  rw [e, e2] at hA ⊢
  exact geZ_01 hA

/-- The degree, the acceptance and the memberships from the decoder. -/
theorem dec : G o = ((((-(S.wG)).1).val : ℕ) : ℤ) ∧
    G (o + (qP n p W i).oFin + s n (i + 1)) =
      (if (decodeQ (s := s n (i + 1)) (P n p) (-(S.wG))).isSome then 1 else 0) ∧
    ∀ μ, decodeQ (s := s n (i + 1)) (P n p) (-(S.wG)) = some μ → ∀ j (hj : j < s n (i + 1)),
      G (o + (qP n p W i).oFin + j) = if (⟨j, hj⟩ : Fin (s n (i + 1))) ∈ μ then 1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := S.qIn.dec_spec (R := qP n p W i) S.wG S.hz0 fun l hl => by
    rw [show dL n p i 6 + 1 + l = dL n p i (7 + l) by unfold dL; omega]
    exact S.hzl l hl
  refine ⟨h1, ?_, fun μ hμ j hj => h3 μ hμ j hj⟩
  have h2' : G (o + (qP n p W i).oFin + s n (i + 1)) = _ := h2
  rw [h2']
  split
  · next val heq =>
    have heq' : decodeQ (s := s n (i + 1)) (P n p) (-(S.wG)) = some val := heq
    rw [heq']; rfl
  · next heq =>
    have heq' : decodeQ (s := s n (i + 1)) (P n p) (-(S.wG)) = none := heq
    rw [heq']; rfl

/-- The memberships as natural numbers. -/
def uN (_S : LvIn n p W E1 i o G b y) (j : ℕ) : ℕ := (G (o + (qP n p W i).oFin + j)).toNat

/-- The acceptance as a natural number. -/
def okN (S : LvIn n p W E1 i o G b y) : ℕ :=
  if (decodeQ (s := s n (i + 1)) (P n p) (-(S.wG))).isSome then 1 else 0

/-- The degree of the grid point. -/
abbrev m0 (S : LvIn n p W E1 i o G b y) : ℕ := ((-(S.wG)).1).val

theorem uN_val {j : ℕ} (hj : j < s n (i + 1)) :
    G (o + (qP n p W i).oFin + j) = (S.uN j : ℤ) ∧ S.uN j ≤ 1 := by
  unfold uN
  rcases S.u01 hj with h | h <;> rw [h] <;> simp

theorem okN_le : S.okN ≤ 1 := by unfold okN; split_ifs <;> omega

theorem okN_cast : ((S.okN : ℕ) : ℤ) =
    if (decodeQ (s := s n (i + 1)) (P n p) (-(S.wG))).isSome then 1 else 0 := by
  unfold okN; split_ifs <;> simp

/-- **The row-word block's inputs.** -/
theorem rIn : (rP n p W i).RIn (dL n p i 2) o (o + (qP n p W i).oFin)
    (o + (qP n p W i).oFin + s n (i + 1)) (o + oRw n p i) G (qOf n p b i) S.m0 (aR n p) S.uN
    S.okN where
  fix := S.fixR
  hq := S.hq
  hqA := S.hqA.trans_le (aR_pow n p)
  hm0 := S.dec.1
  hm0A := by
    have h1 := ZMod.val_lt (-(S.wG)).1
    have h2 := M_le_cE n p i
    have h3 := cE_le_Aw n p S.hi
    have h4 := aR_pow n p
    show ((-(S.wG)).1).val < 2 ^ aR n p
    omega
  hu := fun j hj => S.uN_val hj
  hok := ⟨S.dec.2.1.trans S.okN_cast.symm, S.okN_le⟩
  hcWB := by
    obtain ⟨h1, -, -, h4, -, -⟩ := low_facts n p i
    exact ⟨h1, (h4.trans (cE_le_Aw n p S.hi)).trans (aR_pow n p)⟩
  hcWc := by
    obtain ⟨-, h2, -, -, h5, -⟩ := low_facts n p i
    exact ⟨h2, (h5.trans (cE_le_Aw n p S.hi)).trans (aR_pow n p)⟩
  hcMA := by
    obtain ⟨-, -, h3, -, -, h6⟩ := low_facts n p i
    exact ⟨h3, (h6.trans (cE_le_Aw n p S.hi)).trans (aR_pow n p)⟩
  hcMA' := rfl
  hk := dimR_pos (s n) (ok n p).hd0 i
  hX := by
    show Q n p * (dimL n i + s n (i + 1) + L n p + 1) + (dimL n i + s n (i + 1) + L n p) +
      L n p + s n (i + 1) ≤ 2 ^ aR n p
    have h1 := X_le_K1 n p S.hi
    have h2 := Q2_le_K2 n p
    have h3 : 2 ^ K₁ n p * 2 ^ K₂ n p ≤ 2 ^ aR n p := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (aR_ge n p).2.1
    have h4 : (Q n p + 2) * (dimL n i + s n (i + 1) + L n p + 1) ≤ 2 ^ K₂ n p * 2 ^ K₁ n p :=
      Nat.mul_le_mul h2 h1
    nlinarith
  htD := by
    show 2 ^ aR n p * 2 ^ aR n p ≤ 2 ^ (2 * aR n p + 2)
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  hW := by
    have := S.hW.2.2.2
    show aR n p + 4 < W - 1
    have : aR n p + 4 ≤ tR n p * (11 * L n p + 26) := by
      unfold tR; nlinarith
    omega
  hbF := by show 1 ≤ bF n p; unfold bF; omega
  hWg := S.hW.2.2.1

/-- **The floors of the block are the floors of the row records.** -/
theorem FN_eq (x : ℕ) :
    RwC.RPar.FN (rP n p W i) (qOf n p b i) S.m0 S.okN S.uN x = rF n p (yOf n p b i) x :=
  FN_eq_rF W b rfl rfl (fun μ hμ j hj => by
    have := S.dec.2.2 μ hμ j hj
    unfold uN; rw [this]; split_ifs <;> rfl) x

/-- **The floors meet the conditions of valid row records** at the label whose interval holds
the offset. -/
theorem valid : ∃ x₁, (rP n p W i).Valid (qOf n p b i) S.m0 (aR n p) S.uN S.okN x₁ := by
  have hF := S.FN_eq
  have h0 : rF n p (yOf n p b i) 0 = 0 := RowS.flI_zero _ _
  have hXQ : rF n p (yOf n p b i) (rP n p W i).X = Q n p :=
    RowS.flI_card (s := s n (i + 1)) (P n p) (yOf n p b i).2.1.1 (Q n p)
  have hmono : Monotone (rF n p (yOf n p b i)) :=
    RowS.flI_mono (Q n p) (RowS.rowMass_nonneg (P n p) (yOf n p b i).2.1.1)
  have hoff : RwC.RPar.offN (rP n p W i) (qOf n p b i) < Q n p := Nat.mod_lt _ (NeZero.pos _)
  obtain ⟨x₁, hx₁, h1, h2⟩ := sel_exists h0 hXQ hoff
  refine ⟨x₁, hx₁, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hF, hF]
    constructor
    · intro h; exact sel_unique hmono h ⟨h1, h2⟩
    · rintro rfl; exact ⟨h1, h2⟩
  · rw [hF]; exact RowS.flI_le (P n p) (yOf n p b i).2.1.1 (Q n p) hx
  · rw [hF, hF]; exact hmono (Nat.le_succ _)
  · exact (BQ_le_K2 n p).trans (Nat.pow_le_pow_right (by norm_num) (by have := (aR_ge n p).2.1; omega))

/-- The mask bits are `0` or `1`. -/
theorem mask01 {pp K : ℕ} (h : pp + K ≤ K₁ n p + (K₂ n p + (Kh n p + bF n p))) :
    ∀ m < K, G (pp + m) = 0 ∨ G (pp + m) = 1 := fun m hm => by
  rw [S.hmask (pp + m) (by omega)]
  have := ZMod.val_lt (y ⟨pp + m, by omega⟩)
  omega

/-- The offset of the register. -/
theorem off_eq : (((yOf n p b i).2.2.1.2 : Fin (Q n p)) : ℕ) =
    RwC.RPar.offN (rP n p W i) (qOf n p b i) :=
  (row_reg n p (i := i) (q := qOf n p b i) (Nat.mod_lt _ (cE_pos n p i))).2.2.1

/-- The label of the second row word. -/
theorem x2_eq : RwC.RPar.x2N (rP n p W i) (qOf n p b i) =
    x₂ n p i (bitsNat (yOf n p b i).2.2.1.1.1) := by
  have e := (row_reg n p (i := i) (q := qOf n p b i) (Nat.mod_lt _ (cE_pos n p i))).2.2.2
  have e' : bitsNat (yOf n p b i).2.2.1.1.1 = RwC.RPar.NN (rP n p W i) (qOf n p b i) := by
    have hy : yOf n p b i = Enum.equiv.symm ⟨qOf n p b i, Nat.mod_lt _ (cE_pos n p i)⟩ := rfl
    rw [hy, e, ← pow_add]; rfl
  rw [e']
  have hk := dimR_pos (s n) (ok n p).hd0 i
  unfold RwC.RPar.x2N x₂
  have hX : (rP n p W i).X = dimL n i + s n (i + 1) + L n p := rfl
  rw [hX]
  split_ifs <;> first | rfl | omega

/-- **The parity of the first row word** is the parity of the complete first row word of the
encoder register with the mask. -/
theorem par1 : G ((rP n p W i).oP (o + oRw n p i)) % 2 =
    ((dot (gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p)
      (rowW n p i 2 (yOf n p b i))) y).val : ℤ) := by
  obtain ⟨x₁, V⟩ := S.valid
  have T := S.rIn
  have hF := S.FN_eq
  have hP := T.row1_parity V.hx₁ V.hsel (V.hFQ _ V.hx₁)
  have hsel := (V.hsel x₁ V.hx₁).2 rfl
  simp only [hF] at hP hsel
  have hx₁ : x₁ < Enum.card (TgR (L n p) (s n (i + 1)) (Fin (dimL n i))) := V.hx₁
  have hxe : ((Enum.equiv (Enum.equiv.symm ⟨x₁, hx₁⟩ : TgR (L n p) (s n (i + 1)) (Fin (dimL n i))) :
      Fin _) : ℕ) = x₁ := by rw [Equiv.apply_symm_apply]
  have h1 : rF n p (yOf n p b i) (Enum.equiv (Enum.equiv.symm ⟨x₁, hx₁⟩ :
      TgR (L n p) (s n (i + 1)) (Fin (dimL n i)))) ≤ (yOf n p b i).2.2.1.2 := by
    rw [hxe, S.off_eq]; exact hsel.1
  have h2 : ((yOf n p b i).2.2.1.2 : ℕ) < rF n p (yOf n p b i) ((Enum.equiv
      (Enum.equiv.symm ⟨x₁, hx₁⟩ : TgR (L n p) (s n (i + 1)) (Fin (dimL n i))) : ℕ) + 1) := by
    rw [hxe, S.off_eq]; exact hsel.2
  rw [gword_row2 n p (yOf n p b i) _ h1 h2, hxe, dot_four _ _ _ _ y G S.hmask, hP]
  rfl

/-- **The parity of the second row word.** -/
theorem par2 : G ((rP n p W i).oP (o + oRw n p i) + 1) % 2 =
    ((dot (gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p)
      (rowW n p i 3 (yOf n p b i))) y).val : ℤ) := by
  obtain ⟨x₁, V⟩ := S.valid
  have T := S.rIn
  have hF := S.FN_eq
  have hP := T.row2_parity V.hm2 (V.hFQ _ T.x2_lt)
  simp only [hF, S.x2_eq] at hP
  rw [gword_row3 n p (yOf n p b i), dot_four _ _ _ _ y G S.hmask, hP, bsum_zero, zero_add]
  rfl

/-- A masked sum of four fields is at most the mask width. -/
theorem bsum4 (v₁ v₂ v₃ v₄ : ℕ) :
    (TmC.TPar.bsum G v₁ 0 (K₁ n p) + TmC.TPar.bsum G v₂ (K₁ n p) (K₂ n p) +
      TmC.TPar.bsum G v₃ (K₁ n p + K₂ n p) (Kh n p) +
      TmC.TPar.bsum G v₄ (K₁ n p + K₂ n p + Kh n p) (bF n p)).natAbs ≤
      K₁ n p + K₂ n p + Kh n p + bF n p := by
  have h1 := bsum_natAbs_le (G := G) (v := v₁) (S.mask01 (pp := 0) (K := K₁ n p) (by omega))
  have h2 := bsum_natAbs_le (G := G) (v := v₂) (S.mask01 (pp := K₁ n p) (K := K₂ n p) (by omega))
  have h3 := bsum_natAbs_le (G := G) (v := v₃)
    (S.mask01 (pp := K₁ n p + K₂ n p) (K := Kh n p) (by omega))
  have h4 := bsum_natAbs_le (G := G) (v := v₄)
    (S.mask01 (pp := K₁ n p + K₂ n p + Kh n p) (K := bF n p) (by omega))
  have e1 := Int.natAbs_add_le (TmC.TPar.bsum G v₁ 0 (K₁ n p) + TmC.TPar.bsum G v₂ (K₁ n p) (K₂ n p) +
    TmC.TPar.bsum G v₃ (K₁ n p + K₂ n p) (Kh n p))
    (TmC.TPar.bsum G v₄ (K₁ n p + K₂ n p + Kh n p) (bF n p))
  have e2 := Int.natAbs_add_le (TmC.TPar.bsum G v₁ 0 (K₁ n p) + TmC.TPar.bsum G v₂ (K₁ n p) (K₂ n p))
    (TmC.TPar.bsum G v₃ (K₁ n p + K₂ n p) (Kh n p))
  have e3 := Int.natAbs_add_le (TmC.TPar.bsum G v₁ 0 (K₁ n p)) (TmC.TPar.bsum G v₂ (K₁ n p) (K₂ n p))
  omega

/-- The parities are at most the mask width. -/
theorem par_bd : (G ((rP n p W i).oP (o + oRw n p i))).natAbs ≤
      K₁ n p + K₂ n p + Kh n p + bF n p ∧
    (G ((rP n p W i).oP (o + oRw n p i) + 1)).natAbs ≤ K₁ n p + K₂ n p + Kh n p + bF n p := by
  obtain ⟨x₁, V⟩ := S.valid
  have T := S.rIn
  have hP1 := T.row1_parity V.hx₁ V.hsel (V.hFQ _ V.hx₁)
  have hP2 := T.row2_parity V.hm2 (V.hFQ _ T.x2_lt)
  refine ⟨?_, ?_⟩
  · rw [hP1]; exact S.bsum4 _ _ _ _
  · have h := S.bsum4 0 (TermS.recIdx (Q n p) (B n p)
      (RwC.RPar.FN (rP n p W i) (qOf n p b i) S.m0 S.okN S.uN
        (RwC.RPar.x2N (rP n p W i) (qOf n p b i)))
      (RwC.RPar.FN (rP n p W i) (qOf n p b i) S.m0 S.okN S.uN
        (RwC.RPar.x2N (rP n p W i) (qOf n p b i) + 1) -
        RwC.RPar.FN (rP n p W i) (qOf n p b i) S.m0 S.okN S.uN
          (RwC.RPar.x2N (rP n p W i) (qOf n p b i))) 0)
      (flagH (RwC.RPar.FN (rP n p W i) (qOf n p b i) S.m0 S.okN S.uN
        (RwC.RPar.x2N (rP n p W i) (qOf n p b i) + 1) -
        RwC.RPar.FN (rP n p W i) (qOf n p b i) S.m0 S.okN S.uN
          (RwC.RPar.x2N (rP n p W i) (qOf n p b i))))
      (flagRes (bF n p) (RwC.RPar.FN (rP n p W i) (qOf n p b i) S.m0 S.okN S.uN
        (RwC.RPar.x2N (rP n p W i) (qOf n p b i) + 1) -
        RwC.RPar.FN (rP n p W i) (qOf n p b i) S.m0 S.okN S.uN
          (RwC.RPar.x2N (rP n p W i) (qOf n p b i))))
    rw [bsum_zero, zero_add] at h
    rw [hP2]; exact h

omit S in
theorem inR {W' : ℕ} {v : ℤ} (h1 : -(2 ^ Aw n p : ℤ) ≤ v) (h2 : v ≤ 2 ^ Aw n p)
    (hW : Aw n p < W' - 1) : InRange W' v := by
  have h3 : (2 : ℤ) ^ Aw n p < 2 ^ (W' - 1) := pow_lt_pow_right₀ (by norm_num) hW
  exact ⟨by linarith, by linarith⟩

theorem Aw_lt : Aw n p + 1 < W - 1 := by
  have := S.hW.2.2.2
  have h1 := (aR_ge n p).1
  have : Aw n p + 1 ≤ tR n p * (11 * L n p + 26) := by unfold tR; nlinarith
  omega

theorem tag_bd {c : ℤ} (h0 : 0 ≤ c) (hc : c ≤ 2 ^ Aw n p) :
    InRange W (G (dT1 n p) - c) ∧ InRange W (c - G (dT1 n p)) ∧
      InRange W (G (dT2 n p) - c) ∧ InRange W (c - G (dT2 n p)) := by
  have hA := S.Aw_lt
  obtain ⟨a1, a2⟩ := S.hτ1
  obtain ⟨b1, b2⟩ := S.hτ2
  have hA' : Aw n p < W - 1 := by omega
  exact ⟨inR (by linarith) (by linarith) hA', inR (by linarith) (by linarith) hA',
    inR (by linarith) (by linarith) hA', inR (by linarith) (by linarith) hA'⟩

/-- **The selection word.** -/
theorem sel_val : G (o + (nLv n p i - 1)) =
    (if G (dT1 n p) = ((i + 1 : ℕ) : ℤ) then 1 else 0) *
      ((if G (dT2 n p) = 2 then 1 else 0) *
          (G ((rP n p W i).oP (o + oRw n p i)) - G (outPos2 n p W E1)) +
        (if G (dT2 n p) = 3 then 1 else 0) *
          (G ((rP n p W i).oP (o + oRw n p i) + 1) - G (outPos2 n p W E1))) := by
  have hfix := S.fix.right
  have h := hfix 0 (by simp)
  simp only [List.length_append, FqC.QPar.Dec_length, RwC.RPar.Row_length, Nat.add_zero,
    List.getElem_singleton] at h
  have e : o + (nLv n p i - 1) = o + ((qP n p W i).nQ + (rP n p W i).nRow) := by
    unfold nLv; rw [nQ_eq n p W, nRow_eq n p W]; omega
  rw [e, h]
  have hJ : ((8 * (J n + 1) : ℕ) : ℤ) < ((2 ^ Aw n p : ℕ) : ℤ) := by exact_mod_cast J8_lt n p
  push_cast at hJ
  have hi := S.hi
  have hi' : ((i : ℕ) : ℤ) < J n := by exact_mod_cast hi
  have t1 := S.tag_bd (c := ((i + 1 : ℕ) : ℤ)) (by positivity) (by push_cast; omega)
  have t2 := S.tag_bd (c := 2) (by norm_num) (by omega)
  have t3 := S.tag_bd (c := 3) (by norm_num) (by omega)
  simp only [selE, eval]
  rw [eval_eqW (by simpa only [eval] using t1.1) (by simpa only [eval] using t1.2.1),
    eval_eqW (by simpa only [eval] using t2.2.2.1) (by simpa only [eval] using t2.2.2.2),
    eval_eqW (by simpa only [eval] using t3.2.2.1) (by simpa only [eval] using t3.2.2.2)]
  simp only [eval]
  rfl

/-- The selection word is at most twice the mask width plus two. -/
theorem sel_bd : (G (o + (nLv n p i - 1))).natAbs ≤ 2 * (K₁ n p + K₂ n p + Kh n p + bF n p + 1) := by
  rw [S.sel_val]
  obtain ⟨b1, b2⟩ := S.par_bd
  have ho := S.hout
  generalize G ((rP n p W i).oP (o + oRw n p i)) = P1 at b1 ⊢
  generalize G ((rP n p W i).oP (o + oRw n p i) + 1) = P2 at b2 ⊢
  generalize G (outPos2 n p W E1) = O at ho ⊢
  split_ifs <;> simp only [one_mul, zero_mul, add_zero, zero_add, Int.natAbs_zero] <;> omega

/-- **The words of the level block are in range.** -/
theorem allIn : ∀ ex ∈ lvB n p W E1 i o, ex.AllIn W G := by
  obtain ⟨x₁, V⟩ := S.valid
  have T := S.rIn
  have hWr := S.hW.2.2.2
  have hA := aR_ge n p
  have hP := aR_pow n p
  have hK : K₁ n p + K₂ n p + Kh n p + bF n p ≤ 2 ^ tR n p := by
    have h1 : aR n p < 2 ^ aR n p := Nat.lt_two_pow_self
    have h2 : 2 ^ aR n p ≤ 2 ^ tR n p := Nat.pow_le_pow_right (by norm_num) (by unfold tR; omega)
    omega
  have hmask : ∀ m < K₁ n p + K₂ n p + Kh n p + bF n p, (G m).natAbs ≤ 1 := fun m hm => by
    rcases S.mask01 (pp := 0) (K := K₁ n p + K₂ n p + Kh n p + bF n p) (by omega) m hm with h | h <;>
      simp only [Nat.zero_add] at h <;> rw [h] <;> simp
  intro ex he
  simp only [lvB, List.mem_append, List.mem_singleton] at he
  rcases he with (h1 | h2) | h3
  · exact S.dec_allIn ex h1
  · exact T.Row_allIn V (show aR n p + 1 ≤ tR n p by unfold tR; omega) hWr hK
      (show bF n p ≤ tR n p by unfold tR; omega) hmask ex h2
  · subst h3
    obtain ⟨b1, b2⟩ := S.par_bd
    have hJ := J8_lt n p
    have hi := S.hi
    have hAw : 2 ^ Aw n p ≤ 2 ^ aR n p := hP
    have hτ1 : (G (dT1 n p)).natAbs ≤ 2 ^ aR n p := by
      obtain ⟨h0, h1⟩ := S.hτ1
      have : (G (dT1 n p)).natAbs ≤ 2 ^ Aw n p := by
        have : G (dT1 n p) ≤ ((2 ^ Aw n p : ℕ) : ℤ) := by exact_mod_cast h1
        omega
      omega
    have hτ2 : (G (dT2 n p)).natAbs ≤ 2 ^ aR n p := by
      obtain ⟨h0, h1⟩ := S.hτ2
      have : (G (dT2 n p)).natAbs ≤ 2 ^ Aw n p := by
        have : G (dT2 n p) ≤ ((2 ^ Aw n p : ℕ) : ℤ) := by exact_mod_cast h1
        omega
      omega
    have hKa : K₁ n p + K₂ n p + Kh n p + bF n p < 2 ^ aR n p :=
      lt_of_le_of_lt hA.2.2 Nat.lt_two_pow_self
    have ho : (G (outPos2 n p W E1)).natAbs ≤ 2 ^ aR n p := by
      rcases S.hout with h | h <;> rw [h] <;> simp [Nat.one_le_two_pow]
    have hc : ∀ c : ℕ, c ≤ 2 ^ Aw n p → ((c : ℤ)).natAbs ≤ 2 ^ aR n p := fun c h => by
      rw [Int.natAbs_natCast]; omega
    have h1 : ((1 : ℤ)).natAbs ≤ 2 ^ aR n p := hc 1 Nat.one_le_two_pow
    have h2 : ((2 : ℤ)).natAbs ≤ 2 ^ aR n p := hc 2 (by omega)
    have h3 : ((3 : ℤ)).natAbs ≤ 2 ^ aR n p := hc 3 (by omega)
    have hi1 : (((i + 1 : ℕ) : ℤ)).natAbs ≤ 2 ^ aR n p := hc (i + 1) (by omega)
    have hp1 : (G ((rP n p W i).oP (o + oRw n p i))).natAbs ≤ 2 ^ aR n p := by omega
    have hp2 : (G ((rP n p W i).oP (o + oRw n p i) + 1)).natAbs ≤ 2 ^ aR n p := by omega
    have hV : 1 ≤ aR n p := by unfold aR bF; omega
    refine allIn_crude hV ?_ ?_
    · simp only [selE, eqW, geZ, CBd]
      exact ⟨⟨⟨h1, hτ1, hi1⟩, h1, hi1, hτ1⟩, ⟨⟨⟨h1, hτ2, h2⟩, h1, h2, hτ2⟩, hp1, ho⟩,
        ⟨⟨h1, hτ2, h3⟩, h1, h3, hτ2⟩, hp2, ho⟩
    · have hs : (selE n p W E1 i (o + oRw n p i)).size = 39 := by
        simp [selE, eqW, geZ, size]
      rw [hs]
      have : aR n p * (39 + 1) ≤ tR n p * (11 * L n p + 26) := by unfold tR; nlinarith
      omega

end LvIn

/-! ### The program along an address -/

variable (n p) in
/-- The values of `oprog3` below the level blocks are those of `oprog2`. -/
theorem G3_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) {u : ℕ} (hu : u < oR3 n p W E1) :
    letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) u =
      letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) u := by
  rw [oR3_eq n p W E1 Uin] at hu
  unfold oprog3
  rw [letsEval_append, letsEval_append, letsEval_lt _ _ _ (by
      rw [List.length_append, rowsP_length]; omega), letsEval_lt _ _ _ hu]

variable (n p) in
/-- The fixed point of the level blocks gives the fixed point of each. -/
theorem rowsP_fix {W E1 o : ℕ} {G : ℕ → ℤ} :
    ∀ j, IsFix (rowsP n p W E1 o j) G o → ∀ i < j,
      IsFix (lvB n p W E1 i (o + oLv n p i)) G (o + oLv n p i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h, i, hi => by
    simp only [rowsP] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · exact rowsP_fix j h.left i hi'
    · have := h.right
      rw [rowsP_length] at this
      exact this

variable (n p) in
/-- **The word of a row tag** of level `i + 1` is the complete row word of the encoder register
of the address, whatever the supplied matrix. -/
theorem wordX_row (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (b : ℕ → ℕ)
    {i : ℕ} {t : Fin (J n + 1) × Fin 8} (hti : t.1 = Fin.ofNat (J n + 1) (i + 1)) (hiJ : i < J n)
    (ht : t.2 = 2 ∨ t.2 = 3) :
    WTopX n p (qEval n p (inQC n p Uin)) t (vN n p b % cRTop n p) =
      gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p) (rowW n p i t.2 (yOf n p b i)) := by
  unfold WTopX WTop qEval
  rw [← pathC_val]
  have h := pathC_row n p b hti hiJ ht (J n) le_rfl (by omega) (toTopQ n (inQC n p Uin))
  rw [show cR n p (J n) = cRTop n p from rfl, Nat.mod_mod] at h
  rw [h]

variable (n p) in
/-- **The final word** is `(out₂ + Σ_i sel_i) mod 2`. -/
theorem fin3_val (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) :
    letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos3 n p W E1) =
      (letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos2 n p W E1) +
        ∑ i ∈ Finset.range (J n),
          letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) (selP n p W E1 i)) % 2 := by
  set G := letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p)
  have hfix : IsFix (oprog3 n p W E1 Uin) G (widthX n p) :=
    isFix_letsEval (oprog3_ok n p W E1 Uin) _
  unfold oprog3 at hfix
  have h := hfix.right 0 (by simp)
  rw [List.length_append, rowsP_length, Nat.add_zero, ← Nat.add_assoc, ← oR3_eq n p W E1 Uin] at h
  rw [show outPos3 n p W E1 = oR3 n p W E1 + oLv n p (J n) from rfl, h]
  simp only [List.getElem_cons_zero, fin3E, xE, eval]
  rw [eval_sumE, List.map_map, SelC.listSum_range, Int.emod_def]
  norm_num
  rfl

variable (n p) in
/-- The output word of `oprog2` is `0` or `1`. -/
theorem out2_01 (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) :
    letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos2 n p W E1) = 0 ∨
      letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos2 n p W E1) = 1 := by
  set G := letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p)
  have hfix : IsFix (oprog2 n p W E1 Uin) G (widthX n p) := isFix_letsEval (oprog2_ok n p W E1 Uin) _
  unfold oprog2 at hfix
  have h := hfix.right 0 (by simp)
  rw [List.length_append, oprog_length, TmC.TPar.Term_length, Nat.add_zero] at h
  have e : outPos2 n p W E1 =
      widthX n p + (nDec n p + bLen n p W E1 (J n) + nOut n p + (tP n p W).nTerm) := by
    unfold outPos2 oT2; omega
  rw [e, h]
  simp only [List.getElem_cons_zero, finE, eval]
  generalize G (outPos n p W E1) + G (dV n p) * G (tPos n p W E1) = X
  norm_num
  omega

variable (n p) in
/-- **The inputs of the level blocks along an address.** -/
theorem lvIn3 {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWR : RowW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) {i : ℕ} (hi : i < J n) :
    LvIn n p W E1 i (oR3 n p W E1 + oLv n p i)
      (letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p)) (bitsOf n p a)
      (fun m : Fin (K₁ n p + (K₂ n p + (Kh n p + bF n p))) =>
        a (Fin.castAdd (addrW (J n) (2 ^ n) (cRTop n p)) m)) := by
  obtain ⟨hin, -, D, -, -, -⟩ := oprog_setup n p hR hW Uin U hU a
  set G := letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set b := bitsOf n p a with hb
  have hag : ∀ u < oT2 n p W E1, G u = letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) u :=
    fun u hu => by
      rw [hG, G3_eq n p W E1 Uin a (by unfold oR3 outPos2; omega), G2_eq n p W E1 Uin a hu]
  have hfix : IsFix (oprog3 n p W E1 Uin) G (widthX n p) :=
    isFix_letsEval (oprog3_ok n p W E1 Uin) _
  unfold oprog3 at hfix
  have hfR := hfix.left.right
  rw [← oR3_eq n p W E1 Uin] at hfR
  have hτ := vN_lt n p D.bit
  obtain ⟨-, h1, h2⟩ := dec_reg n p (q := qOf n p b i) (Nat.mod_lt _ (cE_pos n p i))
  refine ⟨hi, rowsP_fix n p (J n) hfR i hi, ?_, D.qOf_lt i, ?_, fun l hl => ?_, ?_, ?_,
    fun m hm => ?_, ?_, hWR⟩
  · rw [hag _ (dL_lt n p W E1 hi (by unfold LW; omega))]; exact D.L2 hi
  · rw [hag _ (dL_lt n p W E1 hi (by unfold LW; omega)), D.L6 hi]
    have e : (((yOf n p b i).2.1.1.1).1.val : ℕ) =
        qOf n p b i / cLow n p i % cGrid n p / M n p ^ L n p := h1
    rw [e]
  · rw [hag _ (dL_lt n p W E1 hi (by unfold LW; omega)), D.L7 hi hl]
    have e : ((((yOf n p b i).2.1.1.1).2 ⟨l, hl⟩).val : ℕ) =
        qOf n p b i / cLow n p i % cGrid n p / M n p ^ l % M n p := h2 ⟨l, hl⟩
    rw [e]
  · rw [hag _ (dT_lt n p W E1).1, D.tag1]
    have : vN n p b / (2 ^ n * cRTop n p) / 8 ≤ 2 ^ Aw n p :=
      (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  · rw [hag _ (dT_lt n p W E1).2, D.tag2]
    have : vN n p b / (2 ^ n * cRTop n p) % 8 ≤ 2 ^ Aw n p :=
      (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hτ.le)
    exact ⟨by positivity, by exact_mod_cast this⟩
  · have hm' : m < widthX n p := by unfold widthX Kx; omega
    rw [hag _ (by unfold oT2 widthX Kx; omega), hin m hm']
    simp only [inOf, dite_eq_left hm']
    rfl
  · rw [hG, G3_eq n p W E1 Uin a (by unfold oR3; omega)]
    exact out2_01 n p W E1 Uin a

theorem cancel1 (x y z : ℤ) : (x + (1 * (y - x) + 0 * (z - x))) % 2 = y % 2 := by ring_nf

theorem cancel2 (x y z : ℤ) : (x + (0 * (z - x) + 1 * (y - x))) % 2 = y % 2 := by ring_nf

variable (n p) in
/-- **One oracle bit from a raw address, with the terminal records and the row records.** For a
supplied matrix within `2^{-800(n+p+1)}` of a unitary entrywise, word sizes with `Ranges` for every
selector, `W - 1 > 3A_w + 2`, the conditions `TermW` of the terminal block and `RowW` of the level
blocks, and every address whose tag number is out of range, whose tag has field `6` or `7`, whose
tag is of level `0`, or whose tag is a row tag (field `2` or `3`) of any level, the output word of
`oprog3` is the oracle bit `oracleBitX U_in a`. -/
theorem oprog3_val {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hWT : TermW n p W) (hWR : RowW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2)
    (ha : (J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
      tauA n p a < 8 ∨ tauA n p a % 8 = 2 ∨ tauA n p a % 8 = 3) :
    letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos3 n p W E1) =
      ((oracleBitX n p Uin a).val : ℤ) := by
  obtain ⟨hin, hvN, D, -, -, -⟩ := oprog_setup n p hR hW Uin U hU a
  set G := letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set b := bitsOf n p a with hb
  have hag : ∀ u < oT2 n p W E1, G u = letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) u :=
    fun u hu => by
      rw [hG, G3_eq n p W E1 Uin a (by unfold oR3 outPos2; omega), G2_eq n p W E1 Uin a hu]
  have hτA : tauA n p a = vN n p b / (2 ^ n * cRTop n p) := by unfold tauA; rw [← hvN]
  have hp1 : G (dT1 n p) = ((vN n p b / (2 ^ n * cRTop n p) / 8 : ℕ) : ℤ) := by
    rw [hag _ (dT_lt n p W E1).1]; exact D.tag1
  have hp2 : G (dT2 n p) = ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) := by
    rw [hag _ (dT_lt n p W E1).2]; exact D.tag2
  have hS : ∀ i < J n, G (selP n p W E1 i) =
      (if G (dT1 n p) = ((i + 1 : ℕ) : ℤ) then 1 else 0) *
        ((if G (dT2 n p) = 2 then 1 else 0) *
            (G ((rP n p W i).oP (oR3 n p W E1 + oLv n p i + oRw n p i)) - G (outPos2 n p W E1)) +
          (if G (dT2 n p) = 3 then 1 else 0) *
            (G ((rP n p W i).oP (oR3 n p W E1 + oLv n p i + oRw n p i) + 1) -
              G (outPos2 n p W E1))) :=
    fun i hi => (lvIn3 n p hR hW hWR Uin U hU a hi).sel_val
  rw [hG, fin3_val n p W E1 Uin a, ← hG]
  by_cases hA : (J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
      tauA n p a < 8
  · -- the tags of `oprog2`: the selection words vanish
    have h2 := oprog2_val hR hW hWT Uin U hU a hA
    have e : G (outPos2 n p W E1) =
        letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) (outPos2 n p W E1) :=
      G3_eq n p W E1 Uin a (by unfold oR3; omega)
    rw [e, h2]
    have hz : ∀ i ∈ Finset.range (J n), G (selP n p W E1 i) = 0 := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [hS i hi', hp1, hp2]
      rw [hτA] at hA
      rcases hA with h | h | h | h
      · rw [ite_eq_right (by
          have : (J n + 1) * 8 / 8 ≤ vN n p b / (2 ^ n * cRTop n p) / 8 := Nat.div_le_div_right h
          rw [Nat.mul_div_cancel _ (by norm_num)] at this
          omega), zero_mul]
      · rw [ite_eq_right (by omega : ¬ ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) = 2),
          ite_eq_right (by omega : ¬ ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) = 3)]; ring
      · rw [ite_eq_right (by omega : ¬ ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) = 2),
          ite_eq_right (by omega : ¬ ((vN n p b / (2 ^ n * cRTop n p) % 8 : ℕ) : ℤ) = 3)]; ring
      · rw [ite_eq_right (by omega), zero_mul]
    rw [Finset.sum_eq_zero hz, add_zero]
    have := ZMod.val_lt (oracleBitX n p Uin a)
    exact Int.emod_eq_of_lt (by positivity) (by omega)
  · -- the row tags
    have hf : tauA n p a % 8 = 2 ∨ tauA n p a % 8 = 3 := by
      rcases ha with h | h | h | h | h | h
      · exact absurd (Or.inl h) hA
      · exact absurd (Or.inr (Or.inl h)) hA
      · exact absurd (Or.inr (Or.inr (Or.inl h))) hA
      · exact absurd (Or.inr (Or.inr (Or.inr h))) hA
      · exact Or.inl h
      · exact Or.inr h
    have hA1 : tauA n p a < (J n + 1) * 8 := by
      by_contra h; exact hA (Or.inl (by omega))
    have hA4 : 8 ≤ tauA n p a := by
      by_contra h; exact hA (Or.inr (Or.inr (Or.inr (by omega))))
    rw [hτA] at hA1 hA4 hf
    set τ := vN n p b / (2 ^ n * cRTop n p) with hτdef
    have hl1 : 1 ≤ τ / 8 := by omega
    have hlJ : τ / 8 ≤ J n := by
      have : τ / 8 < J n + 1 := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
      omega
    set i₀ := τ / 8 - 1 with hi₀
    have hi₀J : i₀ < J n := by omega
    -- the other selection words vanish
    have hz : ∀ i ∈ Finset.range (J n), i ≠ i₀ → G (selP n p W E1 i) = 0 := by
      intro i _ hne
      rw [hS i (by simpa using ‹i ∈ Finset.range (J n)›), hp1, ite_eq_right (by omega), zero_mul]
    rw [Finset.sum_eq_single i₀ hz (fun h => absurd (Finset.mem_range.2 hi₀J) h)]
    rw [hS i₀ hi₀J, hp1, ite_eq_left (by push_cast; omega), one_mul]
    have L := lvIn3 n p hR hW hWR Uin U hU a hi₀J
    -- the oracle bit
    have hτ' : τ < (J n + 1) * 8 := by omega
    unfold oracleBitX oracleOutX oracleN
    dsimp only
    rw [← hvN, dite_eq_left hτ']
    set t : Fin (J n + 1) × Fin 8 := Enum.equiv.symm ⟨τ, hτ'⟩ with ht
    obtain ⟨ht1, ht2⟩ := Enum.equiv_symm_prod (α := Fin (J n + 1)) (β := Fin 8) hτ'
    have ht1' : (t.1 : ℕ) = τ / 8 := ht1
    have ht2' : (t.2 : ℕ) = τ % 8 := ht2
    have hti : t.1 = Fin.ofNat (J n + 1) (i₀ + 1) := by
      apply Fin.ext
      rw [ht1', Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have ht23 : t.2 = 2 ∨ t.2 = 3 := by
      rcases hf with h | h
      · left; apply Fin.ext; rw [ht2', h]; rfl
      · right; apply Fin.ext; rw [ht2', h]; rfl
    rw [wordX_row n p Uin b hti hi₀J ht23, hp2]
    rcases hf with h | h
    · have e2 : t.2 = 2 := by apply Fin.ext; rw [ht2', h]; rfl
      rw [e2, ← L.par1, h, ite_eq_left (by norm_num), ite_eq_right (by norm_num)]
      exact cancel1 _ _ _
    · have e3 : t.2 = 3 := by apply Fin.ext; rw [ht2', h]; rfl
      rw [e3, ← L.par2, h, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
      exact cancel2 _ _ _

end Prm

end LinearQuerySynthesis
