/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.PermBit

/-!
# One oracle bit from a raw address: the program and its value

`Prm.oprog W E₁ U_in`: the let-program on the `widthX` bits of an address of `Prm.oracleBitX`:
the decoder (`Prm.Dec`), the blocks of all `J` transitions (`Prm.blocks`, the first reading the
numerators of the supplied matrix as constants `Prm.topV`, every grid point from the decoder), and
the output block (`Prm.Out`).

**`oprog_val`**: for a supplied matrix within `2^{-800(n+p+1)}` of a unitary (entrywise), word
sizes with `Ranges` for every selector and `W - 1 > 3A_w + 2`, and **every** address whose tag
number is out of range (`τ ≥ 8(J+1)`: padding) or whose tag has field `6` or `7` (the permutation
`π` of a stage or its inverse, at any level, including the terminal level and the sites of level
`0`), the output word of the program is the oracle bit `oracleBitX U_in a`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-- The grid sources of transition `i`: the grid words of the decoder at level `i + 1`. -/
def zsrcD (i u : ℕ) : WExp := var (dL n p i (6 + u))

theorem dimJ_pos : 0 < dimL n (J n) := dimR_pos (s n) (ok n 0).hd0 (J n)

/-- The numerator (scale `2^E`, `E = 800(n+p+1)`) of part `u mod 2` of entry
`(⌊u/2⌋/d, ⌊u/2⌋ mod d)` of the supplied matrix at the top level. -/
def topV (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (u : ℕ) : ℤ :=
  if h : u < 2 * (dimL n (J n) * dimL n (J n)) then
    numQ (inExp n p) (part (u % 2) (toTopQ n (inQC n p Uin)
      ⟨u / 2 / dimL n (J n), (dec2 h (dimJ_pos n)).1⟩
      ⟨u / 2 % dimL n (J n), (dec2 h (dimJ_pos n)).2.1⟩))
  else 0

/-- The matrix sources of the first block: the numerators of the supplied matrix, as constants. -/
def vtop (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (u : ℕ) : WExp :=
  cst (topV n p Uin u)

/-- The start of the blocks. -/
abbrev bStart : ℕ := widthX n p + nDec n p

/-- The start of the output block. -/
def oOf (W E1 : ℕ) : ℕ := bStart n p + bLen n p W E1 (J n)

/-- The start of the block of transition `i`. -/
def bposF (W E1 i : ℕ) : ℕ := bAt n p W E1 (J n) (bStart n p) i

/-- **The program of one oracle bit**: decoder, transitions, output. -/
def oprog (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : List WExp :=
  Dec n p W ++ blocks n p W E1 (zsrcD n p) (J n) (bStart n p) (vtop n p Uin) ++
    Out n p W E1 (oOf n p W E1) (bposF n p W E1)

/-- The position of the output word. -/
abbrev outPos (W E1 : ℕ) : ℕ := oOf n p W E1 + 4 + J n + K₁ n p

/-- The input words of an address: its bits. -/
def inOf (a : Fin (widthX n p) → ZMod 2) (u : ℕ) : ℤ :=
  if h : u < widthX n p then ((a ⟨u, h⟩).val : ℤ) else 0

theorem trF_K (W E1 : ℕ) {i : ℕ} (hi : i < J n) : 1 ≤ (trF n p W E1 i).P1.K := by
  have h := ((ok n p).hstep i hi).1
  exact (selDbl_facts (show 2 ≤ (trF n p W E1 i).d by show 2 ≤ dimR (d₀ n) (s n) (i + 1); omega)).1

theorem oprog_length (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    (oprog n p W E1 Uin).length = nDec n p + bLen n p W E1 (J n) + nOut n p := by
  simp only [oprog, List.length_append, Dec_length, blocks_length, Out_length]

theorem outPos_lt (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    outPos n p W E1 < widthX n p + (oprog n p W E1 Uin).length := by
  rw [oprog_length]; unfold outPos oOf nOut bStart; omega

theorem dP_lt (W E1 : ℕ) {c r : ℕ} (hc : c < J n) (hr : r < dimL n (c + 1)) :
    dP n p W E1 (bposF n p W E1) c r < oOf n p W E1 := by
  have h1 := (trF n p W E1 c).dest_lt (r := r) hr
  have h2 : (trF n p W E1 c).oM ≤ (trF n p W E1 c).o2 := by
    unfold FPar.o2 FPar.oF FPar.oH FPar.oN FPar.oP; omega
  have h3 := (bAt_bounds n p W E1 (J n) (bStart n p) c hc).2
  unfold dP bposF oOf; omega

/-- **The program reads only earlier words.** -/
theorem oprog_ok (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    LetsOK (oprog n p W E1 Uin) (widthX n p) := by
  unfold oprog
  apply LetsOK_append
  · apply LetsOK_append (Dec_ok n p W)
    rw [Dec_length]
    refine blocks_ok n p W E1 (zsrcD n p) (b₀ := bStart n p) (fun i hi => trF_K n p W E1 hi)
      (fun i hi u hu => ?_) (J n) le_rfl (bStart n p) (vtop n p Uin) le_rfl (fun u _ => trivial)
    show dL n p i (6 + u) < bStart n p
    have h1 : i * LW n p + (6 + u) < J n * LW n p := by
      have : (i + 1) * LW n p ≤ J n * LW n p := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, one_mul] at this; unfold LW at this ⊢; omega
    unfold dL bStart nDec; omega
  · rw [List.length_append, Dec_length, blocks_length]
    exact FPar.letsOK_eq (Out_ok n p W E1 _ (bposF n p W E1) (by unfold oOf bStart; omega)
      fun c hc r hr => dP_lt n p W E1 hc hr) (by unfold oOf bStart; omega)

/-! ### The value -/

theorem val_sum_mul_zmod2 {k : ℕ} (x y : Fin k → ZMod 2) :
    (((∑ i, x i * y i : ZMod 2)).val : ℤ) = (∑ i, ((x i).val : ℤ) * (y i).val) % 2 := by
  have : (∑ i, x i * y i : ZMod 2) = ((∑ i, (x i).val * (y i).val : ℕ) : ZMod 2) := by
    push_cast
    simp
  rw [this, ZMod.val_natCast]
  push_cast
  rfl

theorem bits_mod (x K i : ℕ) (hi : i < K) : x % 2 ^ K / 2 ^ i % 2 = x / 2 ^ i % 2 := by
  rw [show 2 ^ K = 2 ^ i * 2 ^ (K - i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))

/-- The tag number of an address. -/
def tauA (a : Fin (widthX n p) → ZMod 2) : ℕ :=
  (bitsNat fun i : Fin (Aw n p) => a (Fin.natAdd (Km n p) i)) / (2 ^ n * cRTop n p)

/-- The bits of the address number. -/
def bitsOf (a : Fin (widthX n p) → ZMod 2) (l : ℕ) : ℕ :=
  if h : l < Aw n p then (a (Fin.natAdd (Km n p) ⟨l, h⟩)).val else 0

/-- **The fixed point of the program of one bit**, for a supplied matrix within
`2^{-800(n+p+1)}` of a unitary: the inputs are the bits of the address, the decoder decodes them,
every transition block satisfies the setting of its transition along the evaluator's path of the
register number (`ChainOK`), and the output block has its inputs. -/
theorem oprog_setup {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    let G := letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)
    (∀ u < widthX n p, G u = inOf n p a u) ∧
      vN n p (bitsOf n p a) = (bitsNat fun i : Fin (Aw n p) => a (Fin.natAdd (Km n p) i)) ∧
      DecIn n p W G (bitsOf n p a) ∧
      ChainOK n p W E1 (gridOf n p (bitsOf n p a)) G (J n) (bStart n p) (toTopQ n (inQC n p Uin)) ∧
      IsFix (blocks n p W E1 (zsrcD n p) (J n) (bStart n p) (vtop n p Uin)) G (bStart n p) ∧
      OutIn n p W E1 (oOf n p W E1) (bposF n p W E1) G (bitsOf n p a) := by
  intro G
  have hfix : IsFix (oprog n p W E1 Uin) G (widthX n p) := isFix_letsEval (oprog_ok n p W E1 Uin) _
  unfold oprog at hfix
  have hfDB := hfix.left
  have hfO := hfix.right
  have hfD := hfDB.left
  have hfB := hfDB.right
  rw [Dec_length] at hfB
  rw [List.length_append, Dec_length, blocks_length] at hfO
  have hfO' : IsFix (Out n p W E1 (oOf n p W E1) (bposF n p W E1)) G (oOf n p W E1) :=
    FbC.IsFix.congr_t hfO (by unfold oOf bStart; omega)
  have hin : ∀ u < widthX n p, G u = inOf n p a u := fun u hu => letsEval_lt _ _ _ hu
  have hwX : widthX n p = Km n p + Aw n p := rfl
  -- the bits of the address number
  set b : ℕ → ℕ := bitsOf n p a with hb
  have D : DecIn n p W G b := by
    refine ⟨hfD, fun l hl => ?_, fun l hl => ?_, hW⟩
    · rw [hin _ (by omega), hb]
      simp only [inOf, bitsOf, dite_eq_left (show Km n p + l < widthX n p by omega), dite_eq_left hl]
      rfl
    · rw [hb]; simp only [bitsOf, dite_eq_left hl]
      have := ZMod.val_lt (a (Fin.natAdd (Km n p) ⟨l, hl⟩)); omega
  have hvN : vN n p b = bitsNat fun i : Fin (Aw n p) => a (Fin.natAdd (Km n p) i) := by
    rw [bitsNat_eq_sum, vN, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb]; simp only [bitsOf, dite_eq_left i.2, Fin.eta]; ring
  -- the supplied matrix at the top level
  have hnorm : ‖cm (inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      (1 / 2 : ℝ) ^ (799 * (n + p + 1)) :=
    entry_tol fun i j => by rw [Matrix.sub_apply]; exact hU i j
  have htop : cm (toTopQ n (inQC n p Uin)) - toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm (inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix (topEquiv n)
        (topEquiv n) := by
    ext i j; rfl
  have hnorm' : ‖cm (toTopQ n (inQC n p Uin)) -
      toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ τ₀ n p * (1 / 17) ^ J n := by
    rw [htop]
    exact ((norm_submatrix_le _ (topEquiv n).injective (topEquiv n).injective).trans
      hnorm).trans (ok n p).htol17
  have hUt : toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈ unitaryGroup _ ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  have hRepV : RepV G (vtop n p Uin) (dimL n (J n)) (toTopQ n (inQC n p Uin)) (eLev n p (J n)) := by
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
  have hRepG : ∀ i < J n, RepG n p G (zsrcD n p) i (gridOf n p b i) := by
    intro i hi
    obtain ⟨-, h1, h2⟩ := dec_reg n p (q := qOf n p b i) (Nat.mod_lt _ (cE_pos n p i))
    refine ⟨?_, fun l => ?_⟩
    · show G (dL n p i 6) = _
      rw [D.L6 hi]
      unfold gridOf
      rw [h1]
    · show G (dL n p i (6 + (1 + (l : ℕ)))) = _
      rw [show 6 + (1 + (l : ℕ)) = 7 + l by omega, D.L7 hi l.2]
      unfold gridOf
      rw [h2 l]
  have hch := chain_ok n p W E1 (zsrcD n p) (gridOf n p b) G hR (J n) le_rfl (bStart n p)
    (vtop n p Uin) (toTopQ n (inQC n p Uin)) (toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    hUt hnorm' hfB hRepV hRepG
  -- the output block
  have O : OutIn n p W E1 (oOf n p W E1) (bposF n p W E1) G b := by
    refine ⟨D, hfO', by unfold oOf bStart; omega, fun c hc r hr => ?_, fun m hm => ?_⟩
    · exact chain_dst n p (J n) (bStart n p) _ hch c hc r hr
    · have hm' : m < widthX n p := lt_of_lt_of_le hm (K1_le_widthX n p)
      rw [hin m hm']
      simp only [inOf, dite_eq_left hm']
      have := ZMod.val_lt (a ⟨m, hm'⟩)
      omega
  exact ⟨hin, hvN, D, hch, hfB, O⟩

/-- **One oracle bit from a raw address, at every depth, for the permutation tags.** For a
supplied matrix within `2^{-800(n+p+1)}` of a unitary entrywise, word sizes with `Ranges` for every
selector and `W - 1 > 3A_w + 2`, and every address whose tag number is out of range or whose tag
has field `6` or `7`, the output word of `oprog` is the oracle bit. -/
theorem oprog_val {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2)
    (ha : (J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7) :
    letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) (outPos n p W E1) =
      ((oracleBitX n p Uin a).val : ℤ) := by
  obtain ⟨hin, hvN, D, hch, -, O⟩ := oprog_setup n p hR hW Uin U hU a
  set G := letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set b := bitsOf n p a with hb
  -- the computation
  show G (oOf n p W E1 + 4 + J n + K₁ n p) = _
  rw [O.out, D.vld]
  unfold oracleBitX oracleOutX oracleN
  dsimp only
  rw [← hvN]
  by_cases hτ' : vN n p b / (2 ^ n * cRTop n p) < (J n + 1) * 8
  · -- a tag of range
    rw [dite_eq_left hτ', ite_eq_left (by omega), one_mul]
    have hτ8 : (vN n p b / (2 ^ n * cRTop n p)) % 8 = 6 ∨
        (vN n p b / (2 ^ n * cRTop n p)) % 8 = 7 := by
      unfold tauA at ha; rw [← hvN] at ha; omega
    set t : Fin (J n + 1) × Fin 8 := Enum.equiv.symm ⟨vN n p b / (2 ^ n * cRTop n p), hτ'⟩ with ht
    obtain ⟨ht1, ht2⟩ := Enum.equiv_symm_prod (α := Fin (J n + 1)) (β := Fin 8) hτ'
    have ht1' : (t.1 : ℕ) = tauOf n p b / 8 := ht1
    have ht2' : (t.2 : ℕ) = tauOf n p b % 8 := ht2
    have h67 : t.2 = 6 ∨ t.2 = 7 := by
      rcases hτ8 with h | h
      · left; exact Fin.ext (by rw [ht2']; exact h)
      · right; exact Fin.ext (by rw [ht2']; exact h)
    -- the index along the path
    set Ω := pIdx n p (J n) (toTopQ n (inQC n p Uin)) t (vN n p b % cRTop n p) with hΩ
    have hsum := pIdx_sum O h67 ht1' ht2' (J n) le_rfl (bStart n p) _ hch (fun i _ => rfl)
    rw [show cR n p (J n) = cRTop n p from rfl, Nat.mod_mod] at hsum
    have hω : G (oOf n p W E1 + 2 + J n) = (Ω : ℤ) := by rw [O.om, ← hsum]
    -- the word of the path
    have hW : WTopX n p (qEval n p (inQC n p Uin)) t (vN n p b % cRTop n p) =
        Fin.append (natBits (K₁ n p) Ω) 0 := by
      unfold WTopX WTop qEval
      rw [← pathC_val, pathC_perm n p h67, gWord_append, gRec_zero]
    rw [hW, O.ps]
    unfold dot
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [val_sum_mul_zmod2]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [O.bit hω m.2, natBits_apply, bits_mod _ _ _ m.2, hin m (lt_of_lt_of_le m.2
      (K1_le_widthX n p))]
    simp only [inOf, dite_eq_left (lt_of_lt_of_le m.2 (K1_le_widthX n p))]
    push_cast
    rfl
  · rw [dite_eq_right hτ', ite_eq_right (by omega), zero_mul]; simp

end Prm

end LinearQuerySynthesis
