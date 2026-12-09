/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.PermBlk
import LinearQuerySynthesis.Refined.WireRowZ

set_option linter.unusedSectionVars false

/-!
# The permutation stage on wire addresses: the program

A word program read from the values of the wire first stage (`WireP.prog`), at the word length
`W_h` of the first stage: the first `K₁` mask bits, the validity bit, the depth, the kind and the
column number `X` of the address, and for every level `i + 1 ≤ J` the position words `pos(u)`
(`u < n_l = k + s`) of the one-pass selection of the level, computed by the chain of the first
stage along the history of the address. For every level it computes the permutation block
`PermG.blk` (the indices of `π(X)` and `π⁻¹(X)` and their parities with the mask), the bit
`[X ≤ n_l + L - 1]` of the column number, and the selection of the parity by the depth and the kind
(`6` or `7`). The output is the validity bit times the sum of the selections.

* `WireQ.progQ` on `nInq` input words; `progQ_ok`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WireQ

open SLC SLC.WExp XC Exec Bin

section Layout

variable (n p : ℕ)

/-- The word length of the stage: that of the first stage. -/
abbrev Wq : ℕ := PrmB.Wh n p

/-- The validity bit, the depth, the kind and the column number. -/
abbrev pvq : ℕ := Prm.K₁ n p
abbrev pdq : ℕ := Prm.K₁ n p + 1
abbrev pkq : ℕ := Prm.K₁ n p + 2
abbrev pxq : ℕ := Prm.K₁ n p + 3

/-- The position word `pos(u)` of level `i + 1`. -/
def pPq (i u : ℕ) : ℕ := Prm.K₁ n p + 4 + (i * AddrP.Nm n + u)

/-- The number of input words. -/
def nInq : ℕ := Prm.K₁ n p + 4 + Prm.J n * AddrP.Nm n

/-- The number of data labels of level `i + 1`. -/
abbrev nlq (i : ℕ) : ℕ := dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)

/-- The number of entries of a block. -/
abbrev Bq : ℕ := 2 * AddrP.Nm n + 7

/-- The first entry of the block of level `i + 1`. -/
def obq (i : ℕ) : ℕ := nInq n p + i * Bq n

/-- The bit of the column number and the selection word of level `i + 1`. -/
abbrev vxq (i : ℕ) : ℕ := obq n p i + (2 * AddrP.Nm n + 5)
abbrev selq (i : ℕ) : ℕ := obq n p i + (2 * AddrP.Nm n + 6)

/-- The output word. -/
abbrev outq : ℕ := nInq n p + Prm.J n * Bq n

end Layout

/-! ### The entries -/

section Entries

variable (n p : ℕ)

/-- The bit `[X ≤ n_l + L - 1]` of the column number of level `i + 1`. -/
def vxE (i : ℕ) : WExp :=
  geZ (Wq n p) (sub (cst ((nlq n i + Prm.L n p - 1 : ℕ) : ℤ)) (var (pxq n p)))

/-- The kinds of the two permutation words. -/
def kd6 : WExp := eqE (Wq n p) (var (pkq n p)) (cst 6)
def kd7 : WExp := eqE (Wq n p) (var (pkq n p)) (cst 7)

/-- The selection word of level `i + 1`. -/
def selE (i : ℕ) : WExp :=
  mul (mul (eqE (Wq n p) (var (pdq n p)) (cst ((i + 1 : ℕ) : ℤ))) (var (vxq n p i)))
    (add (mul (kd6 n p) (var (obq n p i + (2 * AddrP.Nm n + 3))))
      (mul (kd7 n p) (var (obq n p i + (2 * AddrP.Nm n + 4)))))

/-- **The permutation block of level `i + 1`.** -/
abbrev pblk (i : ℕ) : List XE :=
  PermG.blk (Wq n p) (AddrP.Nm n) (nlq n i) (Prm.K₁ n p) (obq n p i) (pxq n p) (pPq n p i)

/-- **The block of level `i + 1`.** -/
def blkQ (i : ℕ) : List XE := pblk n p i ++ [XE.e (vxE n p i), XE.e (selE n p i)]

/-- The blocks of the levels below `i`. -/
def blksQ : ℕ → List XE
  | 0 => []
  | i + 1 => blksQ i ++ blkQ n p i

/-- The output: the validity bit times the sum of the selection words. -/
def finE : WExp := mul (var (pvq n p)) (sumF (Prm.J n) fun i => var (selq n p i))

/-- **The program of the permutation stage.** -/
def progQ : List XE := blksQ n p (Prm.J n) ++ [XE.e (finE n p)]

end Entries

/-! ### Lengths and positions -/

section Lengths

variable (n p : ℕ)

theorem blkQ_length (i : ℕ) : (blkQ n p i).length = Bq n := by
  simp only [blkQ, List.length_append, PermG.blk_length, List.length_cons, List.length_nil]

theorem blksQ_length : ∀ j, (blksQ n p j).length = j * Bq n
  | 0 => by simp [blksQ]
  | j + 1 => by rw [blksQ, List.length_append, blksQ_length j, blkQ_length, Nat.succ_mul]

theorem progQ_length : (progQ n p).length = Prm.J n * Bq n + 1 := by
  simp only [progQ, List.length_append, blksQ_length, List.length_singleton]

theorem obq_succ (i : ℕ) : obq n p (i + 1) = obq n p i + Bq n := by
  unfold obq; rw [Nat.succ_mul]; omega

theorem obq_add_len (j : ℕ) : nInq n p + (blksQ n p j).length = obq n p j := by
  rw [blksQ_length]; rfl

theorem pPq_lt {i u : ℕ} (hi : i < Prm.J n) (hu : u < AddrP.Nm n) : pPq n p i u < nInq n p := by
  unfold pPq nInq
  have : (i + 1) * AddrP.Nm n ≤ Prm.J n * AddrP.Nm n := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at this
  omega

theorem nInq_ge : Prm.K₁ n p + 4 ≤ nInq n p := by unfold nInq; omega

theorem obq_ge (i : ℕ) : nInq n p ≤ obq n p i := by unfold obq; omega

theorem blkQ_ok {i : ℕ} (hi : i < Prm.J n) : XLetsOK (blkQ n p i) (obq n p i) := by
  have hnl : nlq n i ≤ AddrP.Nm n := AddrP.nl_le n hi
  have hge := obq_ge n p i
  have h4 := nInq_ge n p
  unfold blkQ
  refine xLetsOK_append.2 ⟨PermG.blk_ok _ _ _ _ _ _ _ hnl (by show Prm.K₁ n p + 3 < _; omega)
    (fun u hu => lt_of_lt_of_le (pPq_lt n p hi (by omega)) hge) (by omega), ?_⟩
  rw [PermG.blk_length]
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · show (vxE n p i).VarsLt _
    unfold vxE geZ
    exact ⟨trivial, trivial, show Prm.K₁ n p + 3 < _ by omega⟩
  · show (selE n p i).VarsLt _
    unfold selE kd6 kd7
    exact ⟨⟨eqE_varsLt (show Prm.K₁ n p + 1 < _ by omega) trivial,
        show obq n p i + (2 * AddrP.Nm n + 5) < _ by omega⟩,
      ⟨eqE_varsLt (show Prm.K₁ n p + 2 < _ by omega) trivial, show _ < _ by omega⟩,
      ⟨eqE_varsLt (show Prm.K₁ n p + 2 < _ by omega) trivial, show _ < _ by omega⟩⟩

theorem blksQ_ok : ∀ j ≤ Prm.J n, XLetsOK (blksQ n p j) (nInq n p)
  | 0, _ => by intro j hj; simp [blksQ] at hj
  | j + 1, hj => by
    rw [blksQ]
    refine xLetsOK_append.2 ⟨blksQ_ok j (by omega), ?_⟩
    rw [obq_add_len]
    exact blkQ_ok n p (by omega)

theorem finE_vars : (finE n p).VarsLt (outq n p) := by
  have h4 := nInq_ge n p
  refine ⟨show Prm.K₁ n p < _ by unfold outq; omega, sumF_varsLt _ _ fun i hi => ?_⟩
  show obq n p i + (2 * AddrP.Nm n + 6) < _
  have hB : Bq n = 2 * AddrP.Nm n + 7 := rfl
  unfold obq outq
  have : (i + 1) * Bq n ≤ Prm.J n * Bq n := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at this
  omega

theorem progQ_ok : XLetsOK (progQ n p) (nInq n p) := by
  unfold progQ
  refine xLetsOK_append.2 ⟨blksQ_ok n p _ le_rfl, ?_⟩
  intro j hj
  simp only [List.length_singleton] at hj
  obtain rfl : j = 0 := by omega
  show (finE n p).VarsLt _
  rw [blksQ_length, Nat.add_zero]
  exact finE_vars n p

end Lengths

end WireQ

end Refined

end LinearQuerySynthesis
