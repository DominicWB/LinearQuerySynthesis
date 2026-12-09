/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.LevelProg

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The levels along an addressed history as one circuit

Along an address, the refined evaluator computes the matrix of every level: the child of the
level-`(i+1)` matrix at the grid point `z_{i+1}` held in the register of level `i + 1`. This file
composes the programs of the levels into one program.

* `seqProg`, `seq_ok`, `seq_fix`, `seq_allIn`: the sequential composition of two programs through
  an adapter of copies.
* `matIn`: the words of a matrix; `selIn_matIn`: they are the input words of a level.
* `chP`: the program of the levels `i, …, 1`, reading the words of the grid points of the levels
  and the words of the level-`i` matrix; `stepM`: the child of a level, as in the evaluator
  `qTreeB` with the one-pass selector (`qTreeB_child`).
* **`chain_parts`**: on a schedule with `d ≥ 256`, `s = ⌊d/128⌋` at every level, scales of the
  children equal to `stepBits`, word-length bounds `LvW` at every level, precision `τ₀ = (1 / 2) ^ Dτ` with `τ₀ ≤ 1 / 16` (`:351`), a supplied matrix `U` with
  denominator bound `∀ x y, DenC (2 ^ eS i) (U x y)`, and a unitary `Uc ∈ Matrix.unitaryGroup` with
  `‖cm U - Uc‖ ≤ τ₀ · 17^{-i}`, the values of the chain are a fixed point in range (with input-wire
  range `InRange W` guarded by `0 < i`), and hold the level matrices along the history (`ChOut`).
* **`chain_circuit`**: at positive depth `i + 1`, the Boolean circuit of the chain holds these words.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace ChainC

open SLC XC Exec CholE Matrix

/-! ### Values in range -/

theorem wexp_inRange {W : ℕ} {v : ℕ → ℤ} : ∀ {x : WExp}, x.AllIn W v → InRange W (x.eval v)
  | .var _, h => h
  | .cst _, h => h
  | .add _ _, h => h.2.2
  | .sub _ _, h => h.2.2
  | .mul _ _, h => h.2.2
  | .sar _ _, h => h.2

theorem xe_inRange {W : ℕ} {v : ℕ → ℤ} : ∀ {x : XE}, x.AllIn W v → InRange W (x.eval v)
  | .e _, h => wexp_inRange h
  | .div _ _, h => h
  | .sqrt _, h => h

/-- The values computed by a program are in range. -/
theorem fix_inRange {xs : List XE} {F : ℕ → ℤ} {t W : ℕ} (hfix : XIsFix xs F t)
    (hall : ∀ y ∈ xs, y.AllIn W F) {u : ℕ} (hu1 : t ≤ u) (hu2 : u < t + xs.length) :
    InRange W (F u) := by
  obtain ⟨j, rfl⟩ : ∃ j, u = t + j := ⟨u - t, by omega⟩
  have hj : j < xs.length := by omega
  rw [hfix j hj]
  exact xe_inRange (hall _ (List.getElem_mem hj))

/-! ### Sequential composition -/

section Seq

/-- The adapter copying the words `ad p`, `p < nB`. -/
def adapt (nB : ℕ) (ad : ℕ → ℕ) : List XE := List.ofFn fun p : Fin nB => XE.e (WExp.var (ad p))

/-- **Sequential composition**: the program `A` on `nA` inputs, an adapter of `nB` copies, and the
program `B` reading the adapter. -/
def seqProg (nA nB : ℕ) (A : List XE) (ad : ℕ → ℕ) (B : List XE) : List XE :=
  A ++ (adapt nB ad ++ B.map (XE.shift (nA + A.length)))

/-- The values of a sequential composition: those of `A` below `o`, those of `B` from `o` on. -/
def seqV (o : ℕ) (FA FB : ℕ → ℤ) (u : ℕ) : ℤ := if u < o then FA u else FB (u - o)

variable {nA nB : ℕ} {A B : List XE} {ad : ℕ → ℕ}

theorem adapt_length : (adapt nB ad).length = nB := List.length_ofFn

theorem seqProg_length : (seqProg nA nB A ad B).length = A.length + (nB + B.length) := by
  simp [seqProg, adapt]

theorem seq_ok (hA : XLetsOK A nA) (had : ∀ p < nB, ad p < nA + A.length) (hB : XLetsOK B nB) :
    XLetsOK (seqProg nA nB A ad B) nA := by
  unfold seqProg
  refine xLetsOK_append.2 ⟨hA, xLetsOK_append.2 ⟨?_, ?_⟩⟩
  · exact xLetsOK_ofFn_of_lt fun p => had p p.2
  · have := xLetsOK_map_shift (b := nA + A.length) hB
    rw [adapt_length]
    rwa [Nat.add_comm nB] at this

theorem seq_fix (hA : XLetsOK A nA) (hB : XLetsOK B nB) {FA FB : ℕ → ℤ}
    (hfA : XIsFix A FA nA) (hfB : XIsFix B FB nB) (had : ∀ p < nB, ad p < nA + A.length)
    (hl : ∀ p < nB, FB p = FA (ad p)) :
    XIsFix (seqProg nA nB A ad B) (seqV (nA + A.length) FA FB) nA := by
  unfold seqProg
  refine xIsFix_append.2 ⟨?_, xIsFix_append.2 ⟨?_, ?_⟩⟩
  · exact xIsFix_congr hA (fun u hu => by rw [seqV, ite_eq_left hu]) hfA
  · refine xIsFix_ofFn.2 fun p => ?_
    show seqV (nA + A.length) FA FB (nA + A.length + p) = seqV (nA + A.length) FA FB (ad p)
    rw [seqV, ite_eq_right (by omega), Nat.add_sub_cancel_left, seqV, ite_eq_left (had p p.2)]
    exact hl p p.2
  · have h1 : XIsFix B (fun u => seqV (nA + A.length) FA FB (u + (nA + A.length))) nB :=
      xIsFix_congr hB (fun u _ => by rw [seqV, ite_eq_right (by omega), Nat.add_sub_cancel]) hfB
    have := xIsFix_map_shift h1
    rw [adapt_length]
    rwa [Nat.add_comm nB] at this

theorem seq_allIn {W : ℕ} (hA : XLetsOK A nA) (hB : XLetsOK B nB) {FA FB : ℕ → ℤ}
    (hAall : ∀ y ∈ A, y.AllIn W FA ∧ y.Pre FA) (hBall : ∀ y ∈ B, y.AllIn W FB ∧ y.Pre FB)
    (had : ∀ p < nB, ad p < nA + A.length) (hr : ∀ p < nB, InRange W (FA (ad p))) :
    ∀ y ∈ seqProg nA nB A ad B, y.AllIn W (seqV (nA + A.length) FA FB) ∧
      y.Pre (seqV (nA + A.length) FA FB) := by
  intro y hy
  simp only [seqProg, List.mem_append] at hy
  rcases hy with hy | hy | hy
  · have hl := StageC.varsLt_of_mem hA hy
    have hv : ∀ u < nA + A.length, FA u = seqV (nA + A.length) FA FB u := fun u hu => by
      rw [seqV, ite_eq_left hu]
    exact ⟨XE.allIn_congr hl hv (hAall y hy).1, XE.pre_congr hl hv (hAall y hy).2⟩
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    refine ⟨?_, trivial⟩
    show InRange W (seqV (nA + A.length) FA FB (ad p))
    rw [seqV, ite_eq_left (had p p.2)]
    exact hr p p.2
  · exact StageC.allIn_pre_shift hB (fun u _ => by
      rw [seqV, ite_eq_right (by omega), Nat.add_sub_cancel]) hBall y hy

theorem adapt_size (nB : ℕ) (ad : ℕ → ℕ) : xletsSize (adapt nB ad) = 0 := by
  simp [adapt, xletsSize_ofFn, XE.size, WExp.size]

/-- The adapter costs nothing: copies are wires. -/
theorem seqProg_size (nA nB : ℕ) (A : List XE) (ad : ℕ → ℕ) (B : List XE) :
    xletsSize (seqProg nA nB A ad B) = xletsSize A + xletsSize B := by
  simp only [seqProg, xletsSize_append, adapt_size, xletsSize_map_shift, zero_add]

end Seq

/-! ### The words of a matrix -/

section Words

theorem pos_of_lt_sq {q d : ℕ} (h : q < d * d) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp at h
  · exact hd

/-- The words of a `d × d` matrix at scale `2^e`: the numerators of the real parts in row-major
order, then those of the imaginary parts. -/
def matIn (d e : ℕ) (M : Matrix (Fin d) (Fin d) QC) (q : ℕ) : ℤ :=
  if h : q < d * d then
    numQ e (M ⟨q / d, Nat.div_lt_of_lt_mul h⟩ ⟨q % d, Nat.mod_lt _ (pos_of_lt_sq h)⟩).re
  else if h' : q < 2 * (d * d) then
    numQ e (M ⟨(q - d * d) / d, Nat.div_lt_of_lt_mul (by omega)⟩
      ⟨(q - d * d) % d, Nat.mod_lt _ (pos_of_lt_sq (q := q - d * d) (by omega))⟩).im
  else 0

theorem finSum_toIx {k s x : ℕ} (hx : x < k + s) :
    finSumFinEquiv (ChildC.toIx (k := k) (s := s) x hx) = ⟨x, hx⟩ := by
  unfold ChildC.toIx
  split_ifs with h
  · ext; simp
  · ext; simp; omega

/-- **The input words of a level are the words of its matrix.** -/
theorem selIn_matIn {k s e : ℕ} (M : Matrix (Fin (k + s)) (Fin (k + s)) QC) (q : ℕ) :
    SelC.selIn k s (StageC.vrOf e (M.submatrix finSumFinEquiv finSumFinEquiv))
      (StageC.viOf e (M.submatrix finSumFinEquiv finSumFinEquiv)) q = matIn (k + s) e M q := by
  unfold SelC.selIn ChildC.inpC matIn StageC.vrOf StageC.viOf
  by_cases h1 : q < (k + s) * (k + s)
  · have hd := pos_of_lt_sq h1
    rw [ite_eq_left h1, dite_eq_left h1,
      dite_eq_left (show q / (k + s) < k + s ∧ q % (k + s) < k + s from
        ⟨Nat.div_lt_of_lt_mul h1, Nat.mod_lt _ hd⟩)]
    simp only [Matrix.submatrix_apply, finSum_toIx]
  · rw [ite_eq_right h1, dite_eq_right h1]
    by_cases h2 : q < 2 * ((k + s) * (k + s))
    · have hd := pos_of_lt_sq (q := q - (k + s) * (k + s)) (d := k + s) (by omega)
      rw [ite_eq_left h2, dite_eq_left h2,
        dite_eq_left (show (q - (k + s) * (k + s)) / (k + s) < k + s ∧
          (q - (k + s) * (k + s)) % (k + s) < k + s from
          ⟨Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ hd⟩)]
      simp only [Matrix.submatrix_apply, finSum_toIx]
    · rw [ite_eq_right h2, dite_eq_right h2]
      split_ifs <;> rfl

/-- **The child words of a level are the words of the child matrix.** -/
theorem child_word {k : ℕ} {G : ℕ → ℤ} {o b : ℕ} {C : Matrix (Fin k) (Fin k) QC}
    (hre : ∀ x c : Fin k, G (o + (x * k + c)) = numQ b (C x c).re)
    (him : ∀ x c : Fin k, G (o + (k * k + (x * k + c))) = numQ b (C x c).im) {q : ℕ}
    (hq : q < 2 * (k * k)) : G (o + q) = matIn k b C q := by
  unfold matIn
  by_cases h1 : q < k * k
  · rw [dite_eq_left h1]
    have hd := pos_of_lt_sq h1
    have := hre ⟨q / k, Nat.div_lt_of_lt_mul h1⟩ ⟨q % k, Nat.mod_lt _ hd⟩
    simp only at this
    rwa [Nat.div_add_mod' q k] at this
  · rw [dite_eq_right h1, dite_eq_left hq]
    have hd := pos_of_lt_sq (q := q - k * k) (d := k) (by omega)
    have := him ⟨(q - k * k) / k, Nat.div_lt_of_lt_mul (by omega)⟩
      ⟨(q - k * k) % k, Nat.mod_lt _ hd⟩
    simp only at this
    rwa [Nat.div_add_mod' (q - k * k) k, show k * k + (q - k * k) = q by omega] at this

end Words

/-! ### The chain of levels -/

section Chain

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

/-- The matrix of level `i`. -/
abbrev Mat (d₀ : ℕ) (s : ℕ → ℕ) (i : ℕ) : Type := Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC

/-- The number of inputs of the chain of the levels `i, …, 1`: the words of the grid points of
the levels `1, …, i`, then the words of the level-`i` matrix. -/
def inCh (L m d₀ : ℕ) (s : ℕ → ℕ) (i : ℕ) : ℕ :=
  i * (1 + L * m) + 2 * (dimR d₀ s i * dimR d₀ s i)

/-- The program of level `i + 1` (accuracy `2^{-(Dτ + 5(i+1))}`, matrix at scale `2^{eS(i+1)}`). -/
def PL (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m) (eS : ℕ → ℕ) (i : ℕ) :
    List XE :=
  LevelC.lvP (dimR d₀ s i) (s (i + 1)) L m (Dτ + 5 * (i + 1)) (eS (i + 1)) W (Kf (s (i + 1)))

/-- The position of word `q` of the child in the values of the program of level `i + 1`. -/
def chPos (L m d₀ : ℕ) (s : ℕ → ℕ) (i q : ℕ) : ℕ :=
  LevelC.oB (dimR d₀ s i) (s (i + 1)) (1 + L * m) +
    (StageC.oA (dimR d₀ s i) (s (i + 1)) (1 + L * m) (estar L) +
      (ChildC.oF (dimR d₀ s i) (s (i + 1)) + q))

/-- The adapter below level `i + 1`: the grid words of the levels `1, …, i`, then the child words. -/
def adCh (L m d₀ : ℕ) (s : ℕ → ℕ) (i p : ℕ) : ℕ :=
  if p < i * (1 + L * m) then p else i * (1 + L * m) + chPos L m d₀ s i (p - i * (1 + L * m))

/-- **The program of the chain** of the levels `i, …, 1`. -/
def chP (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m) (eS : ℕ → ℕ) :
    ℕ → List XE
  | 0 => []
  | i + 1 => seqProg (inCh L m d₀ s (i + 1)) (inCh L m d₀ s i)
      ((PL L m d₀ W Dτ s Kf eS i).map (XE.shift (i * (1 + L * m)))) (adCh L m d₀ s i)
      (chP L m d₀ W Dτ s Kf eS i)

omit [DecidableEq 𝔽] in
/-- **The size of the chain** is the sum of the sizes of the programs of its levels. -/
theorem chP_size (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m) (eS : ℕ → ℕ) :
    ∀ i, xletsSize (chP L m d₀ W Dτ s Kf eS i) =
      ∑ l ∈ Finset.range i, xletsSize (PL L m d₀ W Dτ s Kf eS l)
  | 0 => by simp [chP, xletsSize]
  | i + 1 => by
    rw [chP, seqProg_size, xletsSize_map_shift, chP_size L m d₀ W Dτ s Kf eS i,
      Finset.sum_range_succ, Nat.add_comm]

/-- **The child of a level**, as in the evaluator: the child `childQB` of the level-`(i+1)` matrix
with the one-pass row permutation at the grid point `z`, accuracy `2^{-(Dτ + 5(i+1))}`. -/
noncomputable def stepM (L m d₀ Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m) (i : ℕ)
    (U : Mat d₀ s (i + 1)) (z : BGrid L m) : Mat d₀ s i :=
  (Bin.childQB (U.submatrix finSumFinEquiv finSumFinEquiv)
    (onePassPerm (U.submatrix finSumFinEquiv finSumFinEquiv)) (Kf (s (i + 1)))
    (Dτ + 5 * (i + 1)) z).get

/-- The grid words of the levels: the words of `zs (j + 1)` from `j (1 + L m)` on. -/
def zIn (L m : ℕ) (zs : ℕ → BGrid L m) (u : ℕ) : ℤ :=
  PhaseC.gridWord (zs (u / (1 + L * m) + 1)) (u % (1 + L * m))

/-- The input words of the chain of `i` levels. -/
def chIn (L m d₀ : ℕ) (s : ℕ → ℕ) (eS : ℕ → ℕ) (i : ℕ) (U : Mat d₀ s i) (zs : ℕ → BGrid L m)
    (u : ℕ) : ℤ :=
  if u < i * (1 + L * m) then zIn L m zs u else matIn (dimR d₀ s i) (eS i) U (u - i * (1 + L * m))

/-- The values of the program of level `i + 1` in the frame of the chain. -/
noncomputable def FAv (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m)
    (eS : ℕ → ℕ) (i : ℕ) (U : Mat d₀ s (i + 1)) (zs : ℕ → BGrid L m) (u : ℕ) : ℤ :=
  if u < i * (1 + L * m) then zIn L m zs u
  else LevelC.lvVal (dimR d₀ s i) (s (i + 1)) L m (Dτ + 5 * (i + 1)) (eS (i + 1)) W
    (Kf (s (i + 1))) (U.submatrix finSumFinEquiv finSumFinEquiv) (zs (i + 1))
    (u - i * (1 + L * m))

/-- **The values of the chain.** -/
noncomputable def chV (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m)
    (eS : ℕ → ℕ) : (i : ℕ) → Mat d₀ s i → (ℕ → BGrid L m) → ℕ → ℤ
  | 0, U, zs => chIn L m d₀ s eS 0 U zs
  | i + 1, U, zs => seqV (inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length)
      (FAv L m d₀ W Dτ s Kf eS i U zs)
      (chV L m d₀ W Dτ s Kf eS i (stepM L m d₀ Dτ s Kf i U (zs (i + 1))) zs)

/-- **The words of the matrices along the history**: at base `b`, the values `F` hold the words of
the level-`i` matrix `U` after the grid words, and those of every lower level along the history
`zs`. -/
def ChOut (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m) (eS : ℕ → ℕ)
    (F : ℕ → ℤ) (zs : ℕ → BGrid L m) : (i : ℕ) → ℕ → Mat d₀ s i → Prop
  | 0, b, U => ∀ q < 2 * (dimR d₀ s 0 * dimR d₀ s 0), F (b + q) = matIn (dimR d₀ s 0) (eS 0) U q
  | i + 1, b, U => (∀ q < 2 * (dimR d₀ s (i + 1) * dimR d₀ s (i + 1)),
        F (b + ((i + 1) * (1 + L * m) + q)) = matIn (dimR d₀ s (i + 1)) (eS (i + 1)) U q) ∧
      ChOut L m d₀ W Dτ s Kf eS F zs i
        (b + (inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length))
        (stepM L m d₀ Dτ s Kf i U (zs (i + 1)))

/-- The word-length conditions of level `l + 1`. -/
def LvW (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (eS : ℕ → ℕ) (l : ℕ) : Prop :=
  SelC.Tb (dimR d₀ s l) (s (l + 1)) (SelC.Mv (dimR d₀ s l) (s (l + 1)) (eS (l + 1))
      (onePassSelBits (dimR d₀ s l + s (l + 1))) (onePassMeshBits (dimR d₀ s l + s (l + 1)) (s (l + 1)))
      (SelC.selB (dimR d₀ s l) (s (l + 1)))) < 2 ^ (W - 1) ∧
    ChildC.Bd (dimR d₀ s l) (s (l + 1)) (eS (l + 1)) (phaseBits (s (l + 1)) (estar L) (Dτ + 5 * (l + 1)))
      (cholBits (dimR d₀ s l) (s (l + 1)) (Dτ + 5 * (l + 1)))
      (stepBits (dimR d₀ s l) (s (l + 1)) (Dτ + 5 * (l + 1))) < 2 ^ (W - 1) ∧
    PhaseC.Tph (1 + L * m) (estar L) (phaseBits (s (l + 1)) (estar L) (Dτ + 5 * (l + 1))) <
      2 ^ (W - 1)

variable {L m d₀ W Dτ : ℕ} {s : ℕ → ℕ} {Kf : (s : ℕ) → Bin.Code 𝔽 s m} {eS : ℕ → ℕ}

omit [DecidableEq 𝔽] in
/-- **The history of the evaluator**: the subtree of `qTreeB` with the one-pass selector at the
grid point `z` is the tree of the child `stepM`. -/
theorem qTreeB_child (Q prec bB bR bZ : ℕ) (hd0 : 1 ≤ d₀) (i : ℕ) (U : Mat d₀ s (i + 1))
    (z : BGrid L m) :
    (Bin.qTreeB (L := L) RowSelector.onePass Q prec bB bR bZ Dτ Kf d₀ hd0 s (i + 1) U).2 z =
      Bin.qTreeB (L := L) RowSelector.onePass Q prec bB bR bZ Dτ Kf d₀ hd0 s i
        (stepM L m d₀ Dτ s Kf i U z) := rfl

omit [DecidableEq 𝔽] in
theorem chOut_shift {F G : ℕ → ℤ} {zs : ℕ → BGrid L m} {o : ℕ} (hG : ∀ u, G (o + u) = F u) :
    ∀ (i b : ℕ) (U : Mat d₀ s i), ChOut L m d₀ W Dτ s Kf eS F zs i b U →
      ChOut L m d₀ W Dτ s Kf eS G zs i (o + b) U
  | 0, b, U, h => fun q hq => by rw [Nat.add_assoc, hG]; exact h q hq
  | i + 1, b, U, h => ⟨fun q hq => by rw [Nat.add_assoc, hG]; exact h.1 q hq, by
      have := chOut_shift hG i _ _ h.2
      rw [Nat.add_assoc]; exact this⟩

theorem zIn_eq {zs : ℕ → BGrid L m} {i v : ℕ} (hv : v < 1 + L * m) :
    zIn L m zs (i * (1 + L * m) + v) = PhaseC.gridWord (zs (i + 1)) v := by
  have h0 : 0 < 1 + L * m := by omega
  unfold zIn
  rw [show (i * (1 + L * m) + v) / (1 + L * m) = i by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt hv, zero_add],
    show (i * (1 + L * m) + v) % (1 + L * m) = v by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]

omit [DecidableEq 𝔽] in
theorem den_stepM (i : ℕ) (U : Mat d₀ s (i + 1)) (z : BGrid L m) (x y : Fin (dimR d₀ s i)) :
    DenC (2 ^ stepBits (dimR d₀ s i) (s (i + 1)) (Dτ + 5 * (i + 1)))
      (stepM L m d₀ Dτ s Kf i U z x y) := by
  simp only [stepM, Bin.childQB, feedbackC, QArr.get_ofMat]
  exact DenC.rnd _ _

/-- **The chain of levels as a program.** -/
theorem chain_parts {τ₀ : ℝ} (hτ₀ : τ₀ = (1 / 2 : ℝ) ^ Dτ) (hτ1 : τ₀ ≤ 1 / 16)
    (zs : ℕ → BGrid L m) : ∀ (i : ℕ),
    (∀ l < i, 256 ≤ dimR d₀ s (l + 1) ∧ s (l + 1) = dimR d₀ s (l + 1) / 128) →
    (∀ l < i, eS l = stepBits (dimR d₀ s l) (s (l + 1)) (Dτ + 5 * (l + 1))) →
    (∀ l < i, LvW L m d₀ W Dτ s eS l) →
    ∀ (U : Mat d₀ s i), (∀ x y, DenC (2 ^ eS i) (U x y)) →
    ∀ (Uc : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ),
    Uc ∈ Matrix.unitaryGroup (Fin (dimR d₀ s i)) ℂ → ‖cm U - Uc‖ ≤ τ₀ * (1 / 17) ^ i →
    XLetsOK (chP L m d₀ W Dτ s Kf eS i) (inCh L m d₀ s i) ∧
      XIsFix (chP L m d₀ W Dτ s Kf eS i) (chV L m d₀ W Dτ s Kf eS i U zs) (inCh L m d₀ s i) ∧
      (∀ y ∈ chP L m d₀ W Dτ s Kf eS i, y.AllIn W (chV L m d₀ W Dτ s Kf eS i U zs) ∧
        y.Pre (chV L m d₀ W Dτ s Kf eS i U zs)) ∧
      (∀ u < inCh L m d₀ s i, chIn L m d₀ s eS i U zs u = chV L m d₀ W Dτ s Kf eS i U zs u) ∧
      (∀ u < i * (1 + L * m), InRange W (zIn L m zs u)) ∧
      (0 < i → ∀ u < inCh L m d₀ s i, InRange W (chV L m d₀ W Dτ s Kf eS i U zs u)) ∧
      ChOut L m d₀ W Dτ s Kf eS (chV L m d₀ W Dτ s Kf eS i U zs) zs i 0 U := by
  have hτ0 : 0 ≤ τ₀ := by rw [hτ₀]; positivity
  have hnZ : 0 < 1 + L * m := by omega
  intro i
  induction i with
  | zero =>
    intro _ _ _ U _ Uc _ _
    refine ⟨fun j hj => absurd hj (by simp [chP]), fun j hj => absurd hj (by simp [chP]),
      fun y hy => absurd hy (by simp [chP]), fun u _ => rfl, fun u hu => by simp at hu,
      fun h => absurd h (lt_irrefl 0), fun q _ => ?_⟩
    show chIn L m d₀ s eS 0 U zs (0 + q) = _
    rw [chIn, ite_eq_right (by simp), zero_mul, Nat.sub_zero, zero_add]
  | succ i ih =>
    intro hstep heS hW U hden Uc hUc hUe
    -- the parameters of level `i + 1`
    set k := dimR d₀ s i with hk
    set s' := s (i + 1) with hs'
    set t := Dτ + 5 * (i + 1) with ht
    have hdim : dimR d₀ s (i + 1) = k + s' := rfl
    obtain ⟨h256, hsdef⟩ := hstep i (by omega)
    rw [hdim] at h256 hsdef
    obtain ⟨hWM, hB, hTW⟩ := hW i (by omega)
    set e' : Fin k ⊕ Fin s' ≃ Fin (k + s') := finSumFinEquiv with he'
    set V' : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC := U.submatrix e' e' with hV'
    set Uc' : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') ℂ := Uc.submatrix e' e' with hUc'
    have hden' : ∀ x y, DenC (2 ^ eS (i + 1)) (V' x y) := fun x y => hden _ _
    have hUc'u : Uc' ∈ Matrix.unitaryGroup (Fin k ⊕ Fin s') ℂ :=
      WCirc.submatrix_equiv_mem_unitaryGroup hUc e'
    set τ := τ₀ * (1 / 17 : ℝ) ^ (i + 1) with hτdef
    have hp1 : ((1 : ℝ) / 17) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hτle : τ ≤ τ₀ := mul_le_of_le_one_right hτ0 hp1
    have hUe' : ‖cm V' - Uc'‖ ≤ τ := by
      have e1 : cm V' - Uc' = (cm U - Uc).submatrix e' e' := by ext x y; rfl
      rw [e1]
      exact (norm_submatrix_le (cm U - Uc) e'.injective e'.injective).trans hUe
    -- the level
    obtain ⟨lok, lfix, lall, lin, lout⟩ := LevelC.level_parts V' hden' h256 hsdef hUc'u hUe'
      (hτle.trans hτ1) (Kf s') t (zs (i + 1)) hWM hB hTW
    -- the child and its tolerance
    set U' := stepM L m d₀ Dτ s Kf i U (zs (i + 1)) with hU'
    have hden2 : ∀ x y, DenC (2 ^ eS i) (U' x y) := fun x y => by
      rw [heS i (by omega)]; exact den_stepM i U (zs (i + 1)) x y
    have hk1 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exfalso
        rw [h0, zero_add] at hsdef h256
        rw [← hs'] at hsdef
        omega
      · exact h0
    have hred := Bin.reduceStepB_spec_sel (L := L) RowSelector.onePass V' (Sum.inl ⟨0, hk1⟩)
      h256 hsdef hUc'u hUe' (hτle.trans hτ1) (Kf s') t (zs (i + 1))
    set π := onePassPerm V' with hπ
    set Uc2 := feedback (permMat π⁻¹ * Uc')
      (Refined.binPhase (Kf s').coord (Kf s').α (zs (i + 1))) with hUc2
    have hUc2u : Uc2 ∈ Matrix.unitaryGroup (Fin k) ℂ :=
      feedback_mem_unitaryGroup (Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hUc'u)
        (Bin.binPhase_mem_unitaryGroup (Kf s') (zs (i + 1))) hred.1 (by norm_num)
    have hUe2 : ‖cm U' - Uc2‖ ≤ τ₀ * (1 / 17) ^ i := by
      have h17 := pow_half_le_17 Dτ i
      rw [← hτ₀] at h17
      have e17 : τ₀ * (1 / 17 : ℝ) ^ i = 17 * τ := by rw [hτdef, pow_succ]; ring
      rw [e17]
      have h2 : ‖cm U' - Uc2‖ ≤ 16 * τ + (1 / 2 : ℝ) ^ (Dτ + 5 * (i + 1)) := hred.2
      linarith
    obtain ⟨bok, bfix, ball, bin, bz, -, bout⟩ :=
      ih (fun l hl => hstep l (by omega)) (fun l hl => heS l (by omega))
        (fun l hl => hW l (by omega)) U' hden2 Uc2 hUc2u hUe2
    -- the composition
    have hnW : StageC.nW k s' = 2 * ((k + s') * (k + s')) := rfl
    have hinS : inCh L m d₀ s (i + 1) = (1 + L * m) + StageC.nW k s' + i * (1 + L * m) := by
      unfold inCh; rw [hdim, hnW, Nat.succ_mul]; ring
    have hinB : inCh L m d₀ s i = i * (1 + L * m) + 2 * (k * k) := rfl
    set A := (PL L m d₀ W Dτ s Kf eS i).map (XE.shift (i * (1 + L * m))) with hA
    have hAl : A.length = (PL L m d₀ W Dτ s Kf eS i).length := by rw [hA, List.length_map]
    have hPL : PL L m d₀ W Dτ s Kf eS i = LevelC.lvP k s' L m t (eS (i + 1)) W (Kf s') := rfl
    set FA := FAv L m d₀ W Dτ s Kf eS i U zs with hFA
    set FB := chV L m d₀ W Dτ s Kf eS i U' zs with hFB
    have hFAlv : ∀ u, FA (u + i * (1 + L * m)) = LevelC.lvVal k s' L m t (eS (i + 1)) W (Kf s') V'
        (zs (i + 1)) u := fun u => by
      rw [hFA, FAv, ite_eq_right (by omega), Nat.add_sub_cancel]
    have hAok : XLetsOK A (inCh L m d₀ s (i + 1)) := by
      have := xLetsOK_map_shift (b := i * (1 + L * m)) lok
      rw [hinS]; rwa [← hPL] at this
    have hpos : ∀ q < 2 * (k * k), (1 + L * m) + StageC.nW k s' ≤ chPos L m d₀ s i q ∧
        chPos L m d₀ s i q < (1 + L * m) + StageC.nW k s' + (PL L m d₀ W Dτ s Kf eS i).length := by
      intro q hq
      refine ⟨?_, ?_⟩
      · show (1 + L * m) + StageC.nW k s' ≤ LevelC.oB k s' (1 + L * m) +
          (StageC.oA k s' (1 + L * m) (estar L) + (ChildC.oF k s' + q))
        unfold LevelC.oB; rw [hnW]
        have := LevelC.nW_le_oO (k := k) (s := s'); rw [hnW] at this; omega
      · rw [hPL]; exact LevelC.child_lt_lvP k s' L m t (eS (i + 1)) W (Kf s') hq
    have had : ∀ p < inCh L m d₀ s i,
        adCh L m d₀ s i p < inCh L m d₀ s (i + 1) + A.length := by
      intro p hp
      rw [hAl, hinS]
      unfold adCh
      by_cases h : p < i * (1 + L * m)
      · rw [ite_eq_left h]; omega
      · rw [ite_eq_right h]
        have := (hpos (p - i * (1 + L * m)) (by rw [hinB] at hp; omega)).2
        omega
    have hFAin : ∀ u < inCh L m d₀ s (i + 1),
        chIn L m d₀ s eS (i + 1) U zs u = FA u := by
      intro u hu
      rw [hinS] at hu
      rw [hFA, FAv, chIn]
      by_cases h1 : u < i * (1 + L * m)
      · rw [ite_eq_left h1, ite_eq_left (by rw [Nat.succ_mul]; omega)]
      · rw [ite_eq_right h1]
        obtain ⟨v, rfl⟩ : ∃ v, u = i * (1 + L * m) + v := ⟨u - i * (1 + L * m), by omega⟩
        rw [Nat.add_sub_cancel_left, ← (lin v (by omega)).1]
        unfold LevelC.lvInW LevelC.lvIn
        by_cases h2 : v < (1 + L * m)
        · rw [ite_eq_left (by rw [Nat.succ_mul]; omega), ite_eq_left h2, zIn_eq h2]
        · rw [ite_eq_right (by rw [Nat.succ_mul]; omega), ite_eq_right h2,
            show i * (1 + L * m) + v - (i + 1) * (1 + L * m) = v - (1 + L * m) by
              rw [Nat.succ_mul]; omega]
          exact (selIn_matIn (k := k) (s := s') (e := eS (i + 1)) U (v - (1 + L * m))).symm
    have hl : ∀ p < inCh L m d₀ s i, FB p = FA (adCh L m d₀ s i p) := by
      intro p hp
      rw [← bin p hp, chIn]
      unfold adCh
      by_cases h : p < i * (1 + L * m)
      · rw [ite_eq_left h, ite_eq_left h, hFA, FAv, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, Nat.add_comm (i * (1 + L * m)), hFAlv]
        have hq : p - i * (1 + L * m) < 2 * (k * k) := by rw [hinB] at hp; omega
        rw [heS i (by omega)]
        have hre : ∀ x c : Fin k, LevelC.lvVal k s' L m t (eS (i + 1)) W (Kf s') V' (zs (i + 1))
            (LevelC.oB k s' (1 + L * m) + (StageC.oA k s' (1 + L * m) (estar L) + ChildC.oF k s') +
              (↑x * k + ↑c)) = numQ (stepBits k s' t) (U' x c).re := fun x c => by
          rw [show LevelC.oB k s' (1 + L * m) + (StageC.oA k s' (1 + L * m) (estar L) +
              ChildC.oF k s') + (↑x * k + ↑c) = LevelC.oB k s' (1 + L * m) +
              (StageC.oA k s' (1 + L * m) (estar L) + ChildC.fRI k s' x c) by
                unfold ChildC.fRI; omega]
          exact (lout x c).1
        have him : ∀ x c : Fin k, LevelC.lvVal k s' L m t (eS (i + 1)) W (Kf s') V' (zs (i + 1))
            (LevelC.oB k s' (1 + L * m) + (StageC.oA k s' (1 + L * m) (estar L) + ChildC.oF k s') +
              (k * k + (↑x * k + ↑c))) = numQ (stepBits k s' t) (U' x c).im := fun x c => by
          rw [show LevelC.oB k s' (1 + L * m) + (StageC.oA k s' (1 + L * m) (estar L) +
              ChildC.oF k s') + (k * k + (↑x * k + ↑c)) = LevelC.oB k s' (1 + L * m) +
              (StageC.oA k s' (1 + L * m) (estar L) + ChildC.fII k s' x c) by
                unfold ChildC.fII; omega]
          exact (lout x c).2
        have hcw := child_word hre him hq
        have hpos' : chPos L m d₀ s i (p - i * (1 + L * m)) = LevelC.oB k s' (1 + L * m) +
            (StageC.oA k s' (1 + L * m) (estar L) + ChildC.oF k s') + (p - i * (1 + L * m)) := by
          show LevelC.oB k s' (1 + L * m) + (StageC.oA k s' (1 + L * m) (estar L) +
            (ChildC.oF k s' + (p - i * (1 + L * m)))) = _
          omega
        rw [hpos', hcw]
    have hAfix : XIsFix A FA (inCh L m d₀ s (i + 1)) := by
      have h1 : XIsFix (PL L m d₀ W Dτ s Kf eS i) (fun u => FA (u + i * (1 + L * m)))
          ((1 + L * m) + StageC.nW k s') := by
        rw [hPL]
        exact xIsFix_congr lok (fun u _ => (hFAlv u).symm) lfix
      have := xIsFix_map_shift h1
      rwa [← hinS] at this
    have hAall : ∀ y ∈ A, y.AllIn W FA ∧ y.Pre FA := by
      rw [hA, hPL]
      exact StageC.allIn_pre_shift lok (fun u _ => (hFAlv u).symm) lall
    have hr : ∀ p < inCh L m d₀ s i, InRange W (FA (adCh L m d₀ s i p)) := by
      intro p hp
      unfold adCh
      by_cases h : p < i * (1 + L * m)
      · rw [ite_eq_left h, hFA, FAv, ite_eq_left h]; exact bz p h
      · rw [ite_eq_right h, Nat.add_comm (i * (1 + L * m)), hFAlv]
        have hq : p - i * (1 + L * m) < 2 * (k * k) := by rw [hinB] at hp; omega
        obtain ⟨h1, h2⟩ := hpos _ hq
        rw [hPL] at h2
        exact fix_inRange lfix (fun y hy => (lall y hy).1) h1 h2
    have hseqfix := seq_fix hAok bok hAfix bfix had hl
    have hseqall := seq_allIn hAok bok hAall ball had hr
    have hchV : chV L m d₀ W Dτ s Kf eS (i + 1) U zs =
        seqV (inCh L m d₀ s (i + 1) + A.length) FA FB := by
      rw [hAl]; rfl
    have hchP : chP L m d₀ W Dτ s Kf eS (i + 1) =
        seqProg (inCh L m d₀ s (i + 1)) (inCh L m d₀ s i) A (adCh L m d₀ s i)
          (chP L m d₀ W Dτ s Kf eS i) := rfl
    have hagree : ∀ u < inCh L m d₀ s (i + 1),
        chIn L m d₀ s eS (i + 1) U zs u = chV L m d₀ W Dτ s Kf eS (i + 1) U zs u := by
      intro u hu
      rw [hFAin u hu, hchV, seqV, ite_eq_left (by omega)]
    refine ⟨?_, ?_, ?_, hagree, ?_, ?_, ?_⟩
    · rw [hchP]; exact seq_ok hAok had bok
    · rw [hchP, hchV]; exact hseqfix
    · rw [hchP, hchV]; exact hseqall
    · intro u hu
      by_cases h1 : u < i * (1 + L * m)
      · exact bz u h1
      · obtain ⟨v, rfl⟩ : ∃ v, u = i * (1 + L * m) + v := ⟨u - i * (1 + L * m), by omega⟩
        have hv : v < (1 + L * m) := by rw [Nat.succ_mul] at hu; omega
        rw [zIn_eq hv]
        have := lin v (by omega)
        unfold LevelC.lvInW LevelC.lvIn at this
        rw [ite_eq_left hv] at this
        rw [this.1]; exact this.2
    · intro _ u hu
      rw [← hagree u hu, hFAin u hu]
      rw [hinS] at hu
      by_cases h1 : u < i * (1 + L * m)
      · rw [hFA, FAv, ite_eq_left h1]; exact bz u h1
      · obtain ⟨v, rfl⟩ : ∃ v, u = i * (1 + L * m) + v := ⟨u - i * (1 + L * m), by omega⟩
        rw [Nat.add_comm, hFAlv]
        exact (lin v (by omega)).2
    · refine ⟨fun q hq => ?_, ?_⟩
      · rw [zero_add, ← hagree _ (by unfold inCh; omega), chIn, ite_eq_right (by omega),
          Nat.add_sub_cancel_left]
      · have := chOut_shift (G := chV L m d₀ W Dτ s Kf eS (i + 1) U zs)
          (o := inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length)
          (fun u => by rw [hchV, seqV, ite_eq_right (by omega), hAl, Nat.add_sub_cancel_left])
          i 0 U' bout
        have e0 : inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length + 0 =
            0 + (inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length) := by omega
        rw [e0] at this
        exact this

/-- The Boolean circuit of the chain of the levels `i, …, 1`. -/
def chCirc (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m) (eS : ℕ → ℕ)
    (i : ℕ) : List Gt :=
  xwcirc W (inCh L m d₀ s i) (xletsProg (inCh L m d₀ s i) (chP L m d₀ W Dτ s Kf eS i))

/-- The output word of variable `u` of the chain. -/
def chOut (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m) (eS : ℕ → ℕ)
    (i u : ℕ) : List ℕ :=
  xwout W (inCh L m d₀ s i) (xletsProg (inCh L m d₀ s i) (chP L m d₀ W Dτ s Kf eS i))
    (xletsReg (inCh L m d₀ s i) (chP L m d₀ W Dτ s Kf eS i) u)

/-- **The levels along an addressed history as one Boolean circuit.** On a schedule with
`d_{l+1} ≥ 256` and `s_{l+1} = ⌊d_{l+1}/128⌋`, the scale of every child equal to its `stepBits`,
a word length meeting the conditions of every level, and a supplied level-`(i+1)` matrix `U` with
entries at scale `2^{eS(i+1)}` satisfying `2^{-Dτ} ≤ 1/16` and `‖cm U - Uc‖ ≤ 2^{-Dτ} 17^{-(i+1)}` for a unitary `Uc`, the circuit of the
chain is well formed, has at most `2 + 32 W² · size` gates, holds every value of the chain on the
words of the grid points `zs 1, …, zs (i+1)` followed by the words of `U`, and these values hold
the words of the matrix of every level along the history (`ChOut`): the matrices of the evaluator
`qTreeB` with the one-pass selector along the history (`qTreeB_child`). -/
theorem chain_circuit {τ₀ : ℝ} (hτ₀ : τ₀ = (1 / 2 : ℝ) ^ Dτ) (hτ1 : τ₀ ≤ 1 / 16)
    (zs : ℕ → BGrid L m) (i : ℕ)
    (hstep : ∀ l < i + 1, 256 ≤ dimR d₀ s (l + 1) ∧ s (l + 1) = dimR d₀ s (l + 1) / 128)
    (heS : ∀ l < i + 1, eS l = stepBits (dimR d₀ s l) (s (l + 1)) (Dτ + 5 * (l + 1)))
    (hW : ∀ l < i + 1, LvW L m d₀ W Dτ s eS l) (U : Mat d₀ s (i + 1))
    (hden : ∀ x y, DenC (2 ^ eS (i + 1)) (U x y))
    (Uc : Matrix (Fin (dimR d₀ s (i + 1))) (Fin (dimR d₀ s (i + 1))) ℂ)
    (hUc : Uc ∈ Matrix.unitaryGroup (Fin (dimR d₀ s (i + 1))) ℂ)
    (hUe : ‖cm U - Uc‖ ≤ τ₀ * (1 / 17) ^ (i + 1)) :
    WF (inCh L m d₀ s (i + 1) * W) (chCirc L m d₀ W Dτ s Kf eS (i + 1)) ∧
      (chCirc L m d₀ W Dτ s Kf eS (i + 1)).length ≤
        2 + 32 * W ^ 2 * xletsSize (chP L m d₀ W Dτ s Kf eS (i + 1)) ∧
      (∀ u < inCh L m d₀ s (i + 1) + (chP L m d₀ W Dτ s Kf eS (i + 1)).length,
        Holds (run (inBits W (inCh L m d₀ s (i + 1)) (chIn L m d₀ s eS (i + 1) U zs))
            (inCh L m d₀ s (i + 1) * W) (chCirc L m d₀ W Dτ s Kf eS (i + 1)))
          (chOut L m d₀ W Dτ s Kf eS (i + 1) u) W (chV L m d₀ W Dτ s Kf eS (i + 1) U zs u)) ∧
      ChOut L m d₀ W Dτ s Kf eS (chV L m d₀ W Dτ s Kf eS (i + 1) U zs) zs (i + 1) 0 U := by
  obtain ⟨hok, hfix, hall, hagree, -, hin, hout⟩ :=
    chain_parts (Kf := Kf) hτ₀ hτ1 zs (i + 1) hstep heS hW U hden Uc hUc hUe
  have hW1 : 1 ≤ W := by
    have := ChildC.w_three (hW i (by omega)).2.1
    omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW1 hok hagree (hin (by omega)) hfix hall
  exact ⟨c1, c3, c2, hout⟩

end Chain

end ChainC

end Refined

end LinearQuerySynthesis
