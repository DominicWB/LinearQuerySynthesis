/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrFields

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The refined oracle bit along the history of an address

The word of the refined oracle at a lookup site `(l, c)` and register number `v` is computed by the
recursion `WB` from the top level down: every level above `l` passes the site to its child, the
child of the grid point of its own encoder register. This file follows that recursion.

* `histM`: the matrices of the levels below `i` reached from a level-`i` matrix along a history
  of grid points; `zOf v i`: the grid point of the encoder register of level `i` in the register
  number `v`.
* **`WB_desc`**: the word of a site of level `l` at the level-`i` tree of `qTreeB` is the word at
  the level-`l` tree of the matrix `histM` reached along the grid points of `v`.
* `WB_perm`: the words of the permutation sites `(l, 6)`, `(l, 7)` of a level, from the one-pass
  permutation of its matrix; `equiv_sumCongr`, `equiv_sumCongr_symm`: their label indices.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrS

open Bin ChainC Exec

section Hist

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

/-- **The matrices along a history**: the matrix of level `l` reached from the level-`i` matrix
`U` along the grid points `zs i, …, zs (l + 1)` (and `0` above `i`). -/
noncomputable def histM (L m d₀ Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m)
    (zs : ℕ → BGrid L m) : (i : ℕ) → Mat d₀ s i → (l : ℕ) → Mat d₀ s l
  | 0, U, l => if h : 0 = l then h ▸ U else 0
  | i + 1, U, l => if h : i + 1 = l then h ▸ U else
      histM L m d₀ Dτ s Kf zs i (stepM L m d₀ Dτ s Kf i U (zs (i + 1))) l

variable {L m d₀ Dτ : ℕ} {s : ℕ → ℕ} (Kf : (s : ℕ) → Bin.Code 𝔽 s m) (zs : ℕ → BGrid L m)

omit [DecidableEq 𝔽] in
theorem histM_self : ∀ (i : ℕ) (U : Mat d₀ s i), histM L m d₀ Dτ s Kf zs i U i = U
  | 0, U => by simp [histM]
  | i + 1, U => by simp [histM]

omit [DecidableEq 𝔽] in
theorem histM_succ (i : ℕ) (U : Mat d₀ s (i + 1)) {l : ℕ} (hl : l ≤ i) :
    histM L m d₀ Dτ s Kf zs (i + 1) U l =
      histM L m d₀ Dτ s Kf zs i (stepM L m d₀ Dτ s Kf i U (zs (i + 1))) l := by
  rw [histM, dite_eq_right_iff.2 (fun h => absurd h (by omega))]

end Hist

section Grid

variable (L m K₁ KW Q d₀ : ℕ) (s : ℕ → ℕ)

/-- The encoder register type of level `i + 1`. -/
abbrev ERg (i : ℕ) : Type :=
  Bin.EncReg L m (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q) (ScrF K₁ KW Q)

/-- **The grid point of level `i`** in the register number `v`: the grid point of the encoder
register `(v mod c_i) / c_{i-1}` (`0` if out of range). -/
def zOf (v : ℕ) : ℕ → BGrid L m
  | 0 => 0
  | i + 1 => if h : v % Bin.cRB L m K₁ KW Q d₀ s (i + 1) / Bin.cRB L m K₁ KW Q d₀ s i <
        Enum.card (ERg L m K₁ KW Q d₀ s i) then
      (Enum.equiv.symm ⟨_, h⟩ : ERg L m K₁ KW Q d₀ s i).2.1.1.1
    else 0

variable {L m K₁ KW Q d₀ s}

theorem cRB_dvd (i : ℕ) : Bin.cRB L m K₁ KW Q d₀ s i ∣ Bin.cRB L m K₁ KW Q d₀ s (i + 1) :=
  Dvd.intro_left _ rfl

theorem enc_lt {i : ℕ} (hpos : 0 < Bin.cRB L m K₁ KW Q d₀ s (i + 1)) (v : ℕ) :
    v % Bin.cRB L m K₁ KW Q d₀ s (i + 1) / Bin.cRB L m K₁ KW Q d₀ s i <
      Enum.card (ERg L m K₁ KW Q d₀ s i) := by
  have e : Bin.cRB L m K₁ KW Q d₀ s (i + 1) =
      Enum.card (ERg L m K₁ KW Q d₀ s i) * Bin.cRB L m K₁ KW Q d₀ s i := rfl
  have hc : 0 < Bin.cRB L m K₁ KW Q d₀ s i := by
    rw [e] at hpos; exact Nat.pos_of_mul_pos_left hpos
  rw [Nat.div_lt_iff_lt_mul hc, ← e]
  exact Nat.mod_lt _ hpos

end Grid

section Desc

variable {J L nR K₁ KW Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) {d₀ : ℕ}
  (hd0 : 1 ≤ d₀) {s : ℕ → ℕ}
  (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))
  {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] (Kf : (s : ℕ) → Code 𝔽 s nR)
  (Qr prec bB bR bZ Dτ : ℕ)

theorem tgAt_val {i : ℕ} (hi : i + 1 ≤ J) (c : Fin 8) : ((tgAt J i c).1 : ℕ) = i + 1 := by
  simp only [tgAt, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The descent of a site**: at a site `t` of level `j`, the word of the level-`i` tree of
`qTreeB` at the register number `v` is the word of the level-`j` tree of the matrix reached along
the grid points of `v`. -/
theorem WB_desc (v : ℕ) (hpos : ∀ i ≤ J, 0 < Bin.cRB L nR K₁ KW Q d₀ s i)
    (t : Fin (J + 1) × Fin 8) {j : ℕ} (ht : (t.1 : ℕ) = j) :
    ∀ (i : ℕ), j ≤ i → i ≤ J → ∀ U : Mat d₀ s i,
      Bin.WB J F L nR K₁ d₀ hd0 s RR i
          (Bin.qTreeB (L := L) RowSelector.onePass Qr prec bB bR bZ Dτ Kf d₀ hd0 s i U) t
          (v % Bin.cRB L nR K₁ KW Q d₀ s i) =
        Bin.WB J F L nR K₁ d₀ hd0 s RR j
          (Bin.qTreeB (L := L) RowSelector.onePass Qr prec bB bR bZ Dτ Kf d₀ hd0 s j
            (histM L nR d₀ Dτ s Kf (zOf L nR K₁ KW Q d₀ s v) i U j)) t
          (v % Bin.cRB L nR K₁ KW Q d₀ s j)
  | 0, hj, _, U => by
    obtain rfl : j = 0 := by omega
    rw [histM_self]
  | i + 1, hj, hiJ, U => by
    rcases Nat.lt_or_ge i j with hij | hij
    · obtain rfl : j = i + 1 := by omega
      rw [histM_self]
    have hlt := enc_lt (hpos (i + 1) hiJ) v
    have hnot : t ∉ Set.range (tgAt J i) := by
      rintro ⟨c, hc⟩
      have := tgAt_val (J := J) (i := i) hiJ c
      rw [hc, ht] at this
      omega
    have hz : zOf L nR K₁ KW Q d₀ s v (i + 1) =
        (Enum.equiv.symm ⟨_, hlt⟩ : ERg L nR K₁ KW Q d₀ s i).2.1.1.1 := by
      simp only [zOf, hlt, ↓reduceDIte]
    have hmod : v % Bin.cRB L nR K₁ KW Q d₀ s (i + 1) % Bin.cRB L nR K₁ KW Q d₀ s i =
        v % Bin.cRB L nR K₁ KW Q d₀ s i := Nat.mod_mod_of_dvd _ (cRB_dvd i)
    have ih := WB_desc v hpos t ht i hij (by omega)
      (stepM L nR d₀ Dτ s Kf i U (zOf L nR K₁ KW Q d₀ s v (i + 1)))
    rw [histM_succ Kf _ i U hij, ← ih]
    simp only [Bin.WB]
    unfold Bin.stageWordNF
    have hlt' : v % Bin.cRB L nR K₁ KW Q d₀ s (i + 1) / Bin.cRB L nR K₁ KW Q d₀ s i <
        Enum.card (Bin.EncReg L nR (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q)
          (ScrF K₁ KW Q)) := hlt
    simp only [hlt', ↓reduceDIte]
    have : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
    rw [Bin.stageWordRF_child F (tgAt_injective J i) (ht := hnot)]
    simp only [hmod]
    rw [← hz]
    rfl

/-- **The words of the permutation sites** of the level `i + 1`: at `(i + 1, 6)` the code of the
index of `π` applied to the label of the encoder register, at `(i + 1, 7)` that of `π⁻¹`, for the
one-pass permutation `π` of the level's matrix. -/
theorem WB_perm (v : ℕ) {i : ℕ} (hpos : 0 < Bin.cRB L nR K₁ KW Q d₀ s (i + 1))
    (U : Mat d₀ s (i + 1)) (c : Fin 8) :
    Bin.WB J F L nR K₁ d₀ hd0 s RR (i + 1)
        (Bin.qTreeB (L := L) RowSelector.onePass Qr prec bB bR bZ Dτ Kf d₀ hd0 s (i + 1) U)
        (tgAt J i c) (v % Bin.cRB L nR K₁ KW Q d₀ s (i + 1)) =
      if c = 6 then Fin.append (codePerm (K₁ := K₁) (Equiv.sumCongr
          (onePassPerm (U.submatrix finSumFinEquiv finSumFinEquiv)) (Equiv.refl (Fin L))
          (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).1)) 0
      else if c = 7 then Fin.append (codePerm (K₁ := K₁) ((Equiv.sumCongr
          (onePassPerm (U.submatrix finSumFinEquiv finSumFinEquiv)) (Equiv.refl (Fin L))).symm
          (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).1)) 0
      else Bin.WB J F L nR K₁ d₀ hd0 s RR (i + 1)
        (Bin.qTreeB (L := L) RowSelector.onePass Qr prec bB bR bZ Dτ Kf d₀ hd0 s (i + 1) U)
        (tgAt J i c) (v % Bin.cRB L nR K₁ KW Q d₀ s (i + 1)) := by
  have hlt' : v % Bin.cRB L nR K₁ KW Q d₀ s (i + 1) / Bin.cRB L nR K₁ KW Q d₀ s i <
      Enum.card (Bin.EncReg L nR (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q)
        (ScrF K₁ KW Q)) := enc_lt hpos v
  have : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
  split_ifs with h6 h7
  · subst h6
    simp only [Bin.WB]
    unfold Bin.stageWordNF
    simp only [hlt', ↓reduceDIte]
    rw [Bin.stageWordRF_tg F (tgAt_injective J i)]
    rfl
  · subst h7
    simp only [Bin.WB]
    unfold Bin.stageWordNF
    simp only [hlt', ↓reduceDIte]
    rw [Bin.stageWordRF_tg F (tgAt_injective J i)]
    rfl
  · rfl

end Desc

section Index

variable {k s L : ℕ}

theorem equiv_sum_val (a : Fin k ⊕ Fin s) : ((Enum.equiv a : Fin (k + s)) : ℕ) = ChildC.ix a := by
  cases a with
  | inl i => rfl
  | inr j => rfl

/-- **The label index of a permuted label**: `π` acts on the data labels below `k + s` and fixes
the others. -/
theorem equiv_sumCongr (π : Equiv.Perm (Fin k ⊕ Fin s)) (x : TgR L s (Fin k)) :
    ((Enum.equiv (Equiv.sumCongr π (Equiv.refl (Fin L)) x) : Fin _) : ℕ) =
      if h : ((Enum.equiv x : Fin _) : ℕ) < k + s then ChildC.ix (π (ChildC.toIx _ h))
      else (Enum.equiv x : ℕ) := by
  cases x with
  | inl a =>
    have e1 : ((Enum.equiv (Sum.inl a : TgR L s (Fin k)) : Fin _) : ℕ) = ChildC.ix a := by
      rw [← equiv_sum_val]; rfl
    have h : ((Enum.equiv (Sum.inl a : TgR L s (Fin k)) : Fin _) : ℕ) < k + s := by
      rw [e1]; exact StageC.ix_lt a
    simp only [h, ↓reduceDIte]
    have e2 : ChildC.toIx _ h = a := by
      have h' : ChildC.ix a < k + s := StageC.ix_lt a
      have := StageC.toIx_ix a h'
      unfold ChildC.toIx at this ⊢
      simp only [e1]
      exact this
    rw [e2, Equiv.sumCongr_apply, Sum.map_inl, ← equiv_sum_val]
    rfl
  | inr c =>
    have h : ¬ ((Enum.equiv (Sum.inr c : TgR L s (Fin k)) : Fin _) : ℕ) < k + s := by
      show ¬ (k + s + (c : ℕ) < k + s)
      omega
    simp only [h, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr]
    rfl

theorem equiv_sumCongr_symm (π : Equiv.Perm (Fin k ⊕ Fin s)) (x : TgR L s (Fin k)) :
    ((Enum.equiv ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm x) : Fin _) : ℕ) =
      if h : ((Enum.equiv x : Fin _) : ℕ) < k + s then ChildC.ix (π.symm (ChildC.toIx _ h))
      else (Enum.equiv x : ℕ) := by
  rw [Equiv.sumCongr_symm, Equiv.refl_symm]
  exact equiv_sumCongr π.symm x

end Index

section Pos

/-- An encoder register. -/
def scr₀ (K₁ KW Q : ℕ) (hQ : 0 < Q) : ScrF K₁ KW Q := ((0, (0, 0)), (⟨0, hQ⟩, false))

/-- **The register counts are positive.** -/
theorem cRB_pos {L nR K₁ KW Q d₀ : ℕ} {s : ℕ → ℕ} (hd0 : 1 ≤ d₀) (hQ : 0 < Q) :
    ∀ i, 0 < Bin.cRB L nR K₁ KW Q d₀ s i
  | 0 => (Enum.equiv ((Sum.inl ⟨0, hd0⟩, (((⟨0, hd0⟩, false), false), scr₀ K₁ KW Q hQ)) :
      TRegF d₀ L K₁ KW Q)).pos
  | i + 1 => by
    have hk : 0 < dimR d₀ s i := by have := dimR_pos s hd0 i; omega
    exact Nat.mul_pos (Enum.equiv ((Sum.inl (Sum.inl ⟨0, hk⟩),
      ((((0 : BGrid L nR), ((0 : Fin (L + 1)), (⟨0, hk⟩ : Fin (dimR d₀ s i)))),
        (false, scr₀ K₁ KW Q hQ)), (scr₀ K₁ KW Q hQ, false))) : ERg L nR K₁ KW Q d₀ s i)).pos
      (cRB_pos hd0 hQ i)

end Pos

section Top

variable (n p : ℕ)

/-- The number of an address (its last `addrW` bits, little-endian). -/
def numOf (a : Fin (PrmB.width n p) → ZMod 2) : ℕ :=
  bitsNat fun i : Fin (addrW (Prm.J n) (2 ^ n) (PrmB.cRTop n p)) => a (Fin.natAdd _ i)

/-- The mask of an address (its first `K₁ + K_W` bits). -/
def maskOf (a : Fin (PrmB.width n p) → ZMod 2) : Fin (Prm.K₁ n p + Prm.KW n p) → ZMod 2 :=
  fun i => a (Fin.castAdd _ i)

/-- **The matrix of level `l` along the history of the register number `v`**, from the top matrix
of the input `Uin`. -/
noncomputable def matAt (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (v : ℕ)
    (l : ℕ) : Mat (Prm.d₀ n) (Prm.s n) l :=
  histM (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
    (zOf (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n) (Prm.s n) v)
    (Prm.J n) (Prm.toTopQ n (Prm.inQC n p Uin)) l

theorem cRB_pos' (i : ℕ) :
    0 < Bin.cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n)
      (Prm.s n) i :=
  cRB_pos (Prm.ok n p).hd0 (Nat.pos_of_ne_zero (NeZero.ne _)) i

theorem cRTop_pos : 0 < PrmB.cRTop n p := cRB_pos' n p (Prm.J n)

theorem equiv_site {J : ℕ} {j : ℕ} (hj : j ≤ J) (c : Fin 8) :
    ((Enum.equiv ((⟨j, by omega⟩ : Fin (J + 1)), c) : Fin _) : ℕ) = 8 * j + c := by
  have := tagIdx_some (J := J) ((⟨j, by omega⟩ : Fin (J + 1)), c)
  exact this

/-- **The oracle bit at a lookup site**: at an address whose number has the tag `8 j + c`, the bit
is the parity of the mask with the word of the level-`j` tree of the matrix `matAt` reached along
the history of the address. -/
theorem oracle_site (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (PrmB.width n p) → ZMod 2) {j : ℕ} {c : Fin 8} (hj : j ≤ Prm.J n)
    (htag : numOf n p a / (2 ^ n * PrmB.cRTop n p) = 8 * j + c) :
    PrmB.oracleBit n p Uin a =
      dot (Bin.WB (Prm.J n) (Prm.famF n p) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n)
        (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p) j
        (Bin.qTreeB (L := Prm.L n p) RowSelector.onePass (Prm.Q n p) (Prm.prec n p) (Prm.bB n p)
          (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0
          (Prm.s n) j (matAt n p Uin (numOf n p a) j))
        ((⟨j, by omega⟩ : Fin (Prm.J n + 1)), c)
        (numOf n p a % Bin.cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p)
          (Prm.d₀ n) (Prm.s n) j)) (maskOf n p a) := by
  have hlt : numOf n p a / (2 ^ n * PrmB.cRTop n p) < (Prm.J n + 1) * 8 := by
    rw [htag]; have := c.2; omega
  have ht : (Enum.equiv.symm ⟨_, hlt⟩ : Fin (Prm.J n + 1) × Fin 8) =
      ((⟨j, by omega⟩ : Fin (Prm.J n + 1)), c) := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext ((equiv_site hj c).trans htag.symm).symm
  show (if h : numOf n p a / (2 ^ n * PrmB.cRTop n p) < (Prm.J n + 1) * 8 then
      dot (PrmB.WTop n p (PrmB.qEval n p (Prm.inQC n p Uin)) (Enum.equiv.symm ⟨_, h⟩)
        (numOf n p a % PrmB.cRTop n p)) (maskOf n p a) else 0) = _
  simp only [hlt, ↓reduceDIte, ht]
  have hd := WB_desc (Prm.famF n p) (Prm.ok n p).hd0 (PrmB.RR n p) (PrmB.Kf n) (Prm.Q n p)
    (Prm.prec n p) (Prm.bB n p) (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (numOf n p a)
    (fun i _ => cRB_pos' n p i) ((⟨j, by omega⟩ : Fin (Prm.J n + 1)), c) rfl (Prm.J n) hj le_rfl
    (Prm.toTopQ n (Prm.inQC n p Uin))
  exact congrArg (fun w => dot w (maskOf n p a)) hd

/-- At an address whose tag is not a lookup site, the bit is `0`. -/
theorem oracle_idle (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (PrmB.width n p) → ZMod 2)
    (h : (Prm.J n + 1) * 8 ≤ numOf n p a / (2 ^ n * PrmB.cRTop n p)) :
    PrmB.oracleBit n p Uin a = 0 := by
  show (if h : numOf n p a / (2 ^ n * PrmB.cRTop n p) < (Prm.J n + 1) * 8 then
      dot (PrmB.WTop n p (PrmB.qEval n p (Prm.inQC n p Uin)) (Enum.equiv.symm ⟨_, h⟩)
        (numOf n p a % PrmB.cRTop n p)) (maskOf n p a) else 0) = _
  rw [dite_eq_right_iff.2 (fun h' => absurd h' (by omega))]

end Top

end AddrS

end Refined

end LinearQuerySynthesis
