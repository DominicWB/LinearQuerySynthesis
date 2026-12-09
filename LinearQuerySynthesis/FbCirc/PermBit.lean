/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Output
import LinearQuerySynthesis.FbCirc.PermSpec

/-!
# The output words agree with the path at every depth

* `bAt c b i`: the position of the block of transition `i` in `Prm.blocks c b` (`bLen` the total
  length); `blocks_ok`: the blocks read only earlier words.
* `chain_dst`: along `ChainOK`, the destination words of every block lie in `[0, d_{i+1})`.
* **`perm_val`**: at a block satisfying the setting of its transition, the index of
  `π'(x)` (field `6`) or `π'⁻¹(x)` (field `7`), `π' = π ⊕ id`, is the value computed by the output
  block from the destination words: `Σ_r r [dest_r = ρ]`, resp. `Σ_r [r = ρ] dest_r`, plus `ρ`
  when `ρ ≥ d`, `ρ` the index of `x`.
* **`pIdx_sum`** (the recursion on depth for the output): along `ChainOK` with the grid points of
  the decoder, `Prm.pIdx` of the register number equals the sum of the words of the transitions.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-! ### The layout of the blocks -/

/-- The position of the block of transition `i` in `blocks c b`. -/
def bAt (W E1 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, b, _ => b
  | c + 1, b, i => if i = c then b else bAt W E1 c (b + (trF n p W E1 c).o2) i

theorem bAt_self (W E1 c b : ℕ) : bAt n p W E1 (c + 1) b c = b := by
  show (if c = c then b else _) = b; rw [ite_eq_left rfl]

theorem bAt_ne (W E1 c b : ℕ) {i : ℕ} (h : i ≠ c) :
    bAt n p W E1 (c + 1) b i = bAt n p W E1 c (b + (trF n p W E1 c).o2) i := by
  show (if i = c then b else _) = _; rw [ite_eq_right h]

/-- The length of the blocks of the transitions `c - 1, …, 0`. -/
def bLen (W E1 c : ℕ) : ℕ := ∑ i ∈ Finset.range c, (trF n p W E1 i).o2

theorem blocks_length (W E1 : ℕ) (zsrc : ℕ → ℕ → WExp) :
    ∀ (c b : ℕ) (vsrc : ℕ → WExp), (blocks n p W E1 zsrc c b vsrc).length = bLen n p W E1 c
  | 0, _, _ => rfl
  | c + 1, b, vsrc => by
    rw [blocks, List.length_append, FPar.tblock_length, blocks_length W E1 zsrc c, bLen, bLen,
      Finset.sum_range_succ]
    ring

theorem bAt_bounds (W E1 : ℕ) : ∀ (c b i : ℕ), i < c →
    b ≤ bAt n p W E1 c b i ∧ bAt n p W E1 c b i + (trF n p W E1 i).o2 ≤ b + bLen n p W E1 c
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | c + 1, b, i, h => by
    unfold bAt
    split_ifs with hi
    · subst hi; unfold bLen; rw [Finset.sum_range_succ]; omega
    · have := bAt_bounds W E1 c (b + (trF n p W E1 c).o2) i (by omega)
      unfold bLen at this ⊢; rw [Finset.sum_range_succ]; omega

/-- **The blocks read only earlier words**, when the matrix sources of the first block and the
grid sources do. -/
theorem blocks_ok (W E1 : ℕ) (zsrc : ℕ → ℕ → WExp) {b₀ : ℕ}
    (hK : ∀ i < J n, 1 ≤ (trF n p W E1 i).P1.K)
    (hz : ∀ i < J n, ∀ u ≤ L n p, (zsrc i u).VarsLt b₀) :
    ∀ c ≤ J n, ∀ (b : ℕ) (vsrc : ℕ → WExp), b₀ ≤ b →
      (∀ u < 2 * (dimL n c * dimL n c), (vsrc u).VarsLt b) →
      LetsOK (blocks n p W E1 zsrc c b vsrc) b
  | 0, _, _, _, _, _ => fun j hj => absurd hj (by simp [blocks])
  | c + 1, hc, b, vsrc, hb, hv => by
    unfold blocks
    apply LetsOK_append
    · apply (trF n p W E1 c).tblock_ok (hK c (by omega))
      intro u hu
      unfold srcOf
      split_ifs with h
      · exact hv u h
      · have : u - 2 * ((trF n p W E1 c).d * (trF n p W E1 c).d) ≤ L n p := by
          unfold FPar.nIn0 at hu; show _ ≤ (trF n p W E1 c).L; omega
        exact VarsLt.mono hb (hz c (by omega) _ this)
    · rw [FPar.tblock_length]
      apply blocks_ok W E1 zsrc hK hz c (by omega) _ _ (by omega)
      intro u hu
      show b + (trF n p W E1 c).oF + u < b + (trF n p W E1 c).o2
      have : (trF n p W E1 c).o2 =
          (trF n p W E1 c).oF + 2 * ((trF n p W E1 c).k * (trF n p W E1 c).k) := rfl
      have hk : (trF n p W E1 c).k = dimL n c := rfl
      rw [hk] at this
      omega

/-- **Along the chain, the destination words of every block lie in `[0, d_{i+1})`.** -/
theorem chain_dst {W E1 : ℕ} {zs : ℕ → Grid (M n p) (L n p)} {G : ℕ → ℤ} :
    ∀ (c bb : ℕ) (Uq : Matrix (Fin (dimL n c)) (Fin (dimL n c)) QC),
      ChainOK n p W E1 zs G c bb Uq → ∀ i < c, ∀ r < dimL n (i + 1),
        0 ≤ G ((trF n p W E1 i).dest r + bAt n p W E1 c bb i) ∧
          G ((trF n p W E1 i).dest r + bAt n p W E1 c bb i) < dimL n (i + 1)
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | c + 1, bb, Uq, h, i, hi => by
    obtain ⟨⟨U, e, S⟩, h'⟩ := h
    intro r hr
    unfold bAt
    split_ifs with hic
    · subst hic
      obtain ⟨h0, hp, -⟩ := (trF n p W E1 i).perm_dest S (r := r) hr
      have h1 : ((((trF n p W E1 i).dest r + bb : ℕ) |> G).toNat : ℤ) =
          G ((trF n p W E1 i).dest r + bb) := Int.toNat_of_nonneg h0
      refine ⟨h0, ?_⟩
      have hp' : (G ((trF n p W E1 i).dest r + bb)).toNat < dimL n (i + 1) := hp
      omega
    · exact chain_dst c _ _ h' i (by omega) r hr

/-! ### The index of a permuted padded index register -/

theorem tgr_inl {k s L : ℕ} (w : Fin k ⊕ Fin s) :
    ((Enum.equiv (Sum.inl w : (Fin k ⊕ Fin s) ⊕ Fin L) :
      Fin (Enum.card ((Fin k ⊕ Fin s) ⊕ Fin L))) : ℕ) = (finSumFinEquiv w : ℕ) := by
  rcases w with a | b <;> rfl

theorem tgr_inr {k s L : ℕ} (l : Fin L) :
    ((Enum.equiv (Sum.inr l : (Fin k ⊕ Fin s) ⊕ Fin L) :
      Fin (Enum.card ((Fin k ⊕ Fin s) ⊕ Fin L))) : ℕ) = k + s + l := rfl

/-- **The permutation tags from the destination words.** At a block of transition `c` satisfying
its setting, for every padded index register `x` with index `ρ`, the index of `π'(x)` (`k = 6`)
or `π'⁻¹(x)` (`k = 7`) is `[k = 6] Σ_r r [dest_r = ρ] + [k = 7] Σ_r [r = ρ] dest_r + [ρ ≥ d] ρ`. -/
theorem perm_val {W E1 c bb : ℕ} {G : ℕ → ℤ} (bpos : ℕ → ℕ) (hbp : bpos c = bb)
    {Uq : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC} {z : Grid (M n p) (L n p)}
    {U : Matrix (Fin (trF n p W E1 c).k ⊕ Fin (trF n p W E1 c).s)
      (Fin (trF n p W E1 c).k ⊕ Fin (trF n p W E1 c).s) ℂ} {e : ℝ} {t : ℕ}
    (S : (trF n p W E1 c).TSetting (FPar.loc G bb) (stW n Uq) z (dfltRow n p c) U e t)
    (x : TgR (L n p) (s n (c + 1)) (Fin (dimL n c))) {k : Fin 8} (hk : k = 6 ∨ k = 7) :
    (((Enum.equiv (permT n p Uq k x) : Fin _) : ℕ) : ℤ) =
      (if (k : ℕ) = 6 then 1 else 0) * W6v n p G W E1 bpos c ((Enum.equiv x : Fin _) : ℕ) +
      (if (k : ℕ) = 7 then 1 else 0) * W7v n p G W E1 bpos c ((Enum.equiv x : Fin _) : ℕ) +
      (if dimL n (c + 1) ≤ ((Enum.equiv x : Fin _) : ℕ) then 1 else 0) *
        (((Enum.equiv x : Fin _) : ℕ) : ℤ) := by
  set F := trF n p W E1 c with hF
  set π := execPerm (stW n Uq) (dfltRow n p c) with hπ
  have hdest : ∀ r (hr : r < dimL n (c + 1)), 0 ≤ G (F.dest r + bb) ∧
      ∃ hp : (G (F.dest r + bb)).toNat < dimL n c + s n (c + 1),
        π (finSumFinEquiv.symm ⟨(G (F.dest r + bb)).toNat, hp⟩) = finSumFinEquiv.symm ⟨r, hr⟩ :=
    fun r hr => (trF n p W E1 c).perm_dest S hr
  have hdP : ∀ r, dP n p W E1 bpos c r = F.dest r + bb := fun r => by
    show F.dest r + bpos c = _; rw [hbp]
  have hbd : ∀ r, r < dimL n (c + 1) → 0 ≤ G (F.dest r + bb) ∧ G (F.dest r + bb) < dimL n (c + 1) :=
    fun r hr => by
      obtain ⟨h0, hp, -⟩ := hdest r hr
      have h1 : ((G (F.dest r + bb)).toNat : ℤ) = G (F.dest r + bb) := Int.toNat_of_nonneg h0
      have hp' : (G (F.dest r + bb)).toNat < dimL n (c + 1) := hp
      exact ⟨h0, by omega⟩
  unfold W6v W7v
  simp only [hdP]
  rcases x with w | l
  · rw [tgr_inl]
    have hρd : (finSumFinEquiv w : ℕ) < dimL n (c + 1) := (finSumFinEquiv w).2
    rw [ite_eq_right (show ¬ (dimL n (c + 1) ≤ (finSumFinEquiv w : ℕ)) by omega), zero_mul, add_zero]
    rcases hk with rfl | rfl
    · have hpt : permT n p Uq 6 (Sum.inl w) = Sum.inl (π w) := by
        unfold permT; rw [ite_eq_left rfl]; rfl
      rw [hpt, tgr_inl]
      have hr₀ : (finSumFinEquiv (π w) : ℕ) < dimL n (c + 1) := (finSumFinEquiv (π w)).2
      have key : ∀ r ∈ Finset.range (dimL n (c + 1)),
          (if G (F.dest r + bb) = ((finSumFinEquiv w : ℕ) : ℤ) then (r : ℤ) else 0) =
            if r = (finSumFinEquiv (π w) : ℕ) then (r : ℤ) else 0 := by
        intro r hr
        have hr' := Finset.mem_range.1 hr
        obtain ⟨h0, hp, he⟩ := hdest r hr'
        have h1 : ((G (F.dest r + bb)).toNat : ℤ) = G (F.dest r + bb) := Int.toNat_of_nonneg h0
        by_cases hg : G (F.dest r + bb) = ((finSumFinEquiv w : ℕ) : ℤ)
        · rw [ite_eq_left hg, ite_eq_left]
          have h2 : finSumFinEquiv.symm ⟨(G (F.dest r + bb)).toNat, hp⟩ = w := by
            rw [Equiv.symm_apply_eq]
            exact Fin.ext (show (G (F.dest r + bb)).toNat = (finSumFinEquiv w : ℕ) by omega)
          rw [h2] at he
          have : finSumFinEquiv (π w) = ⟨r, hr'⟩ := by rw [he, Equiv.apply_symm_apply]
          exact (congrArg Fin.val this).symm
        · rw [ite_eq_right hg, ite_eq_right]
          intro hrr
          apply hg
          have h3 : finSumFinEquiv.symm (⟨r, hr'⟩ : Fin (dimL n c + s n (c + 1))) = π w := by
            rw [Equiv.symm_apply_eq]; exact Fin.ext hrr
          rw [h3] at he
          have h4 := π.injective he
          have h5 : (G (F.dest r + bb)).toNat = (finSumFinEquiv w : ℕ) := by
            rw [← h4, Equiv.apply_symm_apply]
          omega
      rw [Finset.sum_congr rfl key, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hr₀)]
      simp
    · have hpt : permT n p Uq 7 (Sum.inl w) = Sum.inl (π.symm w) := by
        unfold permT; rw [ite_eq_right (by decide)]; rfl
      rw [hpt, tgr_inl]
      obtain ⟨h0, hp, he⟩ := hdest _ hρd
      have h1 : ((G (F.dest (finSumFinEquiv w : ℕ) + bb)).toNat : ℤ) =
          G (F.dest (finSumFinEquiv w : ℕ) + bb) := Int.toNat_of_nonneg h0
      have h2 : finSumFinEquiv.symm (⟨(finSumFinEquiv w : ℕ), hρd⟩ :
          Fin (dimL n c + s n (c + 1))) = w := by
        rw [Equiv.symm_apply_eq]
      rw [h2] at he
      have h3 : finSumFinEquiv.symm ⟨(G (F.dest (finSumFinEquiv w : ℕ) + bb)).toNat, hp⟩ =
          π.symm w := (Equiv.eq_symm_apply π).2 he
      have h4 : (G (F.dest (finSumFinEquiv w : ℕ) + bb)).toNat = (finSumFinEquiv (π.symm w) : ℕ) := by
        rw [← h3, Equiv.apply_symm_apply]
      simp only [Nat.cast_inj]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hρd)]
      simp only [show ((7 : Fin 8) : ℕ) = 7 from rfl]
      norm_num
      omega
  · rw [tgr_inr]
    have hpt : permT n p Uq k (Sum.inr l) = Sum.inr l := by
      unfold permT; split_ifs <;> rfl
    rw [hpt, tgr_inr]
    have hdd : dimL n c + s n (c + 1) = dimL n (c + 1) := rfl
    rw [hdd, ite_eq_left (show dimL n (c + 1) ≤ dimL n (c + 1) + (l : ℕ) by omega)]
    have z6 : ∀ r ∈ Finset.range (dimL n (c + 1)),
        (if G (F.dest r + bb) = (((dimL n (c + 1) + l : ℕ)) : ℤ) then (r : ℤ) else 0) = 0 := by
      intro r hr
      have := hbd r (Finset.mem_range.1 hr)
      rw [ite_eq_right (by push_cast; omega)]
    have z7 : ∀ r ∈ Finset.range (dimL n (c + 1)),
        (if (r : ℤ) = (((dimL n (c + 1) + l : ℕ)) : ℤ) then G (F.dest r + bb) else 0) = 0 := by
      intro r hr
      have := Finset.mem_range.1 hr
      rw [ite_eq_right (by push_cast; omega)]
    rw [Finset.sum_eq_zero z6, Finset.sum_eq_zero z7]
    ring

/-! ### The recursion on depth for the output -/

/-- The grid point decoded at level `i + 1`. -/
def gridOf (b : ℕ → ℕ) (i : ℕ) : Grid (M n p) (L n p) :=
  (Enum.equiv.symm ⟨qOf n p b i, Nat.mod_lt _ (cE_pos n p i)⟩ : ERg n p i).2.1.1.1

theorem qOf_eq (b : ℕ → ℕ) (c : ℕ) :
    vN n p b % cRTop n p % cR n p (c + 1) / cR n p c = qOf n p b c := by
  unfold qOf
  rw [cR_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]

theorem cR_dvd (c : ℕ) : cR n p c ∣ cR n p (c + 1) := by
  rw [cR_succ]; exact Dvd.intro_left _ rfl

variable {n p}

/-- **The output words follow the path.** Along `ChainOK` with the grid points of the decoder, for
a tag with field `6` or `7` whose site is the tag of the address, `pIdx` of the register number
(at level `c`, `r mod c_R(c)`) is the sum of the words of the transitions below `c`. -/
theorem pIdx_sum {W E1 oO : ℕ} {bpos : ℕ → ℕ} {G : ℕ → ℤ} {b : ℕ → ℕ}
    (O : OutIn n p W E1 oO bpos G b) {t : Fin (J n + 1) × Fin 8} (ht : t.2 = 6 ∨ t.2 = 7)
    (ht1 : (t.1 : ℕ) = tauOf n p b / 8) (ht2 : (t.2 : ℕ) = tauOf n p b % 8) :
    ∀ c ≤ J n, ∀ (bb : ℕ) (Uq : Matrix (Fin (dimL n c)) (Fin (dimL n c)) QC),
      ChainOK n p W E1 (gridOf n p b) G c bb Uq →
      (∀ i < c, bpos i = bAt n p W E1 c bb i) →
      ((pIdx n p c Uq t (vN n p b % cRTop n p % cR n p c) : ℕ) : ℤ) =
        ∑ i ∈ Finset.range c, G (oO + 2 + i) := by
  intro c
  induction c with
  | zero => intro _ _ _ _ _; simp [pIdx]
  | succ c ih =>
    intro hc bb Uq hch hbp
    obtain ⟨⟨U, e, S⟩, hch'⟩ := hch
    have hcJ : c < J n := by omega
    have hlt : qOf n p b c < cE n p c := Nat.mod_lt _ (cE_pos n p c)
    have hq := qOf_eq n p b c
    have hv : vN n p b % cRTop n p % cR n p (c + 1) / cR n p c < cE n p c := by rw [hq]; exact hlt
    have hyeq : (Enum.equiv.symm ⟨vN n p b % cRTop n p % cR n p (c + 1) / cR n p c, hv⟩ :
        ERg n p c) = Enum.equiv.symm ⟨qOf n p b c, hlt⟩ := by
      congr 1; exact Fin.ext hq
    rw [pIdx, dite_eq_left hv, hyeq]
    obtain ⟨hρ, -, -⟩ := dec_reg n p hlt
    split_ifs with htc
    · have htc' : (t.1 : ℕ) = c + 1 := by
        rw [htc, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [Finset.sum_range_succ]
      have hz : ∀ i ∈ Finset.range c, G (oO + 2 + i) = 0 := fun i hi => by
        have hi' := Finset.mem_range.1 hi
        rw [O.wd (by omega), ite_eq_right (by omega), zero_mul]
      rw [Finset.sum_eq_zero hz, zero_add, O.wd hcJ, ite_eq_left (by omega), one_mul, O.e6, O.e7]
      have hbc : bpos c = bb := by rw [hbp c (by omega), bAt_self]
      rw [perm_val n p bpos hbc S _ ht, hρ, ← ht2]
      rfl
    · have htc' : (t.1 : ℕ) ≠ c + 1 := fun h => htc (Fin.ext (by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h))
      rw [Finset.sum_range_succ, O.wd hcJ, ite_eq_right (by omega), zero_mul, add_zero,
        Nat.mod_mod_of_dvd _ (cR_dvd n p c)]
      exact ih (by omega) (bb + (trF n p W E1 c).o2) _ hch' fun i hi => by
        rw [hbp i (by omega), bAt_ne n p W E1 c bb (by omega)]

end Prm

end LinearQuerySynthesis
