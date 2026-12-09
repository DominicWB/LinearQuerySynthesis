/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.TrmGates

/-!
# The terminal in elementary gates: the uniform-row unitary

The explicit uniform-row unitary `uRowGateE d L` is the product of the Givens rotations
`twoLevel (labelK k) (labelK (k + 1)) (R_y θ_k)` on consecutive labels of the index register.
Each rotation is implemented by shifting the index number by `-k` modulo `d + L` (so that the two
labels become the numbers `0` and `1`), a rotation of the lowest index bit controlled by a bit
that is `1` exactly when the other index bits vanish, and the shift back.

* `shProg`, **`shProg_spec`**: `x ↦ (x + (N - c)) mod N` as a let-program.
* `shPerm`, `shIdx`, `shT`; `shC`, **`trm_sh_impl`**: the shift of the index, exactly.
* **`ctrlW_twoLevel`**: a one-wire gate controlled by a bit that marks a pair of codes differing
  on the wire acts as the two-level gate on the pair.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The shift program -/

section ShProg

/-- **The shift program** on the `K` bits of `x` (variables `0, …, K - 1`): variable `K` is `x`,
`K + 1` is `t = x - c`, `K + 2` is `[t < 0]`, `K + 3` is `t + N [t < 0]`. -/
def shProg (K c N : ℕ) : List WExp :=
  [binExp K 0, .sub (.var K) (.cst c), .sub (.cst 0) (.sar (.var (K + 1)) K),
    .add (.var (K + 1)) (.mul (.cst N) (.var (K + 2)))]

/-- The outputs of the shift program: the bits of variable `K + 3`. -/
def shO (K : ℕ) (q : Fin K) : ℕ × ℕ := (K + 3, (q : ℕ))

theorem shProg_ok (K c N : ℕ) : LetsOK (shProg K c N) K := by
  refine letsOK_cons (binExp_varsLt (by omega)) (letsOK_cons ?_ (letsOK_cons ?_
    (letsOK_cons ?_ (letsOK_nil _))))
  all_goals simp only [WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem letsSize_shProg (K c N : ℕ) : letsSize (shProg K c N) = 3 * K + 9 := by
  simp only [letsSize, shProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    WExp.size, binExp_size]
  ring

/-- **The shift program is in range and computes `(x + (N - c)) mod N`.** -/
theorem shProg_spec {K c N : ℕ} (hN : N ≤ 2 ^ K) (hc : c ≤ N) {v : ℕ → ℤ} {x : ℕ} (hx : x < N)
    (h01 : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (hxb : ∀ j : Fin K, v (0 + j) = ((natBits K x j).val : ℤ)) :
    LetsIn (K + 4) (shProg K c N) v K ∧
      letsEval (shProg K c N) v K (K + 3) = (((x + (N - c)) % N : ℕ) : ℤ) := by
  set F := letsEval (shProg K c N) v K with hF
  have hok := shProg_ok K c N
  have hlen : (shProg K c N).length = 4 := rfl
  have hlt : ∀ u < K, F u = v u := fun u hu => letsEval_lt _ _ _ hu
  have hfix : ∀ j (hj : j < 4), F (K + j) =
      ((shProg K c N)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => letsEval_fix _ _ _ hok j _
  have hp : (0 : ℤ) < 2 ^ K := by positivity
  have hxN : x < 2 ^ K := hx.trans_le hN
  have hxz : (x : ℤ) < 2 ^ K := by exact_mod_cast hxN
  have hNz : (N : ℤ) ≤ 2 ^ K := by exact_mod_cast hN
  have hcz : (c : ℤ) ≤ N := by exact_mod_cast hc
  have hxNz : (x : ℤ) < N := by exact_mod_cast hx
  have e0 : F K = x := by
    have h := hfix 0 (by omega)
    simp only [add_zero] at h
    rw [h]
    exact binExp_eval hxN fun j => by rw [hlt (0 + j) (by have := j.2; omega)]; exact hxb j
  have e1 : F (K + 1) = x - c := by
    rw [hfix 1 (by omega)]
    show F K - c = _
    rw [e0]
  have hdc : ((x : ℤ) - c) / 2 ^ K = if x < c then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have e2 : F (K + 2) = if x < c then 1 else 0 := by
    rw [hfix 2 (by omega)]
    show 0 - F (K + 1) / 2 ^ K = _
    rw [e1, hdc]; split_ifs <;> simp
  have e3 : F (K + 3) = F (K + 1) + N * F (K + 2) := hfix 3 (by omega)
  have hres : (((x + (N - c)) % N : ℕ) : ℤ) =
      if x < c then (x : ℤ) - c + N else (x : ℤ) - c := by
    split_ifs with h
    · rw [Nat.mod_eq_of_lt (by omega)]
      push_cast [Nat.cast_sub hc]
      ring
    · rw [show x + (N - c) = (x - c) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      push_cast [Nat.cast_sub (show c ≤ x by omega)]
      ring
  have a0 : ((shProg K c N)[0]'(by rw [hlen]; omega)).AllIn (K + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : 0 + K ≤ K)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hxN h01 hxb)
  refine ⟨LetsIn_of_fix _ _ _ _ hok fun j hj => ?_, ?_⟩
  · rw [← hF]
    rw [hlen] at hj
    interval_cases j
    · exact a0
    all_goals by_cases hxc : x < c
    all_goals simp only [shProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn,
      WExp.eval, inRange_dec_iff, e0, e1, e2, hdc, hxc, ite_true, ite_false]
    all_goals have h2c : ((2 : ℕ) : ℤ) ^ K = (2 : ℤ) ^ K := by norm_num
    all_goals omega
  · rw [e3, e1, e2, hres]
    split_ifs <;> ring

end ShProg

/-! ### The shift of the index -/

section Shift

/-- **Subtraction of `m` modulo `N`.** -/
def shPerm (N m : ℕ) (hm : m ≤ N) : Equiv.Perm (Fin N) where
  toFun i := ⟨(i + (N - m)) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  invFun i := ⟨(i + m) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  left_inv i := by
    apply Fin.ext
    show ((i + (N - m)) % N + m) % N = i
    rw [Nat.mod_add_mod, show (i : ℕ) + (N - m) + m = i + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  right_inv i := by
    apply Fin.ext
    show ((i + m) % N + (N - m)) % N = i
    rw [Nat.mod_add_mod, show (i : ℕ) + m + (N - m) = i + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]

theorem shift_inv {N c x : ℕ} (hc : c ≤ N) (hx : x < N) :
    ((x + (N - c)) % N + (N - (N - c))) % N = x := by
  rw [show N - (N - c) = c by omega]
  exact congrArg Fin.val ((shPerm N c hc).symm_apply_apply ⟨x, hx⟩)

variable (d L : ℕ)

/-- **The shift of the index register by `-m`** modulo `d + L`. -/
def shIdx (m : ℕ) (hm : m ≤ d + L) : Equiv.Perm (Fin d ⊕ Fin L) :=
  (Enum.equiv.trans (shPerm (d + L) m hm)).trans Enum.equiv.symm

variable {d L}

theorem num_shIdx (m : ℕ) (hm : m ≤ d + L) (c : Fin d ⊕ Fin L) :
    (Enum.equiv (shIdx d L m hm c) : ℕ) = ((Enum.equiv c : ℕ) + (d + L - m)) % (d + L) := by
  simp only [shIdx, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

variable {pp : PPar}

/-- The shift of the index of the terminal register. -/
def shT (m : ℕ) (hm : m ≤ d + L) : Equiv.Perm (TRg pp d L) :=
  Equiv.prodCongr (shIdx d L m hm) (Equiv.refl _)

theorem shT_apply (m : ℕ) (hm : m ≤ d + L) (y : TRg pp d L) :
    shT m hm y = (shIdx d L m hm y.1, y.2) := rfl

end Shift

/-! ### The shift circuit -/

section ShCirc

variable (pp : PPar)

/-- The number of work wires of a shift. -/
def shG : ℕ := 2 + 6 * (pp.K₁ + 4) ^ 2 * (3 * pp.K₁ + 9)

theorem shG_pos : 0 < shG pp := by unfold shG; omega

/-- The ancillas of a shift: copies, padding, work. -/
abbrev ShA := Fin pp.K₁ ⊕ ((Fin pp.K₁ × Fin (pp.K₁ + 4 - 1)) ⊕ Fin (shG pp))

variable (PT : Type*) [Fintype PT] [DecidableEq PT]

/-- The copy wires of a shift. -/
def shOut (pa : ShA pp ↪ PT) : Fin pp.K₁ ↪ TWp pp PT :=
  ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩

omit [Fintype PT] [DecidableEq PT] in
theorem shOut_apply (pa : ShA pp ↪ PT) (j : Fin pp.K₁) :
    shOut pp PT pa j = Sum.inr (pa (Sum.inl j)) := rfl

/-- **The shift of the index by `-c` modulo `N`**: the permutation circuit of the shift programs
for `c` and `N - c`. -/
def shC (N c : ℕ) (pa : ShA pp ↪ PT) : ECirc (TWp pp PT) :=
  RCirc.lower (wordPermRC (pp.K₁ + 4) (ιIdxT pp PT) (shOut pp PT pa)
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, shG_pos pp⟩))))
    (shProg pp.K₁ c N) (shProg pp.K₁ (N - c) N) (shO pp.K₁) (shO pp.K₁))

variable {pp PT} {d L : ℕ} [NeZero d] (h : TOK pp d L)

omit [DecidableEq PT] in
theorem shBits {c : ℕ} (hc : c ≤ d + L) (y : TRg pp d L) :
    ProgBits (pp.K₁ + 4) (shProg pp.K₁ c (d + L)) (shO pp.K₁)
      (fun i => (tE h PT).enc y (ιIdxT pp PT i))
      (fun i => (tE h PT).enc (shT c hc y) (ιIdxT pp PT i)) := by
  set b := fun i => (tE h PT).enc y (ιIdxT pp PT i) with hb
  have hx : (Enum.equiv y.1 : ℕ) < d + L := (Enum.equiv y.1).2
  obtain ⟨hLets, hval⟩ := shProg_spec h.hI hc hx (bitsZ_bounds b) (fun j => by
    have e : bitsZ b (0 + (j : ℕ)) = ((b j).val : ℤ) := by
      rw [zero_add]; unfold bitsZ; rw [dite_eq_left j.2]
    rw [e]; rfl)
  refine ⟨hLets, fun q => ⟨by show pp.K₁ + 3 < pp.K₁ + 4; omega, by show (q : ℕ) < pp.K₁ + 4; omega,
    by rw [shO, hval]; positivity, ?_⟩⟩
  rw [shO, hval, Int.toNat_natCast]
  show _ = (natBits pp.K₁ (Enum.equiv (shIdx d L c hc y.1)) q).val
  rw [natBits_apply, num_shIdx]
  have hlt : ((Enum.equiv y.1 : ℕ) + (d + L - c)) % (d + L) < 2 ^ pp.K₁ :=
    (Nat.mod_lt _ (by omega)).trans_le h.hI
  rw [Nat.mod_eq_of_lt hlt]

/-- **The shift of the index of the terminal, exactly.** -/
theorem trm_sh_impl (c : ℕ) (hc : c ≤ d + L) (pa : ShA pp ↪ PT) :
    Impl (tE h PT) (shC pp PT (d + L) c pa).eval (permMat (shT c hc)) 0 := by
  have hcN : d + L - c ≤ d + L := Nat.sub_le _ _
  have hinj : Function.Injective (Sum.elim (ιIdxT pp PT) (Sum.elim (shOut pp PT pa)
      (Sum.elim (fun p => Sum.inr (pa (Sum.inr (Sum.inl p))))
        (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') e <;>
      simp only [Sum.elim_inl, Sum.elim_inr, ιIdxT_apply, shOut_apply,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, EmbeddingLike.apply_eq_iff_eq] at e <;>
      rw [e]
  have hG : 2 + 6 * (pp.K₁ + 4) ^ 2 * letsSize (shProg pp.K₁ c (d + L)) ≤ shG pp := by
    rw [letsSize_shProg]; rfl
  have hG' : 2 + 6 * (pp.K₁ + 4) ^ 2 * letsSize (shProg pp.K₁ (d + L - c) (d + L)) ≤ shG pp := by
    rw [letsSize_shProg]; rfl
  unfold shC
  refine Impl.of_wordPerm (by omega) hinj (shProg_ok _ _ _) (shProg_ok _ _ _) hG hG'
    (fun y p => rfl) (fun y g => rfl) (fun y j => rfl) (fun y w hw => ?_) (shBits h hc)
    (fun y => ?_)
  · rcases w with ((i | w) | p)
    · exact absurd (ιIdxT_apply i).symm (hw i)
    · rfl
    · rfl
  · have := shBits (PT := PT) h hcN (shT c hc y)
    have e : shT (d + L - c) hcN (shT c hc y) = y := by
      rw [shT_apply, shT_apply]
      refine Prod.ext ?_ rfl
      apply (Enum.equiv : Fin d ⊕ Fin L ≃ _).injective
      apply Fin.ext
      rw [num_shIdx, num_shIdx]
      exact shift_inv hc (Enum.equiv y.1).2
    rwa [e] at this

end ShCirc

/-! ### A two-level gate from a controlled one-wire gate -/

section TwoLevelW

variable {W : Type*} [DecidableEq W] [Fintype W] {I R : Type*} [Fintype I] [DecidableEq I]
  [Fintype R] [DecidableEq R]

omit [Fintype I] in
theorem bz_decide_swap {i j a : I} (hij : i ≠ j) (ha : a = i ∨ a = j) :
    bz (decide (Equiv.swap i j a = j)) = bz (decide (a = j)) + 1 := by
  rcases ha with rfl | rfl
  · rw [Equiv.swap_apply_left, decide_eq_true rfl, decide_eq_false hij]; decide
  · rw [Equiv.swap_apply_right, decide_eq_false hij, decide_eq_true rfl]; decide

/-- **A two-level gate from a one-wire gate controlled by a bit**: when the bit `c` marks the
register values whose index is `i` or `j`, the codes of the two differ exactly on `t`, and the
bit on `t` tells them apart, the controlled gate acts as the two-level gate on `(i, j)`. -/
theorem ctrlW_twoLevel (E : Enc (I × R) W) {t c : W} (hct : c ≠ t) {i j : I} (hij : i ≠ j)
    (g : Matrix (ZMod 2) (ZMod 2) ℂ)
    (hc : ∀ y, E.enc y c = if y.1 = i ∨ y.1 = j then 1 else 0)
    (hsw : ∀ y, (y.1 = i ∨ y.1 = j) → E.enc (Equiv.swap i j y.1, y.2) = flipAt t (E.enc y))
    (ht : ∀ y, (y.1 = i ∨ y.1 = j) → E.enc y t = bz (decide (y.1 = j))) :
    ctrlW t (fun r => if r ⟨c, hct⟩ = 0 then 1 else g) * E.emb =
      E.emb * liftR (twoLevel i j (g.submatrix bz bz)) := by
  have hctl : ∀ y, (split t (E.enc y)).1 ⟨c, hct⟩ = E.enc y c := fun y => rfl
  rw [ctrlW_mul_emb E t _ (fun y hy => ?_)]
  · congr 1
    ext y' y
    rw [Matrix.of_apply, ctrlW_apply_eq, hctl, hc]
    simp only [liftR, Matrix.of_apply, twoLevel]
    by_cases hy : y.1 = i ∨ y.1 = j
    · rw [ite_eq_left hy, ite_eq_right one_ne_zero]
      by_cases h1 : y' = y
      · rw [h1, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ⟨hy, hy⟩, submatrix_apply, ht y hy]
      · rw [ite_eq_right (fun e => h1 (E.enc_injective e))]
        by_cases h2 : y' = (Equiv.swap i j y.1, y.2)
        · subst h2
          have hs : Equiv.swap i j y.1 = i ∨ Equiv.swap i j y.1 = j := by
            rcases hy with e | e <;> rw [e] <;> simp
          rw [ite_eq_left (hsw y hy), ite_eq_left rfl, ite_eq_left ⟨hs, hy⟩, submatrix_apply,
            ht y hy, bz_decide_swap hij hy]
        · rw [ite_eq_right (fun e => h2 (E.enc_injective (e.trans (hsw y hy).symm)))]
          symm
          split_ifs with h3 h4 h5
          · exfalso
            obtain ⟨h4a, -⟩ := h4
            rcases hy with e | e <;> rcases h4a with e' | e'
            · exact h1 (Prod.ext (e'.trans e.symm) h3)
            · exact h2 (Prod.ext (by rw [e', e, Equiv.swap_apply_left]) h3)
            · exact h2 (Prod.ext (by rw [e', e, Equiv.swap_apply_right]) h3)
            · exact h1 (Prod.ext (e'.trans e.symm) h3)
          · exact absurd (Prod.ext h5 h3) h1
          · rfl
          · rfl
    · rw [ite_eq_right hy, ite_eq_left rfl]
      by_cases h1 : y' = y
      · rw [h1, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun e => hy e.2), ite_eq_left rfl,
          one_apply_eq]
      · rw [ite_eq_right (fun e => h1 (E.enc_injective e))]
        have h0 : (if E.enc y' = flipAt t (E.enc y) then (1 : Matrix (ZMod 2) (ZMod 2) ℂ)
            (E.enc y t + 1) (E.enc y t) else 0) = 0 := by
          split_ifs
          · exact one_apply_ne (by simp)
          · rfl
        rw [h0]
        symm
        split_ifs with h3 h4 h5
        · exact absurd h4.2 hy
        · exact absurd (Prod.ext h5 h3) h1
        · rfl
        · rfl
  · refine ⟨(Equiv.swap i j y.1, y.2), hsw y ?_⟩
    by_contra hn
    apply hy
    rw [hctl, hc, ite_eq_right hn, ite_eq_left rfl]

end TwoLevelW

end Elem

end LinearQuerySynthesis
