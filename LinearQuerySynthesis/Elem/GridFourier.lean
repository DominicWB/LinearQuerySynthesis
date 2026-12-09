/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Addr
import LinearQuerySynthesis.EncoderRegisters

/-!
# The Fourier transform of the phase grid

The Fourier transform `fourierMat` of the grid `G = (ℤ/Mℤ)^{L+1}` with `M = 2^k` is the product of
`L + 1` Fourier transforms on `2^k`, one per coordinate. With the grid stored coordinate by
coordinate in binary (`gridEnc`), the circuit `qftM` (one `qftS` per coordinate, one shared clean
ancilla) implements it.

* `fourM ls`: the Fourier transforms on the disjoint lists of wires `ls`; `fourM_cons`.
* `qftM`, **`qftM_impl`**: the circuit implements `fourM ls` on the clean ancilla, with the sum of
  the errors.
* `Enc.comp`, `Impl.comp_exact`: implementations through a composite encoding.
* `gridEnc k L`: the grid on the wires `Fin k ⊕ (Fin L × Fin k)`, a numbered encoding; every basis
  state is a code (`gridEnc_enc_dec`).
* `stdAddChar_mul_eq_ephase`, `addChar_map_sum`: the characters as products of Fourier phases.
* **`fourM_grid`**: on the codes, the transforms on the coordinates are `fourierMat`.
* **`gridQft_impl`**: the circuit implements `fourierMat` through the clean ancilla and the grid
  encoding, to error `(L + 1) · 2 k² η`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Elem

open Matrix

variable {W : Type*} [DecidableEq W] [Fintype W]

/-! ### Fourier transforms on several lists of wires -/

/-- **The Fourier transforms on the disjoint lists of wires `ls`**: identity off the lists, the
product of the entries of `fourS` on each list. -/
noncomputable def fourM (ls : List (List W)) : Matrix (St W) (St W) ℂ :=
  Matrix.of fun x y => if ∀ w, (∀ l ∈ ls, w ∉ l) → x w = y w then
    (ls.map fun l => isq l.length * ephase l.length (numL l x * numL l y)).prod else 0

theorem fourM_nil : fourM ([] : List (List W)) = 1 := by
  ext x y
  simp only [fourM, Matrix.of_apply, List.not_mem_nil, false_imp_iff, implies_true, forall_const,
    List.map_nil, List.prod_nil, one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right (fun h' => h (funext h')), ite_eq_right h]

/-- **One more list.** -/
theorem fourM_cons {l : List W} {ls : List (List W)} (hd : ∀ l' ∈ ls, ∀ w ∈ l, w ∉ l') :
    fourM (l :: ls) = fourS l * fourM ls := by
  ext x y
  rw [Matrix.mul_apply]
  set u : St W := fun w => if w ∈ l then y w else x w with hu
  have hul : ∀ w ∈ l, u w = y w := fun w hw => by simp [hu, hw]
  have hun : ∀ w, w ∉ l → u w = x w := fun w hw => by simp [hu, hw]
  rw [Finset.sum_eq_single u]
  · simp only [fourS, fourM, Matrix.of_apply]
    rw [ite_eq_left (fun w hw => (hun w hw).symm)]
    by_cases hc : ∀ w, (∀ l' ∈ l :: ls, w ∉ l') → x w = y w
    · have hc' : ∀ w, (∀ l' ∈ ls, w ∉ l') → u w = y w := by
        intro w hw
        by_cases hwl : w ∈ l
        · exact hul w hwl
        · rw [hun w hwl]
          exact hc w (fun l' hl' => by
            rcases List.mem_cons.1 hl' with rfl | hl'
            · exact hwl
            · exact hw l' hl')
      rw [ite_eq_left hc, ite_eq_left hc', List.map_cons, List.prod_cons, numL_congr hul]
      congr 1
      congr 1
      refine List.map_congr_left fun l' hl' => ?_
      rw [numL_congr fun w hw => hun w fun hwl => hd l' hl' w hwl hw]
    · rw [ite_eq_right hc]
      push Not at hc
      obtain ⟨w, hw, hxy⟩ := hc
      have hwl : w ∉ l := hw l List.mem_cons_self
      have hc' : ¬ ∀ w, (∀ l' ∈ ls, w ∉ l') → u w = y w := fun h => hxy (by
        rw [← hun w hwl]; exact h w fun l' hl' => hw l' (List.mem_cons_of_mem _ hl'))
      rw [ite_eq_right hc', mul_zero]
  · intro q _ hq
    simp only [fourS, Matrix.of_apply]
    split_ifs with h1
    · -- `q` agrees with `x` off `l`; it differs from `u` on `l`, so from `y` on `l`
      have : ∃ w ∈ l, q w ≠ y w := by
        by_contra hne
        push Not at hne
        apply hq
        funext w
        by_cases hwl : w ∈ l
        · rw [hne w hwl, hul w hwl]
        · rw [hun w hwl, h1 w hwl]
      obtain ⟨w, hwl, hqw⟩ := this
      simp only [fourM, Matrix.of_apply]
      rw [ite_eq_right (fun h => hqw (h w fun l' hl' => hd l' hl' w hwl)), mul_zero]
    · rw [zero_mul]
  · simp

/-- **The circuit of the Fourier transforms on the lists**: one `qftS` per list. -/
noncomputable def qftM (wd : ℝ → List OG) : List (List W) → ECirc (W ⊕ Unit)
  | [] => []
  | l :: ls => qftM wd ls ++ qftS wd l

/-- The total error. -/
noncomputable def qftMErr (η : ℝ) (ls : List (List W)) : ℝ :=
  (ls.map fun l => qftErr η l.length).sum

theorem fourM_mem_unitaryGroup : ∀ {ls : List (List W)}, ls.flatten.Nodup →
    fourM ls ∈ unitaryGroup (St W) ℂ
  | [], _ => by rw [fourM_nil]; exact Submonoid.one_mem _
  | l :: ls, h => by
    rw [List.flatten_cons, List.nodup_append] at h
    obtain ⟨hl, hls, hdisj⟩ := h
    have hd : ∀ l' ∈ ls, ∀ w ∈ l, w ∉ l' := fun l' hl' w hw hw' =>
      hdisj w hw w (List.mem_flatten.2 ⟨l', hl', hw'⟩) rfl
    rw [fourM_cons hd, fourS_eq hl]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (permMat_mem_unitaryGroup _)
      (fourL_mem_unitaryGroup hl)) (fourM_mem_unitaryGroup hls)

/-- **The circuit implements the Fourier transforms on the clean ancilla.** -/
theorem qftM_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    ∀ ls : List (List W), ls.flatten.Nodup →
      Impl (ancEnc W) (qftM wd ls).eval (fourM ls) (qftMErr η ls)
  | [], _ => by
    rw [qftM, fourM_nil, qftMErr, List.map_nil, List.sum_nil]
    exact Impl.one
  | l :: ls, h => by
    have h' := h
    rw [List.flatten_cons, List.nodup_append] at h'
    obtain ⟨hl, hls, hdisj⟩ := h'
    have hd : ∀ l' ∈ ls, ∀ w ∈ l, w ∉ l' := fun l' hl' w hw hw' =>
      hdisj w hw w (List.mem_flatten.2 ⟨l', hl', hw'⟩) rfl
    rw [qftM, ECirc.eval_append, fourM_cons hd, qftMErr, List.map_cons, List.sum_cons]
    have := Impl.mul (qftM_impl hwd ls hls) (qftS_impl hwd hl) (ECirc.eval_mem_unitaryGroup _)
      (norm_le_one_of_mem_unitaryGroup (fourM_mem_unitaryGroup hls))
    refine this.mono (le_of_eq ?_)
    rw [qftMErr]; ring

/-! ### Composite encodings -/

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A composite encoding**: `E₂` into the basis states of `V`, then `E₁` of those states. -/
def Enc.comp {V : Type*} (E₁ : Enc (St V) W) (E₂ : Enc Y V) : Enc Y W where
  enc y := E₁.enc (E₂.enc y)
  dec x := E₂.dec (E₁.dec x)
  dec_enc y := by rw [E₁.dec_enc, E₂.dec_enc]

theorem Enc.comp_emb {V : Type*} [Fintype V] [DecidableEq V] (E₁ : Enc (St V) W) (E₂ : Enc Y V) :
    (E₁.comp E₂).emb = E₁.emb * E₂.emb := by
  rw [Enc.emb, Enc.emb, Enc.emb, basisEmb_mul_basisEmb]; rfl

/-- **An implementation through a composite encoding**: the outer implementation, and an exact
intertwining of the inner encoding. -/
theorem Impl.comp_exact {V : Type*} [Fintype V] [DecidableEq V] {E₁ : Enc (St V) W}
    {E₂ : Enc Y V} {M : Matrix (St W) (St W) ℂ} {G' : Matrix (St V) (St V) ℂ} {G : Matrix Y Y ℂ}
    {ε : ℝ} (h : Impl E₁ M G' ε) (h₀ : G' * E₂.emb = E₂.emb * G) : Impl (E₁.comp E₂) M G ε := by
  unfold Impl at h ⊢
  rw [Enc.comp_emb, ← Matrix.mul_assoc, Matrix.mul_assoc E₁.emb, ← h₀, ← Matrix.mul_assoc,
    ← Matrix.sub_mul]
  refine (norm_mul_le' _ _).trans ?_
  calc ‖M * E₁.emb - E₁.emb * G'‖ * ‖E₂.emb‖ ≤ ε * 1 :=
        mul_le_mul h (norm_basisEmb_le E₂.enc_injective) (norm_nonneg _)
          ((norm_nonneg _).trans h)
    _ = ε := mul_one ε

/-! ### The grid -/

theorem enum_zmod_val {M : ℕ} [NeZero M] (z : ZMod M) :
    ((Enum.equiv z : Fin (Enum.card (ZMod M))) : ℕ) = z.val := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => rfl

variable (k L : ℕ)

/-- `ZMod 2^k` in binary on `k` wires. -/
def zLeaf : NumEnc (ZMod (2 ^ k)) (Fin k) :=
  NumEnc.leaf (ZMod (2 ^ k)) k le_rfl (Nat.two_pow_pos k)

/-- **The grid in binary**, coordinate by coordinate: the common coordinate on `Fin k`, coordinate
`i` on `{i} × Fin k`. -/
def gridEnc : NumEnc (Grid (2 ^ k) L) (Fin k ⊕ (Fin L × Fin k)) :=
  NumEnc.prod (zLeaf k) (NumEnc.pi L (zLeaf k))

theorem zLeaf_enc (z : ZMod (2 ^ k)) : (zLeaf k).E.enc z = natBits k z.val := by
  show natBits k (Enum.equiv z) = _
  rw [enum_zmod_val]

theorem zLeaf_enc_dec (w : Fin k → ZMod 2) : (zLeaf k).E.enc ((zLeaf k).E.dec w) = w := by
  show natBits k (Enum.equiv (Enum.equiv.symm ⟨bitsNat w % Enum.card (ZMod (2 ^ k)), _⟩)) = w
  rw [Equiv.apply_symm_apply]
  show natBits k (bitsNat w % 2 ^ k) = w
  rw [Nat.mod_eq_of_lt (bitsNat_lt w), natBits_bitsNat]

/-- **Every basis state of the grid wires is a code.** -/
theorem gridEnc_enc_dec (x : St (Fin k ⊕ (Fin L × Fin k))) :
    (gridEnc k L).E.enc ((gridEnc k L).E.dec x) = x := by
  funext v
  rcases v with j | ⟨i, j⟩
  · show (zLeaf k).E.enc ((zLeaf k).E.dec fun j => x (Sum.inl j)) j = x (Sum.inl j)
    rw [zLeaf_enc_dec]
  · show (zLeaf k).E.enc ((zLeaf k).E.dec fun j => x (Sum.inr (i, j))) j = x (Sum.inr (i, j))
    rw [zLeaf_enc_dec]

/-- The lists of wires of the coordinates. -/
def gridLists : List (List (Fin k ⊕ (Fin L × Fin k))) :=
  (List.finRange k).map Sum.inl :: List.ofFn fun i : Fin L => (List.finRange k).map fun j => Sum.inr (i, j)

theorem gridLists_nodup : (gridLists k L).flatten.Nodup := by
  rw [gridLists, List.flatten_cons, List.nodup_append]
  refine ⟨(List.nodup_finRange k).map Sum.inl_injective, ?_, ?_⟩
  · rw [List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
      exact (List.nodup_finRange k).map fun j j' h => by simpa using h
    · rw [List.pairwise_ofFn]
      intro i i' hii' a ha hb
      simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
      obtain ⟨j, rfl⟩ := ha
      obtain ⟨j', hj'⟩ := hb
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hj'
      exact (ne_of_lt hii') hj'.1.symm
  · intro a ha b hb hab
    simp only [List.mem_map, List.mem_finRange, true_and] at ha
    obtain ⟨j, rfl⟩ := ha
    obtain ⟨l, hl, hbl⟩ := List.mem_flatten.1 hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    simp only [List.mem_map, List.mem_finRange, true_and] at hbl
    obtain ⟨j', rfl⟩ := hbl
    exact Sum.inl_ne_inr hab

theorem mem_gridLists (v : Fin k ⊕ (Fin L × Fin k)) : ∃ l ∈ gridLists k L, v ∈ l := by
  rcases v with j | ⟨i, j⟩
  · exact ⟨_, List.mem_cons_self, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩),
      List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩

theorem numL_map_finRange {V : Type*} : ∀ (k : ℕ) (f : Fin k → V) (x : St V),
    numL ((List.finRange k).map f) x = bitsNat fun j => x (f j)
  | 0, f, x => by simp [numL, bitsNat_eq_sum]
  | k + 1, f, x => by
    rw [List.finRange_succ, List.map_cons, List.map_map, numL, numL_map_finRange k, bitsNat_eq_sum,
      bitsNat_eq_sum, Fin.sum_univ_succ]
    simp only [Function.comp_apply, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem addChar_map_sum {ι A : Type*} [AddCommMonoid A] (ψ : AddChar A ℂ) (s : Finset ι)
    (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem stdAddChar_mul_eq_ephase (a b : ZMod (2 ^ k)) :
    ZMod.stdAddChar (a * b) = ephase k (a.val * b.val) := by
  have h : a * b = ((a.val * b.val : ℕ) : ZMod (2 ^ k)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h, show ((a.val * b.val : ℕ) : ZMod (2 ^ k)) = (((a.val * b.val : ℕ) : ℤ) : ZMod (2 ^ k)) by
    push_cast; rfl, ZMod.stdAddChar_coe, ephase]
  congr 1
  push_cast
  ring

theorem gridNorm_eq : gridNorm (2 ^ k) L = isq k ^ (L + 1) := by
  rw [gridNorm, isq, ← pow_mul, Fintype.card_prod, Fintype.card_pi, ZMod.card]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_succ', ← pow_mul, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  rw [inv_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by norm_num)]
  congr 3
  push_cast
  ring

/-- **The transforms on the coordinates are the grid Fourier transform** on the codes. -/
theorem fourM_grid :
    fourM (gridLists k L) * (gridEnc k L).E.emb = (gridEnc k L).E.emb * fourierMat (M := 2 ^ k) (L := L) := by
  ext x g
  rw [Matrix.mul_apply, Finset.sum_eq_single ((gridEnc k L).E.enc g), Matrix.mul_apply,
    Finset.sum_eq_single ((gridEnc k L).E.dec x)]
  · simp only [Enc.emb, basisEmb, Matrix.of_apply, ite_true, mul_one, one_mul, gridEnc_enc_dec,
      fourierMat, fourM]
    rw [ite_eq_left fun w hw => absurd (mem_gridLists k L w) (by
      rintro ⟨l, hl, hwl⟩; exact hw l hl hwl)]
    set g' := (gridEnc k L).E.dec x with hg'
    have hx : x = (gridEnc k L).E.enc g' := (gridEnc_enc_dec k L x).symm
    -- the numbers of the coordinates
    have h0 : ∀ y : Grid (2 ^ k) L, numL ((List.finRange k).map Sum.inl) ((gridEnc k L).E.enc y) =
        y.1.val := by
      intro y
      rw [numL_map_finRange]
      show bitsNat ((zLeaf k).E.enc y.1) = _
      rw [zLeaf_enc, bitsNat_natBits (ZMod.val_lt _)]
    have hi : ∀ (y : Grid (2 ^ k) L) (i : Fin L),
        numL ((List.finRange k).map fun j => Sum.inr (i, j)) ((gridEnc k L).E.enc y) = (y.2 i).val := by
      intro y i
      rw [numL_map_finRange]
      show bitsNat ((zLeaf k).E.enc (y.2 i)) = _
      rw [zLeaf_enc, bitsNat_natBits (ZMod.val_lt _)]
    rw [hx]
    simp only [gridLists, List.map_cons, List.prod_cons, List.map_ofFn, List.prod_ofFn,
      Function.comp_def, List.length_map, List.length_finRange, h0, hi]
    rw [gridNorm_eq, chi, pairing, AddChar.map_add_eq_mul, addChar_map_sum,
      stdAddChar_mul_eq_ephase]
    simp only [stdAddChar_mul_eq_ephase]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ']
    ring_nf
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [Nat.mul_comm]
  · intro b _ hb
    simp only [Enc.emb, basisEmb, Matrix.of_apply]
    rw [ite_eq_right (fun h => hb (by rw [h, Enc.dec_enc])), zero_mul]
  · simp
  · intro b _ hb
    simp only [Enc.emb, basisEmb, Matrix.of_apply, ite_eq_right hb, mul_zero]
  · simp

/-- **The grid Fourier circuit**: the Fourier transform on each coordinate, with one shared clean
ancilla. -/
noncomputable def gridQft (wd : ℝ → List OG) : ECirc ((Fin k ⊕ (Fin L × Fin k)) ⊕ Unit) :=
  qftM wd (gridLists k L)

/-- **The grid Fourier circuit implements `fourierMat`** through the clean ancilla and the grid
encoding, to error `(L + 1) · qftErr η k ≤ (L + 1) · 2 k² η`. -/
theorem gridQft_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl ((ancEnc _).comp (gridEnc k L).E) (gridQft k L wd).eval (fourierMat (M := 2 ^ k) (L := L))
      ((L + 1) * qftErr η k) := by
  have h := qftM_impl hwd (gridLists k L) (gridLists_nodup k L)
  have he : qftMErr η (gridLists k L) = (L + 1) * qftErr η k := by
    simp only [qftMErr, gridLists, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn,
      Function.comp_def, List.length_map, List.length_finRange, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [he] at h
  exact Impl.comp_exact h (fourM_grid k L)

end Elem

end LinearQuerySynthesis
