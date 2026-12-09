/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.WordAct
import LinearQuerySynthesis.GatePrep

/-!
# One-qubit gates on the bits of a word, and the Hadamards on the low bits

* `tpow g`: the one-qubit matrices `g j` on the bits of a word, `(⊗_j g_j)_{uv} = ∏_j (g_j)_{u_j v_j}`;
  `tpow_mul`, `tpow_one`, `tpow_conjTranspose`, `tpow_xor` (the bit flips of a mask are the
  permutation `u ↦ u + a`).
* `onWs`, **`eval_onWs`**: one-qubit words on the wires `Fin k` are `tpow` of their matrices.
* `idEnc`: the basis states of the wires as their own code.
* `vWord = [T, H, T, T]`, **`vWord_conj`**: `V X V† = H` exactly, for `V = S H T`. A Hadamard
  controlled by a bit is `V`, a controlled `X`, `V†`.
* **`hadAt_tpow`**: `hadAt q h` in the bits is `H` on the bits below `h` and `1` above;
  **`hadAt_conj`**: it is `V^{⊗q}`, the bit flips of the mask `[j < h]`, `V^{†⊗q}`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Elem

open Matrix

/-! ### A one-qubit identity -/

section OneQubit

theorem sum_zmod_two (f : ZMod 2 → ℂ) : ∑ a, f a = f 0 + f 1 := Fin.sum_univ_two f

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem ω_eq : ω = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [ω, show (↑Real.pi / 4 * Complex.I) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

/-- `V X = H V` for `V = S H T`. -/
theorem vx_eq : matT * matT * matH * matT * matX = matH * (matT * matT * matH * matT) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have h01 : ((0 : ZMod 2) = 1 + 1) = True := by decide
  have h11 : ((1 : ZMod 2) = 1 + 1) = False := by decide
  have e01 : ((0 : ZMod 2) = 1) = False := by decide
  have e10 : ((1 : ZMod 2) = 0) = False := by decide
  have v0 : ZMod.val (0 : ZMod 2) = 0 := rfl
  have v1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  have m11 : (1 : ZMod 2) * 1 = 1 := rfl
  have h2 : Real.sqrt 2 ^ 2 = 2 := by rw [sq]; exact hs
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  have h4 : Real.sqrt 2 ^ 4 = 4 := by rw [pow_succ, h3]; nlinarith [hs]
  have h5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, h4]
  have h6 : Real.sqrt 2 ^ 6 = 8 := by rw [pow_succ, h5]; nlinarith [hs]
  ext a b
  simp only [Matrix.mul_apply, sum_zmod_two, matT, matH, matX, diagonal_apply, Matrix.of_apply]
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp only [h01, h11, e01, e10, v0, v1, m11, mul_zero, zero_mul, sgn, ite_true,
      ite_false, pow_zero, pow_one, one_mul, mul_one, zero_add, tph, add_zero] <;>
    simp only [ω_eq, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.inv_re, Complex.inv_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.normSq_ofReal] <;>
    field_simp <;> ring_nf <;> simp only [h2, h3, h4, h5, h6] <;> constructor <;>
    first | trivial | ring

/-- The word of `V = S H T` (the first gate applied first). -/
def vWord : List OG := [OG.T, OG.H, OG.T, OG.T]

theorem owEval_vWord : owEval vWord = matT * matT * matH * matT := by
  simp [vWord, owEval, OG.mat]

/-- **`V X V† = H`** exactly, for `V = S H T`. -/
theorem vWord_conj : owEval vWord * matX * (owEval vWord)ᴴ = matH := by
  have hu : owEval vWord * (owEval vWord)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 (owEval_mem_unitaryGroup _)
  rw [owEval_vWord, vx_eq, Matrix.mul_assoc, ← owEval_vWord, hu, Matrix.mul_one]

end OneQubit

/-! ### One-qubit matrices on the bits of a word -/

section Tpow

variable {k : ℕ}

/-- **One-qubit matrices on the bits of a word.** -/
def tpow (g : Fin k → Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ :=
  Matrix.of fun u v => ∏ j, g j (u j) (v j)

theorem tpow_apply (g : Fin k → Matrix (ZMod 2) (ZMod 2) ℂ) (u v : Fin k → ZMod 2) :
    tpow g u v = ∏ j, g j (u j) (v j) := rfl

theorem tpow_mul (g g' : Fin k → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tpow g * tpow g' = tpow fun j => g j * g' j := by
  ext u v
  simp only [tpow, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tpow_one : tpow (fun _ : Fin k => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  ext u v
  simp only [tpow, Matrix.of_apply, one_apply]
  rw [Finset.prod_boole]
  by_cases h : u = v
  · subst h; simp
  · rw [ite_eq_right (fun h' => h (funext fun j => h' j (Finset.mem_univ _)))]
    exact (ite_eq_right h).symm

theorem tpow_conjTranspose (g : Fin k → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (tpow g)ᴴ = tpow fun j => (g j)ᴴ := by
  ext u v
  simp only [tpow, conjTranspose_apply, Matrix.of_apply, star_prod]

theorem tpow_mem_unitaryGroup {g : Fin k → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hg : ∀ j, g j ∈ unitaryGroup (ZMod 2) ℂ) : tpow g ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, tpow_conjTranspose, tpow_mul]
  rw [show (fun j => g j * (g j)ᴴ) = fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ) from
    funext fun j => by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 (hg j)]
  exact tpow_one

/-- **The bit flips of a mask are the permutation `u ↦ u + a`.** -/
theorem tpow_xor (a : Fin k → ZMod 2) :
    tpow (fun j => if a j = 1 then matX else 1) = permMat (Equiv.addRight a) := by
  ext u v
  simp only [tpow, Matrix.of_apply, permMat, Equiv.coe_addRight]
  have e : ∀ j, (if a j = 1 then matX else 1) (u j) (v j) =
      if u j = v j + a j then (1 : ℂ) else 0 := by
    intro j
    rcases zmod_two_cases (a j) with h | h
    · rw [h, ite_eq_right (by decide), one_apply, add_zero]
    · rw [h, ite_eq_left rfl, matX, Matrix.of_apply]
  simp only [e]
  rw [Finset.prod_boole]
  by_cases h : u = v + a
  · subst h; simp
  · rw [ite_eq_right (fun h' => h (funext fun j => h' j (Finset.mem_univ _)))]
    exact (ite_eq_right h).symm

/-- One-qubit words on the wires `Fin k`. -/
def onWs (ws : Fin k → List OG) : ECirc (Fin k) := (List.finRange k).flatMap fun j => onW j (ws j)

theorem length_onWs (ws : Fin k → List OG) {L : ℕ} (hL : ∀ j, (ws j).length ≤ L) :
    (onWs ws).length ≤ k * L := by
  unfold onWs
  rw [List.length_flatMap]
  calc ((List.finRange k).map fun j => (onW j (ws j)).length).sum
      ≤ ((List.finRange k).map fun _ => L).sum :=
        List.sum_le_sum fun j _ => by rw [length_onW]; exact hL j
    _ = k * L := by simp

theorem eval_flatMap_onW {W : Type*} [DecidableEq W] [Fintype W] (ws : W → List OG) :
    ∀ l : List W, ECirc.eval (l.flatMap fun j => onW j (ws j)) =
      prodWires (fun j => owEval (ws j)) l
  | [] => rfl
  | j :: l => by
    rw [List.flatMap_cons, ECirc.eval_append, eval_flatMap_onW ws l, eval_onW]
    rfl

/-- **One-qubit words on the wires are the product of their matrices.** -/
theorem eval_onWs (ws : Fin k → List OG) : (onWs ws).eval = tpow fun j => owEval (ws j) := by
  ext u v
  rw [onWs, eval_flatMap_onW, prodWires_apply _ _ (List.nodup_finRange k),
    ite_eq_left (fun w hw => absurd (List.mem_finRange w) hw), tpow_apply, Fin.prod_univ_def]

/-- The basis states of the wires as their own code. -/
def idEnc (V : Type*) : Enc (St V) V := ⟨id, id, fun _ => rfl⟩

theorem idEnc_emb (V : Type*) [DecidableEq V] [Fintype V] : (idEnc V).emb = 1 := by
  ext x y
  simp only [Enc.emb, basisEmb, idEnc, one_apply, Matrix.of_apply, id]
  by_cases h : x = y <;> simp [h]

theorem Impl.idEnc_of_eq {V : Type*} [DecidableEq V] [Fintype V] {M G : Matrix (St V) (St V) ℂ}
    (h : M = G) : Impl (idEnc V) M G 0 :=
  Impl.of_eq (by rw [idEnc_emb, h, Matrix.mul_one, Matrix.one_mul])

end Tpow

/-! ### The Hadamards on the low bits in the bits -/

section HadBits

/-- Bit `i` of a number. -/
def bitZ (x i : ℕ) : ZMod 2 := ((x / 2 ^ i % 2 : ℕ) : ZMod 2)

theorem bitZ_eq_iff (x y i : ℕ) : bitZ x i = bitZ y i ↔ x / 2 ^ i % 2 = y / 2 ^ i % 2 := by
  unfold bitZ
  constructor
  · intro h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod] at this
  · intro h; rw [h]

theorem natBits_eq_bitZ {K x : ℕ} (hx : x < 2 ^ K) (j : Fin K) : natBits K x j = bitZ x j := by
  apply ZMod.val_injective
  rw [natBits_apply, Nat.mod_eq_of_lt hx, bitZ, ZMod.val_natCast, Nat.mod_mod]

theorem word_eq_bitZ {K : ℕ} (u : Fin K → ZMod 2) (j : Fin K) :
    u j = bitZ (wordEquiv K u : ℕ) j := by
  conv_lhs => rw [← natBits_bitsNat u]
  exact natBits_eq_bitZ (bitsNat_lt u) j

/-- **Two numbers below `2^q` agree above bit `m` exactly when their bits `m, …, q - 1` agree.** -/
theorem div_eq_iff_bits {q m U V : ℕ} (hm : m ≤ q) (hU : U < 2 ^ q) (hV : V < 2 ^ q) :
    U / 2 ^ m = V / 2 ^ m ↔ ∀ j ∈ Finset.Ico m q, bitZ U j = bitZ V j := by
  constructor
  · intro h j hj
    rw [bitZ_eq_iff]
    have hj' : m ≤ j := (Finset.mem_Ico.1 hj).1
    have e : ∀ X : ℕ, X / 2 ^ j = X / 2 ^ m / 2 ^ (j - m) := fun X => by
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hj']
    rw [e U, e V, h]
  · intro h
    have hlt : ∀ X : ℕ, X < 2 ^ q → X / 2 ^ m < 2 ^ (q - m) := fun X hX => by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel hm]; exact hX
    rw [← bitsNat_natBits (hlt U hU), ← bitsNat_natBits (hlt V hV)]
    congr 1
    funext i
    apply ZMod.val_injective
    rw [natBits_apply, natBits_apply, Nat.mod_eq_of_lt (hlt U hU), Nat.mod_eq_of_lt (hlt V hV),
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add]
    have := (bitZ_eq_iff U V (m + i)).1 (h (m + i) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
    exact this

theorem offEquiv_snd (q h : ℕ) (hh : h ≤ q) (w : Fin (2 ^ q)) (i : Fin h) :
    (offEquiv q h hh w).2 i = bitZ w i := by
  apply ZMod.val_injective
  have e : ((offEquiv q h hh w).2 i : ZMod 2).val =
      ((finFunctionFinEquiv.symm ((finCongr (by rw [← pow_add, Nat.sub_add_cancel hh]) w :
        Fin (2 ^ (q - h) * 2 ^ h)).modNat) i : Fin 2) : ℕ) := rfl
  rw [e, finFunctionFinEquiv_symm_apply_val, Fin.coe_modNat]
  simp only [finCongr_apply, Fin.val_cast]
  rw [bit_mod_pow _ i.2, bitZ, ZMod.val_natCast, Nat.mod_mod]

/-- **The Hadamards on the low bits, in the bits**: `H` on the bits below `h`, `1` above. -/
theorem hadAt_tpow (q h : ℕ) :
    (hadAt q h).submatrix (wordEquiv q) (wordEquiv q) =
      tpow fun j : Fin q => if (j : ℕ) < h then matH else 1 := by
  ext u v
  have hmq : min h q ≤ q := min_le_right h q
  set U := (wordEquiv q u : ℕ) with hU
  set V := (wordEquiv q v : ℕ) with hV
  have hUl : U < 2 ^ q := (wordEquiv q u).2
  have hVl : V < 2 ^ q := (wordEquiv q v).2
  simp only [submatrix_apply, hadAt, ctrl_apply]
  rw [hadamard_apply_prod, tpow_apply]
  -- the products as products over ranges
  have hR : ∏ j : Fin q, (if (j : ℕ) < h then matH else 1) (u j) (v j) =
      ∏ j ∈ Finset.range q, (if j < h then matH else 1) (bitZ U j) (bitZ V j) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j => (if j < h then matH else 1) (bitZ U j) (bitZ V j))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [word_eq_bitZ u j, word_eq_bitZ v j]
  have hL : ∏ i : Fin (min h q), matH ((offEquiv q (min h q) hmq (wordEquiv q u)).2 i)
      ((offEquiv q (min h q) hmq (wordEquiv q v)).2 i) =
      ∏ j ∈ Finset.range (min h q), matH (bitZ U j) (bitZ V j) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j => matH (bitZ U j) (bitZ V j))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [offEquiv_snd, offEquiv_snd]
  rw [hR, hL, ← Finset.prod_range_mul_prod_Ico _ hmq]
  have hlo : ∏ j ∈ Finset.range (min h q), (if j < h then matH else 1) (bitZ U j) (bitZ V j) =
      ∏ j ∈ Finset.range (min h q), matH (bitZ U j) (bitZ V j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [ite_eq_left (by have := Finset.mem_range.1 hj; omega)]
  have hhi : ∏ j ∈ Finset.Ico (min h q) q, (if j < h then matH else 1) (bitZ U j) (bitZ V j) =
      if ∀ j ∈ Finset.Ico (min h q) q, bitZ U j = bitZ V j then 1 else 0 := by
    rw [← Finset.prod_boole]
    refine Finset.prod_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    rw [ite_eq_right (by omega), one_apply]
  rw [hlo, hhi]
  have hiff := div_eq_iff_bits hmq hUl hVl
  have hfst : ∀ x : Fin (2 ^ q), ((offEquiv q (min h q) hmq x).1 : ℕ) = x / 2 ^ min h q :=
    offEquiv_fst q _ hmq
  by_cases hc : U / 2 ^ min h q = V / 2 ^ min h q
  · rw [ite_eq_left (Fin.ext (by rw [hfst, hfst]; exact hc)), ite_eq_left (hiff.1 hc), mul_one]
  · rw [ite_eq_right (fun e => hc (by have := congrArg Fin.val e; rwa [hfst, hfst] at this)),
      ite_eq_right (fun h' => hc (hiff.2 h')), mul_zero]

/-- The mask of the bits below `h`. -/
def maskW (q h : ℕ) : Fin q → ZMod 2 := fun j => if (j : ℕ) < h then 1 else 0

/-- **The Hadamards on the low bits are `V^{⊗q}`, the bit flips of the mask, `V^{†⊗q}`.** -/
theorem hadAt_conj (q h : ℕ) :
    (hadAt q h).submatrix (wordEquiv q) (wordEquiv q) =
      tpow (fun _ : Fin q => owEval vWord) * permMat (Equiv.addRight (maskW q h)) *
        tpow (fun _ : Fin q => (owEval vWord)ᴴ) := by
  rw [hadAt_tpow, ← tpow_xor, tpow_mul, tpow_mul]
  congr 1
  funext j
  have hu : owEval vWord * (owEval vWord)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 (owEval_mem_unitaryGroup _)
  unfold maskW
  by_cases hj : (j : ℕ) < h
  · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left rfl, vWord_conj]
  · have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
    rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right h01, Matrix.mul_one, hu]

end HadBits

end Elem

end LinearQuerySynthesis
