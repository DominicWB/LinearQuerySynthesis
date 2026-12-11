/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.QFT
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Fourier phases from a shared phase-gradient register (Appendix H.4)

The shorter-register circuit applies the controlled phases of each binary Fourier transform by
modular addition into one shared reference register in the phase-gradient state
`|g_E⟩ = 2^{-E/2} ∑_x e^{-2πi x/2^E}|x⟩` (Eq. (H.29)).

* `refPort g`: the data wires with the reference register in the state `g`;
  `kron_one_mul_refPort`: gates on the data wires commute with the port.
* `addM a`: the reversible addition of `a x` into the reference register, controlled by the data
  basis state `x`. **`addM_mul_refPort`**: if translating `g` by `b` multiplies it by `χ b`, the
  addition acts on the ideal reference as the phase `χ (a x)` and returns the reference exactly.
* `gradState E`, `gradState_translate`: translation by `b` multiplies `|g_E⟩` by `e^{2πi b/2^E}`;
  `gradState_factor`: `|g_E⟩` is a product of `E` qubits `(|0⟩ + e^{-2πi 2^j/2^E}|1⟩)/√2`.
* `qftAddend`, `phase_qftAddend`: adding the `(k+1)`-bit numerator `x_w · numH l x` into the most
  significant `k + 1` bits of the reference gives the phase `e^{2πi x_w numH l x/2^{k+1}}` of the
  Hadamard on `w`.
* `qftG`, **`qftG_mul_refPort`**: Hadamards and one controlled addition per Hadamard implement the
  binary Fourier transform `Elem.fourL l` exactly on the ideal reference, for `|l| ≤ E`.
-/

open scoped Matrix Kronecker

namespace LinearQuerySynthesis

namespace Refined

namespace Gradient

open Matrix Elem

section Port

variable {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]

/-- The port of a reference register `G` prepared in the state `g`. -/
def refPort (g : G → ℂ) : Matrix (S × G) S ℂ := Matrix.of fun p x => if p.1 = x then g p.2 else 0

omit [DecidableEq G] in
theorem refPort_isometry {g : G → ℂ} (hg : ∑ y, star (g y) * g y = 1) :
    (refPort (S := S) g)ᴴ * refPort (S := S) g = 1 := by
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [conjTranspose_apply, refPort, Matrix.of_apply, ite_true, Matrix.one_apply]
    by_cases h : x = x'
    · subst h; simpa using hg
    · simp [h]
  · intro y _ hy
    simp [refPort, hy]
  · simp

/-- Gates on the data wires commute with the reference port. -/
theorem kron_one_mul_refPort (M : Matrix S S ℂ) (g : G → ℂ) :
    (M ⊗ₖ (1 : Matrix G G ℂ)) * refPort g = refPort g * M := by
  ext p x
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ((x, p.2) : S × G),
    Finset.sum_eq_single p.1]
  · simp [refPort, mul_comm]
  · intro y _ hy
    simp [refPort, Ne.symm hy]
  · simp
  · intro q _ hq
    by_cases h : q.1 = x
    · have : ¬ p.2 = q.2 := fun h' => hq (Prod.ext h h'.symm)
      simp [refPort, this]
    · simp [refPort, h]
  · simp

/-- Addition of `a x` into the reference register, controlled by the data basis state `x`. -/
def addM [AddGroup G] (a : S → G) : Matrix (S × G) (S × G) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 + a q.1 then 1 else 0

/-- **Kickback.** If translating `g` by `b` multiplies it by `χ b`, then controlled addition acts on
the ideal reference as the diagonal phase `χ (a x)`, and the reference is returned exactly. -/
theorem addM_mul_refPort [AddGroup G] {g : G → ℂ} {χ : G → ℂ}
    (hg : ∀ y b, g (y - b) = χ b * g y) (a : S → G) :
    addM a * refPort g = refPort g * diagonal (fun x => χ (a x)) := by
  ext p x
  rw [Matrix.mul_apply, Matrix.mul_diagonal, Finset.sum_eq_single ((p.1, p.2 - a p.1) : S × G)]
  · simp only [addM, refPort, Matrix.of_apply, sub_add_cancel, and_self, ite_true, one_mul]
    by_cases h : p.1 = x
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, hg, mul_comm]
    · simp [h]
  · intro q _ hq
    have : ¬ (p.1 = q.1 ∧ p.2 = q.2 + a q.1) := by
      rintro ⟨h1, h2⟩
      apply hq
      refine Prod.ext h1.symm ?_
      simp only
      rw [h2, ← h1, add_sub_cancel_right]
    simp [addM, this]
  · simp

end Port

/-! ### The phase-gradient state -/

theorem ephase_mod (k m : ℕ) : ephase k (m % 2 ^ k) = ephase k m := by
  conv_rhs => rw [← Nat.mod_add_div m (2 ^ k), ephase_add, ephase_pow_mul, mul_one]

theorem ephase_pow_two_mul (k : ℕ) : ∀ j m : ℕ, ephase (k + j) (2 ^ j * m) = ephase k m
  | 0, m => by simp
  | j + 1, m => by
    rw [← add_assoc, pow_succ, mul_comm (2 ^ j) 2, mul_assoc, ephase_two_mul,
      ephase_pow_two_mul k j m]

/-- `|g_E⟩ = 2^{-E/2} ∑_x e^{-2πi x/2^E}|x⟩`. -/
noncomputable def gradState (E : ℕ) (y : ZMod (2 ^ E)) : ℂ := isq E * star (ephase E y.val)

/-- **Translation by `b` multiplies `|g_E⟩` by `e^{2πi b/2^E}`.** -/
theorem gradState_translate (E : ℕ) (y b : ZMod (2 ^ E)) :
    gradState E (y - b) = ephase E b.val * gradState E y := by
  have hsum : ephase E (y - b).val * ephase E b.val = ephase E y.val := by
    rw [← ephase_add, ← ephase_mod, ← ZMod.val_add, sub_add_cancel]
  have hb := star_ephase_mul E b.val
  unfold gradState
  rw [← hsum, star_mul']
  calc isq E * star (ephase E (y - b).val)
      = isq E * star (ephase E (y - b).val) * (star (ephase E b.val) * ephase E b.val) := by
        rw [hb, mul_one]
    _ = ephase E b.val * (isq E * (star (ephase E (y - b).val) * star (ephase E b.val))) := by
        ring

theorem gradState_norm (E : ℕ) : ∑ y, star (gradState E y) * gradState E y = 1 := by
  have h1 : ∀ y : ZMod (2 ^ E), star (gradState E y) * gradState E y = star (isq E) * isq E := by
    intro y
    unfold gradState
    have := star_ephase_mul E y.val
    rw [star_mul', star_star]
    calc star (isq E) * ephase E y.val * (isq E * star (ephase E y.val))
        = star (isq E) * isq E * (star (ephase E y.val) * ephase E y.val) := by ring
      _ = star (isq E) * isq E := by rw [this, mul_one]
  simp only [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h2 : star (isq E) * isq E = (1 / 2 : ℂ) ^ E := by
    unfold isq
    rw [star_pow, ← mul_pow]
    congr 1
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [h2]
  push_cast
  rw [← mul_pow]
  norm_num

theorem ephase_sum (k : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ephase k (∑ j ∈ Finset.range n, f j) = ∏ j ∈ Finset.range n, ephase k (f j) := by
  induction n with
  | zero => simp [ephase]
  | succ n ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, ephase_add, ih]

theorem sum_bits (a d : ℕ) :
    ∑ j ∈ Finset.range d, (if a.testBit j then 2 ^ j else 0) = a % 2 ^ d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ d) with h0 | h1
    · simp [h0]
    · simp [h1]

/-- **The reference state factors into `E` qubits**: qubit `j` is `(|0⟩ + e^{-2πi 2^j/2^E}|1⟩)/√2`,
a Hadamard followed by a known phase on its `|1⟩` component. -/
theorem gradState_factor (E : ℕ) (y : ZMod (2 ^ E)) :
    gradState E y = ∏ j ∈ Finset.range E,
      (isq 1 * star (ephase E (if y.val.testBit j then 2 ^ j else 0))) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← star_prod,
    ← ephase_sum, sum_bits, Nat.mod_eq_of_lt (ZMod.val_lt y)]
  unfold gradState isq
  rw [← pow_mul, one_mul]

/-! ### The binary Fourier transform on the ideal reference -/

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- The addend of the Hadamard on `w` with the later wires `l`: the numerator `x_w · numH l x`
placed in the most significant `|l| + 1` bits of the `E`-bit reference. -/
def qftAddend (E : ℕ) (w : W) (l : List W) (x : St W) : ZMod (2 ^ E) :=
  (((x w).val * numH l x * 2 ^ (E - (l.length + 1)) : ℕ) : ZMod (2 ^ E))

omit [DecidableEq W] [Fintype W] in
theorem phase_qftAddend {E : ℕ} {w : W} {l : List W} (h : l.length + 1 ≤ E) (x : St W) :
    ephase E (qftAddend E w l x).val = ephase (l.length + 1) (numH l x * (x w).val) := by
  unfold qftAddend
  rw [ZMod.val_natCast, ephase_mod]
  obtain ⟨j, rfl⟩ : ∃ j, E = l.length + 1 + j := ⟨E - (l.length + 1), by omega⟩
  rw [Nat.add_sub_cancel_left, show (x w).val * numH l x * 2 ^ j = 2 ^ j * (numH l x * (x w).val) by
    ring, ephase_pow_two_mul]

/-- **The Fourier transform from Hadamards and controlled additions into the reference.** -/
noncomputable def qftG (E : ℕ) : List W → Matrix (St W × ZMod (2 ^ E)) (St W × ZMod (2 ^ E)) ℂ
  | [] => 1
  | w :: l => (onWire w matH ⊗ₖ (1 : Matrix (ZMod (2 ^ E)) (ZMod (2 ^ E)) ℂ)) *
      (addM (qftAddend E w l) * qftG E l)

/-- **The product Fourier transform is exact on the ideal reference**: Hadamards and one
controlled addition per Hadamard implement `fourL l` and return `|g_E⟩` unchanged. -/
theorem qftG_mul_refPort {E : ℕ} : ∀ {l : List W}, l.Nodup → l.length ≤ E →
    qftG E l * refPort (gradState E) = refPort (gradState E) * fourL l
  | [], _, _ => by rw [qftG, fourL_nil, Matrix.one_mul, Matrix.mul_one]
  | w :: l, hnd, hlen => by
    have hw : w ∉ l := (List.nodup_cons.1 hnd).1
    have hl : l.Nodup := (List.nodup_cons.1 hnd).2
    have hlen' : l.length + 1 ≤ E := by simpa using hlen
    have ih := qftG_mul_refPort (E := E) hl (by omega)
    have hadd := addM_mul_refPort (S := St W) (gradState_translate E) (qftAddend E w l)
    have hdiag : diagonal (fun x => ephase E (qftAddend E w l x).val) =
        phaseD w l (l.length + 1) := by
      unfold phaseD
      congr 1
      funext x
      exact phase_qftAddend hlen' x
    rw [hdiag] at hadd
    rw [qftG, fourL_cons hw, Matrix.mul_assoc, Matrix.mul_assoc, ih, ← Matrix.mul_assoc _ _ (fourL l),
      hadd, Matrix.mul_assoc, ← Matrix.mul_assoc, kron_one_mul_refPort, Matrix.mul_assoc]

end Gradient

end Refined

end LinearQuerySynthesis
