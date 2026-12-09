import LinearQuerySynthesis.Consistency.Generation.Camp.W1gf.ParS

set_option autoImplicit false

/-!
* **`CoefSpecW`**: `CoefSpec` with the time `K ((n+1)^5 vA2² + vA2³)` in place of `K (n+1)^5 vA2²`
 (`coefSpecW_of_coefSpec`: `CoefSpec → CoefSpecW`). The extra `vA2³` pays the bit length of `L / (u+1)` and
 the power `2^{e_* - e}`, numbers of `≈ log₂ p` bits whose bit loops take `≈ log₂ p` rounds;
* **`pow_mod_card`** (Fermat): `X^{a mod (q-1) + 1} = X^{a+1}` in a finite field of `q` elements, so the
 power `X^{2u+1}` of an entry is computed with an exponent below `2^m` (**`gpow_red`**);
* **`cfT_get`**, **`cfT_ge`**: the table entry `k` is `coefC` at `(k / nZ, k % nZ)` below `s_{i+1} nZ`, `0` above;
* **`coefC_pos`**: the value of `coefC` at `t ≥ 1` in closed form.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gf

open Exec Gen W1jB Refined GF2 W1y

/-- **One entry of the table into register `42`**, at the time `K ((n+1)^5 vA2² + vA2³)`. -/
def CoefSpecW : Prop :=
  ∃ (P : Prog) (K : ℕ), ∀ n p i k : ℕ, i < Prm.J n → k < Prm.s n (i + 2) * W1z.nZ n p →
    Triple (fun s => (∀ j < 9, s.reg (32 + j) = (W1z.parL n p i j : ℤ)) ∧ s.reg 41 = k) P
      (fun s s' => s'.reg 42 = (((W1z.cfT n p i).getD k 0 : ℕ) : ℤ) ∧ (∀ r < 200, r ≠ 42 → s'.reg r = s.reg r) ∧
        s'.arr = s.arr ∧ s'.out = s.out)
      (K * ((n + 1) ^ 5 * vA2 n p ^ 2 + vA2 n p ^ 3))

/--  `CoefSpec` gives `CoefSpecW` (its time is the smaller one). -/
theorem coefSpecW_of_coefSpec (h : W1z.CoefSpec) : CoefSpecW := by
  obtain ⟨P, K, hP⟩ := h
  refine ⟨P, K, fun n p i k hi hk s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hP n p i k hi hk s hs
  exact ⟨h1, h2.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))⟩

/-! ### Fermat in a finite field -/

theorem pow_mod_card {K : Type*} [Field K] [Fintype K] (X : K) (a : ℕ) :
    X ^ (a % (Fintype.card K - 1) + 1) = X ^ (a + 1) := by
  set q := Fintype.card K with hq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have key : ∀ c t, X ^ (c + 1 + (q - 1) * t) = X ^ (c + 1) := by
    intro c t
    induction t with
    | zero => simp
    | succ t ih =>
      have e : c + 1 + (q - 1) * (t + 1) = (c + (q - 1) * t) + q := by
        rw [Nat.mul_succ]; omega
      rw [e, pow_add, FiniteField.pow_card, ← pow_succ, ← ih]
      congr 1; ring
  calc X ^ (a % (q - 1) + 1) = X ^ (a % (q - 1) + 1 + (q - 1) * (a / (q - 1))) := (key _ _).symm
    _ = X ^ (a + 1) := by congr 1; have := Nat.mod_add_div a (q - 1); omega

theorem card_fld (n : ℕ) : Fintype.card (Fld n) = 2 ^ fieldDeg n := by
  rw [GF.card_GF, deg_modulus]

/-- **The reduced exponent** in `𝔽_{2^m}`. -/
theorem gpow_red (n : ℕ) (X : Fld n) (a : ℕ) :
    GF.gpow X (a % (2 ^ fieldDeg n - 1) + 1) = GF.gpow X (a + 1) := by
  have h := pow_mod_card X a
  rw [card_fld] at h
  exact h

/-! ### The entries of the table -/

theorem cfT_get {n p i k : ℕ} (hk : k < Prm.s n (i + 1) * W1z.nZ n p) :
    (W1z.cfT n p i).getD k 0 = (GenS.FieldC.coefC (modulus n) (modulus n).size (2 ^ ((modulus n).size - 1))
      (Prm.L n p) (fieldDeg n) (estar (Prm.L n p)) (k / W1z.nZ n p) (k % W1z.nZ n p)).val := by
  have hk' : k < Prm.s n (i + 1) * (1 + Prm.L n p * fieldDeg n) := hk
  unfold W1z.cfT
  simp only [GenS.FieldC.coefTabC, val_bind, mulN_val, PrmC.mapC_val0]
  rw [Gen.getD_map_range _ _ hk']
  simp only [divN_val, modN_val]
  rfl

theorem cfT_ge {n p i k : ℕ} (hk : Prm.s n (i + 1) * W1z.nZ n p ≤ k) : (W1z.cfT n p i).getD k 0 = 0 :=
  List.getD_eq_default _ _ (by rw [W1z.cfT_len]; exact hk)

theorem coefC_zero (f fs pw L m es j : ℕ) : (GenS.FieldC.coefC f fs pw L m es j 0).val = 1 := by
  simp only [GenS.FieldC.coefC, val_bind, eqN_val, decide_true, ↓reduceIte, val_pure]

/-- **The value of an entry at `t ≥ 1`.** -/
theorem coefC_pos {f L m es j t : ℕ} (ht : t ≠ 0) :
    (GenS.FieldC.coefC f f.size (2 ^ (f.size - 1)) L m es j t).val =
      (GF.gpow (GF.ofNat' (j + 1) : GF f) (2 * ((t - 1) / m) + 1)).val / 2 ^ ((t - 1) % m) % 2 *
        2 ^ (es - (1 + ((L / ((t - 1) / m + 1)).size - 1))) := by
  have hgp := GenS.FieldC.gpowL_val (2 * ((t - 1) / m) + 1).size (GF.ofNat' (j + 1) : GF f)
    (2 * ((t - 1) / m) + 1) le_rfl
  have hx : (j + 1) % 2 ^ (f.size - 1) = (GF.ofNat' (j + 1) : GF f).val := rfl
  simp only [GenS.FieldC.coefC, val_bind, eqN_val, ht, decide_false, Bool.false_eq_true, ↓reduceIte, subN_val,
    divN_val, modN_val, addN_val, mulN_val, sizeC_val, pw2C_val]
  rw [hx, hgp]

end W1gf

end IBC

end LinearQuerySynthesis
