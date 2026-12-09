import LinearQuerySynthesis.Consistency.Generation.Camp.W1gf.Coef3
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gf.ParS
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.RootS

set_option autoImplicit false

/-! Supporting definitions and lemmas (`tab_costW`, `entW_ge`, `term2W_le`, `tabSpec_ofW`, `genLvW`, `genLv_of_isqrt`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gf

open Exec Gen SLC Refined Refined.XC RandomSubcubic W1z

/-- The time of the table with an entry time `KC · E`. -/
theorem tab_costW {cP cW KP KC a n p B lenB Zi D E : ℕ} (hP : cP ≤ KP * B)
    (hZi : Zi = a + 3 * vA2 n p + 8) (hD : D = vA2 n p + 10)
    (hW : cW ≤ (3 * Zi + 4) + lenB * (3 * cB Zi + KC * E + 10 * Zi + 2 * D + 8))
    (hlen : lenB ≤ 2 ^ n * (21 * (n + 1) * (n + p + 1))) (hE : vA2 n p ^ 2 ≤ E)
    (hB2 : 2 ^ n * (n + 1) * (n + p + 1) * E ≤ B) (hBv : vA2 n p ≤ B) :
    cP + cW ≤ (KP + 21 * (6500 * (a + 1) ^ 2 + KC) + 37 * (a + 1)) * B := by
  have hv1 : 1 ≤ vA2 n p := by unfold vA2; omega
  generalize vA2 n p = v at hv1 hZi hD hW hE hBv
  subst hZi hD
  have hX1 : 1 ≤ (a + 1) * v := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hvX : v ≤ (a + 1) * v := Nat.le_mul_of_pos_left _ (by omega)
  have hZX : a + 3 * v + 8 ≤ 11 * ((a + 1) * v) := by nlinarith
  have hXB : (a + 1) * v ≤ (a + 1) * B := Nat.mul_le_mul_left _ hBv
  have hX2 : ((a + 1) * v) ^ 2 ≤ (a + 1) ^ 2 * E := by
    rw [mul_pow]; exact Nat.mul_le_mul_left _ hE
  have hprod0 : (2 ^ n * (21 * (n + 1) * (n + p + 1))) * ((6500 * (a + 1) ^ 2 + KC) * E) =
      21 * (6500 * (a + 1) ^ 2 + KC) * (2 ^ n * (n + 1) * (n + p + 1) * E) := by ring
  have hsplit : (6500 * (a + 1) ^ 2 + KC) * E = 6500 * ((a + 1) ^ 2 * E) + KC * E := by ring
  have e : (KP + 21 * (6500 * (a + 1) ^ 2 + KC) + 37 * (a + 1)) * B =
      KP * B + 21 * (6500 * (a + 1) ^ 2 + KC) * B + 37 * ((a + 1) * B) := by ring
  have hB3 : 21 * (6500 * (a + 1) ^ 2 + KC) * (2 ^ n * (n + 1) * (n + p + 1) * E) ≤
      21 * (6500 * (a + 1) ^ 2 + KC) * B := Nat.mul_le_mul_left _ hB2
  generalize (a + 1) * v = X at hX1 hvX hZX hXB hX2
  have hcB : cB (a + 3 * v + 8) ≤ 2116 * X ^ 2 := by
    unfold cB
    have h1 : 2 * (a + 3 * v + 8) + 1 ≤ 23 * X := by omega
    calc 4 * (2 * (a + 3 * v + 8) + 1) ^ 2 ≤ 4 * (23 * X) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = 2116 * X ^ 2 := by ring
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) _
  have hent : 3 * cB (a + 3 * v + 8) + KC * E + 10 * (a + 3 * v + 8) + 2 * (v + 10) + 8 ≤
      (6500 * (a + 1) ^ 2 + KC) * E := by
    rw [hsplit]; omega
  have hprod : lenB * (3 * cB (a + 3 * v + 8) + KC * E + 10 * (a + 3 * v + 8) +
      2 * (v + 10) + 8) ≤ 21 * (6500 * (a + 1) ^ 2 + KC) * B := by
    calc _ ≤ (2 ^ n * (21 * (n + 1) * (n + p + 1))) * ((6500 * (a + 1) ^ 2 + KC) * E) :=
          Nat.mul_le_mul hlen hent
      _ = _ := hprod0
      _ ≤ _ := hB3
  rw [e]
  omega

/-- The entry time of `CoefSpecW` is at least `vA2²`. -/
theorem entW_ge (n p : ℕ) : vA2 n p ^ 2 ≤ (n + 1) ^ 5 * vA2 n p ^ 2 + vA2 n p ^ 3 :=
  le_trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)) (Nat.le_add_right _ _)

/-- **The target budget absorbs the entry time of `CoefSpecW`**: `2^n (n+1) (n+p+1) ((n+1)^5 vA2² + vA2³)` is at
most the first two terms of `BdG`. -/
theorem term2W_le (n p : ℕ) :
    2 ^ n * (n + 1) * (n + p + 1) * ((n + 1) ^ 5 * vA2 n p ^ 2 + vA2 n p ^ 3) ≤ W1jB.BdG n p := by
  have hv : 1 ≤ vA2 n p := by unfold vA2; omega
  have hN : 2 ^ n ≤ (2 ^ n) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hbb : n + p + 1 ≤ (n + p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h6 : (n + 1) ^ 6 ≤ (n + 1) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : n + 1 ≤ (n + 1) ^ 12 := Nat.le_self_pow (by norm_num) _
  have hv3 : vA2 n p ^ 3 ≤ vA2 n p ^ 6 := Nat.pow_le_pow_right hv (by norm_num)
  have k1 : 2 ^ n * (n + 1) ^ 6 * (n + p + 1) * vA2 n p ^ 2 ≤
      (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hN h6) hbb)
  have k2 : 2 ^ n * (n + 1) * (n + p + 1) * vA2 n p ^ 3 ≤ 2 ^ n * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 6 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) hbb) hv3
  calc 2 ^ n * (n + 1) * (n + p + 1) * ((n + 1) ^ 5 * vA2 n p ^ 2 + vA2 n p ^ 3) =
        2 ^ n * (n + 1) ^ 6 * (n + p + 1) * vA2 n p ^ 2 + 2 ^ n * (n + 1) * (n + p + 1) * vA2 n p ^ 3 := by ring
    _ ≤ (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2 +
        2 ^ n * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 6 := Nat.add_le_add k1 k2
    _ ≤ W1jB.BdG n p := by unfold W1jB.BdG; exact Nat.le_add_right _ _

/--  **The coefficient table from its parameters and one entry** (`tabSpec_of`, entry time of `CoefSpecW`). -/
theorem tabSpec_ofW (hP : ParSpec) (hC : CoefSpecW) (A : ℕ) : TabSpec A := by
  obtain ⟨PP, KP, hP⟩ := hP
  obtain ⟨PC, KC, hC⟩ := hC
  refine ⟨.seq PP (W1jB.wrLoop A 41 42 40 PC), KP + 21 * (6500 * (A.size + 1) ^ 2 + KC) + 37 * (A.size + 1), ?_⟩
  intro n p i hi s ⟨hat, hV, hcase⟩
  obtain ⟨⟨p1, p2, p3, p4⟩, pc⟩ := hP n p i hi s hat
  set s1 := (PP.run s).val with hs1
  set lenB := Prm.s n (i + 2) * nZ n p with hlenB
  set Zi := A.size + 3 * vA2 n p + 8 with hZi
  set D := vA2 n p + 10 with hD
  -- the invariant of the loop
  let J : St → Prop := fun t => (∀ r < 200, r ≠ 41 → r ≠ 42 → t.reg r = s1.reg r) ∧
    (∀ B, B ≠ A → t.arr B = s1.arr B) ∧ t.out = s1.out
  have hJa : ∀ t j x, J t → J (t.setArr A j x) := by
    intro t j x ⟨h1, h2, h3⟩
    refine ⟨fun r hr h41 h42 => h1 r hr h41 h42, fun B hB => ?_, h3⟩
    show Function.update t.arr A (Function.update (t.arr A) j x) B = _
    rw [Function.update_of_ne hB]; exact h2 B hB
  have hJr : ∀ t x, J t → J (t.setReg 41 x) := by
    intro t x ⟨h1, h2, h3⟩
    refine ⟨fun r hr h41 h42 => ?_, h2, h3⟩
    show Function.update t.reg 41 x r = _
    rw [Function.update_of_ne h41]; exact h1 r hr h41 h42
  have hf : ∀ k < lenB, ((((cfT n p i).getD k 0 : ℕ) : ℤ)).natAbs < 2 ^ D := by
    intro k _
    rw [Int.natAbs_natCast]
    exact (cfT_lt n p i k).trans_le (Nat.pow_le_pow_right (by norm_num) (by have := estar_le_vA2 n p; omega))
  have hbody : ∀ k < lenB, Triple (fun t => J t ∧ t.reg 41 = k) PC
      (fun t t' => J t' ∧ t'.reg 41 = k ∧ t'.reg 42 = (((cfT n p i).getD k 0 : ℕ) : ℤ) ∧ t'.arr A = t.arr A)
      (KC * ((n + 1) ^ 5 * vA2 n p ^ 2 + vA2 n p ^ 3)) := by
    intro k hk t ⟨⟨h1, h2, h3⟩, h41⟩
    have hpar : ∀ j < 9, t.reg (32 + j) = (parL n p i j : ℤ) := fun j hj => by
      rw [h1 _ (by omega) (by omega) (by omega), p1 j hj]
    obtain ⟨⟨c1, c2, c3, c4⟩, cc⟩ := hC n p i k hi hk t ⟨hpar, h41⟩
    refine ⟨⟨⟨fun r hr r41 r42 => by rw [c2 r hr r42, h1 r hr r41 r42], fun B hB => by rw [c3, h2 B hB],
      by rw [c4, h3]⟩, by rw [c2 41 (by omega) (by omega), h41], c1, by rw [c3]⟩, cc⟩
  have hZ8 : 256 ≤ 2 ^ Zi := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ Zi := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAZ : A < 2 ^ Zi := (Nat.lt_size_self A).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hW := wrLoopO_spec A 41 42 40 PC lenB Zi D (KC * ((n + 1) ^ 5 * vA2 n p ^ 2 + vA2 n p ^ 3))
    (fun k => (((cfT n p i).getD k 0 : ℕ) : ℤ)) J (by omega) hAZ (by omega) (by omega) (by omega)
    (lenB_lt n p i A.size) (by omega) hf hJa hJr hbody
  have hJ1 : J s1 := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  have hc1 : s1.reg 40 = lenB := by rw [p1 8 (by omega)]; rfl
  obtain ⟨⟨⟨w1, w2, w3⟩, w4⟩, wc⟩ := hW s1 ⟨hJ1, hc1⟩
  rw [run_seq_cost, run_seq_val, ← hs1]
  refine ⟨⟨fun j => ?_, fun r h1 h2 => ?_, fun B hB => ?_, ?_⟩, ?_⟩
  · rw [w4 j]
    split_ifs with hj
    · rfl
    · have hl1 : (cfT n p i).length ≤ j := by
        rw [cfT_len]; have := s_mono n i
        have : Prm.s n (i + 1) * nZ n p ≤ lenB := Nat.mul_le_mul_right _ this
        omega
      rw [List.getD_eq_default _ _ hl1, hs1, p3]
      rcases hcase with hz | ⟨hJ, hE⟩
      · rw [hz j]; rfl
      · rw [hE j]
        have hl2 : (cfT n p (i + 1)).length ≤ j := by rw [cfT_len, show i + 1 + 1 = i + 2 from rfl]; omega
        rw [List.getD_eq_default _ _ hl2]
  · rw [w1 r (by omega) (by omega) (by omega), p2 r (by omega) (by omega)]
  · rw [w2 B hB, p3]
  · rw [w3, p4]
  · exact tab_costW pc rfl rfl wc (lenB_le n p i) (entW_ge n p) (term2W_le n p) (vA2_le_BdG n p)

/--
 **The level loader from the square root, the parameters and one entry** (`genLv_of_parts4` with
`CoefSpecW`).
-/
theorem genLvW (hI : W1jB.IsqrtSub) (hP : ParSpec) (hC : CoefSpecW) : W1jB.GenLv :=
  genLv_of_parts2 atomSpec (rootSpec_of hI) (tabSpec_ofW hP hC) rootBd

/-- **The level loader from the target square-root subroutine alone.** -/
theorem genLv_of_isqrt (hI : W1jB.IsqrtSub) : W1jB.GenLv :=
  genLvW hI parSpec coefSpecW


end W1gf

end IBC

end LinearQuerySynthesis

