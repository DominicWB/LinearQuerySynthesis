/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.EmissionBound` (`le2`, `pow_le2`, `mono2`, `add_le2`, `mul_le2`, `size_le2`, ...). -/
import LinearQuerySynthesis.RandomSubcubic.WiredExponent
import LinearQuerySynthesis.RandomSubcubic.ProductSetup

/-!
## Eq. (J.2): arithmetic-count (`Exec.Cnt`) emission bound for the product kernel

* `RandomSubcubic.WiredExponent.kernel_emitted`: installed-circuit gate count `k.cost ≤ B d^{9/4+γ} (w+h+1)³`
  and `Exec.Cnt` arithmetic-count emission cost (`≤ B d^{9/4+γ} (w+h+1)^e`, with `e = 7`) for
  `ProductSetup.compiler`, which emits the standalone kernel gate list `k.gs` (note: in
  `Gen/Compile.lean`, `inTabC` list appends `t ++ [ws]`, `tab.getD` lookups, and `Function.update`
  sit outside `.cost`; for machine-checked indexed RAM emission of a level kernel, see
  `KernelTwin.kernel_twin_proved` in `SubcubicWriter/W5o/KOutT.lean` lowered to `IBC.Prog` via
  `GateTwin.twin_machine` in `SubcubicWriter/W5j/G0Lib.lean`, with cost `W xs * Kc Z` under fit,
  memory, and initial-state premises). Hypothesis `RationalNineQuarters` as in
  `WiredExponent.kernel` (`kernel_of_emitted`).
* `RandomSubcubic.EmissionBound.compiler_cost_closed`: the closed form `K (w+h+1)⁶ · count k r h`.
* This module imports modules of the randomised root.
-/

namespace LinearQuerySynthesis.RandomSubcubic.EmissionBound
open Bilinear BilinearEmit BooleanLower ExactProduct Exec Gen SLC IndexCost

/-! ### Powers of two and bit lengths -/

theorem le2 (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

theorem pow_le2 (a n : ℕ) : a ^ n ≤ 2 ^ (a * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (le2 a) n

theorem mono2 {n x y : ℕ} (h : n ≤ 2 ^ x) (hxy : x ≤ y) : n ≤ 2 ^ y :=
  h.trans (Nat.pow_le_pow_right (by norm_num) hxy)

theorem add_le2 {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) : a + b ≤ 2 ^ (x + y + 1) := by
  have h1 := mono2 ha (Nat.le_add_right x y)
  have h2 := mono2 hb (Nat.le_add_left y x)
  rw [pow_succ]
  omega

theorem mul_le2 {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) : a * b ≤ 2 ^ (x + y) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem size_le2 {n x : ℕ} (h : n ≤ 2 ^ x) : n.size ≤ x + 1 :=
  Nat.size_le.2 (h.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self x)))

/-- `cB (c H) ≤ cB c · H²` for `H ≥ 1`. -/
theorem cB_scale (c H : ℕ) (hH : 1 ≤ H) : cB (c * H) ≤ cB c * H ^ 2 := by
  unfold cB
  have h1 : 2 * (c * H) + 1 ≤ (2 * c + 1) * H := by nlinarith
  calc 4 * (2 * (c * H) + 1) ^ 2 ≤ 4 * ((2 * c + 1) * H) ^ 2 := by gcongr
    _ = 4 * (2 * c + 1) ^ 2 * H ^ 2 := by ring

/-- The charge of one operation on the bit length of a number below `2^{cH}`. -/
theorem cB_size {n c H : ℕ} (hH : 1 ≤ H) (h : n ≤ 2 ^ (c * H)) :
    cB n.size ≤ cB (c + 1) * H ^ 2 := by
  refine (cB_mono ?_).trans (cB_scale (c + 1) H hH)
  have h1 := size_le2 h
  nlinarith

/-- The charge of one operation on two numbers below `2^{cH}`. -/
theorem cN_cap {a b c H : ℕ} (hH : 1 ≤ H) (ha : a ≤ 2 ^ (c * H)) (hb : b ≤ 2 ^ (c * H)) :
    cN a b ≤ cB (c + 1) * H ^ 2 := by
  have e : c * H + 1 ≤ (c + 1) * H := by nlinarith
  have hlt : (2 : ℕ) ^ (c * H) < 2 ^ ((c + 1) * H) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact (cN_le_cB (ha.trans_lt hlt) (hb.trans_lt hlt)).trans (cB_scale _ _ hH)

/-! ### The number of scalar instructions -/

theorem one_le_cells (k h : ℕ) (hk : 0 < k) : 1 ≤ cells k h :=
  Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos hk)

theorem cells_le_count (k r h : ℕ) : cells k h ≤ count k r h := by
  cases h with
  | zero => simp [cells, count]
  | succ h => dsimp [count]; omega

theorem out_le_count (k r h : ℕ) : outBase k r h 0 ≤ count k r h := by
  cases h with
  | zero => simp [outBase, count]
  | succ h => dsimp [outBase, count]; omega

theorem count_le (k r h : ℕ) (hk : 0 < k) (hkk : k * k ≤ r) :
    count k r h ≤ (1 + (2 * r + 1) * h) * r ^ h :=
  (count_slots k r h hk).trans (Cost.slots_le k r (2 * r + 1) 1 h hkk)

theorem count_le2 (k r h : ℕ) (hk : 0 < k) (hkk : k * k ≤ r) :
    count k r h ≤ 2 ^ ((3 * r + 1) * h) := by
  have h1 : 1 + (2 * r + 1) * h ≤ 2 ^ ((2 * r + 1) * h) := by
    have := Nat.lt_two_pow_self (n := (2 * r + 1) * h)
    omega
  exact mono2 ((count_le k r h hk hkk).trans (mul_le2 h1 (pow_le2 r h))) (le_of_eq (by ring))

/-! ### The five terms of `ProductSetup.compiler_cost` -/

/-- The stride records. -/
theorem stride_term (k r h w : ℕ) :
    7 * h * cB (ProductSetup.strideCap k r h).size ≤
      7 * cB (strideRate k r + k + r + 4) * (w + h + 1) ^ 3 := by
  obtain ⟨H, hH⟩ : ∃ H, H = w + h + 1 := ⟨_, rfl⟩
  rw [← hH]
  have hcap : ProductSetup.strideCap k r h ≤ 2 ^ ((strideRate k r + k + r + 3) * H) := by
    have e : ProductSetup.strideCap k r h = strideRate k r ^ (h + 1) + (k + r + 2) := by
      unfold ProductSetup.strideCap; ring
    rw [e]
    refine mono2 (add_le2 (pow_le2 _ _) (le2 _)) ?_
    subst hH
    nlinarith [Nat.zero_le (strideRate k r * w), Nat.zero_le ((k + r + 3) * (w + h))]
  have hs := cB_size (by omega) hcap
  calc 7 * h * cB (ProductSetup.strideCap k r h).size
      ≤ 7 * H * (cB (strideRate k r + k + r + 3 + 1) * H ^ 2) := by gcongr; omega
    _ = 7 * cB (strideRate k r + k + r + 4) * H ^ 3 := by ring

theorem sum16 (Q X : ℕ) (h : Q ≤ X) :
    Q + (3 * X + (Q + (Q + (Q + (Q + (Q + (Q + (Q + (Q + (Q + (Q + (Q + (Q + (Q + Q)))))))))))))) ≤
      18 * X := by
  omega

/-- The public parameters. -/
theorem parameter_term (den guard h w s cl out c : ℕ) (hd : 0 < den)
    (hM : 11 * (2 * (2 * w + 3 * s * h) + guard + 2 + 3 * h * den + 1) + 3 * s + den ≤
      2 ^ (c * (w + h + 1)))
    (hcl : 2 * cl ≤ 2 ^ (c * (w + h + 1))) (hout : out ≤ 2 ^ (c * (w + h + 1)))
    (hden : den ^ (3 * h) + den ≤ 2 ^ (c * (w + h + 1))) :
    ProductSetup.parameterBudget den guard h w s cl out ≤ 18 * cB (c + 1) * (w + h + 1) ^ 3 := by
  obtain ⟨H, hH⟩ : ∃ H, H = w + h + 1 := ⟨_, rfl⟩
  rw [← hH] at hM hcl hout hden ⊢
  have hH1 : 1 ≤ H := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = cB (c + 1) * H ^ 2 := ⟨_, rfl⟩
  have hhd : h ≤ 3 * h * den := by nlinarith
  obtain ⟨sh, hsh⟩ : ∃ sh, sh = 3 * s * h := ⟨_, rfl⟩
  obtain ⟨dh, hdh⟩ : ∃ dh, dh = 3 * h * den := ⟨_, rfl⟩
  rw [← hsh, ← hdh] at hM
  rw [← hdh] at hhd
  have key : ∀ x y, x ≤ 11 * (2 * (2 * w + sh) + guard + 2 + dh + 1) + 3 * s + den + 2 * cl + out →
      y ≤ 11 * (2 * (2 * w + sh) + guard + 2 + dh + 1) + 3 * s + den + 2 * cl + out →
      x ≤ 2 ^ (c * H) ∨ x ≤ 2 * cl ∨ x ≤ out → y ≤ 2 ^ (c * H) ∨ y ≤ 2 * cl ∨ y ≤ out →
      cN x y ≤ Q := by
    intro x y _ _ hx hy
    rw [hQ]
    refine cN_cap hH1 ?_ ?_
    · rcases hx with hx | hx | hx
      · exact hx
      · exact hx.trans hcl
      · exact hx.trans hout
    · rcases hy with hy | hy | hy
      · exact hy
      · exact hy.trans hcl
      · exact hy.trans hout
  have small : ∀ x, x ≤ 11 * (2 * (2 * w + sh) + guard + 2 + dh + 1) + 3 * s + den →
      x ≤ 2 ^ (c * H) := fun x hx => hx.trans hM
  have hpow := (cB_size hH1 hden).trans_eq hQ.symm
  unfold ProductSetup.parameterBudget
  dsimp only
  rw [← hsh, ← hdh]
  have k1 := key 3 h (by omega) (by omega) (Or.inl (small _ (by omega))) (Or.inl (small _ (by omega)))
  have k2 := key 2 w (by omega) (by omega) (Or.inl (small _ (by omega))) (Or.inl (small _ (by omega)))
  have k3 := key 3 s (by omega) (by omega) (Or.inl (small _ (by omega))) (Or.inl (small _ (by omega)))
  have k4 := key (3 * s) h (by omega) (by omega) (Or.inl (small _ (by omega)))
    (Or.inl (small _ (by omega)))
  have k5 := key (2 * w) sh (by omega) (by omega) (Or.inl (small _ (by omega)))
    (Or.inl (small _ (by omega)))
  have k6 := key 2 (2 * w + sh) (by omega) (by omega) (Or.inl (small _ (by omega)))
    (Or.inl (small _ (by omega)))
  have k7 := key (2 * (2 * w + sh)) guard (by omega) (by omega) (Or.inl (small _ (by omega)))
    (Or.inl (small _ (by omega)))
  have k8 := key (2 * (2 * w + sh) + guard) 2 (by omega) (by omega) (Or.inl (small _ (by omega)))
    (Or.inl (small _ (by omega)))
  have k9 := key (3 * h) den (by omega) (by omega) (Or.inl (small _ (by omega)))
    (Or.inl (small _ (by omega)))
  have k10 := key (2 * (2 * w + sh) + guard + 2) dh (by omega) (by omega)
    (Or.inl (small _ (by omega))) (Or.inl (small _ (by omega)))
  have k11 := key (2 * (2 * w + sh) + guard + 2 + dh) 1 (by omega) (by omega)
    (Or.inl (small _ (by omega))) (Or.inl (small _ (by omega)))
  have k12 := key 11 (2 * (2 * w + sh) + guard + 2 + dh + 1) (by omega) (by omega)
    (Or.inl (small _ (by omega))) (Or.inl (small _ (by omega)))
  have k13 := key (11 * (2 * (2 * w + sh) + guard + 2 + dh + 1)) 1 (by omega) (by omega)
    (Or.inl (small _ (by omega))) (Or.inl (small _ (by omega)))
  have k14 := key 2 cl (by omega) (by omega) (Or.inl (small _ (by omega))) (Or.inr (Or.inl (by omega)))
  have k15 := key (2 * cl) out (by omega) (by omega) (Or.inr (Or.inl le_rfl)) (Or.inr (Or.inr le_rfl))
  have hQH : Q ≤ H * Q := Nat.le_mul_of_pos_left _ (by omega)
  have ht : 3 * h * cB (den ^ (3 * h) + den).size ≤ 3 * (H * Q) := by
    calc 3 * h * cB (den ^ (3 * h) + den).size ≤ 3 * H * Q := by gcongr; omega
      _ = 3 * (H * Q) := by ring
  have e : 18 * cB (c + 1) * H ^ 3 = 18 * (H * Q) := by rw [hQ]; ring
  rw [e]
  refine le_trans (Nat.add_le_add k1 (Nat.add_le_add ht (Nat.add_le_add k2 (Nat.add_le_add k3
    (Nat.add_le_add k4 (Nat.add_le_add k5 (Nat.add_le_add k6 (Nat.add_le_add k7 (Nat.add_le_add k8
    (Nat.add_le_add k9 (Nat.add_le_add k10 (Nat.add_le_add k11 (Nat.add_le_add k12
    (Nat.add_le_add k13 (Nat.add_le_add k14 k15))))))))))))))) (sum16 Q (H * Q) hQH)

/-- The expression prefix: every operand and coefficient of every scalar gate. -/
theorem prefix_term (k r h w c : ℕ) (hcnt : count k r h ≤ 2 ^ (c * (w + h + 1))) :
    count k r h * (cB (count k r h).size +
        k * (k * (r * (fieldCharge k r h + fieldCharge k r h)))) ≤
      (cB (c + 1) + 32 * (k * (k * r)) *
        cB (2 * ((strideRate k r).size + 1) + 2 +
          12 * (9 * ((strideRate k r).size + 1) + 3 * k.size + r.size + 1))) *
        (w + h + 1) ^ 5 * count k r h := by
  obtain ⟨H, hH⟩ : ∃ H, H = w + h + 1 := ⟨_, rfl⟩
  rw [← hH] at hcnt ⊢
  have hH1 : 1 ≤ H := by omega
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (strideRate k r).size := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 3 * k.size + r.size + 1 := ⟨_, rfl⟩
  have hF : fieldCharge k r h ≤ 16 * cB (2 * (ρ + 1) + 2 + 12 * (9 * (ρ + 1) + κ)) * H ^ 5 := by
    unfold fieldCharge
    dsimp only
    rw [← hρ, show 9 * (1 + h * ρ) + 3 * k.size + r.size + 1 = 9 * (1 + h * ρ) + κ by omega]
    have hW : 1 + h * ρ ≤ (ρ + 1) * H := by subst hH; nlinarith [Nat.zero_le (ρ * w)]
    have hκH : κ ≤ κ * H := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : 2 ≤ 2 * H ^ 2 := by nlinarith [Nat.one_le_pow 2 H (by omega)]
    have hHH : H ≤ H ^ 2 := by nlinarith
    have hin : 2 * (1 + h * ρ) + 2 + (h + 1) * (12 * (9 * (1 + h * ρ) + κ)) ≤
        (2 * (ρ + 1) + 2 + 12 * (9 * (ρ + 1) + κ)) * H ^ 2 := by
      calc 2 * (1 + h * ρ) + 2 + (h + 1) * (12 * (9 * (1 + h * ρ) + κ))
          ≤ 2 * ((ρ + 1) * H ^ 2) + 2 * H ^ 2 + H * (12 * (9 * ((ρ + 1) * H) + κ * H)) := by
            have a1 : 1 + h * ρ ≤ (ρ + 1) * H ^ 2 := hW.trans (Nat.mul_le_mul_left _ hHH)
            have a2 : h + 1 ≤ H := by omega
            gcongr
        _ = (2 * (ρ + 1) + 2 + 12 * (9 * (ρ + 1) + κ)) * H ^ 2 := by ring
    calc 16 * h * cB (2 * (1 + h * ρ) + 2 + (h + 1) * (12 * (9 * (1 + h * ρ) + κ)))
        ≤ 16 * H * (cB (2 * (ρ + 1) + 2 + 12 * (9 * (ρ + 1) + κ)) * (H ^ 2) ^ 2) := by
          have a3 : h ≤ H := by omega
          have a4 := (cB_mono hin).trans (cB_scale _ _ (Nat.one_le_pow 2 H (by omega)))
          gcongr
      _ = 16 * cB (2 * (ρ + 1) + 2 + 12 * (9 * (ρ + 1) + κ)) * H ^ 5 := by ring
  have hs := cB_size hH1 hcnt
  have hH25 : H ^ 2 ≤ H ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [← hρ, show 9 * (ρ + 1) + 3 * k.size + r.size + 1 = 9 * (ρ + 1) + κ by omega]
  obtain ⟨G, hG⟩ : ∃ G, G = cB (2 * (ρ + 1) + 2 + 12 * (9 * (ρ + 1) + κ)) := ⟨_, rfl⟩
  rw [← hG] at hF ⊢
  calc count k r h * (cB (count k r h).size +
        k * (k * (r * (fieldCharge k r h + fieldCharge k r h))))
      ≤ count k r h * (cB (c + 1) * H ^ 5 + k * (k * (r * (16 * G * H ^ 5 + 16 * G * H ^ 5)))) := by
        have a5 := hs.trans (Nat.mul_le_mul_left _ hH25)
        gcongr
    _ = (cB (c + 1) + 32 * (k * (k * r)) * G) * H ^ 5 * count k r h := by ring

/-- The division kit. -/
theorem kit_term (d m A c h w : ℕ) (hd : d ≤ A * (w + h + 1)) (hm : m ≤ 2 ^ (c * (w + h + 1))) :
    (6 * d + 5) * cB (ProductEmitter.kitBits d m) ≤
      (6 * A + 5) * cB (11 * A + c + 10) * (w + h + 1) ^ 3 := by
  obtain ⟨H, hH⟩ : ∃ H, H = w + h + 1 := ⟨_, rfl⟩
  rw [← hH] at hd hm ⊢
  have hH1 : 1 ≤ H := by omega
  have h10 : 10 ≤ 2 ^ 4 := by norm_num
  have hsum := add_le2 (add_le2 (add_le2 (le_refl (2 ^ (5 * d))) hm) (le2 d)) h10
  have hsz := size_le2 hsum
  have hkb : ProductEmitter.kitBits d m ≤ (11 * A + c + 10) * H := by
    unfold ProductEmitter.kitBits
    have e1 : (11 * A + c + 10) * H = 11 * (A * H) + c * H + 10 * H := by ring
    rw [e1]
    omega
  calc (6 * d + 5) * cB (ProductEmitter.kitBits d m)
      ≤ ((6 * A + 5) * H) * (cB (11 * A + c + 10) * H ^ 2) := by
        have a1 : 6 * d + 5 ≤ (6 * A + 5) * H := by
          have e2 : (6 * A + 5) * H = 6 * (A * H) + 5 * H := by ring
          rw [e2]; omega
        have a2 := (cB_mono hkb).trans (cB_scale _ _ hH1)
        gcongr
    _ = (6 * A + 5) * cB (11 * A + c + 10) * H ^ 3 := by ring

/-- The physical emission: the identifiers of all sites. -/
theorem site_term (W base S cnt A σ c h w : ℕ) (hW : W ≤ A * (w + h + 1)) (hb : base ≤ 2 * cnt)
    (hS : S ≤ σ * cnt) (hc1 : 1 ≤ cnt) (hcnt : cnt ≤ 2 ^ (c * (w + h + 1))) :
    (2 * S + W + 1 + base * (W + 1) + S * (25 * (W + 1) ^ 2) + 4) *
        cB (PhysicalEmission.idBits W base S + W + 2) ≤
      (27 * σ + 7) * (A + 1) ^ 2 * cB (7 * σ + 10 + c + 3 * A + 5) * (w + h + 1) ^ 4 * cnt := by
  obtain ⟨H, hH⟩ : ∃ H, H = w + h + 1 := ⟨_, rfl⟩
  rw [← hH] at hW hcnt ⊢
  have hH1 : 1 ≤ H := by omega
  obtain ⟨V, hV⟩ : ∃ V, V = (A + 1) * H := ⟨_, rfl⟩
  have hWV : W + 1 ≤ V := by rw [hV]; nlinarith
  have hV1 : 1 ≤ V := by omega
  obtain ⟨X, hX⟩ : ∃ X, X = cnt * V ^ 2 := ⟨_, rfl⟩
  have hVV : V ≤ V ^ 2 := by nlinarith
  have x1 : cnt ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have x2 : V ≤ X := by rw [hX]; nlinarith
  have x3 : cnt * V ≤ X := by rw [hX]; exact Nat.mul_le_mul_left _ hVV
  have x4 : 1 ≤ X := hc1.trans x1
  have p1 : S ≤ σ * X := hS.trans (Nat.mul_le_mul_left _ x1)
  have p2 : base * (W + 1) ≤ 2 * X := by
    calc base * (W + 1) ≤ (2 * cnt) * V := Nat.mul_le_mul hb hWV
      _ = 2 * (cnt * V) := by ring
      _ ≤ 2 * X := Nat.mul_le_mul_left _ x3
  have p3 : S * (25 * (W + 1) ^ 2) ≤ 25 * σ * X := by
    calc S * (25 * (W + 1) ^ 2) ≤ (σ * cnt) * (25 * V ^ 2) := by gcongr
      _ = 25 * σ * X := by rw [hX]; ring
  have hpoly : 2 * S + W + 1 + base * (W + 1) + S * (25 * (W + 1) ^ 2) + 4 ≤ (27 * σ + 7) * X := by
    have e : (27 * σ + 7) * X = 2 * (σ * X) + 25 * σ * X + 7 * X := by ring
    rw [e]; omega
  -- the address cap
  have q1 : base * W ≤ 2 * X := (Nat.mul_le_mul_left _ (Nat.le_succ W)).trans p2
  have q2 : 6 * W ^ 2 * S ≤ 6 * σ * X := by
    calc 6 * W ^ 2 * S ≤ 6 * V ^ 2 * (σ * cnt) := by
          have : W ≤ V := by omega
          gcongr
      _ = 6 * σ * X := by rw [hX]; ring
  have hcap : PhysicalEmission.addressCap W base S ≤ (7 * σ + 10) * X := by
    unfold PhysicalEmission.addressCap
    have e : (7 * σ + 10) * X = σ * X + 6 * σ * X + 10 * X := by ring
    rw [e]; omega
  have hX2 : X ≤ 2 ^ (c * H + 2 * V) := by
    rw [hX]
    refine mul_le2 hcnt ?_
    rw [pow_mul']
    exact Nat.pow_le_pow_left (le2 V) 2
  have hcap2 : PhysicalEmission.addressCap W base S ≤ 2 ^ ((7 * σ + 10 + c + 2 * A + 2) * H) := by
    refine mono2 (hcap.trans (mul_le2 (le2 _) hX2)) ?_
    rw [hV]
    have e : (7 * σ + 10 + c + 2 * A + 2) * H = (7 * σ + 10) * H + c * H + 2 * ((A + 1) * H) := by ring
    rw [e]
    have : 7 * σ + 10 ≤ (7 * σ + 10) * H := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hid : PhysicalEmission.idBits W base S ≤ (7 * σ + 10 + c + 2 * A + 2) * H + 1 := by
    unfold PhysicalEmission.idBits
    have hne : PhysicalEmission.addressCap W base S ≠ 0 := by
      unfold PhysicalEmission.addressCap; omega
    have := (Nat.log2_lt hne).2 (hcap2.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
    omega
  have harg : PhysicalEmission.idBits W base S + W + 2 ≤ (7 * σ + 10 + c + 3 * A + 5) * H := by
    have e : (7 * σ + 10 + c + 3 * A + 5) * H =
        (7 * σ + 10 + c + 2 * A + 2) * H + A * H + 3 * H := by ring
    rw [e]; omega
  calc (2 * S + W + 1 + base * (W + 1) + S * (25 * (W + 1) ^ 2) + 4) *
        cB (PhysicalEmission.idBits W base S + W + 2)
      ≤ ((27 * σ + 7) * X) * (cB (7 * σ + 10 + c + 3 * A + 5) * H ^ 2) := by
        have a2 := (cB_mono harg).trans (cB_scale _ _ hH1)
        gcongr
    _ = (27 * σ + 7) * (A + 1) ^ 2 * cB (7 * σ + 10 + c + 3 * A + 5) * H ^ 4 * cnt := by
        rw [hX, hV]; ring

/-! ### The closed bound -/

theorem expo {a b c h H : ℕ} (hab : a + b ≤ c) (hh : h + 1 ≤ H) : a * h + b ≤ c * H :=
  calc a * h + b ≤ (a + b) * (h + 1) := by nlinarith [Nat.zero_le (b * h), Nat.zero_le a]
    _ ≤ c * H := Nat.mul_le_mul hab hh

theorem lift {T a H n j : ℕ} (hj : j ≤ 6) (hH : 1 ≤ H) (hn : 1 ≤ n) (hT : T ≤ a * H ^ j) :
    T ≤ a * (H ^ 6 * n) :=
  hT.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_right hH hj).trans (Nat.le_mul_of_pos_right _ hn)))

theorem liftc {T a H n j : ℕ} (hj : j ≤ 6) (hH : 1 ≤ H) (hT : T ≤ a * H ^ j * n) :
    T ≤ a * (H ^ 6 * n) := by
  refine hT.trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hH hj))

/-- **The emission cost in closed form.** For a fixed scheme `q` with `0 < k`, `0 < r`, `k * k ≤ r`,
bounded coefficients, and fixed `C`, `s`, the counted cost of `ProductSetup.compiler` (stride records, public parameters,
expression prefix, division kit and the identifiers of all sites) is at most a constant times
`(w+h+1)^6` times the number `count k r h` of scalar instructions. -/
theorem compiler_cost_closed {k r C m : ℕ} (q : Scheme k r) (hc : CoeffBound q C m)
    (hk : 0 < k) (hr : 0 < r) (hkk : k * k ≤ r) (s : ℕ) :
    ∃ K : ℕ, ∀ h w : ℕ,
      (ProductSetup.compiler q hk hr C h w s).cost ≤ K * (w + h + 1) ^ 6 * count k r h := by
  obtain ⟨A, hA⟩ : ∃ A, A = WiredExponent.coeff q C s := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = A + 3 * s + 4 * q.den + 3 * r + 4 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = schemeWeight k r + 7 := ⟨_, rfl⟩
  refine ⟨7 * cB (strideRate k r + k + r + 4) + 18 * cB (c + 1) +
    (cB (c + 1) + 32 * (k * (k * r)) *
      cB (2 * ((strideRate k r).size + 1) + 2 +
        12 * (9 * ((strideRate k r).size + 1) + 3 * k.size + r.size + 1))) +
    (6 * A + 5) * cB (11 * A + c + 10) + cB (c + 1) +
    (27 * σ + 7) * (A + 1) ^ 2 * cB (7 * σ + 10 + c + 3 * A + 5), fun h w => ?_⟩
  have hH1 : 1 ≤ w + h + 1 := by omega
  have hh : h + 1 ≤ w + h + 1 := by omega
  have hc1 : 1 ≤ count k r h := (one_le_cells k h hk).trans (cells_le_count k r h)
  have hcl := cells_le_count k r h
  have hout := out_le_count k r h
  have hcnt2 := count_le2 k r h hk hkk
  -- the width of the integer wires
  have hM0 : 11 * (2 * (2 * w + 3 * s * h) + guard k r C + 2 + 3 * h * q.den + 1) + 1 ≤
      A * (w + h + 1) := by
    rw [hA]
    dsimp [WiredExponent.coeff]
    ring_nf
    omega
  have hWd : SignedDivision.width (divideBits q C w s h) ≤ A * (w + h + 1) := hM0
  have hd : divideBits q C w s h ≤ A * (w + h + 1) := by
    unfold SignedDivision.width at hWd
    omega
  -- every value is below `2^{c(w+h+1)}`
  have cap_cnt : count k r h ≤ 2 ^ (c * (w + h + 1)) :=
    mono2 hcnt2 ((le_of_eq (by ring)).trans (expo (a := 3 * r + 1) (b := 0) (by omega) hh))
  have cap_M : 11 * (2 * (2 * w + 3 * s * h) + guard k r C + 2 + 3 * h * q.den + 1) + 3 * s + q.den ≤
      2 ^ (c * (w + h + 1)) := by
    refine le_trans ?_ (le2 _)
    have e : c * (w + h + 1) = A * (w + h + 1) + (3 * s + 4 * q.den + 3 * r + 4) * (w + h + 1) := by
      rw [hcdef]; ring
    have h1 : 3 * s + 4 * q.den + 3 * r + 4 ≤ (3 * s + 4 * q.den + 3 * r + 4) * (w + h + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [e]
    omega
  have cap_cl : 2 * cells k h ≤ 2 ^ (c * (w + h + 1)) :=
    mono2 (mul_le2 (le_of_eq (pow_one 2).symm) (hcl.trans hcnt2))
      ((le_of_eq (by ring)).trans (expo (a := 3 * r + 1) (b := 1) (by omega) hh))
  have cap_out : outBase k r h 0 ≤ 2 ^ (c * (w + h + 1)) := hout.trans cap_cnt
  have cap_den : q.den ^ (3 * h) + q.den ≤ 2 ^ (c * (w + h + 1)) :=
    mono2 (add_le2 (pow_le2 _ _) (le2 _))
      ((le_of_eq (by ring)).trans (expo (a := 3 * q.den) (b := q.den + 1) (by omega) hh))
  have cap_denom : denominator q h ≤ 2 ^ (c * (w + h + 1)) :=
    (Nat.le_add_right _ _).trans cap_den
  have cap_first : outBase k r h (2 * cells k h) + cells k h ≤ 2 ^ (c * (w + h + 1)) := by
    rw [outBase_shift]
    have h4 : 2 * cells k h + outBase k r h 0 + cells k h ≤ 2 ^ 2 * count k r h := by omega
    exact mono2 (h4.trans (mul_le2 le_rfl hcnt2))
      ((le_of_eq (by ring)).trans (expo (a := 3 * r + 1) (b := 2) (by omega) hh))
  have hS : PhysicalEmission.sites k r h ≤ σ * count k r h := by
    unfold PhysicalEmission.sites
    rw [hσ, add_mul, mul_comm (count k r h) (schemeWeight k r)]
    omega
  -- the five terms
  have t1 := lift (n := count k r h) (j := 3) (by norm_num) hH1 hc1 (stride_term k r h w)
  have t2 := lift (n := count k r h) (j := 3) (by norm_num) hH1 hc1
    (parameter_term q.den (guard k r C) h w s (cells k h) (outBase k r h 0) c q.den_pos cap_M
      cap_cl cap_out cap_den)
  have t3 := liftc (j := 5) (by norm_num) hH1 (prefix_term k r h w c cap_cnt)
  have t4 := lift (n := count k r h) (j := 3) (by norm_num) hH1 hc1
    (kit_term (divideBits q C w s h) (denominator q h) A c h w hd cap_denom)
  have t4b : cells k h * cB (outBase k r h (2 * cells k h) + cells k h).size ≤
      cB (c + 1) * ((w + h + 1) ^ 6 * count k r h) := by
    refine liftc (j := 2) (by norm_num) hH1 ?_
    calc cells k h * cB (outBase k r h (2 * cells k h) + cells k h).size
        ≤ count k r h * (cB (c + 1) * (w + h + 1) ^ 2) :=
          Nat.mul_le_mul hcl (cB_size hH1 cap_first)
      _ = cB (c + 1) * (w + h + 1) ^ 2 * count k r h := by ring
  have t5 := liftc (j := 4) (by norm_num) hH1
    (site_term (SignedDivision.width (divideBits q C w s h)) (2 * cells k h)
      (PhysicalEmission.sites k r h) (count k r h) A σ c h w hWd (by omega) hS hc1 cap_cnt)
  have main := ProductSetup.compiler_cost q hc hk hr h w s
  dsimp only at main
  refine main.trans ?_
  refine (Nat.add_le_add t1 (Nat.add_le_add t2 (Nat.add_le_add (Nat.add_le_add t3
    (Nat.add_le_add t4 t4b)) t5))).trans (le_of_eq ?_)
  ring

end LinearQuerySynthesis.RandomSubcubic.EmissionBound

namespace LinearQuerySynthesis.RandomSubcubic.WiredExponent
open Exponent Bilinear BilinearEmit GateExponent ComplexWireChain

/-- **Eq. (J.2): installed-circuit gate count and `Exec.Cnt` kernel emission bound.** Proves
`WiredExponent.kernel` (`k.cost ≤ B d^{9/4+γ} (w+h+1)³` for the installed circuit of length
`k.p + k.gs.length + 1`) together with the `Exec.Cnt` arithmetic-count cost bound
`≤ B d^{9/4+γ} (w+h+1)^e` (`e` existential; the proof takes `e = 7`) for `ProductSetup.compiler`,
which emits the standalone kernel gate list `k.gs` (in `Gen/Compile.lean`, `inTabC` list appends
`t ++ [ws]` and table lookups/updates sit outside `.cost`; machine-checked indexed RAM emission of
a level kernel is proved separately by `KernelTwin.kernel_twin_proved` lowered via
`GateTwin.twin_machine` in `SubcubicWriter/W5j/G0Lib.lean` at cost `W xs * Kc Z` under fit, memory,
and initial-state premises). One fixed formula and one pair of constants serve all sizes `d`,
heights `h` with `k^h ≤ d k`, and bit widths `w`. -/
theorem kernel_emitted (rankInput : RationalNineQuarters) (γ : ℝ) (hg : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (C s e : ℕ) (B : ℝ), 0<B ∧
      ∀ (d h w : ℕ), 1≤d → f.k^h≤d*f.k →
        let k := impl (9/4+γ) f C s h w
        Certified k ∧ (k.cost:ℝ)≤ B*(d:ℝ)^(9/4+γ)*((w:ℝ)+h+1)^3 ∧
        ((ProductSetup.compiler k.q k.hk k.hr C h w s).cost : ℝ) ≤ B*(d:ℝ)^(9/4+γ)*((w:ℝ)+h+1)^e ∧
        (ProductSetup.compiler k.q k.hk k.hr C h w s).val = k.gs := by
  obtain ⟨f, C, s, B, hB, hker⟩ := kernel rankInput γ hg
  have hk0 : 0 < f.k := by have := f.side; omega
  have hr0 : 0 < f.r := (Nat.mul_pos hk0 hk0).trans_le f.dense
  obtain ⟨m, hc, -, -⟩ := (hker 1 0 0 le_rfl (by rw [pow_zero, one_mul]; exact hk0)).1.coeffs
  obtain ⟨K, hK⟩ := EmissionBound.compiler_cost_closed (Rational.clear f.formula) hc hk0 hr0
    f.dense s
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = K * (2 * f.r + 2) * (f.k : ℝ) ^ (9/4+γ) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  refine ⟨f, C, s, 7, B + b, by linarith, fun d h w hd pad => ?_⟩
  obtain ⟨hcert, hcost⟩ := hker d h w hd pad
  intro k
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (d:ℝ) ^ (9/4+γ) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (w:ℝ) + h + 1 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  rw [← hD, ← hH]
  rw [← hD, ← hH] at hcost
  refine ⟨hcert, hcost.trans ?_, ?_, rfl⟩
  · have : 0 ≤ b * D * H ^ 3 := by positivity
    nlinarith
  have hcnt : (count f.k f.r h : ℝ) ≤ (2 * f.r + 2) * H * ((f.k:ℝ) ^ (9/4+γ) * D) := by
    have h1 : (count f.k f.r h : ℝ) ≤ (1 + (2 * (f.r:ℝ) + 1) * h) * (f.r:ℝ) ^ h := by
      exact_mod_cast EmissionBound.count_le f.k f.r h hk0 f.dense
    have hp : ((f.k:ℝ) ^ h) ≤ (d:ℝ) * f.k := by exact_mod_cast pad
    have h2 : (f.r:ℝ) ^ h ≤ (f.k:ℝ) ^ (9/4+γ) * D := by
      calc (f.r:ℝ) ^ h ≤ ((f.k:ℝ) ^ h) ^ (9/4+γ) := rank_power h f.rank
        _ ≤ ((d:ℝ) * f.k) ^ (9/4+γ) := Real.rpow_le_rpow (by positivity) hp (by positivity)
        _ = (f.k:ℝ) ^ (9/4+γ) * D := by
          rw [hD, Real.mul_rpow (by positivity) (by positivity)]; ring
    have h3 : (1 + (2 * (f.r:ℝ) + 1) * h) ≤ (2 * f.r + 2) * H := by
      rw [hH]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) f.r) (Nat.cast_nonneg (α := ℝ) w),
        Nat.cast_nonneg (α := ℝ) f.r, Nat.cast_nonneg (α := ℝ) w, Nat.cast_nonneg (α := ℝ) h]
    calc (count f.k f.r h : ℝ) ≤ (1 + (2 * (f.r:ℝ) + 1) * h) * (f.r:ℝ) ^ h := h1
      _ ≤ ((2 * f.r + 2) * H) * ((f.k:ℝ) ^ (9/4+γ) * D) :=
        mul_le_mul h3 h2 (by positivity) (by positivity)
  have hN : ((ProductSetup.compiler k.q k.hk k.hr C h w s).cost : ℝ) ≤
      K * H ^ 6 * (count f.k f.r h : ℝ) := by
    rw [hH]
    exact_mod_cast hK h w
  calc ((ProductSetup.compiler k.q k.hk k.hr C h w s).cost : ℝ)
      ≤ K * H ^ 6 * (count f.k f.r h : ℝ) := hN
    _ ≤ K * H ^ 6 * ((2 * f.r + 2) * H * ((f.k:ℝ) ^ (9/4+γ) * D)) := by gcongr
    _ = b * D * H ^ 7 := by rw [hb]; ring
    _ ≤ (B + b) * D * H ^ 7 := by
      have : 0 ≤ B * D * H ^ 7 := by positivity
      nlinarith

/-- The statement of `WiredExponent.kernel` follows from `kernel_emitted`. -/
theorem kernel_of_emitted (rankInput : RationalNineQuarters) (γ : ℝ) (hg : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (C s : ℕ) (B : ℝ), 0<B ∧
      ∀ (d h w : ℕ), 1≤d → f.k^h≤d*f.k →
        let k := impl (9/4+γ) f C s h w
        Certified k ∧ (k.cost:ℝ)≤ B*(d:ℝ)^(9/4+γ)*((w:ℝ)+h+1)^3 := by
  obtain ⟨f, C, s, e, B, hB, H⟩ := kernel_emitted rankInput γ hg
  exact ⟨f, C, s, B, hB, fun d h w hd pad => ⟨(H d h w hd pad).1, (H d h w hd pad).2.1⟩⟩

end LinearQuerySynthesis.RandomSubcubic.WiredExponent
