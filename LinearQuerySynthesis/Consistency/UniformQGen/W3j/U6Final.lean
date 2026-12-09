import LinearQuerySynthesis.Consistency.UniformQGen.W3d.TopPf
import LinearQuerySynthesis.Consistency.UniformQGen.W3j.U6Cost
import LinearQuerySynthesis.Consistency.UniformQGen.W3j.U5Inst

/-! Supporting definitions and lemmas (`arith_pos`, `genA2G_cost_explicit`, `genA2G_cost_poly`, `genA2`, `genA2_val`, `genA2_code_lt`, ...). -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ Gen

section Explicit

variable (G : A2Gen) (cm : CostIface)

theorem arith_pos (b : ℕ) : 1 ≤ cm.arith b := by
  have h := cm.cB_le b
  have h1 : 1 ≤ (2 * b + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  unfold Gen.cB at h
  omega

/-- **The cost of the generator, explicitly** (for every family `G` and every cost interface),
under the clauses of Theorem A.2. -/
theorem genA2G_cost_explicit (n p : ℕ) (hc : ClausesE n p) :
    (genA2G G cm n p).cost ≤
      2 ^ 120 * ((G.c₀ + 1) * (G.aC + 1) * (n + p + 1) ^ (7 + G.aK) *
        (cm.emit (wQ n p) + cm.arith (wQ n p))) := by
  have h0 := genA2G_cost_le G cm n p hc
  unfold stB at h0
  obtain ⟨hJ, hL, hr, -, -⟩ := params_le n p
  obtain ⟨hq, hq3, hos, hos3⟩ := sizes_le_of hc
  change Fintype.card (CTop n p) ≤ _ at hq
  change Fintype.card (XTop n p) ≤ _ at hq3
  have hE := LinearQuerySynthesis.Refined.estar_le (Prm.L n p)
  have hf : fieldDeg n ≤ n + p + 1 := by unfold fieldDeg; omega
  have hd := LinearQuerySynthesis.Elem.d₀_le n
  have hds : (Prm.d₀ n).size ≤ 9 := Nat.size_le.2 (by omega)
  have hA := arith_pos cm (wQ n p)
  have hbm : wQ n p = 128 * (n + p + 1) := rfl
  -- the scale `W = (c₀ + 1)(emit + arith)`
  obtain ⟨W, hW⟩ : ∃ W, W = (G.c₀ + 1) * (cm.emit (wQ n p) + cm.arith (wQ n p)) := ⟨_, rfl⟩
  have eW : W = cm.emit (wQ n p) + cm.arith (wQ n p) +
      G.c₀ * (cm.emit (wQ n p) + cm.arith (wQ n p)) := by rw [hW]; ring
  have hU : unitC cm (wQ n p) G.c₀ ≤ W := by
    unfold unitC
    have := Nat.mul_le_mul_left G.c₀ (Nat.le_add_left (cm.arith (wQ n p)) (cm.emit (wQ n p)))
    omega
  have hU1 : unitC cm (wQ n p) 1 ≤ W := by unfold unitC; omega
  have hAW : cm.arith (wQ n p) ≤ W := by omega
  have hW1 : 1 ≤ W := by omega
  have hUg : cm.emit (wQ n p) + c0Grid * cm.arith (wQ n p) ≤ 16 * W := by unfold c0Grid; omega
  have hUp : cm.emit (wQ n p) + c0Pref * cm.arith (wQ n p) ≤ 16 * W := by unfold c0Pref; omega
  -- the scale `m = n + p + 1`
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  rw [hm] at hJ hL hr hq hq3 hos hos3 hf hbm h0 ⊢
  have hm1 : 1 ≤ m := by omega
  have p12 : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
  have p23 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm1 (by norm_num)
  have p35 : m ^ 3 ≤ m ^ 5 := Nat.pow_le_pow_right hm1 (by norm_num)
  have p56 : m ^ 5 ≤ m ^ 6 := Nat.pow_le_pow_right hm1 (by norm_num)
  have p67 : m ^ 6 ≤ m ^ 7 := Nat.pow_le_pow_right hm1 (by norm_num)
  have p01 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (by omega)
  have e44 : (2 : ℕ) ^ 44 = 17592186044416 := by norm_num
  have e46 : (2 : ℕ) ^ 46 = 70368744177664 := by norm_num
  have e62 : (2 : ℕ) ^ 62 = 4611686018427387904 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  rw [e44] at hq
  rw [e46] at hq3
  rw [e62] at hos
  rw [e64] at hos3
  -- the widths and lengths
  have hV : Vt n p ≤ 35184372088832 * m ^ 3 := by unfold Vt; omega
  have hLo : Lo n p ≤ 4611686018427387904 * m ^ 3 := hos
  have hVLo : Vt n p * Lo n p ≤ 162259276829213363391578010288128 * m ^ 6 :=
    (Nat.mul_le_mul hV hLo).trans_eq (by ring)
  have hVLU : Vt n p * Lo n p * unitC cm (wQ n p) G.c₀ ≤
      162259276829213363391578010288128 * (m ^ 6 * W) :=
    (Nat.mul_le_mul hVLo hU).trans_eq (by ring)
  have hVLU1 : Vt n p * Lo n p * unitC cm (wQ n p) 1 ≤
      162259276829213363391578010288128 * (m ^ 6 * W) :=
    (Nat.mul_le_mul hVLo hU1).trans_eq (by ring)
  have hV3 : Fintype.card (XTop n p) + 3 ≤ 140737488355328 * m ^ 3 := by omega
  have hT9 : (Fintype.card (XTop n p) + 3) * (amp3OpsP (dWE n p) (eRE n p) (osE n p)).length *
      unitC cm (wQ n p) G.c₀ ≤ 2596148429267413814265248164610048 * (m ^ 6 * W) :=
    (Nat.mul_le_mul (Nat.mul_le_mul hV3 hos3) hU).trans_eq (by ring)
  -- the cores
  have hfL : fieldDeg n * Prm.L n p ≤ 18 * m ^ 2 :=
    (Nat.mul_le_mul hf hL).trans_eq (by ring)
  have hX : Xg n p ≤ 74 * m ^ 2 := by
    unfold Xg
    have : fieldDeg n * (3 * Prm.L n p) = 3 * (fieldDeg n * Prm.L n p) := by ring
    omega
  have hE2 : estar (Prm.L n p) ^ 2 ≤ 361 * m ^ 2 :=
    (Nat.pow_le_pow_left (show estar (Prm.L n p) ≤ 19 * m by omega) 2).trans_eq (by ring)
  have hQ : Qg n p ≤ 350565 * m ^ 2 := by
    unfold Qg
    have a1 : 6 * fieldDeg n * Prm.L n p = 6 * (fieldDeg n * Prm.L n p) := by ring
    have a2 : 2 * fieldDeg n * Prm.L n p = 2 * (fieldDeg n * Prm.L n p) := by ring
    rw [a1, a2]
    omega
  have hXA : Xg n p * cm.arith (wQ n p) ≤ 74 * (m ^ 2 * W) :=
    (Nat.mul_le_mul hX hAW).trans_eq (by ring)
  have hQU : Qg n p * (cm.emit (wQ n p) + c0Grid * cm.arith (wQ n p)) ≤ 5609040 * (m ^ 2 * W) :=
    (Nat.mul_le_mul hQ hUg).trans_eq (by ring)
  -- the polynomial charges
  have hPU : G.aC * m ^ G.aK * unitC cm (wQ n p) G.c₀ ≤ G.aC * m ^ G.aK * W :=
    Nat.mul_le_mul_left _ hU
  have hPm : G.aC * m ^ G.aK * W ≤ G.aC * m ^ (G.aK + 1) * W :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm1 (by omega)))
  -- one level
  have m2W : m ^ 2 * W ≤ m ^ 6 * W := Nat.mul_le_mul_right _ (p23.trans (p35.trans p56))
  have m0W : W ≤ m ^ 6 * W := by
    have := Nat.mul_le_mul_right W (p01.trans (p23.trans (p35.trans p56)))
    omega
  have hstB : cm.arith (wQ n p) + (3 * (Xg n p * cm.arith (wQ n p)) +
      4 * (Qg n p * (cm.emit (wQ n p) + c0Grid * cm.arith (wQ n p))) +
      6 * (Vt n p * Lo n p * unitC cm (wQ n p) G.c₀) +
      6 * (G.aC * m ^ G.aK * unitC cm (wQ n p) G.c₀) +
      2 * (Vt n p * Lo n p * unitC cm (wQ n p) 1)) ≤
      2596148429267413814265248164610048 * (m ^ 6 * W) + 6 * (G.aC * m ^ G.aK * W) := by
    omega
  have hT4 : (Prm.J n + 1) * (cm.arith (wQ n p) + (3 * (Xg n p * cm.arith (wQ n p)) +
      4 * (Qg n p * (cm.emit (wQ n p) + c0Grid * cm.arith (wQ n p))) +
      6 * (Vt n p * Lo n p * unitC cm (wQ n p) G.c₀) +
      6 * (G.aC * m ^ G.aK * unitC cm (wQ n p) G.c₀) +
      2 * (Vt n p * Lo n p * unitC cm (wQ n p) 1))) ≤
      467306717268134486567744669629808640 * (m ^ 7 * W) + 1080 * (G.aC * m ^ (G.aK + 1) * W) :=
    (Nat.mul_le_mul hJ hstB).trans_eq (by ring)
  -- the numbers, the exponents, the coefficients
  have hT2 : Prm.L n p * ((3 * wQ n p + 6) * cm.arith (wQ n p)) ≤ 7020 * (m ^ 2 * W) :=
    (Nat.mul_le_mul hL (Nat.mul_le_mul (show 3 * wQ n p + 6 ≤ 390 * m by omega) hAW)).trans_eq
      (by ring)
  have hT3 : 2 ^ 42 * (rCh n p + 1) ^ 3 +
      (Prm.d₀ n - 1) * (2 ^ 18 * (rCh n p + (Prm.d₀ n).size + 1) ^ 3) ≤
      18446744073709551616 * (m ^ 3 * W) := by
    have a1 : 2 ^ 42 * (rCh n p + 1) ^ 3 ≤ 9223372036854775808 * m ^ 3 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show rCh n p + 1 ≤ 128 * m by omega) 3)).trans_eq
        (by ring)
    have a2 : (Prm.d₀ n - 1) * (2 ^ 18 * (rCh n p + (Prm.d₀ n).size + 1) ^ 3) ≤
        172560578772992 * m ^ 3 :=
      (Nat.mul_le_mul (show Prm.d₀ n - 1 ≤ 256 by omega) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (show rCh n p + (Prm.d₀ n).size + 1 ≤ 137 * m by omega) 3))).trans_eq
        (by ring)
    have a3 : m ^ 3 ≤ m ^ 3 * W := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hT5 : estar (Prm.L n p) * (2 ^ 27 * (rCh n p + estar (Prm.L n p) + 1) ^ 4) ≤
      2305843009213693952 * (m ^ 5 * W) := by
    have a1 : estar (Prm.L n p) * (2 ^ 27 * (rCh n p + estar (Prm.L n p) + 1) ^ 4) ≤
        19 * m * (2 ^ 27 * (147 * m) ^ 4) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (show rCh n p + estar (Prm.L n p) + 1 ≤ 147 * m by omega) 4))
    have a2 : 19 * m * (2 ^ 27 * (147 * m) ^ 4) = 1190783540099284992 * m ^ 5 := by ring
    have a3 : m ^ 5 ≤ m ^ 5 * W := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hT6 : estar (Prm.L n p) * (2742 * rCh n p + 4587) *
      (cm.emit (wQ n p) + c0Pref * cm.arith (wQ n p)) ≤ 107257584 * (m ^ 2 * W) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (show estar (Prm.L n p) ≤ 19 * m by omega)
      (show 2742 * rCh n p + 4587 ≤ 352821 * m by omega)) hUp).trans_eq (by ring)
  have hT7 : 3 * Lo n p * unitC cm (wQ n p) 1 ≤ 13835058055282163712 * (m ^ 3 * W) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hLo) hU1).trans_eq (by ring)
  -- to `m^7 W` and `aC m^(aK + 1) W`
  have q2 : m ^ 2 * W ≤ m ^ 7 * W := Nat.mul_le_mul_right _ (p23.trans (p35.trans (p56.trans p67)))
  have q3 : m ^ 3 * W ≤ m ^ 7 * W := Nat.mul_le_mul_right _ (p35.trans (p56.trans p67))
  have q5 : m ^ 5 * W ≤ m ^ 7 * W := Nat.mul_le_mul_right _ (p56.trans p67)
  have q6 : m ^ 6 * W ≤ m ^ 7 * W := Nat.mul_le_mul_right _ p67
  have hsum : (genA2G G cm n p).cost ≤
      664613997892457936451903530140172288 * (m ^ 7 * W) + 1083 * (G.aC * m ^ (G.aK + 1) * W) := by
    omega
  -- to the statement
  have f1 : m ^ 7 * W ≤ (G.aC + 1) * m ^ (7 + G.aK) * W := by
    have : m ^ 7 ≤ (G.aC + 1) * m ^ (7 + G.aK) :=
      (Nat.pow_le_pow_right hm1 (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact Nat.mul_le_mul_right _ this
  have f2 : G.aC * m ^ (G.aK + 1) * W ≤ (G.aC + 1) * m ^ (7 + G.aK) * W :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hm1 (by omega)))
  have f3 : 2 ^ 120 * ((G.c₀ + 1) * (G.aC + 1) * m ^ (7 + G.aK) *
      (cm.emit (wQ n p) + cm.arith (wQ n p))) =
      1329227995784915872903807060280344576 * ((G.aC + 1) * m ^ (7 + G.aK) * W) := by
    rw [hW]; ring
  rw [f3]
  omega

/-- **The cost of the generator is polynomial, explicitly**: for a cost interface with
`arith b + emit b ≤ c (b + 1)^k`, at most `2^120 (c₀ + 1)(aC + 1) c 129^k (n + p + 1)^(7 + aK + k)`. -/
theorem genA2G_cost_poly (c k : ℕ) (hck : ∀ b, cm.arith b + cm.emit b ≤ c * (b + 1) ^ k)
    (n p : ℕ) (hc : ClausesE n p) :
    (genA2G G cm n p).cost ≤
      2 ^ 120 * (G.c₀ + 1) * (G.aC + 1) * c * 129 ^ k * (n + p + 1) ^ (7 + G.aK + k) := by
  have h := genA2G_cost_explicit G cm n p hc
  have h1 : cm.emit (wQ n p) + cm.arith (wQ n p) ≤ c * (129 ^ k * (n + p + 1) ^ k) := by
    have := hck (wQ n p)
    have h2 : (wQ n p + 1) ^ k ≤ (129 * (n + p + 1)) ^ k :=
      Nat.pow_le_pow_left (by unfold wQ; omega) k
    rw [mul_pow] at h2
    calc cm.emit (wQ n p) + cm.arith (wQ n p) = cm.arith (wQ n p) + cm.emit (wQ n p) :=
          Nat.add_comm _ _
      _ ≤ c * (wQ n p + 1) ^ k := this
      _ ≤ c * (129 ^ k * (n + p + 1) ^ k) := Nat.mul_le_mul_left _ h2
  calc (genA2G G cm n p).cost
      ≤ 2 ^ 120 * ((G.c₀ + 1) * (G.aC + 1) * (n + p + 1) ^ (7 + G.aK) *
          (cm.emit (wQ n p) + cm.arith (wQ n p))) := h
    _ ≤ 2 ^ 120 * ((G.c₀ + 1) * (G.aC + 1) * (n + p + 1) ^ (7 + G.aK) *
          (c * (129 ^ k * (n + p + 1) ^ k))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    _ = 2 ^ 120 * (G.c₀ + 1) * (G.aC + 1) * c * 129 ^ k * (n + p + 1) ^ (7 + G.aK + k) := by
        ring

end Explicit

/-! ## Section definitions (`genA2`, `genA2_val`, `genA2_code_lt`, `genA2_cost_explicit`, `genA2_cost`) -/

/-- Auxiliary specification `genA2`. -/
noncomputable def genA2 (cm : CostIface) (n p : ℕ) : Exec.Cnt QOut := genA2G u5 cm n p

/-- **Generator value**: the generator's output has every clause of Theorem A.2. -/
theorem genA2_val (cm : CostIface) (n p : ℕ) : GoodA2 n p (genA2 cm n p).val := by
  rw [genA2, genA2G_val]
  exact goodA2_oE_of n p (osE_clauses_pf n p)

/-- **Generator word width**: every written number fits in `wQ n p` bits. -/
theorem genA2_code_lt (cm : CostIface) (n p : ℕ) :
    ∀ x ∈ (genA2 cm n p).val.code, x < 2 ^ wQ n p :=
  code_lt_of_good n p _ (genA2_val cm n p)

/-- **Generator explicit component-tariff bound** (stronger than `genA2_cost`): bounds the assigned `u5` component tariffs for every cost interface (for the indexed-machine cost proof, see `LinearQuerySynthesis.Refined.RS.GenA2.genA2_machine_final` in `UniformQGen/D3/D3Final.lean:71`). -/
theorem genA2_cost_explicit (cm : CostIface) (n p : ℕ) :
    (genA2 cm n p).cost ≤
      2 ^ 120 * ((u5.c₀ + 1) * (u5.aC + 1) * (n + p + 1) ^ (7 + u5.aK) *
        (cm.emit (wQ n p) + cm.arith (wQ n p))) :=
  genA2G_cost_explicit u5 cm n p (osE_clauses_pf n p)

/-- **Generator polynomial component-tariff bound**: bounds the assigned `u5` component tariffs polynomially in `n + p` for any polynomial cost interface (for the indexed-machine cost proof, see `LinearQuerySynthesis.Refined.RS.GenA2.genA2_machine_final` in `UniformQGen/D3/D3Final.lean:71`). -/
theorem genA2_cost (cm : CostIface) (hcm : cm.Poly) :
    ∃ C k : ℕ, ∀ n p, (genA2 cm n p).cost ≤ C * (n + p + 1) ^ k := by
  obtain ⟨c, k, hck⟩ := hcm
  exact ⟨2 ^ 120 * (u5.c₀ + 1) * (u5.aC + 1) * c * 129 ^ k, 7 + u5.aK + k,
    fun n p => genA2G_cost_poly u5 cm c k hck n p (osE_clauses_pf n p)⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis

