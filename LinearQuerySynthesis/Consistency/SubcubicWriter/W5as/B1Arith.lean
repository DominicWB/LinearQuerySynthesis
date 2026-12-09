import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1Fin

set_option autoImplicit false

/-! # The bounds of the twins (work and fit width against `planWork`, `planFit`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP SLC RecordColumn ColumnWords

/-! ## Bit sizes -/

theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  rcases Nat.eq_zero_or_pos a.size with h | h
  · obtain rfl := Nat.size_eq_zero.1 h; simpa using hb
  rcases Nat.eq_zero_or_pos b.size with h' | h'
  · obtain rfl := Nat.size_eq_zero.1 h'; simpa using ha
  have hx : 2 ≤ 2 ^ a.size := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a.size := Nat.pow_le_pow_right (by norm_num) h
  have hy : 2 ≤ 2 ^ b.size := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b.size := Nat.pow_le_pow_right (by norm_num) h'
  rw [pow_add]; nlinarith

theorem cube_le : ∀ t : ℕ, t ^ 3 ≤ 8 * 2 ^ t
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | 4 => by norm_num
  | t + 5 => by
    have ih := cube_le (t + 4)
    have h : (t + 5) ^ 3 ≤ 2 * (t + 4) ^ 3 := by ring_nf; omega
    calc (t + 5) ^ 3 ≤ 2 * (t + 4) ^ 3 := h
      _ ≤ 2 * (8 * 2 ^ (t + 4)) := Nat.mul_le_mul_left _ ih
      _ = 8 * 2 ^ (t + 5) := by ring

theorem size_cube (x : ℕ) : x.size ^ 3 ≤ 16 * (x + 1) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hs : 0 < x.size := Nat.size_pos.2 hx
  have h1 : 2 ^ (x.size - 1) ≤ x := Nat.lt_size.1 (by omega)
  have h2 := cube_le x.size
  have h3 : 2 ^ x.size = 2 * 2 ^ (x.size - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem cube_add (a b : ℕ) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  have : ((a + b : ℕ) : ℤ) ^ 3 ≤ 4 * ((a : ℤ) ^ 3 + (b : ℤ) ^ 3) := by
    push_cast
    nlinarith [sq_nonneg ((a : ℤ) - b), mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b),
      mul_nonneg (add_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)) (sq_nonneg ((a : ℤ) - b))]
  exact_mod_cast this

theorem sq_add (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have : ((a + b : ℕ) : ℤ) ^ 2 ≤ 2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) := by
    push_cast; nlinarith [sq_nonneg ((a : ℤ) - b)]
  exact_mod_cast this

/-! ## The scales -/

section Scales

variable {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (wa wz : ℕ)

/-- The shape scale `s + k + 1`. -/
def KK (P : RecordColumn.Shape) : ℕ := P.s + P.k + 1
/-- The small scale `planSmall + 1`. -/
def SS : ℕ := planSmall G wa wz + 1
/-- The work unit `K² S⁷`. -/
def MM : ℕ := KK P ^ 2 * SS G wa wz ^ 7
/-- The constant of every sub-twin's work. -/
def AA (N : ℕ) : ℕ := 10 ^ 10 * N ^ 2
/-- The uniform work bound of the sub-twins. -/
def tB (N : ℕ) : ℕ := AA N * MM G wa wz
/-- The constant of the stage. -/
def cB (N : ℕ) : ℕ := 300 * AA N + 500
/-- The uniform fit width. -/
def BtB (N : ℕ) : ℕ := planFit G wa wz (cB N) 7

theorem pw_eq (N : ℕ) : planWork G wa wz (cB N) 7 = cB N * MM G wa wz := by
  unfold planWork MM KK SS; ring

/-- The basic bounds. -/
structure Bnds : Prop where
  S1 : 1 ≤ SS G wa wz
  K1 : 1 ≤ KK P
  sK : P.s < KK P
  kK : P.k < KK P
  nS : G.n < SS G wa wz
  LS : G.L < SS G wa wz
  ES : P.E < SS G wa wz
  bS : P.b < SS G wa wz
  eaS : G.ea < SS G wa wz
  ezS : G.ez < SS G wa wz
  vaS : G.va < SS G wa wz
  vzS : G.vz < SS G wa wz
  QS : G.Q.size < SS G wa wz
  eS : G.e < SS G wa wz
  w1 : G.w + 1 ≤ 300 * SS G wa wz ^ 2
  n1 : P.n + 1 ≤ 2 * KK P ^ 2
  D1 : G.D + 1 ≤ SS G wa wz * KK P
  Ls : G.L.size ≤ G.L
  Ds : G.D.size ≤ G.D
  Dc : G.D.size ^ 3 ≤ 16 * (G.D + 1)
  w'1 : G.w' + 1 ≤ 611 * SS G wa wz ^ 2 + G.D.size
  mB : 17 * mB G + G.L * (G.n + 17 * mB G + 2) ≤ 300 * SS G wa wz ^ 2

theorem bnds : Bnds G wa wz := by
  have hS1 : 1 ≤ SS G wa wz := by unfold SS; omega
  have f : P.E + P.b + G.n + G.L + G.Q.size + G.ea + G.ez + G.va + G.vz + G.prec + G.bB + G.K₁ + G.K₂ + wa + wz
      < SS G wa wz := by unfold SS planSmall; omega
  have he : G.e < SS G wa wz := by rw [e_eq G]; omega
  have hSS : SS G wa wz ≤ SS G wa wz ^ 2 := by nlinarith
  have hmB : mB G ≤ 6 * SS G wa wz := by unfold mB; omega
  have h1 : G.n + 17 * mB G + 2 ≤ 105 * SS G wa wz := by omega
  have h2 : G.L * (G.n + 17 * mB G + 2) ≤ SS G wa wz * (105 * SS G wa wz) := Nat.mul_le_mul (by omega) h1
  have h3 : SS G wa wz * (105 * SS G wa wz) = 105 * SS G wa wz ^ 2 := by ring
  have hw : G.w + 1 ≤ 300 * SS G wa wz ^ 2 := by rw [w_eq G, ← mB_eq G]; omega
  have hLs : G.L.size ≤ G.L := Nat.size_le.2 Nat.lt_two_pow_self
  have hDs : G.D.size ≤ G.D := Nat.size_le.2 Nat.lt_two_pow_self
  refine ⟨hS1, by unfold KK; omega, by unfold KK; omega, by unfold KK; omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, he, hw, ?_, ?_, hLs, hDs, size_cube _, ?_,
    by omega⟩
  · unfold Shape.n Shape.stride Shape.cols KK; nlinarith
  · have : G.D = (G.L + 1) * P.k := rfl
    rw [this]; unfold KK
    have : G.L + 1 ≤ SS G wa wz := by omega
    nlinarith
  · rw [w'_eq G]; omega

theorem km_le {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 7) : KK P ^ a * SS G wa wz ^ b ≤ MM G wa wz := by
  have B := bnds G wa wz
  exact Nat.mul_le_mul (Nat.pow_le_pow_right B.K1 ha) (Nat.pow_le_pow_right B.S1 hb)

/-- A bound `q N² K^a S^b` is below the uniform work bound. -/
theorem to_tB {N X q a b : ℕ} (h : X ≤ q * N ^ 2 * (KK P ^ a * SS G wa wz ^ b)) (hq : q ≤ 10 ^ 10)
    (ha : a ≤ 2) (hb : b ≤ 7) : X ≤ tB G wa wz N := by
  unfold tB AA
  calc X ≤ q * N ^ 2 * (KK P ^ a * SS G wa wz ^ b) := h
    _ ≤ 10 ^ 10 * N ^ 2 * MM G wa wz := by gcongr; exact km_le G wa wz ha hb

theorem tB_le_pw (N : ℕ) : 3 * tB G wa wz N + 500 * MM G wa wz ≤ planWork G wa wz (cB N) 7 := by
  rw [pw_eq]; unfold tB cB; nlinarith [Nat.zero_le (AA N * MM G wa wz)]

/-- A fit width below `planFit`. -/
theorem fitB {N X C : ℕ} (hX : X ≤ G.base + planWork G wa wz (cB N) 7) (hC : C ≤ cB N * SS G wa wz) :
    X.size + C ≤ BtB G wa wz N := by
  unfold BtB planFit
  exact Nat.add_le_add (Nat.size_le_size hX) (by unfold SS at hC; exact hC)

theorem NcS {N C : ℕ} (hC : C ≤ N) : C + SS G wa wz ≤ cB N * SS G wa wz := by
  have B := bnds G wa wz
  have hA : N ≤ AA N := by
    unfold AA
    have : N ≤ N ^ 2 := by nlinarith
    exact this.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hc : N + 1 ≤ cB N := by unfold cB; omega
  calc C + SS G wa wz ≤ N + SS G wa wz := by omega
    _ ≤ (N + 1) * SS G wa wz := by nlinarith [B.S1]
    _ ≤ cB N * SS G wa wz := Nat.mul_le_mul_right _ hc

theorem one_le_Bt (N : ℕ) : 1 ≤ BtB G wa wz N := by
  have B := bnds G wa wz
  have h1 : 1 ≤ cB N := by unfold cB; omega
  have h2 : 1 ≤ cB N * SS G wa wz := Nat.mul_le_mul h1 B.S1
  unfold BtB planFit
  unfold SS at h2
  omega

/-- Small values of the twins (below `G.base + planWork`) fit. -/
theorem val_fit {N x : ℕ} (hx : x ≤ G.base + planWork G wa wz (cB N) 7) :
    ∀ Z, BtB G wa wz N ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z := by
  intro Z hZ
  have h1 : (G.base + planWork G wa wz (cB N) 7).size ≤ Z := by unfold BtB planFit at hZ; omega
  exact natAbs_lt_of_size hx h1

end Scales

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
