import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Prog
set_option autoImplicit false

/-! # The environments of the derivation and the bounds of every computed number -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5bc

namespace Inp

variable (I : Inp)

def e12 : List ℤ := I.V ++ [((2 ^ I.K : ℕ) : ℤ), 0]
def e14 : List ℤ := I.e12 ++ [((2 ^ I.K₁ : ℕ) : ℤ), 0]
def e16 : List ℤ := I.e14 ++ [((2 ^ I.K₂ : ℕ) : ℤ), 0]
def e18 : List ℤ := I.e16 ++ [((2 ^ I.Bb : ℕ) : ℤ), 0]

/-- Levels 20-54. -/
def E1n : List ℕ :=
  [2 ^ I.K₂ * 2 ^ I.K₁, 2 ^ I.K₁ * (2 ^ I.K₂ * 2 ^ I.K₁), I.cS, I.cWB, I.cWc, I.L + 1, I.cMA, I.cWB * I.cWc,
    I.low, I.k + I.s, I.X, I.X + 1, I.Q * (I.X + 1), I.Q * (I.X + 1) + I.X, I.Q * (I.X + 1) + I.X + I.L,
    I.Q * (I.X + 1) + I.X + I.L + I.s, I.Q + 1, (I.Q + 1) * (I.Q + 1), 2 ^ I.Bb * ((I.Q + 1) * (I.Q + 1)),
    I.low + 2 ^ I.K, I.low + 2 ^ I.K + (I.Q * (I.X + 1) + I.X + I.L + I.s), I.bigQ, I.Bb + I.D,
    I.Bb + I.D + I.D, I.E, I.L + 2, (I.L + 2) * 2 ^ I.K, 2 * I.L, 2 * I.L + 2, (2 * I.L + 2) * I.P,
    (2 * I.L + 2) * I.P * I.P, I.xA, 3 * I.K, I.EA, I.P - 1]

def e55 : List ℤ := I.e18 ++ encL I.E1n
def e57 : List ℤ := I.e55 ++ [0, (Nat.size I.bigQ : ℤ)]
def e59 : List ℤ := I.e57 ++ [0, (Nat.size I.xA : ℤ)]
def e61 : List ℤ := I.e59 ++ [0, (Nat.size (I.P - 1) : ℤ)]
def e62 : List ℤ := I.e61 ++ [((I.tD : ℕ) : ℤ)]
def e64 : List ℤ := I.e62 ++ [((2 ^ I.tD : ℕ) : ℤ), 0]

/-- The partial sums of `W`. -/
def w1 : ℕ := 2 + (2 * I.A + I.cl + 4)
def w2 : ℕ := I.w1 + 25 * (I.A + I.cl)
def w3 : ℕ := I.w2 + (I.Aq + 4)
def w4 : ℕ := I.w3 + (3 * (I.qQ + 14) + 34 + 8)
def w5 : ℕ := I.w4 + I.tD * (11 * I.L + 26)

/-- Levels 64-84. -/
def E3n : List ℕ :=
  [2 * I.A, 2 * I.A + I.cl, 2 * I.A + I.cl + 4, I.A + I.cl, 25 * (I.A + I.cl), I.Aq + 4, I.qQ + 14,
    3 * (I.qQ + 14), 3 * (I.qQ + 14) + 34, 3 * (I.qQ + 14) + 34 + 8, 11 * I.L, 11 * I.L + 26,
    I.tD * (11 * I.L + 26), I.w1, I.w2, I.w3, I.w4, I.w5, I.w5 + I.K₁, I.W, I.ci * I.low]

def e85 : List ℤ := I.e64 ++ encL I.E3n

/-- Levels 85-111 (the prefix block). -/
def E4n : List ℕ :=
  [I.nA, I.X + 1, 2 * (I.X + 1), I.oC, 2 * I.X, I.oD, I.oD + 9,
    2 ^ I.tD + I.cWB, 2 ^ I.tD + I.cWB - 1, I.mg I.cWB, 2 ^ I.tD + I.cWc, 2 ^ I.tD + I.cWc - 1, I.mg I.cWc,
    2 ^ I.tD + I.cMA, 2 ^ I.tD + I.cMA - 1, I.mg I.cMA, 2 ^ I.tD + I.k, 2 ^ I.tD + I.k - 1, I.mg I.k,
    I.K₂ + I.K₁, I.X - 1, 2 + I.s, I.K₁ + I.K₂, 3 + I.s, I.K₁ + I.K₂ + 1, I.o, I.o + I.oD]

def e112 : List ℤ := I.e85 ++ encL I.E4n

/-- The work of the derivation. -/
def Wd : ℕ := 161 + 14 * (I.K + I.K₁ + I.K₂ + I.Bb + I.tD) + 16 * (I.E + I.EA + I.K)

end Inp

theorem natAbs_cast_lt {x B : ℕ} (h : x < 2 ^ B) : ((x : ℕ) : ℤ).natAbs < 2 ^ B := by
  rwa [Int.natAbs_natCast]

theorem le_mul_one {a b : ℕ} (hb : 1 ≤ b) : a ≤ a * b := Nat.le_mul_of_pos_right _ hb
theorem le_one_mul {a b : ℕ} (hb : 1 ≤ b) : a ≤ b * a := Nat.le_mul_of_pos_left _ hb

theorem pow_lt_of {x B : ℕ} (h : 2 ^ x < 2 ^ B) : x < B := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h

namespace Inp

variable {I : Inp}

theorem Ok.Q1 (h : I.Ok) : 1 ≤ I.Q := by rw [h.q]; exact Nat.one_le_two_pow

theorem Ok.low1 (h : I.Ok) : 1 ≤ I.cS ∧ 1 ≤ I.cMA ∧ 1 ≤ I.low := by
  have q := h.Q1
  have a : 1 ≤ I.cS := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.two_pow_pos _))) q
  have b : 1 ≤ I.cMA := Nat.mul_pos (Nat.succ_pos _) h.k1
  exact ⟨a, b, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a (by norm_num)) (Nat.mul_pos (by norm_num) a)) b⟩

/-- **The factors of `card (i+1)`** are at most `2^D`. -/
theorem Ok.dom (h : I.Ok) : I.X ≤ 2 ^ I.D ∧ I.low ≤ 2 ^ I.D ∧ 2 ^ I.K ≤ 2 ^ I.D ∧
    ∀ u ≤ I.L, I.ci * I.low * (2 ^ I.K) ^ u ≤ 2 ^ I.D := by
  obtain ⟨-, -, l1⟩ := h.low1
  have c := h.card
  have p1 : 1 ≤ (2 ^ I.K) ^ I.L := Nat.one_le_pow _ _ (Nat.two_pow_pos _)
  have k1 : 1 ≤ 2 ^ I.K := Nat.one_le_two_pow
  have pp : 1 ≤ I.low * 2 ^ I.K * (2 ^ I.K) ^ I.L := Nat.mul_pos (Nat.mul_pos l1 k1) p1
  have x1 : 1 ≤ I.k + I.s + I.L := by have := h.k1; omega
  have e : I.X = I.k + I.s + I.L := rfl
  have hp : I.low * 2 ^ I.K * (2 ^ I.K) ^ I.L ≤ 2 ^ I.D :=
    le_trans (le_trans (le_mul_one h.c1) (Nat.mul_le_mul_right _ (le_one_mul x1))) c
  refine ⟨?_, le_trans (le_trans (le_mul_one k1) (le_mul_one p1)) hp,
    le_trans (le_trans (le_one_mul l1) (le_mul_one p1)) hp, fun u hu => ?_⟩
  · rw [e]; exact le_trans (le_trans (le_mul_one pp) (le_mul_one h.c1)) c
  · calc I.ci * I.low * (2 ^ I.K) ^ u ≤ I.ci * I.low * (2 ^ I.K) ^ I.L :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.two_pow_pos _) hu)
      _ ≤ (I.k + I.s + I.L) * (I.low * 2 ^ I.K * (2 ^ I.K) ^ I.L) * I.ci := by
          calc I.ci * I.low * (2 ^ I.K) ^ I.L = 1 * (I.low * 1 * (2 ^ I.K) ^ I.L) * I.ci := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul x1 (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left _ k1)))
      _ ≤ 2 ^ I.D := c

theorem Ok.bigQ_lt (h : I.Ok) : I.bigQ < 2 ^ I.E := by
  obtain ⟨hX, hl, hM, -⟩ := h.dom
  obtain ⟨c1, -, -⟩ := h.low1
  have hQ : 2 ^ I.qQ ≤ 2 ^ I.D := by
    have a : I.Q ≤ I.cS := le_one_mul (Nat.mul_pos (Nat.two_pow_pos _)
      (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
    have b : I.cS ≤ I.low := by
      show I.cS ≤ I.cS * 2 * (2 * I.cS) * I.cMA
      exact le_trans (le_mul_one (by norm_num)) (le_trans (le_mul_one (by omega)) (le_mul_one (h.low1).2.1))
    rw [← h.q]; omega
  have eE : 2 ^ I.E = 2 ^ I.Bb * (2 ^ I.D * 2 ^ I.D) * 16 := by
    rw [Inp.E, pow_add, pow_add, pow_add]; ring
  have eX : I.X = I.k + I.s + I.L := rfl
  rw [eE]
  unfold Inp.bigQ
  generalize 2 ^ I.qQ = q at hQ
  generalize 2 ^ I.D = R at hX hl hM hQ
  generalize hG : 2 ^ I.Bb = G
  have G1 : 1 ≤ G := by rw [← hG]; exact Nat.one_le_two_pow
  have R1 : 1 ≤ R := le_trans (h.low1).2.2 hl
  have a1 : q * (I.X + 1) ≤ R * (R + 1) := Nat.mul_le_mul hQ (by omega)
  have a2 : (q + 1) * (q + 1) ≤ (R + 1) * (R + 1) := Nat.mul_le_mul (by omega) (by omega)
  have a3 : G * ((q + 1) * (q + 1)) ≤ G * ((R + 1) * (R + 1)) := Nat.mul_le_mul_left _ a2
  have c1 : (R + 1) * (R + 1) ≤ 4 * (R * R) := by nlinarith
  have c2 : R ≤ R * R := Nat.le_mul_of_pos_left R R1
  have c3 : R * R ≤ G * (R * R) := le_one_mul G1
  have c4 : G * ((R + 1) * (R + 1)) ≤ G * (4 * (R * R)) := Nat.mul_le_mul_left _ c1
  have c5 : R * (R + 1) = R * R + R := by ring
  have c6 : G * (4 * (R * R)) = 4 * (G * (R * R)) := by ring
  have c7 : G * (R * R) * 16 = 16 * (G * (R * R)) := by ring
  rw [c7]
  omega

theorem Ok.xA_lt (h : I.Ok) : I.xA < 2 ^ I.EA := by
  have eE : 2 ^ I.EA = 2 ^ I.K * (2 ^ I.K * 2 ^ I.K) * 8 := by
    rw [Inp.EA, show 3 * I.K + 3 = I.K + I.K + I.K + 3 by ring, pow_add, pow_add, pow_add]; ring
  rw [eE]
  have hL := h.LK
  have hP := h.pK
  have p2 := h.p2
  show (I.L + 2) * 2 ^ I.K + (2 * I.L + 2) * I.P * I.P < 2 ^ I.K * (2 ^ I.K * 2 ^ I.K) * 8
  generalize 2 ^ I.K = m at hL hP
  have b1 : (I.L + 2) * m ≤ (m + 1) * m := Nat.mul_le_mul_right _ (by omega)
  have b2 : (2 * I.L + 2) * I.P * I.P ≤ (2 * m) * m * m :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hP) hP
  nlinarith

theorem Ok.P1_lt (h : I.Ok) : I.P - 1 < 2 ^ I.K := by have := h.pK; have := h.p2; omega

theorem Ok.Aq_le (h : I.Ok) : 1 ≤ I.Aq ∧ I.Aq ≤ I.E := by
  refine ⟨Nat.size_pos.2 ?_, Nat.size_le.2 h.bigQ_lt⟩
  have := (h.low1).2.2
  show 0 < I.low + _ + _ + _
  exact lt_of_lt_of_le this (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
    (Nat.le_add_right _ _)))

theorem two_pow_le_two_pow {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h

/-- The pieces of `Big`. -/
theorem Ok.big (h : I.Ok) : I.bigQ < 2 ^ I.tD ∧ 2 ^ I.tD ≤ I.Big ∧ I.xA < I.Big ∧ 2 ^ I.D * 16 + 64 ≤ I.Big ∧
    I.W ≤ I.Big ∧ 2 ^ I.Bb ≤ I.Big ∧ I.E ≤ I.Big ∧ I.EA ≤ I.Big ∧ I.tD ≤ I.Big := by
  have a1 : I.bigQ < 2 ^ I.tD :=
    lt_of_lt_of_le (Nat.lt_size_self _) (two_pow_le_two_pow (by unfold Inp.tD Inp.Aq; omega))
  have a2 := h.xA_lt
  have b1 : I.Bb < 2 ^ I.Bb := Nat.lt_two_pow_self
  have b2 : I.D < 2 ^ I.D := Nat.lt_two_pow_self
  have b3 : I.EA < 2 ^ I.EA := Nat.lt_two_pow_self
  have b4 : I.tD < 2 ^ I.tD := Nat.lt_two_pow_self
  unfold Inp.Big
  refine ⟨a1, by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
  unfold Inp.E; omega

end Inp

end W5bc

end LP

end IBC

end LinearQuerySynthesis
