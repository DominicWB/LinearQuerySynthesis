import LinearQuerySynthesis.Consistency.ElemJ1WrapF
import LinearQuerySynthesis.Consistency.ElemJ1V5Iface
import LinearQuerySynthesis.Elem.CountE
import LinearQuerySynthesis.RandomSubcubic.RecursiveGrid

/-! # Theorem J.1 in elementary gates: the numeric side of the top-level product -/

/-!
## Numeric bounds for the top-level specification at the public schedule

Facts about the public configuration `final C₀ n p` (its fields, by `rfl`; its dimensions at most
`2^n`), the coefficient of the rotation precision in the top-level error (`err_le`, `Ceta_le`,
`Cb_le`), the parameters `ppOf` of the preparation family and their conditions (`ppOf_ok`,
`ppOf_kh`, `ppOf_le`), and polynomial bounds in one parameter `Z` for every count of
`topSpecRE_of_levels` (`nR_le`, `poolB_le'`, `stGB_le'`, `trmB_le'`, `TPool_le'`) and of
`nAW`, `gAW` (`nAW_poly`, `gAW_poly`). The pool and stage bounds reuse `Elem/CountE.lean`
(`poolB'_poly`, `stG_poly`, `tPoolW_poly`); `recCap'` is the private `recCap` of
`RandomSubcubic/RecursiveGrid.lean`, copied.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
noncomputable section
open Matrix OracleRecords RecursiveSchedule RecordPrecision RecursiveCircuit
attribute [local instance] RecursiveCircuit.nzDim
set_option synthInstance.maxSize 8192

/-! ### The public configuration -/

theorem final_K₁ (C₀ n p : ℕ) : (final C₀ n p).K₁ = 2 * (n + trunc n p) + 2 := rfl
theorem final_K₂ (C₀ n p : ℕ) :
    (final C₀ n p).K₂ = max (5 * bits (precision n p) + 2) (ScheduledBank.wordBits C₀ n) := rfl
theorem final_L (C₀ n p : ℕ) : (final C₀ n p).L = trunc n p := rfl
theorem final_Q (C₀ n p : ℕ) : (final C₀ n p).Q = 2 ^ (2 * bits (precision n p)) := rfl
theorem final_Bbits (C₀ n p : ℕ) : (final C₀ n p).Bbits = bits (precision n p) := rfl
theorem final_J (C₀ n p : ℕ) : (final C₀ n p).J = PublicDepth.levels n := rfl

theorem final_dim_le (C₀ n p i : ℕ) (hi : i ≤ (final C₀ n p).J) : dim (final C₀ n p) i ≤ 2 ^ n := by
  have h := PublicDepth.dim_eq n i hi
  exact h.trans_le (PublicDepth.bounded n _)

/-- The coefficient of the rotation precision in the top-level error. -/
def Ceta (b bB d₀ q J L K : ℕ) : ℕ :=
  (2 * q + 1) * (6 * b + 2 * bB + 2 * (d₀ - 1) + 2) + J * (36 * (L + 1) * K ^ 2 + 12 * (6 * b + 2 * bB))

theorem err_le (pp : Elem.PPar) (d₀ q J L K : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    Elem.tErr (Elem.tUnErr pp d₀ η) q +
        J * (18 * ((L + 1) * Elem.qftErr η K) + 12 * Elem.pErrS pp η + 0) ≤
      η * (Ceta pp.b pp.bB d₀ q J L K : ℝ) +
        (((2 * q + 1 : ℕ) : ℝ) + 12 * J) * (3 / 2 * ((Real.pi + 1 / 8) / 2 ^ pp.b)) := by
  rw [Elem.tErr_eq, Elem.tUnErr, Elem.pErrS, Ceta]
  have hq := Elem.qftErr_le hη K
  have h1 : (J : ℝ) * (18 * (((L : ℝ) + 1) * Elem.qftErr η K)) ≤
      (J : ℝ) * (18 * (((L : ℝ) + 1) * (2 * η * (K : ℝ) ^ 2))) := by
    gcongr
  push_cast
  have key : (2 * (q : ℝ) + 1) * (0 + (0 + (0 + ((6 * η * pp.b + 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ pp.b)) +
      (2 * η * pp.bB + (0 + 0))))) + (((d₀ - 1 : ℕ) : ℝ) * (2 * η) + (2 * η + 0))) +
      (J : ℝ) * (18 * (((L : ℝ) + 1) * Elem.qftErr η K) + 12 * (0 + (0 + (0 + ((6 * η * pp.b +
        3 / 2 * ((Real.pi + 1 / 8) / 2 ^ pp.b)) + (2 * η * pp.bB + (0 + 0)))))) + 0) =
      η * ((2 * (q : ℝ) + 1) * (6 * pp.b + 2 * pp.bB + 2 * ((d₀ - 1 : ℕ) : ℝ) + 2) +
        J * (36 * ((L : ℝ) + 1) * (K : ℝ) ^ 2 + 12 * (6 * pp.b + 2 * pp.bB))) +
      ((2 * (q : ℝ) + 1) + 12 * J) * (3 / 2 * ((Real.pi + 1 / 8) / 2 ^ pp.b)) +
      ((J : ℝ) * (18 * (((L : ℝ) + 1) * Elem.qftErr η K)) -
        (J : ℝ) * (18 * (((L : ℝ) + 1) * (2 * η * (K : ℝ) ^ 2)))) := by
    ring
  rw [key]
  linarith

theorem Ceta_le {b bB d₀ q J L K Z : ℕ} (hZ : 1 ≤ Z) (hb : b ≤ Z) (hbB : bB ≤ Z) (hd : d₀ ≤ Z)
    (hq : q ≤ Z) (hJ : J ≤ Z) (hL : L ≤ Z) (hK : K ≤ Z) : Ceta b bB d₀ q J L K ≤ 256 * Z ^ 4 := by
  have h1 : Ceta b bB d₀ q J L K ≤
      (2 * Z + 1) * (6 * Z + 2 * Z + 2 * Z + 2) + Z * (36 * (Z + 1) * Z ^ 2 + 12 * (6 * Z + 2 * Z)) := by
    unfold Ceta
    have hd' : d₀ - 1 ≤ Z := by omega
    gcongr
  have p1 : Z ≤ Z ^ 4 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have p2 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have p3 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have p0 : 1 ≤ Z ^ 4 := Nat.one_le_pow _ _ hZ
  refine h1.trans ?_
  ring_nf
  omega

/-- The stored-angle part of the error is below `2^{-(t+1)}` at `b = S + t + 8`. -/
theorem Cb_le {q J S t : ℕ} (hq : q ≤ S) (hJ : J ≤ S) :
    (((2 * q + 1 : ℕ) : ℝ) + 12 * J) * (3 / 2 * ((Real.pi + 1 / 8) / 2 ^ (S + t + 8))) ≤
      (1 / 2 : ℝ) ^ (t + 1) := by
  set A : ℝ := 2 ^ S with hA
  set B : ℝ := 2 ^ t with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hX : (((2 * q + 1 : ℕ) : ℝ) + 12 * J) ≤ 15 * A := by
    have h1 : 2 * q + 1 + 12 * J ≤ 15 * 2 ^ S := by
      have := Nat.lt_two_pow_self (n := S)
      omega
    have h2 : (((2 * q + 1 + 12 * J : ℕ) : ℝ)) ≤ ((15 * 2 ^ S : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    linarith
  have hX0 : 0 ≤ (((2 * q + 1 : ℕ) : ℝ) + 12 * J) := by positivity
  have hπ : Real.pi + 1 / 8 ≤ 5 := by have := Real.pi_lt_four; linarith
  have hπ0 : 0 ≤ Real.pi + 1 / 8 := by have := Real.pi_pos; linarith
  have h2 : (2 : ℝ) ^ (S + t + 8) = A * B * 256 := by
    rw [hA, hB, pow_add, pow_add]; norm_num
  have h3 : (1 / 2 : ℝ) ^ (t + 1) = 128 * A / (A * B * 256) := by
    have h : (1 / 2 : ℝ) ^ t * 2 ^ t = 1 := by rw [← mul_pow]; norm_num
    rw [eq_div_iff (by positivity), hB, pow_succ]
    linear_combination (128 * A) * h
  rw [h2, h3]
  have e : (((2 * q + 1 : ℕ) : ℝ) + 12 * J) * (3 / 2 * ((Real.pi + 1 / 8) / (A * B * 256))) =
      ((((2 * q + 1 : ℕ) : ℝ) + 12 * J) * (3 / 2 * (Real.pi + 1 / 8))) / (A * B * 256) := by
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h4 : (((2 * q + 1 : ℕ) : ℝ) + 12 * J) * (3 / 2 * (Real.pi + 1 / 8)) ≤ 15 * A * (3 / 2 * 5) := by
    apply mul_le_mul hX (by linarith) (by positivity) (by positivity)
  linarith

/-- The terminal gates at the public rounds `65538`, with `d - 1 ≤ Z`. -/
theorem trmBW_poly_pub {Z : ℕ} (hZ : 1 ≤ Z) (Lw : ℕ) :
    Elem.trmBW (Elem.ppZ Z) Z Lw 65538 (7 * Z + 3) (8 * Z + 5) (Z + 2) Z ≤
      1000000000000000000 * Z ^ 5 * (Lw + 1) := by
  simp only [Elem.trmBW, Elem.ctGW, Elem.prepG, Elem.pUB, Elem.pAB, Elem.mixB, Elem.shB, Elem.bsB,
    Elem.portB, Elem.ptG, Elem.pSubG, Elem.pXG, Elem.pDG, Elem.pNG, Elem.pPhG, Elem.pMixG,
    Elem.pMixN, Elem.pMixWd, Elem.shG, Elem.bsG, Elem.pSubWd, Elem.pXWd, Elem.pDWd, Elem.pNWd,
    Elem.pPhWd]
  have p1 : Z ≤ Z ^ 5 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
  have p2 : Z ^ 2 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
  have p3 : Z ^ 3 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
  have p4 : Z ^ 4 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by norm_num)
  have p0 : 1 ≤ Z ^ 5 := Nat.one_le_pow _ _ hZ
  have q1 : Z * Lw ≤ Z ^ 5 * Lw := Nat.mul_le_mul_right _ p1
  have q2 : Z ^ 2 * Lw ≤ Z ^ 5 * Lw := Nat.mul_le_mul_right _ p2
  have q3 : Z ^ 3 * Lw ≤ Z ^ 5 * Lw := Nat.mul_le_mul_right _ p3
  have q4 : Z ^ 4 * Lw ≤ Z ^ 5 * Lw := Nat.mul_le_mul_right _ p4
  have q0 : Lw ≤ Z ^ 5 * Lw := Nat.le_mul_of_pos_left _ (by omega)
  ring_nf
  ring_nf at q1 q2 q3 q4 q0
  omega


/-- The size bounds every field it sums. -/
theorem le_size (C : Config) (cut : ℕ) (g : ℕ → ℕ) :
    C.J ≤ size C cut g ∧ C.d₀ ≤ size C cut g ∧ C.L ≤ size C cut g ∧ C.K ≤ size C cut g ∧
      C.K₁ ≤ size C cut g ∧ C.K₂ ≤ size C cut g ∧ C.Bbits ≤ size C cut g ∧
      Nat.clog 2 C.Q ≤ size C cut g ∧ FixedTerminal.rounds cut ≤ size C cut g ∧
      ∀ i < C.J, g i ≤ size C cut g := by
  have hs : ∀ i < C.J, g i ≤ ∑ j ∈ Finset.range C.J, g j := fun i hi =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (g j)) (Finset.mem_range.2 hi)
  unfold size
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun i hi => ?_⟩
  have := hs i hi
  omega

theorem final_wires_le (C₀ n p i : ℕ) (hi : i < (final C₀ n p).J) :
    GateBank.wires (final C₀ n p) i ≤ n := by
  have h := final_dim_le C₀ n p (i + 1) hi
  have h0 : dim (final C₀ n p) (i + 1) ≠ 0 := NeZero.ne _
  have h1 : dim (final C₀ n p) (i + 1) < 2 ^ (n + 1) :=
    lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
  have h2 := (Nat.log2_lt h0).2 h1
  unfold GateBank.wires
  omega

theorem final_cap1 (C₀ n p : ℕ) : 2 * ((final C₀ n p).L + 1) * 2 ^ n ≤ 2 ^ (final C₀ n p).K₁ := by
  rw [final_L, final_K₁]
  have h1 : trunc n p + 1 ≤ 2 ^ trunc n p := Nat.lt_two_pow_self
  calc 2 * (trunc n p + 1) * 2 ^ n ≤ 2 * 2 ^ trunc n p * 2 ^ n := by gcongr
    _ = 2 ^ (trunc n p + n + 1) := by rw [pow_succ, pow_add]; ring
    _ ≤ 2 ^ (2 * (n + trunc n p) + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem final_cap2 (C₀ n p : ℕ) : 2 ^ n + (final C₀ n p).L ≤ 2 ^ (final C₀ n p).K₁ := by
  rw [final_L, final_K₁]
  have h1 : trunc n p < 2 ^ trunc n p := Nat.lt_two_pow_self
  have h2 : 2 ^ n ≤ 2 ^ (2 * (n + trunc n p) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ trunc n p ≤ 2 ^ (2 * (n + trunc n p) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (2 * (n + trunc n p) + 2) = 2 * 2 ^ (2 * (n + trunc n p) + 1) := by
    rw [pow_succ]; ring
  omega

/-! ### The parameters of the preparation family -/

/-- `recCap` of `RandomSubcubic/RecursiveGrid.lean` (private there), copied. -/
theorem recCap' (a : ℕ) : (2^(2*bits a)+1)*(2^(2*bits a)+1)*2^(bits a)
    ≤ 2^(5*bits a+2) := by
  let b := bits a
  have hQ := Nat.two_pow_pos (2*b)
  have h : 2^(2*b)+1≤2^(2*b+1) := by rw [Nat.pow_succ]; omega
  calc
    _ ≤ (2^(2*b+1))*(2^(2*b+1))*2^b := Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)
    _ = 2 ^ (5*bits a+2) := by rw [←pow_add,←pow_add]; congr 1; dsimp [b]; omega

/-- The preparation parameters at the public configuration, with `b` stored-angle bits. -/
def ppOf (C₀ n p b : ℕ) : Elem.PPar :=
  ⟨(final C₀ n p).K₁, 2 * bits (precision n p), (final C₀ n p).K₂, 2 * bits (precision n p) + 1, b,
    (final C₀ n p).Bbits⟩

theorem ppOf_ok (C₀ n p b : ℕ) : (ppOf C₀ n p b).OK where
  hrec := by
    show (2 ^ (2 * bits (precision n p)) + 1) * (2 ^ (2 * bits (precision n p)) + 1) *
      2 ^ (final C₀ n p).Bbits ≤ 2 ^ (final C₀ n p).K₂
    rw [final_K₂, final_Bbits]
    exact (recCap' _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  qK := by
    show 2 * bits (precision n p) ≤ (final C₀ n p).K₂
    rw [final_K₂]
    exact le_trans (by omega) (le_max_left _ _)
  qKh := by
    show 2 * bits (precision n p) < 2 ^ (2 * bits (precision n p) + 1)
    exact lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem ppOf_kh (C₀ n p b : ℕ) : flagH (ppOf C₀ n p b).Qn < 2 ^ (ppOf C₀ n p b).Kh := by
  show Nat.size (2 ^ (2 * bits (precision n p)) - 1) < 2 ^ (2 * bits (precision n p) + 1)
  have h0 := Nat.two_pow_pos (2 * bits (precision n p))
  have h1 : Nat.size (2 ^ (2 * bits (precision n p)) - 1) ≤ 2 * bits (precision n p) :=
    Nat.size_le.2 (by omega)
  have h2 : 2 * bits (precision n p) + 1 < 2 ^ (2 * bits (precision n p) + 1) := Nat.lt_two_pow_self
  omega

theorem ppOf_le (C₀ n p b Z : ℕ) (h1 : (final C₀ n p).K₁ ≤ Z) (h2 : 2 * bits (precision n p) + 1 ≤ Z)
    (h3 : (final C₀ n p).K₂ ≤ Z) (h4 : b ≤ Z) (h5 : (final C₀ n p).Bbits ≤ Z) :
    Elem.PLe (ppOf C₀ n p b) Z :=
  ⟨h1, show 2 * bits (precision n p) ≤ Z by omega, h3, h2, h4, h5⟩

/-- The offset count of the public configuration is nonzero (as in `TopSpecT`). -/
theorem nzQ_final (C₀ n p : ℕ) : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)

attribute [local instance] nzQ_final

/--  The preparation family at the public configuration, typed as the interface takes it. -/
noncomputable def famOf (C₀ n p b : ℕ) (hb : 2 ≤ b) :
    PrepFam ((final C₀ n p).K₂ + ((ppOf C₀ n p b).Kh + (ppOf C₀ n p b).b)) (final C₀ n p).Q
      (2 ^ (final C₀ n p).Bbits) :=
  (ppOf C₀ n p b).famE (ppOf_ok C₀ n p b) (ppOf_kh C₀ n p b) hb

theorem famOf_heq (C₀ n p b : ℕ) (hb : 2 ≤ b) :
    HEq (famOf C₀ n p b hb) ((ppOf C₀ n p b).famE (ppOf_ok C₀ n p b) (ppOf_kh C₀ n p b) hb) :=
  HEq.rfl

/-! ### The counts of one level, polynomially -/

section Counts

variable {C : Config} {pp : Elem.PPar} {Z mb : ℕ}

theorem nR_le (h : Elem.PLe pp Z) (hJ : C.J ≤ Z) (hk : C.K ≤ Z) (hL : C.L ≤ Z) (hmb : mb ≤ Z) :
    RecursiveCircuitF.nRmaxR C pp mb ≤ Z ^ 3 + 20 * Z ^ 2 + 12 * Z + 3 := by
  have h1 := Elem.TWr_le h
  have h2 := Elem.cEW_le h hk hL hmb
  have h3 := Elem.KW_le h
  have h4 := h.K₁
  have h5 : C.J * (pp.K₁ + pp.KW + Elem.cEW pp C.K C.L mb) ≤ Z * (Z ^ 2 + 20 * Z + 4) :=
    Nat.mul_le_mul hJ (by omega)
  have e : Z * (Z ^ 2 + 20 * Z + 4) = Z ^ 3 + 20 * Z ^ 2 + 4 * Z := by ring
  show Fintype.card (Elem.TWr pp) + C.J * (pp.K₁ + pp.KW + Elem.cEW pp C.K C.L mb) ≤ _
  omega

theorem nR_le36 (h : Elem.PLe pp Z) (hZ : 1 ≤ Z) (hJ : C.J ≤ Z) (hk : C.K ≤ Z) (hL : C.L ≤ Z)
    (hmb : mb ≤ Z) : RecursiveCircuitF.nRmaxR C pp mb ≤ 36 * Z ^ 3 := by
  have h1 := nR_le h hJ hk hL hmb
  have p1 : Z ≤ Z ^ 3 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 3 := Nat.pow_le_pow_right hZ (by norm_num)
  have p2 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ (by norm_num)
  have p0 : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ hZ
  omega

theorem nTB_le' (h : Elem.PLe pp Z) (hZ : 9 ≤ Z) (hJ : C.J ≤ Z) (hk : C.K ≤ Z) (hL : C.L ≤ Z)
    (hmb : mb ≤ Z) : Elem.nTB pp C.K C.L mb (RecursiveCircuitF.nRmaxR C pp mb) ≤ 53 * Z ^ 3 := by
  have h1 := nR_le h hJ hk hL hmb
  have h2 := Elem.cEW_le h hk hL hmb
  have p2 : 9 * Z ^ 2 ≤ Z ^ 3 := by
    have := Nat.mul_le_mul_left (Z ^ 2) hZ
    have e : Z ^ 2 * Z = Z ^ 3 := by ring
    omega
  have p1 : 9 * Z ≤ Z ^ 2 := by
    have := Nat.mul_le_mul_left Z hZ
    have e : Z * Z = Z ^ 2 := by ring
    omega
  unfold Elem.nTB
  omega

theorem wOB_le' (h : Elem.PLe pp Z) (hZ : 9 ≤ Z) (hJ : C.J ≤ Z) (hk : C.K ≤ Z) (hL : C.L ≤ Z)
    (hmb : mb ≤ Z) : Elem.wOB pp C.K C.L mb (RecursiveCircuitF.nRmaxR C pp mb) ≤ 3 * Z + 8 := by
  have := Elem.clog_cube_le (by omega) (nTB_le' h hZ hJ hk hL hmb)
  unfold Elem.wOB; omega

theorem wIB_le' (h : Elem.PLe pp Z) (hZ : 9 ≤ Z) (hJ : C.J ≤ Z) (hk : C.K ≤ Z) (hL : C.L ≤ Z)
    (hmb : mb ≤ Z) : Elem.wIB pp C.K C.L mb (RecursiveCircuitF.nRmaxR C pp mb) ≤ 4 * Z + 8 := by
  have := Elem.clog_cube_le (by omega) (nTB_le' h hZ hJ hk hL hmb)
  have := h.K₁
  unfold Elem.wIB; omega

theorem poolB_le' (h : Elem.PLe pp Z) (hZ : 9 ≤ Z) (hJ : C.J ≤ Z) (hk : C.K ≤ Z) (hL : C.L ≤ Z)
    (hmb : mb ≤ Z) :
    Elem.poolB pp C.K C.L mb (RecursiveCircuitF.nRmaxR C pp mb) ≤ 400000 * Z ^ 5 := by
  rw [Elem.poolB_eq]
  exact (Elem.poolB'_le_ppZ h hk hL hmb (nTB_le' h hZ hJ hk hL hmb) (wOB_le' h hZ hJ hk hL hmb)
    (wIB_le' h hZ hJ hk hL hmb)).trans (Elem.poolB'_poly (by omega))

theorem stGB_le' (h : Elem.PLe pp Z) (hZ : 9 ≤ Z) (hJ : C.J ≤ Z) (hk : C.K ≤ Z) (hL : C.L ≤ Z)
    (hmb : mb ≤ Z) (Lw : ℕ) :
    Elem.stGB pp C.K C.L mb Lw (RecursiveCircuitF.nRmaxR C pp mb) ≤ 250000000 * Z ^ 5 * (Lw + 1) :=
  (Elem.stG_le_ppZ h hk hL hmb (nTB_le' h hZ hJ hk hL hmb) (wOB_le' h hZ hJ hk hL hmb)
    (nTB_le' h hZ hJ hk hL hmb) (wIB_le' h hZ hJ hk hL hmb)).trans (Elem.stG_poly (by omega) Lw)

theorem TPool_le' (h : Elem.PLe pp Z) (hZ : 1 ≤ Z) :
    Fintype.card (Elem.TPool pp) ≤ 200000 * Z ^ 4 :=
  (Elem.card_TPool_le _).trans ((Elem.tPoolW_le_ppZ h (Elem.nWT_le h) (Elem.wdT_le h)
    (Elem.wdC_le h) (Elem.nCt_le h)).trans (Elem.tPoolW_poly hZ))

theorem trmB_le' (h : Elem.PLe pp Z) (hZ : 1 ≤ Z) {d : ℕ} (hd : d ≤ Z) (Lw : ℕ) :
    Elem.trmB pp d Lw 65538 ≤ 1000000000000000000 * Z ^ 5 * (Lw + 1) := by
  rw [Elem.trmB_eq]
  exact (Elem.trmBW_le_ppZ h (by omega) (Elem.nWT_le h) (Elem.wdT_le h) (Elem.wdC_le h)
    (Elem.nCt_le h)).trans (trmBW_poly_pub hZ Lw)

end Counts

/-!  ### The further wires and gates of the undo-word wrap, polynomially -/

theorem radix_le (m : ℕ) : GateFields.radix m ≤ 9 * m + 1 := by
  unfold GateFields.radix
  exact max_le (by omega) (by omega)

theorem nAW_poly (C : Config) (i nRw Z : ℕ) (hZ : 1 ≤ Z) (hn : nRw ≤ 36 * Z ^ 3)
    (h1 : C.K₁ ≤ Z) (h2 : C.K₂ ≤ Z) (hw : GateBank.wires C i ≤ Z) :
    nAW C i nRw ≤ 1300000 * Z ^ 9 := by
  have hr : GateFields.radix (GateBank.wires C i) ≤ 9 * Z + 1 := (radix_le _).trans (by omega)
  have hb : nAW C i nRw ≤ 3 + (36 * Z ^ 3 + Z) * (36 * Z ^ 3 + Z + 1) +
      (2 + 6 * (36 * Z ^ 3 + Z + 2) ^ 2 * (3 * (36 * Z ^ 3) + 3 * Z + 15)) +
      (Z + Z + 1) * (3 * (Z + Z) + (9 * Z + 1) + 1) +
      (2 + 6 * (3 * (Z + Z) + (9 * Z + 1) + 2) ^ 2 * (3 * (Z + Z) + 30)) := by
    simp only [nAW, gi, wi, Elem.ptG]
    gcongr
  refine hb.trans ?_
  have p1 : Z ≤ Z ^ 9 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p2 : Z ^ 2 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p3 : Z ^ 3 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p4 : Z ^ 4 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p5 : Z ^ 5 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p6 : Z ^ 6 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p7 : Z ^ 7 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p8 : Z ^ 8 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p0 : 1 ≤ Z ^ 9 := Nat.one_le_pow _ _ hZ
  ring_nf
  omega

theorem gAW_poly (C : Config) (length : ℕ → ℕ) (i nRw Z : ℕ) (hZ : 1 ≤ Z)
    (hn : nRw ≤ 36 * Z ^ 3) (h1 : C.K₁ ≤ Z) (h2 : C.K₂ ≤ Z) (hw : GateBank.wires C i ≤ Z)
    (hl : length i ≤ Z) : gAW C length i nRw ≤ 300000000 * Z ^ 9 := by
  have hr : GateFields.radix (GateBank.wires C i) ≤ 9 * Z + 1 := (radix_le _).trans (by omega)
  have hb : gAW C length i nRw ≤
      2 * (19 * (4 * (2 + 6 * (36 * Z ^ 3 + Z + 2) ^ 2 * (3 * (36 * Z ^ 3) + 3 * Z + 15)) + 1)) +
        Z * (9 * Z + 1) *
          (2 * (19 * (4 * (2 + 6 * (3 * (Z + Z) + (9 * Z + 1) + 2) ^ 2 * (3 * (Z + Z) + 30)) + 1)) +
            39) := by
    simp only [gAW, wf, wi]
    gcongr
  refine hb.trans ?_
  have p1 : Z ≤ Z ^ 9 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p2 : Z ^ 2 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p3 : Z ^ 3 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p4 : Z ^ 4 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p5 : Z ^ 5 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p6 : Z ^ 6 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p7 : Z ^ 7 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p8 : Z ^ 8 ≤ Z ^ 9 := Nat.pow_le_pow_right hZ (by norm_num)
  have p0 : 1 ≤ Z ^ 9 := Nat.one_le_pow _ _ hZ
  ring_nf
  omega

/-! ### The totals -/

/--  The constant of the top-level product (`2·10¹⁸ · 9¹⁰`). -/
abbrev cWT : ℕ := 6973568802000000000000000000

theorem pow10_le {Z X : ℕ} (h : Z ≤ 9 * X) : Z ^ 10 ≤ 3486784401 * X ^ 10 := by
  calc Z ^ 10 ≤ (9 * X) ^ 10 := Nat.pow_le_pow_left h 10
    _ = 3486784401 * X ^ 10 := by ring

theorem width_poly {Z : ℕ} (hZ : 1 ≤ Z) :
    Z + Z + 36 * Z ^ 3 + (200000 * Z ^ 4 + Z * (400000 * Z ^ 5 + 1300000 * Z ^ 9)) ≤
      2000000 * Z ^ 10 := by
  have p1 : Z ≤ Z ^ 10 := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 10 := Nat.pow_le_pow_right hZ (by norm_num)
  have p3 : Z ^ 3 ≤ Z ^ 10 := Nat.pow_le_pow_right hZ (by norm_num)
  have p4 : Z ^ 4 ≤ Z ^ 10 := Nat.pow_le_pow_right hZ (by norm_num)
  have p6 : Z ^ 6 ≤ Z ^ 10 := Nat.pow_le_pow_right hZ (by norm_num)
  ring_nf
  omega

theorem gate_poly {Z : ℕ} (hZ : 1 ≤ Z) (Lw : ℕ) :
    1000000000000000000 * Z ^ 5 * (Lw + 1) +
        Z * (250000000 * Z ^ 5 * (Lw + 1) + 300000000 * Z ^ 9) ≤
      2000000000000000000 * Z ^ 10 * (Lw + 1) := by
  have p5 : Z ^ 5 ≤ Z ^ 10 := Nat.pow_le_pow_right hZ (by norm_num)
  have p6 : Z ^ 6 ≤ Z ^ 10 := Nat.pow_le_pow_right hZ (by norm_num)
  have q5 : Z ^ 5 * Lw ≤ Z ^ 10 * Lw := Nat.mul_le_mul_right _ p5
  have q6 : Z ^ 6 * Lw ≤ Z ^ 10 * Lw := Nat.mul_le_mul_right _ p6
  ring_nf
  ring_nf at q5 q6
  omega

theorem cW_width {Z X : ℕ} (h : Z ≤ 9 * X) : 2000000 * Z ^ 10 ≤ cWT * X ^ 10 := by
  have := pow10_le h
  unfold cWT
  omega

theorem cW_gate {Z X : ℕ} (h : Z ≤ 9 * X) (Lw : ℕ) :
    2000000000000000000 * Z ^ 10 * (Lw + 1) ≤ cWT * X ^ 10 * (Lw + 1) := by
  apply Nat.mul_le_mul_right
  have := pow10_le h
  unfold cWT
  omega

theorem cW_err {Z X : ℕ} (hX : 1 ≤ X) (h : Z ≤ 9 * X) : 512 * Z ^ 4 ≤ cWT * X ^ 10 := by
  have h1 : Z ^ 4 ≤ (9 * X) ^ 4 := Nat.pow_le_pow_left h 4
  have h2 : (9 * X) ^ 4 = 6561 * X ^ 4 := by ring
  have h3 : X ^ 4 ≤ X ^ 10 := Nat.pow_le_pow_right hX (by norm_num)
  unfold cWT
  omega

end
end LinearQuerySynthesis.RandomSubcubic.ElemJ1
