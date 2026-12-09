import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lets
import LinearQuerySynthesis.Consistency.TerminalRows.W5ap.Ident
set_option autoImplicit false

/-!
With `N = termSize C es + 1` and `C.Q = 2 ^ C.prec`, every number the twin binds is below `2^(c N)`, every
sub-twin's fit width is at most `c N` and the work is at most `c N^5`, for
`c = cF = 3 Kb + 10`, `Kb = 10^9 (C_cg + C_cf + C_fg + C_fp + 1)` (the constants of the four G0-based
sub-twins). `p2_at`: phase 2 at the configuration, all its numeric hypotheses discharged.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PreTwin

open IBC IBC.LP IBC.LP.TW5 GuardTwin TermTwin.FR TwinRC

/-! ## Generic arithmetic -/

theorem size_le_poly {x K N : ℕ} (hN : 1 ≤ N) (h : x ≤ K * N ^ 5) : x.size ≤ K + 5 * N := by
  rw [Nat.size_le]
  have h1 : K < 2 ^ K := Nat.lt_two_pow_self
  have h2 : N ^ 5 ≤ 2 ^ (5 * N) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5
  have h3 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN
  calc x ≤ K * N ^ 5 := h
    _ < 2 ^ K * N ^ 5 := Nat.mul_lt_mul_of_pos_right h1 (by omega)
    _ ≤ 2 ^ K * 2 ^ (5 * N) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (K + 5 * N) := (pow_add 2 K (5 * N)).symm

theorem fitB {X Y Kb N : ℕ} (hN : 1 ≤ N) (hX : X ≤ Kb * N ^ 5) (hY : Y ≤ Kb * N) :
    X.size + Y ≤ (3 * Kb + 10) * N := by
  have h1 := size_le_poly hN hX
  have h2 : Kb ≤ Kb * N := Nat.le_mul_of_pos_right _ hN
  have e : (3 * Kb + 10) * N = 3 * (Kb * N) + 10 * N := by ring
  omega

theorem valB {V Kb N : ℕ} (hN : 1 ≤ N) (h : V ≤ Kb * N ^ 5) : V < 2 ^ ((3 * Kb + 10) * N) := by
  have h1 := size_le_poly hN h
  have h2 : Kb ≤ Kb * N := Nat.le_mul_of_pos_right _ hN
  have e : (3 * Kb + 10) * N = 3 * (Kb * N) + 10 * N := by ring
  exact lt_of_lt_of_le (Nat.lt_size_self V) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem sum3_lt {a b c E : ℕ} (ha : a < 2 ^ E) (hb : b < 2 ^ E) (hc : c < 2 ^ E) :
    a + b + c < 2 ^ (E + 2) := by
  rw [pow_add]; omega

theorem heapAt_zero : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.heapAt_self :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.heapAt_self

theorem lenCG {T : LProg} {C : ℕ} (h : CGSpec T C) (base d w e u : ℕ) (P : ComplexFeedbackInput.ArrayPins d)
    (hP : ∀ i j k, (P i j k).length = u) :
    (WiredArrayCap.gates base w e P).length ≤ C * (d * d + 1) * (w + e + u + 6) ^ 3 := by
  have := twin_len (h base d w e u P 0 hP) [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ), (u : ℤ), ((0 : ℕ) : ℤ)]
    ⟨[], TermTwin.encAP P⟩ rfl ⟨rfl, heapAt_zero _⟩
  simp only [encGtL_length] at this
  omega

theorem lenFG {T : LProg} {C : ℕ} (h : FGSpec T C) (base U D M : ℕ) (reg : List ℕ) :
    (FieldRead.gates base U D M reg).length ≤ C * (FieldRead.bits U D M + reg.length + 1) ^ 3 := by
  have := twin_len (h base U D M reg 0) [(base : ℤ), (U : ℤ), (D : ℤ), (M : ℤ), ((0 : ℕ) : ℤ),
    (reg.length : ℤ), (FieldRead.bits U D M : ℤ)] ⟨[], encL reg⟩ rfl ⟨rfl, heapAt_zero _⟩
  simp only [encGtL_length] at this
  omega

theorem bits_le (U D M : ℕ) : FieldRead.bits U D M ≤ U + D.size + M.size := by
  unfold FieldRead.bits; omega

/-! ## The configuration -/

section Config

variable (C : OracleRecords.Config) (es : ℕ → ℕ)

theorem lin (hQ : C.Q = 2 ^ C.prec) :
    C.d₀ + C.L + C.K₁ + C.K₂ + 2 * C.prec + C.Bbits + es 0 + AssembledBit.W C + 2 = TermTwin.termSize C es + 1 := by
  unfold TermTwin.termSize; rw [hQ, Nat.size_pow]; ring

theorem colD_lt (hQ : C.Q = 2 ^ C.prec) :
    C.d₀ * 2 * 2 * (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q) <
      2 ^ (C.d₀ + C.prec + C.K₁ + C.K₁ + C.K₂ + 2) := by
  rw [hQ]
  have h1 : C.d₀ < 2 ^ C.d₀ := Nat.lt_two_pow_self
  have e1 : C.d₀ * 2 * 2 * (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * 2 ^ C.prec) =
      C.d₀ * 2 ^ (C.prec + C.K₁ + C.K₁ + C.K₂ + 2) := by ring
  have e2 : 2 ^ (C.d₀ + C.prec + C.K₁ + C.K₁ + C.K₂ + 2) = 2 ^ C.d₀ * 2 ^ (C.prec + C.K₁ + C.K₁ + C.K₂ + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [e1, e2]
  exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)

/-- The constant of the fit and work bounds. -/
def Kb (Ccg Ccf Cfg Cfp : ℕ) : ℕ := 10 ^ 9 * (Ccg + Ccf + Cfg + Cfp + 1)

def cF (Ccg Ccf Cfg Cfp : ℕ) : ℕ := 3 * Kb Ccg Ccf Cfg Cfp + 10

end Config

end PreTwin

end RandomSubcubic

end LinearQuerySynthesis
