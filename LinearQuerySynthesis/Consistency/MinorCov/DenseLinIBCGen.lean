import LinearQuerySynthesis.Consistency.MinorCov.DenseLinIBCArith

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-!
# Indexed bit-cost generator for the linear-width dense state oracle (Corollary D.2)

Constructs a fixed machine program `denseGenProg : IBC.Prog` that, given `(D, e, bi)` and the
dyadic numerators of `y : Fin D → QC` (`∀ x, Bd (2 ^ bi) 2 (y x)`), writes the exact bit-stream
`IBC.serial (denseWidthL D e) (denseCircL D e y)` read by `Refined.BitEval.evalBits` on the raw
query wires of the linear-width preparation circuit `Elem.cor42_elementary_linear`, at indexed bit
cost `≤ 10^14 * D * (Nat.clog 2 D + e + bi + 1)^5`.

Assembles the unified Corollary D.2 statement `cor42_elementary_linear_ibc`, where the quantum
circuit (`O(log D + e)` qubits, `2` Boolean queries, `O((log D + e)(ℓ_w + 1))` elementary gates),
the raw-wire indexed bit-cost evaluator (`Refined.BitEval.evalBits`), and the indexed bit-cost
generator (`IBC.Writes`) all act on the EXACT SAME linear-width preparation circuit and Boolean
oracle `wordFn (Elem.gDL y)`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace MinorCov

open Exec Elem Gen SLC IBC IBC.W1jB IBC.W1x
open _root_.LinearQuerySynthesis.Dense

/-! ### 1. Per-row arithmetic subprograms (`denseRowMassP`, `denseRowPhRecP`, `denseRowFlagP`) -/

section RowComp

/-- Reads `rx, sx` for label `x` (reg `32`), computes `nm`, updates `cum` (reg `33`), and stores
`(lo, hi, d)` in regs `40, 41, 42`. Touches only regs `33, 38, 39, 40, 41, 42, 60, 61`. -/
def denseRowMassP : Prog :=
  .seq (.ins (.op .add (.reg 60) (.reg 32) (.reg 32)))
  (.seq (.ins (.mov (.reg 38) (.idx 0 60)))
  (.seq (.ins (.op .add (.reg 61) (.reg 60) (.imm 1)))
  (.seq (.ins (.mov (.reg 39) (.idx 0 61)))
  (.seq (.ins (.op .mul (.reg 60) (.reg 38) (.reg 38)))
  (.seq (.ins (.op .mul (.reg 61) (.reg 39) (.reg 39)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 61)))
        (.ite (.reg 31)
          (.seq (.ins (.op .mul (.reg 61) (.reg 20) (.reg 33)))
          (.seq (.ins (.op .div (.reg 40) (.reg 61) (.reg 31)))
          (.seq (.ins (.op .add (.reg 33) (.reg 33) (.reg 60)))
          (.seq (.ins (.op .mul (.reg 61) (.reg 20) (.reg 33)))
          (.seq (.ins (.op .div (.reg 41) (.reg 61) (.reg 31)))
                (.ins (.op .sub (.reg 42) (.reg 41) (.reg 40))))))))
          (.seq (.ins (.mov (.reg 40) (.imm 0)))
          (.seq (.ins (.mov (.reg 41) (.imm 0)))
          (.seq (.ins (.mov (.reg 42) (.imm 0)))
                (.ins (.op .add (.reg 33) (.reg 33) (.reg 60)))))))))))))

/-- Computes phase `kx` (reg `43`) via `angleIdxP 1 2 60` and record index `recIdx` (reg `44`).
Touches only regs `43, 44, 60 .. 75`. -/
def denseRowPhRecP : Prog :=
  .seq (.ins (.mov (.reg 60) (.reg 38)))
  (.seq (.ins (.mov (.reg 61) (.reg 39)))
  (.seq (.ins (.mov (.reg 62) (.reg 5)))
  (.seq (.ins (.mov (.reg 63) (.reg 22)))
  (.seq (.ins (.mov (.reg 64) (.reg 21)))
  (.seq (angleIdxP 1 2 60)
  (.seq (.ins (.mov (.reg 43) (.reg 65)))
  (.seq (.ins (.op .add (.reg 60) (.reg 20) (.imm 1)))
  (.seq (.ins (.op .mul (.reg 60) (.reg 60) (.reg 40)))
  (.seq (.ins (.op .add (.reg 60) (.reg 60) (.reg 42)))
  (.seq (.ins (.op .mul (.reg 60) (.reg 60) (.reg 21)))
        (.ins (.op .add (.reg 44) (.reg 60) (.reg 43)))))))))))))

/-- Computes `hx = flagH d` (reg `45`), `powH = 2^hx` (reg `46`), and `mx = flagRes (bF e) d`
(reg `47`). Touches only regs `45, 46, 47, 60 .. 75`. -/
def denseRowFlagP : Prog :=
  .seq (clog2P 42 4 45 46 60)
       (.ite (.reg 42)
         (.seq (.ins (.op .mul (.reg 60) (.reg 42) (.imm 4)))
         (.seq (.ins (.op .sub (.reg 60) (.reg 60) (.reg 46)))
         (.seq (.ins (.op .mul (.reg 60) (.reg 60) (.reg 46)))
         (.seq (.ins (.op .mul (.reg 60) (.reg 60) (.reg 26)))
         (.seq (.ins (.op .add (.reg 61) (.reg 46) (.reg 46)))
         (.seq (.ins (.op .mul (.reg 61) (.reg 61) (.reg 25)))
         (.seq (.ins (.mov (.reg 62) (.reg 28)))
         (.seq (W1x.isqP 60)
         (.seq (.ins (.mov (.reg 61) (.reg 63)))
         (.seq (.ins (.op .add (.reg 60) (.reg 42) (.reg 42)))
         (.seq (.ins (.op .sub (.reg 60) (.reg 60) (.reg 46)))
         (.seq (.ins (.op .mul (.reg 60) (.reg 60) (.reg 25)))
         (.seq (.ins (.mov (.reg 62) (.reg 6)))
         (.seq (.ins (.mov (.reg 63) (.reg 24)))
         (.seq (.ins (.mov (.reg 64) (.reg 23)))
         (.seq (angleIdxP 3 4 60)
               (.ins (.mov (.reg 47) (.reg 65)))))))))))))))))))
         (.ins (.mov (.reg 47) (.imm 0))))

/-- Combined row arithmetic computation. -/
def denseRowCompP : Prog :=
  .seq denseRowMassP (.seq denseRowPhRecP denseRowFlagP)

set_option maxHeartbeats 800000 in
theorem denseRowMassP_spec (D e bi : ℕ) [NeZero D] (y : Fin D → QC)
    (hb : ∀ z, Bd (2 ^ bi) 2 (y z)) (x : Fin D) (s : IBC.St)
    (hL : DenseRegsLoaded D e bi s)
    (harr0 : s.arr 0 = (denseIn D e bi y).arr 0)
    (h31 : s.reg 31 = (totInt bi y : ℤ))
    (h32 : s.reg 32 = (x.val : ℤ))
    (h33 : s.reg 33 = (cumInt bi y x.val : ℤ)) :
    let V := denseV D e bi
    ∃ s', Runs denseRowMassP s s' (15 * iC V denseZi) ∧
      s'.reg 33 = (cumInt bi y (x.val + 1) : ℤ) ∧
      s'.reg 38 = dyNum bi (y x).re ∧
      s'.reg 39 = dyNum bi (y x).im ∧
      s'.reg 40 = (lo D e y x : ℤ) ∧
      s'.reg 41 = ((lo D e y x + (recs D e y).len x : ℕ) : ℤ) ∧
      s'.reg 42 = ((recs D e y).len x : ℤ) ∧
      (∀ r, (r ≤ 32 ∨ (34 ≤ r ∧ r ≤ 37)) → s'.reg r = s.reg r) ∧
      s'.arr = s.arr ∧ s'.out = s.out := by
  set V := denseV D e bi
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hV_ge := denseV_ge D e bi
  have hD_lt : D < 2 ^ V := D_lt_two_pow_denseV D e bi
  have h2D_lt : 2 * D + 1 < 2 ^ V := by
    have h1 : 2 * D + 1 < 2 ^ (Nat.clog 2 D + 2) := by
      have hD : D ≤ 2 ^ Nat.clog 2 D := card_le D
      have hpow : 2 ^ (Nat.clog 2 D + 2) = 4 * 2 ^ Nat.clog 2 D := by rw [pow_add]; ring
      have hpos : 1 ≤ 2 ^ Nat.clog 2 D := Nat.one_le_two_pow
      omega
    exact lt_two_pow_denseV h1 hV_ge.2.2.1
  have hS_lt : totInt bi y < 2 ^ V :=
    lt_two_pow_denseV (totInt_lt hb) (by have := denseV_ge_bi D e bi; omega)
  have hQ_lt : Qn D e < 2 ^ V :=
    Nat.pow_lt_pow_right (by norm_num) (by have := denseV_ge_qbi D e bi; omega)
  have hQS_lt : Qn D e * totInt bi y < 2 ^ V := by
    have h1 : Qn D e * totInt bi y < 2 ^ q D e * 2 ^ (Nat.clog 2 D + 2 * bi + 5) :=
      Nat.mul_lt_mul_of_pos_left (totInt_lt hb) (Nat.two_pow_pos _)
    rw [← pow_add] at h1
    exact lt_two_pow_denseV h1 (by have := denseV_ge_qbi D e bi; omega)
  have hbi_lt : 2 ^ (2 * bi + 5) ≤ 2 ^ V :=
    Nat.pow_le_pow_right (by norm_num) (by have := denseV_ge_bi D e bi; omega)
  have h0V : (0 : ℤ).natAbs < 2 ^ V := by simp
  have h1V : (1 : ℤ).natAbs < 2 ^ V := by simpa using Nat.one_lt_two_pow (by omega : V ≠ 0)
  have hrxB := (dyNum_natAbs_lt (hb x)).1
  have hsxB := (dyNum_natAbs_lt (hb x)).2
  have hnmB := nmInt_lt x (hb x)
  have hrxV : (dyNum bi (y x).re).natAbs < 2 ^ V :=
    lt_of_lt_of_le hrxB (Nat.pow_le_pow_right (by norm_num) (by have := denseV_ge_bi D e bi; omega))
  have hsxV : (dyNum bi (y x).im).natAbs < 2 ^ V :=
    lt_of_lt_of_le hsxB (Nat.pow_le_pow_right (by norm_num) (by have := denseV_ge_bi D e bi; omega))
  have hsqReV : (dyNum bi (y x).re * dyNum bi (y x).re).natAbs < 2 ^ V := by
    rw [Int.natAbs_mul]
    have h1 : (dyNum bi (y x).re).natAbs ^ 2 ≤ nmInt bi y x := by unfold nmInt; omega
    rw [sq] at h1; exact lt_of_lt_of_le (by omega) hbi_lt
  have hsqImV : (dyNum bi (y x).im * dyNum bi (y x).im).natAbs < 2 ^ V := by
    rw [Int.natAbs_mul]
    have h1 : (dyNum bi (y x).im).natAbs ^ 2 ≤ nmInt bi y x := by unfold nmInt; omega
    rw [sq] at h1; exact lt_of_lt_of_le (by omega) hbi_lt
  have hcumLe : cumInt bi y x.val ≤ totInt bi y := cumInt_le_totInt y x.val
  have hcumNextLe : cumInt bi y (x.val + 1) ≤ totInt bi y := cumInt_le_totInt y (x.val + 1)
  have hxD : x.val < D := x.2
  -- First 7 instructions: read rx, sx and compute nm into reg 60
  have q1 := op_rr' (V := V) .add 60 32 32 s ((2 * x.val : ℕ) : ℤ)
    (by show s.reg 32 + s.reg 32 = _; rw [h32]; push_cast; ring)
    (hZ 60 (by omega)) (hZ 32 (by omega)) (hZ 32 (by omega))
    (by rw [h32]; exact natAbs_lt (by omega)) (by rw [h32]; exact natAbs_lt (by omega))
    (natAbs_lt (by omega))
  set u1 := s.setReg 60 ((2 * x.val : ℕ) : ℤ)
  have q2 := mov_ra' (V := V) 38 0 60 u1 (dyNum bi (y x).re)
    (by rw [setReg_arr, harr0, setReg_reg_self, Int.toNat_natCast]; exact denseIn_arr0_re y x)
    (hZ 38 (by omega)) (hZ 0 (by omega)) (hZ 60 (by omega))
    (by rw [setReg_reg_self]; exact natAbs_lt (by omega)) hrxV
  set u2 := u1.setReg 38 (dyNum bi (y x).re)
  have q3 := op_ri' (V := V) .add 61 60 1 u2 ((2 * x.val + 1 : ℕ) : ℤ)
    (by show u2.reg 60 + 1 = _; dsimp only [u2, u1]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; push_cast; rfl)
    (hZ 61 (by omega)) (hZ 60 (by omega))
    (by dsimp only [u2, u1]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; exact natAbs_lt (by omega))
    h1V (natAbs_lt (by omega))
  set u3 := u2.setReg 61 ((2 * x.val + 1 : ℕ) : ℤ)
  have q4 := mov_ra' (V := V) 39 0 61 u3 (dyNum bi (y x).im)
    (by dsimp only [u3, u2, u1]; (repeat rw [setReg_arr]); rw [harr0, setReg_reg_self, Int.toNat_natCast]
        exact denseIn_arr0_im y x)
    (hZ 39 (by omega)) (hZ 0 (by omega)) (hZ 61 (by omega))
    (by rw [setReg_reg_self]; exact natAbs_lt (by omega)) hsxV
  set u4 := u3.setReg 39 (dyNum bi (y x).im)
  have hu4_38 : u4.reg 38 = dyNum bi (y x).re := by
    dsimp only [u4, u3, u2]; peel_setReg
  have q5 := op_rr' (V := V) .mul 60 38 38 u4 (dyNum bi (y x).re * dyNum bi (y x).re)
    (by show u4.reg 38 * u4.reg 38 = _; rw [hu4_38])
    (hZ 60 (by omega)) (hZ 38 (by omega)) (hZ 38 (by omega))
    (by rw [hu4_38]; exact hrxV) (by rw [hu4_38]; exact hrxV) hsqReV
  set u5 := u4.setReg 60 (dyNum bi (y x).re * dyNum bi (y x).re)
  have hu5_39 : u5.reg 39 = dyNum bi (y x).im := by
    dsimp only [u5, u4]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]
  have q6 := op_rr' (V := V) .mul 61 39 39 u5 (dyNum bi (y x).im * dyNum bi (y x).im)
    (by show u5.reg 39 * u5.reg 39 = _; rw [hu5_39])
    (hZ 61 (by omega)) (hZ 39 (by omega)) (hZ 39 (by omega))
    (by rw [hu5_39]; exact hsxV) (by rw [hu5_39]; exact hsxV) hsqImV
  set u6 := u5.setReg 61 (dyNum bi (y x).im * dyNum bi (y x).im)
  have q7 := op_rr' (V := V) .add 60 60 61 u6 (nmInt bi y x : ℤ)
    (by show u6.reg 60 + u6.reg 61 = _
        dsimp only [u6, u5]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self, setReg_reg_self, nmInt_eq_int])
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 61 (by omega))
    (by dsimp only [u6, u5]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; exact hsqReV)
    (by rw [setReg_reg_self]; exact hsqImV) (natAbs_lt (lt_of_lt_of_le hnmB hbi_lt))
  set u7 := u6.setReg 60 (nmInt bi y x : ℤ)
  have hu7_pres : ∀ r, r ≤ 37 → u7.reg r = s.reg r := fun r hr => by
    dsimp only [u7, u6, u5, u4, u3, u2, u1]; peel_setReg
  have hu7_38 : u7.reg 38 = dyNum bi (y x).re := by
    dsimp only [u7, u6, u5, u4, u3, u2]; peel_setReg
  have hu7_39 : u7.reg 39 = dyNum bi (y x).im := by
    dsimp only [u7, u6, u5, u4]; peel_setReg
  have hmass := (dense_int_mass_eq (D := D) (e := e) hb).2 x
  have hrecB := recs_lo_hi_le D e y x
  -- Branch on reg 31 (`totInt bi y`)
  by_cases hS0 : totInt bi y = 0
  · have hu7_31 : u7.reg 31 = 0 := by rw [hu7_pres 31 (by omega), h31, hS0]; rfl
    have hlo0 : lo D e y x = 0 := by simpa [hS0] using hmass.1
    have hhi0 : lo D e y x + (recs D e y).len x = 0 := by simpa [hS0] using hmass.2.1
    have hd0 : (recs D e y).len x = 0 := by simpa [hS0] using hmass.2.2
    have b1 := mov_ri' (V := V) 40 0 u7 (hZ 40 (by omega)) h0V
    set v1 := u7.setReg 40 0
    have b2 := mov_ri' (V := V) 41 0 v1 (hZ 41 (by omega)) h0V
    set v2 := v1.setReg 41 0
    have b3 := mov_ri' (V := V) 42 0 v2 (hZ 42 (by omega)) h0V
    set v3 := v2.setReg 42 0
    have hv3_33 : v3.reg 33 = (cumInt bi y x.val : ℤ) := by
      dsimp only [v3, v2, v1]; peel_setReg; exact h33
    have hv3_60 : v3.reg 60 = (nmInt bi y x : ℤ) := by
      dsimp only [v3, v2, v1]; peel_setReg
    have b4 := op_rr' (V := V) .add 33 33 60 v3 (cumInt bi y (x.val + 1) : ℤ)
      (by show v3.reg 33 + v3.reg 60 = _; rw [hv3_33, hv3_60, cumInt_succ y x]; push_cast; rfl)
      (hZ 33 (by omega)) (hZ 33 (by omega)) (hZ 60 (by omega))
      (by rw [hv3_33]; exact natAbs_lt (by omega))
      (by rw [hv3_60]; exact natAbs_lt (lt_of_lt_of_le hnmB hbi_lt))
      (natAbs_lt (by omega))
    set v4 := v3.setReg 33 (cumInt bi y (x.val + 1) : ℤ)
    have hite := ite_neg_runs
      (p := .seq (.ins (.op .mul (.reg 61) (.reg 20) (.reg 33)))
        (.seq (.ins (.op .div (.reg 40) (.reg 61) (.reg 31)))
        (.seq (.ins (.op .add (.reg 33) (.reg 33) (.reg 60)))
        (.seq (.ins (.op .mul (.reg 61) (.reg 20) (.reg 33)))
        (.seq (.ins (.op .div (.reg 41) (.reg 61) (.reg 31)))
              (.ins (.op .sub (.reg 42) (.reg 41) (.reg 40))))))))
      (V := V) (hZ 31 (by omega)) hu7_31 (b1.seq (b2.seq (b3.seq b4)))
    have hall : Runs denseRowMassP s v4 _ :=
      q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq hite))))))
    refine ⟨v4, hall.mono (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (by decide : 12 ≤ 15))), by rw [setReg_reg_self],
      by dsimp only [v4, v3, v2, v1]; peel_setReg,
      by dsimp only [v4, v3, v2, v1]; peel_setReg,
      by rw [hlo0]; dsimp only [v4, v3, v2, v1]; peel_setReg; rfl,
      by rw [hhi0]; dsimp only [v4, v3, v2]; peel_setReg; rfl,
      by rw [hd0]; dsimp only [v4, v3]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; rfl,
      fun r hr => by
        dsimp only [v4, v3, v2, v1]; peel_setReg,
      by dsimp only [v4, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1]; repeat rw [setReg_arr],
      by dsimp only [v4, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1]; repeat rw [setReg_out]⟩
  · have hSpos : 0 < totInt bi y := Nat.pos_of_ne_zero hS0
    have hu7_31 : u7.reg 31 = (totInt bi y : ℤ) := by rw [hu7_pres 31 (by omega), h31]
    have hloE : lo D e y x = Qn D e * cumInt bi y x.val / totInt bi y := by simpa [hS0] using hmass.1
    have hhiE : lo D e y x + (recs D e y).len x =
        Qn D e * cumInt bi y (x.val + 1) / totInt bi y := by
      rw [cumInt_succ y x]; simpa [hS0] using hmass.2.1
    have hloLt : Qn D e * cumInt bi y x.val < 2 ^ V :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hcumLe) hQS_lt
    have hhiLt : Qn D e * cumInt bi y (x.val + 1) < 2 ^ V :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hcumNextLe) hQS_lt
    have b1 := op_rr' (V := V) .mul 61 20 33 u7 ((Qn D e * cumInt bi y x.val : ℕ) : ℤ)
      (by show u7.reg 20 * u7.reg 33 = _
          rw [hu7_pres 20 (by omega), hL.r20, hu7_pres 33 (by omega), h33]; push_cast; rfl)
      (hZ 61 (by omega)) (hZ 20 (by omega)) (hZ 33 (by omega))
      (by rw [hu7_pres 20 (by omega), hL.r20]; exact natAbs_lt hQ_lt)
      (by rw [hu7_pres 33 (by omega), h33]; exact natAbs_lt (by omega))
      (natAbs_lt hloLt)
    set v1 := u7.setReg 61 ((Qn D e * cumInt bi y x.val : ℕ) : ℤ)
    have b2 := op_rr' (V := V) .div 40 61 31 v1 (lo D e y x : ℤ)
      (by show v1.reg 61 / v1.reg 31 = _
          rw [setReg_reg_self, setReg_reg_ne _ _ (by omega), hu7_31, ← Int.natCast_div, hloE])
      (hZ 40 (by omega)) (hZ 61 (by omega)) (hZ 31 (by omega))
      (by rw [setReg_reg_self]; exact natAbs_lt hloLt)
      (by rw [setReg_reg_ne _ _ (by omega), hu7_31]; exact natAbs_lt hS_lt)
      (natAbs_lt (lt_of_le_of_lt hrecB.1 hQ_lt))
    set v2 := v1.setReg 40 (lo D e y x : ℤ)
    have hv2_33 : v2.reg 33 = (cumInt bi y x.val : ℤ) := by
      dsimp only [v2, v1]; peel_setReg; exact h33
    have hv2_60 : v2.reg 60 = (nmInt bi y x : ℤ) := by
      dsimp only [v2, v1]; peel_setReg
    have b3 := op_rr' (V := V) .add 33 33 60 v2 (cumInt bi y (x.val + 1) : ℤ)
      (by show v2.reg 33 + v2.reg 60 = _; rw [hv2_33, hv2_60, cumInt_succ y x]; push_cast; rfl)
      (hZ 33 (by omega)) (hZ 33 (by omega)) (hZ 60 (by omega))
      (by rw [hv2_33]; exact natAbs_lt (by omega))
      (by rw [hv2_60]; exact natAbs_lt (lt_of_lt_of_le hnmB hbi_lt))
      (natAbs_lt (by omega))
    set v3 := v2.setReg 33 (cumInt bi y (x.val + 1) : ℤ)
    have hv3_20 : v3.reg 20 = (Qn D e : ℤ) := by
      dsimp only [v3, v2, v1]; peel_setReg; exact hL.r20
    have b4 := op_rr' (V := V) .mul 61 20 33 v3 ((Qn D e * cumInt bi y (x.val + 1) : ℕ) : ℤ)
      (by show v3.reg 20 * v3.reg 33 = _; rw [hv3_20, setReg_reg_self]; push_cast; rfl)
      (hZ 61 (by omega)) (hZ 20 (by omega)) (hZ 33 (by omega))
      (by rw [hv3_20]; exact natAbs_lt hQ_lt)
      (by rw [setReg_reg_self]; exact natAbs_lt (by omega)) (natAbs_lt hhiLt)
    set v4 := v3.setReg 61 ((Qn D e * cumInt bi y (x.val + 1) : ℕ) : ℤ)
    have hv4_31 : v4.reg 31 = (totInt bi y : ℤ) := by
      dsimp only [v4, v3, v2, v1]; peel_setReg; exact h31
    have b5 := op_rr' (V := V) .div 41 61 31 v4 ((lo D e y x + (recs D e y).len x : ℕ) : ℤ)
      (by show v4.reg 61 / v4.reg 31 = _
          rw [setReg_reg_self, hv4_31, ← Int.natCast_div, hhiE])
      (hZ 41 (by omega)) (hZ 61 (by omega)) (hZ 31 (by omega))
      (by rw [setReg_reg_self]; exact natAbs_lt hhiLt)
      (by rw [hv4_31]; exact natAbs_lt hS_lt)
      (natAbs_lt (lt_of_le_of_lt hrecB.2 hQ_lt))
    set v5 := v4.setReg 41 ((lo D e y x + (recs D e y).len x : ℕ) : ℤ)
    have hv5_40 : v5.reg 40 = (lo D e y x : ℤ) := by
      dsimp only [v5, v4, v3, v2]; peel_setReg
    have b6 := op_rr' (V := V) .sub 42 41 40 v5 ((recs D e y).len x : ℤ)
      (by show v5.reg 41 - v5.reg 40 = _; rw [setReg_reg_self, hv5_40]; push_cast; ring)
      (hZ 42 (by omega)) (hZ 41 (by omega)) (hZ 40 (by omega))
      (by rw [setReg_reg_self]; exact natAbs_lt (lt_of_le_of_lt hrecB.2 hQ_lt))
      (by rw [hv5_40]; exact natAbs_lt (lt_of_le_of_lt hrecB.1 hQ_lt))
      (natAbs_lt (lt_of_le_of_lt (by omega : (recs D e y).len x ≤ 2 ^ q D e) hQ_lt))
    set v6 := v5.setReg 42 ((recs D e y).len x : ℤ)
    have hite := ite_pos_runs
      (q := .seq (.ins (.mov (.reg 40) (.imm 0)))
        (.seq (.ins (.mov (.reg 41) (.imm 0)))
        (.seq (.ins (.mov (.reg 42) (.imm 0)))
              (.ins (.op .add (.reg 33) (.reg 33) (.reg 60))))))
      (V := V) (hZ 31 (by omega))
      (by rw [hu7_31]; exact natAbs_lt hS_lt)
      (by rw [hu7_31]; exact_mod_cast hS0)
      (b1.seq (b2.seq (b3.seq (b4.seq (b5.seq b6)))))
    have hall : Runs denseRowMassP s v6 _ :=
      q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq hite))))))
    refine ⟨v6, hall.mono (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (by decide : 14 ≤ 15))),
      by dsimp only [v6, v5, v4, v3]; peel_setReg,
      by dsimp only [v6, v5, v4, v3, v2, v1]; peel_setReg,
      by dsimp only [v6, v5, v4, v3, v2, v1]; peel_setReg,
      by dsimp only [v6]; rw [setReg_reg_ne _ _ (by omega)]; exact hv5_40,
      by dsimp only [v6, v5]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self],
      by rw [setReg_reg_self],
      fun r hr => by
        dsimp only [v6, v5, v4, v3, v2, v1]; peel_setReg,
      by dsimp only [v6, v5, v4, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1]; repeat rw [setReg_arr],
      by dsimp only [v6, v5, v4, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1]; repeat rw [setReg_out]⟩

theorem denseRowPhRecP_spec (D e bi : ℕ) [NeZero D] (y : Fin D → QC)
    (hb : ∀ z, Bd (2 ^ bi) 2 (y z)) (x : Fin D) (s : IBC.St)
    (hL : DenseRegsLoaded D e bi s)
    (hA1 : ∀ i, s.arr 1 i = (AsmT.rreL (prec e) (bP e + 1)).getD i 0)
    (hA2 : ∀ i, s.arr 2 i = (AsmT.rimL (prec e) (bP e + 1)).getD i 0)
    (h38 : s.reg 38 = dyNum bi (y x).re)
    (h39 : s.reg 39 = dyNum bi (y x).im)
    (h40 : s.reg 40 = (lo D e y x : ℤ))
    (h42 : s.reg 42 = ((recs D e y).len x : ℤ)) :
    let V := denseV D e bi
    ∃ s', Runs denseRowPhRecP s s' ((18 * bP e + 46) * iC V denseZi) ∧
      s'.reg 43 = ((recs D e y).ph x : ℤ) ∧
      s'.reg 44 = (recIdxOf D e (lo D e y x) ((recs D e y).len x) ((recs D e y).ph x) : ℤ) ∧
      (∀ r, (r ≤ 42) → s'.reg r = s.reg r) ∧
      s'.arr = s.arr ∧ s'.out = s.out := by
  set V := denseV D e bi
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hrxB := (dyNum_natAbs_lt (hb x)).1
  have hsxB := (dyNum_natAbs_lt (hb x)).2
  have hW_le : (bi + 2) + (bP e + 1) * (prec e + 2) + bP e + 5 ≤ V := by
    exact denseV_ge_ph D e bi
  have hrxV : (dyNum bi (y x).re).natAbs < 2 ^ V :=
    lt_two_pow_denseV hrxB (by have := denseV_ge_bi D e bi; omega)
  have hsxV : (dyNum bi (y x).im).natAbs < 2 ^ V :=
    lt_two_pow_denseV hsxB (by have := denseV_ge_bi D e bi; omega)
  have hbPV : bP e < 2 ^ V :=
    lt_two_pow_denseV Nat.lt_two_pow_self (by have := denseV_ge_ph D e bi; omega)
  have h2bPm1V : 2 ^ (bP e - 1) < 2 ^ V :=
    Nat.pow_lt_pow_right (by norm_num) (by have := denseV_ge_ph D e bi; omega)
  have hBnV : Bn e < 2 ^ V :=
    Nat.pow_lt_pow_right (by norm_num) (by have := denseV_ge_ph D e bi; omega)
  have hQnV : Qn D e < 2 ^ V :=
    Nat.pow_lt_pow_right (by norm_num) (by have := denseV_ge_qbi D e bi; omega)
  have hQp1V : Qn D e + 1 < 2 ^ V := by
    have h1 : Qn D e + 1 < 2 ^ (q D e + 2) := by
      unfold Qn; rw [pow_add]; have := Nat.one_le_two_pow (n := q D e); omega
    exact lt_two_pow_denseV h1 (by have := denseV_ge_qbi D e bi; omega)
  have h1V : (1 : ℤ).natAbs < 2 ^ V := by
    simpa using Nat.one_lt_two_pow (by have := (denseV_ge D e bi).2.1; omega : V ≠ 0)
  have r1 := mov_rr' (V := V) 60 38 s (dyNum bi (y x).re) h38 (hZ 60 (by omega)) (hZ 38 (by omega)) hrxV
  set u1 := s.setReg 60 (dyNum bi (y x).re)
  have r2 := mov_rr' (V := V) 61 39 u1 (dyNum bi (y x).im)
    (by rw [setReg_reg_ne _ _ (by omega), h39]) (hZ 61 (by omega)) (hZ 39 (by omega)) hsxV
  set u2 := u1.setReg 61 (dyNum bi (y x).im)
  have r3 := mov_rr' (V := V) 62 5 u2 (bP e : ℤ)
    (by dsimp only [u2, u1]; peel_setReg; exact hL.r5)
    (hZ 62 (by omega)) (hZ 5 (by omega)) (natAbs_lt hbPV)
  set u3 := u2.setReg 62 (bP e : ℤ)
  have r4 := mov_rr' (V := V) 63 22 u3 ((2 ^ (bP e - 1) : ℕ) : ℤ)
    (by dsimp only [u3, u2, u1]; peel_setReg; exact hL.r22)
    (hZ 63 (by omega)) (hZ 22 (by omega)) (natAbs_lt h2bPm1V)
  set u4 := u3.setReg 63 ((2 ^ (bP e - 1) : ℕ) : ℤ)
  have r5 := mov_rr' (V := V) 64 21 u4 (Bn e : ℤ)
    (by dsimp only [u4, u3, u2, u1]; peel_setReg; exact hL.r21)
    (hZ 64 (by omega)) (hZ 21 (by omega)) (natAbs_lt hBnV)
  set u5 := u4.setReg 64 (Bn e : ℤ)
  obtain ⟨u6, R6, u6_65, u6_fr, u6_a, u6_o⟩ :=
    angleIdxP_spec 1 2 60 (prec e) (bP e) (bi + 2) V denseZi (dyNum bi (y x).re) (dyNum bi (y x).im) u5
      (by unfold bP; omega) (by unfold denseZi; omega) (by omega) hrxB hsxB
      (fun i => by dsimp only [u5, u4, u3, u2, u1]; (repeat rw [setReg_arr]); exact hA1 i)
      (fun i => by dsimp only [u5, u4, u3, u2, u1]; (repeat rw [setReg_arr]); exact hA2 i)
      (by dsimp only [u5, u4, u3, u2, u1]; peel_setReg)
      (by dsimp only [u5, u4, u3, u2]; peel_setReg)
      (by dsimp only [u5, u4, u3]; peel_setReg)
      (by dsimp only [u5, u4]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
      (by rw [setReg_reg_self])
  have hph_eq : intAngleIdx (prec e) (bP e) (dyNum bi (y x).re) (dyNum bi (y x).im) = (recs D e y).ph x :=
    ph_intAngleIdx_eq x (hb x)
  rw [hph_eq] at u6_65
  have hph_lt : (recs D e y).ph x < Bn e := by
    change angleIdx (prec e) (bP e) (y x) < 2 ^ bP e
    unfold angleIdx; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hu6_le : ∀ r, r ≤ 42 → u6.reg r = s.reg r := fun r hr => by
    rw [u6_fr r (by omega)]
    dsimp only [u5, u4, u3, u2, u1]; peel_setReg
  have r7 := mov_rr' (V := V) 43 65 u6 ((recs D e y).ph x : ℤ) u6_65
    (hZ 43 (by omega)) (hZ 65 (by omega)) (natAbs_lt (lt_trans hph_lt hBnV))
  set u7 := u6.setReg 43 ((recs D e y).ph x : ℤ)
  -- recIdx = kx + Bn * (d + (Qn + 1) * lo)
  have hrecB := recs_lo_hi_le D e y x
  have hfits := rec_fits D e
  have hK2V : 2 ^ K₂ D e < 2 ^ V :=
    Nat.pow_lt_pow_right (by norm_num) (by have := denseV_ge_K2 D e bi; omega)
  have hloLe : lo D e y x ≤ Qn D e := hrecB.1
  have hdLe : (recs D e y).len x ≤ Qn D e := by have := hrecB.2; unfold Qn; omega
  have hmul1_le : (Qn D e + 1) * lo D e y x ≤ (Qn D e + 1) * Qn D e := Nat.mul_le_mul_left _ hloLe
  have hsum1_lt : (Qn D e + 1) * lo D e y x + (recs D e y).len x < (Qn D e + 1) * (Qn D e + 1) := by
    have h1 : (Qn D e + 1) * (Qn D e + 1) = (Qn D e + 1) * Qn D e + (Qn D e + 1) := Nat.mul_succ _ _
    omega
  have hmul2_lt : ((Qn D e + 1) * lo D e y x + (recs D e y).len x) * Bn e < 2 ^ V := by
    have h1 : ((Qn D e + 1) * lo D e y x + (recs D e y).len x) * Bn e <
        (Qn D e + 1) * (Qn D e + 1) * Bn e :=
      Nat.mul_lt_mul_of_pos_right hsum1_lt (Nat.two_pow_pos _)
    exact lt_trans (lt_of_lt_of_le h1 hfits) hK2V
  have hrecIdx_lt : recIdxOf D e (lo D e y x) ((recs D e y).len x) ((recs D e y).ph x) < 2 ^ V := by
    have hph_lt : (recs D e y).ph x < Bn e := by
      change angleIdx (prec e) (bP e) (y x) < 2 ^ bP e; unfold angleIdx; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    unfold recIdxOf
    have h1 : (recs D e y).ph x + Bn e * ((recs D e y).len x + (Qn D e + 1) * lo D e y x) <
        ((recs D e y).len x + (Qn D e + 1) * lo D e y x + 1) * Bn e := by
      set t := (recs D e y).len x + (Qn D e + 1) * lo D e y x
      rw [Nat.add_mul, one_mul, Nat.mul_comm (Bn e)]; omega
    have h2 : ((recs D e y).len x + (Qn D e + 1) * lo D e y x + 1) * Bn e ≤
        (Qn D e + 1) * (Qn D e + 1) * Bn e :=
      Nat.mul_le_mul_right _ (by omega)
    exact lt_trans (lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hfits) hK2V
  have hsum1_ltV : (Qn D e + 1) * lo D e y x + (recs D e y).len x < 2 ^ V :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hmul2_lt
  have hmul1_ltV : (Qn D e + 1) * lo D e y x < 2 ^ V :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hsum1_ltV
  have r8 := op_ri' (V := V) .add 60 20 1 u7 ((Qn D e + 1 : ℕ) : ℤ)
    (by show u7.reg 20 + 1 = _; rw [setReg_reg_ne _ _ (by omega), hu6_le 20 (by omega), hL.r20]; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 20 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), hu6_le 20 (by omega), hL.r20]; exact natAbs_lt hQnV)
    h1V (natAbs_lt hQp1V)
  set u8 := u7.setReg 60 ((Qn D e + 1 : ℕ) : ℤ)
  have hu8_40 : u8.reg 40 = (lo D e y x : ℤ) := by
    dsimp only [u8, u7]; peel_setReg; rw [hu6_le 40 (by omega), h40]
  have r9 := op_rr' (V := V) .mul 60 60 40 u8 (((Qn D e + 1) * lo D e y x : ℕ) : ℤ)
    (by show u8.reg 60 * u8.reg 40 = _; rw [setReg_reg_self, hu8_40]; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 40 (by omega))
    (by rw [setReg_reg_self]; exact natAbs_lt hQp1V)
    (by rw [hu8_40]; exact natAbs_lt (lt_of_le_of_lt hloLe hQnV))
    (natAbs_lt hmul1_ltV)
  set u9 := u8.setReg 60 (((Qn D e + 1) * lo D e y x : ℕ) : ℤ)
  have hu9_42 : u9.reg 42 = ((recs D e y).len x : ℤ) := by
    dsimp only [u9, u8, u7]; peel_setReg; rw [hu6_le 42 (by omega), h42]
  have r10 := op_rr' (V := V) .add 60 60 42 u9 (((Qn D e + 1) * lo D e y x + (recs D e y).len x : ℕ) : ℤ)
    (by show u9.reg 60 + u9.reg 42 = _; rw [setReg_reg_self, hu9_42]; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 42 (by omega))
    (by rw [setReg_reg_self]; exact natAbs_lt hmul1_ltV)
    (by rw [hu9_42]; exact natAbs_lt (lt_of_le_of_lt hdLe hQnV))
    (natAbs_lt hsum1_ltV)
  set u10 := u9.setReg 60 (((Qn D e + 1) * lo D e y x + (recs D e y).len x : ℕ) : ℤ)
  have hu10_21 : u10.reg 21 = (Bn e : ℤ) := by
    dsimp only [u10, u9, u8, u7]; peel_setReg; rw [hu6_le 21 (by omega), hL.r21]
  have r11 := op_rr' (V := V) .mul 60 60 21 u10
    ((((Qn D e + 1) * lo D e y x + (recs D e y).len x) * Bn e : ℕ) : ℤ)
    (by show u10.reg 60 * u10.reg 21 = _; rw [setReg_reg_self, hu10_21]; push_cast; rfl)
    (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 21 (by omega))
    (by rw [setReg_reg_self]; exact natAbs_lt hsum1_ltV)
    (by rw [hu10_21]; exact natAbs_lt hBnV)
    (natAbs_lt hmul2_lt)
  set u11 := u10.setReg 60 ((((Qn D e + 1) * lo D e y x + (recs D e y).len x) * Bn e : ℕ) : ℤ)
  have hu11_43 : u11.reg 43 = ((recs D e y).ph x : ℤ) := by
    dsimp only [u11, u10, u9, u8, u7]; peel_setReg
  have r12 := op_rr' (V := V) .add 44 60 43 u11
    (recIdxOf D e (lo D e y x) ((recs D e y).len x) ((recs D e y).ph x) : ℤ)
    (by show u11.reg 60 + u11.reg 43 = _
        rw [setReg_reg_self, hu11_43]; unfold recIdxOf; push_cast; ring)
    (hZ 44 (by omega)) (hZ 60 (by omega)) (hZ 43 (by omega))
    (by rw [setReg_reg_self]; exact natAbs_lt hmul2_lt)
    (by rw [hu11_43]; exact natAbs_lt (lt_trans hph_lt hBnV))
    (natAbs_lt hrecIdx_lt)
  set u12 := u11.setReg 44 (recIdxOf D e (lo D e y x) ((recs D e y).len x) ((recs D e y).ph x) : ℤ)
  have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (R6.seq (r7.seq (r8.seq (r9.seq (r10.seq (r11.seq r12))))))))))
  refine ⟨u12, hall.mono ?_,
    by dsimp only [u12]; rw [setReg_reg_ne _ _ (by omega)]; exact hu11_43,
    by rw [setReg_reg_self],
    fun r hr => by dsimp only [u12, u11, u10, u9, u8, u7]; peel_setReg; exact hu6_le r hr,
    by dsimp only [u12, u11, u10, u9, u8, u7]; (repeat rw [setReg_arr]); rw [u6_a]; dsimp only [u5, u4, u3, u2, u1]; repeat rw [setReg_arr],
    by dsimp only [u12, u11, u10, u9, u8, u7]; (repeat rw [setReg_out]); rw [u6_o]; dsimp only [u5, u4, u3, u2, u1]; repeat rw [setReg_out]⟩
  set C := iC V denseZi
  have e1 : (18 * bP e + 46) * C = (18 * bP e + 35) * C + 11 * C := by ring
  omega

set_option maxHeartbeats 1200000 in
theorem denseRowFlagP_spec (D e bi : ℕ) [NeZero D] (d : ℕ) (hdQ : d ≤ Qn D e) (s : IBC.St)
    (hL : DenseRegsLoaded D e bi s)
    (hA3 : ∀ i, s.arr 3 i = (AsmT.rreL (2 * bF e + 12) (bF e + 1)).getD i 0)
    (hA4 : ∀ i, s.arr 4 i = (AsmT.rimL (2 * bF e + 12) (bF e + 1)).getD i 0)
    (h42 : s.reg 42 = (d : ℤ)) :
    let V := denseV D e bi
    ∃ s', Runs denseRowFlagP s s'
        ((5 * q D e + 18 * bF e + 70) * iC V denseZi +
          1000 * ((2 * q D e + 4 * bF e + 25) * (4 * q D e + 12 * bF e + 100) ^ 2) * cB denseZi) ∧
      s'.reg 45 = (flagH d : ℤ) ∧
      s'.reg 46 = ((2 ^ flagH d : ℕ) : ℤ) ∧
      s'.reg 47 = (flagRes (bF e) d : ℤ) ∧
      (∀ r, r ≤ 44 → s'.reg r = s.reg r) ∧
      s'.arr = s.arr ∧ s'.out = s.out := by
  set V := denseV D e bi
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hV_ge := denseV_ge D e bi
  have hh_eq : flagH d = Nat.clog 2 d := flagH_eq_clog d
  have hh_le_q : Nat.clog 2 d ≤ q D e := Nat.clog_le_of_le_pow hdQ
  have hqV : q D e < 2 ^ V :=
    lt_two_pow_denseV Nat.lt_two_pow_self (by have := denseV_ge_qbi D e bi; omega)
  have h0V : (0 : ℤ).natAbs < 2 ^ V := by simp
  -- Step 1: clog2P 42 4 45 46 60
  obtain ⟨u1, R1, u1_45, u1_46, u1_fr, u1_a, u1_o⟩ :=
    clog2P_spec 42 4 45 46 60 d (q D e) V denseZi s
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hZ 42 (by omega)) (hZ 4 (by omega)) (hZ 45 (by omega)) (hZ 46 (by omega)) (hZ 60 (by omega))
      hdQ (by omega) hqV h42 hL.r4
  have hu1_le : ∀ r, r ≤ 44 → u1.reg r = s.reg r := fun r hr => u1_fr r (by omega) (by omega) (by omega)
  have hu1_42 : u1.reg 42 = (d : ℤ) := by rw [hu1_le 42 (by omega), h42]
  by_cases hd0 : d = 0
  · subst hd0
    have r2 := mov_ri' (V := V) 47 0 u1 (hZ 47 (by omega)) h0V
    set u2 := u1.setReg 47 0
    have hite := ite_neg_runs
      (p := .seq (.ins (.op .mul (.reg 60) (.reg 42) (.imm 4)))
         (.seq (.ins (.op .sub (.reg 60) (.reg 60) (.reg 46)))
         (.seq (.ins (.op .mul (.reg 60) (.reg 60) (.reg 46)))
         (.seq (.ins (.op .mul (.reg 60) (.reg 60) (.reg 26)))
         (.seq (.ins (.op .add (.reg 61) (.reg 46) (.reg 46)))
         (.seq (.ins (.op .mul (.reg 61) (.reg 61) (.reg 25)))
         (.seq (.ins (.mov (.reg 62) (.reg 28)))
         (.seq (W1x.isqP 60)
         (.seq (.ins (.mov (.reg 61) (.reg 63)))
         (.seq (.ins (.op .add (.reg 60) (.reg 42) (.reg 42)))
         (.seq (.ins (.op .sub (.reg 60) (.reg 60) (.reg 46)))
         (.seq (.ins (.op .mul (.reg 60) (.reg 60) (.reg 25)))
         (.seq (.ins (.mov (.reg 62) (.reg 6)))
         (.seq (.ins (.mov (.reg 63) (.reg 24)))
         (.seq (.ins (.mov (.reg 64) (.reg 23)))
         (.seq (angleIdxP 3 4 60)
               (.ins (.mov (.reg 47) (.reg 65)))))))))))))))))))
      (V := V) (hZ 42 (by omega)) (by simpa using hu1_42) r2
    have hall := R1.seq hite
    refine ⟨u2, hall.mono ?_,
      by rw [setReg_reg_ne _ _ (by omega), u1_45, hh_eq],
      by rw [setReg_reg_ne _ _ (by omega), u1_46, hh_eq],
      by rw [setReg_reg_self, flagRes_zero]; rfl,
      fun r hr => by rw [setReg_reg_ne _ _ (by omega), hu1_le r hr],
      by rw [setReg_arr, u1_a], by rw [setReg_out, u1_o]⟩
    set C := iC V denseZi
    have e1 : (5 * q D e + 18 * bF e + 70) * C = (5 * q D e + 3) * C + (18 * bF e + 67) * C := by ring
    have e2 : 2 * C ≤ (18 * bF e + 67) * C := Nat.mul_le_mul_right C (by omega)
    omega
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    set h := Nat.clog 2 d
    set sp := 2 * bF e + 10
    set N_sq := 2 ^ h * (4 * d - 2 ^ h) * 4 ^ sp
    set x₀ := 2 * 2 ^ h * 2 ^ sp
    obtain ⟨hx1, hx2, hxlog, hNpow, hflEq⟩ := flagZ_newton_exact (D := D) (e := e) hd1 hdQ
    have h2h_le_2d : 2 ^ h ≤ 2 * d := by
      by_cases hd2 : d = 1
      · subst hd2; simp [h]
      · have hh1 : 1 ≤ h := Nat.clog_pos (by norm_num) (by omega)
        have hlt : 2 ^ (h - 1) < d := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
        have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
        omega
    have h2h_le_Q : 2 ^ h ≤ Qn D e := Nat.pow_le_pow_right (by norm_num) hh_le_q
    have hd_ltV : d < 2 ^ V := lt_of_le_of_lt hdQ (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have h4d_ltV : 4 * d < 2 ^ V := by
      have : 4 * d ≤ 2 ^ (q D e + 2) := by rw [pow_add]; unfold Qn at hdQ; omega
      exact lt_of_le_of_lt this (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have h2h_ltV : 2 ^ h < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2sp_ltV : 2 ^ sp < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h4sp_ltV : 4 ^ sp < 2 ^ V := by
      have : 4 ^ sp = 2 ^ (2 * sp) := by rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
      rw [this]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h4V : (4 : ℤ).natAbs < 2 ^ V := by
      have : 4 < 2 ^ 3 := by norm_num
      have : 2 ^ 3 ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using lt_of_lt_of_le (by norm_num : 4 < 2 ^ 3) this
    have hpowMid_ltV : (4 * d - 2 ^ h) * 2 ^ h < 2 ^ V := by
      have h1 : (4 * d - 2 ^ h) * 2 ^ h < 2 ^ (2 * q D e + 2) := by
        have : 4 * d - 2 ^ h < 4 * 2 ^ q D e := by unfold Qn at hdQ; have := Nat.two_pow_pos h; omega
        have : (4 * d - 2 ^ h) * 2 ^ h < (4 * 2 ^ q D e) * 2 ^ q D e :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos h))
            (Nat.mul_le_mul_left _ h2h_le_Q)
        have e2 : 2 ^ (2 * q D e + 2) = (4 * 2 ^ q D e) * 2 ^ q D e := by
          rw [show 2 * q D e + 2 = q D e + q D e + 2 by ring, pow_add, pow_add]; ring
        omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hN_ltV : N_sq < 2 ^ V := lt_of_lt_of_le hNpow (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hx0_lt_pow : x₀ < 2 ^ (q D e + sp + 2) := by
      have h1 : x₀ ≤ 2 * 2 ^ q D e * 2 ^ sp := by
        dsimp only [x₀]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2h_le_Q)
      have h2 : 2 * 2 ^ q D e * 2 ^ sp = 2 ^ (q D e + sp + 1) := by
        rw [show q D e + sp + 1 = q D e + sp + 1 from rfl, pow_succ, pow_add]; ring
      exact lt_of_le_of_lt (h1.trans_eq h2) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hx0_ltV : x₀ < 2 ^ V := lt_of_lt_of_le hx0_lt_pow (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2dh_lt_pow : (2 * d - 2 ^ h) * 2 ^ sp < 2 ^ (q D e + sp + 2) := by
      have h1 : 2 * d - 2 ^ h < 2 * 2 ^ q D e := by unfold Qn at hdQ; have := Nat.two_pow_pos h; omega
      have h2 : (2 * d - 2 ^ h) * 2 ^ sp < 2 * 2 ^ q D e * 2 ^ sp :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos sp)
      have h3 : 2 * 2 ^ q D e * 2 ^ sp = 2 ^ (q D e + sp + 1) := by
        rw [pow_succ, pow_add]; ring
      exact lt_trans (h2.trans_eq h3) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hsqrt_lt_pow : Nat.sqrt N_sq < 2 ^ (q D e + sp + 2) := by
      have h1 : Nat.sqrt N_sq ≤ x₀ := by
        by_contra hc; push Not at hc
        have : (x₀ + 1) * (x₀ + 1) ≤ Nat.sqrt N_sq * Nat.sqrt N_sq := Nat.mul_le_mul hc hc
        have := Nat.sqrt_le N_sq
        have hx1' : N_sq < (x₀ + 1) * (x₀ + 1) := by simpa [sq] using hx1
        omega
      exact lt_of_le_of_lt h1 hx0_lt_pow
    have hW_fl : (q D e + sp + 2) + (bF e + 1) * (2 * bF e + 12 + 2) + bF e + 5 ≤ V := by
      exact denseV_ge_fl D e bi
    have hbFV : bF e < 2 ^ V :=
      lt_two_pow_denseV Nat.lt_two_pow_self (by have := denseV_ge_fl D e bi; omega)
    have h2bFm1V : 2 ^ (bF e - 1) < 2 ^ V :=
      Nat.pow_lt_pow_right (by norm_num) (by have := denseV_ge_fl D e bi; omega)
    have h2bFV : 2 ^ bF e < 2 ^ V :=
      Nat.pow_lt_pow_right (by norm_num) (by have := denseV_ge_fl D e bi; omega)
    have hisqV : 2 * q D e + 4 * bF e + 24 < 2 ^ V :=
      lt_two_pow_denseV Nat.lt_two_pow_self (by have := denseV_ge_fl D e bi; omega)
    -- Compute N_sq into 60, x₀ into 61, isqSteps into 62
    have p1 := op_ri' (V := V) .mul 60 42 4 u1 ((4 * d : ℕ) : ℤ)
      (by show u1.reg 42 * 4 = _; rw [hu1_42]; push_cast; ring)
      (hZ 60 (by omega)) (hZ 42 (by omega))
      (by rw [hu1_42]; exact natAbs_lt hd_ltV) h4V (natAbs_lt h4d_ltV)
    set t1 := u1.setReg 60 ((4 * d : ℕ) : ℤ)
    have h4sub_ltV : 4 * d - 2 ^ h < 2 ^ V := lt_of_le_of_lt (Nat.sub_le _ _) h4d_ltV
    have p2 := op_rr' (V := V) .sub 60 60 46 t1 ((4 * d - 2 ^ h : ℕ) : ℤ)
      (by show t1.reg 60 - t1.reg 46 = _; rw [setReg_reg_self, setReg_reg_ne _ _ (by omega), u1_46]; omega)
      (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 46 (by omega))
      (by rw [setReg_reg_self]; exact natAbs_lt h4d_ltV)
      (by rw [setReg_reg_ne _ _ (by omega), u1_46]; exact natAbs_lt h2h_ltV)
      (natAbs_lt h4sub_ltV)
    set t2 := t1.setReg 60 ((4 * d - 2 ^ h : ℕ) : ℤ)
    have ht2_46 : t2.reg 46 = ((2 ^ h : ℕ) : ℤ) := by
      dsimp only [t2, t1]; peel_setReg; exact u1_46
    have p3 := op_rr' (V := V) .mul 60 60 46 t2 (((4 * d - 2 ^ h) * 2 ^ h : ℕ) : ℤ)
      (by show t2.reg 60 * t2.reg 46 = _; rw [setReg_reg_self, ht2_46]; push_cast; rfl)
      (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 46 (by omega))
      (by rw [setReg_reg_self]; exact natAbs_lt h4sub_ltV)
      (by rw [ht2_46]; exact natAbs_lt h2h_ltV) (natAbs_lt hpowMid_ltV)
    set t3 := t2.setReg 60 (((4 * d - 2 ^ h) * 2 ^ h : ℕ) : ℤ)
    have ht3_26 : t3.reg 26 = ((4 ^ sp : ℕ) : ℤ) := by
      dsimp only [t3, t2, t1]; peel_setReg; rw [hu1_le 26 (by omega), hL.r26]
    have p4 := op_rr' (V := V) .mul 60 60 26 t3 (N_sq : ℤ)
      (by show t3.reg 60 * t3.reg 26 = _; rw [setReg_reg_self, ht3_26]; dsimp only [N_sq]; push_cast; ring)
      (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 26 (by omega))
      (by rw [setReg_reg_self]; exact natAbs_lt hpowMid_ltV)
      (by rw [ht3_26]; exact natAbs_lt h4sp_ltV) (natAbs_lt hN_ltV)
    set t4 := t3.setReg 60 (N_sq : ℤ)
    have ht4_46 : t4.reg 46 = ((2 ^ h : ℕ) : ℤ) := by
      dsimp only [t4, t3, t2, t1]; peel_setReg; exact u1_46
    have p5 := op_rr' (V := V) .add 61 46 46 t4 ((2 * 2 ^ h : ℕ) : ℤ)
      (by show t4.reg 46 + t4.reg 46 = _; rw [ht4_46]; push_cast; ring)
      (hZ 61 (by omega)) (hZ 46 (by omega)) (hZ 46 (by omega))
      (by rw [ht4_46]; exact natAbs_lt h2h_ltV) (by rw [ht4_46]; exact natAbs_lt h2h_ltV)
      (natAbs_lt (by omega))
    set t5 := t4.setReg 61 ((2 * 2 ^ h : ℕ) : ℤ)
    have ht5_25 : t5.reg 25 = ((2 ^ sp : ℕ) : ℤ) := by
      dsimp only [t5, t4, t3, t2, t1]; peel_setReg; rw [hu1_le 25 (by omega), hL.r25]
    have p6 := op_rr' (V := V) .mul 61 61 25 t5 (x₀ : ℤ)
      (by show t5.reg 61 * t5.reg 25 = _; rw [setReg_reg_self, ht5_25]; dsimp only [x₀]; push_cast; rfl)
      (hZ 61 (by omega)) (hZ 61 (by omega)) (hZ 25 (by omega))
      (by rw [setReg_reg_self]; exact natAbs_lt (by omega))
      (by rw [ht5_25]; exact natAbs_lt h2sp_ltV) (natAbs_lt hx0_ltV)
    set t6 := t5.setReg 61 (x₀ : ℤ)
    have ht6_28 : t6.reg 28 = ((2 * q D e + 4 * bF e + 24 : ℕ) : ℤ) := by
      dsimp only [t6, t5, t4, t3, t2, t1]; peel_setReg; rw [hu1_le 28 (by omega), hL.r28]
    have p7 := mov_rr' (V := V) 62 28 t6 ((2 * q D e + 4 * bF e + 24 : ℕ) : ℤ) ht6_28
      (hZ 62 (by omega)) (hZ 28 (by omega)) (natAbs_lt hisqV)
    set t7 := t6.setReg 62 ((2 * q D e + 4 * bF e + 24 : ℕ) : ℤ)
    -- Step 8: `W1x.isqP` 60 via `W1x.isqrtSub_strong` (exact `isqP`)
    have hisq_sz : Nat.size N_sq + Nat.size (2 * q D e + 4 * bF e + 24) + 1 ≤
        4 * q D e + 12 * bF e + 100 := by
      have hs1 : Nat.size N_sq ≤ 2 * q D e + 2 * sp + 2 := Nat.size_le.2 hNpow
      have hs2 : Nat.size (2 * q D e + 4 * bF e + 24) ≤ 2 * q D e + 4 * bF e + 24 :=
        Nat.size_le.2 Nat.lt_two_pow_self
      omega
    have ⟨⟨ht8_63, ht8_fr, ht8_a, ht8_o⟩, hc8⟩ :
        (((W1x.isqP 60).run t7).val.reg 63 = (Nat.sqrt N_sq : ℤ) ∧
         (∀ j, j < 60 → ((W1x.isqP 60).run t7).val.reg j = t7.reg j) ∧
         ((W1x.isqP 60).run t7).val.arr = t7.arr ∧
         ((W1x.isqP 60).run t7).val.out = t7.out) ∧
        ((W1x.isqP 60).run t7).cost ≤
          1000 * ((2 * q D e + 4 * bF e + 25) * (4 * q D e + 12 * bF e + 100) ^ 2) * cB denseZi := by
      -- Call `W1x.isq_spec` + `W1x.newtonCount_strong` directly (same proof as `isqrtSub_strong`)
      set kS := 2 * q D e + 4 * bF e + 24
      set A := Nat.size N_sq + Nat.size kS + 1
      have hNA : N_sq < 2 ^ A :=
        lt_of_lt_of_le (Nat.lt_size_self N_sq) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hkA : kS < 2 ^ A :=
        lt_of_lt_of_le (Nat.lt_size_self kS) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hxA : x₀ < 2 ^ A := by
        have hN1 : 2 * N_sq < 2 ^ (Nat.size N_sq + 1) := by
          rw [pow_succ]; have := Nat.lt_size_self N_sq; omega
        have hpow : 2 ^ (Nat.size N_sq + 1) ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hxle : x₀ ≤ 2 * N_sq := by
          have h1 : 1 ≤ 4 * d - 2 ^ h := by omega
          have h2 : 2 ^ sp ≤ 4 ^ sp := Nat.pow_le_pow_left (by norm_num) sp
          have h3 : 2 ^ h * 2 ^ sp ≤ 2 ^ h * (4 * d - 2 ^ h) * 4 ^ sp := by
            calc 2 ^ h * 2 ^ sp = 2 ^ h * 1 * 2 ^ sp := by ring
              _ ≤ 2 ^ h * (4 * d - 2 ^ h) * 4 ^ sp :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          dsimp only [x₀, N_sq]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 h3
        omega
      have ht7_60 : t7.reg 60 = (N_sq : ℤ) := by
        dsimp only [t7, t6, t5, t4]; peel_setReg
      have ht7_61 : t7.reg 61 = (x₀ : ℤ) := by
        dsimp only [t7, t6]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]
      have ht7_62 : t7.reg 62 = (kS : ℤ) := by rw [setReg_reg_self]
      obtain ⟨a, b, c', d', e'⟩ := W1x.isq_spec 60 denseZi N_sq x₀ kS A
        (by unfold denseZi; omega) (by omega) hNA hxA hkA t7 ht7_60 ht7_61 ht7_62
      refine ⟨⟨by rw [a, W1x.newtonCount_strong N_sq x₀ kS hx1 (Or.inl hx2) hxlog],
        fun j hj => b j (by omega), c', d'⟩, e'.trans ?_⟩
      have hA1 : 1 ≤ A := by omega
      have hsqA : (A + 1 + 1) ^ 2 ≤ 9 * A ^ 2 := by
        have h3A : A + 1 + 1 ≤ 3 * A := by omega
        calc (A + 1 + 1) ^ 2 = (A + 1 + 1) * (A + 1 + 1) := sq _
          _ ≤ (3 * A) * (3 * A) := Nat.mul_le_mul h3A h3A
          _ = 9 * A ^ 2 := by ring
      have hA_le : A ^ 2 ≤ (4 * q D e + 12 * bF e + 100) ^ 2 := Nat.pow_le_pow_left hisq_sz 2
      unfold iC iQ
      calc (kS + 1) * (7 * (8 * ((A + 1 + 1) ^ 2 * cB denseZi)))
          = 56 * ((kS + 1) * (A + 1 + 1) ^ 2 * cB denseZi) := by ring
        _ ≤ 56 * ((kS + 1) * (9 * A ^ 2) * cB denseZi) := by
            apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hsqA
        _ = 504 * ((kS + 1) * A ^ 2) * cB denseZi := by ring
        _ ≤ 1000 * ((kS + 1) * (4 * q D e + 12 * bF e + 100) ^ 2) * cB denseZi := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ hA_le)
    set t8 := ((W1x.isqP 60).run t7).val
    have R8 : Runs (W1x.isqP 60) t7 t8
        (1000 * ((2 * q D e + 4 * bF e + 25) * (4 * q D e + 12 * bF e + 100) ^ 2) * cB denseZi) :=
      ⟨rfl, hc8⟩
    have ht8_le : ∀ r, r ≤ 59 → t8.reg r = u1.reg r := fun r hr => by
      rw [ht8_fr r (by omega)]
      dsimp only [t7, t6, t5, t4, t3, t2, t1]; peel_setReg
    -- Steps 9..17: load angleIdxP 3 4 60 inputs and compute flagRes
    have p9 := mov_rr' (V := V) 61 63 t8 (Nat.sqrt N_sq : ℤ) ht8_63
      (hZ 61 (by omega)) (hZ 63 (by omega)) (natAbs_lt (lt_of_lt_of_le hsqrt_lt_pow (Nat.pow_le_pow_right (by norm_num) (by omega))))
    set t9 := t8.setReg 61 (Nat.sqrt N_sq : ℤ)
    have ht9_42 : t9.reg 42 = (d : ℤ) := by rw [setReg_reg_ne _ _ (by omega), ht8_le 42 (by omega), hu1_42]
    have p10 := op_rr' (V := V) .add 60 42 42 t9 ((2 * d : ℕ) : ℤ)
      (by show t9.reg 42 + t9.reg 42 = _; rw [ht9_42]; push_cast; ring)
      (hZ 60 (by omega)) (hZ 42 (by omega)) (hZ 42 (by omega))
      (by rw [ht9_42]; exact natAbs_lt hd_ltV) (by rw [ht9_42]; exact natAbs_lt hd_ltV)
      (natAbs_lt (by omega))
    set t10 := t9.setReg 60 ((2 * d : ℕ) : ℤ)
    have ht10_46 : t10.reg 46 = ((2 ^ h : ℕ) : ℤ) := by
      dsimp only [t10, t9]; peel_setReg; rw [ht8_le 46 (by omega), u1_46]
    have p11 := op_rr' (V := V) .sub 60 60 46 t10 ((2 * d - 2 ^ h : ℕ) : ℤ)
      (by show t10.reg 60 - t10.reg 46 = _; rw [setReg_reg_self, ht10_46]; omega)
      (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 46 (by omega))
      (by rw [setReg_reg_self]; exact natAbs_lt (by omega))
      (by rw [ht10_46]; exact natAbs_lt h2h_ltV) (natAbs_lt (by omega))
    set t11 := t10.setReg 60 ((2 * d - 2 ^ h : ℕ) : ℤ)
    have ht11_25 : t11.reg 25 = ((2 ^ sp : ℕ) : ℤ) := by
      dsimp only [t11, t10, t9]; peel_setReg; rw [ht8_le 25 (by omega), hu1_le 25 (by omega), hL.r25]
    have p12 := op_rr' (V := V) .mul 60 60 25 t11 (((2 * d - 2 ^ h) * 2 ^ sp : ℕ) : ℤ)
      (by show t11.reg 60 * t11.reg 25 = _; rw [setReg_reg_self, ht11_25]; push_cast; rfl)
      (hZ 60 (by omega)) (hZ 60 (by omega)) (hZ 25 (by omega))
      (by rw [setReg_reg_self]; exact natAbs_lt (by omega))
      (by rw [ht11_25]; exact natAbs_lt h2sp_ltV)
      (natAbs_lt (lt_of_lt_of_le h2dh_lt_pow (Nat.pow_le_pow_right (by norm_num) (by omega))))
    set t12 := t11.setReg 60 (((2 * d - 2 ^ h) * 2 ^ sp : ℕ) : ℤ)
    have p13 := mov_rr' (V := V) 62 6 t12 (bF e : ℤ)
      (by dsimp only [t12, t11, t10, t9]; peel_setReg; rw [ht8_le 6 (by omega), hu1_le 6 (by omega), hL.r6])
      (hZ 62 (by omega)) (hZ 6 (by omega)) (natAbs_lt hbFV)
    set t13 := t12.setReg 62 (bF e : ℤ)
    have p14 := mov_rr' (V := V) 63 24 t13 ((2 ^ (bF e - 1) : ℕ) : ℤ)
      (by dsimp only [t13, t12, t11, t10, t9]; peel_setReg; rw [ht8_le 24 (by omega), hu1_le 24 (by omega), hL.r24])
      (hZ 63 (by omega)) (hZ 24 (by omega)) (natAbs_lt h2bFm1V)
    set t14 := t13.setReg 63 ((2 ^ (bF e - 1) : ℕ) : ℤ)
    have p15 := mov_rr' (V := V) 64 23 t14 ((2 ^ bF e : ℕ) : ℤ)
      (by dsimp only [t14, t13, t12, t11, t10, t9]; peel_setReg; rw [ht8_le 23 (by omega), hu1_le 23 (by omega), hL.r23])
      (hZ 64 (by omega)) (hZ 23 (by omega)) (natAbs_lt h2bFV)
    set t15 := t14.setReg 64 ((2 ^ bF e : ℕ) : ℤ)
    have ht15_a : t15.arr = s.arr := by
      dsimp only [t15, t14, t13, t12, t11, t10, t9]; (repeat rw [setReg_arr])
      rw [ht8_a]; dsimp only [t7, t6, t5, t4, t3, t2, t1]; (repeat rw [setReg_arr]); exact u1_a
    obtain ⟨t16, R16, t16_65, t16_fr, t16_a, t16_o⟩ :=
      angleIdxP_spec 3 4 60 (2 * bF e + 12) (bF e) (q D e + sp + 2) V denseZi
        (((2 * d - 2 ^ h) * 2 ^ sp : ℕ) : ℤ) (Nat.sqrt N_sq : ℤ) t15
        (by unfold bF; omega) (by unfold denseZi; omega) (by omega)
        (natAbs_lt h2dh_lt_pow) (natAbs_lt hsqrt_lt_pow)
        (fun i => by rw [ht15_a]; exact hA3 i)
        (fun i => by rw [ht15_a]; exact hA4 i)
        (by dsimp only [t15, t14, t13]; peel_setReg)
        (by dsimp only [t15, t14, t13, t12, t11, t10]; peel_setReg)
        (by dsimp only [t15, t14]; peel_setReg)
        (by dsimp only [t15]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
        (by rw [setReg_reg_self])
    rw [hflEq] at t16_65
    have hfl_lt : flagRes (bF e) d < 2 ^ V := lt_trans (flagRes_lt (bF e) d) h2bFV
    have p17 := mov_rr' (V := V) 47 65 t16 (flagRes (bF e) d : ℤ) t16_65
      (hZ 47 (by omega)) (hZ 65 (by omega)) (natAbs_lt hfl_lt)
    set t17 := t16.setReg 47 (flagRes (bF e) d : ℤ)
    have hbody := p1.seq (p2.seq (p3.seq (p4.seq (p5.seq (p6.seq (p7.seq (R8.seq
      (p9.seq (p10.seq (p11.seq (p12.seq (p13.seq (p14.seq (p15.seq (R16.seq p17)))))))))))))))
    have hite := ite_pos_runs (q := .ins (.mov (.reg 47) (.imm 0))) (V := V) (hZ 42 (by omega))
      (by rw [hu1_42]; exact natAbs_lt hd_ltV)
      (by rw [hu1_42]; exact_mod_cast hd0) hbody
    have hall := R1.seq hite
    have ht16_le : ∀ r, r ≤ 59 → t16.reg r = u1.reg r := fun r hr => by
      rw [t16_fr r (by omega)]
      dsimp only [t15, t14, t13, t12, t11, t10, t9]; peel_setReg
      exact ht8_le r hr
    refine ⟨t17, hall.mono ?_,
      by rw [setReg_reg_ne _ _ (by omega), ht16_le 45 (by omega), u1_45, hh_eq],
      by rw [setReg_reg_ne _ _ (by omega), ht16_le 46 (by omega), u1_46, hh_eq],
      by rw [setReg_reg_self],
      fun r hr => by rw [setReg_reg_ne _ _ (by omega), ht16_le r (by omega), hu1_le r hr],
      by rw [setReg_arr, t16_a, ht15_a],
      by rw [setReg_out, t16_o]; dsimp only [t15, t14, t13, t12, t11, t10, t9]; (repeat rw [setReg_out])
         rw [ht8_o]; dsimp only [t7, t6, t5, t4, t3, t2, t1]; (repeat rw [setReg_out]); exact u1_o⟩
    exact le_trans
      (le_of_eq (by ring : _ = (5 * q D e + 18 * bF e + 54) * iC V denseZi +
        1000 * ((2 * q D e + 4 * bF e + 25) * (4 * q D e + 12 * bF e + 100) ^ 2) * cB denseZi))
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)

end RowComp

/-! ### 2. Per-row gate emission (`denseRowEmit1P`, `denseRowEmit2P`) -/

section RowEmit

/-- Emits the first half of `denseRowGates`: `ltGt(lo)`, `xor`, `ltGt(hi)`, `and`, and the four
`parGt` blocks `(x, recIdx, hx, mx)`, storing wire outputs in regs `48..53`. -/
def denseRowEmit1P : Prog :=
  -- ltGt(lo)
  .seq (.ins (.mov (.reg 60) (.reg 16)))
  (.seq (.ins (.mov (.reg 61) (.reg 40)))
  (.seq (emitLtP 11 12 13 60 4 61 37 62 63 64 65 66 67)
  (.seq (.ins (.op .sub (.reg 48) (.reg 37) (.imm 1)))
  -- Gt.xor wLtLo z1
  (.seq (emitGateRR 11 4 48 13)
  (.seq (.ins (.mov (.reg 48) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  -- ltGt(hi)
  (.seq (.ins (.mov (.reg 60) (.reg 16)))
  (.seq (.ins (.mov (.reg 61) (.reg 41)))
  (.seq (emitLtP 11 12 13 60 4 61 37 62 63 64 65 66 67)
  (.seq (.ins (.op .sub (.reg 49) (.reg 37) (.imm 1)))
  -- Gt.and wGeLo wLtHi
  (.seq (emitGateRR 11 3 48 49)
  (.seq (.ins (.mov (.reg 49) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  -- parGt(0, K1, x)
  (.seq (.ins (.mov (.reg 60) (.reg 29)))
  (.seq (.ins (.mov (.reg 61) (.reg 32)))
  (.seq (emitParP 11 12 13 60 3 61 37 62 63 64)
  (.seq (.ins (.op .sub (.reg 50) (.reg 37) (.imm 1)))
  -- parGt(K1, K2, recIdx)
  (.seq (.ins (.mov (.reg 60) (.reg 17)))
  (.seq (.ins (.mov (.reg 61) (.reg 44)))
  (.seq (emitParP 11 12 13 60 7 61 37 62 63 64)
  (.seq (.ins (.op .sub (.reg 51) (.reg 37) (.imm 1)))
  -- parGt(K1+K2, Kh, hx)
  (.seq (.ins (.mov (.reg 60) (.reg 18)))
  (.seq (.ins (.mov (.reg 61) (.reg 45)))
  (.seq (emitParP 11 12 13 60 8 61 37 62 63 64)
  (.seq (.ins (.op .sub (.reg 52) (.reg 37) (.imm 1)))
  -- parGt(K1+K2+Kh, bF, mx)
  (.seq (.ins (.mov (.reg 60) (.reg 19)))
  (.seq (.ins (.mov (.reg 61) (.reg 47)))
  (.seq (emitParP 11 12 13 60 6 61 37 62 63 64)
        (.ins (.op .sub (.reg 53) (.reg 37) (.imm 1)))))))))))))))))))))))))))))))

/-- Emits the second half of `denseRowGates`: `gCombine`, `eqGt(x)`, `gTail`, updates
`acc1, acc2, hit, k` (regs `34, 35, 36, 37`), and increments `x` (reg `32`). -/
def denseRowEmit2P : Prog :=
  -- gCombine: 5 gates
  .seq (emitGateRR 11 4 51 52)
  (.seq (.ins (.mov (.reg 55) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  (.seq (emitGateRR 11 4 55 53)
  (.seq (.ins (.mov (.reg 53) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  (.seq (emitGateRR 11 4 50 53)
  (.seq (.ins (.mov (.reg 55) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  (.seq (emitGateRR 11 3 49 55)
  (.seq (.ins (.mov (.reg 55) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  (.seq (emitGateRR 11 4 34 55)
  (.seq (.ins (.mov (.reg 34) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  -- eqGt(posLab, K1, x)
  (.seq (.ins (.mov (.reg 60) (.reg 15)))
  (.seq (.ins (.mov (.reg 61) (.reg 32)))
  (.seq (emitEqP 11 12 13 60 3 61 37 62 63 64)
  (.seq (.ins (.op .sub (.reg 54) (.reg 37) (.imm 1)))
  -- gTail: 3 gates
  (.seq (emitGateRR 11 4 36 54)
  (.seq (.ins (.mov (.reg 36) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  (.seq (emitGateRR 11 3 54 53)
  (.seq (.ins (.mov (.reg 55) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  (.seq (emitGateRR 11 4 35 55)
  (.seq (.ins (.mov (.reg 35) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
        (.ins (.op .add (.reg 32) (.reg 32) (.imm 1))))))))))))))))))))))))))))))

/-- Combined row emission subprogram. -/
def denseRowEmitP : Prog :=
  .seq denseRowEmit1P denseRowEmit2P

theorem denseWidthL_props (D e : ℕ) [NeZero D] :
    3 ≤ denseWidthL D e ∧ nRawL D e + denseCircLen D e < 2 ^ denseWidthL D e := by
  have h1 : 3 ≤ denseWidthL D e := by unfold denseWidthL RandomSubcubic.EvaluateBit.width; omega
  have h2 : nRawL D e + denseCircLen D e < 2 ^ denseWidthL D e := by
    have hcl := Nat.le_pow_clog (b := 2) (by norm_num) (nRawL D e + denseCircLen D e + 1)
    have hle : Nat.clog 2 (nRawL D e + denseCircLen D e + 1) ≤ denseWidthL D e := by
      unfold denseWidthL RandomSubcubic.EvaluateBit.width; omega
    have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hle
    omega
  exact ⟨h1, h2⟩

theorem denseEmit_nodup_lt : ([11, 12, 13, 60, 4, 61, 37, 62, 63, 64, 65, 66, 67] : List ℕ).Nodup := by
  decide
theorem denseEmit_nodup_par (rN : ℕ) (hN : rN ∈ ([3, 6, 7, 8] : List ℕ)) :
    ([11, 12, 13, 60, rN, 61, 37, 62, 63, 64] : List ℕ).Nodup := by
  fin_cases hN <;> decide

set_option maxHeartbeats 1200000 in
theorem denseRowEmit1P_spec (D e bi : ℕ) [NeZero D]
    (x lo hi rIdx hx mx k : ℕ) (s : IBC.St)
    (hL : DenseRegsLoaded D e bi s)
    (hxD : x < D) (hloQ : lo ≤ Qn D e) (hhiQ : hi ≤ Qn D e)
    (hrIdx : rIdx < 2 ^ K₂ D e) (hhx : hx ≤ q D e) (hmx : mx < 2 ^ bF e)
    (hkB : k + denseStepLen D e ≤ nRawL D e + denseCircLen D e)
    (h32 : s.reg 32 = (x : ℤ)) (h37 : s.reg 37 = (k : ℤ))
    (h40 : s.reg 40 = (lo : ℤ)) (h41 : s.reg 41 = (hi : ℤ))
    (h44 : s.reg 44 = (rIdx : ℤ)) (h45 : s.reg 45 = (hx : ℤ)) (h47 : s.reg 47 = (mx : ℤ)) :
    let V := denseV D e bi
    let v := denseWidthL D e
    let z0 := nRawL D e
    let z1 := nRawL D e + 1
    let k1 := k + 4 * q D e + 2
    let k2 := k1 + 1
    let k3 := k2 + 4 * q D e + 2
    let k4 := k3 + 1
    let k5 := k4 + 2 * K₁ D + 1
    let k6 := k5 + 2 * K₂ D e + 1
    let k7 := k6 + 2 * Kh D e + 1
    let k8 := k7 + 2 * bF e + 1
    ∃ s', Runs denseRowEmit1P s s'
        ((50 * q D e + 15 * K₁ D + 15 * K₂ D e + 15 * Kh D e + 15 * bF e + 120) * iC V denseZi) ∧
      s'.out = s.out ++ IBC.serial v
        (ltGt z0 z1 (posOffL D e) (q D e) lo k ++
         [Gt.xor (k + 4 * q D e + 1) z1] ++
         ltGt z0 z1 (posOffL D e) (q D e) hi k2 ++
         [Gt.and k1 (k2 + 4 * q D e + 1)] ++
         parGt z0 z1 0 (K₁ D) x k4 ++
         parGt z0 z1 (K₁ D) (K₂ D e) rIdx k5 ++
         parGt z0 z1 (K₁ D + K₂ D e) (Kh D e) hx k6 ++
         parGt z0 z1 (K₁ D + K₂ D e + Kh D e) (bF e) mx k7) ∧
      s'.reg 37 = (k8 : ℤ) ∧
      s'.reg 49 = (k3 : ℤ) ∧ s'.reg 50 = ((k4 + 2 * K₁ D : ℕ) : ℤ) ∧
      s'.reg 51 = ((k5 + 2 * K₂ D e : ℕ) : ℤ) ∧ s'.reg 52 = ((k6 + 2 * Kh D e : ℕ) : ℤ) ∧
      s'.reg 53 = ((k7 + 2 * bF e : ℕ) : ℤ) ∧
      (∀ r, (r ≤ 36 ∨ (38 ≤ r ∧ r ≤ 47)) → s'.reg r = s.reg r) ∧
      s'.arr = s.arr := by
  set V := denseV D e bi
  set v := denseWidthL D e
  set z0 := nRawL D e
  set z1 := nRawL D e + 1
  set k1 := k + 4 * q D e + 2
  set k2 := k1 + 1
  set k3 := k2 + 4 * q D e + 2
  set k4 := k3 + 1
  set k5 := k4 + 2 * K₁ D + 1
  set k6 := k5 + 2 * K₂ D e + 1
  set k7 := k6 + 2 * Kh D e + 1
  set k8 := k7 + 2 * bF e + 1
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hV_ge := denseV_ge D e bi
  have ⟨hv3, hvFit⟩ := denseWidthL_props D e
  change nRawL D e + denseCircLen D e < 2 ^ v at hvFit
  have hv_le_V : v ≤ V := by dsimp only [v, V]; omega
  have hvV : v < 2 ^ V := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hv2V : 2 ^ v ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hstep_def : denseStepLen D e = 8 * q D e + 4 * K₁ D + 2 * K₂ D e + 2 * Kh D e + 2 * bF e + 19 := rfl
  have hcl13 : 13 ≤ denseCircLen D e := by unfold denseCircLen; omega
  have hk8_lt : k8 < 2 ^ v := by omega
  have hwireV : ∀ w, w ≤ k + denseStepLen D e → w < 2 ^ V := fun w hw => lt_of_lt_of_le (by omega : w < 2 ^ v) hv2V
  have hz0V : z0 < 2 ^ V := lt_of_lt_of_le (by dsimp only [z0]; omega : z0 < 2 ^ v) hv2V
  have hz1V : z1 < 2 ^ V := lt_of_lt_of_le (by dsimp only [z1]; omega : z1 < 2 ^ v) hv2V
  have h1V : (1 : ℤ).natAbs < 2 ^ V := by simpa using Nat.one_lt_two_pow (by omega : V ≠ 0)
  have h4V : 4 < 2 ^ V := lt_of_lt_of_le (by norm_num : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3V : 3 < 2 ^ V := by omega
  have hD_ltV : D < 2 ^ V := D_lt_two_pow_denseV D e bi
  have hQ_ltV : Qn D e < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by have := denseV_ge_qbi D e bi; omega)
  have hK2_ltV : 2 ^ K₂ D e < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by have := denseV_ge_K2 D e bi; omega)
  have hbF_ltV : 2 ^ bF e < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by have := denseV_ge_fl D e bi; omega)
  have hqV : q D e < 2 ^ V := lt_two_pow_denseV Nat.lt_two_pow_self (by have := denseV_ge_qbi D e bi; omega)
  have hK1V : K₁ D < 2 ^ V := lt_two_pow_denseV Nat.lt_two_pow_self (by have := denseV_ge_bi D e bi; unfold K₁; omega)
  have hK2nV : K₂ D e < 2 ^ V := lt_two_pow_denseV Nat.lt_two_pow_self (by have := denseV_ge_K2 D e bi; omega)
  have hKhV : Kh D e < 2 ^ V := lt_of_le_of_lt (Kh_le_q (D := D) (e := e)) hqV
  have hbFnV : bF e < 2 ^ V := lt_two_pow_denseV Nat.lt_two_pow_self (by have := denseV_ge_fl D e bi; omega)
  have hposOff_lt : posOffL D e + q D e < 2 ^ v := by
    have : posOffL D e + q D e ≤ nRawL D e := by unfold posOffL nRawL; omega
    omega
  have hposMask_lt : K₁ D + K₂ D e + Kh D e + bF e < 2 ^ v := by
    have : K₁ D + K₂ D e + Kh D e + bF e ≤ nRawL D e := by unfold nRawL KD Kx; omega
    omega
  have hz1_lt : z1 < 2 ^ v := by dsimp only [z1]; omega
  have hZlist : ∀ (l : List ℕ), (∀ r ∈ l, r < 80) → ∀ r ∈ l, r < 2 ^ denseZi :=
    fun l hl r hr => hZ r (hl r hr)
  -- Block 1: ltGt(lo)
  have m1 := mov_rr' (V := V) 60 16 s (posOffL D e : ℤ) hL.r16 (hZ 60 (by omega)) (hZ 16 (by omega))
    (natAbs_lt (lt_of_lt_of_le (by omega : posOffL D e < 2 ^ v) hv2V))
  set u1 := s.setReg 60 (posOffL D e : ℤ)
  have m2 := mov_rr' (V := V) 61 40 u1 (lo : ℤ) (by rw [setReg_reg_ne _ _ (by omega), h40])
    (hZ 61 (by omega)) (hZ 40 (by omega)) (natAbs_lt (lt_of_le_of_lt hloQ hQ_ltV))
  set u2 := u1.setReg 61 (lo : ℤ)
  obtain ⟨u3, R3, u3_out, u3_k, u3_fr, u3_a⟩ :=
    emitLtP_spec 11 12 13 60 4 61 37 62 63 64 65 66 67
      v z0 z1 (posOffL D e) (q D e) lo k V denseZi u2
      denseEmit_nodup_lt (hZlist _ (by decide)) (by omega) hv_le_V hvV
      hz0V hz1V (lt_of_lt_of_le hposOff_lt hv2V) hqV (lt_of_le_of_lt hloQ hQ_ltV) (hwireV _ (by omega))
      (by dsimp only [u2, u1]; peel_setReg; exact hL.r11)
      (by dsimp only [u2, u1]; peel_setReg; exact hL.r12)
      (by dsimp only [u2, u1]; peel_setReg; exact hL.r13)
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
      (by dsimp only [u2, u1]; peel_setReg; exact hL.r4)
      (by rw [setReg_reg_self])
      (by dsimp only [u2, u1]; peel_setReg; exact h37)
  have hu3_pres : ∀ r, r ≤ 59 → r ≠ 37 → u3.reg r = s.reg r := fun r hr1 hr2 => by
    rw [u3_fr r (by omega) (by omega) hr2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [u2, u1]; peel_setReg
  have m4 := op_ri' (V := V) .sub 48 37 1 u3 ((k + 4 * q D e + 1 : ℕ) : ℤ)
    (by show u3.reg 37 - 1 = _; rw [u3_k]; omega)
    (hZ 48 (by omega)) (hZ 37 (by omega))
    (by rw [u3_k]; exact natAbs_lt (hwireV _ (by omega))) h1V (natAbs_lt (hwireV _ (by omega)))
  set u4 := u3.setReg 48 ((k + 4 * q D e + 1 : ℕ) : ℤ)
  -- Gt.xor wLtLo z1
  have m5 := emitGateRR_runs (V := V) 11 4 48 13 v (k + 4 * q D e + 1) z1 u4
    (by omega) hv_le_V hvV h4V (hwireV _ (by omega)) hz1V (hZ 11 (by omega)) (hZ 48 (by omega)) (hZ 13 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), hu3_pres 11 (by omega) (by omega), hL.r11])
    (by rw [setReg_reg_self])
    (by rw [setReg_reg_ne _ _ (by omega), hu3_pres 13 (by omega) (by omega), hL.r13])
  set u5 := { u4 with out := u4.out ++ (bitsN 3 4 ++ (bitsN v (k + 4 * q D e + 1) ++ bitsN v z1)) }
  have hu5_37 : u5.reg 37 = (k1 : ℤ) := by
    change u4.reg 37 = _; rw [setReg_reg_ne _ _ (by omega), u3_k]
  have m6 := mov_rr' (V := V) 48 37 u5 (k1 : ℤ) hu5_37
    (hZ 48 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u6 := u5.setReg 48 (k1 : ℤ)
  have m7 := op_ri' (V := V) .add 37 37 1 u6 (k2 : ℤ)
    (by show u6.reg 37 + 1 = _; rw [setReg_reg_ne _ _ (by omega), hu5_37]; dsimp only [k2]; push_cast; rfl)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), hu5_37]; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u7 := u6.setReg 37 (k2 : ℤ)
  have hu7_pres : ∀ r, r ≤ 59 → r ≠ 37 → r ≠ 48 → u7.reg r = s.reg r := fun r h1 h2 h3 => by
    rw [setReg_reg_ne _ _ h2, setReg_reg_ne _ _ h3]
    change u4.reg r = _; rw [setReg_reg_ne _ _ h3]; exact hu3_pres r h1 h2
  -- Block 2: ltGt(hi)
  have m8 := mov_rr' (V := V) 60 16 u7 (posOffL D e : ℤ)
    (by rw [hu7_pres 16 (by omega) (by omega) (by omega), hL.r16])
    (hZ 60 (by omega)) (hZ 16 (by omega)) (natAbs_lt (lt_of_lt_of_le (by omega : posOffL D e < 2 ^ v) hv2V))
  set u8 := u7.setReg 60 (posOffL D e : ℤ)
  have m9 := mov_rr' (V := V) 61 41 u8 (hi : ℤ)
    (by rw [setReg_reg_ne _ _ (by omega), hu7_pres 41 (by omega) (by omega) (by omega), h41])
    (hZ 61 (by omega)) (hZ 41 (by omega)) (natAbs_lt (lt_of_le_of_lt hhiQ hQ_ltV))
  set u9 := u8.setReg 61 (hi : ℤ)
  obtain ⟨u10, R10, u10_out, u10_k, u10_fr, u10_a⟩ :=
    emitLtP_spec 11 12 13 60 4 61 37 62 63 64 65 66 67
      v z0 z1 (posOffL D e) (q D e) hi k2 V denseZi u9
      denseEmit_nodup_lt (hZlist _ (by decide)) (by omega) hv_le_V hvV
      hz0V hz1V (lt_of_lt_of_le hposOff_lt hv2V) hqV (lt_of_le_of_lt hhiQ hQ_ltV) (hwireV _ (by omega))
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu7_pres 11 (by omega) (by omega) (by omega), hL.r11])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu7_pres 12 (by omega) (by omega) (by omega), hL.r12])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu7_pres 13 (by omega) (by omega) (by omega), hL.r13])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu7_pres 4 (by omega) (by omega) (by omega), hL.r4])
      (by rw [setReg_reg_self])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_self])
  have hu10_pres : ∀ r, r ≤ 59 → r ≠ 37 → r ≠ 48 → u10.reg r = s.reg r := fun r h1 h2 h3 => by
    rw [u10_fr r (by omega) (by omega) h2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega)]
    exact hu7_pres r h1 h2 h3
  have hu10_48 : u10.reg 48 = (k1 : ℤ) := by
    rw [u10_fr 48 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [u9, u8, u7, u6]; peel_setReg
  have m11 := op_ri' (V := V) .sub 49 37 1 u10 ((k2 + 4 * q D e + 1 : ℕ) : ℤ)
    (by show u10.reg 37 - 1 = _; rw [u10_k]; omega)
    (hZ 49 (by omega)) (hZ 37 (by omega))
    (by rw [u10_k]; exact natAbs_lt (hwireV _ (by omega))) h1V (natAbs_lt (hwireV _ (by omega)))
  set u11 := u10.setReg 49 ((k2 + 4 * q D e + 1 : ℕ) : ℤ)
  -- Gt.and wGeLo wLtHi
  have m12 := emitGateRR_runs (V := V) 11 3 48 49 v k1 (k2 + 4 * q D e + 1) u11
    (by omega) hv_le_V hvV h3V (hwireV _ (by omega)) (hwireV _ (by omega)) (hZ 11 (by omega)) (hZ 48 (by omega)) (hZ 49 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), hu10_pres 11 (by omega) (by omega) (by omega), hL.r11])
    (by rw [setReg_reg_ne _ _ (by omega), hu10_48])
    (by rw [setReg_reg_self])
  set u12 := { u11 with out := u11.out ++ (bitsN 3 3 ++ (bitsN v k1 ++ bitsN v (k2 + 4 * q D e + 1))) }
  have hu12_37 : u12.reg 37 = (k3 : ℤ) := by
    change u11.reg 37 = _; rw [setReg_reg_ne _ _ (by omega), u10_k]
  have m13 := mov_rr' (V := V) 49 37 u12 (k3 : ℤ) hu12_37
    (hZ 49 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u13 := u12.setReg 49 (k3 : ℤ)
  have m14 := op_ri' (V := V) .add 37 37 1 u13 (k4 : ℤ)
    (by show u13.reg 37 + 1 = _; rw [setReg_reg_ne _ _ (by omega), hu12_37]; dsimp only [k4]; push_cast; rfl)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), hu12_37]; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u14 := u13.setReg 37 (k4 : ℤ)
  have hu14_pres : ∀ r, r ≤ 59 → r ≠ 37 → r ≠ 48 → r ≠ 49 → u14.reg r = s.reg r := fun r h1 h2 h3 h4 => by
    rw [setReg_reg_ne _ _ h2, setReg_reg_ne _ _ h4]
    change u11.reg r = _; rw [setReg_reg_ne _ _ h4]; exact hu10_pres r h1 h2 h3
  have hu14_49 : u14.reg 49 = (k3 : ℤ) := by
    dsimp only [u14, u13]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]
  -- Block 3: parGt(0, K1, x)
  have m15 := mov_rr' (V := V) 60 29 u14 0
    (by rw [hu14_pres 29 (by omega) (by omega) (by omega) (by omega), hL.r29])
    (hZ 60 (by omega)) (hZ 29 (by omega)) (by simp)
  set u15 := u14.setReg 60 0
  have m16 := mov_rr' (V := V) 61 32 u15 (x : ℤ)
    (by rw [setReg_reg_ne _ _ (by omega), hu14_pres 32 (by omega) (by omega) (by omega) (by omega), h32])
    (hZ 61 (by omega)) (hZ 32 (by omega)) (natAbs_lt (by omega))
  set u16 := u15.setReg 61 (x : ℤ)
  obtain ⟨u17, R17, u17_out, u17_k, u17_fr, u17_a⟩ :=
    emitParP_spec 11 12 13 60 3 61 37 62 63 64
      v z0 z1 0 (K₁ D) x k4 V denseZi u16
      (denseEmit_nodup_par 3 (by simp)) (hZlist _ (by decide)) (by omega) hv_le_V hvV
      hz0V hz1V (by simpa using hK1V) hK1V (lt_trans hxD hD_ltV) (hwireV _ (by omega))
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu14_pres 11 (by omega) (by omega) (by omega) (by omega), hL.r11])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu14_pres 12 (by omega) (by omega) (by omega) (by omega), hL.r12])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu14_pres 13 (by omega) (by omega) (by omega) (by omega), hL.r13])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; rfl)
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu14_pres 3 (by omega) (by omega) (by omega) (by omega), hL.r3])
      (by rw [setReg_reg_self])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_self])
  have m18 := op_ri' (V := V) .sub 50 37 1 u17 ((k4 + 2 * K₁ D : ℕ) : ℤ)
    (by show u17.reg 37 - 1 = _; rw [u17_k]; omega)
    (hZ 50 (by omega)) (hZ 37 (by omega))
    (by rw [u17_k]; exact natAbs_lt (hwireV _ (by omega))) h1V (natAbs_lt (hwireV _ (by omega)))
  set u18 := u17.setReg 50 ((k4 + 2 * K₁ D : ℕ) : ℤ)
  have hu18_u14 : ∀ r, r ≤ 59 → r ≠ 37 → r ≠ 50 → u18.reg r = u14.reg r := fun r h1 h2 h3 => by
    rw [setReg_reg_ne _ _ h3, u17_fr r (by omega) (by omega) h2 (by omega) (by omega) (by omega),
        setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega)]
  -- Block 4: parGt(K1, K2, recIdx)
  have m19 := mov_rr' (V := V) 60 17 u18 (K₁ D : ℤ)
    (by rw [hu18_u14 17 (by omega) (by omega) (by omega), hu14_pres 17 (by omega) (by omega) (by omega) (by omega), hL.r17])
    (hZ 60 (by omega)) (hZ 17 (by omega)) (natAbs_lt hK1V)
  set u19 := u18.setReg 60 (K₁ D : ℤ)
  have m20 := mov_rr' (V := V) 61 44 u19 (rIdx : ℤ)
    (by rw [setReg_reg_ne _ _ (by omega), hu18_u14 44 (by omega) (by omega) (by omega),
            hu14_pres 44 (by omega) (by omega) (by omega) (by omega), h44])
    (hZ 61 (by omega)) (hZ 44 (by omega)) (natAbs_lt (lt_trans hrIdx hK2_ltV))
  set u20 := u19.setReg 61 (rIdx : ℤ)
  obtain ⟨u21, R21, u21_out, u21_k, u21_fr, u21_a⟩ :=
    emitParP_spec 11 12 13 60 7 61 37 62 63 64
      v z0 z1 (K₁ D) (K₂ D e) rIdx k5 V denseZi u20
      (denseEmit_nodup_par 7 (by simp)) (hZlist _ (by decide)) (by omega) hv_le_V hvV
      hz0V hz1V (lt_of_lt_of_le (by omega) hv2V) hK2nV (lt_trans hrIdx hK2_ltV) (hwireV _ (by omega))
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu18_u14 11 (by omega) (by omega) (by omega), hu14_pres 11 (by omega) (by omega) (by omega) (by omega), hL.r11])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu18_u14 12 (by omega) (by omega) (by omega), hu14_pres 12 (by omega) (by omega) (by omega) (by omega), hL.r12])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu18_u14 13 (by omega) (by omega) (by omega), hu14_pres 13 (by omega) (by omega) (by omega) (by omega), hL.r13])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu18_u14 7 (by omega) (by omega) (by omega), hu14_pres 7 (by omega) (by omega) (by omega) (by omega), hL.r7])
      (by rw [setReg_reg_self])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), u17_k])
  have m22 := op_ri' (V := V) .sub 51 37 1 u21 ((k5 + 2 * K₂ D e : ℕ) : ℤ)
    (by show u21.reg 37 - 1 = _; rw [u21_k]; omega)
    (hZ 51 (by omega)) (hZ 37 (by omega))
    (by rw [u21_k]; exact natAbs_lt (hwireV _ (by omega))) h1V (natAbs_lt (hwireV _ (by omega)))
  set u22 := u21.setReg 51 ((k5 + 2 * K₂ D e : ℕ) : ℤ)
  have hu22_u18 : ∀ r, r ≤ 59 → r ≠ 37 → r ≠ 51 → u22.reg r = u18.reg r := fun r h1 h2 h3 => by
    rw [setReg_reg_ne _ _ h3, u21_fr r (by omega) (by omega) h2 (by omega) (by omega) (by omega),
        setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega)]
  -- Block 5: parGt(K1+K2, Kh, hx)
  have m23 := mov_rr' (V := V) 60 18 u22 ((K₁ D + K₂ D e : ℕ) : ℤ)
    (by rw [hu22_u18 18 (by omega) (by omega) (by omega), hu18_u14 18 (by omega) (by omega) (by omega),
            hu14_pres 18 (by omega) (by omega) (by omega) (by omega), hL.r18])
    (hZ 60 (by omega)) (hZ 18 (by omega)) (natAbs_lt (lt_of_lt_of_le (by omega : K₁ D + K₂ D e < 2 ^ v) hv2V))
  set u23 := u22.setReg 60 ((K₁ D + K₂ D e : ℕ) : ℤ)
  have m24 := mov_rr' (V := V) 61 45 u23 (hx : ℤ)
    (by rw [setReg_reg_ne _ _ (by omega), hu22_u18 45 (by omega) (by omega) (by omega),
            hu18_u14 45 (by omega) (by omega) (by omega), hu14_pres 45 (by omega) (by omega) (by omega) (by omega), h45])
    (hZ 61 (by omega)) (hZ 45 (by omega)) (natAbs_lt (lt_of_le_of_lt hhx hqV))
  set u24 := u23.setReg 61 (hx : ℤ)
  obtain ⟨u25, R25, u25_out, u25_k, u25_fr, u25_a⟩ :=
    emitParP_spec 11 12 13 60 8 61 37 62 63 64
      v z0 z1 (K₁ D + K₂ D e) (Kh D e) hx k6 V denseZi u24
      (denseEmit_nodup_par 8 (by simp)) (hZlist _ (by decide)) (by omega) hv_le_V hvV
      hz0V hz1V (lt_of_lt_of_le (by omega) hv2V) hKhV (lt_of_le_of_lt hhx hqV) (hwireV _ (by omega))
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu22_u18 11 (by omega) (by omega) (by omega), hu18_u14 11 (by omega) (by omega) (by omega), hu14_pres 11 (by omega) (by omega) (by omega) (by omega), hL.r11])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu22_u18 12 (by omega) (by omega) (by omega), hu18_u14 12 (by omega) (by omega) (by omega), hu14_pres 12 (by omega) (by omega) (by omega) (by omega), hL.r12])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu22_u18 13 (by omega) (by omega) (by omega), hu18_u14 13 (by omega) (by omega) (by omega), hu14_pres 13 (by omega) (by omega) (by omega) (by omega), hL.r13])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu22_u18 8 (by omega) (by omega) (by omega), hu18_u14 8 (by omega) (by omega) (by omega), hu14_pres 8 (by omega) (by omega) (by omega) (by omega), hL.r8])
      (by rw [setReg_reg_self])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), u21_k])
  have m26 := op_ri' (V := V) .sub 52 37 1 u25 ((k6 + 2 * Kh D e : ℕ) : ℤ)
    (by show u25.reg 37 - 1 = _; rw [u25_k]; omega)
    (hZ 52 (by omega)) (hZ 37 (by omega))
    (by rw [u25_k]; exact natAbs_lt (hwireV _ (by omega))) h1V (natAbs_lt (hwireV _ (by omega)))
  set u26 := u25.setReg 52 ((k6 + 2 * Kh D e : ℕ) : ℤ)
  have hu26_u22 : ∀ r, r ≤ 59 → r ≠ 37 → r ≠ 52 → u26.reg r = u22.reg r := fun r h1 h2 h3 => by
    rw [setReg_reg_ne _ _ h3, u25_fr r (by omega) (by omega) h2 (by omega) (by omega) (by omega),
        setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega)]
  -- Block 6: parGt(K1+K2+Kh, bF, mx)
  have m27 := mov_rr' (V := V) 60 19 u26 ((K₁ D + K₂ D e + Kh D e : ℕ) : ℤ)
    (by rw [hu26_u22 19 (by omega) (by omega) (by omega), hu22_u18 19 (by omega) (by omega) (by omega),
            hu18_u14 19 (by omega) (by omega) (by omega), hu14_pres 19 (by omega) (by omega) (by omega) (by omega), hL.r19])
    (hZ 60 (by omega)) (hZ 19 (by omega)) (natAbs_lt (lt_of_lt_of_le (by omega : K₁ D + K₂ D e + Kh D e < 2 ^ v) hv2V))
  set u27 := u26.setReg 60 ((K₁ D + K₂ D e + Kh D e : ℕ) : ℤ)
  have m28 := mov_rr' (V := V) 61 47 u27 (mx : ℤ)
    (by rw [setReg_reg_ne _ _ (by omega), hu26_u22 47 (by omega) (by omega) (by omega),
            hu22_u18 47 (by omega) (by omega) (by omega), hu18_u14 47 (by omega) (by omega) (by omega),
            hu14_pres 47 (by omega) (by omega) (by omega) (by omega), h47])
    (hZ 61 (by omega)) (hZ 47 (by omega)) (natAbs_lt (lt_trans hmx hbF_ltV))
  set u28 := u27.setReg 61 (mx : ℤ)
  obtain ⟨u29, R29, u29_out, u29_k, u29_fr, u29_a⟩ :=
    emitParP_spec 11 12 13 60 6 61 37 62 63 64
      v z0 z1 (K₁ D + K₂ D e + Kh D e) (bF e) mx k7 V denseZi u28
      (denseEmit_nodup_par 6 (by simp)) (hZlist _ (by decide)) (by omega) hv_le_V hvV
      hz0V hz1V (lt_of_lt_of_le hposMask_lt hv2V) hbFnV (lt_trans hmx hbF_ltV) (hwireV _ (by omega))
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu26_u22 11 (by omega) (by omega) (by omega), hu22_u18 11 (by omega) (by omega) (by omega), hu18_u14 11 (by omega) (by omega) (by omega), hu14_pres 11 (by omega) (by omega) (by omega) (by omega), hL.r11])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu26_u22 12 (by omega) (by omega) (by omega), hu22_u18 12 (by omega) (by omega) (by omega), hu18_u14 12 (by omega) (by omega) (by omega), hu14_pres 12 (by omega) (by omega) (by omega) (by omega), hL.r12])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu26_u22 13 (by omega) (by omega) (by omega), hu22_u18 13 (by omega) (by omega) (by omega), hu18_u14 13 (by omega) (by omega) (by omega), hu14_pres 13 (by omega) (by omega) (by omega) (by omega), hL.r13])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hu26_u22 6 (by omega) (by omega) (by omega), hu22_u18 6 (by omega) (by omega) (by omega), hu18_u14 6 (by omega) (by omega) (by omega), hu14_pres 6 (by omega) (by omega) (by omega) (by omega), hL.r6])
      (by rw [setReg_reg_self])
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), u25_k])
  have m30 := op_ri' (V := V) .sub 53 37 1 u29 ((k7 + 2 * bF e : ℕ) : ℤ)
    (by show u29.reg 37 - 1 = _; rw [u29_k]; omega)
    (hZ 53 (by omega)) (hZ 37 (by omega))
    (by rw [u29_k]; exact natAbs_lt (hwireV _ (by omega))) h1V (natAbs_lt (hwireV _ (by omega)))
  set u30 := u29.setReg 53 ((k7 + 2 * bF e : ℕ) : ℤ)
  have hu30_u26 : ∀ r, r ≤ 59 → r ≠ 37 → r ≠ 53 → u30.reg r = u26.reg r := fun r h1 h2 h3 => by
    rw [setReg_reg_ne _ _ h3, u29_fr r (by omega) (by omega) h2 (by omega) (by omega) (by omega),
        setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega)]
  have hall := m1.seq (m2.seq (R3.seq (m4.seq (m5.seq (m6.seq (m7.seq (m8.seq (m9.seq (R10.seq
    (m11.seq (m12.seq (m13.seq (m14.seq (m15.seq (m16.seq (R17.seq (m18.seq (m19.seq (m20.seq
    (R21.seq (m22.seq (m23.seq (m24.seq (R25.seq (m26.seq (m27.seq (m28.seq (R29.seq m30))))))))))))))))))))))))))))
  refine ⟨u30, hall.mono ?_, ?_,
    by rw [setReg_reg_ne _ _ (by omega), u29_k],
    by rw [hu30_u26 49 (by omega) (by omega) (by omega), hu26_u22 49 (by omega) (by omega) (by omega),
           hu22_u18 49 (by omega) (by omega) (by omega), hu18_u14 49 (by omega) (by omega) (by omega), hu14_49],
    by rw [hu30_u26 50 (by omega) (by omega) (by omega), hu26_u22 50 (by omega) (by omega) (by omega),
           hu22_u18 50 (by omega) (by omega) (by omega), setReg_reg_self],
    by rw [hu30_u26 51 (by omega) (by omega) (by omega), hu26_u22 51 (by omega) (by omega) (by omega), setReg_reg_self],
    by rw [hu30_u26 52 (by omega) (by omega) (by omega), setReg_reg_self],
    by rw [setReg_reg_self],
    fun r hr => by
      rw [hu30_u26 r (by omega) (by omega) (by omega), hu26_u22 r (by omega) (by omega) (by omega),
          hu22_u18 r (by omega) (by omega) (by omega), hu18_u14 r (by omega) (by omega) (by omega),
          hu14_pres r (by omega) (by omega) (by omega) (by omega)],
    by rw [setReg_arr, u29_a, setReg_arr, setReg_arr, setReg_arr, u25_a,
           setReg_arr, setReg_arr, setReg_arr, u21_a, setReg_arr, setReg_arr, setReg_arr, u17_a,
           setReg_arr, setReg_arr, setReg_arr, setReg_arr]
       change u11.arr = _
       rw [setReg_arr, u10_a, setReg_arr, setReg_arr, setReg_arr, setReg_arr]
       change u4.arr = _
       rw [setReg_arr, u3_a, setReg_arr, setReg_arr]⟩
  · exact le_trans
      (le_of_eq (by ring : _ = (50 * q D e + 15 * K₁ D + 15 * K₂ D e + 15 * Kh D e + 15 * bF e + 92) * iC V denseZi))
      (Nat.mul_le_mul_right _ (by omega))
  · -- Tape equality
    have hg_xor1 : bitsN 3 4 ++ (bitsN v (k + 4 * q D e + 1) ++ bitsN v z1) =
        IBC.serial v [Gt.xor (k + 4 * q D e + 1) z1] := by
      rw [IBC.serial, Kill.emit_val]; simp [gateBits_xor]
    have hg_and1 : bitsN 3 3 ++ (bitsN v k1 ++ bitsN v (k2 + 4 * q D e + 1)) =
        IBC.serial v [Gt.and k1 (k2 + 4 * q D e + 1)] := by
      rw [IBC.serial, Kill.emit_val]; simp [gateBits_and]
    have hser_app : ∀ a b : List SLC.Gt, IBC.serial v (a ++ b) = IBC.serial v a ++ IBC.serial v b := fun a b => by
      simp [IBC.serial, Kill.emit_val]
    have ho3 : u3.out = s.out ++ IBC.serial v (ltGt z0 z1 (posOffL D e) (q D e) lo k) := by
      simpa [u2, u1] using u3_out
    have ho5 : u5.out = u3.out ++ IBC.serial v [Gt.xor (k + 4 * q D e + 1) z1] := by
      change u4.out ++ _ = _; rw [setReg_out, hg_xor1]
    have ho10 : u10.out = u5.out ++ IBC.serial v (ltGt z0 z1 (posOffL D e) (q D e) hi k2) := by
      rw [u10_out]; dsimp only [u9, u8, u7, u6]; repeat rw [setReg_out]
    have ho12 : u12.out = u10.out ++ IBC.serial v [Gt.and k1 (k2 + 4 * q D e + 1)] := by
      change u11.out ++ _ = _; rw [setReg_out, hg_and1]
    have ho17 : u17.out = u12.out ++ IBC.serial v (parGt z0 z1 0 (K₁ D) x k4) := by
      rw [u17_out]; dsimp only [u16, u15, u14, u13]; repeat rw [setReg_out]
    have ho21 : u21.out = u17.out ++ IBC.serial v (parGt z0 z1 (K₁ D) (K₂ D e) rIdx k5) := by
      rw [u21_out]; dsimp only [u20, u19, u18]; repeat rw [setReg_out]
    have ho25 : u25.out = u21.out ++ IBC.serial v (parGt z0 z1 (K₁ D + K₂ D e) (Kh D e) hx k6) := by
      rw [u25_out]; dsimp only [u24, u23, u22]; repeat rw [setReg_out]
    have ho29 : u29.out = u25.out ++ IBC.serial v (parGt z0 z1 (K₁ D + K₂ D e + Kh D e) (bF e) mx k7) := by
      rw [u29_out]; dsimp only [u28, u27, u26]; repeat rw [setReg_out]
    rw [setReg_out, ho29, ho25, ho21, ho17, ho12, ho10, ho5, ho3]
    repeat rw [hser_app]
    repeat rw [List.append_assoc]

set_option maxHeartbeats 1000000 in
theorem denseRowEmit2P_spec (D e bi : ℕ) [NeZero D]
    (x acc1 acc2 hit k : ℕ) (s : IBC.St)
    (hL : DenseRegsLoaded D e bi s)
    (hxD : x < D) (hacc1 : acc1 < k) (hacc2 : acc2 < k) (hhit : hit < k)
    (hkB : k + denseStepLen D e ≤ nRawL D e + denseCircLen D e)
    (h32 : s.reg 32 = (x : ℤ)) (h34 : s.reg 34 = (acc1 : ℤ))
    (h35 : s.reg 35 = (acc2 : ℤ)) (h36 : s.reg 36 = (hit : ℤ))
    (h37 : s.reg 37 = ((k + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 +
      (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + (2 * bF e + 1) : ℕ) : ℤ))
    (h49 : s.reg 49 = ((k + (4 * q D e + 2) + 1 + (4 * q D e + 2) : ℕ) : ℤ))
    (h50 : s.reg 50 = ((k + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + 2 * K₁ D : ℕ) : ℤ))
    (h51 : s.reg 51 = ((k + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + 2 * K₂ D e : ℕ) : ℤ))
    (h52 : s.reg 52 = ((k + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + 2 * Kh D e : ℕ) : ℤ))
    (h53 : s.reg 53 = ((k + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e : ℕ) : ℤ)) :
    let V := denseV D e bi
    let v := denseWidthL D e
    let z0 := nRawL D e
    let z1 := nRawL D e + 1
    let wSel1 := k + (4 * q D e + 2) + 1 + (4 * q D e + 2)
    let wPLab := wSel1 + 1 + 2 * K₁ D
    let wPR := wSel1 + 1 + (2 * K₁ D + 1) + 2 * K₂ D e
    let wPH := wSel1 + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + 2 * Kh D e
    let wPM := wSel1 + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e
    let k8 := wPM + 1
    let k9 := k8 + 5
    let wEqL := k9 + 2 * K₁ D
    let k10 := k9 + 2 * K₁ D + 1
    ∃ s', Runs denseRowEmit2P s s' ((15 * K₁ D + 60) * iC V denseZi) ∧
      s'.out = s.out ++ IBC.serial v
        ([ Gt.xor wPR wPH, Gt.xor k8 wPM, Gt.xor wPLab (k8 + 1), Gt.and wSel1 (k8 + 2), Gt.xor acc1 (k8 + 3) ] ++
         eqGt z0 z1 (posLabL D e) (K₁ D) x k9 ++
         [ Gt.xor hit wEqL, Gt.and wEqL (k8 + 1), Gt.xor acc2 (k10 + 1) ]) ∧
      s'.reg 32 = ((x + 1 : ℕ) : ℤ) ∧
      s'.reg 34 = ((k + newAcc1Off D e : ℕ) : ℤ) ∧
      s'.reg 35 = ((k + newAcc2Off D e : ℕ) : ℤ) ∧
      s'.reg 36 = ((k + newHitOff D e : ℕ) : ℤ) ∧
      s'.reg 37 = ((k + denseStepLen D e : ℕ) : ℤ) ∧
      (∀ r, (r ≤ 31 ∨ r = 33) → s'.reg r = s.reg r) ∧
      s'.arr = s.arr := by
  set V := denseV D e bi
  set v := denseWidthL D e
  set z0 := nRawL D e
  set z1 := nRawL D e + 1
  set wSel1 := k + (4 * q D e + 2) + 1 + (4 * q D e + 2)
  set wPLab := wSel1 + 1 + 2 * K₁ D
  set wPR := wSel1 + 1 + (2 * K₁ D + 1) + 2 * K₂ D e
  set wPH := wSel1 + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + 2 * Kh D e
  set wPM := wSel1 + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e
  set k8 := wPM + 1
  set k9 := k8 + 5
  set wEqL := k9 + 2 * K₁ D
  set k10 := k9 + 2 * K₁ D + 1
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hV_ge := denseV_ge D e bi
  have ⟨hv3, hvFit⟩ := denseWidthL_props D e
  change nRawL D e + denseCircLen D e < 2 ^ v at hvFit
  have hv_le_V : v ≤ V := by dsimp only [v, V]; omega
  have hvV : v < 2 ^ V := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hv2V : 2 ^ v ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hstep_def : denseStepLen D e = 8 * q D e + 4 * K₁ D + 2 * K₂ D e + 2 * Kh D e + 2 * bF e + 19 := rfl
  have hcl13 : 13 ≤ denseCircLen D e := by unfold denseCircLen; omega
  have hkEnd : k10 + 3 = k + denseStepLen D e := by omega
  have hk_new1 : k8 + 4 = k + newAcc1Off D e := by unfold newAcc1Off pRecOff; omega
  have hk_newH : k10 = k + newHitOff D e := by unfold newHitOff pRecOff; omega
  have hk_new2 : k10 + 2 = k + newAcc2Off D e := by unfold newAcc2Off pRecOff; omega
  have hwireV : ∀ w, w ≤ k + denseStepLen D e → w < 2 ^ V := fun w hw => lt_of_lt_of_le (by omega : w < 2 ^ v) hv2V
  have hz0V : z0 < 2 ^ V := lt_of_lt_of_le (by dsimp only [z0]; omega : z0 < 2 ^ v) hv2V
  have hz1V : z1 < 2 ^ V := lt_of_lt_of_le (by dsimp only [z1]; omega : z1 < 2 ^ v) hv2V
  have h1V : (1 : ℤ).natAbs < 2 ^ V := by simpa using Nat.one_lt_two_pow (by omega : V ≠ 0)
  have h4V : 4 < 2 ^ V := lt_of_lt_of_le (by norm_num : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3V : 3 < 2 ^ V := by omega
  have hD_ltV : D < 2 ^ V := D_lt_two_pow_denseV D e bi
  have hK1V : K₁ D < 2 ^ V := lt_two_pow_denseV Nat.lt_two_pow_self (by have := denseV_ge_bi D e bi; unfold K₁; omega)
  have hposLab_lt : posLabL D e + K₁ D < 2 ^ v := by
    have : posLabL D e + K₁ D ≤ nRawL D e := by unfold posLabL nRawL; omega
    omega
  have hZlist : ∀ (l : List ℕ), (∀ r ∈ l, r < 80) → ∀ r ∈ l, r < 2 ^ denseZi :=
    fun l hl r hr => hZ r (hl r hr)
  have h37' : s.reg 37 = (k8 : ℤ) := h37
  have h49' : s.reg 49 = (wSel1 : ℤ) := h49
  have h50' : s.reg 50 = (wPLab : ℤ) := h50
  have h51' : s.reg 51 = (wPR : ℤ) := h51
  have h52' : s.reg 52 = (wPH : ℤ) := h52
  have h53' : s.reg 53 = (wPM : ℤ) := h53
  -- 5 gates of gCombine
  have q1 := emitGateRR_runs (V := V) 11 4 51 52 v wPR wPH s
    (by omega) hv_le_V hvV h4V (hwireV _ (by omega)) (hwireV _ (by omega)) (hZ 11 (by omega)) (hZ 51 (by omega)) (hZ 52 (by omega))
    hL.r11 h51' h52'
  set u1 := { s with out := s.out ++ (bitsN 3 4 ++ (bitsN v wPR ++ bitsN v wPH)) }
  have q2 := mov_rr' (V := V) 55 37 u1 (k8 : ℤ) h37' (hZ 55 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u2 := u1.setReg 55 (k8 : ℤ)
  have q3 := op_ri' (V := V) .add 37 37 1 u2 ((k8 + 1 : ℕ) : ℤ)
    (by show u2.reg 37 + 1 = _; rw [setReg_reg_ne _ _ (by omega)]; change s.reg 37 + 1 = _; rw [h37']; push_cast; rfl)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega)]; change (s.reg 37).natAbs < _; rw [h37']; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u3 := u2.setReg 37 ((k8 + 1 : ℕ) : ℤ)
  have q4 := emitGateRR_runs (V := V) 11 4 55 53 v k8 wPM u3
    (by omega) hv_le_V hvV h4V (hwireV _ (by omega)) (hwireV _ (by omega)) (hZ 11 (by omega)) (hZ 55 (by omega)) (hZ 53 (by omega))
    (by dsimp only [u3, u2]; peel_setReg; exact hL.r11)
    (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
    (by dsimp only [u3, u2]; peel_setReg; exact h53')
  set u4 := { u3 with out := u3.out ++ (bitsN 3 4 ++ (bitsN v k8 ++ bitsN v wPM)) }
  have q5 := mov_rr' (V := V) 53 37 u4 ((k8 + 1 : ℕ) : ℤ) (by change u3.reg 37 = _; rw [setReg_reg_self])
    (hZ 53 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u5 := u4.setReg 53 ((k8 + 1 : ℕ) : ℤ)
  have q6 := op_ri' (V := V) .add 37 37 1 u5 ((k8 + 2 : ℕ) : ℤ)
    (by show u5.reg 37 + 1 = _; rw [setReg_reg_ne _ _ (by omega)]; change u3.reg 37 + 1 = _; rw [setReg_reg_self]; push_cast; rfl)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega)]; change (u3.reg 37).natAbs < _; rw [setReg_reg_self]; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u6 := u5.setReg 37 ((k8 + 2 : ℕ) : ℤ)
  have q7 := emitGateRR_runs (V := V) 11 4 50 53 v wPLab (k8 + 1) u6
    (by omega) hv_le_V hvV h4V (hwireV _ (by omega)) (hwireV _ (by omega)) (hZ 11 (by omega)) (hZ 50 (by omega)) (hZ 53 (by omega))
    (by dsimp only [u6, u5, u4, u3, u2, u1]; peel_setReg; exact hL.r11)
    (by dsimp only [u6, u5, u4, u3, u2, u1]; peel_setReg; exact h50')
    (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
  set u7 := { u6 with out := u6.out ++ (bitsN 3 4 ++ (bitsN v wPLab ++ bitsN v (k8 + 1))) }
  have q8 := mov_rr' (V := V) 55 37 u7 ((k8 + 2 : ℕ) : ℤ) (by change u6.reg 37 = _; rw [setReg_reg_self])
    (hZ 55 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u8 := u7.setReg 55 ((k8 + 2 : ℕ) : ℤ)
  have q9 := op_ri' (V := V) .add 37 37 1 u8 ((k8 + 3 : ℕ) : ℤ)
    (by show u8.reg 37 + 1 = _; rw [setReg_reg_ne _ _ (by omega)]; change u6.reg 37 + 1 = _; rw [setReg_reg_self]; push_cast; rfl)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega)]; change (u6.reg 37).natAbs < _; rw [setReg_reg_self]; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u9 := u8.setReg 37 ((k8 + 3 : ℕ) : ℤ)
  have q10 := emitGateRR_runs (V := V) 11 3 49 55 v wSel1 (k8 + 2) u9
    (by omega) hv_le_V hvV h3V (hwireV _ (by omega)) (hwireV _ (by omega)) (hZ 11 (by omega)) (hZ 49 (by omega)) (hZ 55 (by omega))
    (by dsimp only [u9, u8, u7, u6, u5, u4, u3, u2, u1]; peel_setReg; exact hL.r11)
    (by dsimp only [u9, u8, u7, u6, u5, u4, u3, u2, u1]; peel_setReg; exact h49')
    (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
  set u10 := { u9 with out := u9.out ++ (bitsN 3 3 ++ (bitsN v wSel1 ++ bitsN v (k8 + 2))) }
  have q11 := mov_rr' (V := V) 55 37 u10 ((k8 + 3 : ℕ) : ℤ) (by change u9.reg 37 = _; rw [setReg_reg_self])
    (hZ 55 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u11 := u10.setReg 55 ((k8 + 3 : ℕ) : ℤ)
  have q12 := op_ri' (V := V) .add 37 37 1 u11 ((k8 + 4 : ℕ) : ℤ)
    (by show u11.reg 37 + 1 = _; rw [setReg_reg_ne _ _ (by omega)]; change u9.reg 37 + 1 = _; rw [setReg_reg_self]; push_cast; rfl)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega)]; change (u9.reg 37).natAbs < _; rw [setReg_reg_self]; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u12 := u11.setReg 37 ((k8 + 4 : ℕ) : ℤ)
  have hu12_pres : ∀ r, r ≤ 59 → r ≠ 37 → r ≠ 53 → r ≠ 55 → u12.reg r = s.reg r := fun r h1 h2 h3 h4 => by
    dsimp only [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]; peel_setReg
  have hu12_53 : u12.reg 53 = ((k8 + 1 : ℕ) : ℤ) := by
    dsimp only [u12, u11, u10, u9, u8, u7, u6, u5]; peel_setReg
  have q13 := emitGateRR_runs (V := V) 11 4 34 55 v acc1 (k8 + 3) u12
    (by omega) hv_le_V hvV h4V (hwireV _ (by omega)) (hwireV _ (by omega)) (hZ 11 (by omega)) (hZ 34 (by omega)) (hZ 55 (by omega))
    (by rw [hu12_pres 11 (by omega) (by omega) (by omega) (by omega), hL.r11])
    (by rw [hu12_pres 34 (by omega) (by omega) (by omega) (by omega), h34])
    (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
  set u13 := { u12 with out := u12.out ++ (bitsN 3 4 ++ (bitsN v acc1 ++ bitsN v (k8 + 3))) }
  have q14 := mov_rr' (V := V) 34 37 u13 ((k8 + 4 : ℕ) : ℤ) (by change u12.reg 37 = _; rw [setReg_reg_self])
    (hZ 34 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u14 := u13.setReg 34 ((k8 + 4 : ℕ) : ℤ)
  have q15 := op_ri' (V := V) .add 37 37 1 u14 (k9 : ℤ)
    (by show u14.reg 37 + 1 = _; rw [setReg_reg_ne _ _ (by omega)]; change u12.reg 37 + 1 = _; rw [setReg_reg_self]; dsimp only [k9]; push_cast; ring)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega)]; change (u12.reg 37).natAbs < _; rw [setReg_reg_self]; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u15 := u14.setReg 37 (k9 : ℤ)
  -- eqGt(posLab, K1, x)
  have q16 := mov_rr' (V := V) 60 15 u15 (posLabL D e : ℤ)
    (by dsimp only [u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]; peel_setReg; exact hL.r15)
    (hZ 60 (by omega)) (hZ 15 (by omega)) (natAbs_lt (lt_of_lt_of_le (by omega : posLabL D e < 2 ^ v) hv2V))
  set u16 := u15.setReg 60 (posLabL D e : ℤ)
  have q17 := mov_rr' (V := V) 61 32 u16 (x : ℤ)
    (by dsimp only [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]; peel_setReg; exact h32)
    (hZ 61 (by omega)) (hZ 32 (by omega)) (natAbs_lt (by omega))
  set u17 := u16.setReg 61 (x : ℤ)
  obtain ⟨u18, R18, u18_out, u18_k, u18_fr, u18_a⟩ :=
    emitEqP_spec 11 12 13 60 3 61 37 62 63 64
      v z0 z1 (posLabL D e) (K₁ D) x k9 V denseZi u17
      (denseEmit_nodup_par 3 (by simp)) (hZlist _ (by decide)) (by omega) hv_le_V hvV
      hz0V hz1V (lt_of_lt_of_le hposLab_lt hv2V) hK1V (lt_trans hxD hD_ltV) (hwireV _ (by omega))
      (by dsimp only [u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]; peel_setReg; exact hL.r11)
      (by dsimp only [u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]; peel_setReg; exact hL.r12)
      (by dsimp only [u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]; peel_setReg; exact hL.r13)
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
      (by dsimp only [u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]; peel_setReg; exact hL.r3)
      (by rw [setReg_reg_self])
      (by dsimp only [u17, u16]; peel_setReg)
  have hu18_u15 : ∀ r, r ≤ 59 → r ≠ 37 → u18.reg r = u15.reg r := fun r h1 h2 => by
    rw [u18_fr r (by omega) (by omega) h2 (by omega) (by omega) (by omega),
        setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega)]
  have q19 := op_ri' (V := V) .sub 54 37 1 u18 (wEqL : ℤ)
    (by show u18.reg 37 - 1 = _; rw [u18_k]; dsimp only [wEqL]; omega)
    (hZ 54 (by omega)) (hZ 37 (by omega))
    (by rw [u18_k]; exact natAbs_lt (hwireV _ (by omega))) h1V (natAbs_lt (hwireV _ (by omega)))
  set u19 := u18.setReg 54 (wEqL : ℤ)
  -- gTail: 3 gates
  have q20 := emitGateRR_runs (V := V) 11 4 36 54 v hit wEqL u19
    (by omega) hv_le_V hvV h4V (hwireV _ (by omega)) (hwireV _ (by omega)) (hZ 11 (by omega)) (hZ 36 (by omega)) (hZ 54 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), hu18_u15 11 (by omega) (by omega)]; dsimp only [u15, u14, u13]; peel_setReg; exact hL.r11)
    (by rw [setReg_reg_ne _ _ (by omega), hu18_u15 36 (by omega) (by omega)]; dsimp only [u15, u14, u13]; peel_setReg; exact h36)
    (by rw [setReg_reg_self])
  set u20 := { u19 with out := u19.out ++ (bitsN 3 4 ++ (bitsN v hit ++ bitsN v wEqL)) }
  have hu20_37 : u20.reg 37 = (k10 : ℤ) := by
    change u19.reg 37 = _; rw [setReg_reg_ne _ _ (by omega), u18_k]
  have q21 := mov_rr' (V := V) 36 37 u20 (k10 : ℤ) hu20_37 (hZ 36 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u21 := u20.setReg 36 (k10 : ℤ)
  have q22 := op_ri' (V := V) .add 37 37 1 u21 ((k10 + 1 : ℕ) : ℤ)
    (by show u21.reg 37 + 1 = _; rw [setReg_reg_ne _ _ (by omega), hu20_37]; push_cast; rfl)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), hu20_37]; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u22 := u21.setReg 37 ((k10 + 1 : ℕ) : ℤ)
  have q23 := emitGateRR_runs (V := V) 11 3 54 53 v wEqL (k8 + 1) u22
    (by omega) hv_le_V hvV h3V (hwireV _ (by omega)) (hwireV _ (by omega)) (hZ 11 (by omega)) (hZ 54 (by omega)) (hZ 53 (by omega))
    (by dsimp only [u22, u21, u20, u19]; peel_setReg; rw [hu18_u15 11 (by omega) (by omega)]; dsimp only [u15, u14, u13]; peel_setReg; exact hL.r11)
    (by dsimp only [u22, u21, u20, u19]; peel_setReg)
    (by dsimp only [u22, u21, u20, u19]; peel_setReg; rw [hu18_u15 53 (by omega) (by omega)]; dsimp only [u15, u14, u13]; peel_setReg)
  set u23 := { u22 with out := u22.out ++ (bitsN 3 3 ++ (bitsN v wEqL ++ bitsN v (k8 + 1))) }
  have q24 := mov_rr' (V := V) 55 37 u23 ((k10 + 1 : ℕ) : ℤ) (by change u22.reg 37 = _; rw [setReg_reg_self])
    (hZ 55 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u24 := u23.setReg 55 ((k10 + 1 : ℕ) : ℤ)
  have q25 := op_ri' (V := V) .add 37 37 1 u24 ((k10 + 2 : ℕ) : ℤ)
    (by show u24.reg 37 + 1 = _; rw [setReg_reg_ne _ _ (by omega)]; change u22.reg 37 + 1 = _; rw [setReg_reg_self]; push_cast; rfl)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega)]; change (u22.reg 37).natAbs < _; rw [setReg_reg_self]; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u25 := u24.setReg 37 ((k10 + 2 : ℕ) : ℤ)
  have q26 := emitGateRR_runs (V := V) 11 4 35 55 v acc2 (k10 + 1) u25
    (by omega) hv_le_V hvV h4V (hwireV _ (by omega)) (hwireV _ (by omega)) (hZ 11 (by omega)) (hZ 35 (by omega)) (hZ 55 (by omega))
    (by dsimp only [u25, u24, u23, u22, u21, u20, u19]; peel_setReg; rw [hu18_u15 11 (by omega) (by omega)]; dsimp only [u15, u14, u13]; peel_setReg; exact hL.r11)
    (by dsimp only [u25, u24, u23, u22, u21, u20, u19]; peel_setReg; rw [hu18_u15 35 (by omega) (by omega)]; dsimp only [u15, u14, u13]; peel_setReg; exact h35)
    (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self])
  set u26 := { u25 with out := u25.out ++ (bitsN 3 4 ++ (bitsN v acc2 ++ bitsN v (k10 + 1))) }
  have q27 := mov_rr' (V := V) 35 37 u26 ((k10 + 2 : ℕ) : ℤ) (by change u25.reg 37 = _; rw [setReg_reg_self])
    (hZ 35 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u27 := u26.setReg 35 ((k10 + 2 : ℕ) : ℤ)
  have q28 := op_ri' (V := V) .add 37 37 1 u27 ((k + denseStepLen D e : ℕ) : ℤ)
    (by show u27.reg 37 + 1 = _; rw [setReg_reg_ne _ _ (by omega)]; change u25.reg 37 + 1 = _; rw [setReg_reg_self, ← hkEnd]; push_cast; ring)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega)]; change (u25.reg 37).natAbs < _; rw [setReg_reg_self]; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u28 := u27.setReg 37 ((k + denseStepLen D e : ℕ) : ℤ)
  have hu28_pres : ∀ r, (r ≤ 33) → u28.reg r = s.reg r := fun r hr => by
    dsimp only [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19]; peel_setReg
    rw [hu18_u15 r (by omega) (by omega)]
    dsimp only [u15, u14, u13]; peel_setReg
  have q29 := op_ri' (V := V) .add 32 32 1 u28 ((x + 1 : ℕ) : ℤ)
    (by show u28.reg 32 + 1 = _; rw [hu28_pres 32 (by omega), h32]; push_cast; rfl)
    (hZ 32 (by omega)) (hZ 32 (by omega))
    (by rw [hu28_pres 32 (by omega), h32]; exact natAbs_lt (by omega))
    h1V (natAbs_lt (by omega))
  set u29 := u28.setReg 32 ((x + 1 : ℕ) : ℤ)
  have hall := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq (q8.seq (q9.seq (q10.seq
    (q11.seq (q12.seq (q13.seq (q14.seq (q15.seq (q16.seq (q17.seq (R18.seq (q19.seq (q20.seq
    (q21.seq (q22.seq (q23.seq (q24.seq (q25.seq (q26.seq (q27.seq (q28.seq q29)))))))))))))))))))))))))))
  refine ⟨u29, hall.mono ?_, ?_,
    by rw [setReg_reg_self],
    by dsimp only [u29, u28, u27, u26, u25, u24, u23, u22, u21, u20, u19]; peel_setReg
       rw [hu18_u15 34 (by omega) (by omega)]
       dsimp only [u15, u14]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self, hk_new1],
    by dsimp only [u29, u28, u27]; peel_setReg; rw [hk_new2],
    by dsimp only [u29, u28, u27]; peel_setReg
       change u25.reg 36 = _; dsimp only [u25, u24]; peel_setReg
       change u22.reg 36 = _; dsimp only [u22, u21]; rw [setReg_reg_ne _ _ (by omega), setReg_reg_self, hk_newH],
    by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self],
    fun r hr => by rw [setReg_reg_ne _ _ (by omega), hu28_pres r (by omega)],
    by rw [setReg_arr, setReg_arr, setReg_arr]
       change u25.arr = _; rw [setReg_arr, setReg_arr]
       change u22.arr = _; rw [setReg_arr, setReg_arr]
       change u19.arr = _; rw [setReg_arr, u18_a, setReg_arr, setReg_arr, setReg_arr, setReg_arr]
       change u12.arr = _; rw [setReg_arr, setReg_arr]
       change u9.arr = _; rw [setReg_arr, setReg_arr]
       change u6.arr = _; rw [setReg_arr, setReg_arr]
       change u3.arr = _; rw [setReg_arr, setReg_arr]⟩
  · exact le_trans
      (le_of_eq (by ring : _ = (15 * K₁ D + 52) * iC V denseZi))
      (Nat.mul_le_mul_right _ (by omega))
  · have hser_app : ∀ a b : List SLC.Gt, IBC.serial v (a ++ b) = IBC.serial v a ++ IBC.serial v b := fun a b => by
      simp [IBC.serial, Kill.emit_val]
    have hser_xor : ∀ a b, bitsN 3 4 ++ (bitsN v a ++ bitsN v b) = IBC.serial v [Gt.xor a b] := fun a b => by
      rw [IBC.serial, Kill.emit_val]; simp [gateBits_xor]
    have hser_and : ∀ a b, bitsN 3 3 ++ (bitsN v a ++ bitsN v b) = IBC.serial v [Gt.and a b] := fun a b => by
      rw [IBC.serial, Kill.emit_val]; simp [gateBits_and]
    have ho18 : u18.out = u13.out ++ IBC.serial v (eqGt z0 z1 (posLabL D e) (K₁ D) x k9) := by
      rw [u18_out]; dsimp only [u17, u16, u15, u14]; repeat rw [setReg_out]
    have ho13 : u13.out = u10.out ++ IBC.serial v [Gt.xor acc1 (k8 + 3)] := by
      change u12.out ++ _ = _; dsimp only [u12, u11]; (repeat rw [setReg_out]); rw [hser_xor]
    have ho10 : u10.out = u7.out ++ IBC.serial v [Gt.and wSel1 (k8 + 2)] := by
      change u9.out ++ _ = _; dsimp only [u9, u8]; (repeat rw [setReg_out]); rw [hser_and]
    have ho7 : u7.out = u4.out ++ IBC.serial v [Gt.xor wPLab (k8 + 1)] := by
      change u6.out ++ _ = _; dsimp only [u6, u5]; (repeat rw [setReg_out]); rw [hser_xor]
    have ho4 : u4.out = u1.out ++ IBC.serial v [Gt.xor k8 wPM] := by
      change u3.out ++ _ = _; dsimp only [u3, u2]; (repeat rw [setReg_out]); rw [hser_xor]
    have ho1 : u1.out = s.out ++ IBC.serial v [Gt.xor wPR wPH] := by
      change s.out ++ _ = _; rw [hser_xor]
    have ho20 : u20.out = u18.out ++ IBC.serial v [Gt.xor hit wEqL] := by
      change u19.out ++ _ = _; rw [setReg_out, hser_xor]
    have ho23 : u23.out = u20.out ++ IBC.serial v [Gt.and wEqL (k8 + 1)] := by
      change u22.out ++ _ = _; dsimp only [u22, u21]; (repeat rw [setReg_out]); rw [hser_and]
    have ho26 : u26.out = u23.out ++ IBC.serial v [Gt.xor acc2 (k10 + 1)] := by
      change u25.out ++ _ = _; dsimp only [u25, u24]; (repeat rw [setReg_out]); rw [hser_xor]
    dsimp only [u29, u28, u27]; repeat rw [setReg_out]
    rw [ho26, ho23, ho20, ho18, ho13, ho10, ho7, ho4, ho1]
    rw [hser_app, hser_app]
    simp only [IBC.serial, Kill.emit_val, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, wPR, wPH, wPM, wPLab, k8, k9, wEqL, k10]

end RowEmit

/-! ### 3. Prologue, epilogue, full program `denseGenProg`, and unified Corollary D.2 -/

section FullGen

/-- Emits the 5 prologue constant gates `[const 0, const 1, const 0, const 0, const 0]` and
initializes loop state registers `32..37` to `(x=0, cum=0, acc1=nRaw+2, acc2=nRaw+3, hit=nRaw+4, k=nRaw+5)`. -/
def densePrologueP : Prog :=
  .seq (emitConstP 11 0)
  (.seq (emitConstP 11 1)
  (.seq (emitConstP 11 0)
  (.seq (emitConstP 11 0)
  (.seq (emitConstP 11 0)
  (.seq (.ins (.mov (.reg 32) (.imm 0)))
  (.seq (.ins (.mov (.reg 33) (.imm 0)))
  (.seq (.ins (.op .add (.reg 34) (.reg 10) (.imm 2)))
  (.seq (.ins (.op .add (.reg 35) (.reg 10) (.imm 3)))
  (.seq (.ins (.op .add (.reg 36) (.reg 10) (.imm 4)))
        (.ins (.op .add (.reg 37) (.reg 10) (.imm 5))))))))))))

/-- Emits the 8 epilogue gates `denseEpilogueGates D e (nRawL D e) (posTagL D e) (valid D e y) D`. -/
def denseEpilogueP : Prog :=
  .seq (.ite (.reg 31)
         (.ins (.mov (.reg 55) (.reg 13)))
         (.ins (.mov (.reg 55) (.reg 12))))
  -- 0: Gt.xor hit z1 (at kEnd)
  (.seq (emitGateRR 11 4 36 13)
  (.seq (.ins (.mov (.reg 48) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  -- 1: Gt.and kEnd pRec0Wire (at kEnd + 1)
  (.seq (emitGateRR 11 3 48 27)
  (.seq (.ins (.mov (.reg 49) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  -- 2: Gt.xor acc2 (kEnd + 1) (at kEnd + 2)
  (.seq (emitGateRR 11 4 35 49)
  (.seq (.ins (.mov (.reg 50) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  -- 3: Gt.and acc1 vdSel (at kEnd + 3)
  (.seq (emitGateRR 11 3 34 55)
  (.seq (.ins (.mov (.reg 51) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  -- 4: Gt.xor posTag z1 (at kEnd + 4)
  (.seq (emitGateRR 11 4 14 13)
  (.seq (.ins (.mov (.reg 52) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  -- 5: Gt.and (kEnd + 4) (kEnd + 3) (at kEnd + 5)
  (.seq (emitGateRR 11 3 52 51)
  (.seq (.ins (.mov (.reg 53) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  -- 6: Gt.and posTag (kEnd + 2) (at kEnd + 6)
  (.seq (emitGateRR 11 3 14 50)
  (.seq (.ins (.mov (.reg 54) (.reg 37)))
  (.seq (.ins (.op .add (.reg 37) (.reg 37) (.imm 1)))
  -- 7: Gt.xor (kEnd + 5) (kEnd + 6) (at kEnd + 7)
        (emitGateRR 11 4 53 54))))))))))))))))))))))

/-- **Fixed indexed bit-cost generator program** emitting `IBC.serial (denseWidthL D e) (denseCircL D e y)`
from `denseIn D e bi y`. -/
def denseGenProg : Prog :=
  .seq denseInitP
  (.seq denseRootTabsP
  (.seq denseSumP
  (.seq densePrologueP
  (.seq (.rep (.reg 0) (.seq denseRowCompP denseRowEmitP))
        denseEpilogueP))))

theorem densePrologueP_spec (D e bi : ℕ) [NeZero D] (s : IBC.St)
    (hL : DenseRegsLoaded D e bi s) :
    let V := denseV D e bi
    ∃ s', Runs densePrologueP s s' (25 * iC V denseZi) ∧
      DenseRegsLoaded D e bi s' ∧
      s'.reg 31 = s.reg 31 ∧
      s'.reg 32 = 0 ∧ s'.reg 33 = 0 ∧
      s'.reg 34 = ((nRawL D e + 2 : ℕ) : ℤ) ∧
      s'.reg 35 = ((nRawL D e + 3 : ℕ) : ℤ) ∧
      s'.reg 36 = ((nRawL D e + 4 : ℕ) : ℤ) ∧
      s'.reg 37 = ((nRawL D e + 5 : ℕ) : ℤ) ∧
      s'.arr = s.arr ∧
      s'.out = s.out ++ IBC.serial (denseWidthL D e)
        [Gt.const 0, Gt.const 1, Gt.const 0, Gt.const 0, Gt.const 0] := by
  set V := denseV D e bi
  set v := denseWidthL D e
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hV_ge := denseV_ge D e bi
  have ⟨hv3, hvFit⟩ := denseWidthL_props D e
  change nRawL D e + denseCircLen D e < 2 ^ v at hvFit
  have hv_le_V : v ≤ V := by dsimp only [v, V]; omega
  have hvV : v < 2 ^ V := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hv2V : 2 ^ v ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h0V : (0 : ℤ).natAbs < 2 ^ V := by simp
  have h1V : (1 : ℕ) < 2 ^ V := Nat.one_lt_two_pow (by omega)
  have h5V : ∀ n, n ≤ 5 → n < 2 ^ V := fun n hn =>
    lt_of_le_of_lt hn (lt_of_lt_of_le (by norm_num : 5 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hwire : ∀ n, n ≤ 5 → nRawL D e + n < 2 ^ V := fun n hn => by
    have : 5 ≤ denseCircLen D e := by unfold denseCircLen; omega
    exact lt_of_lt_of_le (by omega : nRawL D e + n < 2 ^ v) hv2V
  have r1 := emitConstP_runs (V := V) 11 0 v s (by omega) hv_le_V hvV (by omega) (hZ 11 (by omega)) hL.r11
  set u1 := { s with out := s.out ++ (bitsN 3 0 ++ (bitsN v 0 ++ bitsN v 0)) }
  have r2 := emitConstP_runs (V := V) 11 1 v u1 (by omega) hv_le_V hvV h1V (hZ 11 (by omega)) hL.r11
  set u2 := { u1 with out := u1.out ++ (bitsN 3 1 ++ (bitsN v 0 ++ bitsN v 0)) }
  have r3 := emitConstP_runs (V := V) 11 0 v u2 (by omega) hv_le_V hvV (by omega) (hZ 11 (by omega)) hL.r11
  set u3 := { u2 with out := u2.out ++ (bitsN 3 0 ++ (bitsN v 0 ++ bitsN v 0)) }
  have r4 := emitConstP_runs (V := V) 11 0 v u3 (by omega) hv_le_V hvV (by omega) (hZ 11 (by omega)) hL.r11
  set u4 := { u3 with out := u3.out ++ (bitsN 3 0 ++ (bitsN v 0 ++ bitsN v 0)) }
  have r5 := emitConstP_runs (V := V) 11 0 v u4 (by omega) hv_le_V hvV (by omega) (hZ 11 (by omega)) hL.r11
  set u5 := { u4 with out := u4.out ++ (bitsN 3 0 ++ (bitsN v 0 ++ bitsN v 0)) }
  have r6 := mov_ri' (V := V) 32 0 u5 (hZ 32 (by omega)) h0V
  set u6 := u5.setReg 32 0
  have r7 := mov_ri' (V := V) 33 0 u6 (hZ 33 (by omega)) h0V
  set u7 := u6.setReg 33 0
  have r8 := op_ri' (V := V) .add 34 10 2 u7 ((nRawL D e + 2 : ℕ) : ℤ)
    (by show u7.reg 10 + 2 = _; dsimp only [u7, u6]; peel_setReg; change s.reg 10 + 2 = _; rw [hL.r10]; push_cast; rfl)
    (hZ 34 (by omega)) (hZ 10 (by omega))
    (by dsimp only [u7, u6]; peel_setReg; change (s.reg 10).natAbs < _; rw [hL.r10]; exact natAbs_lt (hwire 0 (by omega)))
    (h5V 2 (by omega)) (natAbs_lt (hwire 2 (by omega)))
  set u8 := u7.setReg 34 ((nRawL D e + 2 : ℕ) : ℤ)
  have r9 := op_ri' (V := V) .add 35 10 3 u8 ((nRawL D e + 3 : ℕ) : ℤ)
    (by show u8.reg 10 + 3 = _; dsimp only [u8, u7, u6]; peel_setReg; change s.reg 10 + 3 = _; rw [hL.r10]; push_cast; rfl)
    (hZ 35 (by omega)) (hZ 10 (by omega))
    (by dsimp only [u8, u7, u6]; peel_setReg; change (s.reg 10).natAbs < _; rw [hL.r10]; exact natAbs_lt (hwire 0 (by omega)))
    (h5V 3 (by omega)) (natAbs_lt (hwire 3 (by omega)))
  set u9 := u8.setReg 35 ((nRawL D e + 3 : ℕ) : ℤ)
  have r10 := op_ri' (V := V) .add 36 10 4 u9 ((nRawL D e + 4 : ℕ) : ℤ)
    (by show u9.reg 10 + 4 = _; dsimp only [u9, u8, u7, u6]; peel_setReg; change s.reg 10 + 4 = _; rw [hL.r10]; push_cast; rfl)
    (hZ 36 (by omega)) (hZ 10 (by omega))
    (by dsimp only [u9, u8, u7, u6]; peel_setReg; change (s.reg 10).natAbs < _; rw [hL.r10]; exact natAbs_lt (hwire 0 (by omega)))
    (h5V 4 (by omega)) (natAbs_lt (hwire 4 (by omega)))
  set u10 := u9.setReg 36 ((nRawL D e + 4 : ℕ) : ℤ)
  have r11 := op_ri' (V := V) .add 37 10 5 u10 ((nRawL D e + 5 : ℕ) : ℤ)
    (by show u10.reg 10 + 5 = _; dsimp only [u10, u9, u8, u7, u6]; peel_setReg; change s.reg 10 + 5 = _; rw [hL.r10]; push_cast; rfl)
    (hZ 37 (by omega)) (hZ 10 (by omega))
    (by dsimp only [u10, u9, u8, u7, u6]; peel_setReg; change (s.reg 10).natAbs < _; rw [hL.r10]; exact natAbs_lt (hwire 0 (by omega)))
    (h5V 5 (by omega)) (natAbs_lt (hwire 5 (by omega)))
  set u11 := u10.setReg 37 ((nRawL D e + 5 : ℕ) : ℤ)
  have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq (r10.seq r11)))))))))
  refine ⟨u11, hall.mono (by omega),
    hL.of_frame (fun r hr => by dsimp only [u11, u10, u9, u8, u7, u6]; peel_setReg),
    by dsimp only [u11, u10, u9, u8, u7, u6]; peel_setReg,
    by dsimp only [u11, u10, u9, u8, u7, u6]; peel_setReg,
    by dsimp only [u11, u10, u9, u8, u7]; peel_setReg,
    by dsimp only [u11, u10, u9, u8]; peel_setReg,
    by dsimp only [u11, u10, u9]; peel_setReg,
    by dsimp only [u11, u10]; peel_setReg,
    by rw [setReg_reg_self],
    by dsimp only [u11, u10, u9, u8, u7, u6]; (repeat rw [setReg_arr]), ?_⟩
  dsimp only [u11, u10, u9, u8, u7, u6]; repeat rw [setReg_out]
  rw [IBC.serial, Kill.emit_val]
  change ((((s.out ++ _) ++ _) ++ _) ++ _) ++ _ = _
  rw [← gateBits_const0, ← gateBits_const1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

set_option maxHeartbeats 800000 in
theorem denseEpilogueP_spec (D e bi : ℕ) [NeZero D] (y : Fin D → QC)
    (hb : ∀ z, Bd (2 ^ bi) 2 (y z)) (s : IBC.St)
    (hL : DenseRegsLoaded D e bi s)
    (h31 : s.reg 31 = (totInt bi y : ℤ))
    (h34 : s.reg 34 = (finalAcc1 D e (nRawL D e) D : ℤ))
    (h35 : s.reg 35 = (finalAcc2 D e (nRawL D e) D : ℤ))
    (h36 : s.reg 36 = (finalHit D e (nRawL D e) D : ℤ))
    (h37 : s.reg 37 = ((nRawL D e + 5 + D * denseStepLen D e : ℕ) : ℤ)) :
    let V := denseV D e bi
    ∃ s', Runs denseEpilogueP s s' (45 * iC V denseZi) ∧
      s'.out = s.out ++ IBC.serial (denseWidthL D e)
        (denseEpilogueGates D e (nRawL D e) (posTagL D e) (valid D e y) D) := by
  set V := denseV D e bi
  set v := denseWidthL D e
  set z0 := nRawL D e
  set z1 := nRawL D e + 1
  set kEnd := nRawL D e + 5 + D * denseStepLen D e
  set wAcc1 := finalAcc1 D e (nRawL D e) D
  set wAcc2 := finalAcc2 D e (nRawL D e) D
  set wHit := finalHit D e (nRawL D e) D
  set wPRec0 := nRawL D e + 5 + pRecOff D e
  have hDpos : 0 < D := NeZero.pos D
  have hDne : D ≠ 0 := NeZero.ne D
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have hV_ge := denseV_ge D e bi
  have ⟨hv3, hvFit⟩ := denseWidthL_props D e
  change nRawL D e + denseCircLen D e < 2 ^ v at hvFit
  have hv_le_V : v ≤ V := by dsimp only [v, V]; omega
  have hvV : v < 2 ^ V := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hv2V : 2 ^ v ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcirc_def : denseCircLen D e = 5 + D * denseStepLen D e + 8 := rfl
  have hkEnd_lt : kEnd + 8 ≤ nRawL D e + denseCircLen D e := by omega
  have hwire : ∀ w, w ≤ kEnd + 7 → w < 2 ^ v := fun w hw => by omega
  have hwireV : ∀ w, w ≤ kEnd + 7 → w < 2 ^ V := fun w hw => lt_of_lt_of_le (hwire w hw) hv2V
  have hstep_pos : newAcc1Off D e < denseStepLen D e ∧ newAcc2Off D e < denseStepLen D e ∧
      newHitOff D e < denseStepLen D e ∧ pRecOff D e < denseStepLen D e := by
    unfold newAcc1Off newAcc2Off newHitOff pRecOff denseStepLen; omega
  have hDm1 : (D - 1) * denseStepLen D e + denseStepLen D e = D * denseStepLen D e := by
    have hD1 : (D - 1) + 1 = D := by omega
    calc (D - 1) * denseStepLen D e + denseStepLen D e
        = ((D - 1) + 1) * denseStepLen D e := by ring
      _ = D * denseStepLen D e := by rw [hD1]
  have hwAcc1_lt : wAcc1 < kEnd := by unfold wAcc1 finalAcc1; simp [hDne]; omega
  have hwAcc2_lt : wAcc2 < kEnd := by unfold wAcc2 finalAcc2; simp [hDne]; omega
  have hwHit_lt : wHit < kEnd := by unfold wHit finalHit; simp [hDne]; omega
  have hwPRec0_lt : wPRec0 < kEnd := by
    have : denseStepLen D e ≤ D * denseStepLen D e := Nat.le_mul_of_pos_left _ hDpos
    omega
  have hposTag_lt : posTagL D e < kEnd := by unfold posTagL; dsimp only [kEnd]; unfold nRawL; omega
  have h1V : (1 : ℤ).natAbs < 2 ^ V := by simpa using Nat.one_lt_two_pow (by omega : V ≠ 0)
  have h4V : 4 < 2 ^ V := lt_of_lt_of_le (by norm_num : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3V : 3 < 2 ^ V := by omega
  have hS_lt : totInt bi y < 2 ^ V :=
    lt_two_pow_denseV (totInt_lt hb) (by have := denseV_ge_bi D e bi; omega)
  have hval_eq : valid D e y = decide (0 < totInt bi y) := (dense_int_mass_eq (D := D) (e := e) hb).1
  set vdSel : ℕ := if valid D e y then z1 else z0
  have hvdSel_lt : vdSel < 2 ^ v := by dsimp only [vdSel]; split_ifs <;> omega
  have hvdSel_V : vdSel < 2 ^ V := lt_of_lt_of_le hvdSel_lt hv2V
  -- Step 1: ite on reg 31 to set reg 55 = vdSel
  have r0 : Runs (.ite (.reg 31) (.ins (.mov (.reg 55) (.reg 13))) (.ins (.mov (.reg 55) (.reg 12))))
      s (s.setReg 55 (vdSel : ℤ)) (2 * iC V denseZi) := by
    by_cases hS0 : totInt bi y = 0
    · have hvf : valid D e y = false := by rw [hval_eq, hS0]; rfl
      have hvd : vdSel = z0 := by simp [vdSel, hvf]
      have hm := mov_rr' (V := V) 55 12 s (vdSel : ℤ) (by rw [hvd]; exact hL.r12)
        (hZ 55 (by omega)) (hZ 12 (by omega)) (natAbs_lt hvdSel_V)
      exact (ite_neg_runs (V := V) (hZ 31 (by omega)) (by rw [h31, hS0]; rfl) hm).mono (by omega)
    · have hvt : valid D e y = true := by rw [hval_eq]; simp [Nat.pos_of_ne_zero hS0]
      have hvd : vdSel = z1 := by simp [vdSel, hvt]
      have hm := mov_rr' (V := V) 55 13 s (vdSel : ℤ) (by rw [hvd]; exact hL.r13)
        (hZ 55 (by omega)) (hZ 13 (by omega)) (natAbs_lt hvdSel_V)
      exact (ite_pos_runs (V := V) (hZ 31 (by omega)) (by rw [h31]; exact natAbs_lt hS_lt)
        (by rw [h31]; exact_mod_cast hS0) hm).mono (by omega)
  set u0 := s.setReg 55 (vdSel : ℤ)
  have hu0_le : ∀ r, r ≤ 47 → u0.reg r = s.reg r := fun r hr => by dsimp only [u0]; peel_setReg
  -- Gate 0: Gt.xor hit z1 (at kEnd)
  have g0 := emitGateRR_runs (V := V) 11 4 36 13 v wHit z1 u0
    (by omega) hv_le_V hvV h4V (hwireV _ (by omega)) (hwireV _ (by omega))
    (hZ 11 (by omega)) (hZ 36 (by omega)) (hZ 13 (by omega))
    (by rw [hu0_le 11 (by omega), hL.r11]) (by rw [hu0_le 36 (by omega), h36]) (by rw [hu0_le 13 (by omega), hL.r13])
  set t0 := { u0 with out := u0.out ++ (bitsN 3 4 ++ (bitsN v wHit ++ bitsN v z1)) }
  have m0 := mov_rr' (V := V) 48 37 t0 (kEnd : ℤ) (by change u0.reg 37 = _; rw [hu0_le 37 (by omega), h37])
    (hZ 48 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u1 := t0.setReg 48 (kEnd : ℤ)
  have i0 := op_ri' (V := V) .add 37 37 1 u1 ((kEnd + 1 : ℕ) : ℤ)
    (by show u1.reg 37 + 1 = _; dsimp only [u1, t0, u0]; peel_setReg; rw [h37]; push_cast; rfl)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by dsimp only [u1, t0, u0]; peel_setReg; rw [h37]; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u2 := u1.setReg 37 ((kEnd + 1 : ℕ) : ℤ)
  -- Gate 1: Gt.and kEnd wPRec0 (at kEnd + 1)
  have g1 := emitGateRR_runs (V := V) 11 3 48 27 v kEnd wPRec0 u2
    (by omega) hv_le_V hvV h3V (hwireV _ (by omega)) (hwireV _ (by omega))
    (hZ 11 (by omega)) (hZ 48 (by omega)) (hZ 27 (by omega))
    (by dsimp only [u2, u1, t0, u0]; peel_setReg; exact hL.r11)
    (by dsimp only [u2, u1]; peel_setReg)
    (by dsimp only [u2, u1, t0, u0]; peel_setReg; exact hL.r27)
  set t1 := { u2 with out := u2.out ++ (bitsN 3 3 ++ (bitsN v kEnd ++ bitsN v wPRec0)) }
  have m1 := mov_rr' (V := V) 49 37 t1 ((kEnd + 1 : ℕ) : ℤ) (by change u2.reg 37 = _; rw [setReg_reg_self])
    (hZ 49 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u3 := t1.setReg 49 ((kEnd + 1 : ℕ) : ℤ)
  have i1 := op_ri' (V := V) .add 37 37 1 u3 ((kEnd + 2 : ℕ) : ℤ)
    (by show u3.reg 37 + 1 = _; dsimp only [u3, t1, u2]; peel_setReg; push_cast; ring)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by dsimp only [u3, t1, u2]; peel_setReg; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u4 := u3.setReg 37 ((kEnd + 2 : ℕ) : ℤ)
  -- Gate 2: Gt.xor wAcc2 (kEnd + 1) (at kEnd + 2)
  have hu4_le : ∀ r, r ≤ 47 → r ≠ 37 → u4.reg r = s.reg r := fun r h1 h2 => by
    dsimp only [u4, u3, t1, u2, u1, t0, u0]; peel_setReg
  have g2 := emitGateRR_runs (V := V) 11 4 35 49 v wAcc2 (kEnd + 1) u4
    (by omega) hv_le_V hvV h4V (hwireV _ (by omega)) (hwireV _ (by omega))
    (hZ 11 (by omega)) (hZ 35 (by omega)) (hZ 49 (by omega))
    (by rw [hu4_le 11 (by omega) (by omega), hL.r11])
    (by rw [hu4_le 35 (by omega) (by omega), h35])
    (by dsimp only [u4, u3]; peel_setReg)
  set t2 := { u4 with out := u4.out ++ (bitsN 3 4 ++ (bitsN v wAcc2 ++ bitsN v (kEnd + 1))) }
  have m2 := mov_rr' (V := V) 50 37 t2 ((kEnd + 2 : ℕ) : ℤ) (by change u4.reg 37 = _; rw [setReg_reg_self])
    (hZ 50 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u5 := t2.setReg 50 ((kEnd + 2 : ℕ) : ℤ)
  have i2 := op_ri' (V := V) .add 37 37 1 u5 ((kEnd + 3 : ℕ) : ℤ)
    (by show u5.reg 37 + 1 = _; dsimp only [u5, t2, u4]; peel_setReg; push_cast; ring)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by dsimp only [u5, t2, u4]; peel_setReg; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u6 := u5.setReg 37 ((kEnd + 3 : ℕ) : ℤ)
  -- Gate 3: Gt.and wAcc1 vdSel (at kEnd + 3)
  have hu6_le : ∀ r, r ≤ 47 → r ≠ 37 → u6.reg r = s.reg r := fun r h1 h2 => by
    dsimp only [u6, u5, t2, u4, u3, t1, u2, u1, t0, u0]; peel_setReg
  have hu6_55 : u6.reg 55 = (vdSel : ℤ) := by
    dsimp only [u6, u5, t2, u4, u3, t1, u2, u1, t0, u0]; peel_setReg
  have g3 := emitGateRR_runs (V := V) 11 3 34 55 v wAcc1 vdSel u6
    (by omega) hv_le_V hvV h3V (hwireV _ (by omega)) hvdSel_V
    (hZ 11 (by omega)) (hZ 34 (by omega)) (hZ 55 (by omega))
    (by rw [hu6_le 11 (by omega) (by omega), hL.r11])
    (by rw [hu6_le 34 (by omega) (by omega), h34]) hu6_55
  set t3 := { u6 with out := u6.out ++ (bitsN 3 3 ++ (bitsN v wAcc1 ++ bitsN v vdSel)) }
  have m3 := mov_rr' (V := V) 51 37 t3 ((kEnd + 3 : ℕ) : ℤ) (by change u6.reg 37 = _; rw [setReg_reg_self])
    (hZ 51 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u7 := t3.setReg 51 ((kEnd + 3 : ℕ) : ℤ)
  have i3 := op_ri' (V := V) .add 37 37 1 u7 ((kEnd + 4 : ℕ) : ℤ)
    (by show u7.reg 37 + 1 = _; dsimp only [u7, t3, u6]; peel_setReg; push_cast; ring)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by dsimp only [u7, t3, u6]; peel_setReg; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u8 := u7.setReg 37 ((kEnd + 4 : ℕ) : ℤ)
  -- Gate 4: Gt.xor posTag z1 (at kEnd + 4)
  have hu8_le : ∀ r, r ≤ 47 → r ≠ 37 → u8.reg r = s.reg r := fun r h1 h2 => by
    dsimp only [u8, u7, t3, u6, u5, t2, u4, u3, t1, u2, u1, t0, u0]; peel_setReg
  have g4 := emitGateRR_runs (V := V) 11 4 14 13 v (posTagL D e) z1 u8
    (by omega) hv_le_V hvV h4V (hwireV _ (by omega)) (hwireV _ (by omega))
    (hZ 11 (by omega)) (hZ 14 (by omega)) (hZ 13 (by omega))
    (by rw [hu8_le 11 (by omega) (by omega), hL.r11])
    (by rw [hu8_le 14 (by omega) (by omega), hL.r14])
    (by rw [hu8_le 13 (by omega) (by omega), hL.r13])
  set t4 := { u8 with out := u8.out ++ (bitsN 3 4 ++ (bitsN v (posTagL D e) ++ bitsN v z1)) }
  have m4 := mov_rr' (V := V) 52 37 t4 ((kEnd + 4 : ℕ) : ℤ) (by change u8.reg 37 = _; rw [setReg_reg_self])
    (hZ 52 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u9 := t4.setReg 52 ((kEnd + 4 : ℕ) : ℤ)
  have i4 := op_ri' (V := V) .add 37 37 1 u9 ((kEnd + 5 : ℕ) : ℤ)
    (by show u9.reg 37 + 1 = _; dsimp only [u9, t4, u8]; peel_setReg; push_cast; ring)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by dsimp only [u9, t4, u8]; peel_setReg; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u10 := u9.setReg 37 ((kEnd + 5 : ℕ) : ℤ)
  -- Gate 5: Gt.and (kEnd + 4) (kEnd + 3) (at kEnd + 5)
  have hu10_le : ∀ r, r ≤ 47 → r ≠ 37 → u10.reg r = s.reg r := fun r h1 h2 => by
    dsimp only [u10, u9, t4, u8, u7, t3, u6, u5, t2, u4, u3, t1, u2, u1, t0, u0]; peel_setReg
  have g5 := emitGateRR_runs (V := V) 11 3 52 51 v (kEnd + 4) (kEnd + 3) u10
    (by omega) hv_le_V hvV h3V (hwireV _ (by omega)) (hwireV _ (by omega))
    (hZ 11 (by omega)) (hZ 52 (by omega)) (hZ 51 (by omega))
    (by rw [hu10_le 11 (by omega) (by omega), hL.r11])
    (by dsimp only [u10, u9]; peel_setReg)
    (by dsimp only [u10, u9, t4, u8, u7]; peel_setReg)
  set t5 := { u10 with out := u10.out ++ (bitsN 3 3 ++ (bitsN v (kEnd + 4) ++ bitsN v (kEnd + 3))) }
  have m5 := mov_rr' (V := V) 53 37 t5 ((kEnd + 5 : ℕ) : ℤ) (by change u10.reg 37 = _; rw [setReg_reg_self])
    (hZ 53 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u11 := t5.setReg 53 ((kEnd + 5 : ℕ) : ℤ)
  have i5 := op_ri' (V := V) .add 37 37 1 u11 ((kEnd + 6 : ℕ) : ℤ)
    (by show u11.reg 37 + 1 = _; dsimp only [u11, t5, u10]; peel_setReg; push_cast; ring)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by dsimp only [u11, t5, u10]; peel_setReg; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u12 := u11.setReg 37 ((kEnd + 6 : ℕ) : ℤ)
  -- Gate 6: Gt.and posTag (kEnd + 2) (at kEnd + 6)
  have hu12_le : ∀ r, r ≤ 47 → r ≠ 37 → u12.reg r = s.reg r := fun r h1 h2 => by
    dsimp only [u12, u11, t5, u10, u9, t4, u8, u7, t3, u6, u5, t2, u4, u3, t1, u2, u1, t0, u0]; peel_setReg
  have g6 := emitGateRR_runs (V := V) 11 3 14 50 v (posTagL D e) (kEnd + 2) u12
    (by omega) hv_le_V hvV h3V (hwireV _ (by omega)) (hwireV _ (by omega))
    (hZ 11 (by omega)) (hZ 14 (by omega)) (hZ 50 (by omega))
    (by rw [hu12_le 11 (by omega) (by omega), hL.r11])
    (by rw [hu12_le 14 (by omega) (by omega), hL.r14])
    (by dsimp only [u12, u11, t5, u10, u9, t4, u8, u7, t3, u6, u5]; peel_setReg)
  set t6 := { u12 with out := u12.out ++ (bitsN 3 3 ++ (bitsN v (posTagL D e) ++ bitsN v (kEnd + 2))) }
  have m6 := mov_rr' (V := V) 54 37 t6 ((kEnd + 6 : ℕ) : ℤ) (by change u12.reg 37 = _; rw [setReg_reg_self])
    (hZ 54 (by omega)) (hZ 37 (by omega)) (natAbs_lt (hwireV _ (by omega)))
  set u13 := t6.setReg 54 ((kEnd + 6 : ℕ) : ℤ)
  have i6 := op_ri' (V := V) .add 37 37 1 u13 ((kEnd + 7 : ℕ) : ℤ)
    (by show u13.reg 37 + 1 = _; dsimp only [u13, t6, u12]; peel_setReg; push_cast; ring)
    (hZ 37 (by omega)) (hZ 37 (by omega))
    (by dsimp only [u13, t6, u12]; peel_setReg; exact natAbs_lt (hwireV _ (by omega)))
    h1V (natAbs_lt (hwireV _ (by omega)))
  set u14 := u13.setReg 37 ((kEnd + 7 : ℕ) : ℤ)
  -- Gate 7: Gt.xor (kEnd + 5) (kEnd + 6) (at kEnd + 7)
  have g7 := emitGateRR_runs (V := V) 11 4 53 54 v (kEnd + 5) (kEnd + 6) u14
    (by omega) hv_le_V hvV h4V (hwireV _ (by omega)) (hwireV _ (by omega))
    (hZ 11 (by omega)) (hZ 53 (by omega)) (hZ 54 (by omega))
    (by dsimp only [u14, u13, t6, u12, u11, t5, u10, u9, t4, u8, u7, t3, u6, u5, t2, u4, u3, t1, u2, u1, t0, u0]; peel_setReg; exact hL.r11)
    (by dsimp only [u14, u13, t6, u12, u11]; peel_setReg)
    (by dsimp only [u14, u13]; peel_setReg)
  set t7 := { u14 with out := u14.out ++ (bitsN 3 4 ++ (bitsN v (kEnd + 5) ++ bitsN v (kEnd + 6))) }
  have hall := r0.seq (g0.seq (m0.seq (i0.seq (g1.seq (m1.seq (i1.seq (g2.seq (m2.seq (i2.seq
    (g3.seq (m3.seq (i3.seq (g4.seq (m4.seq (i4.seq (g5.seq (m5.seq (i5.seq
    (g6.seq (m6.seq (i6.seq g7)))))))))))))))))))))
  refine ⟨t7, hall.mono (le_trans (le_of_eq (by ring : _ = 40 * iC V denseZi)) (Nat.mul_le_mul_right _ (by decide))), ?_⟩
  rw [IBC.serial, Kill.emit_val]
  unfold denseEpilogueGates
  simp only [hDne, ↓reduceIte]
  change (((((((s.out ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _ = _
  rw [← gateBits_xor, ← gateBits_and, ← gateBits_xor, ← gateBits_and, ← gateBits_xor,
      ← gateBits_and, ← gateBits_and, ← gateBits_xor]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
    wHit, z1, kEnd, wPRec0, wAcc2, wAcc1, vdSel, z0]

set_option maxHeartbeats 800000 in
/-- **Main indexed bit-cost generation theorem (`IBC.Writes`)** for `denseCircL D e y`:
the single fixed program `denseGenProg` run on `denseIn D e bi y` outputs the EXACT serialized
circuit `IBC.serial (denseWidthL D e) (denseCircL D e y)` at indexed bit cost at most
`10^14 * D * (⌈log₂ D⌉ + e + bi + 1)^5`. -/
theorem denseGenProg_writes (D e bi : ℕ) [NeZero D] (y : Fin D → QC)
    (hb : ∀ x, Bd (2 ^ bi) 2 (y x)) :
    IBC.Writes denseGenProg (denseIn D e bi y)
      (IBC.serial (denseWidthL D e) (denseCircL D e y))
      (10 ^ 14 * D * (Nat.clog 2 D + e + bi + 1) ^ 5) := by
  set V := denseV D e bi
  set M := Nat.clog 2 D + e + bi + 1
  set v := denseWidthL D e
  set s0 := IBC.St.init (denseIn D e bi y)
  have hDpos : 0 < D := NeZero.pos D
  have hMpos : 1 ≤ M := by omega
  have hZ : ∀ r < 80, r < 2 ^ denseZi := fun r hr => by unfold denseZi; omega
  have h0 : s0.reg 0 = (D : ℤ) := rfl
  have h1 : s0.reg 1 = (e : ℤ) := rfl
  have h2 : s0.reg 2 = (bi : ℤ) := rfl
  have hzeroA : ∀ A, 1 ≤ A → ∀ i, s0.arr A i = 0 := fun A hA i => by
    change (denseIn D e bi y).arr A i = 0
    unfold denseIn IBC.Input.ofLists
    rcases A with _ | _ | A <;> simp at hA ⊢
  -- Stage 1: Init
  obtain ⟨s1, R1, hL1, ha1, ho1⟩ := denseInitP_spec D e bi s0 h0 h1 h2
  -- Stage 2: Root tables
  obtain ⟨s2, R2, hL2, ha2_0, hA1, hA2, hA3, hA4, ho2⟩ :=
    denseRootTabsP_spec D e bi s1 hL1
      (fun i => by rw [ha1]; exact hzeroA 1 (by omega) i)
      (fun i => by rw [ha1]; exact hzeroA 2 (by omega) i)
      (fun i => by rw [ha1]; exact hzeroA 3 (by omega) i)
      (fun i => by rw [ha1]; exact hzeroA 4 (by omega) i)
  -- Stage 3: Sum
  obtain ⟨s3, R3, hL3, hs3_31, ha3, ho3⟩ :=
    denseSumP_spec D e bi y hb s2 hL2 (by rw [ha2_0, ha1]; rfl)
  -- Stage 4: Prologue
  obtain ⟨s4, R4, hL4, hs4_31, hs4_32, hs4_33, hs4_34, hs4_35, hs4_36, hs4_37, ha4, ho4⟩ :=
    densePrologueP_spec D e bi s3 hL3
  rw [hs3_31] at hs4_31
  -- Stage 5: Loop over `D` rows
  let rowBody := Prog.seq denseRowCompP denseRowEmitP
  let rowBound :=
    (15 + (18 * bP e + 46) + (5 * q D e + 18 * bF e + 70) +
      (50 * q D e + 15 * K₁ D + 15 * K₂ D e + 15 * Kh D e + 15 * bF e + 120) +
      (15 * K₁ D + 60)) * iC V denseZi +
    1000 * ((2 * q D e + 4 * bF e + 25) * (4 * q D e + 12 * bF e + 100) ^ 2) * cB denseZi
  let I : ℕ → IBC.St → Prop := fun j t => j ≤ D ∧
    DenseRegsLoaded D e bi t ∧
    t.arr = s4.arr ∧
    t.reg 31 = (totInt bi y : ℤ) ∧
    t.reg 32 = ((D - j : ℕ) : ℤ) ∧
    t.reg 33 = (cumInt bi y (D - j) : ℤ) ∧
    t.reg 34 = (finalAcc1 D e (nRawL D e) (D - j) : ℤ) ∧
    t.reg 35 = (finalAcc2 D e (nRawL D e) (D - j) : ℤ) ∧
    t.reg 36 = (finalHit D e (nRawL D e) (D - j) : ℤ) ∧
    t.reg 37 = ((nRawL D e + 5 + (D - j) * denseStepLen D e : ℕ) : ℤ) ∧
    t.out ++ IBC.serial v (denseLoopGates D e posMaskL (posLabL D e) (posOffL D e)
      (nRawL D e) (nRawL D e + 1) ((denseRows D e y).drop (D - j))
      (finalAcc1 D e (nRawL D e) (D - j)) (finalAcc2 D e (nRawL D e) (D - j))
      (finalHit D e (nRawL D e) (D - j)) (nRawL D e + 5 + (D - j) * denseStepLen D e)) =
    IBC.serial v ([Gt.const 0, Gt.const 1, Gt.const 0, Gt.const 0, Gt.const 0] ++
      denseLoopGates D e posMaskL (posLabL D e) (posOffL D e)
        (nRawL D e) (nRawL D e + 1) (denseRows D e y)
        (nRawL D e + 2) (nRawL D e + 3) (nRawL D e + 4) (nRawL D e + 5))
  have hstep : ∀ j t, I (j + 1) t → I j (rowBody.run t).val ∧ (rowBody.run t).cost ≤ rowBound := by
    intro j t ⟨hj, htL, hta, ht31, ht32, ht33, ht34, ht35, ht36, ht37, htout⟩
    set idx := D - (j + 1)
    have hidxD : idx < D := by omega
    set xk : Fin D := ⟨idx, hidxD⟩
    have hidxN : D - j = idx + 1 := by omega
    have ht_arr0 : t.arr 0 = (denseIn D e bi y).arr 0 := by rw [hta, ha4, ha3, ha2_0, ha1]; rfl
    have ht_A1 : ∀ i, t.arr 1 i = (AsmT.rreL (prec e) (bP e + 1)).getD i 0 := fun i => by rw [hta, ha4, ha3]; exact hA1 i
    have ht_A2 : ∀ i, t.arr 2 i = (AsmT.rimL (prec e) (bP e + 1)).getD i 0 := fun i => by rw [hta, ha4, ha3]; exact hA2 i
    have ht_A3 : ∀ i, t.arr 3 i = (AsmT.rreL (2 * bF e + 12) (bF e + 1)).getD i 0 := fun i => by rw [hta, ha4, ha3]; exact hA3 i
    have ht_A4 : ∀ i, t.arr 4 i = (AsmT.rimL (2 * bF e + 12) (bF e + 1)).getD i 0 := fun i => by rw [hta, ha4, ha3]; exact hA4 i
    -- 1. Mass
    obtain ⟨t1, Rm, t1_33, t1_38, t1_39, t1_40, t1_41, t1_42, t1_fr, t1_a, t1_o⟩ :=
      denseRowMassP_spec D e bi y hb xk t htL ht_arr0 ht31 ht32 ht33
    have t1_L : DenseRegsLoaded D e bi t1 := htL.of_frame (fun r hr => t1_fr r (by omega))
    -- 2. Phase + recIdx
    obtain ⟨t2, Rp, t2_43, t2_44, t2_fr, t2_a, t2_o⟩ :=
      denseRowPhRecP_spec D e bi y hb xk t1 t1_L
        (fun i => by rw [t1_a]; exact ht_A1 i) (fun i => by rw [t1_a]; exact ht_A2 i)
        t1_38 t1_39 t1_40 t1_42
    have t2_L : DenseRegsLoaded D e bi t2 := t1_L.of_frame (fun r hr => t2_fr r (by omega))
    -- 3. Flag
    have hrecB := recs_lo_hi_le D e y xk
    have hdQ : (recs D e y).len xk ≤ Qn D e := by have := hrecB.2; unfold Qn; omega
    obtain ⟨t3, Rf, t3_45, _, t3_47, t3_fr, t3_a, t3_o⟩ :=
      denseRowFlagP_spec D e bi ((recs D e y).len xk) hdQ t2 t2_L
        (fun i => by rw [t2_a, t1_a]; exact ht_A3 i) (fun i => by rw [t2_a, t1_a]; exact ht_A4 i)
        (by rw [t2_fr 42 (by omega), t1_42])
    have t3_L : DenseRegsLoaded D e bi t3 := t2_L.of_frame (fun r hr => t3_fr r (by omega))
    have ht3_le : ∀ r, (r ≤ 32 ∨ (34 ≤ r ∧ r ≤ 37)) → t3.reg r = t.reg r := fun r hr => by
      rw [t3_fr r (by omega), t2_fr r (by omega), t1_fr r hr]
    -- 4. Emit1
    set kCur := nRawL D e + 5 + idx * denseStepLen D e
    have hkB : kCur + denseStepLen D e ≤ nRawL D e + denseCircLen D e := by
      unfold denseCircLen
      have : (idx + 1) * denseStepLen D e ≤ D * denseStepLen D e := Nat.mul_le_mul_right _ (by omega)
      have : kCur + denseStepLen D e = nRawL D e + 5 + (idx + 1) * denseStepLen D e := by dsimp only [kCur]; ring
      omega
    have hrIdx_lt : recIdxOf D e (lo D e y xk) ((recs D e y).len xk) ((recs D e y).ph xk) < 2 ^ K₂ D e := by
      have hph_lt : (recs D e y).ph xk < Bn e := by
        change angleIdx (prec e) (bP e) (y xk) < 2 ^ bP e; unfold angleIdx; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hfits := rec_fits D e
      unfold recIdxOf
      have hmul : (Qn D e + 1) * lo D e y xk ≤ (Qn D e + 1) * Qn D e := Nat.mul_le_mul_left _ hrecB.1
      have hsq : (Qn D e + 1) * (Qn D e + 1) = (Qn D e + 1) * Qn D e + (Qn D e + 1) := Nat.mul_succ _ _
      have h1 : (recs D e y).ph xk + Bn e * ((recs D e y).len xk + (Qn D e + 1) * lo D e y xk) <
          ((recs D e y).len xk + (Qn D e + 1) * lo D e y xk + 1) * Bn e := by
        set t := (recs D e y).len xk + (Qn D e + 1) * lo D e y xk
        rw [Nat.add_mul, one_mul, Nat.mul_comm (Bn e)]; omega
      have h2 : ((recs D e y).len xk + (Qn D e + 1) * lo D e y xk + 1) * Bn e ≤
          (Qn D e + 1) * (Qn D e + 1) * Bn e :=
        Nat.mul_le_mul_right _ (by omega)
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hfits
    have hhx_le : flagH ((recs D e y).len xk) ≤ q D e := by
      rw [flagH_eq_clog]; exact Nat.clog_le_of_le_pow hdQ
    obtain ⟨t4, Re1, t4_out, t4_37, t4_49, t4_50, t4_51, t4_52, t4_53, t4_fr, t4_a⟩ :=
      denseRowEmit1P_spec D e bi idx (lo D e y xk) (lo D e y xk + (recs D e y).len xk)
        (recIdxOf D e (lo D e y xk) ((recs D e y).len xk) ((recs D e y).ph xk))
        (flagH ((recs D e y).len xk)) (flagRes (bF e) ((recs D e y).len xk)) kCur t3 t3_L
        hidxD hrecB.1 hrecB.2 hrIdx_lt hhx_le (flagRes_lt (bF e) _) hkB
        (by rw [ht3_le 32 (by omega), ht32])
        (by rw [ht3_le 37 (by omega), ht37])
        (by rw [t3_fr 40 (by omega), t2_fr 40 (by omega), t1_40])
        (by rw [t3_fr 41 (by omega), t2_fr 41 (by omega), t1_41])
        (by rw [t3_fr 44 (by omega), t2_44]) t3_45 t3_47
    have t4_L : DenseRegsLoaded D e bi t4 := t3_L.of_frame (fun r hr => t4_fr r (by omega))
    -- 5. Emit2
    have hstep_pos : newAcc1Off D e < denseStepLen D e ∧ newAcc2Off D e < denseStepLen D e ∧
        newHitOff D e < denseStepLen D e := by
      unfold newAcc1Off newAcc2Off newHitOff pRecOff denseStepLen; omega
    have hacc1_lt : finalAcc1 D e (nRawL D e) idx < kCur := by
      unfold finalAcc1
      by_cases h0' : idx = 0
      · simp [h0', kCur]
      · simp only [h0', ↓reduceIte]
        have : (idx - 1) * denseStepLen D e + denseStepLen D e = idx * denseStepLen D e := by
          have : idx = (idx - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.add_mul, one_mul]
        omega
    have hacc2_lt : finalAcc2 D e (nRawL D e) idx < kCur := by
      unfold finalAcc2
      by_cases h0' : idx = 0
      · simp [h0', kCur]
      · simp only [h0', ↓reduceIte]
        have : (idx - 1) * denseStepLen D e + denseStepLen D e = idx * denseStepLen D e := by
          have : idx = (idx - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.add_mul, one_mul]
        omega
    have hhit_lt : finalHit D e (nRawL D e) idx < kCur := by
      unfold finalHit
      by_cases h0' : idx = 0
      · simp [h0', kCur]
      · simp only [h0', ↓reduceIte]
        have : (idx - 1) * denseStepLen D e + denseStepLen D e = idx * denseStepLen D e := by
          have : idx = (idx - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.add_mul, one_mul]
        omega
    obtain ⟨t5, Re2, t5_out, t5_32, t5_34, t5_35, t5_36, t5_37, t5_fr, t5_a⟩ :=
      denseRowEmit2P_spec D e bi idx (finalAcc1 D e (nRawL D e) idx)
        (finalAcc2 D e (nRawL D e) idx) (finalHit D e (nRawL D e) idx) kCur t4 t4_L
        hidxD hacc1_lt hacc2_lt hhit_lt hkB
        (by rw [t4_fr 32 (by omega), ht3_le 32 (by omega), ht32])
        (by rw [t4_fr 34 (by omega), ht3_le 34 (by omega), ht34])
        (by rw [t4_fr 35 (by omega), ht3_le 35 (by omega), ht35])
        (by rw [t4_fr 36 (by omega), ht3_le 36 (by omega), ht36])
        (by rw [t4_37]; exact congrArg (Nat.cast (R := ℤ)) (by omega))
        (by rw [t4_49]; exact congrArg (Nat.cast (R := ℤ)) (by omega))
        (by rw [t4_50]; exact congrArg (Nat.cast (R := ℤ)) (by omega))
        (by rw [t4_51]; exact congrArg (Nat.cast (R := ℤ)) (by omega))
        (by rw [t4_52]; exact congrArg (Nat.cast (R := ℤ)) (by omega))
        (by rw [t4_53]; exact congrArg (Nat.cast (R := ℤ)) (by omega))
    have hcomp := Rm.seq (Rp.seq Rf)
    have hemit := Re1.seq Re2
    have hrow : Runs rowBody t t5 _ := hcomp.seq hemit
    rw [hrow.1]
    have hkNext : kCur + denseStepLen D e = nRawL D e + 5 + (idx + 1) * denseStepLen D e := by
      dsimp only [kCur]; ring
    have hdrop : (denseRows D e y).drop idx =
        (idx, lo D e y xk, lo D e y xk + (recs D e y).len xk,
         recIdxOf D e (lo D e y xk) ((recs D e y).len xk) ((recs D e y).ph xk),
         flagH ((recs D e y).len xk), flagRes (bF e) ((recs D e y).len xk)) ::
        (denseRows D e y).drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [denseRows_length]; exact hidxD)]
      simp [denseRows, xk]
    have hrow_eq :
        IBC.serial v (ltGt (nRawL D e) (nRawL D e + 1) (posOffL D e) (q D e) (lo D e y xk) kCur ++
          [Gt.xor (kCur + 4 * q D e + 1) (nRawL D e + 1)] ++
          ltGt (nRawL D e) (nRawL D e + 1) (posOffL D e) (q D e) (lo D e y xk + (recs D e y).len xk)
            (kCur + 4 * q D e + 2 + 1) ++
          [Gt.and (kCur + 4 * q D e + 2) (kCur + 4 * q D e + 2 + 1 + 4 * q D e + 1)] ++
          parGt (nRawL D e) (nRawL D e + 1) 0 (K₁ D) idx (kCur + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1) ++
          parGt (nRawL D e) (nRawL D e + 1) (K₁ D) (K₂ D e)
            (recIdxOf D e (lo D e y xk) ((recs D e y).len xk) ((recs D e y).ph xk))
            (kCur + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1) ++
          parGt (nRawL D e) (nRawL D e + 1) (K₁ D + K₂ D e) (Kh D e) (flagH ((recs D e y).len xk))
            (kCur + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1) ++
          parGt (nRawL D e) (nRawL D e + 1) (K₁ D + K₂ D e + Kh D e) (bF e) (flagRes (bF e) ((recs D e y).len xk))
            (kCur + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e + 1)) ++
        IBC.serial v
          ([ Gt.xor (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + 2 * K₂ D e)
                    (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + 2 * Kh D e),
             Gt.xor (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e + 1)
                    (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e),
             Gt.xor (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + 2 * K₁ D)
                    (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e + 1 + 1),
             Gt.and (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2))
                    (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e + 1 + 2),
             Gt.xor (finalAcc1 D e (nRawL D e) idx)
                    (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e + 1 + 3) ] ++
           eqGt (nRawL D e) (nRawL D e + 1) (posLabL D e) (K₁ D) idx
             (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e + 1 + 5) ++
           [ Gt.xor (finalHit D e (nRawL D e) idx)
                    (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e + 1 + 5 + 2 * K₁ D),
             Gt.and (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e + 1 + 5 + 2 * K₁ D)
                    (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e + 1 + 1),
             Gt.xor (finalAcc2 D e (nRawL D e) idx)
                    (kCur + (4 * q D e + 2) + 1 + (4 * q D e + 2) + 1 + (2 * K₁ D + 1) + (2 * K₂ D e + 1) + (2 * Kh D e + 1) + 2 * bF e + 1 + 5 + 2 * K₁ D + 1 + 1) ]) =
        IBC.serial v (denseRowGates D e posMaskL (posLabL D e) (posOffL D e) (nRawL D e) (nRawL D e + 1)
          idx (lo D e y xk) (lo D e y xk + (recs D e y).len xk)
          (recIdxOf D e (lo D e y xk) ((recs D e y).len xk) ((recs D e y).ph xk))
          (flagH ((recs D e y).len xk)) (flagRes (bF e) ((recs D e y).len xk))
          (finalAcc1 D e (nRawL D e) idx) (finalAcc2 D e (nRawL D e) idx) (finalHit D e (nRawL D e) idx) kCur) := by
      have hser_app : ∀ a b : List SLC.Gt, IBC.serial v a ++ IBC.serial v b = IBC.serial v (a ++ b) := fun a b => by
        simp [IBC.serial, Kill.emit_val]
      rw [hser_app]
      refine congrArg (IBC.serial v) ?_
      unfold denseRowGates posMaskL
      simp only [zero_add, List.append_assoc, Nat.add_assoc]
    refine ⟨⟨by omega, t4_L.of_frame (fun r hr => t5_fr r (by omega)),
      by rw [t5_a, t4_a, t3_a, t2_a, t1_a, hta],
      by rw [t5_fr 31 (by omega), t4_fr 31 (by omega), ht3_le 31 (by omega), ht31],
      by rw [hidxN, t5_32],
      by rw [hidxN, t5_fr 33 (by omega), t4_fr 33 (by omega), t3_fr 33 (by omega), t2_fr 33 (by omega), t1_33],
      by rw [hidxN, t5_34]; unfold finalAcc1; simp [kCur],
      by rw [hidxN, t5_35]; unfold finalAcc2; simp [kCur],
      by rw [hidxN, t5_36]; unfold finalHit; simp [kCur],
      by rw [hidxN, t5_37, hkNext], ?_⟩, hrow.2.trans ?_⟩
    · rw [hidxN, t5_out, t4_out, t3_o, t2_o, t1_o]
      rw [List.append_assoc t.out, show denseWidthL D e = v from rfl, hrow_eq]
      have hloop : denseLoopGates D e posMaskL (posLabL D e) (posOffL D e) (nRawL D e) (nRawL D e + 1)
          ((denseRows D e y).drop idx) (finalAcc1 D e (nRawL D e) idx) (finalAcc2 D e (nRawL D e) idx)
          (finalHit D e (nRawL D e) idx) kCur =
          denseRowGates D e posMaskL (posLabL D e) (posOffL D e) (nRawL D e) (nRawL D e + 1)
            idx (lo D e y xk) (lo D e y xk + (recs D e y).len xk)
            (recIdxOf D e (lo D e y xk) ((recs D e y).len xk) ((recs D e y).ph xk))
            (flagH ((recs D e y).len xk)) (flagRes (bF e) ((recs D e y).len xk))
            (finalAcc1 D e (nRawL D e) idx) (finalAcc2 D e (nRawL D e) idx) (finalHit D e (nRawL D e) idx) kCur ++
          denseLoopGates D e posMaskL (posLabL D e) (posOffL D e) (nRawL D e) (nRawL D e + 1)
            ((denseRows D e y).drop (idx + 1)) (finalAcc1 D e (nRawL D e) (idx + 1))
            (finalAcc2 D e (nRawL D e) (idx + 1)) (finalHit D e (nRawL D e) (idx + 1))
            (nRawL D e + 5 + (idx + 1) * denseStepLen D e) := by
        rw [hdrop, denseLoopGates, hkNext]
        simp [finalAcc1, finalAcc2, finalHit, kCur]
      have hser_app : ∀ a b : List SLC.Gt, IBC.serial v (a ++ b) = IBC.serial v a ++ IBC.serial v b := fun a b => by
        simp [IBC.serial, Kill.emit_val]
      rw [← htout, hloop, hser_app, List.append_assoc]
    · dsimp only [rowBound]
      set C := iC V denseZi
      set S := 1000 * ((2 * q D e + 4 * bF e + 25) * (4 * q D e + 12 * bF e + 100) ^ 2) * cB denseZi
      have e1 : 15 * C + ((18 * bP e + 46) * C + ((5 * q D e + 18 * bF e + 70) * C + S)) +
          ((50 * q D e + 15 * K₁ D + 15 * K₂ D e + 15 * Kh D e + 15 * bF e + 120) * C + (15 * K₁ D + 60) * C) =
          (15 + (18 * bP e + 46) + (5 * q D e + 18 * bF e + 70) +
            (50 * q D e + 15 * K₁ D + 15 * K₂ D e + 15 * Kh D e + 15 * bF e + 120) +
            (15 * K₁ D + 60)) * C + S := by ring
      exact le_of_eq e1
  have hI0 : I D s4 := by
    have hs4_o : s4.out = IBC.serial v [Gt.const 0, Gt.const 1, Gt.const 0, Gt.const 0, Gt.const 0] := by
      rw [ho4, ho3, ho2, ho1]; rfl
    refine ⟨le_rfl, hL4, rfl, hs4_31, by simpa using hs4_32, by simpa [cumInt_zero] using hs4_33,
      by simpa [finalAcc1] using hs4_34, by simpa [finalAcc2] using hs4_35,
      by simpa [finalHit] using hs4_36, by simpa using hs4_37, ?_⟩
    simp only [Nat.sub_self, List.drop_zero, zero_mul, add_zero, finalAcc1, finalAcc2, finalHit, ↓reduceIte]
    rw [hs4_o]
    simp [IBC.serial, Kill.emit_val]
  obtain ⟨⟨_, hL5, _, hs5_31, _, _, hs5_34, hs5_35, hs5_36, hs5_37, hs5_out⟩, hC5⟩ :=
    rep_runs (V := V) I (hZ 0 (by omega)) hL4.r0 (D_lt_two_pow_denseV D e bi) hstep hI0
  set s5 := ((Prog.rep (.reg 0) rowBody).run s4).val
  have R5 : Runs (.rep (.reg 0) rowBody) s4 s5 (iC V denseZi + D * (iC V denseZi + rowBound)) := ⟨rfl, hC5⟩
  -- Stage 6: Epilogue
  obtain ⟨s6, R6, hs6_out⟩ :=
    denseEpilogueP_spec D e bi y hb s5 hL5 hs5_31 (by simpa using hs5_34)
      (by simpa using hs5_35) (by simpa using hs5_36) (by simpa using hs5_37)
  have hall : Runs denseGenProg s0 s6 _ := R1.seq (R2.seq (R3.seq (R4.seq (R5.seq R6))))
  have hs5_out' : s5.out = IBC.serial v ([Gt.const 0, Gt.const 1, Gt.const 0, Gt.const 0, Gt.const 0] ++
      denseLoopGates D e posMaskL (posLabL D e) (posOffL D e) (nRawL D e) (nRawL D e + 1)
        (denseRows D e y) (nRawL D e + 2) (nRawL D e + 3) (nRawL D e + 4) (nRawL D e + 5)) := by
    have hdropD : (denseRows D e y).drop D = [] := by
      rw [List.drop_eq_nil_iff, denseRows_length]
    simpa [Nat.sub_zero, hdropD, denseLoopGates, IBC.serial, Kill.emit_val] using hs5_out
  have hfinal_out : s6.out = IBC.serial v (denseCircL D e y) := by
    rw [hs6_out, hs5_out']
    unfold denseCircL denseCircCore
    rw [denseRows_length]
    dsimp only [v]
    simp [IBC.serial, Kill.emit_val]
  refine ⟨by change (denseGenProg.run s0).val.out = _; rw [hall.1]; exact hfinal_out, hall.2.trans ?_⟩
  -- Polynomial cost bound `≤ 10^14 * D * M^5`
  have hV_le : V + 1 ≤ 505 * M ^ 2 := by
    have hVd : V = 4 * M ^ 2 + 200 * M + 300 := rfl
    have hM2 : M ≤ M ^ 2 := by simpa [sq] using Nat.le_mul_self M
    have h1M2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hMpos
    omega
  have hcB : cB denseZi = 1156 := by unfold cB denseZi; norm_num
  have hiC_le : iC V denseZi ≤ 3 * 10 ^ 9 * M ^ 4 := by
    unfold iC iQ
    rw [hcB]
    have hsq : (V + 1) ^ 2 ≤ (505 * M ^ 2) ^ 2 := Nat.pow_le_pow_left hV_le 2
    calc 8 * ((V + 1) ^ 2 * 1156)
        ≤ 8 * ((505 * M ^ 2) ^ 2 * 1156) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right 1156 hsq)
      _ = 2358471200 * M ^ 4 := by ring
      _ ≤ 3 * 10 ^ 9 * M ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
  have hKh_le : Kh D e ≤ q D e := Kh_le_q (D := D) (e := e)
  have hK1 : K₁ D = Nat.clog 2 D := rfl
  have hq : q D e = Nat.clog 2 D + 2 * e + 8 := rfl
  have hbP : bP e = e + 4 := rfl
  have hbF : bF e = e + 6 := rfl
  have hK2 : K₂ D e = 2 * Nat.clog 2 D + 5 * e + 22 := by unfold K₂ q bP; ring
  have hrowC_coeff :
      1 + (15 + (18 * bP e + 46) + (5 * q D e + 18 * bF e + 70) +
        (50 * q D e + 15 * K₁ D + 15 * K₂ D e + 15 * Kh D e + 15 * bF e + 120) +
        (15 * K₁ D + 60)) ≤ 2000 * M := by omega
  have hisq_le : 1000 * ((2 * q D e + 4 * bF e + 25) * (4 * q D e + 12 * bF e + 100) ^ 2) * cB denseZi ≤
      4 * 10 ^ 12 * M ^ 5 := by
    rw [hcB]
    have h1 : 2 * q D e + 4 * bF e + 25 ≤ 70 * M := by omega
    have h2 : 4 * q D e + 12 * bF e + 100 ≤ 210 * M := by omega
    have h3 : M ^ 3 ≤ M ^ 5 := Nat.pow_le_pow_right hMpos (by norm_num)
    calc 1000 * ((2 * q D e + 4 * bF e + 25) * (4 * q D e + 12 * bF e + 100) ^ 2) * 1156
        ≤ 1000 * ((70 * M) * (210 * M) ^ 2) * 1156 := by gcongr
      _ = 3568572000000 * M ^ 3 := by ring
      _ ≤ 4 * 10 ^ 12 * M ^ 5 := Nat.mul_le_mul (by norm_num) h3
  have hrt1 : W1x.rtTime (prec e) (bP e + 1) denseZi ≤ 7 * 10 ^ 12 * M ^ 5 := by
    have h1 := W1x.rootTab_cost (prec e) (bP e + 1) denseZi
    rw [hcB] at h1
    set m1 := (bP e + 1) + prec e + 1
    have hm1 : m1 ≤ 27 * M := by dsimp only [m1]; unfold bP prec; omega
    have hlog : Nat.log 2 m1 + 1 ≤ 28 * M := by
      have := Nat.log_le_self 2 m1; omega
    have hm4 : M ^ 4 ≤ M ^ 5 := Nat.pow_le_pow_right hMpos (by norm_num)
    calc W1x.rtTime (prec e) (bP e + 1) denseZi
        ≤ 10000 * (m1 ^ 3 * (Nat.log 2 m1 + 1)) * 1156 := h1
      _ ≤ 10000 * ((27 * M) ^ 3 * (28 * M)) * 1156 := by gcongr
      _ = 6370993440000 * M ^ 4 := by ring
      _ ≤ 7 * 10 ^ 12 * M ^ 5 := Nat.mul_le_mul (by norm_num) hm4
  have hrt2 : W1x.rtTime (2 * bF e + 12) (bF e + 1) denseZi ≤ 2 * 10 ^ 13 * M ^ 5 := by
    have h1 := W1x.rootTab_cost (2 * bF e + 12) (bF e + 1) denseZi
    rw [hcB] at h1
    set m2 := (bF e + 1) + (2 * bF e + 12) + 1
    have hm2 : m2 ≤ 35 * M := by dsimp only [m2]; unfold bF; omega
    have hlog : Nat.log 2 m2 + 1 ≤ 36 * M := by
      have := Nat.log_le_self 2 m2; omega
    have hm4 : M ^ 4 ≤ M ^ 5 := Nat.pow_le_pow_right hMpos (by norm_num)
    calc W1x.rtTime (2 * bF e + 12) (bF e + 1) denseZi
        ≤ 10000 * (m2 ^ 3 * (Nat.log 2 m2 + 1)) * 1156 := h1
      _ ≤ 10000 * ((35 * M) ^ 3 * (36 * M)) * 1156 := by gcongr
      _ = 17842860000000 * M ^ 4 := by ring
      _ ≤ 2 * 10 ^ 13 * M ^ 5 := Nat.mul_le_mul (by norm_num) hm4
  have hrow_le : iC V denseZi + rowBound ≤ 10 ^ 13 * M ^ 5 := by
    dsimp only [rowBound]
    have h1 : iC V denseZi +
        (15 + (18 * bP e + 46) + (5 * q D e + 18 * bF e + 70) +
          (50 * q D e + 15 * K₁ D + 15 * K₂ D e + 15 * Kh D e + 15 * bF e + 120) +
          (15 * K₁ D + 60)) * iC V denseZi =
        (1 + (15 + (18 * bP e + 46) + (5 * q D e + 18 * bF e + 70) +
          (50 * q D e + 15 * K₁ D + 15 * K₂ D e + 15 * Kh D e + 15 * bF e + 120) +
          (15 * K₁ D + 60))) * iC V denseZi := by ring
    have h2 : (1 + (15 + (18 * bP e + 46) + (5 * q D e + 18 * bF e + 70) +
          (50 * q D e + 15 * K₁ D + 15 * K₂ D e + 15 * Kh D e + 15 * bF e + 120) +
          (15 * K₁ D + 60))) * iC V denseZi ≤ (2000 * M) * (3 * 10 ^ 9 * M ^ 4) :=
      Nat.mul_le_mul hrowC_coeff hiC_le
    have h3 : (2000 * M) * (3 * 10 ^ 9 * M ^ 4) = 6 * 10 ^ 12 * M ^ 5 := by ring
    omega
  have hDrow_le : D * (iC V denseZi + rowBound) ≤ 10 ^ 13 * D * M ^ 5 := by
    calc D * (iC V denseZi + rowBound) ≤ D * (10 ^ 13 * M ^ 5) := Nat.mul_le_mul_left D hrow_le
      _ = 10 ^ 13 * D * M ^ 5 := by ring
  have hmisc_coeff : (5 * D + 40 * (Nat.clog 2 D + e + 1) + 360) + 6 + (10 * D + 3) + 25 + 1 + 45 ≤
      500 * D * M := by
    have h1 : M ≤ D * M := Nat.le_mul_of_pos_left M hDpos
    have h2 : D ≤ D * M := Nat.le_mul_of_pos_right D hMpos
    have h3 : 1 ≤ D * M := Nat.mul_pos hDpos hMpos
    have h4 : Nat.clog 2 D + e + 1 ≤ M := by omega
    have h5 : 500 * D * M = 500 * (D * M) := by ring
    omega
  have hmisc_le : ((5 * D + 40 * (Nat.clog 2 D + e + 1) + 360) + 6 + (10 * D + 3) + 25 + 1 + 45) *
      iC V denseZi ≤ 2 * 10 ^ 12 * D * M ^ 5 := by
    calc _ ≤ (500 * D * M) * (3 * 10 ^ 9 * M ^ 4) := Nat.mul_le_mul hmisc_coeff hiC_le
      _ = 15 * 10 ^ 11 * D * M ^ 5 := by ring
      _ ≤ 2 * 10 ^ 12 * D * M ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  have hM5_D : M ^ 5 ≤ D * M ^ 5 := Nat.le_mul_of_pos_left _ hDpos
  have hrt1' : W1x.rtTime (prec e) (bP e + 1) denseZi ≤ 7 * 10 ^ 12 * D * M ^ 5 :=
    hrt1.trans (by rw [mul_assoc (7 * 10 ^ 12)]; exact Nat.mul_le_mul_left _ hM5_D)
  have hrt2' : W1x.rtTime (2 * bF e + 12) (bF e + 1) denseZi ≤ 2 * 10 ^ 13 * D * M ^ 5 :=
    hrt2.trans (by rw [mul_assoc (2 * 10 ^ 13)]; exact Nat.mul_le_mul_left _ hM5_D)
  set C := iC V denseZi
  have hdist : (5 * D + 40 * (Nat.clog 2 D + e + 1) + 360) * C +
      (6 * C + W1x.rtTime (prec e) (bP e + 1) denseZi + W1x.rtTime (2 * bF e + 12) (bF e + 1) denseZi +
      ((10 * D + 3) * C + (25 * C + (C + D * (C + rowBound) + 45 * C)))) =
      ((5 * D + 40 * (Nat.clog 2 D + e + 1) + 360) + 6 + (10 * D + 3) + 25 + 1 + 45) * C +
      W1x.rtTime (prec e) (bP e + 1) denseZi + W1x.rtTime (2 * bF e + 12) (bF e + 1) denseZi +
      D * (C + rowBound) := by ring
  rw [hdist]
  have h10 : 10 ^ 14 * D * M ^ 5 = 2 * 10 ^ 12 * D * M ^ 5 + 7 * 10 ^ 12 * D * M ^ 5 +
      2 * 10 ^ 13 * D * M ^ 5 + 10 ^ 13 * D * M ^ 5 + 61 * 10 ^ 12 * D * M ^ 5 := by ring
  omega

private theorem mem_ecompile_look_dense {W : Type*} [DecidableEq W] [Fintype W] {K : ℕ} {A : Type*}
    [DecidableEq A] [Fintype A] {T : Type*} (conv : T → RCirc (CW W K A)) :
    ∀ (os : List (EOp T K W)) (o : EOp Unit 1 (CW W K A)), o ∈ ecompile conv os →
      (∃ g, o = EOp.g g) ∨ o = EOp.look () (respEmb W K A)
  | [], _, h => by simp [ecompile] at h
  | .g _ :: os, o, h => by
      rw [ecompile, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl ⟨_, rfl⟩
      · exact mem_ecompile_look_dense conv os o h
  | .look _ _ :: os, o, h => by
      rw [ecompile, List.mem_append, List.mem_append, List.mem_cons] at h
      rcases h with (h | rfl | h) | h
      · obtain ⟨g, -, rfl⟩ := List.mem_map.1 h
        exact Or.inl ⟨g, rfl⟩
      · exact Or.inr rfl
      · obtain ⟨g, -, rfl⟩ := List.mem_map.1 h
        exact Or.inl ⟨g, rfl⟩
      · exact mem_ecompile_look_dense conv os o h

/-- **Corollary D.2 (linear width with unified raw-wire indexed bit-cost generation & evaluation)**:
for every rotation-synthesis bound `hRz`, there exist constants `c, k` and a single fixed machine
program `gen : IBC.Prog` such that for all `D ≥ 1`, `e ≥ 0`, there is ONE linear-width two-query
elementary (`H, T, T†, CNOT`) state-preparation circuit `circ` on `CW (WDL D e) (KD D e) Unit`
satisfying:
1. `2` Boolean queries, and every operation in `circ` is either an elementary gate or a lookup
   whose target is `respEmb (WDL D e) (KD D e) Unit` (disjoint from all address/work wires);
2. `O(log D + e)` total qubits (`≤ 610 * K₂ D e`);
3. `≤ 10^7 * K₂ D e * (ℓ_w + 1)` elementary gates;
4. for every unit vector `v` and every `y` within `2^{-e}/10` of `v`, `circ` prepares `v` to clean
   error `2^{-e}` against the Boolean oracle `wordFn (Elem.gDL y)`;
5. for EVERY dyadic input `y` (`∀ x, Bd (2^bi) 2 (y x)`), the fixed program `gen` writes the
   exact serialized Boolean circuit `bs = IBC.serial (denseWidthL D e) (denseCircL D e y)` at
   indexed bit cost `≤ 10^14 * D * (⌈log₂ D⌉ + e + bi + 1)^5`;
6. running the indexed bit-cost evaluator `Refined.BitEval.evalBits` on that SAME serialized
   circuit `bs` and the raw query wires `List.ofFn (rawBitsL D e p)` of `circ` evaluates
   `wordFn (Elem.gDL y) p` exactly at indexed bit cost `≤ 10^6 * D * (⌈log₂ D⌉ + e + 1)^2`. -/
theorem cor42_elementary_linear_ibc (hRz : RzSynth) :
    ∃ (c : ℝ) (k : ℕ) (gen : IBC.Prog), ∀ (D e : ℕ) [NeZero D],
      ∃ circ : List (EOp Unit 1 (CW (WDL D e) (KD D e) Unit)),
        EOps.looks circ = 2 ∧
        (∀ o ∈ circ, (∃ g, o = EOp.g g) ∨ o = EOp.look () (respEmb (WDL D e) (KD D e) Unit)) ∧
        EOps.gates circ ≤
          10 ^ 7 * K₂ D e * (⌈c * (Real.logb 2 (10 * (8 * e + 44) * 2 ^ e) + 1) ^ k⌉₊ + 1) ∧
        Fintype.card (CW (WDL D e) (KD D e) Unit) ≤ 610 * K₂ D e ∧
        (∀ (v : Fin D → ℂ), ∑ x, ‖v x‖ ^ 2 = 1 →
          ∀ (y : Fin D → QC), ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2 →
            ‖EOps.eval (qWord (wordFn (gDL y))) circ * ket (clEL (D := D) (e := e) 0) -
                ∑ x, v x • ket (clEL (D := D) (e := e) x)‖ ≤ (1 / 2 : ℝ) ^ e) ∧
        (∀ (bi : ℕ) (y : Fin D → QC), (∀ x, Bd (2 ^ bi) 2 (y x)) →
          IBC.Writes gen (denseIn D e bi y)
            (IBC.serial (denseWidthL D e) (denseCircL D e y))
            (10 ^ 14 * D * (Nat.clog 2 D + e + bi + 1) ^ 5)) ∧
        (∀ (y : Fin D → QC) (p : (Fin (KD D e) → ZMod 2) × (St Unit × St (WDL D e))),
          let ev := Refined.BitEval.evalBits (denseWidthL D e) (denseCircLen D e)
            (List.ofFn (rawBitsL D e p)) (IBC.serial (denseWidthL D e) (denseCircL D e y))
          ev.val = wordFn (gDL y) p ∧
            ev.cost ≤ 10 ^ 6 * D * (Nat.clog 2 D + e + 1) ^ 2) := by
  obtain ⟨c, k, hw⟩ := hRz.words
  refine ⟨c, k, denseGenProg, fun D e _ => ?_⟩
  set η : ℝ := (1 / 2 : ℝ) ^ e / (10 * (8 * e + 44)) with hη
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ e := by positivity
  have hden : (0 : ℝ) < 10 * (8 * e + 44) := by positivity
  have hη0 : 0 < η := div_pos hp hden
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one hden]
    have h1 : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ 10 * (8 * e + 44) := by
      have := (Nat.cast_nonneg e : (0 : ℝ) ≤ e); linarith
    linarith
  obtain ⟨wd, hok, hlen⟩ := hw η hη0 hη1
  have hinv : 1 / η = 10 * (8 * e + 44) * 2 ^ e := by
    rw [hη, one_div_div, div_eq_mul_inv, one_div, inv_pow, inv_inv]
  rw [hinv] at hlen
  have hK := (K₂_ge D e).1
  obtain ⟨AS, _, hAS, hcS⟩ := subLG_lin (D := D) (e := e)
  obtain ⟨AU, _, hAU, hcU⟩ := udLG_lin (D := D) (e := e) hok hlen
  obtain ⟨AP, _, hAP, hcP⟩ := phLG_lin (D := D) (e := e) hok hlen
  obtain ⟨AD, _, hAD, hcD⟩ := decLG_lin (D := D) (e := e)
  obtain ⟨cS, lS, iS⟩ := hcS (PoolDL D e) (embFin (hAS.trans (by omega)))
  obtain ⟨cU, lU, iU⟩ := hcU (PoolDL D e) (embFin (hAU.trans (by omega)))
  obtain ⟨cP, lP, iP⟩ := hcP (PoolDL D e) (embFin (hAP.trans (by omega)))
  obtain ⟨cD, lD, iD⟩ := hcD (PoolDL D e) (embFin (hAD.trans (by omega)))
  refine ⟨ecompile (convDL D e) (dOpsL D e cS cU cP cD), ?_,
    fun o ho => mem_ecompile_look_dense (convDL D e) (dOpsL D e cS cU cP cD) o ho,
    gates_circL_linear lS lU lP lD, card_wiresL_le,
    fun v hv y hy => circL_err iS iU iP iD ?_ v hv y hy,
    fun bi y hb => denseGenProg_writes D e bi y hb,
    fun y p => denseCircL_bitEval D e y p⟩
  · rw [looks_ecompile, looks_dOpsL]
  · apply le_of_eq
    rw [hη]
    have h8 : (8 * (e : ℝ) + 44) ≠ 0 := by positivity
    field_simp

end FullGen

end MinorCov

end LinearQuerySynthesis

