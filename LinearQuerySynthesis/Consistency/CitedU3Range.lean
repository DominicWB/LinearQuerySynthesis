import LinearQuerySynthesis.Consistency.CitedU3Prog

/-! # Theorem F.1: ranges and size of the angle program -/

/-!
* `PIn.allIn`: every subexpression value of the program lies in the range of `W`-bit two's
  complement (static bounds `MO` node by node with powers of two, `SqC.MO_sq`, `AngC.AIn.allIn`);
* `letsIn_of`: hence `LetsIn` at every input pair with `|X|, |Y| ≤ 2^(P+1)`;
* `letsSize_prog`: the program has at most `3000 (P + m + 1)²` nodes.
-/

namespace LinearQuerySynthesis

namespace Sec6

namespace FlagAngleProof

namespace FAC

open SLC SLC.WExp Exec FbC

/-! ### Static bounds in powers of two -/

section MOp

variable {B : ℕ → ℕ} {W : ℕ}

theorem mVar {v n : ℕ} (h : B v ≤ 2 ^ n) (hn : n < W - 1) : MO B W (var v) (2 ^ n) :=
  MO.var' h (Nat.pow_lt_pow_right (by norm_num) hn)

theorem mCst {c : ℤ} {n : ℕ} (h : c.natAbs ≤ 2 ^ n) (hn : n < W - 1) : MO B W (cst c) (2 ^ n) :=
  MO.cst' h (Nat.pow_lt_pow_right (by norm_num) hn)

theorem mUp {e : WExp} {n n' : ℕ} (h : MO B W e (2 ^ n)) (hn : n ≤ n') : MO B W e (2 ^ n') :=
  MO.mono h (Nat.pow_le_pow_right (by norm_num) hn)

theorem mAdd {a b : WExp} {n : ℕ} (ha : MO B W a (2 ^ n)) (hb : MO B W b (2 ^ n))
    (hn : n + 1 < W - 1) : MO B W (add a b) (2 ^ (n + 1)) := by
  have e : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ]; ring
  have := MO.add' ha hb (by rw [e]; exact Nat.pow_lt_pow_right (by norm_num) hn)
  rwa [e] at this

theorem mSub {a b : WExp} {n : ℕ} (ha : MO B W a (2 ^ n)) (hb : MO B W b (2 ^ n))
    (hn : n + 1 < W - 1) : MO B W (sub a b) (2 ^ (n + 1)) := by
  have e : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ]; ring
  have := MO.sub' ha hb (by rw [e]; exact Nat.pow_lt_pow_right (by norm_num) hn)
  rwa [e] at this

theorem mMul {a b : WExp} {na nb : ℕ} (ha : MO B W a (2 ^ na)) (hb : MO B W b (2 ^ nb))
    (hn : na + nb < W - 1) : MO B W (mul a b) (2 ^ (na + nb)) := by
  have := MO.mul' ha hb (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) hn)
  rwa [← pow_add] at this

theorem mOne {n : ℕ} (hn : n < W - 1) : MO B W (cst 1) (2 ^ n) :=
  mCst (by simp [Nat.one_le_two_pow]) hn

theorem mGeZ {e : WExp} {n : ℕ} (h : MO B W e (2 ^ n)) (hn : n + 1 < W - 1) :
    MO B W (geZ W e) (2 ^ (n + 1)) := by
  unfold geZ
  exact mAdd (mOne (by omega)) (MO.sar' h _) hn

end MOp

theorem natAbs_two_pow (k : ℕ) : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by rw [Int.natAbs_pow]; rfl

/-- The three words of an `angOut` word are in range. -/
theorem allIn_outB {m W F p : ℕ} {G : ℕ → ℤ} (hF : (G F).natAbs ≤ 2 ^ (m + 7))
    (hp : (G p).natAbs ≤ 2 ^ (2 * m + 15)) (hp1 : (G (p + 1)).natAbs ≤ 2 ^ 0)
    (hW : 4 * m + 40 < W - 1) : ∀ ex ∈ outB m W F p, ex.AllIn W G := by
  intro ex he
  simp only [outB, List.mem_cons, List.not_mem_nil, or_false] at he
  have hT : ((twoPiNum m : ℕ) : ℤ).natAbs ≤ 2 ^ (m + 7) := by
    rw [Int.natAbs_natCast]; exact (twoPi_lt m).le
  have hC : ((2 : ℤ) ^ (m + 10)).natAbs ≤ 2 ^ (m + 7 + (m + 7)) := by
    rw [natAbs_two_pow]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2m : ((2 : ℤ) ^ m).natAbs ≤ 2 ^ (2 * m + 15) := by
    rw [natAbs_two_pow]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm1 : ((2 : ℤ) ^ m - 1).natAbs ≤ 2 ^ (2 * m + 15) := by
    have h1 := Nat.one_le_two_pow (n := m)
    rw [show (2 : ℤ) ^ m - 1 = ((2 ^ m - 1 : ℕ) : ℤ) by push_cast [h1]; ring, Int.natAbs_natCast]
    have : 2 ^ m ≤ 2 ^ (2 * m + 15) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rcases he with rfl | rfl | rfl
  · unfold outN
    exact allIn_of_MO (MO.sar' (mAdd (mMul (mVar hF (by omega)) (mCst (n := m + 7) hT (by omega))
      (by omega)) (mCst hC (by omega)) (by omega)) _)
  · unfold gE
    exact allIn_of_MO (mGeZ (mSub (mVar hp (by omega)) (mCst h2m (by omega)) (by omega)) (by omega))
  · unfold capE
    exact allIn_of_MO (mSub (mUp (mVar hp (by omega)) (n' := 0 + (2 * m + 15 + 1)) (by omega))
      (mMul (mVar hp1 (by omega)) (mSub (mVar hp (by omega)) (mCst hm1 (by omega)) (by omega))
        (by omega)) (by omega))

namespace PIn

variable {P m W : ℕ} {G : ℕ → ℤ} {X Y : ℤ} (S : PIn P m W G X Y)
include S

theorem b0 : (G 0).natAbs ≤ 2 ^ (P + 1) := by rw [S.h0]; exact S.nX
theorem b1 : (G 1).natAbs ≤ 2 ^ (P + 1) := by rw [S.h1]; exact S.nY
theorem b2 : (G 2).natAbs ≤ 2 ^ (P + 1) := by
  rw [S.aX_val]; exact natAbs_le_pow (by rw [abs_abs]; exact S.bX)
theorem b3 : (G 3).natAbs ≤ 2 ^ (P + 1) := by
  rw [S.aY_val]; exact natAbs_le_pow (by rw [abs_abs]; exact S.bY)
theorem b4 : (G 4).natAbs ≤ 2 ^ 0 := by rw [S.ord_val]; split_ifs <;> simp
theorem b5 : (G 5).natAbs ≤ 2 ^ (P + 1) := by rw [S.mx_val]; exact natAbs_le_pow S.mx_bd
theorem b7 : (G 7).natAbs ≤ 2 ^ 0 := by rw [S.nz_val]; split_ifs <;> simp
theorem bN1 : (G 8).natAbs ≤ 4 ^ K1 P m := by rw [S.n1_val, Int.natAbs_natCast]; exact S.n1_lt.le
theorem bR : (G (pR P m)).natAbs ≤ 2 ^ K1 P m := S.sq1.bd (u := K1 P m - 1) (by fomega)
theorem bS : (G (o2 P m)).natAbs ≤ 2 ^ Qc P m := by
  rw [S.sI_val, Int.natAbs_natCast]; exact sInt_le
theorem bN2 : (G (o2 P m + 1)).natAbs ≤ 4 ^ (Qc P m + 1) := by
  rw [S.n2_val, Int.natAbs_natCast]; exact n2_le.le
theorem bFa : (G (pFa P m)).natAbs ≤ 2 ^ (m + 7) := by
  have h := S.ang1.floor_bd
  exact natAbs_le_pow (by rw [abs_of_nonneg h.1]; exact h.2)
theorem bFt : (G (pFt P m)).natAbs ≤ 2 ^ (m + 7) := by
  have h := S.ang2.floor_bd
  exact natAbs_le_pow (by rw [abs_of_nonneg h.1]; exact h.2)
theorem bCa : (G (o3 P m + 2)).natAbs ≤ 2 ^ m := by
  rw [S.outA.1, Int.natAbs_natCast]; exact (angOut_lt m _).le

theorem allIn1 : ∀ ex ∈ blk1 m W, ex.AllIn W G := by
  have hW := S.hW
  intro ex he
  simp only [blk1, List.mem_cons, List.not_mem_nil, or_false] at he
  have h4 : ((4 : ℤ) ^ (m + 8)).natAbs ≤ 2 ^ (2 * m + 16) := by
    rw [show (4 : ℤ) ^ (m + 8) = 2 ^ (2 * m + 16) by
      rw [show 2 * m + 16 = 2 * (m + 8) by ring, pow_mul]; norm_num, natAbs_two_pow]
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold absE
    exact allIn_of_MO (mMul (mSub (mMul (mCst (n := 1) (by norm_num) (by omega))
      (mGeZ (mVar S.b0 (by omega)) (by omega)) (by omega)) (mOne (by omega)) (by omega))
      (mVar S.b0 (by omega)) (by omega))
  · unfold absE
    exact allIn_of_MO (mMul (mSub (mMul (mCst (n := 1) (by norm_num) (by omega))
      (mGeZ (mVar S.b1 (by omega)) (by omega)) (by omega)) (mOne (by omega)) (by omega))
      (mVar S.b1 (by omega)) (by omega))
  · exact allIn_of_MO (mGeZ (mSub (mSub (mVar S.b3 (by omega)) (mVar S.b2 (by omega)) (by omega))
      (mOne (by omega)) (by omega)) (by omega))
  · exact allIn_of_MO (mAdd (mUp (mVar S.b2 (by omega)) (n' := 0 + (P + 1 + 1)) (by omega))
      (mMul (mVar S.b4 (by omega)) (mSub (mVar S.b3 (by omega)) (mVar S.b2 (by omega)) (by omega))
        (by omega)) (by omega))
  · exact allIn_of_MO (mSub (mUp (mVar S.b3 (by omega)) (n' := 0 + (P + 1 + 1)) (by omega))
      (mMul (mVar S.b4 (by omega)) (mSub (mVar S.b3 (by omega)) (mVar S.b2 (by omega)) (by omega))
        (by omega)) (by omega))
  · exact allIn_of_MO (mGeZ (mSub (mVar S.b5 (by omega)) (mOne (by omega)) (by omega)) (by omega))
  · exact allIn_of_MO (mMul (mAdd (mMul (mVar S.b0 (by omega)) (mVar S.b0 (by omega)) (by omega))
      (mMul (mVar S.b1 (by omega)) (mVar S.b1 (by omega)) (by omega)) (by omega))
      (mCst h4 (by omega)) (by omega))

theorem allIn2 : ∀ ex ∈ blk2 P m W, ex.AllIn W G := by
  have hW := S.hW
  intro ex he
  simp only [blk2, List.mem_cons, List.not_mem_nil, or_false] at he
  have hc : (clipC P m).natAbs ≤ 2 ^ K1 P m := by
    rw [clipC, show (3 : ℤ) * 2 ^ (P + m + 6) = ((3 * 2 ^ (P + m + 6) : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast, show K1 P m = P + m + 6 + 4 by unfold K1; omega, pow_add 2 (P + m + 6) 4]
    omega
  have h4 : ((4 : ℤ) ^ Qc P m).natAbs ≤ 2 ^ (Qc P m + Qc P m) := by
    rw [show (4 : ℤ) ^ Qc P m = 2 ^ (Qc P m + Qc P m) by
      rw [← two_mul, pow_mul]; norm_num, natAbs_two_pow]
  rcases he with rfl | rfl
  · exact allIn_of_MO (mSub (mUp (mVar S.bR (by fomega)) (n' := K1 P m + 1 + 1 + (K1 P m + 1))
      (by omega)) (mMul (mGeZ (mSub (mVar S.bR (by fomega)) (mCst hc (by fomega)) (by fomega))
        (by fomega)) (mSub (mVar S.bR (by fomega)) (mCst hc (by fomega)) (by fomega)) (by fomega))
      (by fomega))
  · exact allIn_of_MO (mSub (mCst (n := Qc P m + Qc P m) h4 (by fomega))
      (mMul (mVar S.bS (by fomega)) (mVar S.bS (by fomega)) (by fomega)) (by fomega))

/-- **The program is in range** at its inputs. -/
theorem allIn : ∀ ex ∈ prog P m W, ex.AllIn W G := by
  have hW := S.hW
  intro ex he
  simp only [prog, blk3, List.mem_append] at he
  rcases he with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact S.allIn1 ex h1
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h2
    exact allIn_of_MO (SqC.MO_sq W (K1 P m) S.bN1 (fun v hv => S.sq1.bd hv) (by fomega) u.2)
  · exact AngC.AIn.allIn W (precA m) (m + 6) S.ang1 (by omega) ex h3
  · exact S.allIn2 ex h4
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h5
    exact allIn_of_MO (SqC.MO_sq W (Qc P m + 1) S.bN2 (fun v hv => S.sq2.bd hv) (by fomega) u.2)
  · exact AngC.AIn.allIn W (precA m) (m + 6) S.ang2 (by fomega) ex h6
  · exact allIn_outB S.bFa S.outA.2.1 S.outA.2.2 (by omega) ex h7
  · simp only [List.mem_singleton] at h8
    subst h8
    exact allIn_of_MO (mMul (mVar S.b7 (by omega)) (mVar S.bCa (by omega)) (by omega))
  · exact allIn_outB S.bFt S.outT.2.1 S.outT.2.2 (by omega) ex h9

end PIn

/-- **The fixed point of the program** at inputs `X = x 0`, `Y = x 1`. -/
theorem pin_of {P m W : ℕ} (x : ℕ → ℤ) (hx0 : |x 0| ≤ 2 ^ (P + 1)) (hx1 : |x 1| ≤ 2 ^ (P + 1))
    (hW : 6 * (P + m) + (precA m + 3) * (m + 6 + 1) + 99 < W - 1) :
    PIn P m W (letsEval (prog P m W) x 2) (x 0) (x 1) :=
  ⟨isFix_letsEval (prog_ok P m W) x, letsEval_lt _ _ _ (by norm_num),
    letsEval_lt _ _ _ (by norm_num), hx0, hx1, hW⟩

/-- **The program is in range** at every input pair with `|X|, |Y| ≤ 2^(P+1)`. -/
theorem letsIn_of {P m W : ℕ} (x : ℕ → ℤ) (hx0 : |x 0| ≤ 2 ^ (P + 1)) (hx1 : |x 1| ≤ 2 ^ (P + 1))
    (hW : 6 * (P + m) + (precA m + 3) * (m + 6 + 1) + 99 < W - 1) :
    LetsIn W (prog P m W) x 2 :=
  LetsIn_of_fix W _ x 2 (prog_ok P m W) fun _ hj =>
    (pin_of x hx0 hx1 hW).allIn _ (List.getElem_mem hj)

/-! ### Size -/

theorem letsSize_prog (P m W : ℕ) : letsSize (prog P m W) ≤ 3000 * (P + m + 1) ^ 2 := by
  unfold prog
  simp only [letsSize_append]
  have h1 : letsSize (blk1 m W) ≤ 100 := by simp [letsSize, blk1, absE, size, size_geZ]
  have h2 : letsSize (SqC.Sq W (K1 P m) 8 9) ≤ (P + m + 10) * 15 := SqC.letsSize_Sq W (K1 P m) 8 9
  have h3 := AngC.letsSize_Ang W (precA m) (m + 6) 5 6 (oA1 P m)
  have h4 : letsSize (blk2 P m W) ≤ 100 := by simp [letsSize, blk2, size, size_geZ]
  have h5 : letsSize (SqC.Sq W (Qc P m + 1) (o2 P m + 1) (oS2 P m)) ≤ (P + m + 9) * 15 :=
    SqC.letsSize_Sq W (Qc P m + 1) (o2 P m + 1) (oS2 P m)
  have h6 := AngC.letsSize_Ang W (precA m) (m + 6) (pC P m) (o2 P m) (oA2 P m)
  have h7 : letsSize (blk3 P m W) ≤ 100 := by
    simp [letsSize, blk3, outB, outN, gE, capE, size, size_geZ]
  have hA : (3 * (m + 6) + 8) * (3 * (m + 6) + 20) ≤ 988 * ((P + m + 1) * (P + m + 1)) := by
    have := Nat.mul_le_mul (show 3 * (m + 6) + 8 ≤ 26 * (P + m + 1) by omega)
      (show 3 * (m + 6) + 20 ≤ 38 * (P + m + 1) by omega)
    calc _ ≤ 26 * (P + m + 1) * (38 * (P + m + 1)) := this
      _ = 988 * ((P + m + 1) * (P + m + 1)) := by ring
  have hL : P + m + 1 ≤ (P + m + 1) * (P + m + 1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [sq]
  omega

end FAC

end FlagAngleProof

end Sec6

end LinearQuerySynthesis
