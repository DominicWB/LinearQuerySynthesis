import LinearQuerySynthesis.Consistency.MinorCov.DenseLinRawCircuit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.RootTab
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Isqrt

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-!
# Indexed bit-cost machine subroutines for gate emission and integer angle search

Provides reusable first-order `IBC.Prog` subroutines and exact `Runs` / cost specifications:
* machine helpers (`mov_ra'`, `emit_rr`, `emitGateRR`, `emitGateRR_runs`, `ite_pos_runs`, `ite_neg_runs`, `rep_runs`);
* `clog2P` (`Nat.clog 2 N` and `2 ^ Nat.clog 2 N`) and `pow2P` (`2 ^ k`);
* scale-invariant integer angle search `intAngleIdx` (`intAngleIdx_eq_angleIdx`) and `angleIdxP`
  running on root tables produced by `IBC.W1x.rtP`;
* `emitParP`, `emitEqP`, `emitLtP` writing `IBC.serial v` of `parGt`, `eqGt`, `ltGt` directly
  to the output tape.
-/

namespace LinearQuerySynthesis

namespace MinorCov

open Exec Gen SLC IBC IBC.W1x

/-! ### 1. Machine helpers -/

section MachHelpers

/-- Read an array cell `A[reg idx]` into register `d`. -/
theorem mov_ra' (d A idx : ℕ) (s : St) (v : ℤ) {V Zi : ℕ}
    (hv : s.arr A (s.reg idx).toNat = v) (hd : d < 2 ^ Zi) (hA : A < 2 ^ Zi) (hi : idx < 2 ^ Zi)
    (hvi : (s.reg idx).natAbs < 2 ^ V) (hvv : v.natAbs < 2 ^ V) :
    Runs (.ins (.mov (.reg d) (.idx A idx))) s (s.setReg d v) (iC V Zi) := by
  refine ⟨by show s.setReg d (s.arr A (s.reg idx).toNat) = _; rw [hv], ?_⟩
  show (acc idx (s.reg idx) + (A.size + acc (s.reg idx).toNat (s.arr A (s.reg idx).toNat))) +
      acc d (s.arr A (s.reg idx).toNat) ≤ _
  rw [hv]
  have e1 := acc_le hi hvi
  have e2 : A.size ≤ Zi := Nat.size_le.2 hA
  have ht : (s.reg idx).toNat < 2 ^ V := lt_of_le_of_lt (by omega) hvi
  have e3 := acc_le ht hvv
  have e4 := acc_le hd hvv
  have e5 := acc_le_Q V Zi
  unfold iC
  omega

/-- Immediate move into a register. -/
theorem mov_ri' (d : ℕ) (k : ℤ) (s : St) {V Zi : ℕ} (hd : d < 2 ^ Zi) (hk : k.natAbs < 2 ^ V) :
    Runs (.ins (.mov (.reg d) (.imm k))) s (s.setReg d k) (iC V Zi) :=
  mov_ri d k s hd hk

/-- Emit `w` low bits of an immediate `k` (with `w ≤ V`, `w, k < 2^V`). -/
theorem emit_ii (w k : ℕ) (s : St) {V Zi : ℕ} (hwV : w ≤ V) (hw : w < 2 ^ V) (hk : k < 2 ^ V) :
    Runs (.ins (.emit (.imm w) (.imm k))) s { s with out := s.out ++ bitsN w k } (iC V Zi) := by
  refine ⟨by simp [Prog.run, Ins.run, Arg.val], ?_⟩
  show ((w : ℤ).natAbs.size + 1) + ((k : ℤ).natAbs.size + 1) + (((w : ℤ)).toNat + 1) ≤ _
  have e1 := imm_le_Q (k := (w : ℤ)) Zi (natAbs_lt hw)
  have e2 := imm_le_Q (k := (k : ℤ)) Zi (natAbs_lt hk)
  have e3 := acc_le_Q V Zi
  have e4 : ((w : ℤ)).toNat = w := Int.toNat_natCast w
  rw [e4]; unfold iC; omega

/-- Emit `reg rW` low bits of `reg rX` (with `w ≤ V`). -/
theorem emit_rr (rW rX : ℕ) (w x : ℕ) (s : St) {V Zi : ℕ}
    (hW : s.reg rW = w) (hX : s.reg rX = x) (hrW : rW < 2 ^ Zi) (hrX : rX < 2 ^ Zi)
    (hwV : w ≤ V) (hw : w < 2 ^ V) (hx : x < 2 ^ V) :
    Runs (.ins (.emit (.reg rW) (.reg rX))) s { s with out := s.out ++ bitsN w x } (iC V Zi) := by
  refine ⟨by simp [Prog.run, Ins.run, Arg.val, hW, hX], ?_⟩
  show acc rW (s.reg rW) + acc rX (s.reg rX) + ((s.reg rW).toNat + 1) ≤ _
  rw [hW, hX]
  have e1 := acc_le hrW (natAbs_lt hw)
  have e2 := acc_le hrX (natAbs_lt hx)
  have e3 := acc_le_Q V Zi
  have e4 : ((w : ℤ)).toNat = w := Int.toNat_natCast w
  rw [e4]; unfold iC; omega

/-- Emit `reg rW` low bits of immediate `k` (with `w ≤ V`). -/
theorem emit_ri (rW : ℕ) (w k : ℕ) (s : St) {V Zi : ℕ}
    (hW : s.reg rW = w) (hrW : rW < 2 ^ Zi) (hwV : w ≤ V) (hw : w < 2 ^ V) (hk : k < 2 ^ V) :
    Runs (.ins (.emit (.reg rW) (.imm k))) s { s with out := s.out ++ bitsN w k } (iC V Zi) := by
  refine ⟨by simp [Prog.run, Ins.run, Arg.val, hW], ?_⟩
  show acc rW (s.reg rW) + ((k : ℤ).natAbs.size + 1) + ((s.reg rW).toNat + 1) ≤ _
  rw [hW]
  have e1 := acc_le hrW (natAbs_lt hw)
  have e2 := imm_le_Q (k := (k : ℤ)) Zi (natAbs_lt hk)
  have e3 := acc_le_Q V Zi
  have e4 : ((w : ℤ)).toNat = w := Int.toNat_natCast w
  rw [e4]; unfold iC; omega

/-- Emit one serialized gate `(tag, a, b)` at width `reg rV`. -/
def emitGateRR (rV tag rA rB : ℕ) : Prog :=
  .seq (.ins (.emit (.imm 3) (.imm tag)))
    (.seq (.ins (.emit (.reg rV) (.reg rA))) (.ins (.emit (.reg rV) (.reg rB))))

/-- Emit a constant gate `Gt.const c` (`tag = c`, operands `0, 0`) at width `reg rV`. -/
def emitConstP (rV : ℕ) (c : ℕ) : Prog :=
  .seq (.ins (.emit (.imm 3) (.imm c)))
    (.seq (.ins (.emit (.reg rV) (.imm 0))) (.ins (.emit (.reg rV) (.imm 0))))

theorem emitGateRR_runs (rV tag rA rB v a b : ℕ) (s : St) {V Zi : ℕ}
    (hV3 : 3 ≤ V) (hvV : v ≤ V) (hv : v < 2 ^ V) (ht : tag < 2 ^ V) (ha : a < 2 ^ V) (hb : b < 2 ^ V)
    (hrV : rV < 2 ^ Zi) (hrA : rA < 2 ^ Zi) (hrB : rB < 2 ^ Zi)
    (sV : s.reg rV = v) (sA : s.reg rA = a) (sB : s.reg rB = b) :
    Runs (emitGateRR rV tag rA rB) s
      { s with out := s.out ++ (bitsN 3 tag ++ (bitsN v a ++ bitsN v b)) } (3 * iC V Zi) := by
  have h3 : 3 < 2 ^ V := lt_of_lt_of_le (by norm_num : 3 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV3)
  have r1 := emit_ii (Zi := Zi) 3 tag s hV3 h3 ht
  have r2 := emit_rr rV rA v a { s with out := s.out ++ bitsN 3 tag } sV sA hrV hrA hvV hv ha
  have r3 := emit_rr rV rB v b { s with out := (s.out ++ bitsN 3 tag) ++ bitsN v a }
    sV sB hrV hrB hvV hv hb
  have h := r1.seq (r2.seq r3)
  refine ⟨?_, h.2.trans (by omega)⟩
  exact h.1.trans (by simp only [List.append_assoc])

theorem emitConstP_runs (rV c v : ℕ) (s : St) {V Zi : ℕ}
    (hV3 : 3 ≤ V) (hvV : v ≤ V) (hv : v < 2 ^ V) (hc : c < 2 ^ V) (hrV : rV < 2 ^ Zi)
    (sV : s.reg rV = v) :
    Runs (emitConstP rV c) s
      { s with out := s.out ++ (bitsN 3 c ++ (bitsN v 0 ++ bitsN v 0)) } (3 * iC V Zi) := by
  have h3 : 3 < 2 ^ V := lt_of_lt_of_le (by norm_num : 3 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV3)
  have h0 : 0 < 2 ^ V := Nat.two_pow_pos V
  have r1 := emit_ii (Zi := Zi) 3 c s hV3 h3 hc
  have r2 := emit_ri rV v 0 { s with out := s.out ++ bitsN 3 c } sV hrV hvV hv h0
  have r3 := emit_ri rV v 0 { s with out := (s.out ++ bitsN 3 c) ++ bitsN v 0 } sV hrV hvV hv h0
  have h := r1.seq (r2.seq r3)
  refine ⟨?_, h.2.trans (by omega)⟩
  exact h.1.trans (by simp only [List.append_assoc])

theorem gateBits_const0 (v : ℕ) :
    Kill.gateBits v (Gt.const 0) = bitsN 3 0 ++ (bitsN v 0 ++ bitsN v 0) := rfl

theorem gateBits_const1 (v : ℕ) :
    Kill.gateBits v (Gt.const 1) = bitsN 3 1 ++ (bitsN v 0 ++ bitsN v 0) := rfl

theorem gateBits_and (v a b : ℕ) :
    Kill.gateBits v (Gt.and a b) = bitsN 3 3 ++ (bitsN v a ++ bitsN v b) := rfl

theorem gateBits_xor (v a b : ℕ) :
    Kill.gateBits v (Gt.xor a b) = bitsN 3 4 ++ (bitsN v a ++ bitsN v b) := rfl

theorem ite_pos_runs {c : ℕ} {p q : Prog} {s s' : St} {T V Zi : ℕ}
    (hc : c < 2 ^ Zi) (hv : (s.reg c).natAbs < 2 ^ V) (hpos : s.reg c ≠ 0)
    (hp : Runs p s s' T) :
    Runs (.ite (.reg c) p q) s s' (iC V Zi + T) := by
  refine ⟨?_, ?_⟩
  · rw [run_ite_pos (.reg c) p q s hpos]; exact hp.1
  · rw [run_ite_pos (.reg c) p q s hpos]
    have e1 := acc_le hc hv
    have e2 := acc_le_Q V Zi
    have e3 := hp.2
    show acc c (s.reg c) + 1 + (p.run s).cost ≤ _
    unfold iC; omega

theorem ite_neg_runs {c : ℕ} {p q : Prog} {s s' : St} {T V Zi : ℕ}
    (hc : c < 2 ^ Zi) (h0 : s.reg c = 0) (hq : Runs q s s' T) :
    Runs (.ite (.reg c) p q) s s' (iC V Zi + T) := by
  refine ⟨?_, ?_⟩
  · rw [run_ite_neg _ _ _ _ (by show ¬ s.reg c ≠ 0; exact not_not.2 h0)]; exact hq.1
  · rw [run_ite_neg _ _ _ _ (by show ¬ s.reg c ≠ 0; exact not_not.2 h0)]
    have e1 := acc_le (Z := V) (x := s.reg c) hc (by rw [h0]; simp)
    have e2 := acc_le_Q V Zi
    have e3 := hq.2
    show acc c (s.reg c) + 1 + (q.run s).cost ≤ _
    unfold iC; omega

theorem rep_runs {r m B V Zi : ℕ} {body : Prog} {s : St} (I : ℕ → St → Prop)
    (hr : r < 2 ^ Zi) (hm : s.reg r = m) (hmV : m < 2 ^ V)
    (hstep : ∀ j t, I (j + 1) t → I j (body.run t).val ∧ (body.run t).cost ≤ B)
    (h0 : I m s) :
    I 0 ((Prog.rep (.reg r) body).run s).val ∧
      ((Prog.rep (.reg r) body).run s).cost ≤ iC V Zi + m * (iC V Zi + B) := by
  obtain ⟨hI, hC⟩ := rep_rule r body s m hm I B hstep h0
  refine ⟨hI, hC.trans ?_⟩
  have e1 := acc_le_iC hr hmV
  have e2 := cN_le_iC Zi hmV
  have e3 : m * (cN m 1 + B) ≤ m * (iC V Zi + B) := Nat.mul_le_mul_left m (by omega)
  omega

end MachHelpers

/-! ### 2. `pow2P` and `clog2P` -/

section ArithSubs

/-- `pow2P rExp rOut`: computes `rOut := 2 ^ (reg rExp)`. Touches only `rOut`. -/
def pow2P (rExp rOut : ℕ) : Prog :=
  .seq (.ins (.mov (.reg rOut) (.imm 1)))
    (.rep (.reg rExp) (.ins (.op .mul (.reg rOut) (.reg rOut) (.imm 2))))

theorem pow2P_spec (rExp rOut e V Zi : ℕ) (s : St)
    (hne : rOut ≠ rExp) (hExp : rExp < 2 ^ Zi) (hOut : rOut < 2 ^ Zi)
    (hV : e + 2 ≤ V) (he : s.reg rExp = e) :
    ∃ s', Runs (pow2P rExp rOut) s s' ((2 * e + 2) * iC V Zi) ∧
      s'.reg rOut = ((2 ^ e : ℕ) : ℤ) ∧
      (∀ j, j ≠ rOut → s'.reg j = s.reg j) ∧ s'.arr = s.arr ∧ s'.out = s.out := by
  have h1V : (1 : ℕ) < 2 ^ V := Nat.one_lt_two_pow (by omega)
  have h2V : (2 : ℕ) < 2 ^ V :=
    lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have heV : e < 2 ^ V := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have r1 := mov_ri' rOut 1 s hOut (natAbs_lt h1V)
  set s1 := s.setReg rOut 1
  have hs1e : s1.reg rExp = e := by rw [setReg_reg_ne _ _ hne.symm, he]
  let I : ℕ → St → Prop := fun j t => j ≤ e ∧
    t.reg rOut = ((2 ^ (e - j) : ℕ) : ℤ) ∧
    (∀ r, r ≠ rOut → t.reg r = s.reg r) ∧ t.arr = s.arr ∧ t.out = s.out
  have hstep : ∀ j t, I (j + 1) t →
      I j ((Prog.ins (.op .mul (.reg rOut) (.reg rOut) (.imm 2))).run t).val ∧
      ((Prog.ins (.op .mul (.reg rOut) (.reg rOut) (.imm 2))).run t).cost ≤ iC V Zi := by
    intro j t ⟨hj, htO, htfr, hta, hto⟩
    have hlt1 : 2 ^ (e - (j + 1)) < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hlt2 : 2 ^ (e - j) < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hmul : 2 ^ (e - (j + 1)) * 2 = 2 ^ (e - j) := by
      rw [← pow_succ]; congr 1; omega
    have hr := op_ri' .mul rOut rOut 2 t ((2 ^ (e - j) : ℕ) : ℤ)
      (by show t.reg rOut * 2 = _; rw [htO, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_mul, hmul])
      hOut hOut (by rw [htO]; exact natAbs_lt hlt1) (natAbs_lt h2V) (natAbs_lt hlt2)
    rw [hr.1]
    refine ⟨⟨by omega, by simp, fun r hr' => by rw [setReg_reg_ne _ _ hr', htfr r hr'], hta, hto⟩, hr.2⟩
  have hI0 : I e s1 := ⟨le_rfl, by simp [s1], fun r hr' => setReg_reg_ne _ _ hr', rfl, rfl⟩
  obtain ⟨⟨_, hO, hfr, ha, ho⟩, hC⟩ := rep_runs I hExp hs1e heV hstep hI0
  have hrep : Runs (.rep (.reg rExp) (.ins (.op .mul (.reg rOut) (.reg rOut) (.imm 2)))) s1 _
      (iC V Zi + e * (iC V Zi + iC V Zi)) := ⟨rfl, hC⟩
  have hall := r1.seq hrep
  refine ⟨_, hall.mono ?_, by simpa using hO, hfr, ha, ho⟩
  have e2 : (2 * e + 2) * iC V Zi = iC V Zi + (iC V Zi + e * (iC V Zi + iC V Zi)) := by ring
  omega

/-- `clog2P rN rCap rOut rP rC`: computes `rOut = Nat.clog 2 N` and `rP = 2 ^ Nat.clog 2 N`
whenever `N ≤ 2 ^ cap` (and `0, 1` when `N = 0`). Touches only `rOut, rP, rC`. -/
def clog2P (rN rCap rOut rP rC : ℕ) : Prog :=
  .seq (.ins (.mov (.reg rOut) (.imm 0)))
  (.seq (.ins (.mov (.reg rP) (.imm 1)))
    (.rep (.reg rCap)
      (.seq (.ins (.op .lt (.reg rC) (.reg rP) (.reg rN)))
        (.ite (.reg rC)
          (.seq (.ins (.op .mul (.reg rP) (.reg rP) (.imm 2)))
            (.ins (.op .add (.reg rOut) (.reg rOut) (.imm 1))))
          .skip))))

theorem clog2P_spec (rN rCap rOut rP rC N cap V Zi : ℕ) (s : St)
    (h1 : rOut ≠ rN) (h2 : rOut ≠ rCap) (h3 : rOut ≠ rP) (h4 : rOut ≠ rC)
    (h5 : rP ≠ rN) (h6 : rP ≠ rCap) (h7 : rP ≠ rC)
    (h8 : rC ≠ rN) (_h9 : rC ≠ rCap)
    (hrN : rN < 2 ^ Zi) (hrCap : rCap < 2 ^ Zi) (hrOut : rOut < 2 ^ Zi)
    (hrP : rP < 2 ^ Zi) (hrC : rC < 2 ^ Zi)
    (hcap : N ≤ 2 ^ cap) (hV : Nat.clog 2 N + 2 ≤ V) (hcapV : cap < 2 ^ V)
    (hsN : s.reg rN = N) (hsCap : s.reg rCap = cap) :
    ∃ s', Runs (clog2P rN rCap rOut rP rC) s s' ((5 * cap + 3) * iC V Zi) ∧
      s'.reg rOut = ((Nat.clog 2 N : ℕ) : ℤ) ∧
      s'.reg rP = ((2 ^ Nat.clog 2 N : ℕ) : ℤ) ∧
      (∀ j, j ≠ rOut → j ≠ rP → j ≠ rC → s'.reg j = s.reg j) ∧
      s'.arr = s.arr ∧ s'.out = s.out := by
  have h1V : (1 : ℕ) < 2 ^ V := Nat.one_lt_two_pow (by omega)
  have h2V : (2 : ℕ) < 2 ^ V :=
    lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h0V : (0 : ℕ) < 2 ^ V := Nat.two_pow_pos V
  have hNV : N < 2 ^ V :=
    lt_of_le_of_lt (Nat.le_pow_clog (b := 2) (by norm_num) N) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hclog_le : Nat.clog 2 N ≤ cap := Nat.clog_le_of_le_pow hcap
  have r1 := mov_ri' rOut 0 s hrOut (natAbs_lt h0V)
  set s1 := s.setReg rOut 0
  have r2 := mov_ri' rP 1 s1 hrP (natAbs_lt h1V)
  set s2 := s1.setReg rP 1
  have hs2N : s2.reg rN = N := by
    rw [setReg_reg_ne _ _ h5.symm, setReg_reg_ne _ _ h1.symm, hsN]
  have hs2Cap : s2.reg rCap = cap := by
    rw [setReg_reg_ne _ _ h6.symm, setReg_reg_ne _ _ h2.symm, hsCap]
  let body := Prog.seq (.ins (.op .lt (.reg rC) (.reg rP) (.reg rN)))
    (.ite (.reg rC)
      (.seq (.ins (.op .mul (.reg rP) (.reg rP) (.imm 2)))
        (.ins (.op .add (.reg rOut) (.reg rOut) (.imm 1))))
      .skip)
  let I : ℕ → St → Prop := fun j t => j ≤ cap ∧
    t.reg rOut = ((min (cap - j) (Nat.clog 2 N) : ℕ) : ℤ) ∧
    t.reg rP = ((2 ^ min (cap - j) (Nat.clog 2 N) : ℕ) : ℤ) ∧
    (∀ r, r ≠ rOut → r ≠ rP → r ≠ rC → t.reg r = s.reg r) ∧
    t.arr = s.arr ∧ t.out = s.out
  have hstep : ∀ j t, I (j + 1) t → I j (body.run t).val ∧ (body.run t).cost ≤ 4 * iC V Zi := by
    intro j t ⟨hj, htO, htP, htfr, hta, hto⟩
    set k := cap - (j + 1)
    set m := min k (Nat.clog 2 N)
    have htN : t.reg rN = N := by rw [htfr rN h1.symm h5.symm h8.symm, hsN]
    have hm_le : m ≤ cap := by omega
    have hm_cl : m ≤ Nat.clog 2 N := Nat.min_le_right _ _
    have hPmV : 2 ^ m < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hmV : m < 2 ^ V := lt_of_le_of_lt hm_le hcapV
    -- Is `2^m < N`? Exactly when `m < Nat.clog 2 N` (which holds iff `k < Nat.clog 2 N`)!
    have hlt_iff : 2 ^ m < N ↔ k < Nat.clog 2 N := by
      constructor
      · intro hlt
        by_contra hge
        have hmEq : m = Nat.clog 2 N := Nat.min_eq_right (by omega)
        rw [hmEq] at hlt
        have := Nat.le_pow_clog (b := 2) (by norm_num) N
        omega
      · intro hlt
        have hmEq : m = k := Nat.min_eq_left (by omega)
        rw [hmEq]
        by_contra hge
        have hle : N ≤ 2 ^ k := by omega
        have := Nat.clog_le_of_le_pow hle
        omega
    by_cases hlt : k < Nat.clog 2 N
    · have h2m : 2 ^ m < N := hlt_iff.2 hlt
      have hm_eq : m = k := Nat.min_eq_left (by omega)
      have hmin_next : min (cap - j) (Nat.clog 2 N) = m + 1 := by omega
      have hPnext : 2 ^ (m + 1) < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hm1V : m + 1 < 2 ^ V := lt_of_le_of_lt (by omega : m + 1 ≤ cap) hcapV
      have rop := op_rr' .lt rC rP rN t 1
        (by show (if t.reg rP < t.reg rN then 1 else 0) = 1
            rw [htP, htN]; exact ite_eq_left (by exact_mod_cast h2m))
        hrC hrP hrN (by rw [htP]; exact natAbs_lt hPmV) (by rw [htN]; exact natAbs_lt hNV)
        (natAbs_lt h1V)
      set t1 := t.setReg rC 1
      have ht1P : t1.reg rP = ((2 ^ m : ℕ) : ℤ) := by rw [setReg_reg_ne _ _ h7, htP]
      have ht1O : t1.reg rOut = (m : ℤ) := by rw [setReg_reg_ne _ _ h4, htO]
      have rmul := op_ri' .mul rP rP 2 t1 ((2 ^ (m + 1) : ℕ) : ℤ)
        (by show t1.reg rP * 2 = _; rw [ht1P]; push_cast; rw [pow_succ])
        hrP hrP (by rw [ht1P]; exact natAbs_lt hPmV) (natAbs_lt h2V) (natAbs_lt hPnext)
      set t2 := t1.setReg rP ((2 ^ (m + 1) : ℕ) : ℤ)
      have ht2O : t2.reg rOut = (m : ℤ) := by rw [setReg_reg_ne _ _ h3, ht1O]
      have radd := op_ri' .add rOut rOut 1 t2 ((m + 1 : ℕ) : ℤ)
        (by show t2.reg rOut + 1 = _; rw [ht2O]; push_cast; rfl)
        hrOut hrOut (by rw [ht2O]; exact natAbs_lt hmV) (natAbs_lt h1V) (natAbs_lt hm1V)
      have rite := ite_pos_runs (q := .skip) hrC (by rw [setReg_reg_self]; exact natAbs_lt h1V)
        (by rw [setReg_reg_self]; norm_num) (rmul.seq radd)
      have hall := rop.seq rite
      rw [hall.1]
      refine ⟨⟨by omega, by simp [hmin_next],
        by rw [setReg_reg_ne _ _ h3.symm]; simp [t2, hmin_next],
        fun r r1 r2 r3 => by
          rw [setReg_reg_ne _ _ r1, setReg_reg_ne _ _ r2, setReg_reg_ne _ _ r3, htfr r r1 r2 r3],
        hta, hto⟩, hall.2.trans (by omega)⟩
    · have h2m : ¬ (2 ^ m < N) := fun h => hlt (hlt_iff.1 h)
      have hmin_next : min (cap - j) (Nat.clog 2 N) = m := by omega
      have rop := op_rr' .lt rC rP rN t 0
        (by show (if t.reg rP < t.reg rN then 1 else 0) = 0
            rw [htP, htN]; exact ite_eq_right (by intro h; exact h2m (by exact_mod_cast h)))
        hrC hrP hrN (by rw [htP]; exact natAbs_lt hPmV) (by rw [htN]; exact natAbs_lt hNV)
        (natAbs_lt h0V)
      set t1 := t.setReg rC 0
      have rite := ite_neg_runs (V := V)
        (p := .seq (.ins (.op .mul (.reg rP) (.reg rP) (.imm 2)))
          (.ins (.op .add (.reg rOut) (.reg rOut) (.imm 1))))
        hrC (by simp [t1]) (Runs.skip t1)
      have hall := rop.seq rite
      rw [hall.1]
      refine ⟨⟨by omega,
        by rw [setReg_reg_ne _ _ h4, htO, hmin_next],
        by rw [setReg_reg_ne _ _ h7, htP, hmin_next],
        fun r r1 r2 r3 => by rw [setReg_reg_ne _ _ r3, htfr r r1 r2 r3],
        hta, hto⟩, hall.2.trans (by omega)⟩
  have hI0 : I cap s2 := by
    refine ⟨le_rfl, ?_, ?_, ?_, rfl, rfl⟩
    · rw [setReg_reg_ne _ _ h3]; simp [s1]
    · simp [s2]
    · intro r r1 r2 _; rw [setReg_reg_ne _ _ r2, setReg_reg_ne _ _ r1]
  obtain ⟨⟨_, hO, hP, hfr, ha, ho⟩, hC⟩ := rep_runs I hrCap hs2Cap hcapV hstep hI0
  have hmin : min (cap - 0) (Nat.clog 2 N) = Nat.clog 2 N := by
    rw [Nat.sub_zero, Nat.min_eq_right hclog_le]
  rw [hmin] at hO hP
  have hrep : Runs (.rep (.reg rCap) body) s2 _ (iC V Zi + cap * (iC V Zi + 4 * iC V Zi)) := ⟨rfl, hC⟩
  have hall := r1.seq (r2.seq hrep)
  refine ⟨_, hall.mono ?_, hO, hP, hfr, ha, ho⟩
  have e2 : (5 * cap + 3) * iC V Zi =
      iC V Zi + (iC V Zi + (iC V Zi + cap * (iC V Zi + 4 * iC V Zi))) := by ring
  omega

end ArithSubs

/-! ### 3. Scale-invariant integer angle search and `angleIdxP` -/

section AngleSub

/-- Integer quadrant of `(rx, sx) : ℤ × ℤ`. -/
def intQuad (rx sx : ℤ) : ℕ :=
  if 0 < rx ∧ 0 ≤ sx then 0
  else if rx ≤ 0 ∧ 0 < sx then 1
  else if rx < 0 ∧ sx ≤ 0 then 2
  else 3

/-- Integer quadrant rotation `(-i)^q (rx + i sx)`. -/
def intRotQuad (rx sx : ℤ) : ℤ × ℤ :=
  if 0 < rx ∧ 0 ≤ sx then (rx, sx)
  else if rx ≤ 0 ∧ 0 < sx then (sx, -rx)
  else if rx < 0 ∧ sx ≤ 0 then (-rx, -sx)
  else (-sx, rx)

/-- Integer bisection loop matching `Exec.bisect prec (b + 1) (b - 1)` using `rC (2^prec)`. -/
def intBisect (prec b : ℕ) : ℕ → ℕ → ℤ → ℤ → ℕ
  | 0, _, _, _ => 0
  | j + 1, s, wr, wi =>
      let C : ℤ := ((rC (2 ^ prec) (s + 1)).1 : ℤ)
      let S : ℤ := ((rC (2 ^ prec) (s + 1)).2 : ℤ)
      let nre := wr * C + wi * S
      let nim := wi * C - wr * S
      if 0 ≤ nim then 2 ^ j + intBisect prec b j (s + 1) nre nim
      else intBisect prec b j (s + 1) wr wi

/-- Exact integer angle index at precision `prec` and resolution `2^b` (`b ≥ 2`). -/
def intAngleIdx (prec b : ℕ) (rx sx : ℤ) : ℕ :=
  let rq := intRotQuad rx sx
  let fl := intQuad rx sx * 2 ^ (b - 1) + intBisect prec b (b - 1) 0 rq.1 rq.2
  ((fl + 1) / 2) % 2 ^ b

theorem intQuad_eq (rx sx : ℤ) {scale : ℚ} (hs : 0 < scale) :
    intQuad rx sx = quadrant ⟨(rx : ℚ) / scale, (sx : ℚ) / scale⟩ := by
  unfold intQuad quadrant
  have h1 : (0 < (rx : ℚ) / scale) ↔ 0 < rx := by
    rw [lt_div_iff₀ hs, zero_mul]; exact_mod_cast Iff.rfl
  have h2 : (0 ≤ (sx : ℚ) / scale) ↔ 0 ≤ sx := by
    rw [le_div_iff₀ hs, zero_mul]; exact_mod_cast Iff.rfl
  have h3 : ((rx : ℚ) / scale ≤ 0) ↔ rx ≤ 0 := by
    rw [div_le_iff₀ hs, zero_mul]; exact_mod_cast Iff.rfl
  have h4 : (0 < (sx : ℚ) / scale) ↔ 0 < sx := by
    rw [lt_div_iff₀ hs, zero_mul]; exact_mod_cast Iff.rfl
  have h5 : ((rx : ℚ) / scale < 0) ↔ rx < 0 := by
    rw [div_lt_iff₀ hs, zero_mul]; exact_mod_cast Iff.rfl
  have h6 : ((sx : ℚ) / scale ≤ 0) ↔ sx ≤ 0 := by
    rw [div_le_iff₀ hs, zero_mul]; exact_mod_cast Iff.rfl
  simp only [h1, h2, h3, h4, h5, h6]

theorem intRotQuad_eq (rx sx : ℤ) {scale : ℚ} (hs : 0 < scale) :
    rotQuad (quadrant ⟨(rx : ℚ) / scale, (sx : ℚ) / scale⟩) ⟨(rx : ℚ) / scale, (sx : ℚ) / scale⟩ =
      ⟨((intRotQuad rx sx).1 : ℚ) / scale, ((intRotQuad rx sx).2 : ℚ) / scale⟩ := by
  rw [← intQuad_eq rx sx hs]
  unfold intQuad intRotQuad
  split_ifs <;> simp [rotQuad, rotNegI, neg_div]

theorem intBisect_eq (prec b : ℕ) :
    ∀ (j s : ℕ) (wr wi : ℤ) (scale : ℚ), 0 < scale → j + s + 1 = b →
      intBisect prec b j s wr wi = bisect prec (b + 1) j ⟨(wr : ℚ) / scale, (wi : ℚ) / scale⟩
  | 0, _, _, _, _, _, _ => rfl
  | j + 1, s, wr, wi, scale, hs, hjs => by
    have hidx : b + 1 - j = s + 3 := by omega
    have hrRe : (rootQ prec (b + 1 - j)).re = ((rC (2 ^ prec) (s + 1)).1 : ℚ) / 2 ^ prec := by
      rw [hidx, rootQ_re, halfAngle_rC]
    have hrIm : (rootQ prec (b + 1 - j)).im = ((rC (2 ^ prec) (s + 1)).2 : ℚ) / 2 ^ prec := by
      rw [hidx, rootQ_im, halfAngle_rC]
    set C : ℤ := ((rC (2 ^ prec) (s + 1)).1 : ℤ)
    set S : ℤ := ((rC (2 ^ prec) (s + 1)).2 : ℤ)
    set w : QC := ⟨(wr : ℚ) / scale, (wi : ℚ) / scale⟩
    have hP : (0 : ℚ) < 2 ^ prec := by positivity
    have hSP : (0 : ℚ) < scale * 2 ^ prec := mul_pos hs hP
    have hprod : w * star (rootQ prec (b + 1 - j)) =
        ⟨((wr * C + wi * S : ℤ) : ℚ) / (scale * 2 ^ prec),
         ((wi * C - wr * S : ℤ) : ℚ) / (scale * 2 ^ prec)⟩ := by
      apply QC.ext
      · show w.re * (rootQ prec (b + 1 - j)).re - w.im * (-(rootQ prec (b + 1 - j)).im) = _
        simp only [w, hrRe, hrIm, C, S]; push_cast; field_simp; ring
      · show w.re * (-(rootQ prec (b + 1 - j)).im) + w.im * (rootQ prec (b + 1 - j)).re = _
        simp only [w, hrRe, hrIm, C, S]; push_cast; field_simp; ring
    have hcond : (0 ≤ (w * star (rootQ prec (b + 1 - j))).im) ↔ 0 ≤ wi * C - wr * S := by
      rw [hprod]
      show (0 ≤ ((wi * C - wr * S : ℤ) : ℚ) / (scale * 2 ^ prec)) ↔ _
      rw [le_div_iff₀ hSP, zero_mul]; exact_mod_cast Iff.rfl
    unfold intBisect bisect
    by_cases hc : 0 ≤ wi * C - wr * S
    · rw [ite_eq_left hc, ite_eq_left (hcond.2 hc), hprod]
      congr 1
      exact intBisect_eq prec b j (s + 1) (wr * C + wi * S) (wi * C - wr * S)
        (scale * 2 ^ prec) hSP (by omega)
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.1 h))]
      exact intBisect_eq prec b j (s + 1) wr wi scale hs (by omega)

theorem intBisect_lt (prec b : ℕ) : ∀ k s wr wi, intBisect prec b k s wr wi < 2 ^ k
  | 0, _, _, _ => by simp [intBisect]
  | k + 1, s, wr, wi => by
    unfold intBisect
    dsimp only
    split_ifs
    · have ih := intBisect_lt prec b k (s + 1)
        (wr * ((rC (2 ^ prec) (s + 1)).1 : ℤ) + wi * ((rC (2 ^ prec) (s + 1)).2 : ℤ))
        (wi * ((rC (2 ^ prec) (s + 1)).1 : ℤ) - wr * ((rC (2 ^ prec) (s + 1)).2 : ℤ))
      rw [pow_succ]; omega
    · have ih := intBisect_lt prec b k (s + 1) wr wi
      rw [pow_succ]; omega

/-- **Scale-invariance theorem**: `intAngleIdx prec b rx sx` equals `Exec.angleIdx prec b` on
`⟨rx / scale, sx / scale⟩` for ANY positive rational scale! -/
theorem intAngleIdx_eq_angleIdx (prec b : ℕ) (hb : 2 ≤ b) (rx sx : ℤ)
    {scale : ℚ} (hs : 0 < scale) :
    intAngleIdx prec b rx sx = angleIdx prec b ⟨(rx : ℚ) / scale, (sx : ℚ) / scale⟩ := by
  unfold intAngleIdx angleIdx angleFloor
  dsimp only
  have h1 : b + 1 - 2 = b - 1 := by omega
  rw [h1, intRotQuad_eq rx sx hs, ← intQuad_eq rx sx hs,
      intBisect_eq prec b (b - 1) 0 _ _ scale hs (by omega)]

/-- Angle-index subroutine `angleIdxP A_re A_im c` on register frame `c .. c + 15`.
Inputs: `c+0 = rx`, `c+1 = sx`, `c+2 = b` (`b ≥ 2`), `c+3 = 2^(b-1)`, `c+4 = 2^b`.
Output: `c+5 = intAngleIdx prec b rx sx`.
Arrays `A_re, A_im` hold `rreL prec (b + 1)` and `rimL prec (b + 1)`. -/
def angleQuadP (c : ℕ) : Prog :=
  -- c+6: qd, c+7: wr, c+8: wi, c+9, c+10: cond scratch
  -- cond0: (0 < rx) * (0 ≤ sx)
  .seq (.ins (.op .lt (.reg (c + 9)) (.imm 0) (.reg c)))
  (.seq (.ins (.op .le (.reg (c + 10)) (.imm 0) (.reg (c + 1))))
  (.seq (.ins (.op .mul (.reg (c + 9)) (.reg (c + 9)) (.reg (c + 10))))
  (.ite (.reg (c + 9))
    (.seq (.ins (.mov (.reg (c + 6)) (.imm 0)))
    (.seq (.ins (.mov (.reg (c + 7)) (.reg c)))
          (.ins (.mov (.reg (c + 8)) (.reg (c + 1))))))
    -- cond1: (rx ≤ 0) * (0 < sx)
    (.seq (.ins (.op .le (.reg (c + 9)) (.reg c) (.imm 0)))
    (.seq (.ins (.op .lt (.reg (c + 10)) (.imm 0) (.reg (c + 1))))
    (.seq (.ins (.op .mul (.reg (c + 9)) (.reg (c + 9)) (.reg (c + 10))))
    (.ite (.reg (c + 9))
      (.seq (.ins (.mov (.reg (c + 6)) (.imm 1)))
      (.seq (.ins (.mov (.reg (c + 7)) (.reg (c + 1))))
            (.ins (.op .sub (.reg (c + 8)) (.imm 0) (.reg c)))))
      -- cond2: (rx < 0) * (sx ≤ 0)
      (.seq (.ins (.op .lt (.reg (c + 9)) (.reg c) (.imm 0)))
      (.seq (.ins (.op .le (.reg (c + 10)) (.reg (c + 1)) (.imm 0)))
      (.seq (.ins (.op .mul (.reg (c + 9)) (.reg (c + 9)) (.reg (c + 10))))
      (.ite (.reg (c + 9))
        (.seq (.ins (.mov (.reg (c + 6)) (.imm 2)))
        (.seq (.ins (.op .sub (.reg (c + 7)) (.imm 0) (.reg c)))
              (.ins (.op .sub (.reg (c + 8)) (.imm 0) (.reg (c + 1))))))
        (.seq (.ins (.mov (.reg (c + 6)) (.imm 3)))
        (.seq (.ins (.op .sub (.reg (c + 7)) (.imm 0) (.reg (c + 1))))
              (.ins (.mov (.reg (c + 8)) (.reg c))))))))))))))))

/-- One bisection step using arrays `A_re, A_im`.
`c+5 = acc`, `c+7 = wr`, `c+8 = wi`, `c+9 = s`, `c+10 = bitVal`,
`c+11 = C`, `c+12 = S`, `c+13 = nre`, `c+14 = nim`, `c+15 = tmp`. -/
def angleStepP (A_re A_im c : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (c + 11)) (.idx A_re (c + 9))))
  (.seq (.ins (.mov (.reg (c + 12)) (.idx A_im (c + 9))))
  (.seq (.ins (.op .mul (.reg (c + 13)) (.reg (c + 7)) (.reg (c + 11))))
  (.seq (.ins (.op .mul (.reg (c + 15)) (.reg (c + 8)) (.reg (c + 12))))
  (.seq (.ins (.op .add (.reg (c + 13)) (.reg (c + 13)) (.reg (c + 15))))
  (.seq (.ins (.op .mul (.reg (c + 14)) (.reg (c + 8)) (.reg (c + 11))))
  (.seq (.ins (.op .mul (.reg (c + 15)) (.reg (c + 7)) (.reg (c + 12))))
  (.seq (.ins (.op .sub (.reg (c + 14)) (.reg (c + 14)) (.reg (c + 15))))
  (.seq (.ins (.op .le (.reg (c + 15)) (.imm 0) (.reg (c + 14))))
  (.seq (.ite (.reg (c + 15))
    (.seq (.ins (.mov (.reg (c + 7)) (.reg (c + 13))))
    (.seq (.ins (.mov (.reg (c + 8)) (.reg (c + 14))))
          (.ins (.op .add (.reg (c + 5)) (.reg (c + 5)) (.reg (c + 10))))))
    .skip)
  (.seq (.ins (.op .div (.reg (c + 10)) (.reg (c + 10)) (.imm 2)))
        (.ins (.op .add (.reg (c + 9)) (.reg (c + 9)) (.imm 1)))))))))))))

/-- Complete integer angle-index program `angleIdxP A_re A_im c` on registers `c .. c + 15`. -/
def angleIdxP (A_re A_im c : ℕ) : Prog :=
  .seq (angleQuadP c)
  (.seq (.ins (.mov (.reg (c + 5)) (.imm 0)))
  (.seq (.ins (.mov (.reg (c + 9)) (.imm 0)))
  (.seq (.ins (.op .div (.reg (c + 10)) (.reg (c + 3)) (.imm 2)))
  (.seq (.ins (.op .sub (.reg (c + 15)) (.reg (c + 2)) (.imm 1)))
  (.seq (.rep (.reg (c + 15)) (angleStepP A_re A_im c))
  (.seq (.ins (.op .mul (.reg (c + 11)) (.reg (c + 6)) (.reg (c + 3))))
  (.seq (.ins (.op .add (.reg (c + 5)) (.reg (c + 5)) (.reg (c + 11))))
  (.seq (.ins (.op .add (.reg (c + 5)) (.reg (c + 5)) (.imm 1)))
  (.seq (.ins (.op .div (.reg (c + 5)) (.reg (c + 5)) (.imm 2)))
        (.ins (.op .mod (.reg (c + 5)) (.reg (c + 5)) (.reg (c + 4)))))))))))))

theorem angleQuadP_spec (c V Zi : ℕ) (rxZ sxZ : ℤ) (s : St)
    (hZ : c + 16 < 2 ^ Zi) (hV : 3 ≤ V) (hrx : rxZ.natAbs < 2 ^ V) (hsx : sxZ.natAbs < 2 ^ V)
    (h0 : s.reg c = rxZ) (h1 : s.reg (c + 1) = sxZ) :
    ∃ s', Runs (angleQuadP c) s s' (20 * iC V Zi) ∧
      s'.reg (c + 6) = (intQuad rxZ sxZ : ℤ) ∧
      s'.reg (c + 7) = (intRotQuad rxZ sxZ).1 ∧
      s'.reg (c + 8) = (intRotQuad rxZ sxZ).2 ∧
      (∀ j, (j < c + 6 ∨ c + 11 ≤ j) → s'.reg j = s.reg j) ∧
      s'.arr = s.arr ∧ s'.out = s.out := by
  have hc : ∀ i ≤ 15, c + i < 2 ^ Zi := fun i hi => by omega
  have h0V : (0 : ℤ).natAbs < 2 ^ V := by simp
  have h1V : (1 : ℤ).natAbs < 2 ^ V := by simpa using Nat.one_lt_two_pow (by omega : V ≠ 0)
  have h2V : (2 : ℤ).natAbs < 2 ^ V := by
    simpa using lt_of_lt_of_le (by norm_num : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV)
  have h3V : (3 : ℤ).natAbs < 2 ^ V := by
    simpa using lt_of_lt_of_le (by norm_num : 3 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV)
  have h01V : ∀ p : Prop, [Decidable p] → (if p then (1 : ℤ) else 0).natAbs < 2 ^ V := fun p _ => by
    split_ifs <;> assumption
  -- Check cond0
  set b0a : ℤ := if 0 < rxZ then 1 else 0
  set b0b : ℤ := if 0 ≤ sxZ then 1 else 0
  have r0a := op_ir' .lt (c + 9) 0 c s b0a (by show (if 0 < s.reg c then 1 else 0) = _; rw [h0])
    (hc 9 (by omega)) (hc 0 (by omega)) h0V (by rw [h0]; exact hrx) (h01V _)
  set s1 := s.setReg (c + 9) b0a
  have r0b := op_ir' .le (c + 10) 0 (c + 1) s1 b0b
    (by show (if 0 ≤ s1.reg (c + 1) then 1 else 0) = _
        rw [setReg_reg_ne _ _ (by omega), h1])
    (hc 10 (by omega)) (hc 1 (by omega)) h0V
    (by rw [setReg_reg_ne _ _ (by omega), h1]; exact hsx) (h01V _)
  set s2 := s1.setReg (c + 10) b0b
  set b0 : ℤ := if 0 < rxZ ∧ 0 ≤ sxZ then 1 else 0
  have hb0_eq : b0a * b0b = b0 := by
    dsimp [b0a, b0b, b0]; by_cases ha : 0 < rxZ <;> by_cases hb : 0 ≤ sxZ <;> simp [ha, hb]
  have r0c := op_rr' .mul (c + 9) (c + 9) (c + 10) s2 b0
    (by show s2.reg (c + 9) * s2.reg (c + 10) = _
        rw [setReg_reg_ne _ _ (by omega), setReg_reg_self, setReg_reg_self]; exact hb0_eq)
    (hc 9 (by omega)) (hc 9 (by omega)) (hc 10 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; exact h01V _)
    (by rw [setReg_reg_self]; exact h01V _) (h01V _)
  set s3 := s2.setReg (c + 9) b0
  have hs3c0 : s3.reg c = rxZ := by
    rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), h0]
  have hs3c1 : s3.reg (c + 1) = sxZ := by
    rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), h1]
  have hs3fr : ∀ j, (j < c + 6 ∨ c + 11 ≤ j) → s3.reg j = s.reg j := fun j hj => by
    rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega)]
  by_cases hc0 : 0 < rxZ ∧ 0 ≤ sxZ
  · have hb01 : s3.reg (c + 9) = 1 := by simp [s3, b0, hc0]
    have t1 := mov_ri' (c + 6) 0 s3 (hc 6 (by omega)) h0V
    set u1 := s3.setReg (c + 6) 0
    have t2 := mov_rr' (c + 7) c u1 rxZ (by rw [setReg_reg_ne _ _ (by omega), hs3c0])
      (hc 7 (by omega)) (hc 0 (by omega)) hrx
    set u2 := u1.setReg (c + 7) rxZ
    have t3 := mov_rr' (c + 8) (c + 1) u2 sxZ
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hs3c1])
      (hc 8 (by omega)) (hc 1 (by omega)) hsx
    have hall : Runs (angleQuadP c) s (u2.setReg (c + 8) sxZ) _ :=
      r0a.seq (r0b.seq (r0c.seq (ite_pos_runs (hc 9 (by omega))
        (by rw [hb01]; exact h1V) (by rw [hb01]; norm_num) (t1.seq (t2.seq t3)))))
    refine ⟨_, hall.mono (by omega), ?_, ?_, ?_, ?_, rfl, rfl⟩
    · simp only [intQuad, hc0, and_self, ↓reduceIte, u2, u1]
      rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_self]; rfl
    · simp only [intRotQuad, hc0, and_self, ↓reduceIte, u2]
      rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]
    · simp only [intRotQuad, hc0, and_self, ↓reduceIte]
      rw [setReg_reg_self]
    · intro j hj
      rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
          setReg_reg_ne _ _ (by omega), hs3fr j hj]
  · have hb00 : s3.reg (c + 9) = 0 := by simp [s3, b0, hc0]
    -- Check cond1
    set b1a : ℤ := if rxZ ≤ 0 then 1 else 0
    set b1b : ℤ := if 0 < sxZ then 1 else 0
    have r1a := op_ri' .le (c + 9) c 0 s3 b1a (by show (if s3.reg c ≤ 0 then 1 else 0) = _; rw [hs3c0])
      (hc 9 (by omega)) (hc 0 (by omega)) (by rw [hs3c0]; exact hrx) h0V (h01V _)
    set s4 := s3.setReg (c + 9) b1a
    have r1b := op_ir' .lt (c + 10) 0 (c + 1) s4 b1b
      (by show (if 0 < s4.reg (c + 1) then 1 else 0) = _
          rw [setReg_reg_ne _ _ (by omega), hs3c1])
      (hc 10 (by omega)) (hc 1 (by omega)) h0V
      (by rw [setReg_reg_ne _ _ (by omega), hs3c1]; exact hsx) (h01V _)
    set s5 := s4.setReg (c + 10) b1b
    set b1 : ℤ := if rxZ ≤ 0 ∧ 0 < sxZ then 1 else 0
    have hb1_eq : b1a * b1b = b1 := by
      dsimp [b1a, b1b, b1]; by_cases ha : rxZ ≤ 0 <;> by_cases hb : 0 < sxZ <;> simp [ha, hb]
    have r1c := op_rr' .mul (c + 9) (c + 9) (c + 10) s5 b1
      (by show s5.reg (c + 9) * s5.reg (c + 10) = _
          rw [setReg_reg_ne _ _ (by omega), setReg_reg_self, setReg_reg_self]; exact hb1_eq)
      (hc 9 (by omega)) (hc 9 (by omega)) (hc 10 (by omega))
      (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; exact h01V _)
      (by rw [setReg_reg_self]; exact h01V _) (h01V _)
    set s6 := s5.setReg (c + 9) b1
    have hs6c0 : s6.reg c = rxZ := by
      rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hs3c0]
    have hs6c1 : s6.reg (c + 1) = sxZ := by
      rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hs3c1]
    have hs6fr : ∀ j, (j < c + 6 ∨ c + 11 ≤ j) → s6.reg j = s.reg j := fun j hj => by
      rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
          setReg_reg_ne _ _ (by omega), hs3fr j hj]
    by_cases hc1 : rxZ ≤ 0 ∧ 0 < sxZ
    · have hb11 : s6.reg (c + 9) = 1 := by simp [s6, b1, hc1]
      have t1 := mov_ri' (c + 6) 1 s6 (hc 6 (by omega)) h1V
      set u1 := s6.setReg (c + 6) 1
      have t2 := mov_rr' (c + 7) (c + 1) u1 sxZ (by rw [setReg_reg_ne _ _ (by omega), hs6c1])
        (hc 7 (by omega)) (hc 1 (by omega)) hsx
      set u2 := u1.setReg (c + 7) sxZ
      have t3 := op_ir' .sub (c + 8) 0 c u2 (-rxZ)
        (by show 0 - u2.reg c = _
            rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hs6c0]; ring)
        (hc 8 (by omega)) (hc 0 (by omega)) h0V
        (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hs6c0]; exact hrx)
        (by simpa using hrx)
      have hall : Runs (angleQuadP c) s (u2.setReg (c + 8) (-rxZ)) _ :=
        r0a.seq (r0b.seq (r0c.seq (ite_neg_runs (V := V) (hc 9 (by omega)) hb00
          (r1a.seq (r1b.seq (r1c.seq (ite_pos_runs (hc 9 (by omega))
            (by rw [hb11]; exact h1V) (by rw [hb11]; norm_num) (t1.seq (t2.seq t3)))))))))
      refine ⟨_, hall.mono (by omega), ?_, ?_, ?_, ?_, rfl, rfl⟩
      · simp only [intQuad, hc0, hc1, and_self, ↓reduceIte, u2, u1]
        rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_self]; rfl
      · simp only [intRotQuad, hc0, hc1, and_self, ↓reduceIte, u2]
        rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]
      · simp only [intRotQuad, hc0, hc1, and_self, ↓reduceIte]
        rw [setReg_reg_self]
      · intro j hj
        rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
            setReg_reg_ne _ _ (by omega), hs6fr j hj]
    · have hb10 : s6.reg (c + 9) = 0 := by simp [s6, b1, hc1]
      -- Check cond2
      set b2a : ℤ := if rxZ < 0 then 1 else 0
      set b2b : ℤ := if sxZ ≤ 0 then 1 else 0
      have r2a := op_ri' .lt (c + 9) c 0 s6 b2a (by show (if s6.reg c < 0 then 1 else 0) = _; rw [hs6c0])
        (hc 9 (by omega)) (hc 0 (by omega)) (by rw [hs6c0]; exact hrx) h0V (h01V _)
      set s7 := s6.setReg (c + 9) b2a
      have r2b := op_ri' .le (c + 10) (c + 1) 0 s7 b2b
        (by show (if s7.reg (c + 1) ≤ 0 then 1 else 0) = _
            rw [setReg_reg_ne _ _ (by omega), hs6c1])
        (hc 10 (by omega)) (hc 1 (by omega))
        (by rw [setReg_reg_ne _ _ (by omega), hs6c1]; exact hsx) h0V (h01V _)
      set s8 := s7.setReg (c + 10) b2b
      set b2 : ℤ := if rxZ < 0 ∧ sxZ ≤ 0 then 1 else 0
      have hb2_eq : b2a * b2b = b2 := by
        dsimp [b2a, b2b, b2]; by_cases ha : rxZ < 0 <;> by_cases hb : sxZ ≤ 0 <;> simp [ha, hb]
      have r2c := op_rr' .mul (c + 9) (c + 9) (c + 10) s8 b2
        (by show s8.reg (c + 9) * s8.reg (c + 10) = _
            rw [setReg_reg_ne _ _ (by omega), setReg_reg_self, setReg_reg_self]; exact hb2_eq)
        (hc 9 (by omega)) (hc 9 (by omega)) (hc 10 (by omega))
        (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; exact h01V _)
        (by rw [setReg_reg_self]; exact h01V _) (h01V _)
      set s9 := s8.setReg (c + 9) b2
      have hs9c0 : s9.reg c = rxZ := by
        rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hs6c0]
      have hs9c1 : s9.reg (c + 1) = sxZ := by
        rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hs6c1]
      have hs9fr : ∀ j, (j < c + 6 ∨ c + 11 ≤ j) → s9.reg j = s.reg j := fun j hj => by
        rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
            setReg_reg_ne _ _ (by omega), hs6fr j hj]
      by_cases hc2 : rxZ < 0 ∧ sxZ ≤ 0
      · have hb21 : s9.reg (c + 9) = 1 := by simp [s9, b2, hc2]
        have t1 := mov_ri' (c + 6) 2 s9 (hc 6 (by omega)) h2V
        set u1 := s9.setReg (c + 6) 2
        have t2 := op_ir' .sub (c + 7) 0 c u1 (-rxZ)
          (by show 0 - u1.reg c = _; rw [setReg_reg_ne _ _ (by omega), hs9c0]; ring)
          (hc 7 (by omega)) (hc 0 (by omega)) h0V
          (by rw [setReg_reg_ne _ _ (by omega), hs9c0]; exact hrx) (by simpa using hrx)
        set u2 := u1.setReg (c + 7) (-rxZ)
        have t3 := op_ir' .sub (c + 8) 0 (c + 1) u2 (-sxZ)
          (by show 0 - u2.reg (c + 1) = _
              rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hs9c1]; ring)
          (hc 8 (by omega)) (hc 1 (by omega)) h0V
          (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hs9c1]; exact hsx)
          (by simpa using hsx)
        have hall : Runs (angleQuadP c) s (u2.setReg (c + 8) (-sxZ)) _ :=
          r0a.seq (r0b.seq (r0c.seq (ite_neg_runs (V := V) (hc 9 (by omega)) hb00
            (r1a.seq (r1b.seq (r1c.seq (ite_neg_runs (V := V) (hc 9 (by omega)) hb10
              (r2a.seq (r2b.seq (r2c.seq (ite_pos_runs (hc 9 (by omega))
                (by rw [hb21]; exact h1V) (by rw [hb21]; norm_num) (t1.seq (t2.seq t3)))))))))))))
        refine ⟨_, hall.mono (by omega), ?_, ?_, ?_, ?_, rfl, rfl⟩
        · simp only [intQuad, hc0, hc1, hc2, and_self, ↓reduceIte, u2, u1]
          rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_self]; rfl
        · simp only [intRotQuad, hc0, hc1, hc2, and_self, ↓reduceIte, u2]
          rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]
        · simp only [intRotQuad, hc0, hc1, hc2, and_self, ↓reduceIte]
          rw [setReg_reg_self]
        · intro j hj
          rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
              setReg_reg_ne _ _ (by omega), hs9fr j hj]
      · have hb20 : s9.reg (c + 9) = 0 := by simp [s9, b2, hc2]
        have t1 := mov_ri' (c + 6) 3 s9 (hc 6 (by omega)) h3V
        set u1 := s9.setReg (c + 6) 3
        have t2 := op_ir' .sub (c + 7) 0 (c + 1) u1 (-sxZ)
          (by show 0 - u1.reg (c + 1) = _; rw [setReg_reg_ne _ _ (by omega), hs9c1]; ring)
          (hc 7 (by omega)) (hc 1 (by omega)) h0V
          (by rw [setReg_reg_ne _ _ (by omega), hs9c1]; exact hsx) (by simpa using hsx)
        set u2 := u1.setReg (c + 7) (-sxZ)
        have t3 := mov_rr' (c + 8) c u2 rxZ
          (by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), hs9c0])
          (hc 8 (by omega)) (hc 0 (by omega)) hrx
        have hall : Runs (angleQuadP c) s (u2.setReg (c + 8) rxZ) _ :=
          r0a.seq (r0b.seq (r0c.seq (ite_neg_runs (V := V) (hc 9 (by omega)) hb00
            (r1a.seq (r1b.seq (r1c.seq (ite_neg_runs (V := V) (hc 9 (by omega)) hb10
              (r2a.seq (r2b.seq (r2c.seq (ite_neg_runs (V := V) (hc 9 (by omega)) hb20
                (t1.seq (t2.seq t3)))))))))))))
        refine ⟨_, hall.mono (by omega), ?_, ?_, ?_, ?_, rfl, rfl⟩
        · simp only [intQuad, hc0, hc1, hc2, ↓reduceIte, u2, u1]
          rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_self]; rfl
        · simp only [intRotQuad, hc0, hc1, hc2, ↓reduceIte, u2]
          rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]
        · simp only [intRotQuad, hc0, hc1, hc2, ↓reduceIte]
          rw [setReg_reg_self]
        · intro j hj
          rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
              setReg_reg_ne _ _ (by omega), hs9fr j hj]

set_option maxHeartbeats 800000 in
/-- **Full specification of `angleIdxP A_re A_im c`**:
computes `intAngleIdx prec b rxZ sxZ` into register `c + 5`, preserving registers outside
`c + 5 .. c + 15`, all arrays, and `out`, in at most `(18 * b + 35) * iC V Zi` bit ops. -/
theorem angleIdxP_spec (A_re A_im c prec b W₀ V Zi : ℕ) (rxZ sxZ : ℤ) (s : St)
    (hb : 2 ≤ b) (hZ : c + 16 + A_re + A_im < 2 ^ Zi)
    (hV : W₀ + (b + 1) * (prec + 2) + b + 4 ≤ V)
    (hrx : rxZ.natAbs < 2 ^ W₀) (hsx : sxZ.natAbs < 2 ^ W₀)
    (hA1 : ∀ i, s.arr A_re i = (AsmT.rreL prec (b + 1)).getD i 0)
    (hA2 : ∀ i, s.arr A_im i = (AsmT.rimL prec (b + 1)).getD i 0)
    (h0 : s.reg c = rxZ) (h1 : s.reg (c + 1) = sxZ) (h2 : s.reg (c + 2) = b)
    (h3 : s.reg (c + 3) = ((2 ^ (b - 1) : ℕ) : ℤ)) (h4 : s.reg (c + 4) = ((2 ^ b : ℕ) : ℤ)) :
    ∃ s', Runs (angleIdxP A_re A_im c) s s' ((18 * b + 35) * iC V Zi) ∧
      s'.reg (c + 5) = (intAngleIdx prec b rxZ sxZ : ℤ) ∧
      (∀ j, (j < c + 5 ∨ c + 16 ≤ j) → s'.reg j = s.reg j) ∧
      s'.arr = s.arr ∧ s'.out = s.out := by
  have hc : ∀ i ≤ 15, c + i < 2 ^ Zi := fun i hi => by omega
  have hAr : A_re < 2 ^ Zi := by omega
  have hAi : A_im < 2 ^ Zi := by omega
  have hW0V : 2 ^ W₀ ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h0V : (0 : ℤ).natAbs < 2 ^ V := by simp
  have h1V : (1 : ℤ).natAbs < 2 ^ V := by simpa using Nat.one_lt_two_pow (by omega : V ≠ 0)
  have h2V : (2 : ℤ).natAbs < 2 ^ V := by
    simpa using lt_of_lt_of_le (by norm_num : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbV : b < 2 ^ V := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2bV : 2 ^ b < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2bm1V : 2 ^ (b - 1) < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h4bV : 4 * 2 ^ b < 2 ^ V := by
    have : 4 * 2 ^ b = 2 ^ (b + 2) := by rw [pow_add]; ring
    rw [this]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- Phase 1: quadrant
  obtain ⟨u0, R0, u06, u07, u08, u0fr, u0arr, u0out⟩ :=
    angleQuadP_spec c V Zi rxZ sxZ s (by omega) (by omega)
      (lt_of_lt_of_le hrx hW0V) (lt_of_lt_of_le hsx hW0V) h0 h1
  have u0_2 : u0.reg (c + 2) = b := by rw [u0fr _ (by omega), h2]
  have u0_3 : u0.reg (c + 3) = ((2 ^ (b - 1) : ℕ) : ℤ) := by rw [u0fr _ (by omega), h3]
  have u0_4 : u0.reg (c + 4) = ((2 ^ b : ℕ) : ℤ) := by rw [u0fr _ (by omega), h4]
  -- Phase 2: init loop registers
  have ri1 := mov_ri' (c + 5) 0 u0 (hc 5 (by omega)) h0V
  set u1 := u0.setReg (c + 5) 0
  have ri2 := mov_ri' (c + 9) 0 u1 (hc 9 (by omega)) h0V
  set u2 := u1.setReg (c + 9) 0
  have hu2_3 : u2.reg (c + 3) = ((2 ^ (b - 1) : ℕ) : ℤ) := by
    rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), u0_3]
  have hdiv2 : 2 ^ (b - 1) / 2 = 2 ^ (b - 2) := by
    have : b - 1 = (b - 2) + 1 := by omega
    rw [this, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have ri3 := op_ri' .div (c + 10) (c + 3) 2 u2 ((2 ^ (b - 2) : ℕ) : ℤ)
    (by show u2.reg (c + 3) / 2 = _; rw [hu2_3, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_div, hdiv2])
    (hc 10 (by omega)) (hc 3 (by omega)) (by rw [hu2_3]; exact natAbs_lt h2bm1V) h2V
    (natAbs_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  set u3 := u2.setReg (c + 10) ((2 ^ (b - 2) : ℕ) : ℤ)
  have hu3_2 : u3.reg (c + 2) = b := by
    rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
        setReg_reg_ne _ _ (by omega), u0_2]
  have ri4 := op_ri' .sub (c + 15) (c + 2) 1 u3 ((b - 1 : ℕ) : ℤ)
    (by show u3.reg (c + 2) - 1 = _; rw [hu3_2]; omega)
    (hc 15 (by omega)) (hc 2 (by omega)) (by rw [hu3_2]; exact natAbs_lt hbV) h1V
    (natAbs_lt (by omega))
  set u4 := u3.setReg (c + 15) ((b - 1 : ℕ) : ℤ)
  -- Phase 3: bisection loop invariant
  -- `j` iterations left (`j ≤ b - 1`), `step = (b - 1) - j`
  let I : ℕ → St → Prop := fun j t => ∃ (acc : ℕ) (wr wi : ℤ),
    j ≤ b - 1 ∧
    t.reg (c + 5) = (acc : ℤ) ∧
    t.reg (c + 6) = (intQuad rxZ sxZ : ℤ) ∧
    t.reg (c + 7) = wr ∧
    t.reg (c + 8) = wi ∧
    t.reg (c + 9) = (((b - 1) - j : ℕ) : ℤ) ∧
    t.reg (c + 10) = (if j = 0 then 0 else ((2 ^ (j - 1) : ℕ) : ℤ)) ∧
    acc + intBisect prec b j ((b - 1) - j) wr wi =
      intBisect prec b (b - 1) 0 (intRotQuad rxZ sxZ).1 (intRotQuad rxZ sxZ).2 ∧
    acc < 2 ^ (b - 1) ∧
    wr.natAbs < 2 ^ (W₀ + ((b - 1) - j) * (prec + 2)) ∧
    wi.natAbs < 2 ^ (W₀ + ((b - 1) - j) * (prec + 2)) ∧
    (∀ r, (r < c + 5 ∨ c + 16 ≤ r) → t.reg r = s.reg r) ∧
    t.arr = s.arr ∧ t.out = s.out
  have hstep : ∀ j t, I (j + 1) t →
      I j ((angleStepP A_re A_im c).run t).val ∧ ((angleStepP A_re A_im c).run t).cost ≤ 17 * iC V Zi := by
    intro j t ⟨acc, wr, wi, hj, ht5, ht6, ht7, ht8, ht9, ht10, hinv, hacc, hwrB, hwiB, htfr, hta, hto⟩
    set stp := (b - 1) - (j + 1)
    have hstp_lt : stp < b := by omega
    have hstp_next : (b - 1) - j = stp + 1 := by omega
    have hWcur : W₀ + stp * (prec + 2) + (prec + 2) ≤ V := by
      have h1 : (stp + 1) * (prec + 2) ≤ (b + 1) * (prec + 2) := Nat.mul_le_mul_right _ (by omega)
      have h2 : stp * (prec + 2) + (prec + 2) = (stp + 1) * (prec + 2) := by ring
      omega
    have hwrV : wr.natAbs < 2 ^ V :=
      lt_of_lt_of_le hwrB (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hwiV : wi.natAbs < 2 ^ V :=
      lt_of_lt_of_le hwiB (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hstpV : stp < 2 ^ V := lt_of_lt_of_le (by omega : stp < b) hbV.le
    have hC_le : (rC (2 ^ prec) (stp + 1)).1 ≤ 2 ^ prec := (rC_le prec (stp + 1)).1
    have hS_le : (rC (2 ^ prec) (stp + 1)).2 ≤ 2 ^ prec := (rC_le prec (stp + 1)).2
    set Cv : ℤ := ((rC (2 ^ prec) (stp + 1)).1 : ℤ)
    set Sv : ℤ := ((rC (2 ^ prec) (stp + 1)).2 : ℤ)
    have hCV : Cv.natAbs < 2 ^ V := by
      have : (rC (2 ^ prec) (stp + 1)).1 < 2 ^ V :=
        lt_of_le_of_lt hC_le (Nat.pow_lt_pow_right (by norm_num) (by omega))
      exact natAbs_lt this
    have hSV : Sv.natAbs < 2 ^ V := by
      have : (rC (2 ^ prec) (stp + 1)).2 < 2 ^ V :=
        lt_of_le_of_lt hS_le (Nat.pow_lt_pow_right (by norm_num) (by omega))
      exact natAbs_lt this
    have hprodB : ∀ x y : ℤ, x.natAbs < 2 ^ (W₀ + stp * (prec + 2)) →
        y.natAbs ≤ 2 ^ prec → (x * y).natAbs < 2 ^ (W₀ + stp * (prec + 2) + prec) := by
      intro x y hx hy
      rw [Int.natAbs_mul, pow_add]
      have hpos : 0 < 2 ^ prec := Nat.two_pow_pos prec
      calc x.natAbs * y.natAbs ≤ x.natAbs * 2 ^ prec := Nat.mul_le_mul_left _ hy
        _ < 2 ^ (W₀ + stp * (prec + 2)) * 2 ^ prec := Nat.mul_lt_mul_of_pos_right hx hpos
    have h1B : (wr * Cv).natAbs < 2 ^ (W₀ + stp * (prec + 2) + prec) :=
      hprodB wr Cv hwrB (by simpa [Cv] using hC_le)
    have h2B : (wi * Sv).natAbs < 2 ^ (W₀ + stp * (prec + 2) + prec) :=
      hprodB wi Sv hwiB (by simpa [Sv] using hS_le)
    have h3B : (wi * Cv).natAbs < 2 ^ (W₀ + stp * (prec + 2) + prec) :=
      hprodB wi Cv hwiB (by simpa [Cv] using hC_le)
    have h4B : (wr * Sv).natAbs < 2 ^ (W₀ + stp * (prec + 2) + prec) :=
      hprodB wr Sv hwrB (by simpa [Sv] using hS_le)
    have hpow2 : 2 * 2 ^ (W₀ + stp * (prec + 2) + prec) < 2 ^ (W₀ + (stp + 1) * (prec + 2)) := by
      have h1 : W₀ + (stp + 1) * (prec + 2) = (W₀ + stp * (prec + 2) + prec) + 2 := by ring
      calc 2 * 2 ^ (W₀ + stp * (prec + 2) + prec)
          < 2 ^ (W₀ + stp * (prec + 2) + prec) * 4 := by
            have := Nat.two_pow_pos (W₀ + stp * (prec + 2) + prec); omega
        _ = 2 ^ (W₀ + (stp + 1) * (prec + 2)) := by rw [h1, pow_add, pow_add]; ring
    have hnreB : (wr * Cv + wi * Sv).natAbs < 2 ^ (W₀ + (stp + 1) * (prec + 2)) := by
      have := Int.natAbs_add_le (wr * Cv) (wi * Sv); omega
    have hnimB : (wi * Cv - wr * Sv).natAbs < 2 ^ (W₀ + (stp + 1) * (prec + 2)) := by
      have := Int.natAbs_sub_le (wi * Cv) (wr * Sv); omega
    have hpowSub : 2 ^ (W₀ + stp * (prec + 2) + prec) ≤ 2 ^ V :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpowNext : 2 ^ (W₀ + (stp + 1) * (prec + 2)) ≤ 2 ^ V :=
      Nat.pow_le_pow_right (by norm_num) (by
        have : (stp + 1) * (prec + 2) = stp * (prec + 2) + (prec + 2) := by ring
        omega)
    -- Execute instructions 1..9
    have ha1 : t.arr A_re (t.reg (c + 9)).toNat = Cv := by
      rw [hta, hA1, ht9, Int.toNat_natCast, rreL_getD]
      simp [hstp_lt, Cv]
    have r1 := mov_ra' (c + 11) A_re (c + 9) t Cv ha1 (hc 11 (by omega)) hAr (hc 9 (by omega))
      (by rw [ht9]; exact natAbs_lt hstpV) hCV
    set t1 := t.setReg (c + 11) Cv
    have ha2 : t1.arr A_im (t1.reg (c + 9)).toNat = Sv := by
      rw [setReg_arr, hta, hA2, setReg_reg_ne _ _ (by omega), ht9, Int.toNat_natCast, rimL_getD]
      simp [hstp_lt, Sv]
    have r2 := mov_ra' (c + 12) A_im (c + 9) t1 Sv ha2 (hc 12 (by omega)) hAi (hc 9 (by omega))
      (by rw [setReg_reg_ne _ _ (by omega), ht9]; exact natAbs_lt hstpV) hSV
    set t2 := t1.setReg (c + 12) Sv
    have r3 := op_rr' .mul (c + 13) (c + 7) (c + 11) t2 (wr * Cv)
      (by show t2.reg (c + 7) * t2.reg (c + 11) = _
          simp [t2, t1, ht7])
      (hc 13 (by omega)) (hc 7 (by omega)) (hc 11 (by omega))
      (by simp [t2, t1, ht7]; exact hwrV) (by simp [t2, t1]; exact hCV)
      (lt_of_lt_of_le h1B hpowSub)
    set t3 := t2.setReg (c + 13) (wr * Cv)
    have r4 := op_rr' .mul (c + 15) (c + 8) (c + 12) t3 (wi * Sv)
      (by show t3.reg (c + 8) * t3.reg (c + 12) = _; simp [t3, t2, t1, ht8])
      (hc 15 (by omega)) (hc 8 (by omega)) (hc 12 (by omega))
      (by simp [t3, t2, t1, ht8]; exact hwiV) (by simp [t3, t2, t1]; exact hSV)
      (lt_of_lt_of_le h2B hpowSub)
    set t4 := t3.setReg (c + 15) (wi * Sv)
    have r5 := op_rr' .add (c + 13) (c + 13) (c + 15) t4 (wr * Cv + wi * Sv)
      (by show t4.reg (c + 13) + t4.reg (c + 15) = _; simp [t4, t3])
      (hc 13 (by omega)) (hc 13 (by omega)) (hc 15 (by omega))
      (by simp [t4, t3]; exact lt_of_lt_of_le h1B hpowSub)
      (by simp [t4]; exact lt_of_lt_of_le h2B hpowSub)
      (lt_of_lt_of_le hnreB hpowNext)
    set t5 := t4.setReg (c + 13) (wr * Cv + wi * Sv)
    have r6 := op_rr' .mul (c + 14) (c + 8) (c + 11) t5 (wi * Cv)
      (by show t5.reg (c + 8) * t5.reg (c + 11) = _; simp [t5, t4, t3, t2, t1, ht8])
      (hc 14 (by omega)) (hc 8 (by omega)) (hc 11 (by omega))
      (by simp [t5, t4, t3, t2, t1, ht8]; exact hwiV)
      (by simp [t5, t4, t3, t2, t1]; exact hCV)
      (lt_of_lt_of_le h3B hpowSub)
    set t6 := t5.setReg (c + 14) (wi * Cv)
    have r7 := op_rr' .mul (c + 15) (c + 7) (c + 12) t6 (wr * Sv)
      (by show t6.reg (c + 7) * t6.reg (c + 12) = _; simp [t6, t5, t4, t3, t2, t1, ht7])
      (hc 15 (by omega)) (hc 7 (by omega)) (hc 12 (by omega))
      (by simp [t6, t5, t4, t3, t2, t1, ht7]; exact hwrV)
      (by simp [t6, t5, t4, t3, t2, t1]; exact hSV)
      (lt_of_lt_of_le h4B hpowSub)
    set t7 := t6.setReg (c + 15) (wr * Sv)
    have r8 := op_rr' .sub (c + 14) (c + 14) (c + 15) t7 (wi * Cv - wr * Sv)
      (by show t7.reg (c + 14) - t7.reg (c + 15) = _; simp [t7, t6])
      (hc 14 (by omega)) (hc 14 (by omega)) (hc 15 (by omega))
      (by simp [t7, t6]; exact lt_of_lt_of_le h3B hpowSub)
      (by simp [t7]; exact lt_of_lt_of_le h4B hpowSub)
      (lt_of_lt_of_le hnimB hpowNext)
    set t8 := t7.setReg (c + 14) (wi * Cv - wr * Sv)
    set condV : ℤ := if 0 ≤ wi * Cv - wr * Sv then 1 else 0
    have hcondV : condV.natAbs < 2 ^ V := by dsimp [condV]; split_ifs <;> assumption
    have r9 := op_ir' .le (c + 15) 0 (c + 14) t8 condV
      (by show (if 0 ≤ t8.reg (c + 14) then 1 else 0) = _; simp [t8, condV])
      (hc 15 (by omega)) (hc 14 (by omega)) h0V
      (by simp [t8]; exact lt_of_lt_of_le hnimB hpowNext) hcondV
    set t9 := t8.setReg (c + 15) condV
    have ht9_10 : t9.reg (c + 10) = ((2 ^ j : ℕ) : ℤ) := by
      simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, ht10]
    have ht9_5 : t9.reg (c + 5) = (acc : ℤ) := by
      simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, ht5]
    have ht9_6 : t9.reg (c + 6) = (intQuad rxZ sxZ : ℤ) := by
      simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, ht6]
    have ht9_7 : t9.reg (c + 7) = wr := by
      simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, ht7]
    have ht9_8 : t9.reg (c + 8) = wi := by
      simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, ht8]
    have ht9_9 : t9.reg (c + 9) = (stp : ℤ) := by
      simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, ht9]
    have ht9_13 : t9.reg (c + 13) = wr * Cv + wi * Sv := by simp [t9, t8, t7, t6, t5]
    have ht9_14 : t9.reg (c + 14) = wi * Cv - wr * Sv := by simp [t9, t8]
    have ht9fr : ∀ r, (r < c + 5 ∨ c + 16 ≤ r) → t9.reg r = s.reg r := fun r hr => by
      simp [t9, t8, t7, t6, t5, t4, t3, t2, t1,
        show r ≠ c + 15 by omega, show r ≠ c + 14 by omega, show r ≠ c + 13 by omega,
        show r ≠ c + 12 by omega, show r ≠ c + 11 by omega, htfr r hr]
    have h2j_div : (2 ^ j : ℕ) / 2 = if j = 0 then 0 else 2 ^ (j - 1) := by
      cases j with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
        exact Nat.mul_div_cancel _ (by norm_num)
    have h2jV : 2 ^ j < 2 ^ V := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2j1V : (if j = 0 then 0 else 2 ^ (j - 1)) < 2 ^ V := by
      split_ifs
      · exact Nat.two_pow_pos V
      · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    -- Branch on `0 ≤ wi * Cv - wr * Sv`
    by_cases hcn : 0 ≤ wi * Cv - wr * Sv
    · have hacc_lt : acc + 2 ^ j < 2 ^ (b - 1) := by
        have hstep_bis : intBisect prec b (j + 1) stp wr wi =
            2 ^ j + intBisect prec b j (stp + 1) (wr * Cv + wi * Sv) (wi * Cv - wr * Sv) := by
          conv_lhs => unfold intBisect
          exact ite_eq_left hcn
        have htot_lt := intBisect_lt prec b (b - 1) 0 (intRotQuad rxZ sxZ).1 (intRotQuad rxZ sxZ).2
        omega
      have h15_1 : t9.reg (c + 15) = 1 := by
        rw [setReg_reg_self]; exact ite_eq_left hcn
      have b1 := mov_rr' (c + 7) (c + 13) t9 (wr * Cv + wi * Sv) ht9_13
        (hc 7 (by omega)) (hc 13 (by omega)) (lt_of_lt_of_le hnreB hpowNext)
      set t10 := t9.setReg (c + 7) (wr * Cv + wi * Sv)
      have b2 := mov_rr' (c + 8) (c + 14) t10 (wi * Cv - wr * Sv)
        (by rw [setReg_reg_ne _ _ (by omega), ht9_14])
        (hc 8 (by omega)) (hc 14 (by omega)) (lt_of_lt_of_le hnimB hpowNext)
      set t11 := t10.setReg (c + 8) (wi * Cv - wr * Sv)
      have b3 := op_rr' .add (c + 5) (c + 5) (c + 10) t11 ((acc + 2 ^ j : ℕ) : ℤ)
        (by show t11.reg (c + 5) + t11.reg (c + 10) = _
            simp [t11, t10, ht9_5, ht9_10])
        (hc 5 (by omega)) (hc 5 (by omega)) (hc 10 (by omega))
        (by simp [t11, t10, ht9_5]; exact natAbs_lt (lt_trans hacc h2bm1V))
        (by simp [t11, t10, ht9_10]; exact natAbs_lt h2jV)
        (natAbs_lt (lt_trans hacc_lt h2bm1V))
      set t12 := t11.setReg (c + 5) ((acc + 2 ^ j : ℕ) : ℤ)
      have rite := ite_pos_runs (q := .skip) (hc 15 (by omega))
        (by rw [h15_1]; exact h1V) (by rw [h15_1]; norm_num) (b1.seq (b2.seq b3))
      have r10 := op_ri' .div (c + 10) (c + 10) 2 t12 ((if j = 0 then 0 else 2 ^ (j - 1) : ℕ) : ℤ)
        (by show t12.reg (c + 10) / 2 = _
            simp only [t12, t11, t10, setReg_reg_ne _ _ (by omega : c + 10 ≠ c + 5),
              setReg_reg_ne _ _ (by omega : c + 10 ≠ c + 8),
              setReg_reg_ne _ _ (by omega : c + 10 ≠ c + 7), ht9_10]
            rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_div, h2j_div])
        (hc 10 (by omega)) (hc 10 (by omega))
        (by simp [t12, t11, t10, ht9_10]; exact natAbs_lt h2jV) h2V (natAbs_lt h2j1V)
      set t13 := t12.setReg (c + 10) ((if j = 0 then 0 else 2 ^ (j - 1) : ℕ) : ℤ)
      have r11 := op_ri' .add (c + 9) (c + 9) 1 t13 ((stp + 1 : ℕ) : ℤ)
        (by show t13.reg (c + 9) + 1 = _
            simp [t13, t12, t11, t10, ht9_9])
        (hc 9 (by omega)) (hc 9 (by omega))
        (by simp [t13, t12, t11, t10, ht9_9]; exact natAbs_lt hstpV) h1V
        (natAbs_lt (lt_of_le_of_lt (by omega : stp + 1 ≤ b) hbV))
      have hall : Runs (angleStepP A_re A_im c) t (t13.setReg (c + 9) ((stp + 1 : ℕ) : ℤ)) _ :=
        r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq
          (rite.seq (r10.seq r11))))))))))
      have hcost : ((angleStepP A_re A_im c).run t).cost ≤ 17 * iC V Zi :=
        hall.2.trans (le_trans (le_of_eq (by ring : _ = 15 * iC V Zi))
          (Nat.mul_le_mul_right (iC V Zi) (by norm_num)))
      rw [hall.1]
      refine ⟨⟨acc + 2 ^ j, wr * Cv + wi * Sv, wi * Cv - wr * Sv, by omega,
        by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_self],
        by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
               setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
               setReg_reg_ne _ _ (by omega), ht9_6],
        by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
               setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), setReg_reg_self],
        by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
               setReg_reg_ne _ _ (by omega), setReg_reg_self],
        by rw [setReg_reg_self, hstp_next],
        by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; split_ifs <;> simp,
        ?_, hacc_lt, by rw [hstp_next]; exact hnreB, by rw [hstp_next]; exact hnimB,
        fun r hr => by
          rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
              setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
              setReg_reg_ne _ _ (by omega), ht9fr r hr],
        hta, hto⟩, hcost⟩
      · rw [hstp_next, add_assoc]
        have hstep_bis : intBisect prec b (j + 1) stp wr wi =
            2 ^ j + intBisect prec b j (stp + 1) (wr * Cv + wi * Sv) (wi * Cv - wr * Sv) := by
          conv_lhs => unfold intBisect
          exact ite_eq_left hcn
        rw [← hstep_bis]; exact hinv
    · have h15_0 : t9.reg (c + 15) = 0 := by
        rw [setReg_reg_self]; exact ite_eq_right hcn
      have rite := ite_neg_runs (V := V)
        (p := .seq (.ins (.mov (.reg (c + 7)) (.reg (c + 13))))
              (.seq (.ins (.mov (.reg (c + 8)) (.reg (c + 14))))
                    (.ins (.op .add (.reg (c + 5)) (.reg (c + 5)) (.reg (c + 10))))))
        (hc 15 (by omega)) h15_0 (Runs.skip t9)
      have r10 := op_ri' .div (c + 10) (c + 10) 2 t9 ((if j = 0 then 0 else 2 ^ (j - 1) : ℕ) : ℤ)
        (by show t9.reg (c + 10) / 2 = _
            rw [ht9_10, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_div, h2j_div])
        (hc 10 (by omega)) (hc 10 (by omega)) (by rw [ht9_10]; exact natAbs_lt h2jV) h2V
        (natAbs_lt h2j1V)
      set t13 := t9.setReg (c + 10) ((if j = 0 then 0 else 2 ^ (j - 1) : ℕ) : ℤ)
      have r11 := op_ri' .add (c + 9) (c + 9) 1 t13 ((stp + 1 : ℕ) : ℤ)
        (by show t13.reg (c + 9) + 1 = _; simp [t13, ht9_9])
        (hc 9 (by omega)) (hc 9 (by omega))
        (by simp [t13, ht9_9]; exact natAbs_lt hstpV) h1V
        (natAbs_lt (lt_of_le_of_lt (by omega : stp + 1 ≤ b) hbV))
      have hall : Runs (angleStepP A_re A_im c) t (t13.setReg (c + 9) ((stp + 1 : ℕ) : ℤ)) _ :=
        r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq
          (rite.seq (r10.seq r11))))))))))
      have hcost : ((angleStepP A_re A_im c).run t).cost ≤ 17 * iC V Zi :=
        hall.2.trans (le_trans (le_of_eq (by ring : _ = 12 * iC V Zi))
          (Nat.mul_le_mul_right (iC V Zi) (by norm_num)))
      rw [hall.1]
      have hgrow : 2 ^ (W₀ + stp * (prec + 2)) ≤ 2 ^ (W₀ + (stp + 1) * (prec + 2)) :=
        Nat.pow_le_pow_right (by norm_num) (by
          have : (stp + 1) * (prec + 2) = stp * (prec + 2) + (prec + 2) := by ring
          omega)
      refine ⟨⟨acc, wr, wi, by omega,
        by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), ht9_5],
        by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), ht9_6],
        by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), ht9_7],
        by rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), ht9_8],
        by rw [setReg_reg_self, hstp_next],
        by rw [setReg_reg_ne _ _ (by omega), setReg_reg_self]; split_ifs <;> simp,
        ?_, hacc,
        by rw [hstp_next]; exact lt_of_lt_of_le hwrB hgrow,
        by rw [hstp_next]; exact lt_of_lt_of_le hwiB hgrow,
        fun r hr => by
          rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), ht9fr r hr],
        hta, hto⟩, hcost⟩
      · rw [hstp_next]
        have hstep_bis : intBisect prec b (j + 1) stp wr wi = intBisect prec b j (stp + 1) wr wi := by
          conv_lhs => unfold intBisect
          exact ite_eq_right hcn
        rw [← hstep_bis]; exact hinv
  have hrotB : (intRotQuad rxZ sxZ).1.natAbs < 2 ^ W₀ ∧ (intRotQuad rxZ sxZ).2.natAbs < 2 ^ W₀ := by
    unfold intRotQuad; split_ifs <;> simp [hrx, hsx]
  have hI0 : I (b - 1) u4 := by
    refine ⟨0, (intRotQuad rxZ sxZ).1, (intRotQuad rxZ sxZ).2, le_rfl,
      by simp [u4, u3, u2, u1],
      by simp [u4, u3, u2, u1, u06],
      by simp [u4, u3, u2, u1, u07],
      by simp [u4, u3, u2, u1, u08],
      by simp [u4, u3, u2],
      by simp [u4, u3, show b - 1 ≠ 0 by omega, show b - 1 - 1 = b - 2 by omega],
      by simp, Nat.two_pow_pos _, by simpa using hrotB.1, by simpa using hrotB.2,
      fun r hr => by
        rw [setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega),
            setReg_reg_ne _ _ (by omega), setReg_reg_ne _ _ (by omega), u0fr r (by omega)],
      u0arr, u0out⟩
  have hu4_15 : u4.reg (c + 15) = ((b - 1 : ℕ) : ℤ) := by simp [u4]
  obtain ⟨⟨acc, wr, wi, _, hf5, hf6, _, _, _, _, hfinv, hfacc, _, _, hffr, hfa, hfo⟩, hC⟩ :=
    rep_runs (V := V) I (hc 15 (by omega)) hu4_15 (by omega) hstep hI0
  set u5 := (Prog.rep (.reg (c + 15)) (angleStepP A_re A_im c)).run u4 |>.val
  have hbisEq : acc = intBisect prec b (b - 1) 0 (intRotQuad rxZ sxZ).1 (intRotQuad rxZ sxZ).2 := by
    simpa [intBisect] using hfinv
  -- Phase 4: floor & rounding
  have hu5_3 : u5.reg (c + 3) = ((2 ^ (b - 1) : ℕ) : ℤ) := by rw [hffr _ (by omega), h3]
  have hu5_4 : u5.reg (c + 4) = ((2 ^ b : ℕ) : ℤ) := by rw [hffr _ (by omega), h4]
  have hqd_le : intQuad rxZ sxZ ≤ 3 := by unfold intQuad; split_ifs <;> omega
  have hfl_lt : intQuad rxZ sxZ * 2 ^ (b - 1) + acc + 1 < 4 * 2 ^ b := by
    have h2 : 2 * 2 ^ (b - 1) = 2 ^ b := by rw [← pow_succ']; congr 1; omega
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have : intQuad rxZ sxZ * 2 ^ (b - 1) ≤ 3 * 2 ^ (b - 1) := Nat.mul_le_mul_right _ hqd_le
    omega
  have rp1 := op_rr' (V := V) .mul (c + 11) (c + 6) (c + 3) u5 ((intQuad rxZ sxZ * 2 ^ (b - 1) : ℕ) : ℤ)
    (by show u5.reg (c + 6) * u5.reg (c + 3) = _; rw [hf6, hu5_3]; push_cast; rfl)
    (hc 11 (by omega)) (hc 6 (by omega)) (hc 3 (by omega))
    (by rw [hf6]; exact natAbs_lt (lt_of_le_of_lt hqd_le (by omega)))
    (by rw [hu5_3]; exact natAbs_lt h2bm1V) (natAbs_lt (by omega))
  set u6 := u5.setReg (c + 11) ((intQuad rxZ sxZ * 2 ^ (b - 1) : ℕ) : ℤ)
  have rp2 := op_rr' (V := V) .add (c + 5) (c + 5) (c + 11) u6 ((intQuad rxZ sxZ * 2 ^ (b - 1) + acc : ℕ) : ℤ)
    (by show u6.reg (c + 5) + u6.reg (c + 11) = _; simp [u6, hf5]; ring)
    (hc 5 (by omega)) (hc 5 (by omega)) (hc 11 (by omega))
    (by rw [setReg_reg_ne _ _ (by omega), hf5]; exact natAbs_lt (lt_trans hfacc h2bm1V))
    (by rw [setReg_reg_self]; exact natAbs_lt (by omega)) (natAbs_lt (by omega))
  set u7 := u6.setReg (c + 5) ((intQuad rxZ sxZ * 2 ^ (b - 1) + acc : ℕ) : ℤ)
  have rp3 := op_ri' (V := V) .add (c + 5) (c + 5) 1 u7 ((intQuad rxZ sxZ * 2 ^ (b - 1) + acc + 1 : ℕ) : ℤ)
    (by show u7.reg (c + 5) + 1 = _; simp [u7])
    (hc 5 (by omega)) (hc 5 (by omega)) (by rw [setReg_reg_self]; exact natAbs_lt (by omega)) h1V
    (natAbs_lt (by omega))
  set u8 := u7.setReg (c + 5) ((intQuad rxZ sxZ * 2 ^ (b - 1) + acc + 1 : ℕ) : ℤ)
  have rp4 := op_ri' (V := V) .div (c + 5) (c + 5) 2 u8 (((intQuad rxZ sxZ * 2 ^ (b - 1) + acc + 1) / 2 : ℕ) : ℤ)
    (by show u8.reg (c + 5) / 2 = _
        rw [setReg_reg_self, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_div])
    (hc 5 (by omega)) (hc 5 (by omega)) (by rw [setReg_reg_self]; exact natAbs_lt (by omega)) h2V
    (natAbs_lt (by have := Nat.div_le_self (intQuad rxZ sxZ * 2 ^ (b - 1) + acc + 1) 2; omega))
  set u9 := u8.setReg (c + 5) (((intQuad rxZ sxZ * 2 ^ (b - 1) + acc + 1) / 2 : ℕ) : ℤ)
  have hu9_4 : u9.reg (c + 4) = ((2 ^ b : ℕ) : ℤ) := by
    simp [u9, u8, u7, u6, hu5_4]
  have rp5 := op_rr' (V := V) .mod (c + 5) (c + 5) (c + 4) u9 (intAngleIdx prec b rxZ sxZ : ℤ)
    (by show u9.reg (c + 5) % u9.reg (c + 4) = _
        rw [setReg_reg_self, hu9_4, ← Int.natCast_emod]
        unfold intAngleIdx; rw [hbisEq])
    (hc 5 (by omega)) (hc 5 (by omega)) (hc 4 (by omega))
    (by rw [setReg_reg_self]; exact natAbs_lt (by have := Nat.div_le_self (intQuad rxZ sxZ * 2 ^ (b - 1) + acc + 1) 2; omega))
    (by rw [hu9_4]; exact natAbs_lt h2bV)
    (natAbs_lt (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos b)) h2bV))
  have hrepRuns : Runs (.rep (.reg (c + 15)) (angleStepP A_re A_im c)) u4 u5
      (iC V Zi + (b - 1) * (iC V Zi + 17 * iC V Zi)) := ⟨rfl, hC⟩
  have hall := R0.seq (ri1.seq (ri2.seq (ri3.seq (ri4.seq (hrepRuns.seq
    (rp1.seq (rp2.seq (rp3.seq (rp4.seq rp5)))))))))
  refine ⟨_, hall.mono ?_, by simp, fun r hr => by
    simp [u9, u8, u7, u6, show r ≠ c + 5 by omega, show r ≠ c + 11 by omega, hffr r hr],
    hfa, hfo⟩
  have hmul : (b - 1) * (iC V Zi + 17 * iC V Zi) = (b - 1) * (18 * iC V Zi) := by ring
  have hle : (b - 1) * (18 * iC V Zi) ≤ b * (18 * iC V Zi) := Nat.mul_le_mul_right _ (Nat.sub_le b 1)
  have hmul2 : b * (18 * iC V Zi) = 18 * b * iC V Zi := by ring
  have htot : (18 * b + 35) * iC V Zi = 18 * b * iC V Zi + 35 * iC V Zi := by ring
  omega

end AngleSub

/-! ### 4. Gate-emitting subroutines for `parGt`, `eqGt`, and `ltGt` -/

section EmitSubs

/-- Emit `IBC.serial v (parGt z0 z1 base n c k)` onto `out` and advance `rK := k + 2 * n + 1`.
Frame: reads `rV, rZ0, rZ1`, modifies `rBase, rN, rC, rK` and scratch `rAcc, rBit, rSel, rTmp`
(all distinct). -/
def emitParP (rV rZ0 rZ1 rBase rN rC rK rAcc rBit rSel : ℕ) : Prog :=
  .seq (emitConstP rV 0)
  (.seq (.ins (.mov (.reg rAcc) (.reg rK)))
  (.seq (.ins (.op .add (.reg rK) (.reg rK) (.imm 1)))
  (.rep (.reg rN)
    (.seq (.ins (.op .mod (.reg rBit) (.reg rC) (.imm 2)))
    (.seq (.ite (.reg rBit)
            (.ins (.mov (.reg rSel) (.reg rZ1)))
            (.ins (.mov (.reg rSel) (.reg rZ0))))
    (.seq (emitGateRR rV 3 rBase rSel)
    (.seq (emitGateRR rV 4 rAcc rK)
    (.seq (.ins (.op .add (.reg rAcc) (.reg rK) (.imm 1)))
    (.seq (.ins (.op .add (.reg rK) (.reg rK) (.imm 2)))
    (.seq (.ins (.op .add (.reg rBase) (.reg rBase) (.imm 1)))
          (.ins (.op .div (.reg rC) (.reg rC) (.imm 2)))))))))))))

theorem emitParP_spec (rV rZ0 rZ1 rBase rN rC rK rAcc rBit rSel : ℕ)
    (v z0 z1 base n c k V Zi : ℕ) (s : St)
    (hdist : List.Nodup [rV, rZ0, rZ1, rBase, rN, rC, rK, rAcc, rBit, rSel])
    (hZ : ∀ r ∈ [rV, rZ0, rZ1, rBase, rN, rC, rK, rAcc, rBit, rSel], r < 2 ^ Zi)
    (hV3 : 3 ≤ V) (hvV : v ≤ V) (hv : v < 2 ^ V)
    (hz0 : z0 < 2 ^ V) (hz1 : z1 < 2 ^ V) (hbV : base + n < 2 ^ V) (hnV : n < 2 ^ V)
    (hcV : c < 2 ^ V) (hkV : k + 2 * n + 2 < 2 ^ V)
    (sV : s.reg rV = v) (sZ0 : s.reg rZ0 = z0) (sZ1 : s.reg rZ1 = z1)
    (sB : s.reg rBase = base) (sN : s.reg rN = n) (sC : s.reg rC = c) (sK : s.reg rK = k) :
    ∃ s', Runs (emitParP rV rZ0 rZ1 rBase rN rC rK rAcc rBit rSel) s s'
        ((15 * n + 8) * iC V Zi) ∧
      s'.out = s.out ++ IBC.serial v (parGt z0 z1 base n c k) ∧
      s'.reg rK = ((k + 2 * n + 1 : ℕ) : ℤ) ∧
      (∀ r, r ≠ rBase → r ≠ rC → r ≠ rK → r ≠ rAcc → r ≠ rBit → r ≠ rSel →
        s'.reg r = s.reg r) ∧
      s'.arr = s.arr := by
  -- Extract pairwise distinctness from Nodup
  have hne : ∀ a b, a ∈ [rV, rZ0, rZ1, rBase, rN, rC, rK, rAcc, rBit, rSel] →
      b ∈ [rV, rZ0, rZ1, rBase, rN, rC, rK, rAcc, rBit, rSel] → True := fun _ _ _ _ => trivial
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨nV0, nV1, nVB, nVN, nVC, nVK, nVA, nVbi, nVs⟩,
          ⟨n01, n0B, n0N, n0C, n0K, n0A, n0bi, n0s⟩,
          ⟨n1B, n1N, n1C, n1K, n1A, n1bi, n1s⟩,
          ⟨nBN, nBC, nBK, nBA, nBbi, nBs⟩,
          ⟨nNC, nNK, nNA, nNbi, nNs⟩,
          ⟨nCK, nCA, nCbi, nCs⟩,
          ⟨nKA, nKbi, nKs⟩,
          ⟨nAbi, nAs⟩, nbis, _⟩ := hdist
  have hR : rV < 2 ^ Zi ∧ rZ0 < 2 ^ Zi ∧ rZ1 < 2 ^ Zi ∧ rBase < 2 ^ Zi ∧ rN < 2 ^ Zi ∧
      rC < 2 ^ Zi ∧ rK < 2 ^ Zi ∧ rAcc < 2 ^ Zi ∧ rBit < 2 ^ Zi ∧ rSel < 2 ^ Zi := by
    refine ⟨hZ _ (by simp), hZ _ (by simp), hZ _ (by simp), hZ _ (by simp), hZ _ (by simp),
            hZ _ (by simp), hZ _ (by simp), hZ _ (by simp), hZ _ (by simp), hZ _ (by simp)⟩
  obtain ⟨hrV, hrZ0, hrZ1, hrB, hrN, hrC, hrK, hrA, hrBi, hrS⟩ := hR
  have h0V : (0 : ℕ) < 2 ^ V := Nat.two_pow_pos V
  have h1V : (1 : ℕ) < 2 ^ V := Nat.one_lt_two_pow (by omega)
  have h2V : (2 : ℕ) < 2 ^ V :=
    lt_of_lt_of_le (by norm_num : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV3)
  have h3V : (3 : ℕ) < 2 ^ V :=
    lt_of_lt_of_le (by norm_num : 3 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV3)
  have h4V : (4 : ℕ) < 2 ^ V :=
    lt_of_lt_of_le (by norm_num : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV3)
  have r1 := emitConstP_runs rV 0 v s hV3 hvV hv h0V hrV sV
  set s1 := { s with out := s.out ++ (bitsN 3 0 ++ (bitsN v 0 ++ bitsN v 0)) }
  have r2 := mov_rr' (V := V) rAcc rK s1 (k : ℤ) sK hrA hrK (natAbs_lt (by omega))
  set s2 := s1.setReg rAcc (k : ℤ)
  have r3 := op_ri' .add rK rK 1 s2 ((k + 1 : ℕ) : ℤ)
    (by show s2.reg rK + 1 = _; rw [setReg_reg_ne _ _ nKA, sK]; push_cast; rfl)
    hrK hrK (by rw [setReg_reg_ne _ _ nKA, sK]; exact natAbs_lt (by omega)) (natAbs_lt h1V)
    (natAbs_lt (by omega))
  set s3 := s2.setReg rK ((k + 1 : ℕ) : ℤ)
  let body := Prog.seq (.ins (.op .mod (.reg rBit) (.reg rC) (.imm 2)))
    (.seq (.ite (.reg rBit)
            (.ins (.mov (.reg rSel) (.reg rZ1)))
            (.ins (.mov (.reg rSel) (.reg rZ0))))
    (.seq (emitGateRR rV 3 rBase rSel)
    (.seq (emitGateRR rV 4 rAcc rK)
    (.seq (.ins (.op .add (.reg rAcc) (.reg rK) (.imm 1)))
    (.seq (.ins (.op .add (.reg rK) (.reg rK) (.imm 2)))
    (.seq (.ins (.op .add (.reg rBase) (.reg rBase) (.imm 1)))
          (.ins (.op .div (.reg rC) (.reg rC) (.imm 2)))))))))
  let I : ℕ → St → Prop := fun j t => ∃ (b' a' c' k' : ℕ),
    j ≤ n ∧
    t.reg rBase = b' ∧ t.reg rAcc = a' ∧ t.reg rC = c' ∧ t.reg rK = k' ∧
    b' + j ≤ base + n ∧ c' ≤ c ∧ k' = k + 1 + 2 * (n - j) ∧ a' < k' ∧
    t.out ++ (parGtLoop z0 z1 b' a' j c' k').flatMap (Kill.gateBits v) =
      s.out ++ (parGt z0 z1 base n c k).flatMap (Kill.gateBits v) ∧
    (∀ r, r ≠ rBase → r ≠ rC → r ≠ rK → r ≠ rAcc → r ≠ rBit → r ≠ rSel → t.reg r = s.reg r) ∧
    t.arr = s.arr
  have hstep : ∀ j t, I (j + 1) t → I j (body.run t).val ∧ (body.run t).cost ≤ 14 * iC V Zi := by
    intro j t ⟨b', a', c', k', hj, tb, ta, tc, tk, hb', hc', hk', ha', hout, tfr, tarr⟩
    have tV : t.reg rV = v := by rw [tfr rV nVB nVC nVK nVA nVbi nVs, sV]
    have tZ0 : t.reg rZ0 = z0 := by rw [tfr rZ0 n0B n0C n0K n0A n0bi n0s, sZ0]
    have tZ1 : t.reg rZ1 = z1 := by rw [tfr rZ1 n1B n1C n1K n1A n1bi n1s, sZ1]
    have hm2 : c' % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have q1 := op_ri' .mod rBit rC 2 t ((c' % 2 : ℕ) : ℤ)
      (by show t.reg rC % 2 = _; rw [tc, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_emod])
      hrBi hrC (by rw [tc]; exact natAbs_lt (by omega)) (natAbs_lt h2V) (natAbs_lt (by omega))
    set t1 := t.setReg rBit ((c' % 2 : ℕ) : ℤ)
    set selV : ℕ := if c' % 2 = 1 then z1 else z0
    have hselV : selV < 2 ^ V := by dsimp [selV]; split_ifs <;> assumption
    have q2 : Runs (.ite (.reg rBit) (.ins (.mov (.reg rSel) (.reg rZ1)))
        (.ins (.mov (.reg rSel) (.reg rZ0)))) t1 (t1.setReg rSel (selV : ℤ)) (2 * iC V Zi) := by
      rcases Nat.mod_two_eq_zero_or_one c' with h0 | h1
      · have hb0 : t1.reg rBit = 0 := by simp [t1, h0]
        have hm := mov_rr' rSel rZ0 t1 (selV : ℤ)
          (by rw [setReg_reg_ne _ _ n0bi, tZ0]; simp [selV, h0]) hrS hrZ0 (natAbs_lt hselV)
        exact (ite_neg_runs (V := V) hrBi hb0 hm).mono (by omega)
      · have hb1 : t1.reg rBit = 1 := by simp [t1, h1]
        have hm := mov_rr' rSel rZ1 t1 (selV : ℤ)
          (by rw [setReg_reg_ne _ _ n1bi, tZ1]; simp [selV, h1]) hrS hrZ1 (natAbs_lt hselV)
        exact (ite_pos_runs hrBi (by rw [hb1]; exact natAbs_lt h1V) (by rw [hb1]; norm_num) hm).mono (by omega)
    set t2 := t1.setReg rSel (selV : ℤ)
    have q3 := emitGateRR_runs rV 3 rBase rSel v b' selV t2 hV3 hvV hv h3V (by omega) hselV
      hrV hrB hrS
      (by rw [setReg_reg_ne _ _ nVs, setReg_reg_ne _ _ nVbi, tV])
      (by rw [setReg_reg_ne _ _ nBs, setReg_reg_ne _ _ nBbi, tb])
      (by rw [setReg_reg_self])
    set t3 := { t2 with out := t2.out ++ (bitsN 3 3 ++ (bitsN v b' ++ bitsN v selV)) }
    have q4 := emitGateRR_runs rV 4 rAcc rK v a' k' t3 hV3 hvV hv h4V (by omega) (by omega)
      hrV hrA hrK
      (by change t2.reg rV = _; rw [setReg_reg_ne _ _ nVs, setReg_reg_ne _ _ nVbi, tV])
      (by change t2.reg rAcc = _; rw [setReg_reg_ne _ _ nAs, setReg_reg_ne _ _ nAbi, ta])
      (by change t2.reg rK = _; rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKbi, tk])
    set t4 := { t3 with out := t3.out ++ (bitsN 3 4 ++ (bitsN v a' ++ bitsN v k')) }
    have q5 := op_ri' .add rAcc rK 1 t4 ((k' + 1 : ℕ) : ℤ)
      (by show t4.reg rK + 1 = _
          change t2.reg rK + 1 = _
          rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKbi, tk]; push_cast; rfl)
      hrA hrK
      (by change (t2.reg rK).natAbs < _; rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKbi, tk]; exact natAbs_lt (by omega))
      (natAbs_lt h1V) (natAbs_lt (by omega))
    set t5 := t4.setReg rAcc ((k' + 1 : ℕ) : ℤ)
    have q6 := op_ri' .add rK rK 2 t5 ((k' + 2 : ℕ) : ℤ)
      (by show t5.reg rK + 2 = _
          rw [setReg_reg_ne _ _ nKA]; change t2.reg rK + 2 = _
          rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKbi, tk]; push_cast; rfl)
      hrK hrK
      (by rw [setReg_reg_ne _ _ nKA]; change (t2.reg rK).natAbs < _
          rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKbi, tk]; exact natAbs_lt (by omega))
      (natAbs_lt h2V) (natAbs_lt (by omega))
    set t6 := t5.setReg rK ((k' + 2 : ℕ) : ℤ)
    have q7 := op_ri' .add rBase rBase 1 t6 ((b' + 1 : ℕ) : ℤ)
      (by show t6.reg rBase + 1 = _
          rw [setReg_reg_ne _ _ nBK, setReg_reg_ne _ _ nBA]; change t2.reg rBase + 1 = _
          rw [setReg_reg_ne _ _ nBs, setReg_reg_ne _ _ nBbi, tb]; push_cast; rfl)
      hrB hrB
      (by rw [setReg_reg_ne _ _ nBK, setReg_reg_ne _ _ nBA]; change (t2.reg rBase).natAbs < _
          rw [setReg_reg_ne _ _ nBs, setReg_reg_ne _ _ nBbi, tb]; exact natAbs_lt (by omega))
      (natAbs_lt h1V) (natAbs_lt (by omega))
    set t7 := t6.setReg rBase ((b' + 1 : ℕ) : ℤ)
    have q8 := op_ri' .div rC rC 2 t7 ((c' / 2 : ℕ) : ℤ)
      (by show t7.reg rC / 2 = _
          rw [setReg_reg_ne _ _ nBC.symm, setReg_reg_ne _ _ nCK, setReg_reg_ne _ _ nCA]
          change t2.reg rC / 2 = _
          rw [setReg_reg_ne _ _ nCs, setReg_reg_ne _ _ nCbi, tc,
              show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_div])
      hrC hrC
      (by rw [setReg_reg_ne _ _ nBC.symm, setReg_reg_ne _ _ nCK, setReg_reg_ne _ _ nCA]
          change (t2.reg rC).natAbs < _
          rw [setReg_reg_ne _ _ nCs, setReg_reg_ne _ _ nCbi, tc]; exact natAbs_lt (by omega))
      (natAbs_lt h2V) (natAbs_lt (by have := Nat.div_le_self c' 2; omega))
    have hall := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq q8))))))
    rw [hall.1]
    refine ⟨⟨b' + 1, k' + 1, c' / 2, k' + 2, by omega,
      by rw [setReg_reg_ne _ _ nBC, setReg_reg_self],
      by rw [setReg_reg_ne _ _ nCA.symm, setReg_reg_ne _ _ nBA.symm, setReg_reg_ne _ _ nKA.symm, setReg_reg_self],
      by rw [setReg_reg_self],
      by rw [setReg_reg_ne _ _ nCK.symm, setReg_reg_ne _ _ nBK.symm, setReg_reg_self],
      by omega, Nat.le_trans (Nat.div_le_self c' 2) hc', by omega, by omega, ?_,
      fun r r1 r2 r3 r4 r5 r6 => by
        rw [setReg_reg_ne _ _ r2, setReg_reg_ne _ _ r1, setReg_reg_ne _ _ r3, setReg_reg_ne _ _ r4]
        change t2.reg r = _
        rw [setReg_reg_ne _ _ r6, setReg_reg_ne _ _ r5, tfr r r1 r2 r3 r4 r5 r6],
      by simpa [t7, t6, t5, t4, t3, t2, t1] using tarr⟩, hall.2.trans (by omega)⟩
    · change ((t.out ++ (bitsN 3 3 ++ (bitsN v b' ++ bitsN v selV))) ++
          (bitsN 3 4 ++ (bitsN v a' ++ bitsN v k'))) ++ _ = _
      rw [← gateBits_and, ← gateBits_xor, List.append_assoc, List.append_assoc]
      simpa [parGtLoop, selV, List.flatMap_cons] using hout
  have hI0 : I n s3 := by
    refine ⟨base, k, c, k + 1, le_rfl,
      by rw [setReg_reg_ne _ _ nBK, setReg_reg_ne _ _ nBA]; exact sB,
      by rw [setReg_reg_ne _ _ nKA.symm, setReg_reg_self],
      by rw [setReg_reg_ne _ _ nCK, setReg_reg_ne _ _ nCA]; exact sC,
      by rw [setReg_reg_self], by omega, le_rfl, by omega, by omega, ?_,
      fun r _ _ r3 r4 _ _ => by rw [setReg_reg_ne _ _ r3, setReg_reg_ne _ _ r4], rfl⟩
    change (s.out ++ (bitsN 3 0 ++ (bitsN v 0 ++ bitsN v 0))) ++ _ = _
    rw [← gateBits_const0, List.append_assoc]
    rfl
  have hs3N : s3.reg rN = n := by rw [setReg_reg_ne _ _ nNK, setReg_reg_ne _ _ nNA]; exact sN
  obtain ⟨⟨b', a', c', k', _, _, _, _, hk', _, _, hkEq, _, hout, hfr, harr⟩, hC⟩ :=
    rep_runs I hrN hs3N hnV hstep hI0
  have hrep : Runs (.rep (.reg rN) body) s3 _ (iC V Zi + n * (iC V Zi + 14 * iC V Zi)) := ⟨rfl, hC⟩
  have hall := r1.seq (r2.seq (r3.seq hrep))
  refine ⟨_, hall.mono ?_, ?_, ?_, hfr, harr⟩
  · have e1 : n * (iC V Zi + 14 * iC V Zi) = 15 * n * iC V Zi := by ring
    have e2 : (15 * n + 8) * iC V Zi = 15 * n * iC V Zi + 8 * iC V Zi := by ring
    omega
  · rw [IBC.serial, Kill.emit_val]
    simpa [parGtLoop] using hout
  · rw [hk', hkEq, Nat.sub_zero]; push_cast; ring

/-- Emit `IBC.serial v (eqGt z0 z1 base n c k)` onto `out` and advance `rK := k + 2 * n + 1`. -/
def emitEqP (rV rZ0 rZ1 rBase rN rC rK rAcc rBit rSel : ℕ) : Prog :=
  .seq (emitConstP rV 1)
  (.seq (.ins (.mov (.reg rAcc) (.reg rK)))
  (.seq (.ins (.op .add (.reg rK) (.reg rK) (.imm 1)))
  (.rep (.reg rN)
    (.seq (.ins (.op .mod (.reg rBit) (.reg rC) (.imm 2)))
    (.seq (.ite (.reg rBit)
            (.ins (.mov (.reg rSel) (.reg rZ0)))
            (.ins (.mov (.reg rSel) (.reg rZ1))))
    (.seq (emitGateRR rV 4 rBase rSel)
    (.seq (emitGateRR rV 3 rAcc rK)
    (.seq (.ins (.op .add (.reg rAcc) (.reg rK) (.imm 1)))
    (.seq (.ins (.op .add (.reg rK) (.reg rK) (.imm 2)))
    (.seq (.ins (.op .add (.reg rBase) (.reg rBase) (.imm 1)))
          (.ins (.op .div (.reg rC) (.reg rC) (.imm 2)))))))))))))

theorem emitEqP_spec (rV rZ0 rZ1 rBase rN rC rK rAcc rBit rSel : ℕ)
    (v z0 z1 base n c k V Zi : ℕ) (s : St)
    (hdist : List.Nodup [rV, rZ0, rZ1, rBase, rN, rC, rK, rAcc, rBit, rSel])
    (hZ : ∀ r ∈ [rV, rZ0, rZ1, rBase, rN, rC, rK, rAcc, rBit, rSel], r < 2 ^ Zi)
    (hV3 : 3 ≤ V) (hvV : v ≤ V) (hv : v < 2 ^ V)
    (hz0 : z0 < 2 ^ V) (hz1 : z1 < 2 ^ V) (hbV : base + n < 2 ^ V) (hnV : n < 2 ^ V)
    (hcV : c < 2 ^ V) (hkV : k + 2 * n + 2 < 2 ^ V)
    (sV : s.reg rV = v) (sZ0 : s.reg rZ0 = z0) (sZ1 : s.reg rZ1 = z1)
    (sB : s.reg rBase = base) (sN : s.reg rN = n) (sC : s.reg rC = c) (sK : s.reg rK = k) :
    ∃ s', Runs (emitEqP rV rZ0 rZ1 rBase rN rC rK rAcc rBit rSel) s s'
        ((15 * n + 8) * iC V Zi) ∧
      s'.out = s.out ++ IBC.serial v (eqGt z0 z1 base n c k) ∧
      s'.reg rK = ((k + 2 * n + 1 : ℕ) : ℤ) ∧
      (∀ r, r ≠ rBase → r ≠ rC → r ≠ rK → r ≠ rAcc → r ≠ rBit → r ≠ rSel →
        s'.reg r = s.reg r) ∧
      s'.arr = s.arr := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨nV0, nV1, nVB, nVN, nVC, nVK, nVA, nVbi, nVs⟩,
          ⟨n01, n0B, n0N, n0C, n0K, n0A, n0bi, n0s⟩,
          ⟨n1B, n1N, n1C, n1K, n1A, n1bi, n1s⟩,
          ⟨nBN, nBC, nBK, nBA, nBbi, nBs⟩,
          ⟨nNC, nNK, nNA, nNbi, nNs⟩,
          ⟨nCK, nCA, nCbi, nCs⟩,
          ⟨nKA, nKbi, nKs⟩,
          ⟨nAbi, nAs⟩, nbis, _⟩ := hdist
  have hR : rV < 2 ^ Zi ∧ rZ0 < 2 ^ Zi ∧ rZ1 < 2 ^ Zi ∧ rBase < 2 ^ Zi ∧ rN < 2 ^ Zi ∧
      rC < 2 ^ Zi ∧ rK < 2 ^ Zi ∧ rAcc < 2 ^ Zi ∧ rBit < 2 ^ Zi ∧ rSel < 2 ^ Zi :=
    ⟨hZ _ (by simp), hZ _ (by simp), hZ _ (by simp), hZ _ (by simp), hZ _ (by simp),
     hZ _ (by simp), hZ _ (by simp), hZ _ (by simp), hZ _ (by simp), hZ _ (by simp)⟩
  obtain ⟨hrV, hrZ0, hrZ1, hrB, hrN, hrC, hrK, hrA, hrBi, hrS⟩ := hR
  have h1V : (1 : ℕ) < 2 ^ V := Nat.one_lt_two_pow (by omega)
  have h2V : (2 : ℕ) < 2 ^ V :=
    lt_of_lt_of_le (by norm_num : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV3)
  have h3V : (3 : ℕ) < 2 ^ V :=
    lt_of_lt_of_le (by norm_num : 3 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV3)
  have h4V : (4 : ℕ) < 2 ^ V :=
    lt_of_lt_of_le (by norm_num : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV3)
  have r1 := emitConstP_runs rV 1 v s hV3 hvV hv h1V hrV sV
  set s1 := { s with out := s.out ++ (bitsN 3 1 ++ (bitsN v 0 ++ bitsN v 0)) }
  have r2 := mov_rr' (V := V) rAcc rK s1 (k : ℤ) sK hrA hrK (natAbs_lt (by omega))
  set s2 := s1.setReg rAcc (k : ℤ)
  have r3 := op_ri' .add rK rK 1 s2 ((k + 1 : ℕ) : ℤ)
    (by show s2.reg rK + 1 = _; rw [setReg_reg_ne _ _ nKA, sK]; push_cast; rfl)
    hrK hrK (by rw [setReg_reg_ne _ _ nKA, sK]; exact natAbs_lt (by omega)) (natAbs_lt h1V)
    (natAbs_lt (by omega))
  set s3 := s2.setReg rK ((k + 1 : ℕ) : ℤ)
  let body := Prog.seq (.ins (.op .mod (.reg rBit) (.reg rC) (.imm 2)))
    (.seq (.ite (.reg rBit)
            (.ins (.mov (.reg rSel) (.reg rZ0)))
            (.ins (.mov (.reg rSel) (.reg rZ1))))
    (.seq (emitGateRR rV 4 rBase rSel)
    (.seq (emitGateRR rV 3 rAcc rK)
    (.seq (.ins (.op .add (.reg rAcc) (.reg rK) (.imm 1)))
    (.seq (.ins (.op .add (.reg rK) (.reg rK) (.imm 2)))
    (.seq (.ins (.op .add (.reg rBase) (.reg rBase) (.imm 1)))
          (.ins (.op .div (.reg rC) (.reg rC) (.imm 2)))))))))
  let I : ℕ → St → Prop := fun j t => ∃ (b' a' c' k' : ℕ),
    j ≤ n ∧
    t.reg rBase = b' ∧ t.reg rAcc = a' ∧ t.reg rC = c' ∧ t.reg rK = k' ∧
    b' + j ≤ base + n ∧ c' ≤ c ∧ k' = k + 1 + 2 * (n - j) ∧ a' < k' ∧
    t.out ++ (eqGtLoop z0 z1 b' a' j c' k').flatMap (Kill.gateBits v) =
      s.out ++ (eqGt z0 z1 base n c k).flatMap (Kill.gateBits v) ∧
    (∀ r, r ≠ rBase → r ≠ rC → r ≠ rK → r ≠ rAcc → r ≠ rBit → r ≠ rSel → t.reg r = s.reg r) ∧
    t.arr = s.arr
  have hstep : ∀ j t, I (j + 1) t → I j (body.run t).val ∧ (body.run t).cost ≤ 14 * iC V Zi := by
    intro j t ⟨b', a', c', k', hj, tb, ta, tc, tk, hb', hc', hk', ha', hout, tfr, tarr⟩
    have tV : t.reg rV = v := by rw [tfr rV nVB nVC nVK nVA nVbi nVs, sV]
    have tZ0 : t.reg rZ0 = z0 := by rw [tfr rZ0 n0B n0C n0K n0A n0bi n0s, sZ0]
    have tZ1 : t.reg rZ1 = z1 := by rw [tfr rZ1 n1B n1C n1K n1A n1bi n1s, sZ1]
    have hm2 : c' % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have q1 := op_ri' .mod rBit rC 2 t ((c' % 2 : ℕ) : ℤ)
      (by show t.reg rC % 2 = _; rw [tc, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_emod])
      hrBi hrC (by rw [tc]; exact natAbs_lt (by omega)) (natAbs_lt h2V) (natAbs_lt (by omega))
    set t1 := t.setReg rBit ((c' % 2 : ℕ) : ℤ)
    set selV : ℕ := if c' % 2 = 1 then z0 else z1
    have hselV : selV < 2 ^ V := by dsimp [selV]; split_ifs <;> assumption
    have q2 : Runs (.ite (.reg rBit) (.ins (.mov (.reg rSel) (.reg rZ0)))
        (.ins (.mov (.reg rSel) (.reg rZ1)))) t1 (t1.setReg rSel (selV : ℤ)) (2 * iC V Zi) := by
      rcases Nat.mod_two_eq_zero_or_one c' with h0 | h1
      · have hb0 : t1.reg rBit = 0 := by simp [t1, h0]
        have hm := mov_rr' rSel rZ1 t1 (selV : ℤ)
          (by rw [setReg_reg_ne _ _ n1bi, tZ1]; simp [selV, h0]) hrS hrZ1 (natAbs_lt hselV)
        exact (ite_neg_runs (V := V) hrBi hb0 hm).mono (by omega)
      · have hb1 : t1.reg rBit = 1 := by simp [t1, h1]
        have hm := mov_rr' rSel rZ0 t1 (selV : ℤ)
          (by rw [setReg_reg_ne _ _ n0bi, tZ0]; simp [selV, h1]) hrS hrZ0 (natAbs_lt hselV)
        exact (ite_pos_runs hrBi (by rw [hb1]; exact natAbs_lt h1V) (by rw [hb1]; norm_num) hm).mono (by omega)
    set t2 := t1.setReg rSel (selV : ℤ)
    have q3 := emitGateRR_runs rV 4 rBase rSel v b' selV t2 hV3 hvV hv h4V (by omega) hselV
      hrV hrB hrS
      (by rw [setReg_reg_ne _ _ nVs, setReg_reg_ne _ _ nVbi, tV])
      (by rw [setReg_reg_ne _ _ nBs, setReg_reg_ne _ _ nBbi, tb])
      (by rw [setReg_reg_self])
    set t3 := { t2 with out := t2.out ++ (bitsN 3 4 ++ (bitsN v b' ++ bitsN v selV)) }
    have q4 := emitGateRR_runs rV 3 rAcc rK v a' k' t3 hV3 hvV hv h3V (by omega) (by omega)
      hrV hrA hrK
      (by change t2.reg rV = _; rw [setReg_reg_ne _ _ nVs, setReg_reg_ne _ _ nVbi, tV])
      (by change t2.reg rAcc = _; rw [setReg_reg_ne _ _ nAs, setReg_reg_ne _ _ nAbi, ta])
      (by change t2.reg rK = _; rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKbi, tk])
    set t4 := { t3 with out := t3.out ++ (bitsN 3 3 ++ (bitsN v a' ++ bitsN v k')) }
    have q5 := op_ri' .add rAcc rK 1 t4 ((k' + 1 : ℕ) : ℤ)
      (by show t4.reg rK + 1 = _; change t2.reg rK + 1 = _
          rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKbi, tk]; push_cast; rfl)
      hrA hrK
      (by change (t2.reg rK).natAbs < _; rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKbi, tk]; exact natAbs_lt (by omega))
      (natAbs_lt h1V) (natAbs_lt (by omega))
    set t5 := t4.setReg rAcc ((k' + 1 : ℕ) : ℤ)
    have q6 := op_ri' .add rK rK 2 t5 ((k' + 2 : ℕ) : ℤ)
      (by show t5.reg rK + 2 = _; rw [setReg_reg_ne _ _ nKA]; change t2.reg rK + 2 = _
          rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKbi, tk]; push_cast; rfl)
      hrK hrK
      (by rw [setReg_reg_ne _ _ nKA]; change (t2.reg rK).natAbs < _
          rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKbi, tk]; exact natAbs_lt (by omega))
      (natAbs_lt h2V) (natAbs_lt (by omega))
    set t6 := t5.setReg rK ((k' + 2 : ℕ) : ℤ)
    have q7 := op_ri' .add rBase rBase 1 t6 ((b' + 1 : ℕ) : ℤ)
      (by show t6.reg rBase + 1 = _
          rw [setReg_reg_ne _ _ nBK, setReg_reg_ne _ _ nBA]; change t2.reg rBase + 1 = _
          rw [setReg_reg_ne _ _ nBs, setReg_reg_ne _ _ nBbi, tb]; push_cast; rfl)
      hrB hrB
      (by rw [setReg_reg_ne _ _ nBK, setReg_reg_ne _ _ nBA]; change (t2.reg rBase).natAbs < _
          rw [setReg_reg_ne _ _ nBs, setReg_reg_ne _ _ nBbi, tb]; exact natAbs_lt (by omega))
      (natAbs_lt h1V) (natAbs_lt (by omega))
    set t7 := t6.setReg rBase ((b' + 1 : ℕ) : ℤ)
    have q8 := op_ri' .div rC rC 2 t7 ((c' / 2 : ℕ) : ℤ)
      (by show t7.reg rC / 2 = _
          rw [setReg_reg_ne _ _ nBC.symm, setReg_reg_ne _ _ nCK, setReg_reg_ne _ _ nCA]
          change t2.reg rC / 2 = _
          rw [setReg_reg_ne _ _ nCs, setReg_reg_ne _ _ nCbi, tc,
              show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_div])
      hrC hrC
      (by rw [setReg_reg_ne _ _ nBC.symm, setReg_reg_ne _ _ nCK, setReg_reg_ne _ _ nCA]
          change (t2.reg rC).natAbs < _
          rw [setReg_reg_ne _ _ nCs, setReg_reg_ne _ _ nCbi, tc]; exact natAbs_lt (by omega))
      (natAbs_lt h2V) (natAbs_lt (by have := Nat.div_le_self c' 2; omega))
    have hall := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq q8))))))
    rw [hall.1]
    refine ⟨⟨b' + 1, k' + 1, c' / 2, k' + 2, by omega,
      by rw [setReg_reg_ne _ _ nBC, setReg_reg_self],
      by rw [setReg_reg_ne _ _ nCA.symm, setReg_reg_ne _ _ nBA.symm, setReg_reg_ne _ _ nKA.symm, setReg_reg_self],
      by rw [setReg_reg_self],
      by rw [setReg_reg_ne _ _ nCK.symm, setReg_reg_ne _ _ nBK.symm, setReg_reg_self],
      by omega, Nat.le_trans (Nat.div_le_self c' 2) hc', by omega, by omega, ?_,
      fun r r1 r2 r3 r4 r5 r6 => by
        rw [setReg_reg_ne _ _ r2, setReg_reg_ne _ _ r1, setReg_reg_ne _ _ r3, setReg_reg_ne _ _ r4]
        change t2.reg r = _
        rw [setReg_reg_ne _ _ r6, setReg_reg_ne _ _ r5, tfr r r1 r2 r3 r4 r5 r6],
      by simpa [t7, t6, t5, t4, t3, t2, t1] using tarr⟩, hall.2.trans (by omega)⟩
    · change ((t.out ++ (bitsN 3 4 ++ (bitsN v b' ++ bitsN v selV))) ++
          (bitsN 3 3 ++ (bitsN v a' ++ bitsN v k'))) ++ _ = _
      rw [← gateBits_xor, ← gateBits_and, List.append_assoc, List.append_assoc]
      simpa [eqGtLoop, selV, List.flatMap_cons] using hout
  have hI0 : I n s3 := by
    refine ⟨base, k, c, k + 1, le_rfl,
      by rw [setReg_reg_ne _ _ nBK, setReg_reg_ne _ _ nBA]; exact sB,
      by rw [setReg_reg_ne _ _ nKA.symm, setReg_reg_self],
      by rw [setReg_reg_ne _ _ nCK, setReg_reg_ne _ _ nCA]; exact sC,
      by rw [setReg_reg_self], by omega, le_rfl, by omega, by omega, ?_,
      fun r _ _ r3 r4 _ _ => by rw [setReg_reg_ne _ _ r3, setReg_reg_ne _ _ r4], rfl⟩
    change (s.out ++ (bitsN 3 1 ++ (bitsN v 0 ++ bitsN v 0))) ++ _ = _
    rw [← gateBits_const1, List.append_assoc]
    rfl
  have hs3N : s3.reg rN = n := by rw [setReg_reg_ne _ _ nNK, setReg_reg_ne _ _ nNA]; exact sN
  obtain ⟨⟨b', a', c', k', _, _, _, _, hk', _, _, hkEq, _, hout, hfr, harr⟩, hC⟩ :=
    rep_runs I hrN hs3N hnV hstep hI0
  have hrep : Runs (.rep (.reg rN) body) s3 _ (iC V Zi + n * (iC V Zi + 14 * iC V Zi)) := ⟨rfl, hC⟩
  have hall := r1.seq (r2.seq (r3.seq hrep))
  refine ⟨_, hall.mono ?_, ?_, ?_, hfr, harr⟩
  · have e1 : n * (iC V Zi + 14 * iC V Zi) = 15 * n * iC V Zi := by ring
    have e2 : (15 * n + 8) * iC V Zi = 15 * n * iC V Zi + 8 * iC V Zi := by ring
    omega
  · rw [IBC.serial, Kill.emit_val]
    simpa [eqGtLoop] using hout
  · rw [hk', hkEq, Nat.sub_zero]; push_cast; ring

/-- Emit `IBC.serial v (ltGt z0 z1 base n c k)` onto `out` and advance `rK := k + 4 * n + 2`.
Uses `rAcc, rBit, rSel, rU, rT1, rT2` as scratch (all 13 registers distinct).
After the `rep rN` loop, `rC` holds `c / 2^n`, which is nonzero iff `2^n ≤ c`! -/
def emitLtP (rV rZ0 rZ1 rBase rN rC rK rAcc rBit rSel rU rT1 rT2 : ℕ) : Prog :=
  .seq (emitConstP rV 0)
  (.seq (.ins (.mov (.reg rAcc) (.reg rK)))
  (.seq (.ins (.op .add (.reg rK) (.reg rK) (.imm 1)))
  (.seq (.rep (.reg rN)
    (.seq (.ins (.op .mod (.reg rBit) (.reg rC) (.imm 2)))
    (.seq (.ite (.reg rBit)
            (.seq (.ins (.mov (.reg rSel) (.reg rZ1)))
                  (.ins (.mov (.reg rU) (.reg rBase))))
            (.seq (.ins (.mov (.reg rSel) (.reg rZ0)))
                  (.ins (.mov (.reg rU) (.reg rK)))))
    (.seq (emitGateRR rV 4 rBase rZ1)
    (.seq (emitGateRR rV 4 rAcc rSel)
    (.seq (.ins (.op .add (.reg rT1) (.reg rK) (.imm 1)))
    (.seq (emitGateRR rV 3 rU rT1)
    (.seq (.ins (.op .add (.reg rT2) (.reg rK) (.imm 2)))
    (.seq (emitGateRR rV 4 rT2 rSel)
    (.seq (.ins (.op .add (.reg rAcc) (.reg rK) (.imm 3)))
    (.seq (.ins (.op .add (.reg rK) (.reg rK) (.imm 4)))
    (.seq (.ins (.op .add (.reg rBase) (.reg rBase) (.imm 1)))
          (.ins (.op .div (.reg rC) (.reg rC) (.imm 2)))))))))))))))
  (.seq (.ins (.op .sub (.reg rT1) (.reg rK) (.imm 1)))
  (.seq (.ite (.reg rC)
          (.ins (.mov (.reg rSel) (.reg rZ1)))
          (.ins (.mov (.reg rSel) (.reg rZ0))))
  (.seq (emitGateRR rV 4 rT1 rSel)
        (.ins (.op .add (.reg rK) (.reg rK) (.imm 1)))))))))

theorem emitLtP_spec (rV rZ0 rZ1 rBase rN rC rK rAcc rBit rSel rU rT1 rT2 : ℕ)
    (v z0 z1 base n c k V Zi : ℕ) (s : St)
    (hdist : List.Nodup [rV, rZ0, rZ1, rBase, rN, rC, rK, rAcc, rBit, rSel, rU, rT1, rT2])
    (hZ : ∀ r ∈ [rV, rZ0, rZ1, rBase, rN, rC, rK, rAcc, rBit, rSel, rU, rT1, rT2], r < 2 ^ Zi)
    (hV3 : 3 ≤ V) (hvV : v ≤ V) (hv : v < 2 ^ V)
    (hz0 : z0 < 2 ^ V) (hz1 : z1 < 2 ^ V) (hbV : base + n < 2 ^ V) (hnV : n < 2 ^ V)
    (hcV : c < 2 ^ V) (hkV : k + 4 * n + 4 < 2 ^ V)
    (sV : s.reg rV = v) (sZ0 : s.reg rZ0 = z0) (sZ1 : s.reg rZ1 = z1)
    (sB : s.reg rBase = base) (sN : s.reg rN = n) (sC : s.reg rC = c) (sK : s.reg rK = k) :
    ∃ s', Runs (emitLtP rV rZ0 rZ1 rBase rN rC rK rAcc rBit rSel rU rT1 rT2) s s'
        ((25 * n + 16) * iC V Zi) ∧
      s'.out = s.out ++ IBC.serial v (ltGt z0 z1 base n c k) ∧
      s'.reg rK = ((k + 4 * n + 2 : ℕ) : ℤ) ∧
      (∀ r, r ≠ rBase → r ≠ rC → r ≠ rK → r ≠ rAcc → r ≠ rBit → r ≠ rSel →
            r ≠ rU → r ≠ rT1 → r ≠ rT2 → s'.reg r = s.reg r) ∧
      s'.arr = s.arr := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨nV0, nV1, nVB, nVN, nVC, nVK, nVA, nVbi, nVs, nVU, nVT1, nVT2⟩,
          ⟨n01, n0B, n0N, n0C, n0K, n0A, n0bi, n0s, n0U, n0T1, n0T2⟩,
          ⟨n1B, n1N, n1C, n1K, n1A, n1bi, n1s, n1U, n1T1, n1T2⟩,
          ⟨nBN, nBC, nBK, nBA, nBbi, nBs, nBU, nBT1, nBT2⟩,
          ⟨nNC, nNK, nNA, nNbi, nNs, nNU, nNT1, nNT2⟩,
          ⟨nCK, nCA, nCbi, nCs, nCU, nCT1, nCT2⟩,
          ⟨nKA, nKbi, nKs, nKU, nKT1, nKT2⟩,
          ⟨nAbi, nAs, nAU, nAT1, nAT2⟩,
          ⟨nbis, nbiU, nbiT1, nbiT2⟩,
          ⟨nsU, nsT1, nsT2⟩, ⟨nUT1, nUT2⟩, nT12, _⟩ := hdist
  have hR : rV < 2 ^ Zi ∧ rZ0 < 2 ^ Zi ∧ rZ1 < 2 ^ Zi ∧ rBase < 2 ^ Zi ∧ rN < 2 ^ Zi ∧
      rC < 2 ^ Zi ∧ rK < 2 ^ Zi ∧ rAcc < 2 ^ Zi ∧ rBit < 2 ^ Zi ∧ rSel < 2 ^ Zi ∧
      rU < 2 ^ Zi ∧ rT1 < 2 ^ Zi ∧ rT2 < 2 ^ Zi :=
    ⟨hZ _ (by simp), hZ _ (by simp), hZ _ (by simp), hZ _ (by simp), hZ _ (by simp),
     hZ _ (by simp), hZ _ (by simp), hZ _ (by simp), hZ _ (by simp), hZ _ (by simp),
     hZ _ (by simp), hZ _ (by simp), hZ _ (by simp)⟩
  obtain ⟨hrV, hrZ0, hrZ1, hrB, hrN, hrC, hrK, hrA, hrBi, hrS, hrU, hrT1, hrT2⟩ := hR
  have h0V : (0 : ℕ) < 2 ^ V := Nat.two_pow_pos V
  have h1V : (1 : ℕ) < 2 ^ V := Nat.one_lt_two_pow (by omega)
  have h2V : (2 : ℕ) < 2 ^ V :=
    lt_of_lt_of_le (by norm_num : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV3)
  have h3V : (3 : ℕ) < 2 ^ V :=
    lt_of_lt_of_le (by norm_num : 3 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV3)
  have h4V : (4 : ℕ) < 2 ^ V :=
    lt_of_lt_of_le (by norm_num : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hV3)
  have r1 := emitConstP_runs rV 0 v s hV3 hvV hv h0V hrV sV
  set s1 := { s with out := s.out ++ (bitsN 3 0 ++ (bitsN v 0 ++ bitsN v 0)) }
  have r2 := mov_rr' (V := V) rAcc rK s1 (k : ℤ) sK hrA hrK (natAbs_lt (by omega))
  set s2 := s1.setReg rAcc (k : ℤ)
  have r3 := op_ri' .add rK rK 1 s2 ((k + 1 : ℕ) : ℤ)
    (by show s2.reg rK + 1 = _; rw [setReg_reg_ne _ _ nKA, sK]; push_cast; rfl)
    hrK hrK (by rw [setReg_reg_ne _ _ nKA, sK]; exact natAbs_lt (by omega)) (natAbs_lt h1V)
    (natAbs_lt (by omega))
  set s3 := s2.setReg rK ((k + 1 : ℕ) : ℤ)
  let body := Prog.seq (.ins (.op .mod (.reg rBit) (.reg rC) (.imm 2)))
    (.seq (.ite (.reg rBit)
            (.seq (.ins (.mov (.reg rSel) (.reg rZ1)))
                  (.ins (.mov (.reg rU) (.reg rBase))))
            (.seq (.ins (.mov (.reg rSel) (.reg rZ0)))
                  (.ins (.mov (.reg rU) (.reg rK)))))
    (.seq (emitGateRR rV 4 rBase rZ1)
    (.seq (emitGateRR rV 4 rAcc rSel)
    (.seq (.ins (.op .add (.reg rT1) (.reg rK) (.imm 1)))
    (.seq (emitGateRR rV 3 rU rT1)
    (.seq (.ins (.op .add (.reg rT2) (.reg rK) (.imm 2)))
    (.seq (emitGateRR rV 4 rT2 rSel)
    (.seq (.ins (.op .add (.reg rAcc) (.reg rK) (.imm 3)))
    (.seq (.ins (.op .add (.reg rK) (.reg rK) (.imm 4)))
    (.seq (.ins (.op .add (.reg rBase) (.reg rBase) (.imm 1)))
          (.ins (.op .div (.reg rC) (.reg rC) (.imm 2)))))))))))))
  let I : ℕ → St → Prop := fun j t => ∃ (b' a' k' : ℕ),
    j ≤ n ∧
    t.reg rBase = b' ∧ t.reg rAcc = a' ∧ t.reg rC = ((c / 2 ^ (n - j) : ℕ) : ℤ) ∧
    t.reg rK = k' ∧
    b' + j ≤ base + n ∧ k' = k + 1 + 4 * (n - j) ∧ a' < k' ∧
    t.out ++ (ltGtLoop z0 z1 b' a' j (c / 2 ^ (n - j)) k').flatMap (Kill.gateBits v) =
      s.out ++ (Gt.const 0 :: ltGtLoop z0 z1 base k n c (k + 1)).flatMap (Kill.gateBits v) ∧
    (∀ r, r ≠ rBase → r ≠ rC → r ≠ rK → r ≠ rAcc → r ≠ rBit → r ≠ rSel →
          r ≠ rU → r ≠ rT1 → r ≠ rT2 → t.reg r = s.reg r) ∧
    t.arr = s.arr
  have hstep : ∀ j t, I (j + 1) t → I j (body.run t).val ∧ (body.run t).cost ≤ 24 * iC V Zi := by
    intro j t ⟨b', a', k', hj, tb, ta, tc, tk, hb', hk', ha', hout, tfr, tarr⟩
    set c' := c / 2 ^ (n - (j + 1))
    have hc'le : c' ≤ c := Nat.div_le_self _ _
    have hc'div : c' / 2 = c / 2 ^ (n - j) := by
      dsimp only [c']
      rw [Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
    have tV : t.reg rV = v := by
      rw [tfr rV nVB nVC nVK nVA nVbi nVs nVU nVT1 nVT2, sV]
    have tZ0 : t.reg rZ0 = z0 := by
      rw [tfr rZ0 n0B n0C n0K n0A n0bi n0s n0U n0T1 n0T2, sZ0]
    have tZ1 : t.reg rZ1 = z1 := by
      rw [tfr rZ1 n1B n1C n1K n1A n1bi n1s n1U n1T1 n1T2, sZ1]
    have hm2 : c' % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have q1 := op_ri' .mod rBit rC 2 t ((c' % 2 : ℕ) : ℤ)
      (by show t.reg rC % 2 = _; rw [tc, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_emod])
      hrBi hrC (by rw [tc]; exact natAbs_lt (by omega)) (natAbs_lt h2V) (natAbs_lt (by omega))
    set t1 := t.setReg rBit ((c' % 2 : ℕ) : ℤ)
    set selV : ℕ := if c' % 2 = 1 then z1 else z0
    set uV : ℕ := if c' % 2 = 1 then b' else k'
    have hselV : selV < 2 ^ V := by dsimp [selV]; split_ifs <;> assumption
    have huV : uV < 2 ^ V := by dsimp [uV]; split_ifs <;> omega
    have q2 : Runs (.ite (.reg rBit)
        (.seq (.ins (.mov (.reg rSel) (.reg rZ1))) (.ins (.mov (.reg rU) (.reg rBase))))
        (.seq (.ins (.mov (.reg rSel) (.reg rZ0))) (.ins (.mov (.reg rU) (.reg rK)))))
        t1 ((t1.setReg rSel (selV : ℤ)).setReg rU (uV : ℤ)) (3 * iC V Zi) := by
      rcases Nat.mod_two_eq_zero_or_one c' with h0 | h1
      · have hb0 : t1.reg rBit = 0 := by simp [t1, h0]
        have ma := mov_rr' rSel rZ0 t1 (selV : ℤ)
          (by rw [setReg_reg_ne _ _ n0bi, tZ0]; simp [selV, h0]) hrS hrZ0 (natAbs_lt hselV)
        have mb := mov_rr' rU rK (t1.setReg rSel (selV : ℤ)) (uV : ℤ)
          (by rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKbi, tk]; simp [uV, h0])
          hrU hrK (natAbs_lt huV)
        exact (ite_neg_runs (V := V) hrBi hb0 (ma.seq mb)).mono (by omega)
      · have hb1 : t1.reg rBit = 1 := by simp [t1, h1]
        have ma := mov_rr' rSel rZ1 t1 (selV : ℤ)
          (by rw [setReg_reg_ne _ _ n1bi, tZ1]; simp [selV, h1]) hrS hrZ1 (natAbs_lt hselV)
        have mb := mov_rr' rU rBase (t1.setReg rSel (selV : ℤ)) (uV : ℤ)
          (by rw [setReg_reg_ne _ _ nBs, setReg_reg_ne _ _ nBbi, tb]; simp [uV, h1])
          hrU hrB (natAbs_lt huV)
        exact (ite_pos_runs hrBi (by rw [hb1]; exact natAbs_lt h1V) (by rw [hb1]; norm_num)
          (ma.seq mb)).mono (by omega)
    set t2 := (t1.setReg rSel (selV : ℤ)).setReg rU (uV : ℤ)
    have ht2V : t2.reg rV = v := by
      rw [setReg_reg_ne _ _ nVU, setReg_reg_ne _ _ nVs, setReg_reg_ne _ _ nVbi, tV]
    have ht2Z1 : t2.reg rZ1 = z1 := by
      rw [setReg_reg_ne _ _ n1U, setReg_reg_ne _ _ n1s, setReg_reg_ne _ _ n1bi, tZ1]
    have ht2B : t2.reg rBase = b' := by
      rw [setReg_reg_ne _ _ nBU, setReg_reg_ne _ _ nBs, setReg_reg_ne _ _ nBbi, tb]
    have ht2A : t2.reg rAcc = a' := by
      rw [setReg_reg_ne _ _ nAU, setReg_reg_ne _ _ nAs, setReg_reg_ne _ _ nAbi, ta]
    have ht2S : t2.reg rSel = selV := by rw [setReg_reg_ne _ _ nsU, setReg_reg_self]
    have ht2U : t2.reg rU = uV := by rw [setReg_reg_self]
    have ht2K : t2.reg rK = k' := by
      rw [setReg_reg_ne _ _ nKU, setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKbi, tk]
    have ht2C : t2.reg rC = c' := by
      rw [setReg_reg_ne _ _ nCU, setReg_reg_ne _ _ nCs, setReg_reg_ne _ _ nCbi, tc]
    have q3 := emitGateRR_runs rV 4 rBase rZ1 v b' z1 t2 hV3 hvV hv h4V (by omega) hz1
      hrV hrB hrZ1 ht2V ht2B ht2Z1
    set t3 := { t2 with out := t2.out ++ (bitsN 3 4 ++ (bitsN v b' ++ bitsN v z1)) }
    have q4 := emitGateRR_runs rV 4 rAcc rSel v a' selV t3 hV3 hvV hv h4V (by omega) hselV
      hrV hrA hrS ht2V ht2A ht2S
    set t4 := { t3 with out := t3.out ++ (bitsN 3 4 ++ (bitsN v a' ++ bitsN v selV)) }
    have q5 := op_ri' .add rT1 rK 1 t4 ((k' + 1 : ℕ) : ℤ)
      (by show t4.reg rK + 1 = _; change t2.reg rK + 1 = _; rw [ht2K]; push_cast; rfl)
      hrT1 hrK (by change (t2.reg rK).natAbs < _; rw [ht2K]; exact natAbs_lt (by omega))
      (natAbs_lt h1V) (natAbs_lt (by omega))
    set t5 := t4.setReg rT1 ((k' + 1 : ℕ) : ℤ)
    have q6 := emitGateRR_runs rV 3 rU rT1 v uV (k' + 1) t5 hV3 hvV hv h3V huV (by omega)
      hrV hrU hrT1 (by rw [setReg_reg_ne _ _ nVT1]; exact ht2V)
      (by rw [setReg_reg_ne _ _ nUT1]; exact ht2U) (by rw [setReg_reg_self])
    set t6 := { t5 with out := t5.out ++ (bitsN 3 3 ++ (bitsN v uV ++ bitsN v (k' + 1))) }
    have q7 := op_ri' .add rT2 rK 2 t6 ((k' + 2 : ℕ) : ℤ)
      (by show t6.reg rK + 2 = _; change t5.reg rK + 2 = _
          rw [setReg_reg_ne _ _ nKT1]; change t2.reg rK + 2 = _; rw [ht2K]; push_cast; rfl)
      hrT2 hrK
      (by change (t5.reg rK).natAbs < _; rw [setReg_reg_ne _ _ nKT1]; change (t2.reg rK).natAbs < _
          rw [ht2K]; exact natAbs_lt (by omega))
      (natAbs_lt h2V) (natAbs_lt (by omega))
    set t7 := t6.setReg rT2 ((k' + 2 : ℕ) : ℤ)
    have q8 := emitGateRR_runs rV 4 rT2 rSel v (k' + 2) selV t7 hV3 hvV hv h4V (by omega) hselV
      hrV hrT2 hrS
      (by rw [setReg_reg_ne _ _ nVT2]; change t5.reg rV = _; rw [setReg_reg_ne _ _ nVT1]; exact ht2V)
      (by rw [setReg_reg_self])
      (by rw [setReg_reg_ne _ _ nsT2]; change t5.reg rSel = _; rw [setReg_reg_ne _ _ nsT1]; exact ht2S)
    set t8 := { t7 with out := t7.out ++ (bitsN 3 4 ++ (bitsN v (k' + 2) ++ bitsN v selV)) }
    have ht8K : t8.reg rK = k' := by
      change t7.reg rK = _; rw [setReg_reg_ne _ _ nKT2]; change t5.reg rK = _
      rw [setReg_reg_ne _ _ nKT1]; exact ht2K
    have q9 := op_ri' .add rAcc rK 3 t8 ((k' + 3 : ℕ) : ℤ)
      (by show t8.reg rK + 3 = _; rw [ht8K]; push_cast; rfl)
      hrA hrK (by rw [ht8K]; exact natAbs_lt (by omega)) (natAbs_lt h3V) (natAbs_lt (by omega))
    set t9 := t8.setReg rAcc ((k' + 3 : ℕ) : ℤ)
    have q10 := op_ri' .add rK rK 4 t9 ((k' + 4 : ℕ) : ℤ)
      (by show t9.reg rK + 4 = _; rw [setReg_reg_ne _ _ nKA, ht8K]; push_cast; rfl)
      hrK hrK (by rw [setReg_reg_ne _ _ nKA, ht8K]; exact natAbs_lt (by omega))
      (natAbs_lt h4V) (natAbs_lt (by omega))
    set t10 := t9.setReg rK ((k' + 4 : ℕ) : ℤ)
    have q11 := op_ri' .add rBase rBase 1 t10 ((b' + 1 : ℕ) : ℤ)
      (by show t10.reg rBase + 1 = _
          rw [setReg_reg_ne _ _ nBK, setReg_reg_ne _ _ nBA]
          change t7.reg rBase + 1 = _; rw [setReg_reg_ne _ _ nBT2]
          change t5.reg rBase + 1 = _; rw [setReg_reg_ne _ _ nBT1, ht2B]; push_cast; rfl)
      hrB hrB
      (by rw [setReg_reg_ne _ _ nBK, setReg_reg_ne _ _ nBA]
          change (t7.reg rBase).natAbs < _; rw [setReg_reg_ne _ _ nBT2]
          change (t5.reg rBase).natAbs < _; rw [setReg_reg_ne _ _ nBT1, ht2B]
          exact natAbs_lt (by omega))
      (natAbs_lt h1V) (natAbs_lt (by omega))
    set t11 := t10.setReg rBase ((b' + 1 : ℕ) : ℤ)
    have q12 := op_ri' .div rC rC 2 t11 ((c' / 2 : ℕ) : ℤ)
      (by show t11.reg rC / 2 = _
          rw [setReg_reg_ne _ _ nBC.symm, setReg_reg_ne _ _ nCK, setReg_reg_ne _ _ nCA]
          change t7.reg rC / 2 = _; rw [setReg_reg_ne _ _ nCT2]
          change t5.reg rC / 2 = _; rw [setReg_reg_ne _ _ nCT1, ht2C,
              show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_div])
      hrC hrC
      (by rw [setReg_reg_ne _ _ nBC.symm, setReg_reg_ne _ _ nCK, setReg_reg_ne _ _ nCA]
          change (t7.reg rC).natAbs < _; rw [setReg_reg_ne _ _ nCT2]
          change (t5.reg rC).natAbs < _; rw [setReg_reg_ne _ _ nCT1, ht2C]
          exact natAbs_lt (by omega))
      (natAbs_lt h2V) (natAbs_lt (by have := Nat.div_le_self c' 2; omega))
    have hall := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq (q8.seq
      (q9.seq (q10.seq (q11.seq q12))))))))))
    rw [hall.1]
    refine ⟨⟨b' + 1, k' + 3, k' + 4, by omega,
      by rw [setReg_reg_ne _ _ nBC, setReg_reg_self],
      by rw [setReg_reg_ne _ _ nCA.symm, setReg_reg_ne _ _ nBA.symm, setReg_reg_ne _ _ nKA.symm, setReg_reg_self],
      by rw [setReg_reg_self, hc'div],
      by rw [setReg_reg_ne _ _ nCK.symm, setReg_reg_ne _ _ nBK.symm, setReg_reg_self],
      by omega, by omega, by omega, ?_,
      fun r r1 r2 r3 r4 r5 r6 r7 r8 r9 => by
        rw [setReg_reg_ne _ _ r2, setReg_reg_ne _ _ r1, setReg_reg_ne _ _ r3, setReg_reg_ne _ _ r4]
        change t7.reg r = _; rw [setReg_reg_ne _ _ r9]
        change t5.reg r = _; rw [setReg_reg_ne _ _ r8]
        change t2.reg r = _; rw [setReg_reg_ne _ _ r7, setReg_reg_ne _ _ r6, setReg_reg_ne _ _ r5]
        exact tfr r r1 r2 r3 r4 r5 r6 r7 r8 r9,
      by simpa [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1] using tarr⟩, hall.2.trans (by omega)⟩
    · rw [← hc'div]
      change (((t.out ++ (bitsN 3 4 ++ (bitsN v b' ++ bitsN v z1))) ++
          (bitsN 3 4 ++ (bitsN v a' ++ bitsN v selV))) ++
          (bitsN 3 3 ++ (bitsN v uV ++ bitsN v (k' + 1)))) ++
          (bitsN 3 4 ++ (bitsN v (k' + 2) ++ bitsN v selV)) ++ _ = _
      rw [← gateBits_xor, ← gateBits_xor, ← gateBits_and, ← gateBits_xor,
          List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
      simpa [ltGtLoop, selV, uV, c', List.flatMap_cons] using hout
  have hI0 : I n s3 := by
    refine ⟨base, k, k + 1, le_rfl,
      by rw [setReg_reg_ne _ _ nBK, setReg_reg_ne _ _ nBA]; exact sB,
      by rw [setReg_reg_ne _ _ nKA.symm, setReg_reg_self],
      by rw [setReg_reg_ne _ _ nCK, setReg_reg_ne _ _ nCA, Nat.sub_self, pow_zero, Nat.div_one]; exact sC,
      by rw [setReg_reg_self], by omega, by omega, by omega, ?_,
      fun r _ _ r3 r4 _ _ _ _ _ => by rw [setReg_reg_ne _ _ r3, setReg_reg_ne _ _ r4], rfl⟩
    rw [Nat.sub_self, pow_zero, Nat.div_one]
    change (s.out ++ (bitsN 3 0 ++ (bitsN v 0 ++ bitsN v 0))) ++ _ = _
    rw [← gateBits_const0, List.append_assoc]; rfl
  have hs3N : s3.reg rN = n := by rw [setReg_reg_ne _ _ nNK, setReg_reg_ne _ _ nNA]; exact sN
  obtain ⟨⟨b', a', k', _, _, _, hfC, hfK, _, hkEq, _, hout, hfr, harr⟩, hC⟩ :=
    rep_runs I hrN hs3N hnV hstep hI0
  set u0 := (Prog.rep (.reg rN) body).run s3 |>.val
  have hkEq' : k' = k + 1 + 4 * n := by simpa using hkEq
  have hfC' : u0.reg rC = ((c / 2 ^ n : ℕ) : ℤ) := by simpa using hfC
  have hu0V : u0.reg rV = v := by
    rw [hfr rV nVB nVC nVK nVA nVbi nVs nVU nVT1 nVT2, sV]
  have hu0Z0 : u0.reg rZ0 = z0 := by
    rw [hfr rZ0 n0B n0C n0K n0A n0bi n0s n0U n0T1 n0T2, sZ0]
  have hu0Z1 : u0.reg rZ1 = z1 := by
    rw [hfr rZ1 n1B n1C n1K n1A n1bi n1s n1U n1T1 n1T2, sZ1]
  -- Final gate: Gt.xor (k + 4 * n) (if 2 ^ n ≤ c then z1 else z0)
  have hf1 := op_ri' .sub rT1 rK 1 u0 ((k + 4 * n : ℕ) : ℤ)
    (by show u0.reg rK - 1 = _; rw [hfK, hkEq']; push_cast; ring)
    hrT1 hrK (by rw [hfK, hkEq']; exact natAbs_lt (by omega)) (natAbs_lt h1V) (natAbs_lt (by omega))
  set u1 := u0.setReg rT1 ((k + 4 * n : ℕ) : ℤ)
  set topSel : ℕ := if 2 ^ n ≤ c then z1 else z0
  have htopSelV : topSel < 2 ^ V := by dsimp [topSel]; split_ifs <;> assumption
  have hcdiv_iff : c / 2 ^ n ≠ 0 ↔ 2 ^ n ≤ c := by
    constructor
    · intro h; by_contra hlt; exact h (Nat.div_eq_of_lt (by omega))
    · intro h; exact Nat.ne_of_gt (Nat.div_pos h (Nat.two_pow_pos n))
  have hf2 : Runs (.ite (.reg rC) (.ins (.mov (.reg rSel) (.reg rZ1)))
      (.ins (.mov (.reg rSel) (.reg rZ0)))) u1 (u1.setReg rSel (topSel : ℤ)) (2 * iC V Zi) := by
    by_cases hle : 2 ^ n ≤ c
    · have hcpos : u1.reg rC ≠ 0 := by
        rw [setReg_reg_ne _ _ nCT1, hfC']
        exact_mod_cast hcdiv_iff.2 hle
      have hm := mov_rr' rSel rZ1 u1 (topSel : ℤ)
        (by rw [setReg_reg_ne _ _ n1T1, hu0Z1]; simp [topSel, hle]) hrS hrZ1 (natAbs_lt htopSelV)
      exact (ite_pos_runs (V := V) hrC
        (by rw [setReg_reg_ne _ _ nCT1, hfC']; exact natAbs_lt (by have := Nat.div_le_self c (2 ^ n); omega))
        hcpos hm).mono (by omega)
    · have hc0 : u1.reg rC = 0 := by
        rw [setReg_reg_ne _ _ nCT1, hfC']
        have : c / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
        simp [this]
      have hm := mov_rr' rSel rZ0 u1 (topSel : ℤ)
        (by rw [setReg_reg_ne _ _ n0T1, hu0Z0]; simp [topSel, hle]) hrS hrZ0 (natAbs_lt htopSelV)
      exact (ite_neg_runs (V := V) hrC hc0 hm).mono (by omega)
  set u2 := u1.setReg rSel (topSel : ℤ)
  have hf3 := emitGateRR_runs rV 4 rT1 rSel v (k + 4 * n) topSel u2 hV3 hvV hv h4V (by omega) htopSelV
    hrV hrT1 hrS (by rw [setReg_reg_ne _ _ nVs, setReg_reg_ne _ _ nVT1, hu0V])
    (by rw [setReg_reg_ne _ _ nsT1.symm, setReg_reg_self]) (by rw [setReg_reg_self])
  set u3 := { u2 with out := u2.out ++ (bitsN 3 4 ++ (bitsN v (k + 4 * n) ++ bitsN v topSel)) }
  have hf4 := op_ri' .add rK rK 1 u3 ((k + 4 * n + 2 : ℕ) : ℤ)
    (by show u3.reg rK + 1 = _; change u2.reg rK + 1 = _
        rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKT1, hfK, hkEq']; push_cast; ring)
    hrK hrK
    (by change (u2.reg rK).natAbs < _
        rw [setReg_reg_ne _ _ nKs, setReg_reg_ne _ _ nKT1, hfK, hkEq']; exact natAbs_lt (by omega))
    (natAbs_lt h1V) (natAbs_lt (by omega))
  have hrep : Runs (.rep (.reg rN) body) s3 u0 (iC V Zi + n * (iC V Zi + 24 * iC V Zi)) := ⟨rfl, hC⟩
  have hall := r1.seq (r2.seq (r3.seq (hrep.seq (hf1.seq (hf2.seq (hf3.seq hf4))))))
  refine ⟨_, hall.mono ?_, ?_, by simp, fun r r1 r2 r3 r4 r5 r6 r7 r8 r9 => by
    rw [setReg_reg_ne _ _ r3]; change u2.reg r = _
    rw [setReg_reg_ne _ _ r6, setReg_reg_ne _ _ r8, hfr r r1 r2 r3 r4 r5 r6 r7 r8 r9],
    by simpa [u3, u2, u1] using harr⟩
  · have e1 : n * (iC V Zi + 24 * iC V Zi) = 25 * n * iC V Zi := by ring
    have e2 : (25 * n + 16) * iC V Zi = 25 * n * iC V Zi + 16 * iC V Zi := by ring
    omega
  · rw [IBC.serial, Kill.emit_val]
    have hout' : u0.out = s.out ++ (Gt.const 0 :: ltGtLoop z0 z1 base k n c (k + 1)).flatMap (Kill.gateBits v) := by
      simpa [ltGtLoop] using hout
    change u0.out ++ (bitsN 3 4 ++ (bitsN v (k + 4 * n) ++ bitsN v topSel)) = _
    rw [hout', ← gateBits_xor]
    simp only [ltGt, topSel, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
      List.append_nil, List.append_assoc]

end EmitSubs

end MinorCov

end LinearQuerySynthesis
