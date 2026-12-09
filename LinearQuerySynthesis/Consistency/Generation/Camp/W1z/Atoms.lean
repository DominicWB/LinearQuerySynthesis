import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Setup
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.Vals
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.SchedB

set_option autoImplicit false

/-!
From `i, n, p` in registers `0, 9, 10`:

1. `i`, `n`, `p` into registers `5`, `1`, `2` and `n` into register `0` (read by the schedule programs);
2. `schedP`: `d₀ n` into register `4`, `J n` into register `3`;
3. `J - i`, `J - i - 1`, `J - i - 2` into registers `17, 18, 19` (truncated);
4. `pwX x u`: `2^n` into register `x` (`dblS`) and `u` rounds of the schedule (`loopX_spec`, `loopS` for
 any number of rounds): `x = itS n u`, for `x = 6, 7, 8`;
5. `n + p + 30` into register `10`, and the twelve expressions `atE` over the atoms `1, …, 8` into registers
 `20, …, 31` (`codeL`): the eleven atoms `aMr n p i` and `Zae n p`.

Time `O((n + p + 1)^3)`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1z

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### The rounds of the schedule, any number of them -/

theorem loopX_spec (n x c t q B Zi D Bv : ℕ) (hxc : x ≠ c) (hxt : x ≠ t) (hxq : x ≠ q) (hct : c ≠ t)
    (hcq : c ≠ q) (htq : t ≠ q) (hx : x < 2 ^ Zi) (hc : c < 2 ^ Zi) (ht : t < 2 ^ Zi) (hq : q < 2 ^ Zi)
    (hB : B < 2 ^ Zi) (hnD : 2 ^ n < 2 ^ D) (hBD : Bv + 1 < 2 ^ D) (h256 : 256 < 2 ^ D)
    (s : St) (hX : s.reg x = ((2 ^ n : ℕ) : ℤ)) (hC : s.reg c = 0) (hBv : s.reg B = Bv) :
    ((W1jB.loopS x c t q B).run s).val.reg x = (W1jB.itS n Bv : ℤ) ∧
    (∀ r, r ≠ x → r ≠ c → r ≠ t → r ≠ q → ((W1jB.loopS x c t q B).run s).val.reg r = s.reg r) ∧
    ((W1jB.loopS x c t q B).run s).val.arr = s.arr ∧ ((W1jB.loopS x c t q B).run s).val.out = s.out ∧
    ((W1jB.loopS x c t q B).run s).cost ≤ (Zi + D + 2) + Bv * (6 * cB D + 15 * (Zi + D + 1)) := by
  let I : ℕ → St → Prop := fun m u => m ≤ Bv ∧ u.reg x = (W1jB.itS n (Bv - m) : ℤ) ∧
    (∃ C : ℕ, u.reg c = (C : ℤ) ∧ C ≤ Bv - m) ∧
    (∀ r, r ≠ x → r ≠ c → r ≠ t → r ≠ q → u.reg r = s.reg r) ∧ u.arr = s.arr ∧ u.out = s.out
  have hstep : ∀ m u, I (m + 1) u → I m ((W1jB.bodyS x c t q).run u).val ∧
      ((W1jB.bodyS x c t q).run u).cost ≤ 5 * (3 * (Zi + D + 1) + cB D) := by
    intro m u ⟨hm, hux, ⟨C, huc, hC'⟩, hur, hua, huo⟩
    have hXD : W1jB.itS n (Bv - (m + 1)) < 2 ^ D := lt_of_le_of_lt (W1jB.itS_le n _) hnD
    have hCD : C + 1 < 2 ^ D := by omega
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := W1jB.body_spec x c t q Zi D hxc hxt hxq hct hcq htq hx hc ht hq u _ _
      hux huc hXD hCD h256
    refine ⟨⟨by omega, ?_, ⟨_, b2, ?_⟩, fun r h1 h2 h3 h4 => (b3 r h1 h2 h3 h4).trans (hur r h1 h2 h3 h4),
      b4.trans hua, b5.trans huo⟩, b6⟩
    · rw [b1]
      congr 1
      rw [show Bv - m = Bv - (m + 1) + 1 by omega]
      show _ = scheduleNext^[Bv - (m + 1) + 1] (2 ^ n)
      rw [Function.iterate_succ_apply']
    · split_ifs <;> omega
  have hI : I Bv s := ⟨le_rfl, by rw [hX, Nat.sub_self]; rfl, ⟨0, by rw [hC]; rfl, by omega⟩,
    fun _ _ _ _ _ => rfl, rfl, rfl⟩
  have hit := iter_rule (W1jB.bodyS x c t q).run (cN Bv 1) (5 * (3 * (Zi + D + 1) + cB D)) I hstep Bv s hI
  have hcnt : (Arg.val s (.reg B)).toNat = Bv := by show (s.reg B).toNat = Bv; rw [hBv]; simp
  have hval : ((W1jB.loopS x c t q B).run s).val = (iter (W1jB.bodyS x c t q).run (cN Bv 1) Bv s).val := by
    show ((Prog.rep (.reg B) (W1jB.bodyS x c t q)).run s).val = _
    rw [run_rep_val, hcnt]
  have hcost : ((W1jB.loopS x c t q B).run s).cost =
      acc B (s.reg B) + 1 + (iter (W1jB.bodyS x c t q).run (cN Bv 1) Bv s).cost := by
    show ((Prog.rep (.reg B) (W1jB.bodyS x c t q)).run s).cost = _
    rw [run_rep_cost, hcnt]
    rfl
  obtain ⟨⟨_, hfx, _, hfr, hfa, hfo⟩, hfcost⟩ := hit
  rw [Nat.sub_zero] at hfx
  refine ⟨by rw [hval]; exact hfx, fun r h1 h2 h3 h4 => by rw [hval]; exact hfr r h1 h2 h3 h4,
    by rw [hval]; exact hfa, by rw [hval]; exact hfo, ?_⟩
  rw [hcost, hBv]
  have e1 : acc B (Bv : ℤ) ≤ Zi + D + 1 := acc_le hB (by simpa using (show Bv < 2 ^ D by omega))
  have e2 : cN Bv 1 ≤ cB D := cN_le_cB (by omega) (by omega)
  have e3 : Bv * (cN Bv 1 + 5 * (3 * (Zi + D + 1) + cB D)) ≤ Bv * (6 * cB D + 15 * (Zi + D + 1)) :=
    Nat.mul_le_mul le_rfl (by omega)
  generalize Bv * (cN Bv 1 + 5 * (3 * (Zi + D + 1) + cB D)) = Q at hfcost e3
  generalize Bv * (6 * cB D + 15 * (Zi + D + 1)) = R at e3 ⊢
  omega

/-! ### `2^n` and `u` rounds -/

/-- `2^n` into register `x`, then `u` (register `u`) rounds of the schedule (scratch `11, 14, 15`). -/
def pwX (x u : ℕ) : Prog :=
  .seq (.ins (.mov (.reg x) (.imm 1))) (.seq (W1jB.dblS x)
    (.seq (.ins (.mov (.reg 11) (.imm 0))) (W1jB.loopS x 11 14 15 u)))

theorem movI_cost {d Z : ℕ} {k : ℤ} {s : St} (hd : d < 2 ^ Z) (hk : k.natAbs < 2 ^ Z) :
    ((Prog.ins (.mov (.reg d) (.imm k))).run s).cost ≤ AEMz.opc Z := by
  rw [AEMz.run_movI]; dsimp only
  have := AEMz.accZ hd hk
  have := Nat.size_le.2 hk
  unfold AEMz.opc; nlinarith

theorem movR_cost {d r Z : ℕ} {s : St} (hd : d < 2 ^ Z) (hr : r < 2 ^ Z) (hv : (s.reg r).natAbs < 2 ^ Z) :
    ((Prog.ins (.mov (.reg d) (.reg r))).run s).cost ≤ AEMz.opc Z := by
  rw [AEMz.run_movR]; dsimp only
  have := AEMz.accZ hd hv
  have := AEMz.accZ hr hv
  unfold AEMz.opc; nlinarith

theorem pwX_spec (n x u Bv D : ℕ) (hx0 : x ≠ 0) (hx11 : x ≠ 11) (hx14 : x ≠ 14) (hx15 : x ≠ 15) (hxu : x ≠ u)
    (hu11 : u ≠ 11) (hx : x < 256) (hu : u < 256) (hD8 : 9 ≤ D) (hnD : 2 ^ (n + 1) < 2 ^ D)
    (hn : n < 2 ^ D) (hBD : Bv + 1 < 2 ^ D) (s : St) (hn0 : s.reg 0 = n) (hBv : s.reg u = Bv) :
    ((pwX x u).run s).val.reg x = (W1jB.itS n Bv : ℤ) ∧
    (∀ r, r ≠ x → r ≠ 11 → r ≠ 14 → r ≠ 15 → ((pwX x u).run s).val.reg r = s.reg r) ∧
    ((pwX x u).run s).val.arr = s.arr ∧ ((pwX x u).run s).val.out = s.out ∧
    ((pwX x u).run s).cost ≤ 2 * AEMz.opc D + ((8 + D + 2) + n * (cB D + 3 * (8 + D + 1) + cB D)) +
      ((8 + D + 2) + Bv * (6 * cB D + 15 * (8 + D + 1))) := by
  have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
  have hZ8 : 2 ^ 8 ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h256D : 256 < 2 ^ D := lt_of_lt_of_le (by norm_num : (256 : ℕ) < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) hD8)
  have hxZ : x < 2 ^ 8 := by omega
  set s1 := s.setReg x 1 with hs1
  have r1n : s1.reg 0 = n := by rw [hs1, AEMz.setReg_ne _ _ (Ne.symm hx0), hn0]
  have r1x : s1.reg x = 1 := by rw [hs1]; simp
  obtain ⟨d1, d2, d3, d4, d5⟩ := W1jB.dblS_spec n x 8 D hxZ (Nat.two_pow_pos _) hnD hn s1 r1n r1x
  set s2 := ((W1jB.dblS x).run s1).val with hs2
  set s3 := s2.setReg 11 0 with hs3
  have r3x : s3.reg x = ((2 ^ n : ℕ) : ℤ) := by rw [hs3, AEMz.setReg_ne _ _ hx11, d1]
  have r3c : s3.reg 11 = 0 := by rw [hs3]; simp
  have r3u : s3.reg u = Bv := by
    rw [hs3, AEMz.setReg_ne _ _ hu11, d2 u (Ne.symm hxu), hs1, AEMz.setReg_ne _ _ (Ne.symm hxu), hBv]
  have h2n : 2 ^ n < 2 ^ D := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hnD
  obtain ⟨l1, l2, l3, l4, l5⟩ := loopX_spec n x 11 14 15 u 8 D Bv hx11 hx14 hx15 (by decide) (by decide)
    (by decide) hxZ (by norm_num) (by norm_num) (by norm_num) (by omega) h2n hBD h256D s3 r3x r3c r3u
  have hval : ((pwX x u).run s).val = ((W1jB.loopS x 11 14 15 u).run s3).val := rfl
  have hcost : ((pwX x u).run s).cost = ((Prog.ins (.mov (.reg x) (.imm 1))).run s).cost +
      (((W1jB.dblS x).run s1).cost + (((Prog.ins (.mov (.reg 11) (.imm 0))).run s2).cost +
        ((W1jB.loopS x 11 14 15 u).run s3).cost)) := rfl
  rw [hval, hcost]
  refine ⟨l1, fun r h1 h2 h3 h4 => ?_, ?_, ?_, ?_⟩
  · rw [l2 r h1 h2 h3 h4, hs3, AEMz.setReg_ne _ _ h2, d2 r h1, hs1, AEMz.setReg_ne _ _ h1]
  · rw [l3, hs3, AEMz.setReg_arr, d3, hs1, AEMz.setReg_arr]
  · rw [l4, hs3, AEMz.setReg_out, d4, hs1, AEMz.setReg_out]
  · have c1 := movI_cost (d := x) (k := 1) (s := s) (Z := D) (by omega) (by simp; omega)
    have c3 := movI_cost (d := 11) (k := 0) (s := s2) (Z := D) (by omega) (by simp)
    omega

/-! ### The atoms -/

/-- The twelve expressions over `[n, p, J, d₀, i, X₀, X₁, X₂]`: the atoms `aMr` and `Zae`. -/
def atE : List AE :=
  [.atom 0, .atom 1, .atom 2, .lit 0, .atom 3, .atom 4, .atom 5, .div (.atom 6) (.lit 128), .atom 6,
    .div (.atom 7) (.lit 128), .lit 0,
    .add (.mul (.add (.add (.atom 0) (.atom 1)) (.lit 1)) (.lit 800000)) (.lit 2)]

/-- **The atom program.** -/
def atomP : Prog :=
  .seq (.ins (.mov (.reg 5) (.reg 0))) (.seq (.ins (.mov (.reg 0) (.reg 9)))
  (.seq (.ins (.mov (.reg 1) (.reg 9))) (.seq (.ins (.mov (.reg 2) (.reg 10)))
  (.seq (W1jB.schedP 4 3 14 15 16)
  (.seq (.ins (.op .monus (.reg 17) (.reg 3) (.reg 5)))
  (.seq (.ins (.op .monus (.reg 18) (.reg 17) (.imm 1)))
  (.seq (.ins (.op .monus (.reg 19) (.reg 18) (.imm 1)))
  (.seq (pwX 6 17) (.seq (pwX 7 18) (.seq (pwX 8 19)
  (.seq (.ins (.op .add (.reg 10) (.reg 9) (.reg 10)))
  (.seq (.ins (.op .add (.reg 10) (.reg 10) (.imm 30)))
  (codeL 1 8 10 atE 20)))))))))))))

theorem monus_nat (a b : ℕ) : Op.app .monus (a : ℤ) (b : ℤ) = ((a - b : ℕ) : ℤ) := by
  show max ((a : ℤ) - b) 0 = _
  rcases Nat.le_total b a with h | h
  · rw [Nat.cast_sub h]; exact max_eq_left (by omega)
  · rw [Nat.sub_eq_zero_of_le h]; simp; omega

theorem aMr_eq {n p i : ℕ} (hi : i < Prm.J n) : PrmC.aMr n p i = [n, p, Prm.J n, 0, Prm.d₀ n, i,
    W1jB.itS n (Prm.J n - i), W1jB.itS n (Prm.J n - i - 1) / 128, W1jB.itS n (Prm.J n - i - 1),
    W1jB.itS n (Prm.J n - i - 1 - 1) / 128, 0] := by
  have e1 := Prm.dimR_eq n i hi.le
  have e2 := Prm.dimR_eq n (i + 1) hi
  simp only [PrmC.aMr]
  rw [show Prm.dimL n i = dimR (Prm.d₀ n) (Prm.s n) i from rfl,
    show Prm.dimL n (i + 1) = dimR (Prm.d₀ n) (Prm.s n) (i + 1) from rfl, e1, e2]
  simp only [Prm.s, Prm.dim, Nat.sub_sub]

theorem two_pow_big2 (n p : ℕ) : (n + p + 1) * 2 ^ 30 ≤ 2 ^ (n + p + 30) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)

/-- The time of the atom program, from its pieces. -/
theorem atom_cost {n p cS cD cL cC D : ℕ} (hD : D = n + p + 30)
    (hS : cS ≤ (181 * n + 5) * (7 * cB (n + 10) + 16 * (8 + n + 11)))
    (hpw : cD ≤ 2 * AEMz.opc D + ((8 + D + 2) + n * (cB D + 3 * (8 + D + 1) + cB D)) +
      ((8 + D + 2) + 180 * n * (6 * cB D + 15 * (8 + D + 1))))
    (hC : cC ≤ (4 * 40 + 12) * AEMz.opM D) (hL : cL ≤ 9 * AEMz.opc D) :
    cS + 3 * cD + cL + cC ≤ 500000000 * (n + p + 1) ^ 3 := by
  subst hD
  set Y := n + p + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  have hY2 : Y ≤ Y ^ 2 := Nat.le_self_pow (by norm_num) _
  have hY3 : Y ^ 2 ≤ Y ^ 3 := Nat.pow_le_pow_right hY1 (by norm_num)
  have e3 : Y ^ 3 = Y * Y ^ 2 := by ring
  have hopc : AEMz.opc (n + p + 30) ≤ 19602 * Y ^ 2 := by
    have h := AEMz.opc_le (n + p + 30)
    have : (n + p + 30 + 3) ^ 2 ≤ (33 * Y) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hcB : cB (n + p + 30) ≤ 14884 * Y ^ 2 := by
    unfold cB
    have : (2 * (n + p + 30) + 1) ^ 2 ≤ (61 * Y) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hcB10 : cB (n + 10) ≤ 1764 * Y ^ 2 := by
    unfold cB
    have : (2 * (n + 10) + 1) ^ 2 ≤ (21 * Y) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hopM : AEMz.opM (n + p + 30) ≤ 2299968 * Y ^ 3 := by
    unfold AEMz.opM
    have : (n + p + 30 + 3) ^ 3 ≤ (33 * Y) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    nlinarith
  have hS' : cS ≤ 2400000 * Y ^ 3 := by
    have h1 : 181 * n + 5 ≤ 186 * Y := by omega
    have h2 : 7 * cB (n + 10) + 16 * (8 + n + 11) ≤ 12652 * Y ^ 2 := by nlinarith
    calc cS ≤ (181 * n + 5) * (7 * cB (n + 10) + 16 * (8 + n + 11)) := hS
      _ ≤ (186 * Y) * (12652 * Y ^ 2) := Nat.mul_le_mul h1 h2
      _ = 2353272 * (Y * Y ^ 2) := by ring
      _ ≤ 2400000 * Y ^ 3 := by rw [← e3]; omega
  have hD' : cD ≤ 17000000 * Y ^ 3 := by
    have h1 : n * (cB (n + p + 30) + 3 * (8 + (n + p + 30) + 1) + cB (n + p + 30)) ≤ Y * (30000 * Y ^ 2) := by
      apply Nat.mul_le_mul (by omega); nlinarith
    have h2 : 180 * n * (6 * cB (n + p + 30) + 15 * (8 + (n + p + 30) + 1)) ≤ (180 * Y) * (90000 * Y ^ 2) := by
      apply Nat.mul_le_mul (by omega); nlinarith
    have h3 : Y * (30000 * Y ^ 2) = 30000 * Y ^ 3 := by ring
    have h4 : (180 * Y) * (90000 * Y ^ 2) = 16200000 * Y ^ 3 := by ring
    have h5 : 2 * AEMz.opc (n + p + 30) + (8 + (n + p + 30) + 2) + (8 + (n + p + 30) + 2) ≤ 50000 * Y ^ 3 := by
      nlinarith
    omega
  have hC' : cC ≤ 172 * (2299968 * Y ^ 3) := hC.trans (Nat.mul_le_mul_left _ hopM)
  have hL' : cL ≤ 9 * (19602 * Y ^ 3) := hL.trans (Nat.mul_le_mul_left _ (hopc.trans (Nat.mul_le_mul_left _ hY3)))
  omega

/-- The sum of the times of the atom program. -/
theorem atom_fin {c1 c2 c3 c4 cS c6 c7 c8 cP1 cP2 cP3 c12 c13 cC o M T cDv : ℕ}
    (q1 : c1 ≤ o) (q2 : c2 ≤ o) (q3 : c3 ≤ o) (q4 : c4 ≤ o) (q6 : c6 ≤ o) (q7 : c7 ≤ o) (q8 : c8 ≤ o)
    (q12 : c12 ≤ o) (q13 : c13 ≤ o) (h1 : cP1 ≤ cDv) (h2 : cP2 ≤ cDv) (h3 : cP3 ≤ cDv) (hC : cC ≤ M)
    (hall : cS + 3 * cDv + 9 * o + M ≤ T) :
    c1 + (c2 + (c3 + (c4 + (cS + (c6 + (c7 + (c8 + (cP1 + (cP2 + (cP3 + (c12 + (c13 + cC)))))))))))) ≤ T := by
  omega

/-- **The atoms of a level.** -/
theorem atomSpec : AtomSpec := by
  refine ⟨atomP, 500000000, ?_⟩
  intro n p i hi s ⟨h0, h9, h10⟩
  set D := n + p + 30 with hD
  have hDb : (n + p + 1) * 2 ^ 30 ≤ 2 ^ D := two_pow_big2 n p
  have hJn : Prm.J n ≤ 180 * n := Prm.J_le n
  have hn2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2n : 2 ^ (n + 1) < 2 ^ D := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hnD : n < 2 ^ D := by omega
  have hpD : p < 2 ^ D := by omega
  have hD30 : n + p + 30 < 2 ^ D := by omega
  have hnpD : n + p < 2 ^ D := by omega
  have hJD : Prm.J n + 1 < 2 ^ D := by omega
  have h8D : 256 ≤ 2 ^ D := by omega
  -- the copies
  set s1 := s.setReg 5 (s.reg 0) with hs1
  set s2 := s1.setReg 0 (s1.reg 9) with hs2
  set s3 := s2.setReg 1 (s2.reg 9) with hs3
  set s4 := s3.setReg 2 (s3.reg 10) with hs4
  have r4 : s4.reg 0 = n ∧ s4.reg 1 = n ∧ s4.reg 2 = p ∧ s4.reg 5 = i ∧ s4.reg 9 = n ∧ s4.reg 10 = p := by
    simp only [hs4, hs3, hs2, hs1, St.setReg, Function.update_apply]; simp [h0, h9, h10]
  obtain ⟨r40, r41, r42, r45, r49, r410⟩ := r4
  -- the schedule
  obtain ⟨S1, S2, S3, S4, S5, S6, S7⟩ := W1jB.schedP_spec n 4 3 14 15 16 8 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s4 r40
  set s5 := ((W1jB.schedP 4 3 14 15 16).run s4).val with hs5
  have r5 : ∀ r, r ≠ 3 → r ≠ 4 → r ≠ 14 → r ≠ 15 → r ≠ 16 → s5.reg r = s4.reg r := fun r a b c d e =>
    S4 r b a c d e
  -- the three round counts
  set s6 := s5.setReg 17 (Op.app .monus (s5.reg 3) (s5.reg 5)) with hs6
  set s7 := s6.setReg 18 (Op.app .monus (s6.reg 17) 1) with hs7
  set s8 := s7.setReg 19 (Op.app .monus (s7.reg 18) 1) with hs8
  have r53 : s5.reg 3 = (Prm.J n : ℤ) := S1
  have r55 : s5.reg 5 = i := by rw [r5 5 (by decide) (by decide) (by decide) (by decide) (by decide), r45]
  have r617 : s6.reg 17 = ((Prm.J n - i : ℕ) : ℤ) := by rw [hs6]; simp only [AEMz.setReg_same, r53, r55, monus_nat]
  have r718 : s7.reg 18 = ((Prm.J n - i - 1 : ℕ) : ℤ) := by
    rw [hs7]; simp only [AEMz.setReg_same]; rw [r617, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, monus_nat]
  have r819 : s8.reg 19 = ((Prm.J n - i - 1 - 1 : ℕ) : ℤ) := by
    rw [hs8]; simp only [AEMz.setReg_same]; rw [r718, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, monus_nat]
  have r8 : ∀ r, r ≠ 17 → r ≠ 18 → r ≠ 19 → s8.reg r = s5.reg r := fun r a b c => by
    rw [hs8, AEMz.setReg_ne _ _ c, hs7, AEMz.setReg_ne _ _ b, hs6, AEMz.setReg_ne _ _ a]
  have r80 : s8.reg 0 = n := by
    rw [r8 0 (by decide) (by decide) (by decide), r5 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      r40]
  have r817 : s8.reg 17 = ((Prm.J n - i : ℕ) : ℤ) := by
    rw [hs8, AEMz.setReg_ne _ _ (by decide), hs7, AEMz.setReg_ne _ _ (by decide), r617]
  have r818 : s8.reg 18 = ((Prm.J n - i - 1 : ℕ) : ℤ) := by
    rw [hs8, AEMz.setReg_ne _ _ (by decide), r718]
  -- the three iterates
  obtain ⟨P1, P2, P3, P4, P5⟩ := pwX_spec n 6 17 (Prm.J n - i) D (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) h2n hnD (by omega) s8 r80 r817
  set s9 := ((pwX 6 17).run s8).val with hs9
  have r9 : ∀ r, r ≠ 6 → r ≠ 11 → r ≠ 14 → r ≠ 15 → s9.reg r = s8.reg r := P2
  obtain ⟨Q1, Q2, Q3, Q4, Q5⟩ := pwX_spec n 7 18 (Prm.J n - i - 1) D (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) h2n hnD (by omega) s9
    (by rw [r9 0 (by decide) (by decide) (by decide) (by decide), r80])
    (by rw [r9 18 (by decide) (by decide) (by decide) (by decide), r818])
  set s10 := ((pwX 7 18).run s9).val with hs10
  have r10 : ∀ r, r ≠ 7 → r ≠ 11 → r ≠ 14 → r ≠ 15 → s10.reg r = s9.reg r := Q2
  obtain ⟨U1, U2, U3, U4, U5⟩ := pwX_spec n 8 19 (Prm.J n - i - 1 - 1) D (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) h2n hnD (by omega) s10
    (by rw [r10 0 (by decide) (by decide) (by decide) (by decide), r9 0 (by decide) (by decide) (by decide)
      (by decide), r80])
    (by rw [r10 19 (by decide) (by decide) (by decide) (by decide), r9 19 (by decide) (by decide) (by decide)
      (by decide), r819])
  set s11 := ((pwX 8 19).run s10).val with hs11
  have r11 : ∀ r, r ≠ 8 → r ≠ 11 → r ≠ 14 → r ≠ 15 → s11.reg r = s10.reg r := U2
  -- the registers before the width
  have k11 : ∀ r, r ≠ 3 → r ≠ 4 → r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 11 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 →
      r ≠ 18 → r ≠ 19 → s11.reg r = s4.reg r := by
    intro r a b c d e f g h k l m o
    rw [r11 r e f g h, r10 r d f g h, r9 r c f g h, r8 r l m o, r5 r a b g h k]
  have v1 : s11.reg 1 = n := by rw [k11 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r41]
  have v2 : s11.reg 2 = p := by rw [k11 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r42]
  have v5 : s11.reg 5 = i := by rw [k11 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r45]
  have v9 : s11.reg 9 = n := by rw [k11 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r49]
  have v10 : s11.reg 10 = p := by rw [k11 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r410]
  have v3 : s11.reg 3 = (Prm.J n : ℤ) := by
    rw [r11 3 (by decide) (by decide) (by decide) (by decide), r10 3 (by decide) (by decide) (by decide)
      (by decide), r9 3 (by decide) (by decide) (by decide) (by decide), r8 3 (by decide) (by decide) (by decide),
      r53]
  have v4 : s11.reg 4 = (Prm.d₀ n : ℤ) := by
    rw [r11 4 (by decide) (by decide) (by decide) (by decide), r10 4 (by decide) (by decide) (by decide)
      (by decide), r9 4 (by decide) (by decide) (by decide) (by decide), r8 4 (by decide) (by decide) (by decide),
      S2]
  have v6 : s11.reg 6 = (W1jB.itS n (Prm.J n - i) : ℤ) := by
    rw [r11 6 (by decide) (by decide) (by decide) (by decide), r10 6 (by decide) (by decide) (by decide)
      (by decide), P1]
  have v7 : s11.reg 7 = (W1jB.itS n (Prm.J n - i - 1) : ℤ) := by
    rw [r11 7 (by decide) (by decide) (by decide) (by decide), Q1]
  have v8 : s11.reg 8 = (W1jB.itS n (Prm.J n - i - 1 - 1) : ℤ) := U1
  -- the width
  set s12 := s11.setReg 10 (Op.app .add (s11.reg 9) (s11.reg 10)) with hs12
  set s13 := s12.setReg 10 (Op.app .add (s12.reg 10) 30) with hs13
  have v13 : s13.reg 10 = ((n + p + 30 : ℕ) : ℤ) := by
    rw [hs13]; simp only [AEMz.setReg_same]; rw [hs12]; simp only [AEMz.setReg_same]
    rw [v9, v10]; show (n : ℤ) + p + 30 = _; push_cast; ring
  have k13 : ∀ r, r ≠ 10 → s13.reg r = s11.reg r := fun r h => by
    rw [hs13, AEMz.setReg_ne _ _ h, hs12, AEMz.setReg_ne _ _ h]
  -- the expressions
  set as : List ℕ := [n, p, Prm.J n, Prm.d₀ n, i, W1jB.itS n (Prm.J n - i), W1jB.itS n (Prm.J n - i - 1),
    W1jB.itS n (Prm.J n - i - 1 - 1)] with has
  have hG : AEMz.Good as 1 10 D s13 := by
    refine ⟨fun k hk => ?_, by rw [v13]⟩
    simp only [has, List.length_cons, List.length_nil] at hk
    rw [k13 _ (by omega)]
    interval_cases k
    · rw [v1]; rfl
    · rw [v2]; rfl
    · rw [v3]; rfl
    · rw [v4]; rfl
    · rw [v5]; rfl
    · rw [v6]; rfl
    · rw [v7]; rfl
    · rw [v8]; rfl
  have hd0 : Prm.d₀ n < 256 := PrmC.d0_lt n
  have hX : ∀ u, W1jB.itS n u < 2 ^ D := fun u =>
    lt_of_le_of_lt (W1jB.itS_le n u) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hX0 := hX (Prm.J n - i)
  have hX1 := hX (Prm.J n - i - 1)
  have hX2 := hX (Prm.J n - i - 1 - 1)
  have hLt : ∀ e ∈ atE, e.Lt as D := by
    intro e he
    simp only [atE, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [AE.Lt, AE.eval, has, List.getD_cons_zero, List.getD_cons_succ] <;> omega
  have hlen : as.length = 8 := rfl
  have hc := codeL_spec as 1 10 D (by omega) atE 20 s13 (by rw [hlen]; omega) (by omega)
    (by have : atE.length = 12 := rfl; rw [this]; have : AE.opsL atE ≤ 40 := by decide
        omega) hG hLt
  rw [hlen] at hc
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  -- the run
  have e1 : ((Prog.ins (.mov (.reg 5) (.reg 0))).run s).val = s1 := rfl
  have e2 : ((Prog.ins (.mov (.reg 0) (.reg 9))).run s1).val = s2 := rfl
  have e3 : ((Prog.ins (.mov (.reg 1) (.reg 9))).run s2).val = s3 := rfl
  have e4 : ((Prog.ins (.mov (.reg 2) (.reg 10))).run s3).val = s4 := rfl
  have e5 : ((W1jB.schedP 4 3 14 15 16).run s4).val = s5 := rfl
  have e6 : ((Prog.ins (.op .monus (.reg 17) (.reg 3) (.reg 5))).run s5).val = s6 := rfl
  have e7 : ((Prog.ins (.op .monus (.reg 18) (.reg 17) (.imm 1))).run s6).val = s7 := rfl
  have e8 : ((Prog.ins (.op .monus (.reg 19) (.reg 18) (.imm 1))).run s7).val = s8 := rfl
  have e9 : ((pwX 6 17).run s8).val = s9 := rfl
  have e10 : ((pwX 7 18).run s9).val = s10 := rfl
  have e11 : ((pwX 8 19).run s10).val = s11 := rfl
  have e12 : ((Prog.ins (.op .add (.reg 10) (.reg 9) (.reg 10))).run s11).val = s12 := rfl
  have e13 : ((Prog.ins (.op .add (.reg 10) (.reg 10) (.imm 30))).run s12).val = s13 := rfl
  have hval : (atomP.run s).val = ((codeL 1 8 10 atE 20).run s13).val := by
    simp only [atomP, run_seq_val, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  have hcost : (atomP.run s).cost = ((Prog.ins (.mov (.reg 5) (.reg 0))).run s).cost +
      (((Prog.ins (.mov (.reg 0) (.reg 9))).run s1).cost + (((Prog.ins (.mov (.reg 1) (.reg 9))).run s2).cost +
      (((Prog.ins (.mov (.reg 2) (.reg 10))).run s3).cost + (((W1jB.schedP 4 3 14 15 16).run s4).cost +
      (((Prog.ins (.op .monus (.reg 17) (.reg 3) (.reg 5))).run s5).cost +
      (((Prog.ins (.op .monus (.reg 18) (.reg 17) (.imm 1))).run s6).cost +
      (((Prog.ins (.op .monus (.reg 19) (.reg 18) (.imm 1))).run s7).cost +
      (((pwX 6 17).run s8).cost + (((pwX 7 18).run s9).cost + (((pwX 8 19).run s10).cost +
      (((Prog.ins (.op .add (.reg 10) (.reg 9) (.reg 10))).run s11).cost +
      (((Prog.ins (.op .add (.reg 10) (.reg 10) (.imm 30))).run s12).cost +
      ((codeL 1 8 10 atE 20).run s13).cost)))))))))))) := by
    simp only [atomP, run_seq_cost, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  have hA := aMr_eq (p := p) hi
  refine ⟨⟨fun k hk => ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hval, c1 k (by have : atE.length = 12 := rfl; omega), hA]
    interval_cases k <;> simp [atE, AE.eval, has]
  · rw [hval, c1 11 (by decide)]
    simp [atE, AE.eval, has, Zae, Prm.Tb]; ring
  · rw [hval, c3, hs13, AEMz.setReg_arr, hs12, AEMz.setReg_arr, U3, Q3, P3, hs8, AEMz.setReg_arr, hs7,
      AEMz.setReg_arr, hs6, AEMz.setReg_arr, S5, hs4, AEMz.setReg_arr, hs3, AEMz.setReg_arr, hs2, AEMz.setReg_arr,
      hs1, AEMz.setReg_arr]
  · rw [hval, c4, hs13, AEMz.setReg_out, hs12, AEMz.setReg_out, U4, Q4, P4, hs8, AEMz.setReg_out, hs7,
      AEMz.setReg_out, hs6, AEMz.setReg_out, S6, hs4, AEMz.setReg_out, hs3, AEMz.setReg_out, hs2, AEMz.setReg_out,
      hs1, AEMz.setReg_out]
  · rw [hcost]
    have hs0 : s.reg 0 = i := h0
    have hs19 : s1.reg 9 = n := by rw [hs1, AEMz.setReg_ne _ _ (by decide), h9]
    have hs29 : s2.reg 9 = n := by rw [hs2, AEMz.setReg_ne _ _ (by decide), hs19]
    have hs310 : s3.reg 10 = p := by
      rw [hs3, AEMz.setReg_ne _ _ (by decide), hs2, AEMz.setReg_ne _ _ (by decide), hs1,
        AEMz.setReg_ne _ _ (by decide), h10]
    have hiD : i < 2 ^ D := by omega
    have hr : ∀ r : ℕ, r < 256 → r < 2 ^ D := fun r hr => by omega
    have q1 := movR_cost (d := 5) (r := 0) (s := s) (hr _ (by decide)) (hr _ (by decide))
      (by rw [hs0]; exact AEMz.natAbs_lt hiD)
    have q2 := movR_cost (d := 0) (r := 9) (s := s1) (hr _ (by decide)) (hr _ (by decide))
      (by rw [hs19]; exact AEMz.natAbs_lt hnD)
    have q3 := movR_cost (d := 1) (r := 9) (s := s2) (hr _ (by decide)) (hr _ (by decide))
      (by rw [hs29]; exact AEMz.natAbs_lt hnD)
    have q4 := movR_cost (d := 2) (r := 10) (s := s3) (hr _ (by decide)) (hr _ (by decide))
      (by rw [hs310]; exact AEMz.natAbs_lt hpD)
    have q6 := AEMz.opRR_cost (o := .monus) (d := 17) (x := 3) (y := 5) (s := s5) (hr _ (by decide))
      (hr _ (by decide)) (hr _ (by decide)) (by rw [r53]; exact AEMz.natAbs_lt (show Prm.J n < 2 ^ D by omega))
      (by rw [r55]; exact AEMz.natAbs_lt hiD)
      (by rw [r53, r55, monus_nat]; exact AEMz.natAbs_lt (show Prm.J n - i < 2 ^ D by omega))
    have q7 := AEMz.opRI_cost (o := .monus) (d := 18) (x := 17) (k := 1) (s := s6) (hr _ (by decide))
      (hr _ (by decide)) (by rw [r617]; exact AEMz.natAbs_lt (show Prm.J n - i < 2 ^ D by omega)) (by rw [Int.natAbs_one]; omega)
      (by rw [r617, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, monus_nat]; exact AEMz.natAbs_lt (show Prm.J n - i - 1 < 2 ^ D by omega))
    have q8 := AEMz.opRI_cost (o := .monus) (d := 19) (x := 18) (k := 1) (s := s7) (hr _ (by decide))
      (hr _ (by decide)) (by rw [r718]; exact AEMz.natAbs_lt (show Prm.J n - i - 1 < 2 ^ D by omega)) (by rw [Int.natAbs_one]; omega)
      (by rw [r718, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, monus_nat]
          exact AEMz.natAbs_lt (show Prm.J n - i - 1 - 1 < 2 ^ D by omega))
    have q12 := AEMz.opRR_cost (o := .add) (d := 10) (x := 9) (y := 10) (s := s11) (hr _ (by decide))
      (hr _ (by decide)) (hr _ (by decide)) (by rw [v9]; exact AEMz.natAbs_lt hnD) (by rw [v10]; exact AEMz.natAbs_lt hpD)
      (by rw [v9, v10]; show ((n : ℤ) + p).natAbs < 2 ^ D
          rw [show (n : ℤ) + p = ((n + p : ℕ) : ℤ) by push_cast; ring]
          exact AEMz.natAbs_lt (show n + p < 2 ^ D by omega))
    have hs1210 : s12.reg 10 = ((n + p : ℕ) : ℤ) := by
      rw [hs12]; simp only [AEMz.setReg_same]; rw [v9, v10]; show (n : ℤ) + p = _; push_cast; ring
    have f1 : (s12.reg 10).natAbs < 2 ^ D := by
      rw [hs1210]; exact AEMz.natAbs_lt hnpD
    have f2 : (30 : ℤ).natAbs < 2 ^ D := by
      have e : (30 : ℤ).natAbs = 30 := rfl
      rw [e]; omega
    have f3 : (Op.app .add (s12.reg 10) 30).natAbs < 2 ^ D := by
      have e : Op.app .add (s12.reg 10) 30 = ((n + p + 30 : ℕ) : ℤ) := by
        rw [hs1210]; show ((n + p : ℕ) : ℤ) + 30 = _; push_cast; ring
      rw [e]; exact AEMz.natAbs_lt hD30
    have q13 := AEMz.opRI_cost (o := .add) (d := 10) (x := 10) (k := 30) (s := s12) (hr _ (by decide))
      (hr _ (by decide)) f1 f2 f3
    have hops : AE.opsL atE = 6 := rfl
    have c5' : ((codeL 1 8 10 atE 20).run s13).cost ≤ (4 * 40 + 12) * AEMz.opM D := by
      refine c5.trans (Nat.mul_le_mul_right _ ?_)
      have : atE.length = 12 := rfl
      omega
    have hpw : ∀ Bv, Bv ≤ 180 * n → 2 * AEMz.opc D + ((8 + D + 2) + n * (cB D + 3 * (8 + D + 1) + cB D)) +
        ((8 + D + 2) + Bv * (6 * cB D + 15 * (8 + D + 1))) ≤ 2 * AEMz.opc D +
        ((8 + D + 2) + n * (cB D + 3 * (8 + D + 1) + cB D)) +
        ((8 + D + 2) + 180 * n * (6 * cB D + 15 * (8 + D + 1))) := fun Bv hBv => by
      have := Nat.mul_le_mul_right (6 * cB D + 15 * (8 + D + 1)) hBv
      omega
    have p5 := hpw (Prm.J n - i) ((Nat.sub_le _ _).trans hJn)
    have q5 := hpw (Prm.J n - i - 1) ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hJn))
    have u5 := hpw (Prm.J n - i - 1 - 1) ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hJn)))
    have hall := atom_cost (cS := ((W1jB.schedP 4 3 14 15 16).run s4).cost)
      (cD := 2 * AEMz.opc D + ((8 + D + 2) + n * (cB D + 3 * (8 + D + 1) + cB D)) +
        ((8 + D + 2) + 180 * n * (6 * cB D + 15 * (8 + D + 1))))
      (cL := 9 * AEMz.opc D) (cC := (4 * 40 + 12) * AEMz.opM D) hD S7 le_rfl le_rfl le_rfl
    have hcube := _root_.LinearQuerySynthesis.IBC.W1gd.Q3_le_BdG n p
    have hfin : 500000000 * (n + p + 1) ^ 3 ≤ 500000000 * W1jB.BdG n p := Nat.mul_le_mul_left _ hcube
    exact le_trans (atom_fin q1 q2 q3 q4 q6 q7 q8 q12 q13 (P5.trans p5) (Q5.trans q5) (U5.trans u5) c5' hall) hfin

end W1z

end IBC

end LinearQuerySynthesis

