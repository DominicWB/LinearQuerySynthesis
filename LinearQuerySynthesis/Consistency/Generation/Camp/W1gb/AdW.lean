import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.AdWB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.NumW

set_option autoImplicit false

/-!
* **`adw_run`**: one run of `adwP g b` from the input layout writes `envAdW n p (rCh n p) (mwW n p Uin)` into
 the arrays `g, g + 1, …` (`EnvAt`), keeps the registers below `b`, the arrays below `a` outside the block and
 the tape, within `10¹² · BdA n p · cB Zi`;
* **`genAdW_A`** (stronger form): `EnvGenZAB BdA` with `BdA n p = N² b² + b³ v²`;
* **`genAdW`**: the target `GenAdW` (`EnvGenZAB BdG`), from `genAdW_A` and `BdA ≤ BdG`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gb

open Exec Gen W1jB Refined Refined.GenS Refined.Bin

theorem adwP_eq (g b : ℕ) :
    adwP g b = Prog.seqs [numsP b, euLoop g b, roLoop g b, pwLoop g b, matLoop g b, numW g b] := rfl

/-- **One run of the generator of `envAdW`.** -/
theorem adw_run (g T b a Zi : ℕ) (hT : 2 ≤ T) (hg : 4 ≤ g) (hb8 : 8 ≤ b) (ha : g + 2 + 2 * T ≤ a)
    (hZ : b + a < 2 ^ Zi) (n p : ℕ) (Uin : UM n p) (hA : AddrP.AdmW n p Uin) (s : St) (h0 : s.reg 0 = n)
    (h1 : s.reg 1 = p) (hc : ∀ i, s.arr 0 i = (matCells Uin).getD i 0)
    (hz : ∀ A, g ≤ A → A < g + 2 + 2 * T → ∀ i, s.arr A i = 0) :
    EnvAt ((adwP g b).run s).val g T (FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) ∧
    (∀ j < b, ((adwP g b).run s).val.reg j = s.reg j) ∧
    (∀ A < a, (A < g ∨ g + 2 + 2 * T ≤ A) → ((adwP g b).run s).val.arr A = s.arr A) ∧
    ((adwP g b).run s).val.out = s.out ∧
    ((adwP g b).run s).cost ≤ 1000000000000 * BdA n p * cB Zi := by
  -- the widths
  have hZ6 : 2 ^ (Zi + 6) = 2 ^ Zi * 64 := by rw [pow_add]; norm_num
  have hbZ : b + 64 ≤ 2 ^ (Zi + 6) := by omega
  have hgZ : g < 2 ^ (Zi + 6) := by omega
  obtain ⟨bL1, bq, bNN, b8, bLD, bDND, bSD, bmD, bnCh, bnZ, bJnZ, bpH, bJ, bgW, bes, bm⟩ := adw_bounds n p
  have hZw1 : 2 ^ (Zi + 6) ≤ 2 ^ (Zi + 6 + dN n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZw2 : 2 ^ dN n p ≤ 2 ^ (Zi + 6 + dN n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- step 1: the numbers
  obtain ⟨N, fr1, ar1, ou1, c1⟩ := numsP_spec b (Zi + 6) n p hb8 hbZ s h0 h1
  obtain ⟨s1, hs1⟩ : ∃ x : St, x = ((numsP b).run s).val := ⟨_, rfl⟩
  rw [← hs1] at N fr1 ar1 ou1
  -- step 2: the widths
  obtain ⟨fr2, arr2, c2⟩ := euLoop_spec g b (Zi + 6) (Zi + 6 + dN n p) (3 * vA2 n p + 30) (Prm.L n p) (dN n p)
    hbZ (by omega) (by omega) (by omega) bLD bDND bL1 s1 N.rL N.rW
    (fun i => by rw [ar1]; exact hz _ (by omega) (by omega) i)
  obtain ⟨s2, hs2⟩ : ∃ x : St, x = ((euLoop g b).run s1).val := ⟨_, rfl⟩
  rw [← hs2] at fr2 arr2
  have k2 : ∀ r, (r < b + 22 ∨ r = b + 35 ∨ r = b + 36) → s2.reg r = s1.reg r :=
    fun r hr => fr2.1 r (by unfold scEu; omega)
  -- step 3: the offsets
  obtain ⟨fr3, arr3, r22, c3⟩ := roLoop_spec g b (Zi + 6) (Zi + 6 + dN n p) (3 * vA2 n p + 30) (Prm.L n p)
    (dN n p) (fieldDeg n) (estar (Prm.L n p)) hbZ (by omega) (by omega) (by omega) bLD bDND bL1 bSD bmD s2
    (by rw [k2 _ (by omega), N.rL]) ((k2 _ (by omega)).trans N.rW) (by rw [k2 _ (by omega), N.rm])
    (by rw [k2 _ (by omega), N.res])
    (fun i => by rw [fr2.2.1 _ (by omega), ar1]; exact hz _ (by omega) (by omega) i)
  obtain ⟨s3, hs3⟩ : ∃ x : St, x = ((roLoop g b).run s2).val := ⟨_, rfl⟩
  rw [← hs3] at fr3 arr3 r22
  have k3 : ∀ r, (r < b + 22 ∨ r = b + 35 ∨ r = b + 36) → s3.reg r = s1.reg r :=
    fun r hr => by rw [fr3.1 r (by unfold scRo; omega), k2 r hr]
  -- step 4: the powers
  obtain ⟨fr4, arr4, c4⟩ := pwLoop_spec g b (Zi + 6) (Zi + 6 + dN n p) (Prm.qQ n p) hbZ (by omega) (by omega)
    (by omega) s3 (by rw [k3 _ (by omega), N.rq])
    (fun i => by rw [fr3.2.1 _ (by omega), fr2.2.1 _ (by omega), ar1]; exact hz _ (by omega) (by omega) i)
  obtain ⟨s4, hs4⟩ : ∃ x : St, x = ((pwLoop g b).run s3).val := ⟨_, rfl⟩
  rw [← hs4] at fr4 arr4
  have k4 : ∀ r, (r < b + 22 ∨ r = b + 35 ∨ r = b + 36) → s4.reg r = s1.reg r :=
    fun r hr => by rw [fr4.1 r (by unfold scPw; omega), k3 r hr]
  have a4 : ∀ A, A ≠ g + 2 → A ≠ g + 3 → A ≠ g + 5 → s4.arr A = s.arr A := fun A h2 h3 h5 => by
    rw [fr4.2.1 A h2, fr3.2.1 A h3, fr2.2.1 A h5, ar1]
  -- step 5: the matrix words
  have hm : ∀ c, (s4.arr 0 c).natAbs < 2 ^ (Prm.inExp n p + 2) := fun c => by
    rw [a4 0 (by omega) (by omega) (by omega), hc]; exact matCells_lt n p Uin hA c
  have hNN1 : 1 ≤ 2 ^ n * 2 ^ n := by
    have := Nat.mul_le_mul (Nat.one_le_two_pow (n := n)) (Nat.one_le_two_pow (n := n)); simpa using this
  have h4NN : 4 * (2 ^ n * 2 ^ n) < 2 ^ (2 * n + 3) := by
    rw [show 2 * n + 3 = n + n + 3 by ring, pow_add, pow_add]; omega
  obtain ⟨J5, arr5, c5⟩ := matLoop_spec g b (Zi + 6) (Zi + 6 + dN n p) (2 * n + 3) (Prm.inExp n p + 2)
    (2 ^ n * 2 ^ n) hg hbZ (by omega) (by omega) (by omega) h4NN hNN1 s4
    (by rw [k4 _ (by omega), N.rNN]) (by rw [k4 _ (by omega), N.rM]) (by rw [k4 _ (by omega), N.r2N]) hm
    (fun i => by rw [a4 _ (by omega) (by omega) (by omega)]; exact hz _ (by omega) (by omega) i)
  obtain ⟨s5, hs5⟩ : ∃ x : St, x = ((matLoop g b).run s4).val := ⟨_, rfl⟩
  rw [← hs5] at J5 arr5
  have k5 : ∀ r, (r < b + 22 ∨ r = b + 35 ∨ r = b + 36) → s5.reg r = s1.reg r :=
    fun r hr => by rw [J5.1 r (by omega) (by omega) (by omega) (by omega) (by omega), k4 r hr]
  have k5' : s5.reg (b + 22) = ((estar (Prm.L n p) + fieldDeg n * sEu (Prm.L n p) (Prm.L n p) : ℕ) : ℤ) := by
    rw [J5.1 _ (by omega) (by omega) (by omega) (by omega) (by omega), fr4.1 _ (by unfold scPw; omega), r22]
  have a5 : ∀ A, A ≠ g + 2 → A ≠ g + 3 → A ≠ g + 4 → A ≠ g + 5 → s5.arr A = s.arr A := fun A h2 h3 h4 h5 => by
    rw [J5.2.1 A h4, a4 A h2 h3 h5]
  -- step 6: the eight numbers
  have hsE := sEu_le (Prm.L n p) (Prm.L n p) le_rfl
  have hmsE := Nat.mul_le_mul_left (fieldDeg n) hsE
  obtain ⟨w1, w2, w3, w4, c6⟩ := numW_spec g b (Zi + 6) (dN n p) hbZ hgZ b8 s5 (by
    intro x hx
    simp only [numRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [k5 _ (by omega), N.rnCh]; rw [Int.natAbs_natCast]; exact bnCh
    · rw [k5 _ (by omega), N.rnZ]; rw [Int.natAbs_natCast]; exact bnZ
    · rw [k5 _ (by omega), N.rJnZ]; rw [Int.natAbs_natCast]; exact bJnZ
    · rw [k5 _ (by omega), N.rpH]; rw [Int.natAbs_natCast]; exact bpH
    · rw [k5 _ (by omega), N.rJ]; rw [Int.natAbs_natCast]; exact bJ
    · rw [k5']; simp only [Int.natAbs_natCast]; omega
    · rw [k5 _ (by omega), N.res]; rw [Int.natAbs_natCast]; exact bes
    · rw [k5 _ (by omega), N.rm]; simpa using bm)
  obtain ⟨s6, hs6⟩ : ∃ x : St, x = ((numW g b).run s5).val := ⟨_, rfl⟩
  rw [← hs6] at w1 w2 w3 w4
  have hval : ((adwP g b).run s).val = s6 := by
    rw [adwP_eq, seqs_val, ← hs1, seqs_val, ← hs2, seqs_val, ← hs3, seqs_val, ← hs4, seqs_val, ← hs5, seqs_val,
      ← hs6]
    rfl
  have a6 : ∀ A, A ≠ g → A ≠ g + 2 → A ≠ g + 3 → A ≠ g + 4 → A ≠ g + 5 → s6.arr A = s.arr A :=
    fun A h0' h2 h3 h4 h5 => by rw [w2 A h0', a5 A h2 h3 h4 h5]
  rw [hval]
  refine ⟨⟨fun i => ?_, fun i => ?_, fun t ht i => ?_, fun t ht i => ?_⟩, fun j hj => ?_, fun A hA hA' => ?_,
    ?_, ?_⟩
  · -- the numbers
    rw [w1 i]
    show _ = ((FirstWT.prmAdW n p (RS.rCh n p)).getD i 0 : ℤ)
    split_ifs with hi
    · interval_cases i
      · show s5.reg (b + 21) = ((AddrP.nCh n p : ℕ) : ℤ); rw [k5 _ (by omega), N.rnCh]
      · show s5.reg (b + 19) = ((WireP.nZ n p : ℕ) : ℤ); rw [k5 _ (by omega), N.rnZ]
      · show s5.reg (b + 20) = ((Prm.J n * WireP.nZ n p : ℕ) : ℤ); rw [k5 _ (by omega), N.rJnZ]
      · show s5.reg (b + 17) = ((OW.pH n p (RS.rCh n p) : ℕ) : ℤ); rw [k5 _ (by omega), N.rpH]
      · show s5.reg (b + 1) = ((Prm.J n : ℕ) : ℤ); rw [k5 _ (by omega), N.rJ]
      · show s5.reg (b + 22) = ((OW.gW n p : ℕ) : ℤ); rw [k5', gW_eq, sEu]
      · show s5.reg (b + 11) = ((estar (Prm.L n p) : ℕ) : ℤ); rw [k5 _ (by omega), N.res]
      · show s5.reg (b + 10) = ((fieldDeg n : ℕ) : ℤ); rw [k5 _ (by omega), N.rm]
    · rw [a5 g (by omega) (by omega) (by omega) (by omega), hz g le_rfl (by omega) i,
        List.getD_eq_default _ _ (by simp [FirstWT.prmAdW]; omega)]
      rfl
  · -- the integer numbers: none
    rw [a6 (g + 1) (by omega) (by omega) (by omega) (by omega) (by omega), hz (g + 1) (by omega) (by omega) i]
    rfl
  · -- the tables
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · interval_cases t
      · rw [show g + 2 + 2 * 0 = g + 2 by ring, show g + 3 + 2 * 0 = g + 3 by ring]
        refine ⟨?_, ?_⟩
        · rw [w2 _ (by omega), J5.2.1 _ (by omega), arr4 i]
          show _ = (FirstWT.pw2s (FirstWT.pwW n p)).getD i 0
          rw [pwW_eq]
          split_ifs with hi
          · rw [FirstWT.pw2s_get hi]
          · rw [List.getD_eq_default _ _ (by simp [FirstWT.pw2s]; omega)]
        · rw [w2 _ (by omega), J5.2.1 _ (by omega), fr4.2.1 _ (by omega), arr3 i]
          show _ = ((((List.range (Prm.L n p)).map fun u => OW.regOff n p u 0)).getD i 0 : ℤ)
          split_ifs with hi
          · rw [getD_map_range _ _ hi, regOff_zero]; rfl
          · rw [List.getD_eq_default _ _ (by simp; omega)]; rfl
      · rw [show g + 2 + 2 * 1 = g + 4 by ring, show g + 3 + 2 * 1 = g + 5 by ring]
        refine ⟨?_, ?_⟩
        · rw [w2 _ (by omega), arr5 i]
          show _ = (FirstWT.mwW n p Uin).getD i 0
          split_ifs with hi
          · rw [mwW_getD n p Uin i hi, a4 0 (by omega) (by omega) (by omega), hc]; rfl
          · rw [List.getD_eq_default _ _ (by rw [mwW_len]; omega)]
        · rw [w2 _ (by omega), J5.2.1 _ (by omega), fr4.2.1 _ (by omega), fr3.2.1 _ (by omega), arr2 i]
          show _ = ((((List.range (Prm.L n p)).map fun u => eu (Prm.L n p) (u + 1))).getD i 0 : ℤ)
          split_ifs with hi
          · rw [getD_map_range _ _ hi]
          · rw [List.getD_eq_default _ _ (by simp; omega)]; rfl
    · refine ⟨?_, ?_⟩
      · rw [a6 _ (by omega) (by omega) (by omega) (by omega) (by omega), hz _ (by omega) (by omega) i]
        show (0 : ℤ) = ([FirstWT.pw2s (FirstWT.pwW n p), FirstWT.mwW n p Uin].getD t []).getD i 0
        rw [List.getD_eq_default [FirstWT.pw2s (FirstWT.pwW n p), FirstWT.mwW n p Uin] ([] : List ℤ)
          (by simp; omega)]; rfl
      · rw [a6 _ (by omega) (by omega) (by omega) (by omega) (by omega), hz _ (by omega) (by omega) i]
        show ((0 : ℕ) : ℤ) = (((FirstWT.tabAdW n p).getD t []).getD i 0 : ℤ)
        rw [List.getD_eq_default (FirstWT.tabAdW n p) ([] : List ℕ) (by simp [FirstWT.tabAdW]; omega)]; rfl
  · -- the tables from `T` on
    refine ⟨?_, ?_⟩
    · show ([FirstWT.pw2s (FirstWT.pwW n p), FirstWT.mwW n p Uin].getD t []).getD i 0 = 0
      rw [List.getD_eq_default [FirstWT.pw2s (FirstWT.pwW n p), FirstWT.mwW n p Uin] ([] : List ℤ)
        (by simp; omega)]; rfl
    · show ((FirstWT.tabAdW n p).getD t []).getD i 0 = 0
      rw [List.getD_eq_default (FirstWT.tabAdW n p) ([] : List ℕ) (by simp [FirstWT.tabAdW]; omega)]; rfl
  · -- the registers below `b`
    rw [w3 j (by omega), k5 j (by omega), fr1 j hj]
  · -- the arrays outside the block
    exact a6 A (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- the tape
    rw [w4, J5.2.2, fr4.2.2, fr3.2.2, fr2.2.2, ou1]
  · -- the time
    rw [adwP_eq, seqs_cost, ← hs1, seqs_cost, ← hs2, seqs_cost, ← hs3, seqs_cost, ← hs4, seqs_cost, ← hs5,
      seqs_cost, ← hs6]
    have z : ((Prog.seqs []).run s6).cost = 0 := rfl
    have hf := cost_fit n p Zi (Prm.L n p) (Prm.qQ n p) (GateX.L_le n p) (GateX.qQ_le n p)
    rw [z]
    omega

/-- **The generator of `envAdW` within `N² b² + b³ v²`** (stronger than `GenAdW`). -/
theorem genAdW_A : ∀ T, 2 ≤ T → ∀ g, 4 ≤ g →
    EnvGenZAB BdA (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T := by
  intro T hT g hg
  refine ⟨fun b _ => adwP g b, 1000000000000, fun b a Zi hb ha _ hZ n p Uin hA s hs => ?_⟩
  obtain ⟨h0, h1, hc, hz⟩ := hs
  obtain ⟨e1, e2, e3, e4, e5⟩ := adw_run g T b a Zi hT hg hb ha hZ n p Uin hA s h0 h1 hc hz
  exact ⟨⟨e1, e2, e3, e4⟩, e5⟩

theorem BdA_le_BdG (n p : ℕ) : BdA n p ≤ BdG n p := by
  have hv : 1 ≤ vA2 n p ^ 2 := Nat.one_le_pow _ _ (by unfold vA2; omega)
  have h12 : 1 ≤ (n + 1) ^ 12 := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have e1 : 2 ^ n * 2 ^ n * (n + p + 1) ^ 2 ≤ (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2 := by
    calc 2 ^ n * 2 ^ n * (n + p + 1) ^ 2 = (2 ^ n) ^ 2 * 1 * (n + p + 1) ^ 2 * 1 := by ring
      _ ≤ (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h12) le_rfl) hv
  have e2 : (n + p + 1) ^ 3 * vA2 n p ^ 2 ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 := by
    calc (n + p + 1) ^ 3 * vA2 n p ^ 2 = 1 * (n + p + 1) ^ 3 * vA2 n p ^ 2 := by ring
      _ ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul h3 le_rfl) le_rfl
  unfold BdA BdG
  omega

/-- **the target `GenAdW`**, proved. -/
theorem genAdW : GenAdW := fun T hT g hg => EnvGenZAB.mono BdA_le_BdG (genAdW_A T hT g hg)

end W1gb

end IBC

end LinearQuerySynthesis

