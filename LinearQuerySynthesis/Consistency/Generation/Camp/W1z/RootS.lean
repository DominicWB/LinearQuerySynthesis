import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.RootM

set_option autoImplicit false

/-!
`rootP IP`: `P = 0`, `S = 2^q`, `2^{q-1}`, the count `K - 2`, `2q + 4` into registers `160, …, 164` (from the
numbers `2^q`, `K`, `q` in registers `152, 117, 156`); `K - 2` half-angle steps (`bodyR`, **`loopR_spec`**);
then `P - 2^q` and `S` into registers `158, 159`. By `root_eq` these are `wR - 2^q` and `wI`.

**`rootSpec_of`**: `W1jB.IsqrtSub → RootSpec`, time `O(e_*(L) (n + p + 1)^3)`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1z

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### The steps -/

/-- The frame of a step. -/
def FrR (s t : St) : Prop :=
  ∀ r < 200, r ≠ 160 → r ≠ 161 → r ≠ 165 → r ≠ 166 → r ≠ 167 → t.reg r = s.reg r

theorem loopR_spec {IP : Prog} {KI : ℕ} (hIP : IsqAt IP KI) (q W M : ℕ) (hq : 7 ≤ q) (hW : 2 * q + 8 ≤ W)
    (s : St) (h152 : s.reg 152 = ((2 ^ q : ℕ) : ℤ)) (h162 : s.reg 162 = ((2 ^ (q - 1) : ℕ) : ℤ))
    (h164 : s.reg 164 = ((2 * q + 4 : ℕ) : ℤ)) (h160 : s.reg 160 = 0) (h161 : s.reg 161 = ((2 ^ q : ℕ) : ℤ))
    (h163 : s.reg 163 = (M : ℤ)) :
    ((Prog.rep (.reg 163) (bodyR IP)).run s).val.reg 160 = ((haZ q M).1 : ℤ) ∧
    ((Prog.rep (.reg 163) (bodyR IP)).run s).val.reg 161 = ((haZ q M).2 : ℤ) ∧
    FrR s ((Prog.rep (.reg 163) (bodyR IP)).run s).val ∧
    ((Prog.rep (.reg 163) (bodyR IP)).run s).val.arr = s.arr ∧
    ((Prog.rep (.reg 163) (bodyR IP)).run s).val.out = s.out ∧
    ((Prog.rep (.reg 163) (bodyR IP)).run s).cost ≤ acc 163 (M : ℤ) + 1 +
      M * (cN M 1 + (8 * AEMz.opc W + KI * ((2 * q + 5) * (4 * q + 6) ^ 2) * cB 8)) := by
  let I : ℕ → St → Prop := fun m t => m ≤ M ∧ t.reg 160 = ((haZ q (M - m)).1 : ℤ) ∧
    t.reg 161 = ((haZ q (M - m)).2 : ℤ) ∧ FrR s t ∧ t.arr = s.arr ∧ t.out = s.out
  have hstep : ∀ m t, I (m + 1) t → I m ((bodyR IP).run t).val ∧
      ((bodyR IP).run t).cost ≤ 8 * AEMz.opc W + KI * ((2 * q + 5) * (4 * q + 6) ^ 2) * cB 8 := by
    intro m t ⟨hm, t160, t161, tfr, ta, tout⟩
    have t152 : t.reg 152 = ((2 ^ q : ℕ) : ℤ) := by
      rw [tfr 152 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h152]
    have t162 : t.reg 162 = ((2 ^ (q - 1) : ℕ) : ℤ) := by
      rw [tfr 162 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h162]
    have t164 : t.reg 164 = ((2 * q + 4 : ℕ) : ℤ) := by
      rw [tfr 164 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h164]
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bodyR_spec hIP q (M - (m + 1)) W hq hW t t152 t162 t164 t160 t161
    have e : M - (m + 1) + 1 = M - m := by omega
    rw [e] at b1 b2
    refine ⟨⟨by omega, b1, b2, fun r hr a b c d f => by rw [b3 r hr a b c d f, tfr r hr a b c d f],
      by rw [b4, ta], by rw [b5, tout]⟩, b6⟩
  have hI : I M s := ⟨le_rfl, by rw [Nat.sub_self, h160]; rfl, by rw [Nat.sub_self, h161]; rfl,
    fun _ _ _ _ _ _ _ => rfl, rfl, rfl⟩
  have hit := iter_rule (bodyR IP).run (cN M 1) (8 * AEMz.opc W + KI * ((2 * q + 5) * (4 * q + 6) ^ 2) * cB 8)
    I hstep M s hI
  have hcnt : (Arg.val s (.reg 163)).toNat = M := by show (s.reg 163).toNat = M; rw [h163]; simp
  have hval : ((Prog.rep (.reg 163) (bodyR IP)).run s).val = (iter (bodyR IP).run (cN M 1) M s).val := by
    rw [run_rep_val, hcnt]
  have hcost : ((Prog.rep (.reg 163) (bodyR IP)).run s).cost =
      acc 163 (s.reg 163) + 1 + (iter (bodyR IP).run (cN M 1) M s).cost := by
    rw [run_rep_cost, hcnt]; rfl
  obtain ⟨⟨_, f160, f161, ffr, fa, fo⟩, fc⟩ := hit
  rw [Nat.sub_zero] at f160 f161
  rw [hval, hcost, h163]
  exact ⟨f160, f161, ffr, fa, fo, by omega⟩

/-! ### The program -/

def rootInit : Prog :=
  .seq (.ins (.mov (.reg 160) (.imm 0)))
  (.seq (.ins (.mov (.reg 161) (.reg 152)))
  (.seq (.ins (.op .div (.reg 162) (.reg 152) (.imm 2)))
  (.seq (.ins (.op .monus (.reg 163) (.reg 117) (.imm 2)))
  (.seq (.ins (.op .mul (.reg 164) (.reg 156) (.imm 2)))
  (.ins (.op .add (.reg 164) (.reg 164) (.imm 4)))))))

def rootFin : Prog :=
  .seq (.ins (.op .sub (.reg 158) (.reg 160) (.reg 152))) (.ins (.mov (.reg 159) (.reg 161)))

/-- **The phase root program.** -/
def rootP (IP : Prog) : Prog := .seq rootInit (.seq (.rep (.reg 163) (bodyR IP)) rootFin)

theorem Vl_17 (n p i : ℕ) : (Vl n p i).getD 17 0 = estar (Prm.L n p) := by
  unfold Vl; rw [PrmC.lvRE_val]; rfl

theorem Vl_56 (n p i : ℕ) : (Vl n p i).getD 56 0 = qB n p i := by
  unfold Vl; rw [PrmC.lvRE_val]; rfl

/-- The time of the phase root, from its pieces. -/
theorem root_cost {n p q M W KI cA cL : ℕ} (hq : q ≤ 800002 * (n + p + 1)) (hW : W = 2 * Zae n p + 8)
    (hM : M ≤ 9 * vA2 n p) (hA : cA ≤ 8 * AEMz.opc W)
    (hL : cL ≤ (W + 9) + 1 + M * (cB W + (8 * AEMz.opc W + KI * ((2 * q + 5) * (4 * q + 6) ^ 2) * cB 8))) :
    cA + cL ≤ (5000000000000000 + 9 * 16384235521120001764 * (KI * cB 8)) * W1jB.BdG n p := by
  have hv1 : 1 ≤ vA2 n p := by unfold vA2; omega
  have hT3 : vA2 n p * (n + p + 1) ^ 3 ≤ W1jB.BdG n p := by
    have h1 := term3_le n p
    have h2 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h3 : vA2 n p ≤ vA2 n p ^ 2 := Nat.le_self_pow (by norm_num) _
    calc vA2 n p * (n + p + 1) ^ 3 = 1 * (n + p + 1) ^ 3 * vA2 n p := by ring
      _ ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul h2 le_rfl) h3
      _ ≤ W1jB.BdG n p := h1
  have hWY : W + 3 ≤ 1600015 * (n + p + 1) := by rw [hW]; unfold Zae Prm.Tb; omega
  generalize vA2 n p = v at hv1 hT3 hM
  generalize W1jB.BdG n p = B at hT3 ⊢
  generalize n + p + 1 = Y at hq hWY hT3
  have hY1 : 1 ≤ Y := by omega
  have hopc : AEMz.opc W ≤ 46080864004050 * Y ^ 2 := by
    calc AEMz.opc W ≤ 18 * (W + 3) ^ 2 := AEMz.opc_le W
      _ ≤ 18 * (1600015 * Y) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWY 2)
      _ = 46080864004050 * Y ^ 2 := by ring
  have hcB : cB W ≤ 40960768003600 * Y ^ 2 := by
    calc cB W = 4 * (2 * W + 1) ^ 2 := rfl
      _ ≤ 4 * (3200030 * Y) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 40960768003600 * Y ^ 2 := by ring
  have hqc : KI * ((2 * q + 5) * (4 * q + 6) ^ 2) * cB 8 ≤ 16384235521120001764 * (KI * cB 8) * Y ^ 3 := by
    have h : (2 * q + 5) * (4 * q + 6) ^ 2 ≤ (1600009 * Y) * (3200014 * Y) ^ 2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    calc KI * ((2 * q + 5) * (4 * q + 6) ^ 2) * cB 8 = ((2 * q + 5) * (4 * q + 6) ^ 2) * (KI * cB 8) := by ring
      _ ≤ ((1600009 * Y) * (3200014 * Y) ^ 2) * (KI * cB 8) := Nat.mul_le_mul_right _ h
      _ = 16384235521120001764 * (KI * cB 8) * Y ^ 3 := by ring
  generalize KI * ((2 * q + 5) * (4 * q + 6) ^ 2) * cB 8 = G at hqc hL
  generalize KI * cB 8 = Z at hqc ⊢
  have hY23 : Y ^ 2 ≤ Y ^ 3 := Nat.pow_le_pow_right hY1 (by norm_num)
  have hY13 : Y ≤ Y ^ 3 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 3 := Nat.pow_le_pow_right hY1 (by norm_num)
  have hvY : Y ^ 3 ≤ v * Y ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  have hZY : Z * Y ^ 3 ≤ Z * (v * Y ^ 3) := Nat.mul_le_mul_left _ hvY
  have e0 : 16384235521120001764 * Z * Y ^ 3 = 16384235521120001764 * (Z * Y ^ 3) := by ring
  have hstep : cB W + (8 * AEMz.opc W + G) ≤ 409607680036000 * Y ^ 3 + 16384235521120001764 * (Z * Y ^ 3) := by
    omega
  have hMs : M * (cB W + (8 * AEMz.opc W + G)) ≤
      (9 * v) * (409607680036000 * Y ^ 3 + 16384235521120001764 * (Z * Y ^ 3)) := Nat.mul_le_mul hM hstep
  have e1 : (9 * v) * (409607680036000 * Y ^ 3 + 16384235521120001764 * (Z * Y ^ 3)) =
      3686469120324000 * (v * Y ^ 3) + 9 * 16384235521120001764 * (Z * (v * Y ^ 3)) := by ring
  have hZB : Z * (v * Y ^ 3) ≤ Z * B := Nat.mul_le_mul_left _ hT3
  have e2 : (5000000000000000 + 9 * 16384235521120001764 * Z) * B =
      5000000000000000 * B + 9 * 16384235521120001764 * (Z * B) := by ring
  rw [e2]
  omega

theorem root_fin {c1 c2 c3 c4 c5 c6 c7 c8 cL o T : ℕ} (q1 : c1 ≤ o) (q2 : c2 ≤ o) (q3 : c3 ≤ o) (q4 : c4 ≤ o)
    (q5 : c5 ≤ o) (q6 : c6 ≤ o) (q7 : c7 ≤ o) (q8 : c8 ≤ o) (h : 8 * o + cL ≤ T) :
    c1 + (c2 + (c3 + (c4 + (c5 + c6)))) + (cL + (c7 + c8)) ≤ T := by omega

/--  **The phase root from the target square root.** -/
theorem rootSpec_of (hI : W1jB.IsqrtSub) : RootSpec := by
  obtain ⟨PI, KI, hIP⟩ := isqAt_of hI
  refine ⟨rootP (PI 200), 5000000000000000 + 9 * 16384235521120001764 * (KI * cB 8), ?_⟩
  intro n p i hi s hV
  set q := qB n p i with hqdef
  set K := estar (Prm.L n p) with hKdef
  have hq7 : 7 ≤ q := by have := qB_ge n p i; omega
  have hqZ : q < Zae n p := qB_lt n p i hi
  have hK2 : 2 ≤ K := estar_ge n p
  have hKv : K + 1 ≤ vA2 n p + 10 := estar_le_vA2 n p
  have hKq : 2 * K + 11 ≤ q := by rw [hqdef, hKdef]; unfold qB Exec.phaseBits; omega
  have hv1 : 1 ≤ vA2 n p := by unfold vA2; omega
  have e2pow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
  have hq2 : 2 * q ≤ 2 ^ q := by
    have h1 : q - 1 < 2 ^ (q - 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  set W := 2 * Zae n p + 8 with hWdef
  have hqW : 2 * q + 8 ≤ W := by omega
  have hR : ∀ r : ℕ, r < 256 → r < 2 ^ W := fun r hr =>
    lt_of_lt_of_le hr (le_trans (by norm_num : (256 : ℕ) ≤ 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hq1 : 2 ^ (q + 1) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hqq : 2 ^ q ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hqlt : q < 2 ^ q := Nat.lt_two_pow_self
  have hbig : ∀ v : ℕ, v ≤ 2 ^ (q + 1) → ((v : ℕ) : ℤ).natAbs < 2 ^ W := fun v hv =>
    AEMz.natAbs_lt (by omega)
  have s152 : s.reg 152 = ((2 ^ q : ℕ) : ℤ) := by rw [hV 52 (by decide), Vl_52]
  have s156 : s.reg 156 = (q : ℤ) := by rw [hV 56 (by decide), Vl_56]
  have s117 : s.reg 117 = (K : ℤ) := by rw [hV 17 (by decide), Vl_17]
  -- the start
  set a1 := s.setReg 160 0 with ha1
  set a2 := a1.setReg 161 (a1.reg 152) with ha2
  set a3 := a2.setReg 162 (Op.app .div (a2.reg 152) 2) with ha3
  set a4 := a3.setReg 163 (Op.app .monus (a3.reg 117) 2) with ha4
  set a5 := a4.setReg 164 (Op.app .mul (a4.reg 156) 2) with ha5
  set a6 := a5.setReg 164 (Op.app .add (a5.reg 164) 4) with ha6
  have r6 : ∀ r, r ≠ 160 → r ≠ 161 → r ≠ 162 → r ≠ 163 → r ≠ 164 → a6.reg r = s.reg r := by
    intro r h0 h1 h2 h3 h4
    rw [ha6, AEMz.setReg_ne _ _ h4, ha5, AEMz.setReg_ne _ _ h4, ha4, AEMz.setReg_ne _ _ h3, ha3,
      AEMz.setReg_ne _ _ h2, ha2, AEMz.setReg_ne _ _ h1, ha1, AEMz.setReg_ne _ _ h0]
  have a1152 : a1.reg 152 = ((2 ^ q : ℕ) : ℤ) := by rw [ha1, AEMz.setReg_ne _ _ (by decide), s152]
  have a2152 : a2.reg 152 = ((2 ^ q : ℕ) : ℤ) := by rw [ha2, AEMz.setReg_ne _ _ (by decide), a1152]
  have a3117 : a3.reg 117 = (K : ℤ) := by
    rw [ha3, AEMz.setReg_ne _ _ (by decide), ha2, AEMz.setReg_ne _ _ (by decide), ha1,
      AEMz.setReg_ne _ _ (by decide), s117]
  have a4156 : a4.reg 156 = (q : ℤ) := by
    rw [ha4, AEMz.setReg_ne _ _ (by decide), ha3, AEMz.setReg_ne _ _ (by decide), ha2,
      AEMz.setReg_ne _ _ (by decide), ha1, AEMz.setReg_ne _ _ (by decide), s156]
  have hdiv2 : 2 ^ q / 2 = 2 ^ (q - 1) := by
    rw [show 2 ^ q = 2 ^ (q - 1) * 2 by rw [← pow_succ]; congr 1; omega, Nat.mul_div_cancel _ (by norm_num)]
  have v152 : a6.reg 152 = ((2 ^ q : ℕ) : ℤ) := by
    rw [r6 152 (by decide) (by decide) (by decide) (by decide) (by decide), s152]
  have v160 : a6.reg 160 = 0 := by
    rw [ha6, AEMz.setReg_ne _ _ (by decide), ha5, AEMz.setReg_ne _ _ (by decide), ha4,
      AEMz.setReg_ne _ _ (by decide), ha3, AEMz.setReg_ne _ _ (by decide), ha2, AEMz.setReg_ne _ _ (by decide),
      ha1, AEMz.setReg_same]
  have v161 : a6.reg 161 = ((2 ^ q : ℕ) : ℤ) := by
    rw [ha6, AEMz.setReg_ne _ _ (by decide), ha5, AEMz.setReg_ne _ _ (by decide), ha4,
      AEMz.setReg_ne _ _ (by decide), ha3, AEMz.setReg_ne _ _ (by decide), ha2, AEMz.setReg_same, a1152]
  have v162 : a6.reg 162 = ((2 ^ (q - 1) : ℕ) : ℤ) := by
    rw [ha6, AEMz.setReg_ne _ _ (by decide), ha5, AEMz.setReg_ne _ _ (by decide), ha4,
      AEMz.setReg_ne _ _ (by decide), ha3, AEMz.setReg_same, a2152,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, cast_div, hdiv2]
  have v163 : a6.reg 163 = ((K - 2 : ℕ) : ℤ) := by
    rw [ha6, AEMz.setReg_ne _ _ (by decide), ha5, AEMz.setReg_ne _ _ (by decide), ha4, AEMz.setReg_same,
      a3117, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, monus_nat]
  have a5164 : a5.reg 164 = ((2 * q : ℕ) : ℤ) := by
    rw [ha5, AEMz.setReg_same, a4156]; show (q : ℤ) * 2 = _; push_cast; ring
  have v164 : a6.reg 164 = ((2 * q + 4 : ℕ) : ℤ) := by
    rw [ha6, AEMz.setReg_same, a5164]; show ((2 * q : ℕ) : ℤ) + 4 = _; push_cast; ring
  -- the steps
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := loopR_spec hIP q W (K - 2) hq7 hqW a6 v152 v162 v164 v160 v161 v163
  set l := ((Prog.rep (.reg 163) (bodyR (PI 200))).run a6).val with hl
  have l152 : l.reg 152 = ((2 ^ q : ℕ) : ℤ) := by
    rw [l3 152 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), v152]
  obtain ⟨e1, e2⟩ := root_eq (b := q) (by omega) hK2
  have hP := haZ_le (b := q) (by omega) (K - 2)
  have hS := haZ_two hq7 (K - 2)
  -- the end
  set f1 := l.setReg 158 (Op.app .sub (l.reg 160) (l.reg 152)) with hf1
  set f2 := f1.setReg 159 (f1.reg 161) with hf2
  have hrunv : ((rootP (PI 200)).run s).val = f2 := by
    have g1 : ((Prog.ins (.mov (.reg 160) (.imm 0))).run s).val = a1 := rfl
    have g2 : ((Prog.ins (.mov (.reg 161) (.reg 152))).run a1).val = a2 := rfl
    have g3 : ((Prog.ins (.op .div (.reg 162) (.reg 152) (.imm 2))).run a2).val = a3 := rfl
    have g4 : ((Prog.ins (.op .monus (.reg 163) (.reg 117) (.imm 2))).run a3).val = a4 := rfl
    have g5 : ((Prog.ins (.op .mul (.reg 164) (.reg 156) (.imm 2))).run a4).val = a5 := rfl
    have g6 : ((Prog.ins (.op .add (.reg 164) (.reg 164) (.imm 4))).run a5).val = a6 := rfl
    have g7 : ((Prog.ins (.op .sub (.reg 158) (.reg 160) (.reg 152))).run l).val = f1 := rfl
    have g8 : ((Prog.ins (.mov (.reg 159) (.reg 161))).run f1).val = f2 := rfl
    simp only [rootP, rootInit, rootFin, run_seq_val, g1, g2, g3, g4, g5, g6, ← hl, g7, g8]
  have hrunc : ((rootP (PI 200)).run s).cost =
      ((Prog.ins (.mov (.reg 160) (.imm 0))).run s).cost +
      (((Prog.ins (.mov (.reg 161) (.reg 152))).run a1).cost +
      (((Prog.ins (.op .div (.reg 162) (.reg 152) (.imm 2))).run a2).cost +
      (((Prog.ins (.op .monus (.reg 163) (.reg 117) (.imm 2))).run a3).cost +
      (((Prog.ins (.op .mul (.reg 164) (.reg 156) (.imm 2))).run a4).cost +
      ((Prog.ins (.op .add (.reg 164) (.reg 164) (.imm 4))).run a5).cost)))) +
      (((Prog.rep (.reg 163) (bodyR (PI 200))).run a6).cost +
      (((Prog.ins (.op .sub (.reg 158) (.reg 160) (.reg 152))).run l).cost +
      ((Prog.ins (.mov (.reg 159) (.reg 161))).run f1).cost)) := by
    have g1 : ((Prog.ins (.mov (.reg 160) (.imm 0))).run s).val = a1 := rfl
    have g2 : ((Prog.ins (.mov (.reg 161) (.reg 152))).run a1).val = a2 := rfl
    have g3 : ((Prog.ins (.op .div (.reg 162) (.reg 152) (.imm 2))).run a2).val = a3 := rfl
    have g4 : ((Prog.ins (.op .monus (.reg 163) (.reg 117) (.imm 2))).run a3).val = a4 := rfl
    have g5 : ((Prog.ins (.op .mul (.reg 164) (.reg 156) (.imm 2))).run a4).val = a5 := rfl
    have g6 : ((Prog.ins (.op .add (.reg 164) (.reg 164) (.imm 4))).run a5).val = a6 := rfl
    have g7 : ((Prog.ins (.op .sub (.reg 158) (.reg 160) (.reg 152))).run l).val = f1 := rfl
    simp only [rootP, rootInit, rootFin, run_seq_cost, run_seq_val, g1, g2, g3, g4, g5, g6, ← hl, g7]
  rw [hrunv, hrunc]
  refine ⟨⟨?_, ?_, fun r hr => ?_, ?_, ?_⟩, ?_⟩
  · rw [hf2, AEMz.setReg_ne _ _ (by decide), hf1, AEMz.setReg_same, l1, l152]
    show ((haZ q (K - 2)).1 : ℤ) - ((2 ^ q : ℕ) : ℤ) = _
    unfold Wv; rw [ite_eq_right_iff.2 (by omega), ite_eq_left (rfl : (58 : ℕ) = 58), Vl_52]
    show _ = PhaseC.rootRe q K - _
    rw [e1]
  · rw [hf2, AEMz.setReg_same, hf1, AEMz.setReg_ne _ _ (by decide), l2]
    unfold Wv; rw [ite_eq_right_iff.2 (by omega), ite_eq_right_iff.2 (by omega)]
    show _ = PhaseC.rootIm q K
    rw [e2]
  · rw [hf2, AEMz.setReg_ne _ _ (by omega), hf1, AEMz.setReg_ne _ _ (by omega),
      l3 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      r6 r (by omega) (by omega) (by omega) (by omega) (by omega)]
  · rw [hf2, AEMz.setReg_arr, hf1, AEMz.setReg_arr, l4, ha6, AEMz.setReg_arr, ha5, AEMz.setReg_arr, ha4,
      AEMz.setReg_arr, ha3, AEMz.setReg_arr, ha2, AEMz.setReg_arr, ha1, AEMz.setReg_arr]
  · rw [hf2, AEMz.setReg_out, hf1, AEMz.setReg_out, l5, ha6, AEMz.setReg_out, ha5, AEMz.setReg_out, ha4,
      AEMz.setReg_out, ha3, AEMz.setReg_out, ha2, AEMz.setReg_out, ha1, AEMz.setReg_out]
  · -- the time
    have q1 := movI_cost (d := 160) (k := 0) (s := s) (Z := W) (hR _ (by decide)) (by simp)
    have q2 := movR_cost (d := 161) (r := 152) (s := a1) (hR _ (by decide)) (hR _ (by decide))
      (by rw [a1152]; exact hbig _ hqq)
    have q3 := AEMz.opRI_cost (o := .div) (d := 162) (x := 152) (k := 2) (s := a2) (hR _ (by decide))
      (hR _ (by decide)) (by rw [a2152]; exact hbig _ hqq) (by have e : (2 : ℤ).natAbs = 2 := rfl; rw [e]; exact hR 2 (by decide))
      (by rw [a2152, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, cast_div]; exact hbig _ ((Nat.div_le_self _ _).trans hqq))
    have q4 := AEMz.opRI_cost (o := .monus) (d := 163) (x := 117) (k := 2) (s := a3) (hR _ (by decide))
      (hR _ (by decide)) (by rw [a3117]; exact hbig _ (by omega))
      (by have e : (2 : ℤ).natAbs = 2 := rfl; rw [e]; exact hR 2 (by decide))
      (by rw [a3117, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, monus_nat]; exact hbig _ (by omega))
    have q5 := AEMz.opRI_cost (o := .mul) (d := 164) (x := 156) (k := 2) (s := a4) (hR _ (by decide))
      (hR _ (by decide)) (by rw [a4156]; exact hbig _ (by omega))
      (by have e : (2 : ℤ).natAbs = 2 := rfl; rw [e]; exact hR 2 (by decide))
      (by rw [show Op.app .mul (a4.reg 156) 2 = ((2 * q : ℕ) : ℤ) by rw [a4156]; show (q : ℤ) * 2 = _; push_cast; ring]
          exact hbig _ (by omega))
    have q6 := AEMz.opRI_cost (o := .add) (d := 164) (x := 164) (k := 4) (s := a5) (hR _ (by decide))
      (hR _ (by decide)) (by rw [a5164]; exact hbig _ (by omega))
      (by have e : (4 : ℤ).natAbs = 4 := rfl; rw [e]; exact hR 4 (by decide))
      (by rw [show Op.app .add (a5.reg 164) 4 = ((2 * q + 4 : ℕ) : ℤ) by rw [a5164]; show ((2 * q : ℕ) : ℤ) + 4 = _; push_cast; ring]
          exact hbig _ (by omega))
    have q7 := AEMz.opRR_cost (o := .sub) (d := 158) (x := 160) (y := 152) (s := l) (hR _ (by decide))
      (hR _ (by decide)) (hR _ (by decide)) (by rw [l1]; exact hbig _ (by omega)) (by rw [l152]; exact hbig _ hqq)
      (by rw [l1, l152]; show (((haZ q (K - 2)).1 : ℤ) - ((2 ^ q : ℕ) : ℤ)).natAbs < _
          have := Int.natAbs_sub_le ((haZ q (K - 2)).1 : ℤ) ((2 ^ q : ℕ) : ℤ)
          simp only [Int.natAbs_natCast] at this
          omega)
    have q8 := movR_cost (d := 159) (r := 161) (s := f1) (hR _ (by decide)) (hR _ (by decide))
      (by rw [hf1, AEMz.setReg_ne _ _ (by decide), l2]; exact hbig _ hS)
    have hacc : acc 163 ((K - 2 : ℕ) : ℤ) ≤ 8 + W + 1 :=
      acc_le (by norm_num : 163 < 2 ^ 8) (AEMz.natAbs_lt (by omega))
    have hcN : cN (K - 2) 1 ≤ cB W := cN_le_cB (by omega) (by have := hR 1 (by decide); omega)
    have hL : ((Prog.rep (.reg 163) (bodyR (PI 200))).run a6).cost ≤ (W + 9) + 1 +
        (K - 2) * (cB W + (8 * AEMz.opc W + KI * ((2 * q + 5) * (4 * q + 6) ^ 2) * cB 8)) := by
      have := Nat.mul_le_mul_left (K - 2) (Nat.add_le_add_right hcN
        (8 * AEMz.opc W + KI * ((2 * q + 5) * (4 * q + 6) ^ 2) * cB 8))
      omega
    have hfin := root_cost (n := n) (p := p) (q := q) (M := K - 2) (W := W) (KI := KI)
      (cA := 8 * AEMz.opc W) (by unfold Zae Prm.Tb at hqZ; omega) rfl (by omega) le_rfl hL
    exact root_fin q1 q2 q3 q4 q5 q6 q7 q8 hfin

/--  **The level loader from the square root and the two table parts.** -/
theorem genLv_of_parts4 (hI : W1jB.IsqrtSub) (hP : ParSpec) (hC : CoefSpec) : W1jB.GenLv :=
  genLv_of_parts3 atomSpec (rootSpec_of hI) hP hC rootBd

end W1z

end IBC

end LinearQuerySynthesis

