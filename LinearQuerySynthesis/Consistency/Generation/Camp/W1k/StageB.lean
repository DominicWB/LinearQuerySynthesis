import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Below

set_option autoImplicit false

/-! Supporting definitions and lemmas (`fillP_spec'`, `setReg_reg_self`, `setReg_reg_of_ne`, `setReg_arr`, `setReg_out`, `two_pow_ge_128`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-- **The fill loop with a state-dependent value** (`x` read from arrays other than `A`, as in a copy). -/
theorem fillP_spec' {A c d Z L : ℕ} {x : Arg} {f : ℕ → ℤ} (hcd : c ≠ d) (hZ : 1 ≤ Z)
    (hA : A < 2 ^ Z) (hc : c < 2 ^ Z) (hd : d < 2 ^ Z) (hL : L + 1 < 2 ^ Z)
    (hf : ∀ i < L, (f i).natAbs < 2 ^ Z) (s₁ : St)
    (hx : ∀ (t : St) (i : ℕ), t.reg c = i → i < L → (∀ B, B ≠ A → t.arr B = s₁.arr B) →
      x.val t = f i ∧ x.cost t ≤ 4 * Z + 4) :
    Triple (fun s => s = s₁ ∧ s.reg d = L) (fillP A c d x)
      (fun s s' => (∀ i < L, s'.arr A i = f i) ∧ (∀ i, L ≤ i → s'.arr A i = s.arr A i) ∧
        (∀ B, B ≠ A → s'.arr B = s.arr B) ∧ (∀ j, j ≠ c → s'.reg j = s.reg j) ∧ s'.out = s.out)
      (2 * cB Z + L * (6 * cB Z)) := by
  rintro s ⟨rfl, hs⟩
  have hB1 := cB_ge Z
  have h1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  set s₀ := ((Prog.ins (.mov (.reg c) (.imm 0))).run s).val with hs₀
  have e₀ : s₀ = s.setReg c 0 := rfl
  have hc₀ : ((Prog.ins (.mov (.reg c) (.imm 0))).run s).cost = 1 + acc c 0 := by
    show (0 : ℤ).natAbs.size + 1 + acc c 0 = 1 + acc c 0
    rw [Int.natAbs_zero, Nat.size_zero, Nat.zero_add]
  have hd₀ : s₀.reg d = L := by
    rw [e₀]; simp only [St.setReg, Function.update_of_ne hcd.symm, hs]
  -- the invariant, `m` iterations left
  let I : ℕ → St → Prop := fun m t => m ≤ L ∧ t.reg c = ((L - m : ℕ) : ℤ) ∧
    (∀ i < L - m, t.arr A i = f i) ∧ (∀ i, L - m ≤ i → t.arr A i = s.arr A i) ∧
    (∀ B, B ≠ A → t.arr B = s.arr B) ∧ (∀ j, j ≠ c → t.reg j = s.reg j) ∧ t.out = s.out
  have hI0 : I L s₀ := by
    refine ⟨le_rfl, ?_, fun i hi => by omega, fun i _ => ?_, fun B _ => ?_, fun j hj => ?_, ?_⟩
    · rw [e₀]; simp [St.setReg]
    · rw [e₀]; rfl
    · rw [e₀]; rfl
    · rw [e₀]; simp only [St.setReg, Function.update_of_ne hj]
    · rw [e₀]; rfl
  have hstep : ∀ m t, I (m + 1) t →
      I m ((Prog.seq (.ins (.mov (.idx A c) x)) (.ins (.op .add (.reg c) (.reg c) (.imm 1)))).run t).val ∧
      ((Prog.seq (.ins (.mov (.idx A c) x)) (.ins (.op .add (.reg c) (.reg c) (.imm 1)))).run t).cost ≤
        5 * cB Z := by
    intro m t ⟨hm, hrc, ha, hb, hB, hr, ho⟩
    set i := L - (m + 1) with hi
    have hiL : i < L := by omega
    have hxv := (hx t i hrc hiL hB).1
    have hxcost := (hx t i hrc hiL hB).2
    have hti : (t.reg c).toNat = i := by rw [hrc]; simp
    set t₁ := t.setArr A i (f i) with ht₁
    have hrun1 : (Prog.ins (.mov (.idx A c) x)).run t = ⟨t₁, x.cost t + (acc c (t.reg c) + (A.size + acc i (f i)))⟩ := by
      simp only [Prog.run, Ins.run, Dst.put, Dst.cost, hxv, hti, ht₁]
    have hr1 : t₁.reg c = (i : ℤ) := by rw [ht₁]; exact hrc
    have hrun2 : (Prog.ins (.op .add (.reg c) (.reg c) (.imm 1))).run t₁ =
        ⟨t₁.setReg c ((i : ℤ) + 1), acc c i + ((1 : ℤ).natAbs.size + 1) + cI i 1 + acc c ((i : ℤ) + 1)⟩ := by
      simp only [Prog.run, Ins.run, Dst.put, Dst.cost, Arg.val, Arg.cost, Op.app, hr1]
    have e1 : ((Prog.seq (.ins (.mov (.idx A c) x)) (.ins (.op .add (.reg c) (.reg c) (.imm 1)))).run t) =
        ⟨t₁.setReg c ((i : ℤ) + 1), (x.cost t + (acc c (t.reg c) + (A.size + acc i (f i)))) +
          (acc c i + ((1 : ℤ).natAbs.size + 1) + cI i 1 + acc c ((i : ℤ) + 1))⟩ := by
      show (⟨_, _⟩ : Cnt St) = _
      rw [hrun1]
      simp only
      rw [hrun2]
    rw [e1]
    refine ⟨⟨by omega, ?_, fun i' hi' => ?_, fun i' hi' => ?_, fun B hB' => ?_, fun j hj => ?_, ?_⟩, ?_⟩
    · simp only [St.setReg, Function.update_self]; omega
    · simp only [St.setReg, ht₁, St.setArr, Function.update_self]
      rcases Nat.lt_or_ge i' i with h | h
      · rw [Function.update_of_ne (by omega)]; exact ha i' h
      · obtain rfl : i' = i := by omega
        rw [Function.update_self]
    · simp only [St.setReg, ht₁, St.setArr, Function.update_self]
      rw [Function.update_of_ne (by omega)]; exact hb i' (by omega)
    · simp only [St.setReg, ht₁, St.setArr, Function.update_of_ne hB']; exact hB B hB'
    · simp only [St.setReg, ht₁, St.setArr, Function.update_of_ne hj]; exact hr j hj
    · simp only [St.setReg, ht₁, St.setArr]; exact ho
    · have a1 : acc c (t.reg c) ≤ 2 * Z + 1 := acc_le' hc (by rw [hrc]; simp; omega)
      have a2 : acc i (f i) ≤ 2 * Z + 1 := acc_le' (by omega) (hf i hiL)
      have a3 : acc c (i : ℤ) ≤ 2 * Z + 1 := acc_le' hc (by simp; omega)
      have a4 : acc c ((i : ℤ) + 1) ≤ 2 * Z + 1 := acc_le' hc (by omega)
      have a5 : A.size ≤ Z := Nat.size_le.2 hA
      have a6 : cI (i : ℤ) 1 ≤ cB Z := by
        unfold cI; exact cN_le_cB (by simp; omega) (by simp; omega)
      have a7 : ((1 : ℤ).natAbs.size + 1) = 2 := by decide
      dsimp only
      omega
  obtain ⟨⟨_, hc', hfa, hfb, hfB, hfr, hfo⟩, hcost⟩ := iter_rule _ (cN L 1) (5 * cB Z) I hstep L s₀ hI0
  have hk : (Arg.reg d).val s₀ = (L : ℤ) := hd₀
  have hval : ((fillP A c d x).run s).val =
      (iter (Prog.seq (.ins (.mov (.idx A c) x)) (.ins (.op .add (.reg c) (.reg c) (.imm 1)))).run
        (cN L 1) L s₀).val := by
    show ((Prog.rep (.reg d) _).run s₀).val = _
    rw [run_rep_val, hk, Int.toNat_natCast]
  rw [hval]
  refine ⟨⟨fun i hi => hfa i (by omega), fun i hi => hfb i (by omega), hfB, hfr, hfo⟩, ?_⟩
  · have hrep := run_rep_cost (.reg d) (.seq (.ins (.mov (.idx A c) x)) (.ins (.op .add (.reg c) (.reg c) (.imm 1)))) s₀
    rw [hk] at hrep
    simp only [Int.toNat_natCast] at hrep hcost
    have hN : cN L 1 ≤ cB Z := cN_le_cB (by omega) h1
    have hkc : (Arg.reg d).cost s₀ ≤ 2 * Z + 1 := by
      show acc d (s₀.reg d) ≤ _; rw [hd₀]; exact acc_le' hd (by simp; omega)
    have hc0 : acc c 0 ≤ 2 * Z + 1 := acc_le' hc (by simp)
    have hm : L * (cN L 1 + 5 * cB Z) ≤ L * (6 * cB Z) := Nat.mul_le_mul_left _ (by omega)
    show ((Prog.ins _).run s).cost + ((Prog.rep _ _).run s₀).cost ≤ _
    rw [hc₀, hrep]
    omega


/-! ### Register facts -/

@[simp] theorem setReg_reg_self : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same

theorem setReg_reg_of_ne (s : St) {d j : ℕ} (x : ℤ) (h : j ≠ d) : (s.setReg d x).reg j = s.reg j  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, *]

@[simp] theorem setReg_arr : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr
@[simp] theorem setReg_out : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out

theorem two_pow_ge_128 {Z : ℕ} (hZ : 7 ≤ Z) : (128 : ℕ) ≤ 2 ^ Z :=
  calc (128 : ℕ) = 2 ^ 7 := by norm_num
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ

/-!  ### Clear array `2` below the previous stage `t` -/

def clrP : Prog := .seq (.ins (.mov (.reg 9) (.reg 69))) (fillP 2 8 9 (.imm 0))

theorem clrP_spec {Z tp : ℕ} (hZ : 7 ≤ Z) (htp : tp + 1 < 2 ^ Z) (s₁ : St) (h69 : s₁.reg 69 = tp)
    (h2 : ∀ i, tp ≤ i → s₁.arr 2 i = 0) :
    Triple (fun s => s = s₁) clrP
      (fun _ s' => (∀ i, s'.arr 2 i = 0) ∧ (∀ A, A ≠ 2 → s'.arr A = s₁.arr A) ∧
        (∀ r, r ≠ 8 → r ≠ 9 → s'.reg r = s₁.reg r) ∧ s'.out = s₁.out)
      (3 * cB Z + tp * (6 * cB Z)) := by
  rintro s rfl
  have h128 := two_pow_ge_128 hZ
  have hB1 := cB_ge Z
  have hrun1 : (Prog.ins (.mov (.reg 9) (.reg 69))).run s = ⟨s.setReg 9 (tp : ℤ), acc 69 (tp : ℤ) + acc 9 (tp : ℤ)⟩ := by
    simp only [Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost, h69]
  have hd₂ : (s.setReg 9 (tp : ℤ)).reg 9 = tp := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _
  obtain ⟨⟨f1, f2, f3, f4, f5⟩, fc⟩ := fillP_spec (A := 2) (c := 8) (d := 9) (Z := Z) (L := tp) (x := .imm 0)
    (f := fun _ => 0) (by decide) (by omega) (by omega) (by omega) (by omega) htp (fun _ _ _ => rfl)
    (fun _ _ _ _ => by simp [Arg.cost])
    (fun _ _ => by show (0 : ℤ).natAbs < 2 ^ Z; rw [Int.natAbs_zero]; exact Nat.two_pow_pos Z) (s.setReg 9 (tp : ℤ)) hd₂
  have ev : (clrP.run s).val = ((fillP 2 8 9 (.imm 0)).run (s.setReg 9 (tp : ℤ))).val := by
    simp only [clrP, run_seq_val, hrun1]
  have ec : (clrP.run s).cost = acc 69 (tp : ℤ) + acc 9 (tp : ℤ) + ((fillP 2 8 9 (.imm 0)).run (s.setReg 9 (tp : ℤ))).cost := by
    simp only [clrP, run_seq_cost, hrun1]
  rw [ev, ec]
  refine ⟨⟨fun i => ?_, fun A hA => ?_, fun r h8 h9 => ?_, ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge i tp with h | h
    · exact f1 i h
    · rw [f2 i h]; exact h2 i h
  · rw [f3 A hA]; rfl
  · rw [f4 r h8, setReg_reg_of_ne _ _ h9]
  · rw [f5]; rfl
  · have a1 : acc 69 (tp : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have a2 : acc 9 (tp : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    omega

/-!  ### The input rows and the relocation table -/

def arrP (X rW rN : ℕ) : Prog :=
  .seq (.ins (.op .mul (.reg 1) (.reg rN) (.reg rW))) (.seq (fillP 1 8 1 (.reg 8)) (fillP 0 8 1 (.idx X 8)))

theorem arrP_spec {Z W nIn X rW rN : ℕ} {tab : ℕ → ℕ} (hZ : 7 ≤ Z) (hX0 : X ≠ 0) (hX1 : X ≠ 1) (hX : X < 8)
    (hrW : rW < 2 ^ Z) (hrN : rN < 2 ^ Z) (hk : nIn * W + 1 < 2 ^ Z) (hW : W < 2 ^ Z) (hN : nIn < 2 ^ Z)
    (htab : ∀ t < nIn * W, tab t < 2 ^ Z) (s₁ : St) (hsW : s₁.reg rW = W) (hsN : s₁.reg rN = nIn)
    (hsX : ∀ t < nIn * W, s₁.arr X t = tab t) :
    Triple (fun s => s = s₁) (arrP X rW rN)
      (fun _ s' => s'.reg 1 = ((nIn * W : ℕ) : ℤ) ∧ (∀ i < nIn * W, s'.arr 1 i = i) ∧
        (∀ i < nIn * W, s'.arr 0 i = tab i) ∧ (∀ A, A ≠ 0 → A ≠ 1 → s'.arr A = s₁.arr A) ∧
        (∀ r, r ≠ 1 → r ≠ 8 → s'.reg r = s₁.reg r) ∧ s'.out = s₁.out)
      (6 * cB Z + (nIn * W) * (12 * cB Z)) := by
  rintro s rfl
  have h128 := two_pow_ge_128 hZ
  have hB1 := cB_ge Z
  set kr := nIn * W with hkr
  set s₂ := s.setReg 1 (kr : ℤ) with hs₂
  have hrun1 : (Prog.ins (.op .mul (.reg 1) (.reg rN) (.reg rW))).run s =
      ⟨s₂, acc rN (nIn : ℤ) + acc rW (W : ℤ) + cI (nIn : ℤ) (W : ℤ) + acc 1 (kr : ℤ)⟩ := by
    simp only [Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put, Dst.cost, Op.app, hsW, hsN, hs₂, hkr]
    push_cast; rfl
  have hd₂ : s₂.reg 1 = kr := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, gc⟩ := fillP_spec (A := 1) (c := 8) (d := 1) (Z := Z) (L := kr) (x := .reg 8)
    (f := fun i => (i : ℤ)) (by decide) (by omega) (by omega) (by omega) (by omega) hk
    (fun _ _ h => by simp only [Arg.val, h])
    (fun t i h hi => by simp only [Arg.cost, h]; exact acc_le' (by omega) (by simp; omega))
    (fun i hi => by simp; omega) s₂ hd₂
  set s₃ := ((fillP 1 8 1 (.reg 8)).run s₂).val with hs₃
  have hd₃ : s₃.reg 1 = kr := by rw [g4 1 (by decide), hd₂]
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hc⟩ := fillP_spec' (A := 0) (c := 8) (d := 1) (Z := Z) (L := kr) (x := .idx X 8)
    (f := fun i => (tab i : ℤ)) (by decide) (by omega) (by omega) (by omega) (by omega) hk
    (fun i hi => by have := htab i hi; simp; omega) s₃
    (fun t i h hi hB => by
      have hXa : t.arr X i = tab i := by
        rw [hB X hX0, g3 X hX1]; exact hsX i hi
      refine ⟨?_, ?_⟩
      · simp only [Arg.val, h, Int.toNat_natCast, hXa]
      · simp only [Arg.cost, h, Int.toNat_natCast, hXa]
        have a1 : acc 8 (i : ℤ) ≤ 4 + Z + 1 := acc_le (A := 4) (by norm_num) (by simp; omega)
        have a2 : acc i (tab i : ℤ) ≤ Z + Z + 1 := acc_le (by omega) (by simp; exact htab i hi)
        have a3 : X.size ≤ 3 := Nat.size_le.2 (by omega)
        omega) s₃ ⟨rfl, hd₃⟩
  have ev : ((arrP X rW rN).run s).val = ((fillP 0 8 1 (.idx X 8)).run s₃).val := by
    simp only [arrP, run_seq_val, hrun1, hs₃]
  have ec : ((arrP X rW rN).run s).cost = (acc rN (nIn : ℤ) + acc rW (W : ℤ) + cI (nIn : ℤ) (W : ℤ) + acc 1 (kr : ℤ)) +
      (((fillP 1 8 1 (.reg 8)).run s₂).cost + ((fillP 0 8 1 (.idx X 8)).run s₃).cost) := by
    simp only [arrP, run_seq_cost, hrun1, hs₃]
  rw [ev, ec]
  refine ⟨⟨?_, fun i hi => ?_, fun i hi => h1 i hi, fun A hA0 hA1 => ?_, fun r h1' h8 => ?_, ?_⟩, ?_⟩
  · rw [h4 1 (by decide), hd₃]
  · rw [h3 1 (by decide)]; exact g1 i hi
  · rw [h3 A hA0, g3 A hA1]; rfl
  · rw [h4 r h8, g4 r h8, hs₂, setReg_reg_of_ne _ _ h1']
  · rw [h5, g5]; rfl
  · have a1 : acc rN (nIn : ℤ) ≤ 2 * Z + 1 := acc_le' hrN (by simp; omega)
    have a2 : acc rW (W : ℤ) ≤ 2 * Z + 1 := acc_le' hrW (by simp; omega)
    have a3 : acc 1 (kr : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have a4 : cI (nIn : ℤ) (W : ℤ) ≤ cB Z := cI_le_cB (by simp; omega) (by simp; omega)
    have e : 6 * cB Z + kr * (12 * cB Z) = (2 * cB Z + kr * (6 * cB Z)) + (2 * cB Z + kr * (6 * cB Z)) + 2 * cB Z := by
      ring
    omega

/-! ### Running straight-line code -/

theorem run_seq_eq {p q : Prog} {s t u : St} {c d : ℕ} (hp : p.run s = ⟨t, c⟩) (hq : q.run t = ⟨u, d⟩) :
    (Prog.seq p q).run s = ⟨u, c + d⟩ := by
  simp only [Prog.run, hp, hq]

theorem run_movR (s : St) (d : ℕ) (x : Arg) :
    (Prog.ins (.mov (.reg d) x)).run s = ⟨s.setReg d (x.val s), x.cost s + acc d (x.val s)⟩ := rfl

theorem run_opR (s : St) (o : Op) (d : ℕ) (x y : Arg) :
    (Prog.ins (.op o (.reg d) x y)).run s =
      ⟨s.setReg d (o.app (x.val s) (y.val s)), x.cost s + y.cost s + cI (x.val s) (y.val s) + acc d (o.app (x.val s) (y.val s))⟩ :=
  rfl


theorem imm_cost (k : ℤ) (s : St) : (Arg.imm k).cost s = k.natAbs.size + 1 := rfl

/-!  ### The compile registers -/

def regA (rW rB : ℕ) : Prog :=
  .seq (.ins (.mov (.reg 2) (.reg rB))) (.seq (.ins (.op .add (.reg 64) (.reg 1) (.imm 2)))
    (.seq (.ins (.mov (.reg 65) (.reg rW))) (.seq (.ins (.mov (.reg 66) (.reg 1)))
      (.seq (.ins (.op .add (.reg 67) (.reg 1) (.imm 1))) (.ins (.mov (.reg 68) (.imm 1)))))))

def powP (rW : ℕ) : Prog := .rep (.reg rW) (.ins (.op .mul (.reg 68) (.reg 68) (.imm 2)))

def regC (rN : ℕ) : Prog :=
  .seq (.ins (.mov (.reg 69) (.reg rN))) (.seq (.ins (.mov (.reg 70) (.reg rN))) (.ins (.mov (.reg 71) (.imm 0))))

def regP (rW rN rB : ℕ) : Prog := .seq (regA rW rB) (.seq (powP rW) (regC rN))

theorem regP_spec {Z W nIn B kr rW rN rB : ℕ} (hZ : 7 ≤ Z) (hWZ : W < Z) (hk : kr + 2 < 2 ^ Z)
    (hN : nIn < 2 ^ Z) (hB : B < 2 ^ Z) (hrW : 16 ≤ rW ∧ rW < 44) (hrN : 16 ≤ rN ∧ rN < 44)
    (hrB : 16 ≤ rB ∧ rB < 44) (s₁ : St) (hsW : s₁.reg rW = W) (hsN : s₁.reg rN = nIn) (hsB : s₁.reg rB = B)
    (hs1 : s₁.reg 1 = kr) :
    Triple (fun s => s = s₁) (regP rW rN rB)
      (fun _ s' => s'.reg 2 = B ∧ s'.reg 64 = ((kr + 2 : ℕ) : ℤ) ∧ s'.reg 65 = W ∧ s'.reg 66 = kr ∧
        s'.reg 67 = ((kr + 1 : ℕ) : ℤ) ∧ s'.reg 68 = ((2 ^ W : ℕ) : ℤ) ∧ s'.reg 69 = nIn ∧ s'.reg 70 = nIn ∧
        s'.reg 71 = 0 ∧ (∀ r, r ≠ 2 → (r < 64 ∨ 72 ≤ r) → s'.reg r = s₁.reg r) ∧ s'.arr = s₁.arr ∧
        s'.out = s₁.out)
      ((16 + 3 * W) * cB Z) := by
  rintro s rfl
  have h128 := two_pow_ge_128 hZ
  have hB1 := cB_ge Z
  have hWlt : W < 2 ^ Z := lt_trans hWZ Nat.lt_two_pow_self
  have i1 : (1 : ℤ).natAbs.size + 1 = 2 := by decide
  have i2 : (2 : ℤ).natAbs.size + 1 = 3 := by decide
  have i0 : (0 : ℤ).natAbs.size + 1 = 1 := by decide
  -- the six register moves
  set t₁ := s.setReg 2 (B : ℤ) with ht₁
  set t₂ := t₁.setReg 64 ((kr : ℤ) + 2) with ht₂
  set t₃ := t₂.setReg 65 (W : ℤ) with ht₃
  set t₄ := t₃.setReg 66 (kr : ℤ) with ht₄
  set t₅ := t₄.setReg 67 ((kr : ℤ) + 1) with ht₅
  set t₆ := t₅.setReg 68 1 with ht₆
  have q1 : t₁.reg 1 = kr := by rw [ht₁, setReg_reg_of_ne _ _ (by decide), hs1]
  have q2 : t₂.reg 1 = kr := by rw [ht₂, setReg_reg_of_ne _ _ (by decide), q1]
  have q3 : t₃.reg 1 = kr := by rw [ht₃, setReg_reg_of_ne _ _ (by decide), q2]
  have q4 : t₄.reg 1 = kr := by rw [ht₄, setReg_reg_of_ne _ _ (by decide), q3]
  have w2 : t₂.reg rW = W := by
    rw [ht₂, setReg_reg_of_ne _ _ (by omega), ht₁, setReg_reg_of_ne _ _ (by omega), hsW]
  have r1 : (Prog.ins (.mov (.reg 2) (.reg rB))).run s = ⟨t₁, acc rB B + acc 2 B⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, hsB, ht₁]
  have r2 : (Prog.ins (.op .add (.reg 64) (.reg 1) (.imm 2))).run t₁ =
      ⟨t₂, acc 1 kr + ((2 : ℤ).natAbs.size + 1) + cI kr 2 + acc 64 ((kr : ℤ) + 2)⟩ := by
    rw [run_opR]; simp only [Arg.val, Arg.cost, Op.app, q1, ht₂]
  have r3 : (Prog.ins (.mov (.reg 65) (.reg rW))).run t₂ = ⟨t₃, acc rW W + acc 65 W⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, w2, ht₃]
  have r4 : (Prog.ins (.mov (.reg 66) (.reg 1))).run t₃ = ⟨t₄, acc 1 kr + acc 66 kr⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, q3, ht₄]
  have r5 : (Prog.ins (.op .add (.reg 67) (.reg 1) (.imm 1))).run t₄ =
      ⟨t₅, acc 1 kr + ((1 : ℤ).natAbs.size + 1) + cI kr 1 + acc 67 ((kr : ℤ) + 1)⟩ := by
    rw [run_opR]; simp only [Arg.val, Arg.cost, Op.app, q4, ht₅]
  have r6 : (Prog.ins (.mov (.reg 68) (.imm 1))).run t₅ = ⟨t₆, ((1 : ℤ).natAbs.size + 1) + acc 68 1⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, ht₆]
  have eA : (regA rW rB).run s = ⟨t₆, _⟩ := run_seq_eq r1 (run_seq_eq r2 (run_seq_eq r3 (run_seq_eq r4 (run_seq_eq r5 r6))))
  -- the power loop
  have hW6 : t₆.reg rW = W := by
    rw [ht₆, setReg_reg_of_ne _ _ (by omega), ht₅, setReg_reg_of_ne _ _ (by omega), ht₄,
      setReg_reg_of_ne _ _ (by omega), ht₃, setReg_reg_of_ne _ _ (by omega), w2]
  let I : ℕ → St → Prop := fun i t => t.reg 68 = ((2 ^ (W - i) : ℕ) : ℤ) ∧ (∀ r, r ≠ 68 → t.reg r = t₆.reg r) ∧
    t.arr = t₆.arr ∧ t.out = t₆.out
  have hI : I W t₆ := by
    refine ⟨?_, fun r _ => rfl, rfl, rfl⟩
    rw [ht₆, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, Nat.sub_self, pow_zero]; rfl
  have hstep : ∀ i t, i < W → I (i + 1) t →
      I i ((Prog.ins (.op .mul (.reg 68) (.reg 68) (.imm 2))).run t).val ∧
        ((Prog.ins (.op .mul (.reg 68) (.reg 68) (.imm 2))).run t).cost ≤ 2 * cB Z := by
    intro i t hi ⟨h68, hr, ha, ho⟩
    have e : W - i = W - (i + 1) + 1 := by omega
    have hv : ((2 ^ (W - (i + 1)) : ℕ) : ℤ) * 2 = ((2 ^ (W - i) : ℕ) : ℤ) := by
      rw [e, pow_succ]; push_cast; ring
    have hlt1 : 2 ^ (W - (i + 1)) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hlt2 : 2 ^ (W - i) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [run_opR]
    simp only [Arg.val, Arg.cost, Op.app, h68, hv]
    refine ⟨⟨_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _, fun r hr' => by rw [setReg_reg_of_ne _ _ hr', hr r hr'], ha, ho⟩, ?_⟩
    have a1 : acc 68 ((2 ^ (W - (i + 1)) : ℕ) : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have a2 : acc 68 ((2 ^ (W - i) : ℕ) : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have a3 : cI ((2 ^ (W - (i + 1)) : ℕ) : ℤ) 2 ≤ cB Z := cI_le_cB (by simp; omega) (by simp; omega)
    omega
  obtain ⟨⟨p68, pr, pa, po⟩, pc⟩ := rep_sum (x := rW) (B := fun _ => 2 * cB Z) hstep t₆ ⟨hI, hW6⟩
  set t₇ := ((powP rW).run t₆).val with ht₇
  -- the last three moves
  have hN7 : t₇.reg rN = nIn := by
    rw [ht₇]; unfold powP
    rw [pr rN (by omega), ht₆, setReg_reg_of_ne _ _ (by omega), ht₅, setReg_reg_of_ne _ _ (by omega), ht₄,
      setReg_reg_of_ne _ _ (by omega), ht₃, setReg_reg_of_ne _ _ (by omega), ht₂, setReg_reg_of_ne _ _ (by omega),
      ht₁, setReg_reg_of_ne _ _ (by omega), hsN]
  set t₈ := t₇.setReg 69 (nIn : ℤ) with ht₈
  set t₉ := t₈.setReg 70 (nIn : ℤ) with ht₉
  set t₁₀ := t₉.setReg 71 0 with ht₁₀
  have hN8 : t₈.reg rN = nIn := by rw [ht₈, setReg_reg_of_ne _ _ (by omega), hN7]
  have u1 : (Prog.ins (.mov (.reg 69) (.reg rN))).run t₇ = ⟨t₈, acc rN nIn + acc 69 nIn⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, hN7, ht₈]
  have u2 : (Prog.ins (.mov (.reg 70) (.reg rN))).run t₈ = ⟨t₉, acc rN nIn + acc 70 nIn⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, hN8, ht₉]
  have u3 : (Prog.ins (.mov (.reg 71) (.imm 0))).run t₉ = ⟨t₁₀, ((0 : ℤ).natAbs.size + 1) + acc 71 0⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, ht₁₀]
  have eC : (regC rN).run t₇ = ⟨t₁₀, _⟩ := run_seq_eq u1 (run_seq_eq u2 u3)
  have eP : (powP rW).run t₆ = ⟨t₇, ((powP rW).run t₆).cost⟩ := rfl
  have eAll : (regP rW rN rB).run s = ⟨t₁₀, _⟩ := run_seq_eq eA (run_seq_eq eP eC)
  rw [eAll]
  dsimp only
  have k7 : ∀ r, r ≠ 68 → t₇.reg r = t₆.reg r := pr
  have p68' : t₇.reg 68 = ((2 ^ W : ℕ) : ℤ) := by
    have := p68; rw [Nat.sub_zero] at this; exact this
  have a7 : t₇.arr = t₆.arr := pa
  have o7 : t₇.out = t₆.out := po
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r h2 h64 => ?_, ?_, ?_⟩, ?_⟩
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), k7 2 (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₁, ht₂, ht₃, ht₄, ht₅, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), k7 64 (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₁, ht₂, ht₃, ht₄, ht₅, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; push_cast; rfl
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), k7 65 (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₁, ht₂, ht₃, ht₄, ht₅, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), k7 66 (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₁, ht₂, ht₃, ht₄, ht₅, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), k7 67 (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₅, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; push_cast; rfl
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), p68']
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [ht₁₀, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by omega), ht₉, setReg_reg_of_ne _ _ (by omega), ht₈,
      setReg_reg_of_ne _ _ (by omega), k7 r (by omega), ht₆, setReg_reg_of_ne _ _ (by omega), ht₅,
      setReg_reg_of_ne _ _ (by omega), ht₄, setReg_reg_of_ne _ _ (by omega), ht₃, setReg_reg_of_ne _ _ (by omega),
      ht₂, setReg_reg_of_ne _ _ (by omega), ht₁, setReg_reg_of_ne _ _ h2]
  · rw [ht₁₀, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht₉, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht₈, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, a7]; rfl
  · rw [ht₁₀, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht₉, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht₈, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, o7]; rfl
  · -- the cost
    have hpc : ((powP rW).run t₆).cost ≤ acc rW (W : ℤ) + 1 + W * (cN W 1 + 2 * cB Z) := by
      unfold powP
      have := pc
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
      exact this
    have hcN : cN W 1 ≤ cB Z := cN_le_cB hWlt (by omega)
    have hm : W * (cN W 1 + 2 * cB Z) ≤ W * (3 * cB Z) := Nat.mul_le_mul_left _ (by omega)
    have b1 : acc rB (B : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b2 : acc 2 (B : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b3 : acc 1 (kr : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b4 : cI (kr : ℤ) 2 ≤ cB Z := cI_le_cB (by simp; omega) (by simp; omega)
    have b5 : acc 64 ((kr : ℤ) + 2) ≤ 2 * Z + 1 := acc_le' (by omega) (by omega)
    have b6 : acc rW (W : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b7 : acc 65 (W : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b8 : acc 66 (kr : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b9 : cI (kr : ℤ) 1 ≤ cB Z := cI_le_cB (by simp; omega) (by simp; omega)
    have b10 : acc 67 ((kr : ℤ) + 1) ≤ 2 * Z + 1 := acc_le' (by omega) (by omega)
    have b11 : acc 68 (1 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b12 : acc rN (nIn : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b13 : acc 69 (nIn : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b14 : acc 70 (nIn : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b15 : acc 71 (0 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp)
    have e : (16 + 3 * W) * cB Z = 16 * cB Z + W * (3 * cB Z) := by ring
    rw [e]
    omega

/-! ### C: the two constant gates -/

def emitsC (c : ℤ) : Prog :=
  .seq (.ins (.emit (.imm 3) (.imm c))) (.seq (.ins (.emit (.reg 0) (.imm 0))) (.ins (.emit (.reg 0) (.imm 0))))

def constP : Prog := .ite (.reg 3) (.seq (emitsC 0) (emitsC 1)) .skip

theorem run_emitsC (s : St) (c : ℤ) {v : ℕ} (h0 : s.reg 0 = v) :
    (emitsC c).run s = ⟨{ s with out := s.out ++ (bitsN 3 c.toNat ++ (bitsN v 0 ++ bitsN v 0)) },
      ((3 : ℤ).natAbs.size + 1 + (c.natAbs.size + 1) + (3 + 1)) +
        ((acc 0 v + ((0 : ℤ).natAbs.size + 1) + (v + 1)) + (acc 0 v + ((0 : ℤ).natAbs.size + 1) + (v + 1)))⟩ := by
  simp only [emitsC, Prog.run, Ins.run, Arg.val, Arg.cost, h0, Int.toNat_natCast, List.append_assoc]
  rfl

theorem constP_spec {Z v kr B : ℕ} {tab : ℕ → ℕ} (e : Bool) (hZ : 7 ≤ Z) (hv : v < 2 ^ Z) (s₁ : St)
    (h0 : s₁.reg 0 = v) (h3 : s₁.reg 3 = if e then 1 else 0) :
    Triple (fun s => s = s₁) constP
      (fun _ s' => s'.out = s₁.out ++ tapeOf e v kr B tab [Gt.const 0, Gt.const 1] ∧ s'.reg = s₁.reg ∧
        s'.arr = s₁.arr)
      (4 * v + 2 * cB Z) := by
  rintro s rfl
  have hB1 := cB_ge Z
  have h128 := two_pow_ge_128 hZ
  have a0 : acc 0 (v : ℤ) ≤ 0 + Z + 1 := acc_le (by norm_num) (by simp; omega)
  unfold constP
  cases e with
  | false =>
    have h3' : ¬ (Arg.reg 3).val s ≠ 0 := by simp only [Arg.val, h3]; simp
    rw [run_ite_neg _ _ _ _ h3']
    simp only [run_skip, tapeOf]
    refine ⟨⟨by simp [pure], rfl, rfl⟩, ?_⟩
    have : (Arg.reg 3).cost s ≤ 2 * Z + 1 := by
      simp only [Arg.cost, h3]; exact acc_le' (by omega) (by simp)
    simp only [pure]
    omega
  | true =>
    have h3' : (Arg.reg 3).val s ≠ 0 := by simp only [Arg.val, h3]; simp
    rw [run_ite_pos _ _ _ _ h3']
    have e1 := run_seq_eq (run_emitsC s 0 h0) (run_emitsC _ 1 (show ({ s with out := _ } : St).reg 0 = v from h0))
    rw [e1]
    have z0 : (0 : ZMod 2).val = 0 := rfl
    have z1 : (1 : ZMod 2).val = 1 := rfl
    refine ⟨⟨?_, rfl, rfl⟩, ?_⟩
    · simp only [tapeOf, ite_true, List.map_cons, List.map_nil, Gt.reloc, List.flatMap_cons, List.flatMap_nil,
        Kill.gateBits, ProductSerial.fields, z0, z1, List.append_nil, List.append_assoc]
      rfl
    · have : (Arg.reg 3).cost s ≤ 2 * Z + 1 := by
        simp only [Arg.cost, h3]; exact acc_le' (by omega) (by simp; omega)
      dsimp only
      have i3 : (3 : ℤ).natAbs.size + 1 = 3 := by decide
      have i0 : (0 : ℤ).natAbs.size + 1 = 1 := by decide
      have i1 : (1 : ℤ).natAbs.size + 1 = 2 := by decide
      omega

/-! ### O: the output wire and the new base -/

def relP (rO : ℕ) : Prog :=
  .ite (.reg 12) (.ins (.mov (.reg rO) (.idx 0 11)))
    (.seq (.ins (.op .sub (.reg 13) (.reg 11) (.reg 1))) (.ins (.op .add (.reg rO) (.reg 13) (.reg 2))))

theorem relP_spec {Z x kr B : ℕ} {tab : ℕ → ℕ} {rO : ℕ} (hZ : 7 ≤ Z) (hx : x < 2 ^ Z) (hkr : kr < 2 ^ Z)
    (hB : x - kr + B < 2 ^ Z) (hBZ : B < 2 ^ Z) (htab : x < kr → tab x < 2 ^ Z) (hrO : 16 ≤ rO ∧ rO < 44) (t : St)
    (h12 : t.reg 12 = if x < kr then 1 else 0) (h11 : t.reg 11 = x) (h1 : t.reg 1 = kr) (h2 : t.reg 2 = B)
    (h0 : x < kr → t.arr 0 x = tab x) :
    Triple (fun s => s = t) (relP rO)
      (fun _ s' => s'.reg rO = (relocS tab kr B x : ℕ) ∧ (∀ r, r ≠ rO → r ≠ 13 → s'.reg r = t.reg r) ∧
        s'.arr = t.arr ∧ s'.out = t.out)
      (6 * cB Z) := by
  rintro s rfl
  have h128 := two_pow_ge_128 hZ
  have hB1 := cB_ge Z
  unfold relP
  by_cases hxk : x < kr
  · have hc : (Arg.reg 12).val s ≠ 0 := by simp only [Arg.val, h12, hxk, ↓reduceIte]; norm_num
    rw [run_ite_pos _ _ _ _ hc, run_movR]
    have hv : (Arg.idx 0 11).val s = tab x := by simp only [Arg.val, h11, Int.toNat_natCast, h0 hxk]
    rw [hv]
    refine ⟨⟨by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, relocS_lt hxk], fun r hr _ => setReg_reg_of_ne _ _ hr, rfl, rfl⟩, ?_⟩
    have hc12 : (Arg.reg 12).cost s ≤ 2 * Z + 1 := by
      simp only [Arg.cost, h12, hxk, ↓reduceIte]; exact acc_le' (by omega) (by simp; omega)
    have hcx : (Arg.idx 0 11).cost s ≤ 3 * (2 * Z + 1) := by
      simp only [Arg.cost, h11, Int.toNat_natCast, h0 hxk]
      have a1 : acc 11 (x : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
      have a2 : acc x (tab x : ℤ) ≤ 2 * Z + 1 := acc_le' hx (by simp; exact htab hxk)
      have a3 : Nat.size 0 = 0 := Nat.size_zero
      omega
    have a4 : acc rO (tab x : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; exact htab hxk)
    dsimp only
    omega
  · have hc : ¬ (Arg.reg 12).val s ≠ 0 := by simp only [Arg.val, h12, hxk, ↓reduceIte]; simp
    have r1 : (Prog.ins (.op .sub (.reg 13) (.reg 11) (.reg 1))).run s =
        ⟨s.setReg 13 ((x : ℤ) - kr), acc 11 x + acc 1 kr + cI x kr + acc 13 ((x : ℤ) - kr)⟩ := by
      rw [run_opR]; simp only [Arg.val, Arg.cost, Op.app, h11, h1]
    have r2 : (Prog.ins (.op .add (.reg rO) (.reg 13) (.reg 2))).run (s.setReg 13 ((x : ℤ) - kr)) =
        ⟨(s.setReg 13 ((x : ℤ) - kr)).setReg rO ((x : ℤ) - kr + B),
          acc 13 ((x : ℤ) - kr) + acc 2 B + cI ((x : ℤ) - kr) B + acc rO ((x : ℤ) - kr + B)⟩ := by
      rw [run_opR]
      simp only [Arg.val, Arg.cost, Op.app, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, setReg_reg_of_ne _ _ (show (2 : ℕ) ≠ 13 by decide), h2]
    rw [run_ite_neg _ _ _ _ hc, run_seq_eq r1 r2]
    dsimp only
    refine ⟨⟨?_, fun r hr h13 => ?_, rfl, rfl⟩, ?_⟩
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
      simp only [relocS, hxk, ↓reduceIte]
      push_cast [Nat.cast_sub (show kr ≤ x by omega)]
      ring
    · rw [setReg_reg_of_ne _ _ hr, setReg_reg_of_ne _ _ h13]
    · have hc12 : (Arg.reg 12).cost s ≤ 2 * Z + 1 := by
        simp only [Arg.cost, h12, hxk, ↓reduceIte]; exact acc_le' (by omega) (by simp)
      have a1 : acc 11 (x : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
      have a2 : acc 1 (kr : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
      have a3 : cI (x : ℤ) kr ≤ cB Z := cI_le_cB (by simp; omega) (by simp; omega)
      have a4 : acc 13 ((x : ℤ) - kr) ≤ 2 * Z + 1 := acc_le' (by omega) (by omega)
      have a5 : acc 2 (B : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
      have a6 : cI ((x : ℤ) - kr) B ≤ cB Z := cI_le_cB (by omega) (by simp; omega)
      have a7 : acc rO ((x : ℤ) - kr + B) ≤ 2 * Z + 1 := acc_le' (by omega) (by omega)
      omega

def outP (rU rO rB : ℕ) : Prog :=
  .seq (.ins (.mov (.reg 10) (.idx 2 rU))) (.seq (.ins (.op .add (.reg 10) (.reg 10) (.reg rU)))
    (.seq (.ins (.op .mul (.reg 10) (.reg 10) (.reg 65))) (.seq (.ins (.mov (.reg 11) (.idx 1 10)))
      (.seq (.ins (.op .lt (.reg 12) (.reg 11) (.reg 1))) (.seq (relP rO)
        (.seq (.ins (.op .sub (.reg 14) (.reg 64) (.reg 1))) (.ins (.op .add (.reg rB) (.reg rB) (.reg 14)))))))))

theorem outP_spec {Z uo vu W x kr B kf : ℕ} {tab : ℕ → ℕ} {rU rO rB : ℕ} (hZ : 7 ≤ Z)
    (huo : uo < 2 ^ Z) (hvu : vu < 2 ^ Z) (hvW : vu * W < 2 ^ Z) (hW : W < 2 ^ Z) (hxk : x < kf) (hkr : kr ≤ kf)
    (hBk : B + kf < 2 ^ Z) (htab : x < kr → tab x < 2 ^ Z)
    (hrU : 16 ≤ rU ∧ rU < 44) (hrO : 16 ≤ rO ∧ rO < 44) (hrB : 16 ≤ rB ∧ rB < 44) (hOB : rO ≠ rB)
    (s₁ : St) (hU : s₁.reg rU = uo) (h2a : s₁.arr 2 uo = (vu : ℤ) - uo) (h65 : s₁.reg 65 = W)
    (h1a : s₁.arr 1 (vu * W) = x) (h1 : s₁.reg 1 = kr) (h2 : s₁.reg 2 = B) (h0a : x < kr → s₁.arr 0 x = tab x)
    (h64 : s₁.reg 64 = kf) (hsB : s₁.reg rB = B) :
    Triple (fun s => s = s₁) (outP rU rO rB)
      (fun _ s' => s'.reg rO = (relocS tab kr B x : ℕ) ∧ s'.reg rB = ((B + (kf - kr) : ℕ) : ℤ) ∧
        (∀ r, r ≠ rO → r ≠ rB → (r < 10 ∨ 15 ≤ r) → s'.reg r = s₁.reg r) ∧ s'.arr = s₁.arr ∧ s'.out = s₁.out)
      (30 * cB Z) := by
  rintro s rfl
  have h128 := two_pow_ge_128 hZ
  have hB1 := cB_ge Z
  set t₁ := s.setReg 10 ((vu : ℤ) - uo) with ht₁
  set t₂ := t₁.setReg 10 (vu : ℤ) with ht₂
  set t₃ := t₂.setReg 10 ((vu * W : ℕ) : ℤ) with ht₃
  set t₄ := t₃.setReg 11 (x : ℤ) with ht₄
  set t₅ := t₄.setReg 12 (if x < kr then 1 else 0) with ht₅
  have r1 : (Prog.ins (.mov (.reg 10) (.idx 2 rU))).run s =
      ⟨t₁, (acc rU uo + (Nat.size 2 + acc uo ((vu : ℤ) - uo))) + acc 10 ((vu : ℤ) - uo)⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, hU, Int.toNat_natCast, h2a, ht₁]
  have q1 : t₁.reg rU = uo := by rw [ht₁, setReg_reg_of_ne _ _ (by omega), hU]
  have p1 : t₁.reg 10 = (vu : ℤ) - uo := by rw [ht₁, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  have r2 : (Prog.ins (.op .add (.reg 10) (.reg 10) (.reg rU))).run t₁ =
      ⟨t₂, acc 10 ((vu : ℤ) - uo) + acc rU uo + cI ((vu : ℤ) - uo) uo + acc 10 (vu : ℤ)⟩ := by
    rw [run_opR]; simp only [Arg.val, Arg.cost, Op.app, p1, q1, sub_add_cancel, ht₂]
  have q2 : t₂.reg 65 = W := by
    rw [ht₂, setReg_reg_of_ne _ _ (by decide), ht₁, setReg_reg_of_ne _ _ (by decide), h65]
  have p2 : t₂.reg 10 = (vu : ℤ) := by rw [ht₂, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  have r3 : (Prog.ins (.op .mul (.reg 10) (.reg 10) (.reg 65))).run t₂ =
      ⟨t₃, acc 10 (vu : ℤ) + acc 65 W + cI (vu : ℤ) W + acc 10 ((vu * W : ℕ) : ℤ)⟩ := by
    rw [run_opR]; simp only [Arg.val, Arg.cost, Op.app, p2, q2, ht₃, Nat.cast_mul]
  have q3 : t₃.arr 1 (vu * W) = x := h1a
  have p3 : t₃.reg 10 = ((vu * W : ℕ) : ℤ) := by rw [ht₃, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  have r4 : (Prog.ins (.mov (.reg 11) (.idx 1 10))).run t₃ =
      ⟨t₄, (acc 10 ((vu * W : ℕ) : ℤ) + (Nat.size 1 + acc (vu * W) (x : ℤ))) + acc 11 (x : ℤ)⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, p3, Int.toNat_natCast, q3, ht₄]
  have q4 : t₄.reg 1 = kr := by
    rw [ht₄, setReg_reg_of_ne _ _ (by decide), ht₃, setReg_reg_of_ne _ _ (by decide), ht₂,
      setReg_reg_of_ne _ _ (by decide), ht₁, setReg_reg_of_ne _ _ (by decide), h1]
  have hif : Op.app .lt (x : ℤ) (kr : ℤ) = if x < kr then 1 else 0 := by
    simp only [Op.app, Nat.cast_lt]
  have p4 : t₄.reg 11 = (x : ℤ) := by rw [ht₄, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  have r5 : (Prog.ins (.op .lt (.reg 12) (.reg 11) (.reg 1))).run t₄ =
      ⟨t₅, acc 11 (x : ℤ) + acc 1 kr + cI (x : ℤ) kr + acc 12 (if x < kr then 1 else 0)⟩ := by
    rw [run_opR]; simp only [Arg.val, Arg.cost, p4, q4, hif, ht₅]
  -- the relocation
  have q5a : t₅.reg 11 = x := by rw [ht₅, setReg_reg_of_ne _ _ (by decide), ht₄, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  have q5b : t₅.reg 1 = kr := by rw [ht₅, setReg_reg_of_ne _ _ (by decide), q4]
  have q5c : t₅.reg 2 = B := by
    rw [ht₅, setReg_reg_of_ne _ _ (by decide), ht₄, setReg_reg_of_ne _ _ (by decide), ht₃,
      setReg_reg_of_ne _ _ (by decide), ht₂, setReg_reg_of_ne _ _ (by decide), ht₁, setReg_reg_of_ne _ _ (by decide), h2]
  have q5d : x < kr → t₅.arr 0 x = tab x := h0a
  obtain ⟨⟨g1, g2, g3, g4⟩, g5⟩ := relP_spec (rO := rO) hZ (by omega) (by omega) (by omega) (by omega) htab hrO t₅
    (by rw [ht₅, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]) q5a q5b q5c q5d t₅ rfl
  set t₆ := ((relP rO).run t₅).val with ht₆
  have r6 : (relP rO).run t₅ = ⟨t₆, ((relP rO).run t₅).cost⟩ := rfl
  have q6a : t₆.reg 64 = kf := by
    rw [g2 64 (by omega) (by decide), ht₅, setReg_reg_of_ne _ _ (by decide), ht₄, setReg_reg_of_ne _ _ (by decide),
      ht₃, setReg_reg_of_ne _ _ (by decide), ht₂, setReg_reg_of_ne _ _ (by decide), ht₁,
      setReg_reg_of_ne _ _ (by decide), h64]
  have q6b : t₆.reg 1 = kr := by rw [g2 1 (by omega) (by decide), q5b]
  set t₇ := t₆.setReg 14 ((kf : ℤ) - kr) with ht₇
  have r7 : (Prog.ins (.op .sub (.reg 14) (.reg 64) (.reg 1))).run t₆ =
      ⟨t₇, acc 64 kf + acc 1 kr + cI kf kr + acc 14 ((kf : ℤ) - kr)⟩ := by
    rw [run_opR]; simp only [Arg.val, Arg.cost, Op.app, q6a, q6b, ht₇]
  have q7 : t₇.reg rB = B := by
    rw [ht₇, setReg_reg_of_ne _ _ (by omega), g2 rB (Ne.symm hOB) (by omega), ht₅, setReg_reg_of_ne _ _ (by omega),
      ht₄, setReg_reg_of_ne _ _ (by omega), ht₃, setReg_reg_of_ne _ _ (by omega), ht₂,
      setReg_reg_of_ne _ _ (by omega), ht₁, setReg_reg_of_ne _ _ (by omega), hsB]
  have p7 : t₇.reg 14 = (kf : ℤ) - kr := by rw [ht₇, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  set t₈ := t₇.setReg rB ((B : ℤ) + ((kf : ℤ) - kr)) with ht₈
  have r8 : (Prog.ins (.op .add (.reg rB) (.reg rB) (.reg 14))).run t₇ =
      ⟨t₈, acc rB B + acc 14 ((kf : ℤ) - kr) + cI B ((kf : ℤ) - kr) + acc rB ((B : ℤ) + ((kf : ℤ) - kr))⟩ := by
    rw [run_opR]
    simp only [Arg.val, Arg.cost, Op.app, q7, p7, ht₈]
  have eAll : (outP rU rO rB).run s = ⟨t₈, _⟩ :=
    run_seq_eq r1 (run_seq_eq r2 (run_seq_eq r3 (run_seq_eq r4 (run_seq_eq r5 (run_seq_eq r6 (run_seq_eq r7 r8))))))
  rw [eAll]
  dsimp only
  refine ⟨⟨?_, ?_, fun r hO hB' hr => ?_, ?_, ?_⟩, ?_⟩
  · rw [ht₈, setReg_reg_of_ne _ _ hOB, ht₇, setReg_reg_of_ne _ _ (by omega), g1]
  · rw [ht₈, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; push_cast [Nat.cast_sub hkr]; ring
  · rw [ht₈, setReg_reg_of_ne _ _ hB', ht₇, setReg_reg_of_ne _ _ (by omega), g2 r hO (by omega), ht₅,
      setReg_reg_of_ne _ _ (by omega), ht₄, setReg_reg_of_ne _ _ (by omega), ht₃, setReg_reg_of_ne _ _ (by omega),
      ht₂, setReg_reg_of_ne _ _ (by omega), ht₁, setReg_reg_of_ne _ _ (by omega)]
  · rw [ht₈, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht₇, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, g3]; rfl
  · rw [ht₈, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht₇, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, g4]; rfl
  · have s2 : Nat.size 2 ≤ 2 := Nat.size_le.2 (by norm_num)
    have s1 : Nat.size 1 ≤ 1 := Nat.size_le.2 (by norm_num)
    have b1 : acc rU (uo : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b2 : acc uo ((vu : ℤ) - uo) ≤ 2 * Z + 1 := acc_le' huo (by omega)
    have b3 : acc 10 ((vu : ℤ) - uo) ≤ 2 * Z + 1 := acc_le' (by omega) (by omega)
    have b4 : cI ((vu : ℤ) - uo) uo ≤ cB Z := cI_le_cB (by omega) (by simp; omega)
    have b5 : acc 10 (vu : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b6 : acc 65 (W : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b7 : cI (vu : ℤ) W ≤ cB Z := cI_le_cB (by simp; omega) (by simp; omega)
    have b8 : acc 10 ((vu * W : ℕ) : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b9 : acc (vu * W) (x : ℤ) ≤ 2 * Z + 1 := acc_le' hvW (by simp; omega)
    have b10 : acc 11 (x : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b11 : acc 1 (kr : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b12 : cI (x : ℤ) kr ≤ cB Z := cI_le_cB (by simp; omega) (by simp; omega)
    have b13 : acc 12 (if x < kr then (1 : ℤ) else 0) ≤ 2 * Z + 1 :=
      acc_le' (by omega) (by split_ifs <;> simp; omega)
    have b14 : acc 64 (kf : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b15 : cI (kf : ℤ) kr ≤ cB Z := cI_le_cB (by simp; omega) (by simp; omega)
    have b16 : acc 14 ((kf : ℤ) - kr) ≤ 2 * Z + 1 := acc_le' (by omega) (by omega)
    have b17 : acc rB (B : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b18 : cI (B : ℤ) ((kf : ℤ) - kr) ≤ cB Z := cI_le_cB (by simp; omega) (by omega)
    have b19 : acc rB ((B : ℤ) + ((kf : ℤ) - kr)) ≤ 2 * Z + 1 := acc_le' (by omega) (by omega)
    omega

end W1k

end IBC

end LinearQuerySynthesis

