import LinearQuerySynthesis.Consistency.Generation.W1vB.Side

set_option autoImplicit false

/-!
The level loop body (level `i`, counting down):

1. `glue1`: `60:= 60 - 1` (the level `i`), save registers `0, 1` in `44, 45`, put `n, p` in `0, 1`, `80:= i`;
2. the level loader `EnvGenLvB` at register base `80` (level `i`'s seven environments into the blocks from
   `gL`, its eight offsets into `81 … 88`);
3. `glue2`: restore `0, 1`, copy the offsets to `48 … 55` (below `bF = 64`, so the steps keep them);
4. the eight F1b steps (`lvTmpl`), each after its shift into `71` (`stepsP_spec`);
5. `advP`: `61:= 61 + inC (i + 1) + len i` (the chain offset of the next level).

`seg_spec` proves steps 1–3 in this file; `body_step` (for the full loop body against `LInv`) is proved
downstream in `W1vB/Level2.lean`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1v

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin
open W1k

/-! ### Register moves -/

/-- `d := x` for each pair `(d, x)` in turn. -/
def movsP : List (ℕ × ℕ) → Prog
  | [] => .skip
  | pr :: l => .seq (.ins (.mov (.reg pr.1) (.reg pr.2))) (movsP l)

/-- No move reads or writes a register an earlier move wrote. -/
def movOK : List (ℕ × ℕ) → Bool
  | [] => true
  | pr :: l => l.all (fun q => q.2 != pr.1 && q.1 != pr.1) && movOK l

theorem movsP_spec (Z : ℕ) : ∀ (l : List (ℕ × ℕ)) (s : St), movOK l = true →
    (∀ pr ∈ l, pr.1 < 2 ^ Z ∧ pr.2 < 2 ^ Z ∧ (s.reg pr.2).natAbs < 2 ^ Z) →
    (∀ pr ∈ l, ((movsP l).run s).val.reg pr.1 = s.reg pr.2) ∧
    (∀ j, (∀ pr ∈ l, pr.1 ≠ j) → ((movsP l).run s).val.reg j = s.reg j) ∧
    ((movsP l).run s).val.arr = s.arr ∧ ((movsP l).run s).val.out = s.out ∧
    ((movsP l).run s).cost ≤ l.length * (2 * cB Z)
  | [], s, _, _ => by simp [movsP]
  | pr :: l, s, hok, hb => by
    simp only [movOK, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨h1, h2⟩ := hok
    have hq : ∀ q ∈ l, q.2 ≠ pr.1 ∧ q.1 ≠ pr.1 := fun q hq => by
      have := h1 q hq
      simp only [bne_iff_ne, ne_eq] at this
      exact this
    obtain ⟨b1, b2, b3⟩ := hb pr (List.mem_cons_self ..)
    obtain ⟨e1, c1⟩ := tr_movR pr.1 pr.2 Z b1 b2 s b3
    set s1 := ((Prog.ins (.mov (.reg pr.1) (.reg pr.2))).run s).val with hs1
    obtain ⟨i1, i2, i3, i4, i5⟩ := movsP_spec Z l s1 h2 (fun q hq' =>
      ⟨(hb q (List.mem_cons_of_mem _ hq')).1, (hb q (List.mem_cons_of_mem _ hq')).2.1, by
        rw [e1, setReg_ne _ _ (hq q hq').1]; exact (hb q (List.mem_cons_of_mem _ hq')).2.2⟩)
    rw [movsP, run_seq_val, run_seq_cost, ← hs1]
    refine ⟨fun q hq' => ?_, fun j hj => ?_, by rw [i3, e1]; rfl, by rw [i4, e1]; rfl, ?_⟩
    · rcases List.mem_cons.1 hq' with rfl | hq'
      · rw [i2 _ (fun q hq'' => (hq q hq'').2), e1, setReg_eq]
      · rw [i1 q hq', e1, setReg_ne _ _ (hq q hq').1]
    · rw [i2 j (fun q hq' => hj q (List.mem_cons_of_mem _ hq')), e1,
        setReg_ne _ _ (Ne.symm (hj pr (List.mem_cons_self ..)))]
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem Enc_of {b W z0 z1 : ℕ} {σ : CSt} {s s' : St} (hr : ∀ j, b ≤ j → j < b + 7 → s'.reg j = s.reg j)
    (h1 : s'.arr 1 = s.arr 1) (h2 : s'.arr 2 = s.arr 2) (h : Enc b W z0 z1 σ s) : Enc b W z0 z1 σ s' := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  refine ⟨by rw [hr b le_rfl (by omega)]; exact a0, by rw [hr (b + 1) (by omega) (by omega)]; exact a1,
    by rw [hr (b + 2) (by omega) (by omega)]; exact a2, by rw [hr (b + 3) (by omega) (by omega)]; exact a3,
    by rw [hr (b + 4) (by omega) (by omega)]; exact a4, by rw [hr (b + 5) (by omega) (by omega)]; exact a5,
    by rw [hr (b + 6) (by omega) (by omega)]; exact a6, fun i hi => ⟨(a7 i hi).1, fun j hj => ?_⟩,
    fun i => by rw [h2]; exact a8 i⟩
  show s'.arr 1 _ = _
  rw [h1]; exact (a7 i hi).2 j hj

/-! ### The programs -/

/-- The F1b steps of a list of `(block, shift registers, template)`. -/
def stepsQ (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (T a : ℕ) : List (ℕ × List ℕ × RT.XP) → Prog
  | [] => .skip
  | el :: L => .seq (.seq (sumR 71 el.2.1) (P el.1 T el.2.2 64 a)) (stepsQ P T a L)

theorem stepsP_eq (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (T a : ℕ) : ∀ L : List (ℕ × List ℕ × Step),
    stepsP P T a L = stepsQ P T a (L.map fun el => (el.1, el.2.1, el.2.2.1))
  | [] => rfl
  | el :: L => by simp only [stepsP, stepsQ, List.map_cons, stepsP_eq P T a L]

/-- The eight steps of a level: blocks, shift registers (`61` the chain offset, `48 + j` the offsets), templates. -/
def lvTmpl (gL T : ℕ) : List (ℕ × List ℕ × RT.XP) :=
  [(gL, [61, 48, 51], SelT.selX), (gL + (2 + 2 * T), [61, 48], LvT.lvAdX),
    (gL + 2 * (2 + 2 * T), [61, 48, 52, 53], PhT.phX), (gL + 3 * (2 + 2 * T), [61, 48, 52], LvT.stAdX),
    (gL + 4 * (2 + 2 * T), [61, 48, 52, 54], ChT.childAX),
    (gL + 5 * (2 + 2 * T), [61, 48, 52, 54, 55], CholT.cholX),
    (gL + 4 * (2 + 2 * T), [61, 48, 52, 54], ChT.childBX), (gL + 6 * (2 + 2 * T), [61], LvT.chAdX)]

/-- The step elements of level `i` at chain offset `c`. -/
def lvEls (gL T : ℕ) (C : LvT.ChEnvs) (i c : ℕ) : List (ℕ × List ℕ × Step) :=
  [(gL, [61, 48, 51], (SelT.selX, (C.lv i).Esel, c + C.sh i + (C.lv i).nZ)),
    (gL + (2 + 2 * T), [61, 48], (LvT.lvAdX, (C.lv i).Elad, c + C.sh i)),
    (gL + 2 * (2 + 2 * T), [61, 48, 52, 53], (PhT.phX, (C.lv i).st.Eph, c + C.sh i + (C.lv i).oB + (C.lv i).st.nW)),
    (gL + 3 * (2 + 2 * T), [61, 48, 52], (LvT.stAdX, (C.lv i).st.Ead, c + C.sh i + (C.lv i).oB)),
    (gL + 4 * (2 + 2 * T), [61, 48, 52, 54], (ChT.childAX, (C.lv i).st.Ech, c + C.sh i + (C.lv i).oB + (C.lv i).st.oA)),
    (gL + 5 * (2 + 2 * T), [61, 48, 52, 54, 55],
      (CholT.cholX, (C.lv i).st.Ecl, c + C.sh i + (C.lv i).oB + (C.lv i).st.oA + (C.lv i).st.oG)),
    (gL + 4 * (2 + 2 * T), [61, 48, 52, 54], (ChT.childBX, (C.lv i).st.Ech, c + C.sh i + (C.lv i).oB + (C.lv i).st.oA)),
    (gL + 6 * (2 + 2 * T), [61], (LvT.chAdX, C.Ead i, c))]

theorem lvEls_tmpl (gL T : ℕ) (C : LvT.ChEnvs) (i c : ℕ) :
    (lvEls gL T C i c).map (fun el => (el.1, el.2.1, el.2.2.1)) = lvTmpl gL T := rfl

theorem lvEls_steps (gL T : ℕ) (C : LvT.ChEnvs) (i c : ℕ) :
    (lvEls gL T C i c).map (·.2.2) = lvSteps (C.lv i) (c + C.sh i) ++ [(LvT.chAdX, C.Ead i, c)] := rfl

/-- Level index, save `0, 1`, `n, p` into `0, 1`, loader base `80 := i`. -/
def glue1 : Prog :=
  .seq (.ins (.op .sub (.reg 60) (.reg 60) (.imm 1))) (movsP [(44, 0), (45, 1), (0, 16), (1, 17), (80, 60)])

/-- Restore `0, 1`; the offsets `81 … 88` to `48 … 55`. -/
def glue2 : Prog :=
  movsP [(0, 44), (1, 45), (48, 81), (49, 82), (50, 83), (51, 84), (52, 85), (53, 86), (54, 87), (55, 88)]

/-- The chain offset of the next level. -/
def advP : Prog := addsP 61 [49, 50]

/-- **The body of the level loop.** -/
def lvBody (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (PL : ℕ → ℕ → Prog) (T gL : ℕ) : Prog :=
  .seq (.seq glue1 (.seq (PL 80 (Lay.aL T)) glue2)) (.seq (stepsQ P T (Lay.aL T) (lvTmpl gL T)) advP)

/-! ### Glue and loader -/

/-- The level blocks zero, or holding level `i`. -/
def Blk (n p T gL i : ℕ) (s : St) : Prop :=
  (i = Prm.J n ∧ ∀ A, gL ≤ A → A < gL + 7 * (2 + 2 * T) → ∀ j, s.arr A j = 0) ∨
    (i < Prm.J n ∧ ∀ κ < 7, EnvAt s (gL + κ * (2 + 2 * T)) T (lvEnv n p i κ))

/-- The loader triple at base `80` for level `i`. -/
def LoadT (PL : ℕ → ℕ → Prog) (n p T gL Bl i : ℕ) : Prop :=
  Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ s.reg 80 = i ∧
      ((∀ A, gL ≤ A → A < gL + 7 * (2 + 2 * T) → ∀ j, s.arr A j = 0) ∨
        (i + 1 < Prm.J n ∧ ∀ κ < 7, EnvAt s (gL + κ * (2 + 2 * T)) T (lvEnv n p (i + 1) κ))))
    (PL 80 (Lay.aL T))
    (fun s s' => (∀ κ < 7, EnvAt s' (gL + κ * (2 + 2 * T)) T (lvEnv n p i κ)) ∧
      (∀ j < 8, s'.reg (80 + 1 + j) = (lvNum n p i j : ℤ)) ∧ (∀ j < 80, s'.reg j = s.reg j) ∧
      (∀ A < Lay.aL T, (A < gL ∨ gL + 7 * (2 + 2 * T) ≤ A) → s'.arr A = s.arr A) ∧ s'.out = s.out)
    Bl

/-- **Glue, loader, glue.** -/
theorem seg_spec {PL : ℕ → ℕ → Prog} {n p T gL Bl i Z v kr : ℕ} (hL : LoadT PL n p T gL Bl i)
    (hZ : 128 < 2 ^ Z) (hi : i + 1 < 2 ^ Z) (hv : v < 2 ^ Z) (hkr : kr < 2 ^ Z)
    (hn : n < 2 ^ Z) (hp : p < 2 ^ Z) (hnum : ∀ j < 8, lvNum n p i j < 2 ^ Z) :
    Triple (fun s => s.reg 60 = ((i + 1 : ℕ) : ℤ) ∧ s.reg 0 = v ∧ s.reg 1 = kr ∧ s.reg 16 = n ∧ s.reg 17 = p ∧
        Blk n p T gL (i + 1) s)
      (.seq glue1 (.seq (PL 80 (Lay.aL T)) glue2))
      (fun s s' => s'.reg 0 = v ∧ s'.reg 1 = kr ∧ s'.reg 60 = i ∧ (∀ j < 8, s'.reg (48 + j) = (lvNum n p i j : ℤ)) ∧
        (∀ j < 80, j ≠ 0 → j ≠ 1 → j ≠ 44 → j ≠ 45 → j ≠ 60 → (j < 48 ∨ 56 ≤ j) → s'.reg j = s.reg j) ∧
        (∀ κ < 7, EnvAt s' (gL + κ * (2 + 2 * T)) T (lvEnv n p i κ)) ∧
        (∀ A < Lay.aL T, (A < gL ∨ gL + 7 * (2 + 2 * T) ≤ A) → s'.arr A = s.arr A) ∧ s'.out = s.out)
      (32 * cB Z + Bl) := by
  rintro s ⟨h60, h0, h1, h16, h17, hblk⟩
  -- 60 := 60 - 1
  obtain ⟨e1, c1⟩ := tr_opI .sub 60 60 Z 1 (by omega) (by omega) (natAbs_lt (x := 1) (by omega)) s
    ⟨by rw [h60]; exact natAbs_lt hi, by
      rw [h60]; show (((i + 1 : ℕ) : ℤ) - 1).natAbs < _; omega⟩
  set s1 := ((Prog.ins (.op .sub (.reg 60) (.reg 60) (.imm 1))).run s).val with hs1
  have r1 : ∀ j, j ≠ 60 → s1.reg j = s.reg j := fun j hj => by rw [e1, setReg_ne _ _ hj]
  have r160 : s1.reg 60 = i := by
    rw [e1, setReg_eq, h60]; show ((i + 1 : ℕ) : ℤ) - 1 = i; push_cast; ring
  -- the moves of glue1
  obtain ⟨m1, m2, m3, m4, mc⟩ := movsP_spec Z [(44, 0), (45, 1), (0, 16), (1, 17), (80, 60)] s1 rfl
    (by
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by omega, by omega, ?_⟩
      · rw [r1 0 (by omega), h0]; exact natAbs_lt hv
      · rw [r1 1 (by omega), h1]; exact natAbs_lt hkr
      · rw [r1 16 (by omega), h16]; exact natAbs_lt hn
      · rw [r1 17 (by omega), h17]; exact natAbs_lt hp
      · rw [r160]; exact natAbs_lt (by omega))
  set s6 := ((movsP [(44, 0), (45, 1), (0, 16), (1, 17), (80, 60)]).run s1).val with hs6
  have r6 : ∀ j, j ≠ 44 → j ≠ 45 → j ≠ 0 → j ≠ 1 → j ≠ 80 → j ≠ 60 → s6.reg j = s.reg j := fun j a b c d f g => by
    rw [m2 j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro pr (rfl | rfl | rfl | rfl | rfl) <;>
      simp <;> omega), r1 j g]
  have r6_44 : s6.reg 44 = v := by rw [m1 (44, 0) (by simp), r1 0 (by omega), h0]
  have r6_45 : s6.reg 45 = kr := by rw [m1 (45, 1) (by simp), r1 1 (by omega), h1]
  have r6_0 : s6.reg 0 = n := by rw [m1 (0, 16) (by simp), r1 16 (by omega), h16]
  have r6_1 : s6.reg 1 = p := by rw [m1 (1, 17) (by simp), r1 17 (by omega), h17]
  have r6_80 : s6.reg 80 = i := by rw [m1 (80, 60) (by simp), r160]
  have r6_60 : s6.reg 60 = i := by
    rw [m2 60 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro pr (rfl | rfl | rfl | rfl | rfl) <;>
      simp), r160]
  have a6 : s6.arr = s.arr := by rw [m3, e1]; rfl
  have o6 : s6.out = s.out := by rw [m4, e1]; rfl
  -- the loader
  have hpre : s6.reg 0 = n ∧ s6.reg 1 = p ∧ s6.reg 80 = i ∧
      ((∀ A, gL ≤ A → A < gL + 7 * (2 + 2 * T) → ∀ j, s6.arr A j = 0) ∨
        (i + 1 < Prm.J n ∧ ∀ κ < 7, EnvAt s6 (gL + κ * (2 + 2 * T)) T (lvEnv n p (i + 1) κ))) := by
    refine ⟨r6_0, r6_1, r6_80, ?_⟩
    rw [a6]
    rcases hblk with ⟨-, hz⟩ | ⟨hlt, hE⟩
    · exact Or.inl hz
    · exact Or.inr ⟨hlt, fun κ hκ => EnvAt_of_arr (fun A _ _ => by rw [a6]) (hE κ hκ)⟩
  obtain ⟨⟨l1, l2, l3, l4, l5⟩, lc⟩ := hL s6 hpre
  set s7 := ((PL 80 (Lay.aL T)).run s6).val with hs7
  have w0 : s7.reg 81 = (lvNum n p i 0 : ℤ) := l2 0 (by omega)
  have w1 : s7.reg 82 = (lvNum n p i 1 : ℤ) := l2 1 (by omega)
  have w2 : s7.reg 83 = (lvNum n p i 2 : ℤ) := l2 2 (by omega)
  have w3 : s7.reg 84 = (lvNum n p i 3 : ℤ) := l2 3 (by omega)
  have w4 : s7.reg 85 = (lvNum n p i 4 : ℤ) := l2 4 (by omega)
  have w5 : s7.reg 86 = (lvNum n p i 5 : ℤ) := l2 5 (by omega)
  have w6 : s7.reg 87 = (lvNum n p i 6 : ℤ) := l2 6 (by omega)
  have w7 : s7.reg 88 = (lvNum n p i 7 : ℤ) := l2 7 (by omega)
  -- glue2
  obtain ⟨n1, n2, n3, n4, nc⟩ := movsP_spec Z [(0, 44), (1, 45), (48, 81), (49, 82), (50, 83), (51, 84), (52, 85),
    (53, 86), (54, 87), (55, 88)] s7 rfl
    (by
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by omega, by omega, ?_⟩
      · rw [l3 44 (by omega), r6_44]; exact natAbs_lt hv
      · rw [l3 45 (by omega), r6_45]; exact natAbs_lt hkr
      · rw [w0]; exact natAbs_lt (hnum 0 (by omega))
      · rw [w1]; exact natAbs_lt (hnum 1 (by omega))
      · rw [w2]; exact natAbs_lt (hnum 2 (by omega))
      · rw [w3]; exact natAbs_lt (hnum 3 (by omega))
      · rw [w4]; exact natAbs_lt (hnum 4 (by omega))
      · rw [w5]; exact natAbs_lt (hnum 5 (by omega))
      · rw [w6]; exact natAbs_lt (hnum 6 (by omega))
      · rw [w7]; exact natAbs_lt (hnum 7 (by omega)))
  set s8 := ((movsP [(0, 44), (1, 45), (48, 81), (49, 82), (50, 83), (51, 84), (52, 85), (53, 86), (54, 87),
    (55, 88)]).run s7).val with hs8
  have ev : ((Prog.seq glue1 (.seq (PL 80 (Lay.aL T)) glue2)).run s).val = s8 := by
    simp only [glue1, glue2, run_seq_val]
    rw [← hs1, ← hs6, ← hs7]
  have ec : ((Prog.seq glue1 (.seq (PL 80 (Lay.aL T)) glue2)).run s).cost =
      ((Prog.ins (.op .sub (.reg 60) (.reg 60) (.imm 1))).run s).cost +
        ((movsP [(44, 0), (45, 1), (0, 16), (1, 17), (80, 60)]).run s1).cost + ((PL 80 (Lay.aL T)).run s6).cost +
        ((movsP [(0, 44), (1, 45), (48, 81), (49, 82), (50, 83), (51, 84), (52, 85), (53, 86), (54, 87),
          (55, 88)]).run s7).cost := by
    simp only [glue1, glue2, run_seq_cost, run_seq_val]
    rw [← hs1, ← hs6, ← hs7]
    omega
  rw [ev, ec]
  refine ⟨⟨?_, ?_, ?_, fun j hj => ?_, fun j hj a b c d f g => ?_, fun κ hκ => ?_, fun A hA hA' => ?_, ?_⟩, ?_⟩
  · rw [n1 (0, 44) (by simp), l3 44 (by omega), r6_44]
  · rw [n1 (1, 45) (by simp), l3 45 (by omega), r6_45]
  · rw [n2 60 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro pr hpr; rcases hpr with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp), l3 60 (by omega), r6_60]
  · have q0 : s8.reg 48 = (lvNum n p i 0 : ℤ) := by rw [n1 (48, 81) (by simp)]; exact w0
    have q1 : s8.reg 49 = (lvNum n p i 1 : ℤ) := by rw [n1 (49, 82) (by simp)]; exact w1
    have q2 : s8.reg 50 = (lvNum n p i 2 : ℤ) := by rw [n1 (50, 83) (by simp)]; exact w2
    have q3 : s8.reg 51 = (lvNum n p i 3 : ℤ) := by rw [n1 (51, 84) (by simp)]; exact w3
    have q4 : s8.reg 52 = (lvNum n p i 4 : ℤ) := by rw [n1 (52, 85) (by simp)]; exact w4
    have q5 : s8.reg 53 = (lvNum n p i 5 : ℤ) := by rw [n1 (53, 86) (by simp)]; exact w5
    have q6 : s8.reg 54 = (lvNum n p i 6 : ℤ) := by rw [n1 (54, 87) (by simp)]; exact w6
    have q7 : s8.reg 55 = (lvNum n p i 7 : ℤ) := by rw [n1 (55, 88) (by simp)]; exact w7
    interval_cases j
    exacts [q0, q1, q2, q3, q4, q5, q6, q7]
  · rw [n2 j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro pr hpr; rcases hpr with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega), l3 j hj,
      r6 j c d a b (by omega) f]
  · exact EnvAt_of_arr (fun A _ _ => by rw [n3]) (l1 κ hκ)
  · rw [n3, l4 A hA hA', a6]
  · rw [n4, l5, o6]
  · have := mc; have := nc; simp only [List.length_cons, List.length_nil] at *; omega

end W1v

end IBC

end LinearQuerySynthesis
