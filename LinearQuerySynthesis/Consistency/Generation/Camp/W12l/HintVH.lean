import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.RootM
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.DefsVH
import LinearQuerySynthesis.Consistency.Generation.Camp.W1w.B3

set_option autoImplicit false

/-!
# The width hints in the machine (H variant)

* `tailP m d`, **`tailP_spec`**: from `n, p` in registers `16, 17` and `zw` in register `41`, registers
  `42, 43:= m · zw, max (m · zw) (d · Tb)` (`Tb = 2000 (n + p + 1)`), registers other than `42, 43, 44`, the
  arrays and the tape kept, within `12 cB Z`;
* `SetupFor`, **`setupH_spec`**: setup followed by the index-width program (`ZwProg`) and `tailP`, which also
  leaves the width hints `Z = m · Zw`, `Zb = max Z (d · Tb)` in registers `42, 43`;
* `FirstStmtVW`, `StageStmtVW`, **`first_wrap`**, **`stage_wrap`**: B2VH, B4VH preceded by `loadH`
  (registers `4, 5:= 42, 43`), so that a pass needs the hints only in the persistent registers `42, 43`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 W1v

/-! ### The tail: the two hints from `Zw` -/

/-- `42 := 41 · m`, `43 := (16 + 17 + 1) · 2000 d`, `44 := 43 ∸ 42`, `43 := 42 + 44`. -/
def tailP (m d : ℕ) : Prog :=
  .seq (.ins (.op .mul (.reg 42) (.reg 41) (.imm m)))
    (.seq (.ins (.op .add (.reg 43) (.reg 16) (.reg 17)))
      (.seq (.ins (.op .add (.reg 43) (.reg 43) (.imm 1)))
        (.seq (.ins (.op .mul (.reg 43) (.reg 43) (.imm ((2000 * d : ℕ) : ℤ))))
          (.seq (.ins (.op .monus (.reg 44) (.reg 43) (.reg 42)))
            (.ins (.op .add (.reg 43) (.reg 42) (.reg 44)))))))

theorem tailP_spec {Z m d n p zw : ℕ} (hm1 : 1 ≤ m) (hm : m * zw < 2 ^ Z)
    (hd : d * (2000 * (n + p + 1)) < 2 ^ Z) (hnp : n + p + 1 < 2 ^ Z) (h64 : 64 < 2 ^ Z) (hmZ : m < 2 ^ Z)
    (hdZ : 2000 * d < 2 ^ Z) (s : St) (h16 : s.reg 16 = n) (h17 : s.reg 17 = p) (h41 : s.reg 41 = zw) :
    ((tailP m d).run s).val =
      ((((((s.setReg 42 ((m * zw : ℕ) : ℤ)).setReg 43 ((n + p : ℕ) : ℤ)).setReg 43 ((n + p + 1 : ℕ) : ℤ)).setReg 43
        (((n + p + 1) * (2000 * d) : ℕ) : ℤ)).setReg 44 (((n + p + 1) * (2000 * d) - m * zw : ℕ) : ℤ)).setReg 43
          ((m * zw + ((n + p + 1) * (2000 * d) - m * zw) : ℕ) : ℤ)) ∧
      ((tailP m d).run s).cost ≤ 12 * cB Z := by
  have hz : zw ≤ m * zw := Nat.le_mul_of_pos_left _ hm1
  have hdd : (n + p + 1) * (2000 * d) = d * (2000 * (n + p + 1)) := by ring
  -- the six instructions
  let Q1 : St → Prop := fun t => t.reg 16 = n ∧ t.reg 17 = p ∧ t.reg 41 = zw
  have t1 : Triple Q1 (.ins (.op .mul (.reg 42) (.reg 41) (.imm m)))
      (fun t t' => t' = t.setReg 42 ((m * zw : ℕ) : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_opI .mul 42 41 Z m (by omega) (by omega) (natAbs_lt (x := m) hmZ))
      (fun t ht => ⟨by rw [ht.2.2]; exact natAbs_lt (by omega), by
        rw [ht.2.2, _root_.LinearQuerySynthesis.IBC.W1z.cast_mul, Nat.mul_comm]; exact natAbs_lt hm⟩)
      (fun t t' ht h => by rw [h, ht.2.2, _root_.LinearQuerySynthesis.IBC.W1z.cast_mul, Nat.mul_comm]) le_rfl
  let Q2 : St → Prop := fun t => t.reg 16 = n ∧ t.reg 17 = p ∧ t.reg 42 = ((m * zw : ℕ) : ℤ)
  have t2 : Triple Q2 (.ins (.op .add (.reg 43) (.reg 16) (.reg 17)))
      (fun t t' => t' = t.setReg 43 ((n + p : ℕ) : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_opR .add 43 16 17 Z (by omega) (by omega) (by omega))
      (fun t ht => ⟨by rw [ht.1]; exact natAbs_lt (by omega), by rw [ht.2.1]; exact natAbs_lt (by omega), by
        rw [ht.1, ht.2.1, _root_.LinearQuerySynthesis.IBC.W1z.cast_add]; exact natAbs_lt (by omega)⟩)
      (fun t t' ht h => by rw [h, ht.1, ht.2.1, _root_.LinearQuerySynthesis.IBC.W1z.cast_add]) le_rfl
  let Q3 : St → Prop := fun t => t.reg 43 = ((n + p : ℕ) : ℤ) ∧ t.reg 42 = ((m * zw : ℕ) : ℤ)
  have e1 : Op.app .add (((n + p : ℕ) : ℤ)) (1 : ℤ) = ((n + p + 1 : ℕ) : ℤ) := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, _root_.LinearQuerySynthesis.IBC.W1z.cast_add]
  have t3 : Triple Q3 (.ins (.op .add (.reg 43) (.reg 43) (.imm 1)))
      (fun t t' => t' = t.setReg 43 ((n + p + 1 : ℕ) : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_opI .add 43 43 Z 1 (by omega) (by omega) (natAbs_lt (x := 1) (by omega)))
      (fun t ht => ⟨by rw [ht.1]; exact natAbs_lt (by omega), by
        rw [ht.1, e1]; exact natAbs_lt (by omega)⟩)
      (fun t t' ht h => by rw [h, ht.1, e1]) le_rfl
  let Q4 : St → Prop := fun t => t.reg 43 = ((n + p + 1 : ℕ) : ℤ) ∧ t.reg 42 = ((m * zw : ℕ) : ℤ)
  have t4 : Triple Q4 (.ins (.op .mul (.reg 43) (.reg 43) (.imm ((2000 * d : ℕ) : ℤ))))
      (fun t t' => t' = t.setReg 43 (((n + p + 1) * (2000 * d) : ℕ) : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_opI .mul 43 43 Z ((2000 * d : ℕ) : ℤ) (by omega) (by omega) (natAbs_lt hdZ))
      (fun t ht => ⟨by rw [ht.1]; exact natAbs_lt (by omega), by
        rw [ht.1, _root_.LinearQuerySynthesis.IBC.W1z.cast_mul]; exact natAbs_lt (by omega)⟩)
      (fun t t' ht h => by rw [h, ht.1, _root_.LinearQuerySynthesis.IBC.W1z.cast_mul]) le_rfl
  let Q5 : St → Prop := fun t => t.reg 43 = (((n + p + 1) * (2000 * d) : ℕ) : ℤ) ∧ t.reg 42 = ((m * zw : ℕ) : ℤ)
  have t5 : Triple Q5 (.ins (.op .monus (.reg 44) (.reg 43) (.reg 42)))
      (fun t t' => t' = t.setReg 44 (((n + p + 1) * (2000 * d) - m * zw : ℕ) : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_opR .monus 44 43 42 Z (by omega) (by omega) (by omega))
      (fun t ht => ⟨by rw [ht.1]; exact natAbs_lt (by omega), by rw [ht.2]; exact natAbs_lt hm, by
        rw [ht.1, ht.2, _root_.LinearQuerySynthesis.IBC.W1z.monus_nat]; exact natAbs_lt (by omega)⟩)
      (fun t t' ht h => by rw [h, ht.1, ht.2, _root_.LinearQuerySynthesis.IBC.W1z.monus_nat]) le_rfl
  let Q6 : St → Prop := fun t => t.reg 42 = ((m * zw : ℕ) : ℤ) ∧
    t.reg 44 = (((n + p + 1) * (2000 * d) - m * zw : ℕ) : ℤ)
  have t6 : Triple Q6 (.ins (.op .add (.reg 43) (.reg 42) (.reg 44)))
      (fun t t' => t' = t.setReg 43 ((m * zw + ((n + p + 1) * (2000 * d) - m * zw) : ℕ) : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_opR .add 43 42 44 Z (by omega) (by omega) (by omega))
      (fun t ht => ⟨by rw [ht.1]; exact natAbs_lt hm, by rw [ht.2]; exact natAbs_lt (by omega), by
        rw [ht.1, ht.2, _root_.LinearQuerySynthesis.IBC.W1z.cast_add]; exact natAbs_lt (by omega)⟩)
      (fun t t' ht h => by rw [h, ht.1, ht.2, _root_.LinearQuerySynthesis.IBC.W1z.cast_add]) le_rfl
  have h := Triple.seqEq t1 (pre₂ := Q2)
    (fun t ht => ⟨by rw [setReg_ne _ _ (by omega)]; exact ht.1, by rw [setReg_ne _ _ (by omega)]; exact ht.2.1,
      by rw [setReg_eq]⟩)
    (Triple.seqEq t2 (pre₂ := Q3) (fun t ht => ⟨by rw [setReg_eq], by rw [setReg_ne _ _ (by omega)]; exact ht.2.2⟩)
    (Triple.seqEq t3 (pre₂ := Q4) (fun t ht => ⟨by rw [setReg_eq], by rw [setReg_ne _ _ (by omega)]; exact ht.2⟩)
    (Triple.seqEq t4 (pre₂ := Q5) (fun t ht => ⟨by rw [setReg_eq], by rw [setReg_ne _ _ (by omega)]; exact ht.2⟩)
    (Triple.seqEq t5 (pre₂ := Q6) (fun t ht => ⟨by rw [setReg_ne _ _ (by omega)]; exact ht.2, by rw [setReg_eq]⟩)
      t6))))
  obtain ⟨e, c⟩ := h s ⟨h16, h17, h41⟩
  exact ⟨e, by unfold tailP; omega⟩

/-- The value of `max` in the tail. -/
theorem tail_max (a b : ℕ) : a + (b - a) = max a b := by omega


/-! ### The setup with the width hints -/

/-- The body of `SetupStmtV` for a program `P`, constants `K`, `c₀`. -/
def SetupFor (Bd : ℕ → ℕ → ℕ) (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData) (P : Prog)
    (K c₀ : ℕ) : Prop :=
  ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin → ∀ Z, c₀ ≤ Z → n + p < 2 ^ Z →
    (∀ j < 5, (Dc.tC j).Lt (Dc.EC n p Uin) [] Z) →
    (∀ j < 4, ∀ r < 3, ((Ds j).tN r).Lt ((Ds j).EN n p Uin) [] Z) →
    Triple (fun s => s = St.init (inU n p Uin)) P
      (fun _ s' => Base T SS Ds n p Uin s' ∧ (∀ i, s'.arr 2 i = 0) ∧
        (∀ A, Lay.gB T Lay.kL0 ≤ A → A < Lay.aL T → ∀ i, s'.arr A i = 0) ∧ s'.out = [])
      (K * Bd n p * cB (Lay.Zlay T) + K * cB Z)

theorem SetupStmtV_iff {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {Dc : CData} :
    SetupStmtV Bd T SS Ds Dc ↔ ∃ (P : Prog) (K c₀ : ℕ), SetupFor Bd T SS Ds Dc P K c₀ := Iff.rfl

/-- The body of `ZwProg` for a program `P` and constant `K`. -/
def ZwFor (Zw : ℕ → ℕ → ℕ) (P : Prog) (K : ℕ) : Prop :=
  ∀ (n p Z : ℕ), 64 ≤ Z → 4 * (n + p + 64) < 2 ^ Z → Zw n p < 2 ^ Z →
    Triple (fun s => s.reg Lay.rn = n ∧ s.reg Lay.rp = p) P
      (fun s s' => s'.reg Lay.rV = (Zw n p : ℤ) ∧
        (∀ j, (j = 0 ∨ j = 3 ∨ (16 ≤ j ∧ j < 40)) → s'.reg j = s.reg j) ∧ (∀ A, s'.arr A = s.arr A) ∧
        s'.out = s.out)
      (K * (n + p + 1) * cB Z)

theorem ZwProg_iff {Zw : ℕ → ℕ → ℕ} : ZwProg Zw ↔ ∃ (P : Prog) (K : ℕ), ZwFor Zw P K := Iff.rfl

/-- **The setup with the width hints**: B1V's setup, the index-width program and `tailP m d` leave the
persistent state of B1V and `42, 43 = m · Zw, max (m · Zw) (d · Tb)`. -/
theorem setupH_spec {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {Dc : CData}
    {Zw : ℕ → ℕ → ℕ} {P1 PZ : Prog} {K1 c1 KZ : ℕ} (hP1 : SetupFor Bd T SS Ds Dc P1 K1 c1)
    (hPZ : ZwFor Zw PZ KZ) (m d : ℕ) (hm1 : 1 ≤ m) :
    ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin → ∀ Z, c1 + 64 ≤ Z → n + p + 1 < 2 ^ Z →
    4 * (n + p + 64) < 2 ^ Z → m * Zw n p < 2 ^ Z → d * Prm.Tb n p < 2 ^ Z → m < 2 ^ Z → 2000 * d < 2 ^ Z →
    (∀ j < 5, (Dc.tC j).Lt (Dc.EC n p Uin) [] Z) →
    (∀ j < 4, ∀ r < 3, ((Ds j).tN r).Lt ((Ds j).EN n p Uin) [] Z) →
    Triple (fun s => s = St.init (inU n p Uin)) (.seq P1 (.seq PZ (tailP m d)))
      (fun _ s' => Base T SS Ds n p Uin s' ∧ (∀ i, s'.arr 2 i = 0) ∧
        (∀ A, Lay.gB T Lay.kL0 ≤ A → A < Lay.aL T → ∀ i, s'.arr A i = 0) ∧ s'.out = [] ∧
        s'.reg 42 = ((m * Zw n p : ℕ) : ℤ) ∧ s'.reg 43 = ((max (m * Zw n p) (d * Prm.Tb n p) : ℕ) : ℤ))
      ((K1 + KZ + 13) * Bd n p * cB (Lay.Zlay T) + (K1 + KZ + 13) * (n + p + 1) * cB Z) := by
  intro n p Uin hA Z hZ hnp h4np hmZ hdT hm h2d hLC hLS s hs
  have hZ2 : Z < 2 ^ Z := Nat.lt_two_pow_self
  obtain ⟨⟨u1B, u1z, u1L, u1o⟩, k1⟩ := hP1 n p Uin hA Z (by omega) (by omega) hLC hLS s hs
  set s1 := (P1.run s).val with hs1
  have hzw : Zw n p ≤ m * Zw n p := Nat.le_mul_of_pos_left _ hm1
  obtain ⟨⟨z1, z2, z3, z4⟩, kz⟩ := hPZ n p Z (by omega) h4np (by omega) s1 ⟨u1B.1, u1B.2.1⟩
  set s2 := (PZ.run s1).val with hs2
  have h16 : s2.reg 16 = n := by rw [z2 16 (by omega)]; exact u1B.1
  have h17 : s2.reg 17 = p := by rw [z2 17 (by omega)]; exact u1B.2.1
  have hTb : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  obtain ⟨e3, k3⟩ := tailP_spec (Z := Z) (m := m) (d := d) (n := n) (p := p) (zw := Zw n p) hm1 hmZ
    (by rw [← hTb]; exact hdT) hnp (by omega) hm h2d s2 h16 h17 z1
  rw [run_seq_val, run_seq_val, run_seq_cost, run_seq_cost, ← hs1, ← hs2, e3]
  have r3 : ∀ j, j ≠ 42 → j ≠ 43 → j ≠ 44 → ∀ t : St,
      ((((((t.setReg 42 ((m * Zw n p : ℕ) : ℤ)).setReg 43 ((n + p : ℕ) : ℤ)).setReg 43 ((n + p + 1 : ℕ) : ℤ)).setReg 43
        (((n + p + 1) * (2000 * d) : ℕ) : ℤ)).setReg 44 (((n + p + 1) * (2000 * d) - m * Zw n p : ℕ) : ℤ)).setReg 43
          ((m * Zw n p + ((n + p + 1) * (2000 * d) - m * Zw n p) : ℕ) : ℤ)).reg j = t.reg j :=
    fun j a b c t => by
      rw [setReg_ne _ _ b, setReg_ne _ _ c, setReg_ne _ _ b, setReg_ne _ _ b, setReg_ne _ _ b, setReg_ne _ _ a]
  refine ⟨⟨Base_congr u1B (fun r hr => by
      rw [r3 r (by unfold BReg at hr; omega) (by unfold BReg at hr; omega) (by unfold BReg at hr; omega),
        z2 r (by unfold BReg at hr; omega)]) (fun A _ _ => by simp only [W1v.setReg_arr]; rw [z3]),
    fun i => by simp only [W1v.setReg_arr]; rw [z3]; exact u1z i,
    fun A h1 h2 i => by simp only [W1v.setReg_arr]; rw [z3]; exact u1L A h1 h2 i,
    by simp only [W1v.setReg_out]; rw [z4]; exact u1o, ?_, ?_⟩, ?_⟩
  · rw [setReg_ne _ _ (by omega), setReg_ne _ _ (by omega), setReg_ne _ _ (by omega), setReg_ne _ _ (by omega),
      setReg_ne _ _ (by omega), setReg_eq]
  · rw [setReg_eq]
    congr 1
    rw [hTb, tail_max]
    congr 1
    ring
  · have hB := cB_ge Z
    have hz : cB Z ≤ (n + p + 1) * cB Z := Nat.le_mul_of_pos_left _ (by omega)
    have e : (K1 + KZ + 13) * (n + p + 1) * cB Z = K1 * ((n + p + 1) * cB Z) + KZ * (n + p + 1) * cB Z +
        13 * ((n + p + 1) * cB Z) := by ring
    have e' : (K1 + KZ + 13) * Bd n p * cB (Lay.Zlay T) = K1 * Bd n p * cB (Lay.Zlay T) +
        (KZ + 13) * Bd n p * cB (Lay.Zlay T) := by ring
    have hK1 : K1 * cB Z ≤ K1 * ((n + p + 1) * cB Z) := Nat.mul_le_mul_left _ hz
    rw [e, e']
    omega

/-! ### B2VH and B4VH after loading the hints -/

/-- **B2 reading the width hints from `42, 43`** (`FirstStmtV` with `42, 43 = Z, Zb` and `Zb < 2^Z`). -/
def FirstStmtVW (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData) (e : Bool) (gL : ℕ) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin → ∀ (Z Zb v : ℕ), c₀ ≤ Z → Z ≤ Zb →
    Zb < 2 ^ Z → v < 2 ^ Z →
    4 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + Aw n p + Lay.aL T + 64) < 2 ^ Z →
    (∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 Z Zb [] st.1) →
    ChOff (chCut n p) Z (Prm.J n) (WireP.oA n p (RS.rCh n p)) →
    Triple (fun s => s.reg 42 = Z ∧ s.reg 43 = Zb ∧ s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧
        Base T SS Ds n p Uin s ∧ (∀ i, s.arr 2 i = 0) ∧ ∀ A, gL ≤ A → A < gL + 7 * (2 + 2 * T) → ∀ i, s.arr A i = 0)
      P
      (fun s s' => EncV Lay.bF (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (fin1 n p (RS.rCh n p) Uin) s' ∧
        s'.out = s.out ++ tapeOf e v (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))
          (tab1 (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) (WireM.wordCirc n p (RS.rCh n p) Uin) ∧
        s'.reg Lay.rB = WireM.base2 n p (RS.rCh n p) Uin ∧
        Keep T (fun j => j = Lay.rB) (fun A => A = 0 ∨ A = 1 ∨ A = 2 ∨ (gL ≤ A ∧ A < gL + 7 * (2 + 2 * T))) s s')
      (stepsCostMV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (K * (v + cB Z)) Z (K * cB Zb) (firstSteps n p Uin)
          (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) +
        K * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) +
        K * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z))

theorem loadH_facts {Z Zb : ℕ} {s : St} (hZb : Zb < 2 ^ Z) (h64 : 64 < 2 ^ Z) (h42 : s.reg 42 = Z)
    (h43 : s.reg 43 = Zb) :
    (loadH.run s).val.reg 4 = Z ∧ (loadH.run s).val.reg 5 = Zb ∧
      (∀ j, j ≠ 4 → j ≠ 5 → (loadH.run s).val.reg j = s.reg j) ∧ (loadH.run s).val.arr = s.arr ∧
      (loadH.run s).val.out = s.out ∧ (loadH.run s).cost ≤ 4 * cB Z := by
  obtain ⟨e, c⟩ := loadH_spec (Z := Z) Nat.lt_two_pow_self hZb h64 s h42 h43
  rw [e]
  exact ⟨by rw [setReg_ne _ _ (by omega), setReg_eq], setReg_eq _ _ _,
    fun j a b => by rw [setReg_ne _ _ b, setReg_ne _ _ a], rfl, rfl, c⟩

theorem first_wrap {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {Dc : CData} {e : Bool} {gL : ℕ}
    (h : FirstStmtVH T SS Ds Dc e gL) : FirstStmtVW T SS Ds Dc e gL := by
  obtain ⟨P, K, c₀, hP⟩ := h
  refine ⟨.seq loadH P, K + 4, c₀, ?_⟩
  intro n p Uin hA Z Zb v hc hZb hZbl hv hZ hF1 hOff s ⟨h42, h43, h0, h3, hB, h2, hgz⟩
  obtain ⟨l4, l5, lr, la, lo, lc⟩ := loadH_facts (s := s) hZbl (by omega) h42 h43
  set s1 := (loadH.run s).val with hs1
  obtain ⟨⟨q1, q2, q3, q4⟩, qc⟩ := hP n p Uin hA Z Zb v hc hZb hv hZ hF1 hOff s1
    ⟨l4, l5, by rw [lr 0 (by omega) (by omega)]; exact h0, by rw [lr 3 (by omega) (by omega)]; exact h3,
      Base_congr hB (fun r hr => lr r (by unfold BReg at hr; omega) (by unfold BReg at hr; omega))
        (fun A _ _ => by rw [la]), fun i => by rw [la]; exact h2 i, fun A a b i => by rw [la]; exact hgz A a b i⟩
  rw [run_seq_val, run_seq_cost, ← hs1]
  refine ⟨⟨q1, by rw [q2, lo], q3, fun j hj hn => by rw [q4.1 j hj hn, lr j (by omega) (by omega)],
    fun A hA hn => by rw [q4.2 A hA hn, la]⟩, ?_⟩
  have m1 := stepsCostMV_mono (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
    (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (Zs := Z)
    (Nat.mul_le_mul_right (v + cB Z) (show K ≤ K + 4 by omega))
    (Nat.mul_le_mul_right (cB Zb) (show K ≤ K + 4 by omega)) (firstSteps n p Uin)
    (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))
  have m2 : K * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) ≤ (K + 4) * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have m3 : (K + 4) * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z) =
      K * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z) +
        4 * (((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z)) := by ring
  have m4 : cB Z ≤ ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z) :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

/-- **B4 reading the width hints from `42, 43`** (`StageStmtV` with `42, 43 = Z, Zb` and `Zb < 2^Z`). -/
def StageStmtVW (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (e : Bool) (j : ℕ) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    ∀ (Z Zb v B tp : ℕ) (tab : ℕ → ℕ), c₀ ≤ Z → Z ≤ Zb → Zb < 2 ^ Z → v < 2 ^ Z →
    4 * (((SS j).circ n p Uin).length + (SS j).sz n p Uin + B + tp + Lay.aL T + 64) < 2 ^ Z →
    (∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin, tab t < 2 ^ Z) →
    xpLtV ((Ds j).E n p Uin) Z Zb [] (Ds j).q →
    Triple (fun s => s.reg 42 = Z ∧ s.reg 43 = Zb ∧ s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧
        Base T SS Ds n p Uin s ∧ s.reg Lay.rB = B ∧ s.reg (Lay.bF + 5) = tp ∧ (∀ i, tp ≤ i → s.arr 2 i = 0) ∧
        ∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin, s.arr (Lay.aX j) t = tab t)
      P
      (fun s s' => s'.out = s.out ++ tapeOf e v ((SS j).nIn n p Uin * (SS j).W n p Uin) B tab
          ((SS j).circ n p Uin) ∧
        s'.reg Lay.rB = (B + ((SS j).circ n p Uin).length : ℕ) ∧
        s'.reg (Lay.rO j) = (relocS tab ((SS j).nIn n p Uin * (SS j).W n p Uin) B
          (((SS j).outW n p Uin).headD 0) : ℕ) ∧
        s'.reg (Lay.bF + 5) = ((SS j).nIn n p Uin + ((SS j).prog n p Uin).length : ℕ) ∧
        (∀ i, (SS j).nIn n p Uin + ((SS j).prog n p Uin).length ≤ i → s'.arr 2 i = 0) ∧
        Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j) (fun A => A = 0 ∨ A = 1 ∨ A = 2) s s')
      (stepsCostMV ((SS j).W n p Uin) ((SS j).nIn n p Uin * (SS j).W n p Uin)
          ((SS j).nIn n p Uin * (SS j).W n p Uin + 1) (K * (v + cB Z)) Z (K * cB Zb)
          [((Ds j).q, (Ds j).E n p Uin, 0)] (initS ((SS j).W n p Uin) ((SS j).nIn n p Uin)) +
        K * (tp + ((SS j).circ n p Uin).length + (SS j).sz n p Uin + 1) * (v + cB Z))

theorem stage_wrap {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {e : Bool} {j : ℕ}
    (h : StageStmtVH T SS Ds e j) : StageStmtVW T SS Ds e j := by
  obtain ⟨P, K, c₀, hP⟩ := h
  refine ⟨.seq loadH P, K + 4, c₀, ?_⟩
  intro n p Uin hA Z Zb v B tp tab hc hZb hZbl hv hbig htab hLt s ⟨h42, h43, h0, h3, hB, hrB, htp, h2, hX⟩
  obtain ⟨l4, l5, lr, la, lo, lc⟩ := loadH_facts (s := s) hZbl (by omega) h42 h43
  set s1 := (loadH.run s).val with hs1
  obtain ⟨⟨-, -, q1, q2, q3, q4, q5, q6⟩, qc⟩ := hP n p Uin hA Z Zb v B tp tab hc hZb hv hbig htab hLt s1
    ⟨l4, l5, by rw [lr 0 (by omega) (by omega)]; exact h0, by rw [lr 3 (by omega) (by omega)]; exact h3,
      Base_congr hB (fun r hr => lr r (by unfold BReg at hr; omega) (by unfold BReg at hr; omega))
        (fun A _ _ => by rw [la]),
      by rw [lr Lay.rB (by unfold Lay.rB; omega) (by unfold Lay.rB; omega)]; exact hrB,
      by rw [lr (Lay.bF + 5) (by unfold Lay.bF; omega) (by unfold Lay.bF; omega)]; exact htp,
      fun i hi => by rw [la]; exact h2 i hi, fun t ht => by rw [la]; exact hX t ht⟩
  rw [run_seq_val, run_seq_cost, ← hs1]
  refine ⟨⟨by rw [q1, lo], q2, q3, q4, q5, fun r hr hn => by rw [q6.1 r hr hn, lr r (by omega) (by omega)],
    fun A hA hn => by rw [q6.2 A hA hn, la]⟩, ?_⟩
  have m1 := stepsCostMV_mono ((SS j).W n p Uin) ((SS j).nIn n p Uin * (SS j).W n p Uin)
    ((SS j).nIn n p Uin * (SS j).W n p Uin + 1) (Zs := Z)
    (Nat.mul_le_mul_right (v + cB Z) (show K ≤ K + 4 by omega))
    (Nat.mul_le_mul_right (cB Zb) (show K ≤ K + 4 by omega)) [((Ds j).q, (Ds j).E n p Uin, 0)]
    (initS ((SS j).W n p Uin) ((SS j).nIn n p Uin))
  have m3 : (K + 4) * (tp + ((SS j).circ n p Uin).length + (SS j).sz n p Uin + 1) * (v + cB Z) =
      K * (tp + ((SS j).circ n p Uin).length + (SS j).sz n p Uin + 1) * (v + cB Z) +
        4 * ((tp + ((SS j).circ n p Uin).length + (SS j).sz n p Uin + 1) * (v + cB Z)) := by ring
  have m4 : cB Z ≤ (tp + ((SS j).circ n p Uin).length + (SS j).sz n p Uin + 1) * (v + cB Z) :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

end W12l

end IBC

end LinearQuerySynthesis

