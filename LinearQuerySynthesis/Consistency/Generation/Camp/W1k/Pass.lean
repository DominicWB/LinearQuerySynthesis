import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.F1bZSide
import LinearQuerySynthesis.Consistency.Generation.Camp.W1u.Setup
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.StageB4

set_option autoImplicit false

/-!
`pass_holds`: from the block statements B2 (first stage), B3 (the four tables) and B4 (the four later
stages) of one mode `e`, one program runs a whole pass (`PassStmt`): it writes the first stage's tape and the
four stage tapes, leaves the end base `bse 4` in `rB`, the four output wires in `rO j`, the last stage's
`t` in register `bF + 5` with array `2` zero from it on, and keeps the persistent state.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-! ### The data of a pass -/

/-- The wire base of later stage `j`. -/
noncomputable def bse (SS : ℕ → TStage) (n p : ℕ) (Uin : UM n p) : ℕ → ℕ
  | 0 => WireM.base2 n p (RS.rCh n p) Uin
  | j + 1 => bse SS n p Uin j + ((SS j).circ n p Uin).length

/-- The relocation table of later stage `j`. -/
noncomputable def tabJ (SS : ℕ → TStage) (n p : ℕ) (Uin : UM n p) (j : ℕ) : ℕ → ℕ :=
  WireM.srcW n p (RS.rCh n p) Uin ((SS j).src n p Uin) ((SS j).W n p Uin)

/-- The number of input wires of later stage `j`. -/
def krJ (SS : ℕ → TStage) (n p : ℕ) (Uin : UM n p) (j : ℕ) : ℕ := (SS j).nIn n p Uin * (SS j).W n p Uin

/-- The tape of later stage `j`. -/
noncomputable def tapeJ (SS : ℕ → TStage) (e : Bool) (v n p : ℕ) (Uin : UM n p) (j : ℕ) : List Bool :=
  tapeOf e v (krJ SS n p Uin j) (bse SS n p Uin j) (tabJ SS n p Uin j) ((SS j).circ n p Uin)

/-- The tape of the first stage. -/
noncomputable def tape1 (e : Bool) (v n p : ℕ) (Uin : UM n p) : List Bool :=
  tapeOf e v (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))
    (tab1 (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) (WireM.wordCirc n p (RS.rCh n p) Uin)

/-- The output wire of later stage `j`. -/
noncomputable def oJ (SS : ℕ → TStage) (n p : ℕ) (Uin : UM n p) (j : ℕ) : ℕ :=
  relocS (tabJ SS n p Uin j) (krJ SS n p Uin j) (bse SS n p Uin j) (((SS j).outW n p Uin).headD 0)

/-- The size of later stage `j`. -/
noncomputable def szJ (SS : ℕ → TStage) (n p : ℕ) (Uin : UM n p) (j : ℕ) : ℕ :=
  ((SS j).circ n p Uin).length + (SS j).sz n p Uin

/-- **The size of a pass.** -/
noncomputable def Nsz (SS : ℕ → TStage) (n p : ℕ) (Uin : UM n p) : ℕ :=
  WireM.base2 n p (RS.rCh n p) Uin + stH₁ n p Uin + szJ SS n p Uin 0 + szJ SS n p Uin 1 + szJ SS n p Uin 2 +
    szJ SS n p Uin 3

/-- The last stage's final `t`. -/
def tEnd (SS : ℕ → TStage) (n p : ℕ) (Uin : UM n p) : ℕ := (SS 3).nIn n p Uin + ((SS 3).prog n p Uin).length

/-- The compile cost and traffic of the first stage's steps at multiplier `m`. -/
noncomputable def fCost (n p : ℕ) (Uin : UM n p) (m : ℕ) : ℕ :=
  stepsCostM (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
    (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) m (firstSteps n p Uin)
    (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))

/-- The compile cost and traffic of later stage `j`'s step at multiplier `m`. -/
def gCost (SS : ℕ → TStage) (Ds : ℕ → SData) (n p : ℕ) (Uin : UM n p) (m j : ℕ) : ℕ :=
  stepsCostM ((SS j).W n p Uin) (krJ SS n p Uin j) (krJ SS n p Uin j + 1) m
    [((Ds j).q, (Ds j).E n p Uin, 0)] (initS ((SS j).W n p Uin) ((SS j).nIn n p Uin))

/-- The registers of the persistent state that `Base` reads. -/
def BReg (r : ℕ) : Prop := (16 ≤ r ∧ r < 23) ∨ (24 ≤ r ∧ r < 40 ∧ r % 4 ≠ 3)

/-- **The frame of a pass**: registers `0`, `3` and those of `Base` kept, and the arrays in `[8, aL T)` outside
the level blocks from `gL`. -/
def Fr (T gL : ℕ) (s s' : St) : Prop :=
  (∀ r, (r = 0 ∨ r = 3 ∨ BReg r) → s'.reg r = s.reg r) ∧
    ∀ A < Lay.aL T, 8 ≤ A → ¬ (gL ≤ A ∧ A < gL + 7 * (2 + 2 * T)) → s'.arr A = s.arr A

/-- **A pass** (mode `e`, level blocks from `gL`). -/
def PassStmt (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData) (e : Bool) (gL : ℕ) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin → ∀ (Z v : ℕ),
    c₀ * Prm.Tb n p ≤ Z → v < 2 ^ Z → 64 * (Nsz SS n p Uin + Lay.aL T + 64) < 2 ^ Z →
    Triple (fun s => s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧ Base T SS Ds n p Uin s ∧
        (∀ i, s.arr 2 i = 0) ∧ ∀ A, gL ≤ A → A < gL + 7 * (2 + 2 * T) → ∀ i, s.arr A i = 0)
      P
      (fun s s' => s'.out = s.out ++ (tape1 e v n p Uin ++ (tapeJ SS e v n p Uin 0 ++ (tapeJ SS e v n p Uin 1 ++
          (tapeJ SS e v n p Uin 2 ++ tapeJ SS e v n p Uin 3)))) ∧
        s'.reg Lay.rB = bse SS n p Uin 4 ∧ (∀ j < 4, s'.reg (Lay.rO j) = oJ SS n p Uin j) ∧
        s'.reg (Lay.bF + 5) = tEnd SS n p Uin ∧ (∀ i, tEnd SS n p Uin ≤ i → s'.arr 2 i = 0) ∧
        Base T SS Ds n p Uin s' ∧ Fr T gL s s')
      (fCost n p Uin (K * (v + cB Z)) + (gCost SS Ds n p Uin (K * (v + cB Z)) 0 +
          (gCost SS Ds n p Uin (K * (v + cB Z)) 1 + (gCost SS Ds n p Uin (K * (v + cB Z)) 2 +
            gCost SS Ds n p Uin (K * (v + cB Z)) 3))) +
        K * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) + K * (Nsz SS n p Uin + 1) * (v + cB Z))

/-! ### Helpers -/


theorem stepsCostM_le_mul (W z0 z1 : ℕ) {m m' a : ℕ} (h : m' ≤ a * m) (ha : 1 ≤ a) : ∀ (l : List Step) (σ : CSt),
    stepsCostM W z0 z1 m' l σ ≤ a * stepsCostM W z0 z1 m l σ
  | [], _ => by simp [stepsCostM]
  | st :: l, σ => by
    simp only [stepsCostM]
    have ih := stepsCostM_le_mul W z0 z1 h ha l (foldS W z0 z1 [st] σ).2
    have h1 : (RT.XP.ob st.2.1 [] st.1 + W + 1) * m' ≤ a * ((RT.XP.ob st.2.1 [] st.1 + W + 1) * m) := by
      calc (RT.XP.ob st.2.1 [] st.1 + W + 1) * m' ≤ (RT.XP.ob st.2.1 [] st.1 + W + 1) * (a * m) :=
            Nat.mul_le_mul_left _ h
        _ = a * ((RT.XP.ob st.2.1 [] st.1 + W + 1) * m) := by ring
    have h2 : (stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost ≤
        a * (stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost :=
      Nat.le_mul_of_pos_left _ ha
    rw [Nat.mul_add, Nat.mul_add]
    omega

theorem EnvAt_congr' {s s' : St} {g T : ℕ} {E : Env} (h : ∀ A, g ≤ A → A < g + 2 + 2 * T → s'.arr A = s.arr A)
    (hE : EnvAt s g T E) : EnvAt s' g T E  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1v.EnvAt_of_arr, *]

theorem gB_succ_le {T κ : ℕ} (h : κ < 15) : Lay.gB T κ + 2 + 2 * T ≤ Lay.gB T 15 := by
  unfold Lay.gB
  have : (κ + 1) * (2 + 2 * T) ≤ 15 * (2 + 2 * T) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega


/-- **The persistent state is kept** when its registers and the arrays `[8, gB T 15)` are. -/
theorem Base_congr {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {n p : ℕ} {Uin : UM n p} {s s' : St}
    (h : Base T SS Ds n p Uin s) (hr : ∀ r, BReg r → s'.reg r = s.reg r)
    (ha : ∀ A, 8 ≤ A → A < Lay.gB T 15 → s'.arr A = s.arr A) : Base T SS Ds n p Uin s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hb : ∀ κ < 15, ∀ A, Lay.gB T κ ≤ A → A < Lay.gB T κ + 2 + 2 * T → s'.arr A = s.arr A :=
    fun κ hκ A h1 h2 => ha A (le_trans (_root_.LinearQuerySynthesis.IBC.W1u.eight_le_gB T κ) h1) (lt_of_lt_of_le h2 (gB_succ_le hκ))
  refine ⟨by rw [hr _ (by unfold BReg Lay.rn; omega)]; exact h1, by rw [hr _ (by unfold BReg Lay.rp; omega)]; exact h2,
    fun j hj => by rw [hr _ (by unfold BReg Lay.rC; omega)]; exact h3 j hj,
    fun j hj => ⟨by rw [hr _ (by unfold BReg Lay.rW; omega)]; exact (h4 j hj).1,
      by rw [hr _ (by unfold BReg Lay.rN; omega)]; exact (h4 j hj).2.1,
      by rw [hr _ (by unfold BReg Lay.rU; omega)]; exact (h4 j hj).2.2⟩,
    EnvAt_congr' (hb _ (by unfold Lay.kDec; omega)) h5, EnvAt_congr' (hb _ (by unfold Lay.kAd; omega)) h6,
    fun j hj => ⟨EnvAt_congr' (hb _ (by unfold Lay.kT; omega)) (h7 j hj).1,
      EnvAt_congr' (hb _ (by unfold Lay.kS; omega)) (h7 j hj).2⟩⟩

theorem kr_le_stH (W nIn : ℕ) (xs : List XE) : nIn * W ≤ stH W nIn xs := by
  unfold stH; exact Nat.mul_le_mul (by omega) (by omega)

theorem base2_le_bse (SS : ℕ → TStage) (n p : ℕ) (Uin : UM n p) :
    ∀ j, WireM.base2 n p (RS.rCh n p) Uin ≤ bse SS n p Uin j
  | 0 => le_rfl
  | j + 1 => le_trans (base2_le_bse SS n p Uin j) (Nat.le_add_right _ _)

theorem bse_four (SS : ℕ → TStage) (n p : ℕ) (Uin : UM n p) :
    bse SS n p Uin 4 = WireM.base2 n p (RS.rCh n p) Uin + ((SS 0).circ n p Uin).length +
      ((SS 1).circ n p Uin).length + ((SS 2).circ n p Uin).length + ((SS 3).circ n p Uin).length := rfl

theorem wordCirc_le_base2 (n p : ℕ) (Uin : UM n p) :
    (WireM.wordCirc n p (RS.rCh n p) Uin).length ≤ WireM.base2 n p (RS.rCh n p) Uin := by
  have : (WireM.gates1 n p (RS.rCh n p) Uin).length = (WireM.wordCirc n p (RS.rCh n p) Uin).length := by
    simp [WireM.gates1]
  show _ ≤ _ + _
  omega

/-- **Each entry of a later stage's table is below the first stage's end base.** -/
theorem tabJ_lt {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {j n p : ℕ} {Uin : UM n p}
    (hS : SOK Bd (SS j) T (Ds j)) (hA : AddrP.Adm n p Uin) {t : ℕ} (ht : t < krJ SS n p Uin j) :
    tabJ SS n p Uin j t < WireM.base2 n p (RS.rCh n p) Uin := by
  have hW := (hS.W.choose_spec n p Uin hA).1
  have hdiv : t / (SS j).W n p Uin < (SS j).nIn n p Uin :=
    Nat.div_lt_of_lt_mul (by unfold krJ at ht; rw [Nat.mul_comm]; exact ht)
  have hWh := WireM.Wh_pos (n := n) (p := p)
  exact (WireM.c1_bit (r := RS.rCh n p) (Uin := Uin) (fun _ => 0) hA (hS.srcLt n p Uin hA _ hdiv)
    (b := min (t % (SS j).W n p Uin) (PrmB.Wh n p - 1)) (by omega)).2

/-- The output word's first wire of a stage is below the stage's end counter. -/
theorem outW_head_lt {S : TStage} {n p : ℕ} {Uin : UM n p} (hW : 1 ≤ S.W n p Uin)
    (hok : XLetsOK (S.prog n p Uin) (S.nIn n p Uin))
    (huo : S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length) :
    (S.outW n p Uin).headD 0 < S.nIn n p Uin * S.W n p Uin + (S.circ n p Uin).length := by
  obtain ⟨c, hc⟩ : ∃ c, c = cmpX (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1)
      (S.prog n p Uin) (S.nIn n p Uin * S.W n p Uin + 2) (inWords (S.W n p Uin)) id (S.nIn n p Uin)
      (S.nIn n p Uin) := ⟨_, rfl⟩
  have hcirc : (S.circ n p Uin).length = c.1.1.length + 2 := by
    show (xwcirc _ _ _).length = _
    rw [xwcirc_cmpX, hc]; simp
  have hout : S.outW n p Uin = c.1.2 (c.2.2 (S.uo n p Uin)) := by
    show xwout _ _ _ _ = _
    rw [xwout_cmpX, hc]
  have hvu : c.2.2 (S.uo n p Uin) < S.nIn n p Uin + c.2.1.length := by
    rw [hc]; exact vm_lt_of_prefix hok _ huo
  have hrows := cmpX_rows_below hW hok
  rw [← hc] at hrows
  rw [hout, hcirc]
  cases h : c.1.2 (c.2.2 (S.uo n p Uin)) with
  | nil => simp
  | cons x l =>
    have := hrows _ hvu x (by rw [h]; exact List.mem_cons_self ..)
    simp only [List.headD_cons]
    omega

/-- **The output wire of a later stage is below the next base.** -/
theorem oJ_lt {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {j n p : ℕ} {Uin : UM n p}
    (hS : SOK Bd (SS j) T (Ds j)) (hA : AddrP.Adm n p Uin) : oJ SS n p Uin j < bse SS n p Uin (j + 1) := by
  have hW := (hS.W.choose_spec n p Uin hA).1
  have hy := outW_head_lt hW (hS.ok n p Uin hA) (hS.uoLt n p Uin hA)
  have hb := base2_le_bse SS n p Uin j
  unfold oJ relocS
  show _ < bse SS n p Uin j + _
  split_ifs with h
  · have := tabJ_lt hS hA h; omega
  · unfold krJ at h ⊢; omega

/-! ### The frame of a pass -/

theorem Fr.refl (T gL : ℕ) (s : St) : Fr T gL s s := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Fr.trans {T gL : ℕ} {s s' s'' : St} (h₁ : Fr T gL s s') (h₂ : Fr T gL s' s'') : Fr T gL s s'' :=
  ⟨fun r hr => (h₂.1 r hr).trans (h₁.1 r hr), fun A hA h8 hg => (h₂.2 A hA h8 hg).trans (h₁.2 A hA h8 hg)⟩

theorem gB_mono {T κ κ' : ℕ} (h : κ ≤ κ') : Lay.gB T κ ≤ Lay.gB T κ'  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1u.gB_mono, *]

theorem Base_of_Fr {T gL : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {n p : ℕ} {Uin : UM n p} {s s' : St}
    (hgL : Lay.gB T 15 ≤ gL) (h : Base T SS Ds n p Uin s) (hf : Fr T gL s s') : Base T SS Ds n p Uin s' :=
  Base_congr h (fun r hr => hf.1 r (Or.inr (Or.inr hr)))
    (fun A h8 hA => hf.2 A (lt_of_lt_of_le hA (by unfold Lay.aL; exact gB_mono (by omega))) h8 (by omega))

theorem Fr_of_keep {T gL : ℕ} {wr ar : ℕ → Prop} {s s' : St} (hk : Keep T wr ar s s')
    (hwr : ∀ r, (r = 0 ∨ r = 3 ∨ BReg r) → ¬ wr r)
    (har : ∀ A < Lay.aL T, 8 ≤ A → ¬ (gL ≤ A ∧ A < gL + 7 * (2 + 2 * T)) → ¬ ar A) : Fr T gL s s' :=
  ⟨fun r hr => hk.1 r (by unfold BReg at hr; omega) (hwr r hr), fun A hA h8 hg => hk.2 A hA (har A hA h8 hg)⟩


/-- **A pass** from the blocks B2, B3 and B4 of one mode. -/
theorem pass_holds {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {Dc : CData} {e : Bool}
    {gL : ℕ} (hgL : Lay.gB T 15 ≤ gL) (hS : ∀ j < 4, SOK Bd (SS j) T (Ds j))
    (hF : FirstStmt T SS Ds Dc e gL) (hT : ∀ j < 4, TableStmt T SS Ds j)
    (hG : ∀ j < 4, StageStmt T SS Ds e j) : PassStmt T SS Ds Dc e gL := by
  obtain ⟨P2, K2, c2, h2⟩ := hF
  obtain ⟨P30, K30, c30, h30⟩ := hT 0 (by decide)
  obtain ⟨P31, K31, c31, h31⟩ := hT 1 (by decide)
  obtain ⟨P32, K32, c32, h32⟩ := hT 2 (by decide)
  obtain ⟨P33, K33, c33, h33⟩ := hT 3 (by decide)
  obtain ⟨P40, K40, c40, h40⟩ := hG 0 (by decide)
  obtain ⟨P41, K41, c41, h41⟩ := hG 1 (by decide)
  obtain ⟨P42, K42, c42, h42⟩ := hG 2 (by decide)
  obtain ⟨P43, K43, c43, h43⟩ := hG 3 (by decide)
  refine ⟨.seq P2 (.seq P30 (.seq P31 (.seq P32 (.seq P33 (.seq P40 (.seq P41 (.seq P42 P43))))))),
    2 * (K2 + K30 + K31 + K32 + K33 + K40 + K41 + K42 + K43) + 1,
    c2 + c30 + c31 + c32 + c33 + c40 + c41 + c42 + c43, ?_⟩
  intro n p Uin hA Z v hZ hv hN
  rintro s ⟨h0, h3, hBase, h2z, hgz⟩
  have hc : ∀ c, c ≤ c2 + c30 + c31 + c32 + c33 + c40 + c41 + c42 + c43 → c * Prm.Tb n p ≤ Z :=
    fun c h => le_trans (Nat.mul_le_mul_right _ h) hZ
  -- sizes
  have hwc := wordCirc_le_base2 n p Uin
  have hNs : Nsz SS n p Uin = WireM.base2 n p (RS.rCh n p) Uin + stH₁ n p Uin +
      (((SS 0).circ n p Uin).length + (SS 0).sz n p Uin) + (((SS 1).circ n p Uin).length + (SS 1).sz n p Uin) +
      (((SS 2).circ n p Uin).length + (SS 2).sz n p Uin) + (((SS 3).circ n p Uin).length + (SS 3).sz n p Uin) := rfl
  have hk : ∀ j, krJ SS n p Uin j ≤ (SS j).sz n p Uin := fun j => kr_le_stH _ _ _
  have ht : ∀ j, (SS j).nIn n p Uin + ((SS j).prog n p Uin).length ≤ (SS j).sz n p Uin :=
    fun j => _root_.LinearQuerySynthesis.IBC.W1k.stH_ge _ _ _
  have ht1 : WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length ≤
      stH₁ n p Uin := _root_.LinearQuerySynthesis.IBC.W1k.stH_ge _ _ _
  have hb0 : bse SS n p Uin 0 = WireM.base2 n p (RS.rCh n p) Uin := rfl
  have hb1 : bse SS n p Uin 1 = WireM.base2 n p (RS.rCh n p) Uin + ((SS 0).circ n p Uin).length := rfl
  have hb2 : bse SS n p Uin 2 = bse SS n p Uin 1 + ((SS 1).circ n p Uin).length := rfl
  have hb3 : bse SS n p Uin 3 = bse SS n p Uin 2 + ((SS 2).circ n p Uin).length := rfl
  have hb4 : bse SS n p Uin 4 = bse SS n p Uin 3 + ((SS 3).circ n p Uin).length := rfl
  have htab : ∀ j < 4, ∀ t < krJ SS n p Uin j, tabJ SS n p Uin j t < 2 ^ Z := fun j hj t ht' => by
    have := tabJ_lt (hS j hj) hA ht'; omega
  have hlay : ∀ j < 4, Lay.aX j < 8 := fun j hj => by unfold Lay.aX; omega
  have hrO : ∀ j < 4, 16 ≤ Lay.rO j ∧ Lay.rO j < 44 ∧ ¬ BReg (Lay.rO j) := fun j hj => by
    unfold Lay.rO BReg; omega
  have hrB : ¬ BReg Lay.rB ∧ 16 ≤ Lay.rB ∧ Lay.rB < 44 := by unfold BReg Lay.rB; omega
  -- 1. the first stage
  obtain ⟨⟨f1enc, f1out, f1rB, f1k⟩, k1⟩ := h2 n p Uin hA Z v (hc c2 (by omega)) hv (by omega) s
    ⟨h0, h3, hBase, h2z, hgz⟩
  set s1 := (P2.run s).val with hs1
  have fr1 : Fr T gL s s1 := Fr_of_keep f1k (fun r hr h => by unfold BReg at hr; unfold Lay.rB at h; omega)
    (fun A _ h8 hg h => by omega)
  have bs1 := Base_of_Fr hgL hBase fr1
  -- 2. the tables
  obtain ⟨⟨t0A, t0enc, t0out, t0k⟩, k30⟩ := h30 n p Uin hA Z (hc c30 (by omega)) (by omega) s1 ⟨f1enc, bs1⟩
  set s2 := (P30.run s1).val with hs2
  have fr2 : Fr T gL s1 s2 := Fr_of_keep t0k (fun _ _ h => h) (fun A _ h8 _ h => by rw [h] at h8; unfold Lay.aX at h8; omega)
  have bs2 := Base_of_Fr hgL bs1 fr2
  obtain ⟨⟨t1A, t1enc, t1out, t1k⟩, k31⟩ := h31 n p Uin hA Z (hc c31 (by omega)) (by omega) s2 ⟨t0enc, bs2⟩
  set s3 := (P31.run s2).val with hs3
  have fr3 : Fr T gL s2 s3 := Fr_of_keep t1k (fun _ _ h => h) (fun A _ h8 _ h => by rw [h] at h8; unfold Lay.aX at h8; omega)
  have bs3 := Base_of_Fr hgL bs2 fr3
  obtain ⟨⟨t2A, t2enc, t2out, t2k⟩, k32⟩ := h32 n p Uin hA Z (hc c32 (by omega)) (by omega) s3 ⟨t1enc, bs3⟩
  set s4 := (P32.run s3).val with hs4
  have fr4 : Fr T gL s3 s4 := Fr_of_keep t2k (fun _ _ h => h) (fun A _ h8 _ h => by rw [h] at h8; unfold Lay.aX at h8; omega)
  have bs4 := Base_of_Fr hgL bs3 fr4
  obtain ⟨⟨t3A, t3enc, t3out, t3k⟩, k33⟩ := h33 n p Uin hA Z (hc c33 (by omega)) (by omega) s4 ⟨t2enc, bs4⟩
  set s5 := (P33.run s4).val with hs5
  have fr5 : Fr T gL s4 s5 := Fr_of_keep t3k (fun _ _ h => h) (fun A _ h8 _ h => by rw [h] at h8; unfold Lay.aX at h8; omega)
  have bs5 := Base_of_Fr hgL bs4 fr5
  -- the tables in place for the stages
  have hX : ∀ j < 4, ∀ t < krJ SS n p Uin j, ∀ st : St, (st = s5) →
      st.arr (Lay.aX j) t = (tabJ SS n p Uin j t : ℤ) := by
    intro j hj t ht' st hst
    subst hst
    have e : tabJ SS n p Uin j t = tabW (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p)) ((SS j).W n p Uin) (fin1 n p (RS.rCh n p) Uin).2.1
        (fin1 n p (RS.rCh n p) Uin).2.2.1 ((SS j).src n p Uin) t := by
      unfold tabJ; rw [srcW_fold]
    rw [e]
    interval_cases j
    · rw [t3k.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega),
        t2k.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega),
        t1k.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega)]
      exact t0A t ht'
    · rw [t3k.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega),
        t2k.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega)]
      exact t1A t ht'
    · rw [t3k.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega)]
      exact t2A t ht'
    · exact t3A t ht'
  -- the first stage's final `t` and array 2
  obtain ⟨-, -, -, -, -, e5t, -, -, e5a⟩ := t3enc
  obtain ⟨hf1t, -, hf1v⟩ := fin1_eq n p (RS.rCh n p) Uin
  have hz5 : ∀ i, WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length ≤ i →
      s5.arr 2 i = 0 := fun i hi => by
    rw [e5a i, hf1v]
    have : xletsReg (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) i = i :=
      xletsComp_env_out _ id _ _ i (Or.inr hi)
    rw [this]; simp
  have fr15 : Fr T gL s1 s5 := (fr2.trans fr3).trans (fr4.trans fr5)
  have fr05 : Fr T gL s s5 := fr1.trans fr15
  have rB5 : s5.reg Lay.rB = WireM.base2 n p (RS.rCh n p) Uin := by
    rw [t3k.1 _ (by omega) id, t2k.1 _ (by omega) id, t1k.1 _ (by omega) id, t0k.1 _ (by omega) id]; exact f1rB
  -- 3. the stages
  have hg : ∀ j < 4, StageStmt T SS Ds e j := hG
  obtain ⟨⟨g0out, g0rB, g0rO, g0t, g0z, g0k⟩, k40⟩ := h40 n p Uin hA Z v (bse SS n p Uin 0)
    (WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length) (tabJ SS n p Uin 0)
    (hc c40 (by omega)) hv (by have := hk 0; omega) (htab 0 (by decide)) s5
    ⟨by rw [fr05.1 0 (Or.inl rfl)]; exact h0, by rw [fr05.1 3 (Or.inr (Or.inl rfl))]; exact h3, bs5, rB5,
      by rw [e5t, hf1t], hz5, fun t ht' => hX 0 (by decide) t ht' s5 rfl⟩
  set s6 := (P40.run s5).val with hs6
  have frG : ∀ {j : ℕ} {t t' : St}, Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j) (fun A => A = 0 ∨ A = 1 ∨ A = 2) t t' →
      Fr T gL t t' := fun hk =>
    Fr_of_keep hk (fun r hr h => by unfold BReg at hr; unfold Lay.rB Lay.rO at h; omega) (fun A _ h8 _ h => by omega)
  have fr6 := frG g0k
  have bs6 := Base_of_Fr hgL bs5 fr6
  have fr06 := fr05.trans fr6
  have hXk : ∀ {j j' : ℕ} {t t' : St}, j < 4 →
      Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j') (fun A => A = 0 ∨ A = 1 ∨ A = 2) t t' →
      t'.arr (Lay.aX j) = t.arr (Lay.aX j) := fun hj hk =>
    hk.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega)
  have hOk : ∀ {j j' : ℕ} {t t' : St}, j < 4 → j' < 4 → j ≠ j' →
      Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j') (fun A => A = 0 ∨ A = 1 ∨ A = 2) t t' →
      t'.reg (Lay.rO j) = t.reg (Lay.rO j) := fun hj hj' hne hk =>
    hk.1 _ (by unfold Lay.rO; omega) (by unfold Lay.rB Lay.rO; omega)
  obtain ⟨⟨g1out, g1rB, g1rO, g1t, g1z, g1k⟩, k41⟩ := h41 n p Uin hA Z v (bse SS n p Uin 1)
    ((SS 0).nIn n p Uin + ((SS 0).prog n p Uin).length) (tabJ SS n p Uin 1)
    (hc c41 (by omega)) hv (by have := hk 1; have := ht 0; omega) (htab 1 (by decide)) s6
    ⟨by rw [fr06.1 0 (Or.inl rfl)]; exact h0, by rw [fr06.1 3 (Or.inr (Or.inl rfl))]; exact h3, bs6, g0rB,
      g0t, g0z, fun t ht' => by rw [hXk (by decide) g0k]; exact hX 1 (by decide) t ht' s5 rfl⟩
  set s7 := (P41.run s6).val with hs7
  have fr7 := frG g1k
  have bs7 := Base_of_Fr hgL bs6 fr7
  have fr07 := fr06.trans fr7
  obtain ⟨⟨g2out, g2rB, g2rO, g2t, g2z, g2k⟩, k42⟩ := h42 n p Uin hA Z v (bse SS n p Uin 2)
    ((SS 1).nIn n p Uin + ((SS 1).prog n p Uin).length) (tabJ SS n p Uin 2)
    (hc c42 (by omega)) hv (by have := hk 2; have := ht 1; omega) (htab 2 (by decide)) s7
    ⟨by rw [fr07.1 0 (Or.inl rfl)]; exact h0, by rw [fr07.1 3 (Or.inr (Or.inl rfl))]; exact h3, bs7, g1rB,
      g1t, g1z, fun t ht' => by
        rw [hXk (by decide) g1k, hXk (by decide) g0k]; exact hX 2 (by decide) t ht' s5 rfl⟩
  set s8 := (P42.run s7).val with hs8
  have fr8 := frG g2k
  have bs8 := Base_of_Fr hgL bs7 fr8
  have fr08 := fr07.trans fr8
  obtain ⟨⟨g3out, g3rB, g3rO, g3t, g3z, g3k⟩, k43⟩ := h43 n p Uin hA Z v (bse SS n p Uin 3)
    ((SS 2).nIn n p Uin + ((SS 2).prog n p Uin).length) (tabJ SS n p Uin 3)
    (hc c43 (by omega)) hv (by have := hk 3; have := ht 2; omega) (htab 3 (by decide)) s8
    ⟨by rw [fr08.1 0 (Or.inl rfl)]; exact h0, by rw [fr08.1 3 (Or.inr (Or.inl rfl))]; exact h3, bs8, g2rB,
      g2t, g2z, fun t ht' => by
        rw [hXk (by decide) g2k, hXk (by decide) g1k, hXk (by decide) g0k]; exact hX 3 (by decide) t ht' s5 rfl⟩
  set s9 := (P43.run s8).val with hs9
  have fr9 := frG g3k
  -- the run
  have hrun : (Prog.seq P2 (.seq P30 (.seq P31 (.seq P32 (.seq P33 (.seq P40 (.seq P41 (.seq P42 P43)))))))).run s =
      ⟨s9, (P2.run s).cost + ((P30.run s1).cost + ((P31.run s2).cost + ((P32.run s3).cost + ((P33.run s4).cost +
        ((P40.run s5).cost + ((P41.run s6).cost + ((P42.run s7).cost + (P43.run s8).cost)))))))⟩ := rfl
  rw [hrun]
  dsimp only
  refine ⟨⟨?_, g3rB, fun j hj => ?_, g3t, g3z, Base_of_Fr hgL bs8 fr9, fr08.trans fr9⟩, ?_⟩
  · rw [g3out, g2out, g1out, g0out, t3out, t2out, t1out, t0out, f1out]
    simp only [List.append_assoc]
    rfl
  · interval_cases j
    · rw [hOk (by decide) (by decide) (by decide) g3k, hOk (by decide) (by decide) (by decide) g2k,
        hOk (by decide) (by decide) (by decide) g1k, g0rO]; rfl
    · rw [hOk (by decide) (by decide) (by decide) g3k, hOk (by decide) (by decide) (by decide) g2k, g1rO]; rfl
    · rw [hOk (by decide) (by decide) (by decide) g3k, g2rO]; rfl
    · rw [g3rO]; rfl
  · -- the cost
    set V := v + cB Z with hV
    set N := Nsz SS n p Uin with hN'
    have hcb : cB Z ≤ V := by omega
    have m1 : fCost n p Uin (K2 * V) ≤ fCost n p Uin
        ((2 * (K2 + K30 + K31 + K32 + K33 + K40 + K41 + K42 + K43) + 1) * V) :=
      _root_.LinearQuerySynthesis.IBC.W1v.stepsCostM_mono _ _ _ (Nat.mul_le_mul_right _ (by omega)) _ _
    have mG : ∀ j, ∀ Kj, Kj ≤ K2 + K30 + K31 + K32 + K33 + K40 + K41 + K42 + K43 →
        gCost SS Ds n p Uin (Kj * V) j ≤
          gCost SS Ds n p Uin ((2 * (K2 + K30 + K31 + K32 + K33 + K40 + K41 + K42 + K43) + 1) * V) j :=
      fun j Kj h => _root_.LinearQuerySynthesis.IBC.W1v.stepsCostM_mono _ _ _ (Nat.mul_le_mul_right _ (by omega)) _ _
    have m0 := mG 0 K40 (by omega)
    have m1' := mG 1 K41 (by omega)
    have m2 := mG 2 K42 (by omega)
    have m3 := mG 3 K43 (by omega)
    have mL : K2 * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) ≤
        (2 * (K2 + K30 + K31 + K32 + K33 + K40 + K41 + K42 + K43) + 1) * (Prm.J n * Dc.BdL n p) *
          cB (Lay.Zlay T) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have a1 : K2 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * V ≤ K2 * (N + 1) * V :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have aT : ∀ (Kj j : ℕ), krJ SS n p Uin j ≤ N → Kj * (krJ SS n p Uin j + 1) * cB Z ≤ Kj * (N + 1) * V :=
      fun Kj j h => Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hcb
    have aT0 := aT K30 0 (by have := hk 0; omega)
    have aT1 := aT K31 1 (by have := hk 1; omega)
    have aT2 := aT K32 2 (by have := hk 2; omega)
    have aT3 := aT K33 3 (by have := hk 3; omega)
    have aG : ∀ (Kj x : ℕ), x ≤ 2 * (N + 1) → Kj * x * V ≤ 2 * (Kj * (N + 1) * V) := fun Kj x h => by
      calc Kj * x * V ≤ Kj * (2 * (N + 1)) * V := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
        _ = 2 * (Kj * (N + 1) * V) := by ring
    have aG0 := aG K40 (WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length +
      ((SS 0).circ n p Uin).length + (SS 0).sz n p Uin + 1) (by omega)
    have aG1 := aG K41 ((SS 0).nIn n p Uin + ((SS 0).prog n p Uin).length + ((SS 1).circ n p Uin).length +
      (SS 1).sz n p Uin + 1) (by have := ht 0; omega)
    have aG2 := aG K42 ((SS 1).nIn n p Uin + ((SS 1).prog n p Uin).length + ((SS 2).circ n p Uin).length +
      (SS 2).sz n p Uin + 1) (by have := ht 1; omega)
    have aG3 := aG K43 ((SS 2).nIn n p Uin + ((SS 2).prog n p Uin).length + ((SS 3).circ n p Uin).length +
      (SS 3).sz n p Uin + 1) (by have := ht 2; omega)
    have eK : (2 * (K2 + K30 + K31 + K32 + K33 + K40 + K41 + K42 + K43) + 1) * (N + 1) * V =
        2 * (K2 * (N + 1) * V) + 2 * (K30 * (N + 1) * V) + 2 * (K31 * (N + 1) * V) + 2 * (K32 * (N + 1) * V) +
          2 * (K33 * (N + 1) * V) + 2 * (K40 * (N + 1) * V) + 2 * (K41 * (N + 1) * V) +
          2 * (K42 * (N + 1) * V) + 2 * (K43 * (N + 1) * V) + (N + 1) * V := by ring
    have k1' : (P2.run s).cost ≤ fCost n p Uin (K2 * V) + K2 * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) +
        K2 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * V := k1
    have k40' : (P40.run s5).cost ≤ gCost SS Ds n p Uin (K40 * V) 0 + K40 * (WireP.nIn n p (RS.rCh n p) +
        (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length + ((SS 0).circ n p Uin).length +
        (SS 0).sz n p Uin + 1) * V := by
      have := k40; unfold gCost krJ; omega
    have k41' : (P41.run s6).cost ≤ gCost SS Ds n p Uin (K41 * V) 1 + K41 * ((SS 0).nIn n p Uin +
        ((SS 0).prog n p Uin).length + ((SS 1).circ n p Uin).length + (SS 1).sz n p Uin + 1) * V := by
      have := k41; unfold gCost krJ; omega
    have k42' : (P42.run s7).cost ≤ gCost SS Ds n p Uin (K42 * V) 2 + K42 * ((SS 1).nIn n p Uin +
        ((SS 1).prog n p Uin).length + ((SS 2).circ n p Uin).length + (SS 2).sz n p Uin + 1) * V := by
      have := k42; unfold gCost krJ; omega
    have k43' : (P43.run s8).cost ≤ gCost SS Ds n p Uin (K43 * V) 3 + K43 * ((SS 2).nIn n p Uin +
        ((SS 2).prog n p Uin).length + ((SS 3).circ n p Uin).length + (SS 3).sz n p Uin + 1) * V := by
      have := k43; unfold gCost krJ; omega
    have k30' : (P30.run s1).cost ≤ K30 * (krJ SS n p Uin 0 + 1) * cB Z := k30
    have k31' : (P31.run s2).cost ≤ K31 * (krJ SS n p Uin 1 + 1) * cB Z := k31
    have k32' : (P32.run s3).cost ≤ K32 * (krJ SS n p Uin 2 + 1) * cB Z := k32
    have k33' : (P33.run s4).cost ≤ K33 * (krJ SS n p Uin 3 + 1) * cB Z := k33
    rw [eK]
    omega

end W1k

end IBC

end LinearQuerySynthesis

