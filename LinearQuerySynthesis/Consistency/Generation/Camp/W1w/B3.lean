import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.PromiseA2WireMainT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.StageB4
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.RootM
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.Code
import LinearQuerySynthesis.Consistency.Generation.Camp.W1w.B3Body
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.F1bSide

set_option autoImplicit false

/-!
* **`b3: ∀ Bd T SS Ds Dc, Hyps Bd T SS Ds Dc → ∀ j < 4, TableStmt T SS Ds j`**, from the stronger
 **`tableStmt_sok`**: only stage `j`'s `SOK` is used (its `okS`, `okN`, `srcEval`, `numEval`, `srcLt`, `W`).

* `fin1_rows`: the rows of the first stage's final word table lie below its gate counter (as `pw_rows`);
* `table_core`: the loop, on plain numbers; `tableStmt_sok`: the instance.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

namespace W1wB3

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1wB5

/-! ### The first stage's final state -/

/-- **The rows of the first stage's final word table lie below its gate counter.** -/
theorem fin1_rows {n p r : ℕ} {Uin : UM n p} (hA : AddrP.AdmW n p Uin) :
    ∀ l < (fin1 n p r Uin).2.2.2.2, ∀ x ∈ (fin1 n p r Uin).2.1 l, x < (fin1 n p r Uin).1 := by
  obtain ⟨a⟩ : Nonempty (Fin (OW.width n p r) → ZMod 2) := ⟨fun _ => 0⟩
  have hW1 : 1 ≤ PrmB.Wh n p := WireM.Wh_pos
  unfold fin1
  rw [foldS_eq, pwSteps_at]
  exact rows_below_of_fix hW1 (WireP.prog_ok'_w hA)
    (fun u hu => by rw [WireP.G_inp a hu]; exact WireP.inp_range a u) (WireP.G_fix_w a hA)
    (fun j hj => WireP.prog_allIn_w a hA _ (List.getElem_mem hj))

/-- The first stage's final gate counter. -/
theorem fin1_k (n p r : ℕ) (Uin : UM n p) :
    (fin1 n p r Uin).1 = (WireM.wordCirc n p r Uin).length + WireP.nIn n p r * PrmB.Wh n p := by
  rw [← gates1_length, gates1_tab, List.length_map]

/-- The size term against its parts. -/
theorem stH_bounds (W nIn : ℕ) (xs : List XE) :
    (nIn + (xletsProg nIn xs).length) * W + nIn ≤ stH W nIn xs ∧ nIn * W + nIn + W + 1 ≤ stH W nIn xs ∧
      nIn + xs.length < stH W nIn xs := by
  unfold stH
  generalize (xletsProg nIn xs).length = a
  generalize xs.length = b
  have h1 : (nIn + a) * (W + 1) ≤ (nIn + a + b + 1) * (W + 1) := Nat.mul_le_mul_right _ (by omega)
  have e1 : (nIn + a) * (W + 1) = (nIn + a) * W + nIn + a := by ring
  have h2 : (nIn + 1) * (W + 1) ≤ (nIn + a + b + 1) * (W + 1) := Nat.mul_le_mul_right _ (by omega)
  have e2 : (nIn + 1) * (W + 1) = nIn * W + nIn + W + 1 := by ring
  have h3 : (nIn + a + b + 1) * 1 ≤ (nIn + a + b + 1) * (W + 1) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨by omega, by omega, by omega⟩

/-! ### Frames -/


theorem rows_congr {s s' : St} {W m : ℕ} {R : ℕ → List ℕ} (h : s'.arr 1 = s.arr 1) (hR : Rows s W m R) :
    Rows s' W m R :=
  fun i hi => ⟨(hR i hi).1, fun k hk => by rw [h]; exact (hR i hi).2 k hk⟩

/-! ### The template's bound -/


theorem bnd_one {M q : ℕ} {b : ℕ × ℕ} (h : q ≤ bd M b) : BndCD M [q] [b] :=
  ⟨rfl, fun i => by
    rcases i with _ | i
    · simpa using h
    · simp⟩

theorem envN_mono {E : Env} {M M' : ℕ} (h : (∀ i, E.en i ≤ M) ∧ ∀ t i, E.tn t i ≤ M) (hM : M ≤ M') :
    (∀ i, E.en i ≤ M') ∧ ∀ t i, E.tn t i ≤ M' :=
  ⟨fun i => (h.1 i).trans hM, fun t i => (h.2 t i).trans hM⟩

theorem bd_lt {cm N Z : ℕ} (x : ℕ × ℕ) (hN : 1 ≤ N) (hZ : (x.1 + cm * x.2 + 1) * (2000 * N) ≤ Z) :
    bd (2 ^ (cm * N)) x < 2 ^ Z := by
  unfold bd
  rw [← pow_mul]
  have h1 : x.1 + 1 ≤ 2 ^ x.1 := Nat.lt_two_pow_self
  have hX : 1 ≤ 2 ^ (cm * N * x.2) := Nat.one_le_two_pow
  have h2 : (x.1 + 1) * 2 ^ (cm * N * x.2) ≤ 2 ^ x.1 * 2 ^ (cm * N * x.2) := Nat.mul_le_mul_right _ h1
  have e2 : (x.1 + 1) * 2 ^ (cm * N * x.2) = x.1 * 2 ^ (cm * N * x.2) + 2 ^ (cm * N * x.2) := by ring
  rw [← pow_add] at h2
  have h3 : x.1 + cm * N * x.2 ≤ Z := by
    have e : (x.1 + cm * x.2 + 1) * (2000 * N) = 2000 * (x.1 * N) + 2000 * (cm * x.2 * N) + 2000 * N := by ring
    have e3 : cm * N * x.2 = cm * x.2 * N := by ring
    have h4 : x.1 ≤ x.1 * N := Nat.le_mul_of_pos_right _ hN
    have h5 : cm * x.2 ≤ cm * x.2 * N := Nat.le_mul_of_pos_right _ hN
    omega
  have h6 : 2 ^ (x.1 + cm * N * x.2) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) h3
  omega

/-! ### The program -/

/-- `r4 := 0; r11 := r_a; r5 := r_b · r11`. -/
def initP (a b : ℕ) : Prog :=
  .seq (.ins (.mov (.reg 4) (.imm 0)))
    (.seq (.ins (.mov (.reg 11) (.reg a))) (.ins (.op .mul (.reg 5) (.reg b) (.reg 11))))

/-- The table loop with the template's environment at block `g`. -/
def tabQ (j g T : ℕ) (tS : NE) : Prog :=
  .seq (initP (Lay.rW j) (Lay.rN j)) (.rep (.reg 5) (bodyP j g T tS))

/-- **The table program of stage `j`.** -/
def tabP (j T : ℕ) (tS : NE) : Prog := tabQ j (Lay.gB T (Lay.kS j)) T tS

theorem initP_spec (s : St) (a b W N Z : ℕ) (ha : s.reg a = W) (hb : s.reg b = N) (ha4 : a ≠ 4) (hb4 : b ≠ 4)
    (hb11 : b ≠ 11) (hZ : 9 ≤ Z) (haZ : a < 2 ^ Z) (hbZ : b < 2 ^ Z) (hW : W < 2 ^ Z) (hN : N < 2 ^ Z)
    (hNW : N * W < 2 ^ Z) :
    Runs (initP a b) s (((s.setReg 4 0).setReg 11 W).setReg 5 ((N * W : ℕ) : ℤ)) (4 * cB Z) := by
  have hbig := big hZ
  have hB := cB_big (Z := Z) (by omega)
  have n0 : Int.natAbs 0 = 0 := rfl
  have st1 : Runs (.ins (.mov (.reg 4) (.imm 0))) s (s.setReg 4 0) (cB Z) := by
    have b1 : acc 4 (0 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by rw [n0]; omega)
    refine ⟨rfl, ?_⟩
    simp only [run_ins, Ins.run, Arg.val, Arg.cost, Dst.cost, n0, Nat.size_zero]
    omega
  have ha' : (s.setReg 4 0).reg a = W := by rw [_root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_ne _ _ ha4, ha]
  have st2 : Runs (.ins (.mov (.reg 11) (.reg a))) (s.setReg 4 0) ((s.setReg 4 0).setReg 11 W) (cB Z) := by
    have b1 : acc a (W : ℤ) ≤ 2 * Z + 1 := accN haZ hW
    have b2 : acc 11 (W : ℤ) ≤ 2 * Z + 1 := accN (by omega) hW
    refine ⟨?_, ?_⟩
    · simp only [run_ins, Ins.run, Arg.val, Dst.put, ha']
    · simp only [run_ins, Ins.run, Arg.val, Arg.cost, Dst.cost, ha']
      omega
  have hb' : ((s.setReg 4 0).setReg 11 W).reg b = N := by
    rw [_root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_ne _ _ hb11, _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_ne _ _ hb4, hb]
  have h11 : ((s.setReg 4 0).setReg 11 W).reg 11 = W := _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_self _ _ _
  have st3 : Runs (.ins (.op .mul (.reg 5) (.reg b) (.reg 11))) ((s.setReg 4 0).setReg 11 W)
      (((s.setReg 4 0).setReg 11 W).setReg 5 ((N * W : ℕ) : ℤ)) (2 * cB Z) := by
    have b1 : acc b (N : ℤ) ≤ 2 * Z + 1 := accN hbZ hN
    have b2 : acc 11 (W : ℤ) ≤ 2 * Z + 1 := accN (by omega) hW
    have b3 : acc 5 ((N * W : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) hNW
    have c1 : cI (N : ℤ) (W : ℤ) ≤ cB Z := cIN hN hW
    refine ⟨?_, ?_⟩
    · simp only [run_ins, Ins.run, Arg.val, Dst.put, hb', h11, _root_.LinearQuerySynthesis.IBC.W1z.cast_mul]
    · simp only [run_ins, Ins.run, Arg.val, Arg.cost, Dst.cost, hb', h11, _root_.LinearQuerySynthesis.IBC.W1z.cast_mul]
      omega
  have h := st1.seq (st2.seq st3)
  unfold initP
  exact ⟨h.1, le_trans h.2 (by omega)⟩

/-! ### The loop -/

/-- The loop invariant, `i` entries left. -/
def TInv (j m W Wh kIn K₁ : ℕ) (R : ℕ → List ℕ) (vm src : ℕ → ℕ) (s₀ : St) (i : ℕ) (st : St) : Prop :=
  i ≤ m ∧ st.reg 4 = ((m - i : ℕ) : ℤ) ∧ (∀ r, (r < 4 ∨ (11 ≤ r ∧ r < 80)) → st.reg r = s₀.reg r) ∧
    (∀ A, A ≠ Lay.aX j → st.arr A = s₀.arr A) ∧
    (∀ t < m - i, st.arr (Lay.aX j) t = (tabW Wh kIn K₁ W R vm src t : ℤ)) ∧ st.out = s₀.out

/-- **The table loop on plain numbers.** -/
theorem table_core (j g T : ℕ) (tS : NE) (E : Env) (s : St) (Z W nIn Wh kIn K₁ nv kk : ℕ)
    (R : ℕ → List ℕ) (vm src : ℕ → ℕ)
    (hrW : s.reg (Lay.rW j) = W) (hrN : s.reg (Lay.rN j) = nIn) (h65 : s.reg 65 = Wh) (h66 : s.reg 66 = kIn)
    (h19 : s.reg 19 = K₁) (hE : EnvAt s g T E) (hR : Rows s Wh nv R) (hvm : ∀ i, s.arr 2 i = (vm i : ℤ) - i)
    (hrow : ∀ l < nv, ∀ x ∈ R l, x < kk)
    (hj : j < 4) (hg : 8 ≤ g) (hZ : 9 ≤ Z) (hA : g + 2 + 2 * T ≤ 2 ^ Z)
    (hLt : ∀ q < nIn, tS.Lt E [q] Z) (hsrc : ∀ q < nIn, tS.eval E [q] = src q)
    (hvu : ∀ q < nIn, vm (src q) < nv) (huZ : ∀ q < nIn, src q < 2 ^ Z)
    (hWh : 1 ≤ Wh) (hW1 : 1 ≤ W) (hm : nIn * W + nIn + W + 1 < 2 ^ Z)
    (hnv : nv * Wh < 2 ^ Z) (hk : kIn < 2 ^ Z) (hkk : kk + K₁ < 2 ^ Z) :
    (∀ t < nIn * W, ((tabQ j g T tS).run s).val.arr (Lay.aX j) t = (tabW Wh kIn K₁ W R vm src t : ℤ)) ∧
    (∀ r, (r < 4 ∨ (12 ≤ r ∧ r < 80)) → ((tabQ j g T tS).run s).val.reg r = s.reg r) ∧
    (∀ A, A ≠ Lay.aX j → ((tabQ j g T tS).run s).val.arr A = s.arr A) ∧
    ((tabQ j g T tS).run s).val.out = s.out ∧
    ((tabQ j g T tS).run s).cost ≤ (Kb tS + 20) * (nIn * W + 1) * cB Z := by
  have hbig := big hZ
  have hB := cB_big (Z := Z) (by omega)
  have hmW : nIn * W ≤ nIn * W + nIn := Nat.le_add_right _ _
  -- the initialisation
  have st0 := initP_spec s (Lay.rW j) (Lay.rN j) W nIn Z hrW hrN (by unfold Lay.rW; omega)
    (by unfold Lay.rN; omega) (by unfold Lay.rN; omega) hZ (by unfold Lay.rW; omega) (by unfold Lay.rN; omega)
    (by omega) (by omega) (by omega)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, ((s.setReg 4 0).setReg 11 W).setReg 5 ((nIn * W : ℕ) : ℤ) = s₀ := ⟨_, rfl⟩
  rw [hs₀] at st0
  have r0 : ∀ r, r ≠ 4 → r ≠ 5 → r ≠ 11 → s₀.reg r = s.reg r := fun r h4 h5 h11 => by
    rw [← hs₀, _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_ne _ _ h5, _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_ne _ _ h11, _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_ne _ _ h4]
  have r04 : s₀.reg 4 = 0 := by
    rw [← hs₀, _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_ne _ _ (by omega), _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_ne _ _ (by omega),
      _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_self]
  have r05 : s₀.reg 5 = ((nIn * W : ℕ) : ℤ) := by rw [← hs₀, _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_self]
  have r011 : s₀.reg 11 = W := by
    rw [← hs₀, _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_ne _ _ (by omega), _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_self]
  have a0 : s₀.arr = s.arr := by rw [← hs₀]; rfl
  have o0 : s₀.out = s.out := by rw [← hs₀]; rfl
  -- one entry
  have hstep : ∀ i st, i < nIn * W → TInv j (nIn * W) W Wh kIn K₁ R vm src s₀ (i + 1) st →
      TInv j (nIn * W) W Wh kIn K₁ R vm src s₀ i ((bodyP j g T tS).run st).val ∧
        ((bodyP j g T tS).run st).cost ≤ Kb tS * cB Z := by
    intro i st hi ⟨hle, h4, hr, ha, hent, ho⟩
    obtain ⟨t, ht⟩ : ∃ t, nIn * W - (i + 1) = t := ⟨_, rfl⟩
    rw [ht] at h4
    have htm : t < nIn * W := by omega
    have hq : t / W < nIn := (Nat.div_lt_iff_lt_mul (by omega)).2 htm
    have hE' : EnvAt st g T E :=
      _root_.LinearQuerySynthesis.IBC.W1k.EnvAt_congr (fun A hA' => by rw [ha A (by unfold Lay.aX; omega), a0]) hE
    have hR' : Rows st Wh nv R := rows_congr (by rw [ha 1 (by unfold Lay.aX; omega), a0]) hR
    have hvm' : ∀ i, st.arr 2 i = (vm i : ℤ) - i := fun i => by
      rw [ha 2 (by unfold Lay.aX; omega), a0, hvm]
    obtain ⟨b4, bfr, bnew, bold, barr, bout, bcost⟩ := bodyP_spec j g T tS E st t W Wh kIn K₁ nv kk Z
      (src (t / W)) R vm h4 (by rw [hr 11 (by omega), r011])
      (by rw [hr 65 (by omega), r0 65 (by omega) (by omega) (by omega), h65])
      (by rw [hr 66 (by omega), r0 66 (by omega) (by omega) (by omega), h66])
      (by rw [hr 19 (by omega), r0 19 (by omega) (by omega) (by omega), h19])
      hE' hR' hvm' hrow hZ hA (hLt _ hq) (hsrc _ hq) (hvu _ hq) hWh (by omega) (by omega) (huZ _ hq) hnv hk
      hkk (by unfold Lay.aX; omega)
    refine ⟨⟨by omega, ?_, fun r hr' => ?_, fun A hA' => ?_, fun t' ht' => ?_, ?_⟩, bcost⟩
    · rw [b4]; congr 1; omega
    · rw [bfr r hr']; exact hr r hr'
    · rw [barr A hA']; exact ha A hA'
    · by_cases h : t' = t
      · subst h; rw [bnew]; rfl
      · rw [bold t' h]; exact hent t' (by omega)
    · rw [bout]; exact ho
  have hIm : TInv j (nIn * W) W Wh kIn K₁ R vm src s₀ (nIn * W) s₀ :=
    ⟨le_rfl, by rw [r04, Nat.sub_self]; rfl, fun _ _ => rfl, fun _ _ => rfl, fun t ht => by omega, rfl⟩
  obtain ⟨⟨_, _, hfr, harr, hent, hout⟩, hcost⟩ :=
    rep_sum (x := 5) (body := bodyP j g T tS) (B := fun _ => Kb tS * cB Z) hstep s₀ ⟨hIm, r05⟩
  have hval : ((tabQ j g T tS).run s).val = ((Prog.rep (.reg 5) (bodyP j g T tS)).run s₀).val := by
    rw [tabQ, run_seq_val, st0.1]
  have hc : ((tabQ j g T tS).run s).cost =
      ((initP (Lay.rW j) (Lay.rN j)).run s).cost + ((Prog.rep (.reg 5) (bodyP j g T tS)).run s₀).cost := by
    rw [tabQ, run_seq_cost, st0.1]
  rw [hval]
  refine ⟨fun t ht => hent t (by omega), fun r hr => ?_, fun A hA' => ?_, ?_, ?_⟩
  · rw [hfr r (by omega), r0 r (by omega) (by omega) (by omega)]
  · rw [harr A hA', a0]
  · rw [hout, o0]
  · rw [hc]
    have h0 := st0.2
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hcost
    have hcN : cN (nIn * W) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have ha5 : acc 5 ((nIn * W : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
    have h1 : nIn * W * (cN (nIn * W) 1 + Kb tS * cB Z) ≤ nIn * W * (cB Z + Kb tS * cB Z) :=
      Nat.mul_le_mul_left _ (by omega)
    have e1 : nIn * W * (cB Z + Kb tS * cB Z) = nIn * W * cB Z + nIn * W * (Kb tS * cB Z) := by ring
    have e2 : (Kb tS + 20) * (nIn * W + 1) * cB Z =
        nIn * W * (Kb tS * cB Z) + 20 * (nIn * W * cB Z) + Kb tS * cB Z + 20 * cB Z := by ring
    omega

/-! ### The block -/

/-- **B3 from stage `j`'s inputs alone.** -/
theorem tableStmt_sok {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {j : ℕ} (hj : j < 4)
    (hD : SOK Bd (SS j) T (Ds j)) : TableStmt T SS Ds j := by
  obtain ⟨cS, hcS⟩ := hD.okS
  obtain ⟨cN, hcN⟩ := hD.okN
  obtain ⟨cW, hcW⟩ := hD.W
  refine ⟨tabP j T (Ds j).tS, Kb (Ds j).tS + 20,
    ((Ds j).tS.cdA [((Ds j).tN 1).cd []]).1 + max cS cN * ((Ds j).tS.cdA [((Ds j).tN 1).cd []]).2 + 1, ?_⟩
  intro n p Uin hA Z hZc hbig s hs
  obtain ⟨⟨e0, e1, e2, e3, e4, e5, e6, hRows, hvm⟩, hBase⟩ := hs
  have hZ : 9 ≤ Z := Z_ge hbig
  have hbig' := hbig
  unfold stH₁ TStage.sz at hbig'
  obtain ⟨f1, f2, f3⟩ := stH_bounds (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))
    (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))
  obtain ⟨-, g2, -⟩ := stH_bounds ((SS j).W n p Uin) ((SS j).nIn n p Uin) ((SS j).prog n p Uin)
  obtain ⟨-, hnv, -⟩ := fin1_eq n p (RS.rCh n p) Uin
  have hkk := fin1_k n p (RS.rCh n p) Uin
  have hW1 := (hcW n p Uin hA).1
  have hWh : 1 ≤ PrmB.Wh n p := WireM.Wh_pos
  -- the template's bound
  have hN : 1 ≤ n + p + 1 := by omega
  have hM : 1 ≤ 2 ^ (max cS cN * (n + p + 1)) := Nat.one_le_two_pow
  have hES := envN_mono (hcS n p Uin hA.admW).1.1
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (le_max_left cS cN)))
  have hEN := envN_mono (hcN n p Uin hA.admW).1.1
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (le_max_right cS cN)))
  have hnum : ((Ds j).tN 1).eval ((Ds j).EN n p Uin) [] = (SS j).nIn n p Uin := hD.numEval n p Uin hA 1 (by norm_num)
  have hTb : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  rw [hTb] at hZc
  have hLt : ∀ q < (SS j).nIn n p Uin, (Ds j).tS.Lt ((Ds j).ES n p Uin) [q] Z := fun q hq => by
    have h1 := NE.eval_le_cd hM hEN (_root_.LinearQuerySynthesis.Gen.BndCD.nil _) ((Ds j).tN 1)
    rw [hnum] at h1
    exact NE.lt_of_cdA hM hES (bnd_one (by omega)) _ (bd_lt _ hN hZc)
  -- the layout
  have hgk : Lay.gB T (Lay.kS j) + 2 + 2 * T ≤ Lay.aL T := by
    unfold Lay.aL Lay.gB Lay.kS
    have : (4 + 3 * j) * (2 + 2 * T) + (2 + 2 * T) ≤ 29 * (2 + 2 * T) := by
      have e : (4 + 3 * j) * (2 + 2 * T) + (2 + 2 * T) = (5 + 3 * j) * (2 + 2 * T) := by ring
      rw [e]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hg : 8 ≤ Lay.gB T (Lay.kS j) := by unfold Lay.gB; omega
  obtain ⟨hcore, hfr, harr, hout, hcost⟩ := table_core j (Lay.gB T (Lay.kS j)) T (Ds j).tS ((Ds j).ES n p Uin) s Z
    ((SS j).W n p Uin) ((SS j).nIn n p Uin) (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
    (WireP.nIn n p (RS.rCh n p)) (fin1 n p (RS.rCh n p) Uin).2.2.2.2 (fin1 n p (RS.rCh n p) Uin).1
    (fin1 n p (RS.rCh n p) Uin).2.1 (fin1 n p (RS.rCh n p) Uin).2.2.1 ((SS j).src n p Uin)
    (hBase.2.2.2.1 j hj).1 (hBase.2.2.2.1 j hj).2.1 e1 e2 (hBase.2.2.1 1 (by norm_num))
    (hBase.2.2.2.2.2.2 j hj).2 hRows hvm (fin1_rows hA.admW) hj hg hZ (by omega) hLt (hD.srcEval n p Uin hA)
    (fun q hq => fin1_vm_lt hA.admW (hD.srcLt n p Uin hA q hq))
    (fun q hq => by have := hD.srcLt n p Uin hA q hq; omega) hWh hW1 (by omega) (by rw [hnv]; omega)
    (by omega) (by rw [hkk]; omega)
  unfold tabP
  refine ⟨⟨hcore, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hout, ?_, ?_⟩, hcost⟩
  · rw [hfr Lay.bF (by unfold Lay.bF; omega)]; exact e0
  · rw [hfr (Lay.bF + 1) (by unfold Lay.bF; omega)]; exact e1
  · rw [hfr (Lay.bF + 2) (by unfold Lay.bF; omega)]; exact e2
  · rw [hfr (Lay.bF + 3) (by unfold Lay.bF; omega)]; exact e3
  · rw [hfr (Lay.bF + 4) (by unfold Lay.bF; omega)]; exact e4
  · rw [hfr (Lay.bF + 5) (by unfold Lay.bF; omega)]; exact e5
  · rw [hfr (Lay.bF + 6) (by unfold Lay.bF; omega)]; exact e6
  · exact rows_congr (harr 1 (by unfold Lay.aX; omega)) hRows
  · intro i; rw [harr 2 (by unfold Lay.aX; omega)]; exact hvm i
  · intro r hr _; exact hfr r (by omega)
  · intro A _ hA'; exact harr A hA'

/-- **B3.** -/
theorem b3 : ∀ Bd T SS Ds Dc, Hyps Bd T SS Ds Dc → ∀ j < 4, TableStmt T SS Ds j :=
  fun _ _ _ _ _ hH j hj => tableStmt_sok hj (hH.2 j hj)

end W1wB3

end W1k

end IBC

end LinearQuerySynthesis

