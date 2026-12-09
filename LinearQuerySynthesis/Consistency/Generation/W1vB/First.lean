import LinearQuerySynthesis.Consistency.Generation.W1vB.Level2
import LinearQuerySynthesis.Consistency.Generation.W1vB.Init2

set_option autoImplicit false

/-!
The program `firstP P PL T gL` (`P` the F1b step family of `F1bStmtT'`, `PL` the level loader of
`EnvGenLvB` at `gL`):

1. `initP`: `kr = n_in W_h`, `B = n_in`, array `1` the identity, array `0` the table `tab1`, the compile state
 `initS` at `bF = 64`;
2. `constP`: the two constant gates (emit mode only);
3. the decoder and input steps at the blocks `kDec`, `kAd` (shift `0` from register `62`);
4. `60:= J`, `61:= oA`; the level loop (`lvBody`, `J` iterations, levels `J - 1, …, 0`);
5. `40:= Aw + k - kr = base2`.

Defines `firstP` and proves `pre_spec`; `first_holds` and `firstStage_blocks` are proved downstream in
`W1vB/Main.lean`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1v

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin
open W1k

set_option hygiene false in
local notation "WH" => PrmB.Wh n p
set_option hygiene false in
local notation "NI" => WireP.nIn n p (RS.rCh n p)

/-- The decoder and input steps: blocks, shift register, templates. -/
def decTmpl (T : ℕ) : List (ℕ × List ℕ × RT.XP) :=
  [(Lay.gB T Lay.kDec, [62], FirstWT.decWX), (Lay.gB T Lay.kAd, [62], FirstWT.adWX)]

/-- The decoder and input step elements. -/
noncomputable def decEls (n p : ℕ) (Uin : UM n p) (T : ℕ) : List (ℕ × List ℕ × Step) :=
  [(Lay.gB T Lay.kDec, [62], (FirstWT.decWX, decEnv n p Uin, 0)), (Lay.gB T Lay.kAd, [62], (FirstWT.adWX, adEnv n p Uin, 0))]

/-- The decoder and input steps. -/
noncomputable def decSteps (n p : ℕ) (Uin : UM n p) : List Step :=
  [(FirstWT.decWX, decEnv n p Uin, 0), (FirstWT.adWX, adEnv n p Uin, 0)]

theorem firstSteps_split (n p : ℕ) (Uin : UM n p) :
    firstSteps n p Uin = decSteps n p Uin ++ chSteps (chCut n p) (Prm.J n) (WireP.oA n p (RS.rCh n p)) := rfl

/-- The loop registers. -/
def loopInitP : Prog := movsP [(60, 20), (61, 21)]

/-- `40 := Aw + k`, `40 := 40 - kr`. -/
def finalP : Prog := .seq (.ins (.op .add (.reg 40) (.reg 22) (.reg 64))) (.ins (.op .sub (.reg 40) (.reg 40) (.reg 1)))

/-- Steps 1-3 and the loop registers. -/
def preP (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (T : ℕ) : Prog :=
  .seq initP (.seq constP (.seq (stepsQ P T (Lay.aL T) (decTmpl T)) loopInitP))

/-- **The first stage of one pass.** -/
def firstP (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (PL : ℕ → ℕ → Prog) (T gL : ℕ) : Prog :=
  .seq (preP P T) (.seq (.rep (.reg 20) (lvBody P PL T gL)) finalP)

/-- The precondition of `FirstStmt`. -/
def Pre1 (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (e : Bool) (gL n p : ℕ) (Uin : UM n p) (v : ℕ) (s : St) : Prop :=
  s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧ Base T SS Ds n p Uin s ∧ (∀ i, s.arr 2 i = 0) ∧
    ∀ A, gL ≤ A → A < gL + 7 * (2 + 2 * T) → ∀ i, s.arr A i = 0

/-- **Steps 1-3 and the loop registers**: the loop invariant at `J` levels left. -/
theorem pre_spec {n p : ℕ} {Uin : UM n p} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {e : Bool} {gL Z v Kx cd ca : ℕ}
    {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} (hA : AddrP.Adm n p Uin)
    (hPd : F1bFor P FirstWT.decWX Kx) (hPa : F1bFor P FirstWT.adWX Kx)
    (hdB : EnvB (decEnv n p Uin) (2 ^ (cd * (n + p + 1)))) (hdT : (decEnv n p Uin).TabOK)
    (haB : EnvB (adEnv n p Uin) (2 ^ (ca * (n + p + 1)))) (haT : (adEnv n p Uin).TabOK)
    (hgL : 8 ≤ gL) (hgLa : gL + 7 * (2 + 2 * T) ≤ Lay.aL T) (hgd : Lay.gB T Lay.kAd + 2 + 2 * T ≤ gL)
    (hZT : (12001 + 3 * cd + 3 * ca + 2) * Prm.Tb n p ≤ Z)
    (hZ : 4 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + Lay.aL T + 64) < 2 ^ Z)
    (hv : v < 2 ^ Z) (hfit : LvT.ChFit (PrmC.chEnvsOf (PrmC.lvDs n p)) (PrmC.Mg n p) (PrmC.Zg n p) (Prm.J n)
      (WireP.oA n p (RS.rCh n p))) :
    Triple (Pre1 T SS Ds e gL n p Uin v) (preP P T)
      (fun s s' => LInv Z v e n p Uin T gL s (s.out ++ tapeOf e v (NI * WH) NI (tab1 WH NI) [Gt.const 0, Gt.const 1])
          (Prm.J n) (WireP.oA n p (RS.rCh n p), decSteps n p Uin) s' ∧ s'.reg 20 = Prm.J n)
      (100 * (NI * WH + WH + 1) * cB Z + 10 * (v + cB Z) +
        (costF WH (NI * WH) (NI * WH + 1) Kx (v + cB Z) (decSteps n p Uin) (initS WH NI) + 2 * (2 * cB Z)) +
        2 * (2 * cB Z)) := by
  rintro s ⟨h0, h3, hB, h2, hblk⟩
  obtain ⟨b16, b17, bC, -, bdec, bad, -⟩ := hB
  have c18 : s.reg 18 = WH := bC 0 (by omega)
  have c19 : s.reg 19 = NI := bC 1 (by omega)
  have c20 : s.reg 20 = Prm.J n := bC 2 (by omega)
  have c21 : s.reg 21 = WireP.oA n p (RS.rCh n p) := bC 3 (by omega)
  have hT : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  have hZ2 : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hZT' : 12003 * Prm.Tb n p ≤ Z := le_trans (Nat.mul_le_mul_right _ (by omega)) hZT
  have hZd : (3 * cd + 1) * Prm.Tb n p ≤ Z := le_trans (Nat.mul_le_mul_right _ (by omega)) hZT
  have hZa : (3 * ca + 1) * Prm.Tb n p ≤ Z := le_trans (Nat.mul_le_mul_right _ (by omega)) hZT
  have hWZ : WH < Z := Wh_lt (by omega)
  have hW1 : 1 ≤ WH := WireM.Wh_pos
  have hst := kr_le_stH n p Uin
  have hzg : 2 ^ PrmC.Zg n p ≤ 2 ^ Z := Zg_le (by omega)
  have hoA : WireP.oA n p (RS.rCh n p) < 2 ^ Z := by
    have e1 : WireP.oA n p (RS.rCh n p) = NI + 5 := rfl
    have e2 := WireP.prog_length (n := n) (p := p) (r := RS.rCh n p) (AddrP.Mtop n p Uin)
    have e3 := stH_ge WH NI (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))
    have e4 : stH₁ n p Uin = stH WH NI (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) := rfl
    omega
  have gd : Lay.gB T Lay.kDec = 8 := by simp [Lay.gB, Lay.kDec]
  have ga : Lay.gB T Lay.kAd = 8 + (2 + 2 * T) := by simp [Lay.gB, Lay.kAd]
  -- 1: the initialisation
  obtain ⟨⟨i1, i2, i62, i64, i65, i66, i67, i68, i69, i70, iar1, iar0, iarr, ireg, iout⟩, ic⟩ :=
    initP_spec (Z := Z) (W := WH) (nI := NI) hW1 hWZ (by omega) (by omega) s ⟨c18, c19⟩
  set sI := (initP.run s).val with hsI
  -- 2: the constants
  obtain ⟨cv, cc⟩ := constP_spec (Z := Z) (v := v) e (NI * WH) NI (tab1 WH NI) hv sI
    ⟨by rw [ireg 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h0,
      by rw [ireg 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3⟩
  set sC := (constP.run sI).val with hsC
  have rC : ∀ j, sC.reg j = sI.reg j := fun j => by rw [cv]
  have aC : sC.arr = sI.arr := by rw [cv]
  have oC : sC.out = sI.out ++ tapeOf e v (NI * WH) NI (tab1 WH NI) [Gt.const 0, Gt.const 1] := by rw [cv]
  -- 3: the decoder and input steps
  have hE : ECtx Z sC v (NI * WH) NI (tab1 WH NI) e := by
    have hNI : NI < 2 ^ Z := by have : NI ≤ NI * WH := Nat.le_mul_of_pos_right _ hW1; omega
    refine ⟨?_, ?_, ?_, ?_, fun t ht => ⟨?_, ?_⟩, hv, by omega, hNI⟩
    · rw [rC, ireg 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h0
    · rw [rC, i1]
    · rw [rC, i2]
    · rw [rC, ireg 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3
    · rw [aC]; exact iar0 t ht
    · have : NI ≤ NI * WH := Nat.le_mul_of_pos_right _ hW1
      unfold tab1; split_ifs
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      · omega
  have hEnc : Enc 64 WH (NI * WH) (NI * WH + 1) (initS WH NI) sC := by
    refine ⟨(rC 64).trans i64, (rC 65).trans i65, (rC 66).trans i66, (rC 67).trans i67,
      (rC 68).trans (by rw [i68]; push_cast; ring), (rC 69).trans i69, (rC 70).trans i70,
      fillId_rows (fun i hi => by rw [aC]; exact iar1 i hi), fun i => ?_⟩
    rw [aC, iarr 2 (by omega) (by omega), h2]; simp [initS]
  have hS : ∀ el ∈ decEls n p Uin T, StaticE T sC el := by
    intro el hel
    simp only [decEls, List.mem_cons, List.not_mem_nil, or_false] at hel
    have r62 : sC.reg 62 = 0 := by rw [rC, i62]
    rcases hel with rfl | rfl
    · refine ⟨EnvAt_of_arr (fun A h1 h2 => by rw [aC, iarr A (by omega) (by omega)]) bdec, by simp,
        fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact ⟨by omega, by rw [r62]⟩
      · simp [rN, r62]
    · refine ⟨EnvAt_of_arr (fun A h1 h2 => by rw [aC, iarr A (by omega) (by omega)]) bad, by simp,
        fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact ⟨by omega, by rw [r62]⟩
      · simp [rN, r62]
  obtain ⟨⟨t1, t2, t3, t4⟩, tc⟩ := stepsP_spec (P := P) (K := Kx) (T := T) (a := Lay.aL T) (Z := Z) (v := v)
    (W := WH) (z0 := NI * WH) (z1 := NI * WH + 1) (kr := NI * WH) (B := NI) (tab := tab1 WH NI) (e := e) hW1 hWZ
    (by omega) (decEls n p Uin T) (initS WH NI)
    (by
      intro el hel
      simp only [decEls, List.mem_cons, List.not_mem_nil, or_false] at hel
      rcases hel with rfl | rfl
      · exact hPd
      · exact hPa)
    (by
      intro el hel
      simp only [decEls, List.mem_cons, List.not_mem_nil, or_false] at hel
      rcases hel with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩)
    (by
      intro el hel
      simp only [decEls, List.mem_cons, List.not_mem_nil, or_false] at hel
      rcases hel with rfl | rfl
      · exact ⟨by dsimp only; omega, lt_tmpl Nat.one_le_two_pow hdB FirstWT.decWX_cdA (by norm_num) (by norm_num)
          (envM_lt hZd), hdT⟩
      · exact ⟨by dsimp only; omega, lt_tmpl Nat.one_le_two_pow haB FirstWT.adWX_cdA (by norm_num) (by norm_num)
          (envM_lt hZa), haT⟩)
    (by
      intro l₁ el l₂ hsplit
      have hdec : firstSteps n p Uin = l₁.map (·.2.2) ++ el.2.2 ::
          (l₂.map (·.2.2) ++ chSteps (chCut n p) (Prm.J n) (WireP.oA n p (RS.rCh n p))) := by
        rw [firstSteps_split, show decSteps n p Uin = (decEls n p Uin T).map (·.2.2) from rfl, hsplit]
        simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      exact good_at (Z := Z) hA.admW (by omega) hdec)
    sC ⟨hE, hEnc, hS⟩
  have eD : stepsQ P T (Lay.aL T) (decTmpl T) = stepsP P T (Lay.aL T) (decEls n p Uin T) := by
    rw [stepsP_eq]; rfl
  set sD := ((stepsP P T (Lay.aL T) (decEls n p Uin T)).run sC).val with hsD
  have hdS : (decEls n p Uin T).map (·.2.2) = decSteps n p Uin := rfl
  rw [hdS] at t1 t2 tc
  -- 4: the loop registers
  have d20 : sD.reg 20 = Prm.J n := by
    rw [t3 20 (by omega), rC, ireg 20 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), c20]
  have d21 : sD.reg 21 = WireP.oA n p (RS.rCh n p) := by
    rw [t3 21 (by omega), rC, ireg 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), c21]
  obtain ⟨m1, m2, m3, m4, mc⟩ := movsP_spec Z [(60, 20), (61, 21)] sD rfl
    (by
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · exact ⟨by omega, by omega, by rw [d20]; exact natAbs_lt (by have := (Prm.params_le n p).1; omega)⟩
      · exact ⟨by omega, by omega, by rw [d21]; exact natAbs_lt hoA⟩)
  set sL := ((movsP [(60, 20), (61, 21)]).run sD).val with hsL
  have mc' : (loopInitP.run sD).cost ≤ [(60, 20), (61, 21)].length * (2 * cB Z) := mc
  have rL : ∀ j, j ≠ 60 → j ≠ 61 → sL.reg j = sD.reg j := fun j a b => m2 j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro pr (rfl | rfl) <;> simp <;> omega)
  have ev : ((preP P T).run s).val = sL := by
    simp only [preP, run_seq_val]
    rw [← hsI, ← hsC, eD, ← hsD]
    rfl
  have ec : ((preP P T).run s).cost = (initP.run s).cost + (constP.run sI).cost +
      ((stepsP P T (Lay.aL T) (decEls n p Uin T)).run sC).cost + (loopInitP.run sD).cost := by
    simp only [preP, run_seq_cost]
    rw [← hsI, ← hsC, eD, ← hsD]
    omega
  rw [ev, ec]
  refine ⟨⟨⟨ECtx_of (fun j hj => by rw [rL j (by omega) (by omega), t3 j (by omega)]) (by rw [m3, t4 0 (by omega)
      (by omega) (by omega)]) hE, Enc_of (fun j h1 h2 => by rw [rL j (by omega) (by omega)]) (by rw [m3])
      (by rw [m3]) t1, ?_, ?_, ?_, fun j h1 h2 => ?_, fun A hA a0 a1 a2 hA' => ?_, firstSteps_split n p Uin,
      chFit_cut n p _ _ _ _ hfit, Or.inl ⟨rfl, fun A h1 h2 i => ?_⟩⟩, ?_⟩, ?_⟩
  · rw [m4, t2, oC, iout]
  · rw [m1 (60, 20) (by simp), d20]
  · rw [m1 (61, 21) (by simp), d21]
  · rw [rL j (by omega) (by omega), t3 j (by omega), rC, ireg j (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]
  · rw [m3, t4 A hA a1 a2, aC, iarr A a0 a1]
  · rw [m3, t4 A (by omega) (by omega) (by omega), aC, iarr A (by omega) (by omega)]
    exact hblk A h1 h2 i
  · rw [rL 20 (by omega) (by omega), d20]
  · have hl2 : ((decEls n p Uin T).map fun el => el.2.1.length).sum = 2 := rfl
    rw [hl2] at tc
    have h2c : (loopInitP.run sD).cost ≤ 2 * (2 * cB Z) := by simpa using mc'
    omega

end W1v

end IBC

end LinearQuerySynthesis
