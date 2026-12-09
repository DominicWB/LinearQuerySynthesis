import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.B2Prelim

set_option autoImplicit false

/-!
`LInvV`, `lvBdV`, `gh_costV`, **`body_stepV`**: `LInv`, `lvBd`, `gh_cost`, `body_step` with the compile
state in `EncV`, the chain fit at the machine width `Z` (`LvT.ChFit (chCut n p) Mg Z`: its offsets from the
block's `ChOff` input, its environment bounds and `TabOK` from `CoreInV2L.chFit`, `chFit_of_off`), the template
bounds of the eight level steps from the block's `xpLtV … Z Zb` input (each level step is a step of
`firstSteps`), the frame of `F1bV` per template, and `F1bV` steps (`stepsP_specV`).
`Zg_le`, `Mg_lt`, `Wh_lt` (all from `Z ≥ c₀ Tb`) are not used.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 W1v

set_option hygiene false in
local notation "WH" => PrmB.Wh n p
set_option hygiene false in
local notation "NI" => WireP.nIn n p (RS.rCh n p)

/-- **The loop invariant** at `i` levels left, ghost `a = (c, done)`. -/
def LInvV (Z v : ℕ) (e : Bool) (n p : ℕ) (Uin : UM n p) (T gL : ℕ) (s0 : St) (o0 : List Bool) (i : ℕ)
    (a : ℕ × List Step) (s : St) : Prop :=
  ECtx Z s v (NI * WH) NI (tab1 WH NI) e ∧
    EncV 64 WH (NI * WH) (NI * WH + 1) (foldS WH (NI * WH) (NI * WH + 1) a.2 (initS WH NI)).2 s ∧
    s.out = o0 ++ tapeOf e v (NI * WH) NI (tab1 WH NI) (foldS WH (NI * WH) (NI * WH + 1) a.2 (initS WH NI)).1 ∧
    s.reg 60 = i ∧ s.reg 61 = a.1 ∧ (∀ j, 16 ≤ j → j < 44 → s.reg j = s0.reg j) ∧
    (∀ A < Lay.aL T, A ≠ 0 → A ≠ 1 → A ≠ 2 → (A < gL ∨ gL + 7 * (2 + 2 * T) ≤ A) → s.arr A = s0.arr A) ∧
    firstSteps n p Uin = a.2 ++ chSteps (chCut n p) i a.1 ∧
    LvT.ChFit (chCut n p) (PrmC.Mg n p) Z i a.1 ∧ Blk n p T gL i s

/-- The bound of the iteration of level `i`. -/
noncomputable def lvBdV (n p K m Z mb Bl : ℕ) (i : ℕ) (a : ℕ × List Step) : ℕ :=
  costFV WH (NI * WH) (NI * WH + 1) K m Z mb (lvX n p i a.1)
    (foldS WH (NI * WH) (NI * WH + 1) a.2 (initS WH NI)).2 + 100 * cB Z + Bl

/-- **The summed bounds along the ghost.** -/
theorem gh_costV (n p K m Z mb Bl : ℕ) : ∀ (i c : ℕ) (done : List Step),
    ghG (lvF n p) (lvBdV n p K m Z mb Bl) i (c, done) =
      costFV WH (NI * WH) (NI * WH + 1) K m Z mb (chSteps (chCut n p) i c)
        (foldS WH (NI * WH) (NI * WH + 1) done (initS WH NI)).2 + i * (100 * cB Z + Bl)
  | 0, c, done => by simp [ghG, chSteps, costFV]
  | i + 1, c, done => by
    simp only [ghG]
    rw [show lvF n p i (c, done) = (c + (chCut n p).inC (i + 1) + (chCut n p).len i, done ++ lvX n p i c) from rfl,
      gh_costV n p K m Z mb Bl i, chSteps_succ, costFV_append, W1v.foldS_append]
    simp only [lvBdV, lvX]
    ring

/-- **One iteration of the level loop.** -/
theorem body_stepV {n p : ℕ} {Uin : UM n p} {T gL Z Zb v Kx Bl : ℕ} {e : Bool} {s0 : St} {o0 : List Bool}
    {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {PL : ℕ → ℕ → Prog} (hA : AddrP.Adm n p Uin)
    (hP : F1bVFor P Kx)
    (hPL : ∀ i < Prm.J n, LoadT PL n p T gL Bl i) (hgL : 8 ≤ gL) (hgLa : gL + 7 * (2 + 2 * T) ≤ Lay.aL T)
    (hZb : Z ≤ Zb) (hfrm : ∀ q ∈ [SelT.selX, LvT.lvAdX, PhT.phX, LvT.stAdX, ChT.childAX, CholT.cholX, ChT.childBX, LvT.chAdX],
      64 + Lay.aL T + 8 * (szXP q + 1) < 2 ^ Z)
    (hF1 : ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 Z Zb [] st.1)
    (hZ : 4 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + Lay.aL T + 64) < 2 ^ Z)
    (hv : v < 2 ^ Z) (hs0n : s0.reg 16 = n) (hs0p : s0.reg 17 = p) :
    ∀ i a s, LInvV Z v e n p Uin T gL s0 o0 (i + 1) a s →
      LInvV Z v e n p Uin T gL s0 o0 i (lvF n p i a) ((lvBody P PL T gL).run s).val ∧
        ((lvBody P PL T gL).run s).cost ≤ lvBdV n p Kx (v + cB Z) Z (cB Zb) Bl i a := by
  rintro i ⟨c, done⟩ s ⟨hE, hEnc, hout, h60, h61, hfr, harr, hfs, hfit, hblk⟩
  simp only at h61 hfs hfit hEnc hout
  -- bounds
  have hiJ : i < Prm.J n := by rcases hblk with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hWge := AddrP.Wh_ge n p
  have hZ2 : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hW1 : 1 ≤ WH := WireM.Wh_pos
  have hst := kr_le_stH n p Uin
  obtain ⟨hl, -, hEt, hsh, hc3, hrest⟩ := hfit
  have hnum : ∀ j < 8, lvNum n p i j < 2 ^ Z := by
    intro j hj
    have a1 := hl.hnZ; have a2 := hl.hoB; have a3 := hl.st.hnW; have a4 := hl.st.hoG
    interval_cases j
    · show (chCut n p).sh i < 2 ^ Z; omega
    · show (chCut n p).inC (i + 1) < 2 ^ Z; omega
    · show (chCut n p).len i < 2 ^ Z; omega
    · show ((chCut n p).lv i).nZ < 2 ^ Z; omega
    · show ((chCut n p).lv i).oB < 2 ^ Z; omega
    · show ((chCut n p).lv i).st.nW < 2 ^ Z; omega
    · show ((chCut n p).lv i).st.oA < 2 ^ Z; omega
    · show ((chCut n p).lv i).st.oG < 2 ^ Z; omega
  have h16 : s.reg 16 = n := by rw [hfr 16 (by omega) (by omega)]; exact hs0n
  have h17 : s.reg 17 = p := by rw [hfr 17 (by omega) (by omega)]; exact hs0p
  -- 1-3: glue, loader, glue
  obtain ⟨⟨g0, g1, g60, goff, gfr, genv, garr, gout⟩, gc⟩ := seg_spec (v := v) (kr := NI * WH) (hPL i hiJ)
    (by omega) (by omega) hv (by omega) (by omega) (by omega) hnum s ⟨h60, hE.1, hE.2.1, h16, h17, hblk⟩
  set s8 := ((Prog.seq glue1 (.seq (PL 80 (Lay.aL T)) glue2)).run s).val with hs8
  have r61 : s8.reg 61 = (c : ℤ) := by
    rw [gfr 61 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h61
  have r48 : s8.reg 48 = ((chCut n p).sh i : ℤ) := goff 0 (by omega)
  have r49 : s8.reg 49 = ((chCut n p).inC (i + 1) : ℤ) := goff 1 (by omega)
  have r50 : s8.reg 50 = ((chCut n p).len i : ℤ) := goff 2 (by omega)
  have r51 : s8.reg 51 = (((chCut n p).lv i).nZ : ℤ) := goff 3 (by omega)
  have r52 : s8.reg 52 = (((chCut n p).lv i).oB : ℤ) := goff 4 (by omega)
  have r53 : s8.reg 53 = (((chCut n p).lv i).st.nW : ℤ) := goff 5 (by omega)
  have r54 : s8.reg 54 = (((chCut n p).lv i).st.oA : ℤ) := goff 6 (by omega)
  have r55 : s8.reg 55 = (((chCut n p).lv i).st.oG : ℤ) := goff 7 (by omega)
  have hreg : ∀ x, (x = 61 ∨ (48 ≤ x ∧ x < 56)) → 0 ≤ s8.reg x := by
    intro x hx
    rcases hx with rfl | ⟨h1, h2⟩
    · rw [r61]; positivity
    · interval_cases x
      · rw [r48]; positivity
      · rw [r49]; positivity
      · rw [r50]; positivity
      · rw [r51]; positivity
      · rw [r52]; positivity
      · rw [r53]; positivity
      · rw [r54]; positivity
      · rw [r55]; positivity
  have hE8 : ECtx Z s8 v (NI * WH) NI (tab1 WH NI) e := by
    refine ECtx_of (fun j hj => ?_) (garr 0 (by omega) (Or.inl (by omega))) hE
    interval_cases j
    · rw [g0, hE.1]
    · rw [g1, hE.2.1]
    · exact gfr 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact gfr 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hEnc8 : EncV 64 WH (NI * WH) (NI * WH + 1) (foldS WH (NI * WH) (NI * WH + 1) done (initS WH NI)).2 s8 :=
    EncV_of (fun j h1 h2 => gfr j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (garr 1 (by omega) (Or.inl (by omega))) (garr 2 (by omega) (Or.inl (by omega))) hEnc
  -- 4: the eight steps
  have hL8 : ∀ el ∈ lvEls gL T (chCut n p) i c, StaticE T s8 el := by
    intro el hel
    simp only [lvEls, List.mem_cons, List.not_mem_nil, or_false] at hel
    have hr : ∀ rs : List ℕ, (∀ x ∈ rs, x = 61 ∨ (48 ≤ x ∧ x < 56)) → ∀ x ∈ rs, x < 64 ∧ 0 ≤ s8.reg x :=
      fun rs h x hx => ⟨by rcases h x hx with h | h <;> omega, hreg x (h x hx)⟩
    rcases hel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by have := genv 0 (by omega); simp only [Nat.zero_mul, Nat.add_zero] at this; exact this,
        by simp, hr _ (by simp), ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rN, r61, r48, r51, Int.toNat_natCast]
      omega
    · refine ⟨by have := genv 1 (by omega); simp only [Nat.one_mul] at this; exact this, by simp, hr _ (by simp), ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rN, r61, r48, Int.toNat_natCast]
      omega
    · refine ⟨genv 2 (by omega), by simp, hr _ (by simp), ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rN, r61, r48, r52, r53,
        Int.toNat_natCast]
      omega
    · refine ⟨genv 3 (by omega), by simp, hr _ (by simp), ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rN, r61, r48, r52, Int.toNat_natCast]
      omega
    · refine ⟨genv 4 (by omega), by simp, hr _ (by simp), ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rN, r61, r48, r52, r54,
        Int.toNat_natCast]
      omega
    · refine ⟨genv 5 (by omega), by simp, hr _ (by simp), ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rN, r61, r48, r52, r54, r55,
        Int.toNat_natCast]
      omega
    · refine ⟨genv 4 (by omega), by simp, hr _ (by simp), ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rN, r61, r48, r52, r54,
        Int.toNat_natCast]
      omega
    · refine ⟨genv 6 (by omega), by simp, hr _ (by simp), ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rN, r61, Int.toNat_natCast]
      all_goals omega
  have hg8 : ∀ el ∈ lvEls gL T (chCut n p) i c, 8 ≤ el.1 ∧ el.1 + 2 + 2 * T ≤ Lay.aL T := by
    intro el hel
    simp only [lvEls, List.mem_cons, List.not_mem_nil, or_false] at hel
    rcases hel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
  have hmem : ∀ el ∈ lvEls gL T (chCut n p) i c, el.2.2 ∈ firstSteps n p Uin := by
    intro el hel
    rw [hfs, chSteps_succ, ← lvEls_steps gL T (chCut n p) i c]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hel))
  have hLt8 : ∀ el ∈ lvEls gL T (chCut n p) i c,
      el.2.2.2.2 < 2 ^ Z ∧ xpLtV el.2.2.2.1 Z Zb [] el.2.2.1 ∧ el.2.2.2.1.TabOK ∧
        64 + Lay.aL T + 8 * (szXP el.2.2.1 + 1) < 2 ^ Z := by
    intro el hel
    have hL := hF1 el.2.2 (hmem el hel)
    simp only [lvEls, List.mem_cons, List.not_mem_nil, or_false] at hel
    have a1 := hl.hnZ; have a2 := hl.hoB; have a3 := hl.st.hnW; have a4 := hl.st.hoG
    rcases hel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by dsimp only; omega, hL, hl.tsel, hfrm _ (by simp)⟩
    · exact ⟨by dsimp only; omega, hL, hl.tad, hfrm _ (by simp)⟩
    · exact ⟨by dsimp only; omega, hL, hl.st.tph, hfrm _ (by simp)⟩
    · exact ⟨by dsimp only; omega, hL, hl.st.tad, hfrm _ (by simp)⟩
    · exact ⟨by dsimp only; omega, hL, hl.st.tch, hfrm _ (by simp)⟩
    · exact ⟨by dsimp only; omega, hL, hl.st.tcl, hfrm _ (by simp)⟩
    · exact ⟨by dsimp only; omega, hL, hl.st.tch, hfrm _ (by simp)⟩
    · exact ⟨by dsimp only; omega, hL, hEt, hfrm _ (by simp)⟩
  have hgood8 : ∀ l₁ el l₂, lvEls gL T (chCut n p) i c = l₁ ++ el :: l₂ →
      W1v.Good WH (NI * WH) (NI * WH + 1) Z
        (foldS WH (NI * WH) (NI * WH + 1) (l₁.map (·.2.2))
          (foldS WH (NI * WH) (NI * WH + 1) done (initS WH NI)).2).2 el.2.2 := by
    intro l₁ el l₂ hsplit
    have hdec : firstSteps n p Uin = (done ++ l₁.map (·.2.2)) ++ el.2.2 ::
        (l₂.map (·.2.2) ++ chSteps (chCut n p) i (c + (chCut n p).inC (i + 1) + (chCut n p).len i)) := by
      rw [hfs, chSteps_succ, ← lvEls_steps gL T (chCut n p) i c, hsplit]
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    have := good_at (Z := Z) hA.admW (by omega) hdec
    rwa [foldS_append] at this
  obtain ⟨⟨t1, t2, t3, t4⟩, tc⟩ := stepsP_specV (P := P) (K := Kx) (T := T) (a := Lay.aL T) (Z := Z) (Zb := Zb)
    (v := v) (W := WH) (z0 := NI * WH) (z1 := NI * WH + 1) (kr := NI * WH) (B := NI) (tab := tab1 WH NI) (e := e)
    hW1 hZb hP (lvEls gL T (chCut n p) i c) (foldS WH (NI * WH) (NI * WH + 1) done (initS WH NI)).2 hg8 hLt8
    hgood8 s8 ⟨hE8, hEnc8, hL8⟩
  set s9 := ((stepsP P T (Lay.aL T) (lvEls gL T (chCut n p) i c)).run s8).val with hs9
  -- 5: the next chain offset
  have r9_61 : s9.reg 61 = (c : ℤ) := by rw [t3 61 (by omega), r61]
  have r9_49 : s9.reg 49 = ((chCut n p).inC (i + 1) : ℤ) := by rw [t3 49 (by omega), r49]
  have r9_50 : s9.reg 50 = ((chCut n p).len i : ℤ) := by rw [t3 50 (by omega), r50]
  obtain ⟨a1, a2⟩ := addsP_run 61 Z (by omega) [49, 50] s9 c r9_61
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by omega, by omega, by rw [r9_49]; positivity⟩
      · exact ⟨by omega, by omega, by rw [r9_50]; positivity⟩)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rN, r9_49, r9_50, Int.toNat_natCast]
        omega)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rN, r9_49, r9_50, Int.toNat_natCast] at a1
  -- the run of the body
  have eL : lvBody P PL T gL = .seq (.seq glue1 (.seq (PL 80 (Lay.aL T)) glue2))
      (.seq (stepsQ P T (Lay.aL T) (lvTmpl gL T)) advP) := rfl
  have eQ : stepsQ P T (Lay.aL T) (lvTmpl gL T) = stepsP P T (Lay.aL T) (lvEls gL T (chCut n p) i c) := by
    rw [stepsP_eq, lvEls_tmpl]
  have ev : ((lvBody P PL T gL).run s).val = s9.setReg 61 ((c + ((chCut n p).inC (i + 1) +
      ((chCut n p).len i + 0)) : ℕ) : ℤ) := by
    rw [eL, run_seq_val, ← hs8, run_seq_val, eQ, ← hs9, advP, a1]
  have ec : ((lvBody P PL T gL).run s).cost = ((Prog.seq glue1 (.seq (PL 80 (Lay.aL T)) glue2)).run s).cost +
      ((stepsP P T (Lay.aL T) (lvEls gL T (chCut n p) i c)).run s8).cost + ((addsP 61 [49, 50]).run s9).cost := by
    rw [eL, run_seq_cost, ← hs8, run_seq_cost (stepsQ P T (Lay.aL T) (lvTmpl gL T)) advP s8, eQ, ← hs9, advP]
    omega
  rw [ev, ec]
  have hX : (lvEls gL T (chCut n p) i c).map (·.2.2) = lvX n p i c := lvEls_steps gL T (chCut n p) i c
  rw [hX] at t1 t2 tc
  refine ⟨⟨ECtx_setReg (by omega) _ (ECtx_of (fun j hj => t3 j (by omega)) (t4 0 (by omega) (by omega) (by omega))
    hE8), ?_, ?_, ?_, ?_, fun j h1 h2 => ?_, fun A hA a0 a1' a2' hA' => ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [lvF]
    rw [W1v.foldS_append]
    exact EncV_setReg (by omega) _ t1
  · simp only [lvF, W1v.setReg_out]
    rw [t2, gout, hout, W1v.foldS_append, W1v.tapeOf_append, List.append_assoc]
  · rw [setReg_ne _ _ (by omega), t3 60 (by omega), g60]
  · simp only [lvF, setReg_eq]
    push_cast; ring
  · rw [setReg_ne _ _ (by omega), t3 j (by omega), gfr j (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), hfr j h1 h2]
  · simp only [W1v.setReg_arr]
    rw [t4 A hA a1' a2', garr A hA hA', harr A hA a0 a1' a2' hA']
  · simp only [lvF]
    rw [hfs, chSteps_succ]
    simp only [lvX, List.append_assoc]
  · simp only [lvF]
    exact hrest
  · refine Or.inr ⟨hiJ, fun κ hκ => EnvAt_of_arr (fun A h1 h2 => ?_) (genv κ hκ)⟩
    simp only [W1v.setReg_arr]
    have hk : (κ + 1) * (2 + 2 * T) ≤ 7 * (2 + 2 * T) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at hk
    exact t4 A (by omega) (by omega) (by omega)
  · -- the cost
    have hlen : ((lvEls gL T (chCut n p) i c).map fun el => el.2.1.length).sum = 26 := rfl
    rw [hlen] at tc
    have := a2
    simp only [List.length_cons, List.length_nil] at this
    simp only [lvBdV]
    omega

end W12l

end IBC

end LinearQuerySynthesis

