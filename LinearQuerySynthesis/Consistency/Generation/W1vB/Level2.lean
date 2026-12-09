import LinearQuerySynthesis.Consistency.Generation.W1vB.Level

set_option autoImplicit false

/-!
* `chFit_cut`: the chain with its phase environments cut fits where the chain fits (`envB_cut1`);
* `LInv`: the loop invariant at `i` levels left with the ghost `(c, done)` (chain offset, steps done):
  the emission context, the compile state of `done` at `bF = 64`, the tape so far, the level counter (`60`)
  and the chain offset (`61`), the frame, `firstSteps = done ++ chSteps (chCut) i c`, the chain fit from `c`
  and the level blocks (zero at `i = J`, level `i` below);
* **`body_step`**: one iteration (level `i`) moves the ghost by `lvF` within `lvBd`;
* `gh_cost`: the summed bounds along the ghost are `costF` of the chain plus `i (100 cB Z + Bl)`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1v

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin
open W1k

/-- The cut chain fits where the chain fits. -/
theorem chFit_cut (n p M Z : ℕ) : ∀ i c, LvT.ChFit (PrmC.chEnvsOf (PrmC.lvDs n p)) M Z i c →
    LvT.ChFit (chCut n p) M Z i c := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W12f.chFit_cut, *]

set_option hygiene false in
local notation "WH" => PrmB.Wh n p
set_option hygiene false in
local notation "NI" => WireP.nIn n p (RS.rCh n p)

/-- **The loop invariant** at `i` levels left, ghost `a = (c, done)`. -/
def LInv (Z v : ℕ) (e : Bool) (n p : ℕ) (Uin : UM n p) (T gL : ℕ) (s0 : St) (o0 : List Bool) (i : ℕ)
    (a : ℕ × List Step) (s : St) : Prop :=
  ECtx Z s v (NI * WH) NI (tab1 WH NI) e ∧
    Enc 64 WH (NI * WH) (NI * WH + 1) (foldS WH (NI * WH) (NI * WH + 1) a.2 (initS WH NI)).2 s ∧
    s.out = o0 ++ tapeOf e v (NI * WH) NI (tab1 WH NI) (foldS WH (NI * WH) (NI * WH + 1) a.2 (initS WH NI)).1 ∧
    s.reg 60 = i ∧ s.reg 61 = a.1 ∧ (∀ j, 16 ≤ j → j < 44 → s.reg j = s0.reg j) ∧
    (∀ A < Lay.aL T, A ≠ 0 → A ≠ 1 → A ≠ 2 → (A < gL ∨ gL + 7 * (2 + 2 * T) ≤ A) → s.arr A = s0.arr A) ∧
    firstSteps n p Uin = a.2 ++ chSteps (chCut n p) i a.1 ∧
    LvT.ChFit (chCut n p) (PrmC.Mg n p) (PrmC.Zg n p) i a.1 ∧ Blk n p T gL i s

/-- The steps of level `i` at chain offset `c`. -/
def lvX (n p i c : ℕ) : List Step :=
  lvSteps ((chCut n p).lv i) (c + (chCut n p).sh i) ++ [(LvT.chAdX, (chCut n p).Ead i, c)]

/-- The ghost after level `i`. -/
def lvF (n p : ℕ) (i : ℕ) (a : ℕ × List Step) : ℕ × List Step :=
  (a.1 + (chCut n p).inC (i + 1) + (chCut n p).len i, a.2 ++ lvX n p i a.1)

/-- The bound of the iteration of level `i`. -/
def lvBd (n p K m Z Bl : ℕ) (i : ℕ) (a : ℕ × List Step) : ℕ :=
  costF WH (NI * WH) (NI * WH + 1) K m (lvX n p i a.1)
    (foldS WH (NI * WH) (NI * WH + 1) a.2 (initS WH NI)).2 + 100 * cB Z + Bl

theorem chSteps_succ (C : LvT.ChEnvs) (i c : ℕ) :
    chSteps C (i + 1) c = (lvSteps (C.lv i) (c + C.sh i) ++ [(LvT.chAdX, C.Ead i, c)]) ++
      chSteps C i (c + C.inC (i + 1) + C.len i) := by
  simp only [chSteps, List.append_assoc, List.singleton_append]

/-- **The summed bounds along the ghost.** -/
theorem gh_cost (n p K m Z Bl : ℕ) : ∀ (i c : ℕ) (done : List Step),
    ghG (lvF n p) (lvBd n p K m Z Bl) i (c, done) =
      costF WH (NI * WH) (NI * WH + 1) K m (chSteps (chCut n p) i c)
        (foldS WH (NI * WH) (NI * WH + 1) done (initS WH NI)).2 + i * (100 * cB Z + Bl)
  | 0, c, done => by simp [ghG, chSteps, costF]
  | i + 1, c, done => by
    simp only [ghG]
    rw [show lvF n p i (c, done) = (c + (chCut n p).inC (i + 1) + (chCut n p).len i, done ++ lvX n p i c) from rfl,
      gh_cost n p K m Z Bl i, chSteps_succ, costF_append, foldS_append]
    simp only [lvBd, lvX]
    ring

theorem kr_le_stH (n p : ℕ) (Uin : UM n p) : NI * WH + WH + 1 ≤ stH₁ n p Uin := by
  unfold stH₁ stH
  nlinarith [Nat.zero_le ((xletsProg NI (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))).length * (WH + 1)),
    Nat.zero_le ((WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length * (WH + 1))]

/-- **One iteration of the level loop.** -/
theorem body_step {n p : ℕ} {Uin : UM n p} {T gL Z v Kx Bl : ℕ} {e : Bool} {s0 : St} {o0 : List Bool}
    {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {PL : ℕ → ℕ → Prog} (hA : AddrP.Adm n p Uin)
    (hP : ∀ q ∈ [SelT.selX, LvT.lvAdX, PhT.phX, LvT.stAdX, ChT.childAX, CholT.cholX, ChT.childBX, LvT.chAdX],
      F1bFor P q Kx)
    (hPL : ∀ i < Prm.J n, LoadT PL n p T gL Bl i) (hgL : 8 ≤ gL) (hgLa : gL + 7 * (2 + 2 * T) ≤ Lay.aL T)
    (hZT : 12001 * Prm.Tb n p ≤ Z)
    (hZ : 4 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + Lay.aL T + 64) < 2 ^ Z)
    (hv : v < 2 ^ Z) (hs0n : s0.reg 16 = n) (hs0p : s0.reg 17 = p) :
    ∀ i a s, LInv Z v e n p Uin T gL s0 o0 (i + 1) a s →
      LInv Z v e n p Uin T gL s0 o0 i (lvF n p i a) ((lvBody P PL T gL).run s).val ∧
        ((lvBody P PL T gL).run s).cost ≤ lvBd n p Kx (v + cB Z) Z Bl i a := by
  rintro i ⟨c, done⟩ s ⟨hE, hEnc, hout, h60, h61, hfr, harr, hfs, hfit, hblk⟩
  simp only at h61 hfs hfit hEnc hout
  -- bounds
  have hiJ : i < Prm.J n := by rcases hblk with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hJT : Prm.J n ≤ Prm.Tb n p := (Prm.params_le n p).1
  have hT : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  have hZ2 : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hzg : 2 ^ PrmC.Zg n p ≤ 2 ^ Z := Zg_le (by omega)
  have hMg : 431 * PrmC.Mg n p ^ 3 < 2 ^ Z := Mg_lt (by omega)
  have hWZ : WH < Z := Wh_lt (by omega)
  have hW1 : 1 ≤ WH := WireM.Wh_pos
  have hst := kr_le_stH n p Uin
  have hM1 : 1 ≤ PrmC.Mg n p := PrmC.one_le_Mg n p
  obtain ⟨hl, hEb, hEt, hsh, hc3, hrest⟩ := hfit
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
  have hEnc8 : Enc 64 WH (NI * WH) (NI * WH + 1) (foldS WH (NI * WH) (NI * WH + 1) done (initS WH NI)).2 s8 :=
    Enc_of (fun j h1 h2 => gfr j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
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
  have hP8 : ∀ el ∈ lvEls gL T (chCut n p) i c, F1bFor P el.2.2.1 Kx := by
    intro el hel
    simp only [lvEls, List.mem_cons, List.not_mem_nil, or_false] at hel
    rcases hel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hP _ (by simp)
  have hg8 : ∀ el ∈ lvEls gL T (chCut n p) i c, 8 ≤ el.1 ∧ el.1 + 2 + 2 * T ≤ Lay.aL T := by
    intro el hel
    simp only [lvEls, List.mem_cons, List.not_mem_nil, or_false] at hel
    rcases hel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
  have hLt8 : ∀ el ∈ lvEls gL T (chCut n p) i c,
      el.2.2.2.2 < 2 ^ Z ∧ RT.XP.Lt el.2.2.2.1 Z [] el.2.2.1 ∧ el.2.2.2.1.TabOK := by
    intro el hel
    simp only [lvEls, List.mem_cons, List.not_mem_nil, or_false] at hel
    have a1 := hl.hnZ; have a2 := hl.hoB; have a3 := hl.st.hnW; have a4 := hl.st.hoG
    rcases hel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by dsimp only; omega, lt_tmpl hM1 hl.bsel SelT.selX_cdA (by norm_num) (by norm_num) hMg, hl.tsel⟩
    · exact ⟨by dsimp only; omega, lt_tmpl hM1 hl.bad LvT.lvAdX_cdA (by norm_num) (by norm_num) hMg, hl.tad⟩
    · exact ⟨by dsimp only; omega, lt_tmpl hM1 hl.st.bph PhT.phX_cdA (by norm_num) (by norm_num) hMg, hl.st.tph⟩
    · exact ⟨by dsimp only; omega, lt_tmpl hM1 hl.st.bad LvT.stAdX_cdA (by norm_num) (by norm_num) hMg, hl.st.tad⟩
    · exact ⟨by dsimp only; omega, lt_tmpl hM1 hl.st.bch ChT.childAX_cdA (by norm_num) (by norm_num) hMg, hl.st.tch⟩
    · exact ⟨by dsimp only; omega, lt_tmpl hM1 hl.st.bcl CholT.cholX_cdA (by norm_num) (by norm_num) hMg, hl.st.tcl⟩
    · exact ⟨by dsimp only; omega, lt_tmpl hM1 hl.st.bch ChT.childBX_cdA (by norm_num) (by norm_num) hMg, hl.st.tch⟩
    · exact ⟨by dsimp only; omega, lt_tmpl hM1 hEb LvT.chAdX_cdA (by norm_num) (by norm_num) hMg, hEt⟩
  have hgood8 : ∀ l₁ el l₂, lvEls gL T (chCut n p) i c = l₁ ++ el :: l₂ →
      Good WH (NI * WH) (NI * WH + 1) Z
        (foldS WH (NI * WH) (NI * WH + 1) (l₁.map (·.2.2))
          (foldS WH (NI * WH) (NI * WH + 1) done (initS WH NI)).2).2 el.2.2 := by
    intro l₁ el l₂ hsplit
    have hdec : firstSteps n p Uin = (done ++ l₁.map (·.2.2)) ++ el.2.2 ::
        (l₂.map (·.2.2) ++ chSteps (chCut n p) i (c + (chCut n p).inC (i + 1) + (chCut n p).len i)) := by
      rw [hfs, chSteps_succ, ← lvEls_steps gL T (chCut n p) i c, hsplit]
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    have := good_at (Z := Z) hA.admW (by omega) hdec
    rwa [foldS_append] at this
  obtain ⟨⟨t1, t2, t3, t4⟩, tc⟩ := stepsP_spec (P := P) (K := Kx) (T := T) (a := Lay.aL T) (Z := Z) (v := v)
    (W := WH) (z0 := NI * WH) (z1 := NI * WH + 1) (kr := NI * WH) (B := NI) (tab := tab1 WH NI) (e := e) hW1 hWZ
    (by omega) (lvEls gL T (chCut n p) i c) (foldS WH (NI * WH) (NI * WH + 1) done (initS WH NI)).2 hP8 hg8 hLt8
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
    rw [foldS_append]
    exact Enc_setReg (by omega) _ t1
  · simp only [lvF, setReg_out]
    rw [t2, gout, hout, foldS_append, tapeOf_append, List.append_assoc]
  · rw [setReg_ne _ _ (by omega), t3 60 (by omega), g60]
  · simp only [lvF, setReg_eq]
    push_cast; ring
  · rw [setReg_ne _ _ (by omega), t3 j (by omega), gfr j (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), hfr j h1 h2]
  · simp only [setReg_arr]
    rw [t4 A hA a1' a2', garr A hA hA', harr A hA a0 a1' a2' hA']
  · simp only [lvF]
    rw [hfs, chSteps_succ]
    simp only [lvX, List.append_assoc]
  · simp only [lvF]
    exact hrest
  · refine Or.inr ⟨hiJ, fun κ hκ => EnvAt_of_arr (fun A h1 h2 => ?_) (genv κ hκ)⟩
    simp only [setReg_arr]
    have hk : (κ + 1) * (2 + 2 * T) ≤ 7 * (2 + 2 * T) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at hk
    exact t4 A (by omega) (by omega) (by omega)
  · -- the cost
    have hlen : ((lvEls gL T (chCut n p) i c).map fun el => el.2.1.length).sum = 26 := rfl
    rw [hlen] at tc
    have := a2
    simp only [List.length_cons, List.length_nil] at this
    simp only [lvBd]
    omega

end W1v

end IBC

end LinearQuerySynthesis
