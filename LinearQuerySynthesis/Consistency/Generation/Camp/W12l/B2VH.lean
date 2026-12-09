import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.DefsVH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.B2Main

set_option autoImplicit false

/-!
`mstepVH`, `stepsP_specVH`, `LInvVH`, `body_stepVH`, `pre_specVH`, **`first_holdsVH`**, **`firstStage_blocksVH`**:
the B2V port with `F1bVH` steps (`step_tripleVH`); the compile state is `EncH Z Zb` (registers `4, 5`
hold the widths; no instruction of the first stage writes them). `costFV`, `lvBdV`, `gh_costV`, `initPV`, `firstPV`
are B2V's, unchanged.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 W1v

set_option hygiene false in
local notation "WH" => PrmB.Wh n p
set_option hygiene false in
local notation "NI" => WireP.nIn n p (RS.rCh n p)

/-- **One `F1bVH` step after its shift.** -/
theorem mstepVH {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {K : ℕ} {T a Z Zb v W z0 z1 : ℕ} {kr B : ℕ}
    {tab : ℕ → ℕ} {e : Bool} (el : ℕ × List ℕ × Step) (σ : CSt) (hq : F1bVHFor P K)
    (hg : 8 ≤ el.1) (hga : el.1 + 2 + 2 * T ≤ a) (hW : 1 ≤ W) (hZb : Z ≤ Zb)
    (hfr : 64 + a + 8 * (szXP el.2.2.1 + 1) < 2 ^ Z)
    (hsh : el.2.2.2.2 < 2 ^ Z) (hLt : xpLtV el.2.2.2.1 Z Zb [] el.2.2.1) (hTab : el.2.2.2.1.TabOK)
    (hgood : W1v.Good W z0 z1 Z σ el.2.2) :
    Triple (fun s => ECtx Z s v kr B tab e ∧ EncH Z Zb 64 W z0 z1 σ s ∧ StaticE T s el)
      (.seq (sumR 71 el.2.1) (P el.1 T el.2.2.1 64 a))
      (fun s s' => EncH Z Zb 64 W z0 z1 (foldS W z0 z1 [el.2.2] σ).2 s' ∧
        s'.out = s.out ++ tapeOf e v kr B tab (foldS W z0 z1 [el.2.2] σ).1 ∧
        (∀ j < 64, s'.reg j = s.reg j) ∧ (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A))
      (costFV W z0 z1 K (v + cB Z) Z (cB Zb) [el.2.2] σ + el.2.1.length * (2 * cB Z)) := by
  obtain ⟨g, rs, q, E, sh⟩ := el
  simp only at hg hga hfr hsh hLt hTab hgood ⊢
  obtain ⟨hok, hvm, ht, hz0, hz1, hR, hk⟩ := hgood
  have hst := step_tripleVH (q := q) (b := 64) (a := a) (g := g) (T := T) (Z := Z) (Zb := Zb) (v := v) (sh := sh)
    (W := W) (z0 := z0) (z1 := z1) (E := E) (σ := σ) hq (le_refl 64) (by omega) (by omega) hW hZb hfr hsh hLt hTab
    hok hvm ht
    hz0 hz1 hR hk e kr B tab
  intro s ⟨hE, hEnc, hS⟩
  obtain ⟨hEnv, hne, hrs, hsum⟩ := hS
  simp only at hEnv hne hrs hsum
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hrun := sumR_run 71 Z (by omega) x xs s
    (fun y hy => ⟨by have := (hrs y hy).1; omega, by have := (hrs y hy).1; omega, (hrs y hy).2⟩)
    (by rw [hsum]; exact hsh)
  rw [hsum] at hrun
  set s1 := s.setReg 71 (sh : ℤ) with hs1
  have hpre : ECtx Z s1 v kr B tab e ∧ EnvAt s1 g T E ∧ EncH Z Zb 64 W z0 z1 σ s1 ∧ s1.reg (64 + 7) = sh :=
    ⟨ECtx_setReg (by omega) _ hE, hEnv, EncH_setReg (by omega) _ hEnc, by rw [hs1, setReg_eq]⟩
  obtain ⟨⟨p1, p2, p3, p4, -⟩, pc⟩ := hst s1 hpre
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [run_seq_val, hrun.1]; exact p1
  · rw [run_seq_val, hrun.1, p2]; rfl
  · intro j hj; rw [run_seq_val, hrun.1, p3 j hj, hs1, setReg_ne _ _ (by omega)]
  · intro A hA h1 h2; rw [run_seq_val, hrun.1, p4 A hA h1 h2, hs1]; rfl
  · rw [run_seq_cost, hrun.1]
    have := hrun.2
    simp only [costFV]
    omega

/-- **A list of `F1bVH` steps, each after its shift**, from the compile state `σ`. -/
theorem stepsP_specVH {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {K : ℕ} {T a Z Zb v W z0 z1 : ℕ} {kr B : ℕ}
    {tab : ℕ → ℕ} {e : Bool} (hW : 1 ≤ W) (hZb : Z ≤ Zb) (hP : F1bVHFor P K) :
    ∀ (L : List (ℕ × List ℕ × Step)) (σ : CSt),
      (∀ el ∈ L, 8 ≤ el.1 ∧ el.1 + 2 + 2 * T ≤ a) →
      (∀ el ∈ L, el.2.2.2.2 < 2 ^ Z ∧ xpLtV el.2.2.2.1 Z Zb [] el.2.2.1 ∧ el.2.2.2.1.TabOK ∧
        64 + a + 8 * (szXP el.2.2.1 + 1) < 2 ^ Z) →
      (∀ l₁ el l₂, L = l₁ ++ el :: l₂ → W1v.Good W z0 z1 Z (foldS W z0 z1 (l₁.map (·.2.2)) σ).2 el.2.2) →
      Triple (fun s => ECtx Z s v kr B tab e ∧ EncH Z Zb 64 W z0 z1 σ s ∧ ∀ el ∈ L, StaticE T s el)
        (stepsP P T a L)
        (fun s s' => EncH Z Zb 64 W z0 z1 (foldS W z0 z1 (L.map (·.2.2)) σ).2 s' ∧
          s'.out = s.out ++ tapeOf e v kr B tab (foldS W z0 z1 (L.map (·.2.2)) σ).1 ∧
          (∀ j < 64, s'.reg j = s.reg j) ∧ (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A))
        (costFV W z0 z1 K (v + cB Z) Z (cB Zb) (L.map (·.2.2)) σ +
          (L.map fun el => el.2.1.length).sum * (2 * cB Z))
  | [], σ, _, _, _ => by
    intro s hs
    refine ⟨⟨?_, ?_, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_⟩
    · simpa [stepsP, foldS_nil] using hs.2.1
    · simp [stepsP, foldS_nil, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil]
    · simp [stepsP]
  | el :: L, σ, hg, hL, hgood => by
    have h1 := mstepVH (P := P) (K := K) (T := T) (a := a) (Z := Z) (Zb := Zb) (v := v) (W := W) (z0 := z0)
      (z1 := z1) (kr := kr) (B := B) (tab := tab) (e := e) el σ hP
      (hg el (List.mem_cons_self ..)).1 (hg el (List.mem_cons_self ..)).2 hW hZb (hL el (List.mem_cons_self ..)).2.2.2
      (hL el (List.mem_cons_self ..)).1 (hL el (List.mem_cons_self ..)).2.1 (hL el (List.mem_cons_self ..)).2.2.1
      (by have := hgood [] el L rfl; rwa [List.map_nil, foldS_nil] at this)
    have ih := stepsP_specVH (P := P) (K := K) (T := T) (a := a) (Z := Z) (Zb := Zb) (v := v) (W := W)
      (z0 := z0) (z1 := z1) (kr := kr) (B := B) (tab := tab) (e := e) hW hZb hP L (foldS W z0 z1 [el.2.2] σ).2
      (fun x hx => hg x (List.mem_cons_of_mem _ hx))
      (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      (fun l₁ x l₂ hx => by
        have := hgood (el :: l₁) x l₂ (by rw [hx]; rfl)
        rw [List.map_cons, foldS_cons] at this
        exact this)
    intro s ⟨hE, hEnc, hS⟩
    have hg0 := hg el (List.mem_cons_self ..)
    obtain ⟨⟨q1, q2, q3, q4⟩, c1⟩ := h1 s ⟨hE, hEnc, hS el (List.mem_cons_self ..)⟩
    set s1 := ((Prog.seq (sumR 71 el.2.1) (P el.1 T el.2.2.1 64 a)).run s).val with hs1
    have hpre : ECtx Z s1 v kr B tab e ∧ EncH Z Zb 64 W z0 z1 (foldS W z0 z1 [el.2.2] σ).2 s1 ∧
        ∀ x ∈ L, StaticE T s1 x :=
      ⟨ECtx_of (fun j hj => q3 j (by omega)) (q4 0 (by omega) (by omega) (by omega)) hE, q1,
        fun x hx => StaticE_of (by have := (hg x (List.mem_cons_of_mem _ hx)).1; omega)
          (hg x (List.mem_cons_of_mem _ hx)).2 q3 q4 (hS x (List.mem_cons_of_mem _ hx))⟩
    obtain ⟨⟨r1, r2, r3, r4⟩, c2⟩ := ih s1 hpre
    have e : stepsP P T a (el :: L) = .seq (.seq (sumR 71 el.2.1) (P el.1 T el.2.2.1 64 a)) (stepsP P T a L) :=
      rfl
    have em : (el :: L).map (·.2.2) = [el.2.2] ++ L.map (·.2.2) := rfl
    rw [e, run_seq_val, run_seq_cost, em, W1v.foldS_append, costFV_append, ← hs1]
    refine ⟨⟨r1, ?_, fun j hj => (r3 j hj).trans (q3 j hj), fun A hA a1 a2 => (r4 A hA a1 a2).trans
      (q4 A hA a1 a2)⟩, ?_⟩
    · rw [r2, q2, W1v.tapeOf_append, List.append_assoc]
    · simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      omega

/-- **The loop invariant** at `i` levels left, ghost `a = (c, done)`. -/
def LInvVH (Z Zb v : ℕ) (e : Bool) (n p : ℕ) (Uin : UM n p) (T gL : ℕ) (s0 : St) (o0 : List Bool) (i : ℕ)
    (a : ℕ × List Step) (s : St) : Prop :=
  ECtx Z s v (NI * WH) NI (tab1 WH NI) e ∧
    EncH Z Zb 64 WH (NI * WH) (NI * WH + 1) (foldS WH (NI * WH) (NI * WH + 1) a.2 (initS WH NI)).2 s ∧
    s.out = o0 ++ tapeOf e v (NI * WH) NI (tab1 WH NI) (foldS WH (NI * WH) (NI * WH + 1) a.2 (initS WH NI)).1 ∧
    s.reg 60 = i ∧ s.reg 61 = a.1 ∧ (∀ j, 16 ≤ j → j < 44 → s.reg j = s0.reg j) ∧
    (∀ A < Lay.aL T, A ≠ 0 → A ≠ 1 → A ≠ 2 → (A < gL ∨ gL + 7 * (2 + 2 * T) ≤ A) → s.arr A = s0.arr A) ∧
    firstSteps n p Uin = a.2 ++ chSteps (chCut n p) i a.1 ∧
    LvT.ChFit (chCut n p) (PrmC.Mg n p) Z i a.1 ∧ Blk n p T gL i s

/-- **One iteration of the level loop.** -/
theorem body_stepVH {n p : ℕ} {Uin : UM n p} {T gL Z Zb v Kx Bl : ℕ} {e : Bool} {s0 : St} {o0 : List Bool}
    {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {PL : ℕ → ℕ → Prog} (hA : AddrP.AdmW n p Uin)
    (hP : F1bVHFor P Kx)
    (hPL : ∀ i < Prm.J n, LoadT PL n p T gL Bl i) (hgL : 8 ≤ gL) (hgLa : gL + 7 * (2 + 2 * T) ≤ Lay.aL T)
    (hZb : Z ≤ Zb) (hfrm : ∀ q ∈ [SelT.selX, LvT.lvAdX, PhT.phX, LvT.stAdX, ChT.childAX, CholT.cholX, ChT.childBX, LvT.chAdX],
      64 + Lay.aL T + 8 * (szXP q + 1) < 2 ^ Z)
    (hF1 : ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 Z Zb [] st.1)
    (hZ : 4 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + Lay.aL T + 64) < 2 ^ Z)
    (hv : v < 2 ^ Z) (hs0n : s0.reg 16 = n) (hs0p : s0.reg 17 = p) :
    ∀ i a s, LInvVH Z Zb v e n p Uin T gL s0 o0 (i + 1) a s →
      LInvVH Z Zb v e n p Uin T gL s0 o0 i (lvF n p i a) ((lvBody P PL T gL).run s).val ∧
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
  have hEnc8 : EncH Z Zb 64 WH (NI * WH) (NI * WH + 1) (foldS WH (NI * WH) (NI * WH + 1) done (initS WH NI)).2 s8 :=
    EncH_of (fun j h1 => gfr j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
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
    have := good_at (Z := Z) hA (by omega) hdec
    rwa [foldS_append] at this
  obtain ⟨⟨t1, t2, t3, t4⟩, tc⟩ := stepsP_specVH (P := P) (K := Kx) (T := T) (a := Lay.aL T) (Z := Z) (Zb := Zb)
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
    exact EncH_setReg (by omega) _ t1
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

/-- **Steps 1-3 and the loop registers**: the loop invariant at `J` levels left. -/
theorem pre_specVH {n p : ℕ} {Uin : UM n p} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {e : Bool} {gL Z Zb v Kx : ℕ}
    {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} (hA : AddrP.AdmW n p Uin)
    (hP : F1bVHFor P Kx) (hdT : (decEnv n p Uin).TabOK) (haT : (adEnv n p Uin).TabOK)
    (hgL : 8 ≤ gL) (hgLa : gL + 7 * (2 + 2 * T) ≤ Lay.aL T) (hgd : Lay.gB T Lay.kAd + 2 + 2 * T ≤ gL)
    (hZb : Z ≤ Zb) (hfrm : ∀ q ∈ [FirstWT.decWX, FirstWT.adWX], 64 + Lay.aL T + 8 * (szXP q + 1) < 2 ^ Z)
    (hF1 : ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 Z Zb [] st.1)
    (hZ : 4 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + Lay.aL T + 64) < 2 ^ Z)
    (hv : v < 2 ^ Z) (hfit : LvT.ChFit (chCut n p) (PrmC.Mg n p) Z (Prm.J n)
      (WireP.oA n p (RS.rCh n p))) :
    Triple (fun s => Pre1 T SS Ds e gL n p Uin v s ∧ s.reg 4 = Z ∧ s.reg 5 = Zb) (prePV P T)
      (fun s s' => LInvVH Z Zb v e n p Uin T gL s (s.out ++ tapeOf e v (NI * WH) NI (tab1 WH NI) [Gt.const 0, Gt.const 1])
          (Prm.J n) (WireP.oA n p (RS.rCh n p), decSteps n p Uin) s' ∧ s'.reg 20 = Prm.J n)
      (100 * (NI * WH + WH + 1) * cB Z + 10 * (v + cB Z) +
        (costFV WH (NI * WH) (NI * WH + 1) Kx (v + cB Z) Z (cB Zb) (decSteps n p Uin) (initS WH NI) +
          2 * (2 * cB Z)) +
        2 * (2 * cB Z)) := by
  rintro s ⟨⟨h0, h3, hB, h2, hblk⟩, h4z, h5z⟩
  obtain ⟨b16, b17, bC, -, bdec, bad, -⟩ := hB
  have c18 : s.reg 18 = WH := bC 0 (by omega)
  have c19 : s.reg 19 = NI := bC 1 (by omega)
  have c20 : s.reg 20 = Prm.J n := bC 2 (by omega)
  have c21 : s.reg 21 = WireP.oA n p (RS.rCh n p) := bC 3 (by omega)
  have hZ2 : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hW1 : 1 ≤ WH := WireM.Wh_pos
  have hst := kr_le_stH n p Uin
  have hWge := AddrP.Wh_ge n p
  have hoA : WireP.oA n p (RS.rCh n p) < 2 ^ Z := by
    have e1 : WireP.oA n p (RS.rCh n p) = NI + 5 := rfl
    have e2 := WireP.prog_length (n := n) (p := p) (r := RS.rCh n p) (AddrP.Mtop n p Uin)
    have e3 := stH_ge WH NI (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))
    have e4 : stH₁ n p Uin = stH WH NI (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) := rfl
    omega
  have gd : Lay.gB T Lay.kDec = 8 := by simp [Lay.gB, Lay.kDec]
  have ga : Lay.gB T Lay.kAd = 8 + (2 + 2 * T) := by simp [Lay.gB, Lay.kAd]
  -- 1: the initialisation
  obtain ⟨⟨i1, i2, i62, i64, i65, i66, i67, i69, i70, iar1, iar0, iarr, ireg, iout⟩, ic⟩ :=
    initPV_spec (Z := Z) (W := WH) (nI := NI) hW1 (by omega) (by omega) (by omega) s ⟨c18, c19⟩
  set sI := (initPV.run s).val with hsI
  -- 2: the constants
  obtain ⟨cv, cc⟩ := W1v.constP_spec (Z := Z) (v := v) e (NI * WH) NI (tab1 WH NI) hv sI
    ⟨by rw [ireg 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h0,
      by rw [ireg 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3⟩
  set sC := (W1v.constP.run sI).val with hsC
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
  have hEnc0 : EncV 64 WH (NI * WH) (NI * WH + 1) (initS WH NI) sC := by
    refine ⟨(rC 64).trans i64, (rC 65).trans i65, (rC 66).trans i66, (rC 67).trans i67,
      (rC 69).trans i69, (rC 70).trans i70,
      fillId_rows (fun i hi => by rw [aC]; exact iar1 i hi), fun i => ?_⟩
    rw [aC, iarr 2 (by omega) (by omega), h2]; simp [initS]
  have hEnc : EncH Z Zb 64 WH (NI * WH) (NI * WH + 1) (initS WH NI) sC :=
    ⟨hEnc0, by rw [rC, ireg 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h4z,
      by rw [rC, ireg 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5z⟩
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
  obtain ⟨⟨t1, t2, t3, t4⟩, tc⟩ := stepsP_specVH (P := P) (K := Kx) (T := T) (a := Lay.aL T) (Z := Z) (Zb := Zb)
    (v := v) (W := WH) (z0 := NI * WH) (z1 := NI * WH + 1) (kr := NI * WH) (B := NI) (tab := tab1 WH NI) (e := e)
    hW1 hZb hP (decEls n p Uin T) (initS WH NI)
    (by
      intro el hel
      simp only [decEls, List.mem_cons, List.not_mem_nil, or_false] at hel
      rcases hel with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩)
    (by
      intro el hel
      simp only [decEls, List.mem_cons, List.not_mem_nil, or_false] at hel
      rcases hel with rfl | rfl
      · exact ⟨by dsimp only; omega, hF1 _ (by rw [firstSteps_split]; simp [decSteps]), hdT, hfrm _ (by simp)⟩
      · exact ⟨by dsimp only; omega, hF1 _ (by rw [firstSteps_split]; simp [decSteps]), haT, hfrm _ (by simp)⟩)
    (by
      intro l₁ el l₂ hsplit
      have hdec : firstSteps n p Uin = l₁.map (·.2.2) ++ el.2.2 ::
          (l₂.map (·.2.2) ++ chSteps (chCut n p) (Prm.J n) (WireP.oA n p (RS.rCh n p))) := by
        rw [firstSteps_split, show decSteps n p Uin = (decEls n p Uin T).map (·.2.2) from rfl, hsplit]
        simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      exact good_at (Z := Z) hA (by omega) hdec)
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
      · exact ⟨by omega, by omega, by rw [d20]; exact natAbs_lt (by omega)⟩
      · exact ⟨by omega, by omega, by rw [d21]; exact natAbs_lt hoA⟩)
  set sL := ((movsP [(60, 20), (61, 21)]).run sD).val with hsL
  have mc' : (loopInitP.run sD).cost ≤ [(60, 20), (61, 21)].length * (2 * cB Z) := mc
  have rL : ∀ j, j ≠ 60 → j ≠ 61 → sL.reg j = sD.reg j := fun j a b => m2 j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro pr (rfl | rfl) <;> simp <;> omega)
  have ev : ((prePV P T).run s).val = sL := by
    simp only [prePV, run_seq_val]
    rw [← hsI, ← hsC, eD, ← hsD]
    rfl
  have ec : ((prePV P T).run s).cost = (initPV.run s).cost + (W1v.constP.run sI).cost +
      ((stepsP P T (Lay.aL T) (decEls n p Uin T)).run sC).cost + (loopInitP.run sD).cost := by
    simp only [prePV, run_seq_cost]
    rw [← hsI, ← hsC, eD, ← hsD]
    omega
  rw [ev, ec]
  refine ⟨⟨⟨ECtx_of (fun j hj => by rw [rL j (by omega) (by omega), t3 j (by omega)]) (by rw [m3, t4 0 (by omega)
      (by omega) (by omega)]) hE, EncH_of (fun j h1 => by rw [rL j (by omega) (by omega)]) (by rw [m3])
      (by rw [m3]) t1, ?_, ?_, ?_, fun j h1 h2 => ?_, fun A hA a0 a1 a2 hA' => ?_, firstSteps_split n p Uin,
      hfit, Or.inl ⟨rfl, fun A h1 h2 i => ?_⟩⟩, ?_⟩, ?_⟩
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

/-- **B2, `FirstStage(e, gL)`, for every admissible level block.** -/
theorem first_holdsVH {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {Dc : CData}
    (hC : COKVH Bd T Dc) (e : Bool) (gL : ℕ) (hgL : 8 ≤ gL) (hgLa : gL + 7 * (2 + 2 * T) ≤ Lay.aL T)
    (hgd : Lay.gB T Lay.kAd + 2 + 2 * T ≤ gL) : FirstStmtVH T SS Ds Dc e gL := by
  obtain ⟨P, Kx, hP⟩ := F1bVH_iff.1 hC.f1b
  obtain ⟨PL, KL, hPL⟩ := hC.lv gL (by omega)
  obtain ⟨cd, hcd⟩ := hC.dec.2
  obtain ⟨ca, hca⟩ := hC.ad.2
  obtain ⟨Sx, hSx⟩ : ∃ S, S = szXP FirstWT.decWX + szXP FirstWT.adWX + szXP SelT.selX + szXP LvT.lvAdX +
      szXP PhT.phX + szXP LvT.stAdX + szXP ChT.childAX + szXP CholT.cholX + szXP ChT.childBX + szXP LvT.chAdX :=
    ⟨_, rfl⟩
  refine ⟨firstPV P PL T gL, Kx + KL + 400, 64 + Lay.aL T + 8 * (Sx + 1) + 129, ?_⟩
  intro n p Uin hA Z Zb v hc0 hZb hv hZ hF1 hOff s ⟨h4z, h5z, hs⟩
  obtain ⟨-, hdT, -⟩ := hcd n p Uin hA
  obtain ⟨-, haT, -⟩ := hca n p Uin hA
  have hc0' : 64 + Lay.aL T + 8 * (Sx + 1) + 129 < 2 ^ Z := lt_of_le_of_lt hc0 Nat.lt_two_pow_self
  have hfrD : ∀ q ∈ [FirstWT.decWX, FirstWT.adWX], 64 + Lay.aL T + 8 * (szXP q + 1) < 2 ^ Z := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> omega
  have hfrL : ∀ q ∈ [SelT.selX, LvT.lvAdX, PhT.phX, LvT.stAdX, ChT.childAX, CholT.cholX, ChT.childBX, LvT.chAdX],
      64 + Lay.aL T + 8 * (szXP q + 1) < 2 ^ Z := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hfit : LvT.ChFit (chCut n p) (PrmC.Mg n p) Z (Prm.J n) (WireP.oA n p (RS.rCh n p)) :=
    chFit_of_off _ _ (W1v.chFit_cut n p _ _ _ _ (hC.chFit n p)) hOff
  have hZ2 : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hB := cB_ge Z
  -- 1-4: the pre-loop part
  obtain ⟨⟨hI, h20⟩, pc⟩ := pre_specVH (SS := SS) (Ds := Ds) (e := e) (gL := gL) (Z := Z) (Zb := Zb) (v := v)
    (Kx := Kx) (P := P) hA hP hdT haT hgL hgLa hgd hZb hfrD hF1 (by omega) hv hfit s ⟨hs, h4z, h5z⟩
  set sL := ((prePV P T).run s).val with hsL
  -- the level loop
  obtain ⟨Bl, hBl⟩ : ∃ Bl, Bl = KL * Dc.BdL n p * cB (Lay.Zlay T) := ⟨_, rfl⟩
  have hLoad : ∀ i < Prm.J n, LoadT PL n p T gL Bl i := fun i hi => by
    rw [hBl]; exact hPL 80 (Lay.aL T) (Lay.Zlay T) (by norm_num) hgLa (by omega) hC.hT (Zlay_lt T) n p i hi
  have hs16 : s.reg 16 = n := hs.2.2.1.1
  have hs17 : s.reg 17 = p := hs.2.2.1.2.1
  obtain ⟨hE, rc⟩ := rep_ghost (x := 20) (body := lvBody P PL T gL)
    (LInvVH Z Zb v e n p Uin T gL s (s.out ++ tapeOf e v (NI * WH) NI (tab1 WH NI) [Gt.const 0, Gt.const 1]))
    (lvF n p) (lvBdV n p Kx (v + cB Z) Z (cB Zb) Bl)
    (body_stepVH hA hP hLoad hgL hgLa hZb hfrL hF1 (by omega) hv hs16 hs17) (Prm.J n)
    (WireP.oA n p (RS.rCh n p), decSteps n p Uin) sL ⟨hI, h20⟩
  set sE := ((Prog.rep (.reg 20) (lvBody P PL T gL)).run sL).val with hsE
  rw [gh_costV] at rc
  obtain ⟨eE, eEnc, eout, -, -, efr, earr, efs, -, -⟩ := hE
  simp only [chSteps, List.append_nil] at efs
  rw [← efs, foldS_firstSteps] at eEnc
  rw [← efs] at eout
  -- 5: the wire base
  have e22 : sE.reg 22 = (Aw n p : ℤ) := (efr 22 (by omega) (by omega)).trans (hs.2.2.1.2.2.1 4 (by omega))
  have e64 : sE.reg 64 = ((fin1 n p (RS.rCh n p) Uin).1 : ℤ) := eEnc.1.1
  have e1 : sE.reg 1 = ((NI * WH : ℕ) : ℤ) := eE.2.1
  obtain ⟨c1, c2⟩ := fin1_counters n p Uin
  have hst := kr_le_stH n p Uin
  obtain ⟨f1, fc1⟩ := tr_opR .add 40 22 64 Z (by omega) (by omega) (by omega) sE
    ⟨by rw [e22]; exact natAbs_lt (by omega), by rw [e64]; exact natAbs_lt (by omega), by
      rw [e22, e64]; show ((Aw n p : ℤ) + ((fin1 n p (RS.rCh n p) Uin).1 : ℤ)).natAbs < _
      rw [← Nat.cast_add]; exact natAbs_lt (by omega)⟩
  set s1 := ((Prog.ins (.op .add (.reg 40) (.reg 22) (.reg 64))).run sE).val with hs1
  have s1_40 : s1.reg 40 = ((Aw n p + (fin1 n p (RS.rCh n p) Uin).1 : ℕ) : ℤ) := by
    rw [f1, setReg_eq, e22, e64]; push_cast; rfl
  have s1_1 : s1.reg 1 = ((NI * WH : ℕ) : ℤ) := by rw [f1, setReg_ne _ _ (by omega), e1]
  have hval : ((Aw n p + (fin1 n p (RS.rCh n p) Uin).1 : ℕ) : ℤ) - ((NI * WH : ℕ) : ℤ) =
      ((Aw n p + (WireM.wordCirc n p (RS.rCh n p) Uin).length : ℕ) : ℤ) := by
    rw [c1]; push_cast; ring
  obtain ⟨f2, fc2⟩ := tr_opR .sub 40 40 1 Z (by omega) (by omega) (by omega) s1
    ⟨by rw [s1_40]; exact natAbs_lt (by omega), by rw [s1_1]; exact natAbs_lt (by omega), by
      rw [s1_40, s1_1]; show (((Aw n p + (fin1 n p (RS.rCh n p) Uin).1 : ℕ) : ℤ) - ((NI * WH : ℕ) : ℤ)).natAbs < _
      rw [hval]; exact natAbs_lt (by omega)⟩
  set s2 := ((Prog.ins (.op .sub (.reg 40) (.reg 40) (.reg 1))).run s1).val with hs2
  -- the run
  have ev : ((firstPV P PL T gL).run s).val = s2 := by
    simp only [firstPV, finalP, run_seq_val]
    rw [← hsL, ← hsE, ← hs1]
  have ec : ((firstPV P PL T gL).run s).cost = ((prePV P T).run s).cost +
      ((Prog.rep (.reg 20) (lvBody P PL T gL)).run sL).cost +
      ((Prog.ins (.op .add (.reg 40) (.reg 22) (.reg 64))).run sE).cost +
      ((Prog.ins (.op .sub (.reg 40) (.reg 40) (.reg 1))).run s1).cost := by
    simp only [firstPV, finalP, run_seq_cost]
    rw [← hsL, ← hsE, ← hs1]
    omega
  rw [ev, ec]
  refine ⟨⟨?_, ?_, ?_, ⟨fun j hj hne => ?_, fun A hA hn => ?_⟩⟩, ?_⟩
  · rw [f2, f1]
    exact EncV_setReg (Or.inl (show (40 : ℕ) < 64 by norm_num)) _
      (EncV_setReg (Or.inl (show (40 : ℕ) < 64 by norm_num)) _ eEnc.1)
  · rw [f2, W1v.setReg_out, f1, W1v.setReg_out, eout]
    conv_rhs => rw [foldS_firstSteps_gates, tapeOf_cons2]
    rw [List.append_assoc]
  · show s2.reg 40 = _
    rw [f2, setReg_eq]
    show s1.reg 40 - s1.reg 1 = _
    rw [s1_40, s1_1, hval, (bases n p Uin).1, gates1_tab, List.length_map]
  · have hj40 : j ≠ 40 := fun h => hne (by rw [h]; rfl)
    rw [f2, setReg_ne _ _ hj40, f1, setReg_ne _ _ hj40]
    rcases hj with rfl | rfl | ⟨h1, h2⟩
    · rw [eE.1, hs.1]
    · rw [eE.2.2.2.1, hs.2.1]
    · exact efr j h1 h2
  · simp only [not_or, not_and, not_lt] at hn
    rw [f2, W1v.setReg_arr, f1, W1v.setReg_arr]
    exact earr A hA hn.1 hn.2.1 hn.2.2.1 (by
      by_cases h : gL ≤ A
      · exact Or.inr (hn.2.2.2 h)
      · exact Or.inl (by omega))
  · -- the cost
    have hcf : costFV WH (NI * WH) (NI * WH + 1) Kx (v + cB Z) Z (cB Zb) (firstSteps n p Uin) (initS WH NI) =
        costFV WH (NI * WH) (NI * WH + 1) Kx (v + cB Z) Z (cB Zb) (decSteps n p Uin) (initS WH NI) +
          costFV WH (NI * WH) (NI * WH + 1) Kx (v + cB Z) Z (cB Zb)
            (chSteps (chCut n p) (Prm.J n) (WireP.oA n p (RS.rCh n p)))
            (foldS WH (NI * WH) (NI * WH + 1) (decSteps n p Uin) (initS WH NI)).2 := by
      rw [firstSteps_split, costFV_append]
    have hce := costFV_eq WH (NI * WH) (NI * WH + 1) Kx (v + cB Z) Z (cB Zb) (firstSteps n p Uin) (initS WH NI)
    rw [foldS_firstSteps] at hce
    have hm := Nat.mul_le_mul_left (Kx * (v + cB Z)) (Phi_fin n p Uin)
    rw [Nat.mul_add (Kx * (v + cB Z))] at hm
    have hadd : stepsCostMV WH (NI * WH) (NI * WH + 1) ((Kx + KL + 400) * (v + cB Z)) Z ((Kx + KL + 400) * cB Zb)
        (firstSteps n p Uin) (initS WH NI) = stepsCostMV WH (NI * WH) (NI * WH + 1) (Kx * (v + cB Z)) Z
          ((Kx + KL + 400) * cB Zb) (firstSteps n p Uin) (initS WH NI) +
          obSumV WH (firstSteps n p Uin) * ((KL + 400) * (v + cB Z)) := by
      rw [show (Kx + KL + 400) * (v + cB Z) = Kx * (v + cB Z) + (KL + 400) * (v + cB Z) by ring, stepsCostMV_add]
    have hmb := stepsCostMV_mono WH (NI * WH) (NI * WH + 1) (Zs := Z) (le_refl (Kx * (v + cB Z)))
      (Nat.mul_le_mul_right (cB Zb) (show Kx ≤ Kx + KL + 400 by omega)) (firstSteps n p Uin) (initS WH NI)
    have hob : 8 * Prm.J n + 2 ≤ obSumV WH (firstSteps n p Uin) := by
      have := length_le_obSumV WH (firstSteps n p Uin); rw [_root_.LinearQuerySynthesis.IBC.W12f.first_length] at this; exact this
    have hWge := AddrP.Wh_ge n p
    have hJZ : Prm.J n < 2 ^ Z := by omega
    have hacc : acc 20 (Prm.J n) ≤ 2 * Z + 1 := acc_le' (by omega) (natAbs_lt hJZ)
    have hcN : cN (Prm.J n) 1 ≤ cB Z := cN_le_cB hJZ (by omega)
    have q1 : obSumV WH (firstSteps n p Uin) * ((KL + 400) * (v + cB Z)) =
        KL * (obSumV WH (firstSteps n p Uin) * (v + cB Z)) + 400 * (obSumV WH (firstSteps n p Uin) * (v + cB Z)) := by
      ring
    have q2 : (8 * Prm.J n + 2) * (v + cB Z) ≤ obSumV WH (firstSteps n p Uin) * (v + cB Z) :=
      Nat.mul_le_mul_right _ hob
    have q3 : (8 * Prm.J n + 2) * (v + cB Z) = 8 * (Prm.J n * (v + cB Z)) + 2 * (v + cB Z) := by ring
    have q4 : Prm.J n * cB Z ≤ Prm.J n * (v + cB Z) := Nat.mul_le_mul_left _ (by omega)
    have q5 : Prm.J n * cN (Prm.J n) 1 ≤ Prm.J n * cB Z := Nat.mul_le_mul_left _ hcN
    have q6 : Prm.J n * (100 * cB Z + Bl) = 100 * (Prm.J n * cB Z) + KL * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) := by
      rw [hBl]; ring
    have q8 : (Kx + KL + 400) * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) =
        Kx * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) + KL * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) +
          400 * (Prm.J n * Dc.BdL n p * cB (Lay.Zlay T)) := by ring
    have q9 : (Kx + KL + 400) * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z) =
        Kx * (v + cB Z) * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin) + Kx * (v + cB Z) +
          KL * (((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z)) +
          400 * (((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z)) := by ring
    have q10 : (NI * WH + WH + 1) * cB Z ≤
        ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z) :=
      Nat.mul_le_mul (by omega) (by omega)
    have q10' : 100 * (NI * WH + WH + 1) * cB Z = 100 * ((NI * WH + WH + 1) * cB Z) := by ring
    have q11 : v + cB Z ≤ ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [hadd, q8, q9]
    rw [q10'] at pc
    rw [q6] at rc
    omega

/-- **B2VH in `BlocksHoldVH`**: the first stage of both passes, at the level blocks `kL0` and `kL1`. -/
theorem firstStage_blocksVH : ∀ (Bd : ℕ → ℕ → ℕ) (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData),
    HypsVH Bd T SS Ds Dc → ∀ e, FirstStmtVH T SS Ds Dc e (Lay.gB T (if e then Lay.kL1 else Lay.kL0)) := by
  intro Bd T SS Ds Dc hH e
  refine first_holdsVH hH.1 e _ ?_ ?_ ?_ <;> cases e <;>
    simp only [Lay.gB, Lay.aL, Lay.kL1, Lay.kL0, Lay.kAd, Bool.false_eq_true, ite_true, ite_false] <;> omega

end W12l

end IBC

end LinearQuerySynthesis

