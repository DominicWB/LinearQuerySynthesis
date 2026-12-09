import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Mach
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.BlocksV
import LinearQuerySynthesis.Consistency.Generation.W1vB.Main

set_option autoImplicit false

/-!
* `costFV` (`costF` with `F1bV`'s per-step charge: traffic `szXP q (ob + 1)`, the wide constants
 `K szXP q xpBg E Zs [] q mb`), `costFV_append`, `Phi_oneV`, **`costFV_eq`** (`costFV` is `stepsCostMV` plus the
 counter advance), `obSumV`, `stepsCostMV_add`, `length_le_obSumV`;
* `EncV_setReg`, `EncV_of` (`Enc_setReg`, `Enc_of` on `EncV`);
* **`mstepV`**, **`stepsP_specV`**: `mstep`, `stepsP_spec` with `F1bV` step (`step_tripleV`): one
 constant `K` for all templates, the template bound `xpLtV … Z Zb` and the frame
 `64 + a + 8 (szXP q + 1) < 2^Z` per step in place of `F1bFor`, `RT.XP.Lt … Z`, `W < Z`;
* `initCV`, `initPV`, **`initPV_spec`**: `initC`, `initP` without the doubling loop `pow2P` (register
 `68 = 2^W`), so with `W < 2^Z` in place of `W < Z`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 W1v

/-! ### The cost of two-width steps -/

/--
 **The cost of a list of steps as `F1bV` charges it** at constant `K`, multipliers `m`, `mb`, index
width `Zs`.
-/
noncomputable def costFV (W z0 z1 K m Zs mb : ℕ) : List Step → CSt → ℕ
  | [], _ => 0
  | st :: l, σ =>
    (stepV st.2.1 st.2.2 st.1 W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost +
      K * (szXP st.1 * (RT.XP.ob st.2.1 [] st.1 + 1) +
        (stepV st.2.1 st.2.2 st.1 W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.1.1.length +
        ((stepV st.2.1 st.2.2 st.1 W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.2.1.length + 1) *
          (W + 1)) * m + K * szXP st.1 * xpBg st.2.1 Zs [] st.1 * mb +
      costFV W z0 z1 K m Zs mb l (foldS W z0 z1 [st] σ).2

theorem costFV_append (W z0 z1 K m Zs mb : ℕ) : ∀ (l₁ l₂ : List Step) (σ : CSt),
    costFV W z0 z1 K m Zs mb (l₁ ++ l₂) σ =
      costFV W z0 z1 K m Zs mb l₁ σ + costFV W z0 z1 K m Zs mb l₂ (foldS W z0 z1 l₁ σ).2
  | [], l₂, σ => by simp [costFV, foldS]
  | st :: l₁, l₂, σ => by
    simp only [List.cons_append, costFV]
    rw [costFV_append W z0 z1 K m Zs mb l₁ l₂, W1v.foldS_cons W z0 z1 st l₁ σ]
    dsimp only
    omega

/--  One step advances the counters by its gates and instructions (`Phi_one` on `stepV`). -/
theorem Phi_oneV (W z0 z1 : ℕ) (st : Step) (σ : CSt) :
    W1v.Phi W (foldS W z0 z1 [st] σ).2 = W1v.Phi W σ +
      ((stepV st.2.1 st.2.2 st.1 W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.1.1.length +
        (stepV st.2.1 st.2.2 st.1 W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.2.1.length * (W + 1)) := by
  rw [foldS_one, stepV_val']
  obtain ⟨k, R, vm, t, nv⟩ := σ
  simp only [W1v.Phi, Step.xs]
  ring

/-- **`costFV` is `stepsCostMV` plus the counter advance.** -/
theorem costFV_eq (W z0 z1 K m Zs mb : ℕ) : ∀ (l : List Step) (σ : CSt),
    costFV W z0 z1 K m Zs mb l σ + K * m * W1v.Phi W σ =
      stepsCostMV W z0 z1 (K * m) Zs (K * mb) l σ + K * m * W1v.Phi W (foldS W z0 z1 l σ).2
  | [], σ => by simp [costFV, stepsCostMV, foldS]
  | st :: l, σ => by
    have ih := costFV_eq W z0 z1 K m Zs mb l (foldS W z0 z1 [st] σ).2
    have hP := Phi_oneV W z0 z1 st σ
    rw [W1v.foldS_cons W z0 z1 st l σ]
    simp only [costFV, stepsCostMV]
    rw [hP] at ih
    generalize (stepV st.2.1 st.2.2 st.1 W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2) = c at ih ⊢
    linarith [ih]

/-- The traffic term of `stepsCostMV`, independent of the compile state. -/
def obSumV (W : ℕ) (l : List Step) : ℕ :=
  (l.map fun st => szXP st.1 * (RT.XP.ob st.2.1 [] st.1 + 1) + W + 1).sum

theorem stepsCostMV_add (W z0 z1 m m' Zs mb : ℕ) : ∀ (l : List Step) (σ : CSt),
    stepsCostMV W z0 z1 (m + m') Zs mb l σ = stepsCostMV W z0 z1 m Zs mb l σ + obSumV W l * m'
  | [], σ => by simp [stepsCostMV, obSumV]
  | st :: l, σ => by
    simp only [stepsCostMV, obSumV, List.map_cons, List.sum_cons]
    rw [stepsCostMV_add W z0 z1 m m' Zs mb l]
    simp only [obSumV]
    ring

theorem length_le_obSumV (W : ℕ) : ∀ l : List Step, l.length ≤ obSumV W l
  | [] => le_rfl
  | st :: l => by
    have := length_le_obSumV W l
    simp only [obSumV, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    omega

/-! ### Frames of the compile state -/

theorem EncV_setReg {b W z0 z1 : ℕ} {σ : CSt} {s : St} {d : ℕ} (hd : d < b ∨ b + 7 ≤ d) (x : ℤ)
    (h : EncV b W z0 z1 σ s) : EncV b W z0 z1 σ (s.setReg d x) := by
  obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h7, h8⟩ <;> rw [W1v.setReg_ne _ _ (by omega)] <;> assumption

theorem EncV_of {b W z0 z1 : ℕ} {σ : CSt} {s s' : St} (hr : ∀ j, b ≤ j → j < b + 7 → s'.reg j = s.reg j)
    (h1 : s'.arr 1 = s.arr 1) (h2 : s'.arr 2 = s.arr 2) (h : EncV b W z0 z1 σ s) : EncV b W z0 z1 σ s' := by
  obtain ⟨a0, a1, a2, a3, a5, a6, a7, a8⟩ := h
  refine ⟨by rw [hr b le_rfl (by omega)]; exact a0, by rw [hr (b + 1) (by omega) (by omega)]; exact a1,
    by rw [hr (b + 2) (by omega) (by omega)]; exact a2, by rw [hr (b + 3) (by omega) (by omega)]; exact a3,
    by rw [hr (b + 5) (by omega) (by omega)]; exact a5, by rw [hr (b + 6) (by omega) (by omega)]; exact a6,
    fun i hi => ⟨(a7 i hi).1, fun j hj => ?_⟩, fun i => by rw [h2]; exact a8 i⟩
  show s'.arr 1 _ = _
  rw [h1]; exact (a7 i hi).2 j hj

/-- **One `F1bV` step after its shift.** -/
theorem mstepV {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {K : ℕ} {T a Z Zb v W z0 z1 : ℕ} {kr B : ℕ}
    {tab : ℕ → ℕ} {e : Bool} (el : ℕ × List ℕ × Step) (σ : CSt) (hq : F1bVFor P K)
    (hg : 8 ≤ el.1) (hga : el.1 + 2 + 2 * T ≤ a) (hW : 1 ≤ W) (hZb : Z ≤ Zb)
    (hfr : 64 + a + 8 * (szXP el.2.2.1 + 1) < 2 ^ Z)
    (hsh : el.2.2.2.2 < 2 ^ Z) (hLt : xpLtV el.2.2.2.1 Z Zb [] el.2.2.1) (hTab : el.2.2.2.1.TabOK)
    (hgood : W1v.Good W z0 z1 Z σ el.2.2) :
    Triple (fun s => ECtx Z s v kr B tab e ∧ EncV 64 W z0 z1 σ s ∧ StaticE T s el)
      (.seq (sumR 71 el.2.1) (P el.1 T el.2.2.1 64 a))
      (fun s s' => EncV 64 W z0 z1 (foldS W z0 z1 [el.2.2] σ).2 s' ∧
        s'.out = s.out ++ tapeOf e v kr B tab (foldS W z0 z1 [el.2.2] σ).1 ∧
        (∀ j < 64, s'.reg j = s.reg j) ∧ (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A))
      (costFV W z0 z1 K (v + cB Z) Z (cB Zb) [el.2.2] σ + el.2.1.length * (2 * cB Z)) := by
  obtain ⟨g, rs, q, E, sh⟩ := el
  simp only at hg hga hfr hsh hLt hTab hgood ⊢
  obtain ⟨hok, hvm, ht, hz0, hz1, hR, hk⟩ := hgood
  have hst := step_tripleV (q := q) (b := 64) (a := a) (g := g) (T := T) (Z := Z) (Zb := Zb) (v := v) (sh := sh)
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
  have hpre : ECtx Z s1 v kr B tab e ∧ EnvAt s1 g T E ∧ EncV 64 W z0 z1 σ s1 ∧ s1.reg (64 + 7) = sh :=
    ⟨ECtx_setReg (by omega) _ hE, hEnv, EncV_setReg (by omega) _ hEnc, by rw [hs1, setReg_eq]⟩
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

/-- **A list of `F1bV` steps, each after its shift**, from the compile state `σ`. -/
theorem stepsP_specV {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {K : ℕ} {T a Z Zb v W z0 z1 : ℕ} {kr B : ℕ}
    {tab : ℕ → ℕ} {e : Bool} (hW : 1 ≤ W) (hZb : Z ≤ Zb) (hP : F1bVFor P K) :
    ∀ (L : List (ℕ × List ℕ × Step)) (σ : CSt),
      (∀ el ∈ L, 8 ≤ el.1 ∧ el.1 + 2 + 2 * T ≤ a) →
      (∀ el ∈ L, el.2.2.2.2 < 2 ^ Z ∧ xpLtV el.2.2.2.1 Z Zb [] el.2.2.1 ∧ el.2.2.2.1.TabOK ∧
        64 + a + 8 * (szXP el.2.2.1 + 1) < 2 ^ Z) →
      (∀ l₁ el l₂, L = l₁ ++ el :: l₂ → W1v.Good W z0 z1 Z (foldS W z0 z1 (l₁.map (·.2.2)) σ).2 el.2.2) →
      Triple (fun s => ECtx Z s v kr B tab e ∧ EncV 64 W z0 z1 σ s ∧ ∀ el ∈ L, StaticE T s el)
        (stepsP P T a L)
        (fun s s' => EncV 64 W z0 z1 (foldS W z0 z1 (L.map (·.2.2)) σ).2 s' ∧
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
    have h1 := mstepV (P := P) (K := K) (T := T) (a := a) (Z := Z) (Zb := Zb) (v := v) (W := W) (z0 := z0)
      (z1 := z1) (kr := kr) (B := B) (tab := tab) (e := e) el σ hP
      (hg el (List.mem_cons_self ..)).1 (hg el (List.mem_cons_self ..)).2 hW hZb (hL el (List.mem_cons_self ..)).2.2.2
      (hL el (List.mem_cons_self ..)).1 (hL el (List.mem_cons_self ..)).2.1 (hL el (List.mem_cons_self ..)).2.2.1
      (by have := hgood [] el L rfl; rwa [List.map_nil, foldS_nil] at this)
    have ih := stepsP_specV (P := P) (K := K) (T := T) (a := a) (Z := Z) (Zb := Zb) (v := v) (W := W)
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
    have hpre : ECtx Z s1 v kr B tab e ∧ EncV 64 W z0 z1 (foldS W z0 z1 [el.2.2] σ).2 s1 ∧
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

/-! ### The initialisation -/

/-- `kr := n_in · W` (register `1`), `B := n_in` (register `2`). -/
def initA : Prog := .seq (.ins (.op .mul (.reg 1) (.reg 19) (.reg 18))) (.ins (.mov (.reg 2) (.reg 19)))

/-- Array `1` the identity on `[0, kr)`, array `0` the table `tab1`. -/
def initB : Prog := .seq (fillP 1 46 1 (.reg 46)) fillTabP

/-- The compile-state registers `64 … 70` and register `62 := 0`. -/
def initCV : Prog :=
  .seq (.ins (.op .add (.reg 64) (.reg 1) (.imm 2))) (.seq (.ins (.mov (.reg 65) (.reg 18)))
    (.seq (.ins (.mov (.reg 66) (.reg 1))) (.seq (.ins (.op .add (.reg 67) (.reg 1) (.imm 1)))
      (.seq (.ins (.mov (.reg 69) (.reg 19))) (.seq (.ins (.mov (.reg 70) (.reg 19)))
        (.ins (.mov (.reg 62) (.imm 0))))))))

/-- **The initialisation of the first stage.** -/
def initPV : Prog := .seq initA (.seq initB initCV)

/-- The state `initC` leaves. -/
def initCStV (s : St) (W nI : ℕ) : St :=
  ((((((s.setReg 64 ((nI * W + 2 : ℕ) : ℤ)).setReg 65 (W : ℤ)).setReg 66 ((nI * W : ℕ) : ℤ)).setReg 67
    ((nI * W + 1 : ℕ) : ℤ)).setReg 69 (nI : ℤ)).setReg 70 (nI : ℤ)).setReg 62 0

theorem initCV_spec {Z W nI : ℕ} (hW1 : 1 ≤ W) (hW : W < 2 ^ Z) (hkZ : nI * W + 2 < 2 ^ Z) (h128 : 128 < 2 ^ Z) :
    Triple (fun s => s.reg 1 = ((nI * W : ℕ) : ℤ) ∧ s.reg 18 = W ∧ s.reg 19 = nI) initCV
      (fun s s' => s' = initCStV s W nI) (14 * cB Z) := by
  have hnI : nI < 2 ^ Z := by
    have : nI ≤ nI * W := Nat.le_mul_of_pos_right _ hW1; omega
  let Q : St → Prop := fun s => s.reg 1 = ((nI * W : ℕ) : ℤ) ∧ s.reg 18 = W ∧ s.reg 19 = nI
  have hQ : ∀ (s : St) (d : ℕ) (x : ℤ), d ≠ 1 → d ≠ 18 → d ≠ 19 → Q s → Q (s.setReg d x) :=
    fun s d x h1 h2 h3 hs => ⟨by rw [setReg_ne _ _ (Ne.symm h1)]; exact hs.1,
      by rw [setReg_ne _ _ (Ne.symm h2)]; exact hs.2.1, by rw [setReg_ne _ _ (Ne.symm h3)]; exact hs.2.2⟩
  have t1 : Triple Q (.ins (.op .add (.reg 64) (.reg 1) (.imm 2)))
      (fun s s' => s' = s.setReg 64 ((nI * W + 2 : ℕ) : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_opI .add 64 1 Z 2 (by omega) (by omega) (natAbs_lt (x := 2) (by omega)))
      (fun s hs => ⟨by rw [hs.1]; exact natAbs_lt (by omega), by
        rw [hs.1]; show (((nI * W : ℕ) : ℤ) + 2).natAbs < _; omega⟩)
      (fun s s' hs h => by rw [h, hs.1]; push_cast; rfl) le_rfl
  have t2 : Triple Q (.ins (.mov (.reg 65) (.reg 18))) (fun s s' => s' = s.setReg 65 (W : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_movR 65 18 Z (by omega) (by omega)) (fun s hs => by rw [hs.2.1]; exact natAbs_lt hW)
      (fun s s' hs h => by rw [h, hs.2.1]) le_rfl
  have t3 : Triple Q (.ins (.mov (.reg 66) (.reg 1))) (fun s s' => s' = s.setReg 66 ((nI * W : ℕ) : ℤ))
      (2 * cB Z) :=
    Triple.weaken (tr_movR 66 1 Z (by omega) (by omega)) (fun s hs => by rw [hs.1]; exact natAbs_lt (by omega))
      (fun s s' hs h => by rw [h, hs.1]) le_rfl
  have t4 : Triple Q (.ins (.op .add (.reg 67) (.reg 1) (.imm 1)))
      (fun s s' => s' = s.setReg 67 ((nI * W + 1 : ℕ) : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_opI .add 67 1 Z 1 (by omega) (by omega) (natAbs_lt (x := 1) (by omega)))
      (fun s hs => ⟨by rw [hs.1]; exact natAbs_lt (by omega), by
        rw [hs.1]; show (((nI * W : ℕ) : ℤ) + 1).natAbs < _; omega⟩)
      (fun s s' hs h => by rw [h, hs.1]; push_cast; rfl) le_rfl
  have t6 : Triple Q (.ins (.mov (.reg 69) (.reg 19))) (fun s s' => s' = s.setReg 69 (nI : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_movR 69 19 Z (by omega) (by omega)) (fun s hs => by rw [hs.2.2]; exact natAbs_lt hnI)
      (fun s s' hs h => by rw [h, hs.2.2]) le_rfl
  have t7 : Triple Q (.ins (.mov (.reg 70) (.reg 19))) (fun s s' => s' = s.setReg 70 (nI : ℤ)) (2 * cB Z) :=
    Triple.weaken (tr_movR 70 19 Z (by omega) (by omega)) (fun s hs => by rw [hs.2.2]; exact natAbs_lt hnI)
      (fun s s' hs h => by rw [h, hs.2.2]) le_rfl
  have t8 : Triple Q (.ins (.mov (.reg 62) (.imm 0))) (fun s s' => s' = s.setReg 62 0) (2 * cB Z) :=
    Triple.weaken (tr_movI 62 Z 0 (by omega) (natAbs_lt (x := 0) (by omega))) (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl
  have h := Triple.seqEq t1 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs)
    (Triple.seqEq t2 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs)
    (Triple.seqEq t3 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs)
    (Triple.seqEq t4 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs)
    (Triple.seqEq t6 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs)
    (Triple.seqEq t7 (fun s hs => hQ s _ _ (by omega) (by omega) (by omega) hs) t8)))))
  exact Triple.weaken h (fun s hs => hs) (fun s s' _ e => e) (by omega)

/-- **The initialisation of the first stage.** -/
theorem initPV_spec {Z W nI : ℕ} (hW1 : 1 ≤ W) (hW : W < 2 ^ Z) (hkZ : nI * W + 2 < 2 ^ Z) (h128 : 128 < 2 ^ Z) :
    Triple (fun s => s.reg 18 = W ∧ s.reg 19 = nI) initPV
      (fun s s' => s'.reg 1 = ((nI * W : ℕ) : ℤ) ∧ s'.reg 2 = nI ∧ s'.reg 62 = 0 ∧
        s'.reg 64 = ((nI * W + 2 : ℕ) : ℤ) ∧ s'.reg 65 = W ∧ s'.reg 66 = ((nI * W : ℕ) : ℤ) ∧
        s'.reg 67 = ((nI * W + 1 : ℕ) : ℤ) ∧ s'.reg 69 = nI ∧ s'.reg 70 = nI ∧
        (∀ i < nI * W, s'.arr 1 i = (i : ℤ)) ∧ (∀ t < nI * W, s'.arr 0 t = ((tab1 W nI t : ℕ) : ℤ)) ∧
        (∀ A, A ≠ 0 → A ≠ 1 → s'.arr A = s.arr A) ∧
        (∀ j < 64, j ≠ 1 → j ≠ 2 → j ≠ 46 → j ≠ 47 → j ≠ 62 → s'.reg j = s.reg j) ∧ s'.out = s.out)
      (100 * (nI * W + W + 1) * cB Z) := by
  rintro s ⟨h18, h19⟩
  have hZ1 : 1 ≤ Z := by
    rcases Nat.eq_zero_or_pos Z with h | h
    · rw [h] at h128; norm_num at h128
    · exact h
  have hnI : nI < 2 ^ Z := by
    have : nI ≤ nI * W := Nat.le_mul_of_pos_right _ hW1; omega
  have hB := cB_ge Z
  -- A
  have tA := Triple.seqEq (tr_opR .mul 1 19 18 Z (by omega) (by omega) (by omega))
    (pre₂ := fun s => (s.reg 19).natAbs < 2 ^ Z)
    (fun s hs => by rw [setReg_ne _ _ (by omega)]; exact hs.1) (tr_movR 2 19 Z (by omega) (by omega))
  obtain ⟨eA, cA⟩ := tA s ⟨by rw [h19]; exact natAbs_lt hnI, by rw [h18]; exact natAbs_lt hW, by
    rw [h19, h18]; show ((nI : ℤ) * (W : ℤ)).natAbs < _; rw [← Nat.cast_mul]; exact natAbs_lt (by omega)⟩
  set sA := (initA.run s).val with hsA
  have hsA' : sA = (s.setReg 1 ((nI * W : ℕ) : ℤ)).setReg 2 (nI : ℤ) := by
    rw [hsA, initA, eA]; simp only [Op.app, h19, h18, setReg_ne _ _ (show (19 : ℕ) ≠ 1 by omega)]; push_cast; rfl
  have hsA1 : sA.reg 1 = ((nI * W : ℕ) : ℤ) := by rw [hsA', setReg_ne _ _ (by omega), setReg_eq]
  have hsA2 : sA.reg 2 = (nI : ℤ) := by rw [hsA', setReg_eq]
  have rA : ∀ j, j ≠ 1 → j ≠ 2 → sA.reg j = s.reg j := fun j h1 h2 => by
    rw [hsA', setReg_ne _ _ h2, setReg_ne _ _ h1]
  -- B: the two fills
  obtain ⟨⟨f1, -, f3, f4, f5⟩, cB1⟩ := fillP_spec (A := 1) (c := 46) (d := 1) (Z := Z) (L := nI * W)
    (x := .reg 46) (f := fun i => (i : ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun t i h => h) (fun t i h hi => by show acc 46 (t.reg 46) ≤ _; rw [h]; exact acc_le' (by omega) (natAbs_lt (by omega)))
    (fun i hi => natAbs_lt (by omega)) sA hsA1
  set sB1 := ((fillP 1 46 1 (.reg 46)).run sA).val with hsB1
  have rB1 : ∀ j, j ≠ 46 → sB1.reg j = sA.reg j := f4
  obtain ⟨⟨g1, g2, g3, g4⟩, cB2⟩ := fillTabP_spec (Z := Z) (L := nI * W) (W := W) (K := nI) (by omega) hW hnI
    (by omega) sB1 ⟨(by rw [rB1 1 (by omega), hsA1]), (by
      rw [rB1 18 (by omega), rA 18 (by omega) (by omega)]; exact h18), (by
      rw [rB1 19 (by omega), rA 19 (by omega) (by omega)]; exact h19)⟩
  set sB := (fillTabP.run sB1).val with hsB
  have rB : ∀ j, j ≠ 46 → j ≠ 47 → sB.reg j = sA.reg j := fun j h1 h2 => (g3 j h1 h2).trans (rB1 j h1)
  -- C
  obtain ⟨eC, cC⟩ := initCV_spec (Z := Z) (W := W) (nI := nI) hW1 hW hkZ h128 sB
    ⟨(by rw [rB 1 (by omega) (by omega), hsA1]), (by
      rw [rB 18 (by omega) (by omega), rA 18 (by omega) (by omega)]; exact h18), (by
      rw [rB 19 (by omega) (by omega), rA 19 (by omega) (by omega)]; exact h19)⟩
  have eP : (initPV.run s).val = initCStV sB W nI := by
    rw [initPV, run_seq_val, run_seq_val, ← hsA]
    show (initCV.run (initB.run sA).val).val = _
    rw [initB, run_seq_val, ← hsB1, ← hsB, eC]
  have cP : (initPV.run s).cost = (initA.run s).cost + ((fillP 1 46 1 (.reg 46)).run sA).cost +
      (fillTabP.run sB1).cost + (initCV.run sB).cost := by
    simp only [initPV, initB, run_seq_cost, run_seq_val]
    rw [← hsA, ← hsB1, ← hsB]
    omega
  rw [eP, cP]
  have v62 : (initCStV sB W nI).reg 62 = 0 := by simp only [initCStV, setReg_eq]
  have cR : ∀ j, j ≠ 62 → (j < 64 ∨ 70 < j) → (initCStV sB W nI).reg j = sB.reg j := fun j h62 hj => by
    unfold initCStV
    rw [setReg_ne _ _ h62, setReg_ne _ _ (by omega), setReg_ne _ _ (by omega),
      setReg_ne _ _ (by omega), setReg_ne _ _ (by omega), setReg_ne _ _ (by omega), setReg_ne _ _ (by omega)]
  refine ⟨⟨?_, ?_, v62, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [cR 1 (by omega) (by omega), rB 1 (by omega) (by omega), hsA1]
  · rw [cR 2 (by omega) (by omega), rB 2 (by omega) (by omega), hsA2]
  · simp only [initCStV, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · simp only [initCStV, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · simp only [initCStV, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · simp only [initCStV, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · simp only [initCStV, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · simp only [initCStV, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg]; norm_num
  · intro i hi; simp only [initCStV, W1v.setReg_arr]; rw [g2 1 (by omega)]; exact f1 i hi
  · intro t ht; simp only [initCStV, W1v.setReg_arr]; exact g1 t ht
  · intro A h0 h1; simp only [initCStV, W1v.setReg_arr]; rw [g2 A h0, f3 A h1, hsA']; rfl
  · intro j hj h1 h2 h46 h47 h62
    rw [cR j h62 (by omega), rB j h46 h47, rA j h1 h2]
  · simp only [initCStV, W1v.setReg_out]; rw [g4, f5, hsA']; rfl
  · -- the cost
    have hacc1 : acc 1 ((nI * W : ℕ) : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (natAbs_lt (by omega))
    have hcN2 : cN (nI * W) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e1 : nI * W * (6 * cB Z) = 6 * (nI * W * cB Z) := by ring
    have e2 : nI * W * (cN (nI * W) 1 + 10 * cB Z) ≤ 11 * (nI * W * cB Z) :=
      calc _ ≤ nI * W * (11 * cB Z) := Nat.mul_le_mul_left _ (by omega)
        _ = 11 * (nI * W * cB Z) := by ring
    have e4 : 100 * (nI * W + W + 1) * cB Z = 100 * (nI * W * cB Z) + 100 * (W * cB Z) + 100 * cB Z := by ring
    have cA' : (initA.run s).cost ≤ 2 * cB Z + 2 * cB Z := cA
    rw [e4]
    rw [e1] at cB1
    omega

end W12l

end IBC

end LinearQuerySynthesis

