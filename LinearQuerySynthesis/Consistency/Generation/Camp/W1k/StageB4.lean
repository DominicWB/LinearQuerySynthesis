import LinearQuerySynthesis.Consistency.Generation.W1vB.Prelim
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.StageB

set_option autoImplicit false

/-!
`stageP` runs a later stage `j` of one pass from the persistent state:

1. `clrP`: clears array `2` below the previous stage's `t` (array `2` is zero from it on);
2. `arrP`: writes the input rows (array `1:= id`) and the stage's relocation table (array `0:= aX j`);
3. `regP`: puts the initial compile state `initS W n_in` in the F1b registers `64 … 71`, and the wire base
 `B` in register `2`;
4. `constP`: the two constant gates (emit mode only);
5. The step program for the stage template at the template block `kT j`;
6. `outP`: reads the output word's first wire from arrays `2`, `1`, relocates it (`relocS`) into `rO j`, and
 advances the base by the stage's length.

`stage_core` is the statement over plain variables; `stage_holds` is the target `B4`
(`∀ … Hyps … → ∀ e, ∀ j < 4, StageStmt T SS Ds e j`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/--  **the program** for stage `j`, template `q`, with the step programs `Pf`. -/
def stageP (Pf : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (T j : ℕ) (q : RT.XP) : Prog :=
  .seq clrP (.seq (arrP (Lay.aX j) (Lay.rW j) (Lay.rN j)) (.seq (regP (Lay.rW j) (Lay.rN j) Lay.rB)
    (.seq constP (.seq (Pf (Lay.gB T (Lay.kT j)) T q 64 (Lay.aL T)) (outP (Lay.rU j) (Lay.rO j) Lay.rB)))))

theorem EnvAt_congr {s s' : St} {g T : ℕ} {E : Env} (h : ∀ A, g ≤ A → s'.arr A = s.arr A)
    (hE : EnvAt s g T E) : EnvAt s' g T E := by
  obtain ⟨h1, h2, h3, h4⟩ := hE
  refine ⟨fun i => by rw [h g le_rfl]; exact h1 i, fun i => by rw [h (g + 1) (by omega)]; exact h2 i,
    fun t ht i => ?_, h4⟩
  rw [h (g + 2 + 2 * t) (by omega), h (g + 3 + 2 * t) (by omega)]
  exact h3 t ht i


theorem getD_zero_headD (l : List ℕ) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl

theorem getD_zero_mem {l : List ℕ} (h : l ≠ []) : l.getD 0 0 ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp

/--  The arithmetic of the cost. -/
theorem stage_cost_arith {k1 k2 k3 k4 k5 k6 st ob Kf v cb tp kr W G L S C : ℕ}
    (h1 : k1 ≤ 3 * cb + tp * (6 * cb)) (h2 : k2 ≤ 6 * cb + kr * (12 * cb)) (h3 : k3 ≤ (16 + 3 * W) * cb)
    (h4 : k4 ≤ 4 * v + 2 * cb) (h5 : k5 ≤ st + Kf * (ob + G + (L + 1) * (W + 1)) * (v + cb))
    (h6 : k6 ≤ 30 * cb) (hC : G + 2 = C) (hkr : kr ≤ S) (hW : W ≤ S) (hL : L * (W + 1) ≤ S) :
    k1 + (k2 + (k3 + (k4 + (k5 + k6)))) ≤
      st + (ob + W + 1) * ((Kf + 60) * (v + cb)) + (Kf + 60) * (tp + C + S + 1) * (v + cb) := by
  have p1 : Kf * (L * (W + 1)) * (v + cb) ≤ Kf * S * (v + cb) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
  have p2 : Kf * G * (v + cb) ≤ Kf * C * (v + cb) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have p4 : kr * cb ≤ S * (v + cb) :=
    le_trans (Nat.mul_le_mul_right cb hkr) (Nat.mul_le_mul_left S (by omega))
  have p5 : W * cb ≤ S * (v + cb) :=
    le_trans (Nat.mul_le_mul_right cb hW) (Nat.mul_le_mul_left S (by omega))
  have p3 : tp * cb ≤ tp * (v + cb) := Nat.mul_le_mul_left tp (by omega)
  nlinarith

/-- `Lt` of a template from the environment bound `EnvB E (2^(cE m))`, once `Z ≥ (cE D + C) m` for
`(C, D) = q.cdA []`. -/
theorem xp_lt_of {E : Env} {q : RT.XP} {cE m Z : ℕ} (hm : 1 ≤ m) (hE : EnvB E (2 ^ (cE * m)))
    (hZ : (cE * (q.cdA []).2 + (q.cdA []).1) * m ≤ Z) : q.Lt E Z [] := by
  apply RT.XP.lt_of_cdA (M := 2 ^ (cE * m)) Nat.one_le_two_pow hE q [] [] (BndCD.nil _)
  generalize q.cdA [] = cd at hZ ⊢
  obtain ⟨C, D⟩ := cd
  show C * (2 ^ (cE * m)) ^ D < 2 ^ Z
  rw [← pow_mul]
  have hC : C < 2 ^ C := Nat.lt_two_pow_self
  have hle : C + cE * m * D ≤ Z := by
    dsimp only at hZ
    have : C ≤ C * m := Nat.le_mul_of_pos_right C hm
    nlinarith
  calc C * 2 ^ (cE * m * D) < 2 ^ C * 2 ^ (cE * m * D) :=
        Nat.mul_lt_mul_of_pos_right hC (Nat.two_pow_pos _)
    _ = 2 ^ (C + cE * m * D) := by rw [pow_add]
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hle

/-- **B4 over plain variables.** -/
theorem stage_core {Pf : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {q : RT.XP} {Kf : ℕ} (hKf : F1bFor Pf q Kf)
    {T j : ℕ} (hj : j < 4) {e : Bool} {Z v B tp W nI uo : ℕ} {prog : List XE} {E : Env} {tab : ℕ → ℕ}
    (hZ7 : 7 ≤ Z) (hW1 : 1 ≤ W) (hWZ : W < Z) (hLt : RT.XP.Lt E Z [] q) (hTab : E.TabOK)
    (heval : q.eval E [] = prog) (hok : XLetsOK prog nI) (huo : uo < nI + prog.length) (hv : v < 2 ^ Z)
    (hbig : 4 * ((xwcirc W nI (xletsProg nI prog)).length + stH W nI prog + B + tp + Lay.aL T + 64) < 2 ^ Z)
    (htab : ∀ t < nI * W, tab t < 2 ^ Z) :
    Triple (fun s => s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧ s.reg (Lay.rW j) = W ∧
        s.reg (Lay.rN j) = nI ∧ s.reg (Lay.rU j) = uo ∧ EnvAt s (Lay.gB T (Lay.kT j)) T E ∧
        s.reg Lay.rB = B ∧ s.reg (Lay.bF + 5) = tp ∧ (∀ i, tp ≤ i → s.arr 2 i = 0) ∧
        ∀ t < nI * W, s.arr (Lay.aX j) t = tab t)
      (stageP Pf T j q)
      (fun s s' => s'.out = s.out ++ tapeOf e v (nI * W) B tab (xwcirc W nI (xletsProg nI prog)) ∧
        s'.reg Lay.rB = (B + (xwcirc W nI (xletsProg nI prog)).length : ℕ) ∧
        s'.reg (Lay.rO j) = (relocS tab (nI * W) B
          ((xwout W nI (xletsProg nI prog) (xletsReg nI prog uo)).headD 0) : ℕ) ∧
        s'.reg (Lay.bF + 5) = (nI + prog.length : ℕ) ∧
        (∀ i, nI + prog.length ≤ i → s'.arr 2 i = 0) ∧
        Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j) (fun A => A = 0 ∨ A = 1 ∨ A = 2) s s')
      (stepsCostM W (nI * W) (nI * W + 1) ((Kf + 60) * (v + cB Z)) [(q, E, 0)] (initS W nI) +
        (Kf + 60) * (tp + (xwcirc W nI (xletsProg nI prog)).length + stH W nI prog + 1) * (v + cB Z)) := by
  intro s ⟨h0, h3, hrW, hrN, hrU, hEnv, hrB, htp, h2z, hX⟩
  have h128 := two_pow_ge_128 hZ7
  -- the stage's compilation from the initial state
  obtain ⟨c, hc⟩ : ∃ c, c = cmpX W (nI * W) (nI * W + 1) prog (nI * W + 2) (inWords W) id nI nI := ⟨_, rfl⟩
  have hcirc : xwcirc W nI (xletsProg nI prog) = Gt.const 0 :: Gt.const 1 :: c.1.1 := by
    rw [xwcirc_cmpX, hc]
  have hsz : stH W nI prog = (nI + c.2.1.length + prog.length + 1) * (W + 1) := by rw [hc]; rfl
  have hge : nI + prog.length ≤ stH W nI prog := by
    rw [hsz]; exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hS1 : nI * W ≤ stH W nI prog := by rw [hsz]; exact Nat.mul_le_mul (by omega) (by omega)
  have hS2 : (nI + c.2.1.length + 1) * (W + 1) ≤ stH W nI prog := by
    rw [hsz]; exact Nat.mul_le_mul_right _ (by omega)
  have hS3 : (nI + c.2.1.length) * W ≤ stH W nI prog := by rw [hsz]; exact Nat.mul_le_mul (by omega) (by omega)
  have hS4 : W + 1 ≤ stH W nI prog := by rw [hsz]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hS5 : c.2.1.length * (W + 1) ≤ stH W nI prog := by rw [hsz]; exact Nat.mul_le_mul_right _ (by omega)
  have hS6 : nI + c.2.1.length + 1 ≤ stH W nI prog :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) hS2
  rw [hcirc] at hbig ⊢
  simp only [List.length_cons] at hbig
  have hstepv : (stepC E 0 q W (nI * W) (nI * W + 1) (2 ^ W) (initS W nI).1 (initS W nI).2.1
      (initS W nI).2.2.1 (initS W nI).2.2.2.1 (initS W nI).2.2.2.2).val = c := by
    rw [stepC_val, map_xshift_zero, heval, hc]; rfl
  have hxs : Step.xs (q, E, 0) = prog := by simp only [Step.xs, map_xshift_zero, heval]
  have hfold : foldS W (nI * W) (nI * W + 1) [(q, E, 0)] (initS W nI) =
      (c.1.1, (nI * W + 2 + c.1.1.length, c.1.2, c.2.2, nI + prog.length, nI + c.2.1.length)) := by
    rw [foldS_one, hxs, hc]; rfl
  have hWlt : W < 2 ^ Z := lt_trans hWZ Nat.lt_two_pow_self
  have hrWr : 16 ≤ Lay.rW j ∧ Lay.rW j < 44 := by unfold Lay.rW; omega
  have hrNr : 16 ≤ Lay.rN j ∧ Lay.rN j < 44 := by unfold Lay.rN; omega
  have hrUr : 16 ≤ Lay.rU j ∧ Lay.rU j < 44 := by unfold Lay.rU; omega
  have hrOr : 16 ≤ Lay.rO j ∧ Lay.rO j < 44 := by unfold Lay.rO; omega
  have hrBr : 16 ≤ Lay.rB ∧ Lay.rB < 44 := by unfold Lay.rB; omega
  have hOB : Lay.rO j ≠ Lay.rB := by unfold Lay.rO Lay.rB; omega
  have hgT : 8 ≤ Lay.gB T (Lay.kT j) := by unfold Lay.gB; omega
  have hga : Lay.gB T (Lay.kT j) + 2 + 2 * T ≤ Lay.aL T := by
    unfold Lay.gB Lay.kT Lay.aL Lay.gB
    have : (3 + 3 * j) * (2 + 2 * T) ≤ 12 * (2 + 2 * T) := Nat.mul_le_mul_right _ (by omega)
    omega
  -- 1. clear array 2
  obtain ⟨⟨a1z, a1A, a1r, a1o⟩, k1⟩ := clrP_spec (Z := Z) (tp := tp) hZ7 (by omega) s htp h2z s rfl
  set s1 := (clrP.run s).val with hs1
  -- 2. the input rows and the table
  obtain ⟨⟨a2r1, a2a1, a2a0, a2A, a2r, a2o⟩, k2⟩ := arrP_spec (Z := Z) (W := W) (nIn := nI) (X := Lay.aX j)
    (rW := Lay.rW j) (rN := Lay.rN j) (tab := tab) hZ7 (by unfold Lay.aX; omega) (by unfold Lay.aX; omega)
    (by unfold Lay.aX; omega) (by omega) (by omega) (by omega) hWlt (by omega) htab s1
    (by rw [a1r _ (by omega) (by omega)]; exact hrW) (by rw [a1r _ (by omega) (by omega)]; exact hrN)
    (fun t ht => by rw [a1A _ (by unfold Lay.aX; omega)]; exact hX t ht) s1 rfl
  set s2 := ((arrP (Lay.aX j) (Lay.rW j) (Lay.rN j)).run s1).val with hs2
  -- 3. the compile registers
  have e2 : ∀ r, r ≠ 1 → r ≠ 8 → r ≠ 9 → s2.reg r = s.reg r := fun r h1 h8 h9 => by
    rw [a2r r h1 h8, a1r r h8 h9]
  obtain ⟨⟨b2, b64, b65, b66, b67, b68, b69, b70, b71, br, ba, bo⟩, k3⟩ := regP_spec (Z := Z) (W := W)
    (nIn := nI) (B := B) (kr := nI * W) (rW := Lay.rW j) (rN := Lay.rN j) (rB := Lay.rB) hZ7 hWZ (by omega)
    (by omega) (by omega) hrWr hrNr hrBr s2 (by rw [e2 _ (by omega) (by omega) (by omega)]; exact hrW)
    (by rw [e2 _ (by omega) (by omega) (by omega)]; exact hrN)
    (by rw [e2 _ (by omega) (by omega) (by omega)]; exact hrB) a2r1 s2 rfl
  set s3 := ((regP (Lay.rW j) (Lay.rN j) Lay.rB).run s2).val with hs3
  have e3 : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 8 → r ≠ 9 → r < 64 → s3.reg r = s.reg r := fun r h1 h2 h8 h9 h64 => by
    rw [br r h2 (Or.inl h64), e2 r h1 h8 h9]
  -- 4. the two constants
  obtain ⟨⟨c4o, c4r, c4a⟩, k4⟩ := constP_spec (Z := Z) (v := v) (kr := nI * W) (B := B) (tab := tab) e hZ7 hv s3
    (by rw [e3 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
    (by rw [e3 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3) s3 rfl
  set s4 := (constP.run s3).val with hs4
  have e4 : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 8 → r ≠ 9 → r < 64 → s4.reg r = s.reg r := fun r h1 h2 h8 h9 h64 => by
    rw [c4r, e3 r h1 h2 h8 h9 h64]
  have e4A : ∀ A, A ≠ 0 → A ≠ 1 → A ≠ 2 → s4.arr A = s.arr A := fun A h0' h1 h2 => by
    rw [c4a, ba, a2A A h0' h1, a1A A h2]
  -- 5. the step
  have hECtx : ECtx Z s4 v (nI * W) B tab e := by
    refine ⟨by rw [e4 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0,
      by rw [c4r, br 1 (by decide) (Or.inl (by decide))]; exact a2r1, by rw [c4r]; exact b2,
      by rw [e4 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3,
      fun t ht => ⟨by rw [c4a, ba]; exact a2a0 t ht, htab t ht⟩, hv, by omega, by omega⟩
  have hEnv4 : EnvAt s4 (Lay.gB T (Lay.kT j)) T E :=
    EnvAt_congr (fun A hA => e4A A (by omega) (by omega) (by omega)) hEnv
  have hEnc4 : Enc 64 W (nI * W) (nI * W + 1) (initS W nI) s4 := by
    refine ⟨by rw [c4r]; exact b64, by rw [c4r]; exact b65, by rw [c4r]; exact b66, by rw [c4r]; exact b67,
      by rw [c4r, b68]; push_cast; rfl, by rw [c4r]; exact b69, by rw [c4r]; exact b70, ?_, ?_⟩
    · intro i hi
      refine ⟨by simp [initS, inWords], fun jj hjj => ?_⟩
      have hjW : jj < W := by simpa [initS, inWords] using hjj
      have hlt : i * W + jj < nI * W := by
        have : (i + 1) * W ≤ nI * W := Nat.mul_le_mul_right _ (by simpa [initS] using hi)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      rw [c4a, ba, a2a1 _ hlt]
      simp only [initS, inWords]
      rw [List.getD_eq_getElem _ _ (by simpa using hjW), List.getElem_range']
      simp
    · intro i
      rw [c4a, ba, a2A 2 (by decide) (by decide), a1z i]
      simp [initS]
  have h71 : s4.reg (64 + 7) = (0 : ℕ) := by rw [c4r]; exact b71
  have hk : (initS W nI).1 + ((stepC E 0 q W (nI * W) (nI * W + 1) (2 ^ W) (initS W nI).1 (initS W nI).2.1
      (initS W nI).2.2.1 (initS W nI).2.2.2.1 (initS W nI).2.2.2.2).val.1.1.length +
      ((initS W nI).2.2.2.2 + (stepC E 0 q W (nI * W) (nI * W + 1) (2 ^ W) (initS W nI).1 (initS W nI).2.1
        (initS W nI).2.2.1 (initS W nI).2.2.2.1 (initS W nI).2.2.2.2).val.2.1.length + 2) * (W + 1)) < 2 ^ Z := by
    rw [hstepv]
    show nI * W + 2 + (c.1.1.length + (nI + c.2.1.length + 2) * (W + 1)) < 2 ^ Z
    have : (nI + c.2.1.length + 2) * (W + 1) = (nI + c.2.1.length + 1) * (W + 1) + (W + 1) := by ring
    omega
  have hok' : XLetsOK ((q.eval E []).map (XE.shift 0)) nI := by rw [map_xshift_zero, heval]; exact hok
  have ht' : nI + (q.eval E []).length < 2 ^ Z := by rw [heval]; omega
  obtain ⟨⟨d5enc, d5out, d5r, d5A, -⟩, k5⟩ := step_triple hKf (g := Lay.gB T (Lay.kT j)) (T := T) (b := 64)
    (a := Lay.aL T) (Z := Z) (v := v) (sh := 0) (W := W) (z0 := nI * W) (z1 := nI * W + 1) (E := E)
    (σ := initS W nI) le_rfl hga (by omega) hW1 hWZ (by omega) (Nat.two_pow_pos Z) hLt hTab hok' id_lt ht'
    (by show nI * W < nI * W + 2; omega) (by show nI * W + 1 < nI * W + 2; omega) inWords_lt hk e (nI * W) B tab
    s4 ⟨hECtx, hEnv4, hEnc4, h71⟩
  rw [hfold] at d5enc d5out
  dsimp only [Enc] at d5enc d5out
  rw [hstepv] at k5
  set s5 := ((Pf (Lay.gB T (Lay.kT j)) T q 64 (Lay.aL T)).run s4).val with hs5
  obtain ⟨e64, e65, -, -, -, e69, -, eRows, eArr2⟩ := d5enc
  have e5 : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 8 → r ≠ 9 → r < 64 → s5.reg r = s.reg r := fun r h1 h2 h8 h9 h64 => by
    rw [d5r r h64, e4 r h1 h2 h8 h9 h64]
  -- 6. the output wire and the base
  have hvu : c.2.2 uo < nI + c.2.1.length := by rw [hc]; exact vm_lt_of_prefix hok uo huo
  have hrows := cmpX_rows_below hW1 hok
  rw [← hc] at hrows
  obtain ⟨hlen, hword⟩ := eRows (c.2.2 uo) hvu
  have hne : c.1.2 (c.2.2 uo) ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hmem := getD_zero_mem hne
  have hxk : (c.1.2 (c.2.2 uo)).getD 0 0 < nI * W + 2 + c.1.1.length := hrows _ hvu _ hmem
  have hvW : c.2.2 uo * W ≤ stH W nI prog := le_trans (Nat.mul_le_mul_right W (by omega)) hS3
  have h1a : s5.arr 1 (c.2.2 uo * W) = ((c.1.2 (c.2.2 uo)).getD 0 0 : ℤ) := by
    have := hword 0 (by omega); rwa [Nat.add_zero] at this
  obtain ⟨⟨f6O, f6B, f6r, f6a, f6o⟩, k6⟩ := outP_spec (Z := Z) (uo := uo) (vu := c.2.2 uo) (W := W)
    (x := (c.1.2 (c.2.2 uo)).getD 0 0) (kr := nI * W) (B := B) (kf := nI * W + 2 + c.1.1.length) (tab := tab)
    (rU := Lay.rU j) (rO := Lay.rO j) (rB := Lay.rB) hZ7 (by omega) (by omega) (by omega) hWlt hxk (by omega)
    (by omega) (htab _) hrUr hrOr hrBr hOB s5
    (by rw [e5 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hrU) (eArr2 uo) e65 h1a
    (by rw [d5r 1 (by decide)]; exact hECtx.2.1) (by rw [d5r 2 (by decide)]; exact hECtx.2.2.1)
    (fun hx => by rw [d5A 0 (by unfold Lay.aL Lay.gB; omega) (by decide) (by decide), c4a, ba]; exact a2a0 _ hx)
    e64 (by rw [e5 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hrB) s5 rfl
  set s6 := ((outP (Lay.rU j) (Lay.rO j) Lay.rB).run s5).val with hs6
  -- the run of the whole program
  have hrun : (stageP Pf T j q).run s = ⟨s6, (clrP.run s).cost +
      (((arrP (Lay.aX j) (Lay.rW j) (Lay.rN j)).run s1).cost + (((regP (Lay.rW j) (Lay.rN j) Lay.rB).run s2).cost +
        ((constP.run s3).cost + (((Pf (Lay.gB T (Lay.kT j)) T q 64 (Lay.aL T)).run s4).cost +
          ((outP (Lay.rU j) (Lay.rO j) Lay.rB).run s5).cost))))⟩ := rfl
  rw [hrun]
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, fun i hi => ?_, fun r hr hnot => ?_, fun A hA hnot => ?_⟩, ?_⟩
  · rw [f6o, d5out, c4o, bo, a2o, a1o, List.append_assoc, ← _root_.LinearQuerySynthesis.IBC.W1v.tapeOf_append]
    rfl
  · rw [f6B]; congr 1; simp only [List.length_cons]; omega
  · rw [f6O, xwout_cmpX, ← hc, getD_zero_headD]
  · show s6.reg 69 = _
    rw [f6r 69 (by unfold Lay.rO; omega) (by unfold Lay.rB; omega) (Or.inr (by decide))]
    exact e69
  · rw [f6a, eArr2 i]
    have : c.2.2 i = i := by rw [hc]; exact xletsComp_env_out prog id nI nI i (Or.inr hi)
    rw [this]; simp
  · simp only [Lay.rB, Lay.rO] at hnot
    have hr' : r < 10 ∨ (16 ≤ r ∧ r < 44) := by omega
    rw [f6r r (by unfold Lay.rO; omega) (by unfold Lay.rB; omega) (by omega)]
    exact e5 r (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [f6a, d5A A hA (by omega) (by omega)]
    exact e4A A (by omega) (by omega) (by omega)
  · simp only [stepsCostM, List.length_cons, add_zero]
    refine le_trans (stage_cost_arith k1 k2 k3 k4 k5 k6 (C := c.1.1.length + 2) rfl hS1 (by omega) hS5)
      (le_of_eq ?_)
    ring

/-- **B4** (target in `Blocks.lean`): every later stage, in either mode. -/
theorem stage_holds : ∀ Bd T SS Ds Dc, Hyps Bd T SS Ds Dc → ∀ e, ∀ j < 4, StageStmt T SS Ds e j := by
  intro Bd T SS Ds Dc ⟨hc, hs⟩ e j hj
  obtain ⟨Pf, hPf⟩ := F1bStmtT'_iff.1 hc.f1b
  obtain ⟨Kf, hKf⟩ := hPf (Ds j).q
  have hS := hs j hj
  obtain ⟨cW, hcW⟩ := hS.W
  obtain ⟨cE, hcE⟩ := hS.okE
  refine ⟨stageP Pf T j (Ds j).q, Kf + 60, cW + (cE * ((Ds j).q.cdA []).2 + ((Ds j).q.cdA []).1) + 1, ?_⟩
  intro n p Uin hA Z v B tp tab hZ hv hbig htab
  have hTb : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  obtain ⟨hW1, hWc⟩ := hcW n p Uin hA
  obtain ⟨hEB, hTab, -⟩ := hcE n p Uin hA.admW
  have hZ' : (cW + (cE * ((Ds j).q.cdA []).2 + ((Ds j).q.cdA []).1) + 1) * (n + p + 1) ≤ Z := by
    rw [hTb] at hZ
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) hZ
  have hZ7 : 7 ≤ Z := by
    by_contra h
    have : 2 ^ Z ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hWZ : (SS j).W n p Uin < Z := by
    have e1 : (cW + (cE * ((Ds j).q.cdA []).2 + ((Ds j).q.cdA []).1) + 1) * (n + p + 1) =
        cW * (n + p + 1) + (cE * ((Ds j).q.cdA []).2 + ((Ds j).q.cdA []).1) * (n + p + 1) + (n + p + 1) := by ring
    omega
  have hLt : RT.XP.Lt ((Ds j).E n p Uin) Z [] (Ds j).q := by
    refine xp_lt_of (m := n + p + 1) (by omega) hEB (le_trans ?_ hZ')
    exact Nat.mul_le_mul_right _ (by omega)
  have hcore := stage_core hKf hj (e := e) (B := B) (tp := tp) (uo := (SS j).uo n p Uin) (tab := tab) hZ7 hW1 hWZ
    hLt hTab (hS.eval n p Uin hA) (hS.ok n p Uin hA) (hS.uoLt n p Uin hA) hv hbig htab
  refine Triple.weaken hcore ?_ (fun _ _ _ h => h) le_rfl
  rintro s ⟨h0, h3, hB, hrB, htp, h2, hX⟩
  obtain ⟨-, -, -, hst, -, -, henv⟩ := hB
  exact ⟨h0, h3, (hst j hj).1, (hst j hj).2.1, (hst j hj).2.2, (henv j hj).1, hrB, htp, h2, hX⟩

end W1k

end IBC

end LinearQuerySynthesis

