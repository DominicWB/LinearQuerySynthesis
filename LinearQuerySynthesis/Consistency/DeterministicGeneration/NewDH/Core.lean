import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.StageVSQ
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.StageYQ
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.YLemQ
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Blocks
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.StageB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.StageB4
import LinearQuerySynthesis.Consistency.Generation.W1vB.Prelim

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace W11q

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin Refined.YC W1k D11G

/-- **B4 for a stage with blocks over plain variables, from one instance of the step's simulation**
(`stage_coreVS2H`, including the conclusion that the output wire lies below the stage's end counter). -/
theorem stage_coreVS2H {Pq : Prog} {Kf szq obq bgq : ℕ}
    {q : YGen.YP} {T j : ℕ} (hj : j < 4) {e : Bool} {Z Zb v B tp W nI uo : ℕ} {prog : List YE} {E : Env}
    {tab : ℕ → ℕ}
    (hZ7 : 7 ≤ Z) (hW1 : 1 ≤ W)
    (heval : q.eval E [] = prog) (hok : YLetsOK prog nI) (huo : uo < nI + prog.length) (hv : v < 2 ^ Z)
    (hbig : 4 * ((ywcirc W nI (yletsProg nI prog)).length + szYS W nI prog + B + tp + Lay.aL T + 64) < 2 ^ Z)
    (htab : ∀ t < nI * W, tab t < 2 ^ Z)
    (hS : Sim (fun s => ECtx Z s v (nI * W) B tab e ∧ s.reg 4 = Z ∧ s.reg 5 = Zb ∧ EnvAt s (Lay.gB T (Lay.kT j)) T E ∧
          s.reg 64 = ((nI * W + 2 : ℕ) : ℤ) ∧ s.reg (64 + 1) = W ∧
          s.reg (64 + 2) = ((nI * W : ℕ) : ℤ) ∧ s.reg (64 + 3) = ((nI * W + 1 : ℕ) : ℤ) ∧ s.reg (64 + 5) = nI ∧
          s.reg (64 + 6) = nI ∧ Rows s W nI (inWords W) ∧ ∀ i, s.arr 2 i = ((id i : ℕ) : ℤ) - i)
        Pq (pure (stepVY E q W (nI * W) (nI * W + 1) (nI * W + 2) (inWords W) id nI nI))
        (fun r s s' => s'.out = s.out ++ tapeOf e v (nI * W) B tab r.1.1 ∧
          s'.reg 64 = (nI * W + 2 : ℕ) + r.1.1.length ∧ s'.reg (64 + 5) = nI + (q.eval E []).length ∧
          s'.reg (64 + 6) = nI + r.2.1.length ∧ Rows s' W (nI + r.2.1.length) r.1.2 ∧
          (∀ i, s'.arr 2 i = (r.2.2 i : ℤ) - i) ∧ (∀ j < 64, s'.reg j = s.reg j) ∧
          (∀ A < Lay.aL T, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) ∧
          (∀ x, (x < nI * W ∨ (nI + r.2.1.length) * W ≤ x) → s'.arr 1 x = s.arr 1 x) ∧
          s'.reg (64 + 1) = W ∧ s'.reg (64 + 2) = ((nI * W : ℕ) : ℤ) ∧ s'.reg (64 + 3) = ((nI * W + 1 : ℕ) : ℤ))
        (fun _ => Kf * (szq * (obq + 1) + (stepVY E q W (nI * W) (nI * W + 1) (nI * W + 2) (inWords W) id nI nI).1.1.length +
          ((stepVY E q W (nI * W) (nI * W + 1) (nI * W + 2) (inWords W) id nI nI).2.1.length + 1) * (W + 1)) * (v + cB Z) + Kf * szq * bgq * cB Zb)) :
    Triple (fun s => s.reg 4 = Z ∧ s.reg 5 = Zb ∧ s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧ s.reg (Lay.rW j) = W ∧
        s.reg (Lay.rN j) = nI ∧ s.reg (Lay.rU j) = uo ∧ EnvAt s (Lay.gB T (Lay.kT j)) T E ∧
        s.reg Lay.rB = B ∧ s.reg (Lay.bF + 5) = tp ∧ (∀ i, tp ≤ i → s.arr 2 i = 0) ∧
        ∀ t < nI * W, s.arr (Lay.aX j) t = tab t)
      (stagePS Pq j)
      (fun s s' => s'.out = s.out ++ tapeOf e v (nI * W) B tab (ywcirc W nI (yletsProg nI prog)) ∧
        s'.reg Lay.rB = (B + (ywcirc W nI (yletsProg nI prog)).length : ℕ) ∧
        s'.reg (Lay.rO j) = (relocS tab (nI * W) B
          ((ywout W nI (yletsProg nI prog) (yletsReg nI prog uo)).headD 0) : ℕ) ∧
        s'.reg (Lay.bF + 5) = (nI + prog.length : ℕ) ∧
        (∀ i, nI + prog.length ≤ i → s'.arr 2 i = 0) ∧
        (ywout W nI (yletsProg nI prog) (yletsReg nI prog uo)).headD 0 <
          nI * W + (ywcirc W nI (yletsProg nI prog)).length ∧
        Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j) (fun A => A = 0 ∨ A = 1 ∨ A = 2) s s')
      ((Kf + 60) * (tp + (ywcirc W nI (yletsProg nI prog)).length + szYS W nI prog + 1) * (v + cB Z) +
        Kf * (szq * (obq + 1)) * (v + cB Z) + Kf * szq * bgq * cB Zb) := by
  intro s ⟨h4z, h5z, h0, h3, hrW, hrN, hrU, hEnv, hrB, htp, h2z, hX⟩
  have h128 := two_pow_ge_128 hZ7
  -- the stage's compilation from the initial state
  obtain ⟨c, hc⟩ : ∃ c, c = stepVY E q W (nI * W) (nI * W + 1) (nI * W + 2) (inWords W) id nI nI := ⟨_, rfl⟩
  have hc2 : c.2 = yletsComp prog id nI nI := by rw [hc]; simp only [stepVY, heval]
  have hc1 : c.1 = ycomp W (nI * W) (nI * W + 1) (nI * W + 2) (inWords W) nI none (yletsProg nI prog) := by
    rw [hc]; simp only [stepVY, heval]; rfl
  have hcirc : ywcirc W nI (yletsProg nI prog) = Gt.const 0 :: Gt.const 1 :: c.1.1 := by rw [hc1]; rfl
  have hlenP : c.2.1.length = (yletsProg nI prog).length := by rw [hc2]; rfl
  have hsz : szYS W nI prog = (nI + c.2.1.length + prog.length + 1) * (W + 1) := by rw [hlenP]; rfl
  have hS1 : nI * W ≤ szYS W nI prog := by rw [hsz]; exact Nat.mul_le_mul (by omega) (by omega)
  have hS2 : (nI + c.2.1.length + 1) * (W + 1) ≤ szYS W nI prog := by
    rw [hsz]; exact Nat.mul_le_mul_right _ (by omega)
  have hS3 : (nI + c.2.1.length) * W ≤ szYS W nI prog := by rw [hsz]; exact Nat.mul_le_mul (by omega) (by omega)
  have hS4 : W + 1 ≤ szYS W nI prog := by rw [hsz]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hS5 : (c.2.1.length + 1) * (W + 1) ≤ szYS W nI prog := by rw [hsz]; exact Nat.mul_le_mul_right _ (by omega)
  have hS6 : nI + c.2.1.length + 1 ≤ szYS W nI prog :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) hS2
  have hS7 : nI + prog.length ≤ szYS W nI prog := by
    rw [hsz]; exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  rw [hcirc] at hbig ⊢
  simp only [List.length_cons] at hbig
  have hWlt : W < 2 ^ Z := by omega
  have hrWr : 16 ≤ Lay.rW j ∧ Lay.rW j < 44 := by unfold Lay.rW; omega
  have hrNr : 16 ≤ Lay.rN j ∧ Lay.rN j < 44 := by unfold Lay.rN; omega
  have hrUr : 16 ≤ Lay.rU j ∧ Lay.rU j < 44 := by unfold Lay.rU; omega
  have hrOr : 16 ≤ Lay.rO j ∧ Lay.rO j < 44 := by unfold Lay.rO; omega
  have hrBr : 16 ≤ Lay.rB ∧ Lay.rB < 44 := by unfold Lay.rB; omega
  have hOB : Lay.rO j ≠ Lay.rB := by unfold Lay.rO Lay.rB; omega
  have hgT : 8 ≤ Lay.gB T (Lay.kT j) := by unfold Lay.gB; omega
  have hga : Lay.gB T (Lay.kT j) + 2 + 2 * T ≤ Lay.aL T := gB_kT_le hj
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
  obtain ⟨⟨b2, b64, b65, b66, b67, b69, b70, br, ba, bo⟩, k3⟩ := regPV_spec (Z := Z) (W := W)
    (nIn := nI) (B := B) (kr := nI * W) (rW := Lay.rW j) (rN := Lay.rN j) (rB := Lay.rB) hZ7 hWlt (by omega)
    (by omega) (by omega) hrWr hrNr hrBr s2 (by rw [e2 _ (by omega) (by omega) (by omega)]; exact hrW)
    (by rw [e2 _ (by omega) (by omega) (by omega)]; exact hrN)
    (by rw [e2 _ (by omega) (by omega) (by omega)]; exact hrB) a2r1 s2 rfl
  set s3 := ((regPV (Lay.rW j) (Lay.rN j) Lay.rB).run s2).val with hs3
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
  have hRows4 : Rows s4 W nI (inWords W) := by
    intro i hi
    refine ⟨by simp [inWords], fun jj hjj => ?_⟩
    have hjW : jj < W := by simpa [inWords] using hjj
    have hlt : i * W + jj < nI * W := by
      have : (i + 1) * W ≤ nI * W := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [c4a, ba, a2a1 _ hlt]
    simp only [inWords]
    rw [List.getD_eq_getElem _ _ (by simpa using hjW), List.getElem_range']
    simp
  have hArr4 : ∀ i, s4.arr 2 i = ((id i : ℕ) : ℤ) - i := by
    intro i
    rw [c4a, ba, a2A 2 (by decide) (by decide), a1z i]
    simp
  rw [← hc] at hS
  obtain ⟨⟨d5out, d5k, d5t, d5nv, d5rows, d5arr2, d5r, d5A, -, d5W, -, -⟩, k5⟩ :=
    Triple.ofSim hS (fun _ _ => le_rfl) s4
      ⟨hECtx, by rw [e4 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4z,
        by rw [e4 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h5z, hEnv4, by rw [c4r]; exact b64, by rw [c4r]; exact b65, by rw [c4r]; exact b66,
        by rw [c4r]; exact b67, by rw [c4r]; exact b69, by rw [c4r]; exact b70, hRows4, hArr4⟩
  simp only [val_pure] at d5out d5k d5t d5nv d5rows d5arr2
  set s5 := (Pq.run s4).val with hs5
  have e5 : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 8 → r ≠ 9 → r < 64 → s5.reg r = s.reg r := fun r h1 h2 h8 h9 h64 => by
    rw [d5r r h64, e4 r h1 h2 h8 h9 h64]
  -- 6. the output wire and the base
  have hvu : c.2.2 uo < nI + c.2.1.length := by
    rw [hc2]; exact yletsComp_reg_lt prog id nI nI hok (fun _ hu => hu) uo huo
  have hlenR : ∀ m < nI + (yletsProg nI prog).length,
      ((ycomp W (nI * W) (nI * W + 1) (nI * W + 2) (inWords W) nI none (yletsProg nI prog)).2 m).length = W := by
    intro m hm
    rw [← hc1]
    exact (d5rows m (by rw [hlenP]; exact hm)).1
  have hrows := yrows_below hW1 hok hlenR
  rw [← hc1, ← hlenP] at hrows
  obtain ⟨hlen, hword⟩ := d5rows (c.2.2 uo) hvu
  have hne : c.1.2 (c.2.2 uo) ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hmem := getD_zero_mem hne
  have hxk : (c.1.2 (c.2.2 uo)).getD 0 0 < nI * W + 2 + c.1.1.length := hrows _ hvu _ hmem
  have hvW : c.2.2 uo * W ≤ szYS W nI prog := le_trans (Nat.mul_le_mul_right W (by omega)) hS3
  have h1a : s5.arr 1 (c.2.2 uo * W) = ((c.1.2 (c.2.2 uo)).getD 0 0 : ℤ) := by
    have := hword 0 (by omega); rwa [Nat.add_zero] at this
  have hu2 : s5.arr 2 uo = ((c.2.2 uo : ℕ) : ℤ) - uo := d5arr2 uo
  obtain ⟨⟨f6O, f6B, f6r, f6a, f6o⟩, k6⟩ := outP_spec (Z := Z) (uo := uo) (vu := c.2.2 uo) (W := W)
    (x := (c.1.2 (c.2.2 uo)).getD 0 0) (kr := nI * W) (B := B) (kf := nI * W + 2 + c.1.1.length) (tab := tab)
    (rU := Lay.rU j) (rO := Lay.rO j) (rB := Lay.rB) hZ7 (by omega) (by omega) (by omega) hWlt hxk (by omega)
    (by omega) (htab _) hrUr hrOr hrBr hOB s5
    (by rw [e5 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hrU) hu2 d5W h1a
    (by rw [d5r 1 (by decide)]; exact hECtx.2.1) (by rw [d5r 2 (by decide)]; exact hECtx.2.2.1)
    (fun hx => by rw [d5A 0 (by unfold Lay.aL Lay.gB; omega) (by decide) (by decide), c4a, ba]; exact a2a0 _ hx)
    (by rw [d5k]; push_cast; ring)
    (by rw [e5 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hrB) s5 rfl
  set s6 := ((outP (Lay.rU j) (Lay.rO j) Lay.rB).run s5).val with hs6
  -- the run of the whole program
  have hrun : (stagePS Pq j).run s = ⟨s6, (clrP.run s).cost +
      (((arrP (Lay.aX j) (Lay.rW j) (Lay.rN j)).run s1).cost + (((regPV (Lay.rW j) (Lay.rN j) Lay.rB).run s2).cost +
        ((constP.run s3).cost + ((Pq.run s4).cost +
          ((outP (Lay.rU j) (Lay.rO j) Lay.rB).run s5).cost))))⟩ := rfl
  rw [hrun]
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, fun i hi => ?_, ?_, fun r hr hnot => ?_, fun A hA hnot => ?_⟩, ?_⟩
  · rw [f6o, d5out, c4o, bo, a2o, a1o, List.append_assoc, ← _root_.LinearQuerySynthesis.IBC.W1v.tapeOf_append]
    rfl
  · rw [f6B]; congr 1; simp only [List.length_cons]; omega
  · have hout : ywout W nI (yletsProg nI prog) (yletsReg nI prog uo) = c.1.2 (c.2.2 uo) := by
      rw [hc1, hc2]; rfl
    rw [f6O, hout, getD_zero_headD]
  · show s6.reg 69 = _
    rw [f6r 69 (by unfold Lay.rO; omega) (by unfold Lay.rB; omega) (Or.inr (by decide))]
    rw [show (69 : ℕ) = 64 + 5 from rfl, d5t, heval]
    push_cast; rfl
  · rw [f6a, d5arr2 i]
    have : c.2.2 i = i := by rw [hc2]; exact yletsComp_env_out prog id nI nI i (Or.inr hi)
    rw [this]; simp
  · have hout : ywout W nI (yletsProg nI prog) (yletsReg nI prog uo) = c.1.2 (c.2.2 uo) := by
      rw [hc1, hc2]; rfl
    rw [hout, ← getD_zero_headD]
    simp only [List.length_cons]
    omega
  · simp only [Lay.rB, Lay.rO] at hnot
    have hr' : r < 10 ∨ (16 ≤ r ∧ r < 44) := by omega
    rw [f6r r (by unfold Lay.rO; omega) (by unfold Lay.rB; omega) (by omega)]
    exact e5 r (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [f6a, d5A A hA (by omega) (by omega)]
    exact e4A A (by omega) (by omega) (by omega)
  · have k5' : (Pq.run s4).cost ≤
        Kf * (szq * (obq + 1) + c.1.1.length + (c.2.1.length + 1) * (W + 1)) * (v + cB Z) +
          Kf * szq * bgq * cB Zb := by
      have := k5
      rw [cost_pure, Nat.zero_add] at this
      exact this
    exact stage_cost_arithY (C := c.1.1.length + 2) k1 k2 k3 k4 k5' k6 rfl hS1 hS5

end W11q

end IBC

end LinearQuerySynthesis
