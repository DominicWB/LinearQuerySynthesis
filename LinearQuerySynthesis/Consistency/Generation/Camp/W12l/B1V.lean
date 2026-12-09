import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.BlocksV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1u.Setup

set_option autoImplicit false

/-!
`setup_holdsV` proves the V block B1 (`SetupStmtV`). The program (copies of `n`, `p`; the generators at the
layout width `Zlay T`; the number code for the 5 + 12 number templates) and its lemmas (`gens_triple`,
`nums_triple`, `envOf`, `jT`, `jK`, `jR`, …) are the (imported). `setup_of` derived the number
templates' bounds from `EnvOKA` at `Z ≥ c₀ Tb` and `n, p < 2^Z` from `Tb ≤ Z`; `setup_ofV` takes both from the
block's hypotheses (in the composition: `NumsInL` at `c · Zw ≤ Z`, and the width hypothesis).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 IBC.W1u

/-- **B1V from its inputs alone**: the generators and `EnvOKA` of the
decoder, input and first-stage number environments and of each later stage's template, source and number
environments, and the values of the 5 + 12 number templates. -/
theorem setup_ofV {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {Dc : CData}
    (hdec : (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd decEnv g T) ∧ W1jB.EnvOKA decEnv T)
    (had : (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd adEnv g T) ∧ W1jB.EnvOKA adEnv T)
    (hCg : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd Dc.EC g T)
    (hCn : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ j < 5, (Dc.tC j).eval (Dc.EC n p Uin) [] = coreNum n p Uin j)
    (hS : ∀ j < 4, (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (Ds j).E g T) ∧ W1jB.EnvOKA (Ds j).E T ∧
      (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (Ds j).ES g T) ∧ W1jB.EnvOKA (Ds j).ES T ∧
      (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (Ds j).EN g T) ∧ W1jB.EnvOKA (Ds j).EN T ∧
      ∀ n p Uin, AddrP.AdmW n p Uin → ∀ r < 3,
        ((Ds j).tN r).eval ((Ds j).EN n p Uin) [] =
          [(SS j).W n p Uin, (SS j).nIn n p Uin, (SS j).uo n p Uin].getD r 0) :
    SetupStmtV Bd T SS Ds Dc := by
  have hgen : ∀ κ < 15, ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (envOf Ds Dc κ) g T :=
    envOf_all Ds Dc (fun E => ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) hdec.1 had.1 hCg
      (fun j hj => ⟨(hS j hj).1, (hS j hj).2.2.1, (hS j hj).2.2.2.2.1⟩)
  obtain ⟨Pg, Kg, hPg⟩ := gens_triple Bd T (envOf Ds Dc) (List.range 15)
    (fun κ hκ => ⟨by have := List.mem_range.1 hκ; omega,
      hgen κ (List.mem_range.1 hκ) _ (by have := eight_le_gB T κ; omega)⟩)
    List.pairwise_lt_range
  refine ⟨.seq copyP (.seq Pg (numsP T jR (jT Ds Dc) (fun i => Lay.gB T (jK i)) (List.range 17))),
    Kg + 24 + numsK (jT Ds Dc) (List.range 17), Lay.Zlay T + 1, ?_⟩
  intro n p Uin hA Z hZ hnp hLC hLS s hs
  subst hs
  rw [run_seq_val, run_seq_val, run_seq_cost, run_seq_cost]
  have hZ2 : Lay.Zlay T ≤ Z := by omega
  have hnZ : n < 2 ^ Z := by omega
  have hpZ : p < 2 ^ Z := by omega
  have hLt : ∀ i < 17, (jT Ds Dc i).Lt (envOf Ds Dc (jK i) n p Uin) [] Z := by
    intro i hi
    by_cases h5 : i < 5
    · obtain ⟨-, e2, e3⟩ := job_core Ds Dc h5
      rw [e2, e3, envOf_kC]; exact hLC i h5
    · obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 3 ∧ i = 5 + 3 * j + r :=
        ⟨(i - 5) / 3, (i - 5) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
      obtain ⟨-, e2, e3⟩ := job_stage Ds Dc j r hr
      rw [e2, e3, envOf_kN]; exact hLS j (by omega) r hr
  have hpow : 2 ^ Lay.Zlay T ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ2
  have i0 : (St.init (inU n p Uin)).reg 0 = n := rfl
  have i1 : (St.init (inU n p Uin)).reg 1 = p := rfl
  have haL : 8 ≤ Lay.aL T := eight_le_gB T 29
  -- the copies
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := copyP_spec (St.init (inU n p Uin)) Z
    (by rw [i0, Int.natAbs_natCast]; exact hnZ) (by rw [i1, Int.natAbs_natCast]; exact hpZ)
  set s1 := (copyP.run (St.init (inU n p Uin))).val with hs1
  -- the generators
  have hpre1 : s1.reg 0 = n ∧ s1.reg 1 = p ∧ (∀ i, s1.arr 0 i = (matCells Uin).getD i 0) ∧
      ∀ κ ∈ List.range 15, ∀ A, Lay.gB T κ ≤ A → A < Lay.gB T (κ + 1) → ∀ i, s1.arr A i = 0 :=
    ⟨by rw [c3 0 (by unfold Lay.rn; omega) (by unfold Lay.rp; omega)]; exact i0,
      by rw [c3 1 (by unfold Lay.rn; omega) (by unfold Lay.rp; omega)]; exact i1,
      fun i => by rw [c4]; rfl,
      fun κ _ A h1 _ i => by rw [c4]; exact init_arr_pos n p Uin (by have := eight_le_gB T κ; omega) i⟩
  obtain ⟨⟨g1, g2, g3, g4⟩, g5⟩ := hPg n p Uin hA s1 hpre1
  set s2 := (Pg.run s1).val with hs2
  -- the numbers
  have hpre2 : ∀ i ∈ List.range 17, EnvAt s2 ((fun i => Lay.gB T (jK i)) i) T
      ((fun i => envOf Ds Dc (jK i) n p Uin) i) ∧
      (jT Ds Dc i).Lt ((fun i => envOf Ds Dc (jK i) n p Uin) i) [] Z ∧
      jR i + ((fun i => Lay.gB T (jK i)) i + 2 + 2 * T) < 2 ^ Z := by
    intro i hi
    have hi' := List.mem_range.1 hi
    refine ⟨g1 (jK i) (List.mem_range.2 (jK_lt hi')), hLt i hi', ?_⟩
    show jR i + (Lay.gB T (jK i) + 2 + 2 * T) < 2 ^ Z
    rw [gB_succ]
    have h1 := jR_le hi'
    have h2 : Lay.gB T (jK i + 1) ≤ Lay.aL T := gB_mono T (by have := jK_lt hi'; omega)
    have h3 := lt_two_pow_Zlay T (b := 38) (by norm_num)
    omega
  obtain ⟨⟨m1, m2, m3, m4⟩, m5⟩ := nums_triple T jR (jT Ds Dc) (fun i => Lay.gB T (jK i))
    (fun i => envOf Ds Dc (jK i) n p Uin) Z (List.range 17)
    (List.pairwise_lt_range.imp (fun h => jR_lt h)) s2 hpre2
  set s3 := ((numsP T jR (jT Ds Dc) (fun i => Lay.gB T (jK i)) (List.range 17)).run s2).val with hs3
  have hEnv : ∀ κ < 15, EnvAt s3 (Lay.gB T κ) T (envOf Ds Dc κ n p Uin) := fun κ hκ =>
    envAt_congr (g1 κ (List.mem_range.2 hκ)) (fun A _ _ => by rw [m3])
  have hst : ∀ j < 4, ∀ r < 3, s3.reg (24 + 4 * j + r) =
      (([(SS j).W n p Uin, (SS j).nIn n p Uin, (SS j).uo n p Uin].getD r 0 : ℕ) : ℤ) := by
    intro j hj r hr
    have h := m1 (5 + 3 * j + r) (List.mem_range.2 (by omega))
    obtain ⟨e1, e2, e3⟩ := job_stage Ds Dc j r hr
    rw [e1, e2, e3, envOf_kN, (hS j hj).2.2.2.2.2.2 n p Uin hA r hr] at h
    exact h
  refine ⟨⟨⟨?_, ?_, fun j hj => ?_, fun j hj => ⟨?_, ?_, ?_⟩, ?_, ?_, fun j hj => ⟨?_, ?_⟩⟩,
    fun i => ?_, fun A h1 h2 i => ?_, ?_⟩, ?_⟩
  · rw [m2 Lay.rn (fun i _ => lt_of_lt_of_le (by unfold Lay.rn; omega) (jR_ge i)),
      g2 Lay.rn (by unfold Lay.rn; omega), c1, i0]
  · rw [m2 Lay.rp (fun i _ => lt_of_lt_of_le (by unfold Lay.rp; omega) (jR_ge i)),
      g2 Lay.rp (by unfold Lay.rp; omega), c2, i1]
  · have h := m1 j (List.mem_range.2 (by omega))
    obtain ⟨e1, e2, e3⟩ := job_core Ds Dc hj
    rw [e1, e2, e3, envOf_kC, hCn n p Uin hA j hj] at h
    exact h
  · have e : Lay.rW j = 24 + 4 * j + 0 := by unfold Lay.rW; omega
    rw [e, hst j hj 0 (by norm_num)]; rfl
  · have e : Lay.rN j = 24 + 4 * j + 1 := by unfold Lay.rN; omega
    rw [e, hst j hj 1 (by norm_num)]; rfl
  · have e : Lay.rU j = 24 + 4 * j + 2 := by unfold Lay.rU; omega
    rw [e, hst j hj 2 (by norm_num)]; rfl
  · have h := hEnv Lay.kDec (by unfold Lay.kDec; omega)
    rw [envOf_kDec] at h
    exact h
  · have h := hEnv Lay.kAd (by unfold Lay.kAd; omega)
    rw [envOf_kAd] at h
    exact h
  · have h := hEnv (Lay.kT j) (by unfold Lay.kT; omega)
    rw [envOf_kT] at h
    exact h
  · have h := hEnv (Lay.kS j) (by unfold Lay.kS; omega)
    rw [envOf_kS] at h
    exact h
  · rw [m3, g3 2 (by omega) (fun κ _ => Or.inl (lt_of_lt_of_le (by norm_num) (eight_le_gB T κ))), c4]
    exact init_arr_pos n p Uin (by norm_num) i
  · have hA8 : 8 ≤ A := le_trans (eight_le_gB T _) h1
    rw [m3, g3 A h2 (fun κ hκ => Or.inr (le_trans
      (gB_mono T (by have := List.mem_range.1 hκ; unfold Lay.kL0; omega)) h1)), c4]
    exact init_arr_pos n p Uin (by omega) i
  · rw [m4, g4, c5]; rfl
  · have e1 : Kg * Bd n p * cB (Lay.Zlay T) ≤
        (Kg + 24 + numsK (jT Ds Dc) (List.range 17)) * Bd n p * cB (Lay.Zlay T) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have e2 : 24 * cB Z + numsK (jT Ds Dc) (List.range 17) * cB Z ≤
        (Kg + 24 + numsK (jT Ds Dc) (List.range 17)) * cB Z := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- **B1V, the setup.** -/
theorem setup_holdsV : ∀ Bd T SS Ds Dc, HypsV Bd T SS Ds Dc → SetupStmtV Bd T SS Ds Dc := by
  intro Bd T SS Ds Dc h
  obtain ⟨hc, hs⟩ := h
  exact setup_ofV hc.dec hc.ad hc.genN hc.numEval (fun j hj =>
    ⟨(hs j hj).gen, (hs j hj).okE, (hs j hj).genS, (hs j hj).okS, (hs j hj).genN, (hs j hj).okN,
      (hs j hj).numEval⟩)

end W12l

end IBC

end LinearQuerySynthesis

