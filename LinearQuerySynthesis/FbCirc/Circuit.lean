/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Ranges

/-!
# Two consecutive row-selection stages as one Boolean circuit

**`two_stage_circuit`**: the straight-line circuit generated from the program of two stages
(selector → masked scan → phases → feedback update → selector), on the input words holding the
numerators of a dyadic matrix `V` (scale `2^{e_V}`) and a grid point `z`, under the hypotheses of
`reduceStep_spec` at both levels, with the evaluator's precision parameters and a word width
`W` with `Ranges` for both selectors and `Q < 2^{W-1}`:

* is well formed, and every program word is held on its output wires (`W`-bit two's complement);
* the index words of the first selector list `execRows V`;
* the child words hold the numerators of `childQ V (execPerm V) K P t z` at scale `2^{b_S}`, every
  rounding the evaluator's;
* the index words of the second selector, which reads the child words, list `execRows` of the
  child;
* it has at most `2 + 6 W² · size(program)` gates.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC Matrix

namespace FPar

variable (F : FPar)

theorem end_eq : F.nIn0 + F.prog.length = F.o2 + (F.P2.nIn + F.P2.total) := by
  simp only [prog, List.length_append, S1_length, Meq_length, Mw_length, Phi_length, Xb_length,
    BZb_length, Hb_length, Fb_length, S2_length]
  unfold o2 oF oH oN oP oM
  ring

theorem idx1_lt {j : ℕ} (hj : j < F.s) : F.nIn0 + F.P1.idxI j < F.nIn0 + F.prog.length := by
  have h1 := idxI_lt F.P1 (j := j) hj
  have h2 : F.nIn0 + (F.P1.nIn + F.P1.total) ≤ F.nIn0 + F.prog.length := by
    simp only [prog, List.length_append, S1_length]; omega
  omega

theorem fI_lt' {i j q : ℕ} (hi : i < F.k) (hj : j < F.k) (hq : q < 2) :
    F.fI i j q < F.nIn0 + F.prog.length := by
  rw [F.end_eq]
  have : 2 * (i * F.k + j) + q < 2 * (F.k * F.k) := by have := idx_lt hi hj; omega
  unfold fI o2; omega

theorem idx2_lt {j : ℕ} (hj : j < F.s2) : F.o2 + F.P2.idxI j < F.nIn0 + F.prog.length := by
  rw [F.end_eq]
  have := idxI_lt F.P2 (j := j) hj
  omega

/-- The input words: the numerators of `V` and the grid point. -/
structure Input (x : ℕ → ℤ) (V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC)
    (z : Grid (2 ^ F.K) F.L) : Prop where
  hV : F.InV x V
  hz : F.InZ x z

theorem vI_lt_nIn0 {i j q : ℕ} (hi : i < F.d) (hj : j < F.d) (hq : q < 2) : F.vI i j q < F.nIn0 := by
  have := idx_lt hi hj; unfold vI nIn0; omega

/-- The program values below `nIn0` are the inputs. -/
theorem input_fix {x : ℕ → ℤ} {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
    {z : Grid (2 ^ F.K) F.L} (hx : F.Input x V z) :
    F.InV (letsEval F.prog x F.nIn0) V ∧ F.InZ (letsEval F.prog x F.nIn0) z := by
  have hlt := fun {u : ℕ} (hu : u < F.nIn0) => letsEval_lt F.prog x F.nIn0 hu
  refine ⟨fun i j => ?_, ?_, fun l => ?_⟩
  · rw [hlt (F.vI_lt_nIn0 i.2 j.2 (by norm_num)), hlt (F.vI_lt_nIn0 i.2 j.2 (by norm_num))]
    exact hx.hV i j
  · rw [hlt (by unfold zI0 nIn0; omega)]; exact hx.hz.1
  · rw [hlt (by unfold zIl nIn0; omega)]; exact hx.hz.2 l

theorem fix_of_lets {x : ℕ → ℤ} (hK1 : 1 ≤ F.P1.K) (hK2 : 1 ≤ F.P2.K) :
    F.Fixes (letsEval F.prog x F.nIn0) :=
  (F.fixes_of fun j hj => letsEval_fix F.prog x F.nIn0 (F.prog_ok hK1 hK2) j hj).1

theorem fix2_of_lets {x : ℕ → ℤ} (hK1 : 1 ≤ F.P1.K) (hK2 : 1 ≤ F.P2.K) :
    IsFix F.S2 (letsEval F.prog x F.nIn0) F.o2 :=
  (F.fixes_of fun j hj => letsEval_fix F.prog x F.nIn0 (F.prog_ok hK1 hK2) j hj).2

namespace TSetting

variable {F} {G : ℕ → ℤ} {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
  {z : Grid (2 ^ F.K) F.L} {dflt : Fin F.k ⊕ Fin F.s}
  {U : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) ℂ} {e : ℝ} {t : ℕ}

/-- **Every expression of the transition program is in range.** -/
theorem tprog_allIn (S : F.TSetting G V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1)) :
    ∀ ex ∈ F.tprog, ex.AllIn F.W G := by
  intro ex he
  have hs : 0 < F.s := S.s1
  have hk : 0 < F.k := S.hk
  have hd : 0 < F.d := by unfold d; omega
  simp only [tprog, S1, List.mem_append, or_assoc] at he
  rcases he with h | h | h | h | h | h | h | h | h
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    obtain ⟨N, hN⟩ := S.in1_MO hQ u.2
    exact allIn_of_MO hN
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 h
    unfold Par.prog at he'
    obtain ⟨u, rfl⟩ := List.mem_ofFn.1 he'
    apply allIn_shift
    have := Par.allIn_exprAt S.v1 S.hr1 S.x1in u.2
    rw [F.stage1_fix S.hf] at this
    exact this
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    have hu := u.2
    have h1 : (u : ℕ) / F.d < F.d := by rw [Nat.div_lt_iff_lt_mul hd]; exact hu
    obtain ⟨N, hN⟩ := S.eq_MO hQ h1 (Nat.mod_lt _ hd)
    exact allIn_of_MO hN
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    obtain ⟨d1, d2, d3⟩ := dec2 u.2 hd
    obtain ⟨N, hN⟩ := S.w_MO hQ d1 d2 d3
    exact allIn_of_MO hN
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    have hP := F.Phs_pos
    have hu := u.2
    have h1 : (u : ℕ) / F.Phs < F.s := by rw [Nat.div_lt_iff_lt_mul hP]; exact hu
    obtain ⟨N, hN⟩ := S.phE_MO hQ h1 (Nat.mod_lt _ hP)
    exact allIn_of_MO hN
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    obtain ⟨d1, d2, -⟩ := dec2 u.2 hs
    obtain ⟨N, hN⟩ := S.x_MO hQ (q := (u : ℕ) % 2) d1 d2
    exact allIn_of_MO hN
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    obtain ⟨d1, d2, -⟩ := dec2 u.2 hs
    obtain ⟨N, hN⟩ := S.bz_MO hQ (q := (u : ℕ) % 2) d1 d2
    exact allIn_of_MO hN
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    obtain ⟨N, hN⟩ := S.hAt_MO hQ u.2
    exact allIn_of_MO hN
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    obtain ⟨d1, d2, d3⟩ := dec2 u.2 hk
    obtain ⟨N, hN⟩ := S.f_MO hQ d1 d2 d3
    exact allIn_of_MO hN

/-- The input words are in range. -/
theorem input_in (S : F.TSetting G V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1)) {u : ℕ}
    (hu : u < F.nIn0) : InRange F.W (G u) := by
  have hlt : ∀ {N : ℕ}, N ≤ F.QB → N < 2 ^ (F.W - 1) := fun h => lt_of_le_of_lt h hQ
  have hd : 0 < F.d := by unfold d; have := S.s1; omega
  by_cases h1 : u < 2 * (F.d * F.d)
  · obtain ⟨d1, d2, d3⟩ := dec2 h1 hd
    have e : F.vI (u / 2 / F.d) (u / 2 % F.d) (u % 2) = u := by
      unfold vI
      have := Nat.div_add_mod (u / 2) F.d
      have := Nat.div_add_mod u 2
      rw [Nat.mul_comm (u / 2 / F.d)]
      omega
    have hb := S.vI_bd d1 d2 d3
    rw [e] at hb
    exact inRange_of_abs (by rw [Int.abs_eq_natAbs]; exact_mod_cast hb)
      (hlt (F.pw_QB (by unfold QE; omega)))
  · by_cases h2 : u = 2 * (F.d * F.d)
    · subst h2
      have := S.zI0_bd
      exact inRange_of_abs (by rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_le_of_lt_pow this.1 this.2)
        (hlt (F.pw_QB (by unfold QE; omega)))
    · have hl : u - (2 * (F.d * F.d) + 1) < F.L := by unfold nIn0 at hu; omega
      have e : F.zIl (u - (2 * (F.d * F.d) + 1)) = u := by unfold zIl; omega
      have := S.zIl_bd hl
      rw [e] at this
      exact inRange_of_abs (by rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_le_of_lt_pow this.1 this.2)
        (hlt (F.pw_QB (by unfold QE; omega)))

end TSetting

namespace Setting

variable {F} {G : ℕ → ℤ} {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
  {z : Grid (2 ^ F.K) F.L} {dflt : Fin F.k ⊕ Fin F.s}
  {U : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) ℂ} {e : ℝ} {t : ℕ}

/-- **Every expression of the program of two stages is in range.** -/
theorem prog_allIn (S : F.Setting G V z dflt U e t) (hQ : F.QB < 2 ^ (F.W - 1))
    (dflt2 : Fin F.k2 ⊕ Fin F.s2) : ∀ ex ∈ F.prog, ex.AllIn F.W G := by
  intro ex he
  rw [prog_eq, List.mem_append] at he
  rcases he with h | h
  · exact S.toTSetting.tprog_allIn hQ ex h
  simp only [S2, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    obtain ⟨N, hN⟩ := S.in2_MO hQ u.2
    exact allIn_of_MO hN
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 h
    unfold Par.prog at he'
    obtain ⟨u, rfl⟩ := List.mem_ofFn.1 he'
    apply allIn_shift
    have := Par.allIn_exprAt S.v2 S.hr2 (S.x2in dflt2) u.2
    rw [F.stage2_fix S.hf2] at this
    exact this

end Setting

/-- **Two consecutive row-selection stages as one Boolean circuit**, with the second stage
reading the child matrix produced by the first. -/
theorem two_stage_circuit {x : ℕ → ℤ} {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
    {z : Grid (2 ^ F.K) F.L} (hx : F.Input x V z) (dflt : Fin F.k ⊕ Fin F.s)
    (dflt2 : Fin F.k2 ⊕ Fin F.s2) (hr1 : F.P1.Ranges) (hr2 : F.P2.Ranges)
    (hd : 256 ≤ F.k + F.s) (hs : F.s = (F.k + F.s) / 128)
    (hd2 : 256 ≤ F.k2 + F.s2) (hs2 : F.s2 = (F.k2 + F.s2) / 128)
    {U : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) ℂ}
    (hU : U ∈ unitaryGroup (Fin F.k ⊕ Fin F.s) ℂ) {e : ℝ} (hUe : ‖cm V - U‖ ≤ e) {t : ℕ}
    (he : 16 * e + (1 / 2 : ℝ) ^ t ≤ 1 / 16)
    (hbS : F.bS = stepBits F.k F.s t) (hbph : F.bph = phaseBits F.s F.K t)
    (hnI : F.nI = stepIters t) (hPm : 0 < F.Pm) (hQ : F.QB < 2 ^ (F.W - 1)) :
    WF (F.nIn0 * F.W) (wcirc F.W F.nIn0 (letsProg F.nIn0 F.prog)) ∧
      (∀ u < F.nIn0 + F.prog.length,
        Holds (run (inBits F.W F.nIn0 x) (F.nIn0 * F.W) (wcirc F.W F.nIn0 (letsProg F.nIn0 F.prog)))
          (wout F.W F.nIn0 (letsProg F.nIn0 F.prog) (letsReg F.nIn0 F.prog u)) F.W
          (letsEval F.prog x F.nIn0 u)) ∧
      (List.range F.s).map (fun j => (allRows F.k F.s).getD
        (F.idx1 (letsEval F.prog x F.nIn0) j) dflt) = execRows V dflt ∧
      F.InC (letsEval F.prog x F.nIn0) (childQ V (execPerm V dflt) F.K F.Pm t z).get ∧
      (List.range F.s2).map (fun j => (allRows F.k2 F.s2).getD
        (F.idx2 (letsEval F.prog x F.nIn0) j) dflt2) =
        execRows (F.view2 (childQ V (execPerm V dflt) F.K F.Pm t z).get) dflt2 ∧
      (wcirc F.W F.nIn0 (letsProg F.nIn0 F.prog)).length ≤ 2 + 6 * F.W ^ 2 * letsSize F.prog := by
  set G := letsEval F.prog x F.nIn0 with hG
  obtain ⟨hVG, hzG⟩ := F.input_fix hx
  -- the selectors' hypotheses do not depend on the fixed point: build the setting
  have hK1 : 1 ≤ F.P1.K := by
    have : 1 ≤ selDbl F.d := (selDbl_facts (by unfold d; omega)).1
    exact this
  have hK2 : 1 ≤ F.P2.K := by
    have : 1 ≤ selDbl F.k := (selDbl_facts (by unfold k; omega)).1
    exact this
  have hf := F.fix_of_lets (x := x) hK1 hK2
  have hf2 := F.fix2_of_lets (x := x) hK1 hK2
  have hk : 0 < F.k := by unfold k; omega
  have S : F.Setting G V z dflt U e t :=
    { toTSetting := ⟨hf, hVG, hzG, hr1, hd, hs, hU, hUe, he, hbS, hbph, hnI, hPm, hk⟩,
      hf2 := hf2, hr2 := hr2, hd2 := hd2, hs2 := hs2 }
  have hW1 : 1 ≤ F.W := by have := hr1.hW; change F.W = 5 * F.E1 + 4 at this; omega
  have hlets : LetsIn F.W F.prog x F.nIn0 :=
    LetsIn_of_fix F.W F.prog x F.nIn0 (F.prog_ok hK1 hK2) fun j hj =>
      S.prog_allIn hQ dflt2 _ (List.getElem_mem hj)
  have hin : ∀ i < F.nIn0, InRange F.W (x i) := fun i hi => by
    have := S.toTSetting.input_in hQ hi
    rwa [hG, letsEval_lt F.prog x F.nIn0 hi] at this
  obtain ⟨hwf, hval, hlen⟩ := letCirc_spec hW1 (F.prog_ok hK1 hK2) x hin hlets
  obtain ⟨h1, h2, h3⟩ := F.two_stage_values hf hf2 hVG z hzG dflt dflt2 hr1 hr2 hd hs hd2 hs2 hU hUe he
    hbS hbph hnI
  exact ⟨hwf, hval, h1, h2, h3, hlen⟩

end FPar

end FbC

end LinearQuerySynthesis
