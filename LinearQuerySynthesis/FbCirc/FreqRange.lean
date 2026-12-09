/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.FreqVal
import LinearQuerySynthesis.FbCirc.Crude

/-!
# The ranges and the size of the frequency decoder block

For `s ≤ P`:

* `wd_bd`: every word of the block is at most `2^{A+1}` in absolute value;
* **`Dec_allIn`**: every word of the block is in range once `25 (A + ⌈log₂ P⌉) < W - 1` (the crude
  static bound for the words of bounded size, the sum of small terms for the five sums);
* **`letsSize_Dec`**: the block has size at most `nQ (5L + 3s + 24)`.
-/

namespace LinearQuerySynthesis

namespace FqC

open SLC SLC.WExp Exec FbC

/-- A value in `[-2^k, 2^k]`. -/
theorem nabs_le {x : ℤ} {k : ℕ} (h1 : -(2 : ℤ) ^ k ≤ x) (h2 : x ≤ 2 ^ k) : x.natAbs ≤ 2 ^ k := by
  have : |x| ≤ 2 ^ k := abs_le.2 ⟨h1, h2⟩
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

/-- The static check of a sum of small terms. -/
theorem MO_sumE {B : ℕ → ℕ} {V W c : ℕ} {l : List WExp} (hV : 1 ≤ V) (hb : ∀ e ∈ l, e.CBd B V)
    (hs : ∀ e ∈ l, e.size ≤ c) (hW1 : V * (c + 1) < W - 1)
    (hW2 : l.length * 2 ^ (V * (c + 1)) < 2 ^ (W - 1)) :
    MO B W (sumE l) (l.length * 2 ^ (V * (c + 1))) :=
  ⟨magOK_sumE_crude hV hb hs hW1 hW2, mag_sumE_crude hV hb hs⟩

theorem MO_geZ {B : ℕ → ℕ} {W N : ℕ} {e : WExp} (h : MO B W e N) (hN : 1 + N < 2 ^ (W - 1)) :
    MO B W (geZ W e) (1 + N) :=
  MO.add' (MO.cst' (by simp) (by omega)) (MO.sar' h _) hN

theorem size_sumE : ∀ l : List WExp, (sumE l).size = (l.map fun e => e.size + 1).sum + 1
  | [] => rfl
  | e :: es => by
    simp only [sumE, size, size_sumE es, List.map_cons, List.sum_cons]; omega

theorem size_sumE_range {n c : ℕ} {f : ℕ → WExp} (h : ∀ i < n, (f i).size ≤ c) :
    (sumE ((List.range n).map f)).size ≤ n * (c + 1) + 1 := by
  rw [size_sumE, List.map_map, SelC.listSum_range]
  have : ∑ i ∈ Finset.range n, ((fun e => e.size + 1) ∘ f) i ≤ ∑ _i ∈ Finset.range n, (c + 1) :=
    Finset.sum_le_sum fun i hi => by
      simp only [Function.comp_apply]; have := h i (Finset.mem_range.1 hi); omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

namespace QPar

variable {R : QPar}

/-! ### Sizes -/

theorem size_modP (e : WExp) : (R.modP e).size = 2 * e.size + 10 := by
  simp only [modP, divE, size]; omega

theorem size_modM (e : WExp) : (R.modM e).size = 2 * e.size + 4 := by
  simp only [modM, size]; omega

theorem size_geZ (W : ℕ) (e : WExp) : (geZ W e).size = e.size + 3 := by
  simp only [geZ, size]; omega

theorem size_eqW (W : ℕ) (x y : WExp) : (Prm.eqW W x y).size = 2 * (x.size + y.size) + 9 := by
  simp only [Prm.eqW, geZ, size]; omega

theorem size_eW (b i : ℕ) : (R.eW b i).size ≤ 1 := by unfold eW; split_ifs <;> simp [size]

theorem size_nfW (b a : ℕ) : (R.nfW b a).size ≤ 1 := by unfold nfW; split_ifs <;> simp [size]

theorem size_sgnE (b j : ℕ) : (R.sgnE b j).size ≤ 3 := by
  have := R.size_eW b j
  unfold sgnE; split_ifs <;> (try simp only [size]) <;> omega

theorem size_newtE (b j : ℕ) : (R.newtE b j).size ≤ 5 * j + 3 := by
  unfold newtE
  have h := size_sumE_range (n := j) (c := 4)
    (f := fun i => mul (cst ((-1 : ℤ) ^ (i + j + 1))) (mul (R.eW b i) (R.pW b (j - i))))
    (fun i _ => by have := R.size_eW b i; simp only [size, pW]; omega)
  simp only [size]; omega

theorem size_candE (o r a w : ℕ) : (R.candE o r a w).size ≤ 2 * R.L + 24 := by
  unfold candE
  by_cases h1 : w < R.L
  · rw [ite_eq_left h1, size_modP]
    have := R.size_sgnE (R.rb o r) (w + 1)
    have : (if w = 0 then cst 1 else var (R.hP (R.rb o r) a w)).size ≤ 1 := by
      split_ifs <;> simp [size]
    simp only [size]; omega
  rw [ite_eq_right h1]
  by_cases h2 : w = R.L
  · rw [ite_eq_left h2]
    have := size_sumE_range (n := R.L) (c := 1)
      (f := fun j => mul (var (R.rb o r + j)) (var (R.hP (R.rb o r) a (j + 1))))
      (fun i _ => by simp [size])
    omega
  rw [ite_eq_right h2]
  by_cases h3 : w = R.L + 1
  · rw [ite_eq_left h3, size_geZ]; simp [size]
  rw [ite_eq_right h3]
  have := R.size_nfW (R.rb o r) a
  by_cases h4 : w = R.L + 2
  · rw [ite_eq_left h4]; simp only [size]; omega
  · rw [ite_eq_right h4]; simp only [size]; omega

theorem size_diffE (o r l : ℕ) : (R.diffE o r l).size ≤ 3 * R.s + 2 := by
  unfold diffE
  have := size_sumE_range (n := R.s) (c := 2)
    (f := fun a => mul (var (R.rb o r + R.oCd + a * R.nC + R.L + 3)) (cst (R.ca a l : ℤ)))
    (fun i _ => by simp [size])
  simp only [size]; omega

theorem size_rndE (o r v : ℕ) : (R.rndE o r v).size ≤ 5 * R.L + 3 * R.s + 24 := by
  unfold rndE
  split_ifs
  · rw [size_eqW]; simp [size]
  · rw [size_modP]; simp [size]
  · have := R.size_newtE (R.rb o r) ((v - 2 * R.L) / 3 + 1); omega
  · rw [size_modP]; simp [size]
  · rw [size_modP]; simp [size]
  · have := R.size_candE o r ((v - R.oCd) / R.nC) ((v - R.oCd) % R.nC); omega
  · have := R.size_nfW (R.rb o r) R.s; simp only [size]; omega
  · have := R.size_diffE o r (v - R.oD); omega
  · rw [size_modM]; simp [size]
  · rw [size_modM]; simp [size]
  · simp only [size, size_geZ]; omega

theorem size_finE (o u : ℕ) : (R.finE o u).size ≤ R.L + 13 := by
  unfold finE
  split_ifs
  · rw [size_geZ]
    have := size_sumE_range (n := R.L) (c := 0)
      (f := fun r => var (R.rb o r + R.oCd + u * R.nC + R.L + 3)) (fun i _ => by simp [size])
    simp only [size]; omega
  · have := size_sumE_range (n := R.L + 1) (c := 0) (f := fun c => var (R.sb o R.L + c))
      (fun i _ => by simp [size])
    simp only [size, geZ]; omega

theorem size_qE (pz o u : ℕ) : (R.qE pz o u).size ≤ 5 * R.L + 3 * R.s + 24 := by
  unfold qE
  split_ifs
  · unfold segE; split_ifs
    · rw [size_modM]; simp [size]
    · rw [size_modM]; simp [size]
    · simp only [size, geZ]; omega
  · exact R.size_rndE _ _ _
  · have := R.size_finE o (u - R.oFin); omega

/-- **The size of the decoder block.** -/
theorem letsSize_Dec (pz o : ℕ) : letsSize (R.Dec pz o) ≤ R.nQ * (5 * R.L + 3 * R.s + 24) := by
  unfold letsSize Dec
  rw [List.map_ofFn]
  calc (List.ofFn (WExp.size ∘ fun u : Fin R.nQ => R.qE pz o u)).sum
        ≤ (List.ofFn fun _ : Fin R.nQ => 5 * R.L + 3 * R.s + 24).sum := by
          rw [List.sum_ofFn, List.sum_ofFn]
          exact Finset.sum_le_sum fun u _ => R.size_qE pz o u
    _ = R.nQ * (5 * R.L + 3 * R.s + 24) := by
          rw [List.sum_ofFn]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

namespace QIn

variable {pz o : ℕ} {G : ℕ → ℤ} (S : R.QIn pz o G)
include S

/-! ### The words are small -/

theorem P_le_A : (R.P : ℤ) ≤ 2 ^ R.A := by nlinarith [S.PP_bd, S.P1]

section Round

variable {r : ℕ} (hr : r < R.L) (T : R.SIn o r G)
include hr T

/-- The Newton words `N_j` and `R_j` are in range. -/
theorem nw_bd {j : ℕ} (hj1 : 1 ≤ j) (hjL : j ≤ R.L) :
    (0 ≤ G (R.rb o r + 2 * R.L + 3 * (j - 1)) ∧ G (R.rb o r + 2 * R.L + 3 * (j - 1)) < 2 ^ R.A) ∧
    (0 ≤ G (R.rb o r + 2 * R.L + 3 * (j - 1) + 1) ∧
      G (R.rb o r + 2 * R.L + 3 * (j - 1) + 1) < R.P) := by
  have hnR := R.nR_eq
  have hP := S.P1
  have hN : G (R.rb o r + 2 * R.L + 3 * (j - 1)) =
      ∑ i ∈ Finset.range j, (-1 : ℤ) ^ (i + j + 1) *
        (R.eV G (R.rb o r) i * R.pV G (R.rb o r) (j - i)) + ((j * R.P * R.P : ℕ) : ℤ) := by
    rw [show R.rb o r + 2 * R.L + 3 * (j - 1) = R.rb o r + (2 * R.L + 3 * (j - 1)) by omega,
      S.atR hr (by omega), rndE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), show (2 * R.L + 3 * (j - 1) - 2 * R.L) / 3 + 1 = j by omega]
    simp only [newtE, eval]
    rw [eval_sumE, List.map_map, SelC.listSum_range]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, eval, R.eW_eval, R.pW_eval]
  have hPj := S.P_bd
  have hjP : (2 * (j : ℤ)) * R.P * R.P ≤ (2 * R.L + 2) * R.P * R.P := by
    have : (j : ℤ) ≤ R.L := by exact_mod_cast hjL
    have : (0 : ℤ) ≤ R.P * R.P := by positivity
    nlinarith
  have hNb : 0 ≤ G (R.rb o r + 2 * R.L + 3 * (j - 1)) ∧
      G (R.rb o r + 2 * R.L + 3 * (j - 1)) < 2 ^ R.A := by
    rw [hN]
    have hs := sum_abs_le (n := j) (f := fun i => (-1 : ℤ) ^ (i + j + 1) *
      (R.eV G (R.rb o r) i * R.pV G (R.rb o r) (j - i))) (c := R.P * R.P) (fun i hi => by
        obtain ⟨e0, e1⟩ := S.eV_bd hr T (j := i) (by omega)
        obtain ⟨p0, p1⟩ := S.p_bd hr T (k := j - i) (by omega) (by omega)
        show |(-1 : ℤ) ^ (i + j + 1) * (R.eV G (R.rb o r) i * R.pV G (R.rb o r) (j - i))| ≤ _
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_nonneg e0,
          abs_of_nonneg p0]
        exact mul_le_mul e1.le p1.le p0 (by omega))
    rw [abs_le] at hs
    push_cast
    have hP0 : (0 : ℤ) < R.P * R.P := by positivity
    constructor <;> nlinarith
  have hRj : G (R.rb o r + 2 * R.L + 3 * (j - 1) + 1) =
      G (R.rb o r + 2 * R.L + 3 * (j - 1)) % R.P := by
    rw [show R.rb o r + 2 * R.L + 3 * (j - 1) + 1 = R.rb o r + (2 * R.L + 3 * (j - 1) + 1) by omega,
      S.atR hr (by omega), rndE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega),
      show R.rb o r + (2 * R.L + 3 * (j - 1) + 1) - 1 = R.rb o r + 2 * R.L + 3 * (j - 1) by omega]
    exact S.modP_val _ hNb.1 hNb.2
  refine ⟨hNb, ?_⟩
  rw [hRj]; exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem nf01 {a : ℕ} (ha : a < R.s) :
    G (R.rb o r + R.oCd + a * R.nC + R.L + 2) = 0 ∨
      G (R.rb o r + R.oCd + a * R.nC + R.L + 2) = 1 := by
  have e := S.nf_val hr T (a + 1) ha
  have e' : (R.nfW (R.rb o r) (a + 1)).eval G = G (R.rb o r + R.oCd + a * R.nC + R.L + 2) := by
    simp only [nfW, ite_eq_right (Nat.succ_ne_zero a), Nat.add_sub_cancel, eval]
  rw [← e', e]
  exact nfP01 _ (fun a' ha' => S.t01 hr T ha') (a + 1) ha

theorem g01 {a : ℕ} (ha : a < R.s) :
    G (R.rb o r + R.oCd + a * R.nC + R.L + 3) = 0 ∨
      G (R.rb o r + R.oCd + a * R.nC + R.L + 3) = 1 := by
  rw [S.g_val hr T ha]
  rcases T.ha with h | h <;>
    rcases nfP01 (R.tV G (R.rb o r)) (fun a' ha' => S.t01 hr T ha') a ha.le with h' | h' <;>
    rcases S.t01 hr T ha with h'' | h'' <;> simp [h, h', h'']

theorem D_bd (hsP : R.s ≤ R.P) {l : ℕ} (hl : l < R.L) :
    -(2 : ℤ) ^ (R.A + 1) ≤ G (R.rb o r + R.oD + l) ∧ G (R.rb o r + R.oD + l) ≤ 2 ^ (R.A + 1) := by
  rw [S.diff_val hr hl]
  have hv := T.hl l hl
  have hP2 : (0 : ℤ) < R.P := by have := S.P1; omega
  have hs : |∑ a ∈ Finset.range R.s,
      G (R.rb o r + R.oCd + a * R.nC + R.L + 3) * (R.ca a l : ℤ)| ≤ R.s * R.P :=
    sum_abs_le (fun a ha => by
      have hca : (R.ca a l : ℤ) < R.P := by
        unfold ca; exact_mod_cast Nat.mod_lt _ (by have := S.hP; omega)
      have hca0 : (0 : ℤ) ≤ R.ca a l := by positivity
      rcases S.g01 hr T ha with h | h <;> rw [h]
      · rw [zero_mul, abs_zero]; omega
      · rw [one_mul, abs_of_nonneg hca0]; omega)
  rw [abs_le] at hs
  have hsP' : (R.s : ℤ) * R.P ≤ R.P * R.P := by
    have : (R.s : ℤ) ≤ R.P := by exact_mod_cast hsP
    nlinarith
  have hPP := S.PP_bd
  have hM := S.M_bd
  have h2 := S.two_A
  constructor <;> nlinarith

/-- **Every word of a round is at most `2^{A+1}`.** -/
theorem rnd_bd (hsP : R.s ≤ R.P) {w : ℕ} (hw : w < R.nR) :
    (G (R.rb o r + w)).natAbs ≤ 2 ^ (R.A + 1) := by
  have hnR := R.nR_eq
  have h2 := S.two_A
  have h0 : (0 : ℤ) < 2 ^ R.A := by positivity
  have hM := S.M_bd
  have hP := S.P1
  have hPA := S.P_le_A
  have hLP := S.LP_bd
  have k01 : ∀ x : ℤ, x = 0 ∨ x = 1 → x.natAbs ≤ 2 ^ (R.A + 1) := by
    intro x hx; apply nabs_le <;> rcases hx with rfl | rfl <;> linarith
  have kA : ∀ x : ℤ, 0 ≤ x → x ≤ 2 ^ R.A → x.natAbs ≤ 2 ^ (R.A + 1) := by
    intro x h1 h3; apply nabs_le <;> linarith
  have kM : ∀ y : ℤ, (y % (R.M : ℤ)).natAbs ≤ 2 ^ (R.A + 1) := by
    intro y
    have hM0 : (0 : ℤ) < R.M := by positivity
    exact kA _ (Int.emod_nonneg _ hM0.ne') (by have := Int.emod_lt_of_pos y hM0; linarith)
  have kP : ∀ y : ℤ, (y % (R.P : ℤ)).natAbs ≤ 2 ^ (R.A + 1) := by
    intro y
    have hP0 : (0 : ℤ) < R.P := by omega
    exact kA _ (Int.emod_nonneg _ hP0.ne') (by have := Int.emod_lt_of_pos y hP0; linarith)
  by_cases c1 : w < R.L
  · rw [S.ind_val hr T c1]; exact k01 _ (by split_ifs <;> simp)
  by_cases c2 : w < 2 * R.L
  · rw [show R.rb o r + w = R.rb o r + R.L + (w - R.L) by omega, S.p_val hr T (by omega)]
    exact kP _
  by_cases c3 : w < 5 * R.L
  · set j' := (w - 2 * R.L) / 3 with hj'
    have hj : j' + 1 ≤ R.L := by omega
    obtain ⟨hN, hR⟩ := S.nw_bd hr T (j := j' + 1) (by omega) hj
    simp only [Nat.add_sub_cancel] at hN hR
    rcases (by omega : (w - 2 * R.L) % 3 = 0 ∨ (w - 2 * R.L) % 3 = 1 ∨ (w - 2 * R.L) % 3 = 2)
      with h | h | h
    · rw [show R.rb o r + w = R.rb o r + 2 * R.L + 3 * j' by omega]
      exact kA _ hN.1 hN.2.le
    · rw [show R.rb o r + w = R.rb o r + 2 * R.L + 3 * j' + 1 by omega]
      exact kA _ hR.1 (by linarith [hR.2])
    · have he := S.eV_bd hr T (j := j' + 1) hj
      have e : R.eV G (R.rb o r) (j' + 1) = G (R.rb o r + w) := by
        unfold eV; rw [ite_eq_right (by omega)]; congr 1; omega
      rw [← e]; exact kA _ he.1 (by linarith [he.2])
  by_cases c4 : w < R.oAc
  · have e1 := Nat.div_add_mod' (w - R.oCd) R.nC
    have e2 := Nat.mod_lt (w - R.oCd) (show 0 < R.nC by qomega)
    set a := (w - R.oCd) / R.nC with ha'
    set c := (w - R.oCd) % R.nC with hc'
    have ha : a < R.s := by
      by_contra hcon
      have : R.s * R.nC ≤ a * R.nC := Nat.mul_le_mul_right _ (by omega)
      qomega
    have hpos : R.rb o r + w = R.rb o r + R.oCd + a * R.nC + c := by qomega
    rw [hpos]
    have pe : ∀ k, R.rb o r + R.oCd + a * R.nC + (R.L + k) =
        R.rb o r + R.oCd + a * R.nC + R.L + k := fun k => by omega
    by_cases d1 : c < R.L
    · have h := S.hV_bd hr T ha (j := c + 1) (by omega)
      have e : R.hV G (R.rb o r) a (c + 1) = G (R.rb o r + R.oCd + a * R.nC + c) := by
        simp only [hV, ite_eq_right (Nat.succ_ne_zero c), QPar.hP, Nat.add_sub_cancel]
      rw [← e]; exact kA _ h.1 (by linarith [h.2])
    by_cases d2 : c = R.L
    · rw [d2]; have h := S.ch_bd hr T ha
      exact kA _ h.1 (by linarith [h.2])
    by_cases d3 : c = R.L + 1
    · rw [d3, pe]; have h := S.t01 hr T ha; unfold tV at h; exact k01 _ h
    by_cases d4 : c = R.L + 2
    · rw [d4, pe]; exact k01 _ (S.nf01 hr T ha)
    have d5 : c = R.L + 3 := by qomega
    rw [d5, pe]; exact k01 _ (S.g01 hr T ha)
  by_cases c5 : w = R.oAc
  · rw [c5]; exact k01 _ (S.act01 hr T)
  by_cases c6 : w < R.oSt
  · have := S.D_bd hr T hsP (l := w - R.oD) (by qomega)
    rw [show R.rb o r + w = R.rb o r + R.oD + (w - R.oD) by qomega]
    exact nabs_le this.1 this.2
  by_cases c7 : w = R.oSt
  · rw [c7, show R.rb o r + R.oSt = R.sb o (r + 1) from rfl, S.st0_val hr T]; exact kM _
  by_cases c8 : w < R.oSt + R.L + 1
  · rw [show R.rb o r + w = R.sb o (r + 1) + 1 + (w - R.oSt - 1) by
        show _ = R.rb o r + R.oSt + 1 + (w - R.oSt - 1); qomega,
      S.stl_val hr T (by qomega)]
    exact kM _
  · have c9 : w = R.oSt + R.L + 1 := by qomega
    rw [c9, show R.rb o r + (R.oSt + R.L + 1) = R.sb o (r + 1) + R.L + 1 by
        show _ = R.rb o r + R.oSt + R.L + 1; omega, S.sta_val hr T]
    exact k01 _ (by rcases S.act01 hr T with h | h <;> rw [h] <;> split_ifs <;> simp)

end Round

/-- The first words are in range. -/
theorem seg_bd {u : ℕ} (hu : u < R.nS0) : (G (o + u)).natAbs ≤ 2 ^ (R.A + 1) := by
  have h2 := S.two_A
  have h0 : (0 : ℤ) < 2 ^ R.A := by positivity
  have hM := S.M_bd
  have hM0 : (0 : ℤ) < R.M := by positivity
  rcases Nat.eq_zero_or_pos u with h | h
  · subst h; rw [Nat.add_zero, S.m0_val]
    exact nabs_le (by linarith [Int.emod_nonneg (-G pz) hM0.ne'])
      (by linarith [Int.emod_lt_of_pos (-G pz) hM0])
  by_cases h' : u ≤ R.L
  · rw [show o + u = o + 1 + (u - 1) by omega, S.coord_val (by omega)]
    exact nabs_le (by linarith [Int.emod_nonneg (-G (pz + 1 + (u - 1))) hM0.ne'])
      (by linarith [Int.emod_lt_of_pos (-G (pz + 1 + (u - 1))) hM0])
  · rw [show o + u = o + R.L + 1 by qomega, S.act0_val]
    split_ifs <;> exact nabs_le (by linarith) (by linarith)

/-- The final words are in range. -/
theorem fin_bd (hsP : R.s ≤ R.P) {u : ℕ} (hu : u < R.s + 1) :
    (G (o + R.oFin + u)).natAbs ≤ 2 ^ (R.A + 1) := by
  have _ := hsP  -- not needed by this proof; kept in the statement
  have h2 := S.two_A
  have h0 : (0 : ℤ) < 2 ^ R.A := by positivity
  have hA' := S.A_le
  have hL := S.L_bd
  rw [S.atF hu, finE]
  split_ifs with h1
  · have hg : ∀ r ∈ Finset.range R.L,
        G (R.rb o r + R.oCd + u * R.nC + R.L + 3) = 0 ∨
          G (R.rb o r + R.oCd + u * R.nC + R.L + 3) = 1 := fun r hr =>
      S.g01 (Finset.mem_range.1 hr) (S.sIn_all r (Finset.mem_range.1 hr).le) h1
    have hs0 : 0 ≤ ∑ r ∈ Finset.range R.L, G (R.rb o r + R.oCd + u * R.nC + R.L + 3) :=
      Finset.sum_nonneg fun r hr => by rcases hg r hr with h | h <;> rw [h]; norm_num
    have hs1 : ∑ r ∈ Finset.range R.L, G (R.rb o r + R.oCd + u * R.nC + R.L + 3) ≤ R.L := by
      calc _ ≤ ∑ _r ∈ Finset.range R.L, (1 : ℤ) := Finset.sum_le_sum fun r hr => by
              rcases hg r hr with h | h <;> rw [h]
              norm_num
        _ = R.L := by simp
    have e : (sub (sumE ((List.range R.L).map fun r =>
        var (R.rb o r + R.oCd + u * R.nC + R.L + 3))) (cst 1)).eval G =
          ∑ r ∈ Finset.range R.L, G (R.rb o r + R.oCd + u * R.nC + R.L + 3) - 1 := by
      simp only [eval]; rw [eval_sumE, List.map_map, SelC.listSum_range]; rfl
    rw [geZ_eq e (S.inRb (by linarith) (by linarith))]
    split_ifs <;> exact nabs_le (by linarith) (by linarith)
  · have T := S.sIn_all R.L le_rfl
    have hm := S.m0_bd
    have hM := S.M_bd
    have hLM := S.LM_bd
    have hS : (sumE ((List.range (R.L + 1)).map fun c => var (R.sb o R.L + c))).eval G =
        ∑ c ∈ Finset.range (R.L + 1), G (R.sb o R.L + c) := by
      rw [eval_sumE, List.map_map, SelC.listSum_range]; rfl
    have hb : ∀ c ∈ Finset.range (R.L + 1), 0 ≤ G (R.sb o R.L + c) ∧ G (R.sb o R.L + c) < R.M := by
      intro c hc
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h; exact T.h0
      · have := T.hl (c - 1) (by have := Finset.mem_range.1 hc; omega)
        rwa [show R.sb o R.L + 1 + (c - 1) = R.sb o R.L + c by omega] at this
    have hs0 : 0 ≤ ∑ c ∈ Finset.range (R.L + 1), G (R.sb o R.L + c) :=
      Finset.sum_nonneg fun c hc => (hb c hc).1
    have hs1 : ∑ c ∈ Finset.range (R.L + 1), G (R.sb o R.L + c) ≤ ((R.L : ℤ) + 1) * R.M := by
      calc _ ≤ ∑ _c ∈ Finset.range (R.L + 1), (R.M : ℤ) :=
            Finset.sum_le_sum fun c hc => (hb c hc).2.le
        _ = ((R.L : ℤ) + 1) * R.M := by simp
    simp only [eval]
    rw [geZ_eq (x := (R.L : ℤ) - G o) rfl (S.inRb (by linarith) (by linarith)),
      geZ_eq (x := 0 - (sumE ((List.range (R.L + 1)).map fun c => var (R.sb o R.L + c))).eval G) rfl
        (S.inRb (by rw [hS]; linarith) (by rw [hS]; linarith))]
    split_ifs <;> exact nabs_le (by linarith) (by linarith)

/-- **Every word of the decoder block is at most `2^{A+1}`.** -/
theorem wd_bd (hsP : R.s ≤ R.P) {v : ℕ} (hv : v < R.nQ) : (G (o + v)).natAbs ≤ 2 ^ (R.A + 1) := by
  by_cases h1 : v < R.nS0
  · exact S.seg_bd h1
  by_cases h2 : v < R.oFin
  · have hn : 0 < R.nR := by rw [nR_eq]; omega
    have e := Nat.div_add_mod' (v - R.nS0) R.nR
    have hw := Nat.mod_lt (v - R.nS0) hn
    have hr : (v - R.nS0) / R.nR < R.L := by
      rw [Nat.div_lt_iff_lt_mul hn]; qomega
    have := S.rnd_bd hr (S.sIn_all _ hr.le) hsP hw
    rwa [show R.rb o ((v - R.nS0) / R.nR) + (v - R.nS0) % R.nR = o + v by qomega] at this
  · have := S.fin_bd hsP (u := v - R.oFin) (by qomega)
    rwa [show o + R.oFin + (v - R.oFin) = o + v by omega] at this

/-! ### The range condition -/

theorem tq_ge : R.A + 1 ≤ R.tq := by
  have : 0 < Nat.clog 2 R.P := Nat.clog_pos (by norm_num) (by have := S.hP; omega)
  simp only [QPar.tq]; omega

theorem kdiv_le : (2 ^ R.tq + R.P - 1) / R.P ≤ 2 ^ R.tq := by
  apply Nat.div_le_of_le_mul
  have h1 : 1 ≤ 2 ^ R.tq := Nat.one_le_two_pow
  obtain ⟨q, hq⟩ : ∃ q, R.P = q + 1 := ⟨R.P - 1, by have := S.hP; omega⟩
  rw [hq, show 2 ^ R.tq + (q + 1) - 1 = 2 ^ R.tq + q by omega]
  nlinarith

theorem cA {c : ℤ} (h : c.natAbs ≤ 2 ^ R.A) : (cst c).CBd (fun v => (G v).natAbs) R.tq :=
  (show c.natAbs ≤ 2 ^ R.A from h).trans
    (Nat.pow_le_pow_right (by norm_num) (by have := S.tq_ge; omega))

theorem cNat {k : ℕ} (h : (k : ℤ) ≤ 2 ^ R.A) : (cst (k : ℤ)).CBd (fun v => (G v).natAbs) R.tq :=
  S.cA (by rw [Int.natAbs_natCast]; exact_mod_cast h)

theorem LL_bd : (2 * R.L + 4 : ℤ) ≤ 2 ^ R.A := by
  have h1 : ((R.L : ℤ) + 2) * R.M ≤ 2 ^ R.A := by exact_mod_cast S.hA1
  have h2 : (2 : ℤ) ≤ R.M := by have := S.hP; have := S.hPM; exact_mod_cast (by omega : 2 ≤ R.M)
  nlinarith

theorem cSmall {k : ℕ} (h : k ≤ 2 * R.L + 4) :
    (cst (k : ℤ)).CBd (fun v => (G v).natAbs) R.tq :=
  S.cNat (by have := S.LL_bd; have : (k : ℤ) ≤ 2 * R.L + 4 := (by exact_mod_cast h); linarith)

theorem cltP {k : ℕ} (h : k < R.P) : (cst (k : ℤ)).CBd (fun v => (G v).natAbs) R.tq :=
  S.cNat (by have := S.P_le_A; have : (k : ℤ) < R.P := (by exact_mod_cast h); linarith)

theorem cb_modP {e : WExp} (he : e.CBd (fun v => (G v).natAbs) R.tq) :
    (R.modP e).CBd (fun v => (G v).natAbs) R.tq := by
  unfold QPar.modP divE
  refine ⟨he, S.cNat S.P_le_A, ⟨⟨he, ?_⟩, ?_⟩, ?_⟩
  · show (((0 * R.P : ℕ) : ℤ)).natAbs ≤ 2 ^ R.tq; simp
  · show ((((2 ^ R.tq + R.P - 1) / R.P : ℕ) : ℤ)).natAbs ≤ 2 ^ R.tq
    rw [Int.natAbs_natCast]; exact S.kdiv_le
  · show (((0 : ℕ) : ℤ)).natAbs ≤ 2 ^ R.tq; simp

theorem cb_modM {e : WExp} (he : e.CBd (fun v => (G v).natAbs) R.tq) :
    (R.modM e).CBd (fun v => (G v).natAbs) R.tq := by
  unfold QPar.modM
  exact ⟨he, S.cNat (by have := S.M_bd; linarith), he⟩

theorem cb_in {x : ℕ} (h1 : pz ≤ x) (h2 : x ≤ pz + R.L) :
    (var x).CBd (fun v => (G v).natAbs) R.tq := by
  show (G x).natAbs ≤ 2 ^ R.tq
  obtain ⟨g0, g1⟩ := S.hz (x - pz) (by omega)
  rw [show pz + (x - pz) = x by omega] at g0 g1
  have hM := S.M_bd
  have h0 : (0 : ℤ) < 2 ^ R.A := by positivity
  exact (nabs_le (k := R.A) (x := G x) (by linarith) (by linarith)).trans
    (Nat.pow_le_pow_right (by norm_num) (by have := S.tq_ge; omega))

section Ranges

variable (hsP : R.s ≤ R.P)
include hsP

theorem cb_blk {x : ℕ} (h1 : o ≤ x) (h2 : x < o + R.nQ) :
    (var x).CBd (fun v => (G v).natAbs) R.tq := by
  show (G x).natAbs ≤ 2 ^ R.tq
  have := S.wd_bd hsP (v := x - o) (by omega)
  rw [show o + (x - o) = x by omega] at this
  exact this.trans (Nat.pow_le_pow_right (by norm_num) S.tq_ge)

theorem cb_rnd {r x : ℕ} (hr : r < R.L) (h1 : R.rb o r ≤ x) (h2 : x < R.rb o r + R.nR) :
    (var x).CBd (fun v => (G v).natAbs) R.tq := by
  have h := R.round_le hr
  rw [Nat.add_mul, one_mul] at h
  exact S.cb_blk hsP (by qomega) (by qomega)

theorem cb_sb {r x : ℕ} (hr : r ≤ R.L) (h1 : R.sb o r ≤ x) (h2 : x ≤ R.sb o r + R.L + 1) :
    (var x).CBd (fun v => (G v).natAbs) R.tq := by
  have h3 := R.sb_lt o hr
  have h4 := R.sb_ge o r
  have h : r * R.nR ≤ R.L * R.nR := Nat.mul_le_mul_right _ hr
  exact S.cb_blk hsP (by omega) (by qomega)

theorem cb_cand {r a c : ℕ} (hr : r < R.L) (ha : a < R.s) (hc : c < R.nC) :
    (var (R.rb o r + R.oCd + a * R.nC + c)).CBd (fun v => (G v).natAbs) R.tq := by
  have := R.cand_lt ha hc
  have hnR := R.nR_eq
  exact S.cb_rnd hsP hr (by omega) (by qomega)

theorem cb_nf {r a : ℕ} (hr : r < R.L) (ha : a ≤ R.s) :
    (R.nfW (R.rb o r) a).CBd (fun v => (G v).natAbs) R.tq := by
  unfold nfW
  split_ifs with h
  · exact S.cSmall (k := 1) (by omega)
  · have := S.cb_cand hsP hr (a := a - 1) (c := R.L + 2) (by omega) (by qomega)
    rwa [show R.rb o r + R.oCd + (a - 1) * R.nC + (R.L + 2) =
      R.rb o r + R.oCd + (a - 1) * R.nC + R.L + 2 by omega] at this

theorem cb_eW {r i : ℕ} (hr : r < R.L) (hi : i ≤ R.L) :
    (R.eW (R.rb o r) i).CBd (fun v => (G v).natAbs) R.tq := by
  have hnR := R.nR_eq
  unfold eW
  split_ifs with h
  · exact S.cSmall (k := 1) (by omega)
  · exact S.cb_rnd hsP hr (by omega) (by omega)

variable (hWd : 25 * R.tq < R.W - 1)
include hWd

theorem crude_ok {e : WExp} (hc : e.CBd (fun v => (G v).natAbs) R.tq) (hs : e.size ≤ 24) :
    e.AllIn R.W G :=
  allIn_crude (by have := S.tq_ge; omega) hc (lt_of_le_of_lt (by nlinarith) hWd)

theorem pw_lt {k : ℕ} (hk : k ≤ 24) : 2 ^ (R.tq * k) < 2 ^ (R.W - 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- A count at most `2^tq` times a power. -/
theorem cnt_lt {n k : ℕ} (hn : n ≤ 2 ^ R.tq) (hk : k ≤ 22) :
    n * 2 ^ (R.tq * k) + 2 ^ (R.tq * k) < 2 ^ (R.W - 1) := by
  have h1 : n * 2 ^ (R.tq * k) + 2 ^ (R.tq * k) ≤ 2 ^ (R.tq * (k + 2)) := by
    have e : 2 ^ (R.tq * (k + 2)) = 2 ^ R.tq * 2 ^ R.tq * 2 ^ (R.tq * k) := by
      rw [← pow_add, ← pow_add]; ring_nf
    have h2 : 2 ≤ 2 ^ R.tq := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ R.tq := Nat.pow_le_pow_right (by norm_num) (by have := S.tq_ge; omega)
    rw [e]
    have h3 : 2 * 2 ^ R.tq ≤ 2 ^ R.tq * 2 ^ R.tq := Nat.mul_le_mul_right _ h2
    have : n + 1 ≤ 2 ^ R.tq * 2 ^ R.tq := by omega
    calc n * 2 ^ (R.tq * k) + 2 ^ (R.tq * k) = (n + 1) * 2 ^ (R.tq * k) := by ring
      _ ≤ 2 ^ R.tq * 2 ^ R.tq * 2 ^ (R.tq * k) := Nat.mul_le_mul_right _ this
  exact lt_of_le_of_lt h1 (S.pw_lt hsP hWd (by omega))

theorem L_le_tq : R.L + 1 ≤ 2 ^ R.tq := by
  have := S.L_bd
  have h : (2 : ℤ) ^ R.A ≤ 2 ^ R.tq := pow_le_pow_right₀ (by norm_num) (by have := S.tq_ge; omega)
  have : ((R.L + 1 : ℕ) : ℤ) ≤ ((2 ^ R.tq : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast this

theorem s_le_tq : R.s ≤ 2 ^ R.tq := by
  have := S.P_le_A
  have h : (2 : ℤ) ^ R.A ≤ 2 ^ R.tq := pow_le_pow_right₀ (by norm_num) (by have := S.tq_ge; omega)
  have : ((R.s : ℕ) : ℤ) ≤ ((2 ^ R.tq : ℕ) : ℤ) := by
    push_cast; have : (R.s : ℤ) ≤ R.P := by exact_mod_cast hsP
    linarith
  exact_mod_cast this

theorem var_MO {x : ℕ} (h : (var x).CBd (fun v => (G v).natAbs) R.tq) :
    MO (fun v => (G v).natAbs) R.W (var x) (2 ^ R.tq) :=
  MO.var' h (by simpa using S.pw_lt hsP hWd (k := 1) (by norm_num))

/-- The first words are in range. -/
theorem seg_allIn {u : ℕ} (hu : u < R.nS0) : (R.segE pz o u).AllIn R.W G := by
  unfold segE
  split_ifs with d1 d2
  · exact S.crude_ok hsP hWd (S.cb_modM ⟨S.cSmall (k := 0) (by omega), S.cb_in le_rfl (by omega)⟩)
      (by rw [size_modM]; simp [size])
  · exact S.crude_ok hsP hWd (S.cb_modM ⟨S.cSmall (k := 0) (by omega),
      S.cb_in (by omega) (by omega)⟩) (by rw [size_modM]; simp [size])
  · have ho := S.cb_blk hsP (x := o) le_rfl (by qomega)
    refine S.crude_ok hsP hWd ⟨CBd_geZ ⟨ho, S.cSmall (k := 1) (by omega)⟩,
      CBd_geZ ⟨S.cSmall (k := R.L) (by omega), ho⟩⟩ (by simp [size, geZ])

/-- The words of a round are in range. -/
theorem rnd_allIn {r v : ℕ} (hr : r < R.L) (hv : v < R.nR) : (R.rndE o r v).AllIn R.W G := by
  have hnR := R.nR_eq
  have hV : 1 ≤ R.tq := by have := S.tq_ge; omega
  have ho := S.cb_blk hsP (x := o) le_rfl (by qomega)
  have hL := S.L_le_tq hsP hWd
  unfold rndE
  split_ifs with e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  · exact S.crude_ok hsP hWd ⟨CBd_geZ ⟨ho, S.cSmall (by omega)⟩, CBd_geZ ⟨S.cSmall (by omega), ho⟩⟩
      (by rw [size_eqW]; simp [size])
  · exact S.crude_ok hsP hWd (S.cb_modP (S.cb_sb hsP hr.le (by omega) (by omega)))
      (by rw [size_modP]; simp [size])
  · -- the Newton sums
    set j := (v - 2 * R.L) / 3 + 1 with hj
    have hjL : j ≤ R.L := by omega
    unfold newtE
    have hel : ∀ e ∈ (List.range j).map (fun i =>
        mul (cst ((-1 : ℤ) ^ (i + j + 1))) (mul (R.eW (R.rb o r) i) (R.pW (R.rb o r) (j - i)))),
        e.CBd (fun v => (G v).natAbs) R.tq ∧ e.size ≤ 4 := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
      have hi' := List.mem_range.1 hi
      refine ⟨⟨S.cA (by rw [Int.natAbs_pow]; simp [Nat.one_le_two_pow]), S.cb_eW hsP hr (by omega),
        S.cb_rnd hsP hr (by omega) (by omega)⟩, ?_⟩
      have := R.size_eW (R.rb o r) i
      simp only [size, pW]; omega
    have hc : ((j * R.P * R.P : ℕ) : ℤ).natAbs ≤ 2 ^ R.tq := by
      have h1 := S.P_bd
      have h2 : ((j * R.P * R.P : ℕ) : ℤ) ≤ 2 ^ R.A := by
        push_cast
        have : (j : ℤ) ≤ R.L := by exact_mod_cast hjL
        have : (0 : ℤ) ≤ R.P * R.P := by positivity
        nlinarith
      exact (S.cNat h2 : _)
    have hS := MO_sumE (W := R.W) (c := 4) hV (fun e he => (hel e he).1) (fun e he => (hel e he).2)
      (by nlinarith) (by
        rw [List.length_map, List.length_range]
        have := S.cnt_lt hsP hWd (n := j) (k := 4 + 1) (by omega) (by norm_num)
        exact lt_of_le_of_lt (Nat.le_add_right _ _) this)
    rw [List.length_map, List.length_range] at hS
    refine allIn_of_MO (MO.add' hS (MO.cst' hc (by simpa using S.pw_lt hsP hWd (k := 1) (by norm_num)))
      ?_)
    have := S.cnt_lt hsP hWd (n := j) (k := 4 + 1) (by omega) (by norm_num)
    have hle : 2 ^ R.tq ≤ 2 ^ (R.tq * (4 + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    exact lt_of_le_of_lt (Nat.add_le_add_left hle _) this
  · exact S.crude_ok hsP hWd (S.cb_modP (S.cb_rnd hsP hr (by omega) (by omega)))
      (by rw [size_modP]; simp [size])
  · have hinv : R.invP ((v - 2 * R.L) / 3 + 1) < R.P := by
      have : NeZero R.P := ⟨by have := S.hP; omega⟩
      unfold invP; exact ZMod.val_lt _
    exact S.crude_ok hsP hWd (S.cb_modP ⟨S.cltP hinv, S.cb_rnd hsP hr (by omega) (by omega)⟩)
      (by rw [size_modP]; simp [size])
  · -- the candidates
    have e1' := Nat.div_add_mod' (v - R.oCd) R.nC
    have e2' := Nat.mod_lt (v - R.oCd) (show 0 < R.nC by qomega)
    set a := (v - R.oCd) / R.nC with ha'
    set w := (v - R.oCd) % R.nC with hw'
    have ha : a < R.s := by
      by_contra hcon
      have : R.s * R.nC ≤ a * R.nC := Nat.mul_le_mul_right _ (by omega)
      qomega
    have hca : ∀ c < R.nC, (var (R.rb o r + R.oCd + a * R.nC + c)).CBd (fun v => (G v).natAbs) R.tq :=
      fun c hc => S.cb_cand hsP hr ha hc
    unfold candE
    by_cases f1 : w < R.L
    · rw [ite_eq_left f1]
      have hif : (if w = 0 then cst 1 else var (R.hP (R.rb o r) a w)).CBd
          (fun v => (G v).natAbs) R.tq ∧
            (if w = 0 then cst 1 else var (R.hP (R.rb o r) a w)).size ≤ 1 := by
        split_ifs with h
        · exact ⟨S.cSmall (k := 1) (by omega), by simp [size]⟩
        · exact ⟨hca (w - 1) (by qomega), by simp [size]⟩
      have hsg : (R.sgnE (R.rb o r) (w + 1)).CBd (fun v => (G v).natAbs) R.tq := by
        have := S.cb_eW hsP hr (i := w + 1) (by omega)
        unfold sgnE; split_ifs
        · exact this
        · exact ⟨S.cNat S.P_le_A, this⟩
      have hxa : R.xa a < R.P := by unfold xa; exact Nat.mod_lt _ (by have := S.hP; omega)
      refine S.crude_ok hsP hWd (S.cb_modP ⟨⟨hif.1, S.cltP hxa⟩, hsg⟩) ?_
      have := R.size_sgnE (R.rb o r) (w + 1)
      rw [size_modP]; simp only [size]; omega
    rw [ite_eq_right f1]
    by_cases f2 : w = R.L
    · rw [ite_eq_left f2]
      have hel : ∀ e ∈ (List.range R.L).map (fun j =>
          mul (var (R.rb o r + j)) (var (R.hP (R.rb o r) a (j + 1)))),
          e.CBd (fun v => (G v).natAbs) R.tq ∧ e.size ≤ 1 := by
        intro e he
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
        have hj' := List.mem_range.1 hj
        refine ⟨⟨S.cb_rnd hsP hr (by omega) (by omega), ?_⟩, by simp [size]⟩
        have := hca j (by qomega)
        simpa [QPar.hP] using this
      refine allIn_of_MO (MO_sumE (W := R.W) (c := 1) hV (fun e he => (hel e he).1)
        (fun e he => (hel e he).2) (by nlinarith) ?_)
      rw [List.length_map, List.length_range]
      have := S.cnt_lt hsP hWd (n := R.L) (k := 1 + 1) (by omega) (by norm_num)
      exact lt_of_le_of_lt (Nat.le_add_right _ _) this
    rw [ite_eq_right f2]
    by_cases f3 : w = R.L + 1
    · rw [ite_eq_left f3]
      exact S.crude_ok hsP hWd (CBd_geZ ⟨S.cSmall (k := 0) (by omega), hca R.L (by qomega)⟩)
        (by rw [size_geZ]; simp [size])
    rw [ite_eq_right f3]
    have hnf := S.cb_nf hsP hr (a := a) ha.le
    have hnfs := R.size_nfW (R.rb o r) a
    have ht : (var (R.rb o r + R.oCd + a * R.nC + R.L + 1)).CBd (fun v => (G v).natAbs) R.tq := by
      have := hca (R.L + 1) (by qomega)
      rwa [show R.rb o r + R.oCd + a * R.nC + (R.L + 1) = R.rb o r + R.oCd + a * R.nC + R.L + 1
        by omega] at this
    by_cases f4 : w = R.L + 2
    · rw [ite_eq_left f4]
      exact S.crude_ok hsP hWd ⟨hnf, ⟨S.cSmall (k := 1) (by omega), ht⟩⟩ (by simp only [size]; omega)
    · rw [ite_eq_right f4]
      exact S.crude_ok hsP hWd ⟨S.cb_sb hsP hr.le (by omega) le_rfl, ⟨hnf, ht⟩⟩
        (by simp only [size]; omega)
  · exact S.crude_ok hsP hWd ⟨S.cb_sb hsP hr.le (by omega) le_rfl,
      ⟨S.cSmall (k := 1) (by omega), S.cb_nf hsP hr le_rfl⟩⟩
      (by have := R.size_nfW (R.rb o r) R.s; simp only [size]; omega)
  · -- the differences
    unfold diffE
    have hel : ∀ e ∈ (List.range R.s).map (fun a =>
        mul (var (R.rb o r + R.oCd + a * R.nC + R.L + 3)) (cst (R.ca a (v - R.oD) : ℤ))),
        e.CBd (fun v => (G v).natAbs) R.tq ∧ e.size ≤ 2 := by
      intro e he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      have ha' := List.mem_range.1 ha
      have hc := S.cb_cand hsP hr ha' (c := R.L + 3) (by qomega)
      rw [show R.rb o r + R.oCd + a * R.nC + (R.L + 3) = R.rb o r + R.oCd + a * R.nC + R.L + 3
        by omega] at hc
      have hca : R.ca a (v - R.oD) < R.P := by unfold ca; exact Nat.mod_lt _ (by have := S.hP; omega)
      exact ⟨⟨hc, S.cltP hca⟩, by simp [size]⟩
    have hS := MO_sumE (W := R.W) (c := 2) hV (fun e he => (hel e he).1) (fun e he => (hel e he).2)
      (by nlinarith) (by
        rw [List.length_map, List.length_range]
        have := S.cnt_lt hsP hWd (n := R.s) (k := 2 + 1) (S.s_le_tq hsP hWd) (by norm_num)
        exact lt_of_le_of_lt (Nat.le_add_right _ _) this)
    rw [List.length_map, List.length_range] at hS
    refine allIn_of_MO (MO.sub' (S.var_MO hsP hWd (S.cb_sb hsP hr.le (by qomega) (by qomega))) hS ?_)
    have := S.cnt_lt hsP hWd (n := R.s) (k := 2 + 1) (S.s_le_tq hsP hWd) (by norm_num)
    have hle : 2 ^ R.tq ≤ 2 ^ (R.tq * (2 + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    calc 2 ^ R.tq + R.s * 2 ^ (R.tq * (2 + 1)) ≤ R.s * 2 ^ (R.tq * (2 + 1)) + 2 ^ (R.tq * (2 + 1)) := by
          rw [Nat.add_comm]; exact Nat.add_le_add_left hle _
      _ < _ := this
  · exact S.crude_ok hsP hWd (S.cb_modM ⟨S.cb_sb hsP hr.le le_rfl (by omega),
      S.cb_rnd hsP hr (by omega) (by qomega)⟩) (by rw [size_modM]; simp [size])
  · exact S.crude_ok hsP hWd (S.cb_modM (S.cb_rnd hsP hr (by omega) (by qomega)))
      (by rw [size_modM]; simp [size])
  · exact S.crude_ok hsP hWd ⟨S.cb_rnd hsP hr (by omega) (by qomega),
      CBd_geZ ⟨ho, S.cSmall (by omega)⟩⟩ (by simp only [size, size_geZ]; omega)

/-- The final words are in range. -/
theorem fin_allIn {u : ℕ} (hu : u < R.s + 1) : (R.finE o u).AllIn R.W G := by
  have hV : 1 ≤ R.tq := by have := S.tq_ge; omega
  have ho := S.cb_blk hsP (x := o) le_rfl (by qomega)
  have hL := S.L_le_tq hsP hWd
  have hp1 : 2 ^ R.tq < 2 ^ (R.W - 1) := by simpa using S.pw_lt hsP hWd (k := 1) (by norm_num)
  have hp2 := S.pw_lt hsP hWd (k := 2) (by norm_num)
  have hp6 := S.pw_lt hsP hWd (k := 6) (by norm_num)
  have e2 : 2 ^ (R.tq * 2) = 2 ^ R.tq * 2 ^ R.tq := by rw [← pow_add]; ring_nf
  have e6 : 2 ^ (R.tq * 6) = 2 ^ R.tq * 2 ^ R.tq * (2 ^ R.tq * 2 ^ R.tq * (2 ^ R.tq * 2 ^ R.tq)) := by
    ring
  rw [e2] at hp2
  rw [e6] at hp6
  have h4 : 4 ≤ 2 ^ R.tq := by
    have hA : 1 ≤ R.A := by
      rcases Nat.eq_zero_or_pos R.A with h | h
      · have := S.L_bd; rw [h, pow_zero] at this; omega
      · exact h
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ R.tq := Nat.pow_le_pow_right (by norm_num) (by have := S.tq_ge; omega)
  have hLX := Nat.mul_le_mul_right (2 ^ R.tq) hL
  unfold finE
  split_ifs with f1
  · have hel : ∀ e ∈ (List.range R.L).map (fun r => var (R.rb o r + R.oCd + u * R.nC + R.L + 3)),
        e.CBd (fun v => (G v).natAbs) R.tq ∧ e.size ≤ 0 := by
      intro e he
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
      have hr' := List.mem_range.1 hr
      have hc := S.cb_cand hsP hr' f1 (c := R.L + 3) (by qomega)
      rw [show R.rb o r + R.oCd + u * R.nC + (R.L + 3) = R.rb o r + R.oCd + u * R.nC + R.L + 3
        by omega] at hc
      exact ⟨hc, by simp [size]⟩
    have hb : R.L * 2 ^ R.tq + 1 < 2 ^ (R.W - 1) ∧ 1 + (R.L * 2 ^ R.tq + 1) < 2 ^ (R.W - 1) := by
      constructor <;> nlinarith
    have hS := MO_sumE (W := R.W) (c := 0) hV (fun e he => (hel e he).1) (fun e he => (hel e he).2)
      (by omega) (by
        rw [List.length_map, List.length_range, show R.tq * (0 + 1) = R.tq by ring]
        exact lt_of_le_of_lt (Nat.le_succ _) hb.1)
    rw [List.length_map, List.length_range, show R.tq * (0 + 1) = R.tq by ring] at hS
    have hc1 : MO (fun v => (G v).natAbs) R.W (cst 1) 1 := MO.cst' (by simp) (by omega)
    exact allIn_of_MO (MO_geZ (MO.sub' hS hc1 hb.1) hb.2)
  · have hel : ∀ e ∈ (List.range (R.L + 1)).map (fun c => var (R.sb o R.L + c)),
        e.CBd (fun v => (G v).natAbs) R.tq ∧ e.size ≤ 0 := by
      intro e he
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      have hc' := List.mem_range.1 hc
      exact ⟨S.cb_sb hsP le_rfl (by omega) (by omega), by simp [size]⟩
    have hS := MO_sumE (W := R.W) (c := 0) hV (fun e he => (hel e he).1) (fun e he => (hel e he).2)
      (by omega) (by
        rw [List.length_map, List.length_range, show R.tq * (0 + 1) = R.tq by ring]; nlinarith)
    rw [List.length_map, List.length_range, show R.tq * (0 + 1) = R.tq by ring] at hS
    have hX : 2 ^ R.tq + 2 ^ R.tq < 2 ^ (R.W - 1) := by nlinarith
    have hA : MO (fun v => (G v).natAbs) R.W (geZ R.W (sub (cst (R.L : ℤ)) (var o)))
        (1 + (2 ^ R.tq + 2 ^ R.tq)) :=
      MO_geZ (MO.sub' (MO.cst' (S.cSmall (k := R.L) (by omega)) hp1) (S.var_MO hsP hWd ho) hX)
        (by nlinarith)
    have hB : MO (fun v => (G v).natAbs) R.W (geZ R.W (sub (cst 0)
        (sumE ((List.range (R.L + 1)).map fun c => var (R.sb o R.L + c)))))
        (1 + (0 + (R.L + 1) * 2 ^ R.tq)) :=
      MO_geZ (MO.sub' (MO.cst' (by simp) (by positivity)) hS (by nlinarith)) (by nlinarith)
    refine allIn_of_MO (MO.mul' hA hB ?_)
    have h3 : 1 + (2 ^ R.tq + 2 ^ R.tq) ≤ 2 ^ R.tq * 2 ^ R.tq := by nlinarith
    have h5 : 1 + (0 + (R.L + 1) * 2 ^ R.tq) ≤
        2 ^ R.tq * 2 ^ R.tq * (2 ^ R.tq * 2 ^ R.tq) := by nlinarith
    exact lt_of_le_of_lt (Nat.mul_le_mul h3 h5) hp6

/-- **The words of the decoder block are in range.** -/
theorem Dec_allIn : ∀ ex ∈ R.Dec pz o, ex.AllIn R.W G := by
  intro ex he
  obtain ⟨u, rfl⟩ := List.mem_ofFn.1 he
  have hu := u.2
  unfold qE
  split_ifs with h1 h2
  · exact S.seg_allIn hsP hWd h1
  · have hn : 0 < R.nR := by rw [nR_eq]; omega
    have hr : ((u : ℕ) - R.nS0) / R.nR < R.L := by
      rw [Nat.div_lt_iff_lt_mul hn]; qomega
    exact S.rnd_allIn hsP hWd hr (Nat.mod_lt _ hn)
  · exact S.fin_allIn hsP hWd (by qomega)

end Ranges

end QIn

end QPar

end FqC

end LinearQuerySynthesis
