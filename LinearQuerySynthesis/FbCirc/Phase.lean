/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Values

/-!
# The values of the program of two stages, II: the phases

For every selected row `j`, the block `Phi` computes the exponent
`c_j = (z₀ + ∑_l ((j+1)^{l+1} mod P) z_l) mod 2^K` from the grid point on the address words, its
bits, and the rounded powering of the root from the top bit.

* `phE_sum`, `phE_exp`, `phE_bit`, `phE_one`, `phE_step`: the words of the block.
* **`phase_val`**: the phase word of row `j` holds the numerators of the evaluator's phase
  `qpow b_ph (rootQ b_ph K) c_j` at scale `2^{b_ph}`, with `c_j` the pairing of the frequency vector
  of row `j` with the grid point (`phaseQ`).
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC

namespace FPar

variable (F : FPar) {G : ℕ → ℤ}

theorem Phs_pos : 0 < F.Phs := by unfold Phs; omega

/-- The word `ℓ` of the block of row `j`. -/
theorem phi_at (hf : F.Fixes G) {j ℓ : ℕ} (hj : j < F.s) (hℓ : ℓ < F.Phs) :
    G (F.sI j + ℓ) = (F.phE j ℓ).eval G := by
  have hP := F.Phs_pos
  have hu : j * F.Phs + ℓ < F.s * F.Phs := idx_lt hj hℓ
  have := hf.phi.ofFn ⟨j * F.Phs + ℓ, hu⟩
  simp only at this
  have e1 : (j * F.Phs + ℓ) / F.Phs = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hℓ, zero_add]
  have e2 : (j * F.Phs + ℓ) % F.Phs = ℓ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hℓ]
  rw [e1, e2] at this
  rw [sI, Nat.add_assoc, this]

theorem phE_sum (hf : F.Fixes G) {j : ℕ} (hj : j < F.s) :
    G (F.sI j) = G F.zI0 + ∑ l ∈ Finset.range F.L, (F.coef j l : ℤ) * G (F.zIl l) := by
  have := F.phi_at hf hj (ℓ := 0) F.Phs_pos
  rw [Nat.add_zero] at this
  rw [this, phE, ite_eq_left rfl, eval_sumE, List.map_cons, List.sum_cons, List.map_map,
    SelC.listSum_range]
  rfl

theorem phE_exp (hf : F.Fixes G) {j : ℕ} (hj : j < F.s) :
    G (F.cI j) = G (F.sI j) % 2 ^ F.K := by
  have := F.phi_at hf hj (ℓ := 1) (by unfold Phs; omega)
  rw [cI, this, phE, ite_eq_right (by norm_num), ite_eq_left rfl]
  simp only [eval]
  rw [Int.emod_def]

theorem phE_bit (hf : F.Fixes G) {j i : ℕ} (hj : j < F.s) (hi : i < F.K) :
    G (F.bitI j i) = G (F.cI j) / 2 ^ i - 2 * (G (F.cI j) / 2 ^ (i + 1)) := by
  have := F.phi_at hf hj (ℓ := 2 + i) (by unfold Phs; omega)
  rw [bitI, Nat.add_assoc, this, phE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [eval]
  rw [show 2 + i - 2 = i by omega]

theorem phE_one (hf : F.Fixes G) {j : ℕ} (hj : j < F.s) :
    G (F.vpI j 0 0) = F.one ∧ G (F.vpI j 0 1) = 0 := by
  have h0 := F.phi_at hf hj (ℓ := 2 + F.K) (by unfold Phs; omega)
  have h1 := F.phi_at hf hj (ℓ := 3 + F.K) (by unfold Phs; omega)
  refine ⟨?_, ?_⟩
  · rw [vpI, show F.sI j + 2 + F.K + 6 * 0 + 0 = F.sI j + (2 + F.K) by omega, h0, phE,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    rfl
  · rw [vpI, show F.sI j + 2 + F.K + 6 * 0 + 1 = F.sI j + (3 + F.K) by omega, h1, phE,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    rfl

/-- The six words of step `m + 1`. -/
theorem phE_step (hf : F.Fixes G) {j m : ℕ} (hj : j < F.s) (hm : m < F.K) :
    G (F.stI j m 0) = F.one + G (F.bitI j (F.K - 1 - m)) * (F.wre - F.one) ∧
    G (F.stI j m 1) = G (F.bitI j (F.K - 1 - m)) * F.wim ∧
    G (F.stI j m 2) = G (F.vpI j m 0) * G (F.vpI j m 0) - G (F.vpI j m 1) * G (F.vpI j m 1) ∧
    G (F.stI j m 3) = 2 * (G (F.vpI j m 0) * G (F.vpI j m 1)) ∧
    G (F.vpI j (m + 1) 0) = (G (F.stI j m 2) * G (F.stI j m 0) -
      G (F.stI j m 3) * G (F.stI j m 1)) / 2 ^ (2 * F.bph) ∧
    G (F.vpI j (m + 1) 1) = (G (F.stI j m 2) * G (F.stI j m 1) +
      G (F.stI j m 3) * G (F.stI j m 0)) / 2 ^ (2 * F.bph) := by
  have hf' : ∀ f < 6, G (F.stI j m f) = (F.phE j (4 + F.K + 6 * m + f)).eval G := by
    intro f hf6
    have := F.phi_at hf hj (ℓ := 4 + F.K + 6 * m + f) (by unfold Phs; omega)
    rw [stI, show F.sI j + 4 + F.K + 6 * m + f = F.sI j + (4 + F.K + 6 * m + f) by omega, this]
  have hdec : ∀ f < 6, (4 + F.K + 6 * m + f - (4 + F.K)) / 6 = m ∧
      (4 + F.K + 6 * m + f - (4 + F.K)) % 6 = f := fun f hf6 => by omega
  have hcase : ∀ f < 6, F.phE j (4 + F.K + 6 * m + f) =
      (let bit := var (F.bitI j (F.K - 1 - m))
      if f = 0 then add (cst F.one) (mul bit (cst (F.wre - F.one)))
      else if f = 1 then mul bit (cst F.wim)
      else if f = 2 then sub (mul (var (F.vpI j m 0)) (var (F.vpI j m 0)))
        (mul (var (F.vpI j m 1)) (var (F.vpI j m 1)))
      else if f = 3 then mul (cst 2) (mul (var (F.vpI j m 0)) (var (F.vpI j m 1)))
      else if f = 4 then sar (sub (mul (var (F.stI j m 2)) (var (F.stI j m 0)))
        (mul (var (F.stI j m 3)) (var (F.stI j m 1)))) (2 * F.bph)
      else sar (add (mul (var (F.stI j m 2)) (var (F.stI j m 1)))
        (mul (var (F.stI j m 3)) (var (F.stI j m 0)))) (2 * F.bph)) := by
    intro f hf6
    obtain ⟨d1, d2⟩ := hdec f hf6
    rw [phE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp only [d1, d2]
  have e0 := hf' 0 (by norm_num); rw [hcase 0 (by norm_num)] at e0
  have e1 := hf' 1 (by norm_num); rw [hcase 1 (by norm_num)] at e1
  have e2 := hf' 2 (by norm_num); rw [hcase 2 (by norm_num)] at e2
  have e3 := hf' 3 (by norm_num); rw [hcase 3 (by norm_num)] at e3
  have e4 := hf' 4 (by norm_num); rw [hcase 4 (by norm_num)] at e4
  have e5 := hf' 5 (by norm_num); rw [hcase 5 (by norm_num)] at e5
  simp only [ite_true, ite_false, eval, show (1 : ℕ) ≠ 0 by norm_num,
    show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 0 by norm_num,
    show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 0 by norm_num,
    show (4 : ℕ) ≠ 1 by norm_num, show (4 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 3 by norm_num,
    show (5 : ℕ) ≠ 0 by norm_num, show (5 : ℕ) ≠ 1 by norm_num, show (5 : ℕ) ≠ 2 by norm_num,
    show (5 : ℕ) ≠ 3 by norm_num, show (5 : ℕ) ≠ 4 by norm_num] at e0 e1 e2 e3 e4 e5
  refine ⟨e0, e1, e2, e3, ?_, ?_⟩
  · have := e4
    rw [show F.vpI j (m + 1) 0 = F.stI j m 4 by unfold vpI stI; ring]
    exact this
  · rw [show F.vpI j (m + 1) 1 = F.stI j m 5 by unfold vpI stI; ring]
    exact e5

/-- The grid point on the address words. -/
def InZ (G : ℕ → ℤ) (z : Grid (2 ^ F.K) F.L) : Prop :=
  G F.zI0 = ((z.1.val : ℕ) : ℤ) ∧ ∀ l : Fin F.L, G (F.zIl l) = (((z.2 l).val : ℕ) : ℤ)

theorem wre_eq : ((F.wre : ℤ) : ℚ) = (rootQ F.bph F.K).re * 2 ^ F.bph :=
  numQ_eq (rootQ_den F.bph F.K).1

theorem wim_eq : ((F.wim : ℤ) : ℚ) = (rootQ F.bph F.K).im * 2 ^ F.bph :=
  numQ_eq (rootQ_den F.bph F.K).2

/-- The exponent of row `j` is the pairing of its frequency vector with the grid point. -/
theorem exp_val (hf : F.Fixes G) (z : Grid (2 ^ F.K) F.L) (hz : F.InZ G z) {j : ℕ} (hj : j < F.s) :
    G (F.cI j) = (((pairing (freqVec (M := 2 ^ F.K) (L := F.L) F.Pm (⟨j, hj⟩ : Fin F.s)) z).val : ℕ) : ℤ) := by
  rw [F.phE_exp hf hj, F.phE_sum hf hj, pairing_freqVec_val, hz.1]
  have e : ∑ l ∈ Finset.range F.L, (F.coef j l : ℤ) * G (F.zIl l) =
      ((∑ l : Fin F.L, ((j : ℕ) + 1) ^ ((l : ℕ) + 1) % F.Pm * (z.2 l).val : ℕ) : ℤ) := by
    rw [Finset.sum_range (fun l => (F.coef j l : ℤ) * G (F.zIl l))]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hz.2 l]
    unfold coef
    push_cast
    ring
  rw [e]
  push_cast
  rfl

theorem bit_val (hf : F.Fixes G) {j i : ℕ} (hj : j < F.s) (hi : i < F.K) {c : ℕ}
    (hc : G (F.cI j) = (c : ℤ)) : G (F.bitI j i) = ((c / 2 ^ i % 2 : ℕ) : ℤ) := by
  rw [F.phE_bit hf hj hi, hc]
  have e1 : ((c : ℤ) / 2 ^ i) = ((c / 2 ^ i : ℕ) : ℤ) := by push_cast; rfl
  have e2 : ((c : ℤ) / 2 ^ (i + 1)) = ((c / 2 ^ i / 2 : ℕ) : ℤ) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]; push_cast; rfl
  rw [e1, e2]
  have := Nat.div_add_mod (c / 2 ^ i) 2
  omega

/-- **The rounded powering from the top bit**: after `m` steps the value words of row `j` hold
`qpowTop b_ph w (c_j / 2^{K-m}) m` at scale `2^{b_ph}`. -/
theorem chain_val (hf : F.Fixes G) {j : ℕ} (hj : j < F.s) {c : ℕ} (hc : G (F.cI j) = (c : ℤ)) :
    ∀ m ≤ F.K,
      ((G (F.vpI j m 0) : ℤ) : ℚ) =
        (qpowTop F.bph (rootQ F.bph F.K) (c / 2 ^ (F.K - m)) m).re * 2 ^ F.bph ∧
      ((G (F.vpI j m 1) : ℤ) : ℚ) =
        (qpowTop F.bph (rootQ F.bph F.K) (c / 2 ^ (F.K - m)) m).im * 2 ^ F.bph := by
  intro m hm
  induction m with
  | zero =>
    obtain ⟨h0, h1⟩ := F.phE_one hf hj
    rw [h0, h1]
    simp [qpowTop, one]
  | succ m ih =>
    obtain ⟨a0, a1⟩ := ih (by omega)
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := F.phE_step hf hj (m := m) (by omega)
    set c' := c / 2 ^ (F.K - (m + 1)) with hc'
    have hc2 : c' / 2 = c / 2 ^ (F.K - m) := by
      rw [hc', Nat.div_div_eq_div_mul, ← pow_succ]
      congr 2; omega
    have hbit : G (F.bitI j (F.K - 1 - m)) = ((c' % 2 : ℕ) : ℤ) := by
      rw [F.bit_val hf hj (by omega) hc, hc']
      have e : F.K - 1 - m = F.K - (m + 1) := by omega
      rw [e]
    set v := qpowTop F.bph (rootQ F.bph F.K) (c' / 2) m with hv
    rw [hc2] at hv
    rw [← hv] at a0 a1
    set M : QC := if c' % 2 = 1 then rootQ F.bph F.K else 1 with hM
    have hMre : ((G (F.stI j m 0) : ℤ) : ℚ) = M.re * 2 ^ F.bph := by
      rw [e0, hbit]
      rcases Nat.mod_two_eq_zero_or_one c' with h | h
      · rw [hM, ite_eq_right (by omega), h]; simp [one]
      · rw [hM, ite_eq_left h, h]; push_cast; rw [← F.wre_eq]; ring
    have hMim : ((G (F.stI j m 1) : ℤ) : ℚ) = M.im * 2 ^ F.bph := by
      rw [e1, hbit]
      rcases Nat.mod_two_eq_zero_or_one c' with h | h
      · rw [hM, ite_eq_right (by omega), h]; simp
      · rw [hM, ite_eq_left h, h]; push_cast; rw [← F.wim_eq]; ring
    have hsq0 : ((G (F.stI j m 2) : ℤ) : ℚ) = (v * v).re * (2 ^ F.bph * 2 ^ F.bph) := by
      rw [e2]; push_cast; rw [a0, a1, QC.mul_re]; ring
    have hsq1 : ((G (F.stI j m 3) : ℤ) : ℚ) = (v * v).im * (2 ^ F.bph * 2 ^ F.bph) := by
      rw [e3]; push_cast; rw [a0, a1, QC.mul_im]; ring
    have hstep : qpowTop F.bph (rootQ F.bph F.K) (c / 2 ^ (F.K - (m + 1))) (m + 1) =
        rndC F.bph (v * v * M) := by
      rw [qpowTop, ← hc', hv, hc2]
    have h2b : (0 : ℕ) < 2 ^ (2 * F.bph) := by positivity
    have hcast : ((2 ^ (2 * F.bph) : ℕ) : ℤ) = 2 ^ (2 * F.bph) := by push_cast; rfl
    rw [hstep]
    refine ⟨?_, ?_⟩
    · rw [e4, ← hcast]
      refine SelC.div_rnd h2b ?_
      push_cast
      rw [hsq0, hsq1, hMre, hMim]
      simp only [QC.mul_re, QC.mul_im]
      ring
    · rw [e5, ← hcast]
      refine SelC.div_rnd h2b ?_
      push_cast
      rw [hsq0, hsq1, hMre, hMim]
      simp only [QC.mul_re, QC.mul_im]
      ring

/-- **The phases**: the phase words of row `j` hold the numerators of the evaluator's phase
`qpow b_ph (rootQ b_ph K) c_j` (`phaseQ`) at scale `2^{b_ph}`, `c_j` the pairing of the frequency
vector of row `j` with the grid point on the address words. -/
theorem phase_val (hf : F.Fixes G) (z : Grid (2 ^ F.K) F.L) (hz : F.InZ G z) {j : ℕ}
    (hj : j < F.s) :
    ((G (F.zeI j 0) : ℤ) : ℚ) = ((phaseQ (s := F.s) F.bph F.K F.Pm z).get ⟨j, hj⟩ ⟨j, hj⟩).re *
        2 ^ F.bph ∧
      ((G (F.zeI j 1) : ℤ) : ℚ) = ((phaseQ (s := F.s) F.bph F.K F.Pm z).get ⟨j, hj⟩ ⟨j, hj⟩).im *
        2 ^ F.bph := by
  set c := (pairing (freqVec (M := 2 ^ F.K) (L := F.L) F.Pm (⟨j, hj⟩ : Fin F.s)) z).val with hcdef
  have hc := F.exp_val hf z hz hj
  have hcK : c < 2 ^ F.K := by
    have := ZMod.val_lt (pairing (freqVec (M := 2 ^ F.K) (L := F.L) F.Pm (⟨j, hj⟩ : Fin F.s)) z)
    exact this
  obtain ⟨h0, h1⟩ := F.chain_val hf hj hc F.K le_rfl
  rw [Nat.sub_self, pow_zero, Nat.div_one, ← qpow_eq_top _ _ _ _ hcK] at h0 h1
  simp only [phaseQ, QArr.get_ofMat, Matrix.diagonal_apply_eq]
  exact ⟨h0, h1⟩

end FPar

end FbC

end LinearQuerySynthesis
