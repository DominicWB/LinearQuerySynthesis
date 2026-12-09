import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.PhaseH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.StmtH

set_option autoImplicit false

/-! `cstVH_holds: D12.CstVH cstProgH 200000`. -/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC Refined

theorem th_ex (M : ℕ) : ∃ t, M ≤ 2 ^ t := ⟨M, Nat.lt_two_pow_self.le⟩

/-- The least `t` with `M ≤ 2^t`. -/
def TH (M : ℕ) : ℕ := Nat.find (th_ex M)

theorem TH_spec (M : ℕ) : M ≤ 2 ^ TH M := Nat.find_spec (th_ex M)

theorem TH_min {M t : ℕ} (h : t < TH M) : 2 ^ t < M := by
  have := Nat.find_min (th_ex M) h; omega

theorem TH_le_size (M : ℕ) : TH M ≤ M.size := by
  rcases Nat.eq_zero_or_pos (TH M) with h | h
  · omega
  · have := TH_min (M := M) (t := TH M - 1) (by omega)
    have := Nat.lt_size.2 this.le
    omega

theorem pow_TH_le (M : ℕ) : 2 ^ TH M ≤ 2 * M + 1 := by
  rcases Nat.eq_zero_or_pos (TH M) with h | h
  · rw [h]; omega
  · have h1 := TH_min (M := M) (t := TH M - 1) (by omega)
    have e : 2 ^ TH M = 2 * 2 ^ (TH M - 1) := by rw [← pow_succ']; congr 1; omega
    omega

/-- Footprint goals of the hinted program's first four phases. -/
macro "w12a_ktacH" : tactic => `(tactic| (
  simp only [kR, kA, kO, setupH, ladderH, ladBodyH, ladActH, ladSq, midH, Prog.seqs, mvR, mvI, opR, opI, opIR,
    rdA, wrA, ne_eq, and_true, true_and, and_self, not_false_eq_true]
  repeat' apply And.intro
  all_goals omega))

theorem sq_bound2 {x y z : ℕ} (h : z ≤ 2 * x + 2 * y + 1) : z ^ 2 ≤ 9 * ((x + 1) ^ 2 + (y + 1) ^ 2) := by
  have h1 : z ^ 2 ≤ (2 * x + 2 * y + 1) ^ 2 := Nat.pow_le_pow_left h 2
  have h2 := two_mul_le_add_sq x y
  nlinarith

theorem sqsum2 {a b Q : ℕ} (ha : a ^ 2 ≤ Q) (hb : b ^ 2 ≤ Q) : (a + b) ^ 2 ≤ 4 * Q := by
  have := two_mul_le_add_sq a b; nlinarith

theorem sqsum3 {a b c Q : ℕ} (ha : a ^ 2 ≤ Q) (hb : b ^ 2 ≤ 4 * Q) (hc : c ^ 2 ≤ Q) :
    (a + b + c) ^ 2 ≤ 18 * Q := by
  have := two_mul_le_add_sq a b; have := two_mul_le_add_sq a c; have := two_mul_le_add_sq b c; nlinarith

theorem sqsum2' {a b Q : ℕ} (ha : a ^ 2 ≤ Q) (hb : b ^ 2 ≤ 9 * Q) : (a + b) ^ 2 ≤ 20 * Q := by
  have := two_mul_le_add_sq a b; nlinarith

/-- The arithmetic of the hinted total charge. -/
theorem totalH_le (W T T1 v Us URR cBZ Q1 Q2 c0 c1 c2 c3 c4 c5 c6 P2 F F1 X0 X2 X4 : ℕ)
    (hT : T ≤ W) (hT1 : T1 ≤ W) (hP2 : P2 ≤ 2 * W + 1) (hF : F ≤ 9 * (Q1 + Q2)) (hF1 : F1 ≤ 4 * (Q1 + Q2))
    (hX0 : X0 ≤ 4 * (Q1 + Q2)) (hX2 : X2 ≤ 18 * (Q1 + Q2)) (hX4 : X4 ≤ 20 * (Q1 + Q2))
    (hUs : Us ≤ 676 * cBZ) (hURR : URR ≤ Us)
    (h0 : c0 ≤ 12 * (2 * Us + 32 * X0))
    (h1 : c1 ≤ URR + (W + 1) * (URR + 7 * URR) + (14 * (T1 + 1) * Us + 1792 * F1))
    (h2 : c2 ≤ 7 * (2 * Us + 32 * X2))
    (h3 : c3 ≤ URR + (W + 1) * (URR + 7 * URR) + (14 * (T + 1) * Us + 1792 * F))
    (h4 : c4 ≤ 5 * (2 * Us + 32 * X4))
    (h5 : c5 ≤ Us + ((7 * T + 17 * P2) * Us + 1152 * F))
    (h6 : c6 ≤ 5 * URR + W * (URR + 11 * (URR + v))) :
    c0 + (c1 + (c2 + (c3 + (c4 + (c5 + (c6 + 0)))))) ≤ 200000 * ((W + 1) * (v + cBZ) + Q1 + Q2) := by
  have a1 : (W + 1) * (URR + 7 * URR) ≤ 8 * ((W + 1) * Us) := by nlinarith
  have a2 : (T1 + 1) * Us ≤ (W + 1) * Us := Nat.mul_le_mul_right _ (by omega)
  have a3 : (T + 1) * Us ≤ (W + 1) * Us := Nat.mul_le_mul_right _ (by omega)
  have a4 : (7 * T + 17 * P2) * Us ≤ 41 * ((W + 1) * Us) := by
    have : 7 * T + 17 * P2 ≤ 41 * (W + 1) := by omega
    calc (7 * T + 17 * P2) * Us ≤ 41 * (W + 1) * Us := Nat.mul_le_mul_right _ this
      _ = 41 * ((W + 1) * Us) := by ring
  have a5 : W * (URR + 11 * (URR + v)) ≤ 12 * ((W + 1) * Us) + 11 * ((W + 1) * v) := by nlinarith
  have a6 : Us ≤ (W + 1) * Us := Nat.le_mul_of_pos_left _ (by omega)
  have a7 : (W + 1) * Us ≤ 676 * ((W + 1) * cBZ) := by
    calc (W + 1) * Us ≤ (W + 1) * (676 * cBZ) := Nat.mul_le_mul_left _ hUs
      _ = 676 * ((W + 1) * cBZ) := by ring
  have e1 : 14 * (T1 + 1) * Us = 14 * ((T1 + 1) * Us) := by ring
  have e2 : 14 * (T + 1) * Us = 14 * ((T + 1) * Us) := by ring
  have goal : 200000 * ((W + 1) * (v + cBZ) + Q1 + Q2) =
      200000 * ((W + 1) * v) + 200000 * ((W + 1) * cBZ) + 200000 * (Q1 + Q2) := by ring
  rw [goal]
  omega

end CstW12a

namespace CstW12a

open Exec Gen SLC Refined

/-- **`cstVH_holds`**: proves the width-hinted constant-compilation bound `D12.CstVH cstProgH 200000`. -/
theorem cstVH_holds : D12.CstVH cstProgH 200000 := by
  intro b a ha2 Zs v W z0 z1 k m Zl Zh c R hbZ hmW hkW hcZh
  unfold Twin Sim
  intro e kr B tab s hs
  obtain ⟨hE, h4, h5, hk, hW, hm, hc⟩ := hs
  obtain ⟨hE0, hE1, hE2, hE3, hEt, hEv, hEk, hEB⟩ := hE
  have h32 : 2 ^ (Zs + 5) = 32 * 2 ^ Zs := by rw [pow_add]; ring
  have e1 : (m + 2) * (W + 1) = m * W + m + 2 * W + 2 := by ring
  have hb : b + 30 < 2 ^ (Zs + 5) := by omega
  have ha : a + 2 < 2 ^ (Zs + 5) := by omega
  have hWR : W + 1 < 2 ^ (Zs + 5) := by omega
  have hmWR : m * W + W < 2 ^ (Zs + 5) := by omega
  have hkWR : k + W < 2 ^ (Zs + 5) := by omega
  have hmR : m < 2 ^ (Zs + 5) := by omega
  have hvR : v < 2 ^ (Zs + 5) := by omega
  have hWs : W.size ≤ Zs + 5 := nsz (by omega)
  have hsW := size_le_self W
  -- phase (0)
  obtain ⟨p9, p10, p19, p11, p12, p13, p14, p16, pL, pc0⟩ := setupH_spec (a := a) hb ha hc hW h4 hWR
  set s1 := ((setupH b a).run s).val with hs1
  -- phase (1): the ladder to `min (W, Zl)`
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = min W Zl := ⟨_, rfl⟩
  rw [← hM1] at p19
  have hM1W : M1 ≤ W := by rw [hM1]; exact min_le_left _ _
  have hM1Zl : M1 ≤ Zl := by rw [hM1]; exact min_le_right _ _
  have hM1c : M1 = W ∨ M1 = Zl := by rw [hM1]; exact min_choice W Zl
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = TH M1 := ⟨_, rfl⟩
  have hT1s : T1 ≤ M1.size := hT1 ▸ TH_le_size M1
  have hM1s : M1.size ≤ W.size := Nat.size_le_size hM1W
  have hTsp : M1 ≤ 2 ^ T1 := hT1 ▸ TH_spec M1
  have F1 : LH b a (Zs + 5) 0 T1 M1 :=
    ⟨hb, ha, by omega, by omega, Nat.zero_le _, fun t _ ht => TH_min (hT1 ▸ ht), hTsp⟩
  have hLI0 : LIH b a 0 T1 M1 0 s1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, p19⟩
    · rw [p13]; simp
    · rw [p11]; simp
    · rw [p12]; simp
    · rw [p14]; simp
    · intro t ht
      have : t = 0 := by omega
      subst this; rw [pL]; norm_num
  obtain ⟨hLI1, pc1⟩ := ladderH_spec F1 hWR hLI0 p16
  set s2 := ((ladderH b a).run s1).val with hs2
  obtain ⟨l13, l11, l12, l14, lL, l19⟩ := hLI1
  have hmT : min (0 + (W + 1)) T1 = T1 := by omega
  rw [hmT] at l13 l11 l12 lL
  have q10 : s2.reg (b + 10) = (c.natAbs : ℤ) := by
    rw [hs2, run_kR (b + 10) (ladderH b a) (by w12a_ktacH)]; exact p10
  have q1 : s2.reg (b + 1) = (W : ℤ) := by
    rw [hs2, run_kR (b + 1) (ladderH b a) (by w12a_ktacH), hs1, run_kR (b + 1) (setupH b a) (by w12a_ktacH)]
    exact hW
  have q5 : s2.reg 5 = (Zh : ℤ) := by
    rw [hs2, run_kR 5 (ladderH b a) (by w12a_ktacH), hs1, run_kR 5 (setupH b a) (by w12a_ktacH)]; exact h5
  have q16 : s2.reg (b + 16) = ((W + 1 : ℕ) : ℤ) := by
    rw [hs2, run_kR (b + 16) (ladderH b a) (by w12a_ktacH)]; exact p16
  set s3 := ((midH b a).run s2).val with hs3
  set s4 := ((ladderH b a).run s3).val with hs4
  have hT1R : T1 ≤ Zs + 5 := by omega
  have h2T1 : 2 ^ T1 ≤ 2 * M1 + 1 := hT1 ▸ pow_TH_le M1
  -- the narrow/wide bracket
  obtain ⟨Q1, hQ1⟩ : ∃ Q1, Q1 = (Zl + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q2, Q2 = (if c.natAbs < 2 ^ Zl then 0 else (Zh + 1) ^ 2) := ⟨_, rfl⟩
  have hBZh : c.natAbs.size ≤ Zh := Nat.size_le.2 hcZh
  have hBQ : (c.natAbs.size + 1) ^ 2 ≤ Q1 + Q2 := by
    by_cases hn : c.natAbs < 2 ^ Zl
    · have : c.natAbs.size ≤ Zl := Nat.size_le.2 hn
      have : (c.natAbs.size + 1) ^ 2 ≤ (Zl + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [hQ1]; omega
    · have : (c.natAbs.size + 1) ^ 2 ≤ (Zh + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [hQ2, ite_eq_right_of_eq_false _ _ (eq_false hn)]; omega
  have hT1Q : 4 ^ T1 ≤ 4 * (Q1 + Q2) := by
    rw [four_pow]
    have : 2 ^ T1 ≤ 2 * Zl + 1 := by omega
    have := Nat.pow_le_pow_left this 2
    have := sq_bound Zl
    rw [hQ1]; omega
  -- phases (1½) and the second ladder: the level `T` reached, with its facts and the charge so far
  obtain ⟨T, hTW, hTR, h2T, hspec, hTQ, r13, r11, r12, rL, rA, X, hXQ, pc2, pc3⟩ :
      ∃ T, T ≤ W ∧ T ≤ Zs + 5 ∧ 2 ^ T ≤ 2 * W + 1 ∧ (c.natAbs < 2 ^ 2 ^ T ∨ W ≤ 2 ^ T) ∧
        4 ^ T ≤ 9 * (Q1 + Q2) ∧ s4.reg (b + 13) = (T : ℤ) ∧ s4.reg (b + 11) = (2 : ℤ) ^ 2 ^ T ∧
        s4.reg (b + 12) = (2 : ℤ) ^ T ∧ (∀ t ≤ T, s4.arr a t = (2 : ℤ) ^ 2 ^ t) ∧
        (∀ A', A' ≠ a → s4.arr A' = s2.arr A') ∧
        ∃ X, X ^ 2 ≤ Q1 + Q2 ∧
          ((midH b a).run s2).cost ≤ 7 * U (Zs + 5) (Zs + 5 + (c.natAbs.size + 2 ^ T1 + X) + 2) ∧
          ((ladderH b a).run s3).cost ≤ U (Zs + 5) (Zs + 5) + (W + 1) * (U (Zs + 5) (Zs + 5) +
            7 * U (Zs + 5) (Zs + 5)) + (14 * (T + 1) * U (Zs + 5) (Zs + 5 + 2) + 1792 * 4 ^ T) := by
    by_cases hd : (c.natAbs : ℤ) < (2 : ℤ) ^ 2 ^ T1 ∨ (W : ℤ) ≤ (2 : ℤ) ^ T1
    · obtain ⟨m14, mkeep, marr, mc⟩ := midH_done (a := a) hb hWR hT1R q10 q1 l11 l12 hd
      simp only [← hs3] at m14 mkeep marr
      have m16 : s3.reg (b + 16) = ((W + 1 : ℕ) : ℤ) := by
        rw [mkeep (b + 16) (by omega) (by omega) (by omega)]; exact q16
      obtain ⟨i1, i2⟩ := ladderH_idle (a := a) hb hWR m14 m16
      have hs43 : s4 = s3 := by rw [hs4]; exact i1
      refine ⟨T1, by omega, hT1R, by omega, ?_, by omega, ?_, ?_, ?_, ?_, ?_, 0, by simp, by simpa using mc,
        by omega⟩
      · rcases hd with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h
      · rw [hs43, mkeep (b + 13) (by omega) (by omega) (by omega)]; exact l13
      · rw [hs43, mkeep (b + 11) (by omega) (by omega) (by omega)]; exact l11
      · rw [hs43, mkeep (b + 12) (by omega) (by omega) (by omega)]; exact l12
      · intro t ht; rw [hs43, marr]; exact lL t ht
      · intro A' _; rw [hs43, marr]
    · rw [not_or] at hd
      obtain ⟨hn1, hn2⟩ := hd
      obtain ⟨m14, m19, mkeep, marr, mc⟩ := midH_nd (a := a) hb hWR hT1R q10 q1 l11 l12 q5 hn1 hn2
      simp only [← hs3] at m14 m19 mkeep marr
      have hwide : ¬ c.natAbs < 2 ^ Zl := by
        intro hn
        rcases hM1c with h | h
        · exact hn2 (by exact_mod_cast (show W ≤ 2 ^ T1 from h ▸ hTsp))
        · have : 2 ^ Zl ≤ 2 ^ 2 ^ T1 := Nat.pow_le_pow_right (by norm_num) (h ▸ hTsp)
          exact hn1 (by exact_mod_cast (lt_of_lt_of_le hn this))
      have hQ2' : Q2 = (Zh + 1) ^ 2 := by rw [hQ2, ite_eq_right_of_eq_false _ _ (eq_false hwide)]
      obtain ⟨M2, hM2⟩ : ∃ M2, M2 = min W Zh := ⟨_, rfl⟩
      rw [← hM2] at m19
      have hM2W : M2 ≤ W := by rw [hM2]; exact min_le_left _ _
      have hM2Zh : M2 ≤ Zh := by rw [hM2]; exact min_le_right _ _
      have hM2c : M2 = W ∨ M2 = Zh := by rw [hM2]; exact min_choice W Zh
      obtain ⟨U2, hU2⟩ : ∃ U2, U2 = TH M2 := ⟨_, rfl⟩
      obtain ⟨T2, hT2⟩ : ∃ T2, T2 = max T1 U2 := ⟨_, rfl⟩
      have hU2s : U2 ≤ M2.size := hU2 ▸ TH_le_size M2
      have hM2s : M2.size ≤ W.size := Nat.size_le_size hM2W
      have hU2sp : M2 ≤ 2 ^ U2 := hU2 ▸ TH_spec M2
      have hU2p : 2 ^ U2 ≤ 2 * M2 + 1 := hU2 ▸ pow_TH_le M2
      have hT2a : T1 ≤ T2 := by rw [hT2]; exact le_max_left _ _
      have hT2b : U2 ≤ T2 := by rw [hT2]; exact le_max_right _ _
      have hT2c : T2 = T1 ∨ T2 = U2 := by rw [hT2]; exact max_choice T1 U2
      have F2 : LH b a (Zs + 5) T1 T2 M2 :=
        ⟨hb, ha, by omega, by omega, hT2a, fun t h1 h2 => TH_min (hU2 ▸ (by omega : t < U2)),
          hU2sp.trans (Nat.pow_le_pow_right (by norm_num) hT2b)⟩
      have m16 : s3.reg (b + 16) = ((W + 1 : ℕ) : ℤ) := by
        rw [mkeep (b + 16) (by omega) (by omega) (by omega) (by omega)]; exact q16
      have hLI2 : LIH b a T1 T2 M2 0 s3 := by
        have hm0 : min (T1 + 0) T2 = T1 := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, m19⟩
        · rw [hm0, mkeep (b + 13) (by omega) (by omega) (by omega) (by omega)]; exact l13
        · rw [hm0, mkeep (b + 11) (by omega) (by omega) (by omega) (by omega)]; exact l11
        · rw [hm0, mkeep (b + 12) (by omega) (by omega) (by omega) (by omega)]; exact l12
        · rw [m14, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        · intro t ht; rw [marr]; exact lL t (by omega)
      obtain ⟨hLI3, pc3⟩ := ladderH_spec F2 hWR hLI2 m16
      obtain ⟨n13, n11, n12, n14, nL, n19⟩ := hLI3
      have hmT2 : min (T1 + (W + 1)) T2 = T2 := by omega
      rw [hmT2] at n13 n11 n12 nL
      have h2T2 : 2 ^ T2 ≤ 2 * Zl + 2 * Zh + 1 := by
        rcases hT2c with h | h <;> rw [h] <;> omega
      have h2T2W : 2 ^ T2 ≤ 2 * W + 1 := by
        rcases hT2c with h | h <;> rw [h] <;> omega
      have hM2le : M2 ≤ 2 ^ T2 := F2.hge
      refine ⟨T2, by omega, by omega, h2T2W, ?_, ?_, n13, n11, n12, nL, ?_, Zh.size, ?_, mc, pc3⟩
      · rcases hM2c with h | h
        · exact Or.inr (h ▸ hM2le)
        · exact Or.inl (lt_of_lt_of_le hcZh (Nat.pow_le_pow_right (by norm_num) (h ▸ hM2le)))
      · rw [four_pow, hQ2', hQ1]
        exact sq_bound2 h2T2
      · intro A' hA'
        rw [hs4, run_kA A' (ladderH b a) (by w12a_ktacH), marr]
      · rw [hQ2']
        have := size_le_self Zh
        have : Zh.size ^ 2 ≤ (Zh + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
  -- registers at the end of the front
  have k4 : ∀ r, r < b + 9 → s4.reg r = s.reg r := by
    intro r hr
    rw [hs4, run_kR r (ladderH b a) (by w12a_ktacH), hs3, run_kR r (midH b a) (by w12a_ktacH), hs2,
      run_kR r (ladderH b a) (by w12a_ktacH), hs1, run_kR r (setupH b a) (by w12a_ktacH)]
  have q8 : s4.reg (b + 8) = c := by rw [k4 _ (by omega)]; exact hc
  have q9 : s4.reg (b + 9) = ((if c < 0 then 1 else 0 : ℕ) : ℤ) := by
    rw [hs4, run_kR (b + 9) (ladderH b a) (by w12a_ktacH), hs3, run_kR (b + 9) (midH b a) (by w12a_ktacH), hs2,
      run_kR (b + 9) (ladderH b a) (by w12a_ktacH), p9]
    split <;> simp
  have kA4 : ∀ A', A' ≠ a → A' ≠ a + 1 → s4.arr A' = s.arr A' := by
    intro A' h1 _
    rw [rA A' h1, hs2, run_kA A' (ladderH b a) (by w12a_ktacH), hs1, run_kA A' (setupH b a) (by w12a_ktacH)]
  have kO4 : s4.out = s.out := by
    rw [hs4, run_kO (ladderH b a) (by w12a_ktacH), hs3, run_kO (midH b a) (by w12a_ktacH), hs2,
      run_kO (ladderH b a) (by w12a_ktacH), hs1, run_kO (setupH b a) (by w12a_ktacH)]
  -- phase (2)
  obtain ⟨hO0, pc4⟩ := modG_spec hb ha hTR q8 r11 r13 rL
  set x := (c % (2 : ℤ) ^ 2 ^ T).toNat with hx
  set s5 := ((modPh b a).run s4).val with hs5
  have q13 : s5.reg (b + 13) = (T : ℤ) := (run_kR (b + 13) (modPh b a) (by w12a_ktac) s4).trans r13
  -- phase (3)
  have hTR1 : 2 ^ T < 2 ^ (Zs + 5 + 1) := by rw [pow_succ]; omega
  obtain ⟨hOT, pc5⟩ := split_run hb ha hTR1 hO0 q13
  set s6 := ((split b a).run s5).val with hs6
  obtain ⟨o21, o24, oD, oL⟩ := hOT
  have k6 : ∀ r, r < b + 9 → s6.reg r = s.reg r := by
    intro r hr
    rw [hs6, run_kR r (split b a) (by w12a_ktac), hs5, run_kR r (modPh b a) (by w12a_ktac)]; exact k4 r hr
  have q12 : s6.reg (b + 12) = ((2 ^ T : ℕ) : ℤ) := by
    rw [hs6, run_kR (b + 12) (split b a) (by w12a_ktac), hs5, run_kR (b + 12) (modPh b a) (by w12a_ktac), r12]
    push_cast; ring
  have q9' : s6.reg (b + 9) = ((if c < 0 then 1 else 0 : ℕ) : ℤ) := by
    rw [hs6, run_kR (b + 9) (split b a) (by w12a_ktac), hs5, run_kR (b + 9) (modPh b a) (by w12a_ktac)]; exact q9
  have qD : ∀ u < 2 ^ T, s6.arr (a + 1) u = ((chunk x 1 u : ℕ) : ℤ) := by
    intro u hu; rw [oD u hu, Nat.sub_self, pow_zero]
  have kA6 : ∀ A', A' ≠ a → A' ≠ a + 1 → s6.arr A' = s.arr A' := by
    intro A' h1 h2
    rw [hs6, run_kA A' (split b a) (by w12a_ktac), hs5, run_kA A' (modPh b a) (by w12a_ktac)]
    exact kA4 A' h1 h2
  have kO6 : s6.out = s.out := by
    rw [hs6, run_kO (split b a) (by w12a_ktac), hs5, run_kO (modPh b a) (by w12a_ktac)]; exact kO4
  -- phase (4)
  have hbt : ∀ j < W, (fun j => (c % ((2 ^ W : ℕ) : ℤ)).toNat / 2 ^ j % 2) j =
      if j < 2 ^ T then chunk x 1 j else (if c < 0 then 1 else 0) := fun j hj => bits_okG c W T hspec hj
  have hER : 2 ^ T < 2 ^ (Zs + 5) := by omega
  have hg : (if c < 0 then 1 else 0) ≤ 1 := by split <;> omega
  have hf : ∀ u < 2 ^ T, chunk x 1 u ≤ 1 := fun u _ => by have := chunk_lt x 1 u; omega
  obtain ⟨f1, f2, f3, f4, f5, f6, pc6⟩ := emPh_spec (e := e) (kr := kr) (B := B) (tab := tab) hb ha hmWR hkWR
    hER hvR hg hf ha2 hbt hmR (by rw [k6 _ (by omega)]; exact hW) (by rw [k6 _ (by omega)]; exact hm)
    (by rw [k6 _ (by omega)]; exact hk) (by rw [k6 _ (by omega)]; exact hE0)
    (by rw [k6 _ (by omega)]; exact hE3) q12 q9' qD
  have hrun : (cstProgH b a).run s = ⟨((emPh b a).run s6).val, ((setupH b a).run s).cost +
      (((ladderH b a).run s1).cost + (((midH b a).run s2).cost + (((ladderH b a).run s3).cost +
        (((modPh b a).run s4).cost + (((split b a).run s5).cost + (((emPh b a).run s6).cost + 0))))))⟩ := by
    simp only [cstProgH, Prog.seqs, Prog.run, ← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6]
    rfl
  rw [hrun, xval]
  simp only [val_pure, cost_pure, zero_add]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [f1, kO6, natG_eq]; rfl
  · intro j hj
    simp only [List.length_range'] at hj
    rw [f2 j hj]
    simp [List.getD_eq_getElem?_getD, hj]
  · rw [f4, hk, natG_length]; push_cast; ring
  · intro j hj; rw [f6 j hj, k6 j (by omega)]
  · intro A' hA1 hA2; rw [f5 A' hA2, kA6 A' (by omega) (by omega)]
  · intro t ht
    simp only [List.length_range'] at ht
    rw [f3 t ht, kA6 1 (by omega) (by omega)]
  · rw [← hQ1, ← hQ2]
    have u2 := Us_le Zs
    have u3 : U (Zs + 5) (Zs + 5) ≤ U (Zs + 5) (Zs + 5 + 2) := U_mono le_rfl (by omega)
    have hTR' : T < 2 ^ (Zs + 5 + 1) := lt_of_lt_of_le Nat.lt_two_pow_self hTR1.le
    have pc5' : ((split b a).run s5).cost ≤ U (Zs + 5) (Zs + 5 + 2) +
        ((7 * T + 17 * 2 ^ T) * U (Zs + 5) (Zs + 5 + 2) + 1152 * 4 ^ T) := by
      have := split_sum_geo (Zs + 5) T hTR'
      omega
    have g0 := U_gen (Zs + 5) (c.natAbs.size + Zl.size)
    have g2 := U_gen (Zs + 5) (c.natAbs.size + 2 ^ T1 + X)
    have g4 := U_gen (Zs + 5) (c.natAbs.size + 2 ^ T)
    have hsZl : Zl.size ≤ Zl := size_le_self Zl
    have hBs : c.natAbs.size ^ 2 ≤ Q1 + Q2 := le_trans (Nat.pow_le_pow_left (by omega) 2) hBQ
    have hZs : Zl.size ^ 2 ≤ Q1 + Q2 := by
      have : Zl.size ^ 2 ≤ Q1 := by rw [hQ1]; exact Nat.pow_le_pow_left (by omega) 2
      omega
    have hX0 : (c.natAbs.size + Zl.size) ^ 2 ≤ 4 * (Q1 + Q2) := sqsum2 hBs hZs
    have hX2 : (c.natAbs.size + 2 ^ T1 + X) ^ 2 ≤ 18 * (Q1 + Q2) :=
      sqsum3 hBs (by rw [← four_pow]; exact hT1Q) hXQ
    have hX4 : (c.natAbs.size + 2 ^ T) ^ 2 ≤ 20 * (Q1 + Q2) := sqsum2' hBs (by rw [← four_pow]; exact hTQ)
    exact totalH_le W T T1 v (U (Zs + 5) (Zs + 5 + 2)) (U (Zs + 5) (Zs + 5)) (cB Zs) Q1 Q2 _ _ _ _ _ _ _
      (2 ^ T) (4 ^ T) (4 ^ T1) ((c.natAbs.size + Zl.size) ^ 2) ((c.natAbs.size + 2 ^ T1 + X) ^ 2)
      ((c.natAbs.size + 2 ^ T) ^ 2) hTW (by omega) h2T hTQ hT1Q hX0 hX2 hX4 u2 u3 (pc0.trans (by omega)) pc1
      (pc2.trans (by omega)) pc3 (pc4.trans (by omega)) pc5' pc6

end CstW12a

end IBC

end LinearQuerySynthesis

