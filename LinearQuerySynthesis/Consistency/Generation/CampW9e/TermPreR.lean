import LinearQuerySynthesis.Consistency.Generation.CampW9e.TermPre

/-! # The ranges of the prefix of the terminal block -/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace TmC

open SLC SLC.WExp Exec FbC

namespace TPar

variable (T : TPar)

namespace PIn

variable {T} {pr : ℕ} {msrc : ℕ → WExp} {o : ℕ} {G : ℕ → ℤ} {r : ℕ} {Xn Yn : ℕ → ℕ → ℤ}
  (S : T.PIn pr msrc o G r Xn Yn)
include S
/-! ### Ranges -/

theorem cb {x : ℕ} {k : ℕ} (h : x ≤ 2 ^ k) (hk : k ≤ T.V0) : ((x : ℤ)).natAbs ≤ 2 ^ T.V0 := by
  rw [Int.natAbs_natCast]; exact h.trans (Nat.pow_le_pow_right (by norm_num) hk)

theorem cb01 {x : ℤ} (h : x = 0 ∨ x = 1) : x.natAbs ≤ 2 ^ T.V0 := by
  have := Nat.one_le_two_pow (n := T.V0)
  rcases h with h | h <;> subst h <;> simp [this]

theorem ite01 (P : Prop) [Decidable P] : (if P then (1 : ℤ) else 0) = 0 ∨ (if P then (1 : ℤ) else 0) = 1 := by
  split_ifs <;> simp

theorem xsel_bd' {i : ℕ} (hi : i < T.d) (Zn : ℕ → ℕ → ℤ)
    (hZ : ∀ i c, i < T.d → c < T.d → (Zn i c).natAbs ≤ 2 ^ (T.E + 1)) :
    (T.xsel Zn r i).natAbs ≤ 2 ^ T.V0 :=
  (S.xsel_bd hi Zn hZ).trans (Nat.pow_le_pow_right (by norm_num) (by tomega))

theorem sel_bd {k : ℕ} (Zn : ℕ → ℕ → ℤ)
    (hZ : ∀ i c, i < T.d → c < T.d → (Zn i c).natAbs ≤ 2 ^ (T.E + 1)) :
    (if k < T.d then T.xsel Zn r k else 0).natAbs ≤ 2 ^ T.V0 := by
  split_ifs with h
  · exact S.xsel_bd' h Zn hZ
  · simp

theorem PNn_le (k : ℕ) (hk : k ≤ T.d) : T.PNn Xn Yn r k ≤ 2 ^ (T.A + 2 * T.E + 3) := by
  unfold PNn
  have hterm : ∀ i ∈ Finset.range k,
      (T.xsel Xn r i).natAbs ^ 2 + (T.xsel Yn r i).natAbs ^ 2 ≤ 2 ^ (2 * T.E + 3) := by
    intro i hi
    have hi' : i < T.d := by have := Finset.mem_range.1 hi; omega
    have h1 := S.xsel_bd hi' Xn S.hXb
    have h2 := S.xsel_bd hi' Yn S.hYb
    have e : 2 ^ (2 * T.E + 3) = 2 ^ (T.E + 1) * 2 ^ (T.E + 1) * 2 := by
      rw [← pow_add, ← pow_succ]; ring_nf
    have h1' := Nat.mul_le_mul h1 h1
    have h2' := Nat.mul_le_mul h2 h2
    rw [sq, sq]; omega
  calc _ ≤ ∑ _i ∈ Finset.range k, 2 ^ (2 * T.E + 3) := Finset.sum_le_sum hterm
    _ = k * 2 ^ (2 * T.E + 3) := by simp
    _ ≤ 2 ^ T.A * 2 ^ (2 * T.E + 3) := Nat.mul_le_mul_right _ (hk.trans S.hdA)
    _ = 2 ^ (T.A + 2 * T.E + 3) := by rw [← pow_add]; ring_nf

/-- **Every first word is at most `2^{V₀}`.** -/
theorem pre_bd {v : ℕ} (hv : v < T.nPre) : (G (o + v)).natAbs ≤ 2 ^ T.V0 := by
  have hA : T.A ≤ T.V0 := by tomega
  have hrA := S.hrA
  rcases Nat.lt_or_ge v 7 with h7 | h7
  · interval_cases v
    · rw [Nat.add_zero, S.q0_val]; exact S.cb ((Nat.div_le_self _ _).trans hrA.le) hA
    · rw [S.v_val]; exact S.cb S.vOf_lt.le hA
    · rw [S.c_val]; exact S.cb S.cOf_le hA
    · rw [S.sc_val]; exact S.cb ((Nat.mod_le _ _).trans S.vOf_lt.le) hA
    · rw [S.t_val]; exact S.cb S.tOf_lt.le (by tomega)
    · rw [S.lb_val]; exact S.cb S.lbOf_le hA
    · rw [S.cv_val]; exact S.cb01 (S.ite01 _)
  rcases Nat.lt_or_ge v T.oC with hC | hC
  · rw [show o + v = o + 7 + (v - 7) by omega, S.eq_val (by tomega)]; exact S.cb01 (S.ite01 _)
  rcases Nat.lt_or_ge v T.oD with hD | hD
  · have e := Nat.div_add_mod (v - T.oC) 2
    have hm := Nat.mod_lt (v - T.oC) (show 0 < 2 by norm_num)
    rw [show o + v = o + T.oC + (2 * ((v - T.oC) / 2) + (v - T.oC) % 2) by tomega,
      S.xs_val (by tomega) hm]
    split_ifs
    · exact S.xsel_bd' (by tomega) Xn S.hXb
    · exact S.xsel_bd' (by tomega) Yn S.hYb
  rcases Nat.lt_or_ge v T.oP with hP | hP
  · rw [show o + v = o + T.oD + (v - T.oD) by tomega, S.n_val (by tomega)]
    have hi : v - T.oD < T.d := by tomega
    have h1 := S.xsel_bd hi Xn S.hXb
    have h2 := S.xsel_bd hi Yn S.hYb
    have e : (T.xsel Xn r (v - T.oD) ^ 2 + T.xsel Yn r (v - T.oD) ^ 2) =
        (((T.xsel Xn r (v - T.oD)).natAbs ^ 2 + (T.xsel Yn r (v - T.oD)).natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs, sq_abs]
    rw [e]
    refine S.cb (k := 2 * T.E + 3) ?_ (by tomega)
    have e2 : 2 ^ (2 * T.E + 3) = 2 ^ (T.E + 1) * 2 ^ (T.E + 1) * 2 := by
      rw [← pow_add, ← pow_succ]; ring_nf
    have h1' := Nat.mul_le_mul h1 h1
    have h2' := Nat.mul_le_mul h2 h2
    rw [sq, sq]; omega
  rcases Nat.lt_or_ge v T.oF with hF | hF
  · rw [show o + v = o + T.oP + (v - T.oP) by tomega, S.p_val (by tomega), T.PN_eq]
    exact S.cb (S.PNn_le _ (by tomega)) (by tomega)
  rcases Nat.lt_or_ge v T.oE with hE | hE
  · rw [show o + v = o + T.oF + (v - T.oF) by tomega, S.f_val (by tomega)]
    exact S.cb (S.PNn_le_S _ (by tomega)) (by tomega)
  rcases Nat.lt_or_ge v T.oS1 with hS1 | hS1
  · rw [show o + v = o + T.oE + (v - T.oE) by tomega, S.e_val' (by tomega)]
    exact S.cb01 (S.ite01 _)
  rcases Nat.lt_or_ge v T.oL with hL | hL
  · have hj : v - T.oS1 < 6 := by tomega
    have hk1 := T.k1_le Xn Yn r
    rw [show o + v = o + T.oS1 + (v - T.oS1) by tomega]
    interval_cases hjv : v - T.oS1
    · rw [Nat.add_zero, S.left1_val]; exact S.cb (S.PNn_le_S _ hk1) (by tomega)
    · rw [S.len1_val]; exact S.cb ((Nat.sub_le _ _).trans (S.FN_le hk1)) (by tomega)
    · rw [S.code1_val]
      unfold codeN
      split_ifs with h
      · rw [show (2 * (T.k1 Xn Yn r : ℤ)) = ((2 * T.k1 Xn Yn r : ℕ) : ℤ) by push_cast; ring]
        refine S.cb (k := T.A + 1) ?_ (by tomega)
        rw [pow_succ]; have := S.hdA; omega
      · exact S.cb01 (Or.inr rfl)
    · have := S.xy1_val (q := 0) (by norm_num)
      simp only [Nat.add_zero, ite_eq_left] at this
      rw [show o + T.oS1 + 3 = o + T.oS1 + 3 + 0 by ring, S.xy1_val (q := 0) (by norm_num)]
      simpa using S.sel_bd (k := T.k1 Xn Yn r) Xn S.hXb
    · rw [show o + T.oS1 + 4 = o + T.oS1 + 3 + 1 by ring, S.xy1_val (q := 1) (by norm_num)]
      simpa using S.sel_bd (k := T.k1 Xn Yn r) Yn S.hYb
    · rw [S.nf1_val]; exact S.cb01 (S.ite01 _)
  rcases Nat.lt_or_ge v T.oE2 with hL2 | hL2
  · have hj : v - T.oL < 3 := by tomega
    rw [show o + v = o + T.oL + (v - T.oL) by tomega]
    interval_cases hjv : v - T.oL
    · rw [Nat.add_zero, S.lbH_val]; exact S.cb ((Nat.div_le_self _ _).trans S.lbOf_le) hA
    · rw [S.par_val]
      have := Nat.mod_lt (T.lbOf r) (show 0 < 2 by norm_num)
      exact S.cb (k := 1) (by tomega) (by tomega)
    · rw [S.ok2_val]; exact S.cb01 (S.ite01 _)
  rcases Nat.lt_or_ge v T.oS2 with hf | hf
  · rw [show o + v = o + T.oE2 + (v - T.oE2) by tomega, S.f_val' (by tomega)]
    exact S.cb01 (S.ite01 _)
  · have hj : v - T.oS2 < 5 := by tomega
    have hk2 := T.k2_le r
    rw [show o + v = o + T.oS2 + (v - T.oS2) by tomega]
    interval_cases hjv : v - T.oS2
    · rw [Nat.add_zero, S.left2_val]; exact S.cb (S.PNn_le_S _ hk2) (by tomega)
    · rw [S.len2_val]; exact S.cb ((Nat.sub_le _ _).trans (S.FN_le hk2)) (by tomega)
    · rw [show o + T.oS2 + 2 = o + T.oS2 + 2 + 0 by ring, S.xy2_val (q := 0) (by norm_num)]
      simpa using S.sel_bd (k := T.k2 r) Xn S.hXb
    · rw [show o + T.oS2 + 3 = o + T.oS2 + 2 + 1 by ring, S.xy2_val (q := 1) (by norm_num)]
      simpa using S.sel_bd (k := T.k2 r) Yn S.hYb
    · rw [S.nf2_val]; exact S.cb01 (S.ite01 _)

theorem cdiv {m : ℕ} (hm : 0 < m) : (((2 ^ T.tD + m - 1) / m : ℕ) : ℤ).natAbs ≤ 2 ^ T.V0 := by
  rw [Int.natAbs_natCast]
  have h1 : (2 ^ T.tD + m - 1) / m ≤ 2 ^ T.tD := by
    apply Nat.div_le_of_le_mul
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : k ≤ k * 2 ^ T.tD := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have := Nat.two_pow_pos T.tD
    rw [Nat.succ_mul]
    omega
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by tomega))

theorem pw {k : ℕ} (hk : k ≤ T.V0) : ((2 : ℤ) ^ k).natAbs ≤ 2 ^ T.V0 := by
  rw [Int.natAbs_pow]; exact Nat.pow_le_pow_right (by norm_num) hk

set_option maxHeartbeats 2000000 in
/-- **Every first word passes the crude bound.** -/
theorem pre_cbd {u : ℕ} (hu : u < T.nPre) :
    (T.preE pr msrc o u).CBd (fun v => (G v).natAbs) T.V0 := by
  have hvP : ∀ v < T.nPre, (var (o + v)).CBd (fun v => (G v).natAbs) T.V0 := fun v hv =>
    S.pre_bd hv
  have hv' : ∀ w, o ≤ w → w < o + T.nPre → (var w).CBd (fun v => (G v).natAbs) T.V0 :=
    fun w h1 h2 => by
      have := hvP (w - o) (by omega)
      rwa [show o + (w - o) = w by omega] at this
  have hvr : (var pr).CBd (fun v => (G v).natAbs) T.V0 := by
    show (G pr).natAbs ≤ _
    rw [S.hr]; exact S.cb S.hrA.le (by tomega)
  have hc : ∀ c : ℤ, c.natAbs ≤ 2 ^ T.V0 → (cst c).CBd (fun v => (G v).natAbs) T.V0 := fun c h => h
  have h1 : (1 : ℤ).natAbs ≤ 2 ^ T.V0 := by simpa using Nat.one_le_two_pow
  have h0 : (0 : ℤ).natAbs ≤ 2 ^ T.V0 := by simp
  have h2 : (2 : ℤ).natAbs ≤ 2 ^ T.V0 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ T.V0 by tomega)
    simpa using this
  have hz : ∀ m : ℕ, ((0 * m : ℕ) : ℤ).natAbs ≤ 2 ^ T.V0 := fun m => by simp
  have hgeZ : ∀ {e : WExp}, e.CBd (fun v => (G v).natAbs) T.V0 →
      (geZ T.W e).CBd (fun v => (G v).natAbs) T.V0 := fun h => CBd_geZ h
  have heqW : ∀ {x y : WExp}, x.CBd (fun v => (G v).natAbs) T.V0 → y.CBd (fun v => (G v).natAbs) T.V0 →
      (Prm.eqW T.W x y).CBd (fun v => (G v).natAbs) T.V0 := fun hx hy =>
    ⟨CBd_geZ ⟨hx, hy⟩, CBd_geZ ⟨hy, hx⟩⟩
  have hdA := S.hdA
  have hd1 := S.hd
  unfold preE
  split_ifs with c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  · unfold segA
    split_ifs
    · exact ⟨⟨⟨hvr, hc _ (hz _)⟩, hc _ (S.cdiv S.hcR)⟩, hc _ h0⟩
    · exact ⟨hvr, hc _ (S.cb S.hcRA (by tomega)), hv' _ (by tomega) (by tomega)⟩
    · exact ⟨⟨⟨hv' _ (by tomega) (by tomega), hc _ (hz _)⟩, hc _ (S.cdiv S.hcT)⟩, hc _ h0⟩
    · exact ⟨hv' _ (by tomega) (by tomega), hc _ (S.pw (by tomega)), hv' _ (by tomega) (by tomega)⟩
    · exact ⟨hv' _ (by tomega) (by tomega), hc _ (S.pw (by tomega)), hv' _ (by tomega) (by tomega)⟩
    · exact hv' _ (by tomega) (by tomega)
    · refine hgeZ ⟨hc _ ?_, hv' _ (by tomega) (by tomega)⟩
      have : ((T.d : ℤ) - 1).natAbs ≤ T.d := by omega
      exact this.trans (hdA.trans (Nat.pow_le_pow_right (by norm_num) (by tomega)))
  · refine heqW (hc _ ?_) (hv' _ (by tomega) (by tomega))
    exact S.cb (k := T.A) ((show u - 7 ≤ T.d by tomega).trans hdA) (by tomega)
  · unfold xsE
    apply CBd_sumE
    intro e he
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 he
    have := List.mem_range.1 hc'
    refine ⟨hv' _ (by tomega) (by tomega), CBd_mono (by tomega) _ (S.hmC _ ?_)⟩
    have hi : (u - T.oC) / 2 < T.d := by tomega
    have := idx_lt hi this
    have := Nat.mod_lt (u - T.oC) (show 0 < 2 by norm_num)
    omega
  · unfold nE
    exact ⟨⟨hv' _ (by tomega) (by tomega), hv' _ (by tomega) (by tomega)⟩,
      ⟨hv' _ (by tomega) (by tomega), hv' _ (by tomega) (by tomega)⟩⟩
  · apply CBd_sumE
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have := List.mem_range.1 hi
    exact hv' _ (by tomega) (by tomega)
  · unfold shE
    split_ifs
    · exact ⟨hv' _ (by tomega) (by tomega), hc _ (S.pw (by tomega))⟩
    · exact hv' _ (by tomega) (by tomega)
  · unfold eE
    split_ifs
    · exact ⟨hgeZ ⟨hv' _ (by tomega) (by tomega), hv' _ (by tomega) (by tomega)⟩,
        hgeZ ⟨⟨hv' _ (by tomega) (by tomega), hc _ h1⟩, hv' _ (by tomega) (by tomega)⟩⟩
    · exact hgeZ ⟨hv' _ (by tomega) (by tomega), hv' _ (by tomega) (by tomega)⟩
  · have hfn : ∀ k ≤ T.d, (T.fNext o k).CBd (fun v => (G v).natAbs) T.V0 := fun k hk => by
      unfold fNext
      split_ifs
      · exact hv' _ (by tomega) (by tomega)
      · exact hc _ (S.cb (le_refl _) (by tomega))
    unfold segS1
    split_ifs
    all_goals first
      | exact ⟨hc _ h1, hv' _ (by tomega) (by tomega)⟩
      | (apply CBd_sumE
         intro e he
         obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
         have := List.mem_range.1 hk
         first
           | exact ⟨hv' _ (by tomega) (by tomega), hv' _ (by tomega) (by tomega)⟩
           | exact ⟨hv' _ (by tomega) (by tomega), hfn k (by omega), hv' _ (by tomega) (by tomega)⟩
           | (refine ⟨hv' _ (by tomega) (by tomega), hc _ ?_⟩
              unfold codeN
              split_ifs
              · rw [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring]
                exact S.cb (k := T.A + 1) (by rw [pow_succ]; omega) (by tomega)
              · exact h1))
  · unfold segL
    split_ifs
    · exact hv' _ (by tomega) (by tomega)
    · exact ⟨hv' _ (by tomega) (by tomega), hc _ h2, hv' _ (by tomega) (by tomega)⟩
    · refine ⟨hgeZ ⟨hc _ ?_, hv' _ (by tomega) (by tomega)⟩, ⟨hc _ h1, hv' _ (by tomega) (by tomega)⟩⟩
      have : (2 * (T.d : ℤ) - 1).natAbs ≤ 2 * T.d := by omega
      exact this.trans ((show 2 * T.d ≤ 2 ^ (T.A + 1) by rw [pow_succ]; omega).trans
        (Nat.pow_le_pow_right (by norm_num) (by tomega)))
  · unfold fE
    split_ifs with hk
    · refine ⟨hv' _ (by tomega) (by tomega), heqW (hc _ ?_) (hv' _ (by tomega) (by tomega))⟩
      exact S.cb (k := T.A) ((show u - T.oE2 ≤ T.d by tomega).trans hdA) (by tomega)
    · exact ⟨hc _ h1, hv' _ (by tomega) (by tomega)⟩
  · have hfn : ∀ k ≤ T.d, (T.fNext o k).CBd (fun v => (G v).natAbs) T.V0 := fun k hk => by
      unfold fNext
      split_ifs
      · exact hv' _ (by tomega) (by tomega)
      · exact hc _ (S.cb (le_refl _) (by tomega))
    unfold segS2
    split_ifs
    all_goals first
      | exact ⟨hc _ h1, hv' _ (by tomega) (by tomega)⟩
      | (apply CBd_sumE
         intro e he
         obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
         have := List.mem_range.1 hk
         first
           | exact ⟨hv' _ (by tomega) (by tomega), hv' _ (by tomega) (by tomega)⟩
           | exact ⟨hv' _ (by tomega) (by tomega), hfn k (by omega), hv' _ (by tomega) (by tomega)⟩)

theorem bsum_bd (v p K : ℕ) (hp : p + K ≤ T.K₁ + T.K₂ + T.Kh + T.bF) : (bsum G v p K).natAbs ≤ K := by
  unfold bsum
  have h : ∀ m ∈ Finset.range K, |((v / 2 ^ m % 2 : ℕ) : ℤ) * G (p + m)| ≤ 1 := by
    intro m hm
    have hm' := Finset.mem_range.1 hm
    obtain ⟨h0, h1⟩ := S.hmask (p + m) (by omega)
    have hb := Nat.mod_lt (v / 2 ^ m) (show 0 < 2 by norm_num)
    rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg (by positivity)]
    have : ((v / 2 ^ m % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast (by omega : v / 2 ^ m % 2 ≤ 1)
    nlinarith
  have := Finset.abs_sum_le_sum_abs (fun m => ((v / 2 ^ m % 2 : ℕ) : ℤ) * G (p + m)) (Finset.range K)
  have h2 := Finset.sum_le_sum h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  have h3 : |∑ m ∈ Finset.range K, ((v / 2 ^ m % 2 : ℕ) : ℤ) * G (p + m)| ≤ K := le_trans this h2
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  omega

theorem bitDot_cbd {pv p K : ℕ} (hv : (G pv).natAbs ≤ 2 ^ T.V0)
    (hm : ∀ m < K, (G (p + m)).natAbs ≤ 2 ^ T.V0) :
    (bitDot pv p K).CBd (fun v => (G v).natAbs) T.V0 := by
  apply CBd_sumE
  intro e he
  obtain ⟨m, hm', rfl⟩ := List.mem_map.1 he
  have := List.mem_range.1 hm'
  have h2 : (2 : ℤ).natAbs ≤ 2 ^ T.V0 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ T.V0 by tomega)
    simpa using this
  exact ⟨⟨hv, h2, hv⟩, hm m this⟩

theorem mask_bd {m : ℕ} (hm : m < T.K₁ + T.K₂ + T.Kh + T.bF) : (G m).natAbs ≤ 2 ^ T.V0 := by
  obtain ⟨h0, h1⟩ := S.hmask m hm
  have : (G m).natAbs ≤ 1 := by omega
  exact this.trans Nat.one_le_two_pow

theorem pre_bd' {w : ℕ} (h1 : o ≤ w) (h2 : w < o + T.nPre) : (G w).natAbs ≤ 2 ^ T.V0 := by
  have := S.pre_bd (v := w - o) (by omega)
  rwa [show o + (w - o) = w by omega] at this

theorem pow_lt_W {k : ℕ} (hk : k ≤ T.d + T.K₁ + T.K₂ + T.Kh + T.bF + 2) (c : ℕ) (hc : c ≤ 7) :
    k * 2 ^ (T.V0 * (c + 1)) < 2 ^ (T.W - 1) := by
  have hW := S.hWc
  calc k * 2 ^ (T.V0 * (c + 1)) < 2 ^ k * 2 ^ (T.V0 * (c + 1)) :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ = 2 ^ (k + T.V0 * (c + 1)) := by rw [← pow_add]
    _ ≤ 2 ^ (T.W - 1) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem pre_magOK {u : ℕ} (hu : u < T.nPre) :
    (T.preE pr msrc o u).MagOK (fun v => (G v).natAbs) T.W := by
  have hV : 1 ≤ T.V0 := by tomega
  have hW := S.hWc
  have h41 : T.V0 * 41 < T.W - 1 := by omega
  rcases T.pre_shape (pr := pr) (o := o) (u := u) S.hmS with h | ⟨l, hl, hlen, hs⟩
  · exact magOK_crude hV _ (S.pre_cbd hu)
      (lt_of_le_of_lt (Nat.mul_le_mul_left T.V0 (show _ + 1 ≤ 41 by omega)) h41)
  · have hb := S.pre_cbd hu
    rw [hl] at hb ⊢
    exact magOK_sumE_crude hV (CBd_sumE_mem hb) hs (by nlinarith)
      (S.pow_lt_W (k := l.length) (by omega) 3 (by norm_num))

theorem bitDot_magOK {pv p K : ℕ} (hv : (G pv).natAbs ≤ 2 ^ T.V0)
    (hm : ∀ m < K, (G (p + m)).natAbs ≤ 2 ^ T.V0) (hK : K ≤ T.K₁ + T.K₂ + T.Kh + T.bF) :
    (bitDot pv p K).MagOK (fun v => (G v).natAbs) T.W ∧
      (bitDot pv p K).mag (fun v => (G v).natAbs) ≤ K * 2 ^ (T.V0 * (6 + 1)) := by
  have hV : 1 ≤ T.V0 := by tomega
  have hW := S.hWc
  have hb := S.bitDot_cbd hv hm
  have hs : ∀ e ∈ (List.range K).map (fun m => mul (bitE pv m) (var (p + m))), e.size ≤ 6 := by
    intro e he
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 he
    simp [bitE, size]
  unfold bitDot at hb ⊢
  refine ⟨magOK_sumE_crude hV (CBd_sumE_mem hb) hs (by nlinarith)
    (by simpa using S.pow_lt_W (k := K) (by omega) 6 (by norm_num)), ?_⟩
  simpa using mag_sumE_crude hV (CBd_sumE_mem hb) hs


/-- **The prefix of the terminal block is in range** at its inputs (as `TIn.allIn` on the prefix). -/
theorem allIn : ∀ ex ∈ List.ofFn (fun u : Fin T.nPre => T.preE pr msrc o u), ex.AllIn T.W G := by
  intro ex he
  have hab : ∀ u, |G u| ≤ ((fun v => (G v).natAbs) u : ℤ) := fun u => by
    simp only [Int.natCast_natAbs, le_refl]
  obtain ⟨u, rfl⟩ := List.mem_ofFn.1 he
  exact allIn_of_magOK' hab (S.pre_magOK u.2)

end PIn

end TPar

end TmC

end LinearQuerySynthesis
