/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SelCirc.Layout

/-!
# The positions of the stage program, and well-formedness

* `stepE_cases`, `exprAt_cases`: every position of the program is the position of an expression of
  one of the kinds of `Layout.lean`, with its parameters in range. A property of all expressions of
  the program follows from the property of each kind (used for the variables read, the ranges and
  the size).
* `prog_ok`: every expression reads only earlier variables (`LetsOK`), establishing the
  well-formedness precondition required by the circuit compiler.
-/

namespace LinearQuerySynthesis

namespace SelC

open SLC SLC.WExp

theorem mI_dec {s e : ℕ} (_hs : 0 < s) : mI s (e / (2 * s)) (e / 2 % s) (e % 2) = e := by
  unfold mI
  have h1 : e / (2 * s) = e / 2 / s := (Nat.div_div_eq_div_mul e 2 s).symm
  have h2 := Nat.div_add_mod (e / 2) s
  have h3 := Nat.div_add_mod e 2
  rw [h1]
  have : e / 2 / s * s = s * (e / 2 / s) := by ring
  omega

theorem dec_lt {s N e : ℕ} (he : e < 2 * (N * s)) :
    e / (2 * s) < N ∧ e / 2 % s < s ∧ e % 2 < 2 := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at he
    · exact h
  refine ⟨?_, Nat.mod_lt _ hs, Nat.mod_lt _ (by norm_num)⟩
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  calc e < 2 * (N * s) := he
    _ = N * (2 * s) := by ring

namespace Par

variable (P : Par)

/-- **Every offset of a step is the position of an expression of one of the kinds.** -/
theorem stepE_cases (Φ : ℕ → WExp → Prop) (j : ℕ)
    (hT : ∀ a c p, a < P.s → c < P.s → p < 2 → Φ (mI P.s a c p) (P.tE j a c p))
    (hE : ∀ z a c p, z < 2 → a < P.s → c < P.s → p < 2 →
      Φ ((1 + z) * P.q2 + mI P.s a c p) (P.eE j z a c p))
    (hN : ∀ z k w a c p, z < 2 → 1 ≤ k → k ≤ P.K → w < 2 → a < P.s → c < P.s → p < 2 →
      Φ (P.oNA + z * (2 * (P.K * P.q2)) + (k - 1) * (2 * P.q2) + w * P.q2 + mI P.s a c p)
        (P.nE j z k w a c p))
    (hR2 : ∀ a c p, a < P.s → c < P.s → p < 2 → Φ (P.oR2 + mI P.s a c p) (P.r2E j a c p))
    (hB : Φ P.oB (P.bE j))
    (hW : ∀ z r a p, z < 2 → r < P.n → a < P.s → p < 2 →
      Φ ((if z = 0 then P.oW1 else P.oW2) + mI P.s r a p) (P.wE j z r a p))
    (hQ : ∀ z r, z < 2 → r < P.n → Φ ((if z = 0 then P.oQ1 else P.oQ2) + r) (P.qE j z r))
    (hAcc : ∀ r, r < P.n → Φ (P.oAcc + r) (P.accE j r))
    (hH : ∀ r, r < P.n → Φ (P.oH + r) (P.hE j r))
    (hIdx : Φ P.oIdx (P.idxE j))
    (hU : ∀ r, r < P.n → Φ (P.oU + r) (P.uE j r)) :
    ∀ o < P.SZ, Φ o (P.stepE j o) := by
  intro o ho
  -- the decoding of an entry offset
  have entry : ∀ (N e : ℕ), e < 2 * (N * P.s) → mI P.s (e / (2 * P.s)) (e / 2 % P.s) (e % 2) = e ∧
      e / (2 * P.s) < N ∧ e / 2 % P.s < P.s ∧ e % 2 < 2 := fun N e he => by
    have hd := dec_lt he
    exact ⟨mI_dec (by have := hd.2.1; omega), hd⟩
  by_cases h1 : o < P.q2
  · obtain ⟨he, ha, hc, hp⟩ := entry P.s o h1
    have := hT _ _ _ ha hc hp
    rw [he, ← P.stepE_t hc hp ha, he] at this
    exact this
  by_cases h2 : o < 3 * P.q2
  · have hq : 0 < P.q2 := by omega
    have hdm := Nat.div_add_mod (o - P.q2) P.q2
    set e := (o - P.q2) % P.q2 with hedef
    set z := (o - P.q2) / P.q2 with hz
    have heq : e < P.q2 := Nat.mod_lt _ hq
    have hz2 : z < 2 := by rw [hz, Nat.div_lt_iff_lt_mul hq]; omega
    have hoz : o = (1 + z) * P.q2 + e := by
      rw [add_mul, one_mul]
      have e2 : P.q2 * z = z * P.q2 := by ring
      omega
    obtain ⟨he, ha, hc, hp⟩ := entry P.s e heq
    have := hE z _ _ _ hz2 ha hc hp
    rw [he, ← P.stepE_e hc hp ha hz2, he, ← hoz] at this
    exact this
  by_cases h3 : o < P.oR2
  · have hK : 0 < 2 * (P.K * P.q2) := by unfold oR2 at h3; omega
    have hq : 0 < 2 * P.q2 := by
      rcases Nat.eq_zero_or_pos P.q2 with h | h
      · rw [h] at hK; simp at hK
      · omega
    set o' := o - P.oNA with ho'
    have ho'lt : o' < 2 * (2 * (P.K * P.q2)) := by unfold oR2 oNA at *; omega
    set z := o' / (2 * (P.K * P.q2)) with hz
    set r1 := o' % (2 * (P.K * P.q2)) with hr1
    set k1 := r1 / (2 * P.q2) with hk1
    set r2 := r1 % (2 * P.q2) with hr2
    set w := r2 / P.q2 with hw
    set e := r2 % P.q2 with hedef
    have hz2 : z < 2 := by rw [hz, Nat.div_lt_iff_lt_mul hK]; omega
    have hr1lt : r1 < 2 * (P.K * P.q2) := Nat.mod_lt _ hK
    have hk1K : k1 < P.K := by
      rw [hk1, Nat.div_lt_iff_lt_mul hq]
      calc r1 < 2 * (P.K * P.q2) := hr1lt
        _ = P.K * (2 * P.q2) := by ring
    have hr2lt : r2 < 2 * P.q2 := Nat.mod_lt _ hq
    have hw2 : w < 2 := by rw [hw, Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hel : e < P.q2 := Nat.mod_lt _ (by omega)
    have hoe : o = P.oNA + z * (2 * (P.K * P.q2)) + (k1 + 1 - 1) * (2 * P.q2) + w * P.q2 + e := by
      have a1 := Nat.div_add_mod o' (2 * (P.K * P.q2))
      have a2 := Nat.div_add_mod r1 (2 * P.q2)
      have a3 := Nat.div_add_mod r2 P.q2
      rw [← hz, ← hr1] at a1
      rw [← hk1, ← hr2] at a2
      rw [← hw, ← hedef] at a3
      have e1 : 2 * (P.K * P.q2) * z = z * (2 * (P.K * P.q2)) := by ring
      have e2 : 2 * P.q2 * k1 = k1 * (2 * P.q2) := by ring
      have e3 : P.q2 * w = w * P.q2 := by ring
      simp only [Nat.add_sub_cancel]
      unfold oNA at ho' ⊢
      omega
    obtain ⟨he, ha, hc, hp⟩ := entry P.s e hel
    have hk1 : 1 ≤ k1 + 1 := Nat.le_add_left 1 k1
    have hk2 : k1 + 1 ≤ P.K := Nat.succ_le_of_lt hk1K
    have := hN z (k1 + 1) w _ _ _ hz2 hk1 hk2 hw2 ha hc hp
    rw [he, ← P.stepE_n hc hp ha hz2 hk1 hk2 hw2, he, ← hoe] at this
    exact this
  by_cases h4 : o < P.oB
  · have hlt : o - P.oR2 < 2 * (P.s * P.s) := by unfold oB oR2 q2 at *; omega
    obtain ⟨he, ha, hc, hp⟩ := entry P.s (o - P.oR2) hlt
    have := hR2 _ _ _ ha hc hp
    rw [he, ← P.stepE_r2 hc hp ha, he, show P.oR2 + (o - P.oR2) = o by omega] at this
    exact this
  by_cases h5 : o < P.oW1
  · have : o = P.oB := by unfold oW1 at h5; omega
    rw [this, P.stepE_b]
    exact hB
  by_cases h6 : o < P.oQ1
  · have hlt : o - P.oW1 < 2 * (P.n * P.s) := by unfold oQ1 nIn at *; omega
    obtain ⟨he, ha, hc, hp⟩ := entry P.n (o - P.oW1) hlt
    have := hW 0 _ _ _ (by norm_num) ha hc hp
    have hs := P.stepE_w (j := j) hc hp ha (z := 0) (by norm_num)
    simp only [ite_true] at this hs
    rw [he, show P.oW1 + (o - P.oW1) = o by omega] at this hs
    rw [hs]; exact this
  by_cases h7 : o < P.oW2
  · have hr : o - P.oQ1 < P.n := by unfold oW2 at h7; omega
    have := hQ 0 _ (by norm_num) hr
    have hs := P.stepE_q (j := j) hr (z := 0) (by norm_num)
    simp only [ite_true] at this hs
    rw [show P.oQ1 + (o - P.oQ1) = o by omega] at this hs
    rw [hs]; exact this
  by_cases h8 : o < P.oQ2
  · have hlt : o - P.oW2 < 2 * (P.n * P.s) := by unfold oQ2 nIn at *; omega
    obtain ⟨he, ha, hc, hp⟩ := entry P.n (o - P.oW2) hlt
    have := hW 1 _ _ _ (by norm_num) ha hc hp
    have hs := P.stepE_w (j := j) hc hp ha (z := 1) (by norm_num)
    simp only [show (1 : ℕ) ≠ 0 by omega, ite_false] at this hs
    rw [he, show P.oW2 + (o - P.oW2) = o by omega] at this hs
    rw [hs]; exact this
  by_cases h9 : o < P.oAcc
  · have hr : o - P.oQ2 < P.n := by unfold oAcc at h9; omega
    have := hQ 1 _ (by norm_num) hr
    have hs := P.stepE_q (j := j) hr (z := 1) (by norm_num)
    simp only [show (1 : ℕ) ≠ 0 by omega, ite_false] at this hs
    rw [show P.oQ2 + (o - P.oQ2) = o by omega] at this hs
    rw [hs]; exact this
  by_cases h10 : o < P.oH
  · have hr : o - P.oAcc < P.n := by unfold oH at h10; omega
    have := hAcc _ hr
    rw [show P.oAcc + (o - P.oAcc) = o by omega] at this
    rw [show o = P.oAcc + (o - P.oAcc) by omega, P.stepE_acc hr,
      show P.oAcc + (o - P.oAcc) = o by omega]
    exact this
  by_cases h11 : o < P.oIdx
  · have hr : o - P.oH < P.n := by unfold oIdx at h11; omega
    have := hH _ hr
    rw [show P.oH + (o - P.oH) = o by omega] at this
    rw [show o = P.oH + (o - P.oH) by omega, P.stepE_h hr, show P.oH + (o - P.oH) = o by omega]
    exact this
  by_cases h12 : o < P.oU
  · have : o = P.oIdx := by unfold oU at h12; omega
    rw [this, P.stepE_idx]
    exact hIdx
  · have hr : o - P.oU < P.n := by unfold SZ at ho; omega
    have := hU _ hr
    rw [show P.oU + (o - P.oU) = o by omega] at this
    rw [show o = P.oU + (o - P.oU) by omega, P.stepE_u, show P.oU + (o - P.oU) = o by omega]
    exact this

/-- **Every position of the program** is an initial used bit, an offset of a step, or a
destination. -/
theorem exprAt_cases (Φ : ℕ → WExp → Prop)
    (hZ : ∀ r, r < P.n → Φ r (cst 0))
    (hS : ∀ j o, j < P.s → o < P.SZ → Φ (P.n + j * P.SZ + o) (P.stepE j o))
    (hD : ∀ r, r < P.n → Φ (P.n + P.s * P.SZ + r) (P.dE r)) :
    ∀ u < P.total, Φ u (P.exprAt u) := by
  intro u hu
  by_cases h1 : u < P.n
  · rw [P.exprAt_zero h1]; exact hZ u h1
  by_cases h2 : u < P.n + P.s * P.SZ
  · have hSZ := P.SZ_pos
    have hdm := Nat.div_add_mod (u - P.n) P.SZ
    set j := (u - P.n) / P.SZ with hjdef
    set o := (u - P.n) % P.SZ
    have hj : j < P.s := by
      rw [hjdef, Nat.div_lt_iff_lt_mul hSZ]; omega
    have ho : o < P.SZ := Nat.mod_lt _ hSZ
    have hu' : u = P.n + j * P.SZ + o := by
      have e : P.SZ * j = j * P.SZ := by ring
      omega
    have := hS j o hj ho
    rw [← hu'] at this
    rw [hu', P.exprAt_step hj ho, ← hu']
    exact this
  · have hr : u - (P.n + P.s * P.SZ) < P.n := by unfold total at hu; omega
    have := hD _ hr
    rw [show P.n + P.s * P.SZ + (u - (P.n + P.s * P.SZ)) = u by omega] at this
    rw [show u = P.n + P.s * P.SZ + (u - (P.n + P.s * P.SZ)) by omega, P.exprAt_dest,
      show P.n + P.s * P.SZ + (u - (P.n + P.s * P.SZ)) = u by omega]
    exact this

/-! ### The variables read -/

theorem varsLt_var {t u : ℕ} (h : u < t) : (var u).VarsLt t := h

theorem varsLt_range_sum {t m : ℕ} {f : ℕ → WExp} (h : ∀ i < m, (f i).VarsLt t) :
    (sumE ((List.range m).map f)).VarsLt t := by
  apply varsLt_sumE
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  exact h i (List.mem_range.1 hi)

theorem varsLt_cmulE {t p a b c d : ℕ} (ha : a < t) (hb : b < t) (hc : c < t) (hd : d < t) :
    (cmulE p (var a) (var b) (var c) (var d)).VarsLt t := by
  unfold cmulE; split_ifs
  exacts [⟨⟨ha, hc⟩, ⟨hb, hd⟩⟩, ⟨⟨ha, hd⟩, ⟨hb, hc⟩⟩]

theorem varsLt_prodE {t s : ℕ} {A B : ℕ → ℕ → ℕ → ℕ} {a c p : ℕ}
    (hA : ∀ m < s, ∀ q < 2, A a m q < t) (hB : ∀ m < s, ∀ q < 2, B m c q < t) :
    (prodE s A B a c p).VarsLt t :=
  varsLt_range_sum fun m hm => varsLt_cmulE (hA m hm 0 (by norm_num)) (hA m hm 1 (by norm_num))
    (hB m hm 0 (by norm_num)) (hB m hm 1 (by norm_num))

theorem mI_lt_q2 {s a c p : ℕ} (ha : a < s) (hc : c < s) (hp : p < 2) : mI s a c p < 2 * (s * s) :=
  mI_lt ha hc hp

theorem xI_lt {r a p : ℕ} (hr : r < P.n) (ha : a < P.s) (hp : p < 2) : P.xI r a p < P.nIn :=
  mI_lt hr ha hp

theorem varsLt_tE {j a c p : ℕ} (ha : a < P.s) (hc : c < P.s) : (P.tE j a c p).VarsLt (P.sb j) := by
  apply varsLt_range_sum
  intro r hr
  have h1 := P.xI_lt hr ha (show 0 < 2 by norm_num)
  have h2 := P.xI_lt hr ha (show 1 < 2 by norm_num)
  have h3 := P.xI_lt hr hc (show 0 < 2 by norm_num)
  have h4 := P.xI_lt hr hc (show 1 < 2 by norm_num)
  have hu : P.uIn j r < P.sb j := by unfold uIn sb; omega
  have hs : P.nIn ≤ P.sb j := by unfold sb; omega
  refine ⟨hu, ?_⟩
  unfold gramTerm
  split_ifs
  · exact ⟨⟨varsLt_var (by omega), varsLt_var (by omega)⟩,
      ⟨varsLt_var (by omega), varsLt_var (by omega)⟩⟩
  · exact ⟨⟨varsLt_var (by omega), varsLt_var (by omega)⟩,
      ⟨varsLt_var (by omega), varsLt_var (by omega)⟩⟩

theorem varsLt_eE {j z a c p : ℕ} (ha : a < P.s) (hc : c < P.s) (hp : p < 2) :
    (P.eE j z a c p).VarsLt (P.sb j + P.q2) := by
  have := mI_lt (n := P.s) ha hc hp
  refine ⟨trivial, trivial, ?_⟩
  show P.tI j a c p < P.sb j + P.q2
  unfold tI q2; omega

theorem eI_lt {j z a c p : ℕ} (hz : z < 2) (ha : a < P.s) (hc : c < P.s) (hp : p < 2) :
    P.eI j z a c p < P.sb j + P.oNA := by
  have := mI_lt (n := P.s) ha hc hp
  have hz' : (1 + z) * P.q2 ≤ 2 * P.q2 := Nat.mul_le_mul_right _ (by omega)
  unfold eI oNA q2 at *; omega

theorem nI_lt {j z k w a c p : ℕ} (hw : w < 2) (ha : a < P.s) (hc : c < P.s) (hp : p < 2) :
    P.nI j z k w a c p < P.sb j + P.oNA + z * (2 * (P.K * P.q2)) + (k - 1) * (2 * P.q2) +
      2 * P.q2 := by
  have := mI_lt (n := P.s) ha hc hp
  have hw' : w * P.q2 ≤ P.q2 := by
    have := Nat.mul_le_mul_right P.q2 (show w ≤ 1 by omega); simpa using this
  unfold nI q2 at *; omega

theorem varsLt_nE {j z k w a c p : ℕ} (hz : z < 2) (ha : a < P.s) (hc : c < P.s)
    (hp : p < 2) :
    (P.nE j z k w a c p).VarsLt
      (P.sb j + P.oNA + z * (2 * (P.K * P.q2)) + (k - 1) * (2 * P.q2)) := by
  have hb : P.sb j + P.oNA ≤ P.sb j + P.oNA + z * (2 * (P.K * P.q2)) + (k - 1) * (2 * P.q2) := by
    omega
  unfold nE
  split_ifs with h1 h2 h3
  · apply varsLt_divE
    refine ⟨varsLt_prodE ?_ ?_, trivial⟩
    · intro m hm q hq; have := P.eI_lt (j := j) hz ha hm hq; omega
    · intro m hm q hq; have := P.eI_lt (j := j) hz hm hc hq; omega
  · apply varsLt_divE
    refine ⟨⟨trivial, ?_⟩, trivial⟩
    show P.eI j z a c p < _
    have := P.eI_lt (j := j) hz ha hc hp; omega
  · -- `k ≥ 2`: doubling `k - 1` lies just before
    have hk' : (k - 1 - 1) * (2 * P.q2) + 2 * P.q2 = (k - 1) * (2 * P.q2) := by
      rw [← Nat.succ_mul]; congr 1; omega
    refine varsLt_prodE ?_ ?_
    · intro m hm q hq; have := P.nI_lt (j := j) (z := z) (k := k - 1) (show 0 < 2 by norm_num) ha hm hq
      omega
    · intro m hm q hq; have := P.nI_lt (j := j) (z := z) (k := k - 1) (show 0 < 2 by norm_num) hm hc hq
      omega
  · have hk' : (k - 1 - 1) * (2 * P.q2) + 2 * P.q2 = (k - 1) * (2 * P.q2) := by
      rw [← Nat.succ_mul]; congr 1; omega
    refine ⟨?_, varsLt_prodE ?_ ?_⟩
    · show P.nI j z (k - 1) 1 a c p < _
      have := P.nI_lt (j := j) (z := z) (k := k - 1) (show 1 < 2 by norm_num) ha hc hp; omega
    · intro m hm q hq; have := P.nI_lt (j := j) (z := z) (k := k - 1) (show 0 < 2 by norm_num) ha hm hq
      omega
    · intro m hm q hq; have := P.nI_lt (j := j) (z := z) (k := k - 1) (show 1 < 2 by norm_num) hm hc hq
      omega

/-- The last doubling of each chain lies below `R̃²`. -/
theorem nI_last_lt {j z w a c p : ℕ} (hK : 1 ≤ P.K) (hz : z < 2) (hw : w < 2) (ha : a < P.s)
    (hc : c < P.s) (hp : p < 2) : P.nI j z P.K w a c p < P.sb j + P.oR2 := by
  have h := P.nI_lt (j := j) (z := z) (k := P.K) hw ha hc hp
  have h1 : z * (2 * (P.K * P.q2)) ≤ 2 * (P.K * P.q2) := by
    have := Nat.mul_le_mul_right (2 * (P.K * P.q2)) (show z ≤ 1 by omega); simpa using this
  have h2 : (P.K - 1) * (2 * P.q2) + 2 * P.q2 = 2 * (P.K * P.q2) := by
    rw [← Nat.succ_mul, show (P.K - 1).succ = P.K by omega]; ring
  unfold oR2 oNA at *; omega

theorem varsLt_r2E {j a c p : ℕ} (hK : 1 ≤ P.K) (ha : a < P.s) (hc : c < P.s) :
    (P.r2E j a c p).VarsLt (P.sb j + P.oR2) :=
  varsLt_prodE (fun m hm q hq => P.nI_last_lt hK (by norm_num) (by norm_num) ha hm hq)
    (fun m hm q hq => P.nI_last_lt hK (by norm_num) (by norm_num) hm hc hq)

theorem oB_eq : P.oB = P.oR2 + P.q2 := by unfold oB oR2; ring

theorem varsLt_bE {j : ℕ} (hK : 1 ≤ P.K) : (P.bE j).VarsLt (P.sb j + P.oB) := by
  have h := P.oB_eq
  refine ⟨varsLt_range_sum fun a ha => varsLt_var ?_, varsLt_range_sum fun a ha => varsLt_var ?_⟩
  · have := P.nI_last_lt (j := j) hK (show 0 < 2 by norm_num) (show 1 < 2 by norm_num) ha ha
      (show 0 < 2 by norm_num); omega
  · have := P.nI_last_lt (j := j) hK (show 1 < 2 by norm_num) (show 1 < 2 by norm_num) ha ha
      (show 0 < 2 by norm_num); omega

theorem mOf_lt {j z a c p : ℕ} (hK : 1 ≤ P.K) (ha : a < P.s) (hc : c < P.s)
    (hp : p < 2) : P.mOf j z a c p < P.sb j + P.oB := by
  have h := P.oB_eq
  unfold mOf
  split_ifs
  · have := P.nI_last_lt (j := j) hK (show 1 < 2 by norm_num) (show 1 < 2 by norm_num) ha hc hp
    omega
  · have := mI_lt (n := P.s) ha hc hp
    unfold r2I q2 at *; omega

theorem varsLt_wE {j z r a p : ℕ} (hK : 1 ≤ P.K) (hr : r < P.n) (ha : a < P.s) :
    (P.wE j z r a p).VarsLt (P.sb j + P.oB) := by
  apply varsLt_range_sum
  intro c hc
  have m0 := P.mOf_lt (j := j) (z := z) hK ha hc (show 0 < 2 by norm_num)
  have m1 := P.mOf_lt (j := j) (z := z) hK ha hc (show 1 < 2 by norm_num)
  have x0 := P.xI_lt hr hc (show 0 < 2 by norm_num)
  have x1 := P.xI_lt hr hc (show 1 < 2 by norm_num)
  have hs : P.nIn ≤ P.sb j := by unfold sb; omega
  unfold wTerm
  split_ifs
  · exact ⟨⟨varsLt_var m0, varsLt_var (by omega)⟩, ⟨varsLt_var m1, varsLt_var (by omega)⟩⟩
  · exact ⟨⟨varsLt_var m1, varsLt_var (by omega)⟩, ⟨varsLt_var m0, varsLt_var (by omega)⟩⟩

theorem oQ_eq (z : ℕ) : (if z = 0 then P.oQ1 else P.oQ2) = (if z = 0 then P.oW1 else P.oW2) + P.nIn := by
  split_ifs <;> rfl

theorem wI_lt {j z r a p : ℕ} (hr : r < P.n) (ha : a < P.s) (hp : p < 2) :
    P.wI j z r a p < P.sb j + (if z = 0 then P.oQ1 else P.oQ2) := by
  have := P.xI_lt hr ha hp
  rw [P.oQ_eq]
  unfold wI xI at *; omega

theorem varsLt_qE {j z r : ℕ} (hr : r < P.n) :
    (P.qE j z r).VarsLt (P.sb j + (if z = 0 then P.oQ1 else P.oQ2)) := by
  apply varsLt_range_sum
  intro a ha
  have x0 := P.xI_lt hr ha (show 0 < 2 by norm_num)
  have x1 := P.xI_lt hr ha (show 1 < 2 by norm_num)
  have w0 := P.wI_lt (j := j) (z := z) hr ha (show 0 < 2 by norm_num)
  have w1 := P.wI_lt (j := j) (z := z) hr ha (show 1 < 2 by norm_num)
  have hs : P.nIn ≤ P.sb j := by unfold sb; omega
  exact ⟨⟨varsLt_var (by omega), varsLt_var w0⟩, ⟨varsLt_var (by omega), varsLt_var w1⟩⟩

theorem qI_lt {j z r : ℕ} (hr : r < P.n) : P.qI j z r < P.sb j + P.oAcc := by
  unfold qI
  split_ifs <;> unfold oAcc oQ2 oW2 at * <;> omega

theorem varsLt_accE {j r : ℕ} (hr : r < P.n) : (P.accE j r).VarsLt (P.sb j + P.oAcc) := by
  have hu : P.uIn j r < P.sb j := by unfold uIn sb; omega
  have hb : P.bI j < P.sb j + P.oAcc := by unfold bI oAcc oQ2 oW2 oQ1 oW1; omega
  have q0 := P.qI_lt (j := j) (z := 0) hr
  have q1 := P.qI_lt (j := j) (z := 1) hr
  refine ⟨⟨trivial, varsLt_var (by omega)⟩, varsLt_geZ ?_⟩
  exact ⟨⟨⟨trivial, varsLt_var hb⟩, ⟨trivial, ⟨varsLt_var hb, varsLt_var q0⟩, varsLt_var q1⟩⟩,
    trivial⟩

theorem varsLt_hE {j r : ℕ} (hr : r < P.n) : (P.hE j r).VarsLt (P.sb j + P.oH) := by
  have ha : ∀ r' ≤ r, P.accI j r' < P.sb j + P.oH := fun r' hr' => by unfold accI oH; omega
  refine ⟨varsLt_var (ha r le_rfl), varsLt_geZ ⟨trivial, ?_⟩⟩
  exact varsLt_range_sum fun r' hr' => varsLt_var (ha r' (by omega))

theorem hI_lt {j r : ℕ} (hr : r < P.n) : P.hI j r < P.sb j + P.oIdx := by
  unfold hI oIdx; omega

theorem varsLt_idxE {j : ℕ} : (P.idxE j).VarsLt (P.sb j + P.oIdx) :=
  varsLt_range_sum fun r hr => ⟨trivial, varsLt_var (P.hI_lt (List.mem_range.1 (by simpa using hr)))⟩

theorem varsLt_uE {j r : ℕ} (hr : r < P.n) : (P.uE j r).VarsLt (P.sb j + P.oU) := by
  have hu : P.uIn j r < P.sb j := by unfold uIn sb; omega
  have hh := P.hI_lt (j := j) hr
  exact ⟨varsLt_var (by omega), varsLt_var (by unfold oU; omega)⟩

theorem hI_lt_end {j r : ℕ} (hj : j < P.s) (hr : r < P.n) :
    P.hI j r < P.nIn + P.n + P.s * P.SZ := by
  have h1 : (j + 1) * P.SZ ≤ P.s * P.SZ := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at h1
  unfold hI sb SZ oU oIdx at *; omega

theorem varsLt_dE {r : ℕ} (hr : r < P.n) : (P.dE r).VarsLt (P.nIn + P.n + P.s * P.SZ) := by
  have hu : ∀ r' ≤ r, P.uIn P.s r' < P.nIn + P.n + P.s * P.SZ := fun r' hr' => by
    unfold uIn; omega
  refine ⟨⟨varsLt_var (hu r le_rfl), trivial, varsLt_range_sum fun j hj => ⟨trivial,
    varsLt_var (P.hI_lt_end hj hr)⟩⟩, ⟨⟨trivial, varsLt_var (hu r le_rfl)⟩,
    varsLt_range_sum fun r' hr' => ⟨trivial, varsLt_var (hu r' (by omega))⟩⟩⟩

/-- **Every expression of a step reads only earlier variables.** -/
theorem stepE_vars {j o : ℕ} (hK : 1 ≤ P.K) (ho : o < P.SZ) :
    (P.stepE j o).VarsLt (P.sb j + o) := by
  refine P.stepE_cases (fun o e => e.VarsLt (P.sb j + o)) j ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ o ho
  · intro a c p ha hc hp
    exact VarsLt.mono (by omega) (P.varsLt_tE ha hc)
  · intro z a c p hz ha hc hp
    have : P.q2 ≤ (1 + z) * P.q2 := by rw [add_mul, one_mul]; omega
    exact VarsLt.mono (by omega) (P.varsLt_eE (j := j) (z := z) ha hc hp)
  · intro z k w a c p hz hk1 hk hw ha hc hp
    exact VarsLt.mono (by omega) (P.varsLt_nE (j := j) (k := k) (w := w) hz ha hc hp)
  · intro a c p ha hc hp
    exact VarsLt.mono (by omega) (P.varsLt_r2E hK ha hc)
  · exact P.varsLt_bE hK
  · intro z r a p hz hr ha hp
    have : P.oB ≤ (if z = 0 then P.oW1 else P.oW2) := by
      split_ifs
      · unfold oW1; omega
      · unfold oW2 oQ1 oW1; omega
    exact VarsLt.mono (by omega) (P.varsLt_wE (z := z) hK hr ha)
  · intro z r hz hr
    exact VarsLt.mono (by omega) (P.varsLt_qE hr)
  · intro r hr
    exact VarsLt.mono (by omega) (P.varsLt_accE hr)
  · intro r hr
    exact VarsLt.mono (by omega) (P.varsLt_hE hr)
  · exact P.varsLt_idxE
  · intro r hr
    exact VarsLt.mono (by omega) (P.varsLt_uE hr)

/-- **Every expression of the program reads only earlier variables.** -/
theorem exprAt_vars (hK : 1 ≤ P.K) : ∀ u < P.total, (P.exprAt u).VarsLt (P.nIn + u) := by
  refine P.exprAt_cases (fun u e => e.VarsLt (P.nIn + u)) ?_ ?_ ?_
  · intro r _; trivial
  · intro j o hj ho
    have := P.stepE_vars (j := j) hK ho
    unfold sb at this
    exact VarsLt.mono (by omega) this
  · intro r hr
    exact VarsLt.mono (by omega) (P.varsLt_dE hr)

theorem prog_ok (hK : 1 ≤ P.K) : LetsOK P.prog P.nIn := by
  intro j hj
  rw [P.prog_get j hj]
  exact P.exprAt_vars hK j (by rw [prog_length] at hj; exact hj)

end Par

end SelC

end LinearQuerySynthesis
