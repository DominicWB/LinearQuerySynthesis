import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aSub
--

set_option autoImplicit false

/-!
Core word-gadget twins (`twin_rangeC_core`, `twin_repC_core`, `twin_sarWC_core`, `twin_natGC_core`,
`sim_pow2C_core`): explicit programs with constant `500` and streamlined preconditions.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace B1a

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- `d := x ∘ y` on natural values, with the result given. -/
theorem Step.opN {Z W d res : ℕ} (o : Op) {x y : Arg} {x0 y0 : ℕ} {s : St} (hd : d < 2 ^ (Z + 1))
    (hx : x.cost s ≤ 2 * (Z + 1) + 1) (hy : y.cost s ≤ 2 * (Z + 1) + 1) (hxv : x.val s = x0) (hyv : y.val s = y0)
    (hx0 : x0 < 2 ^ (Z + 1)) (hy0 : y0 < 2 ^ (Z + 1)) (hres : o.app (x0 : ℤ) (y0 : ℤ) = (res : ℤ))
    (hr : res < 2 ^ (Z + 1)) :
    ∃ s', Step (.ins (.op o (.reg d) x y)) s s' (U (Z + 1) W) ∧ s'.reg d = (res : ℤ) ∧ s'.arr = s.arr ∧
      s'.out = s.out ∧ ∀ r, r ≠ d → s'.reg r = s.reg r := by
  have := Step.op (W := W) (d := d) o (x := x) (y := y) (s := s) hd hx hy (by rw [hxv]; simpa using hx0)
    (by rw [hyv]; simpa using hy0) (by rw [hxv, hyv, hres]; simpa using hr)
  rw [hxv, hyv, hres] at this
  exact this.setR

theorem creg {Z r x0 : ℕ} {s : St} (hr : r < 2 ^ (Z + 1)) (hx : s.reg r = x0) (hx0 : x0 < 2 ^ (Z + 1)) :
    (Arg.reg r).cost s ≤ 2 * (Z + 1) + 1 := cost_reg hr (by rw [hx]; simpa using hx0)

theorem cimm {Z k : ℕ} {s : St} (hk : k < 2 ^ (Z + 1)) : (Arg.imm (k : ℤ)).cost s ≤ 2 * (Z + 1) + 1 :=
  cost_imm (natAbs_lit k hk)

theorem cond_ne {s : St} {r x : ℕ} (h : s.reg r = (x : ℤ)) (hx : x ≠ 0) : (Arg.reg r).val s ≠ 0 := by
  simp only [Arg.val, h]; omega

theorem cond_eq {s : St} {r x : ℕ} (h : s.reg r = (x : ℤ)) (hx : x = 0) : ¬ (Arg.reg r).val s ≠ 0 := by
  simp only [Arg.val, h]; omega

/-! ### A progression at `o` -/

theorem progW_twin {Z b a v x0 o m d x n : ℕ} {s s2 : St} {T : ℕ} {P : Prog} (ws : List ℕ)
    (hbn : b + 16 < 2 ^ (Z + 1)) (hst : Step P s s2 T) (hlow : ∀ r ≤ b, s2.reg r = s.reg r)
    (ha : s2.arr = s.arr) (ho : s2.out = s.out) (h14 : s2.reg (b + 14) = o) (hx : s2.reg x = x0)
    (hn : s2.reg n = m) (hxb : b < x) (hx14 : x ≠ b + 14) (hxn : x < 2 ^ (Z + 1)) (hnn : n < 2 ^ (Z + 1))
    (hom : o + m < 2 ^ Z) (hxv : x0 + d * m + d < 2 ^ (Z + 1)) (hwl : ws.length = m)
    (hw : ∀ j < m, ws.getD j 0 = x0 + d * j) :
    ((Prog.seq P (apW 1 (b + 14) x n d)).run s).val.out = s.out ∧
      Word ((Prog.seq P (apW 1 (b + 14) x n d)).run s).val o ws ∧
      ((Prog.seq P (apW 1 (b + 14) x n d)).run s).val.reg b = s.reg b ∧
      Keeps b a o ws.length s ((Prog.seq P (apW 1 (b + 14) x n d)).run s).val ∧
      ((Prog.seq P (apW 1 (b + 14) x n d)).run s).cost ≤
        T + (2 * (Z + 1) + 2 + m * (cB (Z + 1) + 3 * U (Z + 1) v)) := by
  obtain ⟨⟨p1, p2, p3, p4, p5, p6⟩, pc⟩ := apW_spec (Z := Z) (W := v) (A := 1) (p := b + 14) (x := x)
    (n := n) (d := d) (p0 := o) (x0 := x0) (m := m) (s := s2) h14 hx hn (Ne.symm hx14) (by omega) (by omega) hxn
    hnn hom hxv
  have st := hst.seq (⟨rfl, pc⟩ : Step (apW 1 (b + 14) x n d) s2 _ _)
  refine ⟨by rw [st.1, p3, ho], fun j hj => ?_, ?_, ⟨fun r hr => ?_, fun A _ hA1 => ?_, fun t ht => ?_⟩, st.2⟩
  · rw [hwl] at hj
    rw [st.1, p6, ite_eq_left (by omega), hw j hj, Nat.add_sub_cancel_left]
  · rw [st.1, p4 _ (by omega) (by omega), hlow _ le_rfl]
  · rw [st.1, p4 _ (by omega) (by omega), hlow _ (by omega)]
  · rw [st.1, p5 A hA1, ha]
  · rw [hwl] at ht
    rw [st.1, p6, ite_eq_right (by omega), ha]

/-- The final count of a progression twin. -/
theorem fin_lin {n D U' c0 cB1 T : ℕ} (hU : U' ≤ 5 * D) (hcB : cB1 ≤ 4 * D) (hT : T ≤ 19 * D)
    (hc : c0 ≤ T + (D + n * (cB1 + 3 * U'))) : c0 ≤ 500 * (n + 1) * D := by
  have m1 : n * (cB1 + 3 * U') ≤ n * (19 * D) := Nat.mul_le_mul_left _ (by omega)
  have e1 : n * (19 * D) = 19 * (n * D) := by ring
  have e4 : 500 * (n + 1) * D = 500 * (n * D) + 500 * D := by ring
  omega

/-- **`rangeC`**: `u + i` at `o`. -/
def rangeP (b : ℕ) : Prog :=
  .seq (.seq (.ins (.mov (.reg (b + 15)) (.reg (b + 1)))) (.ins (.mov (.reg (b + 14)) (.reg (b + 3)))))
    (apW 1 (b + 14) (b + 15) (b + 2) 1)

/-- **`repC`**: `x` at `o`, `m` times. -/
def repP (b : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 14)) (.reg (b + 3)))) (apW 1 (b + 14) (b + 2) (b + 1) 0)

/-- **`twin_rangeC_core`**: machine twin for `rangeC u m` (`8 ≤ b`, `2 ≤ a`, `b + a, u + m, o + m < 2^Z`), with constant `500`. -/
theorem twin_rangeC_core : ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v u m o : ℕ), b + a < 2 ^ Z → u + m < 2 ^ Z → o + m < 2 ^ Z →
      Twin Z b a v (fun s => s.reg (b + 1) = u ∧ s.reg (b + 2) = m ∧ s.reg (b + 3) = o)
        (rangeP b) (rangeC u m) (fun _ => []) o id (500 * (m + 1) * (v + cB Z)) := by
  intro b a hb8 ha2 Z v u m o hba hum hom e kr B tab s ⟨_, h1, h2, h3⟩
  obtain ⟨hZ4, hbn⟩ := fourZ hb8 ha2 hba
  have hP := pow_succ' Z
  obtain ⟨s1, t1, v1, a1, o1, f1⟩ := Step.movR (Z := Z) (W := v) (d := b + 15) (x := b + 1) (s := s) (by omega)
    (by omega) h1 (by omega)
  obtain ⟨s2, t2, v2, a2, o2, f2⟩ := Step.movR (Z := Z) (W := v) (d := b + 14) (x := b + 3) (s := s1) (by omega)
    (by omega) (by rw [f1 _ (by omega), h3]) (by omega)
  obtain ⟨q1, q2, q3, q4, q5⟩ := progW_twin (Z := Z) (a := a) (v := v) (x0 := u) (o := o) (m := m) (d := 1)
    (x := b + 15) (n := b + 2) (s := s) (s2 := s2) (P := .seq (.ins (.mov (.reg (b + 15)) (.reg (b + 1))))
      (.ins (.mov (.reg (b + 14)) (.reg (b + 3))))) (List.range' u m) hbn (t1.seq t2)
    (fun r hr => by rw [f2 r (by omega), f1 r (by omega)]) (by rw [a2, a1]) (by rw [o2, o1]) v2
    (by rw [f2 _ (by omega), v1]) (by rw [f2 _ (by omega), f1 _ (by omega), h2]) (by omega) (by omega) (by omega)
    (by omega) hom (by omega) (by simp) (fun j hj => by rw [getD_range' u m j hj, one_mul])
  refine ⟨⟨by rw [rangeP, q1, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil, List.append_nil], by rw [rangeP, id, rangeC_val]; exact q2,
    by rw [rangeP, q3]; simp, by rw [rangeP, id, rangeC_val]; exact q4⟩, ?_⟩
  have hU := U_le v (Z := Z) (by omega)
  have hcB := cB_succ_le (Z := Z) (by omega)
  have hz := Z_le_cB Z
  have hf := fin_lin (n := m) (D := v + cB Z) (U' := U (Z + 1) v) (cB1 := cB (Z + 1))
    (T := U (Z + 1) v + U (Z + 1) v) (c0 := ((rangeP b).run s).cost) hU (by omega) (by omega) (q5.trans (by omega))
  show _ ≤ _ + 500 * (m + 1) * (v + cB Z)
  exact hf.trans (Nat.le_add_left _ _)

/-- **`twin_repC_core`**: machine twin for `repC m x` under `b + a < 2^Z`, `x < 2^Z`, `o + m < 2^Z` (no separate `m < 2^Z` hypothesis needed), with constant `500`. -/
theorem twin_repC_core : ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v m x o : ℕ), b + a < 2 ^ Z → x < 2 ^ Z → o + m < 2 ^ Z →
      Twin Z b a v (fun s => s.reg (b + 1) = m ∧ s.reg (b + 2) = x ∧ s.reg (b + 3) = o)
        (repP b) (repC m x) (fun _ => []) o id (500 * (m + 1) * (v + cB Z)) := by
  intro b a hb8 ha2 Z v m x o hba hx hom e kr B tab s ⟨_, h1, h2, h3⟩
  obtain ⟨hZ4, hbn⟩ := fourZ hb8 ha2 hba
  have hP := pow_succ' Z
  obtain ⟨s1, t1, v1, a1, o1, f1⟩ := Step.movR (Z := Z) (W := v) (d := b + 14) (x := b + 3) (s := s) (by omega)
    (by omega) h3 (by omega)
  obtain ⟨q1, q2, q3, q4, q5⟩ := progW_twin (Z := Z) (a := a) (v := v) (x0 := x) (o := o) (m := m) (d := 0)
    (x := b + 2) (n := b + 1) (s := s) (s2 := s1) (P := .ins (.mov (.reg (b + 14)) (.reg (b + 3))))
    (List.replicate m x) hbn t1 (fun r hr => f1 r (by omega)) a1 o1 v1 (by rw [f1 _ (by omega), h2])
    (by rw [f1 _ (by omega), h1]) (by omega) (by omega) (by omega) (by omega) hom (by omega) (by simp)
    (fun j hj => by rw [List.getD_replicate _ hj, zero_mul, add_zero])
  refine ⟨⟨by rw [repP, q1, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil, List.append_nil], by rw [repP, id, repC_val]; exact q2,
    by rw [repP, q3]; simp, by rw [repP, id, repC_val]; exact q4⟩, ?_⟩
  have hU := U_le v (Z := Z) (by omega)
  have hcB := cB_succ_le (Z := Z) (by omega)
  have hz := Z_le_cB Z
  have hf := fin_lin (n := m) (D := v + cB Z) (U' := U (Z + 1) v) (cB1 := cB (Z + 1))
    (T := U (Z + 1) v) (c0 := ((repP b).run s).cost) hU (by omega) (by omega) (q5.trans (by omega))
  show _ ≤ _ + 500 * (m + 1) * (v + cB Z)
  exact hf.trans (Nat.le_add_left _ _)

/-! ### The arithmetic shift -/

/-- **`sarWC`**: `m' = min c len` in `b + 7`; copy `as[m' ..]` to `o`, then `m'` copies of the top wire. -/
def sarP (b : ℕ) : Prog :=
  .seq (.ins (.op .lt (.reg (b + 6)) (.reg (b + 1)) (.reg (b + 2))))
  (.seq (.ite (.reg (b + 6)) (.ins (.mov (.reg (b + 7)) (.reg (b + 1)))) (.ins (.mov (.reg (b + 7)) (.reg (b + 2)))))
  (.seq (.ins (.op .sub (.reg (b + 8)) (.reg (b + 2)) (.reg (b + 7))))
  (.seq (.ins (.op .add (.reg (b + 9)) (.reg (b + 3)) (.reg (b + 7))))
  (.seq (.ins (.op .lt (.reg (b + 10)) (.imm 0) (.reg (b + 2))))
  (.seq (.ite (.reg (b + 10))
      (.seq (.ins (.op .add (.reg (b + 12)) (.reg (b + 3)) (.reg (b + 2))))
        (.seq (.ins (.op .sub (.reg (b + 12)) (.reg (b + 12)) (.imm 1))) (.ins (.mov (.reg (b + 11)) (.idx 1 (b + 12))))))
      (.ins (.mov (.reg (b + 11)) (.imm 0))))
  (.seq (.ins (.mov (.reg (b + 13)) (.reg (b + 4))))
  (.seq (cpW (b + 13) (b + 9) (b + 14) (b + 8))
        (apW 1 (b + 13) (b + 11) (b + 7) 0))))))))

theorem getD_drop' (l : List ℕ) (m j : ℕ) : (l.drop m).getD j 0 = l.getD (m + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem topW_lt {Z : ℕ} (as : List ℕ) (has : ∀ x ∈ as, x < 2 ^ Z) : topW as < 2 ^ Z := by
  rcases as with _ | ⟨x, xs⟩
  · show (0 : ℕ) < 2 ^ Z
    exact pow_pos (by norm_num) Z
  · unfold topW
    rw [List.getD_eq_getElem _ _ (by simp)]
    exact has _ (List.getElem_mem _)

theorem topW_nil' (as : List ℕ) (h : as.length = 0) : topW as = 0 := by
  cases as with
  | nil => rfl
  | cons x xs => simp at h

/-- The final count of the shift. -/
theorem fin_sar {n m' D U' cB1 T c0 : ℕ} (hm : m' ≤ n) (hU : U' ≤ 5 * D) (hcB : cB1 ≤ 4 * D) (hT : T ≤ 67 * D)
    (hc : c0 ≤ T + ((n - m') * (cB1 + 4 * U') + m' * (cB1 + 3 * U'))) : c0 ≤ 500 * (n + 1) * D := by
  have m1 : m' * (cB1 + 3 * U') ≤ m' * (cB1 + 4 * U') := Nat.mul_le_mul_left _ (by omega)
  have m2 : (n - m') * (cB1 + 4 * U') + m' * (cB1 + 4 * U') = n * (cB1 + 4 * U') := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hm]
  have m3 : n * (cB1 + 4 * U') ≤ n * (24 * D) := Nat.mul_le_mul_left _ (by omega)
  have e1 : n * (24 * D) = 24 * (n * D) := by ring
  have e4 : 500 * (n + 1) * D = 500 * (n * D) + 500 * D := by ring
  omega

/-- **`twin_sarWC_core`**: machine twin for `sarWC` under `c < 2 ^ (Z + 1)` and `o + as.length < 2 ^ Z`, with constant `500`. -/
theorem twin_sarWC_core : ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v c oa o : ℕ) (as : List ℕ), b + a < 2 ^ Z → c < 2 ^ (Z + 1) → oa + as.length ≤ o →
      o + as.length < 2 ^ Z → (∀ x ∈ as, x < 2 ^ Z) →
      Twin Z b a v (fun s => s.reg (b + 1) = c ∧ s.reg (b + 2) = as.length ∧ s.reg (b + 3) = oa ∧
          s.reg (b + 4) = o ∧ Word s oa as)
        (sarP b) (sarWC as c) (fun _ => []) o id (500 * (as.length + 1) * (v + cB Z)) := by
  intro b a hb8 ha2 Z v c oa o as hba hc hoa hon has e kr B tab s ⟨_, h1, h2, h3, h4, hw⟩
  obtain ⟨hZ4, hbn⟩ := fourZ hb8 ha2 hba
  have hP := pow_succ' Z
  have hU0 : 2 * (Z + 1) + 2 ≤ U (Z + 1) v := by simp only [U]; omega
  obtain ⟨n, hn⟩ : ∃ n, as.length = n := ⟨_, rfl⟩
  rw [hn] at h2 hoa hon
  obtain ⟨m', hm'⟩ : ∃ m', m' = if c < n then c else n := ⟨_, rfl⟩
  have hm'n : m' ≤ n := by rw [hm']; split <;> omega
  have htop := topW_lt as has
  -- `b + 6 := c < n`
  obtain ⟨s1, t1, v1, a1, o1, f1⟩ := Step.opN (Z := Z) (W := v) (d := b + 6) (res := if c < n then 1 else 0) .lt
    (x := .reg (b + 1)) (y := .reg (b + 2)) (x0 := c) (y0 := n) (s := s) (by omega) (creg (by omega) h1 hc)
    (creg (by omega) h2 (by omega)) (by simp only [Arg.val, h1]) (by simp only [Arg.val, h2]) hc (by omega)
    (by simp only [Op.app]; split <;> split <;> omega) (by split <;> omega)
  -- `b + 7 := m'`
  have c6 : (Arg.reg (b + 6)).cost s1 ≤ U (Z + 1) v :=
    (creg (Z := Z) (by omega) v1 (by split <;> omega)).trans (by omega)
  obtain ⟨s2, t2, v2, a2, o2, f2⟩ : ∃ s2, Step (.ite (.reg (b + 6)) (.ins (.mov (.reg (b + 7)) (.reg (b + 1))))
      (.ins (.mov (.reg (b + 7)) (.reg (b + 2))))) s1 s2 (3 * U (Z + 1) v) ∧ s2.reg (b + 7) = (m' : ℤ) ∧
      s2.arr = s1.arr ∧ s2.out = s1.out ∧ ∀ r, r ≠ b + 7 → s2.reg r = s1.reg r := by
    by_cases hcn : c < n
    · obtain ⟨u, tu, vu, au, ou, fu⟩ := Step.movR (Z := Z) (W := v) (d := b + 7) (x := b + 1) (s := s1) (by omega)
        (by omega) (by rw [f1 _ (by omega), h1]) hc
      exact ⟨u, (Step.ite_pos (cond_ne v1 (by split <;> omega)) c6 tu).mono (by omega),
        by rw [vu, hm', ite_eq_left hcn], au, ou, fu⟩
    · obtain ⟨u, tu, vu, au, ou, fu⟩ := Step.movR (Z := Z) (W := v) (d := b + 7) (x := b + 2) (s := s1) (by omega)
        (by omega) (by rw [f1 _ (by omega), h2]) (by omega)
      exact ⟨u, (Step.ite_neg (cond_eq v1 (by split <;> omega)) c6 tu).mono (by omega),
        by rw [vu, hm', ite_eq_right hcn], au, ou, fu⟩
  -- `b + 8 := n - m'`, `b + 9 := oa + m'`
  obtain ⟨s3, t3, v3, a3, o3, f3⟩ := Step.opN (Z := Z) (W := v) (d := b + 8) (res := n - m') .sub
    (x := .reg (b + 2)) (y := .reg (b + 7)) (x0 := n) (y0 := m') (s := s2) (by omega)
    (creg (by omega) (by rw [f2 _ (by omega), f1 _ (by omega), h2]) (by omega))
    (creg (by omega) v2 (by omega)) (by simp only [Arg.val]; rw [f2 _ (by omega), f1 _ (by omega), h2])
    (by simp only [Arg.val, v2]) (by omega) (by omega) (by simp only [Op.app]; omega) (by omega)
  obtain ⟨s4, t4, v4, a4, o4, f4⟩ := Step.opN (Z := Z) (W := v) (d := b + 9) (res := oa + m') .add
    (x := .reg (b + 3)) (y := .reg (b + 7)) (x0 := oa) (y0 := m') (s := s3) (by omega)
    (creg (by omega) (by rw [f3 _ (by omega), f2 _ (by omega), f1 _ (by omega), h3]) (by omega))
    (creg (by omega) (by rw [f3 _ (by omega), v2]) (by omega))
    (by simp only [Arg.val]; rw [f3 _ (by omega), f2 _ (by omega), f1 _ (by omega), h3])
    (by simp only [Arg.val]; rw [f3 _ (by omega), v2]) (by omega) (by omega) (by simp only [Op.app]; omega)
    (by omega)
  have g4 : ∀ r, r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → r ≠ b + 9 → s4.reg r = s.reg r := fun r e6 e7 e8 e9 => by
    rw [f4 r e9, f3 r e8, f2 r e7, f1 r e6]
  -- `b + 10 := 0 < n`
  obtain ⟨s5, t5, v5, a5, o5, f5⟩ := Step.opN (Z := Z) (W := v) (d := b + 10) (res := if 0 < n then 1 else 0) .lt
    (x := .imm 0) (y := .reg (b + 2)) (x0 := 0) (y0 := n) (s := s4) (by omega) (cimm (Z := Z) (k := 0) (by omega))
    (creg (by omega) (by rw [g4 _ (by omega) (by omega) (by omega) (by omega), h2]) (by omega))
    (by simp [Arg.val]) (by simp only [Arg.val]; rw [g4 _ (by omega) (by omega) (by omega) (by omega), h2])
    (by omega) (by omega) (by simp only [Op.app]; split <;> split <;> omega) (by split <;> omega)
  have g5 : ∀ r, r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → r ≠ b + 9 → r ≠ b + 10 → s5.reg r = s.reg r :=
    fun r e6 e7 e8 e9 e10 => by rw [f5 r e10, g4 r e6 e7 e8 e9]
  -- `b + 11 := top`
  have c10 : (Arg.reg (b + 10)).cost s5 ≤ U (Z + 1) v :=
    (creg (Z := Z) (by omega) v5 (by split <;> omega)).trans (by omega)
  obtain ⟨s6, t6, v6, a6, o6, f6⟩ : ∃ s6, Step (.ite (.reg (b + 10))
      (.seq (.ins (.op .add (.reg (b + 12)) (.reg (b + 3)) (.reg (b + 2))))
        (.seq (.ins (.op .sub (.reg (b + 12)) (.reg (b + 12)) (.imm 1))) (.ins (.mov (.reg (b + 11)) (.idx 1 (b + 12))))))
      (.ins (.mov (.reg (b + 11)) (.imm 0)))) s5 s6 (5 * U (Z + 1) v) ∧ s6.reg (b + 11) = (topW as : ℤ) ∧
      s6.arr = s5.arr ∧ s6.out = s5.out ∧ ∀ r, r ≠ b + 11 → r ≠ b + 12 → s6.reg r = s5.reg r := by
    by_cases hn0 : 0 < n
    · obtain ⟨u1, tu1, vu1, au1, ou1, fu1⟩ := Step.opN (Z := Z) (W := v) (d := b + 12) (res := oa + n) .add
        (x := .reg (b + 3)) (y := .reg (b + 2)) (x0 := oa) (y0 := n) (s := s5) (by omega)
        (creg (by omega) (by rw [g5 _ (by omega) (by omega) (by omega) (by omega) (by omega), h3]) (by omega))
        (creg (by omega) (by rw [g5 _ (by omega) (by omega) (by omega) (by omega) (by omega), h2]) (by omega))
        (by simp only [Arg.val]; rw [g5 _ (by omega) (by omega) (by omega) (by omega) (by omega), h3])
        (by simp only [Arg.val]; rw [g5 _ (by omega) (by omega) (by omega) (by omega) (by omega), h2])
        (by omega) (by omega) (by simp only [Op.app]; omega) (by omega)
      obtain ⟨u2, tu2, vu2, au2, ou2, fu2⟩ := Step.opN (Z := Z) (W := v) (d := b + 12) (res := oa + n - 1) .sub
        (x := .reg (b + 12)) (y := .imm 1) (x0 := oa + n) (y0 := 1) (s := u1) (by omega) (creg (by omega) vu1 (by omega))
        (cimm (Z := Z) (k := 1) (by omega)) (by simp only [Arg.val, vu1]) (by simp [Arg.val]) (by omega) (by omega)
        (by simp only [Op.app]; omega) (by omega)
      have hcell : u2.arr 1 (oa + n - 1) = (topW as : ℤ) := by
        rw [au2, au1, a5, a4, a3, a2, a1]
        have := hw (n - 1) (by omega)
        rw [show oa + (n - 1) = oa + n - 1 by omega] at this
        rw [this, show topW as = as.getD (n - 1) 0 by rw [← hn]; rfl]
      obtain ⟨u3, tu3, vu3, au3, ou3, fu3⟩ := Step.load (Z := Z) (W := v) (d := b + 11) (A := 1) (p := b + 12)
        (s := u2) (by omega) (by omega) (by omega) vu2 (by omega) hcell htop
      refine ⟨u3, (Step.ite_pos (cond_ne v5 (by split <;> omega)) c10 (tu1.seq (tu2.seq tu3))).mono
        (by omega), vu3, by rw [au3, au2, au1], by rw [ou3, ou2, ou1], fun r e11 e12 => ?_⟩
      rw [fu3 r e11, fu2 r e12, fu1 r e12]
    · obtain ⟨u, tu, vu, au, ou, fu⟩ := Step.movI (Z := Z) (W := v) (d := b + 11) (k0 := 0) (s := s5) (by omega)
        (by omega)
      exact ⟨u, (Step.ite_neg (cond_eq v5 (by split <;> omega)) c10 tu).mono (by omega),
        by rw [vu, topW_nil' as (by omega)], au, ou, fun r e11 _ => fu r e11⟩
  -- `b + 13 := o`
  obtain ⟨s7, t7, v7, a7, o7, f7⟩ := Step.movR (Z := Z) (W := v) (d := b + 13) (x := b + 4) (s := s6) (by omega)
    (by omega) (by rw [f6 _ (by omega) (by omega), g5 _ (by omega) (by omega) (by omega) (by omega) (by omega), h4])
    (by omega)
  have g7 : ∀ r, r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → r ≠ b + 9 → r ≠ b + 10 → r ≠ b + 11 → r ≠ b + 12 →
      r ≠ b + 13 → s7.reg r = s.reg r := fun r e6 e7 e8 e9 e10 e11 e12 e13 => by
    rw [f7 r e13, f6 r e11 e12, g5 r e6 e7 e8 e9 e10]
  have ar7 : s7.arr = s.arr := by rw [a7, a6, a5, a4, a3, a2, a1]
  -- the copy
  obtain ⟨⟨c1, c2, c3, c4, c5, c6'⟩, cc⟩ := cpW_spec (Z := Z) (W := v) (p := b + 13) (q := b + 9) (t := b + 14)
    (n := b + 8) (p0 := o) (q0 := oa + m') (m := n - m') (s := s7) v7
    (by rw [f7 _ (by omega), f6 _ (by omega) (by omega), f5 _ (by omega), v4])
    (by rw [f7 _ (by omega), f6 _ (by omega) (by omega), f5 _ (by omega), f4 _ (by omega), v3])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i hi => ⟨as.getD (m' + i) 0,
      by rw [ar7, show oa + m' + i = oa + (m' + i) by omega, hw _ (by omega)],
      by rw [List.getD_eq_getElem _ _ (by omega)]; exact has _ (List.getElem_mem _)⟩)
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = ((cpW (b + 13) (b + 9) (b + 14) (b + 8)).run s7).val := ⟨_, rfl⟩
  rw [← hs8] at c1 c2 c3 c4 c5 c6'
  have t8 : Step (cpW (b + 13) (b + 9) (b + 14) (b + 8)) s7 s8 _ := ⟨hs8.symm, cc⟩
  -- the fill
  obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, dc⟩ := apW_spec (Z := Z) (W := v) (A := 1) (p := b + 13) (x := b + 11)
    (n := b + 7) (d := 0) (p0 := o + (n - m')) (x0 := topW as) (m := m') (s := s8) c1
    (by rw [c4 _ (by omega) (by omega) (by omega), f7 _ (by omega), v6])
    (by rw [c4 _ (by omega) (by omega) (by omega), f7 _ (by omega), f6 _ (by omega) (by omega), f5 _ (by omega),
      f4 _ (by omega), f3 _ (by omega), v2])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = ((apW 1 (b + 13) (b + 11) (b + 7) 0).run s8).val := ⟨_, rfl⟩
  rw [← hs9] at d1 d2 d3 d4 d5 d6
  have t9 : Step (apW 1 (b + 13) (b + 11) (b + 7) 0) s8 s9 _ := ⟨hs9.symm, dc⟩
  have st : Step (sarP b) s s9 _ := t1.seq (t2.seq (t3.seq (t4.seq (t5.seq (t6.seq (t7.seq (t8.seq t9)))))))
  have hsar : (sarWC as c).val = as.drop m' ++ List.replicate m' (topW as) := by
    rw [sarWC_val, sarW_eq, hn, ← hm']
  have hsl : (sarWC as c).val.length = n := by
    rw [hsar, List.length_append, List.length_drop, List.length_replicate]; omega
  have g9 : ∀ r, r < b → s9.reg r = s.reg r := fun r hr => by
    rw [d4 r (by omega) (by omega), c4 r (by omega) (by omega) (by omega),
      g7 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  refine ⟨⟨?_, fun j hj => ?_, ?_, ⟨fun r hr => ?_, fun A _ hA1 => ?_, fun t ht => ?_⟩⟩, ?_⟩
  · rw [st.1, d3, c3, o7, o6, o5, o4, o3, o2, o1, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil, List.append_nil]
  · rw [id, hsl] at hj
    rw [id, hsar, st.1, d6, c6', ar7]
    by_cases hj2 : j < n - m'
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), List.getD_append _ _ _ _ (by simp; omega), getD_drop',
        show oa + m' + (o + j - o) = oa + (m' + j) by omega, hw _ (by omega)]
    · rw [ite_eq_left (by omega), List.getD_append_right _ _ _ _ (by simp; omega),
        List.getD_replicate _ (by simp; omega)]
      simp
  · rw [st.1, d4 b (by omega) (by omega), c4 b (by omega) (by omega) (by omega),
      g7 b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp
  · rw [st.1, g9 r hr]
  · rw [st.1, d5 A hA1, c5 A hA1, ar7]
  · rw [id, hsl] at ht
    rw [st.1, d6, ite_eq_right (by omega), c6', ite_eq_right (by omega), ar7]
  · have hU := U_le v (Z := Z) (by omega)
    have hcB := cB_succ_le (Z := Z) (by omega)
    have hz := Z_le_cB Z
    have hf := fin_sar (n := n) (m' := m') (D := v + cB Z) (U' := U (Z + 1) v) (cB1 := cB (Z + 1))
      (T := 13 * U (Z + 1) v + 2 * (2 * (Z + 1) + 2)) (c0 := ((sarP b).run s).cost) hm'n hU (by omega) (by omega)
      (st.2.trans (by omega))
    rw [← hn] at hf
    show _ ≤ _ + 500 * (as.length + 1) * (v + cB Z)
    exact hf.trans (Nat.le_add_left _ _)

/-! ### The bits of a number -/

/-- One bit: `b + 9 := m mod 2`, its constant gate, `m := m / 2`. -/
def natBody (b : ℕ) : Prog :=
  .seq (.ins (.op .mod (.reg (b + 9)) (.reg (b + 2)) (.imm 2)))
    (.seq (gate0M b (b + 9)) (.ins (.op .div (.reg (b + 2)) (.reg (b + 2)) (.imm 2))))

/-- **`natGC`**: `W` times one bit. -/
def natP (b : ℕ) : Prog := .rep (.reg (b + 1)) (natBody b)

theorem iter_natB {Z b v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} (cst : ℕ) (hb8 : 8 ≤ b) (hbn : b + 16 < 2 ^ (Z + 1))
    (hZ : 3 ≤ Z) :
    ∀ (W : ℕ) (s : St) (k m : ℕ), ECtx Z s v kr B tab e → s.reg b = k → s.reg (b + 2) = m → m < 2 ^ Z →
      k + W < 2 ^ Z →
      (iter (natBody b).run cst W s).val.out = s.out ++ tapeOf e v kr B tab (natG W m) ∧
      (iter (natBody b).run cst W s).val.arr = s.arr ∧
      (iter (natBody b).run cst W s).val.reg b = ((k + W : ℕ) : ℤ) ∧
      (∀ r, r ≠ b → r ≠ b + 2 → r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → r ≠ b + 9 →
        (iter (natBody b).run cst W s).val.reg r = s.reg r) ∧
      (iter (natBody b).run cst W s).cost ≤ W * (cst + 7 * U (Z + 1) v)
  | 0, s, k, m, _, h0, _, _, _ => by
    refine ⟨by simp [iter, natG, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil], by simp [iter], by simp [iter, h0],
      fun r _ _ _ _ _ _ => by simp [iter], by simp [iter]⟩
  | W + 1, s, k, m, hc, h0, h2, hm, hk => by
    have hP := pow_succ' Z
    obtain ⟨s1, t1, v1, a1, o1, f1⟩ := Step.opN (Z := Z) (W := v) (d := b + 9) (res := m % 2) .mod
      (x := .reg (b + 2)) (y := .imm 2) (x0 := m) (y0 := 2) (s := s) (by omega) (creg (by omega) h2 (by omega))
      (cimm (Z := Z) (k := 2) (by omega)) (by simp only [Arg.val, h2]) (by simp [Arg.val]) (by omega) (by omega)
      (by simp only [Op.app]; norm_cast) (by omega)
    have c1 : ECtx Z s1 v kr B tab e := ECtx.frame hc (fun r hr => f1 r (by omega)) (by rw [a1])
    obtain ⟨s2, t2, o2, a2, g2, f2⟩ := gate0M_spec (b := b) (x := b + 9) (k := k) (c := m % 2) c1 hbn hZ v1
      (Nat.mod_lt _ (by norm_num)) (by omega) (by rw [f1 _ (by omega), h0]) (by omega)
    have h22 : s2.reg (b + 2) = m := by rw [f2 _ (by omega) (by omega) (by omega) (by omega), f1 _ (by omega), h2]
    obtain ⟨s3, t3, v3, a3, o3, f3⟩ := Step.opN (Z := Z) (W := v) (d := b + 2) (res := m / 2) .div
      (x := .reg (b + 2)) (y := .imm 2) (x0 := m) (y0 := 2) (s := s2) (by omega) (creg (by omega) h22 (by omega))
      (cimm (Z := Z) (k := 2) (by omega)) (by simp only [Arg.val, h22]) (by simp [Arg.val]) (by omega) (by omega)
      (by simp only [Op.app]; norm_cast) (by omega)
    have st : Step (natBody b) s s3 _ := t1.seq (t2.seq t3)
    have c3 : ECtx Z s3 v kr B tab e := ECtx.frame c1 (fun r hr => by
      rw [f3 r (by omega), f2 r (by omega) (by omega) (by omega) (by omega)]) (by rw [a3, a2])
    obtain ⟨i1, i2, i3, i4, i5⟩ := iter_natB cst hb8 hbn hZ W s3 (k + 1) (m / 2) c3 (by rw [f3 _ (by omega), g2])
      v3 (by omega) (by omega)
    refine ⟨?_, ?_, ?_, fun r e0 e2 e6 e7 e8 e9 => ?_, ?_⟩
    · rw [iter_succ_val, st.1, i1, o3, o2, o1, natG,
        tapeOf_cons e v kr B tab (Gt.const ((m % 2 : ℕ) : ZMod 2)) (natG W (m / 2)), List.append_assoc]
    · rw [iter_succ_val, st.1, i2, a3, a2, a1]
    · rw [iter_succ_val, st.1, i3]; congr 1; omega
    · rw [iter_succ_val, st.1, i4 r e0 e2 e6 e7 e8 e9, f3 r e2, f2 r e0 e6 e7 e8, f1 r e9]
    · rw [iter_succ_cost, Nat.succ_mul, st.1]
      have := st.2
      omega

/-- **`twin_natGC_core`**: machine twin for `natGC W m` under `b + a, m, k + (natGC W m).val.length < 2^Z`, with constant `500`. -/
theorem twin_natGC_core : ∀ b a, 8 ≤ b → 2 ≤ a →
    ∀ (Z v k W m : ℕ), b + a < 2 ^ Z → m < 2 ^ Z → k + (natGC W m).val.length < 2 ^ Z →
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = W ∧ s.reg (b + 2) = m)
        (natP b) (natGC W m) id 0 (fun _ => [])
        (500 * ((natGC W m).val.length + W + 1) * (v + cB Z)) := by
  intro b a hb8 ha2 Z v k W m hba hm hk e kr B tab s ⟨hctx, h0, h1, h2⟩
  obtain ⟨hZ4, hbn⟩ := fourZ hb8 ha2 hba
  have hP := pow_succ' Z
  have hlen : (natGC W m).val.length = W := by rw [natGC_val, natG_length]
  rw [hlen] at hk
  obtain ⟨r1, r2, r3⟩ := rep_iter (Y := Z + 1) (p := natBody b) (by omega) (by omega) h1 (by omega)
  obtain ⟨i1, i2, i3, i4, i5⟩ := iter_natB (cN W 1) hb8 hbn (by omega) W s k m hctx h0 h2 hm hk
  refine ⟨⟨?_, fun j hj => absurd hj (by simp), ?_, ⟨fun r hr => ?_, fun A _ _ => ?_, fun t _ => ?_⟩⟩, ?_⟩
  · rw [natP, r1, i1, id, natGC_val]
  · rw [natP, r1, i3, h0, id, natGC_val, natG_length, Nat.cast_add]
  · rw [natP, r1, i4 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  · rw [natP, r1, i2]
  · rw [natP, r1, i2]
  · have hU := U_le v (Z := Z) (by omega)
    have hcB := cB_succ_le (Z := Z) (by omega)
    have hz := Z_le_cB Z
    rw [hlen]
    have c := r2
    set D := v + cB Z
    have m1 : W * (cN W 1 + 7 * U (Z + 1) v) ≤ W * (39 * D) := Nat.mul_le_mul_left _ (by omega)
    have e1 : W * (39 * D) = 39 * (W * D) := by ring
    have e4 : 500 * (W + W + 1) * D = 1000 * (W * D) + 500 * D := by ring
    rw [natP]
    show _ ≤ _ + 500 * (W + W + 1) * D
    omega

/-! ### The power of two -/

theorem lt_two_pow' : ∀ n : ℕ, n < 2 ^ n := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.lt_two_pow_self', *]

/-- **`pow2C`**: `b + 2 := 1`, then `W` doublings. -/
def powP (b : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 2)) (.imm 1)))
    (.rep (.reg (b + 1)) (.ins (.op .mul (.reg (b + 2)) (.reg (b + 2)) (.imm 2))))

/-- **`sim_pow2C_core`**: simulation of `pow2C W` under `b + a < 2^Z` and `W < Z`, with constant `500`. -/
theorem sim_pow2C_core : ∀ b a, 8 ≤ b → 2 ≤ a → ∀ (Z W : ℕ), b + a < 2 ^ Z → W < Z →
    Sim (fun s => s.reg (b + 1) = W) (powP b) (pow2C W)
      (fun x s s' => s'.reg (b + 2) = x ∧ Keeps b a 0 0 s s') (fun _ => 500 * (W + 1) * cB Z) := by
  intro b a hb8 ha2 Z W hba hW s h1
  obtain ⟨hZ4, hbn⟩ := fourZ hb8 ha2 hba
  have hP := pow_succ' Z
  have hWZ : 2 ^ (W + 1) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hW
  have hWp : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [pow_succ]; ring
  have hW2 := lt_two_pow' W
  obtain ⟨s1, t1, v1, a1, o1, f1⟩ := Step.movI (Z := Z) (W := 0) (d := b + 2) (k0 := 1) (s := s) (by omega)
    (by omega)
  obtain ⟨⟨rv, ra, rf⟩, rc⟩ := rep_inv (Y := Z + 1) (r := b + 1) (m := W) (T := U (Z + 1) 0)
    (p := .ins (.op .mul (.reg (b + 2)) (.reg (b + 2)) (.imm 2))) (s := s1)
    (fun i t => t.reg (b + 2) = ((2 ^ i : ℕ) : ℤ) ∧ t.arr = s.arr ∧ ∀ r, r ≠ b + 2 → t.reg r = s.reg r)
    (by omega) (by omega) (by rw [f1 _ (by omega), h1]) (by omega) ⟨by rw [v1, pow_zero], a1, f1⟩ (by
      intro i t hi ⟨ti, ta, tf⟩
      have h2i : 2 ^ (i + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hi
      have hpi : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
      obtain ⟨u, tu, vu, au, ou, fu⟩ := Step.opN (Z := Z) (W := 0) (d := b + 2) (res := 2 ^ (i + 1)) .mul
        (x := .reg (b + 2)) (y := .imm 2) (x0 := 2 ^ i) (y0 := 2) (s := t) (by omega) (creg (by omega) ti (by omega))
        (cimm (Z := Z) (k := 2) (by omega)) (by simp only [Arg.val, ti]) (by simp [Arg.val]) (by omega) (by omega)
        (by simp only [Op.app]; push_cast; ring) (by omega)
      rw [tu.1]
      exact ⟨⟨vu, au.trans ta, fun r hr => (fu r hr).trans (tf r hr)⟩, tu.2⟩)
  have st : Step (powP b) s _ _ := t1.seq (⟨rfl, rc⟩ : Step (.rep (.reg (b + 1))
    (.ins (.op .mul (.reg (b + 2)) (.reg (b + 2)) (.imm 2)))) s1 _ _)
  refine ⟨⟨?_, fun j hj => ?_, fun A _ _ => ?_, fun t _ => ?_⟩, ?_⟩
  · rw [st.1, rv, pow2C_val]
  · rw [st.1, rf j (by omega)]
  · rw [st.1, ra]
  · rw [st.1, ra]
  · have hU := U_le 0 (Z := Z) (by omega)
    have hcB := cB_succ_le (Z := Z) (by omega)
    have hz := Z_le_cB Z
    have c := st.2
    have m1 : W * (cB (Z + 1) + U (Z + 1) 0) ≤ W * (9 * cB Z) := Nat.mul_le_mul_left _ (by omega)
    have e1 : W * (9 * cB Z) = 9 * (W * cB Z) := by ring
    have e4 : 500 * (W + 1) * cB Z = 500 * (W * cB Z) + 500 * cB Z := by ring
    show _ ≤ _ + 500 * (W + 1) * cB Z
    omega

end B1a

end IBC

end LinearQuerySynthesis
