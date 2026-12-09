import LinearQuerySynthesis.Consistency.UniformQGen.TW6.AbGad2

set_option autoImplicit false

/-! Supporting definitions and lemmas (`haRest`, `haStepP_eq`, `haRest_work`, `enc`, `enc_div`, `hStep_enc`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW6

open Exec Gen

/-- The part of `haStepP` after the square root (depth `d + 19`). -/
def haRest (d : ℕ) : LProg :=
  .bind .mul (.var (d + 13)) (.var (d + 4)) <| .bind .mul (.var (d + 18)) (.lit 2) <|
    .bind .div (.var (d + 19)) (.var (d + 20)) <| .bind .mul (.var (d + 18)) (.var (d + 2)) <|
    .bind .add (.var (d + 22)) (.var (d + 21)) <| .push (.var (d + 23))

theorem haStepP_eq (d : ℕ) (ab aT : Atom) :
    haStepP d ab aT =
      .bind .div (.var (d + 11)) (.var (d + 2)) (.bind .mod (.var (d + 11)) (.var (d + 2))
        (.bind .add (.var (d + 4)) (.var (d + 12)) (.bind .mul (.var (d + 14)) (.var (d + 7))
          (.seq (sqrtP (d + 16) (.var (d + 15)) ab aT) (withLast (d + 16) (haRest d)))))) := rfl

theorem haRest_work (d : ℕ) (E : List ℤ) (m : Mem) : (haRest d).work E m = 7 := by
  simp [haRest, LProg.work]

/-- **The packed state** `C · 2^{b+1} + S`. -/
def enc (b : ℕ) (q : ℕ × ℕ) : ℤ := (q.1 : ℤ) * 2 ^ (b + 1) + q.2

theorem enc_div {b : ℕ} {q : ℕ × ℕ} (hs : q.2 ≤ 2 ^ b) :
    enc b q / 2 ^ (b + 1) = q.1 ∧ enc b q % 2 ^ (b + 1) = q.2 := by
  have hM : (0 : ℤ) < 2 ^ (b + 1) := by positivity
  have h1 : (q.2 : ℤ) ≤ 2 ^ b := by exact_mod_cast hs
  have h2 : (2 : ℤ) ^ b < 2 ^ (b + 1) := two_pow_lt (by omega)
  have hs' : (q.2 : ℤ) < 2 ^ (b + 1) := lt_of_le_of_lt h1 h2
  unfold enc
  constructor
  · rw [add_comm, Int.add_mul_ediv_right _ _ hM.ne', Int.ediv_eq_zero_of_lt (by positivity) hs', zero_add]
  · rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) hs']

theorem hStep_enc (b : ℕ) (q : ℕ × ℕ) :
    enc b (hStep b q) = (Nat.sqrt ((2 ^ b + q.1) * 2 ^ (b - 1)) : ℤ) * 2 ^ (b + 1) +
      (q.2 : ℤ) * 2 ^ b / ((Nat.sqrt ((2 ^ b + q.1) * 2 ^ (b - 1)) : ℤ) * 2) := by
  unfold enc hStep
  push_cast
  rfl

theorem haN4 {b : ℕ} (hb1 : 1 ≤ b) {q : ℕ × ℕ} (hq1 : q.1 ≤ 2 ^ b) {N : ℕ} (hN : N = (2 ^ b + q.1) * 2 ^ (b - 1)) :
    (N : ℤ) < 4 ^ (b + 1) := by
  have hle : N ≤ 2 ^ (b + 1) * 2 ^ (b - 1) := by
    rw [hN]; apply Nat.mul_le_mul_right; rw [pow_succ]; omega
  have e : 2 ^ (b + 1) * 2 ^ (b - 1) = 4 ^ b := by
    rw [← pow_add, show b + 1 + (b - 1) = 2 * b by omega, pow_mul]; norm_num
  have h4 : 4 ^ b < 4 ^ (b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h3 : N < 4 ^ (b + 1) := lt_of_le_of_lt (e ▸ hle) h4
  exact_mod_cast h3

section Step

variable {env : List ℤ} {ab aT : Atom} {a b T : ℕ}

theorem haStep_spec (hab : ab.WS env.length) (haT : aT.WS env.length) (hb : ab.ev env = (b : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hbT : b ≤ T) (hb1 : 1 ≤ b) {q : ℕ × ℕ} (hq1 : q.1 ≤ 2 ^ b) (hq2 : q.2 ≤ 2 ^ b)
    (w0 w1 w3 w5 w6 a1 a2 : ℤ) (i : ℕ) {m : Mem} (hpt : PowTab a T m.heap) :
    ((haStepP env.length ab aT).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q]) m).buf = m.buf ∧
    (∃ h', ((haStepP env.length ab aT).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q]) m).heap = h' ++ [enc b (hStep b q)]) ∧
    (haStepP env.length ab aT).work (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q]) m ≤ 37 + 17 * b := by
  obtain ⟨ed, em⟩ := enc_div hq2
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = (2 ^ b + q.1) * 2 ^ (b - 1) := ⟨_, rfl⟩
  have hNz : ((2 : ℤ) ^ b + (q.1 : ℤ)) * 2 ^ (b - 1) = (N : ℤ) := by rw [hNdef]; push_cast; ring
  have hN4 : (N : ℤ) < 4 ^ (b + 1) := haN4 hb1 hq1 hNdef
  have hE : (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]).length = env.length + 16 := by simp
  have hws : ∀ {x : Atom}, x.WS env.length → x.WS (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]).length :=
    fun h => atom_ws_mono (by rw [hE]; omega) h
  obtain ⟨s1, ⟨h', s2⟩, s3⟩ := sqrt_spec (env := env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]) (aN := .var (env.length + 15)) (N := N)
    (B := b) (a := a) (T := T) (by rw [hE]; show env.length + 15 < env.length + 16; omega) (hws hab) (hws haT)
    (by simp only [ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]) (by rw [atom_ev_app hab]; exact hb) (by rw [atom_ev_app haT]; exact hT)
    hbT hN4 hpt
  rw [hE] at s1 s2 s3
  have r1 : (haStepP env.length ab aT).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q]) m =
      (withLast (env.length + 16) (haRest env.length)).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]) ((sqrtP (env.length + 16) (.var (env.length + 15)) ab aT).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]) m) := by
    rw [haStepP_eq]
    simp only [LProg.run, ev_var, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, ed, em, hNz]
  have wk1 : (haStepP env.length ab aT).work (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q]) m =
      4 + (sqrtP (env.length + 16) (.var (env.length + 15)) ab aT).work (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]) m + (withLast (env.length + 16) (haRest env.length)).work (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)])
        ((sqrtP (env.length + 16) (.var (env.length + 15)) ab aT).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]) m) := by
    rw [haStepP_eq]
    simp only [LProg.work, ev_var, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, ed, em, hNz]
    omega
  have wl := withLast_run (env := env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]) (body := haRest env.length) s2
  have ww := withLast_work (env := env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]) (body := haRest env.length) s2
  rw [hE] at wl ww
  have r2 : ∀ (l : ℕ) (r : ℤ) (m' : Mem), (haRest env.length).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)] ++ [(l : ℤ) + 1, (l : ℤ), r]) m' =
      ⟨m'.buf, m'.heap ++ [r * 2 ^ (b + 1) + (q.2 : ℤ) * 2 ^ b / (r * 2)]⟩ := by
    intro l r m'
    simp only [haRest, LProg.run, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]
  have key : enc b (hStep b q) =
      (Nat.sqrt N : ℤ) * 2 ^ (b + 1) + (q.2 : ℤ) * 2 ^ b / ((Nat.sqrt N : ℤ) * 2) := by
    rw [hStep_enc, hNdef]
  rw [wk1, ww, haRest_work, r1, wl, r2]
  exact ⟨s1, ⟨h' ++ [(Nat.sqrt N : ℤ)], by rw [s2, key]⟩, by omega⟩

theorem haStep_fits {Z : ℕ} (hab : ab.WS env.length) (haT : aT.WS env.length) (hb : ab.ev env = (b : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hbT : b ≤ T) (hb1 : 1 ≤ b) {q : ℕ × ℕ} (hq1 : q.1 ≤ 2 ^ b) (hq2 : q.2 ≤ 2 ^ b)
    (w0 w1 w3 w5 w6 a1 a2 : ℤ) (i : ℕ) {m : Mem} (hpt : PowTab a T m.heap) (hbZ : 2 * b + 4 ≤ Z)
    (hZ : m.heap.length + (37 + 17 * b) < 2 ^ Z) :
    (haStepP env.length ab aT).Fits Z (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q]) m := by
  obtain ⟨ed, em⟩ := enc_div hq2
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = (2 ^ b + q.1) * 2 ^ (b - 1) := ⟨_, rfl⟩
  have hNz : ((2 : ℤ) ^ b + (q.1 : ℤ)) * 2 ^ (b - 1) = (N : ℤ) := by rw [hNdef]; push_cast; ring
  have hN4 : (N : ℤ) < 4 ^ (b + 1) := haN4 hb1 hq1 hNdef
  have hE : (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]).length = env.length + 16 := by simp
  have hws : ∀ {x : Atom}, x.WS env.length → x.WS (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]).length :=
    fun h => atom_ws_mono (by rw [hE]; omega) h
  obtain ⟨s1, ⟨h', s2⟩, s3⟩ := sqrt_spec (env := env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]) (aN := .var (env.length + 15)) (N := N)
    (B := b) (a := a) (T := T) (by rw [hE]; show env.length + 15 < env.length + 16; omega) (hws hab) (hws haT)
    (by simp only [ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]) (by rw [atom_ev_app hab]; exact hb) (by rw [atom_ev_app haT]; exact hT)
    hbT hN4 hpt
  rw [hE] at s1 s2 s3
  have sf := sqrt_fits (env := env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]) (aN := .var (env.length + 15)) (N := N)
    (B := b) (a := a) (T := T) (Z := Z) (by rw [hE]; show env.length + 15 < env.length + 16; omega) (hws hab)
    (hws haT) (by simp only [ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]) (by rw [atom_ev_app hab]; exact hb)
    (by rw [atom_ev_app haT]; exact hT) hbT hN4 hbZ hpt (by omega)
  rw [hE] at sf
  have hl := run_hlen_work (sqrtP (env.length + 16) (.var (env.length + 15)) ab aT) (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]) m
  rw [s2] at hl
  simp only [List.length_append, List.length_singleton] at hl
  have wl := withLast_fits (env := env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (N : ℤ)]) (body := haRest env.length) (Z := Z) s2
  rw [hE] at wl
  -- bounds
  have hr := hStep_bd hb1 hq1 hq2
  simp only [hStep] at hr
  rw [← hNdef] at hr
  have hr2 : (Nat.sqrt N : ℤ) ≤ 2 ^ b := by exact_mod_cast hr.2.1
  have hr0 : (0 : ℤ) ≤ Nat.sqrt N := by positivity
  have hq1z : (q.1 : ℤ) ≤ 2 ^ b := by exact_mod_cast hq1
  have hq2z : (q.2 : ℤ) ≤ 2 ^ b := by exact_mod_cast hq2
  have hpb : (0 : ℤ) < 2 ^ b := by positivity
  have eA : (2 : ℤ) ^ b * 2 ^ b = 2 ^ (2 * b) := by rw [← pow_add]; ring_nf
  have eB : (2 : ℤ) ^ b * 2 ^ (b + 1) = 2 * 2 ^ (2 * b) := by
    rw [← pow_add, show b + (b + 1) = 2 * b + 1 by omega, pow_succ]; ring
  have eC : (2 : ℤ) ^ (2 * b + 2) = 4 * 2 ^ (2 * b) := by rw [pow_add]; norm_num; ring
  have eM : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
  have e4 : (4 : ℤ) ^ (b + 1) = 2 ^ (2 * b + 2) := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have hC : (2 : ℤ) ^ (2 * b + 2) ≤ 2 ^ Z := two_pow_le (by omega)
  have hp2 : (0 : ℤ) < 2 ^ (2 * b) := by positivity
  have hbZ' : (2 : ℤ) ^ b ≤ 2 ^ (2 * b) := two_pow_le (by omega)
  have f1 : (q.2 : ℤ) * 2 ^ b ≤ 2 ^ b * 2 ^ b := mul_le_mul_of_nonneg_right hq2z hpb.le
  have f4 : (Nat.sqrt N : ℤ) * 2 ^ (b + 1) ≤ 2 ^ b * 2 ^ (b + 1) := mul_le_mul_of_nonneg_right hr2 (by positivity)
  have hY := cast_lt_two_pow (show m.heap.length + (37 + 17 * b) < 2 ^ Z from hZ)
  push_cast at hY
  have hN0 : (0 : ℤ) ≤ N := by positivity
  rw [haStepP_eq]
  simp only [LProg.Fits, ev_var, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, ed, em, hNz]
  refine ⟨nab (by positivity) (by linarith), nab (by positivity) (by linarith),
    nab (by positivity) (by linarith), nab hN0 (by linarith), sf, wl (by omega) ?_⟩
  simp only [haRest, LProg.Fits, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]
  have hd0 : 0 ≤ (q.2 : ℤ) * 2 ^ b / ((Nat.sqrt N : ℤ) * 2) := Int.ediv_nonneg (by positivity) (by positivity)
  have hd1 : (q.2 : ℤ) * 2 ^ b / ((Nat.sqrt N : ℤ) * 2) ≤ (q.2 : ℤ) * 2 ^ b := Int.ediv_le_self _ (by positivity)
  refine ⟨nab (by positivity) (by linarith), nab (by positivity) (by linarith), nab hd0 (by linarith),
    nab (by positivity) (by linarith), nab (add_nonneg (by positivity) hd0) (by linarith), ?_⟩
  rw [s2]
  simp only [List.length_append, List.length_singleton]
  omega

end Step

end TW6

end LP

end IBC

end LinearQuerySynthesis
