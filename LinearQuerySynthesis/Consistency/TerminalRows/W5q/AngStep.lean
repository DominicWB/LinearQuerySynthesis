import LinearQuerySynthesis.Consistency.TerminalRows.W5q.AngMath
set_option autoImplicit false

/-! Supporting definitions and lemmas (`haRestQ`, `haStepQ`, `haFinQ`, `haInQ`, `haOutQ`, `enc`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5q

open Exec Gen

/-! ### Programs -/

/-- The rest of a step after the square root (depth `d + 17`; `M = 2^{b+1}` at `d + 2`, `P = 2^b` at
`d + 4`, `S` at `d + 10`, the root `c` at `d + 16`): pushes `c M + S P / (2 c)`. -/
def haRestQ (d : ℕ) : LProg :=
  .bind .mul (.var (d + 10)) (.var (d + 4)) <| .bind .mul (.var (d + 16)) (.lit 2) <|
    .bind .div (.var (d + 17)) (.var (d + 18)) <| .bind .mul (.var (d + 16)) (.var (d + 2)) <|
    .bind .add (.var (d + 20)) (.var (d + 19)) <| .push (.var (d + 21))

/-- **One half-angle step** on the packed state `σ = C M + S` (at level `d + 8`, body depth `d + 9`):
`N = (P + C) P / 2`, `c = Nat.sqrt N`, pushes `c M + S P / (2 c)`. -/
def haStepQ (d : ℕ) (ab aT : Atom) : LProg :=
  .bind .div (.var (d + 8)) (.var (d + 2)) <| .bind .mod (.var (d + 8)) (.var (d + 2)) <|
    .bind .add (.var (d + 4)) (.var (d + 9)) <| .bind .mul (.var (d + 11)) (.var (d + 4)) <|
    .bind .div (.var (d + 12)) (.lit 2) <|
    .seq (sqrtP (d + 14) (.var (d + 13)) ab aT) (withLast (d + 14) (haRestQ d))

/-- Unpack `σ` (at level `d + 7`, depth `d + 8`) and write `C`, `S`. -/
def haFinQ (d : ℕ) : LProg :=
  .bind .div (.var (d + 7)) (.var (d + 2)) <| .bind .mod (.var (d + 7)) (.var (d + 2)) <|
    .seq (.out (.var (d + 8))) (.out (.var (d + 9)))

/-- The part of `haOutQ` after its five binders. -/
def haInQ (d : ℕ) (ak ab aT : Atom) : LProg :=
  .seq (.push (.var (d + 4))) <| .seq (iterP (d + 5) ak (haStepQ d ab aT)) <| withLast (d + 5) (haFinQ d)

/-- **One pair `[C_k, S_k]`**: the half-angle chain of length `k` at `b` bits (the powers of two at
the heap address `aT`). -/
def haOutQ (d : ℕ) (ak ab aT : Atom) : LProg :=
  .bind .add ab (.lit 1) <| .bind .add aT (.var d) <| .hget (.var (d + 1)) <|
    .bind .add aT ab <| .hget (.var (d + 3)) <| haInQ d ak ab aT

/-! ### The packed state -/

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

theorem hStepQ_enc (b : ℕ) (q : ℕ × ℕ) :
    enc b (hStepQ b q) = (Nat.sqrt ((2 ^ b + q.1) * 2 ^ b / 2) : ℤ) * 2 ^ (b + 1) +
      (q.2 : ℤ) * 2 ^ b / ((Nat.sqrt ((2 ^ b + q.1) * 2 ^ b / 2) : ℤ) * 2) := by
  unfold enc hStepQ
  push_cast
  rfl

theorem haN4Q {b : ℕ} {q : ℕ × ℕ} (hq1 : q.1 ≤ 2 ^ b) {N : ℕ} (hN : N = (2 ^ b + q.1) * 2 ^ b / 2) :
    (N : ℤ) < 4 ^ (b + 1) ∧ N ≤ 2 ^ b * 2 ^ b := by
  have hle : N ≤ 2 ^ b * 2 ^ b := by
    rw [hN]
    have : (2 ^ b + q.1) * 2 ^ b ≤ 2 * (2 ^ b * 2 ^ b) := by nlinarith
    omega
  have e : 2 ^ b * 2 ^ b = 4 ^ b := by rw [← mul_pow]; norm_num
  have h4 : 4 ^ b < 4 ^ (b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h3 : N < 4 ^ (b + 1) := lt_of_le_of_lt (e ▸ hle) h4
  exact ⟨by exact_mod_cast h3, hle⟩

theorem haRestQ_work (d : ℕ) (E : List ℤ) (m : Mem) : (haRestQ d).work E m = 7 := by
  simp [haRestQ, LProg.work]

/-! ### One step -/

section Step

variable {env : List ℤ} {ab aT : Atom} {a b T : ℕ}

theorem haStepQ_spec (hab : ab.WS env.length) (haT : aT.WS env.length) (hb : ab.ev env = (b : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hbT : b ≤ T) {q : ℕ × ℕ} (hq1 : q.1 ≤ 2 ^ b) (hq2 : q.2 ≤ 2 ^ b)
    (w0 w1 w3 a1 a2 : ℤ) (i : ℕ) {m : Mem} (hpt : PowTab a T m.heap) :
    ((haStepQ env.length ab aT).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q]) m).buf = m.buf ∧
    (∃ h', ((haStepQ env.length ab aT).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q]) m).heap = h' ++ [enc b (hStepQ b q)]) ∧
    (haStepQ env.length ab aT).work (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q]) m ≤ 38 + 17 * b := by
  obtain ⟨ed, em⟩ := enc_div hq2
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = (2 ^ b + q.1) * 2 ^ b / 2 := ⟨_, rfl⟩
  have hNz : ((2 : ℤ) ^ b + (q.1 : ℤ)) * 2 ^ b / 2 = (N : ℤ) := by rw [hNdef]; push_cast; ring_nf
  have hN4 : (N : ℤ) < 4 ^ (b + 1) := (haN4Q hq1 hNdef).1
  have hE : (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]).length = env.length + 14 := by simp
  have hws : ∀ {x : Atom}, x.WS env.length → x.WS (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]).length :=
    fun h => atom_ws_mono (by rw [hE]; omega) h
  obtain ⟨s1, ⟨h', s2⟩, s3⟩ := sqrt_spec (env := env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]) (aN := .var (env.length + 13)) (N := N)
    (B := b) (a := a) (T := T) (by rw [hE]; show env.length + 13 < env.length + 14; omega) (hws hab) (hws haT)
    (by simp only [ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]) (by rw [atom_ev_app hab]; exact hb) (by rw [atom_ev_app haT]; exact hT)
    hbT hN4 hpt
  rw [hE] at s1 s2 s3
  have r1 : (haStepQ env.length ab aT).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q]) m =
      (withLast (env.length + 14) (haRestQ env.length)).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]) ((sqrtP (env.length + 14) (.var (env.length + 13)) ab aT).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]) m) := by
    simp only [haStepQ, LProg.run, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, ed, em, hNz]
  have wk1 : (haStepQ env.length ab aT).work (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q]) m =
      5 + (sqrtP (env.length + 14) (.var (env.length + 13)) ab aT).work (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]) m + (withLast (env.length + 14) (haRestQ env.length)).work (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)])
        ((sqrtP (env.length + 14) (.var (env.length + 13)) ab aT).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]) m) := by
    simp only [haStepQ, LProg.work, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, ed, em, hNz]
    omega
  have wl := withLast_run (env := env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]) (body := haRestQ env.length) s2
  have ww := withLast_work (env := env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]) (body := haRestQ env.length) s2
  rw [hE] at wl ww
  have r2 : ∀ (l : ℕ) (r : ℤ) (m' : Mem), (haRestQ env.length).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)] ++ [(l : ℤ) + 1, (l : ℤ), r]) m' =
      ⟨m'.buf, m'.heap ++ [r * 2 ^ (b + 1) + (q.2 : ℤ) * 2 ^ b / (r * 2)]⟩ := by
    intro l r m'
    simp only [haRestQ, LProg.run, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]
  have key : enc b (hStepQ b q) =
      (Nat.sqrt N : ℤ) * 2 ^ (b + 1) + (q.2 : ℤ) * 2 ^ b / ((Nat.sqrt N : ℤ) * 2) := by
    rw [hStepQ_enc, hNdef]
  rw [wk1, ww, haRestQ_work, r1, wl, r2]
  exact ⟨s1, ⟨h' ++ [(Nat.sqrt N : ℤ)], by rw [s2, key]⟩, by omega⟩

theorem haStepQ_fits {Z : ℕ} (hab : ab.WS env.length) (haT : aT.WS env.length) (hb : ab.ev env = (b : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hbT : b ≤ T) {q : ℕ × ℕ} (hq1 : q.1 ≤ 2 ^ b) (hq2 : q.2 ≤ 2 ^ b)
    (w0 w1 w3 a1 a2 : ℤ) (i : ℕ) {m : Mem} (hpt : PowTab a T m.heap) (hbZ : 2 * b + 4 ≤ Z)
    (hZ : m.heap.length + (38 + 17 * b) < 2 ^ Z) :
    (haStepQ env.length ab aT).Fits Z (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q]) m := by
  obtain ⟨ed, em⟩ := enc_div hq2
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = (2 ^ b + q.1) * 2 ^ b / 2 := ⟨_, rfl⟩
  have hNz : ((2 : ℤ) ^ b + (q.1 : ℤ)) * 2 ^ b / 2 = (N : ℤ) := by rw [hNdef]; push_cast; ring_nf
  obtain ⟨hN4, hNle⟩ := haN4Q hq1 hNdef
  have hE : (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]).length = env.length + 14 := by simp
  have hws : ∀ {x : Atom}, x.WS env.length → x.WS (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]).length :=
    fun h => atom_ws_mono (by rw [hE]; omega) h
  obtain ⟨s1, ⟨h', s2⟩, s3⟩ := sqrt_spec (env := env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]) (aN := .var (env.length + 13)) (N := N)
    (B := b) (a := a) (T := T) (by rw [hE]; show env.length + 13 < env.length + 14; omega) (hws hab) (hws haT)
    (by simp only [ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]) (by rw [atom_ev_app hab]; exact hb) (by rw [atom_ev_app haT]; exact hT)
    hbT hN4 hpt
  rw [hE] at s1 s2 s3
  have sf := sqrt_fits (env := env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]) (aN := .var (env.length + 13)) (N := N)
    (B := b) (a := a) (T := T) (Z := Z) (by rw [hE]; show env.length + 13 < env.length + 14; omega) (hws hab)
    (hws haT) (by simp only [ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]) (by rw [atom_ev_app hab]; exact hb)
    (by rw [atom_ev_app haT]; exact hT) hbT hN4 hbZ hpt (by omega)
  rw [hE] at sf
  have hl := run_hlen_work (sqrtP (env.length + 14) (.var (env.length + 13)) ab aT) (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]) m
  rw [s2] at hl
  simp only [List.length_append, List.length_singleton] at hl
  have wl := withLast_fits (env := env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (i : ℤ), a1, a2, enc b q, (q.1 : ℤ), (q.2 : ℤ), 2 ^ b + (q.1 : ℤ), (2 ^ b + (q.1 : ℤ)) * 2 ^ b, (N : ℤ)]) (body := haRestQ env.length) (Z := Z) s2
  rw [hE] at wl
  -- bounds
  have hr := hStepQ_bd (b := b) hq1 hq2
  simp only [hStepQ] at hr
  rw [← hNdef] at hr
  have hr2 : (Nat.sqrt N : ℤ) ≤ 2 ^ b := by exact_mod_cast hr.1
  have hr0 : (0 : ℤ) ≤ Nat.sqrt N := by positivity
  have hq1z : (q.1 : ℤ) ≤ 2 ^ b := by exact_mod_cast hq1
  have hq2z : (q.2 : ℤ) ≤ 2 ^ b := by exact_mod_cast hq2
  have hNz' : (N : ℤ) ≤ 2 ^ b * 2 ^ b := by exact_mod_cast hNle
  have hpb : (0 : ℤ) < 2 ^ b := by positivity
  have h1b : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have eM : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
  have hV : (16 : ℤ) * (2 ^ b * 2 ^ b) ≤ 2 ^ Z := by
    have h := two_pow_le (show 2 * b + 4 ≤ Z from hbZ)
    have e : (2 : ℤ) ^ (2 * b + 4) = 16 * (2 ^ b * 2 ^ b) := by
      rw [← pow_add, show 2 * b + 4 = 4 + (b + b) by omega, pow_add]; norm_num
    rw [e] at h; exact h
  have hPV : (2 : ℤ) ^ b ≤ 2 ^ b * 2 ^ b := le_mul_of_one_le_left hpb.le h1b
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hq10 : (0 : ℤ) ≤ q.1 := by positivity
  have hq20 : (0 : ℤ) ≤ q.2 := by positivity
  -- one bound per value the step writes
  have v1 : (q.1 : ℤ) < 2 ^ Z := by linarith
  have v2 : (q.2 : ℤ) < 2 ^ Z := by linarith
  have v3 : (2 : ℤ) ^ b + q.1 < 2 ^ Z := by linarith
  have v4 : ((2 : ℤ) ^ b + q.1) * 2 ^ b < 2 ^ Z := by
    have : ((2 : ℤ) ^ b + q.1) * 2 ^ b ≤ 2 ^ b * 2 ^ b + 2 ^ b * 2 ^ b := by
      rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hq1z hpb.le)
    linarith
  have v5 : (N : ℤ) < 2 ^ Z := by linarith
  have v6' : (q.2 : ℤ) * 2 ^ b ≤ 2 ^ b * 2 ^ b := mul_le_mul_of_nonneg_right hq2z hpb.le
  have v6 : (q.2 : ℤ) * 2 ^ b < 2 ^ Z := by linarith
  have v7 : (Nat.sqrt N : ℤ) * 2 < 2 ^ Z := by linarith
  have v9' : (Nat.sqrt N : ℤ) * 2 ^ (b + 1) ≤ 2 * (2 ^ b * 2 ^ b) := by
    rw [eM, show (2 : ℤ) * (2 ^ b * 2 ^ b) = 2 ^ b * (2 * 2 ^ b) by ring]
    exact mul_le_mul_of_nonneg_right hr2 (by positivity)
  have v9 : (Nat.sqrt N : ℤ) * 2 ^ (b + 1) < 2 ^ Z := by linarith
  have hd0 : 0 ≤ (q.2 : ℤ) * 2 ^ b / ((Nat.sqrt N : ℤ) * 2) := Int.ediv_nonneg (by positivity) (by positivity)
  have hd1 : (q.2 : ℤ) * 2 ^ b / ((Nat.sqrt N : ℤ) * 2) ≤ (q.2 : ℤ) * 2 ^ b := Int.ediv_le_self _ (by positivity)
  have v8 : (q.2 : ℤ) * 2 ^ b / ((Nat.sqrt N : ℤ) * 2) < 2 ^ Z := lt_of_le_of_lt hd1 v6
  have v10 : (Nat.sqrt N : ℤ) * 2 ^ (b + 1) + (q.2 : ℤ) * 2 ^ b / ((Nat.sqrt N : ℤ) * 2) < 2 ^ Z := by
    linarith
  simp only [haStepQ, LProg.Fits, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, ed, em, hNz]
  refine ⟨nab hq10 v1, nab hq20 v2, nab (by positivity) v3, nab (by positivity) v4, nab hN0 v5, sf,
    wl (by omega) ?_⟩
  simp only [haRestQ, LProg.Fits, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨nab (by positivity) v6, nab (by positivity) v7, nab hd0 v8, nab (by positivity) v9,
    nab (add_nonneg (by positivity) hd0) v10, ?_⟩
  rw [s2]
  simp only [List.length_append, List.length_singleton]
  omega

end Step

/-! ### One pair -/

theorem haFinQ_work (d : ℕ) (E : List ℤ) (m : Mem) : (haFinQ d).work E m = 6 := by
  simp [haFinQ, LProg.work]

theorem haFinQ_run (env : List ℤ) {b : ℕ} {q : ℕ × ℕ} (hq2 : q.2 ≤ 2 ^ b) (w0 w1 w3 : ℤ) (l : ℕ) (m : Mem) :
    (haFinQ env.length).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (l : ℤ) + 1, (l : ℤ), enc b q]) m =
      ⟨m.buf ++ [(q.1 : ℤ), (q.2 : ℤ)], m.heap⟩ := by
  obtain ⟨ed, em⟩ := enc_div hq2
  simp only [haFinQ, LProg.run, ev_var, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, ed, em]

theorem haFinQ_fits {Z : ℕ} (env : List ℤ) {b : ℕ} {q : ℕ × ℕ} (hq1 : q.1 ≤ 2 ^ b) (hq2 : q.2 ≤ 2 ^ b)
    (hbZ : b + 1 ≤ Z) (w0 w1 w3 : ℤ) (l : ℕ) (m : Mem) (hZb : m.buf.length + 2 < 2 ^ Z) :
    (haFinQ env.length).Fits Z (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, (l : ℤ) + 1, (l : ℤ), enc b q]) m := by
  obtain ⟨ed, em⟩ := enc_div hq2
  have hq1z : (q.1 : ℤ) ≤ 2 ^ b := by exact_mod_cast hq1
  have hq2z : (q.2 : ℤ) ≤ 2 ^ b := by exact_mod_cast hq2
  have h5 : (2 : ℤ) ^ b < 2 ^ Z := two_pow_lt (by omega)
  simp only [haFinQ, LProg.Fits, LProg.run, ev_var, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, ed, em, List.length_append,
    List.length_singleton]
  have q10 : (0 : ℤ) ≤ q.1 := by positivity
  have q20 : (0 : ℤ) ≤ q.2 := by positivity
  refine ⟨nab q10 (by linarith), nab q20 (by linarith), by omega, by omega⟩

section Out

variable {env : List ℤ} {ak ab aT : Atom} {a b k T : ℕ}

theorem haOutQ_run (hab : ab.WS env.length) (haT : aT.WS env.length) (hb : ab.ev env = (b : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hbT : b + 1 ≤ T) {m : Mem} (hpt : PowTab a T m.heap) :
    (haOutQ env.length ak ab aT).run env m = (haInQ env.length ak ab aT).run (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) m := by
  have e1 : ((a : ℤ) + ((b : ℤ) + 1)).toNat = a + (b + 1) := by omega
  have e3 : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega
  have p1 := hpt.2 (b + 1) hbT
  have p0 := hpt.2 b (by omega)
  simp only [haOutQ, LProg.run, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, getD_append_len0, atom_ev_app hab, atom_ev_app haT, hb, hT, e1, e3, p1, p0]

theorem haOutQ_work (hab : ab.WS env.length) (haT : aT.WS env.length) (hb : ab.ev env = (b : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hbT : b + 1 ≤ T) {m : Mem} (hpt : PowTab a T m.heap) :
    (haOutQ env.length ak ab aT).work env m = 7 + (haInQ env.length ak ab aT).work (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) m := by
  have e1 : ((a : ℤ) + ((b : ℤ) + 1)).toNat = a + (b + 1) := by omega
  have e3 : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega
  have p1 := hpt.2 (b + 1) hbT
  have p0 := hpt.2 b (by omega)
  simp only [haOutQ, LProg.work, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, getD_append_len0, atom_ev_app hab, atom_ev_app haT, hb, hT, e1, e3, p1, p0]
  omega

/-- The body of the chain iteration is correct. -/
theorem haStepQ_ok (hab : ab.WS env.length) (haT : aT.WS env.length) (hb : ab.ev env = (b : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hbT : b + 1 ≤ T) :
    BodyOK (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) (haStepQ env.length ab aT) k (fun i _ => enc b (hQ b (i + 1)))
      (fun i σ => σ = enc b (hQ b i)) (PowTab a T) (38 + 17 * b) := by
  intro i _ σ a1 a2 m' h _ hq hσ
  subst hσ
  have e : env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b] ++ [(i : ℤ), a1, a2, enc b (hQ b i)] =
      env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (i : ℤ), a1, a2, enc b (hQ b i)] := by simp
  rw [e]
  obtain ⟨hb1', hb2'⟩ := hQ_bd b i
  obtain ⟨x1, x2, x3⟩ := haStepQ_spec hab haT hb hT (by omega) hb1' hb2' _ _ _ a1 a2 i hq
  exact ⟨x1, x2, x3, rfl⟩

theorem haStepQ_bodyFits {Z : ℕ} (hab : ab.WS env.length) (haT : aT.WS env.length) (hb : ab.ev env = (b : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hbT : b + 1 ≤ T) (hbZ : 2 * b + 4 ≤ Z) :
    BodyFits Z (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) (haStepQ env.length ab aT) k (fun i σ => σ = enc b (hQ b i)) (PowTab a T)
      (38 + 17 * b) := by
  intro i _ σ a1 a2 m' h _ hq hσ hZ'
  subst hσ
  have e : env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b] ++ [(i : ℤ), a1, a2, enc b (hQ b i)] =
      env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (i : ℤ), a1, a2, enc b (hQ b i)] := by simp
  rw [e]
  obtain ⟨hb1', hb2'⟩ := hQ_bd b i
  exact haStepQ_fits hab haT hb hT (by omega) hb1' hb2' _ _ _ a1 a2 i hq hbZ hZ'

theorem haOutQ_spec (hak : ak.WS env.length) (hab : ab.WS env.length) (haT : aT.WS env.length) (hk : ak.ev env = (k : ℤ))
    (hb : ab.ev env = (b : ℤ)) (hT : aT.ev env = (a : ℤ)) (hbT : b + 1 ≤ T) {m : Mem}
    (hpt : PowTab a T m.heap) :
    ((haOutQ env.length ak ab aT).run env m).buf = m.buf ++ [((hQ b k).1 : ℤ), ((hQ b k).2 : ℤ)] ∧
    (haOutQ env.length ak ab aT).work env m ≤ 21 + k * (44 + 17 * b) := by
  have hE5 : (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]).length = env.length + 5 := by simp
  have hc : (ak.ev (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b])).toNat = k := by rw [atom_ev_app hak, hk]; simp
  have hσ0 : (2 : ℤ) ^ b = enc b (hQ b 0) := by simp [enc, hQ]
  obtain ⟨c1, ⟨h', c2⟩, c3, c4, c5⟩ := iterP_spec (env := env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) (c := ak) (body := haStepQ env.length ab aT)
    hc (powTab_mono a T) (haStepQ_ok hab haT hb hT hbT) (m := ⟨m.buf, m.heap ++ [2 ^ b]⟩) (h := m.heap) (x := 2 ^ b) rfl
    (powTab_mono a T _ _ hpt) hσ0
  rw [hE5] at c1 c2 c3 c5
  rw [c4] at c2
  obtain ⟨-, hq2⟩ := hQ_bd b k
  have wl := withLast_run (env := env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) (body := haFinQ env.length) c2
  have ww := withLast_work (env := env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) (body := haFinQ env.length) c2
  rw [hE5] at wl ww
  simp only [List.append_assoc, List.cons_append, List.nil_append] at wl ww
  have r1 : (haInQ env.length ak ab aT).run (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) m = (withLast (env.length + 5) (haFinQ env.length)).run (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b])
      ((iterP (env.length + 5) ak (haStepQ env.length ab aT)).run (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) ⟨m.buf, m.heap ++ [2 ^ b]⟩) := by
    simp only [haInQ, LProg.run, ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]
  have w1 : (haInQ env.length ak ab aT).work (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) m = 2 +
      (iterP (env.length + 5) ak (haStepQ env.length ab aT)).work (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) ⟨m.buf, m.heap ++ [2 ^ b]⟩ +
      (withLast (env.length + 5) (haFinQ env.length)).work (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b])
        ((iterP (env.length + 5) ak (haStepQ env.length ab aT)).run (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) ⟨m.buf, m.heap ++ [2 ^ b]⟩) := by
    simp only [haInQ, LProg.work, LProg.run, ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]
    omega
  rw [haOutQ_run hab haT hb hT hbT hpt, haOutQ_work hab haT hb hT hbT hpt, r1, wl, w1, ww,
    haFinQ_run env hq2, haFinQ_work, c1]
  refine ⟨by simp, ?_⟩
  have : k * (38 + 17 * b + 6) = k * (44 + 17 * b) := by ring
  omega

theorem haOutQ_fits {Z : ℕ} (hak : ak.WS env.length) (hab : ab.WS env.length) (haT : aT.WS env.length) (hk : ak.ev env = (k : ℤ))
    (hb : ab.ev env = (b : ℤ)) (hT : aT.ev env = (a : ℤ)) (hbT : b + 1 ≤ T) {m : Mem}
    (hpt : PowTab a T m.heap) (hbZ : 2 * b + 4 ≤ Z)
    (hZh : m.heap.length + (21 + k * (44 + 17 * b)) < 2 ^ Z) (hZb : m.buf.length + 2 < 2 ^ Z) :
    (haOutQ env.length ak ab aT).Fits Z env m := by
  have hE5 : (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]).length = env.length + 5 := by simp
  have hc : (ak.ev (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b])).toNat = k := by rw [atom_ev_app hak, hk]; simp
  have hσ0 : (2 : ℤ) ^ b = enc b (hQ b 0) := by simp [enc, hQ]
  obtain ⟨c1, ⟨h', c2⟩, c3, c4, c5⟩ := iterP_spec (env := env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) (c := ak) (body := haStepQ env.length ab aT)
    hc (powTab_mono a T) (haStepQ_ok hab haT hb hT hbT) (m := ⟨m.buf, m.heap ++ [2 ^ b]⟩) (h := m.heap) (x := 2 ^ b) rfl
    (powTab_mono a T _ _ hpt) hσ0
  rw [hE5] at c1 c2 c3 c5
  rw [c4] at c2
  obtain ⟨hq1, hq2⟩ := hQ_bd b k
  have hk' : k * (38 + 17 * b + 6) = k * (44 + 17 * b) := by ring
  have f1 := iterP_fits (env := env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) (c := ak) (body := haStepQ env.length ab aT) (Z := Z)
    hc (powTab_mono a T) (haStepQ_ok hab haT hb hT hbT) (haStepQ_bodyFits hab haT hb hT hbT hbZ) (m := ⟨m.buf, m.heap ++ [2 ^ b]⟩) (h := m.heap) (x := 2 ^ b) rfl
    (powTab_mono a T _ _ hpt) hσ0 (by simp only [List.length_append, List.length_singleton]; omega)
  rw [hE5] at f1
  have hl := run_hlen_work (iterP (env.length + 5) ak (haStepQ env.length ab aT)) (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) ⟨m.buf, m.heap ++ [2 ^ b]⟩
  rw [c2] at hl
  simp only [List.length_append, List.length_singleton] at hl
  have f2 := withLast_fits (env := env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) (body := haFinQ env.length) (Z := Z) c2 (by omega)
    (by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact haFinQ_fits env hq1 hq2 (by omega) _ _ _ h'.length _ (by rw [c1]; exact hZb))
  rw [hE5] at f2
  have fin : (haInQ env.length ak ab aT).Fits Z (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b]) m := by
    simp only [haInQ, LProg.Fits, LProg.run, ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]
    exact ⟨by omega, f1, f2⟩
  have hlen := hpt.1
  have e1 : ((a : ℤ) + ((b : ℤ) + 1)).toNat = a + (b + 1) := by omega
  have e3 : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega
  have p1 := hpt.2 (b + 1) hbT
  have p0 := hpt.2 b (by omega)
  have hY := cast_lt_two_pow (show m.heap.length < 2 ^ Z by omega)
  simp only [haOutQ, LProg.Fits, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, getD_append_len0, atom_ev_app hab, atom_ev_app haT, hb, hT, e1, e3, p1, p0]
  refine ⟨nab (by positivity) (by omega), nab (by positivity) (by omega), by omega, nab (by positivity) (by omega),
    by omega, fin⟩

end Out

end W5q

end LP

end IBC

end LinearQuerySynthesis
