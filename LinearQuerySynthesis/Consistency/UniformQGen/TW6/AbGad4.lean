import LinearQuerySynthesis.Consistency.UniformQGen.TW6.AbGad3

set_option autoImplicit false

/-! Supporting definitions and lemmas (`haIn`, `haOutP_eq`, `haFin_work`, `haFin_run`, `haFin_fits`, `haOutP_run`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW6

open Exec Gen

/-- The part of `haOutP` after its eight binders. -/
def haIn (d : ℕ) (ak ab aT : Atom) : LProg :=
  .seq (.push (.var (d + 4))) <| .seq (iterP (d + 8) ak (haStepP d ab aT)) <| withLast (d + 8) (haFinP d)

theorem haOutP_eq (d : ℕ) (ak ab aT : Atom) :
    haOutP d ak ab aT =
      .bind .add ab (.lit 1) (.bind .add aT (.var d) (.hget (.var (d + 1)) (.bind .add aT ab
        (.hget (.var (d + 3)) (.bind .sub ab (.lit 1) (.bind .add aT (.var (d + 5))
          (.hget (.var (d + 6)) (haIn d ak ab aT)))))))) := rfl

theorem haFin_work (d : ℕ) (E : List ℤ) (m : Mem) : (haFinP d).work E m = 11 := by
  simp [haFinP, LProg.work]

theorem haFin_run (env : List ℤ) {b : ℕ} {q : ℕ × ℕ} (hq2 : q.2 ≤ 2 ^ b) (w0 w1 w3 w5 w6 : ℤ) (l : ℕ) (m : Mem) :
    (haFinP env.length).run (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (l : ℤ) + 1, (l : ℤ),
      enc b q]) m =
      ⟨m.buf ++ [(((q.1 + 32) / 64 : ℕ) : ℤ), 0 - (((q.2 + 32) / 64 : ℕ) : ℤ)], m.heap⟩ := by
  obtain ⟨ed, em⟩ := enc_div hq2
  simp only [haFinP, LProg.run, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, ed, em]
  push_cast
  rfl

theorem haFin_fits {Z : ℕ} (env : List ℤ) {b : ℕ} {q : ℕ × ℕ} (hq1 : q.1 ≤ 2 ^ b) (hq2 : q.2 ≤ 2 ^ b)
    (hbZ : b + 5 ≤ Z) (hb1 : 1 ≤ b) (w0 w1 w3 w5 w6 : ℤ) (l : ℕ) (m : Mem) (hZb : m.buf.length + 2 < 2 ^ Z) :
    (haFinP env.length).Fits Z (env ++ [w0, w1, 2 ^ (b + 1), w3, 2 ^ b, w5, w6, 2 ^ (b - 1), (l : ℤ) + 1,
      (l : ℤ), enc b q]) m := by
  obtain ⟨ed, em⟩ := enc_div hq2
  have hq1z : (q.1 : ℤ) ≤ 2 ^ b := by exact_mod_cast hq1
  have hq2z : (q.2 : ℤ) ≤ 2 ^ b := by exact_mod_cast hq2
  have h5 : (2 : ℤ) ^ (b + 5) ≤ 2 ^ Z := two_pow_le hbZ
  have e5 : (2 : ℤ) ^ (b + 5) = 32 * 2 ^ b := by rw [pow_add]; norm_num; ring
  have h2 : (2 : ℤ) ≤ 2 ^ b := by
    have := two_pow_le (show 1 ≤ b from hb1); simpa using this
  simp only [haFinP, LProg.Fits, LProg.run, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, ed, em, List.length_append,
    List.length_singleton]
  have q10 : (0 : ℤ) ≤ q.1 := by positivity
  have q20 : (0 : ℤ) ≤ q.2 := by positivity
  refine ⟨nab q10 (by linarith), nab q20 (by linarith), nab (by linarith) (by linarith),
    nab (by omega) (by omega), by omega, nab (by linarith) (by linarith), nab (by omega) (by omega),
    nab' (by omega) (by omega), by omega⟩

section Out

variable {env : List ℤ} {ak ab aT : Atom} {a b k T : ℕ}

theorem haOutP_run (hab : ab.WS env.length) (haT : aT.WS env.length) (hb : ab.ev env = (b : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hbT : b + 1 ≤ T) (hb1 : 1 ≤ b) {m : Mem} (hpt : PowTab a T m.heap) :
    (haOutP env.length ak ab aT).run env m = (haIn env.length ak ab aT).run (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) m := by
  have e1 : ((a : ℤ) + ((b : ℤ) + 1)).toNat = a + (b + 1) := by omega
  have e3 : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega
  have e6 : ((a : ℤ) + ((b : ℤ) - 1)).toNat = a + (b - 1) := by omega
  have p1 := hpt.2 (b + 1) hbT
  have p0 := hpt.2 b (by omega)
  have pm := hpt.2 (b - 1) (by omega)
  simp only [haOutP_eq, LProg.run, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, getD_append_len0, atom_ev_app hab, atom_ev_app haT, hb, hT, e1, e3, e6, p1, p0, pm]

theorem haOutP_work (hab : ab.WS env.length) (haT : aT.WS env.length) (hb : ab.ev env = (b : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hbT : b + 1 ≤ T) (hb1 : 1 ≤ b) {m : Mem} (hpt : PowTab a T m.heap) :
    (haOutP env.length ak ab aT).work env m = 11 + (haIn env.length ak ab aT).work (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) m := by
  have e1 : ((a : ℤ) + ((b : ℤ) + 1)).toNat = a + (b + 1) := by omega
  have e3 : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega
  have e6 : ((a : ℤ) + ((b : ℤ) - 1)).toNat = a + (b - 1) := by omega
  have p1 := hpt.2 (b + 1) hbT
  have p0 := hpt.2 b (by omega)
  have pm := hpt.2 (b - 1) (by omega)
  simp only [haOutP_eq, LProg.work, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, getD_append_len0, atom_ev_app hab, atom_ev_app haT, hb, hT, e1, e3, e6, p1, p0, pm]
  omega

theorem haOut_spec (hak : ak.WS env.length) (hab : ab.WS env.length) (haT : aT.WS env.length) (hk : ak.ev env = (k : ℤ))
    (hb : ab.ev env = (b : ℤ)) (hT : aT.ev env = (a : ℤ)) (hbT : b + 1 ≤ T) (hb1 : 1 ≤ b) {m : Mem}
    (hpt : PowTab a T m.heap) :
    ((haOutP env.length ak ab aT).run env m).buf =
      m.buf ++ [((((hN b k).1 + 32) / 64 : ℕ) : ℤ), 0 - ((((hN b k).2 + 32) / 64 : ℕ) : ℤ)] ∧
    (haOutP env.length ak ab aT).work env m ≤ 30 + k * (43 + 17 * b) := by
  have hE8 : (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]).length = env.length + 8 := by simp
  have hc : (ak.ev (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)])).toNat = k := by rw [atom_ev_app hak, hk]; simp
  have hOK : BodyOK (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) (haStepP env.length ab aT) k (fun i _ => enc b (hN b (i + 1)))
      (fun i σ => σ = enc b (hN b i)) (PowTab a T) (37 + 17 * b) := by
    intro i _ σ a1 a2 m' h _ hq hσ
    subst hσ
    have e : env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)] ++ [(i : ℤ), a1, a2, enc b (hN b i)] =
        env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1), (i : ℤ), a1, a2, enc b (hN b i)] := by simp
    rw [e]
    obtain ⟨hb1', hb2'⟩ := hN_bd hb1 i
    obtain ⟨x1, x2, x3⟩ := haStep_spec hab haT hb hT (by omega) hb1 hb1' hb2' _ _ _ _ _ a1 a2 i hq
    exact ⟨x1, x2, x3, rfl⟩
  have hσ0 : (2 : ℤ) ^ b = enc b (hN b 0) := by simp [enc, hN]
  obtain ⟨c1, ⟨h', c2⟩, c3, c4, c5⟩ := iterP_spec (env := env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) (c := ak) (body := haStepP env.length ab aT)
    hc (powTab_mono a T) hOK (m := ⟨m.buf, m.heap ++ [2 ^ b]⟩) (h := m.heap) (x := 2 ^ b) rfl
    (powTab_mono a T _ _ hpt) hσ0
  rw [hE8] at c1 c2 c3 c5
  rw [c4] at c2
  obtain ⟨-, hq2⟩ := hN_bd hb1 k
  have wl := withLast_run (env := env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) (body := haFinP env.length) c2
  have ww := withLast_work (env := env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) (body := haFinP env.length) c2
  rw [hE8] at wl ww
  simp only [List.append_assoc, List.cons_append, List.nil_append] at wl ww
  have r1 : (haIn env.length ak ab aT).run (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) m = (withLast (env.length + 8) (haFinP env.length)).run (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)])
      ((iterP (env.length + 8) ak (haStepP env.length ab aT)).run (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) ⟨m.buf, m.heap ++ [2 ^ b]⟩) := by
    simp only [haIn, LProg.run, ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]
  have w1 : (haIn env.length ak ab aT).work (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) m = 2 +
      (iterP (env.length + 8) ak (haStepP env.length ab aT)).work (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) ⟨m.buf, m.heap ++ [2 ^ b]⟩ +
      (withLast (env.length + 8) (haFinP env.length)).work (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)])
        ((iterP (env.length + 8) ak (haStepP env.length ab aT)).run (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) ⟨m.buf, m.heap ++ [2 ^ b]⟩) := by
    simp only [haIn, LProg.work, LProg.run, ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]
    omega
  rw [haOutP_run hab haT hb hT hbT hb1 hpt, haOutP_work hab haT hb hT hbT hb1 hpt, r1, wl, w1, ww,
    haFin_run env hq2, haFin_work, c1]
  refine ⟨by simp, ?_⟩
  have : k * (37 + 17 * b + 6) = k * (43 + 17 * b) := by ring
  omega

theorem haOut_fits {Z : ℕ} (hak : ak.WS env.length) (hab : ab.WS env.length) (haT : aT.WS env.length) (hk : ak.ev env = (k : ℤ))
    (hb : ab.ev env = (b : ℤ)) (hT : aT.ev env = (a : ℤ)) (hbT : b + 1 ≤ T) (hb1 : 1 ≤ b) {m : Mem}
    (hpt : PowTab a T m.heap) (hbZ : 2 * b + 4 ≤ Z)
    (hZh : m.heap.length + (30 + k * (43 + 17 * b)) < 2 ^ Z) (hZb : m.buf.length + 2 < 2 ^ Z) :
    (haOutP env.length ak ab aT).Fits Z env m := by
  have hE8 : (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]).length = env.length + 8 := by simp
  have hc : (ak.ev (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)])).toNat = k := by rw [atom_ev_app hak, hk]; simp
  have hOK : BodyOK (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) (haStepP env.length ab aT) k (fun i _ => enc b (hN b (i + 1)))
      (fun i σ => σ = enc b (hN b i)) (PowTab a T) (37 + 17 * b) := by
    intro i _ σ a1 a2 m' h _ hq hσ
    subst hσ
    have e : env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)] ++ [(i : ℤ), a1, a2, enc b (hN b i)] =
        env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1), (i : ℤ), a1, a2, enc b (hN b i)] := by simp
    rw [e]
    obtain ⟨hb1', hb2'⟩ := hN_bd hb1 i
    obtain ⟨x1, x2, x3⟩ := haStep_spec hab haT hb hT (by omega) hb1 hb1' hb2' _ _ _ _ _ a1 a2 i hq
    exact ⟨x1, x2, x3, rfl⟩
  have hσ0 : (2 : ℤ) ^ b = enc b (hN b 0) := by simp [enc, hN]
  obtain ⟨c1, ⟨h', c2⟩, c3, c4, c5⟩ := iterP_spec (env := env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) (c := ak) (body := haStepP env.length ab aT)
    hc (powTab_mono a T) hOK (m := ⟨m.buf, m.heap ++ [2 ^ b]⟩) (h := m.heap) (x := 2 ^ b) rfl
    (powTab_mono a T _ _ hpt) hσ0
  rw [hE8] at c1 c2 c3 c5
  rw [c4] at c2
  obtain ⟨hq1, hq2⟩ := hN_bd hb1 k
  have hF : BodyFits Z (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) (haStepP env.length ab aT) k (fun i σ => σ = enc b (hN b i)) (PowTab a T)
      (37 + 17 * b) := by
    intro i _ σ a1 a2 m' h _ hq hσ hZ'
    subst hσ
    have e : env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)] ++ [(i : ℤ), a1, a2, enc b (hN b i)] =
        env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1), (i : ℤ), a1, a2, enc b (hN b i)] := by simp
    rw [e]
    obtain ⟨hb1', hb2'⟩ := hN_bd hb1 i
    exact haStep_fits hab haT hb hT (by omega) hb1 hb1' hb2' _ _ _ _ _ a1 a2 i hq hbZ hZ'
  have hk' : k * (37 + 17 * b + 6) = k * (43 + 17 * b) := by ring
  have f1 := iterP_fits (env := env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) (c := ak) (body := haStepP env.length ab aT) (Z := Z)
    hc (powTab_mono a T) hOK hF (m := ⟨m.buf, m.heap ++ [2 ^ b]⟩) (h := m.heap) (x := 2 ^ b) rfl
    (powTab_mono a T _ _ hpt) hσ0 (by simp only [List.length_append, List.length_singleton]; omega)
  rw [hE8] at f1
  have hl := run_hlen_work (iterP (env.length + 8) ak (haStepP env.length ab aT)) (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) ⟨m.buf, m.heap ++ [2 ^ b]⟩
  rw [c2] at hl
  simp only [List.length_append, List.length_singleton] at hl
  have f2 := withLast_fits (env := env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) (body := haFinP env.length) (Z := Z) c2 (by omega)
    (by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact haFin_fits env hq1 hq2 (by omega) hb1 _ _ _ _ _ h'.length _ (by rw [c1]; exact hZb))
  rw [hE8] at f2
  have fin : (haIn env.length ak ab aT).Fits Z (env ++ [(b : ℤ) + 1, (a : ℤ) + ((b : ℤ) + 1), 2 ^ (b + 1), (a : ℤ) + (b : ℤ), 2 ^ b, (b : ℤ) - 1, (a : ℤ) + ((b : ℤ) - 1), 2 ^ (b - 1)]) m := by
    simp only [haIn, LProg.Fits, LProg.run, ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]
    exact ⟨by omega, f1, f2⟩
  have hlen := hpt.1
  have e1 : ((a : ℤ) + ((b : ℤ) + 1)).toNat = a + (b + 1) := by omega
  have e3 : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega
  have e6 : ((a : ℤ) + ((b : ℤ) - 1)).toNat = a + (b - 1) := by omega
  have p1 := hpt.2 (b + 1) hbT
  have p0 := hpt.2 b (by omega)
  have pm := hpt.2 (b - 1) (by omega)
  have hY := cast_lt_two_pow (show m.heap.length < 2 ^ Z by omega)
  simp only [haOutP_eq, LProg.Fits, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, getD_append_len0, atom_ev_app hab, atom_ev_app haT, hb, hT, e1, e3, e6, p1, p0, pm]
  refine ⟨nab (by positivity) (by omega), nab (by positivity) (by omega), by omega, nab (by positivity) (by omega),
    by omega, nab (by omega) (by omega), nab (by omega) (by omega), by omega, fin⟩

end Out

end TW6

end LP

end IBC

end LinearQuerySynthesis
