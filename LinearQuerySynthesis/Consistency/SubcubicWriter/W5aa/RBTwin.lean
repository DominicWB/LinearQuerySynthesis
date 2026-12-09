import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aa.RBChain

set_option autoImplicit false

/-! Supporting definitions and lemmas (`wsA`, `wsP`, `wsA_sound`, `wsP_sound`, `rootP_ws`, `rootP_lmax`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aa

open Exec Gen W5q RandomSubcubic.FrontTwin

/-! ### Well-scopedness by evaluation -/

/-- Bound variables of an atom, as a boolean. -/
def wsA (d : ℕ) : Atom → Bool
  | .lit _ => true
  | .var i => decide (i < d)

/-- Well-scopedness as a boolean. -/
def wsP : ℕ → LProg → Bool
  | _, .skip => true
  | d, .seq p q => wsP d p && wsP d q
  | d, .out a => wsA d a
  | d, .push a => wsA d a
  | d, .bind _ a b body => wsA d a && wsA d b && wsP (d + 1) body
  | d, .loop c body => wsA d c && wsP (d + 1) body
  | d, .ite c p q => wsA d c && wsP d p && wsP d q
  | d, .hget a body => wsA d a && wsP (d + 1) body
  | d, .count p body => wsP (d + 1) p && wsP (d + 1) body
  | d, .hlen body => wsP (d + 1) body
  | d, .blen body => wsP (d + 1) body
  | d, .bget a body => wsA d a && wsP (d + 1) body

theorem wsA_sound {d : ℕ} : ∀ {a : Atom}, wsA d a = true → a.WS d
  | .lit _, _ => trivial
  | .var _, h => by simpa [wsA, Atom.WS] using h

theorem wsP_sound : ∀ (P : LProg) (d : ℕ), wsP d P = true → P.WS d
  | .skip, _, _ => trivial
  | .seq p q, d, h => by
    simp only [wsP, Bool.and_eq_true] at h
    exact ⟨wsP_sound p d h.1, wsP_sound q d h.2⟩
  | .out a, d, h => wsA_sound h
  | .push a, d, h => wsA_sound h
  | .bind _ a b body, d, h => by
    simp only [wsP, Bool.and_eq_true] at h
    exact ⟨wsA_sound h.1.1, wsA_sound h.1.2, wsP_sound body (d + 1) h.2⟩
  | .loop c body, d, h => by
    simp only [wsP, Bool.and_eq_true] at h
    exact ⟨wsA_sound h.1, wsP_sound body (d + 1) h.2⟩
  | .ite c p q, d, h => by
    simp only [wsP, Bool.and_eq_true] at h
    exact ⟨wsA_sound h.1.1, wsP_sound p d h.1.2, wsP_sound q d h.2⟩
  | .hget a body, d, h => by
    simp only [wsP, Bool.and_eq_true] at h
    exact ⟨wsA_sound h.1, wsP_sound body (d + 1) h.2⟩
  | .count p body, d, h => by
    simp only [wsP, Bool.and_eq_true] at h
    exact ⟨wsP_sound p (d + 1) h.1, wsP_sound body (d + 1) h.2⟩
  | .hlen body, d, h => wsP_sound body (d + 1) h
  | .blen body, d, h => wsP_sound body (d + 1) h
  | .bget a body, d, h => by
    simp only [wsP, Bool.and_eq_true] at h
    exact ⟨wsA_sound h.1, wsP_sound body (d + 1) h.2⟩

theorem rootP_ws : rootP.WS 3 := wsP_sound rootP 3 (by decide)

theorem rootP_lmax : rootP.lmax ≤ 4 := by decide

/-! ### The run, the work and the fit of `rootP` -/

section Root

variable {b K W : ℕ}

theorem rootP_run (m : Mem) :
    (rootP.run [(b : ℤ), (K : ℤ), (W : ℤ)] m).buf =
      m.buf ++ encL (cbits W (Refined.PhaseC.rootRe b K) ++ cbits W (Refined.PhaseC.rootIm b K)) := by
  have e4 : (b : ℤ) + 4 = ((b + 4 : ℕ) : ℤ) := by push_cast; ring
  by_cases hK : K < 2
  · have h1 : (K : ℤ) < 2 := by exact_mod_cast hK
    simp only [rootP, LProg.run, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, e4, h1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    rw [(low_run m).1, low_val hK]
  · have h1 : ¬ (K : ℤ) < 2 := by exact_mod_cast hK
    simp only [rootP, LProg.run, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, e4, h1, ↓reduceIte, ne_eq, not_true_eq_false]
    exact chain_run (by omega) m

theorem work_bound_chain (b K W : ℕ) :
    119 + 26 * b + 18 * W + (K - 2) * (300 * (b + 3) * (b + 3) + 2) + 3 ≤ 3000 * (K + 1) * (b + W + 1) ^ 3 := by
  set X := b + W + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have hXX : X ≤ X ^ 3 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hb3 : (b + 3) * (b + 3) ≤ 9 * X ^ 3 := by
    have h1 : b + 3 ≤ 3 * X := by omega
    have h2 : (b + 3) * (b + 3) ≤ (3 * X) * (3 * X) := Nat.mul_le_mul h1 h1
    have h3 : X * X ≤ X ^ 3 := by
      calc X * X = X ^ 2 := (pow_two X).symm
        _ ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
    nlinarith
  have hstep : 300 * (b + 3) * (b + 3) + 2 ≤ 2702 * X ^ 3 := by
    have : 1 ≤ X ^ 3 := le_trans hX1 hXX
    nlinarith
  have hk : (K - 2) * (300 * (b + 3) * (b + 3) + 2) ≤ K * (2702 * X ^ 3) :=
    Nat.mul_le_mul (Nat.sub_le K 2) hstep
  have e1 : K * (2702 * X ^ 3) = 2702 * (K * X ^ 3) := by ring
  have e2 : 3000 * (K + 1) * X ^ 3 = 3000 * (K * X ^ 3) + 3000 * X ^ 3 := by ring
  rw [e2]
  omega

/-- The sharp work bound: `O(K b² + W)`. -/
def rootW (b K W : ℕ) : ℕ := 122 + 26 * b + 18 * W + (K - 2) * (300 * (b + 3) * (b + 3) + 2)

theorem rootW_le (b K W : ℕ) : rootW b K W ≤ 3000 * (K + 1) * (b + W + 1) ^ 3 := by
  have := work_bound_chain b K W
  unfold rootW; omega

theorem rootP_work_sharp (m : Mem) : rootP.work [(b : ℤ), (K : ℤ), (W : ℤ)] m ≤ rootW b K W := by
  have e4 : (b : ℤ) + 4 = ((b + 4 : ℕ) : ℤ) := by push_cast; ring
  unfold rootW
  by_cases hK : K < 2
  · have h1 : (K : ℤ) < 2 := by exact_mod_cast hK
    simp only [rootP, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, e4, h1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    have := (low_run (b := b) (K := K) (W := W) (L := ((b + 4 : ℕ) : ℤ)) (c := 1) m).2
    omega
  · have h1 : ¬ (K : ℤ) < 2 := by exact_mod_cast hK
    simp only [rootP, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, e4, h1, ↓reduceIte, ne_eq, not_true_eq_false]
    have := chain_work (b := b) (K := K) (W := W) (c := 0) (by omega) m
    omega

theorem rootP_work (m : Mem) :
    rootP.work [(b : ℤ), (K : ℤ), (W : ℤ)] m ≤ 3000 * (K + 1) * (b + W + 1) ^ 3 := by
  have e4 : (b : ℤ) + 4 = ((b + 4 : ℕ) : ℤ) := by push_cast; ring
  have hc := work_bound_chain b K W
  by_cases hK : K < 2
  · have h1 : (K : ℤ) < 2 := by exact_mod_cast hK
    simp only [rootP, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, e4, h1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    have := (low_run (b := b) (K := K) (W := W) (L := ((b + 4 : ℕ) : ℤ)) (c := 1) m).2
    have hX : W ≤ (K + 1) * (b + W + 1) ^ 3 := by
      have h1 : W ≤ b + W + 1 := by omega
      have h2 : b + W + 1 ≤ (b + W + 1) ^ 3 := by
        calc b + W + 1 = (b + W + 1) ^ 1 := (pow_one _).symm
          _ ≤ (b + W + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : (b + W + 1) ^ 3 ≤ (K + 1) * (b + W + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have h1' : 1 ≤ (K + 1) * (b + W + 1) ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
    have e5 : 3000 * (K + 1) * (b + W + 1) ^ 3 = 3000 * ((K + 1) * (b + W + 1) ^ 3) := by ring
    rw [e5]
    omega
  · have h1 : ¬ (K : ℤ) < 2 := by exact_mod_cast hK
    simp only [rootP, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, e4, h1, ↓reduceIte, ne_eq, not_true_eq_false]
    have := chain_work (b := b) (K := K) (W := W) (c := 0) (by omega) m
    omega

theorem rootP_fits {Z : ℕ} {m : Mem} (h1 : m.buf.length + rootW b K W < 2 ^ Z)
    (h2 : m.heap.length + rootW b K W < 2 ^ Z) :
    rootP.Fits Z [(b : ℤ), (K : ℤ), (W : ℤ)] m := by
  have e4 : (b : ℤ) + 4 = ((b + 4 : ℕ) : ℤ) := by push_cast; ring
  unfold rootW at h1 h2
  have hZ4 : 4 ≤ 2 ^ Z := by omega
  by_cases hK : K < 2
  · have hK1 : (K : ℤ) < 2 := by exact_mod_cast hK
    simp only [rootP, LProg.Fits, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, e4, hK1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    exact ⟨by omega, by omega, low_fits (by omega) (by omega)⟩
  · have hK1 : ¬ (K : ℤ) < 2 := by exact_mod_cast hK
    simp only [rootP, LProg.Fits, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, e4, hK1, ↓reduceIte, ne_eq, not_true_eq_false]
    exact ⟨by omega, by omega, chain_fits (by omega) hZ4 (by omega) (by omega)⟩

/-- **The root bits twin, sharp form**: program `rootP`, work
`122 + 26 b + 18 W + (K - 2) (300 (b + 3)^2 + 2)` (`O(K b² + W)`), width bound `0`. -/
theorem rootBits_twin_sharp (b K W : ℕ) :
    IsTwin rootP 3 (fun xs _ => xs = [(b : ℤ), (K : ℤ), (W : ℤ)])
      (fun _ _ => encL (cbits W (Refined.PhaseC.rootRe b K) ++ cbits W (Refined.PhaseC.rootIm b K)))
      (fun _ => rootW b K W) (fun _ => 0) where
  ws := rootP_ws
  run xs m _ hp := by subst hp; exact rootP_run m
  work xs m _ hp := by subst hp; exact rootP_work_sharp m
  fits Z xs m _ hp _ hE hM h1 h2 := by
    subst hp
    have hF := rootP_fits h1 h2
    have hlit : rootP.Lit Z := lit_of_lmax rootP (lt_of_le_of_lt rootP_lmax (by unfold rootW at h1; omega))
    exact ⟨hF, memB_run rootP _ m hlit hE hM hF⟩

/-- **The root bits twin, explicit form**: program `rootP`, work `3000 (K + 1) (b + W + 1)^3`, width bound
`0` (stronger than the target `(b + K + W + 2).size + C`). -/
theorem rootBits_twin_explicit (b K W : ℕ) :
    IsTwin rootP 3 (fun xs _ => xs = [(b : ℤ), (K : ℤ), (W : ℤ)])
      (fun _ _ => encL (cbits W (Refined.PhaseC.rootRe b K) ++ cbits W (Refined.PhaseC.rootIm b K)))
      (fun _ => 3000 * (K + 1) * (b + W + 1) ^ 3) (fun _ => 0) :=
  TW5.weaken (rootBits_twin_sharp b K W) (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rootW_le b K W) (fun _ _ _ _ => le_rfl)

end Root

end W5aa

end LP

end IBC

namespace RandomSubcubic

namespace FrontTwin

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

/--
**The bits of the root numerators** `rootRe b K`, `rootIm b K` below `W` (two's complement), by
bit-serial half-angle iteration (`halfAngle`: `qsqrt`, `rndQ`).
-/
theorem rootBits_twin_pf : ∃ (T : LProg) (C : ℕ), ∀ (b K W : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(b : ℤ), (K : ℤ), (W : ℤ)])
      (fun _ _ => encL (cbits W (Refined.PhaseC.rootRe b K) ++ cbits W (Refined.PhaseC.rootIm b K)))
      (fun _ => C * (K + 1) * (b + W + 1) ^ 3) (fun _ => (b + K + W + 2).size + C) :=
  ⟨W5aa.rootP, 3000, fun b K W => TW5.weaken (W5aa.rootBits_twin_explicit b K W) (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => Nat.zero_le _)⟩

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

