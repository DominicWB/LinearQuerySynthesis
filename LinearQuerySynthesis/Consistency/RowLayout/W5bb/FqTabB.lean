import LinearQuerySynthesis.Consistency.RowLayout.W5bb.FqTabA
set_option autoImplicit false

/-!
# Part B: the coordinates `(a + 1)^(l + 1) % P` at `a · L + l`

The inner loop keeps the current power on the heap top (`top`): it writes the top `r` and pushes
`r · ((a + 1) % P) % P`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace FqTabTw

open Exec Gen

/-- The heap top. -/
def top (m : Mem) : ℤ := m.heap.getD (m.heap.length - 1) 0

theorem top_snoc (b h : List ℤ) (v : ℤ) : top ⟨b, h ++ [v]⟩ = v := by
  simp [top]

theorem run_bodyB2 (x0 x1 x2 x3 x4 x5 x6 : ℤ) (m : Mem) :
    bodyB2.run [x0, x1, x2, x3, x4, x5, x6] m = ⟨m.buf ++ [top m], m.heap ++ [top m * x5 % x2]⟩ := by
  have e : ((m.heap.length : ℤ) - 1).toNat = m.heap.length - 1 := by omega
  simp [bodyB2, LProg.run, Atom.ev, Op.app, top, e]

theorem work_bodyB2 (env : List ℤ) (m : Mem) : bodyB2.work env m = 10 := by
  simp [bodyB2, LProg.work]

theorem fits_bodyB2 (x0 x1 x2 x3 x4 x5 x6 : ℤ) (m : Mem) (Z : ℕ) (hpos : 0 < m.heap.length)
    (h1 : m.buf.length + 1 < 2 ^ Z) (h2 : m.heap.length + 1 < 2 ^ Z)
    (hmul : (top m * x5).natAbs < 2 ^ Z) (hmod : (top m * x5 % x2).natAbs < 2 ^ Z) :
    bodyB2.Fits Z [x0, x1, x2, x3, x4, x5, x6] m := by
  have e : ((m.heap.length : ℤ) - 1).toNat = m.heap.length - 1 := by omega
  simp only [top] at hmul hmod
  simp [bodyB2, LProg.Fits, LProg.run, Atom.ev, Op.app, e]
  refine ⟨by omega, by omega, h1, hmul, hmod, h2⟩

/-- The parameters of the inner body: `[s, L, P, a, a + 1, (a + 1) % P, l]`, a nonempty heap with a
top below `P`. -/
def preB2 (s L P : ℕ) (ys : List ℤ) (m : Mem) : Prop :=
  ∃ a l : ℕ, ys = [(s : ℤ), (L : ℤ), (P : ℤ), (a : ℤ), (a : ℤ) + 1, ((a : ℤ) + 1) % (P : ℤ), (l : ℤ)] ∧
    0 < m.heap.length ∧ ∃ v : ℕ, v < P ∧ top m = (v : ℤ)

theorem ymod (a P : ℕ) : ((a : ℤ) + 1) % (P : ℤ) = (((a + 1) % P : ℕ) : ℤ) := by push_cast; rfl

theorem twin_bodyB2 (s L P : ℕ) (hP : 0 < P) :
    IsTwin bodyB2 7 (preB2 s L P) (fun _ m => [top m]) (fun _ => 10) (fun _ => 2 * P.size) := by
  have hsz : 0 < P.size := Nat.size_pos.2 hP
  refine isTwin_direct ?_ ?_ ?_ ?_ ?_
  · simp [bodyB2, LProg.WS, Atom.WS]
  · intro xs m Z _ hZ
    simp only [bodyB2, LProg.Lit, Atom.Lit, and_true, true_and]
    simpa using Nat.one_lt_two_pow (n := Z) (by omega)
  · rintro xs m - ⟨a, l, rfl, -, -⟩
    rw [run_bodyB2]
  · rintro xs m - -
    rw [work_bodyB2]
  · rintro Z xs m - ⟨a, l, rfl, hpos, v, hv, htop⟩ hB - hM h1 h2
    have hy : (a + 1) % P < P := Nat.mod_lt _ hP
    have hPZ : P < 2 ^ Z :=
      lt_of_lt_of_le (Nat.lt_size_self P) (Nat.pow_le_pow_right (by norm_num) (by omega))
    apply fits_bodyB2 _ _ _ _ _ _ _ m Z hpos (by omega) (by omega)
    · rw [htop, ymod]
      exact mul_lt_of_size hB hv hy.le
    · rw [htop, ymod, ← Int.natCast_mul, ← Int.natCast_emod, Int.natAbs_natCast]
      exact lt_trans (Nat.mod_lt _ hP) hPZ

/-- The parameters of the inner loop: `[s, L, P, a, a + 1, (a + 1) % P]`, the heap top `(a + 1) % P`. -/
def preBL (s L P : ℕ) (ys : List ℤ) (m : Mem) : Prop :=
  ∃ a : ℕ, ys = [(s : ℤ), (L : ℤ), (P : ℤ), (a : ℤ), (a : ℤ) + 1, ((a : ℤ) + 1) % (P : ℤ)] ∧
    0 < m.heap.length ∧ top m = (((a + 1) % P : ℕ) : ℤ)

theorem twin_loopB2 (s L P : ℕ) (hP : 0 < P) :
    IsTwin (.loop (.var 1) bodyB2) 6 (preBL s L P)
      (fun ys _ => (List.range L).map fun l => (((((ys.getD 3 0).toNat + 1) ^ (l + 1)) % P : ℕ) : ℤ))
      (fun _ => 2 + 12 * L) (fun _ => 2 * P.size) := by
  refine TW5.loop (.var 1) (show 1 < 6 by omega) (twin_bodyB2 s L P hP)
    (fun ys _ l m' => ∃ a : ℕ, ys = [(s : ℤ), (L : ℤ), (P : ℤ), (a : ℤ), (a : ℤ) + 1, ((a : ℤ) + 1) % (P : ℤ)] ∧
      0 < m'.heap.length ∧ top m' = ((((a + 1) ^ (l + 1)) % P : ℕ) : ℤ))
    (fun ys l => [(((((ys.getD 3 0).toNat + 1) ^ (l + 1)) % P : ℕ) : ℤ)]) ?_ ?_ ?_ ?_ ?_ rfl
  · rintro ys m - ⟨a, rfl, hpos, htop⟩
    exact ⟨a, rfl, hpos, by rw [htop, pow_one]⟩
  · rintro ys m l m' - - - ⟨a, rfl, hpos, htop⟩
    refine ⟨⟨a, l, by simp, hpos, _, Nat.mod_lt _ hP, htop⟩, by simp [htop], ⟨a, rfl, ?_, ?_⟩⟩
    · simp only [List.cons_append, List.nil_append, run_bodyB2]
      simp
    · simp only [List.cons_append, List.nil_append, run_bodyB2, top_snoc]
      rw [htop, ymod, ← Int.natCast_mul, ← Int.natCast_emod, ← Nat.mul_mod, ← pow_succ]
  · rintro ys m - ⟨a, rfl, -, -⟩
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact List.map_eq_flatMap
  · rintro ys m - ⟨a, rfl, -, -⟩
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    omega
  · intro _ _ _ _ _ _
    exact le_refl _

/-- The parameters after the two binds of the outer body: `[s, L, P, a, a + 1, (a + 1) % P]`. -/
def preB6 (s L P : ℕ) (ys : List ℤ) (_ : Mem) : Prop :=
  ∃ a : ℕ, ys = [(s : ℤ), (L : ℤ), (P : ℤ), (a : ℤ), (a : ℤ) + 1, ((a : ℤ) + 1) % (P : ℤ)]

/-- The coordinates of the row of `a = ys[3]`. -/
def rowB (P L : ℕ) (ys : List ℤ) : List ℤ :=
  (List.range L).map fun l => (((((ys.getD 3 0).toNat + 1) ^ (l + 1)) % P : ℕ) : ℤ)

theorem twin_seqB (s L P : ℕ) (hP : 0 < P) :
    IsTwin (.seq (.push (.var 5)) (.loop (.var 1) bodyB2)) 6 (preB6 s L P) (fun ys _ => rowB P L ys)
      (fun _ => 2 + (2 + 12 * L)) (fun _ => max 0 (2 * P.size)) := by
  refine TW5.seq (TW5.push (.var 5) (show 5 < 6 by omega) (preB6 s L P)) (twin_loopB2 s L P hP) ?_ ?_
  · rintro ys m - ⟨a, rfl⟩
    refine ⟨⟨a, rfl⟩, a, rfl, by simp [LProg.run], ?_⟩
    show top ⟨m.buf, m.heap ++ [_]⟩ = _
    rw [top_snoc]
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero]
    exact ymod a P
  · intro ys m _ _
    simp [rowB]

/-- The parameters after the first bind of the outer body: `[s, L, P, a, a + 1]`. -/
def preB5 (s L P : ℕ) (ys : List ℤ) (_ : Mem) : Prop :=
  ∃ a : ℕ, ys = [(s : ℤ), (L : ℤ), (P : ℤ), (a : ℤ), (a : ℤ) + 1]

theorem twin_bindB5 (s L P : ℕ) (hP : 0 < P) :
    IsTwin (.bind .mod (.var 4) (.var 2) (.seq (.push (.var 5)) (.loop (.var 1) bodyB2))) 5 (preB5 s L P)
      (fun ys _ => rowB P L ys) (fun _ => 5 + 12 * L) (fun _ => 2 * P.size) := by
  refine TW5.weaken ((twin_seqB s L P hP).bind .mod (a := .var 4) (b := .var 2) (show 4 < 5 by omega) (show 2 < 5 by omega) ?_
    (fun _ => 5 + 12 * L) (fun _ => 2 * P.size) (by intro _ _ _ _; omega) ?_) (fun _ _ _ h => h) ?_
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)
  · rintro ys m - ⟨a, rfl⟩
    exact ⟨a, by simp [Atom.ev, Op.app]⟩
  · rintro Z ys m - ⟨a, rfl⟩ hB hE - - -
    refine ⟨?_, by simpa using hB⟩
    have ha := hE ((a : ℤ) + 1) (by simp)
    simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
    rw [ymod, Int.natAbs_natCast]
    have := Nat.mod_le (a + 1) P
    omega
  · rintro ys m - ⟨a, rfl⟩
    simp [rowB]

theorem twin_bodyB (s L P : ℕ) (hP : 0 < P) :
    IsTwin bodyB 4 (preA s L P) (fun ys _ => rowB P L ys) (fun _ => 6 + 12 * L) (fun _ => 2 * P.size) := by
  refine TW5.weaken ((twin_bindB5 s L P hP).bind .add (a := .var 3) (b := .lit 1) (show 3 < 4 by omega) trivial ?_
    (fun _ => 6 + 12 * L) (fun _ => 2 * P.size) (by intro _ _ _ _; omega) ?_) (fun _ _ _ h => h) ?_
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)
  · rintro ys m - ⟨a, -, rfl⟩
    exact ⟨a, by simp [Atom.ev, Op.app]⟩
  · rintro Z ys m - ⟨a, ha, rfl⟩ hB hE - - -
    refine ⟨?_, hB⟩
    have hs := hE (s : ℤ) (by simp)
    simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
    omega
  · rintro ys m - ⟨a, -, rfl⟩
    simp [rowB]

/-- **The coordinates**: `(a + 1)^(l + 1) % P` at `a · L + l`. -/
theorem twin_fqB (s L P : ℕ) (hP : 0 < P) :
    IsTwin fqB 3 (fun xs _ => xs = [(s : ℤ), (L : ℤ), (P : ℤ)])
      (fun _ _ => (List.range (s * L)).map (fun i => ((((i / L + 1) ^ (i % L + 1)) % P : ℕ) : ℤ)))
      (fun _ => 2 + s * (8 + 12 * L)) (fun _ => 2 * P.size) := by
  refine TW5.loop (.var 0) (show 0 < 3 by omega) (twin_bodyB s L P hP) (fun _ _ _ _ => True)
    (fun _ a => (List.range L).map (fun l => ((((a + 1) ^ (l + 1)) % P : ℕ) : ℤ)))
    (fun _ _ _ _ => trivial) ?_ ?_ ?_ ?_ rfl
  · rintro xs m i m' - rfl hi -
    simp only [Atom.ev, List.getD_cons_zero, Int.toNat_natCast] at hi
    exact ⟨⟨i, hi, by simp⟩, by simp [rowB], trivial⟩
  · rintro xs m - rfl
    simp only [Atom.ev, List.getD_cons_zero, Int.toNat_natCast]
    exact range_mul_map (fun a l => ((((a + 1) ^ (l + 1)) % P : ℕ) : ℤ)) L s
  · rintro xs m - rfl
    simp only [Atom.ev, List.getD_cons_zero, Int.toNat_natCast, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    apply le_of_eq
    ring
  · intro _ _ _ _ _ _
    exact le_refl _

end FqTabTw

end LP

end IBC

end LinearQuerySynthesis
