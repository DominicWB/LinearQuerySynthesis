import LinearQuerySynthesis.Consistency.RowLayout.W5bb.FqTabProg
set_option autoImplicit false

/-!
# Part A: arithmetic, a direct twin rule, the points

* `iv P j = ((j: ZMod P)⁻¹).val` (`FqC.QPar.invP`): `iv_small` (`j % P ≤ 1`), `iv_rec` (the recurrence
  `iv P j = (P - (P / r) · iv P (P % r) % P) % P` at `r = j % P ≥ 2`, `P` prime).
* `range_mul_map`: the row-major table of `f a l`, `a < s`, `l < L`, is the concatenation of its rows.
* `isTwin_direct`: a twin from its run, work and `Fits` (the memory bound by `memB_run`).
* `twin_fqA`: the points.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace FqTabTw

open Exec Gen

/-! ### Arithmetic -/

/-- The inverse of `j` modulo `P` (`FqC.QPar.invP` at the prime `P`). -/
def iv (P j : ℕ) : ℕ := ((j : ZMod P)⁻¹).val

theorem iv_small (P j : ℕ) (hP : P.Prime) (h : j % P ≤ 1) : iv P j = j % P := by
  have := Fact.mk hP
  have e : ((j : ZMod P))⁻¹ = ((j % P : ℕ) : ZMod P) := by
    rw [ZMod.natCast_mod]
    rcases (show j % P = 0 ∨ j % P = 1 by omega) with h0 | h1
    · have : (j : ZMod P) = 0 := by rw [← ZMod.natCast_mod, h0, Nat.cast_zero]
      rw [this, inv_zero]
    · have : (j : ZMod P) = 1 := by rw [← ZMod.natCast_mod, h1, Nat.cast_one]
      rw [this, inv_one]
  rw [iv, e, ZMod.val_natCast, Nat.mod_mod]

theorem iv_zero (P : ℕ) : iv P 0 = 0 := by simp [iv, ZMod.inv_zero]

theorem iv_lt (P j : ℕ) (hP : 0 < P) : iv P j < P := by
  have : NeZero P := ⟨by omega⟩
  exact ZMod.val_lt _

/-- **The recurrence of the inverses** modulo a prime. -/
theorem iv_rec (P j : ℕ) (hP : P.Prime) (h : 2 ≤ j % P) :
    iv P j = (P - P / (j % P) * iv P (P % (j % P)) % P) % P := by
  have := Fact.mk hP
  have hrP : j % P < P := Nat.mod_lt _ hP.pos
  have hqt : j % P * (P / (j % P)) + P % (j % P) = P := Nat.div_add_mod P (j % P)
  have ht0 : P % (j % P) ≠ 0 := by
    intro h0
    rcases hP.eq_one_or_self_of_dvd (j % P) (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
  have htP : P % (j % P) < P := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hrP.le
  have htZ : ((P % (j % P) : ℕ) : ZMod P) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact ht0 (Nat.eq_zero_of_dvd_of_lt hd htP)
  have hxP : P / (j % P) * iv P (P % (j % P)) % P < P := Nat.mod_lt _ hP.pos
  have hv : (((P - P / (j % P) * iv P (P % (j % P)) % P) % P : ℕ) : ZMod P) =
      ((j % P : ℕ) : ZMod P)⁻¹ := by
    rw [ZMod.natCast_mod, Nat.cast_sub hxP.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod,
      Nat.cast_mul, iv, ZMod.natCast_zmod_val]
    symm
    apply inv_eq_of_mul_eq_one_right
    have hP0 : (((j % P * (P / (j % P)) + P % (j % P) : ℕ)) : ZMod P) = 0 := by
      rw [hqt, ZMod.natCast_self]
    push_cast at hP0
    have e1 : ((j % P : ℕ) : ZMod P) * ((P / (j % P) : ℕ) : ZMod P) = -((P % (j % P) : ℕ) : ZMod P) := by
      linear_combination hP0
    calc ((j % P : ℕ) : ZMod P) * -(((P / (j % P) : ℕ) : ZMod P) * (((P % (j % P) : ℕ) : ZMod P))⁻¹)
        = -((((j % P : ℕ) : ZMod P) * ((P / (j % P) : ℕ) : ZMod P)) *
            (((P % (j % P) : ℕ) : ZMod P))⁻¹) := by ring
      _ = ((P % (j % P) : ℕ) : ZMod P) * (((P % (j % P) : ℕ) : ZMod P))⁻¹ := by rw [e1]; ring
      _ = 1 := mul_inv_cancel₀ htZ
  have hj : (j : ZMod P) = ((j % P : ℕ) : ZMod P) := (ZMod.natCast_mod j P).symm
  rw [iv, hj, ← hv, ZMod.val_natCast, Nat.mod_mod]

/-- `P · P < 2 ^ Z` at `2 · size P ≤ Z`. -/
theorem mul_lt_of_size {P Z v y : ℕ} (hZ : 2 * P.size ≤ Z) (hv : v < P) (hy : y ≤ P) :
    v * y < 2 ^ Z := by
  have h1 := Nat.lt_size_self P
  have h2 : 2 ^ (2 * P.size) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  have h3 : v * y < 2 ^ P.size * 2 ^ P.size := by
    calc v * y ≤ v * P := Nat.mul_le_mul_left _ hy
      _ < 2 ^ P.size * 2 ^ P.size := by
        rcases Nat.eq_zero_or_pos P with h0 | h0
        · omega
        · exact Nat.mul_lt_mul'' (by omega) h1
  rw [← pow_add, ← two_mul] at h3
  omega

/-- The row-major table is the concatenation of its rows. -/
theorem range_mul_map {α : Type} (f : ℕ → ℕ → α) (L : ℕ) :
    ∀ s : ℕ, (List.range (s * L)).map (fun i => f (i / L) (i % L)) =
      (List.range s).flatMap (fun a => (List.range L).map (f a))
  | 0 => by simp
  | s + 1 => by
    rw [Nat.succ_mul, List.range_add, List.map_append, range_mul_map f L s, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, List.map_map]
    congr 1
    apply List.map_congr_left
    intro l hl
    have hl' : l < L := List.mem_range.1 hl
    have e1 : (s * L + l) / L = s := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hl', Nat.zero_add]
    have e2 : (s * L + l) % L = l := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl']
    simp only [Function.comp_apply, e1, e2]

/-! ### A twin from its run, work and fits -/

theorem isTwin_direct {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (hws : T.WS k) (hlit : ∀ xs m Z, pre xs m → B xs ≤ Z → T.Lit Z)
    (hrun : ∀ xs m, xs.length = k → pre xs m → (T.run xs m).buf = m.buf ++ out xs m)
    (hwork : ∀ xs m, xs.length = k → pre xs m → T.work xs m ≤ W xs)
    (hfits : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z → T.Fits Z xs m) :
    IsTwin T k pre out W B where
  ws := hws
  run := hrun
  work := hwork
  fits Z xs m hk hp hB hE hM h1 h2 := by
    have F := hfits Z xs m hk hp hB hE hM h1 h2
    exact ⟨F, memB_run T xs m (hlit xs m Z hp hB) hE hM F⟩

theorem envB_get {Z : ℕ} {xs : List ℤ} (hE : EnvB Z xs) {x : ℤ} (hx : x ∈ xs) : x.natAbs < 2 ^ Z := hE x hx

/-! ### The points -/

/-- The parameters of the points body: `[s, L, P, a]`, `a < s`. -/
def preA (s L P : ℕ) (ys : List ℤ) (_ : Mem) : Prop :=
  ∃ a : ℕ, a < s ∧ ys = [(s : ℤ), (L : ℤ), (P : ℤ), (a : ℤ)]

theorem run_bodyA (s L P a : ℕ) (m : Mem) :
    bodyA.run [(s : ℤ), (L : ℤ), (P : ℤ), (a : ℤ)] m = ⟨m.buf ++ [(((a + 1) % P : ℕ) : ℤ)], m.heap⟩ := by
  simp [bodyA, LProg.run, Atom.ev, Op.app]

theorem twin_bodyA (s L P : ℕ) :
    IsTwin bodyA 4 (preA s L P) (fun ys _ => [((((ys.getD 3 0).toNat + 1) % P : ℕ) : ℤ)])
      (fun _ => 4) (fun _ => 1) := by
  refine isTwin_direct ?_ ?_ ?_ ?_ ?_
  · simp [bodyA, LProg.WS, Atom.WS]
  · intro xs m Z _ hZ
    simp only [bodyA, LProg.Lit, Atom.Lit, and_true, true_and]
    simpa using Nat.one_lt_two_pow (n := Z) (by omega)
  · rintro xs m - ⟨a, -, rfl⟩
    rw [run_bodyA]
    simp
  · rintro xs m - ⟨a, -, rfl⟩
    simp [bodyA, LProg.work]
  · rintro Z xs m - ⟨a, ha, rfl⟩ - hE hM h1 -
    have hs := envB_get hE (x := (s : ℤ)) (by simp)
    simp only [Int.natAbs_natCast] at hs
    have hm : (a + 1) % P ≤ a + 1 := Nat.mod_le _ _
    simp only [bodyA, LProg.Fits, Atom.ev, Op.app]
    simp
    refine ⟨by omega, ?_, by omega⟩
    rw [← Int.natCast_add_one, ← Int.natCast_emod, Int.natAbs_natCast]
    omega

theorem twin_fqA (s L P : ℕ) :
    IsTwin fqA 3 (fun xs _ => xs = [(s : ℤ), (L : ℤ), (P : ℤ)])
      (fun _ _ => (List.range s).map (fun a => (((a + 1) % P : ℕ) : ℤ))) (fun _ => 2 + 6 * s) (fun _ => 1) := by
  refine TW5.loop (.var 0) (show 0 < 3 by omega) (twin_bodyA s L P) (fun _ _ _ _ => True)
    (fun _ i => [(((i + 1) % P : ℕ) : ℤ)]) (fun _ _ _ _ => trivial) ?_ ?_ ?_ ?_ rfl
  · rintro xs m i m' - rfl hi -
    simp only [Atom.ev, List.getD_cons_zero, Int.toNat_natCast] at hi
    refine ⟨⟨i, hi, by simp⟩, by simp, trivial⟩
  · rintro xs m - rfl
    simp only [Atom.ev, List.getD_cons_zero, Int.toNat_natCast]
    rw [List.map_eq_flatMap]
  · rintro xs m - rfl
    simp only [Atom.ev, List.getD_cons_zero, Int.toNat_natCast, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    omega
  · intro _ _ _ _ _ _
    exact le_refl _

end FqTabTw

end LP

end IBC

end LinearQuerySynthesis
