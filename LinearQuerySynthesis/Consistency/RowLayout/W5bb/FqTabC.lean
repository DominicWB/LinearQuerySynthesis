import LinearQuerySynthesis.Consistency.RowLayout.W3i.TwinComb
import LinearQuerySynthesis.Consistency.RowLayout.W5bb.FqTabA
set_option autoImplicit false

/-!
# Part C: the inverses `j⁻¹ mod P`, `j ≤ L`

The loop over `i < L` computes the inverse of `j = i + 1` from the table of the inverses of `0, …, i`
on the heap from `base` (`iv_rec`), writes it and pushes it.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace FqTabTw

open Exec Gen

/-! ### Generic runs, works and fits of the bodies -/

theorem run_bodyCS (x0 x1 x2 x3 x4 x5 x6 x7 : ℤ) (m : Mem) :
    bodyCS.run [x0, x1, x2, x3, x4, x5, x6, x7] m = ⟨m.buf ++ [x6], m.heap ++ [x6]⟩ := by
  simp [bodyCS, LProg.run, Atom.ev]

/-- The value of the general case. -/
def vCG (x2 x3 x6 : ℤ) (h : List ℤ) : ℤ := (x2 - x2 / x6 * h.getD (x3 + x2 % x6).toNat 0 % x2) % x2

theorem run_bodyCG (x0 x1 x2 x3 x4 x5 x6 x7 : ℤ) (m : Mem) :
    bodyCG.run [x0, x1, x2, x3, x4, x5, x6, x7] m =
      ⟨m.buf ++ [vCG x2 x3 x6 m.heap], m.heap ++ [vCG x2 x3 x6 m.heap]⟩ := by
  simp [bodyCG, LProg.run, Atom.ev, Op.app, vCG]

theorem run_bodyCJ (x0 x1 x2 x3 x4 x5 : ℤ) (m : Mem) :
    bodyCJ.run [x0, x1, x2, x3, x4, x5] m =
      if 1 < x5 % x2 then bodyCG.run [x0, x1, x2, x3, x4, x5, x5 % x2, 1] m
      else bodyCS.run [x0, x1, x2, x3, x4, x5, x5 % x2, 0] m := by
  by_cases h : 1 < x5 % x2
  · simp [bodyCJ, LProg.run, Atom.ev, Op.app, h]
  · simp [bodyCJ, LProg.run, Atom.ev, Op.app, h]

theorem work_bodyC (env : List ℤ) (m : Mem) : bodyC.work env m ≤ 17 := by
  simp only [bodyC, bodyCJ, bodyCG, bodyCS, LProg.work]
  split <;> omega

theorem fits_bodyCS (x0 x1 x2 x3 x4 x5 x6 x7 : ℤ) (m : Mem) (Z : ℕ) (h1 : m.buf.length + 1 < 2 ^ Z)
    (h2 : m.heap.length + 1 < 2 ^ Z) : bodyCS.Fits Z [x0, x1, x2, x3, x4, x5, x6, x7] m := by
  simp only [bodyCS, LProg.Fits, LProg.run]
  exact ⟨h1, h2⟩

theorem fits_bodyCG (x0 x1 x2 x3 x4 x5 x6 x7 : ℤ) (m : Mem) (Z : ℕ)
    (hd : (x2 / x6).natAbs < 2 ^ Z) (hm : (x2 % x6).natAbs < 2 ^ Z) (ha : (x3 + x2 % x6).natAbs < 2 ^ Z)
    (hg : (x3 + x2 % x6).toNat < m.heap.length)
    (hmul : (x2 / x6 * m.heap.getD (x3 + x2 % x6).toNat 0).natAbs < 2 ^ Z)
    (hmod : (x2 / x6 * m.heap.getD (x3 + x2 % x6).toNat 0 % x2).natAbs < 2 ^ Z)
    (hsub : (x2 - x2 / x6 * m.heap.getD (x3 + x2 % x6).toNat 0 % x2).natAbs < 2 ^ Z)
    (hv : (vCG x2 x3 x6 m.heap).natAbs < 2 ^ Z)
    (h1 : m.buf.length + 1 < 2 ^ Z) (h2 : m.heap.length + 1 < 2 ^ Z) :
    bodyCG.Fits Z [x0, x1, x2, x3, x4, x5, x6, x7] m := by
  simp only [vCG] at hv
  simp only [bodyCG, LProg.Fits, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero]
  exact ⟨hd, hm, ha, hg, hmul, hmod, hsub, hv, h1, h2⟩

theorem fits_bodyCJ (x0 x1 x2 x3 x4 x5 : ℤ) (m : Mem) (Z : ℕ) (hZ : 1 ≤ Z)
    (hm : (x5 % x2).natAbs < 2 ^ Z)
    (hG : 1 < x5 % x2 → bodyCG.Fits Z [x0, x1, x2, x3, x4, x5, x5 % x2, 1] m)
    (hS : ¬ 1 < x5 % x2 → bodyCS.Fits Z [x0, x1, x2, x3, x4, x5, x5 % x2, 0] m) :
    bodyCJ.Fits Z [x0, x1, x2, x3, x4, x5] m := by
  have h1 : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  simp only [bodyCJ, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨hm, ?_, ?_⟩
  · have : (if 1 < x5 % x2 then (1 : ℤ) else 0).natAbs ≤ 1 := by split <;> simp
    omega
  · by_cases h : 1 < x5 % x2
    · simp only [h, ite_true, ne_eq, one_ne_zero, not_false_eq_true]
      exact hG h
    · simp only [h, ite_false, ne_eq, not_true_eq_false]
      exact hS h

/-! ### The inverse of `j = i + 1` -/

section Inv

variable {P base i : ℕ} {m : Mem}

theorem heap_read (htab : ∀ t ≤ i, m.heap.getD (base + t) 0 = (iv P t : ℤ))
    (h2 : 2 ≤ (i + 1) % P) :
    m.heap.getD (((base : ℤ) + (P : ℤ) % (((i + 1) % P : ℕ) : ℤ)).toNat) 0 =
      (iv P (P % ((i + 1) % P)) : ℤ) := by
  have e : ((base : ℤ) + (P : ℤ) % (((i + 1) % P : ℕ) : ℤ)).toNat = base + P % ((i + 1) % P) := by
    rw [← Int.natCast_emod, ← Int.natCast_add, Int.toNat_natCast]
  rw [e]
  apply htab
  have := Nat.mod_lt P (show 0 < (i + 1) % P by omega)
  have := Nat.mod_le (i + 1) P
  omega

theorem vCG_eq (htab : ∀ t ≤ i, m.heap.getD (base + t) 0 = (iv P t : ℤ)) (hP : P.Prime)
    (h2 : 2 ≤ (i + 1) % P) :
    vCG (P : ℤ) (base : ℤ) (((i + 1) % P : ℕ) : ℤ) m.heap = (iv P (i + 1) : ℤ) := by
  have hx : P / ((i + 1) % P) * iv P (P % ((i + 1) % P)) % P ≤ P := (Nat.mod_lt _ hP.pos).le
  rw [vCG, heap_read htab h2, iv_rec P (i + 1) hP h2]
  push_cast [Nat.cast_sub hx]
  rfl

end Inv

/-- **The body of the inverses** at `[s, L, P, base, i]` with the table of `0, …, i` from `base`. -/
theorem run_bodyC (s L P base i : ℕ) (hP : P.Prime) (m : Mem)
    (htab : ∀ t ≤ i, m.heap.getD (base + t) 0 = (iv P t : ℤ)) :
    bodyC.run [(s : ℤ), (L : ℤ), (P : ℤ), (base : ℤ), (i : ℤ)] m =
      ⟨m.buf ++ [(iv P (i + 1) : ℤ)], m.heap ++ [(iv P (i + 1) : ℤ)]⟩ := by
  have e1 : bodyC.run [(s : ℤ), (L : ℤ), (P : ℤ), (base : ℤ), (i : ℤ)] m =
      bodyCJ.run [(s : ℤ), (L : ℤ), (P : ℤ), (base : ℤ), (i : ℤ), ((i + 1 : ℕ) : ℤ)] m := rfl
  have e2 : ((i + 1 : ℕ) : ℤ) % (P : ℤ) = (((i + 1) % P : ℕ) : ℤ) := rfl
  rw [e1, run_bodyCJ, e2]
  by_cases h2 : 2 ≤ (i + 1) % P
  · have hlt : (1 : ℤ) < (((i + 1) % P : ℕ) : ℤ) := by exact_mod_cast h2
    rw [ite_eq_left hlt, run_bodyCG, vCG_eq htab hP h2]
  · have hlt : ¬ (1 : ℤ) < (((i + 1) % P : ℕ) : ℤ) := by exact_mod_cast h2
    rw [ite_eq_right hlt, run_bodyCS, iv_small P (i + 1) hP (by omega)]

theorem fits_bodyC (s L P base i Z : ℕ) (hP : P.Prime) (m : Mem) (hZ : 2 * P.size ≤ Z)
    (hi : i + 1 < 2 ^ Z) (hlen : m.heap.length = base + 1 + i) (hh : m.heap.length + 1 < 2 ^ Z)
    (hb : m.buf.length + 1 < 2 ^ Z) (htab : ∀ t ≤ i, m.heap.getD (base + t) 0 = (iv P t : ℤ)) :
    bodyC.Fits Z [(s : ℤ), (L : ℤ), (P : ℤ), (base : ℤ), (i : ℤ)] m := by
  have hP0 := hP.pos
  have hs2 : 2 ≤ P.size := by
    have := Nat.lt_size_self P
    by_contra hc
    have : 2 ^ P.size ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hP.two_le
    omega
  have hPZ : P < 2 ^ Z :=
    lt_of_lt_of_le (Nat.lt_size_self P) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hr : (i + 1) % P ≤ i + 1 := Nat.mod_le _ _
  have hrP : (i + 1) % P < P := Nat.mod_lt _ hP0
  have e1 : bodyC.Fits Z [(s : ℤ), (L : ℤ), (P : ℤ), (base : ℤ), (i : ℤ)] m ↔
      ((i : ℤ) + 1).natAbs < 2 ^ Z ∧
        bodyCJ.Fits Z [(s : ℤ), (L : ℤ), (P : ℤ), (base : ℤ), (i : ℤ), ((i + 1 : ℕ) : ℤ)] m := Iff.rfl
  rw [e1]
  refine ⟨by omega, ?_⟩
  have e2 : ((i + 1 : ℕ) : ℤ) % (P : ℤ) = (((i + 1) % P : ℕ) : ℤ) := rfl
  apply fits_bodyCJ _ _ _ _ _ _ m Z (by omega)
  · rw [e2, Int.natAbs_natCast]; omega
  · intro hlt
    rw [e2] at hlt ⊢
    have h2 : 2 ≤ (i + 1) % P := by exact_mod_cast hlt
    have hg := heap_read htab h2
    have hiv := iv_lt P (P % ((i + 1) % P)) hP0
    have hvv := iv_lt P (i + 1) hP0
    have ht : P % ((i + 1) % P) < (i + 1) % P := Nat.mod_lt _ (by omega)
    have e3 : ((base : ℤ) + (P : ℤ) % (((i + 1) % P : ℕ) : ℤ)) = ((base + P % ((i + 1) % P) : ℕ) : ℤ) := by
      push_cast; rfl
    apply fits_bodyCG _ _ _ _ _ _ _ _ m Z
    · rw [← Int.natCast_ediv, Int.natAbs_natCast]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hPZ
    · rw [← Int.natCast_emod, Int.natAbs_natCast]
      exact lt_of_le_of_lt (Nat.mod_le _ _) hPZ
    · rw [e3, Int.natAbs_natCast]; omega
    · rw [e3, Int.toNat_natCast]; omega
    · rw [hg, ← Int.natCast_ediv, ← Int.natCast_mul, Int.natAbs_natCast, Nat.mul_comm]
      exact mul_lt_of_size hZ hiv (Nat.div_le_self _ _)
    · rw [hg, ← Int.natCast_ediv, ← Int.natCast_mul, ← Int.natCast_emod, Int.natAbs_natCast]
      exact lt_trans (Nat.mod_lt _ hP0) hPZ
    · rw [hg, ← Int.natCast_ediv, ← Int.natCast_mul, ← Int.natCast_emod]
      have hx := Nat.mod_lt (P / ((i + 1) % P) * iv P (P % ((i + 1) % P))) hP0
      rw [← Nat.cast_sub hx.le, Int.natAbs_natCast]
      omega
    · rw [vCG_eq htab hP h2, Int.natAbs_natCast]; omega
    · exact hb
    · exact hh
  · intro _
    exact fits_bodyCS _ _ _ _ _ _ _ _ m Z hb hh

/-! ### The twins -/

/-- The parameters of the inverses body: `[s, L, P, base, i]`, `i < L`, the table of `0, …, i`. -/
def preCB (s L P : ℕ) (ys : List ℤ) (m : Mem) : Prop :=
  ∃ base i : ℕ, ys = [(s : ℤ), (L : ℤ), (P : ℤ), (base : ℤ), (i : ℤ)] ∧ i < L ∧
    m.heap.length = base + 1 + i ∧ ∀ t ≤ i, m.heap.getD (base + t) 0 = (iv P t : ℤ)

theorem twin_bodyC (s L P : ℕ) (hP : P.Prime) :
    IsTwin bodyC 5 (preCB s L P) (fun ys _ => [(iv P ((ys.getD 4 0).toNat + 1) : ℤ)]) (fun _ => 17)
      (fun _ => 2 * P.size) := by
  have hsz : 0 < P.size := Nat.size_pos.2 hP.pos
  refine isTwin_direct ?_ ?_ ?_ ?_ ?_
  · simp [bodyC, bodyCJ, bodyCG, bodyCS, LProg.WS, Atom.WS]
  · intro xs m Z _ hZ
    have h1 : (1 : ℤ).natAbs < 2 ^ Z := by simpa using Nat.one_lt_two_pow (n := Z) (by omega)
    simp only [bodyC, bodyCJ, bodyCG, bodyCS, LProg.Lit, Atom.Lit, and_true, true_and]
    exact ⟨h1, h1⟩
  · rintro xs m - ⟨base, i, rfl, -, -, htab⟩
    rw [run_bodyC s L P base i hP m htab]
    simp
  · intro xs m _ _
    exact work_bodyC xs m
  · rintro Z xs m - ⟨base, i, rfl, hi, hlen, htab⟩ hB hE hM h1 h2
    have hL := hE (L : ℤ) (by simp)
    simp only [Int.natAbs_natCast] at hL
    exact fits_bodyC s L P base i Z hP m hB (by omega) hlen (by omega) (by omega) htab

/-- The parameters of the inverses loop: `[s, L, P, base]`, the inverse `0` of `0` at `base`, the heap
top. -/
def preCL (s L P : ℕ) (ys : List ℤ) (m : Mem) : Prop :=
  ∃ base : ℕ, ys = [(s : ℤ), (L : ℤ), (P : ℤ), (base : ℤ)] ∧ m.heap.length = base + 1 ∧
    m.heap.getD base 0 = 0

theorem twin_loopC (s L P : ℕ) (hP : P.Prime) :
    IsTwin (.loop (.var 1) bodyC) 4 (preCL s L P) (fun _ _ => (List.range L).map fun i => (iv P (i + 1) : ℤ))
      (fun _ => 2 + 19 * L) (fun _ => 2 * P.size) := by
  refine TW5.loop (.var 1) (show 1 < 4 by omega) (twin_bodyC s L P hP)
    (fun ys _ i m' => ∃ base : ℕ, ys = [(s : ℤ), (L : ℤ), (P : ℤ), (base : ℤ)] ∧
      m'.heap.length = base + 1 + i ∧ ∀ t ≤ i, m'.heap.getD (base + t) 0 = (iv P t : ℤ))
    (fun _ i => [(iv P (i + 1) : ℤ)]) ?_ ?_ ?_ ?_ ?_ rfl
  · rintro ys m - ⟨base, rfl, hlen, h0⟩
    refine ⟨base, rfl, hlen, fun t ht => ?_⟩
    have : t = 0 := by omega
    subst this
    simpa [iv_zero] using h0
  · rintro ys m i m' - - hi ⟨base, rfl, hlen, htab⟩
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi
    have er : bodyC.run ([(s : ℤ), (L : ℤ), (P : ℤ), (base : ℤ)] ++ [(i : ℤ)]) m' =
        ⟨m'.buf ++ [(iv P (i + 1) : ℤ)], m'.heap ++ [(iv P (i + 1) : ℤ)]⟩ :=
      run_bodyC s L P base i hP m' htab
    refine ⟨⟨base, i, by simp, hi, hlen, htab⟩, by simp, base, rfl, ?_, ?_⟩
    · rw [er]; simp only [List.length_append, List.length_singleton]; omega
    · intro t ht
      rw [er]
      simp only
      rcases Nat.lt_or_ge t (i + 1) with h | h
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact htab t (by omega)
      · have : t = i + 1 := by omega
        subst this
        rw [List.getD_append_right _ _ _ _ (by omega)]
        simp [show base + (i + 1) - m'.heap.length = 0 by omega]
  · rintro ys m - ⟨base, rfl, -, -⟩
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact List.map_eq_flatMap
  · rintro ys m - ⟨base, rfl, -, -⟩
    simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    omega
  · intro _ _ _ _ _ _
    exact le_refl _

/-- The parameters after `hlen`: `[s, L, P, base]` with `base` the heap length. -/
def preC4 (s L P : ℕ) (ys : List ℤ) (m : Mem) : Prop :=
  ∃ base : ℕ, ys = [(s : ℤ), (L : ℤ), (P : ℤ), (base : ℤ)] ∧ m.heap.length = base

theorem twin_seqC (s L P : ℕ) (hP : P.Prime) :
    IsTwin (.seq (.seq (.out (.lit 0)) (.push (.lit 0))) (.loop (.var 1) bodyC)) 4 (preC4 s L P)
      (fun _ _ => (0 : ℤ) :: (List.range L).map fun i => (iv P (i + 1) : ℤ))
      (fun _ => 2 + 2 + (2 + 19 * L)) (fun _ => max (max 0 0) (2 * P.size)) := by
  refine TW5.seq (TW5.seq (pre := preC4 s L P) (out := fun _ _ => [(0 : ℤ)])
    (TW5.out (.lit 0) trivial (preC4 s L P)) (TW5.push (.lit 0) trivial (preC4 s L P))
    ?_ (fun _ _ _ _ => rfl)) (twin_loopC s L P hP) ?_ ?_
  · rintro ys m - ⟨base, rfl, hlen⟩
    exact ⟨⟨base, rfl, hlen⟩, base, rfl, hlen⟩
  · rintro ys m - ⟨base, rfl, hlen⟩
    refine ⟨⟨base, rfl, hlen⟩, base, rfl, ?_, ?_⟩
    · simp [LProg.run, hlen]
    · simp only [LProg.run, Atom.ev]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hlen]
  · intro _ _ _ _
    simp

/-- **The inverses** `j⁻¹ mod P`, `j ≤ L`. -/
theorem twin_fqC (s L P : ℕ) (hP : P.Prime) :
    IsTwin fqC 3 (fun xs _ => xs = [(s : ℤ), (L : ℤ), (P : ℤ)])
      (fun _ _ => (List.range (L + 1)).map fun j => (iv P j : ℤ)) (fun _ => 7 + 19 * L)
      (fun _ => 2 * P.size) := by
  refine TW5.weaken ((twin_seqC s L P hP).hlen ?_ (fun _ => 7 + 19 * L) (fun _ => 2 * P.size)
    (by intro _ _ _ _; omega) ?_) (fun _ _ _ h => h) ?_ (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)
  · rintro xs m - rfl
    exact ⟨m.heap.length, by simp, rfl⟩
  · intro Z _ _ _ _ hB _ _ _ _
    simpa using hB
  · intro _ _ _ _
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, iv_zero]
    rfl

end FqTabTw

end LP

end IBC

end LinearQuerySynthesis
