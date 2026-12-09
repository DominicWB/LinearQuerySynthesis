import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Frame

set_option autoImplicit false

/-! # Identity port twin (`idPort_twin'`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-! ### The identity port, explicitly -/

theorem block_one_apply {d : ℕ} (i j : Fin (d + d)) :
    ComplexWire.block (ComplexWire.encode 0 (1 : Matrix (Fin d) (Fin d) QC)) i j = if i = j then 1 else 0 := by
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := d) (n := d)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := d) (n := d)).surjective j
  simp only [ComplexWire.block, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    (finSumFinEquiv (m := d) (n := d)).injective.eq_iff]
  cases i <;> cases j <;>
    simp [ComplexWire.encode, DyadicM10b.word, Matrix.one_apply, apply_ite QC.re, apply_ite QC.im] <;>
    simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr] <;>
    (try split_ifs) <;> rfl

theorem digit_one {W t : ℕ} (ht : t < W) : digit W 1 t = if t = 0 then 1 else 0 := by
  have hW : (1 : ℤ) % 2 ^ W = 1 := Int.emod_eq_of_lt (by norm_num) (by
    have : (2 : ℤ) ^ 1 ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith)
  simp only [digit, hW]
  rcases Nat.eq_zero_or_pos t with rfl | h
  · simp
  · have : 1 / 2 ^ t = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
    have ht0 : t ≠ 0 := by omega
    simp [this, ht0]

theorem digit_zero (W t : ℕ) : digit W 0 t = 0 := by simp [digit]

/-- The identity port as an explicit table. -/
def idL (W z o d : ℕ) : List ℕ :=
  (List.range (d + d)).flatMap fun i => (List.range (d + d)).flatMap fun j =>
    (List.range W).map fun t => if i = j ∧ t = 0 then o else z

theorem idPort_eq (W z o d : ℕ) :
    encPort W (ComplexGram.constP W z o
      (ComplexWire.block (ComplexWire.encode 0 (1 : Matrix (Fin d) (Fin d) QC)))) = encL (idL W z o d) := by
  rw [encPort_eq, idL]
  congr 1
  refine List.flatMap_congr fun i hi => List.flatMap_congr fun j hj => List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at hi hj ht
  rw [ppad_lt hi hj]
  simp only [ComplexGram.constP, block_one_apply, Fin.mk.injEq]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, digit_one ht]
    by_cases h0 : t = 0 <;> simp [h0]
  · simp [hij, digit_zero]

/-! ### The program -/

/-- Leaf at depth 8 (`W z o d`, `2d`, `i`, `j`, `t`): `o` if `i = j` and `t = 0`, else `z`. -/
def idLeaf : LProg :=
  .bind .eq (.var 5) (.var 6) (.bind .eq (.var 7) (.lit 0) (.bind .mul (.var 8) (.var 9)
    (.ite (.var 10) (.out (.var 2)) (.out (.var 1)))))

def idPortP : LProg :=
  .bind .add (.var 3) (.var 3) (.loop (.var 4) (.loop (.var 4) (.loop (.var 0) idLeaf)))

theorem idPort_prog : ∀ (W z o d : ℕ),
    IsTwin idPortP 4 (fun xs _ => xs = [(W : ℤ), (z : ℤ), (o : ℤ), (d : ℤ)])
      (fun _ _ => encPort W (ComplexGram.constP W z o
        (ComplexWire.block (ComplexWire.encode 0 (1 : Matrix (Fin d) (Fin d) QC)))))
      (fun _ => 80 * ((d + 1) ^ 2 * (W + 1))) (fun _ => 0) := by
  intro W z o d
  -- parameters after the doubling
  let P5 : List ℤ → Mem → Prop := fun xs _ => xs = [(W : ℤ), (z : ℤ), (o : ℤ), (d : ℤ), ((d + d : ℕ) : ℤ)]
  have S5 : TW5.Stable P5 := fun _ _ _ _ h => h
  let K2 : List ℤ → ℕ := fun xs => TW5.px xs 4
  let P6 := LP1 5 P5 K2
  let P7 := LP1 6 P6 K2
  let K0 : List ℤ → ℕ := fun xs => TW5.px xs 0
  let P8 := LP1 7 P7 K0
  have S6 : TW5.Stable P6 := LP1_stable S5
  have S7 : TW5.Stable P7 := LP1_stable S6
  have hleaf : IsTwin idLeaf 8 P8
      (fun ys _ => (fun zs t => [((if TW5.px zs 5 = TW5.px zs 6 ∧ t = 0 then o else z : ℕ) : ℤ)])
        (ys.take 7) (TW5.px ys 7)) (fun _ => 6) (fun _ => 0) := by
    refine TW5.ofFits (by simp [idLeaf, LProg.WS, Atom.WS]) ?_ ?_ ?_ (by intro; simp [idLeaf, LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨zs, t, -, rfl, ⟨ws, j, -, rfl, ⟨xs, i, -, rfl, rfl, hi⟩, hj⟩, ht⟩
      simp only [idLeaf, LProg.run, Atom.ev, Op.app, TW5.px]
      by_cases hij : i = j <;> by_cases h0 : t = 0 <;> simp [hij, h0, List.getD_eq_getElem?_getD]
    · rintro ys m - -
      simp only [idLeaf, LProg.work]
      split <;> omega
    · rintro Z ys m - ⟨zs, t, -, rfl, ⟨ws, j, -, rfl, ⟨xs, i, -, rfl, rfl, hi⟩, hj⟩, ht⟩ - - - h1 -
      have h2 : (2 : ℕ) ≤ 2 ^ Z := by omega
      have hZ : 0 < Z := by rcases Nat.eq_zero_or_pos Z with rfl | h <;> simp_all
      simp only [idLeaf, LProg.Fits, Atom.ev, Op.app, List.getD_eq_getElem?_getD, List.cons_append,
        List.nil_append]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ite_self]
      refine ⟨?_, ?_, ?_, by omega⟩ <;> split_ifs <;>
        simp only [mul_one, mul_zero, Int.natAbs_one, Int.natAbs_zero] <;> omega
  have ht := loopU (f := fun zs t => [((if TW5.px zs 5 = TW5.px zs 6 ∧ t = 0 then o else z : ℕ) : ℤ)])
    (Wu := fun _ => 6) (Bu := fun _ => 0) (k := 7) S7 (.var 0) (by simp [Atom.WS]) K0 (fun _ _ _ _ => rfl) hleaf
  have ht' : IsTwin (.loop (.var 0) idLeaf) 7 P7
      (fun ys _ => (fun ws j => (List.range W).flatMap fun t =>
        [((if TW5.px ws 5 = j ∧ t = 0 then o else z : ℕ) : ℤ)]) (ys.take 6) (TW5.px ys 6))
      (fun ys => (fun _ => 10 * (W + 1)) (ys.take 6)) (fun ys => (fun _ => 0) (ys.take 6)) := by
    refine TW5.weaken ht (fun _ _ _ h => h) ?_ ?_ (fun _ _ _ _ => le_refl _)
    · rintro ys m - ⟨ws, j, -, rfl, ⟨xs, i, -, rfl, rfl, hi⟩, hj⟩
      simp [K0, TW5.px, List.getD_eq_getElem?_getD]
    · rintro ys m - ⟨ws, j, -, rfl, ⟨xs, i, -, rfl, rfl, hi⟩, hj⟩
      simp only [K0, TW5.px, List.getD_eq_getElem?_getD, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, Option.getD_some, Int.toNat_natCast]
      omega
  have hj := loopU (k := 6) (f := fun ws j => (List.range W).flatMap fun t =>
        [((if TW5.px ws 5 = j ∧ t = 0 then o else z : ℕ) : ℤ)]) (Wu := fun _ => 10 * (W + 1)) (Bu := fun _ => 0)
    S6 (.var 4) (by simp [Atom.WS]) K2 (fun _ _ _ _ => rfl) ht'
  have hj' : IsTwin (.loop (.var 4) (.loop (.var 0) idLeaf)) 6 P6
      (fun ys _ => (fun xs i => (List.range (d + d)).flatMap fun j => (List.range W).flatMap fun t =>
        [((if i = j ∧ t = 0 then o else z : ℕ) : ℤ)]) (ys.take 5) (TW5.px ys 5))
      (fun ys => (fun _ => 14 * ((d + d + 1) * (W + 1))) (ys.take 5)) (fun ys => (fun _ => 0) (ys.take 5)) := by
    refine TW5.weaken hj (fun _ _ _ h => h) ?_ ?_ (fun _ _ _ _ => le_refl _)
    · rintro ys m - ⟨xs, i, -, rfl, rfl, hi⟩
      simp [K2, TW5.px, List.getD_eq_getElem?_getD]
    · rintro ys m - ⟨xs, i, -, rfl, rfl, hi⟩
      simp only [K2, TW5.px, List.getD_eq_getElem?_getD, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Int.toNat_natCast]
      exact wl (by omega) (le_refl _)
  have hi := loopU (k := 5) (f := fun xs i => (List.range (d + d)).flatMap fun j => (List.range W).flatMap fun t =>
        [((if i = j ∧ t = 0 then o else z : ℕ) : ℤ)]) (Wu := fun _ => 14 * ((d + d + 1) * (W + 1)))
    (Bu := fun _ => 0) S5 (.var 4) (by simp [Atom.WS]) K2 (fun _ _ _ _ => rfl) hj'
  have e2 : ∀ xs : List ℤ, xs = [(W : ℤ), (z : ℤ), (o : ℤ), (d : ℤ)] →
      Op.app .add ((Atom.var 3).ev xs) ((Atom.var 3).ev xs) = ((d + d : ℕ) : ℤ) := by
    rintro xs rfl; simp [Atom.ev, Op.app]
  refine TW5.bind .add (.var 3) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS]) hi ?_ ?_ ?_ ?_ ?_
  · rintro xs m - rfl; rw [e2 _ rfl]; rfl
  · rintro xs m - rfl
    rw [e2 _ rfl, idPort_eq, idL]
    simp [K2, TW5.px, encL_flatMap, encL_map]
  · rintro xs m - rfl
    rw [e2 _ rfl]
    simp only [K2, TW5.px, List.getD_eq_getElem?_getD, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Int.toNat_natCast]
    have h1 := wl (a := 14) (X := (d + d + 1) * (W + 1)) (K := d + d) (Wu := 14 * ((d + d + 1) * (W + 1)))
      (Nat.one_le_iff_ne_zero.2 (by positivity)) (le_refl _)
    have h2 : 18 * ((d + d + 1) * ((d + d + 1) * (W + 1))) ≤ 72 * ((d + 1) ^ 2 * (W + 1)) := by
      have : (d + d + 1) * (d + d + 1) ≤ 4 * (d + 1) ^ 2 := by nlinarith
      nlinarith
    have h3 : 1 ≤ (d + 1) ^ 2 * (W + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · intro _ _ _ _; exact le_refl _
  · rintro Z xs m - rfl - - - h1 -
    rw [e2 _ rfl]
    have : d + d ≤ 80 * ((d + 1) ^ 2 * (W + 1)) := by nlinarith
    exact natAbs_lt_of_nat (by omega)

theorem idPort_twin' : ∃ (T : LProg) (C : ℕ), ∀ (W z o d : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(W : ℤ), (z : ℤ), (o : ℤ), (d : ℤ)])
      (fun _ _ => encPort W (ComplexGram.constP W z o
        (ComplexWire.block (ComplexWire.encode 0 (1 : Matrix (Fin d) (Fin d) QC)))))
      (fun _ => C * ((d + 1) ^ 2 * (W + 1))) (fun _ => C) :=
  ⟨idPortP, 80, fun W z o d => (idPort_prog W z o d).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => Nat.zero_le _)⟩

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
