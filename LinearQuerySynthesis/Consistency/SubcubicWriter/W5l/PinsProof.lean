import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Pins

set_option autoImplicit false

/-! # Input-pin twin (`pins_twin'`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

section
variable {a b c : ℕ} (W z d : ℕ) (A : Port a b) (B : Port b c) (aA aB : ℕ)

/-- The loop's parameters: `W z d a b c aA aB L 2L N`. -/
def pinsPre : List ℤ → Mem → Prop := fun xs m =>
  xs = [(W : ℤ), (z : ℤ), (d : ℤ), (a : ℤ), (b : ℤ), (c : ℤ), (aA : ℤ), (aB : ℤ), ((d * d : ℕ) : ℤ),
    ((d * d + d * d : ℕ) : ℤ), (((d * d + d * d) * W : ℕ) : ℤ)] ∧
    HeapAt m aA (encPort W A) ∧ HeapAt m aB (encPort W B)

theorem pinsPre_stable : TW5.Stable (pinsPre W z d A B aA aB) :=
  fun _ _ P env h => ⟨h.1, TW5.heapAt_run h.2.1 P env, TW5.heapAt_run h.2.2 P env⟩

theorem pins_leaf : IsTwin pinsLeaf 12 (LP1 11 (pinsPre W z d A B aA aB) (fun xs => TW5.px xs 10))
    (fun ys _ => (fun (_ : List ℤ) (n : ℕ) => [((pinsF W z d A B n : ℕ) : ℤ)]) (ys.take 11) (TW5.px ys 11))
    (fun ys => (fun _ => 30) (ys.take 11)) (fun ys => (fun _ => 0) (ys.take 11)) := by
  refine TW5.ofFits (by simp [pinsLeaf, rdT, LProg.WS, Atom.WS]) ?_ ?_ ?_
    (by intro; simp [pinsLeaf, rdT, LProg.lmax, Atom.lmax])
  · rintro ys m - ⟨xs, n, -, rfl, ⟨rfl, hA, hB⟩, hn⟩
    simp only [TW5.px, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, List.cons_append,
      List.nil_append] at hn ⊢
    have hW : 0 < W := by rcases Nat.eq_zero_or_pos W with rfl | h <;> simp_all
    have hu' : n / W < d * d + d * d := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
    simp only [pinsLeaf, rdT, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    simp only [← Int.natCast_ediv, ← Int.natCast_emod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt,
      Int.toNat_natCast]
    by_cases hu : n / W < d * d
    · have hd : 0 < d := by rcases Nat.eq_zero_or_pos d with rfl | h <;> simp_all
      have hi0 : n / W / d < d := Nat.div_lt_of_lt_mul hu
      have hj0 : n / W % d < d := Nat.mod_lt _ hd
      have ht : n % W < W := Nat.mod_lt _ hW
      by_cases h1 : n / W / d < a <;> by_cases h2 : n / W % d < b
      · simp only [hu, h1, h2, ite_true, mul_one, ne_eq, one_ne_zero, not_false_eq_true,
          heap_encPort hA h1 h2 ht, pinsF]
        simp [ppad, h1, h2]
      all_goals simp [hu, h1, h2, pinsF, ppad]
    · have hle : d * d ≤ n / W := by omega
      have hd : 0 < d := by rcases Nat.eq_zero_or_pos d with rfl | h <;> simp_all
      have ht : n % W < W := Nat.mod_lt _ hW
      simp only [hu, ite_false, ne_eq, not_true_eq_false, ← Nat.cast_sub hle, ← Int.natCast_ediv,
        ← Int.natCast_emod, Nat.cast_lt]
      by_cases h1 : (n / W - d * d) / d < b <;> by_cases h2 : (n / W - d * d) % d < c
      · simp only [h1, h2, ite_true, mul_one, one_ne_zero, not_false_eq_true, ← Nat.cast_mul,
          ← Nat.cast_add, Int.toNat_natCast, heap_encPort hB h1 h2 ht, pinsF, hu, ite_false]
        simp [ppad, h1, h2]
      all_goals simp [hu, h1, h2, pinsF, ppad]
  · rintro ys m - -
    simp only [pinsLeaf, rdT, LProg.work]
    split <;> (try split) <;> simp
  · rintro Z ys m - ⟨xs, n, -, rfl, ⟨rfl, hA, hB⟩, hn⟩ - hE hM h1 -
    simp only [TW5.px, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hn
    simp only at h1
    have hn' : n < 2 ^ Z := by simpa using hE (n : ℤ) (by simp)
    have hd' : d < 2 ^ Z := by simpa using hE (d : ℤ) (by simp)
    have h30 : 30 < 2 ^ Z := by omega
    have hW : 0 < W := by rcases Nat.eq_zero_or_pos W with rfl | h <;> simp_all
    have q1 := Nat.div_le_self n W
    have q2 : n % W < W := Nat.mod_lt _ hW
    have q3 := Nat.mod_le n W
    have hu' : n / W < d * d + d * d := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
    have hd : 0 < d := by rcases Nat.eq_zero_or_pos d with rfl | h <;> simp_all
    have q4 := Nat.div_le_self (n / W) d
    have q5 : n / W % d < d := Nat.mod_lt _ hd
    simp only [pinsLeaf, rdT, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    simp only [← Int.natCast_ediv, ← Int.natCast_emod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt,
      Int.toNat_natCast, Int.natAbs_natCast]
    refine ⟨by omega, by omega, by split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega, ?_⟩
    by_cases hu : n / W < d * d
    · simp only [hu, ite_true, ne_eq, one_ne_zero, not_false_eq_true]
      refine ⟨by omega, by omega, by split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega,
        by split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega,
        by split_ifs <;> simp only [mul_one, mul_zero, Int.natAbs_one, Int.natAbs_zero] <;> omega, ?_⟩
      by_cases h1 : n / W / d < a <;> by_cases h2 : n / W % d < b
      · simp only [h1, h2, ite_true, mul_one, one_ne_zero, not_false_eq_true]
        have hL : aA + a * b * W ≤ m.heap.length := by have := hA.1; rwa [encPort_length] at this
        obtain ⟨b1, b2, b3, b4, b5⟩ := idx_bounds h1 h2 q2 hL hM.2.2.2
        have b6 := idx3_lt h1 h2 q2
        exact ⟨b1, b2, b3, b4, b5, by omega, by omega⟩
      all_goals simp only [h1, h2, ite_true, ite_false, mul_one, mul_zero, not_true_eq_false]; omega
    · have hle : d * d ≤ n / W := by omega
      have q6 := Nat.div_le_self (n / W - d * d) d
      have q7 : (n / W - d * d) % d < d := Nat.mod_lt _ hd
      simp only [hu, ite_false, ne_eq, not_true_eq_false, ← Nat.cast_sub hle, ← Int.natCast_ediv,
        ← Int.natCast_emod, Nat.cast_lt, Int.natAbs_natCast]
      refine ⟨by omega, by omega, by omega, by split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega,
        by split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega,
        by split_ifs <;> simp only [mul_one, mul_zero, Int.natAbs_one, Int.natAbs_zero] <;> omega, ?_⟩
      by_cases h1 : (n / W - d * d) / d < b <;> by_cases h2 : (n / W - d * d) % d < c
      · simp only [h1, h2, ite_true, mul_one, one_ne_zero, not_false_eq_true]
        have hL : aB + b * c * W ≤ m.heap.length := by have := hB.1; rwa [encPort_length] at this
        obtain ⟨b1, b2, b3, b4, b5⟩ := idx_bounds h1 h2 q2 hL hM.2.2.2
        have b6 := idx3_lt h1 h2 q2
        simp only [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast, Int.natAbs_natCast]
        exact ⟨b1, b2, b3, b4, b5, by omega, by omega⟩
      all_goals simp only [h1, h2, ite_true, ite_false, mul_one, mul_zero, not_true_eq_false]; omega

theorem pins_prog : IsTwin pinsP 8 (fun xs m => xs = [(W : ℤ), (z : ℤ), (d : ℤ), (a : ℤ), (b : ℤ), (c : ℤ),
      (aA : ℤ), (aB : ℤ)] ∧ HeapAt m aA (encPort W A) ∧ HeapAt m aB (encPort W B))
    (fun _ _ => encL ((List.range (2 * (d * d) * W)).map (pinsF W z d A B)))
    (fun _ => 72 * ((d + 1) ^ 2 * (W + 1))) (fun _ => 0) := by
  have hl := loopU (k := 11) (f := fun (_ : List ℤ) (n : ℕ) => [((pinsF W z d A B n : ℕ) : ℤ)])
    (Wu := fun _ => 30) (Bu := fun _ => 0) (pinsPre_stable W z d A B aA aB) (.var 10) (by simp [Atom.WS])
    (fun xs => TW5.px xs 10) (fun _ _ _ _ => rfl) (pins_leaf W z d A B aA aB)
  let N := (d * d + d * d) * W
  let out : List ℤ := (List.range N).flatMap fun n => [((pinsF W z d A B n : ℕ) : ℤ)]
  let W3 := 1 + (2 + N * (30 + 2)) + (d * d + d * d)
  have h3 : IsTwin (.bind .mul (.var 9) (.var 0) (.loop (.var 10) pinsLeaf)) 10
      (fun xs m => xs = [(W : ℤ), (z : ℤ), (d : ℤ), (a : ℤ), (b : ℤ), (c : ℤ), (aA : ℤ), (aB : ℤ),
        ((d * d : ℕ) : ℤ), ((d * d + d * d : ℕ) : ℤ)] ∧ HeapAt m aA (encPort W A) ∧ HeapAt m aB (encPort W B))
      (fun _ _ => out) (fun _ => W3) (fun _ => 0) := by
    refine TW5.bind .mul (.var 9) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) hl ?_ ?_ ?_
      (fun _ _ _ _ => le_rfl) ?_
    · rintro xs m - ⟨rfl, h1, h2⟩
      exact ⟨by simp [Atom.ev, Op.app], h1, h2⟩
    · rintro xs m - ⟨rfl, -, -⟩
      simp only [out, N, TW5.px, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, ← Nat.cast_mul, Int.toNat_natCast]
    · rintro xs m - ⟨rfl, -, -⟩
      simp only [W3, N, TW5.px, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, ← Nat.cast_mul, Int.toNat_natCast]
      omega
    · rintro Z xs m - ⟨rfl, -, -⟩ - - - h1 -
      simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
      rw [← Nat.cast_mul, Int.natAbs_natCast]
      have : N ≤ W3 := by simp only [W3]; nlinarith
      omega
  have h2 : IsTwin (.bind .add (.var 8) (.var 8) (.bind .mul (.var 9) (.var 0) (.loop (.var 10) pinsLeaf))) 9
      (fun xs m => xs = [(W : ℤ), (z : ℤ), (d : ℤ), (a : ℤ), (b : ℤ), (c : ℤ), (aA : ℤ), (aB : ℤ),
        ((d * d : ℕ) : ℤ)] ∧ HeapAt m aA (encPort W A) ∧ HeapAt m aB (encPort W B))
      (fun _ _ => out) (fun _ => 1 + W3) (fun _ => 0) := by
    refine TW5.bind .add (.var 8) (.var 8) (by simp [Atom.WS]) (by simp [Atom.WS]) h3 ?_
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ?_
    · rintro xs m - ⟨rfl, h1, h2⟩
      exact ⟨by simp [Atom.ev, Op.app], h1, h2⟩
    · rintro Z xs m - ⟨rfl, -, -⟩ - - - h1 -
      simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
      rw [← Nat.cast_add, Int.natAbs_natCast]
      omega
  have hN : N * (30 + 2) ≤ 64 * ((d + 1) ^ 2 * (W + 1)) := by simp only [N]; nlinarith
  have hD : d * d ≤ (d + 1) ^ 2 * (W + 1) := by nlinarith
  have hX : 1 ≤ (d + 1) ^ 2 * (W + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine TW5.bind .mul (.var 2) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) h2 ?_ ?_ ?_
    (fun _ _ _ _ => le_rfl) ?_
  · rintro xs m - ⟨rfl, h1, h2⟩
    exact ⟨by simp [Atom.ev, Op.app], h1, h2⟩
  · intro _ _ _ _
    simp only [out, N]
    rw [encL_map, show 2 * (d * d) * W = (d * d + d * d) * W by ring]
  · intro _ _ _ _
    simp only [W3]
    omega
  · rintro Z xs m - ⟨rfl, -, -⟩ - - - h1 -
    simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
    rw [← Nat.cast_mul, Int.natAbs_natCast]
    omega

theorem pins_twin' : ∃ (T : LProg) (C : ℕ), ∀ (k h W z a b c : ℕ) (A : Port a b) (B : Port b c) (aA aB : ℕ),
    IsTwin T 8 (fun xs m => xs = [(W : ℤ), (z : ℤ), ((k ^ h : ℕ) : ℤ), (a : ℤ), (b : ℤ), (c : ℤ), (aA : ℤ),
          (aB : ℤ)] ∧ HeapAt m aA (encPort W A) ∧ HeapAt m aB (encPort W B))
      (fun _ _ => encL (pins (k := k) (h := h) W z A B))
      (fun _ => C * ((k ^ h + 1) ^ 2 * (W + 1))) (fun _ => C) :=
  ⟨pinsP, 72, fun k h W z a b c A B aA aB => (pins_prog W z (k ^ h) A B aA aB).mono (fun _ _ _ hp => hp)
    (fun _ _ _ _ => by rw [pins_eq]) (fun _ => le_rfl) (fun _ => Nat.zero_le _)⟩

end

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
