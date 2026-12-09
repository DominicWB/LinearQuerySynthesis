import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Pairs

set_option autoImplicit false

/-!
`lowerP` over `[a, len]` reads the gates `encRG` at `a + 4 i` and writes `encC (RG.lower g)`:
`lowerTw`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC

/-- `CCX x₁ x₂ x₃` (depth 13): `ccxW` when the three wires differ. -/
def lCCX : LProg :=
  .bind .eq (V 7) (V 11) (.ite (V 13) .skip (.bind .eq (V 9) (V 11) (.ite (V 14) .skip
    (.bind .eq (V 7) (V 9) (.ite (V 15) .skip (emit (tCCX (V 7) (V 9) (V 11))))))))

/-- One gate (index at level 2). -/
def lowerB : LProg :=
  .bind .mul (L 4) (V 2) (.bind .add (V 0) (V 3) (.hget (V 4) (.bind .add (V 4) (L 1) (.hget (V 6)
    (.bind .add (V 4) (L 2) (.hget (V 8) (.bind .add (V 4) (L 3) (.hget (V 10)
      (.ite (V 5) (.bind .sub (V 5) (L 1) (.ite (V 12) lCCX (emit (tCX (V 7) (V 9)))))
        (emit (tXW (V 7))))))))))))

/-- **The lowering of a heap-held reversible circuit**, over `[a, len]`. -/
def lowerP : LProg := .loop (V 1) lowerB

attribute [local simp] fits_emit_iff tXW tH tT tTd tCX tCCX encC IBC.LP.encG xW RG.lower ccxW cczW pairW tripW

theorem lowerB_spec {a len i : ℕ} {m : Mem} {g : RG ℕ}
    (hr : ∀ r < 4, a + 4 * i + r < m.heap.length ∧ m.heap.getD (a + 4 * i + r) 0 = (encRG g).getD r 0) :
    lowerB.run [(a : ℤ), len, i] m = ⟨m.buf ++ encC (RG.lower g), m.heap⟩ ∧
    lowerB.work [(a : ℤ), len, i] m ≤ 140 ∧
    ∀ Z : ℕ, 3 ≤ Z → m.heap.length < 2 ^ Z → m.buf.length + 60 < 2 ^ Z → lowerB.Fits Z [(a : ℤ), len, i] m := by
  have t4 : ((a : ℤ) + 4 * (i : ℤ)).toNat = a + 4 * i + 0 := by omega
  have t6 : ((a : ℤ) + 4 * (i : ℤ) + 1).toNat = a + 4 * i + 1 := by omega
  have t8 : ((a : ℤ) + 4 * (i : ℤ) + 2).toNat = a + 4 * i + 2 := by omega
  have t10 : ((a : ℤ) + 4 * (i : ℤ) + 3).toNat = a + 4 * i + 3 := by omega
  obtain ⟨-, g0⟩ := hr 0 (by norm_num)
  obtain ⟨-, g1⟩ := hr 1 (by norm_num)
  obtain ⟨-, g2⟩ := hr 2 (by norm_num)
  obtain ⟨a3, g3⟩ := hr 3 (by norm_num)
  cases g with
  | X x =>
    simp only [lowerB, LProg.run, LProg.work, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, t4, t6, t8, t10, g0, g1, g2, g3, encRG]
    refine ⟨by simp, by simp, fun Z hZ hH hb => ?_⟩
    have : 8 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ)
    simp
    omega
  | CNOT x y =>
    simp only [lowerB, LProg.run, LProg.work, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, t4, t6, t8, t10, g0, g1, g2, g3, encRG]
    refine ⟨by simp, by simp, fun Z hZ hH hb => ?_⟩
    have : 8 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ)
    simp
    omega
  | CCX x y z =>
    simp only [lowerB, lCCX, LProg.run, LProg.work, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, t4, t6, t8, t10, g0, g1, g2, g3, encRG]
    refine ⟨?_, ?_, fun Z hZ hH hb => ?_⟩
    · simp; split_ifs <;> simp_all
    · simp; split_ifs <;> simp_all
    · have : 8 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ)
      simp
      split_ifs <;> omega

theorem lowerB_ws : lowerB.WS 3 := by
  simp [lowerB, lCCX, LProg.WS, Atom.WS, emit, tXW, tH, tT, tTd, tCX, tCCX]

theorem lowerB_lmax : lowerB.lmax ≤ 4 := by
  simp [lowerB, lCCX, LProg.lmax, Atom.lmax, emit, tXW, tH, tT, tTd, tCX, tCCX]

section Loop

variable (c : RCirc ℕ) (a : ℕ)

theorem lower_reads {m : Mem} (h : HeapAt m a (encRC c)) {i : ℕ} (hi : i < c.length) :
    ∀ r < 4, a + 4 * i + r < m.heap.length ∧
      m.heap.getD (a + 4 * i + r) 0 = (encRG (c.getD i (.X 0))).getD r 0 := by
  intro r hr
  have := HeapAt.read h (j := 4 * i + r) (by rw [length_encRC]; omega)
  rw [getD_encRC c hi hr, ← Nat.add_assoc] at this
  exact this

theorem lowerBTw : IsTwin lowerB 3
    (fun ys m => ∃ i, i < c.length ∧ ys = [(a : ℤ), c.length, i] ∧ HeapAt m a (encRC c))
    (fun ys _ => encC (RG.lower (c.getD (ys.getD 2 0).toNat (.X 0)))) (fun _ => 140) (fun _ => 4) := by
  refine isTwin_of lowerB_ws ?_ ?_ ?_ (fun _ => lowerB_lmax)
  · rintro _ m _ ⟨i, hi, rfl, h⟩
    simp [(lowerB_spec (lower_reads c a h hi)).1]
  · rintro _ m _ ⟨i, hi, rfl, h⟩
    exact (lowerB_spec (lower_reads c a h hi)).2.1
  · rintro Z _ m _ ⟨i, hi, rfl, h⟩ hB - hM hb -
    exact (lowerB_spec (lower_reads c a h hi)).2.2 Z (by omega) hM.2.2.2 (by omega)

/-- **The lowering of a heap-held circuit is a twin.** -/
theorem lowerTw : IsTwin lowerP 2 (fun xs m => xs = [(a : ℤ), (c.length : ℤ)] ∧ HeapAt m a (encRC c))
    (fun _ _ => encC (RCirc.lower c)) (fun _ => 142 * (c.length + 1)) (fun _ => 4) := by
  refine (IsTwin.loop (lowerBTw c a) (V 1) (show 1 < 2 by omega) (fun _ => c.length)
    (fun _ => 140) (fun xs m _ hp => by rw [hp.1]; simp)
    (fun xs m i _ hp hi => ⟨i, hi, by rw [hp.1]; simp, hp.2⟩)
    (fun xs m i _ hp _ => ⟨hp.1, HeapAt.run hp.2 _ _⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => 4) (fun _ _ _ _ _ _ => le_refl _)).mono
    (fun _ _ _ h => h) ?_ (fun _ => by omega) (fun _ => le_refl _)
  rintro xs m - ⟨rfl, -⟩
  have e : encC (RCirc.lower c) = c.flatMap fun g => encC (RG.lower g) := by
    simp only [RCirc.lower, encC, List.flatMap_assoc]
  rw [e, ← flatMap_range_getD (fun g => encC (RG.lower g)) (.X 0) c]
  apply List.flatMap_congr
  intro i _
  simp

end Loop

end TwinRC

end LinearQuerySynthesis
