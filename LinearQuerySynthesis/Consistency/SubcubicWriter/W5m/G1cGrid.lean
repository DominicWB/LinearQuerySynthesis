import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cGridVal

set_option autoImplicit false

/-! Supporting definitions and lemmas (`topT`, `grG`, `grF_eq`, `encL_output`, `L10`, `LB`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5 SLC

/-- The top the program binds at level `9`. -/
def topT (E b z : ℕ) (ws : List ℕ) : ℕ := if ws.length = 0 then (if E < b then z else 0) else topW ws

/-- Output wire `j` as the program computes it. -/
def grG (E b z : ℕ) (ws : List ℕ) (j : ℕ) : ℕ :=
  if j + E < b then z else if j + E - b < ws.length then ws.getD (j + E - b) 0 else topT E b z ws

theorem grF_eq (E b z : ℕ) (ws : List ℕ) (j : ℕ) : grF E b z ws j = grG E b z ws j := by
  unfold grF grG topT
  by_cases h : b ≤ E
  · rw [ite_eq_left h, ite_eq_right (by omega : ¬ j + E < b), getD_def ws (j + (E - b)) (topW ws),
      show j + E - b = j + (E - b) by omega]
    by_cases h1 : j + (E - b) < ws.length
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h0 : ws.length = 0
      · rw [ite_eq_left h0, ite_eq_right (by omega : ¬ E < b), List.eq_nil_of_length_eq_zero h0]
        rfl
      · rw [ite_eq_right h0]
  · rw [ite_eq_right h]
    by_cases h2 : j < b - E
    · rw [ite_eq_left h2, ite_eq_left (by omega : j + E < b)]
    · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ j + E < b), show j + E - b = j - (b - E) by omega,
        getD_def ws (j - (b - E))]
      by_cases h1 : j - (b - E) < ws.length
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left (by omega : E < b)]

theorem encL_output (E b V z : ℕ) (ws : List ℕ) :
    encL (WiredGridRound.output E b V z ws) =
      (List.range V).flatMap fun j : ℕ => [((grG E b z ws j : ℕ) : ℤ)] := by
  rw [output_eq, encL, List.map_map, List.map_eq_flatMap]
  apply List.flatMap_congr
  intro j _
  simp [grF_eq]

section Body

variable (E b V z a : ℕ) (ws : List ℕ) (Bc : ℕ) (hv : ∀ Z, Bc ≤ Z → 8 * (E + b + V) + 8 ≤ 2 ^ Z)

/-- The parameters seen by the loop over the output wires. -/
def L10 (x7 x8 : ℤ) : List ℤ :=
  [(E : ℤ), (b : ℤ), (V : ℤ), (z : ℤ), (a : ℤ), (ws.length : ℤ), (E : ℤ) - b, x7, x8, ((topT E b z ws : ℕ) : ℤ)]

/-- The parameters seen by one output wire. -/
def LB (x7 x8 : ℤ) (j : ℕ) : List ℤ := L10 E b V z a ws x7 x8 ++ [(j : ℤ)]

def BPre (ys : List ℤ) (m : Mem) : Prop :=
  (∃ x7 x8 : ℤ, ∃ j : ℕ, j < V ∧ ys = LB E b V z a ws x7 x8 j) ∧ HeapAt m a (encL ws)

theorem bodyG_run (x7 x8 : ℤ) (j : ℕ) (m : Mem) (hA : HeapAt m a (encL ws)) :
    (bodyG.run (LB E b V z a ws x7 x8 j) m).buf = m.buf ++ [((grG E b z ws j : ℕ) : ℤ)] := by
  have hl := hA.1
  simp only [encL, List.length_map] at hl
  simp only [bodyG, LProg.run, LB, L10, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero]
  unfold grG
  by_cases h1 : j + E < b
  · rw [ite_eq_left h1, ite_eq_left (by omega : (j : ℤ) + ((E : ℤ) - b) < 0)]
    simp
  · rw [ite_eq_right h1]
    rw [ite_eq_right (by simp; omega : ¬ (if (j : ℤ) + ((E : ℤ) - b) < 0 then (1 : ℤ) else 0) ≠ 0)]
    by_cases h2 : j + E - b < ws.length
    · rw [ite_eq_left h2, ite_eq_left (by omega : (j : ℤ) + ((E : ℤ) - b) < ws.length)]
      simp only [ne_eq, one_ne_zero, not_false_eq_true, ite_true]
      have e : ((a : ℤ) + ((j : ℤ) + ((E : ℤ) - b))).toNat = a + (j + E - b) := by omega
      rw [e, hA.2 _ (by simp [encL]; omega), encL_getD]
    · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ (j : ℤ) + ((E : ℤ) - b) < ws.length)]
      simp

theorem bodyG_work (ys : List ℤ) (m : Mem) : bodyG.work ys m ≤ 10 := by
  simp only [bodyG, LProg.work]
  split_ifs <;> omega

theorem bodyG_fits (x7 x8 : ℤ) (j : ℕ) (m : Mem) (Z : ℕ) (hj : j < V) (hA : HeapAt m a (encL ws))
    (hZ : 8 * (E + b + V) + 8 ≤ 2 ^ Z) (hM : MemB Z m) (h1 : m.buf.length + 10 < 2 ^ Z) :
    bodyG.Fits Z (LB E b V z a ws x7 x8 j) m := by
  have hl := hA.1
  simp only [encL, List.length_map] at hl
  have hh := hM.2.2.2
  simp only [bodyG, LProg.Fits, LB, L10, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero]
  split_ifs <;> omega

include hv in
theorem bodyG_twin : IsTwin bodyG 11 (BPre E b V z a ws)
    (fun ys _ => [((grG E b z ws (ys.getD 10 0).toNat : ℕ) : ℤ)]) (fun _ => 10) (fun _ => Bc) := by
  refine ofFits ?_ ?_ ?_ ?_ ?_
  · simp [bodyG, LProg.WS, Atom.WS]
  · intro ys m _ hp
    obtain ⟨⟨x7, x8, j, _, rfl⟩, hA⟩ := hp
    rw [bodyG_run E b V z a ws x7 x8 j m hA]
    simp [LB, L10]
  · intro ys m _ _
    exact bodyG_work ys m
  · intro Z ys m _ hp hB _ hM h1 _
    obtain ⟨⟨x7, x8, j, hj, rfl⟩, hA⟩ := hp
    exact bodyG_fits E b V z a ws x7 x8 j m Z hj hA (hv Z hB) hM h1
  · intro _
    simp [bodyG, LProg.lmax, Atom.lmax]

def LPre (xs : List ℤ) (m : Mem) : Prop :=
  (∃ x7 x8 : ℤ, xs = L10 E b V z a ws x7 x8) ∧ HeapAt m a (encL ws)

theorem LPre_stable : Stable (LPre E b V z a ws) :=
  fun _ _ P env hp => ⟨hp.1, heapAt_run hp.2 P env⟩

include hv in
theorem loopG_twin : IsTwin (.loop (av 2) bodyG) 10 (LPre E b V z a ws)
    (fun _ _ => (List.range V).flatMap fun j : ℕ => [((grG E b z ws j : ℕ) : ℤ)]) (fun _ => 2 + V * 12)
    (fun _ => Bc) := by
  refine weaken (loopS (B := fun _ => Bc) (av 2) (by show 2 < 10; omega) rfl (LPre_stable E b V z a ws)
    (bodyG_twin E b V z a ws Bc hv) ?_ (fun _ _ _ _ _ _ => le_refl _)) (fun _ _ _ h => h) ?_ ?_
    (fun _ _ _ _ => le_refl _)
  · intro xs m i _ hp hi
    obtain ⟨⟨x7, x8, rfl⟩, hA⟩ := hp
    simp only [L10, Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi
    exact ⟨⟨x7, x8, i, hi, rfl⟩, hA⟩
  · intro xs m _ hp
    obtain ⟨⟨x7, x8, rfl⟩, -⟩ := hp
    simp only [L10, Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    apply List.flatMap_congr
    intro i _
    simp
  · intro xs m _ hp
    obtain ⟨⟨x7, x8, rfl⟩, -⟩ := hp
    simp only [L10, Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    omega

/-- The parameters after `E - b`. -/
def L7 : List ℤ := [(E : ℤ), (b : ℤ), (V : ℤ), (z : ℤ), (a : ℤ), (ws.length : ℤ), (E : ℤ) - b]

include hv in
theorem branchT_twin : IsTwin (.bind .add (av 4) (av 5) (.bind .sub (av 7) (al 1) (.hget (av 8)
      (.loop (av 2) bodyG)))) 7 (fun xs m => xs = L7 E b V z a ws ∧ HeapAt m a (encL ws) ∧ ws.length ≠ 0)
    (fun _ _ => (List.range V).flatMap fun j : ℕ => [((grG E b z ws j : ℕ) : ℤ)])
    (fun _ => 1 + (1 + (2 + (2 + V * 12)))) (fun _ => Bc) := by
  have h9 : IsTwin (.hget (av 8) (.loop (av 2) bodyG)) 9
      (fun xs m => xs = L7 E b V z a ws ++ [(a : ℤ) + ws.length, (a : ℤ) + ws.length - 1] ∧
        HeapAt m a (encL ws) ∧ ws.length ≠ 0)
      (fun _ _ => (List.range V).flatMap fun j : ℕ => [((grG E b z ws j : ℕ) : ℤ)])
      (fun _ => 2 + (2 + V * 12)) (fun _ => Bc) := by
    refine hget (av 8) (by show 8 < 9; omega) (loopG_twin E b V z a ws Bc hv) ?_ (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _) ?_
    · intro xs m _ hp
      obtain ⟨rfl, hA, h0⟩ := hp
      refine ⟨⟨(a : ℤ) + ws.length, (a : ℤ) + ws.length - 1, ?_⟩, hA⟩
      have e : ((a : ℤ) + ws.length - 1).toNat = a + (ws.length - 1) := by omega
      simp only [L7, L10, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero]
      rw [e, hA.2 _ (by simp [encL]; omega), encL_getD]
      simp [topT, h0, topW]
    · intro xs m _ hp
      obtain ⟨rfl, hA, h0⟩ := hp
      have hl := hA.1
      simp only [encL, List.length_map] at hl
      simp only [L7, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      omega
  have h8 : IsTwin (.bind .sub (av 7) (al 1) (.hget (av 8) (.loop (av 2) bodyG))) 8
      (fun xs m => xs = L7 E b V z a ws ++ [(a : ℤ) + ws.length] ∧ HeapAt m a (encL ws) ∧ ws.length ≠ 0)
      (fun _ _ => (List.range V).flatMap fun j : ℕ => [((grG E b z ws j : ℕ) : ℤ)])
      (fun _ => 1 + (2 + (2 + V * 12))) (fun _ => Bc) := by
    refine bind .sub (av 7) (al 1) (by show 7 < 8; omega) trivial h9 ?_ (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _) ?_
    · intro xs m _ hp
      obtain ⟨rfl, hA, h0⟩ := hp
      exact ⟨by simp [L7, Atom.ev, Op.app], hA, h0⟩
    · intro Z xs m _ hp _ _ hM _ _
      obtain ⟨rfl, hA, h0⟩ := hp
      have hl := hA.1
      simp only [encL, List.length_map] at hl
      have hh := hM.2.2.2
      simp only [L7, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero]
      omega
  refine bind .add (av 4) (av 5) (by show 4 < 7; omega) (by show 5 < 7; omega) h8 ?_ (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _) ?_
  · intro xs m _ hp
    obtain ⟨rfl, hA, h0⟩ := hp
    exact ⟨by simp [L7, Atom.ev, Op.app], hA, h0⟩
  · intro Z xs m _ hp _ _ hM _ _
    obtain ⟨rfl, hA, h0⟩ := hp
    have hl := hA.1
    simp only [encL, List.length_map] at hl
    have hh := hM.2.2.2
    simp only [L7, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
    omega

include hv in
theorem branchE_twin : IsTwin (.bind .add (al 0) (al 0) (.bind .lt (av 6) (al 0) (.bind .mul (av 8) (av 3)
      (.loop (av 2) bodyG)))) 7 (fun xs m => xs = L7 E b V z a ws ∧ HeapAt m a (encL ws) ∧ ws.length = 0)
    (fun _ _ => (List.range V).flatMap fun j : ℕ => [((grG E b z ws j : ℕ) : ℤ)])
    (fun _ => 1 + (1 + (1 + (2 + V * 12)))) (fun _ => Bc) := by
  have h9 : IsTwin (.bind .mul (av 8) (av 3) (.loop (av 2) bodyG)) 9
      (fun xs m => xs = L7 E b V z a ws ++ [0, if (E : ℤ) - b < 0 then 1 else 0] ∧
        HeapAt m a (encL ws) ∧ ws.length = 0)
      (fun _ _ => (List.range V).flatMap fun j : ℕ => [((grG E b z ws j : ℕ) : ℤ)])
      (fun _ => 1 + (2 + V * 12)) (fun _ => Bc) := by
    refine bind .mul (av 8) (av 3) (by show 8 < 9; omega) (by show 3 < 9; omega) (loopG_twin E b V z a ws Bc hv)
      ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _) ?_
    · intro xs m _ hp
      obtain ⟨rfl, hA, h0⟩ := hp
      refine ⟨⟨0, if (E : ℤ) - b < 0 then 1 else 0, ?_⟩, hA⟩
      simp only [L7, L10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, topT, h0, ite_true]
      by_cases h : E < b
      · simp [h, show (E : ℤ) - b < 0 by omega]
      · simp [h, show ¬ (E : ℤ) - b < 0 by omega]
    · intro Z xs m _ hp _ hE _ _ _
      obtain ⟨rfl, -, -⟩ := hp
      have hz := hE (z : ℤ) (by simp [L7])
      simp only [L7, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero]
      split_ifs <;> simp_all
  have h8 : IsTwin (.bind .lt (av 6) (al 0) (.bind .mul (av 8) (av 3) (.loop (av 2) bodyG))) 8
      (fun xs m => xs = L7 E b V z a ws ++ [0] ∧ HeapAt m a (encL ws) ∧ ws.length = 0)
      (fun _ _ => (List.range V).flatMap fun j : ℕ => [((grG E b z ws j : ℕ) : ℤ)])
      (fun _ => 1 + (1 + (2 + V * 12))) (fun _ => Bc) := by
    refine bind .lt (av 6) (al 0) (by show 6 < 8; omega) trivial h9 ?_ (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _) ?_
    · intro xs m _ hp
      obtain ⟨rfl, hA, h0⟩ := hp
      exact ⟨by simp [L7, Atom.ev, Op.app], hA, h0⟩
    · intro Z xs m _ hp hB _ _ _ _
      obtain ⟨rfl, -, -⟩ := hp
      have := hv Z hB
      simp only [L7, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero]
      split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega
  refine bind .add (al 0) (al 0) trivial trivial h8 ?_ (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _) ?_
  · intro xs m _ hp
    obtain ⟨rfl, hA, h0⟩ := hp
    exact ⟨by simp [L7, Atom.ev, Op.app], hA, h0⟩
  · intro Z _ _ _ _ hB _ _ _ _
    have := hv Z hB
    simp only [Atom.ev, Op.app]
    simp

include hv in
/-- **The grid reset core**: `gridP` writes `encL (output E b V z ws)` with work `8 + 12 V`. -/
theorem grid_core : IsTwin gridP 6
    (fun xs m => xs = [(E : ℤ), (b : ℤ), (V : ℤ), (z : ℤ), (a : ℤ), (ws.length : ℤ)] ∧ HeapAt m a (encL ws))
    (fun _ _ => encL (WiredGridRound.output E b V z ws)) (fun _ => 8 + V * 12) (fun _ => Bc) := by
  have h7 : IsTwin (.ite (av 5) (.bind .add (av 4) (av 5) (.bind .sub (av 7) (al 1) (.hget (av 8)
      (.loop (av 2) bodyG)))) (.bind .add (al 0) (al 0) (.bind .lt (av 6) (al 0) (.bind .mul (av 8) (av 3)
      (.loop (av 2) bodyG))))) 7 (fun xs m => xs = L7 E b V z a ws ∧ HeapAt m a (encL ws))
      (fun _ _ => (List.range V).flatMap fun j : ℕ => [((grG E b z ws j : ℕ) : ℤ)])
      (fun _ => 7 + V * 12) (fun _ => Bc) := by
    refine ite (av 5) (by show 5 < 7; omega) (branchT_twin E b V z a ws Bc hv) (branchE_twin E b V z a ws Bc hv)
      ?_ ?_
    · intro xs m _ hp hc
      obtain ⟨rfl, hA⟩ := hp
      refine ⟨⟨rfl, hA, ?_⟩, rfl, by omega, le_refl _⟩
      simpa [L7, Atom.ev] using hc
    · intro xs m _ hp hc
      obtain ⟨rfl, hA⟩ := hp
      refine ⟨⟨rfl, hA, ?_⟩, rfl, by omega, le_refl _⟩
      simpa [L7, Atom.ev] using hc
  refine bind .sub (av 0) (av 1) (by show 0 < 6; omega) (by show 1 < 6; omega) h7 ?_ ?_ ?_
    (fun _ _ _ _ => le_refl _) ?_
  · intro xs m _ hp
    obtain ⟨rfl, hA⟩ := hp
    exact ⟨by simp [L7, Atom.ev, Op.app], hA⟩
  · intro _ _ _ _
    rw [encL_output]
  · intro _ _ _ _
    omega
  · intro Z xs m _ hp hB _ _ _ _
    obtain ⟨rfl, -⟩ := hp
    have := hv Z hB
    simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
    rcases le_total b E with h | h
    · rw [show (E : ℤ) - b = ((E - b : ℕ) : ℤ) by omega, Int.natAbs_natCast]
      omega
    · rw [show (E : ℤ) - b = -((b - E : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]
      omega

end Body

theorem pow_bound (n C Z : ℕ) (hC : 3 ≤ C) (h : n.size + C ≤ Z) : 8 * n + 8 ≤ 2 ^ Z := by
  have h1 : n < 2 ^ n.size := Nat.lt_size_self n
  have h2 : 2 ^ (n.size + 3) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at h2
  omega

/-- **The grid reset, explicit twin (`gridRound_twin_explicit`)**: work `8 + 12 V`, width bound
`(E + b + V).size + 3`. -/
theorem gridRound_twin_explicit (E b V z : ℕ) (ws : List ℕ) (a : ℕ) :
    IsTwin gridP 6 (fun xs m => xs = [(E : ℤ), (b : ℤ), (V : ℤ), (z : ℤ), (a : ℤ), (ws.length : ℤ)] ∧
        HeapAt m a (encL ws))
      (fun _ _ => encL (WiredGridRound.output E b V z ws)) (fun _ => 8 + V * 12)
      (fun _ => (E + b + V).size + 3) :=
  grid_core E b V z a ws _ (fun Z hZ => pow_bound _ 3 Z (le_refl _) hZ)

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
