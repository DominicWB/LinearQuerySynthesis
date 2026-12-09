import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Leaf
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Iter

set_option autoImplicit false

/-! Supporting definitions and lemmas (`seedVal`, `bitsOf`, `sArgs`, `seedIdx_eq`, `seedStep_run`, `seedStep_work`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP TW5

/-- The value of one seed: the residue below `Bq` modulo `M`, then `g` Horner steps. -/
def seedVal (Bq M g L r s a : ℕ) : ℕ :=
  hornerV L r (fun d => s * SampledCodes.slot d) g (if a < Bq then a % M else 0) 0

/-- The `K` low bits of `v`, one number each. -/
def bitsOf (K v : ℕ) : List ℤ := (List.range K).map fun t => ((v / 2 ^ t % 2 : ℕ) : ℤ)

/-- The parameters of one seed. -/
def sArgs (Bq M g L r s K addr : ℕ) : List ℤ :=
  [(Bq : ℤ), (M : ℤ), (g : ℤ), (L : ℤ), (r : ℤ), (s : ℤ), (K : ℤ), (addr : ℤ)]

theorem seedIdx_eq (Bq M a : ℕ) :
    ((if (a : ℤ) < (Bq : ℤ) then (1 : ℤ) else 0) * ((a : ℤ) % (M : ℤ))) =
      (((if a < Bq then a % M else 0 : ℕ)) : ℤ) := by
  by_cases h : a < Bq
  · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left h]; push_cast; ring
  · rw [ite_eq_right (by exact_mod_cast h), ite_eq_right h]; simp

theorem seedStep_run (Bq M g L r s K addr a : ℕ) (hs : s ≤ 1) (hL : 0 < L) (Hh b : List ℤ)
    (ha : Hh.getD addr 0 = (a : ℤ)) :
    ∃ H' : List ℤ, H'.length = Hh.length + 2 + 2 * g + K ∧
      seedStep.run (sArgs Bq M g L r s K addr) ⟨b, Hh⟩ = ⟨b ++ bitsOf K (seedVal Bq M g L r s a), H'⟩ := by
  obtain ⟨H1, hl1, he1⟩ := digLoop_run g L r s (if a < Bq then a % M else 0) 0 hs hL Hh b
  obtain ⟨H2, hl2, he2⟩ := bitLoop_run K (hornerV L r (fun d => s * SampledCodes.slot d) g
    (if a < Bq then a % M else 0) 0) (H1 ++ [(((if a < Bq then a % M else 0) / L ^ g : ℕ) : ℤ)]) b
  refine ⟨H2 ++ [((hornerV L r (fun d => s * SampledCodes.slot d) g (if a < Bq then a % M else 0) 0 / 2 ^ K : ℕ) : ℤ)],
    by simp [hl2, hl1]; ring, ?_⟩
  simp only [Nat.cast_zero] at he1
  simp only [seedStep, sArgs, av, al, LProg.run, Op.app, ev_var, ev_lit, List.append_assoc, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, ha, seedIdx_eq]
  rw [run_call (by simp) (by simp) (by simp [Atom.WS]), run_call (by simp) (by simp) (by simp [Atom.WS])]
  simp only [argVals, List.map_cons, List.map_nil, ev_var, List.getD_cons_zero, List.getD_cons_succ]
  rw [he1]
  simp only [List.append_assoc, List.singleton_append] at he2
  rw [he2]
  rfl

theorem seedStep_work (Bq M g L r s K addr : ℕ) (m : Mem) :
    seedStep.work (sArgs Bq M g L r s K addr) m = 13 + 26 * g + 12 * K := by
  simp only [seedStep, sArgs, av, al, LProg.work, LProg.run, Op.app, ev_var, ev_lit, List.append_assoc,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  rw [work_call (by simp) (by simp) (by simp [Atom.WS]), work_call (by simp) (by simp) (by simp [Atom.WS])]
  simp only [argVals, List.map_cons, List.map_nil, ev_var, List.getD_cons_zero, List.getD_cons_succ]
  rw [digLoop_work, bitLoop_work]
  ring

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis
