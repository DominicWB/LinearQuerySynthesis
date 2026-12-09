import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1SubDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.Base

set_option autoImplicit false

/-! # Shared small helpers leaf proofs (`B1a`..`B1e`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays ColumnWords
  ComplexFeedbackInput W5at

theorem cEnv_append (m : Mem) : ∀ (ss : List Stp) (env : List ℤ), ∃ r, cEnv m ss env = env ++ r
  | [], _ => ⟨[], by simp [cEnv]⟩
  | s :: ss, env => by
    obtain ⟨r, hr⟩ := cEnv_append m ss (env ++ [s.val m env])
    exact ⟨s.val m env :: r, by rw [cEnv, hr, List.append_assoc]; rfl⟩

theorem cOK_of_env {Z : ℕ} {m : Mem} : ∀ (ss : List Stp) (env : List ℤ),
    (∀ s ∈ ss, ∃ o a b, s = Stp.bd o a b) →
    (∀ x ∈ (cEnv m ss env).drop env.length, x.natAbs < 2 ^ Z) → cOK Z m ss env
  | [], _, _, _ => trivial
  | s :: ss, env, hbd, h => by
    obtain ⟨o, a, b, rfl⟩ := hbd s (by simp)
    obtain ⟨r, hr⟩ := cEnv_append m ss (env ++ [Stp.val m env (.bd o a b)])
    have hdrop : (cEnv m (Stp.bd o a b :: ss) env).drop env.length = Stp.val m env (.bd o a b) :: r := by
      rw [cEnv, hr, List.append_assoc, List.drop_left]; rfl
    refine ⟨?_, cOK_of_env ss _ (fun s' hs' => hbd s' (by simp [hs'])) fun x hx => ?_⟩
    · exact h _ (by rw [hdrop]; simp [Stp.val])
    · rw [hr, List.drop_left] at hx
      exact h x (by rw [hdrop]; simp [hx])

theorem natAbs_lt_of_bound {v N Z : ℕ} (hv : v ≤ N) (hZ : N.size ≤ Z) : ((v : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  exact lt_of_le_of_lt hv (lt_of_lt_of_le (Nat.lt_size_self N) (Nat.pow_le_pow_right (by norm_num) hZ))

theorem natAbs_le_of_bound {v : ℤ} {N Z : ℕ} (hv : v.natAbs ≤ N) (hZ : N.size ≤ Z) : v.natAbs < 2 ^ Z :=
  lt_of_le_of_lt hv (lt_of_lt_of_le (Nat.lt_size_self N) (Nat.pow_le_pow_right (by norm_num) hZ))

theorem size_add_le_of_mul {a k c : ℕ} (hk : a ≤ 2 ^ k * c) : a.size ≤ c.size + k := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Nat.size_le]
    have hc : c < 2 ^ c.size := Nat.lt_size_self c
    have hpow : 2 ^ (c.size + k) = 2 ^ k * 2 ^ c.size := by rw [pow_add, mul_comm]
    rw [hpow]
    exact lt_of_le_of_lt hk (Nat.mul_lt_mul_of_pos_left hc (by positivity))

theorem size_mul_le_add {a b : ℕ} : (a * b).size ≤ a.size + b.size := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Nat.size_le]
    have h1 : a < 2 ^ a.size := Nat.lt_size_self a
    have h2 : b < 2 ^ b.size := Nat.lt_size_self b
    rw [pow_add]
    exact Nat.mul_lt_mul'' h1 h2

theorem size_add_const_le {a k : ℕ} (h : a ≤ 2 ^ k) : a.size ≤ k + 1 := by
  rw [Nat.size_le]
  exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem nat_size_le_of_le_mul_add {v M K : ℕ} (hv : v ≤ K * M + K) :
    v.size ≤ M.size + (2 * K).size := by
  by_cases hK : K = 0
  · subst hK; simp at hv; subst hv; simp
  · have h1 : K * M + K = K * (M + 1) := by ring
    have h2 : M + 1 ≤ 2 ^ M.size := Nat.lt_size_self M
    have h3 : K * (M + 1) < (2 * K) * 2 ^ M.size := by
      have : K < 2 * K := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left K h2) (Nat.mul_lt_mul_of_pos_right this (by positivity))
    have h4 : 2 * K < 2 ^ (2 * K).size := Nat.lt_size_self (2 * K)
    rw [Nat.size_le, pow_add]
    calc v ≤ K * (M + 1) := h1 ▸ hv
      _ < (2 * K) * 2 ^ M.size := h3
      _ ≤ 2 ^ (2 * K).size * 2 ^ M.size := Nat.mul_le_mul_right _ h4.le
      _ = 2 ^ M.size * 2 ^ (2 * K).size := mul_comm _ _

theorem encLEs_append (xs ys : List Refined.LX.LE) :
    TwinLX.encLEs (xs ++ ys) = TwinLX.encLEs xs ++ TwinLX.encLEs ys := by
  simp [TwinLX.encLEs]

theorem encLEs_flatMap {α : Type} (f : α → List Refined.LX.LE) (l : List α) :
    TwinLX.encLEs (l.flatMap f) = l.flatMap (fun a => TwinLX.encLEs (f a)) := by
  simp [TwinLX.encLEs, List.flatMap_assoc]

theorem encLEs_ofFn {n : ℕ} (f : Fin n → WExp) :
    TwinLX.encLEs ((List.ofFn f).map Refined.LX.LE.e) =
      (List.range n).flatMap fun i => if h : i < n then TwinLX.encLE (.e (f ⟨i, h⟩)) else [] := by
  unfold TwinLX.encLEs
  rw [List.ofFn_eq_map, List.map_map, List.flatMap_map, finRange_flatMap]
  rfl

theorem encL_srcTab (n : ℕ) (R : ℕ → List ℕ) (z0 z1 : ℕ) :
    encL (srcTab n R z0 z1) = ((List.range n).flatMap fun i => encL (R i)) ++ [(z0 : ℤ), (z1 : ℤ)] := by
  unfold srcTab
  rw [encL_append, encL_flatMap]
  rfl

theorem hmp_heapAt_encL (a : ℕ) (l : List ℕ) : HMP (fun m => HeapAt m a (encL l)) :=
  hmp_heapAt a (encL l)

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
