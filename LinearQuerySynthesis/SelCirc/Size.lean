/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SelCirc.Range

/-!
# The size of the stage circuit and the cost of writing it

* `size_exprAt`: every expression of the stage program has at most `5(d + s) + 15` nodes, so the
  program has at most `total × (5(d + s) + 15)` nodes (`letsSize_prog`), where
  `total = 2d + s (8s² + 8Ks² + 4ds + 5d + 2)` is its number of variables.
* `gates_le`: the generated circuit has at most `2 + 3840 W² (K + 1) (d + s + 1)⁴` gates, that is
  `d⁴ poly(n + p)` (`K = O(log d)` doublings, words of `W = poly(n + p)` bits).
* **The cost of writing the circuit** (`writeCost`): a gate is written with the binary digits of
  the wire numbers it reads (`gateBits`). Every wire number is below `nIn W + #gates`
  (`WF`), so writing the circuit costs at most `#gates · (2 size(nIn W + #gates) + 3)` bit
  operations (`writeCost_le`); with the gate count this is `d⁴ poly(n + p)`.
-/

namespace LinearQuerySynthesis

namespace SelC

open SLC SLC.WExp Exec

namespace Par

variable (P : Par)

theorem size_sumE_range {m c : ℕ} {f : ℕ → WExp} (h : ∀ i < m, (f i).size ≤ c) :
    (sumE ((List.range m).map f)).size ≤ m * (c + 1) + 1 := by
  rw [size_sumE, List.map_map]
  have := list_sum_map_le (List.range m) (fun i => (f i).size + 1) (c + 1)
    fun i hi => by have := h i (List.mem_range.1 hi); omega
  simp only [List.length_range] at this
  exact Nat.add_le_add_right this 1

theorem size_cmulE (p a b c d : ℕ) : (cmulE p (var a) (var b) (var c) (var d)).size = 3 := by
  unfold cmulE; split_ifs <;> rfl

theorem size_prodE (s : ℕ) (A B : ℕ → ℕ → ℕ → ℕ) (a c p : ℕ) :
    (prodE s A B a c p).size ≤ 4 * s + 1 := by
  have := size_sumE_range (m := s) (c := 3)
    (f := fun m => cmulE p (var (A a m 0)) (var (A a m 1)) (var (B m c 0)) (var (B m c 1)))
    fun _ _ => le_of_eq (size_cmulE _ _ _ _ _)
  unfold prodE; omega

/-- The largest expression of the program. -/
def Smax : ℕ := 5 * (P.n + P.s) + 15

/-- **Every expression of the stage program has at most `5(d + s) + 15` nodes.** -/
theorem size_exprAt : ∀ u < P.total, (P.exprAt u).size ≤ P.Smax := by
  refine P.exprAt_cases (fun _ e => e.size ≤ P.Smax) ?_ ?_ ?_
  · intro _ _; unfold Smax; simp [size]
  · intro j o hj ho
    refine P.stepE_cases (fun _ e => e.size ≤ P.Smax) j ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ o ho
    · intro a c p _ _ _
      have := size_sumE_range (m := P.n) (c := 4)
        (f := fun r => mul (var (P.uIn j r)) (gramTerm p (var (P.xI r a 0)) (var (P.xI r a 1))
          (var (P.xI r c 0)) (var (P.xI r c 1)))) fun _ _ => by
            simp only [size]; unfold gramTerm; split_ifs <;> simp [size]
      unfold tE Smax; omega
    · intro z a c p _ _ _ _; simp [eE, size, Smax]
    · intro z k w a c p _ _ _ _ _ _ _
      have h1 := size_prodE P.s (P.eI j z) (P.eI j z) a c p
      have h2 := size_prodE P.s (P.nI j z (k - 1) 0) (P.nI j z (k - 1) 0) a c p
      have h3 := size_prodE P.s (P.nI j z (k - 1) 0) (P.nI j z (k - 1) 1) a c p
      unfold nE Smax
      split_ifs <;> simp only [size_divE, size] <;> omega
    · intro a c p _ _ _
      have := size_prodE P.s (P.nI j 1 P.K 1) (P.nI j 1 P.K 1) a c p
      unfold r2E Smax; omega
    · have h1 := size_sumE_range (m := P.s) (c := 0)
        (f := fun a => var (P.nI j 0 P.K 1 a a 0)) fun _ _ => le_rfl
      have h2 := size_sumE_range (m := P.s) (c := 0)
        (f := fun a => var (P.nI j 1 P.K 1 a a 0)) fun _ _ => le_rfl
      unfold bE Smax; simp only [size]; omega
    · intro z r a p _ _ _ _
      have := size_sumE_range (m := P.s) (c := 3)
        (f := fun c => wTerm p (var (P.mOf j z a c 0)) (var (P.mOf j z a c 1)) (var (P.xI r c 0))
          (var (P.xI r c 1))) fun _ _ => by unfold wTerm; split_ifs <;> simp [size]
      unfold wE Smax; omega
    · intro z r _ _
      have := size_sumE_range (m := P.s) (c := 3)
        (f := fun a => sub (mul (var (P.xI r a 0)) (var (P.wI j z r a 0)))
          (mul (var (P.xI r a 1)) (var (P.wI j z r a 1)))) fun _ _ => by simp [size]
      unfold qE Smax; omega
    · intro r _; simp [accE, testE, size_geZ, size, Smax]
    · intro r hr
      have := size_sumE_range (m := r) (c := 0) (f := fun r' => var (P.accI j r')) fun _ _ => le_rfl
      unfold hE Smax; simp only [size_geZ, size]; omega
    · have := size_sumE_range (m := P.n) (c := 2)
        (f := fun (r : ℕ) => mul (cst (r : ℤ)) (var (P.hI j r))) fun _ _ => by simp [size]
      unfold idxE Smax; omega
    · intro r _; simp [uE, size, Smax]
  · intro r hr
    have h1 := size_sumE_range (m := P.s) (c := 2)
      (f := fun (j : ℕ) => mul (cst (j : ℤ)) (var (P.hI j r))) fun _ _ => by simp [size]
    have h2 := size_sumE_range (m := r) (c := 2)
      (f := fun r' => sub (cst 1) (var (P.uIn P.s r'))) fun _ _ => by simp [size]
    unfold dE Smax; simp only [size]; omega

/-- **The size of the stage program.** -/
theorem letsSize_prog : letsSize P.prog ≤ P.total * P.Smax := by
  have := list_sum_map_le P.prog WExp.size P.Smax fun e he => by
    obtain ⟨u, hu⟩ := List.mem_iff_getElem.1 he
    obtain ⟨hu', rfl⟩ := hu
    rw [P.prog_get]
    exact P.size_exprAt u (by rw [prog_length] at hu'; exact hu')
  rw [prog_length] at this
  exact this

theorem total_le : P.total ≤ 32 * ((P.K + 1) * (P.n + P.s + 1) ^ 3) := by
  have hq : P.q2 = 2 * (P.s * P.s) := rfl
  have hnin : P.nIn = 2 * (P.n * P.s) := rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -, -⟩ := P.offs_facts
  have hSZ : P.SZ = 8 * (P.s * P.s) + 8 * (P.K * (P.s * P.s)) + 4 * (P.n * P.s) + 5 * P.n + 2 := by
    rw [h10]; unfold oU oIdx oH oAcc oQ2 oW2 oQ1 oW1 oB; rw [hq, hnin]; ring
  have et : P.total = 8 * ((P.K + 1) * (P.s * P.s * P.s)) + 4 * (P.n * P.s * P.s) +
      5 * (P.n * P.s) + 2 * P.s + 2 * P.n := by
    unfold total; rw [hSZ]; ring
  set N := P.n + P.s + 1
  have h1 : P.n ≤ N := by omega
  have h2 : P.s ≤ N := by omega
  have hN : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num) N
  have hN2 : N * N ≤ N ^ 3 := by
    rw [show N ^ 3 = N * N * N by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
  have a1 : P.s * P.s * P.s ≤ N ^ 3 := by
    rw [show N ^ 3 = N * N * N by ring]; exact Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h2
  have a2 : P.n * P.s * P.s ≤ N ^ 3 := by
    rw [show N ^ 3 = N * N * N by ring]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2
  have a3 : P.n * P.s ≤ N ^ 3 := le_trans (Nat.mul_le_mul h1 h2) hN2
  have b1 : (P.K + 1) * (P.s * P.s * P.s) ≤ (P.K + 1) * N ^ 3 := Nat.mul_le_mul_left _ a1
  have b2 : N ^ 3 ≤ (P.K + 1) * N ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  rw [et]
  omega

/-- **The gate count**: `d⁴ poly(n + p)`. -/
theorem gates_le : 2 + 6 * P.W ^ 2 * letsSize P.prog ≤
    2 + 3840 * P.W ^ 2 * ((P.K + 1) * (P.n + P.s + 1) ^ 4) := by
  have h1 := P.letsSize_prog
  have h2 := P.total_le
  have h3 : P.Smax ≤ 20 * (P.n + P.s + 1) := by unfold Smax; omega
  have h4 : letsSize P.prog ≤ 32 * ((P.K + 1) * (P.n + P.s + 1) ^ 3) * (20 * (P.n + P.s + 1)) :=
    h1.trans (Nat.mul_le_mul h2 h3)
  have e : 32 * ((P.K + 1) * (P.n + P.s + 1) ^ 3) * (20 * (P.n + P.s + 1)) =
      640 * ((P.K + 1) * (P.n + P.s + 1) ^ 4) := by ring
  rw [e] at h4
  have := Nat.mul_le_mul_left (6 * P.W ^ 2) h4
  have e2 : 6 * P.W ^ 2 * (640 * ((P.K + 1) * (P.n + P.s + 1) ^ 4)) =
      3840 * P.W ^ 2 * ((P.K + 1) * (P.n + P.s + 1) ^ 4) := by ring
  omega

end Par

/-! ### The cost of writing the circuit -/

/-- The bits written for a gate: its kind and the binary digits of the wire numbers it reads. -/
def gateBits : Gt → ℕ
  | .const _ => 2
  | .not i => i.size + 2
  | .and i j => i.size + j.size + 2
  | .xor i j => i.size + j.size + 2

/-- **The cost of writing a circuit**: the bits of all its gates. -/
def writeCost (C : List Gt) : ℕ := (C.map gateBits).sum

theorem gateBits_le {g : Gt} {N : ℕ} (h : g.Reads N) : gateBits g ≤ 2 * N.size + 2 := by
  have hs : ∀ i, i < N → i.size ≤ N.size := fun i hi => Nat.size_le_size hi.le
  cases g with
  | const _ => simp [gateBits]
  | not i => have := hs i h; simp only [gateBits]; omega
  | and i j => have := hs i h.1; have := hs j h.2; simp only [gateBits]; omega
  | xor i j => have := hs i h.1; have := hs j h.2; simp only [gateBits]; omega

theorem reads_mono {g : Gt} {N N' : ℕ} (h : g.Reads N) (hN : N ≤ N') : g.Reads N' := by
  cases g with
  | const _ => trivial
  | not i => exact lt_of_lt_of_le h hN
  | and i j => exact ⟨lt_of_lt_of_le h.1 hN, lt_of_lt_of_le h.2 hN⟩
  | xor i j => exact ⟨lt_of_lt_of_le h.1 hN, lt_of_lt_of_le h.2 hN⟩

/-- **Writing a well-formed circuit** on `k` input wires costs at most
`#gates · (2 size(k + #gates) + 2)` bit operations. -/
theorem writeCost_le {k : ℕ} {C : List Gt} (h : WF k C) :
    writeCost C ≤ C.length * (2 * (k + C.length).size + 2) := by
  unfold writeCost
  apply list_sum_map_le
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hg
  exact gateBits_le (reads_mono (h j hj) (by omega))

end SelC

end LinearQuerySynthesis
