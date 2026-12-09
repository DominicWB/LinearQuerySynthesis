/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SLWord

set_option autoImplicit false

/-!
# Boolean circuits on raw bits, and the relocation of a word circuit

* `BCirc K`: a straight-line circuit of constant, `NOT`, `AND` and `XOR` gates on `K` input bits
  (wires `0, …, K-1`), gate `j` writing wire `K + j`, with an output wire; `BCirc.eval`.
* `relocate`: a word circuit compiled for `nIn` input words of `W` bits each, whose first gate is
  the constant `0`, renumbered to read `nIn` input **bits**: bit `i` stands for word `i`, whose
  other bits are read from the constant gate.
* **`run_relocate`**: on input words holding bits, the relocated circuit computes the same wire
  values as the word circuit.
-/

namespace LinearQuerySynthesis

namespace SLC

/-- **A Boolean circuit on `K` input bits**: gate `j` writes wire `K + j` and reads earlier wires;
the value is that of wire `out`. -/
structure BCirc (K : ℕ) where
  /-- The gates. -/
  gates : List Gt
  /-- The output wire. -/
  out : ℕ

/-- The value of a circuit on the input bits `a`. -/
def BCirc.eval {K : ℕ} (C : BCirc K) (a : Fin K → ZMod 2) : ZMod 2 :=
  run (fun t => if h : t < K then a ⟨t, h⟩ else 0) K C.gates C.out

/-- The gate reading the renumbered wires. -/
def Gt.reloc (σ : ℕ → ℕ) : Gt → Gt
  | const b => const b
  | not i => not (σ i)
  | and i j => and (σ i) (σ j)
  | xor i j => xor (σ i) (σ j)

theorem Gt.reloc_val (σ : ℕ → ℕ) (w : ℕ → ZMod 2) (g : Gt) :
    (g.reloc σ).val w = g.val (fun i => w (σ i)) := by
  cases g <;> rfl

/-- The renumbering of the wires: input word `i` of `W` bits becomes input bit `i` (its other bits
read the constant gate at `K`), and gate `j` moves from `k + j` to `K + j`. -/
def relocW (W k K : ℕ) (t : ℕ) : ℕ := if t < k then (if t % W = 0 then t / W else K) else t - k + K

theorem run_ge (w : ℕ → ZMod 2) : ∀ (k : ℕ) (gs : List Gt) {t : ℕ}, k + gs.length ≤ t →
    run w k gs t = w t
  | k, [], t, _ => rfl
  | k, g :: gs, t, h => by
    rw [run_cons, run_ge _ (k + 1) gs (by simp at h; omega), Function.update_of_ne (by simp at h; omega)]

theorem relocW_reads {W k K : ℕ} (hk : k = K * W) {g : Gt} {j : ℕ} (hg : g.Reads (k + j))
    (h0 : j = 0 → g = Gt.const 0) : (g.reloc (relocW W k K)).Reads (K + j) := by
  have key : ∀ i < k + j, 0 < j → relocW W k K i < K + j := by
    intro i hi hj
    unfold relocW
    split_ifs with h1 h2
    · have : i / W < K := Nat.div_lt_of_lt_mul (by rw [hk] at h1; rwa [Nat.mul_comm] at h1)
      omega
    · omega
    · omega
  rcases Nat.eq_zero_or_pos j with hj | hj
  · rw [h0 hj]; trivial
  · cases g with
    | const b => trivial
    | not i => exact key i hg hj
    | and i i' => exact ⟨key i hg.1 hj, key i' hg.2 hj⟩
    | xor i i' => exact ⟨key i hg.1 hj, key i' hg.2 hj⟩

/-- The relocated circuit is well formed. -/
theorem relocate_WF {W K : ℕ} {gs : List Gt} (hwf : WF (K * W) gs)
    (h0 : ∀ hj : 0 < gs.length, gs[0] = Gt.const 0) :
    WF K (gs.map (Gt.reloc (relocW W (K * W) K))) := by
  intro j hj
  rw [List.length_map] at hj
  rw [List.getElem_map]
  exact relocW_reads rfl (hwf j hj) (fun h => by subst h; exact h0 hj)

/-- **The relocated circuit computes the word circuit.** On input words `x` holding bits, wire
`relocW t` of the relocated circuit on the bits holds the value of wire `t` of the word circuit. -/
theorem run_relocate {W K : ℕ} (hW : 1 ≤ W) {gs : List Gt} (hwf : WF (K * W) gs)
    (hne : 0 < gs.length) (h0 : gs[0] = Gt.const 0) (x : ℕ → ℤ) (hx : ∀ i < K, x i = 0 ∨ x i = 1)
    (t : ℕ) :
    run (fun t => if t < K then ((x t : ℤ) : ZMod 2) else 0) K
        (gs.map (Gt.reloc (relocW W (K * W) K))) (relocW W (K * W) K t) =
      run (inBits W K x) (K * W) gs t := by
  set k := K * W with hk
  set w' : ℕ → ZMod 2 := fun t => if t < K then ((x t : ℤ) : ZMod 2) else 0 with hw'
  set gs' := gs.map (Gt.reloc (relocW W k K)) with hgs'
  have hwf' : WF K gs' := relocate_WF hwf (fun _ => h0)
  have hlen : gs'.length = gs.length := List.length_map _
  -- the input bits
  have hin : ∀ i < k, run w' K gs' (relocW W k K i) = inBits W K x i := by
    intro i hi
    have hiK : i / W < K := Nat.div_lt_of_lt_mul (by rw [hk] at hi; rwa [Nat.mul_comm] at hi)
    have hbits : inBits W K x i = (((x (i / W) % 2 ^ W).toNat / 2 ^ (i % W) % 2 : ℕ) : ZMod 2) := by
      unfold inBits; rw [ite_eq_left (by rw [hk] at hi; exact hi)]
    have hxt : (x (i / W) % 2 ^ W).toNat = (x (i / W)).toNat := by
      rcases hx (i / W) hiK with h | h <;> rw [h]
      · simp
      · have : (1 : ℤ) % 2 ^ W = 1 := Int.emod_eq_of_lt (by norm_num)
          (by have : (2 : ℤ) ≤ 2 ^ W := by
                calc (2 : ℤ) = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
              omega)
        rw [this]
    rw [hbits, hxt]
    unfold relocW
    rw [ite_eq_left hi]
    by_cases hm : i % W = 0
    · rw [ite_eq_left hm, run_lt _ _ _ hiK, hw']
      simp only [hiK, ite_true, hm, pow_zero, Nat.div_one]
      rcases hx (i / W) hiK with h | h <;> rw [h] <;> rfl
    · rw [ite_eq_right hm]
      have hz : (x (i / W)).toNat / 2 ^ (i % W) % 2 = 0 := by
        have h2 : 2 ≤ 2 ^ (i % W) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (i % W) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : (x (i / W)).toNat ≤ 1 := by rcases hx (i / W) hiK with h | h <;> rw [h] <;> simp
        rw [Nat.div_eq_of_lt (by omega)]
      rw [hz]
      have := run_spec w' K gs' hwf' 0 (by omega)
      rw [Nat.add_zero] at this
      rw [this]
      simp [hgs', h0, Gt.reloc, Gt.val]
  -- all wires
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < k
    · rw [hin t ht, run_lt _ _ _ ht]
    by_cases ht2 : t < k + gs.length
    · obtain ⟨j, rfl⟩ : ∃ j, t = k + j := ⟨t - k, by omega⟩
      have hj : j < gs.length := by omega
      have e1 : relocW W k K (k + j) = K + j := by
        unfold relocW; rw [ite_eq_right (by omega)]; omega
      rw [e1, run_spec w' K gs' hwf' j (by omega), run_spec _ k gs hwf j hj]
      simp only [hgs', List.getElem_map]
      rw [Gt.reloc_val]
      exact Gt.val_congr (hwf j hj) fun i hi => ih i hi
    · have e1 : relocW W k K t = t - k + K := by unfold relocW; rw [ite_eq_right ht]
      rw [e1, run_ge _ _ _ (by omega), run_ge _ _ _ (by omega)]
      have h1 : ¬ (t - k + K < K) := by omega
      have h2 : ¬ (t < K * W) := by rw [hk] at ht; exact ht
      simp only [hw', h1, ite_false, inBits, h2]

end SLC

end LinearQuerySynthesis
