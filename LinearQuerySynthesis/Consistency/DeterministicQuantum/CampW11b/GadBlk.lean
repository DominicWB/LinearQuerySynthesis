import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadField
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.Gd
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadArg
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadCmp
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadInt
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadRun

/-!
# G: the integer blocks of the decoder on their argument variables

The values of the blocks of `LevD` built from the integer gadgets, on the bits of the argument variables
(the low bits of bounded integers), with the residues folded (`(a mod M - ∑ b_i mod M) mod M =
(a - ∑ b_i) mod M`):

* `bc1_eqConstL_eval` (`isrBD`), `bcE_incL_eval` (`pcED`), `bcE_negL_eval` (`wvBD`);
* `bc1_subsL_eval` (`sBD`: bit `j` of `x - ∑_i f_i mod 2^B`), `bc1_addsL_norL_eval` (`cuBD`:
  `[x + ∑_i f_i ≡ 0 mod 2^B]`);
* `bc1_leConstL_eval`, `bc1_addL_norL_eval` (`finBD`; see `bcE_sumExtL_eval'` in `CampW11i/Lev.lean`
  for the operand-guarded sum-extension block);
* `numW_argW_bitsA'`, `numW_groups`, `numW_groups0` (input-wire evaluation for grouped bit blocks).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis
namespace Refined
namespace YC

open SLC

/-! ## Residues -/

theorem list_sum_emod (l : List ℤ) (M : ℤ) : (l.map (· % M)).sum % M = l.sum % M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, Int.add_emod, ih, Int.emod_emod, ← Int.add_emod]

theorem emod_sub_sum_emod (a : ℤ) (l : List ℤ) (M : ℤ) :
    (a % M - (l.map (· % M)).sum) % M = (a - l.sum) % M := by
  rw [Int.sub_emod, Int.emod_emod, list_sum_emod, ← Int.sub_emod]

theorem emod_add_sum_emod (a : ℤ) (l : List ℤ) (M : ℤ) :
    (a % M + (l.map (· % M)).sum) % M = (a + l.sum) % M := by
  rw [Int.add_emod, Int.emod_emod, list_sum_emod, ← Int.add_emod]

theorem neg_emod_emod (a M : ℤ) : (-(a % M)) % M = (-a) % M := by
  have h : -(a % M) = -a + M * (a / M) := by have := Int.emod_add_ediv_mul a M; linarith
  rw [h, Int.add_mul_emod_self_left]

/-! ## Argument layouts -/

theorem numW_argW_bitsA' (v : ℕ → ℤ) (x B : ℕ) :
    (numW (argW v (bitsA x B)) (List.range B) : ℤ) = v x % 2 ^ B := by
  have := numW_argW_bitsA v x B []
  rwa [List.append_nil] at this

/-- The groups `B (l + 1), …` of `A ++ L.flatMap (bitsA (f ·) B)` (`|A| = B`) carry `v (f i) mod 2^B`. -/
theorem numW_groups (v : ℕ → ℤ) (A : List (ℕ × ℕ)) (f : ℕ → ℕ) (B : ℕ) (L : List ℕ) (hA : A.length = B) :
    (((List.range L.length).map fun l => List.range' (B * (l + 1)) B).map fun y =>
      (numW (argW v (A ++ L.flatMap fun i => bitsA (f i) B)) y : ℤ)) = L.map fun i => v (f i) % 2 ^ B := by
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro l h1 h2
  simp only [List.getElem_map, List.getElem_range, Function.comp]
  exact numW_argW_flatMap v A f B L (by simpa using h2) (by rw [hA]; ring)

/-- The groups `B l` of `L.flatMap (bitsA (f ·) B)` carry `v (f i) mod 2^B`. -/
theorem numW_groups0 (v : ℕ → ℤ) (f : ℕ → ℕ) (B s : ℕ) :
    (((List.range s).map fun i => List.range' (B * i) B).map fun y =>
      (numW (argW v ((List.range s).flatMap fun i => bitsA (f i) B)) y : ℤ)) =
      (List.range s).map fun i => v (f i) % 2 ^ B := by
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro l h1 h2
  simp only [List.getElem_map, List.getElem_range, Function.comp]
  have := numW_argW_flatMap v [] f B (List.range s) (l := l) (off := B * l) (by simpa using h2)
    (by simp; ring)
  simpa using this

theorem flatMap_groups_below (B : ℕ) (A : List (ℕ × ℕ)) (f : ℕ → ℕ) (L : List ℕ) (hA : A.length = B) :
    Below (A ++ L.flatMap fun i => bitsA (f i) B).length
      (List.range B ++ ((List.range L.length).map fun l => List.range' (B * (l + 1)) B).flatten) := by
  intro x hx
  simp only [List.length_append, flatMap_bitsA_length, hA, List.mem_append, List.mem_range,
    List.mem_flatten, List.mem_map] at hx ⊢
  rcases hx with hx | ⟨y, ⟨l, hl, rfl⟩, hx⟩
  · omega
  · rw [List.mem_range'_1] at hx
    have : B * (l + 1) + B ≤ B + L.length * B := by
      have : l + 1 ≤ L.length := hl
      nlinarith
    omega

/-! ## The integer blocks -/

/-- **`isrBD`**: `[v x mod 2^B = c mod 2^B]`. -/
theorem bc1_eqConstL_eval (v : ℕ → ℤ) (x B c : ℕ) :
    (bc1 (bitsA x B) (eqConstL (List.range B) c)).eval v =
      if v x % 2 ^ B = ((c % 2 ^ B : ℕ) : ℤ) then 1 else 0 := by
  have hins : Below (bitsA x B).length (List.range B) := by
    intro i hi; simp [bitsA_length] at hi ⊢; exact hi
  rw [(comp1_eqConstL (List.range B) c).bc1_eval hins, List.length_range]
  have e := numW_argW_bitsA' v x B
  by_cases h : numW (argW v (bitsA x B)) (List.range B) = c % 2 ^ B
  · rw [ite_eq_left h, ite_eq_left (by rw [← e, h])]; rfl
  · rw [ite_eq_right h, ite_eq_right (by rw [← e]; exact_mod_cast h)]; rfl

/-- **`pcED`**: `v x + [bit 0 of v f] mod 2^B`. -/
theorem bcE_incL_eval (v : ℕ → ℤ) (x f B : ℕ) :
    (bcE (bitsA x B ++ [(f, 0)]) (incL (List.range B) B)).eval v =
      (v x + (bitZ (v f) 0).val) % 2 ^ B := by
  have hins : Below (bitsA x B ++ [(f, 0)]).length (List.range B ++ [B]) := by
    intro i hi; simp [bitsA_length] at hi ⊢; omega
  rw [(compN_incL (List.range B) B).bcE_eval hins, List.length_range, numW_argW_bitsA]
  have := argW_append_right v (bitsA x B) [(f, 0)] 0
  rw [bitsA_length, Nat.add_zero] at this
  rw [this, argW_of_getElem? v (a := (f, 0)) rfl, Int.emod_add_emod]

/-- **`wvBD`**: `-v x mod 2^B`. -/
theorem bcE_negL_eval (v : ℕ → ℤ) (x B : ℕ) :
    (bcE (bitsA x B) (negL (List.range B))).eval v = (-v x) % 2 ^ B := by
  have hins : Below (bitsA x B).length (List.range B) := by
    intro i hi; simp [bitsA_length] at hi ⊢; exact hi
  rw [(compN_negL (List.range B)).bcE_eval hins, List.length_range, numW_argW_bitsA']
  rw [neg_emod_emod]

/-- **`sBD`**: bit `j < B` of `v x - ∑_{i ∈ L} v (f i) mod 2^B`. -/
theorem bc1_subsL_eval (v : ℕ → ℤ) (x B : ℕ) (f : ℕ → ℕ) (L : List ℕ) {j : ℕ} (hj : j < B) :
    (bc1 (bitsA x B ++ L.flatMap fun i => bitsA (f i) B)
      (do
        let r ← subsL (List.range B) ((List.range L.length).map fun l => List.range' (B * (l + 1)) B)
        pure (r.getD j 0))).eval v =
      (v x - (L.map fun i => v (f i)).sum) % 2 ^ B / 2 ^ j % 2 := by
  have hc := compN_subsL ((List.range L.length).map fun l => List.range' (B * (l + 1)) B) (List.range B)
    (fun y hy => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy; simp)
  rw [List.length_range] at hc
  rw [(hc.getD hj).bc1_eval (flatMap_groups_below B (bitsA x B) f L (bitsA_length x B))]
  rw [show ∀ z : ℤ, ((z / 2 ^ j % 2 : ℤ) : ZMod 2) = bitZ z j from fun _ => rfl, bitZ_val,
    numW_argW_bitsA, numW_groups v _ f B L (bitsA_length x B)]
  congr 2
  rw [show (L.map fun i => v (f i) % 2 ^ B) = (L.map fun i => v (f i)).map (· % 2 ^ B) by
    rw [List.map_map]; rfl, emod_sub_sum_emod]

/-- **`cuBD`**: `[v x + ∑_{i ∈ L} v (f i) ≡ 0 mod 2^B]`. -/
theorem bc1_addsL_norL_eval (v : ℕ → ℤ) (x B : ℕ) (f : ℕ → ℕ) (L : List ℕ) :
    (bc1 (bitsA x B ++ L.flatMap fun i => bitsA (f i) B)
      (do
        let r ← addsL (List.range B) ((List.range L.length).map fun l => List.range' (B * (l + 1)) B)
        norL r)).eval v =
      if (v x + (L.map fun i => v (f i)).sum) % 2 ^ B = 0 then 1 else 0 := by
  have hc := compN_addsL ((List.range L.length).map fun l => List.range' (B * (l + 1)) B) (List.range B)
    (fun y hy => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy; simp)
  rw [List.length_range] at hc
  rw [hc.norL.bc1_eval (flatMap_groups_below B (bitsA x B) f L (bitsA_length x B))]
  rw [numW_argW_bitsA, numW_groups v _ f B L (bitsA_length x B),
    show (L.map fun i => v (f i) % 2 ^ B) = (L.map fun i => v (f i)).map (· % 2 ^ B) by
      rw [List.map_map]; rfl, emod_add_sum_emod]
  split_ifs <;> rfl


/-- **`finBD`, the bound check**: `[v x mod 2^B ≤ c]` (`c < 2^B`). -/
theorem bc1_leConstL_eval (v : ℕ → ℤ) (x B c : ℕ) (hc : c < 2 ^ B) :
    (bc1 (bitsA x B) (leConstL (List.range B) c)).eval v = if v x % 2 ^ B ≤ c then 1 else 0 := by
  have hins : Below (bitsA x B).length (List.range B) := by
    intro i hi; simp [bitsA_length] at hi ⊢; exact hi
  rw [(comp1_leConstL (List.range B) c (by simpa using hc)).bc1_eval hins]
  have e := numW_argW_bitsA' v x B
  by_cases h : numW (argW v (bitsA x B)) (List.range B) ≤ c
  · rw [ite_eq_left h, ite_eq_left (by rw [← e]; exact_mod_cast h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by rw [← e]; exact_mod_cast h)]; rfl

/-- **`finBD`, the register check of `z₀`**: `[v x + v y ≡ 0 mod 2^B]`. -/
theorem bc1_addL_norL_eval (v : ℕ → ℤ) (x y B : ℕ) :
    (bc1 (bitsA x B ++ bitsA y B)
      (do let r ← addL (List.range B) (List.range' B B); norL r)).eval v =
      if (v x + v y) % 2 ^ B = 0 then 1 else 0 := by
  have hc := compN_addL (List.range B) (List.range' B B) (by simp)
  rw [List.length_range] at hc
  have hins : Below (bitsA x B ++ bitsA y B).length (List.range B ++ List.range' B B) := by
    intro i hi; simp [bitsA_length, List.mem_range'_1] at hi ⊢; omega
  rw [hc.norL.bc1_eval hins]
  have ey : (numW (argW v (bitsA x B ++ bitsA y B)) (List.range' B B) : ℤ) = v y % 2 ^ B :=
    numW_argW v fun q hq => by
      rw [List.getElem?_append_right (by simp [bitsA_length]), bitsA_length, Nat.add_sub_cancel_left]
      exact getElem?_bitsA hq
  rw [numW_argW_bitsA, ey, ← Int.add_emod]
  split_ifs <;> rfl


end YC
end Refined
end LinearQuerySynthesis
