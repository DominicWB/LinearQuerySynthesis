import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadInt
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadArg
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadRun

/-!
# G: sums of operands, comparisons with constants

* `CompL.bind1`, `CompL.bindL`: a one-output or bit-output gadget reading the output bits of a
  bit-output gadget (used here for `eqConstL`; the field gadgets `fmulL`, `faddMulL` are three such
  stages);
* `compN_sumExtL` (`∑ ops mod 2^B`, the operands zero-extended to `B` wires; `5 B |ops| + 1` gates);
* `comp1_eqConstL` (`[xs = x mod 2^|xs|]`, at most `2 |xs| + 1` gates);
* `comp1_leConstL` (`[xs ≤ x]` for `x < 2^|xs|`, `7 |xs| + 10` gates).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis
namespace Refined
namespace YC

open SLC

/-! ## Composition after a bit-output gadget -/

namespace CompL

variable {b : Bld (List ℕ)} {ins : List ℕ} {n : ℕ} {V : ℕ → (ℕ → ZMod 2) → ZMod 2}

/-- **Composition**: a one-output gadget `g r` reading the output bits `r` of `b` (as the function
`i ↦ w (r.getD i 0)`, read at `i < n`) and the wires `ins2`. -/
theorem bind1 (hb : CompL b ins n V) {g : List ℕ → Bld ℕ} {ins2 : List ℕ}
    {U : (ℕ → ZMod 2) → (ℕ → ZMod 2) → ZMod 2}
    (hU1 : ∀ (f f' : ℕ → ZMod 2) (w : ℕ → ZMod 2), (∀ i < n, f i = f' i) → U f w = U f' w)
    (hU2 : ∀ f (w w' : ℕ → ZMod 2), (∀ i ∈ ins2, w i = w' i) → U f w = U f w')
    (hg : ∀ r : List ℕ, r.length = n → Comp1 (g r) (r ++ ins2) (fun w => U (fun i => w (r.getD i 0)) w)) :
    Comp1 (b >>= g) (ins ++ ins2) (fun w => U (fun i => V i w) w) := by
  refine ⟨fun w w' hw => ?_, fun k hk => ?_⟩
  · beta_reduce
    rw [hU1 _ (fun i => V i w') _ fun i hi => hb.1 i hi w w' fun x hx => hw x (List.mem_append_left _ hx),
      hU2 _ w w' fun i hi => hw i (List.mem_append_right _ hi)]
  · have hk1 : Below k ins := fun i hi => hk i (List.mem_append_left _ hi)
    have hk2 : Below k ins2 := fun i hi => hk i (List.mem_append_right _ hi)
    obtain ⟨wf1, len1, bel1, val1⟩ := hb.2 k hk1
    have hk' : Below (k + (b.run k).1.length) ((b.run k).2 ++ ins2) := by
      intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact bel1 i hi
      · exact lt_of_lt_of_le (hk2 i hi) (Nat.le_add_right _ _)
    obtain ⟨wf2, out2, val2⟩ := (hg (b.run k).2 len1).2 _ hk'
    rw [run_bind]
    refine ⟨WF_append wf1 wf2, ?_, fun w => ?_⟩
    · rw [List.length_append]; omega
    · rw [run_append, val2]
      beta_reduce
      rw [hU1 _ (fun i => V i w) _ fun i hi => val1 w i hi]
      exact hU2 _ _ _ fun i hi => run_lt _ _ _ (hk2 i hi)

/-- **Composition**: a bit-output gadget `g r` reading the output bits `r` of `b`. -/
theorem bindL (hb : CompL b ins n V) {g : List ℕ → Bld (List ℕ)} {ins2 : List ℕ} {n2 : ℕ}
    {U : ℕ → (ℕ → ZMod 2) → (ℕ → ZMod 2) → ZMod 2}
    (hU1 : ∀ j < n2, ∀ (f f' : ℕ → ZMod 2) (w : ℕ → ZMod 2), (∀ i < n, f i = f' i) → U j f w = U j f' w)
    (hU2 : ∀ j < n2, ∀ f (w w' : ℕ → ZMod 2), (∀ i ∈ ins2, w i = w' i) → U j f w = U j f w')
    (hg : ∀ r : List ℕ, r.length = n →
      CompL (g r) (r ++ ins2) n2 (fun j w => U j (fun i => w (r.getD i 0)) w)) :
    CompL (b >>= g) (ins ++ ins2) n2 (fun j w => U j (fun i => V i w) w) := by
  refine ⟨fun j hj w w' hw => ?_, fun k hk => ?_⟩
  · beta_reduce
    rw [hU1 j hj _ (fun i => V i w') _ fun i hi => hb.1 i hi w w' fun x hx => hw x (List.mem_append_left _ hx),
      hU2 j hj _ w w' fun i hi => hw i (List.mem_append_right _ hi)]
  · have hk1 : Below k ins := fun i hi => hk i (List.mem_append_left _ hi)
    have hk2 : Below k ins2 := fun i hi => hk i (List.mem_append_right _ hi)
    obtain ⟨wf1, len1, bel1, val1⟩ := hb.2 k hk1
    have hk' : Below (k + (b.run k).1.length) ((b.run k).2 ++ ins2) := by
      intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact bel1 i hi
      · exact lt_of_lt_of_le (hk2 i hi) (Nat.le_add_right _ _)
    obtain ⟨wf2, len2, bel2, val2⟩ := (hg (b.run k).2 len1).2 _ hk'
    rw [run_bind]
    refine ⟨WF_append wf1 wf2, len2, fun i hi => ?_, fun w j hj => ?_⟩
    · rw [List.length_append]; have := bel2 i hi; omega
    · rw [run_append, val2 _ j hj]
      beta_reduce
      rw [hU1 j hj _ (fun i => V i w) _ fun i hi => val1 w i hi]
      exact hU2 j hj _ _ _ fun i hi => run_lt _ _ _ (hk2 i hi)

end CompL

/-- The product of the wires `r` as the product of their values `i ↦ w (r.getD i 0)`. -/
theorem map_getD_range (r : List ℕ) (w : ℕ → ZMod 2) :
    r.map w = (List.range r.length).map fun i => w (r.getD i 0) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]


/-! ## Sums of zero-extended operands -/

theorem compN_foldAdd (B z : ℕ) (ops : List (List ℕ)) : ∀ (acc : List ℕ), acc.length = B →
    (∀ op ∈ ops, op.length ≤ B) →
    CompN (ops.foldlM (fun acc op => addC acc (op ++ List.replicate (B - op.length) z) z) acc)
      (acc ++ ops.flatten ++ [z]) B
      (fun w => ((numW w acc : ℤ) + (ops.map fun op => (numW w op : ℤ) +
        2 ^ op.length * (((w z).val : ℤ) * (2 ^ (B - op.length) - 1)) + (w z).val).sum) % 2 ^ B) := by
  induction ops with
  | nil =>
    intro acc hacc _
    have h := compN_pure acc
    rw [hacc] at h
    refine (h.mono fun i hi => by simp [hi]).congr_val fun w => ?_
    simp only [List.map_nil, List.sum_nil, add_zero]
    have := numW_lt w acc
    rw [hacc] at this
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast this)]
  | cons op ops ih =>
    intro acc hacc hops
    have hop : op.length ≤ B := hops op List.mem_cons_self
    have hpad : acc.length = (op ++ List.replicate (B - op.length) z).length := by
      simp; omega
    have h1 := compN_addC acc (op ++ List.replicate (B - op.length) z) z hpad
    rw [hacc] at h1
    have h := h1.bindN (g := fun r => ops.foldlM
        (fun acc op => addC acc (op ++ List.replicate (B - op.length) z) z) r)
      (ins2 := ops.flatten ++ [z])
      (U := fun x w => (x + (ops.map fun op => (numW w op : ℤ) +
        2 ^ op.length * (((w z).val : ℤ) * (2 ^ (B - op.length) - 1)) + (w z).val).sum) % 2 ^ B)
      (fun x w w' hw => by
        rw [hw z (by simp)]
        congr 2
        refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
        rw [numW_congr fun i hi => hw i (by simp; exact Or.inl ⟨y, hy, hi⟩)])
      (fun r hr => (ih r hr fun op' hop' => hops op' (List.mem_cons_of_mem _ hop')).mono
        fun i hi => by simp at hi ⊢; tauto)
    rw [List.foldlM_cons]
    refine (h.mono fun i hi => ?_).congr_val fun w => ?_
    · simp at hi ⊢
      rcases hi with h | h | ⟨-, h⟩ | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rw [Int.emod_add_emod, numW_append, List.map_cons, List.sum_cons]
      push_cast
      rw [numW_replicate_val]
      ring_nf

/-- **The sum of the operands, each zero-extended to `B` wires**, modulo `2^B` (`5 B |ops| + 1` gates). -/
theorem compN_sumExtL (B : ℕ) (ops : List (List ℕ)) (hops : ∀ op ∈ ops, op.length ≤ B) :
    CompN (sumExtL B ops) ops.flatten B
      (fun w => (ops.map fun op => (numW w op : ℤ)).sum % 2 ^ B) := by
  have h := comp1_cst0.bindN
    (g := fun z => ops.foldlM (fun acc op => addC acc (op ++ List.replicate (B - op.length) z) z)
      (List.replicate B z))
    (ins2 := ops.flatten) (n := B)
    (U := fun x w => (((x.val : ℤ) * (2 ^ B - 1)) + (ops.map fun op => (numW w op : ℤ) +
        2 ^ op.length * ((x.val : ℤ) * (2 ^ (B - op.length) - 1)) + x.val).sum) % 2 ^ B)
    (fun x w w' hw => by
      congr 2
      refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
      rw [numW_congr fun i hi => hw i (List.mem_flatten.2 ⟨y, hy, hi⟩)])
    (fun z => by
      refine (compN_foldAdd B z ops (List.replicate B z) (by simp) hops).mono (fun i hi => ?_)
        |>.congr_val fun w => ?_
      · simp at hi ⊢; tauto
      · rw [numW_replicate_val])
  refine (h.mono fun i hi => by simpa using hi).congr_val fun w => ?_
  simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add]


/-! ## Comparisons with constants -/

/-- **`[xs = x mod 2^|xs|]`**: the bits of `xs` or their complements by the bits of `x`, then their
conjunction. -/
theorem comp1_eqConstL (xs : List ℕ) (x : ℕ) :
    Comp1 (eqConstL xs x) xs (fun w => if numW w xs = x % 2 ^ xs.length then 1 else 0) := by
  set n := xs.length with hn
  have hf : ∀ q < n, Comp1 (if x.testBit q then pure (xs.getD q 0) else notG (xs.getD q 0))
      [xs.getD q 0] (fun w => if x.testBit q then w (xs.getD q 0) else 1 + w (xs.getD q 0)) := by
    intro q _
    rcases Bool.eq_false_or_eq_true (x.testBit q) with h | h
    · simp only [h, ite_true]; exact comp1_pure _
    · simp only [h]; exact comp1_notG _
  have hs : ∀ q < n, ∀ i ∈ [xs.getD q 0], i ∈ xs := by
    intro q hq i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [hi, List.getD_eq_getElem _ _ hq]; exact List.getElem_mem _
  have hL := Comp1.mapM_range hf hs
  have h := hL.bind1 (g := andL) (ins2 := [])
    (U := fun f _ => ((List.range n).map f).prod)
    (fun f f' w hff => by
      rw [List.map_congr_left fun i hi => hff i (List.mem_range.1 hi)])
    (fun _ _ _ _ => rfl)
    (fun r hr => by
      rw [List.append_nil]
      refine (comp1_andL r).congr_val fun w => ?_
      rw [map_getD_range, hr])
  rw [List.append_nil] at h
  refine h.congr_val fun w => ?_
  rw [prod_map_eq_ite]
  -- all factors are `1` exactly when the bits of `xs` are those of `x mod 2^n`
  have key : (∀ q ∈ List.range n,
      (if x.testBit q then w (xs.getD q 0) else 1 + w (xs.getD q 0)) = 1) ↔
      numW w xs = x % 2 ^ n := by
    have hbit : ∀ q < n, ((if x.testBit q then w (xs.getD q 0) else 1 + w (xs.getD q 0)) = 1 ↔
        (w (xs.getD q 0)).val = (x % 2 ^ n) / 2 ^ q % 2) := by
      intro q hq
      rw [div_mod_two_eq_ite, Nat.testBit_mod_two_pow]
      simp only [hq, decide_true, Bool.true_and]
      generalize w (xs.getD q 0) = y
      rcases Bool.eq_false_or_eq_true (x.testBit q) with h | h <;> rw [h] <;> revert y <;> decide
    constructor
    · intro hall
      exact numW_of_bits_list w xs _ (Nat.mod_lt _ (by positivity)) fun q hq =>
        (hbit q hq).1 (hall q (List.mem_range.2 hq))
    · intro heq q hq
      have hq' := List.mem_range.1 hq
      rw [hbit q hq', bit_numW w xs hq', heq]
  by_cases hc : numW w xs = x % 2 ^ n
  · rw [ite_eq_left (key.2 hc), ite_eq_left hc]
  · rw [ite_eq_right (mt key.1 hc), ite_eq_right hc]


/-- The bit-`j` complement of the number on the wires `r`. -/
theorem comp1_notGetD (r : List ℕ) {j : ℕ} (hj : j < r.length) :
    Comp1 (notG (r.getD j 0)) r (fun w => 1 + (((numW w r : ℤ) / 2 ^ j % 2 : ℤ) : ZMod 2)) := by
  have hm : r.getD j 0 ∈ r := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  refine ((comp1_notG (r.getD j 0)).mono fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rw [hi]; exact hm).congr_val fun w => ?_
  have hb := bit_numW w r hj
  rw [← ZMod.natCast_zmod_val (w (r.getD j 0)), hb]
  rfl

/-- The sign bit of `x - a` on `n + 1` bits, for `0 ≤ a, x < 2^n`. -/
theorem sign_bit (a x : ℤ) (n : ℕ) (ha : 0 ≤ a) (ha' : a < 2 ^ n) (hx : 0 ≤ x) (hx' : x < 2 ^ n) :
    (x - a) % 2 ^ (n + 1) / 2 ^ n % 2 = if a ≤ x then 0 else 1 := by
  have hP : (0 : ℤ) < 2 ^ n := by positivity
  have h2 : (2 : ℤ) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  by_cases hax : a ≤ x
  · rw [ite_eq_left hax, Int.emod_eq_of_lt (a := x - a) (b := 2 ^ (n + 1)) (by linarith)
      (by rw [h2]; linarith), Int.ediv_eq_zero_of_lt (a := x - a) (b := 2 ^ n) (by linarith) (by linarith)]
    rfl
  · rw [ite_eq_right hax]
    have e1 : (x - a) % 2 ^ (n + 1) = x - a + 2 ^ n + 2 ^ n := by
      rw [← Int.add_emod_right (x - a) (2 ^ (n + 1)), Int.emod_eq_of_lt (by rw [h2]; linarith)
        (by rw [h2]; linarith), h2]
      ring
    rw [e1, show x - a + 2 ^ n + 2 ^ n = (x - a + 2 ^ n) + 2 ^ n * 1 by ring,
      Int.add_mul_ediv_left _ _ hP.ne', Int.ediv_eq_zero_of_lt (a := x - a + 2 ^ n) (b := 2 ^ n)
        (by linarith) (by linarith)]
    rfl

/-- **`[xs ≤ x]` for a constant `x < 2^|xs|`**: the complement of the sign bit of `x - xs` on
`|xs| + 1` bits. -/
theorem comp1_leConstL (xs : List ℕ) (x : ℕ) (hx : x < 2 ^ xs.length) :
    Comp1 (leConstL xs x) xs (fun w => if numW w xs ≤ x then 1 else 0) := by
  set n := xs.length with hn
  -- stage A: for fixed `cs`, `z`: the subtraction and the complemented sign bit
  have hA : ∀ (cs : List ℕ) (z : ℕ), cs.length = n + 1 →
      Comp1 (subL cs (xs ++ [z]) >>= fun r => notG (r.getD n 0)) (z :: (cs ++ xs))
        (fun w => 1 + (((((numW w cs : ℤ) - (numW w xs + 2 ^ n * (w z).val)) % 2 ^ (n + 1)) / 2 ^ n % 2 : ℤ) :
          ZMod 2)) := by
    intro cs z hcs
    have h1 := compN_subL cs (xs ++ [z]) (by simp [hcs, hn])
    rw [hcs] at h1
    have h2 := h1.bind1 (g := fun r => notG (r.getD n 0)) (ins2 := [])
      (U := fun y _ => 1 + ((y / 2 ^ n % 2 : ℤ) : ZMod 2)) (fun _ _ _ _ => rfl)
      (fun r hr => by rw [List.append_nil]; exact comp1_notGetD r (by omega))
    refine (h2.mono fun i hi => by simp at hi ⊢; tauto).congr_val fun w => ?_
    rw [numW_append, ← hn]
    simp [numW]
  -- stage B: the constant `0` for `z`
  have hB : ∀ (cs : List ℕ), cs.length = n + 1 →
      Comp1 (cst0 >>= fun z => subL cs (xs ++ [z]) >>= fun r => notG (r.getD n 0)) (cs ++ xs)
        (fun w => 1 + (((((numW w cs : ℤ) - numW w xs) % 2 ^ (n + 1)) / 2 ^ n % 2 : ℤ) : ZMod 2)) := by
    intro cs hcs
    have h := comp1_cst0.bind (g := fun z => subL cs (xs ++ [z]) >>= fun r => notG (r.getD n 0))
      (ins2 := cs ++ xs)
      (U := fun x w => 1 + (((((numW w cs : ℤ) - (numW w xs + 2 ^ n * x.val)) % 2 ^ (n + 1)) / 2 ^ n % 2 : ℤ) :
          ZMod 2))
      (fun x w w' hw => by
        rw [numW_congr (ws := cs) (fun i hi => hw i (by simp [hi])),
          numW_congr (ws := xs) (fun i hi => hw i (by simp [hi]))])
      (fun z => hA cs z hcs)
    refine (h.mono fun i hi => by simpa using hi).congr_val fun w => ?_
    simp
  -- stage C: the constant `x`
  have hC := (compN_constL (n + 1) x).bind1 (g := fun cs => cst0 >>= fun z =>
      subL cs (xs ++ [z]) >>= fun r => notG (r.getD n 0)) (ins2 := xs)
    (U := fun c w => 1 + ((((c - numW w xs) % 2 ^ (n + 1)) / 2 ^ n % 2 : ℤ) : ZMod 2))
    (fun c w w' hw => by rw [numW_congr hw])
    (fun cs hcs => hB cs hcs)
  have e : leConstL xs x = (constL (n + 1) x >>= fun cs => cst0 >>= fun z =>
      subL cs (xs ++ [z]) >>= fun r => notG (r.getD n 0)) := rfl
  rw [e]
  refine (hC.mono fun i hi => by simpa using hi).congr_val fun w => ?_
  have hxn : x % 2 ^ (n + 1) = x := Nat.mod_eq_of_lt (by rw [pow_succ]; omega)
  rw [hxn, sign_bit _ _ n (Int.natCast_nonneg _) (by exact_mod_cast numW_lt w xs) (Int.natCast_nonneg _)
    (by exact_mod_cast hx)]
  by_cases h : numW w xs ≤ x
  · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left h]; decide
  · rw [ite_eq_right (by exact_mod_cast h), ite_eq_right h]; decide

end YC
end Refined
end LinearQuerySynthesis
