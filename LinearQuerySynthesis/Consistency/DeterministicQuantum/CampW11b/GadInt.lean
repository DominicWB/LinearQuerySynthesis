import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadArg
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadRun

/-!
# G: the low-bit integer gadgets

The integer gadgets of `YC` (little-endian wire lists on the package's ripple-carry adder `addW`), as
`CompN` (the number on the outputs) or `Comp1`, with their gate counts:

* `compN_addC` (`xs + ys + c mod 2^|xs|`), `compN_notL` (`2^|xs| - 1 - xs`), `compN_subL`
  (`xs - ys mod 2^|xs|`), `compN_addL`, `compN_subsL` (`x - ∑ ys`), `compN_addsL` (`x + ∑ ys`),
  `compN_zerosL`, `compN_negL` (`-xs`), `compN_constL` (`x mod 2^B`), `compN_incL` (`xs + f`),
  `compN_sumExtL` (`∑ ops mod 2^B`, operands zero-extended);
* `comp1_eqConstL` (`[xs = x mod 2^|xs|]`), `comp1_leConstL` (`[xs ≤ x]` for `x < 2^|xs|`);
* the composition lemmas `Comp1.bindN` and `CompN.bindN` (a many-output gadget after a one-output or a
  many-output gadget) and `compN_pure`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis
namespace Refined
namespace YC

open SLC

/-! ## Composition of many-output gadgets -/

theorem compN_pure (x : List ℕ) : CompN (pure x) x x.length (fun w => (numW w x : ℤ)) := by
  refine ⟨fun w w' h => by beta_reduce; rw [numW_congr h], fun k hk => ?_⟩
  refine ⟨fun j hj => absurd hj (by simp), rfl, fun i hi => ?_, fun w => rfl⟩
  have := hk i hi; simp; omega

/-- **Composition**: a many-output gadget `g r` reading the output `r` of the one-output gadget `b`. -/
theorem Comp1.bindN {b : Bld ℕ} {ins : List ℕ} {V : (ℕ → ZMod 2) → ZMod 2} (hb : Comp1 b ins V)
    {g : ℕ → Bld (List ℕ)} {ins2 : List ℕ} {n : ℕ} {U : ZMod 2 → (ℕ → ZMod 2) → ℤ}
    (hU : ∀ x (w w' : ℕ → ZMod 2), (∀ i ∈ ins2, w i = w' i) → U x w = U x w')
    (hg : ∀ r, CompN (g r) (r :: ins2) n (fun w => U (w r) w)) :
    CompN (b >>= g) (ins ++ ins2) n (fun w => U (V w) w) := by
  refine ⟨fun w w' hw => ?_, fun k hk => ?_⟩
  · beta_reduce
    rw [hb.1 w w' fun i hi => hw i (List.mem_append_left _ hi),
      hU _ w w' fun i hi => hw i (List.mem_append_right _ hi)]
  · have hk1 : Below k ins := fun i hi => hk i (List.mem_append_left _ hi)
    have hk2 : Below k ins2 := fun i hi => hk i (List.mem_append_right _ hi)
    obtain ⟨wf1, out1, val1⟩ := hb.2 k hk1
    have hk' : Below (k + (b.run k).1.length) ((b.run k).2 :: ins2) := by
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact out1
      · exact lt_of_lt_of_le (hk2 i hi) (Nat.le_add_right _ _)
    obtain ⟨wf2, len2, bel2, val2⟩ := (hg (b.run k).2).2 _ hk'
    rw [run_bind]
    refine ⟨WF_append wf1 wf2, len2, fun i hi => ?_, fun w => ?_⟩
    · rw [List.length_append]; have := bel2 i hi; omega
    · rw [run_append, val2]
      beta_reduce
      rw [val1]
      exact hU _ _ _ fun i hi => run_lt _ _ _ (hk2 i hi)

/-- **Composition**: a many-output gadget `g r` reading the outputs `r` of the many-output gadget `b`. -/
theorem CompN.bindN {b : Bld (List ℕ)} {ins : List ℕ} {n : ℕ} {V : (ℕ → ZMod 2) → ℤ} (hb : CompN b ins n V)
    {g : List ℕ → Bld (List ℕ)} {ins2 : List ℕ} {n2 : ℕ} {U : ℤ → (ℕ → ZMod 2) → ℤ}
    (hU : ∀ x (w w' : ℕ → ZMod 2), (∀ i ∈ ins2, w i = w' i) → U x w = U x w')
    (hg : ∀ r : List ℕ, r.length = n → CompN (g r) (r ++ ins2) n2 (fun w => U (numW w r : ℤ) w)) :
    CompN (b >>= g) (ins ++ ins2) n2 (fun w => U (V w) w) := by
  refine ⟨fun w w' hw => ?_, fun k hk => ?_⟩
  · beta_reduce
    rw [hb.1 w w' fun i hi => hw i (List.mem_append_left _ hi),
      hU _ w w' fun i hi => hw i (List.mem_append_right _ hi)]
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
    refine ⟨WF_append wf1 wf2, len2, fun i hi => ?_, fun w => ?_⟩
    · rw [List.length_append]; have := bel2 i hi; omega
    · rw [run_append, val2]
      beta_reduce
      rw [val1]
      exact hU _ _ _ fun i hi => run_lt _ _ _ (hk2 i hi)

/-! ## Addition and complement -/

theorem addSum_below : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ),
    Below (k + (addW k as bs c).length) (addSum k as bs c)
  | k, a :: as, b :: bs, c => by
    intro i hi
    simp only [addSum, List.mem_cons] at hi
    simp only [addW, List.length_append, fullAdd_length]
    rcases hi with rfl | hi
    · omega
    · have := addSum_below (k + 5) as bs (k + 4) i hi; omega
  | k, [], _, c => by intro i hi; simp [addSum] at hi
  | k, _ :: _, [], c => by intro i hi; simp [addSum] at hi

/-- **Ripple-carry addition** `xs + ys + c mod 2^|xs|` (`5 |xs|` gates). -/
theorem compN_addC (xs ys : List ℕ) (c : ℕ) (hl : xs.length = ys.length) :
    CompN (addC xs ys c) (xs ++ ys ++ [c]) xs.length
      (fun w => ((numW w xs : ℤ) + numW w ys + (w c).val) % 2 ^ xs.length) := by
  refine ⟨fun w w' h => ?_, fun k hk => ?_⟩
  · beta_reduce
    rw [numW_congr (ws := xs) (fun i hi => h i (by simp [hi])),
      numW_congr (ws := ys) (fun i hi => h i (by simp [hi])), h c (by simp)]
  · have hxs : Below k xs := fun i hi => hk i (by simp [hi])
    have hys : Below k ys := fun i hi => hk i (by simp [hi])
    have hc : c < k := hk c (by simp)
    show WF k (addW k xs ys c) ∧ (addSum k xs ys c).length = xs.length ∧
      Below (k + (addW k xs ys c).length) (addSum k xs ys c) ∧
      ∀ w, (numW (run w k (addW k xs ys c)) (addSum k xs ys c) : ℤ) =
        ((numW w xs : ℤ) + numW w ys + (w c).val) % 2 ^ xs.length
    refine ⟨addW_WF k xs ys c hxs hys hc, addSum_length k xs ys c hl, addSum_below k xs ys c,
      fun w => ?_⟩
    have hs := addW_spec w k xs ys c hl hxs hys hc
    have hlt := numW_lt (run w k (addW k xs ys c)) (addSum k xs ys c)
    rw [addSum_length k xs ys c hl] at hlt
    have e : numW (run w k (addW k xs ys c)) (addSum k xs ys c) =
        (numW w xs + numW w ys + (w c).val) % 2 ^ xs.length := by
      rw [← hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [e]; push_cast; rfl


/-- **The complement** `2^|xs| - 1 - xs` (`|xs|` gates). -/
theorem compN_notL (xs : List ℕ) :
    CompN (notL xs) xs xs.length (fun w => 2 ^ xs.length - 1 - (numW w xs : ℤ)) := by
  refine ⟨fun w w' h => by beta_reduce; rw [numW_congr h], fun k hk => ?_⟩
  show WF k (notW k xs) ∧ (List.range' k xs.length).length = xs.length ∧
    Below (k + (notW k xs).length) (List.range' k xs.length) ∧
    ∀ w, (numW (run w k (notW k xs)) (List.range' k xs.length) : ℤ) = 2 ^ xs.length - 1 - (numW w xs : ℤ)
  refine ⟨notW_WF k xs hk, by simp, by rw [notW_length]; exact below_range' k _, fun w => ?_⟩
  have hs := notW_spec w k xs hk
  have hs' : ((numW (run w k (notW k xs)) (List.range' k xs.length) : ℕ) : ℤ) + (numW w xs : ℤ) + 1 =
      2 ^ xs.length := by exact_mod_cast hs
  linarith


/-- **Subtraction** `xs - ys mod 2^|xs|` (`6 |xs| + 1` gates). -/
theorem compN_subL (xs ys : List ℕ) (hl : xs.length = ys.length) :
    CompN (subL xs ys) (xs ++ ys) xs.length
      (fun w => ((numW w xs : ℤ) - numW w ys) % 2 ^ xs.length) := by
  have hin : ∀ o : ℕ, CompN (notL ys >>= fun ny => addC xs ny o) (ys ++ (xs ++ [o])) xs.length
      (fun w => ((numW w xs : ℤ) + (2 ^ ys.length - 1 - (numW w ys : ℤ)) + (w o).val) % 2 ^ xs.length) := by
    intro o
    refine (compN_notL ys).bindN (g := fun ny => addC xs ny o) (ins2 := xs ++ [o])
      (U := fun y w => ((numW w xs : ℤ) + y + (w o).val) % 2 ^ xs.length)
      (fun y w w' hw => by
        rw [numW_congr (ws := xs) (fun i hi => hw i (by simp [hi])), hw o (by simp)]) fun ny hny => ?_
    exact (compN_addC xs ny o (by omega)).mono fun i hi => by simp at hi ⊢; tauto
  have h := comp1_cst1.bindN (g := fun o => notL ys >>= fun ny => addC xs ny o) (ins2 := ys ++ xs)
    (U := fun x w => ((numW w xs : ℤ) + (2 ^ ys.length - 1 - (numW w ys : ℤ)) + x.val) % 2 ^ xs.length)
    (fun x w w' hw => by
      rw [numW_congr (ws := xs) (fun i hi => hw i (by simp [hi])),
        numW_congr (ws := ys) (fun i hi => hw i (by simp [hi]))])
    (fun o => (hin o).mono fun i hi => by simp at hi ⊢; tauto)
  refine (h.mono fun i hi => by simp at hi ⊢; tauto).congr_val fun w => ?_
  rw [← hl, show ((1 : ZMod 2).val : ℤ) = 1 from rfl,
    show (numW w xs : ℤ) + (2 ^ xs.length - 1 - (numW w ys : ℤ)) + 1 =
      ((numW w xs : ℤ) - numW w ys) + 2 ^ xs.length by ring, Int.add_emod_right]


/-- **Addition** `xs + ys mod 2^|xs|` (`5 |xs| + 1` gates). -/
theorem compN_addL (xs ys : List ℕ) (hl : xs.length = ys.length) :
    CompN (addL xs ys) (xs ++ ys) xs.length
      (fun w => ((numW w xs : ℤ) + numW w ys) % 2 ^ xs.length) := by
  have h := comp1_cst0.bindN (g := fun z => addC xs ys z) (ins2 := xs ++ ys)
    (U := fun x w => ((numW w xs : ℤ) + numW w ys + x.val) % 2 ^ xs.length)
    (fun x w w' hw => by
      rw [numW_congr (ws := xs) (fun i hi => hw i (by simp [hi])),
        numW_congr (ws := ys) (fun i hi => hw i (by simp [hi]))])
    (fun z => (compN_addC xs ys z hl).mono fun i hi => by simp at hi ⊢; tauto)
  refine (h.mono fun i hi => by simpa using hi).congr_val fun w => ?_
  rw [show ((0 : ZMod 2).val : ℤ) = 0 from rfl, add_zero]


/-- **`x - ∑ ys mod 2^|x|`** (`|ys| (6 |x| + 1)` gates). -/
theorem compN_subsL (ys : List (List ℕ)) : ∀ (x : List ℕ), (∀ y ∈ ys, y.length = x.length) →
    CompN (subsL x ys) (x ++ ys.flatten) x.length
      (fun w => ((numW w x : ℤ) - (ys.map fun y => (numW w y : ℤ)).sum) % 2 ^ x.length) := by
  induction ys with
  | nil =>
    intro x _
    have h := compN_pure x
    refine (h.mono fun i hi => by simpa using hi).congr_val fun w => ?_
    simp only [List.map_nil, List.sum_nil, sub_zero]
    have := numW_lt w x
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast this)]
  | cons y ys ih =>
    intro x hl
    have hy : y.length = x.length := hl y List.mem_cons_self
    have h := (compN_subL x y hy.symm).bindN (g := fun r => subsL r ys) (ins2 := ys.flatten)
      (U := fun z w => (z - (ys.map fun y => (numW w y : ℤ)).sum) % 2 ^ x.length)
      (fun z w w' hw => by
        congr 2
        refine congrArg List.sum (List.map_congr_left fun y' hy' => ?_)
        rw [numW_congr fun i hi => hw i (List.mem_flatten.2 ⟨y', hy', hi⟩)])
      (fun r hr => by
        have := ih r fun y' hy' => by rw [hl y' (List.mem_cons_of_mem _ hy'), hr]
        rw [hr] at this
        exact this)
    have e : subsL x (y :: ys) = (subL x y >>= fun r => subsL r ys) := by
      unfold subsL; rw [List.foldlM_cons]
    rw [e]
    refine (h.mono fun i hi => by simp at hi ⊢; tauto).congr_val fun w => ?_
    have hsub : ∀ a b M : ℤ, (a % M - b) % M = (a - b) % M := by
      intro a b M; rw [sub_eq_add_neg, Int.emod_add_emod, ← sub_eq_add_neg]
    rw [List.map_cons, List.sum_cons, hsub]
    congr 1; ring


/-- **`x + ∑ ys mod 2^|x|`** (`|ys| (5 |x| + 1)` gates). -/
theorem compN_addsL (ys : List (List ℕ)) : ∀ (x : List ℕ), (∀ y ∈ ys, y.length = x.length) →
    CompN (addsL x ys) (x ++ ys.flatten) x.length
      (fun w => ((numW w x : ℤ) + (ys.map fun y => (numW w y : ℤ)).sum) % 2 ^ x.length) := by
  induction ys with
  | nil =>
    intro x _
    have h := compN_pure x
    refine (h.mono fun i hi => by simpa using hi).congr_val fun w => ?_
    simp only [List.map_nil, List.sum_nil, add_zero]
    have := numW_lt w x
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast this)]
  | cons y ys ih =>
    intro x hl
    have hy : y.length = x.length := hl y List.mem_cons_self
    have h := (compN_addL x y hy.symm).bindN (g := fun r => addsL r ys) (ins2 := ys.flatten)
      (U := fun z w => (z + (ys.map fun y => (numW w y : ℤ)).sum) % 2 ^ x.length)
      (fun z w w' hw => by
        congr 2
        refine congrArg List.sum (List.map_congr_left fun y' hy' => ?_)
        rw [numW_congr fun i hi => hw i (List.mem_flatten.2 ⟨y', hy', hi⟩)])
      (fun r hr => by
        have := ih r fun y' hy' => by rw [hl y' (List.mem_cons_of_mem _ hy'), hr]
        rw [hr] at this
        exact this)
    have e : addsL x (y :: ys) = (addL x y >>= fun r => addsL r ys) := by
      unfold addsL; rw [List.foldlM_cons]
    rw [e]
    refine (h.mono fun i hi => by simp at hi ⊢; tauto).congr_val fun w => ?_
    rw [List.map_cons, List.sum_cons, Int.emod_add_emod]
    congr 1; ring


/-! ## Constants -/

theorem numW_replicate_val (w : ℕ → ZMod 2) (z B : ℕ) :
    (numW w (List.replicate B z) : ℤ) = (w z).val * (2 ^ B - 1) := by
  induction B with
  | zero => simp [numW]
  | succ B ih =>
    rw [List.replicate_succ, numW]; push_cast; rw [ih]; ring

/-- **`B` zero wires** (one constant). -/
theorem compN_zerosL (B : ℕ) : CompN (zerosL B) [] B (fun _ => 0) := by
  have h := comp1_cst0.bindN (g := fun z => pure (List.replicate B z)) (ins2 := []) (n := B)
    (U := fun x _ => (x.val : ℤ) * (2 ^ B - 1)) (fun _ _ _ _ => rfl)
    (fun z => by
      have hp := compN_pure (List.replicate B z)
      rw [List.length_replicate] at hp
      exact (hp.mono (ins' := [z]) fun i hi => by
        rw [List.eq_of_mem_replicate hi]; exact List.mem_cons_self).congr_val fun w => by
          rw [numW_replicate_val])
  exact h.congr_val fun w => by rw [show ((0 : ZMod 2).val : ℤ) = 0 from rfl, zero_mul]


/-- **Negation** `-xs mod 2^|xs|` (`6 |xs| + 2` gates). -/
theorem compN_negL (xs : List ℕ) :
    CompN (negL xs) xs xs.length (fun w => (-(numW w xs : ℤ)) % 2 ^ xs.length) := by
  have h := (compN_zerosL xs.length).bindN (g := fun zs => subL zs xs) (ins2 := xs)
    (U := fun z w => (z - numW w xs) % 2 ^ xs.length)
    (fun z w w' hw => by rw [numW_congr hw])
    (fun zs hzs => by
      have := compN_subL zs xs (by rw [hzs])
      rw [hzs] at this; exact this)
  refine (h.mono fun i hi => by simpa using hi).congr_val fun w => ?_
  rw [zero_sub]


theorem div_mod_two_eq_ite (y q : ℕ) : y / 2 ^ q % 2 = if y.testBit q then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : y / 2 ^ q % 2 = 1
  · simp [h]
  · have := Nat.mod_lt (y / 2 ^ q) (by norm_num : 2 > 0)
    simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

/-- **Wires holding the bits of `n < 2^|ws|` carry `n`** (any wire list). -/
theorem numW_of_bits_list (w : ℕ → ZMod 2) (ws : List ℕ) : ∀ (n : ℕ), n < 2 ^ ws.length →
    (∀ q < ws.length, (w (ws.getD q 0)).val = n / 2 ^ q % 2) → numW w ws = n := by
  induction ws with
  | nil => intro n hn _; simp at hn; simp [numW, hn]
  | cons a as ih =>
    intro n hn hb
    rw [numW]
    have h0 := hb 0 (by simp)
    simp only [List.getD_cons_zero, pow_zero, Nat.div_one] at h0
    have hn2 : n / 2 < 2 ^ as.length := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [List.length_cons, pow_succ] at hn; exact hn
    rw [ih (n / 2) hn2 fun q hq => by
      have := hb (q + 1) (by simp; omega)
      rw [List.getD_cons_succ] at this
      rw [this, pow_succ', Nat.div_div_eq_div_mul], h0]
    omega

/-- **The bits of the constant `x` on `B` wires** (`B` gates). -/
theorem compN_constL (B x : ℕ) : CompN (constL B x) [] B (fun _ => ((x % 2 ^ B : ℕ) : ℤ)) := by
  refine ⟨fun _ _ _ => rfl, fun k _ => ?_⟩
  have e := run_mapM_gate (fun q => Gt.const (if x.testBit q then 1 else 0)) (List.range B) k
  have e' : (constL B x).run k = ((List.range B).map fun q => Gt.const (if x.testBit q then 1 else 0),
      List.range' k B) := by
    rw [List.length_range] at e; exact e
  rw [e']
  have hwf : WF k ((List.range B).map fun q => Gt.const (if x.testBit q then 1 else 0)) :=
    fun j hj => by rw [List.getElem_map]; trivial
  refine ⟨hwf, by simp, by simpa using below_range' k B, fun w => ?_⟩
  congr 1
  refine numW_of_bits _ B k _ (Nat.mod_lt _ (by positivity)) fun q hq => ?_
  rw [run_spec w k _ hwf q (by simpa using hq)]
  simp only [List.getElem_map, List.getElem_range, Gt.val]
  rw [div_mod_two_eq_ite, Nat.testBit_mod_two_pow]
  simp only [hq, decide_true, Bool.true_and]
  split_ifs <;> rfl


/-- **`xs + f mod 2^|xs|`** for a bit `f` (`5 |xs| + 1` gates). -/
theorem compN_incL (xs : List ℕ) (f : ℕ) :
    CompN (incL xs f) (xs ++ [f]) xs.length (fun w => ((numW w xs : ℤ) + (w f).val) % 2 ^ xs.length) := by
  have h := (compN_zerosL xs.length).bindN (g := fun zs => addC xs zs f) (ins2 := xs ++ [f])
    (U := fun z w => ((numW w xs : ℤ) + z + (w f).val) % 2 ^ xs.length)
    (fun z w w' hw => by rw [numW_congr (ws := xs) (fun i hi => hw i (by simp [hi])), hw f (by simp)])
    (fun zs hzs => (compN_addC xs zs f hzs.symm).mono fun i hi => by simp at hi ⊢; tauto)
  refine (h.mono fun i hi => by simpa using hi).congr_val fun w => ?_
  rw [add_zero]


end YC
end Refined
end LinearQuerySynthesis
