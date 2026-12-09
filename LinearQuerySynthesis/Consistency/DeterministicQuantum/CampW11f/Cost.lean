import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.Defs
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements

/-!
* the run algebra of the builder `YC.Bld`: `run_bind`,
  the lawful-monad instance, `mapM_len`, `foldlM_len`, `len_bind_le`;
* the cost of a let-program entry by entry: `step` (the summand of `ylcostAux`), `key` (the cache after
  an entry), `ylcostAux_cons`, `ylcostAux_append_le` (from every cache state), `ylcost_flatten_le`, and the
  counts of `List.ofFn` blocks: a uniform bound per entry (`ylcost_ofFn_le`), entries in groups of `m`
  (`ylcostAux_groups_le`), and **shared groups** (`ylcostAux_shared_le`: consecutive blocks with the same
  arguments and gates cost once, the sharing cache of the compiler);
* the gate counts of the gadgets of `CampD11.Statements` (`len_xorL`, `len_orL`, `len_selSum`, `len_subL`,
  `len_subsL`, `len_addsL`, `len_negL`, `len_eqConstL`, `len_incL`, `len_sumExtL`, `len_leConstL`, …).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace YC

namespace CostD

open SLC

/-! ## The run algebra of the builder -/

/-- **A `mapM`**: at most `c` gates per element, one output per element. -/
theorem mapM_len {β α : Type} (f : β → Bld α) (c : ℕ) :
    ∀ (l : List β), (∀ x ∈ l, ∀ k, ((f x).run k).1.length ≤ c) → ∀ k,
      ((l.mapM f).run k).1.length ≤ l.length * c ∧ ((l.mapM f).run k).2.length = l.length
  | [], _, k => by simp
  | a :: l, h, k => by
    rw [run_mapM_cons]
    have h1 := h a List.mem_cons_self k
    have h2 := mapM_len f c l (fun x hx => h x (List.mem_cons_of_mem _ hx)) (k + ((f a).run k).1.length)
    simp only [List.length_append, List.length_cons]
    refine ⟨?_, by omega⟩
    rw [Nat.succ_mul]; omega

/-- **A `foldlM` on wire lists**: at most `c` gates per step, the accumulator stays within `B` wires. -/
theorem foldlM_len {β : Type} (f : List ℕ → β → Bld (List ℕ)) (B c : ℕ) :
    ∀ (l : List β), (∀ acc, ∀ y ∈ l, ∀ k, acc.length ≤ B →
        ((f acc y).run k).1.length ≤ c ∧ ((f acc y).run k).2.length ≤ B) →
      ∀ (acc : List ℕ) (k : ℕ), acc.length ≤ B →
        ((l.foldlM f acc).run k).1.length ≤ l.length * c ∧ ((l.foldlM f acc).run k).2.length ≤ B
  | [], _, acc, k, ha => by simp [ha]
  | y :: l, h, acc, k, ha => by
    rw [List.foldlM_cons, run_bind]
    have h1 := h acc y List.mem_cons_self k ha
    have h2 := foldlM_len f B c l (fun a z hz => h a z (List.mem_cons_of_mem _ hz)) ((f acc y).run k).2
      (k + ((f acc y).run k).1.length) h1.2
    simp only [List.length_append, List.length_cons]
    refine ⟨?_, h2.2⟩
    rw [Nat.succ_mul]; omega

theorem len_bind_le {α β : Type} {f : Bld α} {g : α → Bld β} {k c1 c2 : ℕ}
    (h1 : (f.run k).1.length ≤ c1) (h2 : ∀ k', ((g (f.run k).2).run k').1.length ≤ c2) :
    ((f >>= g).run k).1.length ≤ c1 + c2 := by
  rw [run_bind, List.length_append]; exact Nat.add_le_add h1 (h2 _)

/-! ## The cost of a let-program, entry by entry -/

/-- The cache after an entry. -/
def key : YE → Option (List (ℕ × ℕ) × List Gt)
  | .x _ => none
  | .bc args gs _ => some (args, gs)

/-- The cost of one entry after the cache `c` (the summand of `ylcostAux`). -/
def step (W : ℕ) (c : Option (List (ℕ × ℕ) × List Gt)) : YE → ℕ
  | .x e => 30 * W ^ 2 * e.mulCnt + 32 * W * e.size + 2 * e.mulCnt
  | .bc args gs _ => if c = some (args, gs) then 0 else gs.length

theorem ylcostAux_cons (W : ℕ) (c : Option (List (ℕ × ℕ) × List Gt)) (y : YE) (ys : List YE) :
    ylcostAux W c (y :: ys) = step W c y + ylcostAux W (key y) ys := by
  cases y <;> rfl

theorem step_le_none (W : ℕ) (c : Option (List (ℕ × ℕ) × List Gt)) (y : YE) :
    step W c y ≤ step W none y := by
  cases y with
  | x e => exact le_rfl
  | bc args gs os => simp only [step, reduceCtorEq, ite_false]; split_ifs <;> omega

@[simp] theorem step_none_bc (W : ℕ) (args : List (ℕ × ℕ)) (gs : List Gt) (os : List ℕ) :
    step W none (.bc args gs os) = gs.length := by
  simp [step]


theorem ylcostAux_le (W : ℕ) (c : Option (List (ℕ × ℕ) × List Gt)) (ys : List YE) :
    ylcostAux W c ys ≤ ylcost W ys := by
  cases ys with
  | nil => exact le_rfl
  | cons y ys =>
    rw [ylcost, ylcostAux_cons, ylcostAux_cons]
    have := step_le_none W c y
    omega

/-- **The cost splits** at every cache state (`ylcost_append` is the case `c = none`). -/
theorem ylcostAux_append_le (W : ℕ) : ∀ (c : Option (List (ℕ × ℕ) × List Gt)) (a b : List YE),
    ylcostAux W c (a ++ b) ≤ ylcostAux W c a + ylcost W b
  | c, [], b => by
    have := ylcostAux_le W c b
    simp only [List.nil_append]
    show ylcostAux W c b ≤ 0 + ylcost W b
    omega
  | c, y :: a, b => by
    rw [List.cons_append, ylcostAux_cons, ylcostAux_cons]
    have := ylcostAux_append_le W (key y) a b
    omega

theorem ylcost_append_le (W : ℕ) (a b : List YE) : ylcost W (a ++ b) ≤ ylcost W a + ylcost W b :=
  ylcostAux_append_le W none a b

/-- The cost of a concatenation is at most the sum of the costs. -/
theorem ylcost_flatten_le (W : ℕ) : ∀ ls : List (List YE), ylcost W ls.flatten ≤ (ls.map (ylcost W)).sum
  | [] => le_rfl
  | l :: ls => by
    rw [List.flatten_cons, List.map_cons, List.sum_cons]
    exact (ylcost_append_le W _ _).trans (Nat.add_le_add_left (ylcost_flatten_le W ls) _)

theorem ylcost_singleton (W : ℕ) (y : YE) : ylcost W [y] = step W none y := by
  rw [ylcost, ylcostAux_cons]; rfl

/-! ### Blocks given as `List.ofFn` -/

/-- **A uniform bound per entry**. -/
theorem ylcostAux_list_le (W : ℕ) (B : ℕ) : ∀ (c : Option (List (ℕ × ℕ) × List Gt)) (ys : List YE),
    (∀ y ∈ ys, step W none y ≤ B) → ylcostAux W c ys ≤ ys.length * B
  | _, [], _ => by simp [ylcostAux]
  | c, y :: ys, h => by
    rw [ylcostAux_cons, List.length_cons, Nat.succ_mul]
    have h1 := (step_le_none W c y).trans (h y List.mem_cons_self)
    have h2 := ylcostAux_list_le W B (key y) ys fun z hz => h z (List.mem_cons_of_mem _ hz)
    omega

theorem ylcost_ofFn_le (W : ℕ) {n : ℕ} (f : Fin n → YE) (B : ℕ) (h : ∀ i, step W none (f i) ≤ B) :
    ylcost W (List.ofFn f) ≤ n * B := by
  have := ylcostAux_list_le W B none (List.ofFn f) fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact h i
  rwa [List.length_ofFn] at this

/-- **Entry by entry**: entry `i` of `(range n).map F` costs `step` after the entry before it. -/
theorem ylcostAux_range_le (W : ℕ) : ∀ (n : ℕ) (c : Option (List (ℕ × ℕ) × List Gt)) (F : ℕ → YE)
    (g : ℕ → ℕ), (∀ i < n, step W (if i = 0 then c else key (F (i - 1))) (F i) ≤ g i) →
      ylcostAux W c ((List.range n).map F) ≤ ∑ i ∈ Finset.range n, g i
  | 0, c, F, g, _ => by simp [ylcostAux]
  | n + 1, c, F, g, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, ylcostAux_cons, Finset.sum_range_succ']
    have h0 := h 0 (Nat.succ_pos n)
    simp only [ite_true] at h0
    have ih := ylcostAux_range_le W n (key (F 0)) (fun i => F (i + 1)) (fun i => g (i + 1))
      (fun i hi => by
        have := h (i + 1) (by omega)
        rcases i with _ | i
        · simpa using this
        · simpa using this)
    have e : (F ∘ Nat.succ) = fun i => F (i + 1) := rfl
    rw [e]
    omega

theorem sum_range_mul_eq (g : ℕ → ℕ) (m : ℕ) : ∀ q, ∑ i ∈ Finset.range (q * m), g i =
    ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range m, g (a * m + b)
  | 0 => by simp
  | q + 1 => by rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul_eq g m q, Finset.sum_range_succ]

theorem mul_add_div_eq {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]

theorem mul_add_mod_eq {a b m : ℕ} (hb : b < m) : (a * m + b) % m = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- **Entries in groups of `m`**: entry `b` of group `a` costs at most `G a b`. -/
theorem ylcostAux_groups_le (W q m : ℕ) (c : Option (List (ℕ × ℕ) × List Gt)) (F : ℕ → YE)
    (G : ℕ → ℕ → ℕ)
    (h : ∀ a < q, ∀ b < m,
      step W (if a * m + b = 0 then c else key (F (a * m + b - 1))) (F (a * m + b)) ≤ G a b) :
    ylcostAux W c ((List.range (q * m)).map F) ≤ ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range m, G a b := by
  refine (ylcostAux_range_le W (q * m) c F (fun i => G (i / m) (i % m)) fun i hi => ?_).trans (le_of_eq ?_)
  · have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
    have e : i / m * m + i % m = i := Nat.div_add_mod' i m
    have hq : i / m < q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
    have h1 := h (i / m) hq (i % m) (Nat.mod_lt _ m0)
    rw [e] at h1
    exact h1
  · rw [sum_range_mul_eq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
    have hb' := Finset.mem_range.1 hb
    rw [mul_add_div_eq hb', mul_add_mod_eq hb']

/-- The entries of `List.ofFn f` on `ℕ` (a dummy block past the end). -/
def ext {n : ℕ} (f : Fin n → YE) (i : ℕ) : YE := if h : i < n then f ⟨i, h⟩ else .bc [] [] []

theorem ofFn_eq_map_ext {n : ℕ} (f : Fin n → YE) : List.ofFn f = (List.range n).map (ext f) := by
  apply List.ext_getElem (by simp)
  intro i h1 _
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [ext, dite_eq_left (by simpa using h1)]

theorem ext_lt {n : ℕ} (f : Fin n → YE) {i : ℕ} (h : i < n) : ext f i = f ⟨i, h⟩ := dite_eq_left h

/-- **Shared groups**: when the entries of each group of `m` consecutive words are blocks with the same
arguments and gates (only the output bit differs: `bcH`), each group costs its first block. -/
theorem ylcostAux_shared_le (W n q m : ℕ) (hn : n = q * m) (c : Option (List (ℕ × ℕ) × List Gt))
    (f : Fin n → YE) (B : ℕ)
    (hbc : ∀ i, ∃ args gs os, f i = .bc args gs os)
    (hkey : ∀ i j : Fin n, (i : ℕ) / m = (j : ℕ) / m → key (f i) = key (f j))
    (hB : ∀ i, step W none (f i) ≤ B) :
    ylcostAux W c (List.ofFn f) ≤ q * B := by
  subst hn
  rw [ofFn_eq_map_ext]
  refine (ylcostAux_groups_le W q m c (ext f) (fun _ b => if b = 0 then B else 0) fun a ha b hb => ?_).trans ?_
  · have hlt : a * m + b < q * m := by
      have : (a + 1) * m ≤ q * m := Nat.mul_le_mul_right _ ha
      rw [Nat.succ_mul] at this; omega
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp only [ite_true]
      rw [ext_lt f hlt]
      exact (step_le_none W _ _).trans (hB _)
    · have hne : a * m + b ≠ 0 := by omega
      have hlt' : a * m + b - 1 < q * m := by omega
      have hb1 : a * m + b - 1 = a * m + (b - 1) := by omega
      rw [ite_eq_right hne, ite_eq_right (by omega : b ≠ 0), ext_lt f hlt, ext_lt f hlt']
      have hk := hkey ⟨a * m + b - 1, hlt'⟩ ⟨a * m + b, hlt⟩ (by
        show (a * m + b - 1) / m = (a * m + b) / m
        rw [hb1, mul_add_div_eq (by omega : b - 1 < m), mul_add_div_eq hb])
      obtain ⟨args, gs, os, hf⟩ := hbc ⟨a * m + b, hlt⟩
      rw [hk, hf]
      simp [key, step]
  · refine (Finset.sum_le_sum (g := fun _ => B) fun a _ => ?_).trans (by simp)
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp

/-! ## Gate counts of the gadgets -/

section Gad

theorem addW_len : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ),
    (addW k as bs c).length = 5 * min as.length bs.length
  | k, a :: as, b :: bs, c => by
    simp only [addW, List.length_append, fullAdd_length, List.length_cons]
    rw [addW_len (k + 5) as bs (k + 4)]; omega
  | k, [], _, c => by simp [addW]
  | k, _ :: _, [], c => by simp [addW]

theorem addSum_len : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ),
    (addSum k as bs c).length = min as.length bs.length
  | k, a :: as, b :: bs, c => by
    simp only [addSum, List.length_cons]
    rw [addSum_len (k + 5) as bs (k + 4)]; omega
  | k, [], _, c => by simp [addSum]
  | k, _ :: _, [], c => by simp [addSum]

theorem len_orG (a b k : ℕ) : ((orG a b).run k).1.length = 3 := rfl

theorem len_xorAcc : ∀ (l : List ℕ) (acc k : ℕ), ((xorAcc acc l).run k).1.length = l.length
  | [], _, _ => rfl
  | b :: bs, acc, k => by
    simp only [xorAcc, run_bind, List.length_append, len_xorAcc bs, List.length_cons]
    have : ((xorG acc b).run k).1.length = 1 := rfl
    omega

theorem len_xorL (l : List ℕ) (k : ℕ) : ((xorL l).run k).1.length ≤ l.length + 1 := by
  cases l with
  | nil => exact le_rfl
  | cons a as => simp only [xorL, len_xorAcc, List.length_cons]; omega

theorem len_andAcc : ∀ (l : List ℕ) (acc k : ℕ), ((andAcc acc l).run k).1.length = l.length
  | [], _, _ => rfl
  | b :: bs, acc, k => by
    simp only [andAcc, run_bind, List.length_append, len_andAcc bs, List.length_cons]
    have : ((andG acc b).run k).1.length = 1 := rfl
    omega

theorem len_andL (l : List ℕ) (k : ℕ) : ((andL l).run k).1.length ≤ l.length + 1 := by
  cases l with
  | nil => exact le_rfl
  | cons a as => simp only [andL, len_andAcc, List.length_cons]; omega

theorem len_orAcc : ∀ (l : List ℕ) (acc k : ℕ), ((orAcc acc l).run k).1.length = 3 * l.length
  | [], _, _ => rfl
  | b :: bs, acc, k => by
    simp only [orAcc, run_bind, List.length_append, len_orAcc bs, List.length_cons, len_orG]
    ring

theorem len_orL (l : List ℕ) (k : ℕ) : ((orL l).run k).1.length ≤ 3 * l.length + 1 := by
  cases l with
  | nil => exact le_rfl
  | cons a as => simp only [orL, len_orAcc, List.length_cons]; omega

theorem len_norL (l : List ℕ) (k : ℕ) : ((norL l).run k).1.length ≤ 3 * l.length + 2 :=
  (len_bind_le (len_orL l k) fun _ => le_refl 1).trans (by omega)

theorem len_selSum (fs ys : List ℕ) (k : ℕ) : ((selSum fs ys).run k).1.length ≤ 2 * fs.length + 1 := by
  have h := mapM_len (fun q : ℕ × ℕ => andG q.1 q.2) 1 (fs.zip ys) (fun _ _ _ => le_refl 1) k
  refine (len_bind_le h.1 fun k' => len_xorL _ k').trans ?_
  rw [h.2, List.length_zip]
  have := Nat.min_le_left fs.length ys.length
  omega

theorem len_linL (c₀ : ℤ) (ws : List ℕ) (k : ℕ) : ((linL c₀ ws).run k).1.length ≤ ws.length + 2 := by
  refine (len_bind_le (len_xorL ws k) fun k' => (?_ : _ ≤ 1)).trans (by omega)
  split_ifs
  · exact le_refl 1
  · exact Nat.zero_le 1

theorem len_subL (xs ys : List ℕ) (k : ℕ) :
    ((subL xs ys).run k).1.length ≤ 1 + ys.length + 5 * xs.length ∧
      ((subL xs ys).run k).2.length ≤ xs.length := by
  simp only [subL, addC, notL, cst1, gate, run_bind, List.length_append, addW_len, addSum_len,
    notW_length, List.length_range', List.length_cons, List.length_nil]
  omega

theorem len_addL (xs ys : List ℕ) (k : ℕ) :
    ((addL xs ys).run k).1.length ≤ 1 + 5 * xs.length ∧ ((addL xs ys).run k).2.length ≤ xs.length := by
  simp only [addL, addC, cst0, gate, run_bind, List.length_append, addW_len, addSum_len,
    List.length_cons, List.length_nil]
  omega

theorem len_subsL (x : List ℕ) (ys : List (List ℕ)) (Y : ℕ) (hY : ∀ y ∈ ys, y.length ≤ Y) (k : ℕ) :
    ((subsL x ys).run k).1.length ≤ ys.length * (1 + Y + 5 * x.length) := by
  refine (foldlM_len subL x.length (1 + Y + 5 * x.length) ys (fun acc y hy k' ha => ?_) x k le_rfl).1
  have h := len_subL acc y k'
  have := hY y hy
  constructor <;> omega

theorem len_addsL (x : List ℕ) (ys : List (List ℕ)) (k : ℕ) :
    ((addsL x ys).run k).1.length ≤ ys.length * (1 + 5 * x.length) ∧
      ((addsL x ys).run k).2.length ≤ x.length := by
  refine foldlM_len addL x.length (1 + 5 * x.length) ys (fun acc y _ k' ha => ?_) x k le_rfl
  have h := len_addL acc y k'
  constructor <;> omega

theorem len_negL (xs : List ℕ) (k : ℕ) : ((negL xs).run k).1.length ≤ 6 * xs.length + 2 := by
  simp only [negL, zerosL, subL, addC, notL, cst0, cst1, gate, run_bind, run_pure, List.length_append,
    addW_len, notW_length, List.length_replicate, List.length_range', List.length_cons, List.length_nil]
  omega

theorem len_incL (xs : List ℕ) (f k : ℕ) : ((incL xs f).run k).1.length ≤ 5 * xs.length + 1 := by
  simp only [incL, zerosL, addC, cst0, gate, run_bind, run_pure, List.length_append, addW_len,
    List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem run_constL (B x k : ℕ) :
    (constL B x).run k = ((List.range B).map fun q => Gt.const (if x.testBit q then 1 else 0),
      List.range' k (List.range B).length) :=
  run_mapM_gate (fun q => Gt.const (if x.testBit q then 1 else 0)) (List.range B) k

theorem len_eqConstL (xs : List ℕ) (x k : ℕ) : ((eqConstL xs x).run k).1.length ≤ 2 * xs.length + 1 := by
  have h := mapM_len (fun q => if x.testBit q then pure (xs.getD q 0) else notG (xs.getD q 0)) 1
    (List.range xs.length) (fun q _ k' => by split_ifs <;> simp [notG]) k
  rw [List.length_range, Nat.mul_one] at h
  refine (len_bind_le h.1 fun k' => len_andL _ k').trans ?_
  rw [h.2]; omega

theorem len_sumExtL (B : ℕ) (ops : List (List ℕ)) (k : ℕ) :
    ((sumExtL B ops).run k).1.length ≤ 1 + ops.length * (5 * B) := by
  refine len_bind_le (le_refl 1) fun k' => ?_
  refine (foldlM_len _ B (5 * B) ops (fun acc y _ k'' ha => ?_) _ k' (by simp)).1
  simp only [addC, addW_len, addSum_len]
  constructor <;> omega

theorem len_leConstL (xs : List ℕ) (x k : ℕ) : ((leConstL xs x).run k).1.length ≤ 7 * xs.length + 10 := by
  simp only [leConstL, run_constL, subL, addC, notL, cst0, cst1, notG, gate, run_bind,
    List.length_append, addW_len, notW_length, List.length_range', List.length_range, List.length_map,
    List.length_cons, List.length_nil]
  omega

theorem len_addL_norL (xs ys : List ℕ) (k : ℕ) :
    ((do let r ← addL xs ys; norL r : Bld ℕ).run k).1.length ≤ 8 * xs.length + 3 := by
  have h := len_addL xs ys k
  refine (len_bind_le h.1 fun k' => len_norL _ k').trans ?_
  omega

theorem len_addsL_norL (x : List ℕ) (ys : List (List ℕ)) (k : ℕ) :
    ((do let r ← addsL x ys; norL r : Bld ℕ).run k).1.length ≤
      ys.length * (1 + 5 * x.length) + (3 * x.length + 2) := by
  have h := len_addsL x ys k
  refine (len_bind_le h.1 fun k' => len_norL _ k').trans ?_
  omega

theorem ylcost_cons_le (W : ℕ) (y : YE) (ys : List YE) : ylcost W (y :: ys) ≤ step W none y + ylcost W ys := by
  rw [ylcost, ylcostAux_cons]
  have := ylcostAux_le W (key y) ys
  omega

/-- The shape of the final block `finBD`: three entries, a list, an entry, a list. -/
theorem ylcost_shape_le (W : ℕ) (x y z u : YE) (A B : List YE) :
    ylcost W ([x, y, z] ++ A ++ [u] ++ B) ≤
      step W none x + step W none y + step W none z + ylcost W A + step W none u + ylcost W B := by
  have h1 := ylcost_append_le W ([x, y, z] ++ A ++ [u]) B
  have h2 := ylcost_append_le W ([x, y, z] ++ A) [u]
  have h3 := ylcost_append_le W [x, y, z] A
  have h4 := ylcost_cons_le W x [y, z]
  have h5 := ylcost_cons_le W y [z]
  have h6 := ylcost_singleton W z
  have h7 := ylcost_singleton W u
  omega

/-- Hypothesis `FMulCnt`: `4 m²` gate bound for a field product `fmulL` (discharged via `fmulL_length_le`
in `CampW11e/Cnt.lean`). -/
def FMulCnt : Prop :=
  ∀ (m : ℕ) (rd : ℕ → ℕ → ℤ) (a b : ℕ → ℕ) (k : ℕ), ((fmulL m rd a b).run k).1.length ≤ 4 * m ^ 2

/-- **`len_fsqL`**: one bit of a square `fsqL` costs at most `m + 1` gates. -/
theorem len_fsqL (m : ℕ) (rt : ℕ → ℕ → ℕ → ℤ) (a : ℕ → ℕ) (h k : ℕ) :
    ((fsqL m rt a h).run k).1.length ≤ m + 1 := by
  refine (len_xorL _ k).trans ?_
  have := List.length_filter_le (fun u => decide (rt u u h = 1)) (List.range m)
  rw [List.length_range] at this
  rw [List.length_map]
  omega

/-- **`len_faddMulL`**: `c + a b` (`faddMulL`) costs at most `4 m² + m` gates given `FMulCnt`. -/
theorem len_faddMulL (hF : FMulCnt) (m : ℕ) (rd : ℕ → ℕ → ℤ) (c a b : ℕ → ℕ) (k : ℕ) :
    ((faddMulL m rd c a b).run k).1.length ≤ 4 * m ^ 2 + m := by
  refine len_bind_le (hF m rd a b k) fun k' => ?_
  have h := (mapM_len (fun h => xorG (c h) ((((fmulL m rd a b).run k).2).getD h 0)) 1 (List.range m)
    (fun _ _ _ => le_refl 1) k').1
  rw [List.length_range, Nat.mul_one] at h
  exact h

theorem lt_grp {a b q m : ℕ} (ha : a < q) (hb : b < m) : a * m + b < q * m := by
  have : (a + 1) * m ≤ q * m := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at this
  omega

/-- **Groups of `m` entries with a bound per group** (entry `i` costs at most `G (i / m)`). -/
theorem ylcost_ofFn_groups_le (W q m : ℕ) (f : Fin (q * m) → YE) (G : ℕ → ℕ)
    (h : ∀ i : Fin (q * m), step W none (f i) ≤ G ((i : ℕ) / m)) :
    ylcost W (List.ofFn f) ≤ ∑ a ∈ Finset.range q, m * G a := by
  rw [ylcost, ofFn_eq_map_ext]
  refine (ylcostAux_groups_le W q m none (ext f) (fun a _ => G a) fun a ha b hb => ?_).trans (le_of_eq ?_)
  · rw [ext_lt f (lt_grp ha hb)]
    refine (step_le_none W _ _).trans ?_
    have := h ⟨a * m + b, lt_grp ha hb⟩
    rwa [show ((⟨a * m + b, lt_grp ha hb⟩ : Fin (q * m)) : ℕ) / m = a from mul_add_div_eq hb] at this
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]

@[simp] theorem step_bc1 (W : ℕ) (args : List (ℕ × ℕ)) (b : Bld ℕ) :
    step W none (bc1 args b) = (b.run args.length).1.length := by
  simp [bc1]

@[simp] theorem step_bcE (W : ℕ) (args : List (ℕ × ℕ)) (b : Bld (List ℕ)) :
    step W none (bcE args b) = (b.run args.length).1.length := by
  simp [bcE]

@[simp] theorem step_bcH (W : ℕ) (args : List (ℕ × ℕ)) (b : Bld (List ℕ)) (h : ℕ) :
    step W none (bcH args b h) = (b.run args.length).1.length := by
  simp [bcH]

theorem key_bcH (args : List (ℕ × ℕ)) (b : Bld (List ℕ)) (h : ℕ) :
    key (bcH args b h) = some (args, (b.run args.length).1) := rfl

theorem step_bcH_same (W : ℕ) (args : List (ℕ × ℕ)) (b : Bld (List ℕ)) (h : ℕ) :
    step W (some (args, (b.run args.length).1)) (bcH args b h) = 0 := by
  simp [bcH, step]

end Gad

end CostD

end YC

end Refined

end LinearQuerySynthesis
