/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.Section6

/-!
# Interval sketches and prefix-tree storage

A straight-line program computes every stored sketch entry as a signed sum of rows. At each depth the intervals partition the rows, and the total number of nodes in the prefix tree is at most a constant times the state dimension.
-/

open Finset

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Machine (LinProg LinOp)

open LinearQuerySynthesis.Gates

namespace SketchProg

open LinearQuerySynthesis.Machine.LinProg

variable {ι ο : Type*}

/-! ### Straight-line programs of signed sums -/

/-- The signed value `±v`: `-v` when the sign bit is true (the convention of `sketchMat`). -/
def sgnV (σ : Bool) (v : ℂ) : ℂ := if σ then -v else v

/-- The signed sum `∑ ±x_i` of a list of signed inputs. -/
def termSum (x : ι → ℂ) (l : List (Bool × ι)) : ℂ := (l.map fun q => sgnV q.1 (x q.2)).sum

/-- The results after running `ops` from the results `res` already computed (`LinProg.results`
is the case `res = []`). -/
def runFrom (x : ι → ℂ) (res : List ℂ) (ops : List (LinOp ι)) : List ℂ :=
  ops.foldl (fun res op => res ++ [LinOp.run x res op]) res

/-- `LinProg.results` runs the instructions from no results. -/
theorem results_eq_runFrom (p : LinProg ι ο) (x : ι → ℂ) : p.results x = runFrom x [] p.ops :=
  rfl

/-- Running one instruction appends its result. -/
theorem runFrom_cons (x : ι → ℂ) (res : List ℂ) (op : LinOp ι) (l : List (LinOp ι)) :
    runFrom x res (op :: l) = runFrom x (res ++ [LinOp.run x res op]) l :=
  rfl

/-- Running a concatenation runs the blocks in order. -/
theorem runFrom_append (x : ι → ℂ) (res : List ℂ) (l₁ l₂ : List (LinOp ι)) :
    runFrom x res (l₁ ++ l₂) = runFrom x (runFrom x res l₁) l₂ :=
  List.foldl_append

/-- Running more instructions only appends results (`LinProg.foldl_snoc_prefix`). -/
theorem exists_runFrom_eq_append (x : ι → ℂ) (res : List ℂ) (l : List (LinOp ι)) :
    ∃ tail, runFrom x res l = res ++ tail := by
  obtain ⟨tail, h⟩ := LinProg.foldl_snoc_prefix (LinOp.run x) l res
  exact ⟨tail, h⟩

/-- Each instruction adds one result (`LinProg.foldl_snoc_length`). -/
theorem length_runFrom (x : ι → ℂ) (res : List ℂ) (l : List (LinOp ι)) :
    (runFrom x res l).length = res.length + l.length :=
  LinProg.foldl_snoc_length (LinOp.run x) l res

/-- An operand that refers to an input or to a result already computed keeps its value when more
instructions run. -/
theorem read_runFrom {x : ι → ℂ} {res : List ℂ} {u : ι ⊕ ℕ} (l : List (LinOp ι))
    (hu : OperandLt res.length u) : read x (runFrom x res l) u = read x res u := by
  obtain ⟨tail, h⟩ := exists_runFrom_eq_append x res l
  rw [h]
  cases u with
  | inl i => rfl
  | inr r =>
    simp only [OperandLt] at hu
    simp [LinProg.read, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

/-- A valid operand stays valid when more results are available. -/
theorem operandLt_mono {n n' : ℕ} {u : ι ⊕ ℕ} (h : OperandLt n u) (hn : n ≤ n') :
    OperandLt n' u := by
  cases u with
  | inl i => trivial
  | inr r => simp only [OperandLt] at h ⊢; omega

/-- The well-formedness of a block of instructions placed after `n` results. -/
def WFFrom (n : ℕ) (l : List (LinOp ι)) : Prop :=
  ∀ (j : ℕ) (hj : j < l.length), ∀ u ∈ LinOp.operands l[j], OperandLt (n + j) u

/-- The empty block is well formed. -/
theorem wfFrom_nil (n : ℕ) : WFFrom n ([] : List (LinOp ι)) := fun j hj => by simp at hj

/-- Well-formedness of a block from its first instruction and the rest. -/
theorem wfFrom_cons {n : ℕ} {op : LinOp ι} {l : List (LinOp ι)}
    (h₀ : ∀ u ∈ LinOp.operands op, OperandLt n u) (h : WFFrom (n + 1) l) :
    WFFrom n (op :: l) := by
  intro j hj u hu
  cases j with
  | zero => simpa using h₀ u (by simpa using hu)
  | succ j =>
    have := h j (by simpa using hj) u (by simpa using hu)
    rwa [show n + 1 + j = n + (j + 1) by omega] at this

/-- Well-formedness of a concatenation of blocks. -/
theorem wfFrom_append {n : ℕ} {l₁ l₂ : List (LinOp ι)} (h₁ : WFFrom n l₁)
    (h₂ : WFFrom (n + l₁.length) l₂) : WFFrom n (l₁ ++ l₂) := by
  intro j hj u hu
  by_cases hj₁ : j < l₁.length
  · rw [List.getElem_append_left hj₁] at hu
    exact h₁ j hj₁ u hu
  · rw [List.getElem_append_right (by omega)] at hu
    have := h₂ (j - l₁.length) (by simp at hj; omega) u hu
    rwa [show n + l₁.length + (j - l₁.length) = n + j by omega] at this

/-- Accumulate signed inputs onto the result with index `n`: one addition or subtraction per
term, the instruction for a term reading the previous partial sum. -/
def accOps : ℕ → List (Bool × ι) → List (LinOp ι)
  | _, [] => []
  | n, (σ, i) :: l =>
    (if σ then LinOp.sub (.inr n) (.inl i) else LinOp.add (.inr n) (.inl i)) :: accOps (n + 1) l

/-- The chain computing `∑ ±x_i` after `n` results: `x₀ - x₀ = 0` at index `n`, then one
addition or subtraction per term. Its value is the result `n + l.length`. -/
def chainOps (i₀ : ι) (n : ℕ) (l : List (Bool × ι)) : List (LinOp ι) :=
  LinOp.sub (.inl i₀) (.inl i₀) :: accOps n l

/-- The accumulation has one instruction per term. -/
theorem length_accOps (n : ℕ) (l : List (Bool × ι)) : (accOps n l).length = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons q l ih => obtain ⟨σ, i⟩ := q; simp [accOps, ih]

/-- The chain has one instruction per term, plus the initial `x₀ - x₀`. -/
theorem length_chainOps (i₀ : ι) (n : ℕ) (l : List (Bool × ι)) :
    (chainOps i₀ n l).length = l.length + 1 := by
  simp [chainOps, length_accOps]

/-- Every instruction of the accumulation is an addition or a subtraction. -/
theorem count_accOps (n : ℕ) (l : List (Bool × ι)) :
    ((accOps n l).filter LinOp.isAddSub).length = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨σ, i⟩ := q
    cases σ <;> simp [accOps, LinOp.isAddSub, List.filter_cons, ih]

/-- The chain of `n` terms costs `n + 1` additions and subtractions. -/
theorem count_chainOps (i₀ : ι) (n : ℕ) (l : List (Bool × ι)) :
    ((chainOps i₀ n l).filter LinOp.isAddSub).length = l.length + 1 := by
  simp [chainOps, LinOp.isAddSub, List.filter_cons, count_accOps]

/-- The accumulation reads only inputs and earlier results. -/
theorem wfFrom_accOps (n : ℕ) (l : List (Bool × ι)) : WFFrom (n + 1) (accOps n l) := by
  induction l generalizing n with
  | nil => exact wfFrom_nil _
  | cons q l ih =>
    obtain ⟨σ, i⟩ := q
    refine wfFrom_cons (fun u hu => ?_) (ih (n + 1))
    cases σ <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, LinOp.operands,
        List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [OperandLt]
      · trivial

/-- The chain reads only inputs and earlier results. -/
theorem wfFrom_chainOps (i₀ : ι) (n : ℕ) (l : List (Bool × ι)) :
    WFFrom n (chainOps i₀ n l) := by
  refine wfFrom_cons (fun u hu => ?_) (wfFrom_accOps n l)
  simp only [LinOp.operands, List.mem_cons, List.not_mem_nil, or_false,
    or_self] at hu
  subst hu
  trivial

/-- The accumulation adds the signed sum of its terms to the starting value. -/
theorem read_accOps (x : ι → ℂ) (l : List (Bool × ι)) :
    ∀ (n : ℕ) (res : List ℂ) (v : ℂ), res.length = n + 1 → read x res (.inr n) = v →
      read x (runFrom x res (accOps n l)) (.inr (n + l.length)) = v + termSum x l := by
  induction l with
  | nil => intro n res v _ hv; simpa [accOps, runFrom, termSum] using hv
  | cons q l ih =>
    obtain ⟨σ, i⟩ := q
    intro n res v hres hv
    have hrun : LinOp.run x res
        (if σ then LinOp.sub (.inr n) (.inl i) else LinOp.add (.inr n) (.inl i)) =
        v + sgnV σ (x i) := by
      subst hv
      cases σ <;> simp [LinOp.run, sgnV, LinProg.read, sub_eq_add_neg]
    have key := ih (n + 1) (res ++ [LinOp.run x res
        (if σ then LinOp.sub (.inr n) (.inl i) else LinOp.add (.inr n) (.inl i))])
      (v + sgnV σ (x i)) (by simp [hres]) (by
        rw [hrun]
        simp [LinProg.read, List.getD_eq_getElem?_getD, hres])
    simp only [accOps, runFrom_cons, List.length_cons]
    rw [show n + (l.length + 1) = n + 1 + l.length by omega, key]
    simp [termSum, add_assoc]

/-- The chain placed after `n` results computes the signed sum. -/
theorem read_chainOps (x : ι → ℂ) (i₀ : ι) (l : List (Bool × ι)) (res : List ℂ) :
    read x (runFrom x res (chainOps i₀ res.length l)) (.inr (res.length + l.length)) =
      termSum x l := by
  have := read_accOps x l res.length (res ++ [LinOp.run x res
      (LinOp.sub (.inl i₀) (.inl i₀))]) 0 (by simp) (by
        simp [LinProg.read, LinOp.run, List.getD_eq_getElem?_getD])
  simpa [chainOps, runFrom_cons] using this

/-- The instructions computing the outputs of the list `os` one chain after another (the head is
computed last). -/
def progOps (i₀ : ι) (terms : ο → List (Bool × ι)) : List ο → List (LinOp ι)
  | [] => []
  | o :: os => progOps i₀ terms os ++ chainOps i₀ (progOps i₀ terms os).length (terms o)

/-- The operand returned for each output: the last result of its chain. -/
def progOut [DecidableEq ο] (i₀ : ι) (terms : ο → List (Bool × ι)) : List ο → ο → ι ⊕ ℕ
  | [] => fun _ => .inl i₀
  | o :: os => fun o' =>
    if o' = o then .inr ((progOps i₀ terms os).length + (terms o).length)
    else progOut i₀ terms os o'

/-- The program grows by one chain per output. -/
theorem length_progOps_cons (i₀ : ι) (terms : ο → List (Bool × ι)) (o : ο) (os : List ο) :
    (progOps i₀ terms (o :: os)).length =
      (progOps i₀ terms os).length + ((terms o).length + 1) := by
  simp [progOps, length_chainOps]

/-- The program reads only inputs and earlier results. -/
theorem wfFrom_progOps (i₀ : ι) (terms : ο → List (Bool × ι)) (os : List ο) :
    WFFrom 0 (progOps i₀ terms os) := by
  induction os with
  | nil => exact wfFrom_nil _
  | cons o os ih =>
    refine wfFrom_append ih ?_
    rw [zero_add]
    exact wfFrom_chainOps _ _ _

/-- Every output refers to an input or a computed result. -/
theorem operandLt_progOut [DecidableEq ο] (i₀ : ι) (terms : ο → List (Bool × ι))
    (os : List ο) (o' : ο) : OperandLt (progOps i₀ terms os).length (progOut i₀ terms os o') := by
  induction os with
  | nil => trivial
  | cons o os ih =>
    rw [length_progOps_cons]
    simp only [progOut]
    split_ifs
    · simp only [OperandLt]; omega
    · exact operandLt_mono ih (by omega)

/-- Every output listed is the signed sum of its terms. -/
theorem read_progOut [DecidableEq ο] (x : ι → ℂ) (i₀ : ι) (terms : ο → List (Bool × ι))
    (os : List ο) :
    ∀ o' ∈ os, read x (runFrom x [] (progOps i₀ terms os)) (progOut i₀ terms os o') =
      termSum x (terms o') := by
  induction os with
  | nil => intro o' h; simp at h
  | cons o os ih =>
    intro o' ho'
    have hlen : (runFrom x [] (progOps i₀ terms os)).length = (progOps i₀ terms os).length := by
      simp [length_runFrom]
    simp only [progOps, progOut, runFrom_append]
    split_ifs with h
    · subst h
      have := read_chainOps x i₀ (terms o') (runFrom x [] (progOps i₀ terms os))
      rwa [hlen] at this
    · have hmem : o' ∈ os := by simpa [h] using ho'
      rw [read_runFrom _ (by rw [hlen]; exact operandLt_progOut i₀ terms os o')]
      exact ih o' hmem

/-- The cost of the program is the sum of the costs of its chains. -/
theorem count_progOps (i₀ : ι) (terms : ο → List (Bool × ι)) (os : List ο) :
    ((progOps i₀ terms os).filter LinOp.isAddSub).length =
      (os.map fun o => (terms o).length + 1).sum := by
  induction os with
  | nil => rfl
  | cons o os ih => simp [progOps, List.filter_append, ih, count_chainOps, add_comm]

/-- **Signed sums as a straight-line program.** For every finite family of signed sums of inputs
and an input `i₀`, a well-formed program computes all of them with `∑ₒ (nₒ + 1)` additions and
subtractions, `nₒ` the number of terms of output `o`. -/
theorem exists_linProg_termSum [Fintype ο] (i₀ : ι) (terms : ο → List (Bool × ι)) :
    ∃ p : LinProg ι ο, p.WF ∧ p.addCount = ∑ o, ((terms o).length + 1) ∧
      ∀ x o, p.eval x o = termSum x (terms o) := by
  classical
  refine ⟨⟨progOps i₀ terms univ.toList, progOut i₀ terms univ.toList⟩, ⟨fun n hn u hu => ?_,
    fun o => operandLt_progOut i₀ terms _ o⟩, ?_, fun x o => ?_⟩
  · have := wfFrom_progOps i₀ terms univ.toList n hn u hu
    rwa [zero_add] at this
  · simp only [addCount]
    rw [count_progOps, Finset.sum_map_toList]
  · exact read_progOut x i₀ terms univ.toList o (by simp)

/-! ### Counting on the prefix tree -/

/-- A node of the prefix tree is the node of its depth above any of its leaves
(`Sec6.prefixInterval_congr`). -/
theorem prefixInterval_eq_of_mem {ℓ j : ℕ} {x y : Fin ℓ → Bool} (h : y ∈ prefixInterval j x) :
    prefixInterval j y = prefixInterval j x :=
  prefixInterval_congr (mem_prefixInterval.mp h)

/-- the node of depth `j ≤ m` above `x` depends only on the first `j` bits of `x`, so
depth `j` has at most `2^j` nodes. -/
theorem card_image_prefixInterval_le {m j : ℕ} (hj : j ≤ m) :
    (univ.image (prefixInterval (ℓ := m) j)).card ≤ 2 ^ j := by
  classical
  let ext : (Fin j → Bool) → (Fin m → Bool) := fun y i => if h : (i : ℕ) < j then y ⟨i, h⟩
    else false
  calc (univ.image (prefixInterval (ℓ := m) j)).card
      ≤ ((univ : Finset (Fin j → Bool)).image fun y => prefixInterval j (ext y)).card := by
        apply card_le_card
        intro I hI
        simp only [mem_image, mem_univ, true_and] at hI ⊢
        obtain ⟨x, rfl⟩ := hI
        refine ⟨fun i => x ⟨i, lt_of_lt_of_le i.2 hj⟩, prefixInterval_congr fun i hi => ?_⟩
        simp [ext, hi]
    _ ≤ (univ : Finset (Fin j → Bool)).card := card_image_le
    _ = 2 ^ j := by simp

/-- `∑_{j<n} 2^j + 1 = 2^n`. -/
theorem sum_range_two_pow_add_one (n : ℕ) : ∑ j ∈ range n, 2 ^ j + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

/-- `2^⌈log₂ k⌉ ≤ 2k` for `k ≥ 1`. -/
theorem two_pow_clog_le_two_mul {k : ℕ} (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 k) with h | h
  · rw [h]; omega
  · have hn : ¬ Nat.clog 2 k ≤ Nat.clog 2 k - 1 := by omega
    rw [Nat.clog_le_iff_le_pow (by norm_num)] at hn
    have h2 : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-- `⌈log₂ k⌉ + 5 ≤ 7 log₂(k+1)` for `k ≥ 1`. -/
theorem clog_add_five_le {k : ℕ} (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) + 5 ≤ 7 * Real.logb 2 (k + 1) := by
  have hk1 : (2 : ℝ) ≤ k + 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlog1 : 1 ≤ Real.logb 2 (k + 1) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hk1
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hpow : (2 : ℝ) ^ Nat.clog 2 k ≤ 2 * (k + 1) := by
    have h := two_pow_clog_le_two_mul hk
    have : ((2 ^ Nat.clog 2 k : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  have hm : (Nat.clog 2 k : ℝ) ≤ 1 + Real.logb 2 (k + 1) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ Nat.clog 2 k) = Nat.clog 2 k := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have h2 : Real.logb 2 (2 * ((k : ℝ) + 1)) = 1 + Real.logb 2 (k + 1) := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    rw [← h1, ← h2]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
  linarith

end SketchProg

open SketchProg

variable {k s m t : ℕ}

/-! ### I2: the number of nodes of the prefix tree -/

/-- **I2**: the prefix tree of the `m`-bit labels has at most `2^(m+1) - 1`
nodes, in the subtraction-free form `#nodes + 1 ≤ 2^(m+1)`. Depth `i` has at most `2^i` nodes
because `prefixInterval i x` depends only on the first `i` bits of `x`. -/
theorem card_treeNodes_add_one_le (m : ℕ) : (treeNodes m).card + 1 ≤ 2 ^ (m + 1) := by
  classical
  have hsub : treeNodes m ⊆
      (univ : Finset (Fin (m + 1))).biUnion fun j => univ.image (prefixInterval (ℓ := m) j) := by
    intro I hI
    simp only [treeNodes, mem_image, mem_univ, true_and, mem_biUnion] at hI ⊢
    obtain ⟨⟨j, x⟩, rfl⟩ := hI
    exact ⟨j, x, rfl⟩
  have h1 : (treeNodes m).card ≤ ∑ j : Fin (m + 1), 2 ^ (j : ℕ) :=
    (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun j _ => card_image_prefixInterval_le (Nat.lt_succ_iff.mp j.2)))
  have h2 : ∑ j : Fin (m + 1), 2 ^ (j : ℕ) + 1 = 2 ^ (m + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j)]
    exact sum_range_two_pow_add_one (m + 1)
  omega

/-- **I2**, the tree-size bound: `#treeNodes m ≤ 2^(m+1) - 1`. -/
theorem card_treeNodes_le_two_pow_sub_one (m : ℕ) : (treeNodes m).card ≤ 2 ^ (m + 1) - 1 := by
  have := card_treeNodes_add_one_le m
  omega

/-- **I2** at `m = ⌈log₂ k⌉`: the tree has at most `4k` nodes (no logarithmic factor, as the
storage bound `O(tk(k+s))` needs). -/
theorem card_treeNodes_clog_le (hk : 1 ≤ k) : (treeNodes (Nat.clog 2 k)).card ≤ 4 * k := by
  have h1 := card_treeNodes_add_one_le (Nat.clog 2 k)
  have h2 := two_pow_clog_le_two_mul hk
  rw [pow_succ] at h1
  omega

/-- "stores `O(tk(k+s))` numbers": the stored arrays `G_I P_I A`, `G_I P_I B` for the
nodes of the tree have `#nodes · t · (k+s) ≤ 4 t k (k+s)` entries. -/
theorem card_sketchStore_le (hk : 1 ≤ k) (t : ℕ) :
    Fintype.card ((treeNodes (Nat.clog 2 k) × Fin t) × (Fin k ⊕ Fin s)) ≤ 4 * t * k * (k + s) := by
  have h := card_treeNodes_clog_le hk
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_sum]
  calc (treeNodes (Nat.clog 2 k)).card * t * (k + s) ≤ 4 * k * t * (k + s) := by gcongr
    _ = 4 * t * k * (k + s) := by ring

/-! ### I1: the sketch program -/

/-- The input of the entry `(i, c)` of the stacked array `[A B]`. -/
def sketchInput (i : Fin k) : Fin k ⊕ Fin s → (Fin k × Fin k) ⊕ (Fin k × Fin s) :=
  Sum.elim (fun j => Sum.inl (i, j)) (fun j => Sum.inr (i, j))

/-- The sign of `G_I` in row `r` at the label `a`: the sign bit of the member `a` of `I`, and
`false` (never read) off `I`. -/
def sketchSign (G : Sketch m t) (I : treeNodes m) (r : Fin t) (a : Fin m → Bool) : Bool :=
  if h : a ∈ I.1 then G I r ⟨a, h⟩ else false

/-- The rows `i < k` of `A`, `B` kept by `P_I`: those whose padded label
`msbCode m i` (the row code of `padRowsMSB`) lies in `I`. -/
def keptRows (m k : ℕ) (I : Finset (Fin m → Bool)) : Finset (Fin k) :=
  univ.filter fun i => msbCode m i ∈ I

/-- an entry of `G_I P_I [A B]` is the signed sum, over the rows kept by `P_I`, of the
entries of `[A B]` in its column (the sign of `G_I` at the label of the row). -/
theorem sketchOut_eq_sum (G : Sketch m t) (x : (Fin k × Fin k) ⊕ (Fin k × Fin s) → ℂ)
    (q : (treeNodes m × Fin t) × (Fin k ⊕ Fin s)) :
    sketchOut G x q =
      ∑ i ∈ keptRows m k q.1.1,
        sgnV (sketchSign G q.1.1 q.1.2 (msbCode m i)) (x (sketchInput i q.2)) := by
  obtain ⟨⟨I, r⟩, c⟩ := q
  simp only [sketchOut, Matrix.mul_apply, sketchMat, padRowsMSB, Matrix.of_apply]
  rw [keptRows, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (msbCode m i)]
  · by_cases h : msbCode m i ∈ I.1
    · simp only [h, dite_true, ite_true, sketchSign, mul_one]
      cases G I r ⟨msbCode m i, h⟩ <;> cases c <;> simp [sgnV, sketchInput]
    · simp [h]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- The terms of the entry `q` of `sketchOut`: one signed input per kept row. -/
noncomputable def sketchTerms (G : Sketch m t) (q : (treeNodes m × Fin t) × (Fin k ⊕ Fin s)) :
    List (Bool × ((Fin k × Fin k) ⊕ (Fin k × Fin s))) :=
  (keptRows m k q.1.1).toList.map fun i : Fin k =>
    (sketchSign G q.1.1 q.1.2 (msbCode m i), sketchInput i q.2)

/-- The chain of the entry `q` computes the entry `q` of `sketchOut`. -/
theorem termSum_sketchTerms (G : Sketch m t) (x : (Fin k × Fin k) ⊕ (Fin k × Fin s) → ℂ)
    (q : (treeNodes m × Fin t) × (Fin k ⊕ Fin s)) :
    termSum x (sketchTerms G q) = sketchOut G x q := by
  rw [sketchOut_eq_sum, termSum, sketchTerms, List.map_map]
  exact Finset.sum_map_toList _ _

/-- The nodes containing a fixed leaf are the `m + 1` nodes on its path. -/
theorem card_filter_mem_treeNodes_le (a : Fin m → Bool) :
    ((treeNodes m).filter fun I => a ∈ I).card ≤ m + 1 := by
  classical
  calc ((treeNodes m).filter fun I => a ∈ I).card
      ≤ ((univ : Finset (Fin (m + 1))).image fun j : Fin (m + 1) =>
          prefixInterval (j : ℕ) a).card := by
        apply card_le_card
        intro I hI
        simp only [mem_filter, treeNodes, mem_image, mem_univ, true_and] at hI ⊢
        obtain ⟨⟨⟨j, x⟩, rfl⟩, ha⟩ := hI
        exact ⟨j, prefixInterval_eq_of_mem ha⟩
    _ ≤ (univ : Finset (Fin (m + 1))).card := card_image_le
    _ = m + 1 := by simp

/-- "the intervals at each depth partition the output indices": summed over the nodes
of the tree, the numbers of kept rows add up to at most `k (m + 1)`. -/
theorem sum_card_keptRows_le : ∑ I ∈ treeNodes m, (keptRows m k I).card ≤ k * (m + 1) := by
  classical
  calc ∑ I ∈ treeNodes m, (keptRows m k I).card
      = ∑ I ∈ treeNodes m, ∑ i : Fin k, if msbCode m i ∈ I then 1 else 0 := by
        simp only [keptRows]
        exact Finset.sum_congr rfl fun I _ => Finset.card_filter _ _
    _ = ∑ i : Fin k, ∑ I ∈ treeNodes m, if msbCode m i ∈ I then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin k, ((treeNodes m).filter fun I => msbCode m i ∈ I).card :=
        Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
    _ ≤ ∑ _i : Fin k, (m + 1) := Finset.sum_le_sum fun i _ => card_filter_mem_treeNodes_le _
    _ = k * (m + 1) := by simp

/-- The cost of the sketch program: `∑_q (#kept rows + 1) ≤ t (k+s) (k (m+1) + #nodes)`. -/
theorem sum_sketchCost_le :
    ∑ q : (treeNodes m × Fin t) × (Fin k ⊕ Fin s), ((keptRows m k q.1.1).card + 1) ≤
      t * (k + s) * (k * (m + 1) + (treeNodes m).card) := by
  have hsum : ∑ q : (treeNodes m × Fin t) × (Fin k ⊕ Fin s), ((keptRows m k q.1.1).card + 1) =
      t * (k + s) * ∑ I ∈ treeNodes m, ((keptRows m k I).card + 1) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      smul_eq_mul]
    rw [Finset.sum_coe_sort (treeNodes m) fun I => t * ((k + s) * ((keptRows m k I).card + 1)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ => by ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have := sum_card_keptRows_le (m := m) (k := k)
  gcongr

/-- **I1** for any depth `m`: a well-formed straight-line program of additions
and subtractions computes the stored arrays `G_I P_I A`, `G_I P_I B` of all nodes of the tree,
with `∑_q (#kept rows + 1) ≤ t (k+s) (k (m+1) + #nodes)` additions and subtractions. -/
theorem exists_sketchProg (hk : 1 ≤ k) (G : Sketch m t) :
    ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s)) ((treeNodes m × Fin t) × (Fin k ⊕ Fin s)),
      p.WF ∧ p.addCount ≤ t * (k + s) * (k * (m + 1) + (treeNodes m).card) ∧
        ∀ x, p.eval x = sketchOut G x := by
  obtain ⟨p, hwf, hcount, heval⟩ :=
    exists_linProg_termSum (Sum.inl (⟨0, hk⟩, ⟨0, hk⟩)) (sketchTerms (s := s) G)
  refine ⟨p, hwf, ?_, fun x => funext fun q => by rw [heval, termSum_sketchTerms]⟩
  rw [hcount]
  simpa [sketchTerms] using sum_sketchCost_le (m := m) (t := t) (k := k) (s := s)

/-- **I1** at `m = ⌈log₂ k⌉`: at most `t k (k+s) (⌈log₂ k⌉ + 5)` additions and subtractions. -/
theorem exists_sketchProg_clog (hk : 1 ≤ k) (G : Sketch (Nat.clog 2 k) t) :
    ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s))
        ((treeNodes (Nat.clog 2 k) × Fin t) × (Fin k ⊕ Fin s)),
      p.WF ∧ p.addCount ≤ t * k * (k + s) * (Nat.clog 2 k + 5) ∧
        ∀ x, p.eval x = sketchOut G x := by
  obtain ⟨p, hwf, hcount, heval⟩ := exists_sketchProg (s := s) hk G
  refine ⟨p, hwf, hcount.trans ?_, heval⟩
  have h := card_treeNodes_clog_le hk
  calc t * (k + s) * (k * (Nat.clog 2 k + 1) + (treeNodes (Nat.clog 2 k)).card)
      ≤ t * (k + s) * (k * (Nat.clog 2 k + 1) + 4 * k) := by gcongr
    _ = t * k * (k + s) * (Nat.clog 2 k + 5) := by ring

/-- **Clauses 1 and 2 of `Sec6.interval_columns`** (`PaperRoute/Theorem61.lean`)
for every constant `K ≥ 7`: the sketch program with at most `K t k (k+s) log₂(k+1)` additions and
subtractions, and at most `K t k (k+s)` stored numbers. -/
theorem sketch_clauses (K : ℝ) (hK : 7 ≤ K) (k s : ℕ) (hk : 1 ≤ k) :
    (∀ (t : ℕ) (G : Sketch (Nat.clog 2 k) t),
      ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s))
          ((treeNodes (Nat.clog 2 k) × Fin t) × (Fin k ⊕ Fin s)),
        p.WF ∧ (p.addCount : ℝ) ≤ K * t * k * (k + s) * Real.logb 2 (k + 1) ∧
        ∀ x, p.eval x = sketchOut G x) ∧
    (∀ t : ℕ, (Fintype.card ((treeNodes (Nat.clog 2 k) × Fin t) × (Fin k ⊕ Fin s)) : ℝ) ≤
      K * t * k * (k + s)) := by
  have hlog := clog_add_five_le hk
  have hlog0 : 0 ≤ Real.logb 2 ((k : ℝ) + 1) := by
    have : (0 : ℝ) ≤ Nat.clog 2 k := Nat.cast_nonneg _
    linarith
  refine ⟨fun t G => ?_, fun t => ?_⟩
  · obtain ⟨p, hwf, hcount, heval⟩ := exists_sketchProg_clog (s := s) hk G
    refine ⟨p, hwf, ?_, heval⟩
    have hc : (p.addCount : ℝ) ≤ t * k * (k + s) * ((Nat.clog 2 k : ℝ) + 5) := by
      exact_mod_cast hcount
    have hn : (0 : ℝ) ≤ t * k * (k + s) := by positivity
    calc (p.addCount : ℝ) ≤ t * k * (k + s) * ((Nat.clog 2 k : ℝ) + 5) := hc
      _ ≤ t * k * (k + s) * (7 * Real.logb 2 (k + 1)) := mul_le_mul_of_nonneg_left hlog hn
      _ ≤ t * k * (k + s) * (K * Real.logb 2 (k + 1)) := by
          gcongr
      _ = K * t * k * (k + s) * Real.logb 2 (k + 1) := by ring
  · have h := card_sketchStore_le (s := s) hk t
    have hc : (Fintype.card ((treeNodes (Nat.clog 2 k) × Fin t) × (Fin k ⊕ Fin s)) : ℝ) ≤
        4 * t * k * (k + s) := by exact_mod_cast h
    have hn : (0 : ℝ) ≤ t * k * (k + s) := by positivity
    nlinarith

/-- **I1 in the form `hSketch` of `interval_columns_proof`** (S5/IntervalExact.lean), with `K₁ = 7`. -/
theorem sketch_hSketch : ∃ K₁ : ℝ, ∀ (k s : ℕ), 1 ≤ k → ∀ (t : ℕ) (G : Sketch (Nat.clog 2 k) t),
      ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s))
          ((treeNodes (Nat.clog 2 k) × Fin t) × (Fin k ⊕ Fin s)),
        p.WF ∧ (p.addCount : ℝ) ≤ K₁ * t * k * (k + s) * Real.logb 2 (k + 1) ∧
        ∀ x, p.eval x = sketchOut G x :=
  ⟨7, fun k s hk => (sketch_clauses 7 le_rfl k s hk).1⟩

/-- **I2 in the form `hTree` of `interval_columns_proof`** (S5/IntervalExact.lean), with `K₂ = 4`. -/
theorem sketch_hTree : ∃ K₂ : ℝ, ∀ k : ℕ, 1 ≤ k → ((treeNodes (Nat.clog 2 k)).card : ℝ) ≤ K₂ * k :=
  ⟨4, fun k hk => by exact_mod_cast card_treeNodes_clog_le hk⟩

end Sec6

end LinearQuerySynthesis
