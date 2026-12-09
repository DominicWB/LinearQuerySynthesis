import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Gen.ParamPrim
--

set_option autoImplicit false

/-!
# `Sim` rules for the control flow, against the package loops

* the monad laws of `Exec.Cnt` (`Cnt.ext'`, `Cnt.pure_bind'`, `Cnt.bind_pure'`, `Cnt.bind_assoc'`), so a counted
  program can be regrouped to follow the machine's sequencing;
* `Sim.conseq`, `Sim.cnt_le` (a counted computation of the same value at a larger cost), `Sim.skip`,
  `Sim.free` (a program whose whole cost is traffic simulates `pure`);
* `Sim.ite_arg` (a conditional simulates `if b then cp else cq`);
* `iter_pot` and `Sim.rep_pot` (**a counted loop against a structural recursion**: a potential `C j a`, the counted
  cost still to come when `j` iterations remain in the abstract state `a`; covers recursions over lists held in
  arrays, e.g. `Gen.addWC`), `iter_idx` and `Sim.rep_idx` (**a counted loop against an indexed recursion** whose
  cost is a sum of per-step costs);
* the cost of the package's loops as such sums: `mapRC_cost_sum`, `PrmC.mapC_eq_mapRC`, `rangeC_eq_mapRC`,
  `recC_cost_sum`, `lenC_cost_sum`, and their one-step forms.

The machine charges every iteration of `rep k p` an extra `cN k 1` (its counter) and the access to `k`: this is
traffic, the `cN m 1` term of `Sim.rep_pot`.
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen

/-! ### The monad laws of `Cnt` -/

theorem Cnt.ext' {α : Type} {x y : Cnt α} (hv : x.val = y.val) (hc : x.cost = y.cost) : x = y := by
  cases x; cases y; simp only at hv hc; subst hv; subst hc; rfl

theorem Cnt.pure_bind' {α β : Type} (a : α) (f : α → Cnt β) : (pure a >>= f : Cnt β) = f a :=
  Cnt.ext' rfl (by simp only [cost_bind, cost_pure, val_pure, Nat.zero_add])

theorem Cnt.bind_pure' {α : Type} (x : Cnt α) : (x >>= fun a => pure a : Cnt α) = x :=
  Cnt.ext' rfl (by simp only [cost_bind, cost_pure, Nat.add_zero])

theorem Cnt.bind_assoc' {α β γ : Type} (x : Cnt α) (f : α → Cnt β) (g : β → Cnt γ) :
    (x >>= f >>= g : Cnt γ) = x >>= fun a => f a >>= g :=
  Cnt.ext' rfl (by simp only [cost_bind, val_bind, Nat.add_assoc])

/-! ### Structural rules -/

theorem Sim.conseq {α : Type} {pre pre' : St → Prop} {P : Prog} {c : Cnt α}
    {post post' : α → St → St → Prop} {X : St → ℕ} (h : Sim pre P c post X) (hpre : ∀ s, pre' s → pre s)
    (hpost : ∀ s s', pre' s → post c.val s s' → post' c.val s s') : Sim pre' P c post' X :=
  fun s hs => ⟨hpost s _ hs (h s (hpre s hs)).1, (h s (hpre s hs)).2⟩

/-- A counted computation of the same value at a larger cost. -/
theorem Sim.cnt_le {α : Type} {pre : St → Prop} {P : Prog} {c c' : Cnt α} {post : α → St → St → Prop}
    {X : St → ℕ} (h : Sim pre P c post X) (hv : c'.val = c.val) (hc : c.cost ≤ c'.cost) :
    Sim pre P c' post X :=
  fun s hs => ⟨hv ▸ (h s hs).1, (h s hs).2.trans (by omega)⟩

/-- `skip` simulates `pure`. -/
theorem Sim.skip {α : Type} {pre : St → Prop} {post : α → St → St → Prop} (a : α)
    (h : ∀ s, pre s → post a s s) : Sim pre .skip (pure a) post (fun _ => 0) :=
  fun s hs => ⟨h s hs, by simp⟩

/-- **A program whose whole cost is traffic simulates `pure`.** -/
theorem Sim.free {α : Type} {pre : St → Prop} {P : Prog} {post : α → St → St → Prop} {X : St → ℕ} (a : α)
    (h : ∀ s, pre s → post a s (P.run s).val ∧ (P.run s).cost ≤ X s) : Sim pre P (pure a) post X :=
  fun s hs => ⟨(h s hs).1, by simpa using (h s hs).2⟩

/-- **The conditional simulates `if`**: the test of the operand is traffic. -/
theorem Sim.ite_arg {α : Type} {pre : St → Prop} {cA : Arg} {p q : Prog} {b : Bool} {cp cq : Cnt α}
    {post : α → St → St → Prop} {X Y : St → ℕ} (hb : ∀ s, pre s → (cA.val s ≠ 0 ↔ b = true))
    (hp : b = true → Sim pre p cp post X) (hq : b = false → Sim pre q cq post Y) :
    Sim pre (.ite cA p q) (if b then cp else cq) post
      (fun s => cA.cost s + 1 + (if b then X s else Y s)) := by
  intro s hs
  cases b with
  | true =>
    have hc : cA.val s ≠ 0 := (hb s hs).2 rfl
    obtain ⟨h1, h2⟩ := hp rfl s hs
    rw [run_ite_pos cA p q s hc]
    refine ⟨h1, ?_⟩
    show cA.cost s + 1 + (p.run s).cost ≤ cp.cost + (cA.cost s + 1 + X s)
    omega
  | false =>
    have hc : ¬ cA.val s ≠ 0 := fun h => by simpa using (hb s hs).1 h
    obtain ⟨h1, h2⟩ := hq rfl s hs
    rw [run_ite_neg cA p q s hc]
    refine ⟨h1, ?_⟩
    show cA.cost s + 1 + (q.run s).cost ≤ cq.cost + (cA.cost s + 1 + Y s)
    omega

/-! ### Loops -/

/-- **The loop rule with a potential**: `R j a s`: `j` iterations remain, in the abstract state `a`; `C j a`: the
counted cost still to come. Each iteration costs at most the drop of the potential plus `B`. -/
theorem iter_pot {σ : Type} (f : St → Cnt St) (cst B : ℕ) (R : ℕ → σ → St → Prop) (C : ℕ → σ → ℕ)
    (hstep : ∀ m a s, R (m + 1) a s → ∃ a', R m a' (f s).val ∧ (f s).cost + C m a' ≤ C (m + 1) a + B) :
    ∀ m a s, R m a s → ∃ a', R 0 a' (iter f cst m s).val ∧
      (iter f cst m s).cost + C 0 a' ≤ C m a + m * (cst + B)
  | 0, a, s, h => ⟨a, by simpa [iter] using h, by simp [iter]⟩
  | m + 1, a, s, h => by
    obtain ⟨a', h1, h2⟩ := hstep m a s h
    obtain ⟨a'', i1, i2⟩ := iter_pot f cst B R C hstep m a' _ h1
    refine ⟨a'', by rw [iter_succ_val]; exact i1, ?_⟩
    rw [iter_succ_cost, Nat.succ_mul]
    omega

/-- **A counted loop simulates a structural recursion** (`Gen.addWC`, `Gen.notWC`, … over lists held in
arrays): the loop count is `m`; `R s₀ j a s` (from the start state `s₀`, `j` iterations remain, abstract state
`a`) is the invariant; `C j a` is the package's counted cost still to come; each iteration costs at most the
drop of `C` plus the traffic `B`; the loop's own traffic is the access to its count, one, and the counter
`cN m 1` per iteration. -/
theorem Sim.rep_pot {α σ : Type} {pre : St → Prop} {kA : Arg} {body : Prog} {c : Cnt α}
    {post : α → St → St → Prop} (m B : ℕ) (R : St → ℕ → σ → St → Prop) (C : ℕ → σ → ℕ) (a₀ : St → σ)
    (hk : ∀ s, pre s → (kA.val s).toNat = m) (h0 : ∀ s, pre s → R s m (a₀ s) s)
    (hc : ∀ s, pre s → C m (a₀ s) ≤ c.cost)
    (hstep : ∀ s₀ j a s, pre s₀ → R s₀ (j + 1) a s →
      ∃ a', R s₀ j a' (body.run s).val ∧ (body.run s).cost + C j a' ≤ C (j + 1) a + B)
    (hpost : ∀ s₀ a s, pre s₀ → R s₀ 0 a s → post c.val s₀ s) :
    Sim pre (.rep kA body) c post (fun s => kA.cost s + 1 + m * (cN m 1 + B)) := by
  intro s hs
  have hm := hk s hs
  obtain ⟨a', h1, h2⟩ := iter_pot body.run (cN m 1) B (R s) C (fun j a t h => hstep s j a t hs h) m (a₀ s) s
    (h0 s hs)
  have hc' := hc s hs
  refine ⟨?_, ?_⟩
  · rw [run_rep_val, hm]
    exact hpost s a' _ hs h1
  · rw [run_rep_cost, hm]
    show _ ≤ _ + (_ + 1 + _)
    omega

/-- **The loop rule with indexed costs**: iteration `i` (counted from `j`) costs at most `cs i + B`. -/
theorem iter_idx (f : St → Cnt St) (cst B : ℕ) (I : ℕ → St → Prop) (cs : ℕ → ℕ) :
    ∀ m j s, I j s → (∀ i, j ≤ i → i < j + m → ∀ t, I i t → I (i + 1) (f t).val ∧ (f t).cost ≤ cs i + B) →
      I (j + m) (iter f cst m s).val ∧
        (iter f cst m s).cost ≤ (∑ i ∈ Finset.range m, cs (j + i)) + m * (cst + B)
  | 0, j, s, h, _ => ⟨by simpa [iter] using h, by simp [iter]⟩
  | m + 1, j, s, h, hs => by
    obtain ⟨h1, h2⟩ := hs j le_rfl (by omega) s h
    obtain ⟨i1, i2⟩ := iter_idx f cst B I cs m (j + 1) _ h1
      (fun i hi hi' t ht => hs i (by omega) (by omega) t ht)
    refine ⟨by rw [iter_succ_val, show j + (m + 1) = j + 1 + m by omega]; exact i1, ?_⟩
    rw [iter_succ_cost, Finset.sum_range_succ', Nat.succ_mul]
    have e : ∑ i ∈ Finset.range m, cs (j + (i + 1)) = ∑ i ∈ Finset.range m, cs (j + 1 + i) :=
      Finset.sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by omega]
    rw [e]
    simp only [Nat.add_zero]
    omega

/-- **A counted loop simulates an indexed recursion** (`mapRC`, `PrmC.mapC`, `rangeC`, `recC`, `lenC`): the
loop count is `k`; `I s₀ i s`: `i` iterations done; iteration `i` costs at most `cs i` (the package's charge of
step `i`) plus the traffic `B`. -/
theorem Sim.rep_idx {α : Type} {pre : St → Prop} {kA : Arg} {body : Prog} {c : Cnt α}
    {post : α → St → St → Prop} (k B : ℕ) (I : St → ℕ → St → Prop) (cs : ℕ → ℕ)
    (hk : ∀ s, pre s → (kA.val s).toNat = k) (h0 : ∀ s, pre s → I s 0 s)
    (hstep : ∀ s₀ i s, pre s₀ → i < k → I s₀ i s → I s₀ (i + 1) (body.run s).val ∧ (body.run s).cost ≤ cs i + B)
    (hc : ∑ i ∈ Finset.range k, cs i ≤ c.cost) (hpost : ∀ s₀ s, pre s₀ → I s₀ k s → post c.val s₀ s) :
    Sim pre (.rep kA body) c post (fun s => kA.cost s + 1 + k * (cN k 1 + B)) := by
  intro s hs
  have hm := hk s hs
  obtain ⟨h1, h2⟩ := iter_idx body.run (cN k 1) B (I s) cs k 0 s (h0 s hs)
    (fun i _ hi t ht => hstep s i t hs (by omega) ht)
  simp only [Nat.zero_add] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [run_rep_val, hm]
    exact hpost s _ hs h1
  · rw [run_rep_cost, hm]
    show _ ≤ _ + (_ + 1 + _)
    omega

/-! ### The package's loops as sums of per-step charges -/

theorem mapRC_cost_succ {α : Type} (f : ℕ → Cnt α) (u k : ℕ) :
    (mapRC f u (k + 1)).cost = (f u).cost + cN u 1 + (mapRC f (u + 1) k).cost := by
  simp only [mapRC, cost_bind, addN_cost, addN_val, cost_pure, Nat.add_zero, Nat.add_assoc]

theorem mapRC_cost_sum {α : Type} (f : ℕ → Cnt α) :
    ∀ u k, (mapRC f u k).cost = ∑ i ∈ Finset.range k, ((f (u + i)).cost + cN (u + i) 1)
  | _, 0 => rfl
  | u, k + 1 => by
    rw [mapRC_cost_succ, mapRC_cost_sum f (u + 1) k, Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range k, ((f (u + 1 + i)).cost + cN (u + 1 + i) 1) =
        ∑ i ∈ Finset.range k, ((f (u + (i + 1))).cost + cN (u + (i + 1)) 1) :=
      Finset.sum_congr rfl fun i _ => by rw [show u + 1 + i = u + (i + 1) by omega]
    rw [e]
    simp only [Nat.add_zero]
    omega

theorem PrmC.mapC_eq_mapRC {α : Type} (f : ℕ → Cnt α) : ∀ u k, PrmC.mapC f u k = mapRC f u k
  | _, 0 => rfl
  | u, k + 1 => by
    have ih := fun v => PrmC.mapC_eq_mapRC f v k
    simp only [PrmC.mapC, mapRC, ih]

theorem rangeC_eq_mapRC : ∀ u m, rangeC u m = mapRC (fun r => (pure r : Cnt ℕ)) u m
  | _, 0 => rfl
  | u, m + 1 => by
    refine Cnt.ext' ?_ ?_
    · rw [rangeC_val, mapRC_val]; simp
    · rw [mapRC_cost_succ, ← rangeC_eq_mapRC (u + 1) m]
      simp only [rangeC, cost_bind, addN_cost, addN_val, cost_pure, Nat.add_zero, Nat.zero_add]

theorem recC_cost_succ (step : ℕ → ℕ → Cnt ℕ) (i x k : ℕ) :
    (PrmC.recC step i x (k + 1)).cost =
      (step i x).cost + cN i 1 + (PrmC.recC step (i + 1) (step i x).val k).cost := by
  simp only [PrmC.recC, cost_bind, addN_cost, addN_val, cost_pure, Nat.add_zero, Nat.add_assoc]

/-- The cost of `recC` along the values `h i, h (i + 1), …` of the recursion. -/
theorem recC_cost_sum (step : ℕ → ℕ → Cnt ℕ) (h : ℕ → ℕ) : ∀ i k,
    (∀ j, i ≤ j → j < i + k → h (j + 1) = (step j (h j)).val) →
      (PrmC.recC step i (h i) k).cost = ∑ j ∈ Finset.range k, ((step (i + j) (h (i + j))).cost + cN (i + j) 1)
  | _, 0, _ => rfl
  | i, k + 1, hs => by
    rw [recC_cost_succ, ← hs i le_rfl (by omega),
      recC_cost_sum step h (i + 1) k (fun j h1 h2 => hs j (by omega) (by omega)), Finset.sum_range_succ']
    have e : ∑ j ∈ Finset.range k, ((step (i + 1 + j) (h (i + 1 + j))).cost + cN (i + 1 + j) 1) =
        ∑ j ∈ Finset.range k, ((step (i + (j + 1)) (h (i + (j + 1)))).cost + cN (i + (j + 1)) 1) :=
      Finset.sum_congr rfl fun j _ => by rw [show i + 1 + j = i + (j + 1) by omega]
    rw [e]
    simp only [Nat.add_zero]
    omega

theorem lenC_cost_sum {β : Type} (l : List β) :
    (lenC l).cost = ∑ i ∈ Finset.range l.length, cN i 1 := rfl

end IBC

end LinearQuerySynthesis

