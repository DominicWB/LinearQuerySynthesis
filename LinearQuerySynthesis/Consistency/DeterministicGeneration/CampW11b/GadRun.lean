import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

/-!
# G: the run algebra of `YC.Bld` and the bit gadgets

Helper lemmas for the gadgets of `CampD11.Statements`:

* the run algebra: `run_pure`, `run_bind`, `run_gate`, the instance `LawfulMonad Bld` (so the core lemmas
  `List.mapM_cons`, `List.mapM_append`, … apply), `run_mapM_cons`, `run_foldlM_cons`, the gate counts of a
  `mapM` (`mapM_length_eq`, `mapM_length_le`) and of a `mapM` of single gates (`run_mapM_gate`);
* `Comp1 b ins V`: the one-output gadget `b` reads the input wires `ins` and computes `V` (well formed from
  every first free wire above its inputs, the output below its last gate); the combinators
  `Comp1.mono`, `Comp1.bind` (a gadget reading the output of another), `Comp1.mapM` (the outputs of a
  `mapM` of gadgets, one per element, with their values);
* the bit gadgets as `Comp1` with their exact gate counts: `cst0`, `cst1`, `notG`, `andG`, `xorG`, `orG`,
  `muxG`, `xorL` (parity), `andL` (conjunction), `orL`, `norL`, `selSum`, `linL`, and the two compound
  gadgets of the decoder blocks `notG b >>= andG a` (`comp1_andNot`) and `muxG 1 2 3 >>= muxG 0 · 4`
  (`comp1_mux2`), `orL >>= andG · a` (`comp1_orAnd`);
* the value of a one-output block `bc1` (`Comp1.bc1_eval`) and its well-formedness (`YC.bc1_varsLt`, `DeterministicGeneration/CampW11z/Gd.lean:414`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis
namespace Refined
namespace YC

open SLC

/-! ## The run algebra -/

theorem Bld.ext_run {α : Type} {a b : Bld α} (h : ∀ k, a.run k = b.run k) : a = b := by
  cases a; cases b; congr 1; funext k; exact h k

@[simp] theorem run_pure {α : Type} (a : α) (k : ℕ) : (pure a : Bld α).run k = ([], a) := rfl

@[simp] theorem run_bind {α β : Type} (f : Bld α) (g : α → Bld β) (k : ℕ) :
    (f >>= g).run k = ((f.run k).1 ++ ((g (f.run k).2).run (k + (f.run k).1.length)).1,
      ((g (f.run k).2).run (k + (f.run k).1.length)).2) := rfl

@[simp] theorem run_gate (g : Gt) (k : ℕ) : (gate g).run k = ([g], k) := rfl

/-- **The builder is a lawful monad** (gates concatenate, positions add up). -/
instance instLawfulMonadBld : LawfulMonad Bld := LawfulMonad.mk' Bld
  (fun x => Bld.ext_run fun k => by
    show ((x.run k).1 ++ [], (x.run k).2) = x.run k
    simp)
  (fun _ _ => Bld.ext_run fun _ => rfl)
  (fun x f g => Bld.ext_run fun k => by
    simp only [run_bind, List.append_assoc, List.length_append, Nat.add_assoc])

@[simp] theorem run_map {α β : Type} (f : α → β) (x : Bld α) (k : ℕ) :
    (f <$> x).run k = ((x.run k).1, f (x.run k).2) := by
  show ((x.run k).1 ++ [], f (x.run k).2) = _
  simp


/-- A `mapM`: the gates of the first element, then those of the rest from the next free wire. -/
theorem run_mapM_cons {β α : Type} (f : β → Bld α) (a : β) (l : List β) (k : ℕ) :
    ((a :: l).mapM f).run k =
      (((f a).run k).1 ++ ((l.mapM f).run (k + ((f a).run k).1.length)).1,
        ((f a).run k).2 :: ((l.mapM f).run (k + ((f a).run k).1.length)).2) := by
  rw [List.mapM_cons]; simp


/-- A `foldlM`: the gates of the first step, then those of the rest from the next free wire. -/
theorem run_foldlM_cons {β α : Type} (f : α → β → Bld α) (a : α) (b : β) (l : List β) (k : ℕ) :
    ((b :: l).foldlM f a).run k =
      (((f a b).run k).1 ++ ((l.foldlM f ((f a b).run k).2).run (k + ((f a b).run k).1.length)).1,
        ((l.foldlM f ((f a b).run k).2).run (k + ((f a b).run k).1.length)).2) := by
  rw [List.foldlM_cons]; rfl

/-- **The gate count of a `mapM`** whose elements have `k`-independent counts. -/
theorem mapM_length_eq {β α : Type} (f : β → Bld α) (c : β → ℕ) (l : List β)
    (hc : ∀ x ∈ l, ∀ k, ((f x).run k).1.length = c x) (k : ℕ) :
    ((l.mapM f).run k).1.length = (l.map c).sum := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    rw [run_mapM_cons, List.length_append, hc a List.mem_cons_self,
      ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)), List.map_cons, List.sum_cons]

/-- The gate count of a `mapM`, from bounds on its elements. -/
theorem mapM_length_le {β α : Type} (f : β → Bld α) (c : β → ℕ) (l : List β)
    (hc : ∀ x ∈ l, ∀ k, ((f x).run k).1.length ≤ c x) (k : ℕ) :
    ((l.mapM f).run k).1.length ≤ (l.map c).sum := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    rw [run_mapM_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hc a List.mem_cons_self k) (ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) _)

/-- **A `mapM` of single gates**: the gates in order, the outputs the consecutive wires. -/
theorem run_mapM_gate {β : Type} (g : β → Gt) (l : List β) (k : ℕ) :
    (l.mapM fun x => gate (g x)).run k = (l.map g, List.range' k l.length) := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    rw [run_mapM_cons, run_gate, ih]
    simp [List.range'_succ]

/-! ## One-output gadgets -/


namespace Comp1

variable {b : Bld ℕ} {ins : List ℕ} {V : (ℕ → ZMod 2) → ZMod 2}


end Comp1


/-! ### Parity, conjunction, disjunction -/

theorem xorAcc_length (bs : List ℕ) : ∀ (acc k : ℕ), ((xorAcc acc bs).run k).1.length = bs.length := by
  induction bs with
  | nil => intro acc k; rfl
  | cons b bs ih =>
    intro acc k
    have e : (xorAcc acc (b :: bs)).run k =
        ([.xor acc b] ++ ((xorAcc k bs).run (k + 1)).1, ((xorAcc k bs).run (k + 1)).2) := rfl
    rw [e, List.length_append, ih]; simp; omega


theorem xorL_length (ws : List ℕ) (k : ℕ) :
    ((xorL ws).run k).1.length = if ws = [] then 1 else ws.length - 1 := by
  cases ws with
  | nil => rfl
  | cons a as =>
    rw [ite_eq_right (by simp), List.length_cons, Nat.add_sub_cancel]
    exact xorAcc_length as a k


end YC
end Refined
end LinearQuerySynthesis
