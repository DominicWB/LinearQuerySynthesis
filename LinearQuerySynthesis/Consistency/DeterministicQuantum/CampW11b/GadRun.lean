import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.Defs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun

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


@[simp] theorem run_mapM_nil {β α : Type} (f : β → Bld α) (k : ℕ) :
    (([] : List β).mapM f).run k = ([], []) := rfl


/-! ## One-output gadgets -/

/-- **The one-output gadget `b` reads the input wires `ins` and computes `V`**: `V` reads only the inputs,
and from every first free wire `k` above the inputs the gates are well formed, the output wire lies below
the last gate, and it holds `V` of the initial wire values. -/
def Comp1 (b : Bld ℕ) (ins : List ℕ) (V : (ℕ → ZMod 2) → ZMod 2) : Prop :=
  (∀ w w' : ℕ → ZMod 2, (∀ i ∈ ins, w i = w' i) → V w = V w') ∧
  ∀ k, Below k ins → WF k (b.run k).1 ∧ (b.run k).2 < k + (b.run k).1.length ∧
    ∀ w, run w k (b.run k).1 (b.run k).2 = V w

namespace Comp1

variable {b : Bld ℕ} {ins : List ℕ} {V : (ℕ → ZMod 2) → ZMod 2}


theorem val (h : Comp1 b ins V) {k : ℕ} (hk : Below k ins) (w : ℕ → ZMod 2) :
    run w k (b.run k).1 (b.run k).2 = V w := (h.2 k hk).2.2 w

/-- More input wires. -/
theorem mono (h : Comp1 b ins V) {ins' : List ℕ} (hs : ∀ i ∈ ins, i ∈ ins') : Comp1 b ins' V :=
  ⟨fun w w' hw => h.1 w w' fun i hi => hw i (hs i hi), fun k hk => h.2 k fun i hi => hk i (hs i hi)⟩

/-- Another form of the value. -/
theorem congr_val (h : Comp1 b ins V) {V' : (ℕ → ZMod 2) → ZMod 2} (hV : ∀ w, V w = V' w) :
    Comp1 b ins V' :=
  ⟨fun w w' hw => by rw [← hV, ← hV]; exact h.1 w w' hw, fun k hk => by
    obtain ⟨h1, h2, h3⟩ := h.2 k hk; exact ⟨h1, h2, fun w => by rw [h3, hV]⟩⟩

/-- **Composition**: a gadget `g r` reading the output `r` of `b` and the wires `ins2`, with value
`U (w r) w`, after `b`. -/
theorem bind (hb : Comp1 b ins V) {g : ℕ → Bld ℕ} {ins2 : List ℕ}
    {U : ZMod 2 → (ℕ → ZMod 2) → ZMod 2}
    (hU : ∀ x (w w' : ℕ → ZMod 2), (∀ i ∈ ins2, w i = w' i) → U x w = U x w')
    (hg : ∀ r, Comp1 (g r) (r :: ins2) (fun w => U (w r) w)) :
    Comp1 (b >>= g) (ins ++ ins2) (fun w => U (V w) w) := by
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
    obtain ⟨wf2, out2, val2⟩ := (hg (b.run k).2).2 _ hk'
    rw [run_bind]
    refine ⟨WF_append wf1 wf2, ?_, fun w => ?_⟩
    · rw [List.length_append]; omega
    · rw [run_append, val2]
      beta_reduce
      rw [val1]
      exact hU _ _ _ fun i hi => run_lt _ _ _ (hk2 i hi)

end Comp1

/-- **A `mapM` of one-output gadgets**: well formed, one output per element, below the last gate, and
output `i` holds the value of element `i` (on the initial wires). -/
theorem Comp1.mapM {β : Type} {f : β → Bld ℕ} {ins : β → List ℕ} {V : β → (ℕ → ZMod 2) → ZMod 2}
    (l : List β) (hf : ∀ x ∈ l, Comp1 (f x) (ins x) (V x)) (k : ℕ) (hk : ∀ x ∈ l, Below k (ins x)) :
    WF k ((l.mapM f).run k).1 ∧ ((l.mapM f).run k).2.length = l.length ∧
      Below (k + ((l.mapM f).run k).1.length) ((l.mapM f).run k).2 ∧
      ∀ (w : ℕ → ZMod 2) (i : ℕ) (hi : i < l.length),
        run w k ((l.mapM f).run k).1 (((l.mapM f).run k).2.getD i 0) = V l[i] w := by
  induction l generalizing k with
  | nil =>
    simp only [run_mapM_nil]
    exact ⟨fun j hj => absurd hj (by simp), rfl, fun i hi => absurd hi (by simp),
      fun w i hi => absurd hi (by simp)⟩
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    obtain ⟨wf1, out1, val1⟩ := ha.2 k (hk a List.mem_cons_self)
    have hk' : ∀ x ∈ l, Below (k + ((f a).run k).1.length) (ins x) := fun x hx =>
      (hk x (List.mem_cons_of_mem _ hx)).mono (Nat.le_add_right _ _)
    obtain ⟨wf2, len2, bel2, val2⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) _ hk'
    rw [run_mapM_cons]
    refine ⟨WF_append wf1 wf2, by simp [len2], ?_, ?_⟩
    · intro i hi
      rw [List.length_append]
      rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · have := bel2 i hi; omega
    · intro w i hi
      rw [run_append]
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.getElem_cons_zero]
        rw [run_lt _ _ _ out1, val1]
      | succ i =>
        simp only [List.getD_cons_succ, List.getElem_cons_succ]
        have hi' : i < l.length := by simpa using hi
        rw [val2 _ i hi']
        have hm : l[i] ∈ a :: l := List.mem_cons_of_mem _ (List.getElem_mem _)
        exact (hf _ hm).1 _ _ fun j hj => run_lt _ _ _ (hk _ hm j hj)

/-- The outputs of a `mapM` of one-output gadgets, as a list of values. -/
theorem Comp1.mapM_map {β : Type} {f : β → Bld ℕ} {ins : β → List ℕ} {V : β → (ℕ → ZMod 2) → ZMod 2}
    (l : List β) (hf : ∀ x ∈ l, Comp1 (f x) (ins x) (V x)) (k : ℕ) (hk : ∀ x ∈ l, Below k (ins x))
    (w : ℕ → ZMod 2) :
    ((l.mapM f).run k).2.map (run w k ((l.mapM f).run k).1) = l.map fun x => V x w := by
  obtain ⟨-, hlen, -, hval⟩ := Comp1.mapM l hf k hk
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  rw [List.getElem_map, List.getElem_map, ← hval w i (by simpa using h2),
    List.getD_eq_getElem _ _ (by simpa using h1)]

/-! ## The bit gadgets -/

/-- A single gate reading only the inputs. -/
theorem comp1_gate (g : Gt) (ins : List ℕ) (hg : ∀ k, Below k ins → g.Reads k)
    (hV : ∀ w w' : ℕ → ZMod 2, (∀ i ∈ ins, w i = w' i) → g.val w = g.val w') :
    Comp1 (gate g) ins (fun w => g.val w) := by
  refine ⟨hV, fun k hk => ⟨?_, by simp, fun w => ?_⟩⟩
  · intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simpa using hg k hk
  · exact run_cons_self w k g []

theorem comp1_pure (a : ℕ) : Comp1 (pure a) [a] (fun w => w a) :=
  ⟨fun w w' h => h a (by simp), fun k hk => ⟨fun j hj => absurd hj (by simp),
    by simpa using hk a (by simp), fun _ => rfl⟩⟩

theorem comp1_cst0 : Comp1 cst0 [] (fun _ => 0) :=
  comp1_gate (.const 0) [] (fun _ _ => trivial) (fun _ _ _ => rfl)

theorem comp1_cst1 : Comp1 cst1 [] (fun _ => 1) :=
  comp1_gate (.const 1) [] (fun _ _ => trivial) (fun _ _ _ => rfl)

theorem comp1_notG (a : ℕ) : Comp1 (notG a) [a] (fun w => 1 + w a) :=
  comp1_gate (.not a) [a] (fun _ hk => hk a (by simp))
    (fun w w' h => by simp only [Gt.val]; rw [h a (by simp)])

theorem comp1_andG (a b : ℕ) : Comp1 (andG a b) [a, b] (fun w => w a * w b) :=
  comp1_gate (.and a b) [a, b] (fun _ hk => ⟨hk a (by simp), hk b (by simp)⟩)
    (fun w w' h => by simp only [Gt.val]; rw [h a (by simp), h b (by simp)])

theorem comp1_xorG (a b : ℕ) : Comp1 (xorG a b) [a, b] (fun w => w a + w b) :=
  comp1_gate (.xor a b) [a, b] (fun _ hk => ⟨hk a (by simp), hk b (by simp)⟩)
    (fun w w' h => by simp only [Gt.val]; rw [h a (by simp), h b (by simp)])

/-- `a ∨ b = a b + (a + b)` over `𝔽₂`. -/
theorem comp1_orG (a b : ℕ) : Comp1 (orG a b) [a, b] (fun w => w a * w b + (w a + w b)) := by
  refine ⟨fun w w' h => by beta_reduce; rw [h a (by simp), h b (by simp)], fun k hk => ?_⟩
  have ha : a < k := hk a (by simp)
  have hb : b < k := hk b (by simp)
  have e : (orG a b).run k = ([.and a b, .xor a b, .xor k (k + 1)], k + 2) := rfl
  rw [e]
  have hwf : WF k [.and a b, .xor a b, .xor k (k + 1)] := by
    intro j hj
    match j, hj with
    | 0, _ => show (a < k + 0 ∧ b < k + 0); omega
    | 1, _ => show (a < k + 1 ∧ b < k + 1); omega
    | 2, _ => show (k < k + 2 ∧ k + 1 < k + 2); omega
    | n + 3, h => exact absurd h (by simp)
  refine ⟨hwf, by simp, fun w => ?_⟩
  have r0 := run_spec w k _ hwf 0 (by simp)
  have r1 := run_spec w k _ hwf 1 (by simp)
  have r2 := run_spec w k _ hwf 2 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Gt.val, add_zero] at r0 r1 r2
  rw [r2, r0, r1, run_lt _ _ _ ha, run_lt _ _ _ hb]

/-- `f ? a : b = b + f (a + b)` over `𝔽₂`. -/
theorem comp1_muxG (f a b : ℕ) : Comp1 (muxG f a b) [f, a, b] (fun w => w b + w f * (w a + w b)) := by
  refine ⟨fun w w' h => by beta_reduce; rw [h f (by simp), h a (by simp), h b (by simp)],
    fun k hk => ?_⟩
  have hf : f < k := hk f (by simp)
  have ha : a < k := hk a (by simp)
  have hb : b < k := hk b (by simp)
  have e : (muxG f a b).run k = ([.xor a b, .and f k, .xor b (k + 1)], k + 2) := rfl
  rw [e]
  have hwf : WF k [.xor a b, .and f k, .xor b (k + 1)] := by
    intro j hj
    match j, hj with
    | 0, _ => show (a < k + 0 ∧ b < k + 0); omega
    | 1, _ => show (f < k + 1 ∧ k < k + 1); omega
    | 2, _ => show (b < k + 2 ∧ k + 1 < k + 2); omega
    | n + 3, h => exact absurd h (by simp)
  refine ⟨hwf, by simp, fun w => ?_⟩
  have r0 := run_spec w k _ hwf 0 (by simp)
  have r1 := run_spec w k _ hwf 1 (by simp)
  have r2 := run_spec w k _ hwf 2 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Gt.val, add_zero] at r0 r1 r2
  rw [r2, r1, r0, run_lt _ _ _ ha, run_lt _ _ _ hb, run_lt _ _ _ hf]

/-- The selection by a bit, as an `if`. -/
theorem mux_ite (f a b : ZMod 2) : b + f * (a + b) = if f = 1 then a else b := by
  revert f a b; decide


theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

/-! ### Parity, conjunction, disjunction -/


theorem xorAcc_at (bs : List ℕ) : ∀ (acc k : ℕ), acc < k → Below k bs →
    WF k ((xorAcc acc bs).run k).1 ∧
      ((xorAcc acc bs).run k).2 < k + ((xorAcc acc bs).run k).1.length ∧
      ∀ w, run w k ((xorAcc acc bs).run k).1 ((xorAcc acc bs).run k).2 = w acc + (bs.map w).sum := by
  induction bs with
  | nil =>
    intro acc k hacc _
    show WF k [] ∧ acc < k + 0 ∧ ∀ w, run w k [] acc = w acc + (([] : List ℕ).map w).sum
    exact ⟨fun j hj => absurd hj (by simp), by omega, fun w => by simp [run_nil]⟩
  | cons b bs ih =>
    intro acc k hacc hbs
    have hb : b < k := hbs b List.mem_cons_self
    have hbs' : Below (k + 1) bs := fun i hi => by have := hbs i (List.mem_cons_of_mem _ hi); omega
    obtain ⟨wf2, out2, val2⟩ := ih k (k + 1) (by omega) hbs'
    have e : (xorAcc acc (b :: bs)).run k =
        ([.xor acc b] ++ ((xorAcc k bs).run (k + 1)).1, ((xorAcc k bs).run (k + 1)).2) := rfl
    rw [e]
    refine ⟨WF_append (fun j hj => ?_) wf2, by simp; omega, fun w => ?_⟩
    · have hj0 : j = 0 := by simpa using hj
      subst hj0; exact ⟨by simpa using hacc, by simpa using hb⟩
    · rw [run_append]
      simp only [List.length_singleton]
      rw [val2, run_cons_self]
      have hm : (bs.map (run w k [Gt.xor acc b])) = bs.map w :=
        List.map_congr_left fun i hi => run_lt _ _ _ (by have := hbs i (List.mem_cons_of_mem _ hi); omega)
      rw [hm]
      simp [Gt.val, add_assoc]

/-- **The parity of a list of wires** (`ℓ - 1` gates for `ℓ ≥ 1` wires, one constant for none). -/
theorem comp1_xorL (ws : List ℕ) : Comp1 (xorL ws) ws (fun w => (ws.map w).sum) := by
  refine ⟨fun w w' h => by beta_reduce; rw [List.map_congr_left h], fun k hk => ?_⟩
  cases ws with
  | nil => exact comp1_cst0.2 k hk
  | cons a as =>
    obtain ⟨h1, h3, h4⟩ := xorAcc_at as a k (hk a List.mem_cons_self)
      (fun i hi => hk i (List.mem_cons_of_mem _ hi))
    refine ⟨h1, h3, fun w => ?_⟩
    show run w k ((xorAcc a as).run k).1 ((xorAcc a as).run k).2 = ((a :: as).map w).sum
    rw [h4]; simp


theorem andAcc_at (bs : List ℕ) : ∀ (acc k : ℕ), acc < k → Below k bs →
    WF k ((andAcc acc bs).run k).1 ∧
      ((andAcc acc bs).run k).2 < k + ((andAcc acc bs).run k).1.length ∧
      ∀ w, run w k ((andAcc acc bs).run k).1 ((andAcc acc bs).run k).2 = w acc * (bs.map w).prod := by
  induction bs with
  | nil =>
    intro acc k hacc _
    show WF k [] ∧ acc < k + 0 ∧ ∀ w, run w k [] acc = w acc * (([] : List ℕ).map w).prod
    exact ⟨fun j hj => absurd hj (by simp), by omega, fun w => by simp [run_nil]⟩
  | cons b bs ih =>
    intro acc k hacc hbs
    have hb : b < k := hbs b List.mem_cons_self
    have hbs' : Below (k + 1) bs := fun i hi => by have := hbs i (List.mem_cons_of_mem _ hi); omega
    obtain ⟨wf2, out2, val2⟩ := ih k (k + 1) (by omega) hbs'
    have e : (andAcc acc (b :: bs)).run k =
        ([.and acc b] ++ ((andAcc k bs).run (k + 1)).1, ((andAcc k bs).run (k + 1)).2) := rfl
    rw [e]
    refine ⟨WF_append (fun j hj => ?_) wf2, by simp; omega, fun w => ?_⟩
    · have hj0 : j = 0 := by simpa using hj
      subst hj0; exact ⟨by simpa using hacc, by simpa using hb⟩
    · rw [run_append]
      simp only [List.length_singleton]
      rw [val2, run_cons_self]
      have hm : (bs.map (run w k [Gt.and acc b])) = bs.map w :=
        List.map_congr_left fun i hi => run_lt _ _ _ (by have := hbs i (List.mem_cons_of_mem _ hi); omega)
      rw [hm]
      simp [Gt.val, mul_assoc]

/-- **The conjunction of a list of wires** (`ℓ - 1` gates for `ℓ ≥ 1` wires, one constant for none). -/
theorem comp1_andL (ws : List ℕ) : Comp1 (andL ws) ws (fun w => (ws.map w).prod) := by
  refine ⟨fun w w' h => by beta_reduce; rw [List.map_congr_left h], fun k hk => ?_⟩
  cases ws with
  | nil => exact comp1_cst1.2 k hk
  | cons a as =>
    obtain ⟨h1, h3, h4⟩ := andAcc_at as a k (hk a List.mem_cons_self)
      (fun i hi => hk i (List.mem_cons_of_mem _ hi))
    refine ⟨h1, h3, fun w => ?_⟩
    show run w k ((andAcc a as).run k).1 ((andAcc a as).run k).2 = ((a :: as).map w).prod
    rw [h4]; simp


/-- A product of bits is the indicator that all are `1`. -/
theorem prod_map_eq_ite (ws : List ℕ) (w : ℕ → ZMod 2) :
    (ws.map w).prod = if ∀ i ∈ ws, w i = 1 then 1 else 0 := by
  induction ws with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rcases zmod2_cases (w a) with h | h <;> simp [h]

/-- `∏ (1 + w i)` is the indicator that all are `0`. -/
theorem prod_one_add_eq_ite (ws : List ℕ) (w : ℕ → ZMod 2) :
    (ws.map fun i => 1 + w i).prod = if ∀ i ∈ ws, w i = 0 then 1 else 0 := by
  induction ws with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rcases zmod2_cases (w a) with h | h
    · simp [h]
    · have hn : ¬ ∀ i ∈ a :: as, w i = 0 := fun h' => by
        have := h' a List.mem_cons_self; rw [h] at this; exact one_ne_zero this
      rw [ite_eq_right hn, h]
      split_ifs <;> decide

theorem orG_run (a b k : ℕ) : (orG a b).run k = ([.and a b, .xor a b, .xor k (k + 1)], k + 2) := rfl


theorem orAcc_at (bs : List ℕ) : ∀ (acc k : ℕ), acc < k → Below k bs →
    WF k ((orAcc acc bs).run k).1 ∧
      ((orAcc acc bs).run k).2 < k + ((orAcc acc bs).run k).1.length ∧
      ∀ w, run w k ((orAcc acc bs).run k).1 ((orAcc acc bs).run k).2 =
        1 + (1 + w acc) * (bs.map fun i => 1 + w i).prod := by
  induction bs with
  | nil =>
    intro acc k hacc _
    show WF k [] ∧ acc < k + 0 ∧
      ∀ w, run w k [] acc = 1 + (1 + w acc) * (([] : List ℕ).map fun i => 1 + w i).prod
    refine ⟨fun j hj => absurd hj (by simp), by omega, fun w => ?_⟩
    simp only [run_nil, List.map_nil, List.prod_nil, mul_one]
    generalize w acc = x
    revert x; decide
  | cons b bs ih =>
    intro acc k hacc hbs
    have hb : b < k := hbs b List.mem_cons_self
    have hbs3 : Below (k + 3) bs := fun i hi => by have := hbs i (List.mem_cons_of_mem _ hi); omega
    obtain ⟨wf2, out2, val2⟩ := ih (k + 2) (k + 3) (by omega) hbs3
    have hab : Below k [acc, b] := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega
    obtain ⟨wf1, out1, val1⟩ := (comp1_orG acc b).2 k hab
    rw [orG_run] at wf1 val1
    have e : (orAcc acc (b :: bs)).run k =
        ([.and acc b, .xor acc b, .xor k (k + 1)] ++ ((orAcc (k + 2) bs).run (k + 3)).1,
          ((orAcc (k + 2) bs).run (k + 3)).2) := rfl
    rw [e]
    refine ⟨WF_append wf1 wf2, by simp; omega, fun w => ?_⟩
    rw [run_append]
    simp only [List.length_cons, List.length_nil]
    rw [val2, val1]
    beta_reduce
    have hm : (bs.map fun i => 1 + run w k [.and acc b, .xor acc b, .xor k (k + 1)] i) =
        bs.map fun i => 1 + w i :=
      List.map_congr_left fun i hi => by
        rw [run_lt _ _ _ (by have := hbs i (List.mem_cons_of_mem _ hi); omega)]
    rw [hm, List.map_cons, List.prod_cons]
    generalize (bs.map fun i => 1 + w i).prod = P
    generalize w acc = x
    generalize w b = y
    revert x y P; decide

/-- **The disjunction of a list of wires** (`3 (ℓ - 1)` gates for `ℓ ≥ 1` wires, one constant for none):
`1 + ∏ (1 + w_i)`. -/
theorem comp1_orL (ws : List ℕ) : Comp1 (orL ws) ws (fun w => 1 + (ws.map fun i => 1 + w i).prod) := by
  refine ⟨fun w w' h => by beta_reduce; rw [List.map_congr_left fun i hi => by rw [h i hi]],
    fun k hk => ?_⟩
  cases ws with
  | nil =>
    obtain ⟨h1, h2, h3⟩ := comp1_cst0.2 k hk
    refine ⟨h1, h2, fun w => ?_⟩
    show run w k (cst0.run k).1 (cst0.run k).2 = 1 + (([] : List ℕ).map fun i => 1 + w i).prod
    rw [h3]
    simp only [List.map_nil, List.prod_nil]
    decide
  | cons a as =>
    obtain ⟨h1, h3, h4⟩ := orAcc_at as a k (hk a List.mem_cons_self)
      (fun i hi => hk i (List.mem_cons_of_mem _ hi))
    refine ⟨h1, h3, fun w => ?_⟩
    show run w k ((orAcc a as).run k).1 ((orAcc a as).run k).2 = 1 + ((a :: as).map fun i => 1 + w i).prod
    rw [h4]; simp


/-- The disjunction as an indicator. -/
theorem comp1_orL' (ws : List ℕ) : Comp1 (orL ws) ws (fun w => if ∀ i ∈ ws, w i = 0 then 0 else 1) :=
  (comp1_orL ws).congr_val fun w => by
    rw [prod_one_add_eq_ite]; split_ifs <;> decide

/-- **`[no wire is set]`** (`orL` and one gate). -/
theorem comp1_norL (ws : List ℕ) : Comp1 (norL ws) ws (fun w => if ∀ i ∈ ws, w i = 0 then 1 else 0) := by
  have h := (comp1_orL' ws).bind (g := notG) (ins2 := []) (U := fun x _ => 1 + x)
    (fun _ _ _ _ => rfl) (fun r => comp1_notG r)
  rw [List.append_nil] at h
  exact h.congr_val fun w => by split_ifs <;> decide


/-! ### Selection and affine forms -/

/-- **The selection `⊕_x f_x y_x`** (`|zip|` products and their parity). -/
theorem comp1_selSum (fs ys : List ℕ) :
    Comp1 (selSum fs ys) (fs ++ ys) (fun w => ((fs.zip ys).map fun q => w q.1 * w q.2).sum) := by
  refine ⟨fun w w' h => ?_, fun k hk => ?_⟩
  · beta_reduce
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    rw [h q.1 (List.mem_append_left _ (List.of_mem_zip hq).1),
      h q.2 (List.mem_append_right _ (List.of_mem_zip hq).2)]
  · have hl : ∀ q ∈ fs.zip ys, Comp1 (andG q.1 q.2) [q.1, q.2] (fun w => w q.1 * w q.2) :=
      fun q _ => comp1_andG q.1 q.2
    have hkq : ∀ q ∈ fs.zip ys, Below k [q.1, q.2] := by
      intro q hq i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact hk _ (List.mem_append_left _ (List.of_mem_zip hq).1)
      · exact hk _ (List.mem_append_right _ (List.of_mem_zip hq).2)
    obtain ⟨wf1, -, bel1, -⟩ := Comp1.mapM (fs.zip ys) hl k hkq
    have hmap := Comp1.mapM_map (fs.zip ys) hl k hkq
    obtain ⟨wf2, out2, val2⟩ := (comp1_xorL (((fs.zip ys).mapM fun q => andG q.1 q.2).run k).2).2 _ bel1
    simp only [selSum, run_bind]
    refine ⟨WF_append wf1 wf2, by rw [List.length_append]; omega, fun w => ?_⟩
    rw [run_append, val2]
    beta_reduce
    rw [hmap w]


/-- **An affine form over `𝔽₂`**: the parity of `ws` plus the constant bit `[c₀ = 1]`. -/
theorem comp1_linL (c₀ : ℤ) (ws : List ℕ) :
    Comp1 (linL c₀ ws) ws (fun w => (if c₀ = 1 then 1 else 0) + (ws.map w).sum) := by
  by_cases hc : c₀ = 1
  · have h := (comp1_xorL ws).bind (g := notG) (ins2 := []) (U := fun x _ => 1 + x)
      (fun _ _ _ _ => rfl) (fun r => comp1_notG r)
    rw [List.append_nil] at h
    have e : linL c₀ ws = (xorL ws >>= notG) := by
      unfold linL; simp only [hc, ite_true]
    rw [e]; exact h.congr_val fun w => by simp [hc]
  · have e : linL c₀ ws = (xorL ws >>= pure) := by
      unfold linL; simp only [hc, ite_false]
    rw [e, bind_pure]; exact (comp1_xorL ws).congr_val fun w => by simp [hc]


/-! ### The compound gadgets of the decoder blocks -/

/-- `a ∧ ¬b` (`npBD`, `fnBD`): two gates. -/
theorem comp1_andNot (a b : ℕ) :
    Comp1 (do let nc ← notG b; andG a nc) [a, b] (fun w => w a * (1 + w b)) := by
  have hs1 : ∀ r, ∀ i ∈ [a, r], i ∈ [r, a] := by
    intro r i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    omega
  have h := (comp1_notG b).bind (g := fun nc => andG a nc) (ins2 := [a]) (U := fun x w => w a * x)
    (fun x w w' hw => by rw [hw a (by simp)]) (fun r => (comp1_andG a r).mono (hs1 r))
  have hs2 : ∀ i ∈ [b] ++ [a], i ∈ [a, b] := by
    intro i hi
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    omega
  exact h.mono hs2

/-- `[candidate] = [some bit of the row is set] ∧ a` (`candBD`). -/
theorem comp1_orAnd (ws : List ℕ) (a : ℕ) :
    Comp1 (do let r ← orL ws; andG r a) (ws ++ [a])
      (fun w => (if ∀ i ∈ ws, w i = 0 then 0 else 1) * w a) :=
  (comp1_orL' ws).bind (g := fun r => andG r a) (ins2 := [a]) (U := fun x w => x * w a)
    (fun x w w' hw => by rw [hw a (by simp)]) (fun r => comp1_andG r a)

/-- The double selection `f ? (g ? x : y) : z` (`nwBD`): six gates. -/
theorem comp1_mux2 (f g x y z : ℕ) :
    Comp1 (do let i ← muxG g x y; muxG f i z) [f, g, x, y, z]
      (fun w => if w f = 1 then (if w g = 1 then w x else w y) else w z) := by
  have hs1 : ∀ r, ∀ i ∈ [f, r, z], i ∈ [r, f, z] := by
    intro r i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    omega
  have h := (comp1_muxG g x y).bind (g := fun i => muxG f i z) (ins2 := [f, z])
    (U := fun u w => w z + w f * (u + w z))
    (fun u w w' hw => by rw [hw f (by simp), hw z (by simp)])
    (fun r => (comp1_muxG f r z).mono (hs1 r))
  have hs2 : ∀ i ∈ [g, x, y] ++ [f, z], i ∈ [f, g, x, y, z] := by
    intro i hi
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    omega
  refine (h.mono hs2).congr_val fun w => ?_
  rw [mux_ite, mux_ite]

/-! ## One-output blocks -/

/-- **The value of a one-output block**: the value of its gadget on the argument bits. -/
theorem Comp1.bc1_eval {b : Bld ℕ} {ins : List ℕ} {V : (ℕ → ZMod 2) → ZMod 2} (h : Comp1 b ins V)
    {args : List (ℕ × ℕ)} (hins : Below args.length ins) (v : ℕ → ℤ) :
    (bc1 args b).eval v = ((V (argW v args)).val : ℤ) := by
  simp only [bc1, YE.eval, bcVal, numW]
  rw [h.val hins]
  simp


/-- The value of an indicator bit. -/
theorem val_ite01 (P : Prop) [Decidable P] :
    (((if P then 1 else 0 : ZMod 2)).val : ℤ) = if P then 1 else 0 := by
  split_ifs <;> rfl


end YC
end Refined
end LinearQuerySynthesis
