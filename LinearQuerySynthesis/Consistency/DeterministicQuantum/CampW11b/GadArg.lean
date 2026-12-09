import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.Gd

/-!
# Evaluation of Boolean argument wires

The wire layouts in this file supply the values used by the field and integer gadgets.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis
namespace Refined
namespace YC

open SLC

/-! ## Numbers on wires -/

theorem numW_append (w : ℕ → ZMod 2) (xs ys : List ℕ) :
    numW w (xs ++ ys) = numW w xs + 2 ^ xs.length * numW w ys := by
  induction xs with
  | nil => simp [numW]
  | cons a as ih => simp only [List.cons_append, numW, ih, List.length_cons, pow_succ]; ring

theorem numW_eq_zero_iff (w : ℕ → ZMod 2) (ws : List ℕ) : numW w ws = 0 ↔ ∀ i ∈ ws, w i = 0 := by
  induction ws with
  | nil => simp [numW]
  | cons a as ih =>
    rw [numW, List.forall_mem_cons, ← ih, ← ZMod.val_eq_zero]
    constructor
    · intro h; omega
    · intro h; omega


/-- **Wires holding the bits of `n < 2^B` carry `n`.** -/
theorem numW_of_bits (w : ℕ → ZMod 2) (B : ℕ) : ∀ (off n : ℕ), n < 2 ^ B →
    (∀ q < B, (w (off + q)).val = n / 2 ^ q % 2) → numW w (List.range' off B) = n := by
  induction B with
  | zero => intro off n hn _; simp at hn; simp [numW, hn]
  | succ B ih =>
    intro off n hn hb
    rw [List.range'_succ, numW]
    have h0 := hb 0 (by omega)
    simp only [Nat.add_zero, pow_zero, Nat.div_one] at h0
    have hn2 : n / 2 < 2 ^ B := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hn; exact hn
    rw [ih (off + 1) (n / 2) hn2 fun q hq => by
      have := hb (q + 1) (by omega)
      rw [show off + (q + 1) = off + 1 + q by omega] at this
      rw [this, pow_succ', Nat.div_div_eq_div_mul], h0]
    omega

/-! ## Argument bits -/

/-- Bit `q` of `v` (two's complement): `⌊v / 2^q⌋ mod 2`. -/
theorem bitZ_val (v : ℤ) (q : ℕ) : ((bitZ v q).val : ℤ) = v / 2 ^ q % 2 := by
  unfold bitZ
  have h0 : 0 ≤ v / 2 ^ q % 2 := Int.emod_nonneg _ (by norm_num)
  have h1 : v / 2 ^ q % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  obtain h | h : v / 2 ^ q % 2 = 0 ∨ v / 2 ^ q % 2 = 1 := by omega
  · rw [h]; rfl
  · rw [h]; rfl

/-- Bit `q < N` of `v` is bit `q` of `v mod 2^N`. -/
theorem bitZ_val_nat (v : ℤ) {N q : ℕ} (hq : q < N) : (bitZ v q).val = (v % 2 ^ N).toNat / 2 ^ q % 2 := by
  have h1 := bitZ_val v q
  have h2 := bit_emod v hq
  exact_mod_cast h1.trans h2.symm

/-- Bit `0` of a bit `v ∈ {0, 1}` is `v`. -/
theorem bitZ_val_of01 {v : ℤ} (hv : v = 0 ∨ v = 1) : ((bitZ v 0).val : ℤ) = v := by
  rw [bitZ_val]; rcases hv with rfl | rfl <;> rfl

theorem argW_of_getElem? (v : ℕ → ℤ) {args : List (ℕ × ℕ)} {i : ℕ} {a : ℕ × ℕ} (h : args[i]? = some a) :
    argW v args i = bitZ (v a.1) a.2 := by
  simp [argW, h]


theorem argW_append_left (v : ℕ → ℤ) {A : List (ℕ × ℕ)} (B : List (ℕ × ℕ)) {i : ℕ} (hi : i < A.length) :
    argW v (A ++ B) i = argW v A i := by
  simp [argW, List.getElem?_append_left hi]

theorem argW_append_right (v : ℕ → ℤ) (A B : List (ℕ × ℕ)) (i : ℕ) :
    argW v (A ++ B) (A.length + i) = argW v B i := by
  simp [argW, List.getElem?_append_right (Nat.le_add_right _ _)]

theorem getElem?_bitsA {x B q : ℕ} (hq : q < B) : (bitsA x B)[q]? = some (x, q) := by
  simp [bitsA, hq]

theorem getElem?_varsA {k i : ℕ} {p : ℕ → ℕ} (hi : i < k) : (varsA k p)[i]? = some (p i, 0) := by
  simp [varsA, hi]

theorem argW_varsA_eval (v : ℕ → ℤ) {k i : ℕ} {p : ℕ → ℕ} (hi : i < k) :
    argW v (varsA k p) i = bitZ (v (p i)) 0 :=
  argW_of_getElem? v (getElem?_varsA hi)


/-- **The argument wires holding bits `0..B-1` of variable `x` carry `v x mod 2^B`.** -/
theorem numW_argW (v : ℕ → ℤ) {args : List (ℕ × ℕ)} {off B x : ℕ}
    (h : ∀ q < B, args[off + q]? = some (x, q)) :
    (numW (argW v args) (List.range' off B) : ℤ) = v x % 2 ^ B := by
  have hpos : (0 : ℤ) < 2 ^ B := by positivity
  have hnn : 0 ≤ v x % 2 ^ B := Int.emod_nonneg _ hpos.ne'
  have hlt : (v x % 2 ^ B).toNat < 2 ^ B := by
    have h1 := Int.emod_lt_of_pos (v x) hpos
    have h3 : ((v x % 2 ^ B).toNat : ℤ) < ((2 ^ B : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]; push_cast; exact h1
    exact_mod_cast h3
  rw [numW_of_bits (argW v args) B off _ hlt fun q hq => by
    rw [argW_of_getElem? v (h q hq)]; exact bitZ_val_nat (v x) hq]
  exact Int.toNat_of_nonneg hnn

/-- Bits `0..B-1` of `x` as the first arguments. -/
theorem numW_argW_bitsA (v : ℕ → ℤ) (x B : ℕ) (R : List (ℕ × ℕ)) :
    (numW (argW v (bitsA x B ++ R)) (List.range B) : ℤ) = v x % 2 ^ B := by
  rw [List.range_eq_range']
  exact numW_argW v fun q hq => by
    rw [Nat.zero_add, List.getElem?_append_left (by simpa [bitsA] using hq)]; exact getElem?_bitsA hq

/-- The layout `L.flatMap (bitsA (f ·) B)`: group `l` at `l B`. -/
theorem getElem?_flatMap_bitsA (f : ℕ → ℕ) (B : ℕ) (L : List ℕ) :
    ∀ {l q : ℕ} (hl : l < L.length), q < B →
      (L.flatMap fun i => bitsA (f i) B)[l * B + q]? = some (f L[l], q) := by
  induction L with
  | nil => intro l q hl; simp at hl
  | cons a L ih =>
    intro l q hl hq
    rw [List.flatMap_cons]
    cases l with
    | zero =>
      rw [List.getElem?_append_left (by simpa [bitsA] using hq)]
      simpa using getElem?_bitsA hq
    | succ l =>
      rw [List.getElem?_append_right (by simp [bitsA]; nlinarith), bitsA_length,
        show (l + 1) * B + q - B = l * B + q by rw [Nat.succ_mul]; omega]
      simpa using ih (by simpa using hl) hq

theorem flatMap_bitsA_length (f : ℕ → ℕ) (B : ℕ) (L : List ℕ) :
    (L.flatMap fun i => bitsA (f i) B).length = L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, List.length_append, ih, bitsA_length]; simp; ring

/-- **Group `l` of `A ++ L.flatMap (bitsA (f ·) B)` carries `v (f L[l]) mod 2^B`.** -/
theorem numW_argW_flatMap (v : ℕ → ℤ) (A : List (ℕ × ℕ)) (f : ℕ → ℕ) (B : ℕ) (L : List ℕ) {l off : ℕ}
    (hl : l < L.length) (hoff : off = A.length + l * B) :
    (numW (argW v (A ++ L.flatMap fun i => bitsA (f i) B)) (List.range' off B) : ℤ) = v (f L[l]) % 2 ^ B :=
  numW_argW v fun q hq => by
    rw [hoff, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact getElem?_flatMap_bitsA f B L hl hq

/-! ## Many-output gadgets -/

/-- **The gadget `b` reads `ins` and outputs `n` wires carrying the number `V`**: `V` reads only the
inputs; from every first free wire above the inputs, the gates are well formed and the outputs lie below
the last gate. -/
def CompN (b : Bld (List ℕ)) (ins : List ℕ) (n : ℕ) (V : (ℕ → ZMod 2) → ℤ) : Prop :=
  (∀ w w' : ℕ → ZMod 2, (∀ i ∈ ins, w i = w' i) → V w = V w') ∧
  ∀ k, Below k ins → WF k (b.run k).1 ∧ (b.run k).2.length = n ∧
    Below (k + (b.run k).1.length) (b.run k).2 ∧
    ∀ w, (numW (run w k (b.run k).1) (b.run k).2 : ℤ) = V w


namespace CompN

variable {b : Bld (List ℕ)} {ins : List ℕ} {n : ℕ} {V : (ℕ → ZMod 2) → ℤ}


theorem val (h : CompN b ins n V) {k : ℕ} (hk : Below k ins) (w : ℕ → ZMod 2) :
    (numW (run w k (b.run k).1) (b.run k).2 : ℤ) = V w := (h.2 k hk).2.2.2 w

theorem mono (h : CompN b ins n V) {ins' : List ℕ} (hs : ∀ i ∈ ins, i ∈ ins') : CompN b ins' n V :=
  ⟨fun w w' hw => h.1 w w' fun i hi => hw i (hs i hi), fun k hk => h.2 k fun i hi => hk i (hs i hi)⟩

theorem congr_val (h : CompN b ins n V) {V' : (ℕ → ZMod 2) → ℤ} (hV : ∀ w, V w = V' w) :
    CompN b ins n V' :=
  ⟨fun w w' hw => by rw [← hV, ← hV]; exact h.1 w w' hw, fun k hk => by
    obtain ⟨h1, h2, h3, h4⟩ := h.2 k hk; exact ⟨h1, h2, h3, fun w => by rw [h4, hV]⟩⟩


/-- **Composition**: a one-output gadget `g r` reading the outputs `r` of `b` (as the number `numW w r`)
and the wires `ins2`. -/
theorem bind1 (hb : CompN b ins n V) {g : List ℕ → Bld ℕ} {ins2 : List ℕ}
    {U : ℤ → (ℕ → ZMod 2) → ZMod 2}
    (hU : ∀ x (w w' : ℕ → ZMod 2), (∀ i ∈ ins2, w i = w' i) → U x w = U x w')
    (hg : ∀ r : List ℕ, r.length = n → Comp1 (g r) (r ++ ins2) (fun w => U (numW w r : ℤ) w)) :
    Comp1 (b >>= g) (ins ++ ins2) (fun w => U (V w) w) := by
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
    obtain ⟨wf2, out2, val2⟩ := (hg (b.run k).2 len1).2 _ hk'
    rw [run_bind]
    refine ⟨WF_append wf1 wf2, ?_, fun w => ?_⟩
    · rw [List.length_append]; omega
    · rw [run_append, val2]
      beta_reduce
      rw [val1]
      exact hU _ _ _ fun i hi => run_lt _ _ _ (hk2 i hi)

/-- **The block of a many-output gadget** has the value of its gadget on the argument bits. -/
theorem bcE_eval (h : CompN b ins n V) {args : List (ℕ × ℕ)} (hins : Below args.length ins)
    (v : ℕ → ℤ) : (bcE args b).eval v = V (argW v args) := by
  simp only [bcE, YE.eval, bcVal]
  exact h.val hins _


end CompN

/-- Bit `j` of the number on the wires `r`. -/
theorem comp1_getD (r : List ℕ) {j : ℕ} (hj : j < r.length) :
    Comp1 (pure (r.getD j 0)) r (fun w => (((numW w r : ℤ) / 2 ^ j % 2 : ℤ) : ZMod 2)) := by
  have hm : r.getD j 0 ∈ r := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  refine ((comp1_pure (r.getD j 0)).mono fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rw [hi]; exact hm).congr_val fun w => ?_
  have hb := bit_numW w r hj
  rw [← ZMod.natCast_zmod_val (w (r.getD j 0)), hb]
  rfl

/-- `[the number on the wires r is 0]`. -/
theorem comp1_norL_numW (r : List ℕ) :
    Comp1 (norL r) r (fun w => if (numW w r : ℤ) = 0 then 1 else 0) :=
  (comp1_norL r).congr_val fun w => by
    have := numW_eq_zero_iff w r
    by_cases h : ∀ i ∈ r, w i = 0
    · rw [ite_eq_left h, ite_eq_left (by exact_mod_cast this.2 h)]
    · rw [ite_eq_right h, ite_eq_right (by exact_mod_cast mt this.1 h)]

namespace CompN

variable {b : Bld (List ℕ)} {ins : List ℕ} {n : ℕ} {V : (ℕ → ZMod 2) → ℤ}

/-- **Bit `j` of the output** (`sBD`). -/
theorem getD (h : CompN b ins n V) {j : ℕ} (hj : j < n) :
    Comp1 (do let r ← b; pure (r.getD j 0)) ins (fun w => ((V w / 2 ^ j % 2 : ℤ) : ZMod 2)) := by
  have h1 := h.bind1 (g := fun r => pure (r.getD j 0)) (ins2 := [])
    (U := fun x _ => ((x / 2 ^ j % 2 : ℤ) : ZMod 2)) (fun _ _ _ _ => rfl)
    (fun r hr => by rw [List.append_nil]; exact comp1_getD r (by omega))
  rw [List.append_nil] at h1
  exact h1

/-- **The zero test of the output** (`cuBD`, `finBD`). -/
theorem norL (h : CompN b ins n V) :
    Comp1 (do let r ← b; YC.norL r) ins (fun w => if V w = 0 then 1 else 0) := by
  have h1 := h.bind1 (g := fun r => YC.norL r) (ins2 := [])
    (U := fun x _ => if x = 0 then 1 else 0) (fun _ _ _ _ => rfl)
    (fun r _ => by rw [List.append_nil]; exact comp1_norL_numW r)
  rw [List.append_nil] at h1
  exact h1

end CompN

/-! ## Gadgets with output bits -/

/-- **The gadget `b` reads `ins` and outputs `n` wires, wire `i` holding the bit `V i`.** -/
def CompL (b : Bld (List ℕ)) (ins : List ℕ) (n : ℕ) (V : ℕ → (ℕ → ZMod 2) → ZMod 2) : Prop :=
  (∀ i < n, ∀ w w' : ℕ → ZMod 2, (∀ x ∈ ins, w x = w' x) → V i w = V i w') ∧
  ∀ k, Below k ins → WF k (b.run k).1 ∧ (b.run k).2.length = n ∧
    Below (k + (b.run k).1.length) (b.run k).2 ∧
    ∀ w, ∀ i < n, run w k (b.run k).1 ((b.run k).2.getD i 0) = V i w

namespace CompL

variable {b : Bld (List ℕ)} {ins : List ℕ} {n : ℕ} {V : ℕ → (ℕ → ZMod 2) → ZMod 2}


theorem val (h : CompL b ins n V) {k : ℕ} (hk : Below k ins) (w : ℕ → ZMod 2) {i : ℕ} (hi : i < n) :
    run w k (b.run k).1 ((b.run k).2.getD i 0) = V i w := (h.2 k hk).2.2.2 w i hi


/-- **Output `i` of a shared block** has the bit `V i` on the argument bits. -/
theorem bcH_eval (h : CompL b ins n V) {args : List (ℕ × ℕ)} (hins : Below args.length ins) {i : ℕ}
    (hi : i < n) (v : ℕ → ℤ) : (bcH args b i).eval v = ((V i (argW v args)).val : ℤ) := by
  simp only [bcH, YE.eval, bcVal, numW]
  rw [h.val hins _ hi]
  simp


end CompL

/-- **A `mapM` of one-output gadgets over `List.range n`** is a gadget with output bits. -/
theorem Comp1.mapM_range {f : ℕ → Bld ℕ} {ins : ℕ → List ℕ} {V : ℕ → (ℕ → ZMod 2) → ZMod 2} {n : ℕ}
    {insAll : List ℕ} (hf : ∀ i < n, Comp1 (f i) (ins i) (V i)) (hs : ∀ i < n, ∀ x ∈ ins i, x ∈ insAll) :
    CompL ((List.range n).mapM f) insAll n V := by
  refine ⟨fun i hi w w' hw => (hf i hi).1 w w' fun x hx => hw x (hs i hi x hx), fun k hk => ?_⟩
  have hf' : ∀ x ∈ List.range n, Comp1 (f x) (ins x) (V x) := fun x hx => hf x (List.mem_range.1 hx)
  have hk' : ∀ x ∈ List.range n, Below k (ins x) := fun x hx i hi =>
    hk i (hs x (List.mem_range.1 hx) i hi)
  obtain ⟨h1, h2, h3, h4⟩ := Comp1.mapM (List.range n) hf' k hk'
  refine ⟨h1, by simpa using h2, h3, fun w i hi => ?_⟩
  rw [h4 w i (by simpa using hi)]
  simp

end YC
end Refined
end LinearQuerySynthesis
