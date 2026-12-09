import LinearQuerySynthesis.RandomSubcubic.BilinearEmit
/-! # Bit lengths on the wires of the emitted integer program -/
namespace LinearQuerySynthesis.RandomSubcubic.BilinearEmit
open Bilinear

theorem isum_abs {α : Type} (xs : List α) (f : α → Int) (b : Nat)
    (hf : ∀ i ∈ xs, (f i).natAbs ≤ b) : (isum xs f).natAbs ≤ xs.length*b := by
  induction xs with
  | nil => simp [isum]
  | cons i xs ih =>
    have h₁ := hf i (by simp)
    have h₂ := ih (fun j hj => hf j (by simp [hj]))
    simpa only [isum,List.length_cons,Nat.succ_mul,Nat.add_comm] using
      Nat.le_trans (Int.natAbs_add_le (f i) (isum xs f)) (Nat.add_le_add h₁ h₂)

theorem fsum_abs (s : Nat) (f : Fin s → Int) (b : Nat)
    (hf : ∀ i, (f i).natAbs ≤ b) : (fsum s f).natAbs ≤ s*b := by
  simpa [fsum] using isum_abs (List.finRange s) f b (fun i _ => hf i)

theorem lin_abs (k : Nat) (w x : Fin k → Fin k → Int) (C B m : Nat)
    (hc : ∀ i j, (w i j).natAbs ≤ C) (hx : ∀ i j, (x i j).natAbs ≤ B)
    (hm : k*k*C ≤ m) : (lin k w x).natAbs ≤ B*m := by
  calc
    _ ≤ k*(k*(C*B)) := fsum_abs k _ _ (fun i => fsum_abs k _ _ (fun j => by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hc i j) (hx i j)))
    _ = B*(k*k*C) := by ac_rfl
    _ ≤ B*m := Nat.mul_le_mul_left B hm

theorem dot_abs (r : Nat) (w x : Fin r → Int) (C B m : Nat)
    (hc : ∀ t, (w t).natAbs ≤ C) (hx : ∀ t, (x t).natAbs ≤ B)
    (hm : r*C ≤ m) : (fsum r (fun t => w t*x t)).natAbs ≤ B*m := by
  calc
    _ ≤ r*(C*B) := fsum_abs r _ _ (fun t => by rw [Int.natAbs_mul];exact Nat.mul_le_mul (hc t) (hx t))
    _ = B*(r*C) := by ac_rfl
    _ ≤ B*m := Nat.mul_le_mul_left B hm

def cap (m : Nat) : Nat → Nat → Nat
  | 0,B => B*B
  | h+1,B => cap m h (B*m)*m

theorem cap_eq (m h B : Nat) : cap m h B = Cost.magnitude m h B := by
  induction h generalizing B with
  | zero => simp [cap,Cost.magnitude,Cost.grow_eq]
  | succ h ih => simp [cap,ih,Cost.magnitude,Cost.grow_eq,Nat.pow_succ,Nat.mul_assoc,
      Nat.mul_left_comm,Nat.mul_comm]

theorem cap_ge (m h B : Nat) (hm : 1 ≤ m) (hb : 1 ≤ B) : B ≤ cap m h B := by
  induction h generalizing B with
  | zero => simpa [cap] using Nat.mul_le_mul_left B hb
  | succ h ih =>
    have hpm : 1 ≤ B*m := Nat.mul_le_mul hb hm
    have h₁ := ih (B*m) hpm
    have h₂ := Nat.mul_le_mul_left B hm
    have h₃ := Nat.mul_le_mul_left (cap m h (B*m)) hm
    simp only [Nat.mul_one] at h₂ h₃
    change B ≤ cap m h (B*m)*m
    omega

structure CoeffBound {k r : Nat} (q : Scheme k r) (C m : Nat) : Prop where
  left : ∀ t i j, (q.left t i j).natAbs ≤ C
  right : ∀ t i j, (q.right t i j).natAbs ≤ C
  out : ∀ i j t, (q.out i j t).natAbs ≤ C
  inputs : k*k*C ≤ m
  outputs : r*C ≤ m

theorem out_mem {k r : Nat} (q : Scheme k r) (h base : Nat) (a b : Refs k h)
    (i j : Digits k h) : ∃ g ∈ generate q h base a b, g.dst = outWire k r h base i j := by
  apply List.mem_map.mp
  rw [generate_codes,List.mem_range']
  have ⟨lo,hi⟩ := out_in k r h base i j
  exact ⟨outWire k r h base i j - base, by omega, by omega⟩

private theorem apply_square {α β : Type} (xs : List α) (f : α → α → β) (P : β → Prop)
    (hp : ∀ i j, P (f i j)) : ∀ g ∈ square xs f, P g := by
  intro g hg
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact hp i j

/-- Bounds every input-combination, leaf product, recursive product and
output-combination wire, including those not read by the final output. -/
theorem model_width {k r : Nat} (q : Scheme k r) (h base B C m : Nat)
    (hc : CoeffBound q C m) (hp : 1 ≤ m) (hb : 1 ≤ B) (a b : Refs k h) (v : Nat → Int)
    (hv : Models v (generate q h base a b))
    (ha : ∀ i j, (v (a i j)).natAbs ≤ B) (hb' : ∀ i j, (v (b i j)).natAbs ≤ B) :
    ∀ g ∈ generate q h base a b, (v g.dst).natAbs ≤ cap m h B := by
  induction h generalizing base B with
  | zero =>
    intro g hg
    rw [hv g hg]
    simp only [generate,List.mem_singleton] at hg
    subst g
    change (v (a () ()) * v (b () ())).natAbs ≤ B*B
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (ha _ _) (hb' _ _)
  | succ h ih =>
    let capChild := cap m h (B*m)
    have hc1 : 1 ≤ B*m := Nat.mul_le_mul hb hp
    have hc2 : B*m ≤ capChild := cap_ge m h _ hp hc1
    have hc3 : capChild ≤ cap m (h+1) B := by
      simpa only [Nat.mul_one,cap] using Nat.mul_le_mul_left capChild hp
    let LA (t : Fin r) : Refs k h := fun i j => leftBase k h base t.val + xy k h i j
    let RB (t : Fin r) : Refs k h := fun i j => rightBase k h base t.val + xy k h i j
    have formMod (t : Fin r) (g : Line) (hg : g ∈ formLines q h base a b t) := hv g
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨t,List.mem_finRange _,hg⟩)))
    have lBound (t : Fin r) (i j : Digits k h) : (v (LA t i j)).natAbs ≤ B*m := by
      have hh := formMod t _ (List.mem_append_left _ (in_square (tuples_mem k h i) (tuples_mem k h j)))
      change v (LA t i j) = lin k _ _ at hh
      rw [hh]
      apply lin_abs k _ _ C B m (hc.left t) _ hc.inputs
      exact fun i' j' => ha _ _
    have rBound (t : Fin r) (i j : Digits k h) : (v (RB t i j)).natAbs ≤ B*m := by
      have hh := formMod t _ (List.mem_append_right _ (in_square (tuples_mem k h i) (tuples_mem k h j)))
      change v (RB t i j) = lin k _ _ at hh
      rw [hh]
      apply lin_abs k _ _ C B m (hc.right t) _ hc.inputs
      exact fun i' j' => hb' _ _
    let child (t : Fin r) := generate q h (childBase k r h base t.val) (LA t) (RB t)
    have cw (t : Fin r) : ∀ g ∈ child t, (v g.dst).natAbs ≤ capChild := by
      apply ih _ _ hc1 (LA t) (RB t) _ (lBound t) (rBound t)
      intro g hg
      exact hv g (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨t,List.mem_finRange _,hg⟩)))
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · rcases List.mem_append.mp hg with hg|hg
      · obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hg
        rcases List.mem_append.mp ht with ht|ht
        · exact apply_square _ _ (fun g => (v (Line.dst g)).natAbs ≤ _) (fun i j =>
            Nat.le_trans (lBound t i j) (Nat.le_trans hc2 hc3)) g ht
        · exact apply_square _ _ (fun g => (v (Line.dst g)).natAbs ≤ _) (fun i j =>
            Nat.le_trans (rBound t i j) (Nat.le_trans hc2 hc3)) g ht
      · obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hg
        exact Nat.le_trans (cw t g ht) hc3
    · apply apply_square _ _ (fun g => (v (Line.dst g)).natAbs ≤ _) _ g hg
      intro i j
      have hout := hv (outputLine q h base i j) (List.mem_append_right _
        (in_square (tuples_mem k (h+1) i) (tuples_mem k (h+1) j)))
      rw [hout]
      apply dot_abs r _ _ C capChild m (hc.out i.1 j.1) _ hc.outputs
      intro t
      obtain ⟨line,hl,he⟩ := out_mem q h (childBase k r h base t.val) (LA t) (RB t) i.2 j.2
      simpa only [← he] using cw t line hl

/-- The linear bit budget applies to every wire after direct evaluation; no
hypothesis about the values on internal wires of the arithmetic DAG remains. -/
theorem execute_bits {k r : Nat} (q : Scheme k r) (h base w C m s : Nat)
    (hc : CoeffBound q C m) (hm : 1 ≤ m) (hs : m ≤ 2^s)
    (a b : Refs k h) (ha : Smaller a base) (hb : Smaller b base) (v : Nat → Int)
    (hva : ∀ i j, (v (a i j)).natAbs ≤ 2^w) (hvb : ∀ i j, (v (b i j)).natAbs ≤ 2^w) :
    ∀ g ∈ generate q h base a b, (execute (generate q h base a b) v g.dst).natAbs ≤
      2^(2*w+3*s*h) := by
  let gs := generate q h base a b
  have codes : gs.map Line.dst = List.range' base gs.length := by
    dsimp [gs]; rw [generate_length, generate_codes]
  obtain ⟨lo,hv⟩ := execute_spec gs base v codes
    (fun l hl => (generate_topological q h base a b ha hb l hl).1)
  have wpos : 1 ≤ 2^w := Nat.one_le_pow _ _ (by decide)
  have incA (i j : Digits k h) : (execute gs v (a i j)).natAbs ≤ 2^w := by
    rw [lo _ (ha i j)]; exact hva _ _
  have incB (i j : Digits k h) : (execute gs v (b i j)).natAbs ≤ 2^w := by
    rw [lo _ (hb i j)]; exact hvb _ _
  intro g hg
  have bound := model_width q h base (2^w) C m hc hm wpos a b (execute gs v) hv incA incB g hg
  rw [cap_eq] at bound
  exact Nat.le_trans bound (Cost.magnitude_bits m h w s hs)

private theorem finite_bound {α : Type} (xs : List α) (f : α → Nat) :
    ∃ m : Nat, ∀ x ∈ xs, f x ≤ m := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨max (f x) c, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with eq | tail
    · subst u; exact Nat.le_max_left _ _
    · exact Nat.le_trans (hc _ tail) (Nat.le_max_right _ _)

private theorem bound3 (t i j : Nat) (f : Fin t → Fin i → Fin j → Int) :
    ∃ c : Nat, ∀ x y z, (f x y z).natAbs ≤ c := by
  let triples := (List.finRange t).flatMap (fun x =>
     (List.finRange i).flatMap (fun y => (List.finRange j).map (fun z => (x,y,z))))
  obtain ⟨c,hc⟩ := finite_bound triples (fun a => (f a.1 a.2.1 a.2.2).natAbs)
  refine ⟨c,fun x y z => hc (x,y,z) ?_⟩
  exact List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨y,List.mem_finRange _,List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩⟩⟩

/-- Every finite rational scheme after clearing denominators admits such
size-independent constants, including at rank zero or side zero. -/
theorem exists_coeff_bound {k r : Nat} (q : Scheme k r) :
    ∃ C m s : Nat, CoeffBound q C m ∧ 1 ≤ m ∧ m ≤ 2^s := by
  obtain ⟨cl,hl⟩ := bound3 _ _ _ q.left
  obtain ⟨cr,hr⟩ := bound3 _ _ _ q.right
  obtain ⟨co,ho⟩ := bound3 _ _ _ q.out
  let C := cl+cr+co
  let m := 1+k*k*C+r*C
  refine ⟨C,m,m,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro t i j; have := hl t i j; dsimp [C]; omega
  · intro t i j; have := hr t i j; dsimp [C]; omega
  · intro i j t; have := ho i j t; dsimp [C]; omega
  · dsimp [m]; omega
  · dsimp [m]; omega
  · dsimp [m]; omega
  · exact Nat.le_of_lt (Nat.lt_two_pow_self (n := m))

/-- Uniform bound on the complete allocated word store, assuming the
incoming interval represents w-bit-magnitude signed integers. -/
theorem execute_bits_total {k r : Nat} (q : Scheme k r) (h base w C m s : Nat)
    (hc : CoeffBound q C m) (hm : 1 ≤ m) (hs : m ≤ 2^s)
    (a b : Refs k h) (ha : Smaller a base) (hb : Smaller b base) (v : Nat → Int)
    (hinput : ∀ i < base, (v i).natAbs ≤ 2^w) (i : Nat) (hi : i < base+count k r h) :
    (execute (generate q h base a b) v i).natAbs ≤ 2^(2*w+3*s*h) := by
  let gs := generate q h base a b
  have codes : gs.map Line.dst = List.range' base gs.length := by
    dsimp [gs]; rw [generate_length, generate_codes]
  by_cases hlow : i < base
  · have lo := (execute_spec gs base v codes
      (fun l hl => (generate_topological q h base a b ha hb l hl).1)).1 i hlow
    change (execute gs v i).natAbs ≤ _
    rw [lo]
    exact Nat.le_trans (hinput i hlow) (Nat.pow_le_pow_right (by decide) (by omega))
  · have hmem : i ∈ gs.map Line.dst := by
      dsimp [gs]; rw [generate_codes, List.mem_range']
      exact ⟨i-base, by omega, by omega⟩
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hmem
    exact execute_bits q h base w C m s hc hm hs a b ha hb v
      (fun u z => hinput _ (ha u z)) (fun u z => hinput _ (hb u z)) g hg

end LinearQuerySynthesis.RandomSubcubic.BilinearEmit
