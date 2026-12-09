import LinearQuerySynthesis.RandomSubcubic.Bilinear
import LinearQuerySynthesis.RandomSubcubic.Cost

/-! # Numbered scalar instructions for a shared fixed-radix product
Each node emits paired input linear forms, disjoint recursive product
intervals, then output linear forms. All arities are fixed by the scheme. -/
namespace LinearQuerySynthesis.RandomSubcubic.BilinearEmit
open Bilinear

def tuples (k : Nat) : (h : Nat) → List (Digits k h)
  | 0 => [()]
  | h+1 => (List.finRange k).flatMap fun i => (tuples k h).map fun u => (i,u)

def idx (k : Nat) : (h : Nat) → Digits k h → Nat
  | 0, _ => 0
  | h+1, (i,u) => i.val*k^h + idx k h u

def xy (k h : Nat) (i j : Digits k h) : Nat := idx k h i*k^h + idx k h j
def cells (k h : Nat) := k^h*k^h
abbrev Refs (k h : Nat) := Digits k h → Digits k h → Nat

inductive Op where
  | mul (x y : Nat)
  | dot (arity : Nat) (w : Fin arity → Int) (x : Fin arity → Nat)
  | form (side : Nat) (w : Fin side → Fin side → Int) (x : Fin side → Fin side → Nat)

def Op.eval (v : Nat → Int) : Op → Int
  | .mul i j => v i * v j
  | .dot a w x => fsum a fun t => w t * v (x t)
  | .form k w x => lin k w (fun i j => v (x i j))

def Op.preds : Op → List Nat
  | .mul i j => [i,j]
  | .dot a _ x => (List.finRange a).map x
  | .form k _ x => (List.finRange k).flatMap fun i => (List.finRange k).map (x i)

def Op.coeffs : Op → List Int
  | .mul _ _ => []
  | .dot a w _ => (List.finRange a).map w
  | .form k w _ => (List.finRange k).flatMap fun i => (List.finRange k).map (w i)

structure Line where
  dst : Nat
  op : Op

def square {α β : Type} (xs : List α) (f : α → α → β) : List β :=
  xs.flatMap fun i => xs.map (f i)

theorem len_flat {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (hm : ∀ i ∈ xs, (f i).length = m) : (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, hm x (by simp), ih (fun i hi => hm i (by simp [hi]))]
    simp [Nat.add_mul, Nat.add_comm]

theorem len_square {α β : Type} (xs : List α) (f : α → α → β) :
    (square xs f).length = xs.length * xs.length := len_flat xs _ _ (by simp)

theorem tuples_length (k h : Nat) : (tuples k h).length = k^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [tuples, len_flat _ _ (k^h) (by intro i hi; exact Eq.trans (List.length_map (f := fun u : Digits k h => (i,u))) ih), List.length_finRange, Nat.pow_succ, Nat.mul_comm]

theorem tuples_mem (k h : Nat) (i : Digits k h) : i ∈ tuples k h := by
  induction h with
  | zero => cases i; exact List.mem_cons_self
  | succ h ih =>
    obtain ⟨j,u⟩ := i
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_map.mpr ⟨u,ih u,rfl⟩⟩

theorem in_square {α β : Type} {xs : List α} {f : α → α → β} {i j : α}
    (hi : i ∈ xs) (hj : j ∈ xs) : f i j ∈ square xs f :=
  List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩

private theorem stride (i j n r : Nat) (hi : i < r) (hj : j < n) : i*n+j < r*n := by
  have hu : (i+1)*n ≤ r*n := Nat.mul_le_mul_right n hi
  rw [Nat.add_mul, Nat.one_mul] at hu
  omega

theorem idx_lt (k h : Nat) (x : Digits k h) : idx k h x < k^h := by
  induction h with
  | zero => cases x; simp [idx]
  | succ h ih =>
    obtain ⟨i,u⟩ := x
    simpa [idx, Nat.pow_succ, Nat.mul_comm (k^h) k] using stride i.val _ _ k i.isLt (ih u)

theorem xy_lt (k h : Nat) (i j : Digits k h) : xy k h i j < cells k h :=
  stride _ _ _ _ (idx_lt k h i) (idx_lt k h j)

def count (k r : Nat) : Nat → Nat
  | 0 => 1
  | h+1 => 2*r*cells k h + r*count k r h + cells k (h+1)

def leftBase (k h base t : Nat) := base + (2*t)*cells k h
def rightBase (k h base t : Nat) := base + (2*t+1)*cells k h
def childBase (k r h base t : Nat) := base + 2*r*cells k h + t*count k r h
def outBase (k r : Nat) (h base : Nat) : Nat :=
  match h with
  | 0 => base
  | j+1 => base + 2*r*cells k j + r*count k r j

def outWire (k r h base : Nat) (i j : Digits k h) := outBase k r h base + xy k h i j

def formLines {k r : Nat} (q : Scheme k r) (h base : Nat) (a b : Refs k (h+1))
    (t : Fin r) : List Line :=
  square (tuples k h) (fun u v =>
    ⟨leftBase k h base t.val + xy k h u v,
      .form k (q.left t) (fun i j => a (i,u) (j,v))⟩) ++
  square (tuples k h) (fun u v =>
    ⟨rightBase k h base t.val + xy k h u v,
      .form k (q.right t) (fun i j => b (i,u) (j,v))⟩)

def outputLine {k r : Nat} (q : Scheme k r) (h base : Nat) (i j : Digits k (h+1)) : Line :=
  ⟨outWire k r (h+1) base i j,
    .dot r (q.out i.1 j.1) (fun t => outWire k r h (childBase k r h base t.val) i.2 j.2)⟩

def generate {k r : Nat} (q : Scheme k r) :
    (h base : Nat) → Refs k h → Refs k h → List Line
  | 0, base, a, b => [⟨base, .mul (a () ()) (b () ())⟩]
  | h+1, base, a, b =>
    ((List.finRange r).flatMap (formLines q h base a b)) ++
    ((List.finRange r).flatMap (fun t => generate q h (childBase k r h base t.val)
      (fun u v => leftBase k h base t.val + xy k h u v)
      (fun u v => rightBase k h base t.val + xy k h u v))) ++
    (square (tuples k (h+1)) (outputLine q h base))

theorem generate_length {k r : Nat} (q : Scheme k r) (h base : Nat) (a b : Refs k h) :
    (generate q h base a b).length = count k r h := by
  induction h generalizing base with
  | zero => rfl
  | succ h ih =>
    simp only [generate, List.length_append, len_square, tuples_length, count]
    rw [len_flat _ _ (2*cells k h) (by simp [formLines, len_square, tuples_length, cells]; omega),
        len_flat _ _ (count k r h) (by intro t _; apply ih), List.length_finRange]
    simp [cells, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

def Models (v : Nat → Int) (ls : List Line) : Prop := ∀ l ∈ ls, v l.dst = l.op.eval v

theorem generate_correct {k r : Nat} (q : Scheme k r) (h base : Nat) (a b : Refs k h)
    (v : Nat → Int) (hv : Models v (generate q h base a b)) (i j : Digits k h) :
    v (outWire k r h base i j) =
      fast q h (fun u w => v (a u w)) (fun u w => v (b u w)) i j := by
  induction h generalizing base with
  | zero =>
    cases i; cases j
    have hEq := hv ⟨base,.mul (a () ()) (b () ())⟩ (by simp [generate])
    simpa [outWire, outBase, xy, idx, fast, Op.eval] using hEq
  | succ h ih =>
    obtain ⟨i,u⟩ := i
    obtain ⟨j,w⟩ := j
    have hOut := hv (outputLine q h base (i,u) (j,w)) (List.mem_append_right _
      (in_square (tuples_mem k (h+1) (i,u)) (tuples_mem k (h+1) (j,w))))
    change v (outWire k r (h+1) base (i,u) (j,w)) = fsum r (fun t => q.out i j t * v (outWire k r h (childBase k r h base t.val) u w)) at hOut
    rw [hOut]
    apply congrArg (fsum r)
    funext t
    apply congrArg (fun z : Int => q.out i j t * z)
    let al : Refs k h := fun u v => leftBase k h base t.val + xy k h u v
    let bl : Refs k h := fun u v => rightBase k h base t.val + xy k h u v
    have child : Models v (generate q h (childBase k r h base t.val) al bl) := by
      intro l hl
      exact hv l (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨t,List.mem_finRange _,hl⟩)))
    rw [ih _ al bl child]
    have hforms (l : Line) (hl : l ∈ formLines q h base a b t) := hv l
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨t,List.mem_finRange _,hl⟩)))
    have ha : (fun u v' => v (al u v')) = combine k h (q.left t) (fun u v' => v (a u v')) := by
      funext u v'
      exact hforms _ (List.mem_append_left _ (in_square (tuples_mem k h u) (tuples_mem k h v')))
    have hb : (fun u v' => v (bl u v')) = combine k h (q.right t) (fun u v' => v (b u v')) := by
      funext u v'
      exact hforms _ (List.mem_append_right _ (in_square (tuples_mem k h u) (tuples_mem k h v')))
    rw [ha,hb]

theorem count_slots (k r h : Nat) (hk : 1 ≤ k) : count k r h ≤ Cost.slots k r (2*r+1) 1 h := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    have hk' : 1 ≤ k*k := Nat.mul_le_mul hk hk
    have hm : cells k h ≤ cells k (h+1) := by
      have hh := Nat.mul_le_mul_left (cells k h) hk'
      simpa [cells, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hh
    have hs : (k*k)^(h+1) = cells k (h+1) := Nat.mul_pow _ _ _
    have h₁ := Nat.mul_le_mul_left (2*r) hm
    have h₂ := Nat.mul_le_mul_left r ih
    simp only [count, Cost.slots, hs, Nat.add_mul, Nat.one_mul]
    omega

theorem generate_slots {k r : Nat} (q : Scheme k r) (h base : Nat) (a b : Refs k h)
    (hk : 1 ≤ k) (hr : k*k ≤ r) :
    (generate q h base a b).length ≤ (1+(2*r+1)*h)*r^h := by
  rw [generate_length]
  exact Nat.le_trans (count_slots k r h hk) (Cost.slots_le _ _ _ _ _ hr)

theorem out_in (k r h base : Nat) (i j : Digits k h) :
    base ≤ outWire k r h base i j ∧ outWire k r h base i j < base + count k r h := by
  cases h with
  | zero => cases i; cases j; simp [outWire,outBase,xy,idx,count]
  | succ h =>
    have hxy := xy_lt k (h+1) i j
    simp only [outWire,outBase,count]
    omega

def Earlier (l : Line) := ∀ x ∈ l.op.preds, x < l.dst
def Range (base size : Nat) (l : Line) := base ≤ l.dst ∧ l.dst < base + size
def Smaller {k h : Nat} (a : Refs k h) (base : Nat) := ∀ i j, a i j < base

private theorem lift_square {α β : Type} {P : β → Prop} (xs : List α) (f : α → α → β)
    (hf : ∀ i j, P (f i j)) : ∀ y ∈ square xs f, P y := by
  intro y hy
  obtain ⟨i,_,jmem⟩ := List.mem_flatMap.mp hy
  obtain ⟨j,_,hj⟩ := List.mem_map.mp jmem
  exact hj ▸ hf i j

private theorem form_earlier {k : Nat} (ci : Fin k → Fin k → Int) (x : Fin k → Fin k → Nat)
    (d : Nat) (hx : ∀ i j, x i j < d) : Earlier ⟨d,.form k ci x⟩ := by
  intro z hz
  obtain ⟨i,_,h'⟩ := List.mem_flatMap.mp hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h'
  exact hx _ _

private theorem pairEnd (k r h base : Nat) (t : Fin r) (i j : Digits k h) :
    leftBase k h base t.val + xy k h i j < base + 2*r*cells k h ∧
    rightBase k h base t.val + xy k h i j < base + 2*r*cells k h := by
  have ht := t.isLt
  have h₁ := stride (2*t.val) _ _ (2*r) (by omega) (xy_lt k h i j)
  have h₂ := stride (2*t.val+1) _ _ (2*r) (by omega) (xy_lt k h i j)
  dsimp [leftBase,rightBase]; omega

/-- Every arithmetic predecessor is strictly earlier than its instruction.
Every destination lies in its advertised reserved interval. -/
theorem generate_topological {k r : Nat} (q : Scheme k r) (h base : Nat)
    (a b : Refs k h) (ha : Smaller a base) (hb : Smaller b base) :
    ∀ l ∈ generate q h base a b, Earlier l ∧ Range base (count k r h) l := by
  induction h generalizing base with
  | zero =>
    intro l hl
    simp only [generate, List.mem_singleton] at hl
    subst l
    constructor
    · intro x hx
      change x ∈ [a () (), b () ()] at hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with h | h
      · exact h ▸ ha () ()
      · exact h ▸ hb () ()
    · simp [Range,count]
  | succ h ih =>
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨t,_,hl⟩ := List.mem_flatMap.mp hl
        rcases List.mem_append.mp hl with hl | hl
        · apply lift_square _ _ (P := fun g => Earlier g ∧ Range base (count k r (h+1)) g) _ l hl
          intro u v
          have hlast := (pairEnd k r h base t u v).1
          constructor
          · apply form_earlier; intro i j; have := ha (i,u) (j,v); dsimp [leftBase]; omega
          · dsimp [Range,count,leftBase] at *; omega
        · apply lift_square _ _ (P := fun g => Earlier g ∧ Range base (count k r (h+1)) g) _ l hl
          intro u v
          have hlast := (pairEnd k r h base t u v).2
          constructor
          · apply form_earlier; intro i j; have := hb (i,u) (j,v); dsimp [rightBase]; omega
          · dsimp [Range,count,rightBase] at *; omega
      · obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hl
        have pre₁ (i j : Digits k h) : leftBase k h base t.val + xy k h i j <
            childBase k r h base t.val := by
          have := (pairEnd k r h base t i j).1; dsimp [childBase]; omega
        have pre₂ (i j : Digits k h) : rightBase k h base t.val + xy k h i j <
            childBase k r h base t.val := by
          have := (pairEnd k r h base t i j).2; dsimp [childBase]; omega
        obtain ⟨hOK,hlow,hhigh⟩ := ih _ _ _ pre₁ pre₂ l ht
        refine ⟨hOK, ?_⟩
        have hd := Nat.mul_le_mul_right (count k r h) t.isLt
        rw [Nat.succ_mul] at hd
        dsimp [Range,childBase,count] at *; omega
    · apply lift_square _ _ (P := fun g => Earlier g ∧ Range base (count k r (h+1)) g) _ l hl
      intro i j
      refine ⟨?_,out_in k r (h+1) base i j⟩
      intro z hz
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
      have hr := (out_in k r h (childBase k r h base t.val) i.2 j.2).2
      have hd := Nat.mul_le_mul_right (count k r h) t.isLt
      rw [Nat.succ_mul] at hd
      change outWire _ _ h _ _ _ < outBase k r (h+1) base + xy k (h+1) i j
      dsimp [outBase,childBase] at *; omega

private theorem consecutive (n s b m : Nat) :
    ((List.range' s n).flatMap (fun i => List.range' (b+i*m) m)) =
      List.range' (b+s*m) (n*m) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, List.range'_append_1, Nat.succ_mul]
    congr 1; omega

private theorem indexed_groups {α β : Type} (xs : List α) (f : α → List β)
    (d : β → Nat) (ix : α → Nat) (n b m : Nat)
    (hxs : xs.map ix = List.range' 0 n)
    (hf : ∀ i, (f i).map d = List.range' (b+ix i*m) m) :
    (xs.flatMap f).map d = List.range' b (n*m) := by
  rw [List.map_flatMap]
  calc
    _ = xs.flatMap (fun i => List.range' (b+ix i*m) m) :=
      congrArg (fun v => xs.flatMap v) (funext hf)
    _ = (xs.map ix).flatMap (fun i => List.range' (b+i*m) m) :=
      (List.flatMap_map ix (fun i => List.range' (b+i*m) m) xs).symm
    _ = _ := by rw [hxs, consecutive]; simp

private theorem fin_codes (k : Nat) : (List.finRange k).map Fin.val = List.range' 0 k := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'; simp [List.getElem_range']

private theorem remap {α : Type} (xs : List α) (f : α → Nat) (b n : Nat)
    (hf : xs.map f = List.range' 0 n) :
    xs.map (fun i => b + f i) = List.range' b n := by
  calc
    _ = (xs.map f).map (b+·) := (List.map_map).symm
    _ = _ := by rw [hf,List.map_add_range']; simp

theorem tuples_codes (k h : Nat) : (tuples k h).map (idx k h) = List.range' 0 (k^h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Nat.pow_succ, Nat.mul_comm (k^h) k]
    apply indexed_groups (List.finRange k) (fun i => (tuples k h).map fun u => (i,u)) _
      Fin.val k 0 _ (fin_codes k)
    intro i
    change ((tuples k h).map (fun u => (i,u))).map (fun z : Fin k × Digits k h => z.1.val*k^h + idx k h z.2) = _
    rw [List.map_map]
    change (tuples k h).map (fun u => i.val*k^h + idx k h u) = _
    rw [Nat.zero_add]
    exact remap (tuples k h) (idx k h) (i.val*k^h) _ ih

private theorem square_codes {α : Type} (k h b : Nat) (f : Digits k h → Digits k h → α)
    (d : α → Nat) (hf : ∀ i j, d (f i j) = b+xy k h i j) :
    (square (tuples k h) f).map d = List.range' b (cells k h) := by
  apply indexed_groups _ _ _ _ _ _ _ (tuples_codes k h)
  intro i
  rw [List.map_map]
  calc
    _ = (tuples k h).map (fun j => (b + idx k h i * k^h) + idx k h j) := by
      apply congrArg (fun g => (tuples k h).map g)
      funext j
      exact (hf i j).trans (Nat.add_assoc _ _ _).symm
    _ = _ := remap _ _ _ _ (tuples_codes k h)

private theorem form_codes {k r : Nat} (q : Scheme k r) (h base : Nat) (a b : Refs k (h+1))
    (t : Fin r) :
    (formLines q h base a b t).map Line.dst = List.range' (base+t.val*(2*cells k h)) (2*cells k h) := by
  rw [formLines, List.map_append,
    square_codes k h (leftBase k h base t.val) _ Line.dst (by intros; rfl),
    square_codes k h (rightBase k h base t.val) _ Line.dst (by intros; rfl)]
  have hr : rightBase k h base t.val = leftBase k h base t.val + cells k h := by
    simp [rightBase,leftBase,Nat.add_mul,Nat.add_assoc]
  rw [hr,List.range'_append_1]
  congr 1
  · dsimp [leftBase]; ac_rfl
  · omega

/-- The destinations are the entire interval, in ascending order, with
no aliasing. Thus the list is an ordinary straight-line program. -/
theorem generate_codes {k r : Nat} (q : Scheme k r) (h base : Nat) (a b : Refs k h) :
    (generate q h base a b).map Line.dst = List.range' base (count k r h) := by
  induction h generalizing base with
  | zero => rfl
  | succ h ih =>
    simp only [generate,List.map_append]
    rw [indexed_groups _ _ _ Fin.val _ base _ (fin_codes r) (form_codes q h base a b),
      indexed_groups _ _ _ Fin.val _ (base+2*r*cells k h) _ (fin_codes r) (by intro t; apply ih),
      square_codes k (h+1) (outBase k r (h+1) base) _ Line.dst (by intros; rfl)]
    have e : r*(2*cells k h) = 2*r*cells k h := by ac_rfl
    rw [e, List.range'_append_1]
    change _ ++ List.range' ((base+2*r*cells k h)+r*count k r h) _ = _
    rw [Nat.add_assoc base, List.range'_append_1]; rfl

theorem eval_agrees (op : Op) (v w : Nat → Int)
    (h : ∀ i ∈ op.preds, v i = w i) : op.eval v = op.eval w := by
  cases op with
  | mul i j => simp [Op.eval, h i (by simp [Op.preds]), h j (by simp [Op.preds])]
  | dot a c x =>
    apply congrArg (fsum a); funext t
    rw [h (x t) (List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩)]
  | form k c x =>
    apply congrArg (lin k c); funext i j
    exact h _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
      ⟨j,List.mem_finRange _,rfl⟩⟩)

/-- A simple executable reference interpreter for the emitted instructions.
Its functional store is a semantics, not a RAM-time implementation claim. -/
def execute : List Line → (Nat → Int) → (Nat → Int)
  | [],v => v
  | l::ls,v => execute ls (fun i => if i = l.dst then l.op.eval v else v i)

theorem execute_spec (ls : List Line) (base : Nat) (v : Nat → Int)
    (hs : ls.map Line.dst = List.range' base ls.length) (ht : ∀ l ∈ ls, Earlier l) :
    (∀ x < base, execute ls v x = v x) ∧ Models (execute ls v) ls := by
  induction ls generalizing base v with
  | nil => exact ⟨by simp [execute],by simp [Models]⟩
  | cons l ls ih =>
    change l.dst :: ls.map Line.dst = base :: List.range' (base+1) ls.length at hs
    obtain ⟨hd,hs⟩ := List.cons.inj hs
    let w : Nat → Int := fun i => if i=l.dst then l.op.eval v else v i
    obtain ⟨hlow,hmodel⟩ := ih (base+1) w hs (fun t hh => ht _ (by simp [hh]))
    change (∀ x < base, execute ls w x = v x) ∧ Models (execute ls w) (l::ls)
    have low (x : Nat) (hx : x < base) : execute ls w x = v x := by
      rw [hlow x (by omega)]; simp [w,show x ≠ l.dst by omega]
    refine ⟨low,?_⟩
    intro t hmem
    rcases List.mem_cons.mp hmem with e | e
    · subst t
      have h₁ := hlow l.dst (by omega)
      have h₂ := eval_agrees l.op (execute ls w) v (fun i hi => low i (hd ▸ ht l (by simp) i hi))
      simpa [w,h₂] using h₁
    · exact hmodel t e

/-- With input wires supplied below the output interval, executing the
actual emitted list and removing the known integer denominator returns
each entry of the ordinary matrix product. -/
theorem execute_unscale {k r : Nat} (q : Scheme k r) (cert : TensorCertificate q)
    (h base : Nat) (a b : Refs k h) (ha : Smaller a base) (hb : Smaller b base)
    (v : Nat → Int) (i j : Digits k h) :
    execute (generate q h base a b) v (outWire k r h base i j) / q.factor^h =
      mul k h (fun u z => v (a u z)) (fun u z => v (b u z)) i j := by
  let gs := generate q h base a b
  have hc : gs.map Line.dst = List.range' base gs.length := by
    dsimp [gs]; rw [generate_length, generate_codes]
  obtain ⟨hbefore,hmod⟩ := execute_spec gs base v hc
    (fun l hl => (generate_topological q h base a b ha hb l hl).1)
  have hz := generate_correct q h base a b (execute gs v) hmod i j
  change execute gs v _ / _ = _
  rw [hz]
  have haa : (fun u z => execute gs v (a u z)) = (fun u z => v (a u z)) :=
    funext fun u => funext fun z => hbefore _ (ha u z)
  have hbb : (fun u z => execute gs v (b u z)) = (fun u z => v (b u z)) :=
    funext fun u => funext fun z => hbefore _ (hb u z)
  rw [haa,hbb,unscale_eq_mul q (base_of_certificate q cert)]
