import LinearQuerySynthesis.RandomSubcubic.BilinearEmit

/-! # Direct access to the emitted arithmetic instructions
The selector descends into only the one child interval holding an instruction.
It neither materializes a sibling's instruction list nor scans that list. It
returns a machine-checked count of the nodes visited, distinct from the cost
of the integer operations within each node. -/
namespace LinearQuerySynthesis.RandomSubcubic.BilinearEmit
open Bilinear

def unidx (k : Nat) (hk : 0 < k) : (h x : Nat) → Digits k h
  | 0, _ => ()
  | h+1, x => (⟨(x/k^h)%k, Nat.mod_lt _ hk⟩, unidx k hk h (x%k^h))

theorem idx_unidx (k : Nat) (hk : 0 < k) (h x : Nat) (hx : x<k^h) :
    idx k h (unidx k hk h x) = x := by
  induction h generalizing x with
  | zero => simp at hx; subst x; rfl
  | succ h ih =>
    have hp : 0 < k^h := Nat.pow_pos hk
    have hq : x/k^h < k := (Nat.div_lt_iff_lt_mul hp).mpr (by
      simpa only [Nat.pow_succ, Nat.mul_comm k (k^h)] using hx)
    change ((x/k^h)%k)*k^h + idx k h (unidx k hk h (x%k^h)) = x
    rw [Nat.mod_eq_of_lt hq, ih _ (Nat.mod_lt _ hp), Nat.add_comm, Nat.mod_add_div']

def xyInv (k : Nat) (hk : 0 < k) (h x : Nat) : Digits k h × Digits k h :=
  (unidx k hk h (x/k^h), unidx k hk h (x%k^h))

theorem xyInv_spec (k : Nat) (hk : 0 < k) (h x : Nat) (hx : x < cells k h) :
    xy k h (xyInv k hk h x).1 (xyInv k hk h x).2 = x := by
  have hp : 0 < k^h := Nat.pow_pos hk
  rw [xy,xyInv,idx_unidx _ _ _ _ ((Nat.div_lt_iff_lt_mul hp).mpr hx),
    idx_unidx _ _ _ _ (Nat.mod_lt _ hp),Nat.add_comm,Nat.mod_add_div']

theorem count_pos (k r h : Nat) (hk : 0 < k) : 0 < count k r h := by
  cases h with
  | zero => exact Nat.zero_lt_succ _
  | succ h =>
    have hp := Nat.mul_pos (Nat.pow_pos hk (n := h+1)) (Nat.pow_pos hk (n := h+1))
    dsimp [count,cells]; omega

/-- A line and a certified absolute address; the proof fields are erased.
The address field avoids treating access to a linear-sized list as a unit
operation of the compiler. -/
structure Selection {k r : Nat} (q : Scheme k r) (h base : Nat) (a b : Refs k h) (x : Nat) where
  line : Line
  visits : Nat
  member : line ∈ generate q h base a b
  address : line.dst = base+x
  visits_le : visits ≤ h+1

set_option maxRecDepth 12000

def selectForm {k r : Nat} (q : Scheme k r) (hk : 0 < k) (h base : Nat)
    (a b : Refs k (h+1)) (x : Nat)
    (hpre : x < 2*r*cells k h) : Selection q (h+1) base a b x := by
  let s := cells k h
  let F := 2*r*s
  let childLen := count k r h
  have hs : 0<s := Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos hk)
  have hs' : 0<2*s := by omega
  have hF : F = r*(2*s) := by dsimp [F]; ac_rfl
  let t : Fin r := ⟨x/(2*s), (Nat.div_lt_iff_lt_mul hs').mpr (hF ▸ hpre)⟩
  let pos := x%(2*s)
  have hr : pos<2*s := Nat.mod_lt _ hs'
  have haddr : pos+t.val*(2*s)=x := Nat.mod_add_div' _ _
  if hleft : pos<s then
    let ij := xyInv k hk h pos
    let g : Line := ⟨leftBase k h base t.val + xy k h ij.1 ij.2,
      .form k (q.left t) (fun i j => a (i,ij.1) (j,ij.2))⟩
    have hf : g ∈ formLines q h base a b t := List.mem_append_left _
      (in_square (tuples_mem k h ij.1) (tuples_mem k h ij.2))
    refine ⟨g,1,List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨t,List.mem_finRange _,hf⟩)),?_,by omega⟩
    have hi := xyInv_spec k hk h pos hleft
    change base+(2*t.val)*s+xy k h ij.1 ij.2 = base+x
    have hf' : 2*t.val*s = t.val*(2*s) := by ac_rfl
    change xy k h ij.1 ij.2 = pos at hi
    omega
  else
    let u := pos-s
    have hu : u<s := by dsimp [u]; omega
    let ij := xyInv k hk h u
    let g : Line := ⟨rightBase k h base t.val+xy k h ij.1 ij.2,
      .form k (q.right t) (fun i j => b (i,ij.1) (j,ij.2))⟩
    have hf : g ∈ formLines q h base a b t := List.mem_append_right _
      (in_square (tuples_mem k h ij.1) (tuples_mem k h ij.2))
    refine ⟨g,1,List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨t,List.mem_finRange _,hf⟩)),?_,by omega⟩
    have hi : xy k h ij.1 ij.2 = u := xyInv_spec k hk h u hu
    change base+(2*t.val+1)*s+xy k h ij.1 ij.2 = base+x
    rw [Nat.add_mul,Nat.one_mul]
    have hf' : 2*t.val*s = t.val*(2*s) := by ac_rfl
    dsimp [u] at hi; omega

def selectOut {k r : Nat} (q : Scheme k r) (hk : 0 < k) (h base : Nat)
    (a b : Refs k (h+1)) (x : Nat)
    (hx : x<count k r (h+1)) (hchild : ¬x<2*r*cells k h+r*count k r h) : Selection q (h+1) base a b x := by
  let s := cells k h
  let F := 2*r*s
  let childLen := count k r h
  change ¬x<F+r*childLen at hchild
  let z := x-(F+r*childLen)
  have hz : z<cells k (h+1) := by
    change x < F+r*childLen+cells k (h+1) at hx
    dsimp [z]; omega
  let ij := xyInv k hk (h+1) z
  refine ⟨outputLine q h base ij.1 ij.2,1,List.mem_append_right _
    (in_square (tuples_mem k (h+1) ij.1) (tuples_mem k (h+1) ij.2)),?_,by omega⟩
  have hi : xy k (h+1) ij.1 ij.2 = z := xyInv_spec k hk (h+1) z hz
  change base+F+r*childLen+xy k (h+1) ij.1 ij.2 = base+x
  dsimp [z] at hi; omega

def selectChild {k r : Nat} (q : Scheme k r) (hk : 0 < k) (h base : Nat)
    (a b : Refs k (h+1)) (x : Nat)
    (hpre : ¬x<2*r*cells k h) (hchild : x<2*r*cells k h+r*count k r h)
    (recur : (base' : Nat) → (a' b' : Refs k h) → (x' : Nat) → x' < count k r h →
      Selection q h base' a' b' x') : Selection q (h+1) base a b x := by
  let s := cells k h
  let F := 2*r*s
  let childLen := count k r h
  change x<F+r*childLen at hchild
  change ¬x<F at hpre
  let z := x-F
  have hz : z < r*childLen := by dsimp [z]; omega
  have hc : 0 < childLen := count_pos k r h hk
  let t : Fin r := ⟨z/childLen, (Nat.div_lt_iff_lt_mul hc).mpr hz⟩
  let sub := recur (childBase k r h base t.val)
    (fun i j => leftBase k h base t.val+xy k h i j)
    (fun i j => rightBase k h base t.val+xy k h i j)
    (z%childLen) (Nat.mod_lt _ hc)
  refine ⟨sub.line,sub.visits+1,List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨t,List.mem_finRange _,sub.member⟩)),?_,Nat.succ_le_succ sub.visits_le⟩
  have hloc := sub.address
  change sub.line.dst = base+F+t.val*childLen+z%childLen at hloc
  have haddr : z%childLen+t.val*childLen=z := Nat.mod_add_div' _ _
  dsimp [z] at *; omega

/-- Read one numbered descriptor, without walking the list of preceding lines. -/
def select {k r : Nat} (q : Scheme k r) (hk : 0 < k) :
    (h base : Nat) → (a b : Refs k h) → (x : Nat) → x < count k r h →
      Selection q h base a b x
  | 0, base, a, b, x, hx => by
    have hx0 : x=0 := by simpa [count] using hx
    exact ⟨⟨base,.mul (a () ()) (b () ())⟩,1,by simp [generate],by simp [hx0],Nat.le_refl _⟩
  | h+1, base, a, b, x, hx =>
    if hpre : x < 2*r*cells k h then selectForm q hk h base a b x hpre
    else if hchild : x < 2*r*cells k h + r*count k r h then
      selectChild q hk h base a b x hpre hchild (select q hk h)
    else selectOut q hk h base a b x hx hchild

/-- Direct access returns the actual line at the supplied offset in the
generated list. Lookup by exhaustive search is not used by the selector. -/
theorem select_exact {k r : Nat} (q : Scheme k r) (hk : 0<k) (h base : Nat)
    (a b : Refs k h) (x : Nat) (hx : x<count k r h) :
    (select q hk h base a b x hx).line =
      (generate q h base a b)[x]'(by rw [generate_length]; exact hx) := by
  let s := select q hk h base a b x hx
  let gs := generate q h base a b
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem s.member
  have hm : (gs.map Line.dst)[j]'(by simpa using hj) = base+j := by
    have keys : gs.map Line.dst = List.range' base (count k r h) := generate_codes q h base a b
    simp only [keys,List.getElem_range',Nat.one_mul]
  have hjx : j=x := by
    simp only [List.getElem_map] at hm
    change gs[j].dst = base+j at hm
    change gs[j] = s.line at he
    rw [he,s.address] at hm
    omega
  subst j
  exact he.symm

end LinearQuerySynthesis.RandomSubcubic.BilinearEmit
