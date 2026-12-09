import LinearQuerySynthesis.Consistency.UniformQGen.TW17.Seg
import LinearQuerySynthesis.Consistency.UniformQGen.TW17.MathB

set_option autoImplicit false

/-!
`addRC` at `m + 1 ≤ E` is the permutation circuit `permN E O w m`; TwinRC's `perm_twin` writes it
from eight tables on the heap. Here: the binds `preBs` that compute the numbers the tables need from
`[E, O, w, m]` (environment `envG`), the eight tables as segment lists (`tIn`, `tOut`, `tPF`, `tGF`,
`tOF`, `tPI`, `tGI`, `tOI`) and their values (**`tIn_val`** … **`tOI_val`**): the wire tables of
`permN`, the gate lists `encGtL (fwdG m)`, `encGtL (invG m)` and the output tables.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW17

open IBC IBC.LP IBC.LP.TW17 Elem SLC TwinRC

/-! ### The numbers -/

/-- The binds after `[E, O, w, m]` (levels `4 … 22`). -/
def preBs : List (Op × Atom × Atom) :=
  [(.add, .var 3, .lit 1), (.le, .var 4, .var 0), (.add, .var 4, .var 4), (.mul, .var 3, .lit 6),
    (.add, .var 7, .lit 7), (.mul, .var 3, .lit 7), (.add, .var 9, .lit 8), (.add, .var 1, .var 0),
    (.sub, .var 11, .var 4), (.add, .var 2, .var 3), (.add, .var 11, .var 0), (.mul, .var 3, .lit 3),
    (.add, .var 15, .lit 5), (.mul, .var 3, .lit 4), (.add, .var 17, .lit 6), (.add, .var 3, .lit 2),
    (.add, .var 15, .lit 4), (.add, .var 17, .lit 5), (.add, .var 15, .lit 3)]

/-- The environment after the binds. -/
def envG (E O w m : ℕ) : List ℤ :=
  [(E : ℤ), (O : ℤ), (w : ℤ), (m : ℤ), (m : ℤ) + 1, if (m : ℤ) + 1 ≤ (E : ℤ) then 1 else 0,
    (m : ℤ) + 1 + ((m : ℤ) + 1), (m : ℤ) * 6, (m : ℤ) * 6 + 7, (m : ℤ) * 7, (m : ℤ) * 7 + 8,
    (O : ℤ) + E, (O : ℤ) + E - ((m : ℤ) + 1), (w : ℤ) + m, (O : ℤ) + E + E, (m : ℤ) * 3,
    (m : ℤ) * 3 + 5, (m : ℤ) * 4, (m : ℤ) * 4 + 6, (m : ℤ) + 2, (m : ℤ) * 3 + 4, (m : ℤ) * 4 + 5,
    (m : ℤ) * 3 + 3]

theorem bindVals_pre (E O w m : ℕ) : bindVals preBs [(E : ℤ), O, w, m] = envG E O w m := by
  simp [bindVals, preBs, envG, Atom.ev, Op.app]

theorem length_envG (E O w m : ℕ) : (envG E O w m).length = 23 := rfl

/-! ### The tables -/

/-- The cells of one full adder `fullAdd k t b c` (`k = x_kq + 5t`, `c = k - 1`, `b = x_bq + t`). -/
def addC (kq bq : ℕ) : List Cell :=
  [.lit 3, .aff 23 0 0, .aff bq 1 0, .lit 3, .aff kq 5 0, .aff kq 5 (-1), .lit 2, .aff 23 0 0, .aff bq 1 0,
    .lit 2, .aff kq 5 0, .aff kq 5 (-1), .lit 3, .aff kq 5 2, .aff kq 5 3]

def tIn : List (Atom × List Cell) := [(.var 4, [.aff 12 1 0])]
def tOut : List (Atom × List Cell) := [(.var 4, [.aff 11 1 0])]
def tPF : List (Atom × List Cell) :=
  [(.var 4, [.aff 12 1 0]), (.lit 1, [.aff 2 0 0]), (.var 3, [.aff 13 (-1) 0]), (.var 8, [.aff 14 1 0])]
def tGF : List (Atom × List Cell) :=
  [(.var 3, [.lit 2, .aff 4 0 0, .aff 19 1 0]), (.lit 1, [.lit 0, .lit 0, .lit 0, .lit 0, .lit 0, .lit 0]),
    (.var 4, addC 20 6)]
def tOF : List (Atom × List Cell) := [(.var 4, [.aff 16 5 0])]
def tPI : List (Atom × List Cell) :=
  [(.var 4, [.aff 11 1 0]), (.lit 1, [.aff 2 0 0]), (.var 3, [.aff 13 (-1) 0]), (.var 10, [.aff 14 1 0])]
def tGI : List (Atom × List Cell) :=
  [(.var 3, [.lit 2, .aff 4 0 0, .aff 19 1 0]), (.lit 1, [.lit 0, .lit 0, .lit 0]),
    (.var 4, [.lit 1, .aff 6 1 0, .lit 0]), (.lit 1, [.lit 0, .lit 1, .lit 0]), (.var 4, addC 21 22)]
def tOI : List (Atom × List Cell) := [(.var 4, [.aff 18 5 0])]

/-! ### Reading the environment -/

theorem val_aff (E O w m : ℕ) (i : ℕ) {q : ℕ} (hq : q < 23) (c z : ℤ) :
    Cell.val 23 (envG E O w m ++ [(i : ℤ)]) (.aff q c z) = (envG E O w m).getD q 0 + c * i + z := by
  simp only [Cell.val]
  rw [getD_append_lt (by rw [length_envG]; exact hq)]
  rw [getD_snoc_len (length_envG E O w m).symm]

theorem val_ctr (E O w m : ℕ) (i : ℕ) :
    Cell.val 23 (envG E O w m ++ [(i : ℤ)]) (.aff 23 0 0) = i := by
  simp only [Cell.val]
  rw [getD_snoc_len (length_envG E O w m).symm]
  ring

theorem val_lit (d : ℕ) (ys : List ℤ) (z : ℤ) : Cell.val d ys (.lit z) = z := rfl

theorem flatMap_single {α β : Type*} (l : List α) (f : α → β) : l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl

theorem segOut_one (d : ℕ) (xs : List ℤ) (a : Atom) (c : Cell) :
    segOut d xs (a, [c]) = (List.range (a.ev xs).toNat).map fun i : ℕ => c.val d (xs ++ [(i : ℤ)]) := by
  simp only [segOut, List.map_cons, List.map_nil]
  exact flatMap_single _ _

theorem range_split4 {β : Type*} (f : ℕ → β) (a b c d : ℕ) :
    (List.range (a + b + c + d)).map f = (List.range a).map f ++ (List.range b).map (fun t => f (a + t)) ++
      (List.range c).map (fun t => f (a + b + t)) ++ (List.range d).map (fun t => f (a + b + c + t)) := by
  rw [List.range_add, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map, Function.comp_def]

/-! ### The wire tables -/

section Wires

variable (E O w m : ℕ)

theorem fN_wsW (i : ℕ) (hi : i < GradG.gW E) : fN E O (GradG.wsW E i) = O + i := by
  simp [fN, GradG.wsW, Nat.mod_eq_of_lt hi]

theorem gW_eq : GradG.gW E = 9 * E + 1 := rfl

theorem rev_getD (s n t : ℕ) (ht : t < n) : (List.range' s n).reverse.getD t 0 = s + (n - 1 - t) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse, List.getElem_range']
  simp

theorem posFN_lo (t : ℕ) (ht : t < m + 1) (hE : E - (m + 1) + t < GradG.gW E) :
    posFN E O w m t = O + (E - (m + 1) + t) := by
  simp only [posFN, GradG.posF, List.length_range', ht, ↓reduceIte]
  exact fN_wsW E O _ hE

theorem posFN_mid : posFN E O w m (m + 1) = w := by
  simp only [posFN, GradG.posF, List.length_range', lt_irrefl, ↓reduceIte]
  rfl

theorem posFN_rev (t : ℕ) (ht : t < m) : posFN E O w m (m + 1 + 1 + t) = w + m - t := by
  have h1 : ¬ (m + 1 + 1 + t < m + 1) := by omega
  have h2 : ¬ (m + 1 + 1 + t = m + 1) := by omega
  have h3 : m + 1 + 1 + t < 2 * m + 2 := by omega
  simp only [posFN, GradG.posF, List.length_range', h1, h2, h3, ↓reduceIte]
  simp only [fN, Sum.elim_inl, id]
  rw [show m + 1 + 1 + t - (m + 2) = t by omega, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_reverse, List.getElem_range']
  simp only [List.length_range']
  omega

theorem posFN_hi (t : ℕ) (ht : 2 * E + t < GradG.gW E) :
    posFN E O w m (m + 1 + 1 + m + t) = O + (2 * E + t) := by
  have h1 : ¬ (m + 1 + 1 + m + t < m + 1) := by omega
  have h2 : ¬ (m + 1 + 1 + m + t = m + 1) := by omega
  have h3 : ¬ (m + 1 + 1 + m + t < 2 * m + 2) := by omega
  simp only [posFN, GradG.posF, List.length_range', h1, h2, h3, ↓reduceIte]
  rw [show m + 1 + 1 + m + t - (2 * m + 2) = t by omega]
  exact fN_wsW E O _ ht

theorem posIN_lo (t : ℕ) (ht : t < m + 1) (hE : E + t < GradG.gW E) : posIN E O w m t = O + (E + t) := by
  simp only [posIN, GradG.posI, List.length_range', ht, ↓reduceIte]
  exact fN_wsW E O _ hE

theorem posIN_ge (n : ℕ) (hn : m + 1 ≤ n) : posIN E O w m n = posFN E O w m n := by
  have h : ¬ (n < m + 1) := by omega
  simp only [posIN, posFN, GradG.posI, List.length_range', h, ↓reduceIte]

end Wires

/-! ### The straight-line circuits as flat maps -/

theorem addSum_eq : ∀ (n k a b c : ℕ),
    addSum k (List.range' a n) (List.range' b n) c = (List.range n).map fun t => k + 1 + 5 * t
  | 0, _, _, _, _ => rfl
  | n + 1, k, a, b, c => by
    rw [range'_succ', range'_succ', addSum, addSum_eq n (k + 5) (a + 1) (b + 1) (k + 4),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply]
    omega

theorem addW_eq : ∀ (n k a b : ℕ), addW (k + 1) (List.range' a n) (List.range' b n) k =
    (List.range n).flatMap fun t => fullAdd (k + 1 + 5 * t) (a + t) (b + t) (k + 5 * t)
  | 0, _, _, _ => rfl
  | n + 1, k, a, b => by
    rw [range'_succ', range'_succ', addW, show k + 1 + 5 = k + 5 + 1 by omega, show k + 1 + 4 = k + 5 by omega,
      addW_eq n (k + 5) (a + 1) (b + 1), List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun t _ => ?_
    congr 1 <;> omega

theorem notW_eq : ∀ (n k b : ℕ), notW k (List.range' b n) = (List.range n).map fun j => Gt.not (b + j)
  | 0, _, _ => rfl
  | n + 1, k, b => by
    rw [range'_succ', notW, notW_eq n (k + 1) (b + 1), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    congr 1
    omega

theorem encGtL_append (a b : List Gt) : encGtL (a ++ b) = encGtL a ++ encGtL b := by
  simp [encGtL, List.flatMap_append]

theorem encGtL_cons (g : Gt) (b : List Gt) : encGtL (g :: b) = encGt g ++ encGtL b := by
  simp [encGtL]

theorem encGtL_map {α : Type*} (l : List α) (f : α → Gt) : encGtL (l.map f) = l.flatMap fun x => encGt (f x) := by
  simp [encGtL, List.flatMap_map]

theorem encGtL_flatMap {α : Type*} (l : List α) (f : α → List Gt) :
    encGtL (l.flatMap f) = l.flatMap fun x => encGtL (f x) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, encGtL_append, ih, List.flatMap_cons]

theorem encGtL_nil : encGtL [] = [] := rfl

theorem encGt_fullAdd (k a b c : ℕ) : encGtL (fullAdd k a b c) =
    [3, (a : ℤ), (b : ℤ), 3, (k : ℤ), (c : ℤ), 2, (a : ℤ), (b : ℤ), 2, (k : ℤ), (c : ℤ), 3, (k : ℤ) + 2,
      (k : ℤ) + 3] := by
  simp [encGtL, fullAdd, encGt]

/-- **The forward adder's gates.** -/
theorem encGtL_fwdG (m : ℕ) : encGtL (GradG.fwdG m) =
    ((List.range m).flatMap fun j : ℕ => [2, (m : ℤ) + 1, (m : ℤ) + 2 + (j : ℤ)]) ++ [0, 0, 0, 0, 0, 0] ++
      (List.range (m + 1)).flatMap fun t : ℕ => [3, (t : ℤ), 2 * (m : ℤ) + 2 + t, 3, 3 * (m : ℤ) + 4 + 5 * t,
        3 * (m : ℤ) + 3 + 5 * t, 2, (t : ℤ), 2 * (m : ℤ) + 2 + t, 2, 3 * (m : ℤ) + 4 + 5 * t,
        3 * (m : ℤ) + 3 + 5 * t, 3, 3 * (m : ℤ) + 4 + 5 * t + 2, 3 * (m : ℤ) + 4 + 5 * t + 3] := by
  rw [GradG.fwdG, GradG.nG, show 3 * m + 4 = 3 * m + 3 + 1 by omega, addW_eq]
  simp only [encGtL_append, encGtL_cons, encGtL_map, encGtL_flatMap, encGt_fullAdd, encGt, zv0,
    List.cons_append, List.nil_append, List.append_assoc]
  push_cast
  ring_nf

/-- **The inverse adder's gates.** -/
theorem encGtL_invG (m : ℕ) : encGtL (GradG.invG m) =
    ((List.range m).flatMap fun j : ℕ => [2, (m : ℤ) + 1, (m : ℤ) + 2 + (j : ℤ)]) ++ [0, 0, 0] ++
      ((List.range (m + 1)).flatMap fun j : ℕ => [1, 2 * (m : ℤ) + 2 + (j : ℤ), 0]) ++ [0, 1, 0] ++
      (List.range (m + 1)).flatMap fun t : ℕ => [3, (t : ℤ), 3 * (m : ℤ) + 3 + t, 3, 4 * (m : ℤ) + 5 + 5 * t,
        4 * (m : ℤ) + 4 + 5 * t, 2, (t : ℤ), 3 * (m : ℤ) + 3 + t, 2, 4 * (m : ℤ) + 5 + 5 * t,
        4 * (m : ℤ) + 4 + 5 * t, 3, 4 * (m : ℤ) + 5 + 5 * t + 2, 4 * (m : ℤ) + 5 + 5 * t + 3] := by
  rw [GradG.invG, GradG.nG, notW_eq, show 4 * m + 5 = 4 * m + 4 + 1 by omega, addW_eq]
  simp only [encGtL_append, encGtL_cons, encGtL_map, encGtL_flatMap, encGt_fullAdd, encGt, zv0,
    zv1, List.cons_append, List.nil_append, List.append_assoc]
  push_cast
  ring_nf

theorem fwdOut_eq (m : ℕ) : GradG.fwdOut m = (List.range (m + 1)).map fun t => 3 * m + 5 + 5 * t := by
  rw [GradG.fwdOut, show 3 * m + 4 = 3 * m + 3 + 1 by omega, addSum_eq]

theorem invOut_eq (m : ℕ) : GradG.invOut m = (List.range (m + 1)).map fun t => 4 * m + 6 + 5 * t := by
  rw [GradG.invOut, show 4 * m + 5 = 4 * m + 4 + 1 by omega, addSum_eq]

/-! ### The values of the tables -/

section Vals

variable (E O w m : ℕ)

theorem g2 : (envG E O w m).getD 2 0 = (w : ℤ) := rfl
theorem g4 : (envG E O w m).getD 4 0 = (m : ℤ) + 1 := rfl
theorem g6 : (envG E O w m).getD 6 0 = (m : ℤ) + 1 + ((m : ℤ) + 1) := rfl
theorem g11 : (envG E O w m).getD 11 0 = (O : ℤ) + E := rfl
theorem g12 : (envG E O w m).getD 12 0 = (O : ℤ) + E - ((m : ℤ) + 1) := rfl
theorem g13 : (envG E O w m).getD 13 0 = (w : ℤ) + m := rfl
theorem g14 : (envG E O w m).getD 14 0 = (O : ℤ) + E + E := rfl
theorem g16 : (envG E O w m).getD 16 0 = (m : ℤ) * 3 + 5 := rfl
theorem g18 : (envG E O w m).getD 18 0 = (m : ℤ) * 4 + 6 := rfl
theorem g19 : (envG E O w m).getD 19 0 = (m : ℤ) + 2 := rfl
theorem g20 : (envG E O w m).getD 20 0 = (m : ℤ) * 3 + 4 := rfl
theorem g21 : (envG E O w m).getD 21 0 = (m : ℤ) * 4 + 5 := rfl
theorem g22 : (envG E O w m).getD 22 0 = (m : ℤ) * 3 + 3 := rfl

theorem c1 : ((Atom.lit 1).ev (envG E O w m)).toNat = 1 := rfl
theorem c3 : ((Atom.var 3).ev (envG E O w m)).toNat = m := by
  show ((m : ℤ)).toNat = m
  omega
theorem c4 : ((Atom.var 4).ev (envG E O w m)).toNat = m + 1 := by
  show ((m : ℤ) + 1).toNat = m + 1
  omega
theorem c8 : ((Atom.var 8).ev (envG E O w m)).toNat = 6 * m + 7 := by
  show ((m : ℤ) * 6 + 7).toNat = 6 * m + 7
  omega
theorem c10 : ((Atom.var 10).ev (envG E O w m)).toNat = 7 * m + 8 := by
  show ((m : ℤ) * 7 + 8).toNat = 7 * m + 8
  omega

theorem ofFn_eq_range {α : Type*} (n : ℕ) (f : Fin n → α) (g : ℕ → α) (h : ∀ j : Fin n, f j = g j) :
    List.ofFn f = (List.range n).map g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact h ⟨i, by simpa using h1⟩

theorem tbl_eq (N : ℕ) (f : ℕ → ℕ) : tbl N f = (List.range N).map fun n => (f n : ℤ) := by
  simp [tbl, encL, List.map_map, Function.comp_def]

theorem tIn_val (hE : m + 1 ≤ E) :
    tIn.flatMap (segOut 23 (envG E O w m)) = encL (List.ofFn fun j => inWN E O m j) := by
  rw [encL, List.map_ofFn, ofFn_eq_range _ _ (fun j => (O : ℤ) + E - ((m : ℤ) + 1) + 1 * j + 0)]
  · simp only [tIn, List.flatMap_cons, List.flatMap_nil, List.append_nil, segOut_one, c4]
    refine List.map_congr_left fun i _ => ?_
    rw [val_aff E O w m i (by norm_num), g12]
  · intro j
    change ((O + (E - (m + 1)) + (j : ℕ) : ℕ) : ℤ) = _
    push_cast [Nat.cast_sub hE]
    ring

theorem tOut_val : tOut.flatMap (segOut 23 (envG E O w m)) = encL (List.ofFn fun j => outWN E O m j) := by
  rw [encL, List.map_ofFn, ofFn_eq_range _ _ (fun j => (O : ℤ) + E + 1 * j + 0)]
  · simp only [tOut, List.flatMap_cons, List.flatMap_nil, List.append_nil, segOut_one, c4]
    refine List.map_congr_left fun i _ => ?_
    rw [val_aff E O w m i (by norm_num), g11]
  · intro j
    change ((O + E + (j : ℕ) : ℕ) : ℤ) = _
    push_cast
    ring

theorem tOF_val : tOF.flatMap (segOut 23 (envG E O w m)) = encL (List.ofFn (oFN m)) := by
  rw [encL, List.map_ofFn, ofFn_eq_range _ _ (fun j => (m : ℤ) * 3 + 5 + 5 * j + 0)]
  · simp only [tOF, List.flatMap_cons, List.flatMap_nil, List.append_nil, segOut_one, c4]
    refine List.map_congr_left fun i _ => ?_
    rw [val_aff E O w m i (by norm_num), g16]
  · intro j
    simp only [oFN, Function.comp_apply, fwdOut_eq]
    rw [List.getD_eq_getElem _ _ (by have := j.2; simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    push_cast
    ring

theorem tOI_val : tOI.flatMap (segOut 23 (envG E O w m)) = encL (List.ofFn (oIN m)) := by
  rw [encL, List.map_ofFn, ofFn_eq_range _ _ (fun j => (m : ℤ) * 4 + 6 + 5 * j + 0)]
  · simp only [tOI, List.flatMap_cons, List.flatMap_nil, List.append_nil, segOut_one, c4]
    refine List.map_congr_left fun i _ => ?_
    rw [val_aff E O w m i (by norm_num), g18]
  · intro j
    simp only [oIN, Function.comp_apply, invOut_eq]
    rw [List.getD_eq_getElem _ _ (by have := j.2; simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    push_cast
    ring

theorem tPF_val (hE : m + 1 ≤ E) : tPF.flatMap (segOut 23 (envG E O w m)) = tbl (8 * m + 9) (posFN E O w m) := by
  rw [tbl_eq, show 8 * m + 9 = (m + 1) + 1 + m + (6 * m + 7) by omega, range_split4]
  simp only [tPF, List.flatMap_cons, List.flatMap_nil, List.append_nil, segOut_one, c1, c3, c4, c8,
    List.append_assoc]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [val_aff E O w m i (by norm_num), g12, posFN_lo E O w m i hi (by rw [gW_eq]; omega)]
    push_cast [Nat.cast_sub hE]
    ring
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    obtain rfl : i = 0 := by omega
    rw [val_aff E O w m 0 (by norm_num), g2, Nat.add_zero, posFN_mid]
    ring
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [val_aff E O w m i (by norm_num), g13, posFN_rev E O w m i hi]
    push_cast [show i ≤ w + m by omega]
    ring
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [val_aff E O w m i (by norm_num), g14, posFN_hi E O w m i (by rw [gW_eq]; omega)]
    push_cast
    ring

theorem tPI_val (hE : m + 1 ≤ E) : tPI.flatMap (segOut 23 (envG E O w m)) = tbl (9 * m + 10) (posIN E O w m) := by
  rw [tbl_eq, show 9 * m + 10 = (m + 1) + 1 + m + (7 * m + 8) by omega, range_split4]
  simp only [tPI, List.flatMap_cons, List.flatMap_nil, List.append_nil, segOut_one, c1, c3, c4, c10,
    List.append_assoc]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [val_aff E O w m i (by norm_num), g11, posIN_lo E O w m i hi (by rw [gW_eq]; omega)]
    push_cast
    ring
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    obtain rfl : i = 0 := by omega
    rw [val_aff E O w m 0 (by norm_num), g2, Nat.add_zero, posIN_ge E O w m _ le_rfl, posFN_mid]
    ring
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [val_aff E O w m i (by norm_num), g13, posIN_ge E O w m _ (by omega), posFN_rev E O w m i hi]
    push_cast [show i ≤ w + m by omega]
    ring
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [val_aff E O w m i (by norm_num), g14, posIN_ge E O w m _ (by omega),
      posFN_hi E O w m i (by rw [gW_eq]; omega)]
    push_cast
    ring

theorem tGF_val : tGF.flatMap (segOut 23 (envG E O w m)) = encGtL (GradG.fwdG m) := by
  rw [encGtL_fwdG]
  simp only [tGF, addC, segOut, List.flatMap_cons, List.flatMap_nil, List.append_nil, c1, c3, c4,
    List.map_cons, List.map_nil, val_lit, val_ctr, val_aff E O w m _ (show 4 < 23 by norm_num),
    val_aff E O w m _ (show 19 < 23 by norm_num), val_aff E O w m _ (show 6 < 23 by norm_num),
    val_aff E O w m _ (show 20 < 23 by norm_num), g4, g6, g19, g20, List.append_assoc, List.range_one]
  ring_nf

theorem tGI_val : tGI.flatMap (segOut 23 (envG E O w m)) = encGtL (GradG.invG m) := by
  rw [encGtL_invG]
  simp only [tGI, addC, segOut, List.flatMap_cons, List.flatMap_nil, List.append_nil, c1, c3, c4,
    List.map_cons, List.map_nil, val_lit, val_ctr, val_aff E O w m _ (show 4 < 23 by norm_num),
    val_aff E O w m _ (show 19 < 23 by norm_num), val_aff E O w m _ (show 6 < 23 by norm_num),
    val_aff E O w m _ (show 21 < 23 by norm_num), val_aff E O w m _ (show 22 < 23 by norm_num),
    g4, g6, g19, g21, g22, List.append_assoc, List.range_one]
  ring_nf

end Vals

end TW17

end GenA2

end RS

end Refined

end LinearQuerySynthesis
