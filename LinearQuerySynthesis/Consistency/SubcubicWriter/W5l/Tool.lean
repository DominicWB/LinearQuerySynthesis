import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Defs
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-!
* `Stable.grow`: a stable precondition survives heap growth (`pushesP`).
* `matPre`, `matS`: copy a twin's (memory-free) output to the heap and continue (`IsTwin.mat`).
* `flatMap_getD_block`, `encPort_eq`, `encPort_getD`, `encPort_length`: reading port tables.
* `lt_of_size_le`: fit widths.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-! ### Heap growth -/

/-- Push the literals `t`. -/
def pushesP : List ℤ → LProg
  | [] => .skip
  | x :: t => .seq (.push (.lit x)) (pushesP t)

theorem run_pushesP (env : List ℤ) : ∀ (t : List ℤ) (m : Mem), (pushesP t).run env m = ⟨m.buf, m.heap ++ t⟩
  | [], m => by simp [pushesP, LProg.run]
  | x :: t, m => by
    simp only [pushesP, LProg.run, run_pushesP env t, Atom.ev, List.append_assoc, List.singleton_append]

theorem stable_grow {pre : List ℤ → Mem → Prop} (hS : TW5.Stable pre) {xs : List ℤ} {m : Mem}
    (h : pre xs m) (t : List ℤ) : pre xs ⟨m.buf, m.heap ++ t⟩ := by
  have := hS xs m (pushesP t) [] h
  rwa [run_pushesP] at this

theorem heapAt_grow {m : Mem} {a : ℕ} {l t : List ℤ} (h : HeapAt m a l) :
    HeapAt ⟨m.buf, m.heap ++ t⟩ a l := by
  have := TW5.heapAt_run h (pushesP t) []
  rwa [run_pushesP] at this

/-! ### Copy to the heap (memory-free outputs) -/

/-- The precondition of the body of `matS`: the caller's parameters `xs`, then the length of the copy,
the heap length after it and its address `a`. -/
def matPre (k : ℕ) (pre : List ℤ → Mem → Prop) (v : List ℤ → List ℤ) : List ℤ → Mem → Prop :=
  fun ys m => ∃ (xs : List ℤ) (a : ℕ), xs.length = k ∧
    ys = xs ++ [((v xs).length : ℤ), ((a + (v xs).length : ℕ) : ℤ), (a : ℤ)] ∧ pre xs m ∧ HeapAt m a (v xs)

theorem matPre_stable {k : ℕ} {pre : List ℤ → Mem → Prop} {v : List ℤ → List ℤ} (hS : TW5.Stable pre) :
    TW5.Stable (matPre k pre v) := by
  rintro ys m P env ⟨xs, a, hl, rfl, hp, hh⟩
  exact ⟨xs, a, hl, rfl, hS xs m P env hp, TW5.heapAt_run hh P env⟩

theorem matPre_take {k : ℕ} {pre : List ℤ → Mem → Prop} {v : List ℤ → List ℤ} {ys : List ℤ} {m : Mem}
    (h : matPre k pre v ys m) : ys.take k ++ [((v (ys.take k)).length : ℤ),
      (((ys.getD (k + 2) 0).toNat + (v (ys.take k)).length : ℕ) : ℤ), (((ys.getD (k + 2) 0).toNat : ℕ) : ℤ)] = ys ∧
      pre (ys.take k) m ∧ HeapAt m (ys.getD (k + 2) 0).toNat (v (ys.take k)) := by
  obtain ⟨xs, a, hl, rfl, hp, hh⟩ := h
  have e1 : (xs ++ [((v xs).length : ℤ), ((a + (v xs).length : ℕ) : ℤ), (a : ℤ)]).take k = xs := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e2 : (xs ++ [((v xs).length : ℤ), ((a + (v xs).length : ℕ) : ℤ), (a : ℤ)]).getD (k + 2) 0 = a := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
    simp
  rw [e1, e2]
  simp only [Int.toNat_natCast]
  exact ⟨trivial, hp, hh⟩

theorem take_of_len' {k : ℕ} {xs : List ℤ} (zs : List ℤ) (h : xs.length = k) : (xs ++ zs).take k = xs := by
  subst h; simp

/-- **Copy a memory-free output to the heap and continue.** -/
theorem matS {T body : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {v g : List ℤ → List ℤ}
    {WT BT WB BB : List ℤ → ℕ} (hS : TW5.Stable pre) (hT : IsTwin T k pre (fun xs _ => v xs) WT BT)
    (hb : IsTwin body (k + 3) (matPre k pre v) (fun ys _ => g (ys.take k)) (fun ys => WB (ys.take k))
      (fun ys => BB (ys.take k))) :
    IsTwin (matP k (shiftP T k 1) body) k pre (fun xs _ => g xs) (fun xs => 8 * WT xs + WB xs + 10)
      (fun xs => max (BT xs) (BB xs)) := by
  have h := IsTwin.mat hT hb ?_ (fun xs => 8 * WT xs + WB xs + 10) (fun xs => max (BT xs) (BB xs)) ?_ ?_
  · refine h.mono (fun _ _ _ hp => hp) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
    intro xs m hl _
    simp only [matEnv]
    rw [take_of_len' _ hl]
  · intro xs m hl hp
    obtain ⟨t, ht⟩ := run_hprefix T xs m
    refine ⟨xs, (T.run xs m).heap.length, hl, rfl, ?_, ?_⟩
    · show pre xs ⟨m.buf, (T.run xs m).heap ++ v xs⟩
      rw [ht, List.append_assoc]
      exact stable_grow hS hp _
    · refine ⟨by simp [matMem], fun j hj => ?_⟩
      simp only [matMem, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega)]
      congr 2
      omega
  · intro xs m hl hp
    simp only [matEnv]
    rw [take_of_len' _ hl]
    -- `TwinLib`'s `IsTwin.mat` charges `7 · |out|`; the output is at most the work.
    have l1 := run_len_work T xs m
    rw [hT.run xs m hl hp, List.length_append] at l1
    have l2 := hT.work xs m hl hp
    omega
  · intro xs m hl _
    simp only [matEnv]
    rw [take_of_len' _ hl]
    exact ⟨le_max_left _ _, le_max_right _ _⟩

/-! ### Reading tables -/

theorem flatMap_length_block {α : Type*} (n w : ℕ) (f : ℕ → List α) (hf : ∀ i < n, (f i).length = w) :
    ((List.range n).flatMap f).length = n * w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun i hi => hf i (by omega))]
    simp [hf n (by omega), Nat.succ_mul]

theorem flatMap_getD_block {α : Type*} (n w : ℕ) (f : ℕ → List α) (hf : ∀ i < n, (f i).length = w)
    {i j : ℕ} (hi : i < n) (hj : j < w) (d : α) :
    ((List.range n).flatMap f).getD (i * w + j) d = (f i).getD j d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    have hl := flatMap_length_block n w f (fun i hi => hf i (by omega))
    by_cases h : i < n
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; nlinarith),
        ← List.getD_eq_getElem?_getD]
      exact ih (fun i hi => hf i (by omega)) h
    · have e : i = n := by omega
      subst e
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl]; omega), hl]
      simp

theorem flatMap_finRange_val {α : Type*} (n : ℕ) (g : ℕ → List α) :
    (List.finRange n).flatMap (fun i => g i.val) = (List.range n).flatMap g := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem encPort_eq {a b : ℕ} (W : ℕ) (P : Port a b) :
    encPort W P = encL ((List.range a).flatMap fun i => (List.range b).flatMap fun j =>
      (List.range W).map fun t => ppad P 0 i j t) := by
  unfold encPort
  congr 1
  rw [← flatMap_finRange_val]
  congr 1
  funext i
  rw [← flatMap_finRange_val]
  congr 1
  funext j
  congr 1
  funext t
  simp [ppad, i.isLt, j.isLt]

theorem idx3_lt {a b W i j t : ℕ} (hi : i < a) (hj : j < b) (ht : t < W) :
    (i * b + j) * W + t < a * b * W := by
  have h1 : i * b + j + 1 ≤ a * b := by
    have : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at this; omega
  have h2 : (i * b + j + 1) * W ≤ a * b * W := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, one_mul] at h2; omega

theorem encPort_length {a b : ℕ} (W : ℕ) (P : Port a b) : (encPort W P).length = a * b * W := by
  rw [encPort_eq, encL, List.length_map, flatMap_length_block a (b * W)]
  · ring
  · intro i _
    rw [flatMap_length_block b W]
    intro j _
    simp

theorem encPort_getD {a b : ℕ} (W : ℕ) (P : Port a b) {i j t : ℕ} (hi : i < a) (hj : j < b) (ht : t < W) :
    (encPort W P).getD ((i * b + j) * W + t) 0 = ((ppad P 0 i j t : ℕ) : ℤ) := by
  rw [encPort_eq, TW5.encL_getD]
  congr 1
  have e : (i * b + j) * W + t = i * (b * W) + (j * W + t) := by ring
  have hjt : j * W + t < b * W := by
    have := idx3_lt (a := b) (b := 1) (i := j) (j := 0) hj (by omega) ht; simpa using this
  rw [e, flatMap_getD_block a (b * W) _ (fun i _ => by rw [flatMap_length_block b W]; intro j _; simp) hi
    hjt, flatMap_getD_block b W _ (fun j _ => by simp) hj ht]
  simp [ht]

theorem heap_encPort {m : Mem} {aP a b : ℕ} {W : ℕ} {P : Port a b} (h : HeapAt m aP (encPort W P))
    {i j t : ℕ} (hi : i < a) (hj : j < b) (ht : t < W) :
    m.heap.getD (aP + ((i * b + j) * W + t)) 0 = ((ppad P 0 i j t : ℕ) : ℤ) := by
  rw [h.2 _ (by rw [encPort_length]; exact idx3_lt hi hj ht), encPort_getD W P hi hj ht]

theorem heap_encPort_lt {m : Mem} {aP a b : ℕ} {W : ℕ} {P : Port a b} (h : HeapAt m aP (encPort W P))
    {i j t : ℕ} (hi : i < a) (hj : j < b) (ht : t < W) :
    aP + ((i * b + j) * W + t) < m.heap.length := by
  have := h.1
  rw [encPort_length] at this
  have := idx3_lt hi hj ht
  omega

theorem ppad_lt {a b : ℕ} {P : Port a b} {z i j t : ℕ} (hi : i < a) (hj : j < b) :
    ppad P z i j t = P ⟨i, hi⟩ ⟨j, hj⟩ t := by
  simp [ppad, hi, hj]

/-! ### Fit widths -/

theorem lt_of_size_le {x Z : ℕ} (h : x.size ≤ Z) : x < 2 ^ Z := Nat.size_le.mp h

theorem size_le_size {x y : ℕ} (h : x ≤ y) : x.size ≤ y.size := Nat.size_le_size h

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
