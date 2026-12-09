import LinearQuerySynthesis.Consistency.UniformQGen.TW8.Amp3Prog

/-!
* `ev_var`, `getD_app_lt`, `getD_app_ge`: environments that are lists of naturals.
* `gP_val`: a gate template on such an environment writes `encNL _ 1` of the gates on the values.
* `gP_twin`: a gate template is a twin (work `8` per gate, literals below `4`).
* `heapAt_ext`, `heapAt_top`: the heap after a copy.
* `length_encNL1`: entries of width `4`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace Amp3T

open SLC Elem Elem.GenQ NumL IBC IBC.LP

/-- A circuit as entries, padded at `K = 1`. -/
abbrev encE (c : ECirc ℕ) : List ℤ := encNL (fun _ : Unit => (0 : ℤ)) 1 (nofCirc c : List (NOp Unit))

theorem getD_app_lt {α : Type*} {L R : List α} {i : ℕ} {d : α} (h : i < L.length) :
    (L ++ R).getD i d = L.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_ge {α : Type*} {L R : List α} {i : ℕ} {d : α} (h : L.length ≤ i) :
    (L ++ R).getD i d = R.getD (i - L.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_natCast (L : List ℕ) (i : ℕ) :
    (L.map (Nat.cast : ℕ → ℤ)).getD i 0 = ((L.getD i 0 : ℕ) : ℤ) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases L[i]? <;> rfl

theorem optCast (o : Option ℕ) : (o.map (Nat.cast : ℕ → ℤ)).getD 0 = ((o.getD 0 : ℕ) : ℤ) := by
  cases o <;> rfl

theorem ev_var (L : List ℕ) (i : ℕ) :
    Atom.ev (L.map (Nat.cast : ℕ → ℤ)) (.var i) = ((L.getD i 0 : ℕ) : ℤ) := getD_natCast L i

theorem ev_lit (env : List ℤ) (k : ℤ) : Atom.ev env (.lit k) = k := rfl

theorem ws_var {i d : ℕ} (h : i < d) : (Atom.var i).WS d := h

theorem length_gsA (gs : List (EG ℕ)) : (gsA gs).length = 4 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [gsA, List.flatMap_cons, List.length_append, ← gsA, ih, List.length_cons]
    cases g <;> simp [gA] <;> ring

/-- **A gate template on an environment of naturals.** -/
theorem gP_val (L : List ℕ) (gs : List (EG ℕ)) :
    (gsA gs).map (Atom.ev (L.map (Nat.cast : ℕ → ℤ))) =
      encE (gs.map (EG.map (fun i => L.getD i 0))) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have e : encE ((g :: gs).map (EG.map fun i => L.getD i 0)) =
        encN (fun _ : Unit => (0 : ℤ)) 1 (NOp.g (g.map fun i => L.getD i 0)) ++
          encE (gs.map (EG.map fun i => L.getD i 0)) := rfl
    rw [e, ← ih, gsA, List.flatMap_cons, List.map_append]
    congr 1
    cases g <;> simp [gA, EG.map, encN, LP.encG, Atom.ev, optCast]

theorem gA_lit (g : EG ℕ) : ∀ a ∈ gA g, (∃ i, a = .var i) ∨ ∃ c : ℤ, 0 ≤ c ∧ c ≤ 3 ∧ a = .lit c := by
  cases g <;> simp only [gA, List.mem_cons, List.not_mem_nil, or_false] <;> intro a ha <;>
    rcases ha with rfl | rfl | rfl | rfl <;>
    first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, by norm_num, by norm_num, rfl⟩

/-- **A gate template is a twin**: `8` per gate, literals below `4`. -/
theorem gP_twin (gs : List (EG ℕ)) {k Bc : ℕ} (pre : List ℤ → Mem → Prop) (hws : ∀ a ∈ gsA gs, a.WS k)
    (hBc : 2 ≤ Bc) :
    IsTwin (gP gs) k pre (fun xs _ => (gsA gs).map (Atom.ev xs)) (fun _ => 8 * gs.length)
      (fun _ => Bc) := by
  have hlit : ∀ (xs : List ℤ) (Z : ℕ), Bc ≤ Z → ∀ a ∈ gsA gs, a.Lit Z := by
    intro xs Z hZ a ha
    rw [gsA, List.mem_flatMap] at ha
    obtain ⟨g, -, hg⟩ := ha
    rcases gA_lit g a hg with ⟨i, rfl⟩ | ⟨c, hc0, hc, rfl⟩
    · trivial
    · show c.natAbs < 2 ^ Z
      have : (4 : ℕ) ≤ 2 ^ Z := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  exact (isTwin_outs (pre := pre) (B := fun _ => Bc) (gsA gs) hws hlit).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ => by rw [length_gsA]; omega) (fun _ => le_rfl)

/-! ### The heap -/

theorem heapAt_ext {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (b t : List ℤ) :
    HeapAt ⟨b, m.heap ++ t⟩ a l := by
  refine ⟨?_, fun j hj => ?_⟩
  · show a + l.length ≤ (m.heap ++ t).length
    rw [List.length_append]; have := h.1; omega
  · show (m.heap ++ t).getD (a + j) 0 = _
    rw [getD_app_lt (by have := h.1; omega)]; exact h.2 j hj

theorem heapAt_top (b h t : List ℤ) : HeapAt ⟨b, h ++ t⟩ h.length t := by
  refine ⟨by simp, fun j hj => ?_⟩
  show (h ++ t).getD (h.length + j) 0 = _
  rw [getD_app_ge (by omega), Nat.add_sub_cancel_left]

theorem heapAt_get {m : Mem} {a : ℕ} {l : List ℕ} (h : HeapAt m a (encL l)) {j : ℕ} (hj : j < l.length) :
    m.heap.getD (a + j) 0 = ((l.getD j 0 : ℕ) : ℤ) := by
  rw [h.2 j (by simpa [encL] using hj), encL, getD_natCast]

theorem heapAt_len {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) : a + l.length ≤ m.heap.length := h.1

/-! ### Entries of width four -/

theorem length_encNL1 (os : List (NOp Unit)) (hK : ∀ o ∈ os, nopTlen o ≤ 1) :
    (encNL (fun _ : Unit => (0 : ℤ)) 1 os).length = 4 * os.length := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [encNL, List.flatMap_cons, List.length_append, ← encNL,
      ih (fun o' h' => hK o' (List.mem_cons_of_mem _ h')),
      length_encN _ 1 o (hK o (List.mem_cons_self ..)), List.length_cons]
    ring

theorem encE_append (c₁ c₂ : ECirc ℕ) : encE (c₁ ++ c₂) = encE c₁ ++ encE c₂ := by
  simp [encE, encNL, nofCirc, List.flatMap_append]

theorem pow_ge {Bc Z : ℕ} (h : Bc ≤ Z) : 2 ^ Bc ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) h

end Amp3T

end GenA2

end RS

end Refined

end LinearQuerySynthesis

