import LinearQuerySynthesis.Consistency.UniformQGen.TW3.UnVal

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
Preconditions stable under heap growth, value lemmas, `IsTwin.exI`, `seqK`, `leaf_call`. Split from
`UnGlue.lean` (unchanged statements) so that the leaves can import the proved `TwinLibA` instead of
`TwinIface`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem NumL

/-! ### Preconditions that survive heap growth -/

/-- A precondition on the memory that survives the growth of the heap. -/
def StableH (P : Mem → Prop) : Prop := ∀ m m' : Mem, P m → m.heap <+: m'.heap → P m'

theorem stableH_run {P : Mem → Prop} (hS : StableH P) (Q : LProg) (env : List ℤ) {m : Mem} (h : P m) :
    P (Q.run env m) := by
  obtain ⟨t, ht⟩ := run_hprefix Q env m
  exact hS m _ h ⟨t, ht.symm⟩

theorem stableH_and {P Q : Mem → Prop} (hP : StableH P) (hQ : StableH Q) :
    StableH fun m => P m ∧ Q m :=
  fun m m' h e => ⟨hP m m' h.1 e, hQ m m' h.2 e⟩

theorem stableH_const (A : Prop) : StableH fun _ => A := fun _ _ h _ => h

theorem stableH_heapAt (a : ℕ) (l : List ℤ) : StableH fun m => HeapAt m a l := by
  intro m m' h e
  obtain ⟨t, ht⟩ := e
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← ht, List.length_append]; have := h.1; omega
  · rw [← ht, getD_append_lt (by have := h.1; omega)]
    exact h.2 j hj

/-! ### Values -/

theorem tw3_encNLU_append {T : Type} (tg : T → ℤ) (l₁ l₂ : List (NOp T)) :
    encNLU tg (l₁ ++ l₂) = encNLU tg l₁ ++ encNLU tg l₂ := by
  simp [encNLU, List.flatMap_append]

theorem encNLU_nofCirc {T : Type} (tg : T → ℤ) (c : List (EG ℕ)) :
    encNLU tg (nofCirc c : List (NOp T)) = encC c := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [nofCirc, List.map_cons, encNLU, List.flatMap_cons, encC] at ih ⊢
    rw [ih]; rfl

theorem wszT_append {T : Type} (l₁ l₂ : List (NOp T)) : wszT (l₁ ++ l₂) = wszT l₁ + wszT l₂ := by
  simp [wszT, List.map_append, List.sum_append]

theorem wszT_nofCirc {T : Type} (c : List (EG ℕ)) : wszT (nofCirc c : List (NOp T)) = 3 * c.length := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [nofCirc, List.map_cons, wszT, List.map_map, List.sum_cons, List.length_cons] at ih ⊢
    rw [show (nopSz ∘ NOp.g : EG ℕ → ℕ) = fun _ => 3 from rfl] at ih ⊢
    simp only [nopSz] at ih ⊢
    omega

theorem encC_len (c : List (EG ℕ)) : (encC c).length = 3 * c.length := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [encC, List.flatMap_cons, List.length_append, length_encG, List.length_cons] at ih ⊢
    omega

theorem heapAt_append_self (b h v : List ℤ) : HeapAt ⟨b, h ++ v⟩ h.length v := by
  refine ⟨by simp, fun j hj => ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_app_len (xs ys : List ℤ) (j : ℕ) : (xs ++ ys).getD (xs.length + j) 0 = ys.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-! ### Combinators -/

/-- A family of twins with the same program, work and widths is a twin under the union of the
preconditions. -/
theorem IsTwin.exI {T : LProg} {k : ℕ} {α : Type} [Inhabited α] {pre : α → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (h : ∀ a, IsTwin T k (pre a) out W B) :
    IsTwin T k (fun xs m => ∃ a, pre a xs m) out W B where
  ws := (h default).ws
  run xs m hl hp := by obtain ⟨a, hp⟩ := hp; exact (h a).run xs m hl hp
  work xs m hl hp := by obtain ⟨a, hp⟩ := hp; exact (h a).work xs m hl hp
  fits Z xs m hl hp := by obtain ⟨a, hp⟩ := hp; exact (h a).fits Z xs m hl hp

/-- **Concatenation** under a fixed parameter list and a stable precondition. -/
theorem seqK {T₁ T₂ : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} (hQ : StableH Q) {v₁ v₂ : List ℤ}
    {w₁ w₂ : ℕ} {B : List ℤ → ℕ}
    (h₁ : IsTwin T₁ k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v₁) (fun _ => w₁) B)
    (h₂ : IsTwin T₂ k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v₂) (fun _ => w₂) B) :
    IsTwin (.seq T₁ T₂) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v₁ ++ v₂) (fun _ => w₁ + w₂) B :=
  h₁.seq h₂ fun xs _ _ hp => ⟨hp.1, stableH_run hQ T₁ xs hp.2⟩

/-- **A leaf twin, called** on arguments evaluating to its parameters. -/
theorem leaf_call {T : LProg} {k d : ℕ} {xs₀ ys₀ : List ℤ} {A : Prop} {v : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs _ => xs = ys₀ ∧ A) (fun _ _ => v) (fun _ => W) (fun _ => B))
    {args : List Atom} (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d) (hv : argVals xs₀ args = ys₀)
    {R : Mem → Prop} (hA : ∀ m, R m → A) (B' : ℕ) (hB : B ≤ B') (hlit : ∀ Z, B' ≤ Z → ∀ a ∈ args, a.Lit Z) :
    IsTwin (T.call k d args) d (fun xs m => xs = xs₀ ∧ R m) (fun _ _ => v) (fun _ => W) (fun _ => B') :=
  h.callT hk hargs (fun xs m => xs = xs₀ ∧ R m)
    (fun ys m _ hp => by obtain ⟨rfl, hr⟩ := hp; exact ⟨hv, hA m hr⟩) (fun _ => W) (fun _ => B')
    (fun _ _ _ _ => le_refl _) (fun Z _ _ _ _ hZ => ⟨le_trans hB hZ, hlit Z hZ⟩)

theorem tw3_length_le_encNLU {T : Type} (tg : T → ℤ) (os : List (NOp T)) : os.length ≤ (encNLU tg os).length := by
  induction os with
  | nil => simp
  | cons o os ih =>
    have : 1 ≤ (encNU tg o).length := by
      cases o with
      | g e => cases e <;> simp [encNU, encG]
      | look t tgt => simp [encNU]
    simp only [encNLU, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega


end LP

end IBC

end LinearQuerySynthesis
