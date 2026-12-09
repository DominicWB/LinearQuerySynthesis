import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalRows.TwinRC.Iface
set_option autoImplicit false

/-! # A kit for twins with fixed parameters -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aeK

/-!  ### Preconditions that survive heap growth -/

/-- A precondition on the memory that survives the growth of the heap. -/
def StableH (P : Mem → Prop) : Prop := ∀ m m' : Mem, P m → m.heap <+: m'.heap → P m'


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

theorem heapAt_append_self (b h v : List ℤ) : HeapAt ⟨b, h ++ v⟩ h.length v := by
  refine ⟨by simp, fun j hj => ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-! ### Combinators with fixed parameters -/

theorem exI {T : LProg} {k : ℕ} {α : Type} [Inhabited α] {pre : α → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (h : ∀ a, IsTwin T k (pre a) out W B) :
    IsTwin T k (fun xs m => ∃ a, pre a xs m) out W B where
  ws := (h default).ws
  run xs m hl hp := by obtain ⟨a, hp⟩ := hp; exact (h a).run xs m hl hp
  work xs m hl hp := by obtain ⟨a, hp⟩ := hp; exact (h a).work xs m hl hp
  fits Z xs m hl hp := by obtain ⟨a, hp⟩ := hp; exact (h a).fits Z xs m hl hp


/-- **A twin, called** on arguments evaluating to its parameters. -/
theorem callP {T : LProg} {k d : ℕ} {ys₀ : List ℤ} {A : Mem → Prop} {v : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs m => xs = ys₀ ∧ A m) (fun _ _ => v) (fun _ => W) (fun _ => B))
    {args : List Atom} (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d) {P : List ℤ → Prop}
    (hv : ∀ xs, P xs → argVals xs args = ys₀) {R : Mem → Prop} (hA : ∀ m, R m → A m) (B' : ℕ)
    (hB : B ≤ B') (hlit : ∀ Z, B' ≤ Z → ∀ a ∈ args, a.Lit Z) :
    IsTwin (T.call k d args) d (fun xs m => P xs ∧ R m) (fun _ _ => v) (fun _ => W) (fun _ => B') :=
  h.callT hk hargs (fun xs m => P xs ∧ R m)
    (fun ys m _ hp => ⟨hv ys hp.1, hA m hp.2⟩) (fun _ => W) (fun _ => B')
    (fun _ _ _ _ => le_refl _) (fun Z _ _ _ _ hZ => ⟨le_trans hB hZ, hlit Z hZ⟩)

/-- A twin whose precondition reads only its parameters. -/
theorem pureT {T : LProg} {k : ℕ} {ys₀ v : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs _ => xs = ys₀) (fun _ _ => v) (fun _ => W) (fun _ => B)) :
    IsTwin T k (fun xs (_ : Mem) => xs = ys₀ ∧ True) (fun _ _ => v) (fun _ => W) (fun _ => B) :=
  h.mono (fun _ _ _ h => h.1) (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => le_refl _)

/-- **Count** the output of `p`, then continue with its length (fixed parameters). -/
theorem count_K {p body : LProg} {k : ℕ} {xs₀ xs₁ : List ℤ} {Q : Mem → Prop} (hQ : StableH Q)
    {v u : List ℤ} {Wp Wb B : ℕ}
    (hp : IsTwin p (k + 1) (fun ys m => (∃ t : ℤ, ys = xs₀ ++ [t]) ∧ Q m) (fun _ _ => v) (fun _ => Wp)
      (fun _ => B))
    (hnext : xs₀ ++ [(v.length : ℤ)] = xs₁)
    (hb : IsTwin body (k + 1) (fun ys m => ys = xs₁ ∧ Q m) (fun _ _ => u) (fun _ => Wb) (fun _ => B)) :
    IsTwin (.count p body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 4 + Wp + Wb)
      (fun _ => B) := by
  refine IsTwin.count hp hb ?_ ?_ _ _ ?_ ?_
  · rintro xs m _ ⟨rfl, hq⟩; exact ⟨⟨_, rfl⟩, hq⟩
  · rintro xs m _ ⟨rfl, hq⟩
    refine ⟨hnext, ?_⟩
    obtain ⟨t, ht⟩ := run_hprefix p (xs ++ [(m.buf.length : ℤ)]) m
    exact hQ m _ hq ⟨t, ht.symm⟩
  · intro _ _ _ _; exact le_refl _
  · intro _ _ _ _; exact ⟨le_refl _, le_refl _⟩

/-- **Copy a twin's output to the heap, then continue** (fixed parameters). -/
theorem mat_K {TR body : LProg} {k : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = k) {Q : Mem → Prop}
    (hQ : StableH Q) {v u : List ℤ} {WR Wb B : ℕ} (xs₁ : ℕ → List ℤ)
    (hR : IsTwin TR k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v) (fun _ => WR) (fun _ => B))
    (hnext : ∀ h : ℕ, xs₀ ++ [(v.length : ℤ), ((h + v.length : ℕ) : ℤ), (h : ℤ)] = xs₁ h)
    (hb : ∀ h : ℕ, IsTwin body (k + 3)
      (fun ys m => ys = xs₁ h ∧ Q m ∧ HeapAt m h v) (fun _ _ => u) (fun _ => Wb) (fun _ => B)) :
    IsTwin (matP k (shiftP TR k 1) body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u)
      (fun _ => 8 * WR + Wb + 10) (fun _ => B) := by
  have hb' := exI (α := ℕ) hb
  refine (IsTwin.mat hR hb' ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => le_refl _)
  · rintro xs m _ ⟨rfl, hq⟩
    refine ⟨(TR.run xs m).heap.length, ?_, ?_, heapAt_append_self _ _ _⟩
    · rw [← hnext]; rfl
    obtain ⟨t, ht⟩ := run_hprefix TR xs m
    exact hQ m _ hq ⟨t ++ v, by simp [matMem, ht]⟩
  · intro xs m hl hp
    have e := hR.run xs m hl hp
    have w := hR.work xs m hl hp
    have l1 := run_len_work TR xs m
    rw [e, List.length_append] at l1
    have : v.length ≤ WR := by omega
    omega
  · intro _ _ _ _
    exact ⟨le_refl _, le_refl _⟩

/-- **One bound value**, known in advance (fixed parameters). -/
theorem bind_K {body : LProg} {k : ℕ} {xs₀ xs₁ : List ℤ} {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} (o : Op) {a b : Atom} (ha : a.WS k) (hb : b.WS k) {x : ℤ}
    (hx : o.app (a.ev xs₀) (b.ev xs₀) = x)
    (hxB : ∀ Z, B ≤ Z → x.natAbs < 2 ^ Z) (hnext : xs₀ ++ [x] = xs₁)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₁ ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) :
    IsTwin (.bind o a b body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 1 + Wb)
      (fun _ => B) := by
  refine (hbody.bind o ha hb ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m _ ⟨rfl, hq⟩
    exact ⟨by rw [hx, hnext], hq⟩
  · intro _ _ _ _; exact le_refl _
  · rintro Z xs m _ ⟨rfl, hq⟩ hBZ _ hM _ _
    rw [hx]
    exact ⟨hxB Z hBZ, hBZ⟩

/-- **One heap cell**, known in advance (fixed parameters). -/
theorem hget_K {body : LProg} {k : ℕ} {xs₀ xs₁ : List ℤ} {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} {a : Atom} (ha : a.WS k) {A : ℕ} (hA : (a.ev xs₀).toNat = A) {x : ℤ}
    (hQx : ∀ m, Q m → A < m.heap.length ∧ m.heap.getD A 0 = x) (hnext : xs₀ ++ [x] = xs₁)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₁ ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) :
    IsTwin (.hget a body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 2 + Wb)
      (fun _ => B) := by
  refine (hbody.hget ha ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m _ ⟨rfl, hq⟩
    exact ⟨by rw [hA, (hQx m hq).2, hnext], hq⟩
  · intro _ _ _ _; exact le_refl _
  · rintro Z xs m _ ⟨rfl, hq⟩ hBZ _ _ _ _
    rw [hA]
    exact ⟨(hQx m hq).1, hBZ⟩

/-- **Weaken** work and width (fixed parameters). -/
theorem mono_K {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {u : List ℤ} {W W' B B' : ℕ}
    (h : IsTwin T k pre (fun _ _ => u) (fun _ => W) (fun _ => B)) (hW : W ≤ W') (hB : B ≤ B') :
    IsTwin T k pre (fun _ _ => u) (fun _ => W') (fun _ => B') :=
  h.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => hW) (fun _ => hB)


/-! ### Lengths -/

/-- A twin's output is no longer than its work. -/
theorem outLen {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {v : List ℤ} {W : ℕ}
    {B : List ℤ → ℕ} (h : IsTwin T k pre (fun _ _ => v) (fun _ => W) B) {xs : List ℤ} {m : Mem}
    (hl : xs.length = k) (hp : pre xs m) : v.length ≤ W := by
  have e := h.run xs m hl hp
  have w := h.work xs m hl hp
  have l1 := run_len_work T xs m
  rw [e, List.length_append] at l1
  omega

theorem encGtL_length : type_of% @_root_.LinearQuerySynthesis.TwinRC.length_encGtL :=
  @_root_.LinearQuerySynthesis.TwinRC.length_encGtL

theorem encGtL_append (a b : List SLC.Gt) :
    TwinRC.encGtL (a ++ b) = TwinRC.encGtL a ++ TwinRC.encGtL b := by
  simp [TwinRC.encGtL, List.flatMap_append]


end W5aeK

end LP

end IBC

end LinearQuerySynthesis
