import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2PayA
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-!
Every component of the level body has an output, a work and a fit that are constants for a fixed
frame; the parameters are `e A` for hidden heap addresses `A`, and the memory facts `Q A m` are
facts about the heap that survive its growth (`HMono`). `bindV`, `hgetV`, `seqV`, `matV` are G0/
`bind`, `hget`, `seq`, `mat` in this form.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP

/-- Memory facts that survive heap growth. -/
def HMono {α : Type} (Q : α → Mem → Prop) : Prop :=
  ∀ A (m m' : Mem) (t : List ℤ), m'.heap = m.heap ++ t → Q A m → Q A m'

theorem heapAt_grow {m m' : Mem} {a : ℕ} {l t : List ℤ} (ht : m'.heap = m.heap ++ t) (h : HeapAt m a l) :
    HeapAt m' a l := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [ht, List.length_append]; have := h.1; omega
  · rw [ht, getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem hmono_run {α : Type} {Q : α → Mem → Prop} (hQ : HMono Q) {A : α} {m : Mem} (h : Q A m)
    (P : LProg) (env : List ℤ) : Q A (P.run env m) := by
  obtain ⟨t, ht⟩ := run_hprefix P env m
  exact hQ A m _ t ht h

theorem hmono_and {α : Type} {Q R : α → Mem → Prop} (hQ : HMono Q) (hR : HMono R) :
    HMono (fun A m => Q A m ∧ R A m) :=
  fun A m m' t ht h => ⟨hQ A m m' t ht h.1, hR A m m' t ht h.2⟩

theorem hmono_heapAt {α : Type} (a : α → ℕ) (l : α → List ℤ) : HMono (fun A m => HeapAt m (a A) (l A)) :=
  fun _ _ _ _ ht h => heapAt_grow ht h

section
variable {k : ℕ} {α : Type} {e : α → List ℤ} {Q : α → Mem → Prop} {body : LProg} {out : List ℤ}
  {WB B : ℕ}

/-- **`bind`** with a value `v A`. -/
theorem bindV (o : Op) (a b : Atom) (ha : a.WS k) (hb : b.WS k) {v : α → ℤ}
    (hT : IsTwin body (k + 1) (fun ys m => ∃ A, ys = e A ++ [v A] ∧ Q A m) (fun _ _ => out)
      (fun _ => WB) (fun _ => B))
    (hv : ∀ A, o.app (a.ev (e A)) (b.ev (e A)) = v A)
    (hfit : ∀ Z A m, Q A m → B ≤ Z → MemB Z m → (v A).natAbs < 2 ^ Z) :
    IsTwin (.bind o a b body) k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => out) (fun _ => WB + 1)
      (fun _ => B) :=
  TW5.bind o a b ha hb hT (fun xs m _ ⟨A, hx, hQ⟩ => ⟨A, by rw [hx, hv], hQ⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_rfl)
    (fun Z xs m _ ⟨A, hx, hQ⟩ hBZ _ hM _ _ => by rw [hx, hv]; exact hfit Z A m hQ hBZ hM)

/-- **`hget`** of a heap cell `v A` at address `a`. -/
theorem hgetV (a : Atom) (ha : a.WS k) {v : α → ℤ}
    (hT : IsTwin body (k + 1) (fun ys m => ∃ A, ys = e A ++ [v A] ∧ Q A m) (fun _ _ => out)
      (fun _ => WB) (fun _ => B))
    (hv : ∀ A m, Q A m → (a.ev (e A)).toNat < m.heap.length ∧ m.heap.getD (a.ev (e A)).toNat 0 = v A) :
    IsTwin (.hget a body) k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => out) (fun _ => WB + 2)
      (fun _ => B) :=
  TW5.hget a ha hT (fun xs m _ ⟨A, hx, hQ⟩ => ⟨A, by rw [hx, (hv A m hQ).2], hQ⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_rfl)
    (fun xs m _ ⟨A, hx, hQ⟩ => by rw [hx]; exact (hv A m hQ).1)

/-- **`seq`** of two constant-output twins under heap facts. -/
theorem seqV {P R : LProg} {o₁ o₂ : List ℤ} {W₁ W₂ : ℕ} (hQ : HMono Q)
    (hP : IsTwin P k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => o₁) (fun _ => W₁) (fun _ => B))
    (hR : IsTwin R k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => o₂) (fun _ => W₂) (fun _ => B)) :
    IsTwin (.seq P R) k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => o₁ ++ o₂) (fun _ => W₁ + W₂)
      (fun _ => B) :=
  hP.seq hR (fun xs _ _ ⟨A, hx, h⟩ => ⟨A, hx, hmono_run hQ h P xs⟩)

/-- **`mat`**: copy the output `v` of `T` to the heap at a new address. -/
theorem matV {T : LProg} {v : List ℤ} {WT BT BB : ℕ} (hQ : HMono Q)
    (hT : IsTwin T k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => v) (fun _ => WT) (fun _ => BT))
    (hb : IsTwin body (k + 3)
      (fun ys m => ∃ A : α × ℕ, ys = e A.1 ++ [(v.length : ℤ), ((A.2 + v.length : ℕ) : ℤ), (A.2 : ℤ)] ∧
        Q A.1 m ∧ HeapAt m A.2 v)
      (fun _ _ => out) (fun _ => WB) (fun _ => BB)) :
    IsTwin (matP k (shiftP T k 1) body) k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => out)
      (fun _ => WT + 7 * v.length + WB + 10) (fun _ => max BT BB) := by
  refine IsTwin.mat hT hb ?_ _ _ (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)
  rintro xs m - ⟨A, hx, hQA⟩
  refine ⟨(A, (T.run xs m).heap.length), ?_, ?_, ?_⟩
  · rw [hx]; simp [matEnv]
  · obtain ⟨t, ht⟩ := run_hprefix T xs m
    exact hQ A m _ (t ++ v) (by simp [matMem, ht]) hQA
  · refine ⟨by simp [matMem], fun j hj => ?_⟩
    simp only [matMem, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]

/-- **A call** with constant output, under hidden parameters. -/
theorem callV {T : LProg} {k' : ℕ} {preT : List ℤ → Mem → Prop} {o : List ℤ} {WT BT : ℕ}
    {args : List Atom} (h : IsTwin T k' preT (fun _ _ => o) (fun _ => WT) (fun _ => BT))
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS k)
    (hpre : ∀ A m, Q A m → preT (argVals (e A) args) m) (W : ℕ) (hW : WT ≤ W)
    (hB : ∀ Z, B ≤ Z → BT ≤ Z ∧ ∀ a ∈ args, a.Lit Z) :
    IsTwin (T.call k' k args) k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => o) (fun _ => W) (fun _ => B) :=
  h.callT hk hargs _ (fun ys m _ ⟨A, hx, hQ⟩ => by rw [hx]; exact hpre A m hQ) _ _
    (fun _ _ _ _ => hW) (fun Z _ _ _ _ hBZ => hB Z hBZ)

/-- Weaker constant work and fit. -/
theorem monoV {T : LProg} {pre : List ℤ → Mem → Prop} {W W' B' : ℕ}
    (h : IsTwin T k pre (fun _ _ => out) (fun _ => W) (fun _ => B)) (hW : W ≤ W') (hB : B ≤ B') :
    IsTwin T k pre (fun _ _ => out) (fun _ => W') (fun _ => B') :=
  h.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => hW) (fun _ => hB)

end

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis
