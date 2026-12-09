import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point
set_option autoImplicit false

/-!
* `noPush`: a program that never pushes; `heap_run_of_noPush`: it leaves the heap unchanged.
* `HE P L Q hs`: from a memory with `Q`, `P` at `L` appends exactly `hs` to the heap; combinators
  `he_bind`, `he_hget`, `he_hlen`, `he_seq`, `he_push`, `he_noPush`, `he_weak`.
* `pt_hlen`, `pt_weak`, `pt_exists`, `pt_loopS` (a loop with a state invariant `Inv i`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

/-- **A program that never pushes** (no `push`, no `count`). -/
def noPush : LProg → Bool
  | .skip => true
  | .seq p q => noPush p && noPush q
  | .out _ => true
  | .push _ => false
  | .bind _ _ _ b => noPush b
  | .loop _ b => noPush b
  | .ite _ p q => noPush p && noPush q
  | .hget _ b => noPush b
  | .count _ _ => false
  | .hlen b => noPush b
  | .blen b => noPush b
  | .bget _ b => noPush b

theorem heap_iterM (f : ℕ → Mem → Mem) (hf : ∀ i m, (f i m).heap = m.heap) :
    ∀ (k i : ℕ) (m : Mem), (iterM f i k m).heap = m.heap
  | 0, _, _ => rfl
  | k + 1, i, m => by rw [iterM, heap_iterM f hf k (i + 1), hf]

theorem heap_run_of_noPush : ∀ (P : LProg), noPush P = true → ∀ env m, (P.run env m).heap = m.heap
  | .skip, _, _, _ => rfl
  | .seq p q, h, env, m => by
    simp only [noPush, Bool.and_eq_true] at h
    show (q.run env (p.run env m)).heap = _
    rw [heap_run_of_noPush q h.2, heap_run_of_noPush p h.1]
  | .out _, _, _, _ => rfl
  | .push _, h, _, _ => by simp [noPush] at h
  | .bind _ _ _ b, h, env, m => heap_run_of_noPush b h _ m
  | .loop _ b, h, env, m => heap_iterM _ (fun i m' => heap_run_of_noPush b h _ m') _ 0 m
  | .ite c p q, h, env, m => by
    simp only [noPush, Bool.and_eq_true] at h
    show (if c.ev env ≠ 0 then p.run env m else q.run env m).heap = _
    split_ifs
    · exact heap_run_of_noPush p h.1 env m
    · exact heap_run_of_noPush q h.2 env m
  | .hget _ b, h, env, m => heap_run_of_noPush b h _ m
  | .count _ _, h, _, _ => by simp [noPush] at h
  | .hlen b, h, env, m => heap_run_of_noPush b h _ m
  | .blen b, h, env, m => heap_run_of_noPush b h _ m
  | .bget _ b, h, env, m => heap_run_of_noPush b h _ m

/-- **The heap effect**: from a memory with `Q`, `P` at `L` appends `hs` to the heap. -/
def HE (P : LProg) (L : List ℤ) (Q : Mem → Prop) (hs : List ℤ) : Prop :=
  ∀ m, Q m → (P.run L m).heap = m.heap ++ hs

section HE

variable {L : List ℤ} {Q : Mem → Prop}

theorem he_noPush {P : LProg} (h : noPush P = true) : HE P L Q [] := fun m _ => by
  rw [heap_run_of_noPush P h, List.append_nil]

theorem he_weak {P : LProg} {Q' : Mem → Prop} {hs : List ℤ} (h : HE P L Q hs) (hq : ∀ m, Q' m → Q m) :
    HE P L Q' hs := fun m hm => h m (hq m hm)

theorem he_push (a : Atom) : HE (.push a) L Q [a.ev L] := fun _ _ => rfl

theorem he_seq {P P' : LProg} {h₁ h₂ : List ℤ} (hS : StableM Q) (e₁ : HE P L Q h₁) (e₂ : HE P' L Q h₂) :
    HE (.seq P P') L Q (h₁ ++ h₂) := fun m hm => by
  show (P'.run L (P.run L m)).heap = _
  rw [e₂ _ (hS m P L hm), e₁ m hm, List.append_assoc]

theorem he_bind (o : Op) (a b : Atom) {body : LProg} {x : ℤ} {hs : List ℤ}
    (hx : o.app (a.ev L) (b.ev L) = x) (e : HE body (L ++ [x]) Q hs) : HE (.bind o a b body) L Q hs :=
  fun m hm => by
    show (body.run (L ++ [o.app (a.ev L) (b.ev L)]) m).heap = _
    rw [hx]; exact e m hm

theorem he_hget (a : Atom) {body : LProg} {x : ℤ} {hs : List ℤ}
    (hx : ∀ m, Q m → m.heap.getD (a.ev L).toNat 0 = x) (e : HE body (L ++ [x]) Q hs) :
    HE (.hget a body) L Q hs := fun m hm => by
  show (body.run (L ++ [m.heap.getD (a.ev L).toNat 0]) m).heap = _
  rw [hx m hm]; exact e m hm

theorem he_hlen {body : LProg} {x : ℤ} {hs : List ℤ} (hx : ∀ m, Q m → (m.heap.length : ℤ) = x)
    (e : HE body (L ++ [x]) Q hs) : HE (.hlen body) L Q hs := fun m hm => by
  show (body.run (L ++ [(m.heap.length : ℤ)]) m).heap = _
  rw [hx m hm]; exact e m hm

end HE

section PT2

variable {L : List ℤ} {Q : Mem → Prop}

theorem pt_weak {P : LProg} {Q' : Mem → Prop} {o : List ℤ} {W B : ℕ} (h : PT P L Q o W B)
    (hq : ∀ m, Q' m → Q m) : PT P L Q' o W B :=
  weaken h (fun _ m _ hp => ⟨hp.1, hq m hp.2⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _)


end PT2

end TW5

end LP

end IBC

end LinearQuerySynthesis

