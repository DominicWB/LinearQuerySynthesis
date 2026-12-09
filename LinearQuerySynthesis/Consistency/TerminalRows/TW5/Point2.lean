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


section HE

variable {L : List ℤ} {Q : Mem → Prop}


end HE

section PT2

variable {L : List ℤ} {Q : Mem → Prop}


theorem pt_hlen {body : LProg} {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ}
    (hx : ∀ m, Q m → (m.heap.length : ℤ) = x) (hT : PT body (L ++ [x]) Q ob Wb Bb) :
    PT (.hlen body) L Q ob (1 + Wb) Bb := by
  unfold PT at hT
  rw [List.length_append, List.length_singleton] at hT
  refine hlen hT (fun xs m _ hp => ?_) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _)
  rw [hp.1, hx m hp.2]; exact ⟨rfl, hp.2⟩

/-- **A twin at `L` from twins at every value of a memory datum** (e.g. the heap length). -/
theorem pt_exists {P : LProg} {ι : Type} {R : ι → Mem → Prop} {o : List ℤ} {W B : ℕ}
    (j₀ : ι) (h : ∀ j, PT P L (fun m => Q m ∧ R j m) o W B) (hR : ∀ m, Q m → ∃ j, R j m) : PT P L Q o W B where
  ws := (h j₀).ws
  run xs m hk hp := by
    obtain ⟨j, hj⟩ := hR m hp.2
    exact (h j).run xs m hk ⟨hp.1, hp.2, hj⟩
  work xs m hk hp := by
    obtain ⟨j, hj⟩ := hR m hp.2
    exact (h j).work xs m hk ⟨hp.1, hp.2, hj⟩
  fits Z xs m hk hp := by
    obtain ⟨j, hj⟩ := hR m hp.2
    exact (h j).fits Z xs m hk ⟨hp.1, hp.2, hj⟩

theorem pt_loopS (cA : Atom) (hc : cA.WS L.length) (hcB : cA.lmax = 0) {C : ℕ}
    (hC : (cA.ev L).toNat = C) {body : LProg} (hws : body.WS (L.length + 1))
    (Inv : ℕ → Mem → Prop) (g : ℕ → List ℤ) (Wi : ℕ → ℕ) (Bb : ℕ)
    (hT : ∀ i < C, PT body (L ++ [(i : ℤ)]) (Inv i) (g i) (Wi i) Bb)
    (hpost : ∀ i < C, ∀ m, Inv i m → Inv (i + 1) (body.run (L ++ [(i : ℤ)]) m)) :
    PT (.loop cA body) L (Inv 0) ((List.range C).flatMap g) (2 + ∑ i ∈ Finset.range C, (Wi i + 2)) Bb := by
  have ev : ∀ i : ℕ, ((L ++ [(i : ℤ)]).getD L.length 0).toNat = i := fun i => by
    rw [getD_snoc_eq, Int.toNat_natCast]
  have hT' : IsTwin body (L.length + 1) (fun ys m => ∃ i < C, ys = L ++ [(i : ℤ)] ∧ Inv i m)
      (fun ys _ => g (ys.getD L.length 0).toNat) (fun ys => Wi (ys.getD L.length 0).toNat)
      (fun _ => Bb) :=
    { ws := hws
      run := fun ys m _ => by
        rintro ⟨i, hi, rfl, hq⟩
        rw [ev]; exact (hT i hi).run _ m (by simp) ⟨rfl, hq⟩
      work := fun ys m _ => by
        rintro ⟨i, hi, rfl, hq⟩
        rw [ev]; exact (hT i hi).work _ m (by simp) ⟨rfl, hq⟩
      fits := fun Z ys m _ => by
        rintro ⟨i, hi, rfl, hq⟩ hB hE hM h1 h2
        rw [ev] at h1 h2
        exact (hT i hi).fits Z _ m (by simp) ⟨rfl, hq⟩ hB hE hM h1 h2 }
  refine loop cA hc hT' (fun _ _ i m' => Inv i m') (fun _ i => g i) (fun _ _ _ hp => hp.2)
    (fun xs m i m' _ hp hi hq => ?_)
    (fun xs m _ hp => by rw [hp.1, hC]) (fun xs m _ hp => ?_) (fun _ _ _ _ _ _ => le_refl _) hcB
  · rw [hp.1, hC] at hi
    refine ⟨⟨i, hi, by rw [hp.1], hq⟩, by rw [hp.1, ev], ?_⟩
    rw [hp.1]; exact hpost i hi m' hq
  · rw [hp.1, hC]
    simp only [ev, le_refl]

end PT2

end TW5

end LP

end IBC

end LinearQuerySynthesis

