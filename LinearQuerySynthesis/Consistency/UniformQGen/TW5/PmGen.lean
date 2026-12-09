import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcPH
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-!
* `StH`: a memory fact kept by every heap extension (with any output).
* `pt_of_twin`: a twin at one parameter list is a point twin there.
* `pt_ex`: a point twin at every value of a datum is one twin over the datum's existential.
* `pt_mat`: a twin copied to the heap (`IsTwin.mat`), the body at every copy address.
* `twin_bound`: the values a twin writes are below `2^Z` when its work and width fit `Z`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

/-- **A fact kept by every heap extension.** -/
def StH (Q : Mem → Prop) : Prop := ∀ m m' : Mem, Q m → (∃ t, m'.heap = m.heap ++ t) → Q m'

theorem stH_heapAt (a : ℕ) (l : List ℤ) : StH fun m => HeapAt m a l := by
  rintro m m' h ⟨t, ht⟩
  refine ⟨by rw [ht, List.length_append]; have := h.1; omega, fun j hj => ?_⟩
  rw [ht, getD_append_lt (by have := h.1; omega)]
  exact h.2 j hj

theorem stH_and {P R : Mem → Prop} (hP : StH P) (hR : StH R) : StH fun m => P m ∧ R m :=
  fun m m' h ht => ⟨hP m m' h.1 ht, hR m m' h.2 ht⟩

theorem stH_true : StH fun _ => True := fun _ _ _ _ => trivial

theorem StH.stableM {Q : Mem → Prop} (h : StH Q) : StableM Q := fun m P env hq =>
  h m _ hq (run_hprefix P env m)

theorem pt_of_twin {T : LProg} {k : ℕ} {L₀ : List ℤ} {Q : Mem → Prop} {v : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs _ => xs = L₀) (fun _ _ => v) (fun _ => W) (fun _ => B)) (hk : L₀.length = k) :
    PT T L₀ Q v W B := by
  subst hk
  exact weaken h (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

theorem pt_ex {P : LProg} {k : ℕ} {ι : Type} {L : ι → List ℤ} {Q : ι → Mem → Prop} {o : List ℤ}
    {W B : ℕ} (hL : ∀ i, (L i).length = k) (h : ∀ i, PT P (L i) (Q i) o W B) (i₀ : ι) :
    IsTwin P k (fun xs m => ∃ i, xs = L i ∧ Q i m) (fun _ _ => o) (fun _ => W) (fun _ => B) where
  ws := by have := (h i₀).ws; rwa [hL] at this
  run xs m _ := by rintro ⟨i, rfl, hq⟩; exact (h i).run _ m rfl ⟨rfl, hq⟩
  work xs m _ := by rintro ⟨i, rfl, hq⟩; exact (h i).work _ m rfl ⟨rfl, hq⟩
  fits Z xs m _ := by rintro ⟨i, rfl, hq⟩; exact (h i).fits Z _ m rfl ⟨rfl, hq⟩

/-- **A copy to the heap**: the twin `T` at `L`, its value `v` copied at `hl`, then `body`. -/
theorem pt_mat {T body : LProg} {L : List ℤ} {Q : Mem → Prop} (hQ : StH Q) {v o : List ℤ}
    {WT BT WB BB : ℕ} (hT : PT T L Q v WT BT)
    (hb : ∀ hl : ℕ, PT body (L ++ [(v.length : ℤ), ((hl + v.length : ℕ) : ℤ), (hl : ℤ)])
      (fun m => Q m ∧ HeapAt m hl v) o WB BB) :
    PT (matP L.length (shiftP T L.length 1) body) L Q o (WT + 7 * v.length + WB + 10) (max BT BB) := by
  have hb' := pt_ex (k := L.length + 3)
    (L := fun hl : ℕ => L ++ [(v.length : ℤ), ((hl + v.length : ℕ) : ℤ), (hl : ℤ)])
    (Q := fun hl m => Q m ∧ HeapAt m hl v) (fun _ => by simp) hb 0
  refine IsTwin.mat hT hb' (fun xs m _ hp => ?_) (fun _ => WT + 7 * v.length + WB + 10)
    (fun _ => max BT BB) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)
  obtain ⟨rfl, hq⟩ := hp
  obtain ⟨t, ht⟩ := run_hprefix T xs m
  refine ⟨(T.run xs m).heap.length, rfl, hQ m _ hq ⟨t ++ v, ?_⟩, ?_⟩
  · show (T.run xs m).heap ++ v = _; rw [ht, List.append_assoc]
  · refine ⟨by simp [matMem], fun j hj => ?_⟩
    show ((T.run xs m).heap ++ v).getD ((T.run xs m).heap.length + j) 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]

/-- `pt_mat` at a depth given as a number. -/
theorem pt_matK {T body : LProg} {L : List ℤ} {k : ℕ} (hk : L.length = k) {Q : Mem → Prop} (hQ : StH Q)
    {v o : List ℤ} {WT BT WB BB : ℕ} (hT : PT T L Q v WT BT)
    (hb : ∀ hl : ℕ, PT body (L ++ [(v.length : ℤ), ((hl + v.length : ℕ) : ℤ), (hl : ℤ)])
      (fun m => Q m ∧ HeapAt m hl v) o WB BB) :
    PT (matP k (shiftP T k 1) body) L Q o (WT + 7 * v.length + WB + 10) (max BT BB) := by
  subst hk; exact pt_mat hQ hT hb

/-- **The values a twin writes are below `2^Z`.** -/
theorem twin_bound {T : LProg} {k : ℕ} {L₀ v : List ℤ} {W B Z : ℕ}
    (h : IsTwin T k (fun xs _ => xs = L₀) (fun _ _ => v) (fun _ => W) (fun _ => B)) (hk : L₀.length = k)
    (hB : B ≤ Z) (hW : W < 2 ^ Z) (hE : ∀ x ∈ L₀, x.natAbs < 2 ^ Z) : ∀ x ∈ v, x.natAbs < 2 ^ Z := by
  have hf := h.fits Z L₀ ⟨[], []⟩ hk rfl hB hE ⟨by simp, by simp, by simp, by simp⟩ (by simpa using hW)
    (by simpa using hW)
  have hr := h.run L₀ ⟨[], []⟩ hk rfl
  intro x hx
  exact hf.2.1 x (by rw [hr]; simpa using hx)

end TW5

end LP

end IBC

end LinearQuerySynthesis

