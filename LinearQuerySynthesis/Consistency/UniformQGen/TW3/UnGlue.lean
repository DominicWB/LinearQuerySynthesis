import LinearQuerySynthesis.Consistency.UniformQGen.TW3.Glue0
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
Generic pieces, then the reduction of T-unIn / T-unOut to three leaf twins and the adjoint.

* `cpyP d a l` / **`cpy_twin`**: write `encC c` held on the heap at the address at level `a` (its gate
 count at level `l`); this is `encNLU tg (nofCirc c)` (`encNLU_nofCirc`). Work `21 |c| + 3`, i.e. `7`
 per written number plus `3`.
* **`leaf_call`**: a leaf twin over its own parameters, called from a caller with fixed parameters.
* **`mat_adj_twin`**: a twin writing `encNLU tg os`, copied to the heap (`IsTwin.mat`), then its
 adjoint `encNLU tg (nopAdjL os)` (`adjNLU_twin`, over `[a, |encNLU tg os|]`); work
 `68 W + 34` for a twin of work `W`.
* **`seqK`**: concatenation under a stable precondition.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem NumL

/-- Copy `encC c` (heap address at level `a`, gate count at level `l`, depth `d`). -/
def cpyP (d a l : ℕ) : LProg := .bind .mul (.var l) (.lit 3) (outHP.call 2 (d + 1) [.var a, .var d])

/-- **Copy a heap-held numbered circuit to the output.** -/
theorem cpy_twin {d a l : ℕ} (ha : a < d) (hl : l < d) {pre : List ℤ → Mem → Prop} (c : List (EG ℕ))
    (A : ℕ) (hpre : ∀ xs m, xs.length = d → pre xs m →
      xs.getD a 0 = (A : ℤ) ∧ xs.getD l 0 = (c.length : ℤ) ∧ HeapAt m A (encC c))
    (B : List ℤ → ℕ) :
    IsTwin (cpyP d a l) d pre (fun _ _ => encC c) (fun _ => 21 * c.length + 3) B := by
  have hC := (outH_twin (encC c) A).callT (d := d + 1) (args := [.var a, .var d]) rfl
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp only [Atom.WS] <;> omega)
    (fun ys m => ∃ xs, xs.length = d ∧ pre xs m ∧ ys = xs ++ [((3 * c.length : ℕ) : ℤ)])
    (by
      rintro ys m _ ⟨xs, hxl, hp, rfl⟩
      obtain ⟨h1, _, h3⟩ := hpre xs m hxl hp
      refine ⟨?_, h3⟩
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
      rw [getD_append_lt (by omega), h1, ← hxl, getD_snoc_eq, encC_len])
    (fun _ => 7 * (encC c).length + 2) (fun _ => 0) (fun _ _ _ _ => le_refl _)
    (fun Z ys m _ _ _ => ⟨Nat.zero_le _, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> trivial⟩)
  have hv : ∀ xs m, xs.length = d → pre xs m →
      Op.app .mul ((Atom.var l).ev xs) ((Atom.lit 3).ev xs) = ((3 * c.length : ℕ) : ℤ) := by
    intro xs m hxl hp
    obtain ⟨_, h2, _⟩ := hpre xs m hxl hp
    simp only [Atom.ev, Op.app, h2]
    push_cast; ring
  refine hC.bind .mul (a := .var l) (b := .lit 3) (by simp only [Atom.WS]; omega) trivial ?_ _ B ?_ ?_
  · intro xs m hxl hp
    exact ⟨xs, hxl, hp, by rw [hv xs m hxl hp]⟩
  · intro xs m _ _
    simp only [encC_len]
    omega
  · intro Z xs m hxl hp _ _ hM _ _
    obtain ⟨_, _, h3⟩ := hpre xs m hxl hp
    refine ⟨?_, Nat.zero_le _⟩
    rw [hv xs m hxl hp, Int.natAbs_natCast]
    have := h3.1
    have := hM.2.2.2
    rw [encC_len] at *
    omega

/-- **Copy a twin's output to the heap, then write its adjoint.** -/
theorem mat_adj_twin {TR PA : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} (hk : xs₀.length = k)
    {T : Type} (tg : T → ℤ) (os : List (NOp T)) {WR Bc : ℕ}
    (hR : IsTwin TR k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => encNLU tg os) (fun _ => WR) (fun _ => Bc))
    (hA : ∀ a : ℕ, IsTwin PA 2
      (fun xs m => xs = [(a : ℤ), ((encNLU tg os).length : ℤ)] ∧ HeapAt m a (encNLU tg os))
      (fun _ _ => encNLU tg (nopAdjL os)) (fun _ => 12 * (encNLU tg os).length + 48 * os.length + 24)
      (fun _ => 3))
    (hCB : 3 ≤ Bc) :
    IsTwin (matP k (shiftP TR k 1) (PA.call 2 (k + 3) [.var (k + 2), .var k])) k
      (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => encNLU tg (nopAdjL os))
      (fun _ => 68 * WR + 34) (fun _ => Bc) := by
  subst hk
  set v := encNLU tg os
  have hA' := IsTwin.exI (α := ℕ) hA
  have hb := hA'.callT (d := xs₀.length + 3) (args := [.var (xs₀.length + 2), .var xs₀.length]) rfl
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp only [Atom.WS] <;> omega)
    (fun ys m => ∃ h : ℕ, ys = xs₀ ++ [(v.length : ℤ), ((h + v.length : ℕ) : ℤ), (h : ℤ)] ∧ HeapAt m h v)
    (by
      rintro ys m _ ⟨h, rfl, hH⟩
      refine ⟨h, ?_, hH⟩
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
      rw [getD_app_len, show xs₀.length = xs₀.length + 0 from rfl, getD_app_len]
      rfl)
    (fun _ => 12 * v.length + 48 * os.length + 24) (fun _ => Bc) (fun _ _ _ _ => le_refl _)
    (fun Z _ _ _ _ hZ => ⟨le_trans hCB hZ, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> trivial⟩)
  refine (IsTwin.mat hR hb ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => le_refl _)
  · intro xs m _ hp
    exact ⟨(TR.run xs m).heap.length, by rw [hp.1]; rfl, heapAt_append_self _ _ _⟩
  · intro xs m hl hp
    have e := hR.run xs m hl hp
    have w := hR.work xs m hl hp
    have l1 := run_len_work TR xs m
    rw [e, List.length_append] at l1
    have : v.length ≤ WR := by omega
    have hos : os.length ≤ v.length := tw3_length_le_encNLU tg os
    omega
  · intro _ _ _ _
    exact ⟨le_refl _, le_refl _⟩

end LP

end IBC

end LinearQuerySynthesis
