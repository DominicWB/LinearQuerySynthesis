import LinearQuerySynthesis.Consistency.UniformQGen.TW17.Core

set_option autoImplicit false

/-!
**`core_twin`**: `coreP` over `[E, o, O, nR, L, aE]` writes `encC (coreN E O o nR L es)` when the register
sizes `es` (`|es| = L`, every size at most `M`) sit on the heap at `aE`; work `Wcore L nR M E`, bit width
`Bc` whenever `900 ≤ Bc` and `64 (VC + 1) ≤ 2^Bc`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW17

open IBC IBC.LP IBC.LP.TW17 IBC.LP.TW17S Elem SLC TwinRC

/-- The work of the grid. -/
def Wcore (L nR M E : ℕ) : ℕ := 2 + L * (WuB L nR M + 4) + Wws E

set_option exponentiation.threshold 1024 in
theorem uBody_ws : uBody.WS 7 := by
  refine (uBody_twin 0 0 0 0 1 0 1000 0 [0] rfl (by simp) (by norm_num) ?_ 0 (by norm_num)).ws
  unfold VC
  exact (lt_of_lt_of_le (by norm_num : 64 * (0 + 11 * 0 + 0 + 0 * (1 + 1) * 0 + 9 * 0 + 16 + 1) < 2 ^ 11)
    (Nat.pow_le_pow_right (by norm_num) (by norm_num))).le

section Grid

variable (E o O nR L aE Bc M : ℕ) (es : List ℕ)

theorem encC_coreN : encC (coreN E O o nR L es) =
    ((List.range L).flatMap fun i => uOut E o O nR es (L - 1 - i)) ++ encC (wsN E O o E) := by
  simp only [coreN, encC_append, encC_flatMap, uOut, startN, Su]

/-- **The product transform of the grid registers, a twin.** -/
theorem core_twin (hL : es.length = L) (hM : ∀ x ∈ es, x ≤ M) (hB9 : 900 ≤ Bc)
    (hBc : 64 * (VC E o O nR L M + 1) ≤ 2 ^ Bc) :
    IsTwin coreP 6 (fun ys mem => ys = [(E : ℤ), o, O, nR, L, aE] ∧ HeapAt mem aE (encL es))
      (fun _ _ => encC (coreN E O o nR L es)) (fun _ => Wcore L nR M E) (fun _ => Bc) := by
  have hU := TW17S.IsTwin.exists (P := fun (u : ℕ) ys mem => u < L ∧
      (ys = [(E : ℤ), o, O, nR, L, aE, u] ∧ HeapAt mem aE (encL es))) fun u =>
    TW17S.IsTwin.guard uBody_ws fun hu =>
      twin_monoP (uBody_twin E o O nR L aE Bc M es hL hM hB9 hBc u hu)
        (out' := fun ys _ => uOut E o O nR es (ys.getD 6 0).toNat) (fun _ _ _ h => h)
        (fun ys _ _ h => by rw [h.1]; simp) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have hl := IsTwin.revLoop (pre := fun ys mem => ys = [(E : ℤ), o, O, nR, L, aE] ∧ HeapAt mem aE (encL es))
    hU (c := .var 4) (show 4 < 6 by omega) (fun _ => L) (fun _ => WuB L nR M) (fun _ => Bc)
    (fun xs _ _ hx => by rw [hx.1]; show ((L : ℤ)).toNat = L; omega)
    (fun xs _ i _ hx hi => ⟨i, hi, by rw [hx.1]; rfl, hx.2⟩)
    (fun _ _ _ _ hx _ => ⟨hx.1, HeapAt.run hx.2 _ _⟩) (fun _ _ _ _ _ _ => le_rfl)
    (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ => trivial)
  have hw := (ws_twin E O o E Bc hB9 (le_trans (by unfold VW VC; omega) hBc)).callT (d := 6)
    (args := [.var 0, .var 2, .var 1, .var 0]) rfl (by simp [Atom.WS])
    (fun ys mem => ys = [(E : ℤ), o, O, nR, L, aE] ∧ HeapAt mem aE (encL es))
    (fun ys _ _ h => by rw [h.1]; rfl) (fun _ => Wws E) (fun _ => Bc) (fun _ _ _ _ => le_rfl)
    (fun Z ys _ _ _ hZ => ⟨hZ, by simp [Atom.Lit]⟩)
  refine (hl.seq hw fun _ _ _ hx => ⟨hx.1, HeapAt.run hx.2 _ _⟩).mono (fun _ _ _ h => h) ?_ (fun _ => ?_)
    (fun _ => le_rfl)
  · rintro xs mem hlen ⟨rfl, -⟩
    rw [encC_coreN]
    congr 1
  · simp [Wcore]

end Grid

end TW17

end GenA2

end RS

end Refined

end LinearQuerySynthesis
