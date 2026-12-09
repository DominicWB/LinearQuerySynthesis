import LinearQuerySynthesis.Consistency.RowLayout.W5af.TCW
set_option autoImplicit false

/-!
# Compiled templates as twins

`cP_twin`: the compiled program template `cP Y [] q k` (its levels among the `k` parameters) is a twin
(`IBC.LP.IsTwin`) of the TwinLX encoding of the let-program `q.eval E []`, for every environment
`E` whose used parameters and tables sit in the heap (`HOK`), with work `wbP E [] q`
(`≤ AP q · (PE.ob E [] q + 1)`, `wbP_le`) and fit width `L₀ + lmax + 1`, where every number of the
template is below `2^Z` once `Z ≥ L₀` (the package's `PE.lt_of_cdA` gives such an `L₀` from the
parameters' size). Well-scopedness is the Boolean `wsB`, checked by `decide` on the concrete program.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TC

open Gen SLC TwinLX

/-- **A compiled program template is a twin of its let-program's encoding.** -/
theorem cP_twin (q : PE) (Y : Lay) (k : ℕ) (hws : wsB k (cP Y [] q k) = true) (E : Env) (hTab : E.TabOK)
    (L₀ : ℕ) (hLt : ∀ Z, L₀ ≤ Z → PE.Lt E Z [] q) (pre : List ℤ → Mem → Prop)
    (hpre : ∀ xs m, pre xs m → LvOK Y [] [] xs ∧ HOK E Y (usP q) xs m) :
    IsTwin (cP Y [] q k) k pre (fun _ _ => encLEs ((q.eval E []).map Refined.LX.LE.e))
      (fun _ => wbP E [] q) (fun _ => L₀ + (cP Y [] q k).lmax + 1) where
  ws := wsB_sound _ hws
  run xs m hk hp := by
    obtain ⟨hl, hh⟩ := hpre xs m hp
    obtain ⟨J, r, -, -, -⟩ := cP_spec E Y hTab (usP q) q [] [] [] Bnd.nil (fun _ h => h) k xs m hk hl hh
    rw [r]
  work xs m hk hp := by
    obtain ⟨hl, hh⟩ := hpre xs m hp
    obtain ⟨J, -, -, w, -⟩ := cP_spec E Y hTab (usP q) q [] [] [] Bnd.nil (fun _ h => h) k xs m hk hl hh
    exact w
  fits Z xs m hk hp hB hE hM h1 h2 := by
    obtain ⟨hl, hh⟩ := hpre xs m hp
    obtain ⟨J, -, -, -, f⟩ := cP_spec E Y hTab (usP q) q [] [] [] Bnd.nil (fun _ h => h) k xs m hk hl hh
    have hZ : 1 ≤ Z := by omega
    have hF := f Z (hLt Z (by omega)) hZ h1 h2
    refine ⟨hF, memB_run _ _ _ (lit_of_lmax _ ?_) hE hM hF⟩
    calc (cP Y [] q k).lmax < 2 ^ ((cP Y [] q k).lmax) := Nat.lt_two_pow_self
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)

end TC

end LP

end IBC

end LinearQuerySynthesis

