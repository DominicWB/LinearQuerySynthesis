import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Basic
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Reloc

set_option autoImplicit false

/-!
`sigO d p` (at depth `d`, with `[aT, |tab|, base]` at levels `0, 1, 2` and a wire `x` at level `p`)
writes `relocT tab base x`: a table read below `|tab|`, `x - |tab| + base` above.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC




section Sig

variable {d p : ℕ} {env : List ℤ} {m : Mem} {tab : List ℕ} {aT base x : ℕ}



end Sig



theorem sigO_ws {d p : ℕ} (hp : p < d) (h3 : 3 ≤ d) : (sigO d p).WS d := by
  simp only [sigO, LProg.WS, Atom.WS]; omega

theorem sigO_lmax (d p : ℕ) : (sigO d p).lmax = 0 := by simp [sigO, LProg.lmax, Atom.lmax]







/-! ## Relocating a gate list -/






section RelT

variable (aT L base aG n j : ℕ) (H0 H1 H2 : ℤ)

@[simp] theorem relE_len : (relE aT L base aG n j H0 H1 H2).length = 15 := rfl
@[simp] theorem relE_0 : (relE aT L base aG n j H0 H1 H2).getD 0 0 = aT := rfl
@[simp] theorem relE_1 : (relE aT L base aG n j H0 H1 H2).getD 1 0 = L := rfl
@[simp] theorem relE_2 : (relE aT L base aG n j H0 H1 H2).getD 2 0 = base := rfl

end RelT









end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
