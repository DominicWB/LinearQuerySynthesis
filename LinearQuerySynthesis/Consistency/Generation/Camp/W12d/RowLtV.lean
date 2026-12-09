import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.RowPoly2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBbB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.Ifc

set_option autoImplicit false

/-!
# The two-width bound of the row-stage template

* `progRBX_restr_Lt`: the template is below `2^(c v_{A.2})` in the masked restriction (package `cdA` bound
 `77 M^6` with `M = Λ^5000`, `progRBX_Lt`);
* `progRBX_wide_Lt`: the template is below `2^(c T_b)` in `envWRBb` (`envWRBb_B`);
* **`progRBX_ltV`**: `xpLtV (envWRBb n p (rCh n p)) (c v_{A.2}) (c T_b) [] progRBX`, `c = 157286401`, for all
 `n, p` (stronger: no promise, no `1 ≤ n`);
* **`SRB_ltv`**: the field form.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Gen Refined Refined.Bin Refined.WRowBT

/-- `77 · ((2^a)^k)^6 < 2^b` when `6 a k + 7 ≤ b`. -/
theorem cd_num (a k b : ℕ) (h : 6 * (a * k) + 7 ≤ b) : 77 * ((2 ^ a) ^ k) ^ 6 < 2 ^ b := by
  rw [← pow_mul, ← pow_mul]
  have h0 : 0 < 2 ^ (a * (k * 6)) := Nat.two_pow_pos _
  calc 77 * 2 ^ (a * (k * 6)) < 2 ^ 7 * 2 ^ (a * (k * 6)) := by omega
    _ = 2 ^ (6 * (a * k) + 7) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h

/-- `1 ≤ (2^a)^k`. -/
theorem one_le_pp (a k : ℕ) : 1 ≤ (2 ^ a) ^ k := Nat.one_le_pow _ _ (Nat.two_pow_pos a)

/-- The row-stage template in the masked restriction of `envWRBb`, at the index width `c v_{A.2}`. -/
theorem progRBX_restr_Lt (n p : ℕ) :
    RT.XP.Lt (restr snR stR (envWRBb n p (RS.rCh n p))) (157286401 * vA2 n p) [] progRBX := by
  have A := atoms_vA2 n p
  have hv : 1 ≤ vA2 n p := by unfold vA2; omega
  have hc : 6 * (2000 * vA2 n p * 5000) + 7 ≤ 157286401 * vA2 n p := by omega
  exact progRBX_Lt (one_le_pp _ _) (envB_restr_envWRBb A) (cd_num _ _ _ hc)

/-- The row-stage template in `envWRBb`, at the wide width `c T_b`. -/
theorem progRBX_wide_Lt (n p : ℕ) :
    RT.XP.Lt (envWRBb n p (RS.rCh n p)) (157286401 * Prm.Tb n p) [] progRBX := by
  have hT := _root_.LinearQuerySynthesis.Prm.Tb_ge n p
  have hc : 6 * (131072 * Prm.Tb n p * 200) + 7 ≤ 157286401 * Prm.Tb n p := by omega
  exact progRBX_Lt (one_le_pp _ _) (envWRBb_B n p (RS.rCh n p) (rCh_leT n p)) (cd_num _ _ _ hc)

/-- **The two-width bound of the row-stage template** at `(c v_{A.2}, c T_b)`, `c = 157286401`, for all
`n, p`. -/
theorem progRBX_ltV (n p : ℕ) :
    xpLtV (envWRBb n p (RS.rCh n p)) (157286401 * vA2 n p) (157286401 * Prm.Tb n p) [] progRBX :=
  xpLtV_of_restr _ _ progRBX [] progRBX_xpOK (progRBX_wide_Lt n p) (progRBX_restr_Lt n p)

/-- **`TStageInV.tmpl`, fourth component, for the row stage** (template `progRBX`, environment
`envWRBb n p (rCh n p)`, `Zw = v_{A.2}`). -/
theorem SRB_ltv : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    xpLtV ((fun n p (_ : UM n p) => envWRBb n p (RS.rCh n p)) n p Uin) (c * vA2 n p) (c * Prm.Tb n p) []
      progRBX :=
  ⟨157286401, fun n p _ _ => progRBX_ltV n p⟩

end W12d

end D12

end IBC

end LinearQuerySynthesis

