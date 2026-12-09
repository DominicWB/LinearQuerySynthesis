import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBbB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.EnvRB
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.RowBnd

set_option autoImplicit false

/-!
* `size_succ_le`: `size (x + 1) ≤ M` for `x ≤ M`, `2 ≤ M`;
* `bS_le`: `bS ≤ Tb + L + 2 ≤ 2^{2 Tb}` at every level `i < J`;
* **`envWRD_B`**: `EnvB (envWRD n p r) ((2^{131072 Tb})^{200})` for `r ≤ Tb` (`envWRBb_B` for the tables
 of `envWRBb`; table `5` is `bR` of table `3`'s entry; table `6` by `bS_le`);
* **`envOK_envWRD`**, **`envOKA_envWRD`**: `EnvOK`/`EnvOKA` at `T = 98`, constant `52428800000` (`envOK_envWRBb`); **`envOKA_envWRD_ge`**: at every `T ≥ 98` (the `EnvOKA` conjunct of `srd_envC_holds`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

namespace RowDY

open Gen Gen.PrmC Exec SLC Prm WRowBT

/-- `size (x + 1) ≤ M` for `x ≤ M` and `2 ≤ M`. -/
theorem size_succ_le {x M : ℕ} (hx : x ≤ M) (hM : 2 ≤ M) : Nat.size (x + 1) ≤ M := by
  rw [Nat.size_le]
  have h1 : M - 1 < 2 ^ (M - 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ M = 2 ^ (M - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  omega

/-- **The size widths are small**: `bS ≤ Tb + L + 2 ≤ 2^{2 Tb}` at every level. -/
theorem bS_le (n p r : ℕ) {i : ℕ} (hi : i < Prm.J n) : (Dl n p r i).bS ≤ 2 ^ (2 * Tb n p) := by
  have hs : (Dl n p r i).s ≤ 2 ^ Tb n p := by
    have := dims_le n p hi
    show AddrC.sL n i ≤ _
    omega
  have hL : Prm.L n p + 1 ≤ Tb n p := by
    have := GateX.L_le n p
    rw [T_eq]; omega
  have hLs : (Dl n p r i).L = Prm.L n p := rfl
  have hsz : (Dl n p r i).bS ≤ Tb n p + Prm.L n p + 2 := by
    show Nat.size ((Dl n p r i).s * 2 ^ ((Dl n p r i).L + 1) + (Dl n p r i).L) ≤ _
    rw [hLs, Nat.size_le]
    have e1 : 2 ^ (Tb n p + Prm.L n p + 2) = 2 * (2 ^ Tb n p * 2 ^ (Prm.L n p + 1)) := by
      rw [show Tb n p + Prm.L n p + 2 = (Tb n p + (Prm.L n p + 1)) + 1 by ring, pow_succ, pow_add]; ring
    have e2 : (Dl n p r i).s * 2 ^ (Prm.L n p + 1) ≤ 2 ^ Tb n p * 2 ^ (Prm.L n p + 1) :=
      Nat.mul_le_mul_right _ hs
    have e3 : Prm.L n p < 2 ^ (Prm.L n p + 1) :=
      (Nat.lt_two_pow_self (n := Prm.L n p)).trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    have e4 : 2 ^ (Prm.L n p + 1) ≤ 2 ^ Tb n p * 2 ^ (Prm.L n p + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have hT1 : Tb n p < 2 ^ Tb n p := Nat.lt_two_pow_self
  have hT2 : 2 ≤ 2 ^ Tb n p := by
    have := WRowBT.Tb_ge n p
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ Tb n p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e5 : 2 ^ (2 * Tb n p) = 2 ^ Tb n p * 2 ^ Tb n p := by rw [two_mul, pow_add]
  have e6 : 2 * 2 ^ Tb n p ≤ 2 ^ Tb n p * 2 ^ Tb n p := Nat.mul_le_mul_right _ hT2
  omega

/-- **The cut environment of the row stage with the Boolean-block decoder is bounded** by `(2^{131072 T})^{200}`,
for `r ≤ T`. -/
theorem envWRD_B {n p r : ℕ} (hr : r ≤ Tb n p) : EnvB (envWRD n p r) ((2 ^ (131072 * Tb n p)) ^ 200) := by
  obtain ⟨⟨hen, htn⟩, hez, htz⟩ := envWRBb_B n p r hr
  set M := (2 ^ (131072 * Tb n p)) ^ 200 with hMdef
  have hΛ : 2 ^ (2 * Tb n p) ≤ 2 ^ (131072 * Tb n p) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by norm_num))
  have hΛM : 2 ^ (131072 * Tb n p) ≤ M := Nat.le_self_pow (by norm_num) _
  have hM2 : 2 ≤ M := by
    have h4 : 2 ^ 1 ≤ 2 ^ (2 * Tb n p) :=
      Nat.pow_le_pow_right (by norm_num) (by have := WRowBT.Tb_ge n p; omega)
    have : (2 : ℕ) ^ 1 = 2 := rfl
    omega
  refine ⟨⟨hen, fun t i => ?_⟩, hez, htz⟩
  show tnRDb n p r t i ≤ M
  by_cases h5 : t = 5
  · subst h5
    unfold tnRDb
    rw [ite_eq_left rfl]
    split_ifs with hy
    · have h3 := htn 3 i
      have e : (envWRBb n p r).tn 3 i = (Dl n p r (i / (Prm.L n p + 2))).tt (i % (Prm.L n p + 2)) := by
        show tnRb n p r 3 i = _
        rw [tnRb_eq n p r (by rw [tnRng_rd n p r (by norm_num) (by norm_num)]; exact hy)]
        rfl
      rw [e] at h3
      exact size_succ_le h3 hM2
    · exact Nat.zero_le _
  · by_cases h6 : t = 6
    · subst h6
      unfold tnRDb
      rw [ite_eq_right (by decide), ite_eq_left rfl]
      split_ifs with hy
      · exact (bS_le n p r hy).trans (hΛ.trans hΛM)
      · exact Nat.zero_le _
    · rw [tnRDb_of n p r h5 h6]
      exact htn t i

end RowDY

end YGen

end Refined

namespace IBC

namespace D11G

namespace W11p

open Gen Gen.PrmC Exec Refined Prm WRowBT

/--
 **`EnvOK` of the cut environment of the row stage with the Boolean-block decoder** (`T = 98`, constant
`52428800000`; `envOK_envWRBb`).
-/
theorem envOK_envWRD : EnvOK (fun n p _ => YGen.RowDY.envWRD n p (RS.rCh n p)) 98 := by
  refine ⟨52428800000, fun n p _ => ⟨?_, YGen.RowDY.envWRD_tabOK _ _ _, YGen.RowDY.envWRD_zero _ _ _⟩⟩
  have h := YGen.RowDY.envWRD_B (rCh_leT n p)
  rwa [← pow_mul, show 131072 * Tb n p * 200 = 52428800000 * (n + p + 1) by unfold Tb; ring] at h

/--  **`EnvOKA` of the cut environment** (`W1jB.EnvOKA`; the promise is not used). -/
theorem envOKA_envWRD : W1jB.EnvOKA (fun n p _ => YGen.RowDY.envWRD n p (RS.rCh n p)) 98 := by
  obtain ⟨c, hc⟩ := envOK_envWRD
  exact ⟨c, fun n p Uin _ => hc n p Uin⟩

/-- `EnvOKA` at a larger `T`. -/
theorem envOKA_mono {E : (n p : ℕ) → UM n p → Env} {T T' : ℕ} (h : W1jB.EnvOKA E T) (hT : T ≤ T') :
    W1jB.EnvOKA E T' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n p Uin hA => ⟨(hc n p Uin hA).1, (hc n p Uin hA).2.1,
    fun t ht i => (hc n p Uin hA).2.2 t (hT.trans ht) i⟩⟩

/-- **The `EnvOKA` conjunct for `srd_envC_holds`**, at every `T ≥ 98`. -/
theorem envOKA_envWRD_ge {T : ℕ} (hT : 98 ≤ T) :
    W1jB.EnvOKA (fun n p _ => YGen.RowDY.envWRD n p (RS.rCh n p)) T :=
  envOKA_mono envOKA_envWRD hT

end W11p

end D11G

end IBC

end LinearQuerySynthesis
