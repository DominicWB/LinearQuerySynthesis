import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TAE
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.GenStmts
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.SchedB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEvW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Kit

set_option autoImplicit false

/-!
* `gS n p = ∑_{u < L} e_{u+1}` (the sum in `bgridBits`, the only part of the input width `nIn` that is not
 a closed form), `aG n p = [n, p, J, gS]`, `caG` its static bounds, **`atomsG`**;
* the number lists, reflected by the package's `aeL_def`: `firstE` (`CoreInB.nums`), `decE`
 (`prmDecW`), `qE` (`prmQ`), `srcE` (`prmSrcQ`), all well formed at degree `1`, coefficients `≤ 50000`;
* `lE` (`L` over `[n, p, J]`), `eEu` (`e_{u+1}` over `[L, u]`, **`eEu_val`**);
* **`ltG`**: every expression of a checked list is below `2^{50000 Tb + 2}`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ga

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-! ### The atoms -/

/-- The sum of the grid widths, `∑_{u < L} e_{u+1}`. -/
abbrev gS (n p : ℕ) : ℕ := ∑ u : Fin (Prm.L n p), eu (Prm.L n p) (u + 1)

/-- The atoms of the numbers of the first stages. -/
def aG (n p : ℕ) : List ℕ := [n, p, Prm.J n, gS n p]

/-- Their static bounds (`T = Prm.Tb n p`): `n, p, J ≤ T`, `gS ≤ T²` and `≤ 2^{2T}`. -/
def caG : List SB := [(1, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1), (1, 2, 2, 1)]

/--  **The numbers of `CoreInB.nums`**: `Wh, n_in, J, o_A, A_w`. -/
aeL_def firstE (n p : ℕ) : (aG n p) ↦ [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
  WireP.oA n p (RS.rCh n p), Aw n p]

/-- **The numbers of the decoder environment** `prmDecW`. -/
aeL_def decE (n p : ℕ) : (aG n p) ↦ FirstWT.prmDecW n p (RS.rCh n p)

/-- **The numbers of the permutation environment** `prmQ`. -/
aeL_def qE (n p : ℕ) : (aG n p) ↦ PermQT.prmQ n p

/-- **The numbers of the source environment** `prmSrcQ`. -/
aeL_def srcE (n p : ℕ) : (aG n p) ↦ PermQT.prmSrcQ n p (RS.rCh n p)

/-- The length `pwW` of the power table of the decoder. -/
aeL_def pwE (n p : ℕ) : (aG n p) ↦ [FirstWT.pwW n p]

/-- `L` over `[n, p, J]`. -/
ae_def lE (n p : ℕ) : ([n, p, Prm.J n]) ↦ (Prm.L n p)

/-- The small width `size L + 3` over `[n, p, J]`. -/
def eZs : AE := .add (.size lE) (.lit 3)

/-- `e_{u+1} = 1 + (size (L / (u + 1)) - 1)` over `[L, u]`. -/
def eEu : AE := .add (.lit 1) (.sub (.size (.div (.atom 0) (.add (.atom 1) (.lit 1)))) (.lit 1))

theorem firstE_wf : wfL 1 caG firstE = true := by decide
theorem firstE_mx : mxL caG firstE ≤ 50000 := by decide
theorem firstE_ops : opsL firstE ≤ 1000 := by decide
theorem decE_wf : wfL 1 caG decE = true := by decide
theorem decE_mx : mxL caG decE ≤ 50000 := by decide
theorem decE_ops : opsL decE ≤ 1000 := by decide
theorem qE_wf : wfL 1 caG qE = true := by decide
theorem qE_mx : mxL caG qE ≤ 50000 := by decide
theorem qE_ops : opsL qE ≤ 1000 := by decide
theorem srcE_wf : wfL 1 caG srcE = true := by decide
theorem srcE_mx : mxL caG srcE ≤ 50000 := by decide
theorem srcE_ops : opsL srcE ≤ 1000 := by decide
theorem pwE_wf : wfL 1 caG pwE = true := by decide
theorem pwE_mx : mxL caG pwE ≤ 50000 := by decide
theorem pwE_ops : opsL pwE ≤ 1000 := by decide
theorem lE_wf : lE.wf 1 PrmC.ca0 = true := by decide
theorem lE_mx : lE.mx PrmC.ca0 ≤ 50000 := by decide
theorem lE_ops : lE.ops ≤ 100 := by decide

/-! ### `e_u` as an expression -/


theorem eEu_val (L u : ℕ) : eEu.eval [L, u] = eu L (u + 1) := by
  simp only [eEu, eval, List.getD_cons_zero, List.getD_cons_succ, eu, _root_.LinearQuerySynthesis.Refined.GenS.FieldC.log2_eq_size_sub_one]

theorem eEu_ops : eEu.ops = 5 := rfl

theorem eu_le (L u : ℕ) : eu L u ≤ L + 1 := by
  unfold eu
  have := Nat.log_le_self 2 (L / u)
  have := Nat.div_le_self L u
  omega

/-- `e_{u+1}` meets the small width `size L + 3` for `u < L`. -/
theorem eEu_lt {L u : ℕ} (hu : u < L) : eEu.Lt [L, u] (L.size + 3) := by
  have hL : L < 2 ^ L.size := Nat.lt_size_self L
  have h8 : 2 ^ L.size * 8 = 2 ^ (L.size + 3) := by rw [pow_add]; norm_num
  have hd : L / (u + 1) ≤ L := Nat.div_le_self _ _
  have hs : (L / (u + 1)).size ≤ L.size := Nat.size_le_size hd
  have hsz : L.size < 2 ^ L.size := Nat.lt_two_pow_self
  refine ⟨?_, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · show 1 < 2 ^ (L.size + 3); omega
  · show L < 2 ^ (L.size + 3); omega
  · show u < 2 ^ (L.size + 3); omega
  · show 1 < 2 ^ (L.size + 3); omega
  · show u + 1 < 2 ^ (L.size + 3); omega
  · show 1 < 2 ^ (L.size + 3); omega
  · show 1 + ((L / (u + 1)).size - 1) < 2 ^ (L.size + 3); omega

/-! ### Static bounds -/

theorem gS_le (n p : ℕ) : gS n p ≤ Prm.L n p * (Prm.L n p + 1) := by
  calc gS n p ≤ ∑ _u : Fin (Prm.L n p), (Prm.L n p + 1) := Finset.sum_le_sum fun u _ => eu_le _ _
    _ = Prm.L n p * (Prm.L n p + 1) := by simp


theorem atomsG (n p : ℕ) : AtomsOK (Prm.Tb n p) (aG n p) caG := by
  obtain ⟨hn, hJ, hL, -⟩ := Prm.Tb_facts n p
  have hp : p ≤ Prm.Tb n p := by unfold Prm.Tb; omega
  have hg : gS n p ≤ Prm.Tb n p * Prm.Tb n p :=
    (gS_le n p).trans (Nat.mul_le_mul (by omega) (by omega))
  have hT : Prm.Tb n p < 2 ^ Prm.Tb n p := Nat.lt_two_pow_self
  have hgM : Meets (Prm.Tb n p) (gS n p) (1, 2, 2, 1) := by
    refine ⟨fun _ => by simpa [pow_two] using hg, fun _ => ?_⟩
    show gS n p ≤ 2 ^ (2 * Prm.Tb n p ^ 1)
    rw [pow_one, two_mul, pow_add]
    exact hg.trans (Nat.mul_le_mul hT.le hT.le)
  exact PrmC.atomsOK_cons (PrmC.meets_T (by omega)) (PrmC.atomsOK_cons (PrmC.meets_T hp)
    (PrmC.atomsOK_cons (PrmC.meets_T (by omega)) (PrmC.atomsOK_cons hgM PrmC.atomsOK_nil)))


/-- The value width of the numbers. -/
def ZG (n p : ℕ) : ℕ := 50000 * Prm.Tb n p + 2

theorem ZG_eq (n p : ℕ) : ZG n p = 100000000 * (n + p + 1) + 2 := by unfold ZG Prm.Tb; ring

/-- **Every expression of a checked list over `aG` is below `2^{ZG}`.** -/
theorem ltG {es : List AE} (hw : wfL 1 caG es = true) (hm : mxL caG es ≤ 50000) (n p : ℕ) :
    ∀ e ∈ es, e.Lt (aG n p) (ZG n p) := by
  intro e he
  have h1 : e.wf 1 caG = true := List.all_eq_true.1 hw e he
  have h2 : e.mx caG ≤ 50000 := (_root_.LinearQuerySynthesis.IBC.W12m.mx_le_mxL he).trans hm
  have := lt_of_static (by have := Prm.Tb_ge n p; omega) (atomsG n p) (by decide) e h1 h2
  rwa [pow_one] at this

theorem lE_lt (n p : ℕ) : lE.Lt [n, p, Prm.J n] (ZG n p) := by
  have := lt_of_static (by have := Prm.Tb_ge n p; omega) (PrmC.atoms0 n p) (by decide) lE
    lE_wf lE_mx
  rwa [pow_one] at this

theorem ZG_ge (n p : ℕ) : 100000002 ≤ ZG n p := by rw [ZG_eq]; nlinarith

theorem eZs_lt (n p : ℕ) : eZs.Lt [n, p, Prm.J n] (ZG n p) := by
  refine ⟨lE_lt n p, ?_, ?_⟩
  · show 3 < 2 ^ ZG n p
    have := ZG_ge n p
    have : 2 ^ 2 ≤ 2 ^ ZG n p := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · show (lE.eval [n, p, Prm.J n]).size + 3 < 2 ^ ZG n p
    have h1 : (lE.eval [n, p, Prm.J n]).size ≤ lE.eval [n, p, Prm.J n] := Nat.size_le.2 Nat.lt_two_pow_self
    rw [lE_val] at h1 ⊢
    have h2 := _root_.LinearQuerySynthesis.Prm.L1_le_T n p
    have h3 : Prm.Tb n p + 2 < 2 ^ ZG n p := by
      have : Prm.Tb n p + 2 ≤ ZG n p := by unfold ZG; omega
      exact lt_of_le_of_lt this Nat.lt_two_pow_self
    omega

theorem eZs_val (n p : ℕ) : eZs.eval [n, p, Prm.J n] = (Prm.L n p).size + 3 := by
  simp only [eZs, eval, lE_val]

theorem eZs_ops : eZs.ops = lE.ops + 2 := rfl

end W1ga

end IBC

end LinearQuerySynthesis

