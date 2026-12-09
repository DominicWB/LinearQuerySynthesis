import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11j.RD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.AllInDW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.WireRS1
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11a.Y
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements

/-! # Stronger form: the gate count of the row stage for EVERY input -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireRD

open SLC SLC.WExp XC Exec Bin YC

/--
 **Every block of the Boolean-block decoder has at most `W` outputs** under the two width conditions of
the decoder inputs `LIn` (`hW`, `hEu`; no fixed point, field or grid point): the derivation of
`LIn.LevD_allIn` from `LevD_allInW`.
-/
theorem LevD_out_of {D : DecC.DPar} {pg o : ℕ} (hW' : D.XL * D.XL < 2 ^ (D.W - 1))
    (hEu : ∀ u < D.L, D.eu u ≤ D.es) : ∀ y ∈ D.LevD pg o, y.Out D.W := by
  have hXL : D.XL = D.s * 2 ^ (D.L + 1) + 2 ^ D.es + D.L * D.m + D.L + D.m + 4 := rfl
  have hX4 : 4 ≤ D.XL := by rw [hXL]; exact Nat.le_add_left _ _
  have hA : D.s * 2 ^ (D.L + 1) + D.L ≤ D.XL := by
    rw [hXL]; generalize D.s * 2 ^ (D.L + 1) = A; generalize 2 ^ D.es = B; omega
  have hB : 2 ^ D.es ≤ D.XL := by
    rw [hXL]; generalize D.s * 2 ^ (D.L + 1) = A; generalize 2 ^ D.es = B; omega
  have hX : D.XL < 2 ^ (D.W - 1) := lt_of_le_of_lt (Nat.le_mul_self _) hW'
  have h1 : 1 < D.W := by
    by_contra hc
    have e : D.W - 1 = 0 := by omega
    rw [e, pow_zero] at hX
    omega
  have hb : D.bS < D.W := by
    have := Nat.size_le.2 (lt_of_le_of_lt hA hX)
    show Nat.size (D.s * 2 ^ (D.L + 1) + D.L) < D.W
    omega
  have hes : D.es < D.W - 1 := by
    by_contra hc
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) (not_lt.1 hc)
    exact lt_irrefl _ (lt_of_le_of_lt (this.trans hB) hX)
  intro y hy
  have hy' := (DecC.DPar.LevD_allInW h1 hb (by omega)
    (fun u hu => lt_of_le_of_lt (hEu u hu) (by omega)) (fun _ => 0) y hy).1
  cases y with
  | x e => exact True.intro
  | bc args gs os => exact le_of_lt hy'.2

/-- **The decoder blocks of every level have at most `WWrS` outputs**, for every `n p r`. -/
theorem dec_out (n p r : ℕ) {i : ℕ} (hi : i < Prm.J n) :
    ∀ y ∈ (AddrR.dP n p (WireRS.WWrS n p r) i).LevD (WireR.gB n p r i) (WireR.oDe n p r i),
      y.Out (WireRS.WWrS n p r) := by
  have h := WireRS.Rl_ltS (n := n) (p := p) (r := r) hi
  have h1 : (AddrR.dP n p (WireRS.WWrS n p r) i).XL * (AddrR.dP n p (WireRS.WWrS n p r) i).XL ≤
      DecC.DPar.LIn.Rl (AddrR.dP n p (WireRS.WWrS n p r) i) := by
    unfold DecC.DPar.LIn.Rl; nlinarith
  exact LevD_out_of (lt_of_le_of_lt h1 h)
    (fun u hu => eu_le_estar (by omega) (by show u + 1 ≤ Prm.L n p; exact hu))

/-- **Every entry of the row stage has at most `WWrS` outputs** (word entries: no condition). -/
theorem progRD_out (n p r : ℕ) : ∀ y ∈ progRD n p r, y.Out (WireRS.WWrS n p r) := by
  intro y hy
  unfold progRD at hy
  simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hy
  rcases hy with (rfl | rfl | rfl) | hy | rfl
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · obtain ⟨i, hi, hm⟩ := mem_blksWD (n := n) (p := p) (r := r) _ hy
    unfold blkWD at hm
    simp only [List.map_cons, List.map_nil, List.map_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at hm
    rcases hm with (rfl | rfl | rfl | rfl) | hm | ⟨x, -, rfl⟩ | rfl
    · exact True.intro
    · exact True.intro
    · exact True.intro
    · exact True.intro
    · exact dec_out n p r hi y hm
    · exact True.intro
    · exact True.intro
  · exact True.intro

/-- **STRONGER FORM of the count of `stage_circuitRD`: the row stage has at most `2 + ylcost` gates for every
`n p r`** (no admissibility, no input). The fourth clause of the target `stage_circuitRD` is its instance. -/
theorem circRD_length_le (n p r : ℕ) :
    (circRD n p r).length ≤ 2 + ylcost (WireRS.WWrS n p r) (progRD n p r) := by
  unfold circRD
  exact yletCirc_length_le (progRD_ok n p r) (progRD_out n p r)

end WireRD

end Refined

end LinearQuerySynthesis
