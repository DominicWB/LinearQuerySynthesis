import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.W11yCopy.Cost
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.Assemble
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.W11yCopy.Bridge
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

/-!
# Word entries through the proved `F1bV` machinery

Word-entry compilation (`wd_step`, `wd_arith`) connecting `F1bW1l.TwoW.xt_specV` to the Y compile state
in `DeterministicGeneration/CampW11af/W11yCopy/Bridge.lean` (`ycc`, `ynext`, `ynext_x_cache`) and the
cost measures in `DeterministicGeneration/CampW11af/W11yCopy/Cost.lean`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11y

open Exec Gen SLC Refined Refined.XC Refined.YC Refined.YGen F1bW1i F1bW1l F1bW1l.TwoW D12

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

/-- The one-entry Y step of a word entry template is the X step of its entry (shift `0`): gates, instructions,
register words and state. -/
theorem wd_step {F : Fx} (hsh : F.sh = 0) (cs : CS) (c : Cache) (x : RT.XT) (ctx : List ℕ) :
    (ycc F cs c [(YT.wd x).eval F.E ctx]).1.1 = (cs.cc F [xent F x ctx]).val.1.1 ∧
      (ycc F cs c [(YT.wd x).eval F.E ctx]).2.1.length = (cs.cc F [xent F x ctx]).val.2.1.length ∧
      (ynext F cs c [(YT.wd x).eval F.E ctx]).1 = cs.next F [xent F x ctx] := by
  have e : [(YT.wd x).eval F.E ctx] = [xent F x ctx].map YE.x := by rw [xent_sh0 hsh]; rfl
  obtain ⟨h1, -, -, h4, -⟩ := ycc_x F cs c [xent F x ctx]
  rw [e, h1, h4, List.length_map, ynext_x]
  exact ⟨rfl, rfl, rfl⟩


/-- The arithmetic of the pure form: the entry's evaluation `ob cB` and let-compile `(I + 1) cB` fit two more
traffic units (`1 ≤ S`). -/
theorem wd_arith {K S o G I W v c bg cb ev lc : ℕ} (hS : 1 ≤ S) (hev : ev ≤ o * c + S * bg * cb)
    (hlc : lc ≤ (I + 1) * c) :
    ev + lc + K * S * bg * cb + K * (S * (o + 1) + G + I * (W + 1)) * (v + c) ≤
      (K + 2) * (S * (o + 1) + G + I * (W + 1)) * (v + c) + (K + 2) * S * bg * cb := by
  have h1 : o * c + (I + 1) * c ≤ 2 * (S * (o + 1) + G + I * (W + 1)) * (v + c) := by
    have h2 : o + (I + 1) ≤ 2 * (S * (o + 1) + G + I * (W + 1)) := by
      have : o + 1 ≤ S * (o + 1) := Nat.le_mul_of_pos_left _ hS
      have : I ≤ I * (W + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    calc o * c + (I + 1) * c = (o + (I + 1)) * c := by ring
      _ ≤ 2 * (S * (o + 1) + G + I * (W + 1)) * c := Nat.mul_le_mul_right _ h2
      _ ≤ 2 * (S * (o + 1) + G + I * (W + 1)) * (v + c) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have e : (K + 2) * (S * (o + 1) + G + I * (W + 1)) * (v + c) + (K + 2) * S * bg * cb =
      K * (S * (o + 1) + G + I * (W + 1)) * (v + c) + K * S * bg * cb +
        2 * (S * (o + 1) + G + I * (W + 1)) * (v + c) + 2 * (S * bg * cb) := by ring
  have : S * bg * cb ≤ 2 * (S * bg * cb) := by omega
  omega


end W11y

end D11G

end IBC

end LinearQuerySynthesis
