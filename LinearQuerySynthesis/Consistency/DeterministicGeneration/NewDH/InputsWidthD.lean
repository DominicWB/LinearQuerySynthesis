import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsGenD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsLvD
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.EnvRB
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11p

open Exec Gen SLC Refined W1jB W1gd

/-- **The size width without the wide number.** -/
theorem bS_size (s L : ℕ) :
    Nat.size (s * 2 ^ (L + 1) + L) = if s = 0 then Nat.size L else Nat.size s + (L + 1) := by
  split_ifs with hs
  · subst hs; simp
  · have hpos : 0 < s := Nat.pos_of_ne_zero hs
    have h1 : 2 ^ (Nat.size s - 1) ≤ s := by
      have := (Nat.lt_size (m := Nat.size s - 1) (n := s)).1 (by
        have := Nat.size_pos.2 hpos; omega)
      exact this
    have h2 : s < 2 ^ Nat.size s := Nat.lt_size_self s
    have h3 : L < 2 ^ (L + 1) :=
      (Nat.lt_two_pow_self (n := L)).trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self L))
    have hsz : 1 ≤ Nat.size s := Nat.size_pos.2 hpos
    apply le_antisymm
    · rw [Nat.size_le]
      have e : 2 ^ (Nat.size s + (L + 1)) = 2 ^ Nat.size s * 2 ^ (L + 1) := pow_add _ _ _
      have h4 : (s + 1) * 2 ^ (L + 1) ≤ 2 ^ Nat.size s * 2 ^ (L + 1) := Nat.mul_le_mul_right _ h2
      nlinarith
    · have h5 : Nat.size s + (L + 1) - 1 < Nat.size (s * 2 ^ (L + 1) + L) := by
        rw [Nat.lt_size]
        have e : 2 ^ (Nat.size s + (L + 1) - 1) = 2 ^ (Nat.size s - 1) * 2 ^ (L + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [e]
        have := Nat.mul_le_mul_right (2 ^ (L + 1)) h1
        omega
      omega

/-- Table `6` of `envWRD`: `bS` of the decoder of level `y + 1` for `y < J`. -/
theorem tn6_eq (n p y : ℕ) : (EWD n p).tn 6 y = if y < Prm.J n then
    (if (WRowBT.Dl n p (RS.rCh n p) y).s = 0 then Nat.size (Prm.L n p)
      else Nat.size (WRowBT.Dl n p (RS.rCh n p) y).s + (Prm.L n p + 1)) else 0 := by
  show YGen.RowDY.tnRDb n p (RS.rCh n p) 6 y = _
  unfold YGen.RowDY.tnRDb
  rw [ite_eq_right (by decide), ite_eq_left rfl]
  by_cases hy : y < Prm.J n
  · rw [ite_eq_left hy, ite_eq_left hy]
    show Nat.size ((WRowBT.Dl n p (RS.rCh n p) y).s * 2 ^ (Prm.L n p + 1) + Prm.L n p) = _
    exact bS_size _ _
  · rw [ite_eq_right hy, ite_eq_right hy]

/-- Table `5` of `envWRD`: `size (x + 1)` of table `3`'s entry, on the entries `< J (L + 2)`. -/
theorem tn5_eq (n p y : ℕ) : (EWD n p).tn 5 y = if y < Prm.J n * (Prm.L n p + 2) then
    Nat.size ((EWD n p).tn 3 y + 1) else 0 := by
  show YGen.RowDY.tnRDb n p (RS.rCh n p) 5 y = _
  unfold YGen.RowDY.tnRDb
  rw [ite_eq_left rfl]
  split_ifs with hy
  · show DecC.DPar.bR _ = Nat.size (YGen.RowDY.tnRDb n p (RS.rCh n p) 3 y + 1)
    rw [YGen.RowDY.tnRDb_of n p _ (by decide) (by decide)]
    unfold WRowBT.tnRb
    rw [WRowBT.tnRng_rd n p _ (by norm_num) (by norm_num), ite_eq_left hy]
    rfl
  · rfl

end W11p

end D11G

end IBC

end LinearQuerySynthesis
