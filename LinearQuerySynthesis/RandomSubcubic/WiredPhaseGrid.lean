import LinearQuerySynthesis.RandomSubcubic.OracleRecords
import LinearQuerySynthesis.RandomSubcubic.WiredRowsInput

/-! Exponents of the equal-register phase grid as ordinary modular dot products.
Each public coefficient is reduced modulo 2^K before it is multiplied, even if
the frequency prime exceeds that modulus. No prime-dependent width is assumed. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredPhaseGrid
open Exec
set_option maxHeartbeats 600000

def data {K L : ℕ} (z : Grid (2^K) L) (t : ℕ) : ℕ :=
  if h : t<L+1 then (Fin.cases (motive:=fun _ => ZMod (2^K)) z.1 z.2 (⟨t,h⟩:Fin (L+1))).val else 0

def grid {K L : ℕ} (z : Grid (2^K) L) (t : ℕ) : ℤ := data z t

def cf (K L s P j t : ℕ) : ℕ :=
  if h : j<s then data (freqVec (M:=2^K) (L:=L) P (⟨j,h⟩ : Fin s)) t else 0

theorem lt_mod {K L : ℕ} (z : Grid (2^K) L) (t : ℕ) : data z t<2^K := by
  unfold data
  split
  · exact ZMod.val_lt _
  · exact Nat.two_pow_pos _

theorem cf_lt (K L s P j t : ℕ) : cf K L s P j t <2^K := by
  unfold cf
  split
  · apply lt_mod
  · exact Nat.two_pow_pos _

theorem at_coordinate {K L : ℕ} (z : Grid (2^K) L) (t : Fin (L+1)) :
    ((data z t : ℕ): ZMod (2^K)) = Fin.cases z.1 z.2 t := by
  simp [data,t.isLt]

theorem dot {K L s : ℕ} (P : ℕ) (j : Fin s) (z : Grid (2^K) L) :
    (∑ t ∈ Finset.range (L+1), (cf K L s P j t : ℤ)*grid z t) % (2:ℤ)^K =
      ((pairing (freqVec (M:=2^K) (L:=L) P j) z).val:ℤ) := by
  let f := freqVec (M:=2^K) (L:=L) P j
  let T := ∑ t ∈ Finset.range (L+1), data f t * data z t
  have cast : ((T : ℕ):ZMod (2^K)) = pairing f z := by
    simp only [T,Nat.cast_sum,Nat.cast_mul]
    rw [Finset.sum_range]
    simp_rw [at_coordinate]
    rw [Fin.sum_univ_succ]
    rfl
  have val := congrArg ZMod.val cast
  rw [ZMod.val_natCast] at val
  have ht : (∑ t ∈ Finset.range (L+1), (cf K L s P j t : ℤ)*grid z t) = (T:ℤ) := by
    simp [cf,j.isLt,grid,T,f]
  rw [ht,←val]
  push_cast
  rfl

end LinearQuerySynthesis.RandomSubcubic.WiredPhaseGrid
