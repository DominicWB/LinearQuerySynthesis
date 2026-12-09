import LinearQuerySynthesis.RandomSubcubic.WiredPhaseGrid
import LinearQuerySynthesis.FbCirc.DecSpec

/-! The wire order used by the numbered register: the first coordinate
(the uniform phase) is the most significant block. All L power-sum
coordinates are little endian beneath it. No division circuit is needed
to extract the K-bit coordinates from a signed word for the grid index. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredPhaseGrid
open Exec

/-- Pinned to the equal-register enumeration used by OracleRecords. -/
def number {K L : ℕ} (z : Grid (2^K) L) := (Enum.equiv z).val

theorem number_lt {K L : ℕ} (z : Grid (2^K) L) : number z<2^(K*(L+1)) := by
  have g := (Enum.equiv z).isLt
  change number z < (2^K)*(2^K)^L at g
  rw [Nat.pow_mul,pow_succ];simpa [Nat.mul_comm] using g

def offset (K L t : ℕ) := K*(if t=0 then L else t-1)

theorem digit_mod (x K u : ℕ) (hu : u<K) : (x%2^K)/2^u%2 = x/2^u%2 := by
  have h : 2^K=(2:ℕ)^u*2^(K-u) := by rw [←Nat.pow_add];congr 1;omega
  rw [h,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd]
  exact dvd_pow_self 2 (by omega)

theorem enum_digit {K L : ℕ} (z : Grid (2^K) L) (G : ℕ) (h : (Enum.equiv z).val=G)
    (t : ℕ) (ht : t<L+1) (u : ℕ) (hu : u<K) :
    data z t / 2^u % 2 = G / 2^(offset K L t+u) % 2 := by
  obtain ⟨h0,hs⟩ := Enum.grid_digits (2^K) L h
  cases t with
  | zero =>
    simpa [data,offset,←Nat.pow_mul,pow_add,←Nat.div_div_eq_div_mul] using congrArg (fun j : ℕ => j/2^u%2) h0
  | succ t =>
    have ht' : t<L := by omega
    have eq : data z (t+1)=(z.2 ⟨t,ht'⟩).val := by
      unfold data; rw [dite_eq_left ht];rfl
    rw [eq,hs,digit_mod _ _ _ hu]
    simp [offset,←Nat.pow_mul,pow_add,←Nat.div_div_eq_div_mul]
end LinearQuerySynthesis.RandomSubcubic.WiredPhaseGrid
