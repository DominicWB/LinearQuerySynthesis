import LinearQuerySynthesis.RandomSubcubic.RecordWordPermAddress

/-! Cost of both permutation-tag payloads as a polynomial in bit widths,
including when the full numbered register has exponentially many states. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordWordPermAddress.Layout
open Exec OracleRecords WiredPhaseAddressIndex
variable {C : Config} [NeZero C.Q] (L : Layout C)

omit [NeZero C.Q] in
theorem factor : card C (L.i+1)=(L.k+L.s+C.L)*divr C L.i := by
  change count C L.i*card C L.i=_
  have e : count C L.i=(L.k+L.s+C.L)*Enum.card (Rest C L.i) := rfl
  rw [e,divr];ring

theorem local_width : L.d ≤ max (max L.U C.K₁) (card C (L.i+1)).size+1 := by
  have p := AssembledBit.card_pos C (L.i+1)
  rw [L.factor] at p
  have a : 0<L.k+L.s+C.L := by
    by_contra! e; rw [Nat.le_zero.mp e,zero_mul] at p; omega
  have b : 0<divr C L.i := by
    by_contra! e; rw [Nat.le_zero.mp e,mul_zero] at p; omega
  have dl : divr C L.i≤card C (L.i+1) := L.factor ▸ Nat.le_mul_of_pos_left _ a
  have kl : L.k+L.s≤card C (L.i+1) := L.factor ▸
    (Nat.le_add_right (L.k+L.s) C.L).trans (Nat.le_mul_of_pos_right _ b)
  have m := Nat.size_le_size dl
  have n := Nat.size_le_size kl
  unfold d
  omega

theorem resource : L.cost ≤ 15000*(max (max L.U C.K₁) (card C (L.i+1)).size+2)^2 := by
  let q := max (max L.U C.K₁) (card C (L.i+1)).size+2
  have bound := L.local_width
  have dw : SignedDivision.width L.d ≤ 11*q := by unfold SignedDivision.width q;omega
  have rw' : FrontPermutation.width L.d ≤ 6*q := by unfold FrontPermutation.width q;omega
  have p := Nat.pow_le_pow_left dw 2
  have r := Nat.pow_le_pow_left rw' 2
  have qq : 2≤q := by unfold q;omega
  have hq : q≤q^2 := by rw [pow_two];exact Nat.le_mul_of_pos_left _ (by omega)
  change L.cost ≤ 15000*q^2
  unfold cost
  nlinarith only [dw,rw',p,r,qq,hq]

end LinearQuerySynthesis.RandomSubcubic.RecordWordPermAddress.Layout
