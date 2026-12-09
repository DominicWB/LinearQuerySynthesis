import LinearQuerySynthesis.RandomSubcubic.WiredPhaseEnum
import LinearQuerySynthesis.RandomSubcubic.AssembledBit

/-! Lift the grid index out of a whole live numbered encoder register.
This module uses exactly the homogeneous-product enumeration used in
OracleRecords.stageWordN. The quotient does not depend on the address's tag. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddressIndex
open Exec OracleRecords WiredPhaseGrid
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8192
abbrev Reg (C : Config) (i : ℕ) := EncReg (2^C.K) C.L (C.drop (i+1)) (Fin (dim C i))
    (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q)
abbrev count (C : Config) (i : ℕ) := Enum.card (Reg C i)
abbrev low (C : Config) (i : ℕ) := Enum.card (Scr C.K₁ C.K₂ C.Q × Bool) *
  Enum.card (WcT C.K₁ C.K₂ C.Q) * Enum.card (Fin (C.L+1) × Fin (dim C i))
def divisor (C : Config) (i : ℕ) := card C i * low C i
def point (C : Config) (i v : ℕ) (h : v/card C i < count C i) : Grid (2^C.K) C.L :=
  (Enum.equiv.symm ⟨v/card C i,h⟩ : Reg C i).2.1.1.1

theorem positive (C : Config) [NeZero C.Q] (i : ℕ) : 0<divisor C i := by
  have hq := NeZero.pos C.Q
  let d := dim C i
  have dpos := dimR_pos C.drop C.positive i
  let sc : Scr C.K₁ C.K₂ C.Q := ((0,(0,0)),⟨0,hq⟩)
  have pos {α : Type} [Enum α] (x : α) := (Nat.zero_le _).trans_lt (Enum.equiv x).isLt
  exact Nat.mul_pos (AssembledBit.card_pos C i) (Nat.mul_pos
    (Nat.mul_pos (pos (sc,false)) (pos (false,sc))) (pos ((0:Fin (C.L+1)),(⟨0,dpos⟩:Fin d))))

theorem point_number (C : Config) (i v : ℕ) (h : v/card C i<count C i) :
    number (point C i v h) = (v/divisor C i)%2^(C.K*(C.L+1)) := by
  let y : Reg C i := Enum.equiv.symm ⟨v/card C i,h⟩
  have en : (Enum.equiv y).val=v/card C i := by simp [y]
  obtain ⟨_,e₂⟩ := Enum.equiv_prod_of en
  obtain ⟨e₃,_⟩ := Enum.equiv_prod_of e₂
  obtain ⟨e₄,_⟩ := Enum.equiv_prod_of e₃
  obtain ⟨e₅,_⟩ := Enum.equiv_prod_of e₄
  let G := Enum.card (Grid (2^C.K) C.L)
  have hg : G=2^(C.K*(C.L+1)) := by
    change (2^C.K)*(2^C.K)^C.L = _
    rw [Nat.pow_mul,pow_succ];ring
  have hR : Enum.card (((Grid (2^C.K) C.L × (Fin (C.L+1) × Fin (dim C i))) ×
      WcT C.K₁ C.K₂ C.Q) × (Scr C.K₁ C.K₂ C.Q × Bool))=low C i*G := by
    simp only [low,G,Enum.card_prod];ring
  change (Enum.equiv y.2.1.1.1).val=_
  rw [e₅,hR,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  rw [show Enum.card (Scr C.K₁ C.K₂ C.Q × Bool)*(Enum.card (WcT C.K₁ C.K₂ C.Q)*
    Enum.card (Fin (C.L+1) × Fin (dim C i)))=low C i by rw [←Nat.mul_assoc]]
  rw [Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,hg,divisor]
end LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddressIndex
