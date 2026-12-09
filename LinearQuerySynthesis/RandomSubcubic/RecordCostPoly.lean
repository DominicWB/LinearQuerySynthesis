import LinearQuerySynthesis.RandomSubcubic.RecordCostFront

/-! A polynomial bound for generating the physical decoder. Public radices
can be exponentially large as *integers*. The bound depends only on d, their
bit bound, and Z, the reserved wire-identifier width. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordCostPoly
open SLC Exec Gen RecordCostAddress ProductEmitter RecordCostFront
set_option maxHeartbeats 450000

def kb (d : ℕ) := 10*d+8
private theorem kit {d m : ℕ} (hm : m≤2^d) : kitBits d m ≤ kb d := by
  let v := 2^(5*d)
  have p : (2:ℕ)^d ≤ v := Nat.pow_le_pow_right (by decide) (by omega)
  have ld := Nat.lt_two_pow_self (n:=d)
  have pv : 1≤v := Nat.one_le_two_pow
  have p6 : (2:ℕ)^(5*d+6)=v*64 := by rw [pow_add];rfl
  have fit : 2^(5*d)+m+d+10 < 2^(5*d+6) := by rw [p6]; change v+m+d+10<v*64; omega
  have h := Nat.size_le.mpr fit
  dsimp [kitBits,kb]; omega

/-- A deliberately coarse polynomial bound on the bit width of small gate
indices, enough for the subcubic exponent in the matrix dimension. -/
def iw (d : ℕ) := PhysicalEmission.addressCap (W d) 1 22 + 1
private theorem ids (d : ℕ) : iz d ≤ iw d :=
  Nat.add_le_add_right (Nat.log2_le_self _) 1

def work (Z d : ℕ) :=
  let w := W d
  let M := maxG d
  ((6*d+5)*2+4)*cB (kb d+16)+40 +
  (44+w+1+(w+1)+22*(25*(w+1)^2)+4)*cB (iw d+w+2) +
  cN 0 1+162*cB Z+(12+3*M+9*w)*cB Z+M+6*w+1

theorem polynomial (Z K A d span R tags : ℕ) (hs : span≤2^d) (hr : R≤2^d) (ht : tags≤2^d) :
    bill Z K A d span R tags≤work Z d := by
  have cap : kb d+16≥d+1 := by dsimp [kb];omega
  have pt : 2^d < (2:ℕ)^(kb d+16) := Nat.pow_lt_pow_right (by decide) (by omega)
  have wk : W d<(2:ℕ)^(kb d+16) := by
    have a : d<2^d := Nat.lt_two_pow_self
    have b : 2^(d+4)≤(2:ℕ)^(kb d+16) := Nat.pow_le_pow_right (by decide) (by dsimp [kb];omega)
    rw [pow_add] at b; change (2:ℕ)^d*16≤_ at b
    dsimp [W,SignedDivision.width];omega
  have p11 : 11<(2:ℕ)^(kb d+16) := by
    have a : 2^4≤(2:ℕ)^(kb d+16) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have p1 : 1<(2:ℕ)^(kb d+16) := by omega
  have dcap := (Nat.lt_two_pow_self (n:=d)).trans pt
  have dk : 11*d<W d := by dsimp [W,SignedDivision.width]; omega
  have b1 := cN_le_cB p11 dcap
  have b2 := cN_le_cB (dk.trans wk) p1
  have b3 := cN_le_cB (ht.trans_lt pt) p1
  have b4 := cN_le_cB wk p1
  have k1 := cB_mono ((kit hs).trans (Nat.le_add_right (kb d) 16))
  have k2 := cB_mono ((kit hr).trans (Nat.le_add_right (kb d) 16))
  have z := cB_mono (Nat.add_le_add_right (Nat.add_le_add_right (ids d) (W d)) 2)
  have u := Nat.mul_le_mul_left (6*d+5) (Nat.add_le_add k1 k2)
  have v := Nat.mul_le_mul_left (44+W d+1+(W d+1)+22*(25*(W d+1)^2)+4) z
  let B := cB (kb d+16)
  have prep : prepBill d span R tags ≤ ((6*d+5)*2+4)*B+40 := by
    unfold prepBill
    change cN (SignedDivision.width d) 1≤B at b4
    have p : (6*d+5)*(cB (kitBits d span)+cB (kitBits d R))≤(6*d+5)*(B+B) := u
    calc
      _ ≤ (6*d+5)*(B+B)+B+B+B+B+40 := by omega
      _ = _ := by ring
  unfold bill work localBill
  dsimp only
  dsimp only [B] at prep
  omega

end LinearQuerySynthesis.RandomSubcubic.RecordCostPoly
