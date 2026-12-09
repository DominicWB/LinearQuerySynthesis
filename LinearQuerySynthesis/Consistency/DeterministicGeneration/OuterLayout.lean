import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualPrepared
import LinearQuerySynthesis.Consistency.DeterministicGeneration.RunBlock
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.RegReloc
open Exec Gen SLC Refined Refined.YGen D11G.GLM F1bW1i F1bW1l F1bW1l.TwoW

/-- The descriptor and the argument array stay in the caller's frame.
    The gate store starts at the three arrays consumed by the block emitter. -/
def blockLayout (Y : Lay) (depth L : ℕ) : GLay :=
  fLay Y.g Y.T (Y.BB+12) (Y.AA+1) depth L

theorem block_context {Y : Lay} {L : ℕ} (depth : ℕ) (hL : L ≤ Y.D) :
    Y.CB + L ≤ (blockLayout Y depth L).b := by
  change Y.b+8+L ≤ Y.b+8+5*Y.D+12
  omega

/-- The address bound of the relocated interpreter follows from the outer frame and
    the original size of the template. Twelve extra address bits suffice. -/
theorem block_hyp {Y : Lay} {F : Fx} {KN KZ depth size L bump : ℕ} (H : HypB Y F KN KZ)
    (hL : L ≤ Y.D) (hd : depth ≤ 161*size) (hs : size < 2^F.Z) (bits : 12 ≤ bump) :
    GHyp (blockLayout Y depth L) (gparF F.E (F.Z+bump)) := by
  apply ghyp_fLay
  · omega
  · have h := H.ga
    change Y.g+2+2*Y.T ≤ Y.a+Y.D+1
    omega
  · have hf := H.fr
    have d : Y.D ≤ Y.BB := by change Y.D ≤ Y.b+8+5*Y.D; omega
    have bp : (2:ℕ)^12 ≤ 2^bump := Nat.pow_le_pow_right (by decide) bits
    norm_num at bp
    rw [pow_add]
    change Y.BB+12+22+21*depth+L+(Y.AA+1+7+4*depth) < _
    exact lt_of_lt_of_le (show Y.BB+12+22+21*depth+L+(Y.AA+1+7+4*depth) < 2^F.Z*4096 by omega)
      (Nat.mul_le_mul_left _ bp)

end LinearQuerySynthesis.IBC.RegReloc
