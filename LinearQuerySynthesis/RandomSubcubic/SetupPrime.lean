import LinearQuerySynthesis.RandomSubcubic.RecursiveTape
import LinearQuerySynthesis.Gen.ParamPrim
import LinearQuerySynthesis.Gen.CompileCost

/-! Compute (rather than assume) the public prime in the scheduled phase grid.
Costs refer to the deterministic project's indexed bit-operation model. -/
namespace LinearQuerySynthesis.RandomSubcubic.SetupPrime
open Exec Gen Gen.PrmC
def search (n L : ℕ) : Cnt ℕ := do
  let N ← pow2C n
  let v ← addN N L
  let first ← addN v 1
  nextPrimeC v first

theorem value (n L : ℕ) : (search n L).val=RecursiveSchedule.prime n L := by
  let v := 2^n+L
  let q := RecursiveSchedule.prime n L
  have spec : v<q ∧ q≤2*v ∧ q.Prime := Nat.find_spec (RecursiveSchedule.primeExists n L)
  have lo := nextPrimeL_spec v (v+1) q spec.2.2 spec.1 (by omega)
  have hi := nextPrimeL_le v (v+1) q spec.2.2 spec.1 (by omega)
  change _ = q
  simp only [search,val_bind,pow2C_val,addN_val,nextPrimeC_val]
  change nextPrimeL v (v+1)=q
  exact Nat.le_antisymm hi (Nat.find_min' (RecursiveSchedule.primeExists n L)
    ⟨lo.2.1,hi.trans spec.2.1,lo.1⟩)

def width (n L : ℕ) := 2*(n+L+4)
private theorem fits (n L : ℕ) :
    let v := 2^n+L
    (v+1+v+1)*(v+1+v+1)<2^width n L := by
  dsimp only
  have p : 2^n≤2^(n+L) := Nat.pow_le_pow_right (by decide) (by omega)
  have t : L<2^(n+L) := lt_of_le_of_lt (by omega : L≤n+L) Nat.lt_two_pow_self
  have big : 2^n+L+1+(2^n+L)+1<2^(n+L+4) := by
    rw [pow_add]; norm_num; omega
  rw [width,two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt big big

theorem cost (n L : ℕ) :
    (search n L).cost ≤ (n+2+6*(2^n+L)*(2*(2^n+L)+2))*cB (width n L) := by
  let v := 2^n+L
  let z := width n L
  have hw : 2≤z := by dsimp [z,width]; omega
  have big := fits n L
  have H : v+1+v+1<2^z := lt_of_le_of_lt (by dsimp [v]; nlinarith [Nat.zero_le (2^n)]) big
  have upper := nextPrimeC_cost_le hw v (v+1) big
  have p := pow2C_cost_le (Zc:=z) n (by dsimp [z,width]; omega)
  have vb : v<2^z := ((Nat.le_add_right v 1).trans ((Nat.le_add_right (v+1) v).trans (Nat.le_add_right _ 1))).trans_lt H
  have a := cN_le_cB ((Nat.le_add_right (2^n) L).trans_lt vb) ((Nat.le_add_left L (2^n)).trans_lt vb)
  have b := cN_le_cB vb (Nat.one_lt_two_pow (by omega))
  simp only [search,cost_bind,pow2C_val,addN_val,addN_cost]
  change (pow2C n).cost+(cN (2^n) L+(cN v 1+(nextPrimeC v (v+1)).cost)) ≤
    (n+2+6*v*(2*v+2))*cB z
  calc
    _ ≤ n*cB z+(cB z+(cB z+v*((v+1+v+1)*(6*cB z)))) := by omega
    _ = _ := by ring

/-- This is the very prime stored in the final randomised configuration. -/
theorem scheduled (C₀ n p : ℕ) :
    (search n (RecursiveSchedule.trunc n p)).val=(RecursiveSchedule.final C₀ n p).prime ∧
    (search n (RecursiveSchedule.trunc n p)).cost ≤
      (n+2+6*(2^n+RecursiveSchedule.trunc n p)*(2*(2^n+RecursiveSchedule.trunc n p)+2))*
        cB (width n (RecursiveSchedule.trunc n p)) :=
  ⟨value _ _,cost _ _⟩
end LinearQuerySynthesis.RandomSubcubic.SetupPrime
