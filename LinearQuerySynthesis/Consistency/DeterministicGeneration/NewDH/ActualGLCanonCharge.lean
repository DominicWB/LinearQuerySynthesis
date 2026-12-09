import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGHeader
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonWords

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

def blockK : ℕ := 500000000

theorem block_charge {Z v W S O a o na ng no B : ℕ} (pos : 0<S) (small : a≤S) (ob : o≤O)
    (args : na≤o) (gates : ng≤O) (width : no≤W) (budget : S*(O+1)+W+1≤B) (z1 : 1≤Z) :
    (8+ATY.KA 12 12*a*(o+1))*cB Z + (8*cB (Z+16) + (400000*S*(O+1)*cB (Z+16) +
      (24*cB (Z+16)*(no+1) + ((48*cB Z+8*cB (Z+16)) +
      (208*(na+ng+W+1)*W11aeT.U (Z+2) v+40*cB Z))))) ≤ blockK*B*(v+cB Z) := by
  let V:=v+cB Z
  let T:=B*V
  have off:=GLM.bumped_unit Z
  have u : W11aeT.U (Z+2) v ≤ 40*V := by dsimp only [V];unfold W11aeT.U cB;nlinarith
  have old : cB Z≤V := by dsimp only [V];omega
  have bump : cB (Z+16)≤1089*V := off.trans (Nat.mul_le_mul_left _ old)
  have x : a*(o+1)≤S*(O+1) := Nat.mul_le_mul small (by omega)
  have A : S*(O+1)≤B := by omega
  have O' : O+1≤S*(O+1) := Nat.le_mul_of_pos_left _ pos
  have one : V≤T := Nat.le_mul_of_pos_left _ (by omega)
  have bz : cB Z≤T:=old.trans one
  have b16 : cB (Z+16)≤1089*T := bump.trans (Nat.mul_le_mul_left _ one)
  have arg : (8+ATY.KA 12 12*a*(o+1))*cB Z≤184*T := by
    have co : 8+ATY.KA 12 12*a*(o+1)≤184*B := by
      rw [show ATY.KA 12 12=176 by decide,Nat.mul_assoc];omega
    exact (Nat.mul_le_mul co old).trans_eq (by dsimp only [T];ring)
  have gen : 400000*S*(O+1)*cB (Z+16)≤435600000*T := by
    have m:=Nat.mul_le_mul A bump
    calc
      _=400000*((S*(O+1))*cB (Z+16)) := by ring
      _≤400000*(B*(1089*V)) := Nat.mul_le_mul_left _ m
      _=_ := by dsimp only [T];ring
  have copy : 24*cB (Z+16)*(no+1)≤26136*T := by
    have m:=Nat.mul_le_mul (show no+1≤B by omega) bump
    calc
      _=24*((no+1)*cB (Z+16)) := by ring
      _≤24*(B*(1089*V)) := Nat.mul_le_mul_left _ m
      _=_ := by dsimp only [T];ring
  have emit : 208*(na+ng+W+1)*W11aeT.U (Z+2) v ≤ 16640*T := by
    have m:=Nat.mul_le_mul (show na+ng+W+1≤2*B by omega) u
    calc
      _=208*((na+ng+W+1)*W11aeT.U (Z+2) v) := by ring
      _≤208*((2*B)*(40*V)) := Nat.mul_le_mul_left _ m
      _=_ := by dsimp only [T];ring
  have last : blockK*B*(v+cB Z)=500000000*T := by change 500000000*B*V=500000000*(B*V);ring
  rw [last];omega

end LinearQuerySynthesis.IBC.D11G.GY.Block
