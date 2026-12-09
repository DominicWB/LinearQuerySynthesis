import LinearQuerySynthesis.Consistency.RowLayout.W5bg.NumsCont
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.PrefixBudget
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC SLC RowTwin RecordWordRowJoined

def cNums (CW g : ℕ) := g+500000*(CW+1)

theorem numsBudget (CW g : ℕ) (S : Layout) (hJ : S.gs.length≤Wlayout g S) :
    let v := Wlayout g S
    let G := cNums CW g
    preW S+7*(preCells S).length+(4+circuitW S CW+(4+v+14))+10 ≤ Wlayout G S ∧
    (numsCap S).size ≤ BLayout G S ∧ BLayout g S ≤ BLayout G S ∧
    preB S ≤ BLayout G S ∧ CW ≤ BLayout G S := by
  intro v G
  let Y := W5bf.rowY S
  let Z := rowSm S+1
  let X := Y*Z^4
  have y1 : 1≤Y := by unfold Y W5bf.rowY;omega
  have z1 : 1≤Z := Nat.succ_pos _
  have yp : Y≤X := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ z1)
  have pos : 1≤X := y1.trans yp
  have zp : Z≤X := (show Z≤Z^4 by simpa using Nat.pow_le_pow_right z1 (show 1≤4 by decide)).trans
    (Nat.le_mul_of_pos_left _ y1)
  obtain ⟨oo,ww,_⟩ := vars_bound S
  have le := prefix_length S
  change (preCells S).length≤11610*Y at le
  obtain ⟨-,-,wc,-⟩ := preBudget CW S.R.W S.D.o (preCells S).length 0 0 Y Z y1 z1 ww oo le (Nat.zero_le _) (Nat.zero_le _)
  change circuitW S CW≤11617*CW*X at wc
  have ll : (preCells S).length≤11610*X := le.trans (Nat.mul_le_mul_left _ yp)
  have pW : preW S≤11610*Y := by
    change 2*2+7*2+11582*(Gen.RowT.rowOps S.R+1)+10≤11610*W5bf.rowY S
    unfold W5bf.rowY;omega
  have pr : preW S≤11610*X := pW.trans (Nat.mul_le_mul_left _ yp)
  have grow : g≤G := by dsimp [G,cNums];omega
  have b : v≤Wlayout G S := Nat.mul_le_mul_right _ grow
  have hL : S.R.L≤Z := by unfold Z rowSm;omega
  have hW : S.R.W≤Z := by omega
  have m : (S.R.L+2)*S.R.W ≤ 3*X := by
    have zl : S.R.L+2≤3*Z := by omega
    have h := Nat.mul_le_mul zl hW
    have zx : Z^2 ≤ X := (Nat.pow_le_pow_right z1 (by decide)).trans (Nat.le_mul_of_pos_left _ y1)
    have t := Nat.mul_le_mul_left 3 zx
    rw [pow_two,←Nat.mul_assoc] at t
    exact h.trans t
  have total : Wlayout G S = g*X+500000*(CW*X)+500000*X := by change (g+500000*(CW+1))*X= _;ring
  have wc' : circuitW S CW≤11617*(CW*X) := by simpa only [Nat.mul_assoc] using wc
  change S.gs.length≤g*X at hJ
  have peak : numsCap S≤Wlayout G S := by unfold numsCap;rw [total];omega
  have fup : BLayout g S≤BLayout G S := Nat.add_le_add (Nat.size_le_size b) (Nat.mul_le_mul_right _ grow)
  have bits : preB S ≤ rowFitW S+47 := by unfold preB rowFitW;omega
  have g1 : 1≤G := by unfold G cNums;omega
  have g2 : CW+47≤G := by unfold G cNums;omega
  have g3 : G+rowFitW S≤G*(rowFitW S+1) := by
    have h := Nat.le_mul_of_pos_left (rowFitW S) g1
    rw [Nat.mul_succ];omega
  have pc := Nat.size_le_size peak
  refine ⟨?_,?_,fup,?_,?_⟩
  · rw [total];change preW S+7*(preCells S).length+(4+circuitW S CW+(4+g*X+14))+10≤_;omega
  · unfold BLayout; omega
  · unfold BLayout; omega
  · unfold BLayout; omega

end LinearQuerySynthesis.RandomSubcubic.W5bgF
