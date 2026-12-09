import LinearQuerySynthesis.Consistency.RowLayout.W5bf.Core
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.Facts
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 RowTwin TwinRC SLC W5bf RecordWordRowJoined

def ExePrefix (S : Layout) := TwinLX.encLEs (S.D.es.map Refined.LX.LE.e)

theorem prefix_length (S : Layout) : (ExePrefix S).length ≤ 11610*rowY S := by
  have hm : HeapAt (⟨[], encL (preListS S) ++ encL (Gen.RowT.mgL S.R)⟩ : Mem) 0 (encL (preListS S)) ∧
      HeapAt (⟨[], encL (preListS S) ++ encL (Gen.RowT.mgL S.R)⟩ : Mem) 47 (encL (Gen.RowT.mgL S.R)) := by
    have h0 := heapAt_self (encL (preListS S) ++ encL (Gen.RowT.mgL S.R))
    have l47 : (encL (preListS S)).length=47 := by simp [encL,preListS]
    refine ⟨heapAt_take h0,?_⟩
    have hd := heapAt_drop h0
    rwa [l47] at hd
  have bound := out_le_work (preLets_pt S 0 47) (m:=⟨[],encL (preListS S) ++ encL (Gen.RowT.mgL S.R)⟩)
      rfl ⟨rfl,hm⟩
  change (ExePrefix S).length≤_ at bound
  apply le_trans bound
  clear bound hm
  change 2*2+7*2+11582*(Gen.RowT.rowOps S.R+1)+10 ≤ 11610*rowY S
  unfold rowY;omega

theorem vars_bound (S : Layout) :
    S.D.o ≤ 5*(rowY S*(rowSm S+1)) ∧ S.R.W+1≤rowSm S+1 ∧ S.R.K₁+S.R.K₂≤rowSm S := by
  let Y := rowY S
  let Z := rowSm S+1
  have eo : S.D.o = 3+S.R.s+(S.R.K₁+S.R.K₂+S.R.Kh+S.R.bF) := rfl
  have hy : 1≤Y := by unfold Y rowY;omega
  have hz : 1≤Z := Nat.succ_pos _
  have yy : Y≤Y*Z := Nat.le_mul_of_pos_right _ hz
  have zz : Z≤Y*Z := Nat.le_mul_of_pos_left _ hy
  have ss : S.R.s+1≤Y := by unfold Y rowY;omega
  have kk : S.R.K₁+S.R.K₂+S.R.Kh+S.R.bF≤rowSm S := by unfold rowSm;omega
  change S.D.o≤5*(Y*Z) ∧ _
  have zz' : rowSm S+1≤Y*Z := zz
  constructor
  · omega
  · unfold rowSm;omega

theorem preBudget (C W o e k p Y Z : ℕ) (y1 : 1≤Y) (z1 : 1≤Z)
    (hW : W+1≤Z) (ho : o≤5*(Y*Z)) (he : e≤11610*Y) (hk : k≤Z) (hp : p≤Z) :
    let A := Y*Z^4
    (2+6*k+7*(2*k)+C*(o+e+k+1)*(W+1)^2+10) ≤ (11617*C+32)*A ∧
      2+4*p ≤ 6*A ∧ (C*(o+e+1)*(W+1)^2) ≤ (11617*C)*A ∧ o*W≤5*A := by
  intro A
  let P := Y*Z
  have py : Y≤P := Nat.le_mul_of_pos_right _ z1
  have pz : Z≤P := Nat.le_mul_of_pos_left _ y1
  have zle : Z≤Z^4 := by simpa using Nat.pow_le_pow_right z1 (show 1≤4 by decide)
  have pa : P≤A := Nat.mul_le_mul_left _ zle
  have wa : (W+1)^2≤Z^2 := Nat.pow_le_pow_left hW 2
  have add : o+e+k+1≤11617*P := by omega
  have pref := Nat.mul_le_mul (Nat.mul_le_mul_left C add) wa
  have grow : P*Z^2≤A := by
    calc P*Z^2 = Y*Z^3 := by dsimp [P];ring
         _ ≤ A := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right z1 (by decide))
  have ful : C*(11617*P)*Z^2≤11617*C*A := by
    calc C*(11617*P)*Z^2 = 11617*C*(P*Z^2) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ grow
  have t := pref.trans ful
  have w2 : W≤Z^2 := by
    have h := Nat.pow_le_pow_right z1 (show 1≤2 by decide)
    simp only [pow_one] at h
    omega
  have om : o*W≤5*A := (Nat.mul_le_mul ho w2).trans ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left 5 grow))
  have mon := Nat.mul_le_mul_right ((W+1)^2) (Nat.mul_le_mul_left C (show o+e+1≤o+e+k+1 by omega))
  rw [Nat.add_mul]
  omega

end LinearQuerySynthesis.RandomSubcubic.W5bgF
