import LinearQuerySynthesis.Consistency.RowLayout.W5bf.Kit
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.PinCase
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.PrefixBudget
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.ScheduledLayout
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC SLC RowTwin RecordWordRowJoined
open LinearQuerySynthesis.RandomSubcubic.W5bf (out_le_work encGtL_length)

def cPin (CW CL : ℕ) := 500000*(CW+CL+1)

theorem pinBudget (CW CL : ℕ) (S : Layout) (left : Bool)
    (dg : 3*S.D.gs.length≤circuitW S CW) :
    preW S+7*(preCells S).length+(4+circuitW S CW+pinTime S CL left)+10 ≤ Wlayout (cPin CW CL) S ∧
    max (preB S) (max CW (pinBits S CL)) ≤ BLayout (cPin CW CL) S := by
  let Y := W5bf.rowY S
  let Z := rowSm S+1
  let A := Y*Z^4
  have y1 : 1≤Y := by unfold Y W5bf.rowY;omega
  have z1 : 1≤Z := Nat.succ_pos _
  have yp : Y≤A := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ z1)
  have pos : 1≤A := y1.trans yp
  have denom := vars_bound S
  obtain ⟨oo,ww,kk⟩ := denom
  have kk1 : pickK left S.R.K₁≤Z := by cases left <;> simp [pickK,Z]; omega
  have pad : pickK (!left) S.R.K₁≤Z := by cases left <;> simp [pickK,Z]; omega
  have kk2 : S.R.K₂≤Z := by unfold Z;omega
  have le := prefix_length S
  change (preCells S).length≤11610*Y at le
  obtain ⟨w1,rp,-,ow⟩ := preBudget CL S.R.W S.D.o (preCells S).length (pickK left S.R.K₁)
    (pickK (!left) S.R.K₁) Y Z y1 z1 ww oo le kk1 pad
  obtain ⟨w2,-,-,-⟩ := preBudget CL S.R.W S.D.o (preCells S).length S.R.K₂
    (pickK (!left) S.R.K₁) Y Z y1 z1 ww oo le kk2 pad
  obtain ⟨-,-,wc,-⟩ := preBudget CW S.R.W S.D.o (preCells S).length S.R.K₂
    (pickK (!left) S.R.K₁) Y Z y1 z1 ww oo le kk2 pad
  change locWork CL S.R.W S.D.o (preCells S).length _ ≤ (11617*CL+32)*A at w1 w2
  change circuitW S CW≤11617*CW*A at wc
  change 2+4*(pickK (!left) S.R.K₁)≤6*A at rp
  change S.D.o*S.R.W≤5*A at ow
  have pW : preW S≤11610*Y := by
    change 2*2+7*2+11582*(Gen.RowT.rowOps S.R+1)+10≤11610*W5bf.rowY S
    unfold W5bf.rowY;omega
  have hZ : Z≤Z^4 := by simpa using Nat.pow_le_pow_right z1 (show 1≤4 by decide)
  have oA : S.D.o≤5*A := oo.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left Y hZ))
  have ll : (preCells S).length≤11610*A := le.trans (Nat.mul_le_mul_left _ yp)
  have pr : preW S≤11610*A := pW.trans (Nat.mul_le_mul_left _ yp)
  have total : (cPin CW CL)*A=500000*(CW*A)+500000*(CL*A)+500000*A := by unfold cPin; ring
  have hloc : (11617*CL+32)*A = 11617*(CL*A)+32*A := by ring
  have hwc : 11617*CW*A=11617*(CW*A) := by ring
  rw [hloc] at w1 w2
  rw [hwc] at wc
  have cap : pinCap S ≤ cPin CW CL*A := by unfold pinCap; rw [total];omega
  have sz : (pinCap S).size≤ (Wlayout (cPin CW CL) S).size := Nat.size_le_size cap
  have bits : preB S ≤ rowFitW S+47 := by unfold preB rowFitW;omega
  have g1 : 1≤cPin CW CL := by unfold cPin;omega
  have g2 : CW+CL+50≤cPin CW CL := by unfold cPin;omega
  have g3 : cPin CW CL+rowFitW S ≤ cPin CW CL*(rowFitW S+1) := by
    have h := Nat.le_mul_of_pos_left (rowFitW S) g1
    rw [Nat.mul_succ];omega
  constructor
  · change preW S+7*(preCells S).length+(4+circuitW S CW+pinTime S CL left)+10 ≤ cPin CW CL*A
    unfold pinTime
    rw [total];omega
  · unfold pinBits BLayout
    omega

theorem pinCore_pt {TW TL : LProg} {CW CL : ℕ}
    (hTW : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TW 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CW * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CW))
    (hL : ∀ (Wd n : ℕ) (xs : List Refined.LX.LE) (o : List (ℕ × ℕ)) (a aO : ℕ),
      IsTwin TL 6 (fun ys m => ys = [(Wd : ℤ), (n : ℤ), (a : ℤ), ((TwinLX.encLEs xs).length : ℤ), (aO : ℤ),
          (o.length : ℤ)] ∧ HeapAt m a (TwinLX.encLEs xs) ∧ HeapAt m aO (encPr o) ∧
          Refined.LX.LLetsOK xs n ∧ 1 ≤ Wd ∧ ∀ q ∈ o, q.1 < n + xs.length ∧ q.2 < Wd)
        (fun _ _ => encL (o.map (TwinLX.lpo Wd n xs)))
        (fun _ => CL * (n + (TwinLX.encLEs xs).length + o.length + 1) * (Wd + 1) ^ 2) (fun _ => CL))
    (S : Layout) (aP aM : ℕ) (left : Bool) (hW : 1≤S.R.W) (h1 : S.R.K₁≤S.R.W) (h2 : S.R.K₂≤S.R.W) :
    PT (prefixCtx TW (pinCode left TL)) (e13 S aP aM) (Tables S aP aM)
      (pinsOut S left) (Wlayout (cPin CW CL) S) (BLayout (cPin CW CL) S) := by
  have hc := W5bf.out_le_work (hTW S.R.W S.D.o S.D.es 0)
    (xs:=[(S.R.W:ℤ),(S.D.o:ℤ),(0:ℤ),((preCells S).length:ℤ)]) (m:=⟨[],preCells S⟩) rfl
    ⟨rfl,W5bf.heapAt_self _,W5bf.letsOK_D S,hW⟩
  rw [LinearQuerySynthesis.RandomSubcubic.W5bf.encGtL_length] at hc
  obtain ⟨w,b⟩ := pinBudget CW CL S left hc
  exact pt_mono (prefixCtx_pt hTW S aP aM hW (fun aE=>pinCode_pt hL S aP aM aE left hW h1 h2)) w b

end LinearQuerySynthesis.RandomSubcubic.W5bgF
