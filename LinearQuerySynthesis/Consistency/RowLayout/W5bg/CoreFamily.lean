import LinearQuerySynthesis.Consistency.RowLayout.W5bg.ScheduledLayout
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 TwinRC SLC RowTwin W5bf RecordWordRowJoined

theorem coreFamily {TA TC TW TL : LProg} {cA cC CW CL : ℕ}
    (hTA : ∀ (W s L P KM A : ℕ), P.Prime → P ≤ 2 ^ (KM + A) →
      IsTwin TA 6 (fun xs _ => xs = W5bf.eA W s L P KM A)
        (fun _ _ => TwinLX.encLEs (((qp W s L P KM A).Dec 1 (L + 2)).map Refined.LX.LE.e))
        (fun _ => cA * (Gen.FqT.fqOps (qp W s L P KM A) + (s + 1) * (L + 1) * (P.size + 1) + KM + A + 1))
        (fun _ => (13 * IBC.LP.TC.fqM (qp W s L P KM A) 1 (L + 2) ^ 3).size + (64 * (s + L + 1) ^ 3).size +
          cA * (KM + A + P.size + 1)))
    (hTC : ∀ (S : Layout) (aE : ℕ), 1 ≤ S.R.W →
      IsTwin TC 6 (fun xs m => xs = [(S.R.W : ℤ), (S.R.s : ℤ), (S.R.L : ℤ), (S.D.o : ℤ), (aE : ℤ),
            ((TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)))
        (fun _ _ => encL S.pins)
        (fun _ => cC * (S.R.L + (TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)).length +
          S.D.o * S.R.W + 1) * (S.R.W + 1) ^ 2)
        (fun _ => (S.F.o + S.F.R.nQ + S.R.W).size + cC))
    (hTW : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TW 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CW * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CW))
    (hTL : ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ), (∀ g ∈ gs, g.Reads top) →
      IsTwin TL 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
          HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link b pins gs))
        (fun _ => CL * (pins.length + gs.length + 1)) (fun _ => (b + top).size + CL))
    : ∃ (T : LProg) (g : ℕ), ∀ (S : Layout) (aP aM : ℕ), S.P.Prime → S.P≤2^(S.KM+S.A) → 1≤S.R.W →
      PT T (W5bf.eC S aP aM) (Tables S aP aM) (encGtL S.gs) (Wlayout g S) (BLayout g S) := by
  let g₀ := 10*(cA+cC+(CW*(CL+28)+3*CL+46)+11622)^2
  let g := g₀+cA+1+47+cC+CW+CL
  refine ⟨coreP TA TC (joinP TW TL),g,?_⟩
  intro S aP aM hp hk hw
  have h := core_pt hTA hTC hTW hTL S aP aM hp hk hw
  have grow : g₀ ≤ g := by dsimp [g];omega
  have bound : g₀*(rowY S*(rowSm S+1)^4)≤Wlayout g S := Nat.mul_le_mul_right _ grow
  apply pt_mono h bound
  have hi : 1≤rowFitW S+1 := Nat.succ_pos _
  have consts : (47+cC+CW+CL) ≤ (47+cC+CW+CL)*(rowFitW S+1) := Nat.le_mul_of_pos_right _ hi
  have badd : (cA+1)*(rowFitW S+1) + (47+cC+CW+CL)*(rowFitW S+1) ≤ g*(rowFitW S+1) := by
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by dsimp [g];omega)
  have bs := Nat.size_le_size bound
  change (g₀*(rowY S*(rowSm S+1)^4)).size + (cA+1)*(rowFitW S+1)+47+cC+CW+CL ≤
    (Wlayout g S).size+g*(rowFitW S+1)
  omega

end LinearQuerySynthesis.RandomSubcubic.W5bgF
