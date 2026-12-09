import LinearQuerySynthesis.Consistency.RowLayout.W5bf.Join
set_option autoImplicit false

/-!
# The joined row circuit of a layout from its numbers and two tables

`core_pt`: for a joined row layout `S` (with `P` prime, `P ≤ 2^(KM + A)`, `1 ≤ W`), the program
`coreP` writes `encGtL S.gs` from the ten parameters `W, s, L, P, KM, A, D.o, aPre, aMg, |mgL|`, the
numbers of the prefix (RowSubJ's `preList` form) at `aPre` and the table `RowT.mgL` at `aMg`:
the decoder's let-program (witness supplied by `decLets_twin`), the prefix's (`preLets_pt`), the prefix's input pins (`layPins_twin_explicit`), then the join (`join_pt`). Work `10 G² Y Z⁴` with `G = cA + cC + (CW * (CL + 28) + 3 * CL + 46) + 11622`
(from the four component-twin hypothesis constants `cA, cC, CW, CL`), `Y = fqOps + rowOps + s + 1`, `Z = rowSm S + 1`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5bf

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC RecordWordRowJoined RowTwin

/-- The row circuit of a layout. -/
def coreP (TA TC TJ : LProg) : LProg :=
  matP 10 (shiftP (TA.call 6 10 [av 0, av 1, av 2, av 3, av 4, av 5]) 10 1)
    (matP 13 (shiftP (preP.call 3 13 [av 7, av 8, av 9]) 13 1)
      (matP 16 (shiftP (TC.call 6 16 [av 0, av 1, av 2, av 6, av 12, av 10]) 16 1)
        (TJ.call 9 19 [av 0, av 2, av 6, av 12, av 10, av 15, av 13, av 18, av 16])))

/-- The parameters of the core. -/
def eC (S : Layout) (aPre aMg : ℕ) : List ℤ :=
  [(S.R.W : ℤ), (S.R.s : ℤ), (S.R.L : ℤ), (S.P : ℤ), (S.KM : ℤ), (S.A : ℤ), (S.D.o : ℤ), (aPre : ℤ),
    (aMg : ℤ), ((Gen.RowT.mgL S.R).length : ℤ)]

/-- The operation counts and the label count. -/
def rowY (S : Layout) : ℕ := Gen.FqT.fqOps S.F.R + Gen.RowT.rowOps S.R + S.R.s + 1

theorem core_arith (cA cC cJ Y Z WA e WB d o W L : ℕ) (hY : 1 ≤ Y) (hZ : 1 ≤ Z)
    (hWA : WA ≤ cA * (3 * (Y * Z ^ 2))) (he : e ≤ WA) (hWB : WB ≤ 11610 * Y) (hd : d ≤ WB)
    (ho : o ≤ 5 * (Y * Z)) (hW : W + 1 ≤ Z) (hL : L + 1 ≤ Z) :
    WA + 7 * e + (WB + 7 * d + (cC * (L + e + o * W + 1) * (W + 1) ^ 2 + 7 * (o * W) +
      cJ * (L + o + e + d + o * W + 1) * (W + 1) ^ 2 + 10) + 10) + 10 ≤
    10 * (cA + cC + cJ + 11622) ^ 2 * (Y * Z ^ 4) := by
  set G := cA + cC + cJ + 11622 with hG
  set p := Y * Z ^ 2 with hp
  set T := Y * Z ^ 4 with hT
  have hZ2 : Z ≤ Z ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hZ
  have hZ2' : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hZ
  have hYp : Y ≤ p := Nat.le_mul_of_pos_right _ hZ2'
  have hZp : Z ≤ p := le_trans hZ2 (Nat.le_mul_of_pos_left _ hY)
  have hYZp : Y * Z ≤ p := Nat.mul_le_mul_left _ hZ2
  have eT : T = p * Z ^ 2 := by rw [hT, hp]; ring
  have hpT : p ≤ T := by rw [eT]; exact Nat.le_mul_of_pos_right _ hZ2'
  have hcA : cA ≤ G := by omega
  have hcC : cC ≤ G := by omega
  have hcJ : cJ ≤ G := by omega
  have hGe : 11622 ≤ G := by omega
  -- the pieces in terms of p
  have hWAp : WA ≤ 3 * (G * p) := by
    calc WA ≤ cA * (3 * p) := hWA
      _ ≤ G * (3 * p) := Nat.mul_le_mul_right _ hcA
      _ = 3 * (G * p) := by ring
  have hWBp : WB ≤ G * p := by
    calc WB ≤ 11610 * Y := hWB
      _ ≤ G * p := Nat.mul_le_mul (by omega) hYp
  have hop : o ≤ 5 * p := by omega
  have hoW : o * W ≤ 5 * p := by
    calc o * W ≤ (5 * (Y * Z)) * Z := Nat.mul_le_mul ho (by omega)
      _ = 5 * p := by rw [hp]; ring
  have hW2 : (W + 1) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hW 2
  have hGp1 : p ≤ G * p := Nat.le_mul_of_pos_left _ (by omega)
  have hGp11 : 11 * p ≤ G * p := Nat.mul_le_mul_right _ (by omega)
  -- the pins
  have hC1 : L + e + o * W + 1 ≤ 4 * (G * p) := by omega
  have hC : cC * (L + e + o * W + 1) * (W + 1) ^ 2 ≤ 4 * (G * (G * T)) := by
    calc cC * (L + e + o * W + 1) * (W + 1) ^ 2 ≤ G * (4 * (G * p)) * Z ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hcC hC1) hW2
      _ = 4 * (G * (G * T)) := by rw [eT]; ring
  -- the join
  have hJ1 : L + o + e + d + o * W + 1 ≤ 5 * (G * p) := by omega
  have hJ : cJ * (L + o + e + d + o * W + 1) * (W + 1) ^ 2 ≤ 5 * (G * (G * T)) := by
    calc cJ * (L + o + e + d + o * W + 1) * (W + 1) ^ 2 ≤ G * (5 * (G * p)) * Z ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hcJ hJ1) hW2
      _ = 5 * (G * (G * T)) := by rw [eT]; ring
  have hGpT : G * p ≤ G * T := Nat.mul_le_mul_left _ hpT
  have hGT : 32 * (G * T) + 35 * T + 30 ≤ G * (G * T) := by
    have hT1 : 1 ≤ T := le_trans (le_trans hY hYp) hpT
    have h1 : 11622 * (G * T) ≤ G * (G * T) := Nat.mul_le_mul_right _ hGe
    have h2 : T ≤ G * T := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have e10 : 10 * G ^ 2 * T = 10 * (G * (G * T)) := by ring
  rw [e10]
  omega

theorem core_pt {TA TC TW TL : LProg} {cA cC CW CL : ℕ}
    (hTA : ∀ (W s L P KM A : ℕ), P.Prime → P ≤ 2 ^ (KM + A) →
      IsTwin TA 6 (fun xs _ => xs = eA W s L P KM A)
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
    (S : Layout) (aPre aMg : ℕ) (hP : S.P.Prime) (hPle : S.P ≤ 2 ^ (S.KM + S.A)) (hW : 1 ≤ S.R.W) :
    PT (coreP TA TC (joinP TW TL)) (eC S aPre aMg)
      (fun m => HeapAt m aPre (encL (preListS S)) ∧ HeapAt m aMg (encL (Gen.RowT.mgL S.R)))
      (encGtL S.gs)
      (10 * (cA + cC + (CW * (CL + 28) + 3 * CL + 46) + 11622) ^ 2 * (rowY S * (rowSm S + 1) ^ 4))
      ((10 * (cA + cC + (CW * (CL + 28) + 3 * CL + 46) + 11622) ^ 2 * (rowY S * (rowSm S + 1) ^ 4)).size +
        (cA + 1) * (rowFitW S + 1) + 47 + cC + CW + CL) := by
  set cJ := CW * (CL + 28) + 3 * CL + 46 with hcJ
  set Wc := 10 * (cA + cC + cJ + 11622) ^ 2 * (rowY S * (rowSm S + 1) ^ 4) with hWc
  set Bc := Wc.size + (cA + 1) * (rowFitW S + 1) + 47 + cC + CW + CL with hBc
  set EF := TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e) with hEF
  set ED := TwinLX.encLEs (S.D.es.map Refined.LX.LE.e) with hED
  set Pv := encL S.pins with hPv
  set WA := cA * (Gen.FqT.fqOps S.F.R + (S.R.s + 1) * (S.R.L + 1) * (S.P.size + 1) + S.KM + S.A + 1) with hWA
  set WB := 2 * 2 + 7 * 2 + 11582 * (Gen.RowT.rowOps S.R + 1) + 10 with hWB
  have lPins : S.pins.length = S.D.o * S.R.W := by
    show (RecordTerminalBatch.flat S.R.W S.D.o S.words).length = _
    simp [RecordTerminalBatch.flat]
  have lPv : Pv.length = S.D.o * S.R.W := by rw [hPv, encL_length, lPins]
  -- the lengths of the two let-programs
  have lEF : EF.length ≤ WA := by
    have := out_le_work (hTA S.R.W S.R.s S.R.L S.P S.KM S.A hP hPle)
      (xs := eA S.R.W S.R.s S.R.L S.P S.KM S.A) (m := ⟨[], []⟩) rfl rfl
    exact this
  have lED : ED.length ≤ WB := by
    have hm : HeapAt (⟨[], encL (preListS S) ++ encL (Gen.RowT.mgL S.R)⟩ : Mem) 0 (encL (preListS S)) ∧
        HeapAt (⟨[], encL (preListS S) ++ encL (Gen.RowT.mgL S.R)⟩ : Mem) 47 (encL (Gen.RowT.mgL S.R)) := by
      have h0 := heapAt_self (encL (preListS S) ++ encL (Gen.RowT.mgL S.R))
      have l47 : (encL (preListS S)).length = 47 := by simp [encL, preListS]
      refine ⟨heapAt_take h0, ?_⟩
      have := heapAt_drop h0
      rwa [l47] at this
    have := out_le_work (preLets_pt S 0 47) (m := ⟨[], encL (preListS S) ++ encL (Gen.RowT.mgL S.R)⟩)
      rfl ⟨rfl, hm⟩
    exact this
  -- the basic bounds
  have hY1 : 1 ≤ rowY S := by unfold rowY; omega
  have hsY : S.R.s + 1 ≤ rowY S := by unfold rowY; omega
  have hZW : S.R.W + 1 ≤ rowSm S + 1 := by unfold rowSm; omega
  have hZL : S.R.L + 1 ≤ rowSm S + 1 := by unfold rowSm; omega
  have hZP : S.P.size + 1 ≤ rowSm S + 1 := by unfold rowSm; omega
  have hZKA : S.KM + S.A + 1 ≤ rowSm S + 1 := by unfold rowSm; omega
  have hWAb : WA ≤ cA * (3 * (rowY S * (rowSm S + 1) ^ 2)) := by
    rw [hWA]
    refine Nat.mul_le_mul_left _ ?_
    have h1 : (S.R.s + 1) * (S.R.L + 1) * (S.P.size + 1) ≤ rowY S * (rowSm S + 1) ^ 2 := by
      rw [pow_two, ← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul hsY hZL) hZP
    have h2 : Gen.FqT.fqOps S.F.R ≤ rowY S * (rowSm S + 1) ^ 2 := by
      have : Gen.FqT.fqOps S.F.R ≤ rowY S := by unfold rowY; omega
      exact le_trans this (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
    have h3 : S.KM + S.A + 1 ≤ rowY S * (rowSm S + 1) ^ 2 := by
      have : rowSm S + 1 ≤ (rowSm S + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
      exact le_trans hZKA (le_trans this (Nat.le_mul_of_pos_left _ hY1))
    omega
  have hWBb : WB ≤ 11610 * rowY S := by
    have : Gen.RowT.rowOps S.R + 1 ≤ rowY S := by unfold rowY; omega
    rw [hWB]; omega
  have hoD : S.D.o ≤ 5 * (rowY S * (rowSm S + 1)) := by
    have e : S.D.o = 3 + S.R.s + (S.R.K₁ + S.R.K₂ + S.R.Kh + S.R.bF) := rfl
    have : S.R.K₁ + S.R.K₂ + S.R.Kh + S.R.bF ≤ rowSm S := by unfold rowSm; omega
    have h1 : rowY S + (rowSm S + 1) ≤ 2 * (rowY S * (rowSm S + 1)) := by
      have a1 : rowY S ≤ rowY S * (rowSm S + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have a2 : rowSm S + 1 ≤ rowY S * (rowSm S + 1) := Nat.le_mul_of_pos_left _ hY1
      omega
    omega
  have hJX : jX S = S.R.L + S.D.o + EF.length + ED.length + S.D.o * S.R.W + 1 := by
    rw [← lPins]; rfl
  have hWJc : cJ * jX S * (S.R.W + 1) ^ 2 +
      (WA + 7 * EF.length + (WB + 7 * ED.length + (cC * (S.R.L + EF.length + S.D.o * S.R.W + 1) *
        (S.R.W + 1) ^ 2 + 7 * (S.D.o * S.R.W) + 0 + 10) + 10) + 10) ≤ Wc := by
    have := core_arith cA cC cJ (rowY S) (rowSm S + 1) WA EF.length WB ED.length S.D.o S.R.W S.R.L hY1
      (by omega) hWAb lEF hWBb lED hoD hZW hZL
    rw [hJX, hWc]; omega
  -- the fit
  have hFW : (13 * IBC.LP.TC.fqM S.F.R S.F.pz S.F.o ^ 3).size + (64 * (S.R.s + S.R.L + 1) ^ 3).size +
      (17 * IBC.LP.TC.rwM S.R S.D.q S.D.m S.D.u S.D.ok S.D.o).size + (S.F.o + S.F.R.nQ + S.R.W + S.D.o).size +
      S.KM + S.A + S.P.size = rowFitW S := rfl
  have hcAf : cA * (S.KM + S.A + S.P.size + 1) ≤ cA * (rowFitW S + 1) := Nat.mul_le_mul_left _ (by omega)
  have hcAf' : (cA + 1) * (rowFitW S + 1) = cA * (rowFitW S + 1) + (rowFitW S + 1) := by ring
  have hFC : (S.F.o + S.F.R.nQ + S.R.W).size ≤ (S.F.o + S.F.R.nQ + S.R.W + S.D.o).size :=
    W5ag.size_le_of_le (by omega)
  set Q0 : Mem → Prop := fun m => HeapAt m aPre (encL (preListS S)) ∧ HeapAt m aMg (encL (Gen.RowT.mgL S.R))
    with hQ0
  have hQ0m : HMono Q0 := hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)
  set E1 : List ℤ → List ℤ := fun t => eC S aPre aMg ++ t with hE1
  -- the join
  have h3 : ∀ aEF aED aPins : ℕ,
      PT ((joinP TW TL).call 9 19 [av 0, av 2, av 6, av 12, av 10, av 15, av 13, av 18, av 16])
        (eC S aPre aMg ++ [(EF.length : ℤ), ((aEF + EF.length : ℕ) : ℤ), (aEF : ℤ)] ++
          [(ED.length : ℤ), ((aED + ED.length : ℕ) : ℤ), (aED : ℤ)] ++
          [(Pv.length : ℤ), ((aPins + Pv.length : ℕ) : ℤ), (aPins : ℤ)])
        (fun m => ((Q0 m ∧ HeapAt m aEF EF) ∧ HeapAt m aED ED) ∧ HeapAt m aPins Pv)
        (encGtL S.gs) (cJ * jX S * (S.R.W + 1) ^ 2) Bc := by
    intro aEF aED aPins
    have h := pt_call
      (L := eC S aPre aMg ++ [(EF.length : ℤ), ((aEF + EF.length : ℕ) : ℤ), (aEF : ℤ)] ++
          [(ED.length : ℤ), ((aED + ED.length : ℕ) : ℤ), (aED : ℤ)] ++
          [(Pv.length : ℤ), ((aPins + Pv.length : ℕ) : ℤ), (aPins : ℤ)])
      (Q := fun m => ((Q0 m ∧ HeapAt m aEF EF) ∧ HeapAt m aED ED) ∧ HeapAt m aPins Pv)
      (join_pt hTW hTL S aEF aED aPins hW) [av 0, av 2, av 6, av 12, av 10, av 15, av 13, av 18, av 16] rfl
      (by simp [Atom.WS, eC])
      (fun m hm => ⟨by simp [argVals, Atom.ev, eC, hEF, hED, hPv, encL], hm.1.1.2, hm.1.2, hm.2⟩)
      (fun _ _ => rfl)
    have e : (eC S aPre aMg ++ [(EF.length : ℤ), ((aEF + EF.length : ℕ) : ℤ), (aEF : ℤ)] ++
          [(ED.length : ℤ), ((aED + ED.length : ℕ) : ℤ), (aED : ℤ)] ++
          [(Pv.length : ℤ), ((aPins + Pv.length : ℕ) : ℤ), (aPins : ℤ)]).length = 19 := by simp [eC]
    rw [e] at h
    refine pt_mono h le_rfl (max_le ?_ (by simp [argsLmax, Atom.lmax]))
    change (cJ * jX S * (S.R.W + 1) ^ 2).size + CW + CL ≤ Bc
    have : (cJ * jX S * (S.R.W + 1) ^ 2).size ≤ Wc.size := W5ag.size_le_of_le (by omega)
    omega
  -- the pins
  have h2 : ∀ aEF aED : ℕ,
      PT (matP 16 (shiftP (TC.call 6 16 [av 0, av 1, av 2, av 6, av 12, av 10]) 16 1)
          ((joinP TW TL).call 9 19 [av 0, av 2, av 6, av 12, av 10, av 15, av 13, av 18, av 16]))
        (eC S aPre aMg ++ [(EF.length : ℤ), ((aEF + EF.length : ℕ) : ℤ), (aEF : ℤ)] ++
          [(ED.length : ℤ), ((aED + ED.length : ℕ) : ℤ), (aED : ℤ)])
        (fun m => (Q0 m ∧ HeapAt m aEF EF) ∧ HeapAt m aED ED)
        (encGtL S.gs)
        (cC * (S.R.L + EF.length + S.D.o * S.R.W + 1) * (S.R.W + 1) ^ 2 + 7 * Pv.length +
          cJ * jX S * (S.R.W + 1) ^ 2 + 10) Bc := by
    intro aEF aED
    have h := pt_call
      (L := eC S aPre aMg ++ [(EF.length : ℤ), ((aEF + EF.length : ℕ) : ℤ), (aEF : ℤ)] ++
          [(ED.length : ℤ), ((aED + ED.length : ℕ) : ℤ), (aED : ℤ)])
      (Q := fun m => (Q0 m ∧ HeapAt m aEF EF) ∧ HeapAt m aED ED) (o := Pv)
      (hTC S aEF hW) [av 0, av 1, av 2, av 6, av 12, av 10] rfl (by simp [Atom.WS, eC])
      (fun m hm => ⟨by simp [argVals, Atom.ev, eC, hEF], hm.1.2⟩) (fun _ _ => rfl)
    have e : (eC S aPre aMg ++ [(EF.length : ℤ), ((aEF + EF.length : ℕ) : ℤ), (aEF : ℤ)] ++
          [(ED.length : ℤ), ((aED + ED.length : ℕ) : ℤ), (aED : ℤ)]).length = 16 := by simp [eC]
    rw [e] at h
    have h' := pt_mono h (W' := cC * (S.R.L + EF.length + S.D.o * S.R.W + 1) * (S.R.W + 1) ^ 2) (by rw [hEF])
      (B' := Bc) (max_le (by omega) (by simp [argsLmax, Atom.lmax]))
    have hm := pt_mat (hmono_and (hmono_and hQ0m (hmono_heapAt _ _)) (hmono_heapAt _ _)) h' (h3 aEF aED)
    rw [e] at hm
    exact pt_maxB hm
  -- the prefix's let-program
  have h1 : ∀ aEF : ℕ,
      PT (matP 13 (shiftP (preP.call 3 13 [av 7, av 8, av 9]) 13 1)
          (matP 16 (shiftP (TC.call 6 16 [av 0, av 1, av 2, av 6, av 12, av 10]) 16 1)
            ((joinP TW TL).call 9 19 [av 0, av 2, av 6, av 12, av 10, av 15, av 13, av 18, av 16])))
        (eC S aPre aMg ++ [(EF.length : ℤ), ((aEF + EF.length : ℕ) : ℤ), (aEF : ℤ)])
        (fun m => Q0 m ∧ HeapAt m aEF EF)
        (encGtL S.gs)
        (WB + 7 * ED.length + (cC * (S.R.L + EF.length + S.D.o * S.R.W + 1) * (S.R.W + 1) ^ 2 + 7 * Pv.length +
          cJ * jX S * (S.R.W + 1) ^ 2 + 10) + 10) Bc := by
    intro aEF
    have h := pt_call
      (L := eC S aPre aMg ++ [(EF.length : ℤ), ((aEF + EF.length : ℕ) : ℤ), (aEF : ℤ)])
      (Q := fun m => Q0 m ∧ HeapAt m aEF EF) (o := ED)
      (preLets_pt S aPre aMg) [av 7, av 8, av 9] rfl (by simp [Atom.WS, eC])
      (fun m hm => ⟨by simp [argVals, Atom.ev, eC], hm.1⟩) (fun _ _ => rfl)
    have e : (eC S aPre aMg ++ [(EF.length : ℤ), ((aEF + EF.length : ℕ) : ℤ), (aEF : ℤ)]).length = 13 := by
      simp [eC]
    rw [e] at h
    have h' := pt_mono h (W' := WB) le_rfl (B' := Bc) (max_le ?_ (by simp [argsLmax, Atom.lmax]))
    · have hm := pt_mat (hmono_and hQ0m (hmono_heapAt _ _)) h' (h2 aEF)
      rw [e] at hm
      exact pt_maxB hm
    · omega
  -- the decoder's let-program
  have h := pt_call (L := eC S aPre aMg) (Q := Q0) (o := EF)
    (hTA S.R.W S.R.s S.R.L S.P S.KM S.A hP hPle) [av 0, av 1, av 2, av 3, av 4, av 5] rfl
    (by simp [Atom.WS, eC]) (fun m _ => by simp [argVals, Atom.ev, eC]) (fun _ _ => rfl)
  have e : (eC S aPre aMg).length = 10 := by simp [eC]
  rw [e] at h
  have h' := pt_mono h (W' := WA) le_rfl (B' := Bc) (max_le ?_ (by simp [argsLmax, Atom.lmax]))
  · have hm := pt_mat hQ0m h' h1
    rw [e] at hm
    refine pt_mono (pt_maxB hm) ?_ le_rfl
    rw [lPv]; omega
  · show (13 * IBC.LP.TC.fqM S.F.R S.F.pz S.F.o ^ 3).size + (64 * (S.R.s + S.R.L + 1) ^ 3).size +
      cA * (S.KM + S.A + S.P.size + 1) ≤ Bc
    omega

end W5bf

end RandomSubcubic

end LinearQuerySynthesis

