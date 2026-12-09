import LinearQuerySynthesis.Consistency.RowLayout.W5bf.DecLets
set_option autoImplicit false

/-!
# The prefix let-program and the joined row circuit

* `preLets_pt`: from the used numbers of `RowT.prms` (RowSubJ's `preList` form) and the table
 `RowT.mgL` on the heap, `preP` writes the TwinLX encoding of the prefix `S.D.es` (`pre_twin`
 after writing the one-entry directory).
* `join_pt`: from the encodings of the decoder's and the prefix's let-programs and the prefix's input
 pins on the heap, `joinP` writes `encGtL S.gs = encGtL (S.F.gateList ++ link S.freqEnd S.pins
 S.D.gateList)` (`wcircLets_twin` three times, `link_twin` once).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5bf

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC RecordWordRowJoined

/-! ## The prefix's let-program -/

/-- The numbers of `RowT.prms` the prefix reads, `0` elsewhere (RowSubJ's `preList` at a layout). -/
def preListS (S : Layout) : List ℕ :=
  (List.range 47).map fun x => if x ∈ IBC.LP.TC.preIdx then
    (Gen.RowT.prms S.D.R S.D.q S.D.m S.D.u S.D.ok S.D.o).getD x 0 else 0

theorem preIdx_lt {x : ℕ} (hx : x ∈ IBC.LP.TC.preIdx) : x < 47 := by
  simp only [IBC.LP.TC.preIdx, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨y, ⟨hy, hy3⟩, rfl⟩ := hx
  have := IBC.LP.TC.usP_preP y hy
  omega

theorem prmAt_of_pre {m : Mem} {a : ℕ} (S : Layout) (h : HeapAt m a (encL (preListS S))) :
    IBC.LP.TC.PrmAt m a IBC.LP.TC.preIdx (Gen.RowT.prms S.D.R S.D.q S.D.m S.D.u S.D.ok S.D.o) := by
  intro i hi
  have hi47 := preIdx_lt hi
  have hl : (encL (preListS S)).length = 47 := by simp [encL, preListS]
  refine ⟨by have := h.1; omega, ?_⟩
  rw [h.2 i (by omega)]
  simp [encL, preListS, List.getD_eq_getElem?_getD, hi47, hi]

/-- The prefix's let-program from `aPre`, `aMg`, `|mgL|`. -/
def preP : LProg :=
  matP 3 (shiftP (outs [av 1, av 2]) 3 1)
    ((IBC.LP.TC.cP IBC.LP.TC.Y0 [] Gen.RowT.preP 4).call 4 6 [av 0, av 5, av 5, al 0])

theorem preLets_pt (S : Layout) (aPre aMg : ℕ) :
    PT preP [(aPre : ℤ), (aMg : ℤ), ((Gen.RowT.mgL S.R).length : ℤ)]
      (fun m => HeapAt m aPre (encL (preListS S)) ∧ HeapAt m aMg (encL (Gen.RowT.mgL S.R)))
      (TwinLX.encLEs (S.D.es.map Refined.LX.LE.e)) (2 * 2 + 7 * 2 + 11582 * (Gen.RowT.rowOps S.R + 1) + 10)
      ((17 * IBC.LP.TC.rwM S.R S.D.q S.D.m S.D.u S.D.ok S.D.o).size + 47) := by
  set B := (17 * IBC.LP.TC.rwM S.R S.D.q S.D.m S.D.u S.D.ok S.D.o).size + 47 with hB
  set L0 : List ℤ := [(aPre : ℤ), (aMg : ℤ), ((Gen.RowT.mgL S.R).length : ℤ)] with hL0
  have hO := pt_outs (L := L0)
    (Q := fun m => HeapAt m aPre (encL (preListS S)) ∧ HeapAt m aMg (encL (Gen.RowT.mgL S.R)))
    [av 1, av 2] (by simp [Atom.WS, L0])
  have hO' := pt_mono (pt_eq hO (o' := [(aMg : ℤ), ((Gen.RowT.mgL S.R).length : ℤ)]) (by simp [Atom.ev, L0]))
    (W' := 2 * 2) (B' := B) (by simp) (by simp [argsLmax, Atom.lmax])
  have hD : ∀ aD : ℕ, PT ((IBC.LP.TC.cP IBC.LP.TC.Y0 [] Gen.RowT.preP 4).call 4 6 [av 0, av 5, av 5, al 0])
      (L0 ++ [(([(aMg : ℤ), ((Gen.RowT.mgL S.R).length : ℤ)]).length : ℤ),
        ((aD + ([(aMg : ℤ), ((Gen.RowT.mgL S.R).length : ℤ)]).length : ℕ) : ℤ), (aD : ℤ)])
      (fun m => (HeapAt m aPre (encL (preListS S)) ∧ HeapAt m aMg (encL (Gen.RowT.mgL S.R))) ∧
        HeapAt m aD [(aMg : ℤ), ((Gen.RowT.mgL S.R).length : ℤ)])
      (TwinLX.encLEs (S.D.es.map Refined.LX.LE.e)) (11582 * (Gen.RowT.rowOps S.R + 1)) B := by
    intro aD
    have h := pt_call
      (L := L0 ++ [(([(aMg : ℤ), ((Gen.RowT.mgL S.R).length : ℤ)]).length : ℤ),
        ((aD + ([(aMg : ℤ), ((Gen.RowT.mgL S.R).length : ℤ)]).length : ℕ) : ℤ), (aD : ℤ)])
      (Q := fun m => (HeapAt m aPre (encL (preListS S)) ∧ HeapAt m aMg (encL (Gen.RowT.mgL S.R))) ∧
        HeapAt m aD [(aMg : ℤ), ((Gen.RowT.mgL S.R).length : ℤ)])
      (IBC.LP.TC.pre_twin S.D.R S.D.q S.D.m S.D.u S.D.ok S.D.o aPre aD aD)
      [av 0, av 5, av 5, al 0] rfl (by simp [Atom.WS, L0])
      (fun m hm => by
        refine ⟨by simp [argVals, Atom.ev, L0], prmAt_of_pre S hm.1.1, ?_⟩
        intro t ht
        have ht0 : t = 0 := by simpa [IBC.LP.TC.rwTab] using ht
        subst ht0
        have eR : S.D.R = S.R := rfl
        refine ⟨aMg, ?_, ?_⟩
        · simpa [IBC.LP.TC.rwTab, eR] using hm.2
        · simpa [IBC.LP.TC.rwTab, encL, eR] using hm.1.2)
      (fun _ _ => rfl)
    have e : (L0 ++ [(([(aMg : ℤ), ((Gen.RowT.mgL S.R).length : ℤ)]).length : ℤ),
        ((aD + ([(aMg : ℤ), ((Gen.RowT.mgL S.R).length : ℤ)]).length : ℕ) : ℤ), (aD : ℤ)]).length = 6 := by
      simp [L0]
    rw [e] at h
    exact pt_mono h le_rfl (max_le le_rfl (by simp [argsLmax, Atom.lmax]))
  have h := pt_mat (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)) hO' hD
  have e : L0.length = 3 := rfl
  rw [e] at h
  exact pt_maxB (pt_mono h (by simp) le_rfl)

/-! ## The joined row circuit -/

/-- The joined row circuit from `W, L, D.o`, the decoder's encoding (`aEF`, length), the prefix's
encoding (`aED`, length) and the prefix's input pins (`aPins`, length). -/
def joinP (TW TL : LProg) : LProg :=
  .bind .add (av 1) (al 2)
    (.count (shiftP (TW.call 4 10 [av 0, av 9, av 3, av 4]) 10 1)
      (matP 11 (shiftP (.seq (TW.call 4 11 [av 0, av 2, av 5, av 6]) (outs [al 0, al 0, al 0])) 11 1)
        (.bind .div (av 10) (al 3) (.bind .mul (av 9) (av 0) (.bind .add (av 15) (av 14)
          (.bind .div (av 11) (al 3)
            (.seq (TW.call 4 18 [av 0, av 9, av 3, av 4]) (TL.call 5 18 [av 16, av 7, av 8, av 13, av 17]))))))))

theorem letsOK_F (S : Layout) : LetsOK (S.F.R.Dec S.F.pz S.F.o) S.F.o := S.F.R.Dec_ok S.F.before

theorem letsOK_D (S : Layout) : LetsOK S.D.es S.D.o :=
  FbC.letsOK_ofFn (fun j => S.D.R.preE_vars S.D.earlier.1 S.D.earlier.2.1 S.D.earlier.2.2.1
    S.D.earlier.2.2.2 j.isLt)

theorem join_arith (CW CL L oD nEF nED nP W F D : ℕ)
    (hF : 3 * F ≤ CW * (L + 2 + nEF + 1) * (W + 1) ^ 2) (hD : 3 * D ≤ CW * (oD + nED + 1) * (W + 1) ^ 2) :
    let X := L + oD + nEF + nED + nP + 1
    let cJ := CW * (CL + 28) + 3 * CL + 46
    1 + (4 + CW * (L + 2 + nEF + 1) * (W + 1) ^ 2 + (CW * (oD + nED + 1) * (W + 1) ^ 2 + 2 * 3 +
        7 * (3 * (D + 1)) + (1 + (1 + (1 + (1 + (CW * (L + 2 + nEF + 1) * (W + 1) ^ 2 +
          CL * (nP + (D + 1) + 1)))))) + 10)) ≤ cJ * X * (W + 1) ^ 2 ∧
      (L + 2) * W + F + (oD * W + D + 1) ≤ cJ * X * (W + 1) ^ 2 ∧
      L + 2 + D + 1 ≤ cJ * X * (W + 1) ^ 2 := by
  intro X cJ
  set V := (W + 1) ^ 2 with hV
  have hV1 : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  have hWV : W ≤ V := by rw [hV, pow_two]; nlinarith
  set a := X * V with ha
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h1 : CW * (L + 2 + nEF + 1) * V ≤ 3 * (CW * a) := by
    rw [ha, show 3 * (CW * (X * V)) = CW * (3 * X) * V by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : CW * (oD + nED + 1) * V ≤ CW * a := by
    rw [ha, show CW * (X * V) = CW * X * V by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hDa : D ≤ CW * a := by omega
  have hFa : F ≤ CW * a := by omega
  have h3 : CL * (nP + (D + 1) + 1) ≤ CL * (CW * a) + 2 * (CL * a) := by
    have : nP + 2 ≤ 2 * a := by
      have : nP + 1 ≤ X := by omega
      have : X ≤ a := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have e : CL * (nP + (D + 1) + 1) = CL * D + CL * (nP + 2) := by ring
    rw [e]
    have := Nat.mul_le_mul_left CL hDa
    have := Nat.mul_le_mul_left CL this
    nlinarith [Nat.mul_le_mul_left CL hDa, Nat.mul_le_mul_left CL (show nP + 2 ≤ 2 * a by omega)]
  have h4 : (L + 2) * W ≤ 3 * a := by
    have : (L + 2) * W ≤ (3 * X) * V := Nat.mul_le_mul (by omega) hWV
    rw [ha]; nlinarith
  have h5 : oD * W ≤ a := by
    have : oD * W ≤ X * V := Nat.mul_le_mul (by omega) hWV
    rw [ha]; exact this
  have hXa : L + 2 + 1 ≤ 3 * a := by
    have : X ≤ a := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have e : cJ * X * V = CL * (CW * a) + 28 * (CW * a) + 3 * (CL * a) + 46 * a := by
    simp only [cJ, ha]; ring
  rw [e]
  refine ⟨by omega, by omega, by omega⟩

/-- The size measure of the join. -/
def jX (S : Layout) : ℕ :=
  S.R.L + S.D.o + (TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)).length +
    (TwinLX.encLEs (S.D.es.map Refined.LX.LE.e)).length + S.pins.length + 1

theorem join_pt {TW TL : LProg} {CW CL : ℕ}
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
    (S : Layout) (aEF aED aPins : ℕ) (hW : 1 ≤ S.R.W) :
    PT (joinP TW TL)
      [(S.R.W : ℤ), (S.R.L : ℤ), (S.D.o : ℤ), (aEF : ℤ),
        ((TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)).length : ℤ), (aED : ℤ),
        ((TwinLX.encLEs (S.D.es.map Refined.LX.LE.e)).length : ℤ), (aPins : ℤ), (S.pins.length : ℤ)]
      (fun m => HeapAt m aEF (TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)) ∧
        HeapAt m aED (TwinLX.encLEs (S.D.es.map Refined.LX.LE.e)) ∧ HeapAt m aPins (encL S.pins))
      (encGtL S.gs)
      ((CW * (CL + 28) + 3 * CL + 46) * jX S * (S.R.W + 1) ^ 2)
      (((CW * (CL + 28) + 3 * CL + 46) * jX S * (S.R.W + 1) ^ 2).size + CW + CL) := by
  set EF := TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e) with hEF
  set ED := TwinLX.encLEs (S.D.es.map Refined.LX.LE.e) with hED
  set Fg := S.F.gateList with hFg
  set Dg := S.D.gs with hDg
  set VG := encGtL S.D.gateList with hVG
  set M := (CW * (CL + 28) + 3 * CL + 46) * jX S * (S.R.W + 1) ^ 2 with hM
  set B := M.size + CW + CL with hB
  set top := S.D.o * S.R.W + Dg.length + 1 with htop
  set fE := (S.R.L + 2) * S.R.W + Fg.length with hfE
  have hokF : LetsOK (S.F.R.Dec S.F.pz S.F.o) (S.R.L + 2) := letsOK_F S
  have hokD : LetsOK S.D.es S.D.o := letsOK_D S
  -- the gate counts
  have cF : 3 * Fg.length ≤ CW * (S.R.L + 2 + EF.length + 1) * (S.R.W + 1) ^ 2 := by
    have := out_le_work (hTW S.R.W (S.R.L + 2) (S.F.R.Dec S.F.pz S.F.o) 0)
      (xs := [(S.R.W : ℤ), ((S.R.L + 2 : ℕ) : ℤ), (0 : ℤ), (EF.length : ℤ)]) (m := ⟨[], EF⟩) rfl
      ⟨rfl, heapAt_self EF, hokF, hW⟩
    rw [encGtL_length] at this; exact this
  have cD : 3 * Dg.length ≤ CW * (S.D.o + ED.length + 1) * (S.R.W + 1) ^ 2 := by
    have := out_le_work (hTW S.R.W S.D.o S.D.es 0)
      (xs := [(S.R.W : ℤ), (S.D.o : ℤ), (0 : ℤ), (ED.length : ℤ)]) (m := ⟨[], ED⟩) rfl
      ⟨rfl, heapAt_self ED, hokD, hW⟩
    rw [encGtL_length] at this; exact this
  obtain ⟨aW, aF, aL⟩ := join_arith CW CL S.R.L S.D.o EF.length ED.length S.pins.length S.R.W Fg.length
    Dg.length cF cD
  have hX : jX S = S.R.L + S.D.o + EF.length + ED.length + S.pins.length + 1 := rfl
  rw [← hX] at aW aF aL
  have hMB : M.size ≤ B := by omega
  have hv : ∀ x : ℕ, x ≤ M → ∀ Z, B ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z := fun x hx Z hZ => natAbs_lt_of hx hMB hZ
  have lDgl : S.D.gateList.length = Dg.length + 1 := by
    show (S.D.gs ++ [Gt.const 0]).length = _; simp [Dg]
  have lVG : VG.length = 3 * (Dg.length + 1) := by
    rw [hVG, encGtL_length, lDgl]
  have hreads : ∀ g ∈ S.D.gateList, g.Reads top := fun g hg => gateList_reads hW hokD g hg
  set Q0 : Mem → Prop := fun m => HeapAt m aEF EF ∧ HeapAt m aED ED ∧ HeapAt m aPins (encL S.pins) with hQ0
  have hQ0m : HMono Q0 := hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _))
  set E0 : List ℤ := [(S.R.W : ℤ), (S.R.L : ℤ), (S.D.o : ℤ), (aEF : ℤ), (EF.length : ℤ), (aED : ℤ),
    (ED.length : ℤ), (aPins : ℤ), (S.pins.length : ℤ)] with hE0
  set E2 : List ℤ := E0 ++ [((S.R.L + 2 : ℕ) : ℤ)] ++ [((encGtL Fg).length : ℤ)] with hE2
  -- the decoder circuit, then the link
  have h4 : ∀ aG : ℕ,
      PT (.seq (TW.call 4 18 [av 0, av 9, av 3, av 4]) (TL.call 5 18 [av 16, av 7, av 8, av 13, av 17]))
        (E2 ++ [(VG.length : ℤ), ((aG + VG.length : ℕ) : ℤ), (aG : ℤ)] ++ [(Fg.length : ℤ)] ++
          [(((S.R.L + 2) * S.R.W : ℕ) : ℤ)] ++ [(fE : ℤ)] ++ [(S.D.gateList.length : ℤ)])
        (fun m => Q0 m ∧ HeapAt m aG VG)
        (encGtL Fg ++ encGtL (WiredProduct.link fE S.pins S.D.gateList))
        (CW * (S.R.L + 2 + EF.length + 1) * (S.R.W + 1) ^ 2 + CL * (S.pins.length + S.D.gateList.length + 1))
        B := by
    intro aG
    have hQ1 : HMono (fun m => Q0 m ∧ HeapAt m aG VG) := hmono_and hQ0m (hmono_heapAt _ _)
    have hF := pt_call (L := E2 ++ [(VG.length : ℤ), ((aG + VG.length : ℕ) : ℤ), (aG : ℤ)] ++ [(Fg.length : ℤ)] ++
          [(((S.R.L + 2) * S.R.W : ℕ) : ℤ)] ++ [(fE : ℤ)] ++ [(S.D.gateList.length : ℤ)])
      (Q := fun m => Q0 m ∧ HeapAt m aG VG) (o := encGtL Fg)
      (hTW S.R.W (S.R.L + 2) (S.F.R.Dec S.F.pz S.F.o) aEF) [av 0, av 9, av 3, av 4] rfl
      (by simp [Atom.WS, E2, E0])
      (fun m hm => ⟨by simp [argVals, Atom.ev, E2, E0, hEF], hm.1.1, hokF, hW⟩) (fun _ _ => rfl)
    have hL := pt_call (L := E2 ++ [(VG.length : ℤ), ((aG + VG.length : ℕ) : ℤ), (aG : ℤ)] ++ [(Fg.length : ℤ)] ++
          [(((S.R.L + 2) * S.R.W : ℕ) : ℤ)] ++ [(fE : ℤ)] ++ [(S.D.gateList.length : ℤ)])
      (Q := fun m => Q0 m ∧ HeapAt m aG VG)
      (hTL fE top S.pins S.D.gateList aPins aG hreads) [av 16, av 7, av 8, av 13, av 17] rfl
      (by simp [Atom.WS, E2, E0])
      (fun m hm => ⟨by simp [argVals, Atom.ev, E2, E0], hm.1.2.2, hm.2⟩) (fun _ _ => rfl)
    have e : (E2 ++ [(VG.length : ℤ), ((aG + VG.length : ℕ) : ℤ), (aG : ℤ)] ++ [(Fg.length : ℤ)] ++
          [(((S.R.L + 2) * S.R.W : ℕ) : ℤ)] ++ [(fE : ℤ)] ++ [(S.D.gateList.length : ℤ)]).length = 18 := by
      simp [E2, E0]
    rw [e] at hF hL
    have hF' := pt_mono hF le_rfl (B' := B) (max_le (by omega) (by simp [argsLmax, Atom.lmax]))
    have hL' := pt_mono hL le_rfl (B' := B) (max_le ?_ (by simp [argsLmax, Atom.lmax]))
    · exact pt_maxB (pt_seq hQ1.stableM hF' hL')
    · have : (fE + top).size ≤ M.size := W5ag.size_le_of_le (by omega)
      omega
  -- the four numbers
  have h3 : ∀ aG : ℕ,
      PT (.bind .div (av 10) (al 3) (.bind .mul (av 9) (av 0) (.bind .add (av 15) (av 14)
          (.bind .div (av 11) (al 3)
            (.seq (TW.call 4 18 [av 0, av 9, av 3, av 4]) (TL.call 5 18 [av 16, av 7, av 8, av 13, av 17]))))))
        (E2 ++ [(VG.length : ℤ), ((aG + VG.length : ℕ) : ℤ), (aG : ℤ)])
        (fun m => Q0 m ∧ HeapAt m aG VG)
        (encGtL Fg ++ encGtL (WiredProduct.link fE S.pins S.D.gateList))
        (1 + (1 + (1 + (1 + (CW * (S.R.L + 2 + EF.length + 1) * (S.R.W + 1) ^ 2 +
          CL * (S.pins.length + S.D.gateList.length + 1)))))) B := by
    intro aG
    refine pt_bind .div (av 10) (al 3) (by simp [Atom.WS, E2, E0]) (by simp [Atom.WS]) (x := (Fg.length : ℤ))
      (by simp [Op.app, Atom.ev, E2, E0, encGtL_length]) ?_ (fun Z m hZ _ _ _ _ => hv _ (by omega) Z hZ)
    refine pt_bind .mul (av 9) (av 0) (by simp [Atom.WS, E2, E0]) (by simp [Atom.WS, E2, E0])
      (x := (((S.R.L + 2) * S.R.W : ℕ) : ℤ)) (by simp [Op.app, Atom.ev, E2, E0]) ?_
      (fun Z m hZ _ _ _ _ => hv _ (by omega) Z hZ)
    refine pt_bind .add (av 15) (av 14) (by simp [Atom.WS, E2, E0]) (by simp [Atom.WS, E2, E0])
      (x := (fE : ℤ)) (by simp [Op.app, Atom.ev, E2, E0, fE]) ?_
      (fun Z m hZ _ _ _ _ => hv _ (by omega) Z hZ)
    refine pt_bind .div (av 11) (al 3) (by simp [Atom.WS, E2, E0]) (by simp [Atom.WS])
      (x := (S.D.gateList.length : ℤ)) (by simp [Op.app, Atom.ev, E2, E0, lVG, lDgl]) (h4 aG)
      (fun Z m hZ _ _ _ _ => hv _ (by omega) Z hZ)
  -- the prefix circuit and its final constant, to the heap
  have hDc := pt_call (L := E2) (Q := Q0) (o := encGtL Dg)
    (hTW S.R.W S.D.o S.D.es aED) [av 0, av 2, av 5, av 6] rfl (by simp [Atom.WS, E2, E0])
    (fun m hm => ⟨by simp [argVals, Atom.ev, E2, E0, hED], hm.2.1, hokD, hW⟩) (fun _ _ => rfl)
  have eE2 : E2.length = 11 := by simp [E2, E0]
  rw [eE2] at hDc
  have hO := pt_outs (L := E2) (Q := Q0) [al 0, al 0, al 0] (by simp [Atom.WS])
  have hDO := pt_seq hQ0m.stableM hDc hO
  have hDO' := pt_mono (pt_eq hDO (o' := VG) (by
      rw [hVG, show S.D.gateList = Dg ++ [Gt.const 0] from rfl, encGtL_append]
      simp [Atom.ev, encGtL, encGt])) (W' := CW * (S.D.o + ED.length + 1) * (S.R.W + 1) ^ 2 + 2 * 3) (B' := B)
    (by simp [hED]) (max_le (max_le (by omega) (by simp [argsLmax, Atom.lmax])) (by simp [argsLmax, Atom.lmax]))
  have h2 := pt_mat hQ0m hDO' h3
  rw [eE2] at h2
  -- the decoder circuit, counted
  have hCF := pt_call (L := E0 ++ [((S.R.L + 2 : ℕ) : ℤ)]) (Q := Q0) (o := encGtL Fg)
    (hTW S.R.W (S.R.L + 2) (S.F.R.Dec S.F.pz S.F.o) aEF) [av 0, av 9, av 3, av 4] rfl
    (by simp [Atom.WS, E0])
    (fun m hm => ⟨by simp [argVals, Atom.ev, E0, hEF], hm.1, hokF, hW⟩) (fun _ _ => rfl)
  have eE1 : (E0 ++ [((S.R.L + 2 : ℕ) : ℤ)]).length = 10 := by simp [E0]
  rw [eE1] at hCF
  have hCF' := pt_mono hCF le_rfl (B' := B) (max_le (by omega) (by simp [argsLmax, Atom.lmax]))
  have h1 := pt_count hQ0m hCF' (pt_maxB h2)
  rw [eE1] at h1
  have h0 := pt_bind (L := E0) (Q := Q0) .add (av 1) (al 2) (by simp [Atom.WS, E0]) (by simp [Atom.WS])
    (x := ((S.R.L + 2 : ℕ) : ℤ)) (by simp [Op.app, Atom.ev, E0]) (pt_maxB h1)
    (fun Z m hZ _ _ _ _ => hv _ (by omega) Z hZ)
  refine pt_mono (pt_eq h0 ?_) ?_ le_rfl
  · rw [show S.gs = Fg ++ WiredProduct.link fE S.pins S.D.gateList from rfl, encGtL_append]
  · rw [lVG, lDgl]; exact aW

end W5bf

end RandomSubcubic

end LinearQuerySynthesis

