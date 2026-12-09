import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ag.Pins0

set_option autoImplicit false

/-!
# The pins of one permutation-word read (`layPins`)

`pinsP Tq Tw To` (9 parameters `base, d, m, aR, W, k, s, K₁, K₂`) writes
`encL (layPins base d m reg k s K₁ K₂)`: it counts address quotient (`Tq`) and the front
permutation circuit (`Tw`) for the relabelling offsets, computes the output word of the circuit
with `compLetsOut_twin` (`To`) from the encoded let-program and the source table `range (W+2)`,
relabels its first `K₁` wires (`takeP`) and appends `K₂` zero pins (`zerosP`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5ag

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC

theorem word_len {d k s : ℕ} (hks : k + s ≤ 2 ^ d) :
    (FrontPermutation.word d k s).length = FrontPermutation.width d :=
  (FrontPermutation.rotate (x := 0) hks (Nat.zero_le _)).2.2.1

/-- **The pins of one read**: parameters `0 base, 1 d, 2 m, 3 aR, 4 W, 5 k, 6 s, 7 K₁, 8 K₂`. -/
def pinsP (Tq Tw To : LProg) : LProg :=
  .count (shiftP (Tq.call 5 9 [av 0, av 1, av 2, av 3, av 4]) 9 1)
    (.bind .div (av 9) (al 3)
      (.bind .add (av 0) (av 10)
        (.bind .mul (av 1) (al 2)
          (.bind .add (av 12) (al 8)
            (.bind .add (av 5) (av 6)
              (.bind .sub (av 13) (al 1)
                (matP 16 (shiftP (outs (fpAtoms (av 6) (av 5) (av 14) (av 15))) 16 1)
                  (.count (shiftP (Tw.call 4 19 [av 13, al 1, av 18, av 16]) 19 1)
                    (.bind .div (av 19) (al 3)
                      (.bind .add (av 13) (av 20)
                        (.bind .add (av 13) (al 1)
                          (.bind .add (av 13) (al 2)
                            (matP 24 (shiftP (rangeP.call 1 24 [av 23]) 24 1)
                              (matP 27 (shiftP (outs [al 1]) 27 1)
                                (matP 30 (shiftP (To.call 10 30
                                    [av 13, al 1, av 23, av 13, av 22, av 18, av 16, av 26, av 29, al 1]) 30 1)
                                  (.bind .monus (av 7) (av 30)
                                    (.bind .sub (av 7) (av 33)
                                      (.seq (takeP.call 4 35 [av 11, av 21, av 32, av 34])
                                        (zerosP.call 1 35 [av 8])))))))))))))))))))

/-! ## Environments of the pins -/

def P0 (base d m aR W k s K1 K2 : ℕ) : List ℤ :=
  [(base : ℤ), (d : ℤ), (m : ℤ), (aR : ℤ), (W : ℤ), (k : ℤ), (s : ℤ), (K1 : ℤ), (K2 : ℤ)]
def P1 (base d m aR W k s K1 K2 nq : ℕ) : List ℤ :=
  P0 base d m aR W k s K1 K2 ++ [((3 * nq : ℕ) : ℤ)]
def P2 (base d m aR W k s K1 K2 nq : ℕ) : List ℤ :=
  P1 base d m aR W k s K1 K2 nq ++ [(nq : ℤ)] ++ [((base + nq : ℕ) : ℤ)] ++ [((2 * d : ℕ) : ℤ)] ++ [((2 * d + 8 : ℕ) : ℤ)] ++
    [((k + s : ℕ) : ℤ)] ++ [((2 * d + 7 : ℕ) : ℤ)]
def P3 (base d m aR W k s K1 K2 nq aE : ℕ) : List ℤ :=
  P2 base d m aR W k s K1 K2 nq ++ [((76 : ℕ) : ℤ), ((aE + 76 : ℕ) : ℤ), (aE : ℤ)]
def P4 (base d m aR W k s K1 K2 nq aE nF : ℕ) : List ℤ :=
  P3 base d m aR W k s K1 K2 nq aE ++ [((3 * nF : ℕ) : ℤ)]
def P5 (base d m aR W k s K1 K2 nq aE nF : ℕ) : List ℤ :=
  P4 base d m aR W k s K1 K2 nq aE nF ++ [(nF : ℤ)] ++ [((2 * d + 8 + nF : ℕ) : ℤ)] ++ [((2 * d + 8 + 1 : ℕ) : ℤ)] ++
    [((2 * d + 8 + 2 : ℕ) : ℤ)]
def P6 (base d m aR W k s K1 K2 nq aE nF aT : ℕ) : List ℤ :=
  P5 base d m aR W k s K1 K2 nq aE nF ++ [((2 * d + 8 + 2 : ℕ) : ℤ), ((aT + (2 * d + 8 + 2) : ℕ) : ℤ), (aT : ℤ)]
def P7 (base d m aR W k s K1 K2 nq aE nF aT aU : ℕ) : List ℤ :=
  P6 base d m aR W k s K1 K2 nq aE nF aT ++ [((1 : ℕ) : ℤ), ((aU + 1 : ℕ) : ℤ), (aU : ℤ)]
def P8 (base d m aR W k s K1 K2 nq aE nF aT aU aW : ℕ) : List ℤ :=
  P7 base d m aR W k s K1 K2 nq aE nF aT aU ++ [((2 * d + 8 : ℕ) : ℤ), ((aW + (2 * d + 8) : ℕ) : ℤ), (aW : ℤ)]
def P9 (base d m aR W k s K1 K2 nq aE nF aT aU aW : ℕ) : List ℤ :=
  P8 base d m aR W k s K1 K2 nq aE nF aT aU aW ++ [((K1 - (2 * d + 8) : ℕ) : ℤ)] ++ [((min K1 (2 * d + 8) : ℕ) : ℤ)]
theorem P0_length (base d m aR W k s K1 K2 : ℕ) : (P0 base d m aR W k s K1 K2).length = 9 := by simp [P0]
theorem P1_length (base d m aR W k s K1 K2 nq : ℕ) : (P1 base d m aR W k s K1 K2 nq).length = 10 := by simp [P1, P0]
theorem P2_length (base d m aR W k s K1 K2 nq : ℕ) : (P2 base d m aR W k s K1 K2 nq).length = 16 := by simp [P2, P1, P0]
theorem P3_length (base d m aR W k s K1 K2 nq aE : ℕ) : (P3 base d m aR W k s K1 K2 nq aE).length = 19 := by simp [P3, P2, P1, P0]
theorem P4_length (base d m aR W k s K1 K2 nq aE nF : ℕ) : (P4 base d m aR W k s K1 K2 nq aE nF).length = 20 := by simp [P4, P3, P2, P1, P0]
theorem P5_length (base d m aR W k s K1 K2 nq aE nF : ℕ) : (P5 base d m aR W k s K1 K2 nq aE nF).length = 24 := by simp [P5, P4, P3, P2, P1, P0]
theorem P6_length (base d m aR W k s K1 K2 nq aE nF aT : ℕ) : (P6 base d m aR W k s K1 K2 nq aE nF aT).length = 27 := by simp [P6, P5, P4, P3, P2, P1, P0]
theorem P7_length (base d m aR W k s K1 K2 nq aE nF aT aU : ℕ) : (P7 base d m aR W k s K1 K2 nq aE nF aT aU).length = 30 := by simp [P7, P6, P5, P4, P3, P2, P1, P0]
theorem P8_length (base d m aR W k s K1 K2 nq aE nF aT aU aW : ℕ) : (P8 base d m aR W k s K1 K2 nq aE nF aT aU aW).length = 33 := by simp [P8, P7, P6, P5, P4, P3, P2, P1, P0]
theorem P9_length (base d m aR W k s K1 K2 nq aE nF aT aU aW : ℕ) : (P9 base d m aR W k s K1 K2 nq aE nF aT aU aW).length = 35 := by simp [P9, P8, P7, P6, P5, P4, P3, P2, P1, P0]

section Ev
variable (base d m aR W k s K1 K2 nq aE nF aT aU aW : ℕ)

theorem av_P0 : argVals (P0 base d m aR W k s K1 K2) [av 0, av 1, av 2, av 3, av 4] =
    [(base : ℤ), (d : ℤ), (m : ℤ), (aR : ℤ), (W : ℤ)] := by simp [argVals, Atom.ev, P0]
theorem hx_P1a : Op.app .div ((av 9).ev (P1 base d m aR W k s K1 K2 nq)) ((al 3).ev (P1 base d m aR W k s K1 K2 nq)) =
    (nq : ℤ) := by simp [Op.app, Atom.ev, P1, P0]
theorem hx_P1b : Op.app .add ((av 0).ev (P1 base d m aR W k s K1 K2 nq ++ [(nq : ℤ)]))
    ((av 10).ev (P1 base d m aR W k s K1 K2 nq ++ [(nq : ℤ)])) = ((base + nq : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, P1, P0]
theorem hx_P1c : Op.app .mul ((av 1).ev (P1 base d m aR W k s K1 K2 nq ++ [(nq : ℤ)] ++ [((base + nq : ℕ) : ℤ)]))
    ((al 2).ev (P1 base d m aR W k s K1 K2 nq ++ [(nq : ℤ)] ++ [((base + nq : ℕ) : ℤ)])) = ((2 * d : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, P1, P0]; ring
theorem hx_P1d : Op.app .add ((av 12).ev (P1 base d m aR W k s K1 K2 nq ++ [(nq : ℤ)] ++ [((base + nq : ℕ) : ℤ)] ++
      [((2 * d : ℕ) : ℤ)]))
    ((al 8).ev (P1 base d m aR W k s K1 K2 nq ++ [(nq : ℤ)] ++ [((base + nq : ℕ) : ℤ)] ++ [((2 * d : ℕ) : ℤ)])) =
    ((2 * d + 8 : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, P1, P0]
theorem hx_P1e : Op.app .add ((av 5).ev (P1 base d m aR W k s K1 K2 nq ++ [(nq : ℤ)] ++ [((base + nq : ℕ) : ℤ)] ++
      [((2 * d : ℕ) : ℤ)] ++ [((2 * d + 8 : ℕ) : ℤ)]))
    ((av 6).ev (P1 base d m aR W k s K1 K2 nq ++ [(nq : ℤ)] ++ [((base + nq : ℕ) : ℤ)] ++ [((2 * d : ℕ) : ℤ)] ++
      [((2 * d + 8 : ℕ) : ℤ)])) = ((k + s : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, P1, P0]
theorem hx_P1f : Op.app .sub ((av 13).ev (P1 base d m aR W k s K1 K2 nq ++ [(nq : ℤ)] ++ [((base + nq : ℕ) : ℤ)] ++
      [((2 * d : ℕ) : ℤ)] ++ [((2 * d + 8 : ℕ) : ℤ)] ++ [((k + s : ℕ) : ℤ)]))
    ((al 1).ev (P1 base d m aR W k s K1 K2 nq ++ [(nq : ℤ)] ++ [((base + nq : ℕ) : ℤ)] ++ [((2 * d : ℕ) : ℤ)] ++
      [((2 * d + 8 : ℕ) : ℤ)] ++ [((k + s : ℕ) : ℤ)])) = ((2 * d + 7 : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, P1, P0]; ring
theorem ev_P2_6 : (av 6).ev (P2 base d m aR W k s K1 K2 nq) = (s : ℤ) := by simp [Atom.ev, P2, P1, P0]
theorem ev_P2_5 : (av 5).ev (P2 base d m aR W k s K1 K2 nq) = (k : ℤ) := by simp [Atom.ev, P2, P1, P0]
theorem ev_P2_14 : (av 14).ev (P2 base d m aR W k s K1 K2 nq) = ((k + s : ℕ) : ℤ) := by simp [Atom.ev, P2, P1, P0]
theorem ev_P2_15 : (av 15).ev (P2 base d m aR W k s K1 K2 nq) = ((2 * d + 7 : ℕ) : ℤ) := by simp [Atom.ev, P2, P1, P0]
theorem av_P3 : argVals (P3 base d m aR W k s K1 K2 nq aE) [av 13, al 1, av 18, av 16] =
    [((2 * d + 8 : ℕ) : ℤ), ((1 : ℕ) : ℤ), (aE : ℤ), ((76 : ℕ) : ℤ)] := by simp [argVals, Atom.ev, P3, P2, P1, P0]
theorem hx_P4a : Op.app .div ((av 19).ev (P4 base d m aR W k s K1 K2 nq aE nF))
    ((al 3).ev (P4 base d m aR W k s K1 K2 nq aE nF)) = (nF : ℤ) := by simp [Op.app, Atom.ev, P4, P3, P2, P1, P0]
theorem hx_P4b : Op.app .add ((av 13).ev (P4 base d m aR W k s K1 K2 nq aE nF ++ [(nF : ℤ)]))
    ((av 20).ev (P4 base d m aR W k s K1 K2 nq aE nF ++ [(nF : ℤ)])) = ((2 * d + 8 + nF : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, P4, P3, P2, P1, P0]
theorem hx_P4c : Op.app .add ((av 13).ev (P4 base d m aR W k s K1 K2 nq aE nF ++ [(nF : ℤ)] ++
      [((2 * d + 8 + nF : ℕ) : ℤ)]))
    ((al 1).ev (P4 base d m aR W k s K1 K2 nq aE nF ++ [(nF : ℤ)] ++ [((2 * d + 8 + nF : ℕ) : ℤ)])) =
    ((2 * d + 8 + 1 : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, P4, P3, P2, P1, P0]
theorem hx_P4d : Op.app .add ((av 13).ev (P4 base d m aR W k s K1 K2 nq aE nF ++ [(nF : ℤ)] ++
      [((2 * d + 8 + nF : ℕ) : ℤ)] ++ [((2 * d + 8 + 1 : ℕ) : ℤ)]))
    ((al 2).ev (P4 base d m aR W k s K1 K2 nq aE nF ++ [(nF : ℤ)] ++ [((2 * d + 8 + nF : ℕ) : ℤ)] ++
      [((2 * d + 8 + 1 : ℕ) : ℤ)])) = ((2 * d + 8 + 2 : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, P4, P3, P2, P1, P0]
theorem av_P5 : argVals (P5 base d m aR W k s K1 K2 nq aE nF) [av 23] = [((2 * d + 8 + 2 : ℕ) : ℤ)] := by
  simp [argVals, Atom.ev, P5, P4, P3, P2, P1, P0]
theorem av_P7 : argVals (P7 base d m aR W k s K1 K2 nq aE nF aT aU)
    [av 13, al 1, av 23, av 13, av 22, av 18, av 16, av 26, av 29, al 1] =
    [((2 * d + 8 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((2 * d + 8 + 2 : ℕ) : ℤ), ((2 * d + 8 : ℕ) : ℤ),
      ((2 * d + 8 + 1 : ℕ) : ℤ), (aE : ℤ), ((76 : ℕ) : ℤ), (aT : ℤ), (aU : ℤ), ((1 : ℕ) : ℤ)] := by
  simp [argVals, Atom.ev, P7, P6, P5, P4, P3, P2, P1, P0]
theorem hx_P8a : Op.app .monus ((av 7).ev (P8 base d m aR W k s K1 K2 nq aE nF aT aU aW))
    ((av 30).ev (P8 base d m aR W k s K1 K2 nq aE nF aT aU aW)) = ((K1 - (2 * d + 8) : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, P8, P7, P6, P5, P4, P3, P2, P1, P0]; omega
theorem hx_P8b : Op.app .sub ((av 7).ev (P8 base d m aR W k s K1 K2 nq aE nF aT aU aW ++ [((K1 - (2 * d + 8) : ℕ) : ℤ)]))
    ((av 33).ev (P8 base d m aR W k s K1 K2 nq aE nF aT aU aW ++ [((K1 - (2 * d + 8) : ℕ) : ℤ)])) =
    ((min K1 (2 * d + 8) : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, P8, P7, P6, P5, P4, P3, P2, P1, P0]; omega
theorem av_P9a : argVals (P9 base d m aR W k s K1 K2 nq aE nF aT aU aW) [av 11, av 21, av 32, av 34] =
    [((base + nq : ℕ) : ℤ), ((2 * d + 8 + nF : ℕ) : ℤ), (aW : ℤ), ((min K1 (2 * d + 8) : ℕ) : ℤ)] := by
  simp [argVals, Atom.ev, P9, P8, P7, P6, P5, P4, P3, P2, P1, P0]
theorem av_P9b : argVals (P9 base d m aR W k s K1 K2 nq aE nF aT aU aW) [av 8] = [(K2 : ℤ)] := by
  simp [argVals, Atom.ev, P9, P8, P7, P6, P5, P4, P3, P2, P1, P0]

end Ev

/-! ## Bounds -/

/-- The constant of the pins' bounds. -/
def KP (Cq Cw Co : ℕ) : ℕ := 2 * Cq + 100 * Cw + 1000 * Co + 20000

/-- The numbers of the pins are at most `SP`. -/
def SP (Cq Cw Co base d m W k s K1 : ℕ) : ℕ := base + 4 * m + k + s + K1 + KP Cq Cw Co * (W + d + 9) ^ 3

/-- The fit width of the pins. -/
def BP (Cq Cw Co base d m W k s K1 : ℕ) : ℕ := (SP Cq Cw Co base d m W k s K1).size + KP Cq Cw Co

theorem KP_mul (Cq Cw Co X3 : ℕ) : KP Cq Cw Co * X3 = 2 * (Cq * X3) + 100 * (Cw * X3) + 1000 * (Co * X3) + 20000 * X3 := by
  unfold KP; ring

theorem layPins_eq (b p n K1 K2 : ℕ) (l : List ℕ) (hl : l.length = n) :
    encL ((l.take (min K1 n)).map (WiredProduct.port b p)) ++ encL (List.replicate K2 0) =
      encL ((l.map (WiredProduct.port b p)).take K1 ++ List.replicate K2 0) := by
  rw [← hl, ← List.take_take, List.take_length, ← List.map_take]
  simp [encL]

section Pins

variable {Tq Tw To : LProg} {Cq Cw Co : ℕ}

set_option maxHeartbeats 1000000 in
theorem pinsP_pt
    (hq : ∀ (base d m : ℕ) (ws : List ℕ) (a : ℕ),
      IsTwin Tq 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)] ∧
          HeapAt mm a (encL ws))
        (fun _ _ => encGtL (WiredPhaseQuot.gates base d m ws))
        (fun _ => Cq * (ws.length + (d + 1) ^ 2))
        (fun _ => (base + 4 * m + ws.length + Cq * (d + 1) ^ 2).size + Cq))
    (hw : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin Tw 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => Cw * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => Cw))
    (ho : ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ) (es : List WExp) (us : List ℕ) (aE aR aU : ℕ),
      IsTwin To 10 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (GateTwin.srcTab n R z0 z1)) ∧
          HeapAt m aU (encL us) ∧ LetsOK es n ∧ 1 ≤ W ∧ (∀ i < n, (R i).length = W) ∧
          ∀ u ∈ us, u < n + es.length)
        (fun _ _ => encL (us.flatMap fun u => (SLC.comp W z0 z1 k R n (letsProg n es)).2 (letsReg n es u)))
        (fun _ => Co * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) * (W + 1) ^ 3)
        (fun _ => (k + Co * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) *
          (W + 1) ^ 3).size + Co))
    (base d m aR W k s K1 K2 : ℕ) (reg : List ℕ) (Q : IBC.LP.Mem → Prop) (hQ : HMono Q)
    (hR : ∀ mm, Q mm → HeapAt mm aR (encL reg)) (hW : reg.length = W) (hd : 0 < d) (hm : 0 < m)
    (hmd : m ≤ 2 ^ d) (hks : k + s ≤ 2 ^ d) :
    PT (pinsP Tq Tw To) (P0 base d m aR W k s K1 K2) Q (encL (layPins base d m reg k s K1 K2))
      (KP Cq Cw Co * (W + d + 9) ^ 3 + 4 * K2) (BP Cq Cw Co base d m W k s K1) := by
  have hfd : FrontPermutation.width d = 2 * d + 8 := rfl
  have hwl : (FrontPermutation.word d k s).length = 2 * d + 8 := word_len hks
  have bq := poly_q (W := W) (quot_len base d m reg hd hm hmd)
  have bF := poly_F (W := W) (fp_length hks)
  have hBS : (SP Cq Cw Co base d m W k s K1).size ≤ (BP Cq Cw Co base d m W k s K1) := by unfold BP; omega
  have hKX : 20000 * (W + d + 9) ^ 3 ≤ KP Cq Cw Co * (W + d + 9) ^ 3 :=
    Nat.mul_le_mul_right _ (by unfold KP; omega)
  have hX1 : W + d + 9 ≤ (W + d + 9) ^ 3 := by
    calc W + d + 9 = (W + d + 9) ^ 1 := (pow_one _).symm
      _ ≤ (W + d + 9) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hv : ∀ (x : ℕ), x ≤ SP Cq Cw Co base d m W k s K1 → ∀ Z, (BP Cq Cw Co base d m W k s K1) ≤ Z →
      ((x : ℤ)).natAbs < 2 ^ Z := fun x hx Z hZ => natAbs_lt_of hx hBS hZ
  have hKB : ∀ C, C ≤ KP Cq Cw Co → C ≤ (BP Cq Cw Co base d m W k s K1) := fun C hC => by unfold BP; omega
  have hd3 : (d + 1) ^ 3 ≤ (W + d + 9) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hd2 : (d + 1) ^ 2 ≤ (W + d + 9) ^ 3 :=
    (Nat.pow_le_pow_left (show d + 1 ≤ W + d + 9 by omega) 2).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hK := KP_mul Cq Cw Co ((W + d + 9) ^ 3)
  have h29 : (2 * d + 9) ^ 3 ≤ 8 * (W + d + 9) ^ 3 := by
    have e1 : (2 * d + 9) ^ 3 ≤ (2 * (W + d + 9)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have e2 : (2 * (W + d + 9)) ^ 3 = 8 * (W + d + 9) ^ 3 := by ring
    omega
  have hCo : Co * 79 * (2 * d + 9) ^ 3 ≤ 632 * (Co * (W + d + 9) ^ 3) := by
    calc Co * 79 * (2 * d + 9) ^ 3 = 79 * (Co * (2 * d + 9) ^ 3) := by ring
      _ ≤ 79 * (Co * (8 * (W + d + 9) ^ 3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h29)
      _ = 632 * (Co * (W + d + 9) ^ 3) := by ring
  have hCw : Cw * 78 * (2 * d + 9) ^ 2 ≤ 78 * (Cw * (W + d + 9) ^ 3) := by
    have : (2 * d + 9) ^ 2 ≤ (W + d + 9) ^ 3 := by
      have e1 : (2 * d + 9) ^ 2 ≤ (2 * (W + d + 9)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have e2 : (2 * (W + d + 9)) ^ 2 = 4 * ((W + d + 9) * (W + d + 9)) := by ring
      have e3 : (W + d + 9) ^ 3 = (W + d + 9) * ((W + d + 9) * (W + d + 9)) := by ring
      have e4 : 4 * ((W + d + 9) * (W + d + 9)) ≤ (W + d + 9) * ((W + d + 9) * (W + d + 9)) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    calc Cw * 78 * (2 * d + 9) ^ 2 = 78 * (Cw * (2 * d + 9) ^ 2) := by ring
      _ ≤ 78 * (Cw * (W + d + 9) ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
  have hCq : Cq * (W + (d + 1) ^ 2) ≤ Cq * (W + d + 9) ^ 3 :=
    Nat.mul_le_mul_left _ (by
      have h2 : (d + 1) ^ 2 + W ≤ (W + d + 9) ^ 2 + (W + d + 9) := by
        have := Nat.pow_le_pow_left (show d + 1 ≤ W + d + 9 by omega) 2; omega
      have h3 : (W + d + 9) ^ 2 + (W + d + 9) ≤ (W + d + 9) ^ 3 := by
        have e : (W + d + 9) ^ 3 = (W + d + 9) * (W + d + 9) ^ 2 := by ring
        have e2 : (W + d + 9) ^ 2 = (W + d + 9) * (W + d + 9) := by ring
        rw [e, e2]
        have : 2 ≤ W + d + 9 := by omega
        nlinarith
      omega)
  have hCq2 : Cq * (d + 1) ^ 2 ≤ Cq * (W + d + 9) ^ 3 := Nat.mul_le_mul_left _ hd2
  -- layer 9: relabel the first `K₁` wires, then the zero pins
  have L9 : ∀ aE aT aU aW : ℕ,
      PT (.seq (takeP.call 4 35 [av 11, av 21, av 32, av 34]) (zerosP.call 1 35 [av 8])) (P9 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE (FrontPermutation.gates d k s).length aT aU aW) (fun mm => (((Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)) ∧ HeapAt mm aT (encL (List.range (2 * d + 8 + 2)))) ∧
          HeapAt mm aU (encL [1])) ∧ HeapAt mm aW (encL (FrontPermutation.word d k s)))
        (encL (layPins base d m reg k s K1 K2)) (2 + 10 * min K1 (2 * d + 8) + (2 + 4 * K2)) (BP Cq Cw Co base d m W k s K1) := by
    intro aE aT aU aW
    have h1 := pt_call (L := P9 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE (FrontPermutation.gates d k s).length aT aU aW) (Q := (fun mm => (((Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)) ∧ HeapAt mm aT (encL (List.range (2 * d + 8 + 2)))) ∧
          HeapAt mm aU (encL [1])) ∧ HeapAt mm aW (encL (FrontPermutation.word d k s))))
      (takeP_pt (base + (WiredPhaseQuot.gates base d m reg).length) (2 * d + 8 + (FrontPermutation.gates d k s).length) aW (min K1 (2 * d + 8)) (FrontPermutation.word d k s) (by rw [hwl]; omega))
      [av 11, av 21, av 32, av 34] rfl (by simp [Atom.WS, P9_length])
      (fun mm hmm => ⟨by rw [av_P9a], hmm.2⟩) (fun _ _ => rfl)
    have h2 := pt_call (L := P9 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE (FrontPermutation.gates d k s).length aT aU aW) (Q := (fun mm => (((Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)) ∧ HeapAt mm aT (encL (List.range (2 * d + 8 + 2)))) ∧
          HeapAt mm aU (encL [1])) ∧ HeapAt mm aW (encL (FrontPermutation.word d k s))))
      (zerosP_pt K2 (fun _ => True) (fun _ _ _ _ => trivial)) [av 8] rfl (by simp [Atom.WS, P9_length])
      (fun mm _ => ⟨by rw [av_P9b], trivial⟩) (fun _ _ => rfl)
    rw [P9_length] at h1 h2
    have hS : StableM (fun mm => (((Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)) ∧ HeapAt mm aT (encL (List.range (2 * d + 8 + 2)))) ∧
          HeapAt mm aU (encL [1])) ∧ HeapAt mm aW (encL (FrontPermutation.word d k s))) :=
      (hmono_and (hmono_and (hmono_and (hmono_and hQ (hmono_heapAt _ _)) (hmono_heapAt _ _)) (hmono_heapAt _ _))
        (hmono_heapAt _ _)).stableM
    have h12 := pt_seq hS (pt_mono h1 le_rfl (B' := (BP Cq Cw Co base d m W k s K1)) (max_le (by
        unfold BP
        refine Nat.le_add_right_of_le (size_le_of_le ?_)
        unfold SP; omega) (by simp [argsLmax, Atom.lmax])))
      (pt_mono h2 le_rfl (B' := (BP Cq Cw Co base d m W k s K1)) (max_le (Nat.zero_le _) (by simp [argsLmax, Atom.lmax])))
    refine pt_maxB (pt_eq h12 ?_)
    unfold layPins
    rw [hfd]
    exact layPins_eq (base + (WiredPhaseQuot.gates base d m reg).length)
      (2 * d + 8 + (FrontPermutation.gates d k s).length) (2 * d + 8) K1 K2 _ hwl
  -- layer 8: `K₁ ∸ W` and `min K₁ W`
  have L8 : ∀ aE aT aU aW : ℕ,
      PT (.bind .monus (av 7) (av 30) (.bind .sub (av 7) (av 33) (.seq (takeP.call 4 35 [av 11, av 21, av 32, av 34]) (zerosP.call 1 35 [av 8])))) (P8 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE (FrontPermutation.gates d k s).length aT aU aW) (fun mm => (((Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)) ∧ HeapAt mm aT (encL (List.range (2 * d + 8 + 2)))) ∧
          HeapAt mm aU (encL [1])) ∧ HeapAt mm aW (encL (FrontPermutation.word d k s))) (encL (layPins base d m reg k s K1 K2)) (1 + (1 + (2 + 10 * min K1 (2 * d + 8) + (2 + 4 * K2)))) (BP Cq Cw Co base d m W k s K1) := by
    intro aE aT aU aW
    refine pt_bind .monus (av 7) (av 30) (by simp [Atom.WS, P8_length]) (by simp [Atom.WS, P8_length])
      (hx_P8a ..) (pt_bind .sub (av 7) (av 33) (by simp [Atom.WS, P8_length]) (by simp [Atom.WS, P8_length])
        (hx_P8b ..) (L9 aE aT aU aW) ?_) ?_
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SP; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SP; omega) Z hZ
  -- layer 7: the output word, copied to the heap
  have L7 : ∀ aE aT aU : ℕ,
      PT (matP 30 (shiftP (To.call 10 30
          [av 13, al 1, av 23, av 13, av 22, av 18, av 16, av 26, av 29, al 1]) 30 1) (.bind .monus (av 7) (av 30) (.bind .sub (av 7) (av 33) (.seq (takeP.call 4 35 [av 11, av 21, av 32, av 34]) (zerosP.call 1 35 [av 8]))))) (P7 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE (FrontPermutation.gates d k s).length aT aU) (fun mm => ((Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)) ∧ HeapAt mm aT (encL (List.range (2 * d + 8 + 2)))) ∧
          HeapAt mm aU (encL [1])) (encL (layPins base d m reg k s K1 K2)) (Co * 79 * (2 * d + 9) ^ 3 + 7 * (2 * d + 8) + (1 + (1 + (2 + 10 * min K1 (2 * d + 8) + (2 + 4 * K2)))) + 10) (BP Cq Cw Co base d m W k s K1) := by
    intro aE aT aU
    have hT := pt_call (L := P7 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE (FrontPermutation.gates d k s).length aT aU) (Q := (fun mm => ((Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)) ∧ HeapAt mm aT (encL (List.range (2 * d + 8 + 2)))) ∧
          HeapAt mm aU (encL [1])))
      (ho (FrontPermutation.width d) 1 (FrontPermutation.width d + 2) (FrontPermutation.width d)
        (FrontPermutation.width d + 1) (inWords (FrontPermutation.width d))
        [FrontPermutation.expr (FrontPermutation.width d) k s] [1] aE aT aU)
      [av 13, al 1, av 23, av 13, av 22, av 18, av 16, av 26, av 29, al 1] rfl
      (by simp [Atom.WS, P7_length])
      (fun mm hmm => ⟨by rw [av_P7, encFP_eq, encFP_length, hfd, List.length_singleton],
        by rw [encFP_eq]; exact hmm.1.1.2, by rw [srcTab_eq, hfd]; exact hmm.1.2, hmm.2,
        letsOK_expr _ _ _, by rw [hfd]; omega, fun i _ => by simp [inWords], by simp⟩)
      (fun _ _ => rfl)
    rw [P7_length] at hT
    have hT2 := pt_eq hT (o' := encL (FrontPermutation.word d k s)) (by rw [word_eq])
    have hT' := pt_mono hT2 (W' := Co * 79 * (2 * d + 9) ^ 3) (B' := (BP Cq Cw Co base d m W k s K1))
      (by rw [encFP_eq, encFP_length, hfd, List.length_singleton])
      (max_le (by
        rw [encFP_eq, encFP_length, hfd, List.length_singleton]
        unfold BP
        refine size_add_le ?_ (by unfold KP; omega)
        have e : Co * (1 + 76 + 1 + 1) * (2 * d + 8 + 1) ^ 3 = Co * 79 * (2 * d + 9) ^ 3 := by ring
        rw [e]; unfold SP; omega) (by simp [argsLmax, Atom.lmax]; unfold BP KP; omega))
    have hlen : (encL (FrontPermutation.word d k s)).length = 2 * d + 8 := by simp [encL, hwl]
    have hQ7 := hmono_and (hmono_and (hmono_and hQ (hmono_heapAt aE (encFP (FrontPermutation.width d) k s)))
      (hmono_heapAt aT (encL (List.range (2 * d + 8 + 2))))) (hmono_heapAt aU (encL [1]))
    have hM := pt_mat hQ7 hT' (fun aW => by rw [hlen]; exact L8 aE aT aU aW)
    rw [P7_length] at hM
    exact pt_maxB (pt_mono hM (by rw [hlen]) le_rfl)
  -- layer 6: the variable list `[1]`, copied to the heap
  have L6 : ∀ aE aT : ℕ, PT (matP 27 (shiftP (outs [al 1]) 27 1) (matP 30 (shiftP (To.call 10 30
          [av 13, al 1, av 23, av 13, av 22, av 18, av 16, av 26, av 29, al 1]) 30 1) (.bind .monus (av 7) (av 30) (.bind .sub (av 7) (av 33) (.seq (takeP.call 4 35 [av 11, av 21, av 32, av 34]) (zerosP.call 1 35 [av 8])))))) (P6 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE (FrontPermutation.gates d k s).length aT) (fun mm => (Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)) ∧ HeapAt mm aT (encL (List.range (2 * d + 8 + 2)))) (encL (layPins base d m reg k s K1 K2)) (2 * 1 + 7 * 1 + (Co * 79 * (2 * d + 9) ^ 3 + 7 * (2 * d + 8) + (1 + (1 + (2 + 10 * min K1 (2 * d + 8) + (2 + 4 * K2)))) + 10) + 10) (BP Cq Cw Co base d m W k s K1) := by
    intro aE aT
    have hT := pt_outs (L := P6 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE (FrontPermutation.gates d k s).length aT) (Q := (fun mm => (Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)) ∧ HeapAt mm aT (encL (List.range (2 * d + 8 + 2))))) [al 1] (by simp [Atom.WS])
    have hT' := pt_mono (pt_eq hT (o' := encL [1]) (by simp [Atom.ev, encL])) (W' := 2 * 1) (B' := (BP Cq Cw Co base d m W k s K1))
      (by simp) (by simp [argsLmax, Atom.lmax]; unfold BP KP; omega)
    have hQ6 := hmono_and (hmono_and hQ (hmono_heapAt aE (encFP (FrontPermutation.width d) k s)))
      (hmono_heapAt aT (encL (List.range (2 * d + 8 + 2))))
    have hM := pt_mat hQ6 hT' (fun aU => by rw [show (encL [1]).length = 1 from rfl]; exact L7 aE aT aU)
    rw [P6_length] at hM
    exact pt_maxB (pt_mono hM (by simp [encL]) le_rfl)
  -- layer 5: the source table `range (W + 2)`, copied to the heap
  have L5 : ∀ aE : ℕ, PT (matP 24 (shiftP (rangeP.call 1 24 [av 23]) 24 1) (matP 27 (shiftP (outs [al 1]) 27 1) (matP 30 (shiftP (To.call 10 30
          [av 13, al 1, av 23, av 13, av 22, av 18, av 16, av 26, av 29, al 1]) 30 1) (.bind .monus (av 7) (av 30) (.bind .sub (av 7) (av 33) (.seq (takeP.call 4 35 [av 11, av 21, av 32, av 34]) (zerosP.call 1 35 [av 8]))))))) (P5 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE (FrontPermutation.gates d k s).length) (fun mm => Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)) (encL (layPins base d m reg k s K1 K2)) ((2 + 4 * (2 * d + 8 + 2)) + 7 * (2 * d + 8 + 2) + (2 * 1 + 7 * 1 + (Co * 79 * (2 * d + 9) ^ 3 + 7 * (2 * d + 8) + (1 + (1 + (2 + 10 * min K1 (2 * d + 8) + (2 + 4 * K2)))) + 10) + 10) + 10) (BP Cq Cw Co base d m W k s K1) := by
    intro aE
    have hT := pt_call (L := P5 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE (FrontPermutation.gates d k s).length) (Q := (fun mm => Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)))
      (rangeP_pt (2 * d + 8 + 2) (fun _ => True) (fun _ _ _ _ => trivial)) [av 23] rfl
      (by simp [Atom.WS, P5_length]) (fun mm _ => ⟨by rw [av_P5], trivial⟩) (fun _ _ => rfl)
    rw [P5_length] at hT
    have hT' := pt_mono hT (W' := 2 + 4 * (2 * d + 8 + 2)) (B' := (BP Cq Cw Co base d m W k s K1)) le_rfl
      (max_le (Nat.zero_le _) (by simp [argsLmax, Atom.lmax]))
    have hlen : (encL (List.range (2 * d + 8 + 2))).length = 2 * d + 8 + 2 := by simp [encL]
    have hQ3 := hmono_and hQ (hmono_heapAt aE (encFP (FrontPermutation.width d) k s))
    have hM := pt_mat hQ3 hT' (fun aT => by rw [hlen]; exact L6 aE aT)
    rw [P5_length] at hM
    exact pt_maxB (pt_mono hM (by rw [hlen]) le_rfl)
  -- layer 4: the circuit's length, the port bound, `W + 1`, `W + 2`
  have L4 : ∀ aE : ℕ, PT (.bind .div (av 19) (al 3) (.bind .add (av 13) (av 20) (.bind .add (av 13) (al 1) (.bind .add (av 13) (al 2) (matP 24 (shiftP (rangeP.call 1 24 [av 23]) 24 1) (matP 27 (shiftP (outs [al 1]) 27 1) (matP 30 (shiftP (To.call 10 30
          [av 13, al 1, av 23, av 13, av 22, av 18, av 16, av 26, av 29, al 1]) 30 1) (.bind .monus (av 7) (av 30) (.bind .sub (av 7) (av 33) (.seq (takeP.call 4 35 [av 11, av 21, av 32, av 34]) (zerosP.call 1 35 [av 8]))))))))))) (P4 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE (FrontPermutation.gates d k s).length) (fun mm => Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)) (encL (layPins base d m reg k s K1 K2)) (1 + (1 + (1 + (1 + ((2 + 4 * (2 * d + 8 + 2)) + 7 * (2 * d + 8 + 2) + (2 * 1 + 7 * 1 + (Co * 79 * (2 * d + 9) ^ 3 + 7 * (2 * d + 8) + (1 + (1 + (2 + 10 * min K1 (2 * d + 8) + (2 + 4 * K2)))) + 10) + 10) + 10))))) (BP Cq Cw Co base d m W k s K1) := by
    intro aE
    refine pt_bind .div (av 19) (al 3) (by simp [Atom.WS, P4_length]) (by simp [Atom.WS]) (hx_P4a ..)
      (pt_bind .add (av 13) (av 20) (by simp [Atom.WS, P4_length]) (by simp [Atom.WS, P4_length]) (hx_P4b ..)
        (pt_bind .add (av 13) (al 1) (by simp [Atom.WS, P4_length]) (by simp [Atom.WS]) (hx_P4c ..)
          (pt_bind .add (av 13) (al 2) (by simp [Atom.WS, P4_length]) (by simp [Atom.WS]) (hx_P4d ..)
            (L5 aE) ?_) ?_) ?_) ?_
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SP; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SP; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SP; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SP; omega) Z hZ
  -- layer 3: count the circuit
  have L3 : ∀ aE : ℕ, PT (.count (shiftP (Tw.call 4 19 [av 13, al 1, av 18, av 16]) 19 1) (.bind .div (av 19) (al 3) (.bind .add (av 13) (av 20) (.bind .add (av 13) (al 1) (.bind .add (av 13) (al 2) (matP 24 (shiftP (rangeP.call 1 24 [av 23]) 24 1) (matP 27 (shiftP (outs [al 1]) 27 1) (matP 30 (shiftP (To.call 10 30
          [av 13, al 1, av 23, av 13, av 22, av 18, av 16, av 26, av 29, al 1]) 30 1) (.bind .monus (av 7) (av 30) (.bind .sub (av 7) (av 33) (.seq (takeP.call 4 35 [av 11, av 21, av 32, av 34]) (zerosP.call 1 35 [av 8])))))))))))) (P3 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE) (fun mm => Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)) (encL (layPins base d m reg k s K1 K2)) (4 + Cw * 78 * (2 * d + 9) ^ 2 + (1 + (1 + (1 + (1 + ((2 + 4 * (2 * d + 8 + 2)) + 7 * (2 * d + 8 + 2) + (2 * 1 + 7 * 1 + (Co * 79 * (2 * d + 9) ^ 3 + 7 * (2 * d + 8) + (1 + (1 + (2 + 10 * min K1 (2 * d + 8) + (2 + 4 * K2)))) + 10) + 10) + 10)))))) (BP Cq Cw Co base d m W k s K1) := by
    intro aE
    have hT := pt_call (L := P3 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length aE) (Q := (fun mm => Q mm ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s)))
      (hw (FrontPermutation.width d) 1 [FrontPermutation.expr (FrontPermutation.width d) k s] aE)
      [av 13, al 1, av 18, av 16] rfl (by simp [Atom.WS, P3_length])
      (fun mm hmm => ⟨by rw [av_P3, encFP_eq, encFP_length, hfd], by rw [encFP_eq]; exact hmm.2,
        letsOK_expr _ _ _, by rw [hfd]; omega⟩) (fun _ _ => rfl)
    rw [P3_length] at hT
    have hT' := pt_mono hT (W' := Cw * 78 * (2 * d + 9) ^ 2) (B' := (BP Cq Cw Co base d m W k s K1))
      (by rw [encFP_eq, encFP_length, hfd]) (max_le (hKB _ (by unfold KP; omega))
        (by simp [argsLmax, Atom.lmax]; unfold BP KP; omega))
    have hQ3 := hmono_and hQ (hmono_heapAt aE (encFP (FrontPermutation.width d) k s))
    have hC := pt_count hQ3 hT' (by rw [encGtL_length]; exact L4 aE)
    rw [P3_length] at hC
    exact pt_maxB hC
  -- layer 2: the encoded let-program, copied to the heap
  have L2 : PT (matP 16 (shiftP (outs (fpAtoms (av 6) (av 5) (av 14) (av 15))) 16 1) (.count (shiftP (Tw.call 4 19 [av 13, al 1, av 18, av 16]) 19 1) (.bind .div (av 19) (al 3) (.bind .add (av 13) (av 20) (.bind .add (av 13) (al 1) (.bind .add (av 13) (al 2) (matP 24 (shiftP (rangeP.call 1 24 [av 23]) 24 1) (matP 27 (shiftP (outs [al 1]) 27 1) (matP 30 (shiftP (To.call 10 30
          [av 13, al 1, av 23, av 13, av 22, av 18, av 16, av 26, av 29, al 1]) 30 1) (.bind .monus (av 7) (av 30) (.bind .sub (av 7) (av 33) (.seq (takeP.call 4 35 [av 11, av 21, av 32, av 34]) (zerosP.call 1 35 [av 8]))))))))))))) (P2 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length) Q (encL (layPins base d m reg k s K1 K2)) (2 * 76 + 7 * 76 + (4 + Cw * 78 * (2 * d + 9) ^ 2 + (1 + (1 + (1 + (1 + ((2 + 4 * (2 * d + 8 + 2)) + 7 * (2 * d + 8 + 2) + (2 * 1 + 7 * 1 + (Co * 79 * (2 * d + 9) ^ 3 + 7 * (2 * d + 8) + (1 + (1 + (2 + 10 * min K1 (2 * d + 8) + (2 + 4 * K2)))) + 10) + 10) + 10)))))) + 10) (BP Cq Cw Co base d m W k s K1) := by
    have hT := pt_outs (L := P2 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length) (Q := Q)
      (fpAtoms (av 6) (av 5) (av 14) (av 15)) (by simp [fpAtoms, Atom.WS, P2_length])
    have hev := fpAtoms_ev (P2 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length) (FrontPermutation.width d) k s _ _ _ _
      (ev_P2_6 ..) (ev_P2_5 ..) (ev_P2_14 ..) (by rw [ev_P2_15, hfd]; omega)
    have hT' := pt_mono (pt_eq hT hev) (W' := 2 * 76) (B' := (BP Cq Cw Co base d m W k s K1)) (by simp [fpAtoms])
      (by rw [fpAtoms_lmax _ _ _ _ rfl rfl rfl rfl]; exact hKB _ (by unfold KP; omega))
    have hM := pt_mat hQ hT' (fun aE => by rw [encFP_length]; exact L3 aE)
    rw [P2_length] at hM
    exact pt_maxB (pt_mono hM (by rw [encFP_length]) le_rfl)
  -- layer 1: the quotient's length, the circuit's first wire, `2 d`, the width, `k + s`, `width - 1`
  have L1 : PT (.bind .div (av 9) (al 3) (.bind .add (av 0) (av 10) (.bind .mul (av 1) (al 2) (.bind .add (av 12) (al 8)
          (.bind .add (av 5) (av 6) (.bind .sub (av 13) (al 1) (matP 16 (shiftP (outs (fpAtoms (av 6) (av 5) (av 14) (av 15))) 16 1) (.count (shiftP (Tw.call 4 19 [av 13, al 1, av 18, av 16]) 19 1) (.bind .div (av 19) (al 3) (.bind .add (av 13) (av 20) (.bind .add (av 13) (al 1) (.bind .add (av 13) (al 2) (matP 24 (shiftP (rangeP.call 1 24 [av 23]) 24 1) (matP 27 (shiftP (outs [al 1]) 27 1) (matP 30 (shiftP (To.call 10 30
          [av 13, al 1, av 23, av 13, av 22, av 18, av 16, av 26, av 29, al 1]) 30 1) (.bind .monus (av 7) (av 30) (.bind .sub (av 7) (av 33) (.seq (takeP.call 4 35 [av 11, av 21, av 32, av 34]) (zerosP.call 1 35 [av 8]))))))))))))))))))) (P1 base d m aR W k s K1 K2 (WiredPhaseQuot.gates base d m reg).length) Q (encL (layPins base d m reg k s K1 K2)) (1 + (1 + (1 + (1 + (1 + (1 + (2 * 76 + 7 * 76 + (4 + Cw * 78 * (2 * d + 9) ^ 2 + (1 + (1 + (1 + (1 + ((2 + 4 * (2 * d + 8 + 2)) + 7 * (2 * d + 8 + 2) + (2 * 1 + 7 * 1 + (Co * 79 * (2 * d + 9) ^ 3 + 7 * (2 * d + 8) + (1 + (1 + (2 + 10 * min K1 (2 * d + 8) + (2 + 4 * K2)))) + 10) + 10) + 10)))))) + 10))))))) (BP Cq Cw Co base d m W k s K1) := by
    refine pt_bind .div (av 9) (al 3) (by simp [Atom.WS, P1_length]) (by simp [Atom.WS]) (hx_P1a ..)
      (pt_bind .add (av 0) (av 10) (by simp [Atom.WS, P1_length]) (by simp [Atom.WS, P1_length]) (hx_P1b ..)
        (pt_bind .mul (av 1) (al 2) (by simp [Atom.WS, P1_length]) (by simp [Atom.WS]) (hx_P1c ..)
          (pt_bind .add (av 12) (al 8) (by simp [Atom.WS, P1_length]) (by simp [Atom.WS]) (hx_P1d ..)
            (pt_bind .add (av 5) (av 6) (by simp [Atom.WS, P1_length]) (by simp [Atom.WS, P1_length]) (hx_P1e ..)
              (pt_bind .sub (av 13) (al 1) (by simp [Atom.WS, P1_length]) (by simp [Atom.WS]) (hx_P1f ..)
                L2 ?_) ?_) ?_) ?_) ?_) ?_
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SP; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SP; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SP; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SP; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SP; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SP; omega) Z hZ
  -- the pins: count the quotient, then the rest
  have hA := pt_call (L := P0 base d m aR W k s K1 K2) (Q := Q) (hq base d m reg aR)
    [av 0, av 1, av 2, av 3, av 4] rfl (by simp [Atom.WS, P0_length])
    (fun mm hmm => ⟨by rw [av_P0, hW], hR mm hmm⟩) (fun _ _ => rfl)
  rw [P0_length] at hA
  have hA' := pt_mono hA (W' := Cq * (W + (d + 1) ^ 2)) (B' := (BP Cq Cw Co base d m W k s K1))
    (by rw [hW]) (max_le (by
        rw [hW]
        unfold BP
        refine size_add_le ?_ (by unfold KP; omega)
        unfold SP; omega) (by simp [argsLmax, Atom.lmax]))
  have hC := pt_count hQ hA' (by rw [encGtL_length]; exact L1)
  rw [P0_length] at hC
  refine pt_mono (pt_maxB hC) ?_ le_rfl
  have hm8 : min K1 (2 * d + 8) ≤ 2 * d + 8 := min_le_right _ _
  omega

end Pins

end W5ag

end RandomSubcubic

end LinearQuerySynthesis
