import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ag.Res

set_option autoImplicit false

/-! # The gates of one permutation-word read (`layG`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5ag

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC

/-! ## Lengths -/

theorem quot_len (base d m : ℕ) (reg : List ℕ) (hd : 0 < d) (hm : 0 < m) (hmd : m ≤ 2 ^ d) :
    (WiredPhaseQuot.gates base d m reg).length ≤
      SignedDivision.width d + (2 + 42 * SignedDivision.width d ^ 2) + 1 := by
  obtain ⟨-, h2, -⟩ := SignedDivision.circuit hd hm hmd 0 (by simp)
  unfold WiredPhaseQuot.gates
  rw [WiredProduct.length, WiredPhaseQuot.pins, WiredScreen.resize_length]
  unfold WiredPhaseQuot.prim
  omega

theorem qi_len (base d m : ℕ) (reg : List ℕ) (hd : 0 < d) (hm : 0 < m) (hmd : m ≤ 2 ^ d) :
    (qiL base d m reg).length = d + 2 := by
  obtain ⟨-, -, h3⟩ := SignedDivision.circuit hd hm hmd 0 (by simp)
  unfold qiL WiredPhaseQuot.refs WiredPhaseQuot.out
  rw [List.length_take, List.length_map, h3.1]
  unfold SignedDivision.width
  omega

/-! ## The program -/

/-- The encoded let-program of the front permutation circuit as atoms (`encFP`). -/
def fpAtoms (as ak aks aw : Atom) : List Atom :=
  [al 1, as, al 0, al 0, al 2, al 0, al (-1), al 0, al 1, aks, al 0, al 0, al 1, al 1, al 0, al 0,
    al 1, ak, al 0, al 0, al 3, al 0, al (-1), al 0, al 5, al (-1), aw, al 0, al 2, al (-4), al (-1), al 0,
    al 4, al (-6), al (-1), al 0, al 3, al (-8), al (-1), al 0, al 1, ak, al 0, al 0, al 1, al 1, al 0, al 0,
    al 1, aks, al 0, al 0, al 3, al 0, al (-1), al 0, al 5, al (-1), aw, al 0, al 2, al (-4), al (-1), al 0,
    al 4, al (-6), al (-1), al 0, al 2, al (-8), al (-1), al 0, al 6, al (-1), al 0, al 0]

theorem fpAtoms_ev (L : List ℤ) (W k s : ℕ) (as ak aks aw : Atom) (hs : as.ev L = s) (hk : ak.ev L = k)
    (hks : aks.ev L = ((k + s : ℕ) : ℤ)) (hw : aw.ev L = ((W - 1 : ℕ) : ℤ)) :
    (fpAtoms as ak aks aw).map (Atom.ev L) = encFP W k s := by
  simp only [fpAtoms, List.map_cons, List.map_nil]
  rw [hs, hk, hks, hw]
  rfl

theorem fpAtoms_lmax (as ak aks aw : Atom) (h1 : as.lmax = 0) (h2 : ak.lmax = 0) (h3 : aks.lmax = 0)
    (h4 : aw.lmax = 0) : argsLmax (fpAtoms as ak aks aw) = 8 := by
  simp only [fpAtoms, argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h1, h2, h3, h4]
  rfl

/-- **One read**: parameters `0 base, 1 d, 2 m, 3 aR, 4 W, 5 k, 6 s`. -/
def layP (Tq Tr Tw Tl : LProg) : LProg :=
  .seq (Tq.call 5 7 [av 0, av 1, av 2, av 3, av 4])
    (.count (shiftP (Tq.call 5 7 [av 0, av 1, av 2, av 3, av 4]) 7 1)
      (.bind .div (av 7) (al 3)
        (.bind .add (av 0) (av 8)
          (.bind .add (av 1) (al 2)
            (matP 11 (shiftP (Tr.call 4 11 [av 0, av 1, av 2, av 10]) 11 1)
              (.bind .mul (av 1) (al 2)
                (.bind .add (av 14) (al 8)
                  (matP 16 (shiftP (resP.call 3 16 [av 13, av 11, av 15]) 16 1)
                    (.bind .add (av 5) (av 6)
                      (.bind .sub (av 15) (al 1)
                        (matP 21 (shiftP (outs (fpAtoms (av 6) (av 5) (av 19) (av 20))) 21 1)
                          (matP 24 (shiftP (Tw.call 4 24 [av 15, al 1, av 23, av 21]) 24 1)
                            (.bind .div (av 24) (al 3)
                              (Tl.call 5 28 [av 9, av 18, av 15, av 26, av 27]))))))))))))))


/-- The resized quotient digits of one read. -/
def srcL (base d m : ℕ) (reg : List ℕ) : List ℕ :=
  WiredScreen.resize (qiL base d m reg) (FrontPermutation.width d)

/-! ## Bounds -/

/-- The constant of the read's bounds. -/
def KL (Cq Cr Cw Cl : ℕ) : ℕ := 2 * Cq + Cr + 100 * Cw + 1000 * Cl + 20000

/-- The numbers of one read are at most `SL`. -/
def SL (Cq Cr Cw Cl base d m W k s : ℕ) : ℕ := base + 4 * m + k + s + KL Cq Cr Cw Cl * (W + d + 9) ^ 3

/-- The fit width of one read. -/
def BL (Cq Cr Cw Cl base d m W k s : ℕ) : ℕ := (SL Cq Cr Cw Cl base d m W k s).size + KL Cq Cr Cw Cl

theorem pt_maxB {P : LProg} {L : List ℤ} {Q : IBC.LP.Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : PT P L Q o W (max B B)) : PT P L Q o W B := by rwa [max_self] at h

theorem natAbs_lt_of {x S B Z : ℕ} (hx : x ≤ S) (hB : S.size ≤ B) (hZ : B ≤ Z) :
    ((x : ℤ)).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  exact lt_pow_of_size_le ((size_le_of_le hx).trans (hB.trans hZ))

theorem size_add_le {x S C K : ℕ} (hx : x ≤ S) (hC : C ≤ K) : x.size + C ≤ S.size + K :=
  Nat.add_le_add (size_le_of_le hx) hC

theorem poly_q {d W nq : ℕ} (h : nq ≤ 11 * d + 1 + (2 + 42 * (11 * d + 1) ^ 2) + 1) :
    nq ≤ 6000 * (W + d + 9) ^ 3 := by
  have h1 : (11 * d + 1) ^ 2 ≤ 121 * (W + d + 9) ^ 2 := by
    have : 11 * d + 1 ≤ 11 * (W + d + 9) := by omega
    calc (11 * d + 1) ^ 2 ≤ (11 * (W + d + 9)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 121 * (W + d + 9) ^ 2 := by ring
  have h2 : (W + d + 9) ^ 2 ≤ (W + d + 9) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : W + d + 9 ≤ (W + d + 9) ^ 3 := by
    calc W + d + 9 = (W + d + 9) ^ 1 := (pow_one _).symm
      _ ≤ (W + d + 9) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem poly_F {d W nF : ℕ} (h : nF ≤ 2 + 144 * (2 * d + 8) ^ 2) : nF ≤ 600 * (W + d + 9) ^ 3 := by
  have h1 : (2 * d + 8) ^ 2 ≤ 4 * (W + d + 9) ^ 2 := by
    have : 2 * d + 8 ≤ 2 * (W + d + 9) := by omega
    calc (2 * d + 8) ^ 2 ≤ (2 * (W + d + 9)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 4 * (W + d + 9) ^ 2 := by ring
  have h2 : (W + d + 9) ^ 2 ≤ (W + d + 9) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 1 ≤ (W + d + 9) ^ 3 := Nat.one_le_pow _ _ (by omega)
  omega

/-! ## Environments of the read -/

def E0 (base d m aR W k s : ℕ) : List ℤ :=
  [(base : ℤ), (d : ℤ), (m : ℤ), (aR : ℤ), (W : ℤ), (k : ℤ), (s : ℤ)]
def E1 (base d m aR W k s nq : ℕ) : List ℤ := E0 base d m aR W k s ++ [((3 * nq : ℕ) : ℤ)]
def E2 (base d m aR W k s nq : ℕ) : List ℤ :=
  E1 base d m aR W k s nq ++ [(nq : ℤ)] ++ [((base + nq : ℕ) : ℤ)] ++ [((d + 2 : ℕ) : ℤ)]
def E3 (base d m aR W k s nq aQ : ℕ) : List ℤ :=
  E2 base d m aR W k s nq ++ [((d + 2 : ℕ) : ℤ), ((aQ + (d + 2) : ℕ) : ℤ), (aQ : ℤ)]
def E4 (base d m aR W k s nq aQ : ℕ) : List ℤ :=
  E3 base d m aR W k s nq aQ ++ [((2 * d : ℕ) : ℤ)] ++ [((2 * d + 8 : ℕ) : ℤ)]
def E5 (base d m aR W k s nq aQ aS : ℕ) : List ℤ :=
  E4 base d m aR W k s nq aQ ++ [((2 * d + 8 : ℕ) : ℤ), ((aS + (2 * d + 8) : ℕ) : ℤ), (aS : ℤ)]
def E6 (base d m aR W k s nq aQ aS : ℕ) : List ℤ :=
  E5 base d m aR W k s nq aQ aS ++ [((k + s : ℕ) : ℤ)] ++ [((2 * d + 7 : ℕ) : ℤ)]
def E7 (base d m aR W k s nq aQ aS aE : ℕ) : List ℤ :=
  E6 base d m aR W k s nq aQ aS ++ [((76 : ℕ) : ℤ), ((aE + 76 : ℕ) : ℤ), (aE : ℤ)]
def E8 (base d m aR W k s nq aQ aS aE nF aG : ℕ) : List ℤ :=
  E7 base d m aR W k s nq aQ aS aE ++ [((3 * nF : ℕ) : ℤ), ((aG + 3 * nF : ℕ) : ℤ), (aG : ℤ)]
def E9 (base d m aR W k s nq aQ aS aE nF aG : ℕ) : List ℤ :=
  E8 base d m aR W k s nq aQ aS aE nF aG ++ [(nF : ℤ)]

theorem E0_length (base d m aR W k s : ℕ) : (E0 base d m aR W k s).length = 7 := rfl
theorem E1_length (base d m aR W k s nq : ℕ) : (E1 base d m aR W k s nq).length = 8 := rfl
theorem E2_length (base d m aR W k s nq : ℕ) : (E2 base d m aR W k s nq).length = 11 := rfl
theorem E3_length (base d m aR W k s nq aQ : ℕ) : (E3 base d m aR W k s nq aQ).length = 14 := rfl
theorem E4_length (base d m aR W k s nq aQ : ℕ) : (E4 base d m aR W k s nq aQ).length = 16 := rfl
theorem E5_length (base d m aR W k s nq aQ aS : ℕ) : (E5 base d m aR W k s nq aQ aS).length = 19 := rfl
theorem E6_length (base d m aR W k s nq aQ aS : ℕ) : (E6 base d m aR W k s nq aQ aS).length = 21 := rfl
theorem E7_length (base d m aR W k s nq aQ aS aE : ℕ) : (E7 base d m aR W k s nq aQ aS aE).length = 24 := rfl
theorem E8_length (base d m aR W k s nq aQ aS aE nF aG : ℕ) : (E8 base d m aR W k s nq aQ aS aE nF aG).length = 27 := rfl
theorem E9_length (base d m aR W k s nq aQ aS aE nF aG : ℕ) : (E9 base d m aR W k s nq aQ aS aE nF aG).length = 28 := rfl

/-! Reading the environments (stated over variables, so that `rfl` never unfolds a gate list). -/

section Ev
variable (base d m aR W k s nq aQ aS aE nF aG : ℕ)

theorem av_E9 : argVals (E9 base d m aR W k s nq aQ aS aE nF aG) [av 9, av 18, av 15, av 26, av 27] =
    [((base + nq : ℕ) : ℤ), (aS : ℤ), ((2 * d + 8 : ℕ) : ℤ), (aG : ℤ), (nF : ℤ)] := by simp [argVals, Atom.ev, E9, E8, E7, E6, E5, E4, E3, E2, E1, E0]
theorem hx_E8 : Op.app .div ((av 24).ev (E8 base d m aR W k s nq aQ aS aE nF aG))
    ((al 3).ev (E8 base d m aR W k s nq aQ aS aE nF aG)) = (nF : ℤ) := by
  simp [Op.app, Atom.ev, E8, E7, E6, E5, E4, E3, E2, E1, E0]
theorem av_E7 : argVals (E7 base d m aR W k s nq aQ aS aE) [av 15, al 1, av 23, av 21] =
    [((2 * d + 8 : ℕ) : ℤ), ((1 : ℕ) : ℤ), (aE : ℤ), ((76 : ℕ) : ℤ)] := by simp [argVals, Atom.ev, E7, E6, E5, E4, E3, E2, E1, E0]
theorem ev_E6_6 : (av 6).ev (E6 base d m aR W k s nq aQ aS) = (s : ℤ) := by simp [Atom.ev, E6, E5, E4, E3, E2, E1, E0]
theorem ev_E6_5 : (av 5).ev (E6 base d m aR W k s nq aQ aS) = (k : ℤ) := by simp [Atom.ev, E6, E5, E4, E3, E2, E1, E0]
theorem ev_E6_19 : (av 19).ev (E6 base d m aR W k s nq aQ aS) = ((k + s : ℕ) : ℤ) := by simp [Atom.ev, E6, E5, E4, E3, E2, E1, E0]
theorem ev_E6_20 : (av 20).ev (E6 base d m aR W k s nq aQ aS) = ((2 * d + 7 : ℕ) : ℤ) := by simp [Atom.ev, E6, E5, E4, E3, E2, E1, E0]
theorem hx_E5a : Op.app .add ((av 5).ev (E5 base d m aR W k s nq aQ aS))
    ((av 6).ev (E5 base d m aR W k s nq aQ aS)) = ((k + s : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, E5, E4, E3, E2, E1, E0]
theorem hx_E5b : Op.app .sub ((av 15).ev (E5 base d m aR W k s nq aQ aS ++ [((k + s : ℕ) : ℤ)]))
    ((al 1).ev (E5 base d m aR W k s nq aQ aS ++ [((k + s : ℕ) : ℤ)])) = ((2 * d + 7 : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, E5, E4, E3, E2, E1, E0]; ring
theorem av_E4 : argVals (E4 base d m aR W k s nq aQ) [av 13, av 11, av 15] =
    [(aQ : ℤ), ((d + 2 : ℕ) : ℤ), ((2 * d + 8 : ℕ) : ℤ)] := by simp [argVals, Atom.ev, E4, E3, E2, E1, E0]
theorem hx_E3a : Op.app .mul ((av 1).ev (E3 base d m aR W k s nq aQ)) ((al 2).ev (E3 base d m aR W k s nq aQ)) =
    ((2 * d : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, E3, E2, E1, E0]; ring
theorem hx_E3b : Op.app .add ((av 14).ev (E3 base d m aR W k s nq aQ ++ [((2 * d : ℕ) : ℤ)]))
    ((al 8).ev (E3 base d m aR W k s nq aQ ++ [((2 * d : ℕ) : ℤ)])) = ((2 * d + 8 : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, E3, E2, E1, E0]
theorem av_E2 : argVals (E2 base d m aR W k s nq) [av 0, av 1, av 2, av 10] =
    [(base : ℤ), (d : ℤ), (m : ℤ), ((d + 2 : ℕ) : ℤ)] := by simp [argVals, Atom.ev, E2, E1, E0]
theorem hx_E1a : Op.app .div ((av 7).ev (E1 base d m aR W k s nq)) ((al 3).ev (E1 base d m aR W k s nq)) =
    (nq : ℤ) := by
  simp [Op.app, Atom.ev, E1, E0]
theorem hx_E1b : Op.app .add ((av 0).ev (E1 base d m aR W k s nq ++ [(nq : ℤ)]))
    ((av 8).ev (E1 base d m aR W k s nq ++ [(nq : ℤ)])) = ((base + nq : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, E1, E0]
theorem hx_E1c : Op.app .add ((av 1).ev (E1 base d m aR W k s nq ++ [(nq : ℤ)] ++ [((base + nq : ℕ) : ℤ)]))
    ((al 2).ev (E1 base d m aR W k s nq ++ [(nq : ℤ)] ++ [((base + nq : ℕ) : ℤ)])) = ((d + 2 : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, E1, E0]
theorem av_E0 : argVals (E0 base d m aR W k s) [av 0, av 1, av 2, av 3, av 4] =
    [(base : ℤ), (d : ℤ), (m : ℤ), (aR : ℤ), (W : ℤ)] := by simp [argVals, Atom.ev, E0]

end Ev

theorem encGtL_append (a b : List Gt) : encGtL (a ++ b) = encGtL a ++ encGtL b := List.flatMap_append

theorem KL_mul (Cq Cr Cw Cl X3 : ℕ) : KL Cq Cr Cw Cl * X3 =
    2 * (Cq * X3) + Cr * X3 + 100 * (Cw * X3) + 1000 * (Cl * X3) + 20000 * X3 := by
  unfold KL; ring

section Read

variable {Tq Tr Tw Tl : LProg} {Cq Cr Cw Cl : ℕ}

set_option maxHeartbeats 1000000 in
theorem layP_pt
    (hq : ∀ (base d m : ℕ) (ws : List ℕ) (a : ℕ),
      IsTwin Tq 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)] ∧
          HeapAt mm a (encL ws))
        (fun _ _ => encGtL (WiredPhaseQuot.gates base d m ws))
        (fun _ => Cq * (ws.length + (d + 1) ^ 2))
        (fun _ => (base + 4 * m + ws.length + Cq * (d + 1) ^ 2).size + Cq))
    (hr : ∀ (base d m B : ℕ) (ws : List ℕ),
      IsTwin Tr 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (B : ℤ)])
        (fun _ _ => encL (WiredPhaseQuot.refs base d m B ws))
        (fun _ => Cr * (d + 1) ^ 3)
        (fun _ => (base + 4 * m + B + Cr * (d + 1) ^ 3).size + Cr))
    (hw : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin Tw 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => Cw * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => Cw))
    (hl : ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ), (∀ g ∈ gs, g.Reads top) →
      IsTwin Tl 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
          HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link b pins gs))
        (fun _ => Cl * (pins.length + gs.length + 1)) (fun _ => (b + top).size + Cl))
    (base d m aR W k s : ℕ) (reg : List ℕ) (Q : IBC.LP.Mem → Prop) (hQ : HMono Q)
    (hR : ∀ mm, Q mm → HeapAt mm aR (encL reg)) (hW : reg.length = W) (hd : 0 < d) (hm : 0 < m)
    (hmd : m ≤ 2 ^ d) (hks : k + s ≤ 2 ^ d) :
    PT (layP Tq Tr Tw Tl) (E0 base d m aR W k s) Q
      (encGtL (layG base d m reg k s)) (KL Cq Cr Cw Cl * (W + d + 9) ^ 3)
      (BL Cq Cr Cw Cl base d m W k s) := by
  -- lengths
  have hqil := qi_len base d m reg hd hm hmd
  have hqi0 : qiL base d m reg ≠ [] := by
    intro h; rw [h] at hqil; simp at hqil
  have hsrcl : (srcL base d m reg).length = 2 * d + 8 := by
    unfold srcL; rw [WiredScreen.resize_length]; rfl
  have bq := poly_q (W := W) (quot_len base d m reg hd hm hmd)
  have bF := poly_F (W := W) (fp_length hks)
  -- the bound
  have hBS : (SL Cq Cr Cw Cl base d m W k s).size ≤ BL Cq Cr Cw Cl base d m W k s := by
    unfold BL; omega
  have hKX : 20000 * (W + d + 9) ^ 3 ≤ KL Cq Cr Cw Cl * (W + d + 9) ^ 3 :=
    Nat.mul_le_mul_right _ (by unfold KL; omega)
  have hX1 : W + d + 9 ≤ (W + d + 9) ^ 3 := by
    calc W + d + 9 = (W + d + 9) ^ 1 := (pow_one _).symm
      _ ≤ (W + d + 9) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hSX : base + 4 * m + k + s + KL Cq Cr Cw Cl * (W + d + 9) ^ 3 ≤ SL Cq Cr Cw Cl base d m W k s :=
    le_rfl
  have hv : ∀ (x : ℕ), x ≤ SL Cq Cr Cw Cl base d m W k s → ∀ Z, BL Cq Cr Cw Cl base d m W k s ≤ Z →
      ((x : ℤ)).natAbs < 2 ^ Z := fun x hx Z hZ => natAbs_lt_of hx hBS hZ
  have hKB : ∀ C, C ≤ KL Cq Cr Cw Cl → C ≤ BL Cq Cr Cw Cl base d m W k s := fun C hC => by
    unfold BL; omega
  have hfd : FrontPermutation.width d = 2 * d + 8 := rfl
  -- layer 9: the link
  have L9 : ∀ aQ aS aE aG : ℕ,
      PT (Tl.call 5 28 [av 9, av 18, av 15, av 26, av 27])
        (E9 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length aQ aS aE
          (FrontPermutation.gates d k s).length aG)
        (fun mm => (((Q mm ∧ HeapAt mm aQ (encL (qiL base d m reg))) ∧ HeapAt mm aS (encL (srcL base d m reg))) ∧
          HeapAt mm aE (encFP (FrontPermutation.width d) k s)) ∧
            HeapAt mm aG (encGtL (FrontPermutation.gates d k s)))
        (encGtL (WiredProduct.link (base + (WiredPhaseQuot.gates base d m reg).length) (srcL base d m reg)
          (FrontPermutation.gates d k s)))
        (Cl * (2 * d + 8 + (FrontPermutation.gates d k s).length + 1)) (BL Cq Cr Cw Cl base d m W k s) := by
    intro aQ aS aE aG
    have h := pt_call (L := E9 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length aQ aS aE
          (FrontPermutation.gates d k s).length aG)
      (Q := fun mm => (((Q mm ∧ HeapAt mm aQ (encL (qiL base d m reg))) ∧ HeapAt mm aS (encL (srcL base d m reg))) ∧
          HeapAt mm aE (encFP (FrontPermutation.width d) k s)) ∧
            HeapAt mm aG (encGtL (FrontPermutation.gates d k s)))
      (hl (base + (WiredPhaseQuot.gates base d m reg).length)
        (FrontPermutation.width d + (FrontPermutation.gates d k s).length) (srcL base d m reg)
        (FrontPermutation.gates d k s) aS aG (fp_reads hks))
      [av 9, av 18, av 15, av 26, av 27] rfl
      (by simp [Atom.WS, E9_length])
      (fun mm hmm => ⟨by rw [av_E9, hsrcl], hmm.1.1.2, hmm.2⟩) (fun _ _ => rfl)
    rw [E9_length] at h
    refine pt_mono h (by rw [hsrcl]) ?_
    refine max_le ?_ (by simp [argsLmax, Atom.lmax])
    unfold BL
    refine size_add_le ?_ (by unfold KL; omega)
    unfold SL
    rw [hfd]
    omega
  -- layer 8: the circuit length
  have L8 : ∀ aQ aS aE aG : ℕ,
      PT (.bind .div (av 24) (al 3) (Tl.call 5 28 [av 9, av 18, av 15, av 26, av 27]))
        (E8 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length aQ aS aE
          (FrontPermutation.gates d k s).length aG)
        (fun mm => (((Q mm ∧ HeapAt mm aQ (encL (qiL base d m reg))) ∧ HeapAt mm aS (encL (srcL base d m reg))) ∧
          HeapAt mm aE (encFP (FrontPermutation.width d) k s)) ∧
            HeapAt mm aG (encGtL (FrontPermutation.gates d k s)))
        (encGtL (WiredProduct.link (base + (WiredPhaseQuot.gates base d m reg).length) (srcL base d m reg)
          (FrontPermutation.gates d k s)))
        (1 + Cl * (2 * d + 8 + (FrontPermutation.gates d k s).length + 1)) (BL Cq Cr Cw Cl base d m W k s) := by
    intro aQ aS aE aG
    refine pt_bind .div (av 24) (al 3) (by simp [Atom.WS, E8_length])
      (by simp [Atom.WS]) (hx_E8 ..) (L9 aQ aS aE aG) ?_
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SL; omega) Z hZ
  -- layer 7: the canonical circuit, copied to the heap
  have L7 : ∀ aQ aS aE : ℕ,
      PT (matP 24 (shiftP (Tw.call 4 24 [av 15, al 1, av 23, av 21]) 24 1)
          (.bind .div (av 24) (al 3) (Tl.call 5 28 [av 9, av 18, av 15, av 26, av 27])))
        (E7 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length aQ aS aE)
        (fun mm => ((Q mm ∧ HeapAt mm aQ (encL (qiL base d m reg))) ∧ HeapAt mm aS (encL (srcL base d m reg))) ∧
          HeapAt mm aE (encFP (FrontPermutation.width d) k s))
        (encGtL (WiredProduct.link (base + (WiredPhaseQuot.gates base d m reg).length) (srcL base d m reg)
          (FrontPermutation.gates d k s)))
        (Cw * 78 * (2 * d + 9) ^ 2 + 7 * (3 * (FrontPermutation.gates d k s).length) +
          (1 + Cl * (2 * d + 8 + (FrontPermutation.gates d k s).length + 1)) + 10)
        (BL Cq Cr Cw Cl base d m W k s) := by
    intro aQ aS aE
    have hT := pt_call (L := E7 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length aQ aS aE)
      (Q := fun mm => ((Q mm ∧ HeapAt mm aQ (encL (qiL base d m reg))) ∧
        HeapAt mm aS (encL (srcL base d m reg))) ∧ HeapAt mm aE (encFP (FrontPermutation.width d) k s))
      (hw (FrontPermutation.width d) 1 [FrontPermutation.expr (FrontPermutation.width d) k s] aE)
      [av 15, al 1, av 23, av 21] rfl (by simp [Atom.WS, E7_length])
      (fun mm hmm => ⟨by rw [av_E7, encFP_eq, encFP_length, hfd], by rw [encFP_eq]; exact hmm.2,
        letsOK_expr _ _ _, by rw [hfd]; omega⟩) (fun _ _ => rfl)
    rw [E7_length] at hT
    have hT' := pt_mono hT (W' := Cw * 78 * (2 * d + 9) ^ 2) (B' := BL Cq Cr Cw Cl base d m W k s)
      (by rw [encFP_eq, encFP_length, hfd]) (max_le (hKB _ (by unfold KL; omega))
        (hKB _ (by simp [argsLmax, Atom.lmax]; unfold KL; omega)))
    have hM := pt_mat (hmono_and (hmono_and (hmono_and hQ (hmono_heapAt _ _)) (hmono_heapAt _ _))
      (hmono_heapAt _ _)) hT' (fun aG => by rw [encGtL_length]; exact L8 aQ aS aE aG)
    rw [E7_length] at hM
    exact pt_maxB (pt_mono hM (by rw [encGtL_length]; exact le_rfl) le_rfl)
  -- layer 6: the encoded let-program, copied to the heap
  have L6 : ∀ aQ aS : ℕ,
      PT (matP 21 (shiftP (outs (fpAtoms (av 6) (av 5) (av 19) (av 20))) 21 1)
          (matP 24 (shiftP (Tw.call 4 24 [av 15, al 1, av 23, av 21]) 24 1)
            (.bind .div (av 24) (al 3) (Tl.call 5 28 [av 9, av 18, av 15, av 26, av 27]))))
        (E6 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length aQ aS)
        (fun mm => (Q mm ∧ HeapAt mm aQ (encL (qiL base d m reg))) ∧ HeapAt mm aS (encL (srcL base d m reg)))
        (encGtL (WiredProduct.link (base + (WiredPhaseQuot.gates base d m reg).length) (srcL base d m reg)
          (FrontPermutation.gates d k s)))
        (2 * 76 + 7 * 76 + (Cw * 78 * (2 * d + 9) ^ 2 + 7 * (3 * (FrontPermutation.gates d k s).length) +
          (1 + Cl * (2 * d + 8 + (FrontPermutation.gates d k s).length + 1)) + 10) + 10)
        (BL Cq Cr Cw Cl base d m W k s) := by
    intro aQ aS
    have hT := pt_outs (L := E6 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length aQ aS)
      (Q := fun mm => (Q mm ∧ HeapAt mm aQ (encL (qiL base d m reg))) ∧ HeapAt mm aS (encL (srcL base d m reg)))
      (fpAtoms (av 6) (av 5) (av 19) (av 20)) (by simp [fpAtoms, Atom.WS, E6_length])
    have hev : (fpAtoms (av 6) (av 5) (av 19) (av 20)).map
        (Atom.ev (E6 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length aQ aS)) =
        encFP (FrontPermutation.width d) k s :=
      fpAtoms_ev _ _ k s _ _ _ _ (ev_E6_6 ..) (ev_E6_5 ..) (ev_E6_19 ..) (by
        rw [ev_E6_20, hfd]; omega)
    have hT' := pt_mono (pt_eq hT hev) (W' := 2 * 76) (B' := BL Cq Cr Cw Cl base d m W k s)
      (by simp [fpAtoms]) (by rw [fpAtoms_lmax _ _ _ _ rfl rfl rfl rfl]; exact hKB _ (by unfold KL; omega))
    have hM := pt_mat (hmono_and (hmono_and hQ (hmono_heapAt _ _)) (hmono_heapAt _ _)) hT'
      (fun aE => by rw [encFP_length]; exact L7 aQ aS aE)
    rw [E6_length] at hM
    exact pt_maxB (pt_mono hM (by rw [encFP_length]) le_rfl)
  -- layer 5: `k + s` and `width - 1`
  have L5 : ∀ aQ aS : ℕ,
      PT (.bind .add (av 5) (av 6) (.bind .sub (av 15) (al 1)
          (matP 21 (shiftP (outs (fpAtoms (av 6) (av 5) (av 19) (av 20))) 21 1)
            (matP 24 (shiftP (Tw.call 4 24 [av 15, al 1, av 23, av 21]) 24 1)
              (.bind .div (av 24) (al 3) (Tl.call 5 28 [av 9, av 18, av 15, av 26, av 27]))))))
        (E5 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length aQ aS)
        (fun mm => (Q mm ∧ HeapAt mm aQ (encL (qiL base d m reg))) ∧ HeapAt mm aS (encL (srcL base d m reg)))
        (encGtL (WiredProduct.link (base + (WiredPhaseQuot.gates base d m reg).length) (srcL base d m reg)
          (FrontPermutation.gates d k s)))
        (1 + (1 + (2 * 76 + 7 * 76 + (Cw * 78 * (2 * d + 9) ^ 2 + 7 * (3 * (FrontPermutation.gates d k s).length) +
          (1 + Cl * (2 * d + 8 + (FrontPermutation.gates d k s).length + 1)) + 10) + 10)))
        (BL Cq Cr Cw Cl base d m W k s) := by
    intro aQ aS
    refine pt_bind .add (av 5) (av 6) (by simp [Atom.WS, E5_length])
      (by simp [Atom.WS, E5_length]) (hx_E5a ..)
      (pt_bind .sub (av 15) (al 1) (by simp [Atom.WS, E5_length]) (by simp [Atom.WS])
        (hx_E5b ..) (L6 aQ aS) ?_) ?_
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SL; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SL; omega) Z hZ
  -- layer 4: the resized digits, copied to the heap
  have L4 : ∀ aQ : ℕ,
      PT (matP 16 (shiftP (resP.call 3 16 [av 13, av 11, av 15]) 16 1)
          (.bind .add (av 5) (av 6) (.bind .sub (av 15) (al 1)
            (matP 21 (shiftP (outs (fpAtoms (av 6) (av 5) (av 19) (av 20))) 21 1)
              (matP 24 (shiftP (Tw.call 4 24 [av 15, al 1, av 23, av 21]) 24 1)
                (.bind .div (av 24) (al 3) (Tl.call 5 28 [av 9, av 18, av 15, av 26, av 27])))))))
        (E4 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length aQ)
        (fun mm => Q mm ∧ HeapAt mm aQ (encL (qiL base d m reg)))
        (encGtL (WiredProduct.link (base + (WiredPhaseQuot.gates base d m reg).length) (srcL base d m reg)
          (FrontPermutation.gates d k s)))
        (2 + 10 * (2 * d + 8) + 7 * (2 * d + 8) +
          (1 + (1 + (2 * 76 + 7 * 76 + (Cw * 78 * (2 * d + 9) ^ 2 + 7 * (3 * (FrontPermutation.gates d k s).length) +
          (1 + Cl * (2 * d + 8 + (FrontPermutation.gates d k s).length + 1)) + 10) + 10))) + 10)
        (BL Cq Cr Cw Cl base d m W k s) := by
    intro aQ
    have hT := pt_call (L := E4 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length aQ)
      (Q := fun mm => Q mm ∧ HeapAt mm aQ (encL (qiL base d m reg)))
      (resP_pt aQ (2 * d + 8) (qiL base d m reg) hqi0) [av 13, av 11, av 15] rfl
      (by simp [Atom.WS, E4_length]) (fun mm hmm => ⟨by rw [av_E4, hqil], hmm.2⟩) (fun _ _ => rfl)
    rw [E4_length] at hT
    have hT' := pt_mono hT (W' := 2 + 10 * (2 * d + 8)) (B' := BL Cq Cr Cw Cl base d m W k s) le_rfl
      (max_le (Nat.zero_le _) (by simp [argsLmax, Atom.lmax]))
    have hlen : (encL (WiredScreen.resize (qiL base d m reg) (2 * d + 8))).length = 2 * d + 8 := by
      simp [encL, WiredScreen.resize_length]
    have hM := pt_mat (hmono_and hQ (hmono_heapAt _ _)) hT' (fun aS => by rw [hlen]; exact L5 aQ aS)
    rw [E4_length] at hM
    exact pt_maxB (pt_mono hM (by rw [hlen]) le_rfl)
  -- layer 3: `2 d` and the front width
  have L3 : ∀ aQ : ℕ,
      PT (.bind .mul (av 1) (al 2) (.bind .add (av 14) (al 8)
          (matP 16 (shiftP (resP.call 3 16 [av 13, av 11, av 15]) 16 1)
            (.bind .add (av 5) (av 6) (.bind .sub (av 15) (al 1)
              (matP 21 (shiftP (outs (fpAtoms (av 6) (av 5) (av 19) (av 20))) 21 1)
                (matP 24 (shiftP (Tw.call 4 24 [av 15, al 1, av 23, av 21]) 24 1)
                  (.bind .div (av 24) (al 3) (Tl.call 5 28 [av 9, av 18, av 15, av 26, av 27])))))))))
        (E3 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length aQ)
        (fun mm => Q mm ∧ HeapAt mm aQ (encL (qiL base d m reg)))
        (encGtL (WiredProduct.link (base + (WiredPhaseQuot.gates base d m reg).length) (srcL base d m reg)
          (FrontPermutation.gates d k s)))
        (1 + (1 + (2 + 10 * (2 * d + 8) + 7 * (2 * d + 8) +
          (1 + (1 + (2 * 76 + 7 * 76 + (Cw * 78 * (2 * d + 9) ^ 2 + 7 * (3 * (FrontPermutation.gates d k s).length) +
          (1 + Cl * (2 * d + 8 + (FrontPermutation.gates d k s).length + 1)) + 10) + 10))) + 10)))
        (BL Cq Cr Cw Cl base d m W k s) := by
    intro aQ
    refine pt_bind .mul (av 1) (al 2) (by simp [Atom.WS, E3_length]) (by simp [Atom.WS])
      (hx_E3a ..)
      (pt_bind .add (av 14) (al 8) (by simp [Atom.WS, E3_length]) (by simp [Atom.WS])
        (hx_E3b ..) (L4 aQ) ?_) ?_
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SL; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SL; omega) Z hZ
  -- common bounds
  have hX3 : (W + d + 9) ^ 3 = (W + d + 9) ^ 3 := rfl
  have hd3 : (d + 1) ^ 3 ≤ (W + d + 9) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hd2 : (d + 1) ^ 2 ≤ (W + d + 9) ^ 3 :=
    (Nat.pow_le_pow_left (show d + 1 ≤ W + d + 9 by omega) 2).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hK := KL_mul Cq Cr Cw Cl ((W + d + 9) ^ 3)
  have hX81 : 81 * (W + d + 9) ≤ (W + d + 9) ^ 3 := by
    have e : (W + d + 9) ^ 3 = ((W + d + 9) * (W + d + 9)) * (W + d + 9) := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 9 ≤ W + d + 9 by omega) (show 9 ≤ W + d + 9 by omega))
  have hCq2 : Cq * (d + 1) ^ 2 ≤ Cq * (W + d + 9) ^ 3 := Nat.mul_le_mul_left _ hd2
  -- layer 2: the quotient digits, copied to the heap
  have L2 : PT (matP 11 (shiftP (Tr.call 4 11 [av 0, av 1, av 2, av 10]) 11 1)
          (.bind .mul (av 1) (al 2) (.bind .add (av 14) (al 8)
          (matP 16 (shiftP (resP.call 3 16 [av 13, av 11, av 15]) 16 1)
            (.bind .add (av 5) (av 6) (.bind .sub (av 15) (al 1)
              (matP 21 (shiftP (outs (fpAtoms (av 6) (av 5) (av 19) (av 20))) 21 1)
                (matP 24 (shiftP (Tw.call 4 24 [av 15, al 1, av 23, av 21]) 24 1)
                  (.bind .div (av 24) (al 3) (Tl.call 5 28 [av 9, av 18, av 15, av 26, av 27]))))))))))
        (E2 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length) Q
        (encGtL (WiredProduct.link (base + (WiredPhaseQuot.gates base d m reg).length) (srcL base d m reg)
          (FrontPermutation.gates d k s)))
        (Cr * (d + 1) ^ 3 + 7 * (d + 2) + (1 + (1 + (2 + 10 * (2 * d + 8) + 7 * (2 * d + 8) +
          (1 + (1 + (2 * 76 + 7 * 76 + (Cw * 78 * (2 * d + 9) ^ 2 + 7 * (3 * (FrontPermutation.gates d k s).length) +
          (1 + Cl * (2 * d + 8 + (FrontPermutation.gates d k s).length + 1)) + 10) + 10))) + 10))) + 10)
        (BL Cq Cr Cw Cl base d m W k s) := by
    have hT := pt_call (L := E2 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length) (Q := Q)
      (hr base d m (d + 2) reg) [av 0, av 1, av 2, av 10] rfl (by simp [Atom.WS, E2_length])
      (fun mm _ => by rw [av_E2]) (fun _ _ => rfl)
    rw [E2_length] at hT
    have hCr : Cr * (d + 1) ^ 3 ≤ Cr * (W + d + 9) ^ 3 := Nat.mul_le_mul_left _ hd3
    have hT' := pt_mono hT (W' := Cr * (d + 1) ^ 3) (B' := BL Cq Cr Cw Cl base d m W k s) le_rfl
      (max_le (by
        unfold BL
        refine size_add_le ?_ (by unfold KL; omega)
        unfold SL; omega) (by simp [argsLmax, Atom.lmax]))
    have hlen : (encL (WiredPhaseQuot.refs base d m (d + 2) reg)).length = d + 2 := by
      simp only [encL, List.length_map]; exact hqil
    have hM := pt_mat hQ hT' (fun aQ => by rw [hlen]; exact L3 aQ)
    rw [E2_length] at hM
    exact pt_maxB (pt_mono hM (by rw [hlen]) le_rfl)
  -- layer 1: the quotient's length, the next first wire, `d + 2`
  have L1 : PT (.bind .div (av 7) (al 3) (.bind .add (av 0) (av 8) (.bind .add (av 1) (al 2)
          (matP 11 (shiftP (Tr.call 4 11 [av 0, av 1, av 2, av 10]) 11 1)
            (.bind .mul (av 1) (al 2) (.bind .add (av 14) (al 8)
          (matP 16 (shiftP (resP.call 3 16 [av 13, av 11, av 15]) 16 1)
            (.bind .add (av 5) (av 6) (.bind .sub (av 15) (al 1)
              (matP 21 (shiftP (outs (fpAtoms (av 6) (av 5) (av 19) (av 20))) 21 1)
                (matP 24 (shiftP (Tw.call 4 24 [av 15, al 1, av 23, av 21]) 24 1)
                  (.bind .div (av 24) (al 3) (Tl.call 5 28 [av 9, av 18, av 15, av 26, av 27])))))))))))))
        (E1 base d m aR W k s (WiredPhaseQuot.gates base d m reg).length) Q
        (encGtL (WiredProduct.link (base + (WiredPhaseQuot.gates base d m reg).length) (srcL base d m reg)
          (FrontPermutation.gates d k s)))
        (1 + (1 + (1 + (Cr * (d + 1) ^ 3 + 7 * (d + 2) + (1 + (1 + (2 + 10 * (2 * d + 8) + 7 * (2 * d + 8) +
          (1 + (1 + (2 * 76 + 7 * 76 + (Cw * 78 * (2 * d + 9) ^ 2 + 7 * (3 * (FrontPermutation.gates d k s).length) +
          (1 + Cl * (2 * d + 8 + (FrontPermutation.gates d k s).length + 1)) + 10) + 10))) + 10))) + 10))))
        (BL Cq Cr Cw Cl base d m W k s) := by
    refine pt_bind .div (av 7) (al 3) (by simp [Atom.WS, E1_length]) (by simp [Atom.WS]) (hx_E1a ..)
      (pt_bind .add (av 0) (av 8) (by simp [Atom.WS, E1_length]) (by simp [Atom.WS, E1_length]) (hx_E1b ..)
        (pt_bind .add (av 1) (al 2) (by simp [Atom.WS, E1_length]) (by simp [Atom.WS]) (hx_E1c ..) L2 ?_) ?_) ?_
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SL; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SL; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SL; omega) Z hZ
  -- the read: the quotient, then (counted) the rest
  have hCq : Cq * (W + (d + 1) ^ 2) ≤ Cq * (W + d + 9) ^ 3 :=
    Nat.mul_le_mul_left _ (by
      have : W ≤ (W + d + 9) ^ 3 := le_trans (by omega) hX1
      have h2 : (d + 1) ^ 2 + W ≤ (W + d + 9) ^ 2 + (W + d + 9) := by
        have := Nat.pow_le_pow_left (show d + 1 ≤ W + d + 9 by omega) 2; omega
      have h3 : (W + d + 9) ^ 2 + (W + d + 9) ≤ (W + d + 9) ^ 3 := by
        have e : (W + d + 9) ^ 3 = (W + d + 9) * (W + d + 9) ^ 2 := by ring
        have e2 : (W + d + 9) ^ 2 = (W + d + 9) * (W + d + 9) := by ring
        rw [e, e2]
        have : 2 ≤ W + d + 9 := by omega
        nlinarith
      omega)
  have hA := pt_call (L := E0 base d m aR W k s) (Q := Q) (hq base d m reg aR)
    [av 0, av 1, av 2, av 3, av 4] rfl (by simp [Atom.WS, E0_length])
    (fun mm hmm => ⟨by rw [av_E0, hW], hR mm hmm⟩) (fun _ _ => rfl)
  rw [E0_length] at hA
  have hA' := pt_mono hA (W' := Cq * (W + (d + 1) ^ 2)) (B' := BL Cq Cr Cw Cl base d m W k s)
    (by rw [hW]) (max_le (by
        rw [hW]
        unfold BL
        refine size_add_le ?_ (by unfold KL; omega)
        unfold SL; omega) (by simp [argsLmax, Atom.lmax]))
  have hC := pt_count hQ hA' (by rw [encGtL_length]; exact L1)
  rw [E0_length] at hC
  have hTop := pt_seq hQ.stableM hA' (pt_maxB hC)
  have hOut : encGtL (WiredPhaseQuot.gates base d m reg) ++
      (encGtL (WiredProduct.link (base + (WiredPhaseQuot.gates base d m reg).length) (srcL base d m reg)
          (FrontPermutation.gates d k s))) = encGtL (layG base d m reg k s) := by
    rw [layG, encGtL_append]; rfl
  refine pt_mono (pt_eq (pt_maxB hTop) hOut) ?_ le_rfl
  -- the work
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
  have hCl : Cl * (2 * d + 8 + (FrontPermutation.gates d k s).length + 1) ≤ 601 * (Cl * (W + d + 9) ^ 3) := by
    calc Cl * (2 * d + 8 + (FrontPermutation.gates d k s).length + 1) ≤ Cl * (601 * (W + d + 9) ^ 3) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 601 * (Cl * (W + d + 9) ^ 3) := by ring
  have hCr : Cr * (d + 1) ^ 3 ≤ Cr * (W + d + 9) ^ 3 := Nat.mul_le_mul_left _ hd3
  omega

end Read

end W5ag

end RandomSubcubic

end LinearQuerySynthesis
