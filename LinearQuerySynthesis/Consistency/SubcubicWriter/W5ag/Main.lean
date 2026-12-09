import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ag.LayPins

set_option autoImplicit false

/-!
# The permutation part on generic public numbers

`gatesP` (27 parameters, the layout of `partArgs`) writes both permutation-word reads (kind 6 at
`b`, kind 7 right after it) and `pinsMainP` (28 parameters, the kind last) writes the pins of the
read of the given kind, for any public numbers: the divisor is `card (i+1) / (dim (i+1) + L)`, the
working width `max W K₁ + 1`, the register word `W + 2, …, 2W + 1` (written to the heap by `regP`).
The link to `PermKinds` (`layout_gates`, `layout_pins`, `layout_d`, `divr_eq`, `regPins_eq`) is made
in `Perm.lean`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5ag

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC

/-- The register word `W + 2 + t`, `t < W` (one parameter `W`). -/
def regP : LProg := .loop (av 0) (.bind .add (av 0) (al 2) (.bind .add (av 2) (av 1) (outs [av 3])))

/-- The register word of the level state. -/
def regL (W : ℕ) : List ℕ := (List.range W).map fun t => 2 + W + t

theorem regP_pt (W : ℕ) (Q : IBC.LP.Mem → Prop) (hS : StableM Q) :
    PT regP [(W : ℤ)] Q (encL (regL W)) (2 + 6 * W) (2 * W + 2).size := by
  have := pt_loop (L := [(W : ℤ)]) (Q := Q) (av 0) (by simp [Atom.WS]) (by simp [Atom.lmax]) (C := W)
    (by simp [Atom.ev]) hS (body := .bind .add (av 0) (al 2) (.bind .add (av 2) (av 1) (outs [av 3])))
    (by simp [LProg.WS, Atom.WS, outs]) (fun t => [((2 + W + t : ℕ) : ℤ)]) (fun _ => 4) (2 * W + 2).size
    (fun t ht => by
      have hO := pt_outs (L := [(W : ℤ)] ++ [(t : ℤ)] ++ [((W + 2 : ℕ) : ℤ)] ++ [((2 + W + t : ℕ) : ℤ)])
        (Q := Q) [av 3] (by simp [Atom.WS])
      have hO' := pt_mono (pt_eq hO (o' := [((2 + W + t : ℕ) : ℤ)]) (by simp [Atom.ev])) (W' := 2)
        (B' := (2 * W + 2).size) (by simp)
        (by simp [argsLmax, Atom.lmax])
      have b2 := pt_bind (L := [(W : ℤ)] ++ [(t : ℤ)] ++ [((W + 2 : ℕ) : ℤ)]) (Q := Q) .add (av 2) (av 1)
        (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((2 + W + t : ℕ) : ℤ))
        (by simp [Op.app, Atom.ev]; ring) hO'
        (fun Z m hB _ _ _ _ => by
          rw [Int.natAbs_natCast]
          exact lt_pow_of_size_le ((size_le_of_le (by omega)).trans hB))
      have b1 := pt_bind (L := [(W : ℤ)] ++ [(t : ℤ)]) (Q := Q) .add (av 0) (al 2)
        (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((W + 2 : ℕ) : ℤ))
        (by simp [Op.app, Atom.ev]) b2
        (fun Z m hB _ _ _ _ => by
          rw [Int.natAbs_natCast]
          exact lt_pow_of_size_le ((size_le_of_le (by omega)).trans hB))
      exact pt_mono b1 (by omega) le_rfl)
  refine pt_eq (pt_mono this (by simp; omega) le_rfl) ?_
  rw [flatMap_single]; simp [encL, regL]

/-! ## Both reads on generic public numbers -/

def GA (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) : List ℤ :=
  [(i : ℤ), (J : ℤ), (d0 : ℤ), (L : ℤ), (K : ℤ), (K1 : ℤ), (K2 : ℤ), (Qn : ℤ), (Bb : ℤ), (pr : ℤ), (pc : ℤ), (rB : ℤ), (zB : ℤ), (s : ℤ), (mx : ℤ), (k : ℤ), (dn : ℤ), (e0 : ℤ), (e1 : ℤ), (W : ℤ), (D : ℤ), (AK : ℤ), (c0 : ℤ), (c1 : ℤ), (vS : ℤ), (rq : ℤ), (b : ℤ)]
def G0 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) : List ℤ :=
  GA i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b
def G1 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) : List ℤ :=
  G0 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b ++ [((dn + L : ℕ) : ℤ)]
def G2 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) : List ℤ :=
  G1 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b ++ [((c1 / (dn + L) : ℕ) : ℤ)]
def G3 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) : List ℤ :=
  G2 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b ++ [((K1 - W : ℕ) : ℤ)]
def G4 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) : List ℤ :=
  G3 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b ++ [((W + (K1 - W) : ℕ) : ℤ)]
def G5 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) : List ℤ :=
  G4 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b ++ [((W + (K1 - W) + 1 : ℕ) : ℤ)]
def G6 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR : ℕ) : List ℤ :=
  G5 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b ++ [((W : ℕ) : ℤ), ((aR + W : ℕ) : ℤ), (aR : ℤ)]
def G7 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6 : ℕ) : List ℤ :=
  G6 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR ++ [((3 * n6 : ℕ) : ℤ)]
def G8 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6 : ℕ) : List ℤ :=
  G7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6 ++ [(n6 : ℤ)] ++ [((b + n6 : ℕ) : ℤ)]
theorem G0_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) :
    (G0 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b).length = 27 := by simp [G0, GA]
theorem G1_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) :
    (G1 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b).length = 28 := by simp [G1, G0, GA]
theorem G2_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) :
    (G2 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b).length = 29 := by simp [G2, G1, G0, GA]
theorem G3_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) :
    (G3 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b).length = 30 := by simp [G3, G2, G1, G0, GA]
theorem G4_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) :
    (G4 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b).length = 31 := by simp [G4, G3, G2, G1, G0, GA]
theorem G5_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) :
    (G5 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b).length = 32 := by simp [G5, G4, G3, G2, G1, G0, GA]
theorem G6_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR : ℕ) :
    (G6 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR).length = 35 := by simp [G6, G5, G4, G3, G2, G1, G0, GA]
theorem G7_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6 : ℕ) :
    (G7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6).length = 36 := by simp [G7, G6, G5, G4, G3, G2, G1, G0, GA]
theorem G8_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6 : ℕ) :
    (G8 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6).length = 38 := by simp [G8, G7, G6, G5, G4, G3, G2, G1, G0, GA]

section EvG
variable (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6 : ℕ)

theorem hx_G0 : Op.app .add ((av 16).ev (G0 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b)) ((av 3).ev (G0 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b)) = ((dn + L : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, G0, GA]
theorem hx_G1 : Op.app .div ((av 23).ev (G1 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b)) ((av 27).ev (G1 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b)) = ((c1 / (dn + L) : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, G1, G0, GA]
theorem hx_G2 : Op.app .monus ((av 5).ev (G2 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b)) ((av 19).ev (G2 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b)) = ((K1 - W : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, G2, G1, G0, GA]; omega
theorem hx_G3 : Op.app .add ((av 19).ev (G3 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b)) ((av 29).ev (G3 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b)) = ((W + (K1 - W) : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, G3, G2, G1, G0, GA]
theorem hx_G4 : Op.app .add ((av 30).ev (G4 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b)) ((al 1).ev (G4 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b)) = ((W + (K1 - W) + 1 : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, G4, G3, G2, G1, G0, GA]
theorem av_G5 : argVals (G5 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b) [av 19] = [(W : ℤ)] := by simp [argVals, Atom.ev, G5, G4, G3, G2, G1, G0, GA]
theorem av_G6 : argVals (G6 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR) [av 26, av 31, av 28, av 34, av 19, av 15, av 13] =
    E0 b (W + (K1 - W) + 1) (c1 / (dn + L)) aR W k s := by simp [argVals, Atom.ev, E0, G6, G5, G4, G3, G2, G1, G0, GA]
theorem hx_G7 : Op.app .div ((av 35).ev (G7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6)) ((al 3).ev (G7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6)) = (n6 : ℤ) := by
  simp [Op.app, Atom.ev, G7, G6, G5, G4, G3, G2, G1, G0, GA]
theorem hx_G7b : Op.app .add ((av 26).ev (G7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6 ++ [(n6 : ℤ)])) ((av 36).ev (G7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6 ++ [(n6 : ℤ)])) =
    ((b + n6 : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, G7, G6, G5, G4, G3, G2, G1, G0, GA]
theorem av_G8 : argVals (G8 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR n6) [av 37, av 31, av 28, av 34, av 19, av 13, av 15] =
    E0 (b + n6) (W + (K1 - W) + 1) (c1 / (dn + L)) aR W s k := by simp [argVals, Atom.ev, E0, G8, G7, G6, G5, G4, G3, G2, G1, G0, GA]

end EvG

/-- **Both permutation-word reads** (27 parameters, the layout of `partArgs`): kind 6 at `b`, kind 7
right after it. -/
def gatesP (Tq Tr Tw Tl : LProg) : LProg :=
  .bind .add (av 16) (av 3)
    (.bind .div (av 23) (av 27)
      (.bind .monus (av 5) (av 19)
        (.bind .add (av 19) (av 29)
          (.bind .add (av 30) (al 1)
            (matP 32 (shiftP (regP.call 1 32 [av 19]) 32 1)
              (.seq ((layP Tq Tr Tw Tl).call 7 35 [av 26, av 31, av 28, av 34, av 19, av 15, av 13])
                (.count (shiftP ((layP Tq Tr Tw Tl).call 7 35 [av 26, av 31, av 28, av 34, av 19, av 15, av 13]) 35 1)
                  (.bind .div (av 35) (al 3)
                    (.bind .add (av 26) (av 36)
                      ((layP Tq Tr Tw Tl).call 7 38 [av 37, av 31, av 28, av 34, av 19, av 13, av 15]))))))))))

/-- The numbers of both reads are at most `SG`. -/
def SG (Cq Cr Cw Cl b m k s K1 dn L W : ℕ) : ℕ :=
  b + 4 * m + k + s + K1 + dn + L + 3 * W + 2 + 2 * (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3)

/-- The fit width of both reads. -/
def BG (Cq Cr Cw Cl b m k s K1 dn L W : ℕ) : ℕ := (SG Cq Cr Cw Cl b m k s K1 dn L W).size + KL Cq Cr Cw Cl

theorem layG_len {k s : ℕ} (base d m : ℕ) (reg : List ℕ) (W : ℕ) (hd : 0 < d) (hm : 0 < m)
    (hmd : m ≤ 2 ^ d) (hks : k + s ≤ 2 ^ d) :
    (layG base d m reg k s).length ≤ 7000 * (W + d + 9) ^ 3 := by
  have bq := poly_q (W := W) (quot_len base d m reg hd hm hmd)
  have bF := poly_F (W := W) (fp_length hks)
  have hX1 : W + d + 9 ≤ (W + d + 9) ^ 3 := by
    calc W + d + 9 = (W + d + 9) ^ 1 := (pow_one _).symm
      _ ≤ (W + d + 9) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold layG
  rw [List.length_append, WiredProduct.length, WiredScreen.resize_length]
  have hfd : FrontPermutation.width d = 2 * d + 8 := rfl
  rw [hfd]; omega

section Gates

variable {Tq Tr Tw Tl : LProg} {Cq Cr Cw Cl : ℕ}

theorem gatesP_pt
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
    (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b : ℕ) (hm : 0 < (c1 / (dn + L))) (hmd : (c1 / (dn + L)) ≤ 2 ^ (W + (K1 - W) + 1)) (hks : k + s ≤ 2 ^ (W + (K1 - W) + 1)) :
    PT (gatesP Tq Tr Tw Tl) (G0 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b) (fun _ => True)
      (encGtL (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s ++
        layG (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) s k))
      (4 * (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3)) (BG Cq Cr Cw Cl b (c1 / (dn + L)) k s K1 dn L W) := by
  have hd : 0 < (W + (K1 - W) + 1) := by omega
  have hregl : (regL W).length = W := by simp [regL]
  have hn6 := layG_len (k := k) (s := s) b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) W hd hm hmd hks
  have hKX : 20000 * (W + (W + (K1 - W) + 1) + 9) ^ 3 ≤ (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3) := Nat.mul_le_mul_right _ (by unfold KL; omega)
  have hX1 : W + (W + (K1 - W) + 1) + 9 ≤ (W + (W + (K1 - W) + 1) + 9) ^ 3 := by
    calc W + (W + (K1 - W) + 1) + 9 = (W + (W + (K1 - W) + 1) + 9) ^ 1 := (pow_one _).symm
      _ ≤ (W + (W + (K1 - W) + 1) + 9) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hBS : (SG Cq Cr Cw Cl b (c1 / (dn + L)) k s K1 dn L W).size ≤ (BG Cq Cr Cw Cl b (c1 / (dn + L)) k s K1 dn L W) := by unfold BG; omega
  have hv : ∀ (x : ℕ), x ≤ (SG Cq Cr Cw Cl b (c1 / (dn + L)) k s K1 dn L W) → ∀ Z, (BG Cq Cr Cw Cl b (c1 / (dn + L)) k s K1 dn L W) ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z :=
    fun x hx Z hZ => natAbs_lt_of hx hBS hZ
  -- the kind-7 read at `b + |kind-6 read|`
  have L8 : ∀ aR : ℕ, PT ((layP Tq Tr Tw Tl).call 7 38 [av 37, av 31, av 28, av 34, av 19, av 13, av 15])
      (G8 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (fun mm => True ∧ HeapAt mm aR (encL (regL W)))
      (encGtL (layG (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) s k)) (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3) (BG Cq Cr Cw Cl b (c1 / (dn + L)) k s K1 dn L W) := by
    intro aR
    have h := pt_call (L := G8 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (Q := fun mm => True ∧ HeapAt mm aR (encL (regL W)))
      (layP_pt hq hr hw hl (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) aR W s k (regL W)
        (fun mm => HeapAt mm aR (encL (regL W))) (hmono_heapAt _ _) (fun _ h => h) hregl hd hm hmd (by omega))
      [av 37, av 31, av 28, av 34, av 19, av 13, av 15] rfl (by simp [Atom.WS, G8_length])
      (fun mm hmm => ⟨by rw [av_G8], hmm.2⟩) (fun _ _ => rfl)
    rw [G8_length] at h
    refine pt_mono h le_rfl (max_le ?_ (by simp [argsLmax, Atom.lmax]))
    unfold BL BG
    refine size_add_le ?_ le_rfl
    unfold SL SG; omega
  have L7 : ∀ aR : ℕ, PT (.bind .div (av 35) (al 3) (.bind .add (av 26) (av 36)
        ((layP Tq Tr Tw Tl).call 7 38 [av 37, av 31, av 28, av 34, av 19, av 13, av 15])))
      (G7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (fun mm => True ∧ HeapAt mm aR (encL (regL W)))
      (encGtL (layG (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) s k)) (1 + (1 + (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3))) (BG Cq Cr Cw Cl b (c1 / (dn + L)) k s K1 dn L W) := by
    intro aR
    refine pt_bind .div (av 35) (al 3) (by simp [Atom.WS, G7_length]) (by simp [Atom.WS]) (hx_G7 ..)
      (pt_bind .add (av 26) (av 36) (by simp [Atom.WS, G7_length]) (by simp [Atom.WS, G7_length])
        (hx_G7b ..) (L8 aR) ?_) ?_
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SG; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SG; omega) Z hZ
  -- both reads
  have L6 : ∀ aR : ℕ, PT
      (.seq ((layP Tq Tr Tw Tl).call 7 35 [av 26, av 31, av 28, av 34, av 19, av 15, av 13])
        (.count (shiftP ((layP Tq Tr Tw Tl).call 7 35 [av 26, av 31, av 28, av 34, av 19, av 15, av 13]) 35 1)
          (.bind .div (av 35) (al 3) (.bind .add (av 26) (av 36)
            ((layP Tq Tr Tw Tl).call 7 38 [av 37, av 31, av 28, av 34, av 19, av 13, av 15])))))
      (G6 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR) (fun mm => True ∧ HeapAt mm aR (encL (regL W)))
      (encGtL (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s) ++ encGtL (layG (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) s k))
      ((KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3) + (4 + (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3) + (1 + (1 + (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3))))) (BG Cq Cr Cw Cl b (c1 / (dn + L)) k s K1 dn L W) := by
    intro aR
    have hQ' : HMono (fun mm : IBC.LP.Mem => True ∧ HeapAt mm aR (encL (regL W))) :=
      hmono_and hmono_true (hmono_heapAt _ _)
    have h := pt_call (L := G6 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b aR) (Q := fun mm => True ∧ HeapAt mm aR (encL (regL W)))
      (layP_pt hq hr hw hl b (W + (K1 - W) + 1) (c1 / (dn + L)) aR W k s (regL W)
        (fun mm => HeapAt mm aR (encL (regL W))) (hmono_heapAt _ _) (fun _ h => h) hregl hd hm hmd hks)
      [av 26, av 31, av 28, av 34, av 19, av 15, av 13] rfl (by simp [Atom.WS, G6_length])
      (fun mm hmm => ⟨by rw [av_G6], hmm.2⟩) (fun _ _ => rfl)
    rw [G6_length] at h
    have h' := pt_mono h le_rfl (B' := (BG Cq Cr Cw Cl b (c1 / (dn + L)) k s K1 dn L W)) (max_le (by
        unfold BL BG
        refine size_add_le ?_ le_rfl
        unfold SL SG; omega) (by simp [argsLmax, Atom.lmax]))
    have hC := pt_count hQ' h' (by rw [encGtL_length]; exact L7 aR)
    rw [G6_length] at hC
    exact pt_maxB (pt_seq hQ'.stableM h' (pt_maxB hC))
  -- the public numbers and the register word
  have hR := pt_call (L := G5 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b) (Q := fun _ => True) (regP_pt W (fun _ => True) (fun _ _ _ _ => trivial))
    [av 19] rfl (by simp [Atom.WS, G5_length]) (fun mm _ => ⟨by rw [av_G5], trivial⟩) (fun _ _ => rfl)
  rw [G5_length] at hR
  have hR' := pt_mono hR le_rfl (B' := (BG Cq Cr Cw Cl b (c1 / (dn + L)) k s K1 dn L W)) (max_le (by
      unfold BG
      refine Nat.le_add_right_of_le (size_le_of_le ?_)
      unfold SG; omega) (by simp [argsLmax, Atom.lmax]))
  have hlen : (encL (regL W)).length = W := by simp [encL, regL]
  have hM := pt_mat hmono_true hR' (fun aR => by rw [hlen]; exact L6 aR)
  rw [G5_length] at hM
  have hTop : PT (gatesP Tq Tr Tw Tl) (G0 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b) (fun _ => True)
      (encGtL (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s) ++ encGtL (layG (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) s k))
      (1 + (1 + (1 + (1 + (1 + ((2 + 6 * W) + 7 * W + ((KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3) + (4 + (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3) + (1 + (1 + (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3))))) + 10))))))
      (BG Cq Cr Cw Cl b (c1 / (dn + L)) k s K1 dn L W) := by
    refine pt_bind .add (av 16) (av 3) (by simp [Atom.WS, G0_length]) (by simp [Atom.WS, G0_length]) (hx_G0 ..)
      (pt_bind .div (av 23) (av 27) (by simp [Atom.WS, G0_length]) (by simp [Atom.WS, G0_length]) (hx_G1 ..)
        (pt_bind .monus (av 5) (av 19) (by simp [Atom.WS, G0_length]) (by simp [Atom.WS, G0_length]) (hx_G2 ..)
          (pt_bind .add (av 19) (av 29) (by simp [Atom.WS, G0_length]) (by simp [Atom.WS, G0_length]) (hx_G3 ..)
            (pt_bind .add (av 30) (al 1) (by simp [Atom.WS, G0_length]) (by simp [Atom.WS]) (hx_G4 ..)
              (pt_maxB (pt_mono hM (by rw [hlen]) le_rfl)) ?_) ?_) ?_) ?_) ?_
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SG; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SG; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SG; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SG; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SG; omega) Z hZ
  refine pt_mono (pt_eq hTop (encGtL_append _ _).symm) ?_ le_rfl
  omega

end Gates

/-! ## The pins on generic public numbers -/

def H0 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) : List ℤ :=
  GA i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b ++ [(kk : ℤ)]
def H1 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) : List ℤ :=
  H0 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk ++ [((dn + L : ℕ) : ℤ)]
def H2 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) : List ℤ :=
  H1 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk ++ [((c1 / (dn + L) : ℕ) : ℤ)]
def H3 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) : List ℤ :=
  H2 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk ++ [((K1 - W : ℕ) : ℤ)]
def H4 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) : List ℤ :=
  H3 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk ++ [((W + (K1 - W) : ℕ) : ℤ)]
def H5 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) : List ℤ :=
  H4 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk ++ [((W + (K1 - W) + 1 : ℕ) : ℤ)]
def H6 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR : ℕ) : List ℤ :=
  H5 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk ++ [((W : ℕ) : ℤ), ((aR + W : ℕ) : ℤ), (aR : ℤ)]
def H7 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6 : ℕ) : List ℤ :=
  H6 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR ++ [((3 * n6 : ℕ) : ℤ)]
def H8 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6 : ℕ) : List ℤ :=
  H7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6 ++ [(n6 : ℤ)] ++ [((b + n6 : ℕ) : ℤ)]
def H9 (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6 : ℕ) : List ℤ :=
  H8 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6 ++ [if kk = 6 then (1 : ℤ) else 0]
theorem H0_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) :
    (H0 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk).length = 28 := by simp [H0, GA]
theorem H1_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) :
    (H1 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk).length = 29 := by simp [H1, H0, GA]
theorem H2_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) :
    (H2 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk).length = 30 := by simp [H2, H1, H0, GA]
theorem H3_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) :
    (H3 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk).length = 31 := by simp [H3, H2, H1, H0, GA]
theorem H4_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) :
    (H4 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk).length = 32 := by simp [H4, H3, H2, H1, H0, GA]
theorem H5_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) :
    (H5 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk).length = 33 := by simp [H5, H4, H3, H2, H1, H0, GA]
theorem H6_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR : ℕ) :
    (H6 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR).length = 36 := by simp [H6, H5, H4, H3, H2, H1, H0, GA]
theorem H7_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6 : ℕ) :
    (H7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6).length = 37 := by simp [H7, H6, H5, H4, H3, H2, H1, H0, GA]
theorem H8_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6 : ℕ) :
    (H8 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6).length = 39 := by simp [H8, H7, H6, H5, H4, H3, H2, H1, H0, GA]
theorem H9_length (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6 : ℕ) :
    (H9 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6).length = 40 := by simp [H9, H8, H7, H6, H5, H4, H3, H2, H1, H0, GA]

section EvH
variable (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6 : ℕ)

theorem hx_H0 : Op.app .add ((av 16).ev (H0 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk)) ((av 3).ev (H0 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk)) = ((dn + L : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, H0, GA]
theorem hx_H1 : Op.app .div ((av 23).ev (H1 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk)) ((av 28).ev (H1 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk)) = ((c1 / (dn + L) : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, H1, H0, GA]
theorem hx_H2 : Op.app .monus ((av 5).ev (H2 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk)) ((av 19).ev (H2 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk)) = ((K1 - W : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, H2, H1, H0, GA]; omega
theorem hx_H3 : Op.app .add ((av 19).ev (H3 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk)) ((av 30).ev (H3 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk)) = ((W + (K1 - W) : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, H3, H2, H1, H0, GA]
theorem hx_H4 : Op.app .add ((av 31).ev (H4 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk)) ((al 1).ev (H4 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk)) = ((W + (K1 - W) + 1 : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, H4, H3, H2, H1, H0, GA]
theorem av_H5 : argVals (H5 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk) [av 19] = [(W : ℤ)] := by simp [argVals, Atom.ev, H5, H4, H3, H2, H1, H0, GA]
theorem av_H6 : argVals (H6 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR) [av 26, av 32, av 29, av 35, av 19, av 15, av 13] =
    E0 b (W + (K1 - W) + 1) (c1 / (dn + L)) aR W k s := by simp [argVals, Atom.ev, E0, H6, H5, H4, H3, H2, H1, H0, GA]
theorem hx_H7 : Op.app .div ((av 36).ev (H7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6)) ((al 3).ev (H7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6)) = (n6 : ℤ) := by
  simp [Op.app, Atom.ev, H7, H6, H5, H4, H3, H2, H1, H0, GA]
theorem hx_H7b : Op.app .add ((av 26).ev (H7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6 ++ [(n6 : ℤ)])) ((av 37).ev (H7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6 ++ [(n6 : ℤ)])) =
    ((b + n6 : ℕ) : ℤ) := by
  simp [Op.app, Atom.ev, H7, H6, H5, H4, H3, H2, H1, H0, GA]
theorem hx_H8 : Op.app .eq ((av 27).ev (H8 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6)) ((al 6).ev (H8 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6)) =
    if kk = 6 then (1 : ℤ) else 0 := by
  simp [Op.app, Atom.ev, H8, H7, H6, H5, H4, H3, H2, H1, H0, GA]
  split_ifs <;> omega
theorem ev_H9 : (av 39).ev (H9 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6) = if kk = 6 then (1 : ℤ) else 0 := by
  simp [Atom.ev, H9, H8, H7, H6, H5, H4, H3, H2, H1, H0, GA]
theorem av_H9a : argVals (H9 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6) [av 26, av 32, av 29, av 35, av 19, av 15, av 13, av 5, av 6] =
    P0 b (W + (K1 - W) + 1) (c1 / (dn + L)) aR W k s K1 K2 := by simp [argVals, Atom.ev, P0, H9, H8, H7, H6, H5, H4, H3, H2, H1, H0, GA]
theorem av_H9b : argVals (H9 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR n6) [av 38, av 32, av 29, av 35, av 19, av 13, av 15, av 5, av 6] =
    P0 (b + n6) (W + (K1 - W) + 1) (c1 / (dn + L)) aR W s k K1 K2 := by simp [argVals, Atom.ev, P0, H9, H8, H7, H6, H5, H4, H3, H2, H1, H0, GA]

end EvH

/-- **The pins of the read of kind `k`** (28 parameters: the layout of `partArgs`, then `k`): the
kind-6 read at `b` if `k = 6`, else the kind-7 read after it. -/
def pinsMainP (Tq Tr Tw Tl To : LProg) : LProg :=
  .bind .add (av 16) (av 3)
    (.bind .div (av 23) (av 28)
      (.bind .monus (av 5) (av 19)
        (.bind .add (av 19) (av 30)
          (.bind .add (av 31) (al 1)
            (matP 33 (shiftP (regP.call 1 33 [av 19]) 33 1)
              (.count (shiftP ((layP Tq Tr Tw Tl).call 7 36 [av 26, av 32, av 29, av 35, av 19, av 15, av 13]) 36 1)
                (.bind .div (av 36) (al 3)
                  (.bind .add (av 26) (av 37)
                    (.bind .eq (av 27) (al 6)
                      (.ite (av 39)
                        ((pinsP Tq Tw To).call 9 40 [av 26, av 32, av 29, av 35, av 19, av 15, av 13, av 5, av 6])
                        ((pinsP Tq Tw To).call 9 40 [av 38, av 32, av 29, av 35, av 19, av 13, av 15, av 5, av 6])))))))))))

/-- The numbers of the pins twin are at most `SH`. -/
def SH (Cq Cr Cw Cl Co b m k s K1 dn L W : ℕ) : ℕ :=
  b + 4 * m + k + s + K1 + dn + L + 3 * W + 2 + 2 * (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3) +
    KP Cq Cw Co * (W + (W + (K1 - W) + 1) + 9) ^ 3

/-- The fit width of the pins twin. -/
def BH (Cq Cr Cw Cl Co b m k s K1 dn L W : ℕ) : ℕ :=
  (SH Cq Cr Cw Cl Co b m k s K1 dn L W).size + (KL Cq Cr Cw Cl + KP Cq Cw Co)

section PinsMain

variable {Tq Tr Tw Tl To : LProg} {Cq Cr Cw Cl Co : ℕ}

theorem pinsMainP_pt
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
    (i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk : ℕ) (hm : 0 < (c1 / (dn + L))) (hmd : (c1 / (dn + L)) ≤ 2 ^ (W + (K1 - W) + 1)) (hks : k + s ≤ 2 ^ (W + (K1 - W) + 1)) :
    PT (pinsMainP Tq Tr Tw Tl To) (H0 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk) (fun _ => True) (if kk = 6 then encL (layPins b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s K1 K2) else
        encL (layPins (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) s k K1 K2))
      (2 * (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3) + (KP Cq Cw Co * (W + (W + (K1 - W) + 1) + 9) ^ 3) + 4 * K2) (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W) := by
  have hd : 0 < (W + (K1 - W) + 1) := by omega
  have hregl : (regL W).length = W := by simp [regL]
  have hn6 := layG_len (k := k) (s := s) b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) W hd hm hmd hks
  have hKX : 20000 * (W + (W + (K1 - W) + 1) + 9) ^ 3 ≤ (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3) := Nat.mul_le_mul_right _ (by unfold KL; omega)
  have hKPX : 20000 * (W + (W + (K1 - W) + 1) + 9) ^ 3 ≤ (KP Cq Cw Co * (W + (W + (K1 - W) + 1) + 9) ^ 3) := Nat.mul_le_mul_right _ (by unfold KP; omega)
  have hX1 : W + (W + (K1 - W) + 1) + 9 ≤ (W + (W + (K1 - W) + 1) + 9) ^ 3 := by
    calc W + (W + (K1 - W) + 1) + 9 = (W + (W + (K1 - W) + 1) + 9) ^ 1 := (pow_one _).symm
      _ ≤ (W + (W + (K1 - W) + 1) + 9) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hBS : (SH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W).size ≤ (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W) := by unfold BH; omega
  have hv : ∀ (x : ℕ), x ≤ (SH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W) → ∀ Z, (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W) ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z :=
    fun x hx Z hZ => natAbs_lt_of hx hBS hZ
  have hBP1 : BP Cq Cw Co b (W + (K1 - W) + 1) (c1 / (dn + L)) W k s K1 ≤ (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W) := by
    unfold BP BH
    have : (SP Cq Cw Co b (W + (K1 - W) + 1) (c1 / (dn + L)) W k s K1).size ≤ (SH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W).size := size_le_of_le (by unfold SP SH; omega)
    omega
  have hBP2 : BP Cq Cw Co (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) W s k K1 ≤ (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W) := by
    unfold BP BH
    have : (SP Cq Cw Co (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) W s k K1).size ≤ (SH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W).size :=
      size_le_of_le (by unfold SP SH; omega)
    omega
  -- the branch on the kind
  have L9 : ∀ aR : ℕ, PT (.ite (av 39)
        ((pinsP Tq Tw To).call 9 40 [av 26, av 32, av 29, av 35, av 19, av 15, av 13, av 5, av 6])
        ((pinsP Tq Tw To).call 9 40 [av 38, av 32, av 29, av 35, av 19, av 13, av 15, av 5, av 6]))
      (H9 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (fun mm => True ∧ HeapAt mm aR (encL (regL W))) (if kk = 6 then encL (layPins b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s K1 K2) else
        encL (layPins (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) s k K1 K2))
      (1 + ((KP Cq Cw Co * (W + (W + (K1 - W) + 1) + 9) ^ 3) + 4 * K2)) (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W) := by
    intro aR
    have h1 := pt_call (L := H9 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (Q := fun mm => True ∧ HeapAt mm aR (encL (regL W)))
      (pinsP_pt hq hw ho b (W + (K1 - W) + 1) (c1 / (dn + L)) aR W k s K1 K2 (regL W)
        (fun mm => HeapAt mm aR (encL (regL W))) (hmono_heapAt _ _) (fun _ h => h) hregl hd hm hmd hks)
      [av 26, av 32, av 29, av 35, av 19, av 15, av 13, av 5, av 6] rfl (by simp [Atom.WS, H9_length])
      (fun mm hmm => ⟨by rw [av_H9a], hmm.2⟩) (fun _ _ => rfl)
    have h2 := pt_call (L := H9 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (Q := fun mm => True ∧ HeapAt mm aR (encL (regL W)))
      (pinsP_pt hq hw ho (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) aR W s k K1 K2 (regL W)
        (fun mm => HeapAt mm aR (encL (regL W))) (hmono_heapAt _ _) (fun _ h => h) hregl hd hm hmd (by omega))
      [av 38, av 32, av 29, av 35, av 19, av 13, av 15, av 5, av 6] rfl (by simp [Atom.WS, H9_length])
      (fun mm hmm => ⟨by rw [av_H9b], hmm.2⟩) (fun _ _ => rfl)
    rw [H9_length] at h1 h2
    have h1' := pt_mono h1 le_rfl (B' := (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W)) (max_le hBP1 (by simp [argsLmax, Atom.lmax]))
    have h2' := pt_mono h2 le_rfl (B' := (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W)) (max_le hBP2 (by simp [argsLmax, Atom.lmax]))
    by_cases hk6 : kk = 6
    · refine pt_eq (pt_iteT (av 39) (by simp [Atom.WS, H9_length]) (by rw [ev_H9]; simp [hk6]) h1' h2'.ws) ?_
      simp [hk6]
    · refine pt_eq (pt_iteF (av 39) (by simp [Atom.WS, H9_length]) (by rw [ev_H9]; simp [hk6]) h2' h1'.ws) ?_
      simp [hk6]
  have L8 : ∀ aR : ℕ, PT (.bind .div (av 36) (al 3) (.bind .add (av 26) (av 37) (.bind .eq (av 27) (al 6)
        (.ite (av 39)
          ((pinsP Tq Tw To).call 9 40 [av 26, av 32, av 29, av 35, av 19, av 15, av 13, av 5, av 6])
          ((pinsP Tq Tw To).call 9 40 [av 38, av 32, av 29, av 35, av 19, av 13, av 15, av 5, av 6])))))
      (H7 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (fun mm => True ∧ HeapAt mm aR (encL (regL W))) (if kk = 6 then encL (layPins b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s K1 K2) else
        encL (layPins (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) s k K1 K2))
      (1 + (1 + (1 + (1 + ((KP Cq Cw Co * (W + (W + (K1 - W) + 1) + 9) ^ 3) + 4 * K2))))) (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W) := by
    intro aR
    refine pt_bind .div (av 36) (al 3) (by simp [Atom.WS, H7_length]) (by simp [Atom.WS]) (hx_H7 ..)
      (pt_bind .add (av 26) (av 37) (by simp [Atom.WS, H7_length]) (by simp [Atom.WS, H7_length])
        (hx_H7b ..)
        (pt_bind .eq (av 27) (al 6) (by simp [Atom.WS, H7_length]) (by simp [Atom.WS]) (hx_H8 ..)
          (L9 aR) ?_) ?_) ?_
    · intro Z mm hZ _ _ _ _
      have h1 : 1 < 2 ^ Z := Nat.one_lt_two_pow (by unfold BH KL at hZ; omega)
      split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SH; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SH; omega) Z hZ
  have L6 : ∀ aR : ℕ, PT
      (.count (shiftP ((layP Tq Tr Tw Tl).call 7 36 [av 26, av 32, av 29, av 35, av 19, av 15, av 13]) 36 1)
        (.bind .div (av 36) (al 3) (.bind .add (av 26) (av 37) (.bind .eq (av 27) (al 6)
          (.ite (av 39)
            ((pinsP Tq Tw To).call 9 40 [av 26, av 32, av 29, av 35, av 19, av 15, av 13, av 5, av 6])
            ((pinsP Tq Tw To).call 9 40 [av 38, av 32, av 29, av 35, av 19, av 13, av 15, av 5, av 6]))))))
      (H6 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR) (fun mm => True ∧ HeapAt mm aR (encL (regL W))) (if kk = 6 then encL (layPins b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s K1 K2) else
        encL (layPins (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) s k K1 K2))
      (4 + (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3) + (1 + (1 + (1 + (1 + ((KP Cq Cw Co * (W + (W + (K1 - W) + 1) + 9) ^ 3) + 4 * K2)))))) (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W) := by
    intro aR
    have hQ' : HMono (fun mm : IBC.LP.Mem => True ∧ HeapAt mm aR (encL (regL W))) :=
      hmono_and hmono_true (hmono_heapAt _ _)
    have h := pt_call (L := H6 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk aR) (Q := fun mm => True ∧ HeapAt mm aR (encL (regL W)))
      (layP_pt hq hr hw hl b (W + (K1 - W) + 1) (c1 / (dn + L)) aR W k s (regL W)
        (fun mm => HeapAt mm aR (encL (regL W))) (hmono_heapAt _ _) (fun _ h => h) hregl hd hm hmd hks)
      [av 26, av 32, av 29, av 35, av 19, av 15, av 13] rfl (by simp [Atom.WS, H6_length])
      (fun mm hmm => ⟨by rw [av_H6], hmm.2⟩) (fun _ _ => rfl)
    rw [H6_length] at h
    have h' := pt_mono h le_rfl (B' := (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W)) (max_le (by
        unfold BL BH
        have : (SL Cq Cr Cw Cl b (W + (K1 - W) + 1) (c1 / (dn + L)) W k s).size ≤ (SH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W).size := size_le_of_le (by unfold SL SH; omega)
        omega) (by simp [argsLmax, Atom.lmax]))
    have hC := pt_count hQ' h' (by rw [encGtL_length]; exact L8 aR)
    rw [H6_length] at hC
    exact pt_maxB hC
  have hR := pt_call (L := H5 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk) (Q := fun _ => True) (regP_pt W (fun _ => True) (fun _ _ _ _ => trivial))
    [av 19] rfl (by simp [Atom.WS, H5_length]) (fun mm _ => ⟨by rw [av_H5], trivial⟩) (fun _ _ => rfl)
  rw [H5_length] at hR
  have hR' := pt_mono hR le_rfl (B' := (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W)) (max_le (by
      unfold BH
      refine Nat.le_add_right_of_le (size_le_of_le ?_)
      unfold SH; omega) (by simp [argsLmax, Atom.lmax]))
  have hlen : (encL (regL W)).length = W := by simp [encL, regL]
  have hM := pt_mat hmono_true hR' (fun aR => by rw [hlen]; exact L6 aR)
  rw [H5_length] at hM
  have hTop : PT (pinsMainP Tq Tr Tw Tl To) (H0 i J d0 L K K1 K2 Qn Bb pr pc rB zB s mx k dn e0 e1 W D AK c0 c1 vS rq b kk) (fun _ => True) (if kk = 6 then encL (layPins b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s K1 K2) else
        encL (layPins (b + (layG b (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) k s).length) (W + (K1 - W) + 1) (c1 / (dn + L)) (regL W) s k K1 K2))
      (1 + (1 + (1 + (1 + (1 + ((2 + 6 * W) + 7 * W +
        (4 + (KL Cq Cr Cw Cl * (W + (W + (K1 - W) + 1) + 9) ^ 3) + (1 + (1 + (1 + (1 + ((KP Cq Cw Co * (W + (W + (K1 - W) + 1) + 9) ^ 3) + 4 * K2)))))) + 10))))))
      (BH Cq Cr Cw Cl Co b (c1 / (dn + L)) k s K1 dn L W) := by
    refine pt_bind .add (av 16) (av 3) (by simp [Atom.WS, H0_length]) (by simp [Atom.WS, H0_length]) (hx_H0 ..)
      (pt_bind .div (av 23) (av 28) (by simp [Atom.WS, H0_length]) (by simp [Atom.WS, H0_length]) (hx_H1 ..)
        (pt_bind .monus (av 5) (av 19) (by simp [Atom.WS, H0_length]) (by simp [Atom.WS, H0_length]) (hx_H2 ..)
          (pt_bind .add (av 19) (av 30) (by simp [Atom.WS, H0_length]) (by simp [Atom.WS, H0_length]) (hx_H3 ..)
            (pt_bind .add (av 31) (al 1) (by simp [Atom.WS, H0_length]) (by simp [Atom.WS]) (hx_H4 ..)
              (pt_maxB (pt_mono hM (by rw [hlen]) le_rfl)) ?_) ?_) ?_) ?_) ?_
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SH; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SH; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SH; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SH; omega) Z hZ
    · intro Z mm hZ _ _ _ _
      exact hv _ (by unfold SH; omega) Z hZ
  refine pt_mono hTop ?_ le_rfl
  omega

end PinsMain

end W5ag

end RandomSubcubic

end LinearQuerySynthesis
