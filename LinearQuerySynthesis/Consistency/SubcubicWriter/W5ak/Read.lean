import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.CompGates
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Kit
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.G1dIface

set_option autoImplicit false

/-!
# One field read at working width `W`

`frP Tq Tr Tm` (5 parameters `base, W, D, M, aR`, the register word `ws` at `aR`) writes the gates of one
read at working width `W`: the address quotient `WiredPhaseQuot.gates base W D ws` (`QuotT`, discharged by
`quot_twin_pf`), then the remainder `remG (base + |quotient|) W M refs` (`RemT`, discharged by `rem_twin_pf`)
on the quotient's low digits `refs = WiredPhaseQuot.refs base W D (width W) ws` (`RefsT`, discharged by
`quotRefs_twin_pf`, copied to the heap). `fpP Tq Tr Tp` (6 parameters `base, W, D, M, B, aR`) writes the
read's `B` output pins: the remainder's output word (`RemPT`, discharged by `remPins_twin_pf`) resized to `B`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5akR

open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ak SLC TwinRC RecordRoot

/-! ## Section definitions (`QuotT`, `RefsT`, `RemT`, `RemPT`, `quotT_ex`, ...) -/

/-- Body predicate `QuotT` of `quot_twin_stmt` (discharged by `quot_twin_pf`). -/
def QuotT (T : LProg) (C : ℕ) : Prop := ∀ (base d m : ℕ) (ws : List ℕ) (a : ℕ),
    IsTwin T 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)] ∧
        HeapAt mm a (encL ws))
      (fun _ _ => encGtL (WiredPhaseQuot.gates base d m ws))
      (fun _ => C * (ws.length + (d + 1) ^ 2))
      (fun _ => (base + 4 * m + ws.length + C * (d + 1) ^ 2).size + C)

/-- Body predicate `RefsT` of `quotRefs_twin_stmt` (discharged by `quotRefs_twin_pf`). -/
def RefsT (T : LProg) (C : ℕ) : Prop := ∀ (base d m B : ℕ) (ws : List ℕ),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (B : ℤ)])
      (fun _ _ => encL (WiredPhaseQuot.refs base d m B ws))
      (fun _ => C * (d + 1) ^ 3)
      (fun _ => (base + 4 * m + B + C * (d + 1) ^ 3).size + C)

/-- Body predicate `RemT` discharged by `rem_twin_pf` (discharged by `rem_twin_pf`). -/
def RemT (T : LProg) (C : ℕ) : Prop := ∀ (base d m : ℕ) (r : List ℕ) (a : ℕ),
    IsTwin T 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (r.length : ℤ)] ∧
        HeapAt mm a (encL r))
      (fun _ _ => encGtL (remG base d m r))
      (fun _ => C * (r.length + (d + 1) ^ 2))
      (fun _ => (base + 4 * m + r.length + C * (d + 1) ^ 2).size + C)

/-- Body predicate `RemPT` discharged by `remPins_twin_pf` (discharged by `remPins_twin_pf`). -/
def RemPT (T : LProg) (C : ℕ) : Prop := ∀ (base d m : ℕ) (r : List ℕ),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (r.length : ℤ)])
      (fun _ _ => encL (remPins base d m r))
      (fun _ => C * (d + 1) ^ 3)
      (fun _ => (base + 4 * m + r.length + C * (d + 1) ^ 3).size + C)

theorem quotT_ex : ∃ T C, QuotT T C := FrontTwin.quot_twin_pf
theorem refsT_ex : ∃ T C, RefsT T C := FrontTwin.quotRefs_twin_pf
theorem remT_ex : ∃ T C, RemT T C := FrontTwin.rem_twin_pf
theorem remPT_ex : ∃ T C, RemPT T C := FrontTwin.remPins_twin_pf

/-! ## Arithmetic -/

theorem numW_zero' : ∀ l : List ℕ, numW (fun _ => (0 : ZMod 2)) l = 0
  | [] => rfl
  | _ :: l => by simp [numW, numW_zero' l]

/-- **The remainder's output word is never empty** (its length is `width d`). -/
theorem remPins_ne' {base d m : ℕ} (r : List ℕ) (hd : 0 < d) (hm : 0 < m) (hmd : m ≤ 2 ^ d) :
    remPins base d m r ≠ [] := by
  have key : (remPins base d m r).length =
      (remPins 1 d m (List.replicate (SignedDivision.width d) 0)).length := by
    simp [remPins]
  have hH : Holds (fun _ => (0 : ZMod 2)) (List.replicate (SignedDivision.width d) 0)
      (SignedDivision.width d) ((0 : ℕ) : ℤ) := ⟨by simp, by simp [numW_zero']⟩
  obtain ⟨_, _, hh, _⟩ := remainder (v := 0) (base := 1) (fun _ => (0 : ZMod 2))
    (List.replicate (SignedDivision.width d) 0) hd hm hmd (Nat.zero_le _) hH
    (fun j hj => by simp at hj; omega)
  intro h
  have e := hh.1
  rw [← key, h] at e
  simp [SignedDivision.width] at e

/-- The constant of the read twins. -/
def KF (Cq Cr Cm : ℕ) : ℕ := 4 * Cq + Cr + 12 * Cm + 100

theorem cube_ge (W : ℕ) : W + 1 ≤ (W + 1) ^ 3 ∧ (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by
  constructor
  · calc W + 1 = (W + 1) ^ 1 := (pow_one _).symm
      _ ≤ (W + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)

theorem refs_len (base d m B : ℕ) (ws : List ℕ) : (WiredPhaseQuot.refs base d m B ws).length ≤ B := by
  unfold WiredPhaseQuot.refs; simp

theorem width_eq (W : ℕ) : SignedDivision.width W = 11 * W + 1 := rfl

/-! ## One read: the gates -/

/-- **The gates of one read** (5 parameters `base, W, D, M, aR`). -/
def frP (Tq Tr Tm : LProg) : LProg :=
  .count (shiftP (Tq.call 5 5 [av 0, av 1, av 2, av 4, av 1]) 5 1)
   (.bind .div (av 5) (al 3)
   (.bind .add (av 0) (av 6)
   (.bind .mul (av 1) (al 11)
   (.bind .add (av 8) (al 1)
   (.seq (Tq.call 5 10 [av 0, av 1, av 2, av 4, av 1])
     (matP 10 (shiftP (Tr.call 4 10 [av 0, av 1, av 2, av 9]) 10 1)
        (Tm.call 5 13 [av 7, av 1, av 3, av 12, av 10])))))))

/-- The value of one read at working width `W`. -/
def frV (base W D M : ℕ) (ws : List ℕ) : List Gt :=
  WiredPhaseQuot.gates base W D ws ++
    remG (base + (WiredPhaseQuot.gates base W D ws).length) W M
      (WiredPhaseQuot.refs base W D (SignedDivision.width W) ws)

/-- The fit width of one read. -/
def frB (Cq Cr Cm base W D M : ℕ) : ℕ := (base + 4 * D + 4 * M + KF Cq Cr Cm * (W + 1) ^ 3).size + KF Cq Cr Cm

theorem frB_lt {Cq Cr Cm base W D M Z x : ℕ} (hx : x ≤ base + 4 * D + 4 * M + KF Cq Cr Cm * (W + 1) ^ 3)
    (hZ : frB Cq Cr Cm base W D M ≤ Z) : (x : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  refine lt_of_le_of_lt hx (W5ak.lt_pow_of_size_le ?_)
  unfold frB at hZ; omega

theorem frB_mono {Cq Cr Cm base W D M : ℕ} {C y : ℕ} (hC : C ≤ KF Cq Cr Cm)
    (hy : y ≤ base + 4 * D + 4 * M + KF Cq Cr Cm * (W + 1) ^ 3) : y.size + C ≤ frB Cq Cr Cm base W D M := by
  have := W5ak.size_mono hy
  unfold frB; omega

/-- **One read** (gates), at an argument list. -/
theorem fr_pt {Tq Tr Tm : LProg} {Cq Cr Cm : ℕ} (hq : QuotT Tq Cq) (hr : RefsT Tr Cr) (hm : RemT Tm Cm)
    (base W D M aR : ℕ) (ws : List ℕ) (hws : ws.length = W) :
    PT (frP Tq Tr Tm) [(base : ℤ), (W : ℤ), (D : ℤ), (M : ℤ), (aR : ℤ)] (fun m => HeapAt m aR (encL ws))
      (encGtL (frV base W D M ws)) (KF Cq Cr Cm * (W + 1) ^ 3) (frB Cq Cr Cm base W D M) := by
  set L0 : List ℤ := [(base : ℤ), (W : ℤ), (D : ℤ), (M : ℤ), (aR : ℤ)] with hL0
  set Q : Mem → Prop := fun m => HeapAt m aR (encL ws) with hQdef
  have hQ : W5ak.HMono Q := W5ak.hmono_heapAt _ _
  set qG := WiredPhaseQuot.gates base W D ws with hqG
  set rf := WiredPhaseQuot.refs base W D (SignedDivision.width W) ws with hrf
  set Bf := frB Cq Cr Cm base W D M with hBf
  obtain ⟨hX1, hX2⟩ := cube_ge W
  have hK : KF Cq Cr Cm * (W + 1) ^ 3 = 4 * (Cq * (W + 1) ^ 3) + Cr * (W + 1) ^ 3 + 12 * (Cm * (W + 1) ^ 3) + 100 * (W + 1) ^ 3 := by unfold KF; ring
  have hWq : Cq * (W + (W + 1) ^ 2) ≤ 2 * (Cq * (W + 1) ^ 3) := by
    have : W + (W + 1) ^ 2 ≤ 2 * (W + 1) ^ 3 := by omega
    calc Cq * (W + (W + 1) ^ 2) ≤ Cq * (2 * (W + 1) ^ 3) := Nat.mul_le_mul_left _ this
      _ = 2 * (Cq * (W + 1) ^ 3) := by ring
  have hrfl : rf.length ≤ 11 * W + 1 := by rw [hrf, ← width_eq]; exact refs_len _ _ _ _ _
  have hWm : Cm * (rf.length + (W + 1) ^ 2) ≤ 12 * (Cm * (W + 1) ^ 3) := by
    have : rf.length + (W + 1) ^ 2 ≤ 12 * (W + 1) ^ 3 := by omega
    calc Cm * (rf.length + (W + 1) ^ 2) ≤ Cm * (12 * (W + 1) ^ 3) := Nat.mul_le_mul_left _ this
      _ = 12 * (Cm * (W + 1) ^ 3) := by ring
  have hCq : Cq ≤ KF Cq Cr Cm := by unfold KF; omega
  have hCr : Cr ≤ KF Cq Cr Cm := by unfold KF; omega
  have hCm : Cm ≤ KF Cq Cr Cm := by unfold KF; omega
  have hCqX : Cq * (W + 1) ^ 2 ≤ Cq * (W + 1) ^ 3 := Nat.mul_le_mul_left _ hX2
  have hCmX : Cm * (W + 1) ^ 2 ≤ Cm * (W + 1) ^ 3 := Nat.mul_le_mul_left _ hX2
  -- the quotient, at any argument list holding its arguments
  have quotPT : ∀ L' : List ℤ, (hl : L'.length ≥ 5) → argVals L' [av 0, av 1, av 2, av 4, av 1] =
      [(base : ℤ), (W : ℤ), (D : ℤ), (aR : ℤ), (W : ℤ)] →
      PT (Tq.call 5 L'.length [av 0, av 1, av 2, av 4, av 1]) L' Q (encGtL qG) (2 * (Cq * (W + 1) ^ 3)) Bf := by
    intro L' hl hv
    have h := W5ak.pt_call (L := L') (Q := Q) (hq base W D ws aR) [av 0, av 1, av 2, av 4, av 1] rfl
      (by simp [Atom.WS]; omega)
      (fun m hm => ⟨by rw [hv, hws], hm⟩) (fun _ _ => rfl)
    refine pt_mono h ?_ ?_
    · rw [hws]; exact hWq
    · refine max_le (frB_mono hCq ?_) (by simp [argsLmax, Atom.lmax])
      rw [hws, hK]; omega
  have hQm : Q ⟨[], List.replicate aR 0 ++ encL ws⟩ := W5ak.heapAt_some aR (encL ws)
  have hlq : (encGtL qG).length ≤ 2 * (Cq * (W + 1) ^ 3) := W5ak.pt_len (quotPT L0 (by simp [hL0]) rfl) hQm
  have hl3 : (encGtL qG).length = 3 * qG.length := W5ak.encGtL_length qG
  set ℓ := qG.length with hℓ
  -- the body after the count
  set L1 := L0 ++ [((encGtL qG).length : ℤ)] with hL1
  set L2 := L1 ++ [(ℓ : ℤ)] with hL2
  set L3 := L2 ++ [((base + ℓ : ℕ) : ℤ)] with hL3
  set L4 := L3 ++ [((W * 11 : ℕ) : ℤ)] with hL4
  set L5 := L4 ++ [((W * 11 + 1 : ℕ) : ℤ)] with hL5
  have hbig : base + ℓ + 4 * M + rf.length + Cm * (W + 1) ^ 2 ≤ base + 4 * D + 4 * M + KF Cq Cr Cm * (W + 1) ^ 3 := by
    rw [hK]; omega
  -- the remainder, after the copy of the low digits
  have remPT : ∀ a : ℕ, PT (Tm.call 5 13 [av 7, av 1, av 3, av 12, av 10])
      (L5 ++ [((encL rf).length : ℤ), ((a + (encL rf).length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a (encL rf)) (encGtL (remG (base + ℓ) W M rf)) (12 * (Cm * (W + 1) ^ 3)) Bf := by
    intro a
    have hv : argVals (L5 ++ [((encL rf).length : ℤ), ((a + (encL rf).length : ℕ) : ℤ), (a : ℤ)])
        [av 7, av 1, av 3, av 12, av 10] = [((base + ℓ : ℕ) : ℤ), (W : ℤ), (M : ℤ), (a : ℤ), (rf.length : ℤ)] := by
      simp [argVals, Atom.ev, hL5, hL4, hL3, hL2, hL1, hL0, encL]
    have h := W5ak.pt_call (L := L5 ++ [((encL rf).length : ℤ), ((a + (encL rf).length : ℕ) : ℤ), (a : ℤ)])
      (Q := fun m => Q m ∧ HeapAt m a (encL rf)) (hm (base + ℓ) W M rf a) [av 7, av 1, av 3, av 12, av 10] rfl
      (by simp [Atom.WS, hL5, hL4, hL3, hL2, hL1, hL0])
      (fun m hm => ⟨hv, hm.2⟩) (fun _ _ => rfl)
    refine pt_mono h hWm ?_
    exact max_le (frB_mono hCm hbig) (by simp [argsLmax, Atom.lmax])
  -- the low digits of the quotient
  have refsPT : PT (Tr.call 4 10 [av 0, av 1, av 2, av 9]) L5 Q (encL rf) (Cr * (W + 1) ^ 3) Bf := by
    have hv : argVals L5 [av 0, av 1, av 2, av 9] =
        [(base : ℤ), (W : ℤ), (D : ℤ), ((SignedDivision.width W : ℕ) : ℤ)] := by
      simp [argVals, Atom.ev, hL5, hL4, hL3, hL2, hL1, hL0, width_eq]; omega
    have h := W5ak.pt_call (L := L5) (Q := Q) (hr base W D (SignedDivision.width W) ws) [av 0, av 1, av 2, av 9] rfl
      (by simp [Atom.WS, hL5, hL4, hL3, hL2, hL1, hL0])
      (fun m _ => hv) (fun _ _ => rfl)
    refine pt_mono h le_rfl ?_
    refine max_le (frB_mono hCr ?_) (by simp [argsLmax, Atom.lmax])
    rw [width_eq, hK]; omega
  have matPT := W5ak.pt_mat (L := L5) (Q := Q) hQ refsPT remPT
  have seqPT := pt_seq hQ.stableM (quotPT L5 (by simp [hL5, hL4, hL3, hL2, hL1, hL0])
    (by simp [argVals, Atom.ev, hL5, hL4, hL3, hL2, hL1, hL0])) matPT
  have hlen5 : L5.length = 10 := by simp [hL5, hL4, hL3, hL2, hL1, hL0]
  -- the four binders
  have b4 := pt_bind (L := L4) (Q := Q) .add (av 8) (al 1) (by simp [Atom.WS, hL4, hL3, hL2, hL1, hL0])
    trivial (x := ((W * 11 + 1 : ℕ) : ℤ)) (by simp [Op.app, Atom.ev, hL4, hL3, hL2, hL1, hL0]) seqPT
    (fun Z m hZ _ _ _ _ => frB_lt (by rw [hK]; omega) (le_trans (le_max_left _ _) hZ))
  have b3 := pt_bind (L := L3) (Q := Q) .mul (av 1) (al 11) (by simp [Atom.WS, hL3, hL2, hL1, hL0])
    trivial (x := ((W * 11 : ℕ) : ℤ)) (by simp [Op.app, Atom.ev, hL3, hL2, hL1, hL0]) b4
    (fun Z m hZ _ _ _ _ => frB_lt (by rw [hK]; omega) (le_trans (le_max_left _ _) hZ))
  have b2 := pt_bind (L := L2) (Q := Q) .add (av 0) (av 6) (by simp [Atom.WS, hL2, hL1, hL0])
    (by simp [Atom.WS, hL2, hL1, hL0]) (x := ((base + ℓ : ℕ) : ℤ)) (by simp [Op.app, Atom.ev, hL2, hL1, hL0]) b3
    (fun Z m hZ _ _ _ _ => frB_lt (by rw [hK]; omega) (le_trans (le_max_left _ _) hZ))
  have b1 := pt_bind (L := L1) (Q := Q) .div (av 5) (al 3) (by simp [Atom.WS, hL1, hL0])
    trivial (x := (ℓ : ℤ)) (by simp [Op.app, Atom.ev, hL1, hL0, hl3]) b2
    (fun Z m hZ _ _ _ _ => frB_lt (by rw [hK]; omega) (le_trans (le_max_left _ _) hZ))
  have hc := W5ak.pt_count (L := L0) (Q := Q) hQ (quotPT L0 (by simp [hL0]) rfl) b1
  refine pt_eq (pt_mono hc ?_ (by simp)) ?_
  · rw [hK]
    have : (encL rf).length = rf.length := by simp [encL]
    omega
  · rw [frV, W5ak.encGtL_append]

/-! ## One read: the output pins -/

/-- **The `B` output pins of one read** (6 parameters `base, W, D, M, B, aR`). -/
def fpP (Tq Tr Tp : LProg) : LProg :=
  .count (shiftP (Tq.call 5 6 [av 0, av 1, av 2, av 5, av 1]) 6 1)
   (.bind .div (av 6) (al 3)
   (.bind .add (av 0) (av 7)
   (.bind .mul (av 1) (al 11)
   (.bind .add (av 9) (al 1)
   (.count (shiftP (Tr.call 4 11 [av 0, av 1, av 2, av 10]) 11 1)
   (matP 12 (shiftP (Tp.call 4 12 [av 8, av 1, av 3, av 11]) 12 1)
      (W5ak.resP.call 3 15 [av 14, av 12, av 4])))))))

/-- The value of the pins of one read at working width `W`. -/
def fpV (base W D M B : ℕ) (ws : List ℕ) : List ℕ :=
  WiredScreen.resize (remPins (base + (WiredPhaseQuot.gates base W D ws).length) W M
    (WiredPhaseQuot.refs base W D (SignedDivision.width W) ws)) B

/-- The constant of the pins twin. -/
def KP (Cq Cr Cp : ℕ) : ℕ := 4 * Cq + Cr + 8 * Cp + 100

/-- The fit width of the pins twin. -/
def fpB (Cq Cr Cp base W D M : ℕ) : ℕ := (base + 4 * D + 4 * M + KP Cq Cr Cp * (W + 1) ^ 3).size + KP Cq Cr Cp

theorem fpB_lt {Cq Cr Cp base W D M Z x : ℕ} (hx : x ≤ base + 4 * D + 4 * M + KP Cq Cr Cp * (W + 1) ^ 3)
    (hZ : fpB Cq Cr Cp base W D M ≤ Z) : (x : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  refine lt_of_le_of_lt hx (W5ak.lt_pow_of_size_le ?_)
  unfold fpB at hZ; omega

theorem fpB_mono {Cq Cr Cp base W D M : ℕ} {C y : ℕ} (hC : C ≤ KP Cq Cr Cp)
    (hy : y ≤ base + 4 * D + 4 * M + KP Cq Cr Cp * (W + 1) ^ 3) : y.size + C ≤ fpB Cq Cr Cp base W D M := by
  have := W5ak.size_mono hy
  unfold fpB; omega

/-- **The pins of one read**, at an argument list. -/
theorem fp_pt {Tq Tr Tp : LProg} {Cq Cr Cp : ℕ} (hq : QuotT Tq Cq) (hr : RefsT Tr Cr) (hp : RemPT Tp Cp)
    (base W D M B aR : ℕ) (ws : List ℕ) (hws : ws.length = W) (hW : 0 < W) (hM : 0 < M) (hMW : M ≤ 2 ^ W) :
    PT (fpP Tq Tr Tp) [(base : ℤ), (W : ℤ), (D : ℤ), (M : ℤ), (B : ℤ), (aR : ℤ)] (fun m => HeapAt m aR (encL ws))
      (encL (fpV base W D M B ws)) (KP Cq Cr Cp * (W + 1) ^ 3 + 10 * B) (fpB Cq Cr Cp base W D M) := by
  set L0 : List ℤ := [(base : ℤ), (W : ℤ), (D : ℤ), (M : ℤ), (B : ℤ), (aR : ℤ)] with hL0
  set Q : Mem → Prop := fun m => HeapAt m aR (encL ws) with hQdef
  have hQ : W5ak.HMono Q := W5ak.hmono_heapAt _ _
  set qG := WiredPhaseQuot.gates base W D ws with hqG
  set rf := WiredPhaseQuot.refs base W D (SignedDivision.width W) ws with hrf
  set Bf := fpB Cq Cr Cp base W D M with hBf
  obtain ⟨hX1, hX2⟩ := cube_ge W
  have hK : KP Cq Cr Cp * (W + 1) ^ 3 = 4 * (Cq * (W + 1) ^ 3) + Cr * (W + 1) ^ 3 + 8 * (Cp * (W + 1) ^ 3) + 100 * (W + 1) ^ 3 := by unfold KP; ring
  have hWq : Cq * (W + (W + 1) ^ 2) ≤ 2 * (Cq * (W + 1) ^ 3) := by
    have : W + (W + 1) ^ 2 ≤ 2 * (W + 1) ^ 3 := by omega
    calc Cq * (W + (W + 1) ^ 2) ≤ Cq * (2 * (W + 1) ^ 3) := Nat.mul_le_mul_left _ this
      _ = 2 * (Cq * (W + 1) ^ 3) := by ring
  have hrfl : rf.length ≤ 11 * W + 1 := by rw [hrf, ← width_eq]; exact refs_len _ _ _ _ _
  have hCq : Cq ≤ KP Cq Cr Cp := by unfold KP; omega
  have hCr : Cr ≤ KP Cq Cr Cp := by unfold KP; omega
  have hCp : Cp ≤ KP Cq Cr Cp := by unfold KP; omega
  have hCqX : Cq * (W + 1) ^ 2 ≤ Cq * (W + 1) ^ 3 := Nat.mul_le_mul_left _ hX2
  have quotPT : ∀ L' : List ℤ, (hl : L'.length ≥ 6) → argVals L' [av 0, av 1, av 2, av 5, av 1] =
      [(base : ℤ), (W : ℤ), (D : ℤ), (aR : ℤ), (W : ℤ)] →
      PT (Tq.call 5 L'.length [av 0, av 1, av 2, av 5, av 1]) L' Q (encGtL qG) (2 * (Cq * (W + 1) ^ 3)) Bf := by
    intro L' hl hv
    have h := W5ak.pt_call (L := L') (Q := Q) (hq base W D ws aR) [av 0, av 1, av 2, av 5, av 1] rfl
      (by simp [Atom.WS]; omega)
      (fun m hm => ⟨by rw [hv, hws], hm⟩) (fun _ _ => rfl)
    refine pt_mono h ?_ ?_
    · rw [hws]; exact hWq
    · refine max_le (fpB_mono hCq ?_) (by simp [argsLmax, Atom.lmax])
      rw [hws, hK]; omega
  have hQm : Q ⟨[], List.replicate aR 0 ++ encL ws⟩ := W5ak.heapAt_some aR (encL ws)
  have hlq : (encGtL qG).length ≤ 2 * (Cq * (W + 1) ^ 3) := W5ak.pt_len (quotPT L0 (by simp [hL0]) rfl) hQm
  have hl3 : (encGtL qG).length = 3 * qG.length := W5ak.encGtL_length qG
  set ℓ := qG.length with hℓ
  set rp := remPins (base + ℓ) W M rf with hrp
  have hne : rp ≠ [] := remPins_ne' rf hW hM hMW
  have hrpL : (encL rp).length = rp.length := List.length_map _
  have hrfL : (encL rf).length = rf.length := List.length_map _
  set L1 := L0 ++ [((encGtL qG).length : ℤ)] with hL1
  set L2 := L1 ++ [(ℓ : ℤ)] with hL2
  set L3 := L2 ++ [((base + ℓ : ℕ) : ℤ)] with hL3
  set L4 := L3 ++ [((W * 11 : ℕ) : ℤ)] with hL4
  set L5 := L4 ++ [((W * 11 + 1 : ℕ) : ℤ)] with hL5
  set L6 := L5 ++ [((encL rf).length : ℤ)] with hL6
  -- the resize, after the copy of the remainder's output word
  have resPT : ∀ a : ℕ, PT (W5ak.resP.call 3 15 [av 14, av 12, av 4])
      (L6 ++ [((encL rp).length : ℤ), ((a + (encL rp).length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a (encL rp)) (encL (WiredScreen.resize rp B)) (2 + 10 * B) Bf := by
    intro a
    have hv : argVals (L6 ++ [((encL rp).length : ℤ), ((a + (encL rp).length : ℕ) : ℤ), (a : ℤ)])
        [av 14, av 12, av 4] = [(a : ℤ), (rp.length : ℤ), (B : ℤ)] :=
      (show argVals (L6 ++ [((encL rp).length : ℤ), ((a + (encL rp).length : ℕ) : ℤ), (a : ℤ)])
        [av 14, av 12, av 4] = [(a : ℤ), ((encL rp).length : ℤ), (B : ℤ)] from rfl).trans
        (congrArg (fun x : ℕ => [(a : ℤ), (x : ℤ), (B : ℤ)]) hrpL)
    have h := W5ak.pt_call (L := L6 ++ [((encL rp).length : ℤ), ((a + (encL rp).length : ℕ) : ℤ), (a : ℤ)])
      (Q := fun m => Q m ∧ HeapAt m a (encL rp)) (W5ak.resP_pt a B rp hne) [av 14, av 12, av 4] rfl
      (by
        have e : (L6 ++ [((encL rp).length : ℤ), ((a + (encL rp).length : ℕ) : ℤ), (a : ℤ)]).length = 15 := rfl
        rw [e]; simp [Atom.WS])
      (fun m hm => ⟨hv, hm.2⟩) (fun _ _ => rfl)
    exact pt_mono h le_rfl (by simp [argsLmax, Atom.lmax])
  -- the remainder's output word
  have rpPT : PT (Tp.call 4 12 [av 8, av 1, av 3, av 11]) L6 Q (encL rp) (Cp * (W + 1) ^ 3) Bf := by
    have hv : argVals L6 [av 8, av 1, av 3, av 11] = [((base + ℓ : ℕ) : ℤ), (W : ℤ), (M : ℤ), (rf.length : ℤ)] :=
      (show argVals L6 [av 8, av 1, av 3, av 11] =
        [((base + ℓ : ℕ) : ℤ), (W : ℤ), (M : ℤ), ((encL rf).length : ℤ)] from rfl).trans
        (congrArg (fun x : ℕ => [((base + ℓ : ℕ) : ℤ), (W : ℤ), (M : ℤ), (x : ℤ)]) hrfL)
    have h := W5ak.pt_call (L := L6) (Q := Q) (hp (base + ℓ) W M rf) [av 8, av 1, av 3, av 11] rfl
      (by simp [Atom.WS, hL6, hL5, hL4, hL3, hL2, hL1, hL0])
      (fun m _ => hv) (fun _ _ => rfl)
    refine pt_mono h le_rfl ?_
    refine max_le (fpB_mono hCp ?_) (by simp [argsLmax, Atom.lmax])
    rw [hK]; omega
  have hrpl : (encL rp).length ≤ Cp * (W + 1) ^ 3 := W5ak.pt_len rpPT hQm
  have matPT := W5ak.pt_mat (L := L6) (Q := Q) hQ rpPT resPT
  -- the low digits of the quotient, counted
  have refsPT : PT (Tr.call 4 11 [av 0, av 1, av 2, av 10]) L5 Q (encL rf) (Cr * (W + 1) ^ 3) Bf := by
    have hv : argVals L5 [av 0, av 1, av 2, av 10] =
        [(base : ℤ), (W : ℤ), (D : ℤ), ((SignedDivision.width W : ℕ) : ℤ)] := by
      simp [argVals, Atom.ev, hL5, hL4, hL3, hL2, hL1, hL0, width_eq]; omega
    have h := W5ak.pt_call (L := L5) (Q := Q) (hr base W D (SignedDivision.width W) ws) [av 0, av 1, av 2, av 10] rfl
      (by simp [Atom.WS, hL5, hL4, hL3, hL2, hL1, hL0])
      (fun m _ => hv) (fun _ _ => rfl)
    refine pt_mono h le_rfl ?_
    refine max_le (fpB_mono hCr ?_) (by simp [argsLmax, Atom.lmax])
    rw [width_eq, hK]; omega
  have cntPT := W5ak.pt_count (L := L5) (Q := Q) hQ refsPT matPT
  have b4 := pt_bind (L := L4) (Q := Q) .add (av 9) (al 1) (by simp [Atom.WS, hL4, hL3, hL2, hL1, hL0])
    trivial (x := ((W * 11 + 1 : ℕ) : ℤ)) (by simp [Op.app, Atom.ev, hL4, hL3, hL2, hL1, hL0]) cntPT
    (fun Z m hZ _ _ _ _ => fpB_lt (by rw [hK]; omega) (le_trans (le_max_left _ _) hZ))
  have b3 := pt_bind (L := L3) (Q := Q) .mul (av 1) (al 11) (by simp [Atom.WS, hL3, hL2, hL1, hL0])
    trivial (x := ((W * 11 : ℕ) : ℤ)) (by simp [Op.app, Atom.ev, hL3, hL2, hL1, hL0]) b4
    (fun Z m hZ _ _ _ _ => fpB_lt (by rw [hK]; omega) (le_trans (le_max_left _ _) hZ))
  have b2 := pt_bind (L := L2) (Q := Q) .add (av 0) (av 7) (by simp [Atom.WS, hL2, hL1, hL0])
    (by simp [Atom.WS, hL2, hL1, hL0]) (x := ((base + ℓ : ℕ) : ℤ)) (by simp [Op.app, Atom.ev, hL2, hL1, hL0]) b3
    (fun Z m hZ _ _ _ _ => fpB_lt (by rw [hK]; omega) (le_trans (le_max_left _ _) hZ))
  have b1 := pt_bind (L := L1) (Q := Q) .div (av 6) (al 3) (by simp [Atom.WS, hL1, hL0])
    trivial (x := (ℓ : ℤ)) (by simp [Op.app, Atom.ev, hL1, hL0, hl3]) b2
    (fun Z m hZ _ _ _ _ => fpB_lt (by rw [hK]; omega) (le_trans (le_max_left _ _) hZ))
  have hc := W5ak.pt_count (L := L0) (Q := Q) hQ (quotPT L0 (by simp [hL0]) rfl) b1
  refine pt_eq (pt_mono hc ?_ (by simp)) ?_
  · rw [hK]; omega
  · rw [fpV, ← hqG, ← hℓ, ← hrf, ← hrp]

end W5akR

end RandomSubcubic

end LinearQuerySynthesis
