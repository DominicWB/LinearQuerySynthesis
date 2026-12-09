import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Glue
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`subTAtoms`, `subTAtoms_ev`, `subTAtoms_length`, `subT_twin`, `subFAtoms`, `subFAtoms_ev`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-- The atoms of `subWProg q true` over `[((2 ^ q : ℕ) : ℤ)]`. -/
def subTAtoms : List Atom :=
  [.lit 3, .lit 1, .lit 0, .lit 0, .lit 1, .var 0, .lit 0, .lit 0, .lit 2, .lit (-2), .lit (-1), .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0]

set_option maxRecDepth 20000 in
theorem subTAtoms_ev (q : ℕ) :
    subTAtoms.map (Atom.ev [((2 ^ q : ℕ) : ℤ)]) = encLEs (subWProg q true) := by
  simp [subTAtoms, Atom.ev, encLEs, encLE, encWE, opd, WExp.size, subWProg]

set_option maxRecDepth 20000 in
theorem subTAtoms_length : subTAtoms.length = 16 := rfl

set_option maxRecDepth 20000 in
theorem subT_twin (q : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP subTAtoms) 1 (fun xs _ => xs = [((2 ^ q : ℕ) : ℤ)] ∧ True)
      (fun _ _ => encLEs (subWProg q true)) (fun _ => 32) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) subTAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact subTAtoms_ev ..) (fun _ => by rw [subTAtoms_length])
    (fun _ => le_refl _)

/-- The atoms of `subWProg q false` over `[(0 : ℤ)]`. -/
def subFAtoms : List Atom :=
  [.lit 2, .lit 1, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

set_option maxRecDepth 20000 in
theorem subFAtoms_ev (q : ℕ) :
    subFAtoms.map (Atom.ev [(0 : ℤ)]) = encLEs (subWProg q false) := by
  simp [subFAtoms, Atom.ev, encLEs, encLE, encWE, opd, subWProg]


/-- The atoms of `nzProg N` over `[(N : ℤ)]`. -/
def nzTAtoms : List Atom :=
  [.lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 3, .lit 0, .lit (-1), .lit 0, .lit 5,
    .lit (-1), .var 0, .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

set_option maxRecDepth 20000 in
theorem nzTAtoms_ev (N : ℕ) :
    nzTAtoms.map (Atom.ev [(N : ℤ)]) = encLEs (nzProg N) := by
  simp [nzTAtoms, Atom.ev, encLEs, encLE, encWE, opd, WExp.size, nzProg]

set_option maxRecDepth 20000 in
theorem nzTAtoms_length : nzTAtoms.length = 24 := rfl

set_option maxRecDepth 20000 in
theorem nzT_twin (N : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP nzTAtoms) 1 (fun xs _ => xs = [(N : ℤ)] ∧ True)
      (fun _ _ => encLEs (nzProg N)) (fun _ => 48) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) nzTAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact nzTAtoms_ev ..) (fun _ => by rw [nzTAtoms_length])
    (fun _ => le_refl _)

/-- The atoms of `eqProg N c` over `[(N : ℤ), (c : ℤ), ((c + 1 : ℕ) : ℤ)]`. -/
def eqTAtoms : List Atom :=
  [.lit 1, .var 1, .lit 0, .lit 0, .lit 3, .lit 0, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0, .lit 0,
    .lit 1, .var 2, .lit 0, .lit 0, .lit 3, .lit 0, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0, .lit 0,
    .lit 3, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

set_option maxRecDepth 20000 in
theorem eqTAtoms_ev (N c : ℕ) :
    eqTAtoms.map (Atom.ev [(N : ℤ), (c : ℤ), ((c + 1 : ℕ) : ℤ)]) = encLEs (eqProg N c) := by
  simp [eqTAtoms, Atom.ev, encLEs, encLE, encWE, opd, WExp.size, eqProg]

set_option maxRecDepth 20000 in
theorem eqTAtoms_length : eqTAtoms.length = 32 := rfl

set_option maxRecDepth 20000 in
theorem eqT_twin (N c : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP eqTAtoms) 3 (fun xs _ => xs = [(N : ℤ), (c : ℤ), ((c + 1 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => encLEs (eqProg N c)) (fun _ => 64) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) eqTAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact eqTAtoms_ev ..) (fun _ => by rw [eqTAtoms_length])
    (fun _ => le_refl _)

/-- The atoms of `PrepGW.phProg r` over `[((r + 1 : ℕ) : ℤ)]`. -/
def phTAtoms : List Atom :=
  [.lit 5, .lit 0, .var 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .lit 2, .var 0, .lit 0, .lit 3,
    .lit 0, .lit 3, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 1,
    .lit 1, .lit 0, .lit 0, .lit 3, .lit 4, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0, .lit 0, .lit 2,
    .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 2, .lit 2, .lit 5, .lit 0, .lit 5,
    .lit (-1), .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 5, .lit 1, .var 0, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 8, .lit 7, .var 0, .lit 0, .lit 3, .lit 1, .lit 8, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 3,
    .lit 9, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0, .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0, .lit 2, .lit 7, .lit 10, .lit 0, .lit 5, .lit (-1), .lit 1, .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0]

set_option maxRecDepth 20000 in
theorem phTAtoms_ev (r : ℕ) :
    phTAtoms.map (Atom.ev [((r + 1 : ℕ) : ℤ)]) = encLEs (PrepGW.phProg r) := by
  simp [phTAtoms, Atom.ev, encLEs, encLE, encWE, opd, WExp.size, PrepGW.phProg]

set_option maxRecDepth 20000 in
theorem phTAtoms_length : phTAtoms.length = 112 := rfl

set_option maxRecDepth 20000 in
theorem phT_twin (r : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP phTAtoms) 1 (fun xs _ => xs = [((r + 1 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => encLEs (PrepGW.phProg r)) (fun _ => 224) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) phTAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact phTAtoms_ev ..) (fun _ => by rw [phTAtoms_length])
    (fun _ => le_refl _)

/-- The atoms of `crProg q r` over `[(q : ℤ), ((q + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ), ((r + 2 : ℕ) : ℤ), ((2 ^ r : ℕ) : ℤ)]`. -/
def crTAtoms : List Atom :=
  [.lit 5, .lit 0, .var 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .lit 1, .var 1, .lit 0, .lit 3,
    .lit 0, .lit 2, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 5, .lit 1, .var 0, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 8, .lit 4, .var 0, .lit 0, .lit 3, .lit 1, .lit 5, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 5, .lit 4, .var 3, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8,
    .lit 7, .var 3, .lit 0, .lit 3, .lit 4, .lit 8, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1,
    .lit 0, .lit 0, .lit 0, .lit 3, .lit 6, .lit 3, .lit 0, .lit 5, .lit (-1), .var 1, .lit 0, .lit 3,
    .lit (-3), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 5, .lit 9, .var 2, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 8, .lit 11, .var 2, .lit 0, .lit 3, .lit 9, .lit 12, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 3,
    .lit 13, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 2, .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0, .lit 2, .lit 11, .lit 14, .lit 0, .lit 5, .lit (-1), .lit 1, .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0, .lit 5, .lit 7, .var 2, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 8, .lit 16, .var 2, .lit 0, .lit 3, .lit 7, .lit 17, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 3, .lit 18, .lit (-1), .lit 0,
    .lit 5, .lit (-1), .var 2, .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0,
    .lit 0, .lit 2, .lit 16, .lit 19, .lit 0, .lit 5, .lit (-1), .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0,
    .lit 0, .lit 1, .var 4, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .lit 0, .lit 0,
    .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 7, .lit 10, .lit 13, .lit 21, .lit 7, .lit 10, .lit 18,
    .lit 22, .lit 7, .lit 10, .lit 15, .lit 22, .lit 7, .lit 10, .lit 20, .lit 22]

set_option maxRecDepth 20000 in
theorem crTAtoms_ev (q r : ℕ) :
    crTAtoms.map (Atom.ev [(q : ℤ), ((q + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ), ((r + 2 : ℕ) : ℤ), ((2 ^ r : ℕ) : ℤ)]) = encLEs (crProg q r) := by
  simp [crTAtoms, Atom.ev, encLEs, encLE, encWE, opd, WExp.size, crProg]

set_option maxRecDepth 20000 in
theorem crTAtoms_length : crTAtoms.length = 224 := rfl

set_option maxRecDepth 20000 in
theorem crT_twin (q r : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP crTAtoms) 5 (fun xs _ => xs = [(q : ℤ), ((q + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ), ((r + 2 : ℕ) : ℤ), ((2 ^ r : ℕ) : ℤ)] ∧ True)
      (fun _ _ => encLEs (crProg q r)) (fun _ => 448) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) crTAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact crTAtoms_ev ..) (fun _ => by rw [crTAtoms_length])
    (fun _ => le_refl _)

/-- The atoms of `lmixHead K 0` over `[(K : ℤ)]`. -/
def headTAtoms : List Atom :=
  [.lit 5, .lit 0, .var 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .lit 1, .var 0, .lit 0, .lit 3,
    .lit 0, .lit 2, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 5, .lit 1, .lit 0, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 8, .lit 4, .lit 0, .lit 0, .lit 3, .lit 1, .lit 5, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 5, .lit 4, .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8,
    .lit 7, .lit 1, .lit 0, .lit 3, .lit 4, .lit 8, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1,
    .lit 0, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

set_option maxRecDepth 20000 in
theorem headTAtoms_ev (K : ℕ) :
    headTAtoms.map (Atom.ev [(K : ℤ)]) = encLEs (lmixHead K 0) := by
  simp [headTAtoms, Atom.ev, encLEs, encLE, encWE, opd, lmixHead]

set_option maxRecDepth 20000 in
theorem headTAtoms_length : headTAtoms.length = 68 := rfl

set_option maxRecDepth 20000 in
theorem headT_twin (K : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP headTAtoms) 1 (fun xs _ => xs = [(K : ℤ)] ∧ True)
      (fun _ _ => encLEs (lmixHead K 0)) (fun _ => 136) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) headTAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact headTAtoms_ev ..) (fun _ => by rw [headTAtoms_length])
    (fun _ => le_refl _)

/-- The atoms of `LX.mulStep t xi acc 10 c i` over `[(t : ℤ), ((t + 1 : ℕ) : ℤ), ((t + 2 : ℕ) : ℤ), ((t + 3 : ℕ) : ℤ), ((t + 4 : ℕ) : ℤ), (xi : ℤ), (acc : ℤ), ((c * 2 ^ i : ℕ) : ℤ)]`. -/
def mulTAtoms : List Atom :=
  [.lit 5, .var 5, .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .var 0, .lit 1, .lit 0, .lit 3,
    .var 5, .var 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .var 7, .lit 0, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 7, .var 2, .var 3, .lit 10, .lit 2, .var 6, .var 4, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0]

set_option maxRecDepth 20000 in
theorem mulTAtoms_ev (t xi acc c i : ℕ) :
    mulTAtoms.map (Atom.ev [(t : ℤ), ((t + 1 : ℕ) : ℤ), ((t + 2 : ℕ) : ℤ), ((t + 3 : ℕ) : ℤ), ((t + 4 : ℕ) : ℤ), (xi : ℤ), (acc : ℤ), ((c * 2 ^ i : ℕ) : ℤ)]) = encLEs (LX.mulStep t xi acc 10 c i) := by
  simp [mulTAtoms, Atom.ev, encLEs, encLE, encWE, opd, LX.mulStep]

set_option maxRecDepth 20000 in
theorem mulTAtoms_length : mulTAtoms.length = 40 := rfl

set_option maxRecDepth 20000 in
theorem mulT_twin (t xi acc c i : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP mulTAtoms) 8 (fun xs _ => xs = [(t : ℤ), ((t + 1 : ℕ) : ℤ), ((t + 2 : ℕ) : ℤ), ((t + 3 : ℕ) : ℤ), ((t + 4 : ℕ) : ℤ), (xi : ℤ), (acc : ℤ), ((c * 2 ^ i : ℕ) : ℤ)] ∧ True)
      (fun _ _ => encLEs (LX.mulStep t xi acc 10 c i)) (fun _ => 80) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) mulTAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact mulTAtoms_ev ..) (fun _ => by rw [mulTAtoms_length])
    (fun _ => le_refl _)

/-- The atoms of `lmixMid K D P t` over `[(K : ℤ), (D : ℤ), (P : ℤ), (t : ℤ), ((t + 1 : ℕ) : ℤ), ((t + 2 : ℕ) : ℤ), ((t + 3 : ℕ) : ℤ), ((t + 4 : ℕ) : ℤ), ((t + 6 : ℕ) : ℤ), ((t + 7 : ℕ) : ℤ)]`. -/
def midTAtoms : List Atom :=
  [.lit 2, .lit 6, .var 2, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .var 3, .lit 1, .lit 0, .lit 2,
    .lit 9, .var 4, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0, .lit 1,
    .var 1, .lit 0, .lit 0, .lit 3, .lit 7, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 0, .lit 0, .lit 3,
    .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 7, .var 6, .lit 7, .var 5, .lit 7,
    .var 6, .var 5, .lit 7, .lit 5, .var 7, .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8,
    .var 8, .lit 1, .lit 0, .lit 3, .var 7, .var 9, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

set_option maxRecDepth 20000 in
theorem midTAtoms_ev (K D P t : ℕ) :
    midTAtoms.map (Atom.ev [(K : ℤ), (D : ℤ), (P : ℤ), (t : ℤ), ((t + 1 : ℕ) : ℤ), ((t + 2 : ℕ) : ℤ), ((t + 3 : ℕ) : ℤ), ((t + 4 : ℕ) : ℤ), ((t + 6 : ℕ) : ℤ), ((t + 7 : ℕ) : ℤ)]) = encLEs (lmixMid K D P t) := by
  simp [midTAtoms, Atom.ev, encLEs, encLE, encWE, opd, WExp.size, lmixMid]

set_option maxRecDepth 20000 in
theorem midTAtoms_length : midTAtoms.length = 72 := rfl

set_option maxRecDepth 20000 in
theorem midT_twin (K D P t : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP midTAtoms) 10 (fun xs _ => xs = [(K : ℤ), (D : ℤ), (P : ℤ), (t : ℤ), ((t + 1 : ℕ) : ℤ), ((t + 2 : ℕ) : ℤ), ((t + 3 : ℕ) : ℤ), ((t + 4 : ℕ) : ℤ), ((t + 6 : ℕ) : ℤ), ((t + 7 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => encLEs (lmixMid K D P t)) (fun _ => 144) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) midTAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact midTAtoms_ev ..) (fun _ => by rw [midTAtoms_length])
    (fun _ => le_refl _)

/-- The atoms of `LX.divStep t r qv 10 c S i` over `[((c * 2 ^ i : ℕ) : ℤ), (r : ℤ), (t : ℤ), ((t + 1 : ℕ) : ℤ), (S : ℤ), ((t + 2 : ℕ) : ℤ), ((t + 3 : ℕ) : ℤ), (i : ℤ), (qv : ℤ), ((t + 5 : ℕ) : ℤ)]`. -/
def divTAtoms : List Atom :=
  [.lit 1, .var 0, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 3, .var 1, .var 2, .lit 0, .lit 6,
    .lit (-1), .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 5, .var 3, .var 4, .lit 0, .lit 2,
    .lit (-2), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 7, .var 5, .var 2, .lit 10, .lit 3,
    .var 1, .var 6, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0, .lit 8, .var 5, .var 7, .lit 0, .lit 2,
    .var 8, .var 9, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

set_option maxRecDepth 20000 in
theorem divTAtoms_ev (t r qv c S i : ℕ) :
    divTAtoms.map (Atom.ev [((c * 2 ^ i : ℕ) : ℤ), (r : ℤ), (t : ℤ), ((t + 1 : ℕ) : ℤ), (S : ℤ), ((t + 2 : ℕ) : ℤ), ((t + 3 : ℕ) : ℤ), (i : ℤ), (qv : ℤ), ((t + 5 : ℕ) : ℤ)]) = encLEs (LX.divStep t r qv 10 c S i) := by
  simp [divTAtoms, Atom.ev, encLEs, encLE, encWE, opd, WExp.size, LX.divStep]

set_option maxRecDepth 20000 in
theorem divTAtoms_length : divTAtoms.length = 56 := rfl

set_option maxRecDepth 20000 in
theorem divT_twin (t r qv c S i : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP divTAtoms) 10 (fun xs _ => xs = [((c * 2 ^ i : ℕ) : ℤ), (r : ℤ), (t : ℤ), ((t + 1 : ℕ) : ℤ), (S : ℤ), ((t + 2 : ℕ) : ℤ), ((t + 3 : ℕ) : ℤ), (i : ℤ), (qv : ℤ), ((t + 5 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => encLEs (LX.divStep t r qv 10 c S i)) (fun _ => 112) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) divTAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact divTAtoms_ev ..) (fun _ => by rw [divTAtoms_length])
    (fun _ => le_refl _)

/-- The atoms of `[LE.e (LX.orE (.var k) (.var x))]` over `[(k : ℤ), (x : ℤ)]`. -/
def orTAtoms : List Atom :=
  [.lit 2, .var 0, .var 1, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 2, .lit (-2), .lit (-1), .lit 0,
    .lit 5, .lit (-1), .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

set_option maxRecDepth 20000 in
theorem orTAtoms_ev (k x : ℕ) :
    orTAtoms.map (Atom.ev [(k : ℤ), (x : ℤ)]) = encLEs ([LE.e (LX.orE (.var k) (.var x))]) := by
  simp [orTAtoms, Atom.ev, encLEs, encLE, encWE, opd, WExp.size, LX.orE]

set_option maxRecDepth 20000 in
theorem orTAtoms_length : orTAtoms.length = 20 := rfl

set_option maxRecDepth 20000 in
theorem orT_twin (k x : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP orTAtoms) 2 (fun xs _ => xs = [(k : ℤ), (x : ℤ)] ∧ True)
      (fun _ _ => encLEs ([LE.e (LX.orE (.var k) (.var x))])) (fun _ => 40) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) orTAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact orTAtoms_ev ..) (fun _ => by rw [orTAtoms_length])
    (fun _ => le_refl _)

/-- The atoms of `[LE.e (LX.andE (.var k) (.var x))]` over `[(k : ℤ), (x : ℤ)]`. -/
def andTAtoms : List Atom :=
  [.lit 2, .var 0, .var 1, .lit 0, .lit 5, .lit (-1), .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

set_option maxRecDepth 20000 in
theorem andTAtoms_ev (k x : ℕ) :
    andTAtoms.map (Atom.ev [(k : ℤ), (x : ℤ)]) = encLEs ([LE.e (LX.andE (.var k) (.var x))]) := by
  simp [andTAtoms, Atom.ev, encLEs, encLE, encWE, opd, LX.andE]

set_option maxRecDepth 20000 in
theorem andTAtoms_length : andTAtoms.length = 12 := rfl

set_option maxRecDepth 20000 in
theorem andT_twin (k x : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP andTAtoms) 2 (fun xs _ => xs = [(k : ℤ), (x : ℤ)] ∧ True)
      (fun _ _ => encLEs ([LE.e (LX.andE (.var k) (.var x))])) (fun _ => 24) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) andTAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact andTAtoms_ev ..) (fun _ => by rw [andTAtoms_length])
    (fun _ => le_refl _)

/-- The atoms of `[LE.e (LX.xorE (.var a) (.var b))]` over `[(a : ℤ), (b : ℤ)]`. -/
def xorTAtoms : List Atom :=
  [.lit 2, .var 0, .var 1, .lit 0, .lit 2, .var 0, .var 1, .lit 0, .lit 5, .lit (-1), .lit 1, .lit 0, .lit 2,
    .var 0, .var 1, .lit 0, .lit 5, .lit (-1), .lit 1, .lit 0, .lit 2, .lit (-3), .lit (-1), .lit 0, .lit 3,
    .lit (-6), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

set_option maxRecDepth 20000 in
theorem xorTAtoms_ev (a b : ℕ) :
    xorTAtoms.map (Atom.ev [(a : ℤ), (b : ℤ)]) = encLEs ([LE.e (LX.xorE (.var a) (.var b))]) := by
  simp [xorTAtoms, Atom.ev, encLEs, encLE, encWE, opd, WExp.size, LX.xorE]

set_option maxRecDepth 20000 in
theorem xorTAtoms_length : xorTAtoms.length = 32 := rfl

set_option maxRecDepth 20000 in
theorem xorT_twin (a b : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP xorTAtoms) 2 (fun xs _ => xs = [(a : ℤ), (b : ℤ)] ∧ True)
      (fun _ _ => encLEs ([LE.e (LX.xorE (.var a) (.var b))])) (fun _ => 64) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) xorTAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact xorTAtoms_ev ..) (fun _ => by rw [xorTAtoms_length])
    (fun _ => le_refl _)


end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
