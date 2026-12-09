import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseLength

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC WiredPhase
abbrev bias (A : Layout) := nz A + A.s + A.s*A.K + 2*A.K
abbrev stride (A : Layout) := 2*(A.K+1)
abbrev refArgs (A : Layout) (aE aS : ℕ) : List ℤ :=
  [(A.W : ℤ),((nz A : ℕ) : ℤ),((pinCount A+2 : ℕ) : ℤ),((pinCount A : ℕ) : ℤ),
   ((pinCount A+1 : ℕ) : ℤ),(aE : ℤ),((encFor A).length : ℤ),(aS : ℤ),(A.base : ℤ),((refTop A : ℕ) : ℤ),
   ((bias A : ℕ) : ℤ),((stride A : ℕ) : ℤ),(A.s : ℤ),(A.z₀ : ℤ)]
abbrev rawTime (A : Layout) (C : ℕ) := C*(nz A+(encFor A).length+2)*(A.W+1)^3
abbrev pairTime (A : Layout) (C : ℕ) := 2*(rawTime A C+21*A.W+40)+3
abbrev pairOut (A : Layout) (ws : List ℕ) (i : Fin A.s) :=
  encL ((A.numbered ws).refs i i 0) ++ encL ((A.numbered ws).refs i i 1)

def wordCall (T : LProg) (i : ℕ) : LProg :=
  T.call 11 18 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.var i]

def diagonalPairP (T : LProg) : LProg :=
  .bind .mul (.var 14) (.var 11) (.bind .add (.var 10) (.var 15) (.bind .add (.var 16) (.lit 1)
    (.seq (wordCall T 16) (wordCall T 17))))

structure RefFits (A : Layout) (C B : ℕ) : Prop where
  raw : (pinCount A+2+rawTime A C).size+C ≤ B
  port : (A.base+refTop A).size ≤ B
  reg : (bias A + A.s*stride A+2).size ≤ B

theorem pair_twin : ∃ (T : LProg) (C : ℕ), ∀ (A : Layout) (ws : List ℕ) (i : Fin A.s) (aE aS B : ℕ), RefFits A C B →
    IsTwin T 15 (fun ys m => ys = refArgs A aE aS ++ [(i.val : ℤ)] ∧ wordHeap A aE aS m)
      (fun _ _ => pairOut A ws i) (fun _ => pairTime A C) (fun _ => B) := by
  obtain ⟨Tr,C,hr⟩ := one_word_twin
  refine ⟨diagonalPairP (oneWordP Tr),C,fun A ws i aE aS B hfit => ?_⟩
  have hi := Nat.mul_le_mul_right (stride A) i.isLt.le
  have h (a : Fin 2) := hr A ws i a aE aS B hfit.raw hfit.port
  simp only [raw_length] at h
  have hu (a : ℕ) : xI (nz A) A.s A.K i A.K a = bias A+i.val*stride A+a := by unfold xI bias stride; ring
  unfold diagonalPairP wordCall pairOut pairTime
  apply wmono (hB := le_rfl)
  apply bindE (x := ((i.val*stride A : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp [Atom.ev,Op.app,refArgs]) (natB (by omega) hfit.reg)
  apply bindE (x := ((bias A+i.val*stride A : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp [Atom.ev,Op.app,refArgs]) (natB (by omega) hfit.reg)
  apply bindE (x := ((bias A+i.val*stride A+1 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp [Atom.ev,Op.app,refArgs]) (natB (by omega) hfit.reg)
  apply seqE ((hp_heapAt _ _).and (hp_heapAt _ _))
  · apply callW (args := [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.var 16])
      (h 0) rfl (by simp [Atom.WS]) (by simp [Atom.lmax]) le_rfl _ (fun _ h => h) le_rfl
    simp [argVals,Atom.ev,refArgs,wordL,hu]
  · apply callW (args := [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.var 17])
      (h 1) rfl (by simp [Atom.WS]) (by simp [Atom.lmax]) le_rfl _ (fun _ h => h) le_rfl
    simp [argVals,Atom.ev,refArgs,wordL,hu]
  · unfold rawTime; omega

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
