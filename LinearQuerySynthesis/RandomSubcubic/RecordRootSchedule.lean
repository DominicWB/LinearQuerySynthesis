import LinearQuerySynthesis.RandomSubcubic.RecordRootLink
import LinearQuerySynthesis.RandomSubcubic.ScheduledAddress
/-! The public width, root grid and child grids used by the numerical compiler
in the same canonical encoding. In particular tag and register signs do not
wrap, and the arithmetic engines need no advice about the input pins. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRoot
noncomputable section
open SLC WiredProduct OracleRecords ComplexWireChain ComplexFeedbackInput RecursiveSchedule
open WiredPhaseAddressIndex
open scoped Matrix

theorem card_mono (C : Config) [NeZero C.Q] {i j : ℕ} (h : i≤j) : card C i≤card C j := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    have hp := AssembledBit.card_pos C (j+1)
    change 0<count C j*card C j at hp
    have ht : 0<count C j := by
      by_contra! e
      simp only [Nat.le_zero.mp e,zero_mul,lt_irrefl] at hp
    exact ih.trans (Nat.le_mul_of_pos_left _ ht)

private theorem unsigned (C : Config) (a : ℕ) (h : a<2^AssembledBit.D C) : InRange (AssembledBit.W C) (a:ℤ) := by
  have l : AssembledBit.D C≤AssembledBit.W C-1 := by unfold AssembledBit.W SignedDivision.width;omega
  have b := h.trans_le (Nat.pow_le_pow_right (by decide : 0<2) l)
  refine ⟨(neg_nonpos.mpr (pow_nonneg (by decide : (0:ℤ)≤2) _)).trans (Int.natCast_nonneg a),?_⟩
  exact_mod_cast b

theorem request (C : Config) [NeZero C.Q] (es : ℕ→ℕ) (i : ℕ) (hi : i≤C.J)
    (s : WiredChainOracle.State C i) (ok : admissible C es i s) :
    let W := AssembledBit.W C
    let e := es i
    let d := dim C i
    let x := state C es i s
    let base := cap d W e
    x (num (z d W e))=0 ∧ x (num (o d W e))=1 ∧
    Holds x (word (@tag d W e)) W (tagNat s.2.1:ℤ) ∧ Below base (word (@tag d W e)) ∧
    InRange W (tagNat s.2.1:ℤ) ∧
    Holds x (word (@reg d W e)) W (s.2.2:ℤ) ∧ Below base (word (@reg d W e)) ∧
    InRange W (s.2.2:ℤ) ∧ ArrayAtPins (e+4) base e 2 s.1 (matrix d W e) x := by
  obtain ⟨_,_,_,hr,ht⟩ := AssembledBit.caps C
  obtain ⟨zz,oo,⟨tt,bl⟩,⟨rr,br⟩⟩ := fields (W:=AssembledBit.W C) (e:=es i) s.1 (tagNat s.2.1) s.2.2
  have hq : tagNat s.2.1<(AssembledBit.Jt C+1)*8 := (Enum.equiv s.2.1).isLt
  exact ⟨zz,oo,tt,bl,unsigned C _ (hq.trans_le ht),rr,br,unsigned C _ (ok.2.trans_le ((card_mono C hi).trans hr)),
    matrix_read _ _ _ ok.1⟩

/-- A root grid is distinct from the grid on which the parent rounded its
feedback child. This definition also covers a terminal-only (J=0) root. -/
def exponent (C₀ n p i : ℕ) :=
  if i=(final C₀ n p).J then inputBits C₀ n p else ComplexStageSchedule.nextBits C₀ n p i

theorem root_grid (C₀ n p : ℕ) : exponent C₀ n p (final C₀ n p).J=inputBits C₀ n p := by simp [exponent]
theorem child_grid {C₀ n p i : ℕ} (hi : i<(final C₀ n p).J) :
    exponent C₀ n p i=ComplexStageSchedule.nextBits C₀ n p i := by simp [exponent,hi.ne]
theorem grid_le {C₀ n p i : ℕ} (hi : i≤(final C₀ n p).J) :
    exponent C₀ n p i≤ComplexStageSchedule.U n p := by
  by_cases eq : i=(final C₀ n p).J
  · rw [exponent,ite_eq_left eq]
    exact (RecursiveSchedule.inputBits_bound C₀ n p).trans (by unfold ComplexStageSchedule.U;omega)
  · have lt : i<(final C₀ n p).J := by omega
    exact (child_grid lt).trans_le (ComplexStageSchedule.scheduled C₀ n p i lt).2.1

theorem scheduled_root (C₀ n p : ℕ) (X : RecordHistory.Mat (scheduled C₀ n p) (scheduled C₀ n p).J)
    (unit : X∈Matrix.unitaryGroup _ ℂ) :
    let C := final C₀ n p
    let es := exponent C₀ n p
    let Y := rounded C₀ n p X
    ∀ q (hq : q<(AssembledBit.Jt C+1)*8) v, v<AssembledBit.R C →
      let s : WiredChainOracle.State C C.J := (Y,Enum.equiv.symm ⟨q,hq⟩,v)
      admissible C es C.J s ∧ RootPins.code (rootPorts (AssembledBit.W C) (es C.J) Y) q v=state C es C.J s := by
  have Y : StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 (rounded C₀ n p X).get := by
    rw [root_grid];exact ComplexRootWords.roundFit _ X unit
  exact root _ _ Y

end
end LinearQuerySynthesis.RandomSubcubic.RecordRoot
