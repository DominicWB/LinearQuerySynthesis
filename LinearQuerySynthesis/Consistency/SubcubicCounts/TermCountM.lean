import LinearQuerySynthesis.Consistency.EmissionBound
import LinearQuerySynthesis.Consistency.SubcubicCounts.Terminal
import LinearQuerySynthesis.Consistency.SubcubicSchedule

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.TermCountM` (`size_le_of_le_pow`, `pow_clog_le`, `CB`, `cost_le`, `PCB`, `qe`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

namespace TermCount

/-! ### Bit sizes -/

theorem size_le_of_le_pow {x E : ℕ} (h : x ≤ 2^E) : x.size ≤ E+1  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.EmissionBound.size_le2, *]

theorem pow_clog_le (x : ℕ) : 2^Nat.clog 2 x ≤ 2*x+1 := by
  rcases Nat.lt_or_ge 1 x with h | h
  · have g := Nat.pow_pred_clog_lt_self (by decide : 1<2) h
    obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 x = k+1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) h)).symm⟩
    rw [hk] at g ⊢
    simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at g
    rw [pow_succ]
    omega
  · rw [Nat.clog_of_right_le_one h]
    omega

/-- Majorant of `FieldRead.cost` in a bound on its working exponent. -/
def CB (s : ℕ) : ℕ := 2*(11*s+1)+6+174*(11*s+1)^2

theorem cost_le {U D M s t : ℕ} (hD : D.size ≤ s) (hM : M.size ≤ t) :
    FieldRead.cost U D M ≤ CB (U+s+t) := by
  have h : FieldRead.bits U D M ≤ U+s+t := by unfold FieldRead.bits; omega
  unfold FieldRead.cost SignedDivision.width CB
  gcongr

theorem PCB {s : ℕ → ℕ → ℕ → ℕ} (hs : PolyN s) : PolyN (fun n p r => CB (s n p r)) :=
  ((((PolyN.const 2).mul (((PolyN.const 11).mul hs).add (PolyN.const 1))).add (PolyN.const 6)).add
    ((PolyN.const 174).mul ((((PolyN.const 11).mul hs).add (PolyN.const 1)).pow 2)))

/-! ### The fields of the scheduled configuration -/

section
variable (C₀ : ℕ)

/-- The exponent of `Q`: `(final C₀ n p).Q = 2^(qe n p)`. -/
def qe (n p : ℕ) : ℕ := 2*(4*precision n p+16)

theorem Q_eq (n p : ℕ) : (final C₀ n p).Q = 2^(qe n p) := rfl

theorem d0_le (n p : ℕ) : (final C₀ n p).d₀ ≤ 2^30 := by
  have h := PublicDepth.terminal n
  show PublicDepth.atDepth n (PublicDepth.levels n-0) ≤ 2^30
  rw [Nat.sub_zero]
  exact h

theorem e0_le (n p : ℕ) : RecordRoot.exponent C₀ n p 0 ≤ ComplexStageSchedule.U n p :=
  grid_le (Nat.zero_le _)

theorem Pd : PolyN (fun n p _ => (final C₀ n p).d₀) :=
  PolyN.mono (fun n p _ => d0_le C₀ n p) (PolyN.const (2^30))

theorem Pe : PolyN (fun n p _ => RecordRoot.exponent C₀ n p 0) :=
  PolyN.mono (fun n p _ => e0_le C₀ n p) U_polyN

theorem Pqe : PolyN (fun n p _ => qe n p) :=
  (PolyN.const 2).mul (((PolyN.const 4).mul precision_polyN).add (PolyN.const 16))

theorem PW : PolyN (fun n p _ => AssembledBit.W (final C₀ n p)) := (words_polyN C₀).2.2.2.2.1
theorem PK₁ : PolyN (fun n p _ => (final C₀ n p).K₁) := (fields_polyN C₀).2.2.1
theorem PK₂ : PolyN (fun n p _ => (final C₀ n p).K₂) := (words_polyN C₀).2.1
theorem PB : PolyN (fun n p _ => (final C₀ n p).Bbits) := (fields_polyN C₀).2.2.2.1
theorem Pprec : PolyN (fun n p _ => (final C₀ n p).prec) := (fields_polyN C₀).2.2.2.2.1
theorem PL : PolyN (fun n p _ => (final C₀ n p).L) := (fields_polyN C₀).1

/-! ### Sizes of the three field-read radices and moduli -/

attribute [local instance 2000] Enum.instPi in
theorem colD_le (n p : ℕ) : RecordTerminalLeaf.colD (final C₀ n p) ≤
    2^(32+(final C₀ n p).K₁+(final C₀ n p).K₂+(final C₀ n p).K₁+qe n p) := by
  have hd : (final C₀ n p).d₀*2*2 ≤ 2^32 := by
    have := d0_le C₀ n p
    norm_num at this ⊢
    omega
  calc RecordTerminalLeaf.colD (final C₀ n p)
      = ((final C₀ n p).d₀*2*2)*((2^(final C₀ n p).K₁*(2^(final C₀ n p).K₂*2^(final C₀ n p).K₁))*
          2^(qe n p)) := rfl
    _ ≤ 2^32*((2^(final C₀ n p).K₁*(2^(final C₀ n p).K₂*2^(final C₀ n p).K₁))*2^(qe n p)) :=
        Nat.mul_le_mul_right _ hd
    _ = _ := by ring

theorem labD_eq (n p : ℕ) : RecordTerminalLeaf.labD (final C₀ n p) =
    2^(qe n p+(final C₀ n p).K₂+(final C₀ n p).K₁) := by
  show 2^(qe n p)*(2^(final C₀ n p).K₂*2^(final C₀ n p).K₁) = _
  ring

theorem Pcost₁ : PolyN (fun n p _ => FieldRead.cost (AssembledBit.W (final C₀ n p))
    (RecordTerminalLeaf.colD (final C₀ n p)) ((final C₀ n p).d₀+(final C₀ n p).L)) :=
  PolyN.mono (fun n p _ => cost_le (size_le_of_le_pow (colD_le C₀ n p))
      (size_le_of_le_pow Nat.lt_two_pow_self.le))
    (PCB (((PW C₀).add (((((((PolyN.const 32).add (PK₁ C₀)).add (PK₂ C₀)).add (PK₁ C₀)).add Pqe).add
      (PolyN.const 1)))).add (((Pd C₀).add (PL C₀)).add (PolyN.const 1))))

theorem Pcost₂ : PolyN (fun n p _ => FieldRead.cost (AssembledBit.W (final C₀ n p)) 1 (final C₀ n p).Q) :=
  PolyN.mono (fun n p _ => cost_le (size_le_of_le_pow (show 1 ≤ 2^0 from le_rfl))
      (size_le_of_le_pow (le_of_eq (Q_eq C₀ n p))))
    (PCB (((PW C₀).add ((PolyN.const 0).add (PolyN.const 1))).add (Pqe.add (PolyN.const 1))))

theorem Pcost₃ : PolyN (fun n p _ => FieldRead.cost (AssembledBit.W (final C₀ n p))
    (RecordTerminalLeaf.labD (final C₀ n p)) (2^(final C₀ n p).K₁)) :=
  PolyN.mono (fun n p _ => cost_le (size_le_of_le_pow (le_of_eq (labD_eq C₀ n p)))
      (size_le_of_le_pow le_rfl))
    (PCB (((PW C₀).add (((Pqe.add (PK₂ C₀)).add (PK₁ C₀)).add (PolyN.const 1))).add
      ((PK₁ C₀).add (PolyN.const 1))))

/-! ### The remaining terms of the budget -/

theorem clog_le (n p : ℕ) :
    Nat.clog 2 (2*((final C₀ n p).d₀+1)*((final C₀ n p).Q+1)) ≤ qe n p+33 := by
  apply Nat.clog_le_of_le_pow
  have hd : (final C₀ n p).d₀+1 ≤ 2^31 := by
    have := d0_le C₀ n p
    norm_num at this ⊢
    omega
  have hq : (final C₀ n p).Q+1 ≤ 2*2^(qe n p) := by
    rw [Q_eq]
    have := Nat.one_le_two_pow (n:=qe n p)
    omega
  calc 2*((final C₀ n p).d₀+1)*((final C₀ n p).Q+1) ≤ 2*2^31*(2*2^(qe n p)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) hq
    _ = 2^(qe n p+33) := by ring

theorem Pfexp : PolyN (fun n p _ => RecordTerminalLeaf.fexp (final C₀ n p)) :=
  PolyN.mono (fun n p _ => by
      have := clog_le C₀ n p
      show (final C₀ n p).K₁+(final C₀ n p).K₂+(final C₀ n p).Bbits+
        Nat.clog 2 (2*((final C₀ n p).d₀+1)*((final C₀ n p).Q+1))+1 ≤ _
      exact Nat.add_le_add_right (Nat.add_le_add_left this _) 1)
    (((((PK₁ C₀).add (PK₂ C₀)).add (PB C₀)).add (Pqe.add (PolyN.const 33))).add (PolyN.const 1))

theorem PfloorW : PolyN (fun n p _ => RecordTerminalLeaf.floorW (final C₀ n p) (RecordRoot.exponent C₀ n p)) :=
  (((Pfexp C₀).add ((PolyN.const 2).mul ((Pe C₀).add (PolyN.const 3)))).add (PolyN.const 4))

theorem PnA : PolyN (fun n p _ => AngC.nA (final C₀ n p).Bbits) :=
  PolyN.mono (fun n p _ => show 8+3*((final C₀ n p).Bbits-1) ≤ 8+3*(final C₀ n p).Bbits by omega)
    ((PolyN.const 8).add ((PolyN.const 3).mul (PB C₀)))

theorem PphaseW : PolyN (fun n p _ => WiredTerminalPhase.width (RecordRoot.exponent C₀ n p 0+3)
    (final C₀ n p).prec (final C₀ n p).Bbits) :=
  ((((PolyN.const 2).mul ((Pe C₀).add (PolyN.const 3))).add
    (((Pprec C₀).add (PolyN.const 3)).mul ((PB C₀).add (PolyN.const 1)))).add (PolyN.const 10))

theorem Pcap : PolyN (fun n p _ =>
    (RecordTerminalLeaf.prm (final C₀ n p) (RecordRoot.exponent C₀ n p)).cap) :=
  let d := Pd C₀
  let wf := PfloorW C₀
  let w := PphaseW C₀
  let b := PB C₀
  let floors := ((PolyN.const 2).mul d).mul wf |>.add ((PolyN.const 2).add
    (((PolyN.const 6).mul (wf.pow 2)).mul ((d.add (PolyN.const 1)).mul
      (((PolyN.const 4).mul d).add (PolyN.const 4)))))
  let phase := ((PolyN.const 2).mul w).add ((PolyN.const 2).add
    (((PolyN.const 6).mul (w.pow 2)).mul ((PnA C₀).mul (((PolyN.const 3).mul b).add (PolyN.const 20)))))
  (floors.add (PolyN.const 1)).add (d.mul (phase.add (PolyN.const 1)))

theorem Pport : PolyN (fun n p _ => RecordTerminalPort.bound (final C₀ n p).d₀
    (RecordTerminalLeaf.fexp (final C₀ n p)) (final C₀ n p).K₁ (final C₀ n p).K₂) :=
  let d := Pd C₀
  let a := Pfexp C₀
  let W : PolyN (fun n p _ => RecordTerminalPayload.width (RecordTerminalLeaf.fexp (final C₀ n p))) :=
    (((PolyN.const 5).mul a).add (PolyN.const 3)).mul (PolyN.const 200) |>.add (PolyN.const 4)
  let w : PolyN (fun n p _ => RecordTerminalRead.Idx.W (final C₀ n p).d₀
      (RecordTerminalLeaf.fexp (final C₀ n p))) :=
    ((a.add (PolyN.const 2)).mul (PolyN.const 40)).add (PolyN.const 2)
  ((((W.add ((((d.add (PolyN.const 3)).mul w).add ((PolyN.const 2).add (((PolyN.const 6).mul
    (w.pow 2)).mul (((PolyN.const 7).mul d).add (PolyN.const 56))))).add (PolyN.const 1))).add
    (PolyN.const 1)).add ((d.add (PolyN.const 1)).mul ((((PolyN.const 3).mul W).add
      ((PolyN.const 2).add (((PolyN.const 6).mul (W.pow 2)).mul (PolyN.const 120)))).add
      (PolyN.const 1)))).add (((PolyN.const 12).mul ((PK₁ C₀).add (PK₂ C₀))).mul (d.add (PolyN.const 1))))

theorem Pcol : PolyN (fun n p _ => 3*(2*(final C₀ n p).d₀*(RecordRoot.exponent C₀ n p 0+4))*
    (2^RecordTerminalLeaf.colBits (final C₀ n p)-1)) :=
  PolyN.mono (fun n p _ => Nat.mul_le_mul_left _
      ((Nat.sub_le _ 1).trans (pow_clog_le ((final C₀ n p).d₀+(final C₀ n p).L))))
    (((PolyN.const 3).mul (((PolyN.const 2).mul (Pd C₀)).mul ((Pe C₀).add (PolyN.const 4)))).mul
      (((PolyN.const 2).mul ((Pd C₀).add (PL C₀))).add (PolyN.const 1)))

theorem Parr : PolyN (fun n p _ =>
    WiredArrayCap.N (final C₀ n p).d₀*WiredArrayCap.dimW (RecordRoot.exponent C₀ n p 0+4)
      (RecordRoot.exponent C₀ n p 0)+3+
    6*(WiredArrayCap.dimW (RecordRoot.exponent C₀ n p 0+4) (RecordRoot.exponent C₀ n p 0))^2*
      (12*WiredArrayCap.N (final C₀ n p).d₀+1)) :=
  let d := Pd C₀
  let e := Pe C₀
  let N : PolyN (fun n p _ => WiredArrayCap.N (final C₀ n p).d₀) := d.mul (d.mul (PolyN.const 2))
  let V : PolyN (fun n p _ => WiredArrayCap.dimW (RecordRoot.exponent C₀ n p 0+4)
      (RecordRoot.exponent C₀ n p 0)) :=
    ((e.add (PolyN.const 4)).add e).add (PolyN.const 5)
  (((N.mul V).add (PolyN.const 3)).add (((PolyN.const 6).mul (V.pow 2)).mul
    (((PolyN.const 12).mul N).add (PolyN.const 1))))

/-- **The terminal budget is polynomial.** -/
theorem bound_polyN :
    PolyN (fun n p _ => RecordTerminalLeaf.bound (final C₀ n p) (RecordRoot.exponent C₀ n p)) :=
  let A : PolyN (fun n p _ => 2*AssembledBit.W (final C₀ n p)+1) :=
    ((PolyN.const 2).mul (PW C₀)).add (PolyN.const 1)
  ((((((((Parr C₀).add A).add A).add (Pcost₁ C₀)).add (Pcost₂ C₀)).add (Pcost₃ C₀)).add
    (Pcol C₀)).add ((Pcap C₀).add (Pport C₀))).add ((PK₁ C₀).add (PK₂ C₀))

end

end TermCount

/-- Auxiliary specification `terminal_count_of`. -/
theorem terminal_count_of (T : ∀ {C₀ n p : ℕ}, Recipe (final C₀ n p) → Circuit)
    (hT : ∀ (C₀ n p : ℕ) (R : Recipe (final C₀ n p)),
      (T R).code.length ≤ RecordTerminalLeaf.bound (final C₀ n p) (RecordRoot.exponent C₀ n p))
    {x : ℝ} (f : Fixed x) (cf S C₀ : ℕ) : ∃ (K : ℝ) (c : ℕ),
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      (((T (recipe f cf S C₀ n p X tape)).code.length : ℕ):ℝ)≤K*(((1+n+p+r : ℕ):ℝ))^c := by
  obtain ⟨K, c, h⟩ := (TermCount.bound_polyN C₀).real
  refine ⟨K, c, fun n p r X tape => ?_⟩
  have h1 : (((T (recipe f cf S C₀ n p X tape)).code.length : ℕ) : ℝ) ≤
      ((RecordTerminalLeaf.bound (final C₀ n p) (RecordRoot.exponent C₀ n p) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hT C₀ n p _)
  exact h1.trans (h n p r)

/--
 **COUNT-TERM.** The terminal circuit has polynomially many gates.
Appendix J.3, “Full cost and coherent execution”: "Terminal dimension is bounded by an absolute constant."
-/
theorem terminal_count {x : ℝ} (f : Fixed x) (cf S C₀ : ℕ) : ∃ (K : ℝ) (c : ℕ),
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      (((terminal (recipe f cf S C₀ n p X tape)).code.length : ℕ):ℝ)≤K*(((1+n+p+r : ℕ):ℝ))^c := by
  exact terminal_count_of terminal (fun _ _ _ R => terminal_length R) f cf S C₀

end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
