import LinearQuerySynthesis.Consistency.SubcubicEnvelope
import LinearQuerySynthesis.RandomSubcubic.QuantumRegisterGrowth
import LinearQuerySynthesis.RandomSubcubic.ComplexStageExponent
import LinearQuerySynthesis.RandomSubcubic.RecursiveTape
import LinearQuerySynthesis.RandomSubcubic.RecordDispatchStage

/-! # Theorem J.1: every public schedule quantity is polynomial, the state width N^2 poly -/

/-!
Quantities: `U`, `G`, `ysize` (`ComplexStageSchedule`, `ComplexStageExponent`), the level count
`J`, the candidate count, draws and fair bits (`RecursiveTape`), the grid exponents
(`RecordRoot.exponent i ≤ U` for `i ≤ J`, the package's `grid_le`), the precision and the record
fields `K, Bbits, prec, rowBits, zBits, L`, the word widths `AssembledBit.K` (= payload word
length, `Body.Layout.np`), `K₁, K₂, A, D, W, Jt`, the dimensions `dim C j ≤ 2^n` and the state
width `RecordDispatchStage.width C es j` (`Quad`). Each family indexed by a level has an explicit
majorant independent of the level, of the tape and of the target.
-/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open OracleRecords RecursiveSchedule ComplexStageSchedule

/-! ### Schedule constants -/

theorem U_polyN : PolyN (fun n p _ => U n p) :=
  (((((((PolyN.const 655369).mul PolyN.var_n).add ((PolyN.const 4).mul PolyN.var_p)).add
    (PolyN.const (4*(Nat.clog 2 (RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff)+33))))).add (PolyN.const 108)).add
    ((PolyN.const 4).mul PolyN.var_n)).add (PolyN.const 128))

theorem G_polyN (C₀ : ℕ) : PolyN (fun n _ _ => G C₀ n) :=
  (PolyN.const (C₀*(4^12*27))).mul ((PolyN.var_n.add (PolyN.const 1)).pow 15)

theorem ysize_polyN (C₀ : ℕ) : PolyN (fun n p _ => ComplexStageExponent.ysize C₀ n p) :=
  ((((PolyN.const 64).mul U_polyN).mul (U_polyN.add (G_polyN C₀))).add PolyN.var_n).add (PolyN.const 3)

/-- The level count: `J = PublicDepth.levels n ≤ 131072 n` (`PublicDepth.linear`). -/
theorem levels_polyN (C₀ : ℕ) : PolyN (fun n p _ => (final C₀ n p).J) :=
  PolyN.mono (fun n _ _ => PublicDepth.linear n) ((PolyN.const 131072).mul PolyN.var_n)

/-- `candidates C₀ n p r ≤ 4 W^2 Jmax+n+r+20`: the middle step of `RecursiveTape.count`,
re-proved here from the same schedule bound (the step is not exported). -/
theorem candidates_le (C₀ n p r : ℕ) :
    RecursiveTape.candidates C₀ n p r ≤
      4*(RecursiveTape.W n p)^2*RecursiveTape.Jmax n+n+r+20 := by
  have hj : PublicDepth.levels n ≤ RecursiveTape.Jmax n := PublicDepth.linear n
  have hl := input_width n p
  have he : Nat.clog 2 (PublicDepth.levels n+1)≤n+18 := by
    have hj := PublicDepth.linear n
    change PublicDepth.levels n≤131072*n at hj
    have hx : n≤2^n := Nat.lt_two_pow_self.le
    have hp := Nat.two_pow_pos n
    apply Nat.clog_le_of_le_pow
    rw [pow_add]; norm_num
    omega
  have hw : trunc n p+1≤RecursiveTape.W n p := by unfold RecursiveTape.W; omega
  have hcap : (RecursiveSchedule.scheduled C₀ n p).K≤4*RecursiveTape.W n p := by
    change 2*(n+trunc n p)+3≤4*RecursiveTape.W n p
    have hn : n+1≤RecursiveTape.W n p := by unfold RecursiveTape.W; omega
    omega
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul hcap hw) hj
  calc
    _ ≤ ((4*RecursiveTape.W n p)*RecursiveTape.W n p)*RecursiveTape.Jmax n + (n+18) + r+2 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hprod he) _) _
    _ = _ := by ring

theorem tapeW_polyN : PolyN (fun n p _ => RecursiveTape.W n p) :=
  (((PolyN.const (Nat.clog 2 (RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff)+33))).add
    PolyN.var_n).add PolyN.var_p).add (PolyN.const 24)

theorem Jmax_polyN : PolyN (fun n _ _ => RecursiveTape.Jmax n) := (PolyN.const 131072).mul PolyN.var_n

private theorem cand_polyN :
    PolyN (fun n p r => 4*(RecursiveTape.W n p)^2*RecursiveTape.Jmax n+n+r+20) :=
  (((((PolyN.const 4).mul (tapeW_polyN.pow 2)).mul Jmax_polyN).add PolyN.var_n).add PolyN.var_r).add
    (PolyN.const 20)

theorem candidates_polyN (C₀ : ℕ) : PolyN (fun n p r => RecursiveTape.candidates C₀ n p r) :=
  PolyN.mono (candidates_le C₀) cand_polyN

theorem draws_polyN (C₀ : ℕ) : PolyN (fun n p r => RecursiveTape.draws C₀ n p r) :=
  PolyN.mono (fun n p r => (RecursiveTape.count C₀ n p r).1) (Jmax_polyN.mul cand_polyN)

theorem fairBits_polyN (C₀ : ℕ) : PolyN (fun n p r => RecursiveTape.fairBits C₀ n p r) :=
  PolyN.mono (fun n p r => (RecursiveTape.count C₀ n p r).2)
    ((Jmax_polyN.mul cand_polyN).mul (((PolyN.const (11*C₀*(4^12*27))).mul
      ((PolyN.var_n.add (PolyN.const 1)).pow 16)).add (PolyN.const 2)))

/-- Grid exponents: `RecordRoot.exponent C₀ n p i ≤ U n p` for `i ≤ J` (`RecordRoot.grid_le`). -/
theorem exponent_polyN (C₀ : ℕ) : ∃ (K c : ℕ), ∀ n p r i, i ≤ (final C₀ n p).J →
    RecordRoot.exponent C₀ n p i ≤ K*(1+n+p+r)^c :=
  PolyN.uniform (P:=fun n p _ i => i ≤ (final C₀ n p).J) U_polyN fun _ _ _ _ hi => RecordRoot.grid_le hi

/-! ### Precision and record fields -/

theorem precision_le (n p : ℕ) : precision n p ≤ RecordRoot.V n p := by
  have H := input_width n p
  have hJ := PublicDepth.linear n
  change PublicDepth.levels n≤131072*n at hJ
  have lg : Nat.clog 2 (PublicDepth.levels n+1)≤PublicDepth.levels n+1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold precision RecordRoot.V
  omega

theorem V_polyN : PolyN (fun n p _ => RecordRoot.V n p) :=
  (((PolyN.var_n.add PolyN.var_p).add (PolyN.const (Nat.clog 2 (RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff)+33)))).add
    ((PolyN.const 131072).mul PolyN.var_n)).add (PolyN.const 8)

theorem precision_polyN : PolyN (fun n p _ => precision n p) :=
  PolyN.mono (fun n p _ => precision_le n p) V_polyN

/-- The public record fields of `final C₀ n p` are affine in the precision `a`. -/
theorem fields_eq (C₀ n p : ℕ) :
    let a := precision n p
    let C := final C₀ n p
    C.L=trunc n p ∧ C.K=2*a+3 ∧ C.K₁=2*a+2 ∧ C.Bbits=4*a+16 ∧ C.prec=2*(4*a+16) ∧
      C.rowBits=4*a+16 ∧ C.zBits=4*a+16+2*(2*a+3) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fields_polyN (C₀ : ℕ) :
    PolyN (fun n p _ => (final C₀ n p).L) ∧ PolyN (fun n p _ => (final C₀ n p).K) ∧
    PolyN (fun n p _ => (final C₀ n p).K₁) ∧ PolyN (fun n p _ => (final C₀ n p).Bbits) ∧
    PolyN (fun n p _ => (final C₀ n p).prec) ∧ PolyN (fun n p _ => (final C₀ n p).rowBits) ∧
    PolyN (fun n p _ => (final C₀ n p).zBits) := by
  have a := precision_polyN
  have lin (u v : ℕ) : PolyN (fun n p _ => u*precision n p+v) :=
    PolyN.add (PolyN.mul (PolyN.const u) a) (PolyN.const v)
  refine ⟨PolyN.mono (fun n p _ => ?_) a,(lin 2 3).mono fun _ _ _ => le_rfl,
    (lin 2 2).mono fun _ _ _ => le_rfl,(lin 4 16).mono fun _ _ _ => le_rfl,
    (lin 8 32).mono fun n p _ => ?_,(lin 4 16).mono fun _ _ _ => le_rfl,
    (lin 8 22).mono fun n p _ => ?_⟩
  · show trunc n p ≤ n+trunc n p; omega
  · show 2*(4*precision n p+16) ≤ 8*precision n p+32; omega
  · show 4*precision n p+16+2*(2*precision n p+3) ≤ 8*precision n p+22; omega

/-! ### Word widths (`QuantumRegisterCount.bound`, `growth`) -/

/-- The explicit majorant of the register count (`QuantumRegisterCount.envelope`). -/
theorem public_le (C₀ n p : ℕ) :
    QuantumRegisterCount.publicWidth (final C₀ n p) ≤ QuantumRegisterCount.envelope C₀ n p :=
  (QuantumRegisterCount.bound C₀ n p).trans (QuantumRegisterCount.growth C₀ n p)

theorem Gbit_polyN (C₀ : ℕ) : PolyN (fun n _ _ => RecordRoot.Gbit C₀ n) :=
  (PolyN.const (11*C₀*(4^12*27))).mul ((PolyN.var_n.add (PolyN.const 1)).pow 16)

theorem register_polyN (C₀ : ℕ) : PolyN (fun n p _ => QuantumRegisterCount.envelope C₀ n p) :=
  ((PolyN.const 1000000000).mul (PolyN.var_n.add (PolyN.const 1))).mul
    ((((PolyN.const 1).add V_polyN).pow 2).add (Gbit_polyN C₀))

theorem public_polyN (C₀ : ℕ) :
    PolyN (fun n p _ => QuantumRegisterCount.publicWidth (final C₀ n p)) :=
  PolyN.mono (fun n p _ => public_le C₀ n p) (register_polyN C₀)

/-- `AssembledBit.K` (the record word and payload word length), `K₁`, `K₂`, `A`, `D`, `W`, `Jt`. -/
theorem words_polyN (C₀ : ℕ) :
    PolyN (fun n p _ => AssembledBit.K (final C₀ n p)) ∧
    PolyN (fun n p _ => (final C₀ n p).K₂) ∧
    PolyN (fun n p _ => AssembledBit.A (final C₀ n p)) ∧
    PolyN (fun n p _ => AssembledBit.D (final C₀ n p)) ∧
    PolyN (fun n p _ => AssembledBit.W (final C₀ n p)) ∧
    PolyN (fun n p _ => AssembledBit.Jt (final C₀ n p)) := by
  have P := public_polyN C₀
  have pw (n p : ℕ) := (show QuantumRegisterCount.publicWidth (final C₀ n p)=
      AssembledBit.K (final C₀ n p)+AssembledBit.A (final C₀ n p)+(final C₀ n p).J*AssembledBit.K (final C₀ n p)+
        AssembledBit.D (final C₀ n p)+3 from rfl)
  refine ⟨P.mono fun n p _ => ?_,P.mono fun n p _ => ?_,P.mono fun n p _ => ?_,P.mono fun n p _ => ?_,
    (PolyN.add (PolyN.mul (PolyN.const 11) P) (PolyN.const 1)).mono fun n p _ => ?_,
    (PolyN.add (PolyN.mul (PolyN.const 2) (levels_polyN C₀)) (PolyN.const 1)).mono fun _ _ _ => le_rfl⟩
  · rw [pw]; omega
  · have : (final C₀ n p).K₂ ≤ AssembledBit.K (final C₀ n p) := Nat.le_add_left _ _
    rw [pw]; omega
  · rw [pw]; omega
  · rw [pw]; omega
  · show 11*AssembledBit.D (final C₀ n p)+1 ≤ _
    rw [pw]; omega

/-! ### Dimensions and the state width -/

theorem dim_le {C₀ n p j : ℕ} (hj : j ≤ (final C₀ n p).J) : dim (final C₀ n p) j ≤ 2^n := by
  have e : dim (final C₀ n p) j = PublicDepth.d n j := PublicDepth.dim_eq n j hj
  rw [e]; exact PublicDepth.bounded n _

/-- Majorant of the state width at every level `j ≤ J`. -/
def stateCap (C₀ n p : ℕ) :=
  2+2*(11*QuantumRegisterCount.envelope C₀ n p+12)+2*(2^n*2^n)*(U n p+4)

theorem width_le {C₀ n p j : ℕ} (hj : j ≤ (final C₀ n p).J) :
    RecordDispatchStage.width (final C₀ n p) (RecordRoot.exponent C₀ n p) j ≤ stateCap C₀ n p := by
  have hw : AssembledBit.W (final C₀ n p) ≤ 11*QuantumRegisterCount.envelope C₀ n p+12 := by
    have h := public_le C₀ n p
    have e : QuantumRegisterCount.publicWidth (final C₀ n p)=
      AssembledBit.K (final C₀ n p)+AssembledBit.A (final C₀ n p)+
        (final C₀ n p).J*AssembledBit.K (final C₀ n p)+AssembledBit.D (final C₀ n p)+3 := rfl
    change 11*AssembledBit.D (final C₀ n p)+1 ≤ _
    omega
  have hd := dim_le hj
  have he := RecordRoot.grid_le hj
  change RecordRoot.cap (dim (final C₀ n p) j) (AssembledBit.W (final C₀ n p))
    (RecordRoot.exponent C₀ n p j) ≤ _
  rw [RecordRoot.length_formula]
  unfold stateCap
  have m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) hd) (Nat.add_le_add_right he 4)
  rw [← Nat.mul_assoc 2 (2^n) (2^n)]
  omega

theorem stateCap_quad (C₀ : ℕ) : Quad (fun n p _ => (stateCap C₀ n p : ℝ)) := by
  have P : Poly (fun n p _ => ((2+2*(11*QuantumRegisterCount.envelope C₀ n p+12) : ℕ) : ℝ)) :=
    PolyN.real ((PolyN.const 2).add ((PolyN.const 2).mul
      (((PolyN.const 11).mul (register_polyN C₀)).add (PolyN.const 12))))
  have Q : Poly (fun n p _ => ((2*(U n p+4) : ℕ) : ℝ)) :=
    PolyN.real ((PolyN.const 2).mul (U_polyN.add (PolyN.const 4)))
  refine (Quad.add (Poly.quad P) (Quad.two_pow 0 Q)).mono fun n p r => le_of_eq ?_
  unfold stateCap
  push_cast
  ring

/-- The state width is `N^2 poly`, uniformly in the level. -/
theorem width_quad (C₀ : ℕ) : ∃ (K : ℝ) (c : ℕ), ∀ n p r j, j ≤ (final C₀ n p).J →
    (RecordDispatchStage.width (final C₀ n p) (RecordRoot.exponent C₀ n p) j : ℝ) ≤
      K*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c :=
  let ⟨K,c,h⟩ := stateCap_quad C₀
  ⟨K,c,fun n p r _ hj => (Nat.cast_le.mpr (width_le hj)).trans (h n p r)⟩

/-- The bound of `ComplexStageExponent.linked` on the linked product's cost is enveloped, for
any constants `k, c` and `B ≥ 0` (these are `f.k`, `coeff q C S`, `B` there). -/
theorem linked_enveloped {γ : ℝ} (hγ : 0 < γ) (C₀ k c : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    Enveloped γ (fun n p _ => 2*((k*ComplexStageExponent.xsize n : ℕ):ℝ)^2*
      ((c*ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)+1+
      B*((ComplexStageExponent.xsize n : ℕ):ℝ)^(9/4+γ)*((ComplexStageExponent.ysize C₀ n p : ℕ):ℝ)^3) := by
  have Y := (ysize_polyN C₀).real
  have Y0 : ∀ n p r : ℕ, (0:ℝ) ≤ (ComplexStageExponent.ysize C₀ n p : ℝ) := fun _ _ _ => Nat.cast_nonneg _
  have t1 : Enveloped γ (fun n p _ => ((2:ℝ)^(n+2))^2*(2*(k:ℝ)^2*((c:ℝ)*(ComplexStageExponent.ysize C₀ n p : ℝ)))) :=
    (Quad.two_pow 2 ((Poly.const (2*(k:ℝ)^2)).mul ((Poly.const (c:ℝ)).mul Y (fun _ _ _ => Nat.cast_nonneg _))
      (fun _ _ _ => by positivity))).env (by linarith)
  have t3 : Enveloped γ (fun n p _ => ((2:ℝ)^(n+2))^(9/4+γ)*(B*(ComplexStageExponent.ysize C₀ n p : ℝ)^3)) :=
    Enveloped.rpow (9/4+γ) le_rfl 2 ((Poly.const B).mul (Y.pow Y0 3) fun _ _ _ => hB)
  refine ((t1.add ((Poly.const 1).env (by linarith))).add t3).mono fun n p r => le_of_eq ?_
  simp only [ComplexStageExponent.xsize]
  push_cast
  ring

/-! ### Summary in the design's predicate (`PolyC`: constants depending on `C₀` only) -/

/-- Auxiliary specification `schedule_polyC`. -/
theorem schedule_polyC :
    PolyC (fun _ n p _ => (U n p : ℝ)) ∧ PolyC (fun C₀ n _ _ => (G C₀ n : ℝ)) ∧
    PolyC (fun C₀ n p _ => (ComplexStageExponent.ysize C₀ n p : ℝ)) ∧
    PolyC (fun C₀ n p _ => ((final C₀ n p).J : ℝ)) ∧
    PolyC (fun C₀ n p r => (RecursiveTape.candidates C₀ n p r : ℝ)) ∧
    PolyC (fun C₀ n p _ => ((final C₀ n p).L : ℝ)) ∧
    PolyC (fun C₀ n p _ => (AssembledBit.K (final C₀ n p) : ℝ)) ∧
    PolyC (fun C₀ n p _ => (AssembledBit.A (final C₀ n p) : ℝ)) ∧
    PolyC (fun C₀ n p _ => (AssembledBit.W (final C₀ n p) : ℝ)) :=
  ⟨fun _ => U_polyN.real,fun C₀ => (G_polyN C₀).real,fun C₀ => (ysize_polyN C₀).real,
   fun C₀ => (levels_polyN C₀).real,fun C₀ => (candidates_polyN C₀).real,
   fun C₀ => (fields_polyN C₀).1.real,fun C₀ => (words_polyN C₀).1.real,
   fun C₀ => (words_polyN C₀).2.2.1.real,fun C₀ => (words_polyN C₀).2.2.2.2.1.real⟩

end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
