import LinearQuerySynthesis.RandomSubcubic.PhysicalBank

/-! Correctness of the **actual computed encoder records** at a selected
nonterminal stage. It uses the physical gate matrix times the incoming
unitary as the stage target: the public row permutation is already inside
the ordinary stage circuit. The operator, its adjoint and every phase point
are covered. Only numerical capacities, not record correctness, are inputs. -/
namespace LinearQuerySynthesis.RandomSubcubic.StageRecordGood
open Matrix Exec OracleRecords RecordHistory
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8192
variable {C : Config}

noncomputable def eIn (C : Config) (i : ℕ) (budget : ℕ → ℝ) :=
  budget (i+1) + (1/2:ℝ)^(C.tolerance i)/32
noncomputable def phaseError (C : Config) (i : ℕ) : ℝ :=
  C.drop (i+1)*((4:ℝ)^C.K*(30*(1/2:ℝ)^C.zBits))
noncomputable def colError (C : Config) (i : ℕ) (e : ℝ) : ℝ :=
  2*((C.L:ℝ)+1)^2*e + ((C.L:ℝ)+1)^2*(phaseError C i +
    (1+(C.drop (i+1):ℝ)+(dim C i:ℝ))*(1/2:ℝ)^C.rowBits)
noncomputable def intervalError (C : Config) (i : ℕ) (e : ℝ) : ℝ :=
  Real.pi/2^C.Bbits+2*(C.Bbits-1:ℕ)*(Real.pi*(28*(1/2:ℝ)^C.prec))+
    Real.sqrt (2*Fintype.card ((Fin (C.L+1) × Fin (dim C i)) ⊕ Unit)/C.Q)+colError C i e

/-- No matrix, column, phase point or tape occurs in these inequalities. -/
structure Budget (C : Config) (i : ℕ) (e η : ℝ) : Prop where
  small : (C.L:ℝ)*e<1
  zbits : 9≤C.zBits
  zprec : (4:ℝ)^C.K*(30*(1/2:ℝ)^C.zBits)≤1/8
  zerror : phaseError C i≤1/2
  prec : 7≤C.prec
  bits : 1≤C.Bbits
  phase : (C.Bbits-1:ℕ)*(Real.pi*(28*(1/2:ℝ)^C.prec))≤Real.pi/8
  coarse : 28*(1/2:ℝ)^C.prec≤1/2
  column : colError C i e≤1/3
  interval : intervalError C i e≤η/8

theorem stage_target (b : Bank C) (length : ℕ → ℕ) (i : ℕ) (w : Code C) (V : Mat C (i+1)) :
    stageMat (GateBank.matrix C length i w * V) (b.perm i) =
      GateBank.mixer length b.perm i w * split i V := by
  let e := (finSumFinEquiv : Split C i ≃ Fin (dim C (i+1)))
  have hs := Matrix.submatrix_mul_equiv (GateBank.matrix C length i w) V e e e
  unfold stageMat GateBank.mixer split
  rw [Matrix.mul_assoc]
  exact congrArg (fun T => permMat (b.perm i)⁻¹ * T) hs.symm

/-- Both directions of the encoder are accurate for a *specific selected*
pair on a reached path, without a promise on its tested or output matrices. -/
theorem selected [NeZero C.Q] (b : Bank C) (length : ℕ → ℕ)
    {X₀ : ArrayAt C C.J} {U₀ : Mat C C.J} {B : ℕ → ℝ}
    (H : Accuracy b (GateBank.mixer length b.perm) X₀ U₀ B)
    {i : ℕ} {X A : ArrayAt C (i+1)} {V : Mat C (i+1)} {w : Code C}
    (reach : Reach b (GateBank.mixer length b.perm) X₀ U₀ (i+1) X V)
    (pick : choose b i X=some (w,A)) {η : ℝ} (bud : Budget C i (eIn C i B) η) :
    StageGood (L:=C.L) C.prime C.Q (2^C.Bbits) η (GateBank.matrix C length i w * V)
      (qOut C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime (pre (C:=C) (i:=i) A) (b.perm i)) := by
  let e := eIn C i B
  let Vq := working b i A
  let F := GateBank.mixer length b.perm i w
  let Z := F * split i V
  obtain ⟨hV,herr,hfit⟩ := invariant H reach
  have hi : i < C.J := reach.index_le
  have hr := H.rot i hi w
  have hVs := (unitaryGroup _ ℂ).mul_mem hr (WCirc.submatrix_equiv_mem_unitaryGroup hV
    (finSumFinEquiv : Split C i ≃ Fin (dim C (i+1))))
  have hsplit : ‖split i (cm X.get)-split i V‖ ≤ B (i+1) :=
    (norm_submatrix_le (cm X.get - V) finSumFinEquiv.injective finSumFinEquiv.injective).trans herr
  have hpre : ‖F*split i (cm X.get)-Z‖ ≤ B (i+1) := by
    dsimp only [Z]
    rw [← Matrix.mul_sub]
    exact norm_mul_le_of_norm_le_one (norm_le_one_of_mem_unitaryGroup hr) hsplit
  have hf := H.round i X V reach herr hfit w A pick
  have hsum := norm_add_le (cm Vq - F * split i (cm X.get)) (F * split i (cm X.get)-Z)
  rw [sub_add_sub_cancel] at hsum
  have hfull : ‖cm Vq-Z‖≤e := by
    change ‖cm Vq - F * split i (cm X.get)‖ ≤ _ at hf
    dsimp only [e,eIn]; linarith
  have he : 0≤e := (norm_nonneg _).trans hfull
  have htest := H.test i hi
  have hc := (coarse_error b i A Z).trans ((add_le_add le_rfl hfull).trans htest)
  have hD := TraceQC.pass_certifies (blkD Z) (coarse b i A) (H.u i hi) hc (chosen_sound pick).2.2
  have hd' : ‖blkD Z‖≤1/2 := hD.le
  have he16 : e ≤ 1/16 := by
    have h0 : 0 ≤ (2*(C.drop (i+1):ℝ))*(1/2:ℝ)^(C.testBits i) := by positivity
    change _ + e ≤ 1/64 at htest
    linarith
  have hZt (z : Grid (2^C.K) C.L) :
      ‖cm (phaseQ (s := C.drop (i+1)) C.zBits C.K C.prime z).get-gridPhase C.prime z‖ ≤ phaseError C i :=
    phaseQ_err bud.zbits bud.zprec C.prime z
  have pos : 0 ≤ intervalError C i e := by
    unfold intervalError colError phaseError
    positivity
  have col {Y : Matrix (Split C i) (Split C i) ℂ} {T : Matrix (Split C i) (Split C i) QC}
      (hY : Y ∈ unitaryGroup _ ℂ) (hD : ‖blkD Y‖≤1/2) (hE : ‖cm T-Y‖≤e)
      (x : Split C i) (z : Grid (2^C.K) C.L) :
      (colRecsQ C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime T (.inl x) z).Valid C.Q (2^C.Bbits) ∧
      ∑ ma : Fin (C.L+1) × Fin (dim C i),
        ‖recAmp C.Q (2^C.Bbits) (colRecsQ C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime T (.inl x) z)
          (.inl ma)-colVec C.prime Y x z (.inl ma)‖^2 ≤ (η/8)^2 := by
    have hh := colRecsQ_good C.prime (Q:=C.Q) (prec:=C.prec) (bB:=C.Bbits) (bR:=C.rowBits)
      hY hD he hE he16 bud.small hZt bud.zerror bud.prec bud.bits bud.phase bud.coarse
      (show _ ≤ colError C i e from le_rfl) bud.column x z
    exact ⟨hh.1,hh.2.trans (pow_le_pow_left₀ pos bud.interval 2)⟩
  unfold StageGood
  change ‖blkD (stageMat _ (b.perm i))‖ ≤ _ ∧ _
  simp only [qOut,stage_target]
  exact ⟨hd',col hVs hd' hfull, col (conjTranspose_mem_unitaryGroup hVs)
    (by rw [blkD_conjTranspose,norm_conjTranspose']; exact hd')
    (by rw [cm_conjTranspose,← Matrix.conjTranspose_sub,norm_conjTranspose']; exact hfull)⟩

end LinearQuerySynthesis.RandomSubcubic.StageRecordGood
