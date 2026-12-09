import LinearQuerySynthesis.RandomSubcubic.RecursiveError
/-! The conditional root quantum theorem: a single recursively assembled
unitary works on the actual raw fast oracle whenever its local classical
record certificates hold. Quantitative implementation of the fixed gates is
separate. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecursiveCircuit
noncomputable section
open Matrix OracleRecords ProjectedAddress
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
attribute [local instance] nzDim nzD0
variable {C : Config} [NeZero C.Q]

def err (C : Config) (cut : ℕ) (ν η : ℝ) (i : ℕ) :=
  ampLip (FixedTerminal.rounds cut)*ν + i*(16*((1/2:ℝ)^(2*C.L)+η))

structure Public (C : Config) (cut : ℕ) (ν η δ : ℝ) : Prop where
  small : C.d₀≤cut
  label : 2*C.d₀ ≤ 2^C.K₁
  record : (C.Q+1)*(C.Q+1)*2^C.Bbits ≤ 2^C.K₂
  nu : 0≤ν
  eta : 0≤η
  stage : ∀ i<C.J, StageBud C i η δ

theorem bound (length : ℕ → ℕ) (b : Bank C) (cut : ℕ) {ν η δ : ℝ} (P : Public C cut ν η δ)
    (i : ℕ) (hi : i≤C.J) (X : ArrayAt C i) (U : RecordHistory.Mat C i)
    (hU : U∈unitaryGroup _ ℂ) (good : localGood length b η ν i X U) :
    let n := build C cut length i
    ‖(port n)ᴴ * n.prog.evalW (values n b X) * port n - U‖ ≤ err C cut ν η i := by
  induction i with
  | zero =>
    obtain ⟨hf,hr⟩ := good
    have ht : recordTag C 0 0 ≠ recordTag C 0 1 :=
      fun h => (by decide : (0 : Fin 8) ≠ 1) (congrArg Prod.snd h)
    have h := FixedTerminal.cutoff (Q:=C.Q) (B:=2^C.Bbits) (K₁:=C.K₁) (K₂:=C.K₂) (L:=C.L)
      cut P.small hU P.label P.record (fun j => (hr j).1) P.nu (fun j => (hr j).2) ht
    have hh := h.2.2
    rw [←FixedTerminal.base_words b X hf] at hh
    simp only [build,base,err,Nat.cast_zero,zero_mul,add_zero]
    exact hh
  | succ i ih =>
    obtain ⟨hf,w,A,hp,sg,all⟩ := good
    have hv : stageMat (GateBank.matrix C length i w * U) (b.perm i) ∈ unitaryGroup _ ℂ :=
      Submonoid.mul_mem _ (permMat_mem_unitaryGroup _)
        (WCirc.submatrix_equiv_mem_unitaryGroup
          (Submonoid.mul_mem _ (GateBank.unitary length i w) hU) finSumFinEquiv)
    have hch (z : Grid (2^C.K) C.L) := ih (by omega) _ _
      (feedback_mem_unitaryGroup hv (gridPhase_mem_unitaryGroup C.prime z) sg.1 (by norm_num)) (all z)
    have h0 : 0 ≤ ampLip (FixedTerminal.rounds cut) := Finset.sum_nonneg fun _ _ => by positivity
    have en : 0 ≤ err C cut ν η i := by
      unfold err
      exact add_nonneg (mul_nonneg h0 P.nu) (mul_nonneg (by positivity)
        (mul_nonneg (by norm_num) (add_nonneg (by positivity) P.eta)))
    have y := mixed_stage (build C cut length i) b length X A w hf hp U hU (P.stage i hi)
      en sg (isUnitary C cut length i) (rangeTags C cut length i (by omega)) hi hch
    have er : err C cut ν η (i+1) = err C cut ν η i + 16*((1/2:ℝ)^(2*C.L)+η) := by
      unfold err; push_cast; ring
    rw [er]; exact y

/-- No workspace is assumed to be bijective with the address. The original
child address is surjective: the new word can be set to zero for a witness. -/
theorem onto (C : Config) [NeZero C.Q] (cut : ℕ) (length : ℕ → ℕ) (i : ℕ) :
    Function.Surjective (build C cut length i).read := by
  induction i with
  | zero =>
    simp only [build,base]
    exact Enum.equiv.surjective
  | succ i ih =>
    intro x
    let n := build C cut length i
    let p : Fin (Enum.card (EncReg (2^C.K) C.L (C.drop (i+1)) (Fin (dim C i))
        (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q))) × Fin (card C i) := finProdFinEquiv.symm x
    obtain ⟨y,hy⟩ := ih p.2
    refine ⟨(0, Enum.equiv.symm p.1,y),?_⟩
    change finProdFinEquiv (Enum.equiv (Enum.equiv.symm p.1),n.read y) = x
    rw [Equiv.apply_symm_apply,hy]
    exact finProdFinEquiv.apply_symm_apply _

abbrev D (C : Config) := Fin (dim C C.J)
def routing (C : Config) [NeZero C.Q] (cut : ℕ) (length : ℕ → ℕ) :
    let n := build C cut length C.J
    Layout (D C × n.R) (D C × Fin (card C C.J)) n.R :=
  let n := build C cut length C.J
  { read := fun y => (y.1,n.read y.2)
    keep := Prod.snd
    onto := by rintro ⟨d,v⟩; obtain ⟨a,ha⟩ := onto C cut length C.J v; exact ⟨(d,a),Prod.ext rfl ha⟩
    separates := by
      intro a b h
      exact Prod.ext (congrArg (fun u : (D C × Fin (card C C.J)) × n.R => u.1.1) h)
        (congrArg (fun u : (D C × Fin (card C C.J)) × n.R => u.2) h) }

def ext (C : Config) [NeZero C.Q] (cut : ℕ) (length : ℕ → ℕ) :=
  let n := build C cut length C.J
  WCirc.lift (Equiv.refl (D C × n.R)) n.prog

def outPort (C : Config) [NeZero C.Q] (cut : ℕ) (length : ℕ → ℕ) :=
  let n := build C cut length C.J
  basisEmb (fun x : D C => ((0 : D C),childPort n.idx n.z x))

theorem port0 (C : Config) [NeZero C.Q] (cut : ℕ) (length : ℕ → ℕ) :
    (outPort C cut length)ᴴ * outPort C cut length = 1 := by
  apply basisEmb_isometry
  intro _ _ h
  have a := congrArg (fun v => ((build C cut length C.J).idx v.2).1) h
  simpa [childPort] using a

theorem whole {k r : ℕ} (S : Bilinear.Scheme k r) (sr : Bilinear.BaseIdentity S) (hk : 1<k)
    (length : ℕ → ℕ) (b : Bank C) (cut : ℕ) {ν η δ : ℝ} (P : Public C cut ν η δ)
    (X : ArrayAt C C.J) (U : RecordHistory.Mat C C.J)
    (hU : U∈unitaryGroup _ ℂ) (good : localGood length b η ν C.J X U) :
    let core := ext C cut length
    let E := outPort C cut length
    let fa := (routing C cut length).append ((false,false) : QuantumAssembly.Aux)
    let enc := Equiv.refl (Fin (card C C.J))
    let circuit := recompile fa enc (QuantumAssembly.clean core E E)
    let A := ProjectedAddress.port fa enc * withAncillas E
    circuit.queries = 3*(28*C.J+2*(2*FixedTerminal.rounds cut+1)) ∧
    Channels.DiamondNormLE (Channels.conjMap (circuit.eval (fastBit S hk b X) * A) -
      Channels.conjMap (A*U)) (4*Real.sqrt 2*err C cut ν η C.J) := by
  let f := routing C cut length
  let n := build C cut length C.J
  let enc := Equiv.refl (Fin (card C C.J))
  let E := outPort C cut length
  let c := ext C cut length
  have hu : c.IsUnitary := WCirc.isUnitary_lift _ (isUnitary C cut length C.J)
  have hE := port0 C cut length
  have he := bound length b cut P C.J le_rfl X U hU good
  have hb : ‖Eᴴ * c.evalW (words b X f enc) * E-U‖ ≤ err C cut ν η C.J := by
    unfold E c ext outPort
    rw [WCirc.evalW_lift,basisEmb_compress]
    dsimp only at he
    rw [port,basisEmb_compress] at he
    simp only [Matrix.submatrix_apply,Equiv.refl_apply,ctrl_apply,ite_true,Equiv.refl_symm]
    change ‖(Matrix.of fun x' x => n.prog.evalW (values n b X) (childPort n.idx n.z x') (childPort n.idx n.z x))-U‖ ≤ _
    exact he
  have hall := fast_three_call S sr hk b X f enc c hu E E hE hE U hU hb
  obtain ⟨h1,h2⟩ := hall
  constructor
  · rw [h1]
    have hcq := queries C cut length C.J
    rw [queries_compile] at hcq
    simp only [c,ext,WCirc.queries_lift,hcq]
  · convert h2 using 1
    ring

end
end LinearQuerySynthesis.RandomSubcubic.RecursiveCircuit
