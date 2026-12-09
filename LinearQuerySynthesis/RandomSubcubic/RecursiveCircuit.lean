import LinearQuerySynthesis.RandomSubcubic.RecursiveBuffer
import LinearQuerySynthesis.RandomSubcubic.TerminalFamily
/-! A target-independent recursive word-query circuit. Its public register
number is a projection and ignores one fresh word buffer at each level.
The child circuit is the very circuit run by the parent's stageC. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecursiveCircuit
noncomputable section
open Matrix OracleRecords
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {C : Config}
local instance nzDim (C : Config) (i : ℕ) : NeZero (dim C i) :=
  ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
local instance nzD0 (C : Config) : NeZero C.d₀ := ⟨Nat.ne_of_gt C.positive⟩
structure Node (C : Config) (i : ℕ) where
  R : Type
  W : Type
  fR : Fintype R
  deR : DecidableEq R
  fW : Fintype W
  deW : DecidableEq W
  idx : R ≃ (Fin (dim C i) ⊕ Fin C.L) × W
  z : W
  read : R → Fin (card C i)
  prog : WCirc (Tag C) (C.K₁+C.K₂) R
attribute [instance] Node.fR Node.deR Node.fW Node.deW
variable [NeZero C.Q]
def port {i : ℕ} (b : Node C i) : Matrix b.R (Fin (dim C i)) ℂ :=
  basisEmb (childPort b.idx b.z)
omit [NeZero C.Q] in
theorem port_iso {i : ℕ} (b : Node C i) : (port b)ᴴ * port b = 1 := by
  apply basisEmb_isometry
  intro x y h
  have a := congrArg (fun v => (b.idx v).1) h
  simpa [childPort] using a
def values {i : ℕ} (n : Node C i) (b : Bank C) (X : ArrayAt C i) :
    Tag C → n.R → Code C := fun t y => word b i X t (n.read y)

def base (C : Config) [NeZero C.Q] (cut : ℕ) : Node C 0 where
  R := FixedTerminal.Register C
  W := TW C.d₀ C.K₁ C.K₂ C.Q
  fR := inferInstance
  deR := inferInstance
  fW := inferInstance
  deW := inferInstance
  idx := Equiv.refl _
  z := tw₀
  read := Enum.equiv
  prog := FixedTerminal.amplify (2^C.Bbits) (FixedTerminal.atten C.d₀ (FixedTerminal.rounds cut))
    (recordTag C 0 0) (recordTag C 0 1) (FixedTerminal.rounds cut)
abbrev SR {i : ℕ} (b : Node C i) :=
  SReg (2^C.K) C.L (C.drop (i+1)) C.K₁ C.K₂ C.Q (Fin (dim C i)) b.R
abbrev SW {i : ℕ} (b : Node C i) :=
  (((Grid (2^C.K) C.L × (Fin (C.L+1) × Fin (dim C i))) × WcT C.K₁ C.K₂ C.Q) ×
    (Scr C.K₁ C.K₂ C.Q × Bool)) × b.R
def splitStage {i : ℕ} (b : Node C i) : SR b ≃ (Fin (dim C (i+1)) ⊕ Fin C.L) × SW b :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)) (Equiv.refl _))
def stageZero {i : ℕ} (b : Node C i) : SW b :=
  (((tgt₀ (0 : Fin (dim C i)),wc₀),(scr₀,false)),childPort b.idx b.z 0)
def ordinary {i : ℕ} (b : Node C i) : WCirc (Tag C) (C.K₁+C.K₂) (SR b) :=
  stageC (M:=2^C.K) (s:=C.drop (i+1)) (Q:=C.Q) (2^C.Bbits)
    (codeCol (0:Fin (dim C i))) (codeRow 0) codePerm (recordTag C (i+1)) 0 b.idx b.z b.prog
def inStage {i : ℕ} (b : Node C i) : Matrix (SR b) (Fin (dim C (i+1))) ℂ :=
  basisEmb (childPort (splitStage b) (stageZero b))
def next {i : ℕ} (length : ℕ → ℕ) (b : Node C i) : Node C (i+1) where
  R := Code C × SR b
  W := SW b × Code C
  fR := inferInstance
  deR := inferInstance
  fW := inferInstance
  deW := inferInstance
  idx := (Equiv.prodComm _ _).trans ((Equiv.prodCongr (splitStage b) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  z := (stageZero b,0)
  read y := finProdFinEquiv (Enum.equiv y.2.1,b.read y.2.2)
  prog := RecursiveBuffer.wrap (undoTag C (i+1)) (inStage b) (GateBank.matrix C length i) (ordinary b)
def build (C : Config) [NeZero C.Q] (cut : ℕ) (length : ℕ → ℕ) : (i : ℕ) → Node C i
  | 0 => base C cut
  | i+1 => next length (build C cut length i)

theorem queries (C : Config) [NeZero C.Q] (cut : ℕ) (length : ℕ → ℕ) (i : ℕ) :
    (compile (build C cut length i).prog).queries = 28*i+2*(2*FixedTerminal.rounds cut+1) := by
  rw [queries_compile]
  induction i with
  | zero =>
    simp only [build,base,Nat.mul_zero,Nat.zero_add]
    exact
      FixedTerminal.amp_queries (d:=C.d₀) (L:=C.L) (K₁:=C.K₁) (K₂:=C.K₂) (Q:=C.Q)
        (2^C.Bbits) (att:=FixedTerminal.atten C.d₀ (FixedTerminal.rounds cut))
        (recordTag C 0 0) (recordTag C 0 1) (FixedTerminal.rounds cut)
  | succ i ih =>
    change (RecursiveBuffer.wrap _ _ _ (ordinary _)).queries = _
    rw [RecursiveBuffer.queries,ordinary,queries_stageC,ih]
    omega

theorem inStage_iso {i : ℕ} (b : Node C i) : (inStage b)ᴴ * inStage b = 1 := by
  apply basisEmb_isometry
  intro x y h
  have a := congrArg (fun v => (splitStage b v).1) h
  simpa [childPort] using a

theorem isUnitary (C : Config) [NeZero C.Q] (cut : ℕ) (length : ℕ → ℕ) (i : ℕ) :
    (build C cut length i).prog.IsUnitary := by
  induction i with
  | zero =>
    simp only [build,base]
    exact FixedTerminal.amp_unitary _ _ _ _
  | succ i ih =>
    simp only [build,next]
    exact RecursiveBuffer.unitary _ (inStage_iso (build C cut length i)) (GateBank.unitary length i)
      (isUnitary_stageC _ _ _ _ _ _ _ _ ih)
theorem port_next {i : ℕ} (length : ℕ → ℕ) (b : Node C i) :
    port (next length b) = RecursiveBuffer.inj (Y:=SR b) (0 : Code C) * inStage b := by
  rw [RecursiveBuffer.inj,inStage,basisEmb_mul_basisEmb]
  rfl

end
end LinearQuerySynthesis.RandomSubcubic.RecursiveCircuit
