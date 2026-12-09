import LinearQuerySynthesis.RandomSubcubic.OutputReadout
import LinearQuerySynthesis.RandomSubcubic.RecursiveAccuracy

/-! One and three traversals of a single sampled Boolean function, with
separate data-channel, clean-isometry and joint-channel conclusions. -/
namespace LinearQuerySynthesis.RandomSubcubic.JointOutputRoot
noncomputable section
open Matrix OracleRecords ProjectedAddress RecursiveCircuit QuantumAssembly
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
attribute [local instance] RecursiveCircuit.nzDim
variable {C : Config} [NeZero C.Q]

def code (C : Config) [NeZero C.Q] (cut : ℕ) (g : ℕ → ℕ) :
    D C ↪ (Raw C × ZMod 2) × (build C cut g C.J).R where
  toFun x := regMapW (split (routing C cut g) (Equiv.refl _)) (cleanPt
    ((0 : D C),childPort (build C cut g C.J).idx (build C cut g C.J).z x))
  inj' := by
    intro x y h
    have H := cleanPt_injective (regMapW_injective (split_injective _ _) h)
    have H' := congrArg (fun u => ((build C cut g C.J).idx u.2).1) H
    simpa [childPort] using H'

theorem code_port (cut : ℕ) (g : ℕ → ℕ) :
    basisEmb (code C cut g) =
    ProjectedAddress.port (routing C cut g) (Equiv.refl _) * outPort C cut g := by
  unfold ProjectedAddress.port regEW cleanEmb outPort
  rw [← basisEmb_comp,←basisEmb_comp]
  rfl

/-- Output tests for any implementation of the raw Boolean function. -/
def uses (C : Config) [NeZero C.Q] (f : ProjectedAddress.Raw C → ZMod 2) (g : ℕ → ℕ)
    (cut : ℕ) (U : RecordHistory.Mat C C.J) (q : ℕ) (ε : ℝ) : Prop :=
  let c := ext C cut g
  let E := outPort C cut g
  let enc := Equiv.refl (Fin (card C C.J))
  let rt := routing C cut g
  let rt' := rt.append ((false,false) : Aux)
  let one := recompile rt enc c
  let three := recompile rt' enc (clean c E E)
  let A := ProjectedAddress.port rt' enc * withAncillas E
  one.queries ≤ q ∧ three.queries ≤ 3*q ∧
    Channels.HasDiscardedWorkspaceError (OutputReadout.read (code C cut g) 0 (one.eval f)) U ε ∧
    ‖three.eval f * A - A*U‖ ≤ ε/2 ∧
    Channels.DiamondNormLE (Channels.conjMap (three.eval f * A) - Channels.conjMap (A*U)) ε

def outputs {k rank : ℕ} (S : Bilinear.Scheme k rank) (hk : 1<k)
    (g : ℕ → ℕ) (b : Bank C) (cut : ℕ) (X : ArrayAt C C.J) (U : RecordHistory.Mat C C.J)
    (q : ℕ) (ε : ℝ) : Prop :=
  uses C (fastBit S hk b X) g cut U q ε

theorem whole {k rank : ℕ} (S : Bilinear.Scheme k rank) (hS : Bilinear.BaseIdentity S) (hk : 1<k)
    (g : ℕ → ℕ) (b : Bank C) (cut : ℕ) {ν η δ ε : ℝ} (P : Public C cut ν η δ)
    (X : ArrayAt C C.J) (U : RecordHistory.Mat C C.J) (hU : U∈unitaryGroup _ ℂ)
    (good : localGood g b η ν C.J X U) (hε : 4*Real.sqrt 2 * err C cut ν η C.J ≤ ε) :
    outputs S hk g b cut X U (28*C.J+2*(2*FixedTerminal.rounds cut+1)) ε := by
  let rt := routing C cut g
  let enc := Equiv.refl (Fin (card C C.J))
  let rt' := rt.append ((false,false) : Aux)
  let c := ext C cut g
  let E := outPort C cut g
  let B := ProjectedAddress.port rt enc
  let f := fastBit S hk b X
  let n := build C cut g C.J
  have hc : c.IsUnitary := WCirc.isUnitary_lift _ (isUnitary C cut g C.J)
  have hE := port0 C cut g
  have hi := ProjectedAddress.port_isometry rt enc
  have H := bound g b cut P C.J le_rfl X U hU good
  have hb : ‖Eᴴ * c.evalW (words b X rt enc) * E-U‖ ≤ err C cut ν η C.J := by
    unfold E c RecursiveCircuit.ext outPort
    rw [WCirc.evalW_lift,basisEmb_compress]
    dsimp only at H
    rw [RecursiveCircuit.port,basisEmb_compress] at H
    simp only [Matrix.submatrix_apply,Equiv.refl_apply,ctrl_apply,ite_true,Equiv.refl_symm]
    exact H
  have hw : (recompile rt enc c).eval f * B = B * c.evalW (words b X rt enc) := by
    dsimp only [f]
    rw [fastBit_eq S hS hk]
    exact action b X rt enc c
  have hport : (basisEmb (code C cut g))ᴴ * (recompile rt enc c).eval f * basisEmb (code C cut g) =
      Eᴴ * c.evalW (words b X rt enc) * E := by
    rw [code_port]
    change (B*E)ᴴ * _ * (B*E)=_
    rw [Matrix.conjTranspose_mul,←Matrix.mul_assoc _ B E,Matrix.mul_assoc _ _ B,
      hw,←Matrix.mul_assoc _ B _,Matrix.mul_assoc Eᴴ Bᴴ B,hi,Matrix.mul_one]
  have hm := OCirc.eval_mem_unitaryGroup f (ProjectedAddress.unitary rt enc hc)
  have hd := OutputReadout.discard (code C cut g) 0 _ hm ⟨U,hU⟩ (hport ▸ hb)
  have hcl : ‖(recompile rt' enc (clean c E E)).eval f *
      (ProjectedAddress.port rt' enc * withAncillas E) - (ProjectedAddress.port rt' enc * withAncillas E)*U‖
        ≤ 2*Real.sqrt 2*err C cut ν η C.J := by
    apply fast_error S hS hk b X rt' enc
    change ‖(clean c E E).evalW (forwardWords (words b X rt enc)) * withAncillas E - withAncillas E * U‖ ≤ _
    rw [clean,evalW_ampC (K₁:=C.K₁+C.K₂) (K₂:=0) (forwardWords _) (attenuate c) (withAncillas E) (withAncillas E),attenuate_eval]
    exact clean_isometry_error (WCirc.evalW_mem_unitaryGroup _ hc) hE hE hU hb
  obtain ⟨hthree,hjoint⟩ := RecursiveCircuit.whole S hS hk g b cut P X U hU good
  have hq := RecursiveCircuit.queries C cut g C.J
  rw [queries_compile] at hq
  have hq' : (recompile rt enc c).queries=28*C.J+2*(2*FixedTerminal.rounds cut+1) := by
    rw [ProjectedAddress.queries]
    simpa only [c,RecursiveCircuit.ext,WCirc.queries_lift] using hq
  have hn := (norm_nonneg _).trans hb
  have hs : 1 ≤ Real.sqrt 2 := (Real.one_le_sqrt).2 (by norm_num)
  refine ⟨hq'.le,hthree.le,hd.mono ?_,?_,hjoint.mono hε⟩
  · exact (mul_le_mul_of_nonneg_right (show (4:ℝ)≤4*Real.sqrt 2 by linarith) hn).trans hε
  · linarith
end
end LinearQuerySynthesis.RandomSubcubic.JointOutputRoot
