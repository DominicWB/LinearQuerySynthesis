import LinearQuerySynthesis.CleanBit
import LinearQuerySynthesis.RandomSubcubic.QuantumAssembly
import LinearQuerySynthesis.RandomSubcubic.OracleRecords

/-! # Enlarging the quantum workspace without enlarging the oracle address

A logical address projection need not be injective. The forgotten label is
carried in spectator work across a Boolean query. The pair of projected and
spectator labels is required to distinguish physical states; surjectivity
alone would not suffice for a coherent transport. -/
namespace LinearQuerySynthesis.RandomSubcubic.ProjectedAddress
open Matrix OracleRecords
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192

/-- `read` is the old record address; `keep` names its fibre in scratch. -/
structure Layout (Y S W : Type) where
  read : Y → S
  keep : Y → W
  onto : Function.Surjective read
  separates : Function.Injective (fun y => (read y, keep y))

namespace Layout
variable {A S W Y W' : Type}

/-- Introduce a new register, initially able to be in *any* superposition. -/
def append (f : Layout Y S W) (w₀ : W') : Layout (Y × W') S (W × W') where
  read := fun y => f.read y.1
  keep := fun y => (f.keep y.1,y.2)
  onto s := by obtain ⟨y,h⟩ := f.onto s; exact ⟨(y,w₀),h⟩
  separates := by
    rintro ⟨y,w⟩ ⟨z,v⟩ h
    change (f.read y,f.keep y,w) = (f.read z,f.keep z,v) at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (f.separates (Prod.ext h.1 h.2.1)) h.2.2

/-- Prefix a live encoder/phase register to a compiled child. -/
def prefixLive (f : Layout Y S W) : Layout (A × Y) (A × S) W where
  read := fun y => (y.1,f.read y.2)
  keep := fun y => f.keep y.2
  onto := by rintro ⟨a,s⟩; obtain ⟨y,h⟩ := f.onto s; exact ⟨(a,y),Prod.ext rfl h⟩
  separates := by
    rintro ⟨a,y⟩ ⟨b,z⟩ h
    change ((a,f.read y),f.keep y) = ((b,f.read z),f.keep z) at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (f.separates (Prod.ext h.1.2 h.2))

def trivial (S : Type) : Layout S S Unit where
  read := id
  keep := fun _ => ()
  onto := Function.surjective_id
  separates := fun _ _ h => congrArg Prod.fst h

end Layout

section NumberedStage
variable {T Y : Type} [DecidableEq T] {P M L s K₁ K₂ Q B d cR : ℕ}
variable [NeZero M] [NeZero Q] [NeZero B] [NeZero d] {Tr : Type}

/-- Read the *actual* numbered register with any projected child number.
This identifies the eight local record sites and, for every other tag,
forwards the same live grid point to the callback on the projected child.
No bijective numbering of the enlarged child workspace is required. -/
theorem stageWordN_project (tg : Fin 8 → T) (wc : Tr → T → ℕ → Fin (K₁+K₂) → ZMod 2)
    (o : StageOut M L d s × (Grid M L → Tr)) (read : Y → Fin cR)
    (t : T) (y : SReg M L s K₁ K₂ Q (Fin d) Y) :
    stageWordN P M L s K₁ K₂ Q B tg wc cR o t
      ((read y.2 : ℕ) + cR * (Enum.equiv y.1 : ℕ)) =
    stageWordR (Q := Q) B tg (0 : Fin d) o.1.colIn o.1.colOut
      (fun u => Exec.rowRecsQ (s := s) P Q u) o.1.perm
      (fun z t' y' => wc (o.2 z) t' (read y')) t y := by
  have hlt := (read y.2).isLt
  have hc : 0 < cR := by omega
  have hd : ((read y.2 : ℕ) + cR * (Enum.equiv y.1 : ℕ)) / cR = (Enum.equiv y.1 : ℕ) := by
    rw [Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt hlt, zero_add]
  have hm : ((read y.2 : ℕ) + cR * (Enum.equiv y.1 : ℕ)) % cR = (read y.2 : ℕ) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [stageWordR_unit]
  unfold stageWordN
  rw [dite_eq_left (by rw [hd]; exact (Enum.equiv y.1).isLt)]
  have he : Enum.equiv.symm ⟨((read y.2 : ℕ) + cR * (Enum.equiv y.1 : ℕ)) / cR, (by rw [hd]; exact (Enum.equiv y.1).isLt)⟩ = y.1 := by
    apply Enum.equiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext hd
  rw [he, hm]

end NumberedStage

section Raw
variable {C : Config} {R Y W : Type}

abbrev Raw (C : Config) := Fin ((C.K₁+C.K₂) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) → ZMod 2
abbrev Old (C : Config) (Y : Type) := CAddr (Tag C) (C.K₁+C.K₂) Y

/-- The mask, tag and ordinary logical address are precisely those of
`OracleRecords.bit`; only `keep` is placed outside its binary address. -/
def split (f : Layout Y (Fin (dim C C.J) × R) W) (enc : R ≃ Fin (card C C.J))
    (a : Old C Y) : Raw C × W :=
  (addrMap enc (a.1, a.2.1, f.read a.2.2), f.keep a.2.2)

theorem split_injective (f : Layout Y (Fin (dim C C.J) × R) W) (enc : R ≃ Fin (card C C.J)) :
    Function.Injective (split f enc) := by
  rintro ⟨m,t,y⟩ ⟨m',t',y'⟩ h
  have ha := addrMap_injective enc (congrArg Prod.fst h)
  change (m,t,f.read y) = (m',t',f.read y') at ha
  simp only [Prod.mk.injEq] at ha
  have hf : f.keep y = f.keep y' := congrArg (fun z : Raw C × W => z.2) h
  exact Prod.ext ha.1 (Prod.ext ha.2.1 (f.separates (Prod.ext ha.2.2 hf)))

variable [NeZero C.Q]

def words (b : Bank C) (X : ArrayAt C C.J) (f : Layout Y (Fin (dim C C.J) × R) W)
    (enc : R ≃ Fin (card C C.J)) (t : Tag C) (y : Y) : Code C :=
  word b C.J X t (enc (f.read y).2)

theorem bit_split (b : Bank C) (X : ArrayAt C C.J) (f : Layout Y (Fin (dim C C.J) × R) W)
    (enc : R ≃ Fin (card C C.J)) (a : Old C Y) :
    bit b X (split f enc a).1 = tagOracle (words b X f enc) a := by
  rcases a with ⟨m,t,y⟩
  rw [split, bit_addrMap]
  cases t <;> rfl

variable [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- Circuit on the original raw binary oracle; the potentially large
workspace distinguishing equal logical addresses is outside the query. -/
noncomputable def recompile (f : Layout Y (Fin (dim C C.J) × R) W)
    (enc : R ≃ Fin (card C C.J)) (c : WCirc (Tag C) (C.K₁+C.K₂) Y) : OCirc (Raw C) W :=
  (compile c).transportW (split f enc)

omit [NeZero C.Q] in
theorem queries (f : Layout Y (Fin (dim C C.J) × R) W) (enc : R ≃ Fin (card C C.J))
    (c : WCirc (Tag C) (C.K₁+C.K₂) Y) : (recompile f enc c).queries = c.queries := by
  rw [recompile, transportW_queries, queries_compile]

omit [NeZero C.Q] in
theorem unitary (f : Layout Y (Fin (dim C C.J) × R) W) (enc : R ≃ Fin (card C C.J))
    {c : WCirc (Tag C) (C.K₁+C.K₂) Y} (hu : c.IsUnitary) : (recompile f enc c).IsUnitary :=
  transportW_isUnitary (split_injective f enc) (isUnitary_compile hu)

/-- Full, not just compressed, circuit equality on the embedded input.
Thus it preserves the clean action of a recovered three-call circuit even
if an intermediate one-pass compressed block leaks. -/
theorem action (b : Bank C) (X : ArrayAt C C.J) (f : Layout Y (Fin (dim C C.J) × R) W)
    (enc : R ≃ Fin (card C C.J)) (c : WCirc (Tag C) (C.K₁+C.K₂) Y) :
    (recompile f enc c).eval (bit b X) * (regEW (split f enc) * cleanEmb (Y := Y) (T := Tag C) (K := C.K₁+C.K₂)) =
      (regEW (split f enc) * cleanEmb (Y := Y) (T := Tag C) (K := C.K₁+C.K₂)) * c.evalW (words b X f enc) := by
  change ((compile c).transportW (split f enc)).eval (bit b X) * (regEW (split f enc) * cleanEmb (Y := Y) (T := Tag C) (K := C.K₁+C.K₂)) = _
  rw [← Matrix.mul_assoc, transportW_eval (split_injective f enc)]
  have h : (fun a => bit b X (split f enc a).1) = tagOracle (words b X f enc) :=
    funext (bit_split b X f enc)
  rw [h, Matrix.mul_assoc, compile_correct, Matrix.mul_assoc]

/-- Combined inclusion of the logical system into the raw-address circuit. -/
noncomputable def port (f : Layout Y (Fin (dim C C.J) × R) W) (enc : R ≃ Fin (card C C.J)) :
    Matrix ((Raw C × ZMod 2) × W) Y ℂ :=
  regEW (split f enc) * cleanEmb (Y := Y) (T := Tag C) (K := C.K₁+C.K₂)

omit [NeZero C.Q] in
theorem port_isometry (f : Layout Y (Fin (dim C C.J) × R) W) (enc : R ≃ Fin (card C C.J)) :
    (port f enc)ᴴ * port f enc = 1 := by
  unfold port
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (regEW _)ᴴ,
    regEW_isometry (split_injective f enc), Matrix.one_mul]
  exact basisEmb_isometry cleanPt_injective

/-- The physical action bound holds for the fast bilinear evaluator itself.
`P` and `J` can be the output and input ports of the recovered clean circuit. -/
theorem fast_error {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ}
    (S : Bilinear.Scheme k r) (hs : Bilinear.BaseIdentity S) (hk : 1 < k)
    (b : Bank C) (X : ArrayAt C C.J) (f : Layout Y (Fin (dim C C.J) × R) W)
    (enc : R ≃ Fin (card C C.J)) (c : WCirc (Tag C) (C.K₁+C.K₂) Y)
    (P J : Matrix Y V ℂ) (U : Matrix V V ℂ) {ε : ℝ}
    (hε : ‖c.evalW (words b X f enc) * J - P * U‖ ≤ ε) :
    ‖(recompile f enc c).eval (fastBit S hk b X) * (port f enc * J) -
      (port f enc * P) * U‖ ≤ ε := by
  have he : (recompile f enc c).eval (bit b X) * port f enc = port f enc * c.evalW (words b X f enc) :=
    action b X f enc c
  rw [fastBit_eq S hs hk, ← Matrix.mul_assoc, he, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub]
  exact norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (port_isometry f enc)) hε

open QuantumAssembly in
/-- Clean three-call output using **the named fast binary oracle**, without
adding either cleaning bit or any of the old scratch fibres to its address.
The only approximation input is the *unamplified* core block estimate. -/
theorem fast_three_call {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ}
    (S : Bilinear.Scheme k r) (hs : Bilinear.BaseIdentity S) (hk : 1 < k)
    (b : Bank C) (X : ArrayAt C C.J) (f : Layout Y (Fin (dim C C.J) × R) W)
    (enc : R ≃ Fin (card C C.J)) (c : WCirc (Tag C) (C.K₁+C.K₂) Y) (hc : c.IsUnitary)
    (P J : Matrix Y V ℂ) (hP : Pᴴ * P = 1) (hJ : Jᴴ * J = 1) (U : Matrix V V ℂ)
    (hU : U ∈ unitaryGroup V ℂ) {η : ℝ} (hη : ‖Pᴴ * c.evalW (words b X f enc) * J - U‖ ≤ η) :
    let fa := f.append ((false,false) : Aux)
    let out := recompile fa enc (clean c P J)
    let E := port fa enc
    out.queries = 3 * c.queries ∧ Channels.DiamondNormLE
      (Channels.conjMap (out.eval (fastBit S hk b X) * (E * withAncillas J)) -
        Channels.conjMap ((E * withAncillas P) * U)) (2 * (2 * Real.sqrt 2 * η)) := by
  let fa := f.append ((false,false) : Aux)
  change (recompile fa enc (clean c P J)).queries = 3 * c.queries ∧ _
  constructor
  · rw [queries]
    simpa only [queries_compile] using clean_queries c P J
  · have hcu := clean_unitary hc hP hJ
    have hu := OCirc.eval_mem_unitaryGroup (fastBit S hk b X) (unitary fa enc hcu)
    apply Channels.diamondNormLE_conjMap_sub_conjMap_of_le
    · rw [Channels.norm_toOp, norm_unitary_mul hu]
      exact norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (port_isometry fa enc))
        (norm_le_one_of_isometry (withAncillas_isometry hJ))
    · rw [Channels.norm_toOp]
      exact norm_mul_le_of_norm_le_one (norm_mul_le_of_norm_le_one
        (norm_le_one_of_isometry (port_isometry fa enc)) (norm_le_one_of_isometry (withAncillas_isometry hP)))
        (norm_le_one_of_mem_unitaryGroup hU)
    · rw [Channels.norm_toOp]
      apply fast_error S hs hk b X fa enc
      let G := words b X f enc
      change ‖(clean c P J).evalW (forwardWords G) * withAncillas J - withAncillas P * U‖ ≤ _
      rw [clean, evalW_ampC (K₁ := C.K₁+C.K₂) (K₂ := 0) (forwardWords G)
        (attenuate c) (withAncillas J) (withAncillas P), attenuate_eval]
      exact clean_isometry_error (WCirc.evalW_mem_unitaryGroup G hc) hJ hP hU hη

end Raw
end LinearQuerySynthesis.RandomSubcubic.ProjectedAddress
