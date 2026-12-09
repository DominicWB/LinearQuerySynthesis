import LinearQuerySynthesis.RandomSubcubic.ProjectedAddress
/-! A fresh word buffer on top of an arbitrary logical circuit. The fixed
decoder extends the selected inverse by the identity outside the data port;
in particular dirty scratch cannot feed through the corrected output port. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecursiveBuffer
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
variable {T X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {k : ℕ}
abbrev Word (k : ℕ) := Fin k → ZMod 2
def lens : BitLens (Word k × Y) k where
  get := Prod.fst
  set := fun p w => (w,p.2)
  get_set := by intros; rfl
  set_get := by intros; rfl
  set_set := by intros; rfl
def embed (E : Matrix Y X ℂ) (V : Matrix X X ℂ) : Matrix Y Y ℂ :=
  E * V * Eᴴ + (1-E*Eᴴ)
theorem embed_mem {E : Matrix Y X ℂ} (he : Eᴴ*E=1) {V : Matrix X X ℂ}
    (hv : V ∈ unitaryGroup X ℂ) : embed E V ∈ unitaryGroup Y ℂ := by
  have vv : V*Vᴴ=1 := by simpa [star_eq_conjTranspose] using hv.2
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
  unfold embed
  simp only [conjTranspose_add,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,
    conjTranspose_conjTranspose, Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Eᴴ E,he,Matrix.one_mul,
    ←Matrix.mul_assoc V Vᴴ,vv,Matrix.one_mul]
  abel
theorem embed_left {E : Matrix Y X ℂ} (he : Eᴴ*E=1) (V : Matrix X X ℂ) :
    Eᴴ * embed E V = V*Eᴴ := by
  simp only [embed,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,he,Matrix.one_mul,
    sub_self,add_zero]
noncomputable def inj (w : Word k) : Matrix (Word k × Y) Y ℂ := basisEmb (Prod.mk w)
theorem ctrl_inj (A : Word k → Matrix Y Y ℂ) (w : Word k) :
    ctrl A * inj w = inj w * A w := by
  ext ⟨u,i⟩ j
  rw [inj,mul_basisEmb_apply]
  by_cases h : u=w <;> simp [ctrl_apply,Matrix.mul_apply,basisEmb,h]
theorem lookup_inj (G : T → Word k × Y → Word k) (t : T) (v : Word k)
    (hg : ∀ y, G t y = v) (w : Word k) :
    permMat (lens.xorEquiv (G t)) * inj w = inj (w+v) := by
  rw [inj,permMat_mul_basisEmb]
  unfold inj
  congr 1
  funext y
  simp [BitLens.xorEquiv, BitLens.xorFun,lens,hg]
noncomputable def wrap (t : T) (E : Matrix Y X ℂ) (F : Word k → Matrix X X ℂ)
    (c : WCirc T k Y) : WCirc T k (Word k × Y) :=
  .seq (.lift (Equiv.refl _) c) (.seq (.look t lens) (.seq (.gate (ctrl fun w => embed E (F w)ᴴ))
    (.look t lens)))
omit [DecidableEq X] in
theorem queries (t : T) (E : Matrix Y X ℂ) (F : Word k → Matrix X X ℂ) (c : WCirc T k Y) :
    (wrap t E F c).queries = c.queries+2 := by simp [wrap,WCirc.queries]
theorem unitary (t : T) {E : Matrix Y X ℂ} (he : Eᴴ*E=1) {F : Word k → Matrix X X ℂ}
    (hf : ∀ w,F w ∈ unitaryGroup X ℂ) {c : WCirc T k Y} (hc : c.IsUnitary) :
    (wrap t E F c).IsUnitary := by
  refine ⟨WCirc.isUnitary_lift _ hc,trivial,ctrl_mem_unitaryGroup (fun w => embed_mem he ?_),trivial⟩
  rw [←star_eq_conjTranspose]; exact Unitary.star_mem (hf w)
omit [DecidableEq X] in
theorem tags {t : T} {P : T → Prop} (ht : P t) (E : Matrix Y X ℂ)
    (F : Word k → Matrix X X ℂ) {c : WCirc T k Y} (hc : c.TagsIn P) :
    (wrap t E F c).TagsIn P := ⟨WCirc.tagsIn_lift _ hc,ht,trivial,ht⟩
omit [DecidableEq X] in
theorem action (t : T) (E : Matrix Y X ℂ) (F : Word k → Matrix X X ℂ) (c : WCirc T k Y)
    (G : T → Word k × Y → Word k) (w : Word k) (hg : ∀ y, G t y = w) :
    (wrap t E F c).evalW G * inj (Y:=Y) (0:Word k) = inj (Y:=Y) (0:Word k) * embed E (F w)ᴴ * c.evalW (fun t y => G t (0,y)) := by
  have hl : (WCirc.lift (Equiv.refl (Word k × Y)) c).evalW G * inj (Y:=Y) (0:Word k) =
      inj (Y:=Y) (0:Word k) * c.evalW (fun t y => G t (0,y)) := by
    rw [WCirc.evalW_lift]
    exact ctrl_inj (fun s => c.evalW (fun t y => G t (s,y))) 0
  have h1 := lookup_inj G t w hg 0
  have h2 := lookup_inj G t w hg w
  have hw : w+w=0 := by simpa using word_add_add_self (0 : Word k) w
  simp only [zero_add] at h1
  rw [hw] at h2
  simp only [wrap, WCirc.evalW, Matrix.mul_assoc, hl, ←Matrix.mul_assoc _ (inj (Y:=Y) (0:Word k)), h1,
    ctrl_inj, Matrix.mul_assoc, ←Matrix.mul_assoc _ (inj w),h2]

theorem block (t : T) {E : Matrix Y X ℂ} (he : Eᴴ*E=1) (F : Word k → Matrix X X ℂ)
    (c : WCirc T k Y) (G : T → Word k × Y → Word k) (w : Word k) (hg : ∀ y,G t y=w) :
    (inj (Y:=Y) (0:Word k) * E)ᴴ * (wrap t E F c).evalW G * (inj (Y:=Y) (0:Word k) * E) =
      (F w)ᴴ * (Eᴴ * c.evalW (fun t y => G t (0,y)) * E) := by
  have hi : (inj (Y:=Y) (0 : Word k))ᴴ * inj (Y:=Y) (0:Word k) = 1 := basisEmb_isometry (fun _ _ h => congrArg Prod.snd h)
  rw [conjTranspose_mul, Matrix.mul_assoc, ←Matrix.mul_assoc _ (inj (Y:=Y) (0:Word k)) E,
    action t E F c G w hg]
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc (inj (Y:=Y) (0:Word k))ᴴ (inj (Y:=Y) (0:Word k)),hi,Matrix.one_mul,
    ←Matrix.mul_assoc Eᴴ (embed E (F w)ᴴ),embed_left he]
end LinearQuerySynthesis.RandomSubcubic.RecursiveBuffer
