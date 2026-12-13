/-
* `idealU E`: the product of the one-qubit gates `RefP.uJ E j` (a Hadamard and the exact phase) on
  the `E` reference qubits; `idealV`: this unitary on the reference wires of the level wires
  `WR ⊕ (WP ⊕ QA r L)`, the identity on every other wire.
* `idealF_mul_dE`: on the wires of one grid transform the ideal preparation of clean wires is
  the lifted phase-gradient reference `RefP.refG`; `kick_impl_ideal`, `bgQft_impl_ideal`,
  `bgQft_adj_impl_ideal`: the cores of the grid transforms are exact on the ideal reference.
* **`prefX_ideal_err`**: the preparation `prefX` of the shared reference is within
  `e_*·8·2^{-r}` of the ideal preparation on the clean codes of the level wires
  (`RefP.prepW_impl` transported to the level wires).
-/
import LinearQuerySynthesis.Consistency.RefTwiceLiftM

/-! # Appendix H.2: the ideal preparation of the phase reference, and the shared preparation within e_*·8·2^{-r} of it -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RefTwice

open Matrix SLC Elem RS

/-! ### The ideal preparation -/

section IdealU

/-- **The ideal preparation of the `E` reference qubits**: the one-qubit gate `RefP.uJ E j` on
qubit `j`. -/
noncomputable def idealU (E : ℕ) : Matrix (St (Fin E)) (St (Fin E)) ℂ :=
  prodWires (fun j : Fin E => RefP.uJ E j) (List.finRange E)

theorem prodWires_mem_unitaryGroup {W : Type*} [DecidableEq W] [Fintype W]
    {g : W → Matrix (ZMod 2) (ZMod 2) ℂ} (hg : ∀ i, g i ∈ unitaryGroup (ZMod 2) ℂ) :
    ∀ l : List W, prodWires g l ∈ unitaryGroup (St W) ℂ
  | [] => Submonoid.one_mem _
  | i :: l => Submonoid.mul_mem _ (prodWires_mem_unitaryGroup hg l) (onWire_mem_unitaryGroup (hg i))

theorem idealU_mem (E : ℕ) : idealU E ∈ unitaryGroup (St (Fin E)) ℂ :=
  prodWires_mem_unitaryGroup (g := fun j : Fin E => RefP.uJ E j) (fun j => RefP.uJ_mem E j) _

/-- The identity encoding of the basis states of the wires `A`. -/
def idEnc (A : Type*) : Elem.Enc (Elem.St A) A := ⟨id, id, fun _ => rfl⟩

theorem idEnc_emb (A : Type*) [Fintype A] [DecidableEq A] : (idEnc A).emb = 1 := by
  ext x y
  by_cases h : x = y <;> simp [Enc.emb, basisEmb, idEnc, Matrix.one_apply, h]

theorem idEnc_impl {A : Type*} [Fintype A] [DecidableEq A] (M : Matrix (St A) (St A) ℂ) :
    Impl (idEnc A) M M 0 := Impl.of_eq (by rw [idEnc_emb, Matrix.mul_one, Matrix.one_mul])

end IdealU

/-! ### On the wires of one grid transform -/

section Gadget

variable (X : Type*) [Fintype X] [DecidableEq X] (E r : ℕ)

/-- The reference wires among the wires of a grid transform. -/
def ρf : Fin E ↪ RefP.Wf X E r :=
  ⟨fun j => .inl (.inl (RefP.refW j)), fun a b h => by
    have h1 : (RefP.refW (X := X) a) = RefP.refW b := Sum.inl_injective (Sum.inl_injective h)
    have h2 := Sum.inr_injective h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)⟩

/-- **The ideal preparation on the wires of a grid transform.** -/
noncomputable abbrev idealF : Matrix (St (RefP.Wf X E r)) (St (RefP.Wf X E r)) ℂ :=
  liftM (ρf X E r) (idealU E)

theorem idealF_mem : idealF X E r ∈ unitaryGroup (St (RefP.Wf X E r)) ℂ :=
  liftM_mem_unitaryGroup _ (idealU_mem E)

/-- **The ideal preparation acts on the reference bits as the product of the qubit gates.** -/
theorem idealF_impl :
    Impl (RefP.bE X E r) (idealF X E r) ((1 : Matrix (St X) (St X) ℂ) ⊗ₖ idealU E) 0 := by
  have h := Impl.subM (Equiv.prodComm (St X) (St (Fin E))) (ρf X E r) (EZ := idEnc (Fin E))
    (E := RefP.bE X E r) 0 0 (fun q j => ?_) (fun q q' hqq w hw => ?_) (idEnc_impl (idealU E))
  · have e : ((idealU E ⊗ₖ (1 : Matrix (St X) (St X) ℂ)).submatrix
        (Equiv.prodComm (St X) (St (Fin E))) (Equiv.prodComm (St X) (St (Fin E)))) =
        (1 : Matrix (St X) (St X) ℂ) ⊗ₖ idealU E := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp [Matrix.kroneckerMap_apply, mul_comm]
    rwa [e] at h
  · show RefP.refBits E q.2 _ = q.2 j
    unfold RefP.refBits
    rw [dite_eq_left j.2]
  · have hq : q.1 = q'.1 := hqq
    rcases w with ((v | k) | i) | k
    · show q.1 v = q'.1 v
      rw [hq]
    · by_cases hk : (k : ℕ) < E
      · exact absurd ⟨⟨k, hk⟩, rfl⟩ hw
      · show RefP.refBits E q.2 k = RefP.refBits E q'.2 k
        unfold RefP.refBits
        rw [dite_eq_right hk, dite_eq_right hk]
    · rfl
    · rfl

/-- **The ideal preparation of clean wires is the lifted phase-gradient reference.** -/
theorem idealF_mul_dE : idealF X E r * (RefP.dE X E r).emb = RefP.refG X E r := by
  have h := idealF_impl X E r
  unfold Impl at h
  have h0 := sub_eq_zero.1 (norm_le_zero_iff.1 h)
  have hd : (RefP.bE X E r).emb * basisEmb (fun x : St X => (x, (0 : St (Fin E)))) =
      (RefP.dE X E r).emb := by
    rw [Enc.emb, Enc.emb, Elem.basisEmb_mul_basisEmb]
    congr 1; funext x
    show Sum.elim (Sum.elim (Sum.elim x (RefP.refBits E 0)) 0) 0 =
      Sum.elim (Sum.elim (Sum.elim x 0) 0) 0
    congr 3
    funext k; unfold RefP.refBits; split_ifs <;> rfl
  rw [← hd, ← Matrix.mul_assoc, h0, Matrix.mul_assoc]
  exact RefP.prep_state

variable {X E r}

/-- **A circuit through which the reference passes is exact on the ideal reference**: its lift,
conjugated by the ideal preparation, implements its action on clean wires with error `0`. -/
theorem kick_impl_ideal {c : ECirc (GradG.Xg X E)} {C' : Matrix (St X) (St X) ℂ}
    (h : GridQ.Kick E c C') :
    Impl (RefP.dE X E r) ((idealF X E r)ᴴ * (RefP.liftC (r := r) c).eval * idealF X E r) C' 0 := by
  have hk : (RefP.liftC (r := r) c).eval * RefP.refG X E r = RefP.refG X E r * C' := by
    unfold GridQ.Kick at h
    rw [RefP.refG, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, RefP.liftC_mul,
      Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  refine Impl.of_eq ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, idealF_mul_dE, hk, ← idealF_mul_dE,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, conj_mul_self (idealF_mem X E r), Matrix.one_mul]

end Gadget

section Grid

variable (L m r : ℕ)

/-- **The core of the grid transform is exact on the ideal reference.** -/
theorem bgQft_impl_ideal :
    Impl ((RefP.dE (GridQ.GW L m) (estar L) r).comp (GridQ.bgEnc L m))
      ((idealF (GridQ.GW L m) (estar L) r)ᴴ * (RefP.liftC (r := r) (GridQ.bgQft L m)).eval *
        idealF (GridQ.GW L m) (estar L) r)
      (Bin.fourierMat (L := L) (nR := m)) 0 :=
  Impl.comp_exact (kick_impl_ideal (GridQ.kick_qftP (GridQ.bgLists_nodup L m)
    (GridQ.bgLists_length_le L m))) (GridQ.fourM_bgrid L m)

/-- The conjugated core is unitary. -/
theorem conjCore_mem :
    (idealF (GridQ.GW L m) (estar L) r)ᴴ * (RefP.liftC (r := r) (GridQ.bgQft L m)).eval *
      idealF (GridQ.GW L m) (estar L) r ∈ unitaryGroup _ ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (conj_mem (idealF_mem _ _ _))
    (ECirc.eval_mem_unitaryGroup _)) (idealF_mem _ _ _)

/-- **The inverse core of the grid transform is exact on the ideal reference.** -/
theorem bgQft_adj_impl_ideal :
    Impl ((RefP.dE (GridQ.GW L m) (estar L) r).comp (GridQ.bgEnc L m))
      ((idealF (GridQ.GW L m) (estar L) r)ᴴ * ((RefP.liftC (r := r) (GridQ.bgQft L m)).eval)ᴴ *
        idealF (GridQ.GW L m) (estar L) r)
      (Bin.fourierMat (L := L) (nR := m))ᴴ 0 := by
  have h := Impl.adj (bgQft_impl_ideal L m r) (conjCore_mem L m r) Bin.fourierMat_mem_unitaryGroup
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc] at h

end Grid

/-! ### On the level wires -/

section Level

variable (r L : ℕ) (WR WP : Type*) [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP]

/-- The reference wires among the level wires. -/
def ρX : Fin (estar L) ↪ WR ⊕ (WP ⊕ QA r L) :=
  ⟨fun j => .inr (.inr (.inl (.inl ⟨j, by have := j.isLt; unfold GradG.gW; omega⟩))),
    fun a b h => by
      have h1 := Sum.inl_injective (Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h)))
      exact Fin.ext (by simpa using congrArg Fin.val h1)⟩

/-- **The ideal preparation of the shared reference on the level wires.** -/
noncomputable abbrev idealV : Matrix (St (WR ⊕ (WP ⊕ QA r L))) (St (WR ⊕ (WP ⊕ QA r L))) ℂ :=
  liftM (ρX r L WR WP) (idealU (estar L))

theorem idealV_mem : idealV r L WR WP ∈ unitaryGroup (St (WR ⊕ (WP ⊕ QA r L))) ℂ :=
  liftM_mem_unitaryGroup _ (idealU_mem _)

/-- **The ideal preparation acts on the wires of the reference only.** -/
theorem idealV_localOn : RefC.LocalOn (qaS WR WP (QA r L)) (idealV r L WR WP) :=
  (liftM_localOn (ρX r L WR WP) (idealU (estar L))).mono fun _ ⟨_, hj⟩ => ⟨_, hj.symm⟩

/-- The wires of the reference preparation (no data wires) among the level wires. -/
def ιEF : RefP.Wf Empty (estar L) r → WR ⊕ (WP ⊕ QA r L)
  | .inl (.inl (.inl x)) => x.elim
  | .inl (.inl (.inr j)) => .inr (.inr (.inl (.inl j)))
  | .inl (.inr j) => .inr (.inr (.inl (.inr j)))
  | .inr j => .inr (.inr (.inr j))

theorem ιEF_inj : Function.Injective (ιEF r L WR WP) := by
  rintro (((g | j) | j) | j) (((g' | j') | j') | j') e
  all_goals first
    | exact g.elim
    | exact g'.elim
    | (simp only [ιEF, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e; done)
    | (simp only [ιEF, Sum.inl.injEq, Sum.inr.injEq] at e; rw [e])

/-- The wires of the reference preparation among the level wires. -/
def ιE : RefP.Wf Empty (estar L) r ↪ WR ⊕ (WP ⊕ QA r L) := ⟨ιEF r L WR WP, ιEF_inj r L WR WP⟩

theorem ρf_trans_ιE : (ρf Empty (estar L) r).trans (ιE r L WR WP) = ρX r L WR WP := by
  ext j
  rfl

variable {r L WR WP}

/-- **The preparation of the shared reference is the preparation of `RefP.prepW` without data
wires**, relabelled. -/
theorem prepW_map_ιE (ab : Fin (estar L) → ℤ × ℤ) :
    ∀ l : List (Fin (estar L)), (RefP.prepW (X := Empty) r ab l).map (ιEF r L WR WP) =
      (prepQA r L ab l).map (qaE r L WR WP)
  | [] => rfl
  | j :: l => by
    have ih := prepW_map_ιE ab l
    simp only [RefP.prepW, prepQA, ECirc.map, List.map_append] at ih ⊢
    rw [ih, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro g _
    simp only [Function.comp_apply, EG.map_map]
    congr 1
    funext w
    rcases w with i | k
    · by_cases hi : (i : ℕ) < 2 * r + 4
      · simp only [Function.comp_apply, RefP.ιJ_apply, RefP.ιJf, ιJQ, dite_eq_left hi, ιEF]
        rfl
      · simp only [Function.comp_apply, RefP.ιJ_apply, RefP.ιJf, ιJQ, dite_eq_right hi, ιEF,
          RefP.refW]
        rfl
    · rfl

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The level register and the reference bits on the level wires: the code of the register, the
reference bits on the reference wires, every other wire clean. -/
def encRef (ER : Enc Y WR) : Enc (Y × St (Fin (estar L))) (WR ⊕ (WP ⊕ QA r L)) where
  enc q := Sum.elim (ER.enc q.1) (Sum.elim 0 (Sum.elim (Sum.elim (RefP.refBits (estar L) q.2) 0) 0))
  dec x := (ER.dec fun w => x (.inl w), fun k => x (ρX r L WR WP k))
  dec_enc q := by
    obtain ⟨y, b⟩ := q
    simp only [Sum.elim_inl, Prod.mk.injEq]
    refine ⟨ER.dec_enc y, ?_⟩
    funext k
    show RefP.refBits (estar L) b _ = b k
    unfold RefP.refBits
    rw [dite_eq_left k.2]

/-- **The preparation error of the shared reference on the level wires**: on the clean codes of
the level, the preparation `prefX` is within `e_*·8·2^{-r}` of the ideal preparation. -/
theorem prefX_ideal_err [Nonempty Y] (ER : Enc Y WR) {ab : Fin (estar L) → ℤ × ℤ}
    (hab : RefP.CoefOK r (estar L) ab) :
    ‖(prefX r L ab WR WP).eval * (encPool ER (WP ⊕ QA r L)).emb -
        idealV r L WR WP * (encPool ER (WP ⊕ QA r L)).emb‖ ≤ estar L * (8 * (1 / 2 ^ r)) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  set e : Y × St (Fin (estar L)) ≃ (St Empty × St (Fin (estar L))) × Y :=
    ⟨fun q => ((0, q.2), q.1), fun p => (p.2, p.1.2), fun q => rfl, fun p => by
      obtain ⟨⟨u, b⟩, y⟩ := p
      simp only [Prod.mk.injEq, and_true]
      exact Subsingleton.elim _ _⟩ with he
  have h1 : ∀ (q : Y × St (Fin (estar L))) (w : RefP.Wf Empty (estar L) r),
      (encRef (r := r) (WP := WP) ER).enc q (ιE r L WR WP w) =
        (RefP.bE Empty (estar L) r).enc (e q).1 w := by
    intro q w
    rcases w with ((v | k) | i) | k
    · exact v.elim
    · rfl
    · rfl
    · rfl
  have h2 : ∀ q q' : Y × St (Fin (estar L)), (e q).2 = (e q').2 → ∀ w,
      w ∉ Set.range (ιE r L WR WP) → (encRef (r := r) (WP := WP) ER).enc q w =
        (encRef (r := r) (WP := WP) ER).enc q' w := by
    intro q q' hqq w hw
    have hq : q.1 = q'.1 := hqq
    rcases w with w | p | (k | i) | k
    · show ER.enc q.1 w = ER.enc q'.1 w
      rw [hq]
    · rfl
    · exact absurd ⟨.inl (.inl (.inr k)), rfl⟩ hw
    · exact absurd ⟨.inl (.inr i), rfl⟩ hw
    · exact absurd ⟨.inr k, rfl⟩ hw
  -- the preparation, through `RefP.prepW_impl`
  have hA := Impl.sub e (ιE r L WR WP) (EZ := RefP.bE Empty (estar L) r)
    (E := encRef (r := r) (WP := WP) ER) 0 y₀ h1 h2
    (RefP.prepW_impl (X := Empty) hab (List.finRange (estar L)) (List.nodup_finRange _))
  have hmap : (RefP.prepW (X := Empty) r ab (List.finRange (estar L))).map (ιE r L WR WP) =
      prefX r L ab WR WP := prepW_map_ιE ab _
  rw [hmap, List.length_finRange] at hA
  -- the ideal preparation, exactly
  have hB := Impl.subM e (ιE r L WR WP) (EZ := RefP.bE Empty (estar L) r)
    (E := encRef (r := r) (WP := WP) ER) 0 y₀ h1 h2 (idealF_impl Empty (estar L) r)
  rw [liftM_trans, ρf_trans_ιE] at hB
  unfold Impl at hA hB
  have hB0 := sub_eq_zero.1 (norm_le_zero_iff.1 hB)
  have hK : ‖(basisEmb (fun y : Y => (y, (0 : St (Fin (estar L))))) :
      Matrix (Y × St (Fin (estar L))) Y ℂ)‖ ≤ 1 :=
    norm_basisEmb_le (fun y y' h => congrArg Prod.fst h)
  have hd : (encRef (r := r) (WP := WP) ER).emb *
      basisEmb (fun y : Y => (y, (0 : St (Fin (estar L))))) =
        (encPool ER (WP ⊕ QA r L)).emb := by
    rw [Enc.emb, Enc.emb, Elem.basisEmb_mul_basisEmb]
    congr 1; funext y
    show Sum.elim (ER.enc y) (Sum.elim 0 (Sum.elim (Sum.elim (RefP.refBits (estar L) 0) 0) 0)) =
      Sum.elim (ER.enc y) 0
    funext w
    rcases w with w | p | (k | i) | k
    · rfl
    · rfl
    · show RefP.refBits (estar L) 0 k = 0
      unfold RefP.refBits; split_ifs <;> rfl
    · rfl
    · rfl
  rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul, hB0]
  calc _ ≤ ‖(prefX r L ab WR WP).eval * (encRef (r := r) (WP := WP) ER).emb -
          (encRef (r := r) (WP := WP) ER).emb * _‖ *
        ‖(basisEmb (fun y : Y => (y, (0 : St (Fin (estar L))))) :
          Matrix (Y × St (Fin (estar L))) Y ℂ)‖ := norm_mul_le' _ _
    _ ≤ estar L * (8 * (1 / 2 ^ r)) * 1 := mul_le_mul hA hK (norm_nonneg _) (by positivity)
    _ = estar L * (8 * (1 / 2 ^ r)) := mul_one _

end Level

end RefTwice

end Refined

end LinearQuerySynthesis
