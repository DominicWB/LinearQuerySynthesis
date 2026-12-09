import LinearQuerySynthesis.RandomSubcubic.GateBank

/-! # The actual tested block is a product P Q Y
Restrict to the active qubit sector, take the internal columns of the
incoming unitary, and then project to the first s rows. This gives the
contraction and coisometry needed by the Haar/design argument. Unitaries
on the active sector keep their original scalar phases. -/
namespace LinearQuerySynthesis.RandomSubcubic.GateFactor
noncomputable section
open Matrix Elem OracleRecords GateBank
open scoped Matrix Matrix.Norms.L2Operator

variable {k s : ℕ} {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def proj (f : Fin s → A) : Matrix (Fin s) A ℂ :=
  Matrix.of fun i j => if f i = j then 1 else 0

theorem proj_mul (f : Fin s → A) {T : Type} (H : Matrix A T ℂ) (i : Fin s) (j : T) :
    (proj f * H) i j = H (f i) j := by
  simp [proj, Matrix.mul_apply, ite_mul]

theorem proj_coisometry {f : Fin s → A} (hf : Function.Injective f) :
    proj f * (proj f)ᴴ = 1 := by
  ext i j
  rw [proj_mul]
  by_cases hij : i = j
  · subst j; simp [proj, Matrix.conjTranspose_apply]
  · have he : f j ≠ f i := fun h => hij (hf h).symm
    simp [proj, Matrix.conjTranspose_apply,hij,he]

def input (e : Fin k ⊕ Fin s ≃ A ⊕ B) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) :
    Matrix A (Fin s) ℂ :=
  V.submatrix (fun a => e.symm (.inl a)) Sum.inr

omit [Fintype B] [DecidableEq B] in
theorem input_contract (e : Fin k ⊕ Fin s ≃ A ⊕ B) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (h : ‖V‖ ≤ 1) : ‖input e V‖ ≤ 1 :=
  (norm_submatrix_le _ (e.symm.injective.comp Sum.inl_injective) Sum.inr_injective).trans h

/-- No norm estimates occur in this identity: the actual internal block is
exactly the product tested by the Haar/design concentration proof. -/
theorem blockFactor (e : Fin k ⊕ Fin s ≃ A ⊕ B) (π : Equiv.Perm (Fin k ⊕ Fin s))
    (f : Fin s → A) (hrow : ∀ i, e (π (.inr i)) = .inl (f i))
    (Q : Matrix A A ℂ) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) :
    blkD ((permMat π⁻¹ * (UndoBasis.active (B := B) Q).submatrix e e) * V) =
      proj f * Q * input e V := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  change (permMat π⁻¹ * ((UndoBasis.active (B := B) Q).submatrix e e * V)) (.inr i) (.inr j) = _
  rw [permMat_mul_apply, inv_inv, proj_mul]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, hrow]
  rw [← e.symm.sum_comp (fun x => UndoBasis.active (B := B) Q (.inl (f i)) (e x) * V x (.inr j)),
    Fintype.sum_sum_type]
  simp [input, UndoBasis.active]

theorem word_active {m d t : ℕ} (e : Fin d ≃ St (Fin m) ⊕ Fin t) (gs : List (EG (Fin m))) :
    UndoBasis.eval (GateRows.physical e) gs =
      (UndoBasis.active (B := Fin t) (UndoBasis.eval EG.mat gs)).submatrix e e := by
  induction gs with
  | nil => simp [UndoBasis.eval, UndoBasis.active, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  | cons g gs ih =>
    simp only [UndoBasis.eval, ih, GateRows.physical, Matrix.submatrix_mul_equiv]
    congr 1
    simp [UndoBasis.active, Matrix.fromBlocks_multiply]

theorem layout_inl {d m : ℕ} (hd : 2^m ≤ d) (idx : Fin d) (j : Fin (2^m))
    (h : idx.val = j.val) :
    GateRows.layout m hd idx = Sum.inl ((wordEquiv m).symm j) := by
  have he : (finCongr (show d = 2^m + (d-2^m) by omega)) idx =
      j.castAdd (d-2^m) := Fin.ext h
  simp [GateRows.layout, he]

variable {C : Config}

def front (C : Config) (i : ℕ) := frontPerm (dim C i) (C.drop (i+1))

def activeLayout (C : Config) (i : ℕ) := finSumFinEquiv.trans (loc C i)

def embed (C : Config) (i : ℕ) (hs : C.drop (i+1) ≤ 2^(wires C i))
    (j : Fin (C.drop (i+1))) : St (Fin (wires C i)) :=
  (wordEquiv _).symm (j.castLE hs)

theorem embed_inj (i : ℕ) (hs : C.drop (i+1) ≤ 2^(wires C i)) :
    Function.Injective (embed C i hs) := by
  intro a b hab
  apply Fin.ext
  exact congrArg (fun a : Fin (2^wires C i) => a.val) ((wordEquiv _).symm.injective hab)

theorem actual_target (length : ℕ → ℕ) (i : ℕ) (hs : C.drop (i+1) ≤ 2^(wires C i))
    (w : Code C) (V : Matrix (Split C i) (Split C i) ℂ) :
    blkD (mixer length (front C) i w * V) =
      proj (embed C i hs) * UndoBasis.eval EG.mat (gates C length i w) * input (activeLayout C i) V := by
  unfold mixer matrix
  rw [word_active]
  change blkD ((permMat (front C i)⁻¹ *
    (UndoBasis.active (B := Fin _) (UndoBasis.eval EG.mat (gates C length i w))).submatrix
      (activeLayout C i) (activeLayout C i)) * V) = _
  apply blockFactor
  intro j
  have hd : 2^wires C i ≤ dim C (i+1) :=
    (Nat.le_log2 (Nat.ne_of_gt (dimR_pos C.drop C.positive (i+1)))).mp le_rfl
  exact layout_inl hd _ _ (frontPerm_internal _ _ j)

/-- Put the active words on the literal `Fin q` indices used by HaarMatrix. -/
theorem reindexFactor {q : ℕ} (u : Fin q ≃ A) (f : Fin s → A)
    (Q : Matrix A A ℂ) (Y : Matrix A (Fin s) ℂ) :
    proj f * Q * Y = proj (fun x => u.symm (f x)) * Q.submatrix u u * Y.submatrix u id := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_assoc, proj_mul, proj_mul]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq]
  exact (u.sum_comp (fun a => Q (f i) a * Y a j)).symm

theorem actual_target_fin (length : ℕ → ℕ) (i : ℕ) (hs : C.drop (i+1) ≤ 2^(wires C i))
    (w : Code C) (V : Matrix (Split C i) (Split C i) ℂ) :
    let u := (wordEquiv (wires C i)).symm
    blkD (mixer length (front C) i w * V) =
      proj (fun j : Fin (C.drop (i+1)) => j.castLE hs) *
        (UndoBasis.eval EG.mat (gates C length i w)).submatrix u u *
        (input (activeLayout C i) V).submatrix u id := by
  dsimp only
  rw [actual_target length i hs w V,
    reindexFactor (wordEquiv (wires C i)).symm]
  simp [embed]

theorem fin_inputs (i : ℕ) (hs : C.drop (i+1) ≤ 2^(wires C i))
    (V : Matrix (Split C i) (Split C i) ℂ) (hV : ‖V‖ ≤ 1) :
    let P := proj (fun j : Fin (C.drop (i+1)) => j.castLE hs)
    let Y := (input (activeLayout C i) V).submatrix (wordEquiv (wires C i)).symm id
    P * Pᴴ = 1 ∧ ‖Y‖ ≤ 1 := by
  refine ⟨proj_coisometry (fun a b h => Fin.ext (congrArg (fun z : Fin (2^wires C i) => z.val) h)), ?_⟩
  exact (norm_submatrix_le _ (wordEquiv _).symm.injective Function.injective_id).trans
    (input_contract _ V hV)

end
end LinearQuerySynthesis.RandomSubcubic.GateFactor
