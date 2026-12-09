/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Layer

/-!
# Compiling elementary word circuits to Boolean queries

An elementary word circuit on the wires `W` (gates and word lookups into `K` wires) is compiled to
an elementary circuit with Boolean queries on the wires `CW W K A = W ⊕ ((Fin K ⊕ A) ⊕ Unit)`:
the register, a `K`-bit word buffer, the address wires `A` and the response qubit. A lookup into
the wires `tgt` becomes: exchange the target wires with the clean buffer (three CNOTs
per wire), a reversible circuit `conv` writing the address `α x` of the register state `x` on the
wires `A` (`ConvSpec conv α`), Hadamards on the buffer, `X` then `H` on the response, **one
Boolean query** of `(buffer, (A, register))`, and the inverses.

* `phiE`: the basis states of `CW W K A` as `((buffer, (A, register)), response)`.
* `eval_hBuf`, `eval_respIn`, `eval_respOut`, `eval_query`: the Hadamards on the buffer, the
  response gates and the query are `lookupIn`, `lookupOut` and `bitOracle` of `OracleCircuit.lean`
  in these coordinates.
* `siteRC_clean`: the address preparation on the clean buffer, address wires and response.
* **`site_cleanE`**: for an oracle `wordFn g` (the parity of a word `g(a, x)` under the buffer),
  one compiled site acts on the clean wires exactly as the lookup of the words `g(α x, x)`.
* `ecompile`, **`ecompile_correct`**: the compiled circuit acts on the clean wires exactly as the
  elementary word circuit; `looks_ecompile` (one query per lookup), `gates_ecompile_le`;
  `Enc.clean`, `ecompile_impl`: with `WImpl.bound'`, the compiled circuit implements the word
  circuit through the clean encoding.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Elem

open Matrix

variable {W : Type*} [DecidableEq W] [Fintype W] {K : ℕ} {A : Type*} [DecidableEq A] [Fintype A]

/-- **The wires of the compiled circuit**: the register, the word buffer, the address wires and the
response. -/
abbrev CW (W : Type*) (K : ℕ) (A : Type*) := W ⊕ ((Fin K ⊕ A) ⊕ Unit)

/-- The buffer wire `k`. -/
def bufW (K : ℕ) (A : Type*) (k : Fin K) : CW W K A := Sum.inr (Sum.inl (Sum.inl k))

/-- The address wire `a`. -/
def auxW (K : ℕ) (a : A) : CW W K A := Sum.inr (Sum.inl (Sum.inr a))

/-- The response wire. -/
def respW (W : Type*) (K : ℕ) (A : Type*) : CW W K A := Sum.inr (Sum.inr ())

/-- The address of a basis state: the buffer, the address wires and the register. -/
def addrOf (x : St (CW W K A)) : (Fin K → ZMod 2) × (St A × St W) :=
  (fun k => x (bufW K A k), (fun a => x (auxW K a), fun w => x (Sum.inl w)))

/-- **The basis states of the compiled wires** as `((buffer, (address, register)), response)`. -/
def phiE : St (CW W K A) ≃ ((Fin K → ZMod 2) × (St A × St W)) × ZMod 2 where
  toFun x := (addrOf x, x (respW W K A))
  invFun p := fun w => match w with
    | Sum.inl w => p.1.2.2 w
    | Sum.inr (Sum.inl (Sum.inl k)) => p.1.1 k
    | Sum.inr (Sum.inl (Sum.inr a)) => p.1.2.1 a
    | Sum.inr (Sum.inr _) => p.2
  left_inv x := by
    funext w
    rcases w with w | (k | a) | u
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv p := rfl

@[simp] theorem phiE_apply (x : St (CW W K A)) : phiE x = (addrOf x, x (respW W K A)) := rfl

/-- The clean buffer, address wires and response. -/
def cleanSt (x : St W) : St (CW W K A) := phiE.symm ((0, (0, x)), 0)

theorem cleanSt_injective : Function.Injective (cleanSt (W := W) (K := K) (A := A)) := by
  intro x y h
  have := congrArg (fun z => (phiE z).1.2.2) h
  simpa [cleanSt] using this

theorem cleanSt_eq (x : St W) : (cleanSt x : St (CW W K A)) = (sumSt W _).symm (x, 0) := by
  funext w
  rcases w with w | (k | a) | u
  · rfl
  · rfl
  · rfl
  · rfl

/-- The clean embedding. -/
def cleanE : Matrix (St (CW W K A)) (St W) ℂ := basisEmb cleanSt

theorem eq_iff_phiE (x y : St (CW W K A)) : x = y ↔ phiE x = phiE y := phiE.injective.eq_iff.symm

/-! ### Basis embeddings -/

theorem submatrix_equiv_mul_basisEmb {S S' X : Type*} [Fintype S] [Fintype S'] [DecidableEq S]
    [DecidableEq S'] [DecidableEq X] (N : Matrix S S ℂ) (e : S' ≃ S) (v : X → S) :
    N.submatrix e e * basisEmb (fun x => e.symm (v x)) = (N * basisEmb v).submatrix e id := by
  ext p x
  simp only [Matrix.mul_apply, submatrix_apply, basisEmb, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, id]
  rw [Finset.sum_eq_single (e.symm (v x)), Finset.sum_eq_single (v x)]
  · simp
  · intro q _ hq; simp [hq]
  · simp
  · intro q _ hq; simp [hq]
  · simp

theorem basisEmb_submatrix_equiv {S S' X : Type*} [DecidableEq S] [DecidableEq S']
    (e : S' ≃ S) (v : X → S) :
    (basisEmb v : Matrix S X ℂ).submatrix e id = basisEmb (fun x => e.symm (v x)) := by
  ext p x
  simp only [submatrix_apply, basisEmb, Matrix.of_apply, id, Equiv.eq_symm_apply]

theorem kron_one_mul_basisEmb_pair {B : Type*} [Fintype B] [DecidableEq B] {S : Type*} [Fintype S]
    [DecidableEq S] (M : Matrix S S ℂ) (z : B) :
    (M ⊗ₖ (1 : Matrix B B ℂ)) * basisEmb (fun x => (x, z)) = basisEmb (fun x => (x, z)) * M := by
  ext ⟨a, c⟩ x
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (x, z), Finset.sum_eq_single a]
  · by_cases h : c = z <;> simp [basisEmb, kroneckerMap_apply, one_apply, h]
  all_goals first
    | (intro q _ hq; simp [basisEmb, hq, Ne.symm hq])
    | simp

/-- **A gate on the register** commutes with the clean embedding. -/
theorem mat_map_inl_mul_cleanE (e : EG W) :
    (e.map (Sum.inl : W → CW W K A)).mat * cleanE = cleanE * e.mat := by
  have hc : (cleanE : Matrix (St (CW W K A)) (St W) ℂ) =
      basisEmb fun x => (sumSt W _).symm (x, (0 : St ((Fin K ⊕ A) ⊕ Unit))) := by
    unfold cleanE; congr 1; funext x; exact cleanSt_eq x
  rw [EG.mat_map_inl, hc, submatrix_equiv_mul_basisEmb, kron_one_mul_basisEmb_pair,
    Matrix.submatrix_mul _ _ _ (id : St W → St W) _ Function.bijective_id, submatrix_id_id,
    basisEmb_submatrix_equiv]

/-! ### The gates of a site in the coordinates `phiE` -/

/-- The wires of the buffer. -/
def bufList (W : Type*) (K : ℕ) (A : Type*) : List (CW W K A) := List.ofFn (bufW K A)

theorem bufList_nodup : (bufList W K A).Nodup := by
  refine List.nodup_ofFn.2 fun k k' h => ?_
  simpa [bufW] using h

theorem mem_bufList_iff (w : CW W K A) : w ∈ bufList W K A ↔ ∃ k, bufW K A k = w := by
  simp [bufList, List.mem_ofFn]

/-- The Hadamards on the buffer. -/
def hBuf (W : Type*) (K : ℕ) (A : Type*) : ECirc (CW W K A) := hLayer (bufList W K A)

theorem blockDiag_hadamard_apply {X : Type*} [Fintype X] [DecidableEq X]
    (p q : (Fin K → ZMod 2) × X) :
    (blockDiagonal fun _ : X => hadamard K) p q = if p.2 = q.2 then hadamard K p.1 q.1 else 0 := by
  rw [blockDiagonal_apply]

/-- **The Hadamards on the buffer** are `H^{⊗K}` on the buffer. -/
theorem eval_hBuf : (hBuf W K A).eval =
    (liftR (blockDiagonal fun _ : St A × St W => hadamard K)).submatrix phiE phiE := by
  ext x y
  rw [hBuf, eval_hLayer, prodWires_apply _ _ bufList_nodup, submatrix_apply]
  simp only [liftR, Matrix.of_apply, phiE_apply, blockDiag_hadamard_apply, hadamard_apply_prod]
  have hprod : List.prod ((bufList W K A).map fun i => matH (x i) (y i)) =
      ∏ k, matH (x (bufW K A k)) (y (bufW K A k)) := by
    simp [bufList, List.map_ofFn, List.prod_ofFn, Function.comp_def]
  rw [hprod]
  have hcond : (∀ w, w ∉ bufList W K A → x w = y w) ↔
      (x (respW W K A) = y (respW W K A) ∧ (addrOf x).2 = (addrOf y).2) := by
    constructor
    · intro h
      refine ⟨h _ ?_, ?_⟩
      · rw [mem_bufList_iff]; rintro ⟨k, hk⟩; simp [bufW, respW] at hk
      · simp only [addrOf, Prod.mk.injEq]
        refine ⟨funext fun a => h _ ?_, funext fun w => h _ ?_⟩
        · rw [mem_bufList_iff]; rintro ⟨k, hk⟩; simp [bufW, auxW] at hk
        · rw [mem_bufList_iff]; rintro ⟨k, hk⟩; simp [bufW] at hk
    · rintro ⟨h1, h2⟩ w hw
      simp only [addrOf, Prod.mk.injEq] at h2
      rcases w with w | (k | a) | u
      · exact congrFun h2.2 w
      · exact absurd ((mem_bufList_iff _).2 ⟨k, rfl⟩) hw
      · exact congrFun h2.1 a
      · exact h1
  simp only [hcond]
  by_cases h1 : x (respW W K A) = y (respW W K A) <;> by_cases h2 : (addrOf x).2 = (addrOf y).2 <;>
    simp [h1, addrOf]

theorem permMat_xPerm (i : W) : permMat (xPerm i) = onWire i matX := by
  rw [xPerm, permMat_flipW]; simp only [one_ne_zero, ite_false]; rfl

theorem minusPrep_eq : minusPrep = matH * matX := by
  ext a c
  simp only [minusPrep, matH, matX, mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (c + 1)]
  · simp
  · intro d _ hd; simp [hd]
  · simp

theorem matX_conjTranspose : matXᴴ = matX := by
  rw [matX_eq, permMat_conjTranspose]
  congr 1

theorem onWire_respW_eq (g : Matrix (ZMod 2) (ZMod 2) ℂ) :
    onWire (respW W K A) g =
      (ctrl fun _ : (Fin K → ZMod 2) × (St A × St W) => g).submatrix phiE phiE := by
  ext x y
  rw [onWire_apply, submatrix_apply, ctrl_apply]
  simp only [phiE_apply]
  have hcond : (∀ w, w ≠ respW W K A → x w = y w) ↔ addrOf x = addrOf y := by
    constructor
    · intro h
      simp only [addrOf, Prod.mk.injEq]
      exact ⟨funext fun k => h _ (by simp [bufW, respW]), funext fun a => h _ (by simp [auxW, respW]),
        funext fun w => h _ (by simp [respW])⟩
    · intro h w hw
      simp only [addrOf, Prod.mk.injEq] at h
      rcases w with w | (k | a) | u
      · exact congrFun h.2.2 w
      · exact congrFun h.1 k
      · exact congrFun h.2.1 a
      · exact absurd rfl hw
  simp only [hcond]
  by_cases h : addrOf x = addrOf y <;> simp [h]

/-- The response preparation: `X`, then `H`. -/
def respIn (W : Type*) (K : ℕ) (A : Type*) : ECirc (CW W K A) :=
  xW (respW W K A) ++ [EG.H (respW W K A)]

/-- The response unpreparation: `H`, then `X`. -/
def respOut (W : Type*) (K : ℕ) (A : Type*) : ECirc (CW W K A) :=
  EG.H (respW W K A) :: xW (respW W K A)

theorem eval_respIn : (respIn W K A).eval =
    (ctrl fun _ : (Fin K → ZMod 2) × (St A × St W) => minusPrep).submatrix phiE phiE := by
  rw [respIn, ECirc.eval_append, eval_xW, ECirc.eval_singleton, EG.mat, permMat_xPerm, onWire_mul,
    ← minusPrep_eq, onWire_respW_eq]

theorem eval_respOut : (respOut W K A).eval =
    (ctrl fun _ : (Fin K → ZMod 2) × (St A × St W) => minusPrepᴴ).submatrix phiE phiE := by
  rw [respOut, ECirc.eval_cons, eval_xW, EG.mat, permMat_xPerm, onWire_mul, minusPrep_eq,
    conjTranspose_mul, matX_conjTranspose, matH_conjTranspose, onWire_respW_eq]

@[simp] theorem length_respIn : (respIn W K A).length = 7 := rfl

@[simp] theorem length_respOut : (respOut W K A).length = 7 := rfl

@[simp] theorem length_hBuf : (hBuf W K A).length = K := by
  simp [hBuf, bufList]

/-! ### The query -/

/-- The response wire as a one-wire target. -/
def respEmb (W : Type*) (K : ℕ) (A : Type*) : Fin 1 ↪ CW W K A :=
  ⟨fun _ => respW W K A, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The word of the query: the oracle bit of the address. -/
def qWord (f : (Fin K → ZMod 2) × (St A × St W) → ZMod 2) :
    Unit → St (CW W K A) → Fin 1 → ZMod 2 := fun _ x _ => f (addrOf x)

theorem addrOf_set_resp (x : St (CW W K A)) (v : Fin 1 → ZMod 2) :
    addrOf ((wireLens (respEmb W K A)).set x v) = addrOf x := by
  have h : ∀ w : CW W K A, w ≠ respW W K A → (wireLens (respEmb W K A)).set x v w = x w :=
    fun w hw => wireLens_set_of_not (fun _ h => hw h.symm) x v
  simp only [addrOf, Prod.mk.injEq]
  exact ⟨funext fun k => h _ (by simp [bufW, respW]), funext fun a => h _ (by simp [auxW, respW]),
    funext fun w => h _ (by simp [respW])⟩

/-- **The query** is the bit oracle of the address. -/
theorem permMat_query (f : (Fin K → ZMod 2) × (St A × St W) → ZMod 2) :
    permMat ((wireLens (respEmb W K A)).xorEquiv (qWord f ())) =
      (bitOracle f).submatrix phiE phiE := by
  rw [bitOracle_eq_permMat, permMat_submatrix]
  congr 1
  ext x w
  simp only [Equiv.trans_apply, BitLens.xorEquiv, Equiv.coe_fn_mk, BitLens.xorFun]
  show (wireLens (respEmb W K A)).set x _ w = phiE.symm (oracleEquiv f (phiE x)) w
  simp only [oracleEquiv, Equiv.coe_fn_mk, phiE_apply]
  by_cases hw : w = respW W K A
  · subst hw
    rw [show respW W K A = (respEmb W K A) 0 from rfl, wireLens_set_tgt]
    rfl
  · rw [wireLens_set_of_not (fun _ h => hw h.symm)]
    rcases w with w | (k | a) | u
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hw

theorem eval_query (f : (Fin K → ZMod 2) × (St A × St W) → ZMod 2) :
    EOps.eval (qWord f) [EOp.look () (respEmb W K A)] = (bitOracle f).submatrix phiE phiE := by
  simp only [EOps.eval, Matrix.one_mul]
  exact permMat_query f

/-! ### The site permutation -/

private theorem swap_id1 : ∀ p q : ZMod 2, p + (q + p) = q := by decide
private theorem swap_id2 : ∀ p q : ZMod 2, q + p + (p + (q + p)) = p := by decide

/-- Exchange two wires by three CNOTs. -/
def swapRC (a c : W) : RCirc W := [RG.CNOT a c, RG.CNOT c a, RG.CNOT a c]

theorem perm_swapRC {a c : W} (h : a ≠ c) (x : St W) :
    RCirc.perm (swapRC a c) x a = x c ∧ RCirc.perm (swapRC a c) x c = x a ∧
      ∀ w, w ≠ a → w ≠ c → RCirc.perm (swapRC a c) x w = x w := by
  simp only [swapRC, RCirc.perm_cons, RCirc.perm_nil, one_mul, Equiv.Perm.mul_apply]
  rw [RG.perm_CNOT h, RG.perm_CNOT (Ne.symm h), RG.perm_CNOT h]
  simp only [Function.update_self, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
  refine ⟨?_, ?_, fun w hwa hwc => ?_⟩
  · exact swap_id1 _ _
  · exact swap_id2 _ _
  · rw [Function.update_of_ne hwc, Function.update_of_ne hwa, Function.update_of_ne hwc]

/-- Exchange the wires of each pair. -/
def swapsRC (l : List (W × W)) : RCirc W := l.flatMap fun p => swapRC p.1 p.2

theorem length_swapsRC (l : List (W × W)) : (swapsRC l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [swapsRC, List.flatMap_cons, List.length_append, ← swapsRC, ih, List.length_cons]
    simp only [swapRC, List.length_cons, List.length_nil]
    omega

/-- **Disjoint exchanges.** -/
theorem perm_swapsRC : ∀ (l : List (W × W)), (l.map Prod.fst).Nodup → (l.map Prod.snd).Nodup →
    (∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.2) → ∀ x : St W,
      (∀ p ∈ l, RCirc.perm (swapsRC l) x p.1 = x p.2 ∧ RCirc.perm (swapsRC l) x p.2 = x p.1) ∧
      ∀ w, (∀ p ∈ l, w ≠ p.1 ∧ w ≠ p.2) → RCirc.perm (swapsRC l) x w = x w
  | [], _, _, _, x => ⟨fun p hp => by simp at hp, fun w _ => rfl⟩
  | (a, c) :: l, h1, h2, h3, x => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h1 h2
    have h3' : ∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.2 := fun p hp q hq =>
      h3 p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    have hac : a ≠ c := h3 (a, c) (by simp) (a, c) (by simp)
    have hal : ∀ p ∈ l, a ≠ p.1 ∧ a ≠ p.2 := fun p hp =>
      ⟨fun e => h1.1 p hp e.symm, h3 (a, c) (by simp) p (List.mem_cons_of_mem _ hp)⟩
    have hcl : ∀ p ∈ l, c ≠ p.1 ∧ c ≠ p.2 := fun p hp =>
      ⟨fun e => h3 p (List.mem_cons_of_mem _ hp) (a, c) (by simp) e.symm,
        fun e => h2.1 p hp e.symm⟩
    obtain ⟨s1, s2, s3⟩ := perm_swapRC hac x
    have hP : RCirc.perm (swapsRC ((a, c) :: l)) x =
        RCirc.perm (swapsRC l) (RCirc.perm (swapRC a c) x) := by
      rw [swapsRC, List.flatMap_cons, RCirc.perm_append, Equiv.Perm.mul_apply, ← swapsRC]
    obtain ⟨ih1, ih2⟩ := perm_swapsRC l h1.2 h2.2 h3' (RCirc.perm (swapRC a c) x)
    refine ⟨fun p hp => ?_, fun w hw => ?_⟩
    · rw [hP]
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨by rw [ih2 _ hal]; exact s1, by rw [ih2 _ hcl]; exact s2⟩
      · obtain ⟨i1, i2⟩ := ih1 p hp
        exact ⟨by rw [i1, s3 _ (fun e => (hal p hp).2 e.symm) (fun e => (hcl p hp).2 e.symm)],
          by rw [i2, s3 _ (fun e => (hal p hp).1 e.symm) (fun e => (hcl p hp).1 e.symm)]⟩
    · rw [hP, ih2 w (fun p hp => hw p (List.mem_cons_of_mem _ hp)),
        s3 w (hw (a, c) (by simp)).1 (hw (a, c) (by simp)).2]

/-- `X` on each wire of the list. -/
def xsRC (l : List W) : RCirc W := l.map RG.X

theorem perm_xsRC : ∀ (l : List W), l.Nodup → ∀ x : St W,
    (∀ w ∈ l, RCirc.perm (xsRC l) x w = x w + 1) ∧ ∀ w, w ∉ l → RCirc.perm (xsRC l) x w = x w
  | [], _, x => ⟨fun w hw => by simp at hw, fun w _ => rfl⟩
  | i :: l, hl, x => by
    have hi : i ∉ l := (List.nodup_cons.1 hl).1
    have hP : RCirc.perm (xsRC (i :: l)) x = RCirc.perm (xsRC l) (Function.update x i (x i + 1)) := by
      rw [xsRC, List.map_cons, RCirc.perm_cons, Equiv.Perm.mul_apply, ← xsRC, RG.perm_X]
    obtain ⟨ih1, ih2⟩ := perm_xsRC l (List.nodup_cons.1 hl).2 (Function.update x i (x i + 1))
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rw [hP]
      rcases List.mem_cons.1 hw with rfl | hw
      · rw [ih2 _ hi, Function.update_self]
      · rw [ih1 w hw, Function.update_of_ne (fun e => hi (by rw [← e]; exact hw))]
    · rw [hP, ih2 w (fun h => hw (List.mem_cons_of_mem _ h)),
        Function.update_of_ne (fun e => hw (by rw [e]; exact List.mem_cons_self))]

/-- The pairs of wires exchanged by a site: buffer wire `k` and target wire `k`. -/
def sitePairs (tgt : Fin K ↪ W) : List (CW W K A × CW W K A) :=
  List.ofFn fun k => (bufW K A k, Sum.inl (tgt k))

@[simp] theorem length_sitePairs (tgt : Fin K ↪ W) : (sitePairs (A := A) tgt).length = K := by
  simp [sitePairs]

theorem sitePairs_fst_nodup (tgt : Fin K ↪ W) :
    ((sitePairs (A := A) tgt).map Prod.fst).Nodup := by
  simp only [sitePairs, List.map_ofFn, Function.comp_def]
  exact List.nodup_ofFn.2 fun k k' h => by simpa [bufW] using h

theorem sitePairs_snd_nodup (tgt : Fin K ↪ W) :
    ((sitePairs (A := A) tgt).map Prod.snd).Nodup := by
  simp only [sitePairs, List.map_ofFn, Function.comp_def]
  exact List.nodup_ofFn.2 fun k k' h => tgt.injective (by simpa using h)

theorem sitePairs_disj (tgt : Fin K ↪ W) :
    ∀ p ∈ sitePairs (A := A) tgt, ∀ q ∈ sitePairs (A := A) tgt, p.1 ≠ q.2 := by
  intro p hp q hq
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
  obtain ⟨k', rfl⟩ := List.mem_ofFn.1 hq
  simp [bufW]

theorem mem_sitePairs {tgt : Fin K ↪ W} {p : CW W K A × CW W K A} (hp : p ∈ sitePairs tgt) :
    ∃ k, p = (bufW K A k, Sum.inl (tgt k)) := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp; exact ⟨k, rfl⟩

/-- **The exchanges on a clean state**: the target word moves to the buffer. -/
theorem swaps_clean (tgt : Fin K ↪ W) (x : St W) :
    RCirc.perm (swapsRC (sitePairs (A := A) tgt)) (cleanSt x) =
      phiE.symm ((fun k => x (tgt k), (0, (wireLens tgt).set x 0)), 0) := by
  obtain ⟨h1, h2⟩ := perm_swapsRC _ (sitePairs_fst_nodup (A := A) tgt)
    (sitePairs_snd_nodup (A := A) tgt) (sitePairs_disj tgt) (cleanSt x)
  have hmem : ∀ k, (bufW K A k, (Sum.inl (tgt k) : CW W K A)) ∈ sitePairs (A := A) tgt :=
    fun k => List.mem_ofFn.2 ⟨k, rfl⟩
  funext w
  rcases w with w | (k | a) | u
  · -- a register wire
    by_cases hw : ∃ k, tgt k = w
    · obtain ⟨k, rfl⟩ := hw
      rw [(h1 _ (hmem k)).2]
      show cleanSt x (bufW K A k) = (wireLens tgt).set x 0 (tgt k)
      rw [wireLens_set_tgt]; rfl
    · push Not at hw
      rw [h2 _ (fun p hp => by
        obtain ⟨k, rfl⟩ := mem_sitePairs hp
        exact ⟨by simp [bufW], fun e => hw k (Sum.inl_injective e).symm⟩)]
      show cleanSt x (Sum.inl w) = (wireLens tgt).set x 0 w
      rw [wireLens_set_of_not hw]; rfl
  · -- a buffer wire
    exact (h1 _ (hmem k)).1
  · -- an address wire
    rw [h2 _ (fun p hp => by
      obtain ⟨k, rfl⟩ := mem_sitePairs hp
      exact ⟨by simp [bufW], by simp⟩)]
    rfl
  · -- the response
    rw [h2 _ (fun p hp => by
      obtain ⟨k, rfl⟩ := mem_sitePairs hp
      exact ⟨by simp [bufW], by simp⟩)]
    rfl

/-- **The address computation** `conv` writes `α x` on the clean address wires and changes nothing
else, for every buffer and register. -/
def ConvSpec (conv : RCirc (CW W K A)) (α : St W → St A) : Prop :=
  ∀ (w : Fin K → ZMod 2) (x : St W),
    RCirc.perm conv (phiE.symm ((w, (0, x)), 0)) = phiE.symm ((w, (α x, x)), 0)

/-- **The address preparation of a site**: exchange the target with the buffer, then compute the
address. -/
def siteRC (conv : RCirc (CW W K A)) (tgt : Fin K ↪ W) : RCirc (CW W K A) :=
  swapsRC (sitePairs tgt) ++ conv

/-- **The address preparation on a clean state.** -/
theorem siteRC_clean {conv : RCirc (CW W K A)} {α : St W → St A} (hc : ConvSpec conv α)
    (tgt : Fin K ↪ W) (x : St W) :
    RCirc.perm (siteRC conv tgt) (cleanSt x) =
      phiE.symm ((fun k => x (tgt k), (α ((wireLens tgt).set x 0), (wireLens tgt).set x 0)), 0) := by
  rw [siteRC, RCirc.perm_append, Equiv.Perm.mul_apply, swaps_clean, hc]

/-! ### One compiled site -/

/-- The input gates of a compiled site: address preparation, response preparation, Hadamards. -/
def siteIn (conv : RCirc (CW W K A)) (tgt : Fin K ↪ W) : ECirc (CW W K A) :=
  RCirc.lower (siteRC conv tgt) ++ respIn W K A ++ hBuf W K A

/-- The output gates of a compiled site. -/
def siteOut (conv : RCirc (CW W K A)) (tgt : Fin K ↪ W) : ECirc (CW W K A) :=
  hBuf W K A ++ respOut W K A ++ RCirc.lower (RCirc.rev (siteRC conv tgt))

theorem length_siteIn_le (conv : RCirc (CW W K A)) (tgt : Fin K ↪ W) :
    (siteIn conv tgt).length ≤ 19 * (3 * K + conv.length) + 7 + K := by
  have h := RCirc.length_lower_le (siteRC conv tgt)
  have h' : (siteRC conv tgt).length = 3 * K + conv.length := by
    simp only [siteRC, List.length_append, length_swapsRC, length_sitePairs]
  simp only [siteIn, List.length_append, length_respIn, length_hBuf]
  rw [h'] at h
  omega

theorem length_siteOut_le (conv : RCirc (CW W K A)) (tgt : Fin K ↪ W) :
    (siteOut conv tgt).length ≤ 19 * (3 * K + conv.length) + 7 + K := by
  have h := RCirc.length_lower_le (RCirc.rev (siteRC conv tgt))
  have h' : (RCirc.rev (siteRC conv tgt)).length = 3 * K + conv.length := by
    simp only [RCirc.rev, List.length_reverse, siteRC, List.length_append, length_swapsRC,
      length_sitePairs]
  simp only [siteOut, List.length_append, length_respOut, length_hBuf]
  rw [h'] at h
  omega

/-- The word lookup on the buffer, as a permutation of the address. -/
def bufXorE {X : Type*} (g : X → Fin K → ZMod 2) : Equiv.Perm ((Fin K → ZMod 2) × X) where
  toFun a := (a.1 + g a.2, a.2)
  invFun a := (a.1 + g a.2, a.2)
  left_inv a := by simp [word_add_add_self]
  right_inv a := by simp [word_add_add_self]

theorem blockDiagonal_xorPerm_eq {X : Type*} [Fintype X] [DecidableEq X]
    (g : X → Fin K → ZMod 2) : (blockDiagonal fun x => xorPerm (g x)) = permMat (bufXorE g) := by
  ext ⟨w, x⟩ ⟨w', x'⟩
  simp only [blockDiagonal_apply, xorPerm, permMat, bufXorE, Equiv.coe_fn_mk, Matrix.of_apply,
    Prod.mk.injEq]
  by_cases h : x = x'
  · subst h; by_cases hw : w = w' + g x <;> simp [hw]
  · simp [h]

theorem respZero_mul_eq {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (N : Matrix X Z ℂ) : respZero X * N = withZero N (0 : ZMod 2) := by
  rw [respZero, withZero_mul, Matrix.one_mul]

/-- **One compiled site on the clean wires**: for the oracle `wordFn g`, the site acts as the lookup
of the words `g(α x, x)` into the target wires. -/
theorem site_cleanE {conv : RCirc (CW W K A)} {α : St W → St A} (hc : ConvSpec conv α)
    (tgt : Fin K ↪ W) (g : St A × St W → Fin K → ZMod 2) :
    (siteOut conv tgt).eval * (bitOracle (wordFn g)).submatrix phiE phiE *
        (siteIn conv tgt).eval * cleanE =
      cleanE * permMat ((wireLens tgt).xorEquiv fun x => g (α x, x)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, RCirc.perm (siteRC conv tgt) = σ := ⟨_, rfl⟩
  have hIn : (siteIn conv tgt).eval =
      (lookupIn (k := K) (X := St A × St W)).submatrix phiE phiE * permMat σ := by
    rw [siteIn, ECirc.eval_append, ECirc.eval_append, RCirc.eval_lower, hσ, eval_hBuf, eval_respIn,
      ← Matrix.mul_assoc, Matrix.submatrix_mul_equiv]
    rfl
  have hOut : (siteOut conv tgt).eval =
      permMat σ⁻¹ * (lookupOut (k := K) (X := St A × St W)).submatrix phiE phiE := by
    rw [siteOut, ECirc.eval_append, ECirc.eval_append, RCirc.eval_lower, RCirc.perm_rev, hσ,
      eval_hBuf, eval_respOut, Matrix.submatrix_mul_equiv]
    rfl
  -- the clean state after the address preparation
  set u : St W → (Fin K → ZMod 2) × (St A × St W) := fun x =>
    (fun k => x (tgt k), (α ((wireLens tgt).set x 0), (wireLens tgt).set x 0)) with hu
  have hP : permMat σ * cleanE = basisEmb fun x => phiE.symm (u x, (0 : ZMod 2)) := by
    rw [cleanE, permMat_mul_basisEmb]
    congr 1; funext x
    rw [← hσ, siteRC_clean hc]
  have hz : (basisEmb fun x => (u x, (0 : ZMod 2)) : Matrix _ (St W) ℂ) =
      respZero _ * basisEmb u := by
    rw [respZero_mul_eq, withZero_basisEmb]
  have hg := lookup_gadget (k := K) g
  have hsub : (lookupOut (k := K) (X := St A × St W)).submatrix phiE phiE *
      (bitOracle (wordFn g)).submatrix phiE phiE *
      (lookupIn (k := K) (X := St A × St W)).submatrix phiE phiE =
      (lookupOut * bitOracle (wordFn g) * lookupIn).submatrix phiE phiE := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [hIn, hOut]
  calc permMat σ⁻¹ * (lookupOut (k := K) (X := St A × St W)).submatrix phiE phiE *
        (bitOracle (wordFn g)).submatrix phiE phiE *
        ((lookupIn (k := K) (X := St A × St W)).submatrix phiE phiE * permMat σ) * cleanE
      = permMat σ⁻¹ * ((lookupOut * bitOracle (wordFn g) * lookupIn).submatrix phiE phiE *
          (permMat σ * cleanE)) := by
        rw [← hsub]; simp only [Matrix.mul_assoc]
    _ = permMat σ⁻¹ * basisEmb (fun x => phiE.symm (bufXorE g (u x), (0 : ZMod 2))) := by
        rw [hP, submatrix_equiv_mul_basisEmb, hz, ← Matrix.mul_assoc, hg, Matrix.mul_assoc,
          blockDiagonal_xorPerm_eq, permMat_mul_basisEmb, respZero_mul_eq, withZero_basisEmb,
          basisEmb_submatrix_equiv]
    _ = cleanE * permMat ((wireLens tgt).xorEquiv fun x => g (α x, x)) := by
        rw [permMat_mul_basisEmb, cleanE, basisEmb_mul_permMat]
        congr 1; funext x
        rw [Equiv.Perm.inv_eq_iff_eq, ← hσ, siteRC_clean hc]
        congr 1
        simp only [BitLens.xorEquiv, Equiv.coe_fn_mk, BitLens.xorFun, BitLens.set_set, hu, bufXorE, Equiv.coe_fn_mk, wireLens_set_tgt]
        rfl

/-! ### The clean encoding -/

/-- The register as the clean basis states of the compiled wires. -/
def cleanEnc : Enc (St W) (CW W K A) where
  enc := cleanSt
  dec x := fun w => x (Sum.inl w)
  dec_enc _ := rfl

theorem cleanEnc_emb : (cleanEnc : Enc (St W) (CW W K A)).emb = cleanE := rfl

theorem basisEmb_mul_basisEmb {X Y Z : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (f : Y → Z) (h : X → Y) :
    (basisEmb f : Matrix Z Y ℂ) * basisEmb h = basisEmb (fun x => f (h x)) := by
  ext p x
  rw [Matrix.mul_apply, Finset.sum_eq_single (h x)]
  · simp [basisEmb]
  · intro q _ hq; simp [basisEmb, hq]
  · simp

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The clean encoding** of an encoding `E`: the code on the register wires, the buffer, address
wires and response clean. -/
def Enc.clean (E : Enc Y W) : Enc Y (CW W K A) where
  enc y := cleanSt (E.enc y)
  dec x := E.dec fun w => x (Sum.inl w)
  dec_enc y := E.dec_enc y

theorem Enc.clean_emb (E : Enc Y W) : (E.clean : Enc Y (CW W K A)).emb = cleanE * E.emb := by
  rw [cleanE, Enc.emb, Enc.emb, basisEmb_mul_basisEmb]; rfl

/-! ### The compiled circuit -/

variable {T : Type*}

/-- **The compiled circuit**: a gate on the register wires, or a site with one query. -/
def ecompile (conv : T → RCirc (CW W K A)) : List (EOp T K W) → List (EOp Unit 1 (CW W K A))
  | [] => []
  | .g e :: os => .g (e.map Sum.inl) :: ecompile conv os
  | .look t tgt :: os => EOps.ofCirc (siteIn (conv t) tgt) ++
      (.look () (respEmb W K A) :: EOps.ofCirc (siteOut (conv t) tgt)) ++ ecompile conv os

/-- **The compiled circuit acts on the clean wires as the elementary word circuit**, for the oracle
`wordFn g` and the words `g(α_t x, x)`. -/
theorem ecompile_correct {conv : T → RCirc (CW W K A)} {α : T → St W → St A}
    (hc : ∀ t, ConvSpec (conv t) (α t)) (g : St A × St W → Fin K → ZMod 2) :
    ∀ os : List (EOp T K W), EOps.eval (qWord (wordFn g)) (ecompile conv os) * cleanE =
      cleanE * EOps.eval (fun t x => g (α t x, x)) os
  | [] => by simp [ecompile]
  | .g e :: os => by
    rw [ecompile, EOps.eval, EOps.eval, Matrix.mul_assoc, mat_map_inl_mul_cleanE,
      ← Matrix.mul_assoc, ecompile_correct hc g os, Matrix.mul_assoc]
  | .look t tgt :: os => by
    rw [ecompile, EOps.eval_append, EOps.eval_append, EOps.eval, EOps.eval_ofCirc,
      EOps.eval_ofCirc, permMat_query, EOps.eval]
    rw [Matrix.mul_assoc (EOps.eval (qWord (wordFn g)) (ecompile conv os)), site_cleanE (hc t),
      ← Matrix.mul_assoc, ecompile_correct hc g os, Matrix.mul_assoc]

/-- One query per lookup. -/
theorem looks_ecompile (conv : T → RCirc (CW W K A)) :
    ∀ os : List (EOp T K W), EOps.looks (ecompile conv os) = EOps.looks os
  | [] => rfl
  | .g e :: os => by rw [ecompile, EOps.looks, EOps.looks, looks_ecompile conv os]
  | .look t tgt :: os => by
    rw [ecompile, EOps.looks_append, EOps.looks_append, EOps.looks, EOps.looks_ofCirc,
      EOps.looks_ofCirc, EOps.looks, looks_ecompile conv os]
    omega

/-- **The gate count**: the gates of the word circuit, and at most `2(19(3K + c) + 7 + K)` per
lookup for address computations of at most `c` reversible gates. -/
theorem gates_ecompile_le {conv : T → RCirc (CW W K A)} {c : ℕ} (hc : ∀ t, (conv t).length ≤ c) :
    ∀ os : List (EOp T K W), EOps.gates (ecompile conv os) ≤
      EOps.gates os + EOps.looks os * (2 * (19 * (3 * K + c) + 7 + K))
  | [] => by simp [ecompile, EOps.gates]
  | .g e :: os => by
    rw [ecompile, EOps.gates, EOps.gates, EOps.looks]
    have := gates_ecompile_le hc os
    omega
  | .look t tgt :: os => by
    rw [ecompile, EOps.gates_append, EOps.gates_append, EOps.gates, EOps.gates_ofCirc,
      EOps.gates_ofCirc, EOps.gates, EOps.looks]
    have h1 := length_siteIn_le (conv t) tgt
    have h2 := length_siteOut_le (conv t) tgt
    have h3 := hc t
    have := gates_ecompile_le hc os
    have h4 : 19 * (3 * K + (conv t).length) ≤ 19 * (3 * K + c) := by omega
    nlinarith

/-- **The compiled circuit implements the word circuit through the clean encoding**: for an oracle
`wordFn g` whose words `g(α_t x, x)` on the codes `x = E.enc y` are the words `G t y`, the error is
the error of the elementary word circuit. -/
theorem ecompile_impl {E : Enc Y W} {os : List (EOp T K W)} {c : WCirc T K Y} {ε : ℝ}
    (h : WImpl E os c ε) (hc : c.IsUnitary) {conv : T → RCirc (CW W K A)} {α : T → St W → St A}
    (hconv : ∀ t, ConvSpec (conv t) (α t)) (g : St A × St W → Fin K → ZMod 2)
    (G : T → Y → Fin K → ZMod 2) (hG : ∀ t y, g (α t (E.enc y), E.enc y) = G t y) :
    Impl (E.clean (K := K) (A := A)) (EOps.eval (qWord (wordFn g)) (ecompile conv os))
      (c.evalW G) ε := by
  have hb := h.bound' hc G (G' := fun t x => g (α t x, x)) hG
  unfold Impl at hb ⊢
  rw [Enc.clean_emb, ← Matrix.mul_assoc, ecompile_correct hconv g os, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_sub, ← cleanEnc_emb, norm_isometry_mul cleanEnc.emb_isometry]
  exact hb

end Elem

end LinearQuerySynthesis
