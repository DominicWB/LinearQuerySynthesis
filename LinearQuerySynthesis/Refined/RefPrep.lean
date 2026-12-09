/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GradGates

/-!
# The phase-gradient reference from coefficient rotations (Appendix H.4)

The reference `|g_E⟩` of the phase-gradient transforms (`GradG`) factors into `E` qubits, qubit `j`
being a Hadamard followed by the phase `e^{-2πi 2^j/2^E}` on `|1⟩` (`Gradient.gradState_factor`).
Here each qubit is prepared in elementary gates by a Hadamard and one coefficient rotation of `CoefG`
by `D_j = c_j I - i s_j Z` with `c_j - i s_j = e^{iπ 2^j/2^E}`, with coefficients given as signed
fixed-point integers with `r` fractional bits (encoded in `r + 2` bits: `r + 1` magnitude bits and
one sign bit, covering `[-2^r, 2^r]`); a transform is then conjugated by the preparation, and the
preparation error is paid
twice.

* `rotQ r a b`: the coefficient round of `CoefG` with the constant record `(a, b)` written by `X`
  gates (`setRC`) on the record wires and erased afterwards; **`rotQ_impl`**: on the clean encoding
  `zE r` it implements `rotD c s Z` to error `8·2^{-r}` when `a/2^r`, `b/2^r` are within `2^{-r}`
  of `c`, `s` (`CoefG.roundW_impl` for a one-point register). `oneQ` adds the Hadamard
  (`oneQ_impl`), `length_oneQ_le`: `2742 r + 4587` gates.
* **The wires** `Wf X E r = (Xg X E ⊕ Fin (2r + 4)) ⊕ Fin (10r + 13)`: the transforms' wires, the
  record wires shared by the rotations, and the rotations' workspace (`card_Wf`:
  `|X| + 9E + 12r + 18` wires). `ιJ j` places the rotation of qubit `j` with reference wire `j` as
  its target; **`stepJ_impl`**: through the encoding `bE` of the data and the reference bits it
  implements the qubit gate on bit `j` (`Elem.Impl.sub`).
* `ph`, `cR`, `sR`, `uJ`: the phases, coefficients and qubit gates; **`prod_uJ`**: the product of
  the qubit states is `|g_E⟩` times the global phase `∏ⱼ e^{iπ 2^j/2^E}`.
* `prepW r ab l`, **`prepW_impl`**: the preparation of the qubits of `l` with coefficients `ab`
  satisfying `CoefOK` implements the product of the qubit gates with error `|l|·8·2^{-r}`;
  `length_prepW_le`. **`prep_state`**, **`prep_err`**: on the data with a clean reference the full
  preparation is within `E·8·2^{-r}` of the lifted phase-gradient reference `refG` (with the global
  phase).
* `refConj r ab c`: prepare, run `c` on the transforms' wires (`liftC`), unprepare;
  **`refConj_impl`**: if `c` acts as `C'` on the ideal reference (`c · refJ = refJ · C'`), the
  conjugated circuit implements `C'` on the data with clean references (`dE`) to error
  `2·E·8·2^{-r}` (`Gadget.prep_telescope`). **`refQft_impl`**, **`refQftS_impl`**: the Fourier
  transforms `fourL l` and `fourS l` in elementary gates with the prepared reference.
* **`abR_ok`**: the rounded coefficients `(⌊2^r c_j⌉, ⌊2^r s_j⌉)` satisfy `CoefOK`;
  `length_refConj_le`: `2E(2742 r + 4587)` gates besides the transform.

The coefficients `ab` are a hypothesis (`CoefOK`): in this core module, classical computation of the exact rounded values `RefP.abR` is not formalised; computed admissible coefficients `GenA2.abE` satisfying `CoefOK` are proved in `Consistency/GenA2U2Acc.lean` (`abE_ok`) and `Consistency/GenA2U2Cost.lean` (`abEC_val`, `abEC_cost_poly`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RefP

open Matrix SLC Elem CoefG GradG

/-! ### Flipping wires -/

theorem perm_xs {W : Type*} [DecidableEq W] [Fintype W] :
    ∀ (ws : List W), ws.Nodup → ∀ z : St W,
      RCirc.perm (ws.map RG.X) z = fun w => if w ∈ ws then z w + 1 else z w
  | [], _, z => by funext w; simp
  | v :: vs, hnd, z => by
    have hv : v ∉ vs := (List.nodup_cons.1 hnd).1
    have ih := perm_xs vs (List.nodup_cons.1 hnd).2
    funext w
    rw [List.map_cons, RCirc.perm_cons, Equiv.Perm.mul_apply, RG.perm_X, ih]
    by_cases hw : w = v
    · subst hw; simp [hv]
    · simp only [Function.update_of_ne hw, List.mem_cons, hw, false_or]

/-! ### One reference qubit -/

/-- The record wires and the target of one coefficient rotation. -/
abbrev Xq (r : ℕ) := Fin (2 * r + 5)

variable {r : ℕ}

/-- The constant record `(a, b)` on the record wires (the layout of `CoefG`), zero on the target. -/
def recSt (r : ℕ) (a b : ℤ) : St (Xq r) := fun i =>
  if (i : ℕ) < r + 1 then zbit a.natAbs i
  else if (i : ℕ) < 2 * r + 2 then zbit b.natAbs (i - (r + 1))
  else if (i : ℕ) = 2 * r + 2 then (if a < 0 then 1 else 0)
  else if (i : ℕ) = 2 * r + 3 then (if b < 0 then 1 else 0)
  else 0

theorem recSt_iT (a b : ℤ) : recSt r a b (iT r) = 0 := by
  unfold recSt iT
  rw [ite_eq_right (show ¬ 2 * r + 4 < r + 1 by omega),
    ite_eq_right (show ¬ 2 * r + 4 < 2 * r + 2 by omega),
    ite_eq_right (show ¬ 2 * r + 4 = 2 * r + 2 by omega),
    ite_eq_right (show ¬ 2 * r + 4 = 2 * r + 3 by omega)]

theorem recSt_A (a b : ℤ) (i : Fin (r + 1)) : recSt r a b (iA i) = zbit a.natAbs i := by
  unfold recSt iA
  rw [ite_eq_left (show (i : ℕ) < r + 1 from i.2)]

theorem recSt_B (a b : ℤ) (i : Fin (r + 1)) : recSt r a b (iB i) = zbit b.natAbs i := by
  unfold recSt iB
  rw [ite_eq_right (show ¬ r + 1 + (i : ℕ) < r + 1 by omega),
    ite_eq_left (show r + 1 + (i : ℕ) < 2 * r + 2 by omega)]
  congr 1
  show r + 1 + (i : ℕ) - (r + 1) = i
  omega

theorem recSt_Sa (a b : ℤ) : recSt r a b (iSa r) = if a < 0 then 1 else 0 := by
  unfold recSt iSa
  rw [ite_eq_right (show ¬ 2 * r + 2 < r + 1 by omega),
    ite_eq_right (show ¬ 2 * r + 2 < 2 * r + 2 by omega), ite_eq_left rfl]

theorem recSt_Sb (a b : ℤ) : recSt r a b (iSb r) = if b < 0 then 1 else 0 := by
  unfold recSt iSb
  rw [ite_eq_right (show ¬ 2 * r + 3 < r + 1 by omega),
    ite_eq_right (show ¬ 2 * r + 3 < 2 * r + 2 by omega),
    ite_eq_right (show ¬ 2 * r + 3 = 2 * r + 2 by omega), ite_eq_left rfl]

theorem recSt_bit (a b : ℤ) (i : Xq r) : recSt r a b i = 0 ∨ recSt r a b i = 1 := by
  have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  exact h _

/-- The target with the constant record. -/
def qE (r : ℕ) (a b : ℤ) : Enc (Unit × ZMod 2) (Xq r) where
  enc q := Function.update (recSt r a b) (iT r) q.2
  dec z := ((), z (iT r))
  dec_enc q := by simp

/-- **The rotation of one qubit by the constant coefficients `(a, b)`** as a system register with
one record. -/
def qSys (r : ℕ) (a b : ℤ) (ha : a.natAbs < 2 ^ (r + 1)) (hb : b.natAbs < 2 ^ (r + 1)) :
    Sys r (Function.Embedding.refl (Xq r)) Unit where
  E := qE r a b
  a _ := a
  b _ := b
  tgt ρ t := by
    simp only [qE, Function.Embedding.refl_apply, Function.update_idem]
  abit ρ t i := by
    have hne : iA i ≠ iT r := by simp [iA, iT, Fin.ext_iff]; omega
    show Function.update (recSt r a b) (iT r) t (iA i) = _
    rw [Function.update_of_ne hne, recSt_A]
  bbit ρ t i := by
    have hne : iB i ≠ iT r := by simp [iB, iT, Fin.ext_iff]; omega
    show Function.update (recSt r a b) (iT r) t (iB i) = _
    rw [Function.update_of_ne hne, recSt_B]
  asgn ρ t := by
    have hne : iSa r ≠ iT r := by simp [iSa, iT, Fin.ext_iff]
    show Function.update (recSt r a b) (iT r) t (iSa r) = _
    rw [Function.update_of_ne hne, recSt_Sa]
  bsgn ρ t := by
    have hne : iSb r ≠ iT r := by simp [iSb, iT, Fin.ext_iff]
    show Function.update (recSt r a b) (iT r) t (iSb r) = _
    rw [Function.update_of_ne hne, recSt_Sb]
  alt _ := ha
  blt _ := hb

/-- **The clean encoding of one qubit** on the gadget's wires: the target, everything else zero. -/
def zE (r : ℕ) : Enc (Unit × ZMod 2) (Wg (Xq r) r) where
  enc q := Sum.elim (Function.update 0 (iT r) q.2) 0
  dec z := ((), z (.inl (iT r)))
  dec_enc q := by simp

/-- Writing the constant record: an `X` on each record wire holding a one. -/
def setRC (r : ℕ) (a b : ℤ) : RCirc (Wg (Xq r) r) :=
  (((List.finRange (2 * r + 5)).filter fun i => recSt r a b i = 1).map Sum.inl).map RG.X

theorem setRC_nodup (a b : ℤ) :
    (((List.finRange (2 * r + 5)).filter fun i => recSt r a b i = 1).map
      (Sum.inl : Xq r → Wg (Xq r) r)).Nodup :=
  (List.nodup_finRange _ |>.filter _).map Sum.inl_injective

theorem wsSt_u0 : wsSt (r := r) (Gadget.u0 r) 0 = 0 := by
  funext k
  simp only [wsSt, ue_u0, Pi.zero_apply, fz_zero]
  split_ifs <;> rfl

theorem setRC_enc (a b : ℤ) (ha : a.natAbs < 2 ^ (r + 1)) (hb : b.natAbs < 2 ^ (r + 1))
    (q : Unit × ZMod 2) :
    RCirc.perm (setRC r a b) ((zE r).enc q) = (cleanE (qSys r a b ha hb)).enc q := by
  rw [setRC, perm_xs _ (setRC_nodup a b)]
  funext w
  rcases w with i | k
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, Sum.inl.injEq,
      exists_eq_right, zE, Sum.elim_inl]
    show _ = Function.update (recSt r a b) (iT r) q.2 i
    by_cases hi : i = iT r
    · subst hi
      rw [recSt_iT]
      simp
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      rcases recSt_bit a b i with h | h <;> simp [h]
  · simp only [List.mem_map, reduceCtorEq, and_false, exists_false, ite_false]
    show (0 : ZMod 2) = wsSt (Gadget.u0 r) 0 k
    rw [wsSt_u0]; rfl

theorem setRC_twice (a b : ℤ) (q : Unit × ZMod 2) :
    RCirc.perm (setRC r a b) (RCirc.perm (setRC r a b) ((zE r).enc q)) = (zE r).enc q := by
  rw [setRC, perm_xs _ (setRC_nodup a b), perm_xs _ (setRC_nodup a b)]
  funext w
  by_cases hw : w ∈ (((List.finRange (2 * r + 5)).filter fun i => recSt r a b i = 1).map
      (Sum.inl : Xq r → Wg (Xq r) r))
  · simp only [hw, ite_true]
    generalize (zE r).enc q w = c
    revert c; decide
  · simp [hw]

/-- **The coefficient rotation of one qubit by constant coefficients** on the clean wires: write
the record, one round, erase the record. -/
noncomputable def rotQ (r : ℕ) (a b : ℤ) : ECirc (Wg (Xq r) r) :=
  RCirc.lower (setRC r a b) ++ roundW (Function.Embedding.refl (Xq r)) .z ++
    RCirc.lower (setRC r a b)

theorem rotQ_impl {a b : ℤ} (ha : a.natAbs ≤ 2 ^ r) (hb : b.natAbs ≤ 2 ^ r) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : |(a : ℝ) / 2 ^ r - c| ≤ 1 / 2 ^ r)
    (hs : |(b : ℝ) / 2 ^ r - s| ≤ 1 / 2 ^ r) :
    Impl (zE r) (rotQ r a b).eval (ctrl fun _ : Unit => Gadget.rotD c s sigZ) (8 * (1 / 2 ^ r)) := by
  have h2 := Nat.two_pow_pos r
  have ha' : a.natAbs < 2 ^ (r + 1) := by rw [pow_succ]; omega
  have hb' : b.natAbs < 2 ^ (r + 1) := by rw [pow_succ]; omega
  have h := roundW_impl (qSys r a b ha' hb') .z (fun _ => ha) (fun _ => hb) (fun _ => hcs)
    (fun _ => hc) (fun _ => hs)
  refine Impl.conj_circ (fun q => setRC_twice a b q) ?_
  exact Impl.congr_enc (fun q => (setRC_enc a b ha' hb' q).symm) h

theorem zE_enc_ne (q : Unit × ZMod 2) {v : Wg (Xq r) r} (hv : v ≠ .inl (iT r)) :
    (zE r).enc q v = 0 := by
  rcases v with i | k
  · have : i ≠ iT r := fun h => hv (by rw [h])
    simp [zE, Function.update_of_ne this]
  · rfl

theorem zE_enc_tgt (q : Unit × ZMod 2) : (zE r).enc q (.inl (iT r)) = q.2 := by
  simp [zE]

/-- The Hadamard on the target. -/
theorem hT_mul : ECirc.eval ([EG.H (.inl (iT r))] : ECirc (Wg (Xq r) r)) * (zE r).emb =
    (zE r).emb * ctrl (fun _ : Unit => matH) := by
  have hiff : ∀ z : St (Wg (Xq r) r), ∀ q : Unit × ZMod 2,
      (∀ v, v ≠ .inl (iT r) → z v = (zE r).enc q v) → z = (zE r).enc ((zE r).dec z) := by
    intro z q h
    funext v
    by_cases hv : v = .inl (iT r)
    · subst hv; rw [zE_enc_tgt]; rfl
    · rw [h v hv, zE_enc_ne q hv, zE_enc_ne _ hv]
  ext z q
  have hu : ((zE r).dec z).1 = q.1 := Subsingleton.elim _ _
  rw [ECirc.eval_singleton, EG.mat, Enc.emb, mul_basisEmb_apply,
    basisEmb_mul_apply_of_leftInv (zE r).dec_enc, onWire_apply, ctrl_apply, ite_eq_left hu]
  by_cases hz : ∀ v, v ≠ .inl (iT r) → z v = (zE r).enc q v
  · rw [ite_eq_left hz, ite_eq_left (hiff z q hz), zE_enc_tgt]
    rfl
  · rw [ite_eq_right hz]
    by_cases h : z = (zE r).enc ((zE r).dec z)
    · exfalso; apply hz
      intro v hv
      rw [h, zE_enc_ne _ hv, zE_enc_ne _ hv]
    · rw [ite_eq_right h]

/-- **One reference qubit**: the Hadamard, then the coefficient rotation. -/
noncomputable def oneQ (r : ℕ) (a b : ℤ) : ECirc (Wg (Xq r) r) :=
  [EG.H (.inl (iT r))] ++ rotQ r a b

theorem oneQ_impl {a b : ℤ} (ha : a.natAbs ≤ 2 ^ r) (hb : b.natAbs ≤ 2 ^ r) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : |(a : ℝ) / 2 ^ r - c| ≤ 1 / 2 ^ r)
    (hs : |(b : ℝ) / 2 ^ r - s| ≤ 1 / 2 ^ r) :
    Impl (zE r) (oneQ r a b).eval (ctrl fun _ : Unit => Gadget.rotD c s sigZ * matH)
      (8 * (1 / 2 ^ r)) := by
  have h1 : Impl (zE r) (ECirc.eval ([EG.H (.inl (iT r))] : ECirc (Wg (Xq r) r)))
      (ctrl fun _ : Unit => matH) 0 :=
    Impl.of_eq hT_mul
  have h2 := rotQ_impl ha hb hcs hc hs
  have h := Impl.append h1 h2 (norm_le_one_of_mem_unitaryGroup
    (ctrl_mem_unitaryGroup fun _ => matH_mem_unitaryGroup))
  rw [ctrl_mul_ctrl, zero_add] at h
  exact h

theorem length_oneQ_le (a b : ℤ) : (oneQ r a b).length ≤ 2742 * r + 4587 := by
  have h1 := length_roundW_le (Function.Embedding.refl (Xq r)) .z
  have h2 := RCirc.length_lower_le (setRC r a b)
  have h3 : (setRC r a b).length ≤ 2 * r + 5 := by
    simp only [setRC, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  simp only [oneQ, rotQ, List.length_append, List.length_singleton]
  omega

/-! ### The reference register among the circuit's wires -/

/-- The system wires of the circuit: the data with the transforms' workspace, and the record wires
shared by the coefficient rotations. -/
abbrev Xs (X : Type*) (E r : ℕ) := Xg X E ⊕ Fin (2 * r + 4)

/-- **The wires of the circuit**: the system wires and the rotations' workspace. -/
abbrev Wf (X : Type*) (E r : ℕ) := Wg (Xs X E r) r

variable {X : Type*} [Fintype X] [DecidableEq X] {E : ℕ}

/-- Reference wire `j`. -/
def refW (j : Fin E) : Xg X E := .inr ⟨j, by have := j.isLt; unfold gW; omega⟩

/-- The wires of the rotation of reference qubit `j`, as a function. -/
def ιJf (j : Fin E) : Wg (Xq r) r → Wf X E r
  | .inl i => .inl (if h : (i : ℕ) < 2 * r + 4 then .inr ⟨i, h⟩ else .inl (refW j))
  | .inr k => .inr k

/-- The wires of the rotation of reference qubit `j`: the shared record wires, reference wire `j`
as the target, and the shared workspace. -/
def ιJ (j : Fin E) : Wg (Xq r) r ↪ Wf X E r where
  toFun := ιJf j
  inj' := by
    intro w w' e
    rcases w with i | k <;> rcases w' with i' | k'
    · simp only [ιJf, Sum.inl.injEq] at e
      by_cases hi : (i : ℕ) < 2 * r + 4 <;> by_cases hi' : (i' : ℕ) < 2 * r + 4
      · rw [dite_eq_left hi, dite_eq_left hi'] at e
        exact congrArg Sum.inl (Fin.ext (by simpa using e))
      · rw [dite_eq_left hi, dite_eq_right hi'] at e; exact absurd e (by simp)
      · rw [dite_eq_right hi, dite_eq_left hi'] at e; exact absurd e (by simp)
      · exact congrArg Sum.inl (Fin.ext (by have := i.isLt; have := i'.isLt; omega))
    · simp [ιJf] at e
    · simp [ιJf] at e
    · simpa [ιJf] using e

theorem ιJ_apply (j : Fin E) (w : Wg (Xq r) r) : ιJ (X := X) j w = ιJf j w := rfl

theorem ιJ_rec (j : Fin E) (i : Xq r) (h : (i : ℕ) < 2 * r + 4) :
    ιJ (X := X) j (.inl i) = .inl (.inr ⟨i, h⟩) := by
  rw [ιJ_apply, ιJf, dite_eq_left h]

theorem ιJ_tgt (j : Fin E) : ιJ (X := X) (r := r) j (.inl (iT r)) = .inl (.inl (refW j)) := by
  rw [ιJ_apply, ιJf, dite_eq_right (by simp [iT])]

theorem ιJ_ws (j : Fin E) (k : Fin (nW r)) : ιJ (X := X) j (.inr k) = .inr k := rfl

/-- The reference bits on the transforms' workspace (the copy and gate wires clean). -/
def refBits (E : ℕ) (y : St (Fin E)) : St (Fin (gW E)) := fun i =>
  if h : (i : ℕ) < E then y ⟨i, h⟩ else 0

/-- **The encoding of the data and the reference bits**: every other wire clean. -/
def bE (X : Type*) (E r : ℕ) : Enc (St X × St (Fin E)) (Wf X E r) where
  enc q := Sum.elim (Sum.elim (Sum.elim q.1 (refBits E q.2)) 0) 0
  dec z := (fun v => z (.inl (.inl (.inl v))), fun k => z (.inl (.inl (refW k))))
  dec_enc q := by
    obtain ⟨x, y⟩ := q
    simp only [Sum.elim_inl, Prod.mk.injEq, true_and]
    funext k
    simp [refW, refBits]

/-- The register as the reference qubit `j` and the rest. -/
def eJ (j : Fin E) : St X × St (Fin E) ≃ (Unit × ZMod 2) × (St X × Rest j) where
  toFun q := (((), q.2 j), (q.1, (split j q.2).1))
  invFun p := (p.2.1, (split j).symm (p.2.2, p.1.2))
  left_inv q := by
    obtain ⟨x, y⟩ := q
    simp only [Prod.mk.injEq, true_and]
    rw [show ((split j y).1, y j) = split j y from rfl, Equiv.symm_apply_apply]
  right_inv p := by
    obtain ⟨⟨u, t⟩, x, ρ⟩ := p
    simp only [Equiv.apply_symm_apply, split_symm_apply_self]

/-- A one-qubit gate on the qubit split off by `eJ j` is the gate on wire `j`. -/
theorem sub_onWire (j : Fin E) (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    ((ctrl fun _ : Unit => U) ⊗ₖ (1 : Matrix (St X × Rest j) (St X × Rest j) ℂ)).submatrix
      (eJ j) (eJ j) = (1 : Matrix (St X) (St X) ℂ) ⊗ₖ onWire j U := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  have hiff : ((fun w : {w // w ≠ j} => y w.1) = fun w => y' w.1) ↔
      ∀ w, w ≠ j → y w = y' w := by
    constructor
    · intro h w hw; exact congrFun h ⟨w, hw⟩
    · intro h; funext w; exact h w.1 w.2
  simp only [Matrix.submatrix_apply, eJ, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, ctrl_apply,
    ite_true, onWire_apply, Matrix.one_apply, Prod.mk.injEq, split_apply_fst]
  by_cases hx : x = x' <;> by_cases hy : ∀ w, w ≠ j → y w = y' w <;> simp [hx, hy, hiff]

/-- **The rotation of reference qubit `j` among the circuit's wires** implements the one-qubit
gate on bit `j` of the reference, with the error of one round. -/
theorem stepJ_impl (j : Fin E) {a b : ℤ} (ha : a.natAbs ≤ 2 ^ r) (hb : b.natAbs ≤ 2 ^ r)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : |(a : ℝ) / 2 ^ r - c| ≤ 1 / 2 ^ r)
    (hs : |(b : ℝ) / 2 ^ r - s| ≤ 1 / 2 ^ r) :
    Impl (bE X E r) ((oneQ r a b).map (ιJ j)).eval
      ((1 : Matrix (St X) (St X) ℂ) ⊗ₖ onWire j (Gadget.rotD c s sigZ * matH))
      (8 * (1 / 2 ^ r)) := by
  have h := Impl.sub (eJ j) (ιJ j) (EZ := zE r) (E := bE X E r) ((), 0) (0, fun _ => 0)
    (fun q w => by
      rcases w with i | k
      · by_cases hi : (i : ℕ) < 2 * r + 4
        · rw [ιJ_rec j i hi]
          have hne : i ≠ iT r := by intro e; rw [e] at hi; simp [iT] at hi
          rw [zE_enc_ne _ (fun e => hne (Sum.inl_injective e))]
          rfl
        · have hi' : i = iT r := Fin.ext (by have := i.isLt; simp only [iT]; omega)
          subst hi'
          rw [ιJ_tgt, zE_enc_tgt]
          simp [bE, refW, refBits, eJ]
      · rw [ιJ_ws, zE_enc_ne _ (by simp)]
        rfl)
    (fun q q' hq w hw => by
      obtain ⟨x, y⟩ := q
      obtain ⟨x', y'⟩ := q'
      simp only [eJ, Equiv.coe_fn_mk, Prod.mk.injEq] at hq
      obtain ⟨rfl, hρ⟩ := hq
      rcases w with ((v | k) | i) | k
      · rfl
      · show refBits E y k = refBits E y' k
        unfold refBits
        split_ifs with hk
        · by_cases hkj : (⟨k, hk⟩ : Fin E) = j
          · exfalso; apply hw
            refine ⟨.inl (iT r), ?_⟩
            rw [ιJ_tgt, ← hkj]
            rfl
          · have := congrFun hρ ⟨⟨k, hk⟩, hkj⟩
            simpa [split] using this
        · rfl
      · exfalso; apply hw
        exact ⟨.inl ⟨i, by omega⟩, by rw [ιJ_rec j _ (by simp)]⟩
      · exfalso; apply hw
        exact ⟨.inr k, rfl⟩)
    (oneQ_impl ha hb hcs hc hs)
  rwa [sub_onWire] at h

/-! ### The gates of the reference qubits -/

/-- The phase of reference qubit `j`: `e^{iπ 2^j / 2^E}`. -/
noncomputable def ph (E j : ℕ) : ℂ := ephase (E + 1) (2 ^ j)

/-- The cosine coefficient of reference qubit `j`. -/
noncomputable def cR (E j : ℕ) : ℝ := (ph E j).re

/-- The sine coefficient of reference qubit `j`, so that `c_j - i s_j = e^{iπ 2^j / 2^E}`. -/
noncomputable def sR (E j : ℕ) : ℝ := -(ph E j).im

theorem cR_sq_add (E j : ℕ) : cR E j ^ 2 + sR E j ^ 2 = 1 := by
  have h2 : Complex.normSq (ph E j) = 1 := by
    rw [Complex.normSq_eq_norm_sq, ph, norm_ephase]; norm_num
  rw [Complex.normSq_apply] at h2
  simp only [cR, sR, neg_sq]
  nlinarith [h2]

/-- The one-qubit gate of reference qubit `j`: a Hadamard, then `c_j - i s_j Z`. -/
noncomputable def uJ (E j : ℕ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Gadget.rotD (cR E j) (sR E j) sigZ * matH

theorem uJ_mem (E j : ℕ) : uJ E j ∈ unitaryGroup (ZMod 2) ℂ :=
  Submonoid.mul_mem _ (Gadget.rotD_mem_unitaryGroup (cR_sq_add E j) (PK.mat_mem .z)
    (PK.mat_conjTranspose .z)) matH_mem_unitaryGroup

theorem uJ_apply_zero (E j : ℕ) (b : ZMod 2) :
    uJ E j b 0 = isq 1 * (if b = 0 then ph E j else star (ph E j)) := by
  have hph : ((cR E j : ℝ) : ℂ) - Complex.I * ((sR E j : ℝ) : ℂ) = ph E j := by
    apply Complex.ext <;> simp [cR, sR]
  have hph' : ((cR E j : ℝ) : ℂ) + Complex.I * ((sR E j : ℝ) : ℂ) = star (ph E j) := by
    apply Complex.ext <;> simp [cR, sR]
  have hH : ∀ t : ZMod 2, matH t 0 = isq 1 := by
    intro t; simp [matH, isq, sgn]
  rw [uJ, Gadget.rotD, sigZ, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.diagonal_mul, hH]
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases hb with rfl | rfl
  · simp only [sgn, smul_eq_mul, ite_true]
    rw [← hph]; ring
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [sgn, smul_eq_mul, h10, ite_false]
    rw [← hph']; ring

/-- The bits of a reference value. -/
def bitsOf (E : ℕ) (y : ZMod (2 ^ E)) : St (Fin E) := fun j => zbit y.val j

theorem uJ_zbit (E v j : ℕ) :
    uJ E j (zbit v j) 0 =
      ph E j * (isq 1 * star (ephase E (if v.testBit j then 2 ^ j else 0))) := by
  rw [uJ_apply_zero]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ j) with h | h
  · have hz : zbit v j = 0 := by simp [zbit, h]
    have ht : v.testBit j = false := by simp [Nat.testBit_eq_decide_div_mod_eq, h]
    rw [hz, ht]
    simp [ephase]
    ring
  · have hz : zbit v j = 1 := by simp [zbit, h]
    have ht : v.testBit j = true := by simp [Nat.testBit_eq_decide_div_mod_eq, h]
    have hsq : ephase E (2 ^ j) = ph E j * ph E j := by
      rw [ph, ← ephase_add, ← two_mul, ephase_two_mul]
    have hu : star (ph E j) * ph E j = 1 := star_ephase_mul (E + 1) (2 ^ j)
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rw [hz, ht]
    simp only [h10, ite_false, ite_true, hsq, star_mul']
    linear_combination (-(isq 1 * star (ph E j))) * hu

/-- **The product of the qubit states is the phase-gradient reference**, up to a global phase. -/
theorem prod_uJ (y : ZMod (2 ^ E)) :
    ∏ j : Fin E, uJ E j (bitsOf E y j) 0 = (∏ j : Fin E, ph E j) * Gradient.gradState E y := by
  rw [show (∏ j : Fin E, uJ E j (bitsOf E y j) 0) =
      ∏ j ∈ Finset.range E, uJ E j (zbit y.val j) 0 from
        Fin.prod_univ_eq_prod_range (fun j => uJ E j (zbit y.val j) 0) E,
    show (∏ j : Fin E, ph E j) = ∏ j ∈ Finset.range E, ph E j from
        Fin.prod_univ_eq_prod_range (fun j => ph E j) E,
    Gradient.gradState_factor, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => uJ_zbit E y.val j

theorem bitsOf_injective (E : ℕ) : Function.Injective (bitsOf E) := by
  intro y y' h
  have h1 := sum_zbit y.val E
  have h2 := sum_zbit y'.val E
  rw [Nat.mod_eq_of_lt (ZMod.val_lt y)] at h1
  rw [Nat.mod_eq_of_lt (ZMod.val_lt y')] at h2
  have hv : y.val = y'.val := by
    rw [← h1, ← h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have := congrFun h ⟨i, hi⟩
    simp only [bitsOf] at this
    rw [this]
  exact ZMod.val_injective _ hv

theorem bitsOf_bijective (E : ℕ) : Function.Bijective (bitsOf E) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨bitsOf_injective E, ?_⟩
  simp [ZMod.card]

/-- The reference values as their bits. -/
noncomputable def bitsE (E : ℕ) : ZMod (2 ^ E) ≃ St (Fin E) :=
  Equiv.ofBijective _ (bitsOf_bijective E)

/-! ### Preparing every reference qubit -/

/-- **The preparation of the reference**: on each reference qubit `j` of `l`, the Hadamard and the
coefficient rotation with coefficients `ab j`. -/
noncomputable def prepW (r : ℕ) (ab : Fin E → ℤ × ℤ) : List (Fin E) → ECirc (Wf X E r)
  | [] => []
  | j :: l => (oneQ r (ab j).1 (ab j).2).map (ιJ j) ++ prepW r ab l

/-- **Coefficients for the reference rotations**: `r`-bit approximations of `c_j` and `s_j`, of
magnitude at most `2^r`. -/
def CoefOK (r E : ℕ) (ab : Fin E → ℤ × ℤ) : Prop :=
  ∀ j : Fin E, (ab j).1.natAbs ≤ 2 ^ r ∧ (ab j).2.natAbs ≤ 2 ^ r ∧
    |((ab j).1 : ℝ) / 2 ^ r - cR E j| ≤ 1 / 2 ^ r ∧ |((ab j).2 : ℝ) / 2 ^ r - sR E j| ≤ 1 / 2 ^ r

/-- **The preparation implements the product of the qubit gates**, with the errors of the rounds
added. -/
theorem prepW_impl {ab : Fin E → ℤ × ℤ} (hab : CoefOK r E ab) :
    ∀ l : List (Fin E), l.Nodup →
      Impl (bE X E r) (prepW (X := X) r ab l).eval
        ((1 : Matrix (St X) (St X) ℂ) ⊗ₖ prodWires (fun j : Fin E => uJ E j) l)
        (l.length * (8 * (1 / 2 ^ r)))
  | [], _ => by
    show Impl (bE X E r) (ECirc.eval []) ((1 : Matrix (St X) (St X) ℂ) ⊗ₖ
      prodWires (fun j : Fin E => uJ E j) []) (([] : List (Fin E)).length * (8 * (1 / 2 ^ r)))
    rw [ECirc.eval_nil, prodWires, Matrix.one_kronecker_one, List.length_nil, Nat.cast_zero,
      zero_mul]
    exact Impl.of_eq (by rw [Matrix.one_mul, Matrix.mul_one])
  | j :: l, hl => by
    have h1 := stepJ_impl (X := X) j (hab j).1 (hab j).2.1 (cR_sq_add E j) (hab j).2.2.1
      (hab j).2.2.2
    have h2 := prepW_impl hab l (List.nodup_cons.1 hl).2
    have hG : ‖(1 : Matrix (St X) (St X) ℂ) ⊗ₖ onWire j (uJ E j)‖ ≤ 1 :=
      norm_le_one_of_mem_unitaryGroup (kronecker_mem_unitary (Submonoid.one_mem _)
        (onWire_mem_unitaryGroup (uJ_mem E j)))
    have h := Impl.append h1 h2 hG
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul] at h
    rw [prepW, prodWires, List.length_cons]
    refine h.mono (le_of_eq ?_)
    push_cast; ring

theorem length_prepW_le (ab : Fin E → ℤ × ℤ) :
    ∀ l : List (Fin E), (prepW (X := X) r ab l).length ≤ l.length * (2742 * r + 4587)
  | [] => by simp [prepW]
  | j :: l => by
    have h1 := length_oneQ_le (r := r) (ab j).1 (ab j).2
    have h2 := length_prepW_le ab l
    rw [prepW, List.length_append, ECirc.length_map, List.length_cons]
    nlinarith

/-- The column of the prepared reference: the data, and the product of the qubit states. -/
theorem prep_col (x' x : St X) (y : St (Fin E)) :
    (((1 : Matrix (St X) (St X) ℂ) ⊗ₖ prodWires (fun j : Fin E => uJ E j) (List.finRange E)) *
      basisEmb (fun x : St X => (x, (0 : St (Fin E))))) (x', y) x =
      if x' = x then ∏ j : Fin E, uJ E j (y j) 0 else 0 := by
  rw [mul_basisEmb_apply, Matrix.kroneckerMap_apply, prodWires_apply _ _ (List.nodup_finRange E),
    ite_eq_left (fun w hw => absurd (List.mem_finRange w) hw), Matrix.one_apply,
    Fin.prod_univ_def]
  simp only [Pi.zero_apply]
  split_ifs <;> simp

/-! ### The prepared reference is the phase-gradient reference -/

/-- **The data encoding**: the data on the system wires, every other wire clean. -/
def dE (X : Type*) (E r : ℕ) : Enc (St X) (Wf X E r) where
  enc x := Sum.elim (Sum.elim (Sum.elim x 0) 0) 0
  dec z := fun v => z (.inl (.inl (.inl v)))
  dec_enc _ := rfl

/-- The transforms' wires among the circuit's wires, every other wire clean. -/
def liftZ (z : St (Xg X E)) : St (Wf X E r) := Sum.elim (Sum.elim z 0) 0

/-- A circuit on the transforms' wires among the circuit's wires. -/
def liftC (c : ECirc (Xg X E)) : ECirc (Wf X E r) :=
  (c.map (Sum.inl : Xg X E → Xs X E r)).map (Sum.inl : Xs X E r → Wf X E r)

@[simp] theorem length_liftC (c : ECirc (Xg X E)) : (liftC (r := r) c).length = c.length := by
  simp only [liftC, ECirc.length_map]

theorem fill_mul {A B : Type*} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]
    (c : ECirc A) :
    (c.map (Sum.inl : A → A ⊕ B)).eval * basisEmb (fun x : St A => (Sum.elim x 0 : St (A ⊕ B))) =
      basisEmb (fun x : St A => (Sum.elim x 0 : St (A ⊕ B))) * c.eval := by
  have hfill : (fun x : St A => (Sum.elim x 0 : St (A ⊕ B))) =
      fun x => (sumSt A B).symm (x, 0) := by
    funext x; rfl
  rw [hfill, ECirc.eval_map_inl, submatrix_equiv_mul_basisEmb, kron_one_mul_basisEmb_pair,
    Matrix.submatrix_mul _ _ _ (id : St A → St A) _ Function.bijective_id, Matrix.submatrix_id_id,
    basisEmb_submatrix_equiv]

/-- **A lifted circuit acts on the clean lift** as the circuit. -/
theorem liftC_mul (c : ECirc (Xg X E)) :
    (liftC (r := r) c).eval * basisEmb (liftZ (X := X) (E := E) (r := r)) =
      basisEmb (liftZ (X := X) (E := E) (r := r)) * c.eval := by
  have h : (basisEmb (liftZ (X := X) (E := E) (r := r)) : Matrix (St (Wf X E r)) (St (Xg X E)) ℂ) =
      basisEmb (fun w : St (Xs X E r) => (Sum.elim w 0 : St (Wf X E r))) *
        basisEmb (fun z : St (Xg X E) => (Sum.elim z 0 : St (Xs X E r))) := by
    rw [Elem.basisEmb_mul_basisEmb]; rfl
  rw [h, liftC, ← Matrix.mul_assoc, fill_mul, Matrix.mul_assoc, fill_mul, Matrix.mul_assoc]

theorem liftZ_gEnc (x : St X) (y : ZMod (2 ^ E)) :
    liftZ (r := r) ((gEnc E).enc (x, y)) = (bE X E r).enc (x, bitsOf E y) := by
  funext w
  rcases w with ((v | k) | i) | k
  · rfl
  · show refSt E y k = refBits E (bitsOf E y) k
    unfold refSt refBits bitsOf
    split_ifs <;> rfl
  · rfl
  · rfl

theorem basisEmb_mul_apply' {Q Z R : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq Z]
    {e : Q → Z} {d : Z → Q} (hd : ∀ q, d (e q) = q) (C : Matrix Q R ℂ) (z : Z) (q : R) :
    (basisEmb e * C) z q = if z = e (d z) then C (d z) q else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (d z)]
    · simp [basisEmb, ← h]
    · intro b _ hb
      have : z ≠ e b := fun e' => hb (by rw [e', hd])
      simp [basisEmb, this]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    have : z ≠ e b := fun e' => h (by rw [e', hd])
    simp [basisEmb, this]

/-- **The lifted phase-gradient reference**, with the global phase `∏ⱼ e^{iπ 2^j/2^E}` of the
preparation. -/
noncomputable def refG (X : Type*) [Fintype X] [DecidableEq X] (E r : ℕ) :
    Matrix (St (Wf X E r)) (St X) ℂ :=
  (∏ j : Fin E, ph E j) • (basisEmb (liftZ (X := X) (E := E) (r := r)) * refJ E)

/-- **The prepared column is the lifted phase-gradient reference**, up to the global phase. -/
theorem prep_state :
    (bE X E r).emb * (((1 : Matrix (St X) (St X) ℂ) ⊗ₖ
      prodWires (fun j : Fin E => uJ E j) (List.finRange E)) *
        basisEmb (fun x : St X => (x, (0 : St (Fin E))))) = refG X E r := by
  have hβ : basisEmb (liftZ (X := X) (E := E) (r := r)) * (gEnc (X := X) E).emb =
      (bE X E r).emb * basisEmb (fun q : St X × ZMod (2 ^ E) => (q.1, bitsOf E q.2)) := by
    rw [Enc.emb, Enc.emb, Elem.basisEmb_mul_basisEmb, Elem.basisEmb_mul_basisEmb]
    exact congrArg basisEmb (funext fun q => liftZ_gEnc q.1 q.2)
  have hR : basisEmb (liftZ (X := X) (E := E) (r := r)) * refJ (X := X) E =
      (bE X E r).emb * (basisEmb (fun q : St X × ZMod (2 ^ E) => (q.1, bitsOf E q.2)) *
        Gradient.refPort (Gradient.gradState E)) := by
    rw [refJ, ← Matrix.mul_assoc, hβ, Matrix.mul_assoc]
  rw [refG, hR, ← Matrix.mul_smul]
  congr 1
  ext ⟨x', y⟩ x
  obtain ⟨y', rfl⟩ := (bitsOf_bijective E).2 y
  have hd : ∀ q : St X × ZMod (2 ^ E), (q.1, (bitsE E).symm (bitsOf E q.2)) = q := by
    intro q
    obtain ⟨u, v⟩ := q
    simp only [Prod.mk.injEq, true_and]
    exact (bitsE E).symm_apply_apply v
  have hs : (bitsE E).symm (bitsOf E y') = y' := (bitsE E).symm_apply_apply y'
  have hrhs : (((basisEmb fun q : St X × ZMod (2 ^ E) => (q.1, bitsOf E q.2)) :
      Matrix (St X × St (Fin E)) (St X × ZMod (2 ^ E)) ℂ) *
        Gradient.refPort (Gradient.gradState E) : Matrix (St X × St (Fin E)) (St X) ℂ)
          (x', bitsOf E y') x =
      if x' = x then Gradient.gradState E y' else 0 := by
    rw [basisEmb_mul_apply' (e := fun q : St X × ZMod (2 ^ E) => (q.1, bitsOf E q.2))
      (d := fun p : St X × St (Fin E) => (p.1, (bitsE E).symm p.2)) hd, hs, ite_eq_left rfl,
      Gradient.refPort, Matrix.of_apply]
  rw [prep_col, Matrix.smul_apply, hrhs, smul_eq_mul, prod_uJ]
  split_ifs <;> simp

/-- **The preparation error**: the prepared reference is within `E·8·2^{-r}` of the lifted
phase-gradient reference times the global phase. -/
theorem prep_err {ab : Fin E → ℤ × ℤ} (hab : CoefOK r E ab) :
    ‖(prepW (X := X) r ab (List.finRange E)).eval * (dE X E r).emb - refG X E r‖ ≤
      E * (8 * (1 / 2 ^ r)) := by
  have h := prepW_impl (X := X) hab (List.finRange E) (List.nodup_finRange E)
  rw [List.length_finRange] at h
  unfold Impl at h
  have hK : ‖(basisEmb (fun x : St X => (x, (0 : St (Fin E)))) :
      Matrix (St X × St (Fin E)) (St X) ℂ)‖ ≤ 1 :=
    norm_basisEmb_le (fun x x' e => congrArg Prod.fst e)
  have hd : (bE X E r).emb * basisEmb (fun x : St X => (x, (0 : St (Fin E)))) = (dE X E r).emb := by
    rw [Enc.emb, Enc.emb, Elem.basisEmb_mul_basisEmb]
    congr 1; funext x
    show Sum.elim (Sum.elim (Sum.elim x (refBits E 0)) 0) 0 = Sum.elim (Sum.elim (Sum.elim x 0) 0) 0
    congr 3
    funext k; unfold refBits; split_ifs <;> rfl
  rw [← prep_state, ← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul]
  calc _ ≤ ‖(prepW (X := X) r ab (List.finRange E)).eval * (bE X E r).emb - (bE X E r).emb *
        ((1 : Matrix (St X) (St X) ℂ) ⊗ₖ prodWires (fun j : Fin E => uJ E j) (List.finRange E))‖ *
          ‖(basisEmb (fun x : St X => (x, (0 : St (Fin E)))) :
            Matrix (St X × St (Fin E)) (St X) ℂ)‖ := norm_mul_le' _ _
    _ ≤ E * (8 * (1 / 2 ^ r)) * 1 := mul_le_mul h hK (norm_nonneg _) (by positivity)
    _ = E * (8 * (1 / 2 ^ r)) := mul_one _

/-! ### Transforms with the prepared reference -/

/-- **A transform with the prepared reference**: prepare the reference, run the circuit on the
transforms' wires, unprepare the reference. -/
noncomputable def refConj (r : ℕ) (ab : Fin E → ℤ × ℤ) (c : ECirc (Xg X E)) : ECirc (Wf X E r) :=
  prepW r ab (List.finRange E) ++ liftC c ++ ECirc.adj (prepW r ab (List.finRange E))

/-- **The preparation error is paid twice.** A circuit on the transforms' wires that acts as `C'`
on the ideal phase-gradient reference, conjugated by the preparation of the reference, acts as `C'`
on clean references, with error `2·E·8·2^{-r}`. -/
theorem refConj_impl {ab : Fin E → ℤ × ℤ} (hab : CoefOK r E ab) {c : ECirc (Xg X E)}
    {C' : Matrix (St X) (St X) ℂ} (hkick : c.eval * refJ E = refJ E * C') (hC' : ‖C'‖ ≤ 1) :
    Impl (dE X E r) (refConj r ab c).eval C' (2 * (E * (8 * (1 / 2 ^ r)))) := by
  have hP := ECirc.eval_mem_unitaryGroup (prepW (X := X) r ab (List.finRange E))
  have hC : ‖(liftC (r := r) c).eval‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (ECirc.eval_mem_unitaryGroup _)
  have hk : (liftC (r := r) c).eval * refG X E r = refG X E r * C' := by
    rw [refG, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, liftC_mul, Matrix.mul_assoc,
      hkick, ← Matrix.mul_assoc]
  have h := Gadget.prep_telescope hP hC hC' hk (prep_err hab)
  unfold Impl
  rw [refConj, ECirc.eval_append, ECirc.eval_append, ECirc.eval_adj]
  simpa only [Matrix.mul_assoc] using h

theorem fourS_norm_le {l : List X} (hnd : l.Nodup) : ‖fourS l‖ ≤ 1 := by
  rw [fourS_eq hnd]
  exact norm_le_one_of_mem_unitaryGroup
    (Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) (fourL_mem_unitaryGroup hnd))

/-- **The binary Fourier transform with the prepared reference** (H.4): the gate list of the
transform, conjugated by the reference preparation, implements the bit-reversed Fourier transform on
the data wires `l` with clean references, with error `2·E·8·2^{-r}`. -/
theorem refQft_impl {ab : Fin E → ℤ × ℤ} (hab : CoefOK r E ab) {l : List X} (hnd : l.Nodup)
    (hlen : l.length ≤ E) :
    Impl (dE X E r) (refConj r ab (qftW E l)).eval (fourL l) (2 * (E * (8 * (1 / 2 ^ r)))) :=
  refConj_impl hab (qftW_mul_refJ hnd hlen)
    (norm_le_one_of_mem_unitaryGroup (fourL_mem_unitaryGroup hnd))

/-- **The Fourier transform with the output in order, with the prepared reference.** -/
theorem refQftS_impl {ab : Fin E → ℤ × ℤ} (hab : CoefOK r E ab) {l : List X} (hnd : l.Nodup)
    (hlen : l.length ≤ E) :
    Impl (dE X E r) (refConj r ab (qftWS E l)).eval (fourS l) (2 * (E * (8 * (1 / 2 ^ r)))) :=
  refConj_impl hab (qftWS_mul_refJ hnd hlen) (fourS_norm_le hnd)

/-! ### Coefficients and resources -/

theorem round_ok (r : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    (round ((2 : ℝ) ^ r * t)).natAbs ≤ 2 ^ r ∧
      |((round ((2 : ℝ) ^ r * t) : ℤ) : ℝ) / 2 ^ r - t| ≤ 1 / 2 ^ r := by
  have hN : (0 : ℝ) < 2 ^ r := by positivity
  have h1 := abs_sub_round ((2 : ℝ) ^ r * t)
  have hx : |(2 : ℝ) ^ r * t| ≤ 2 ^ r := by
    rw [abs_mul, abs_of_pos hN]
    nlinarith [abs_nonneg t]
  constructor
  · have h2 : |((round ((2 : ℝ) ^ r * t) : ℤ) : ℝ)| < 2 ^ r + 1 := by
      have := abs_sub_abs_le_abs_sub ((round ((2 : ℝ) ^ r * t) : ℤ) : ℝ) ((2 : ℝ) ^ r * t)
      rw [abs_sub_comm] at h1
      linarith
    have h3 : (((round ((2 : ℝ) ^ r * t)).natAbs : ℕ) : ℝ) < ((2 ^ r + 1 : ℕ) : ℝ) := by
      simp only [Nat.cast_natAbs, Int.cast_abs]
      push_cast
      exact h2
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h3)
  · have e : ((round ((2 : ℝ) ^ r * t) : ℤ) : ℝ) / 2 ^ r - t =
        -(((2 : ℝ) ^ r * t - round ((2 : ℝ) ^ r * t)) / 2 ^ r) := by
      field_simp
      ring
    rw [e, abs_neg, abs_div, abs_of_pos hN]
    gcongr
    linarith

/-- The rounded coefficients `(⌊2^r c_j⌉, ⌊2^r s_j⌉)`. -/
noncomputable def abR (r E : ℕ) (j : Fin E) : ℤ × ℤ :=
  (round ((2 : ℝ) ^ r * cR E j), round ((2 : ℝ) ^ r * sR E j))

/-- **The rounded coefficients are admissible**, so the hypotheses of the reference preparation can
be met. -/
theorem abR_ok (r E : ℕ) : CoefOK r E (abR r E) := by
  intro j
  have hc : |cR E j| ≤ 1 := by
    have := Complex.abs_re_le_norm (ph E j)
    rw [ph, norm_ephase] at this
    exact this
  have hs : |sR E j| ≤ 1 := by
    have := Complex.abs_im_le_norm (ph E j)
    rw [ph, norm_ephase] at this
    rw [sR, abs_neg]
    exact this
  obtain ⟨h1, h2⟩ := round_ok r hc
  obtain ⟨h3, h4⟩ := round_ok r hs
  exact ⟨h1, h3, h2, h4⟩

/-- **The gates of a transform with the prepared reference**: two preparations of `E` qubits, each
`O(r)` gates, and the transform. -/
theorem length_refConj_le (ab : Fin E → ℤ × ℤ) (c : ECirc (Xg X E)) :
    (refConj r ab c).length ≤ 2 * E * (2742 * r + 4587) + c.length := by
  have h := length_prepW_le (X := X) (r := r) ab (List.finRange E)
  rw [List.length_finRange] at h
  simp only [refConj, List.length_append, length_liftC, ECirc.adj, List.length_reverse,
    List.length_map]
  nlinarith

/-- **The wires of a transform with the prepared reference**: the data, `O(E)` reference and
workspace wires, and `O(r)` wires of the coefficient rotations. -/
theorem card_Wf : Fintype.card (Wf X E r) = Fintype.card X + 9 * E + 12 * r + 18 := by
  rw [Fintype.card_eq_nat_card, Nat.card_sum, Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, gW, nW]
  ring

end RefP

end Refined

end LinearQuerySynthesis
