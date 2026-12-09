/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CoefGates

/-!
# Controlled circuits in elementary gates (Appendix H.4)

In H.4 an operation is conditioned on an additional bit by controlling its entire gate sequence,
overall sign included, so that it is the identity on the inactive branch: a controlled Hadamard by
conjugating a controlled `σ_z` with `𝓗 = (SH)T(SH)†` (the identity `𝓗 σ_z 𝓗† = H` of the section on
the uniform elementary-gate implementation), a
controlled `T` by applying `T` to a computed AND and erasing the AND, and the count grows by a
constant factor. Here every circuit of `H`, `T`, `T†` and CNOT gates is controlled gate by gate,
exactly, with one clean ancilla.

* `calH = S H T H S†` (`S = T²`), `calH_apply`, **`calH_Z`**: `calH σ_z calH† = H` (the
  conjugation of `σ_z` halfway towards `σ_x`; the scalar phase of `T` cancels).
* The wires `Wc W = W ⊕ Fin 2`: the circuit's wires, the control `cq` and the ancilla `an`; the
  encoding `cE W` of the control bit and the circuit's wires with the ancilla clean; the controlled
  operator `cM M = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ M` (`cM_mul`).
* `ctrlG`: the controlled `H` (matrix product `calH · CZ · calH†`, executed chronologically as `calH†`, `CZ`, `calH` on the target), the controlled `T` and `T†`
  (`T` on a computed AND, erased), and the controlled CNOT (a Toffoli). **`ctrlG_mul`**: each is
  exactly `cM` of the gate on the encoding.
* `ctrlC c`, **`ctrlC_mul`**: the controlled circuit is exactly `cM c.eval`; **`length_ctrlC_le`**:
  at most `39` gates per gate.
* **`Impl.ctrlC`**: a circuit implementing `G` to `ε` gives a controlled circuit implementing
  `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ G` to `ε`; **`ctrlRound_impl`**: the coefficient rotation of `CoefG`
  conditioned on a bit, `8·2^{-r}` with at most `39(2666r + 4396)` gates.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace CtrlG

open Matrix SLC Elem CoefG

/-! ### The conjugated `T` -/

/-- `𝓗 = (S H) T (S H)†` with `S = T²`. -/
noncomputable def calH : Matrix (ZMod 2) (ZMod 2) ℂ :=
  matT * matT * matH * matT * matH * matTdg * matTdg

theorem z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem ω_mul_conj : ω * (starRingEnd ℂ) ω = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ω,
    show (Real.pi / 4 : ℂ) * Complex.I = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem conj_ω_sq : (starRingEnd ℂ) ω ^ 2 = -Complex.I := by
  rw [← map_pow, ω_sq, Complex.conj_I]

theorem calH_apply (a b : ZMod 2) : calH a b =
    if a = b then (1 + ω) / 2 else if a = 0 then Complex.I * (ω - 1) / 2
      else Complex.I * (1 - ω) / 2 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := sqrt_two_inv_sq
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hω2 := ω_sq
  have hωc := ω_mul_conj
  have hc2 := conj_ω_sq
  simp only [calH, matT, matTdg, Matrix.mul_apply, sum_zmod2, matH, of_apply]
  rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl <;>
    simp [tph, sgn, hv1, h1]
  · linear_combination (1 + ω) * hs
  · linear_combination ((starRingEnd ℂ) ω ^ 2 * (1 - ω)) * hs + ((1 - ω) / 2) * hc2
  · linear_combination (ω ^ 2 * (1 - ω)) * hs + ((1 - ω) / 2) * hω2
  · linear_combination ((ω * (starRingEnd ℂ) ω) ^ 2 * (1 + ω)) * hs +
      ((1 + ω) * (ω * (starRingEnd ℂ) ω + 1) / 2) * hωc

/-- **`𝓗 σ_z 𝓗† = H`.** -/
theorem calH_Z : calH * diagonal sgn * calHᴴ = matH := by
  have hω : ω = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := Elem.ω_eq
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ≠ 0 := by positivity
  ext a b
  simp only [Matrix.mul_apply, sum_zmod2, conjTranspose_apply, calH_apply,
    diagonal_apply, matH, of_apply]
  rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl <;> simp [sgn] <;> rw [hω] <;>
    apply Complex.ext <;> simp <;> field_simp <;> ring_nf <;> simp <;> ring

theorem calH_mem : calH ∈ unitaryGroup (ZMod 2) ℂ := by
  have hT := matT_mem_unitaryGroup
  have hH := matH_mem_unitaryGroup
  have hTd := matTdg_mem_unitaryGroup
  unfold calH
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ hT hT) hH) hT) hH) hTd) hTd

theorem calH_mul_conj : calH * calHᴴ = 1 := by
  rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 calH_mem

/-! ### The controlled wires -/

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **The wires of a controlled circuit**: the circuit's wires, the control and the ancilla. -/
abbrev Wc (W : Type*) := W ⊕ Fin 2

/-- The control wire. -/
def cq : Wc W := .inr 0

/-- The clean ancilla. -/
def an : Wc W := .inr 1

theorem cq_ne_an : (cq : Wc W) ≠ an := by simp [cq, an]

theorem inl_ne_cq (w : W) : (Sum.inl w : Wc W) ≠ cq := by simp [cq]

theorem inl_ne_an (w : W) : (Sum.inl w : Wc W) ≠ an := by simp [an]

/-- The control bit and the clean ancilla. -/
def ctlSt (b : ZMod 2) : St (Fin 2) := fun i => if i = 0 then b else 0

/-- **The encoding of a controlled circuit**: the control bit and the circuit's wires, the ancilla
clean. -/
def cE (W : Type*) : Enc (ZMod 2 × St W) (Wc W) where
  enc q := Sum.elim q.2 (ctlSt q.1)
  dec z := (z cq, fun w => z (.inl w))
  dec_enc q := by
    obtain ⟨b, x⟩ := q
    rfl

theorem cE_enc_cq (q : ZMod 2 × St W) : (cE W).enc q cq = q.1 := rfl

theorem cE_enc_an (q : ZMod 2 × St W) : (cE W).enc q an = 0 := rfl

theorem cE_enc_inl (q : ZMod 2 × St W) (w : W) : (cE W).enc q (.inl w) = q.2 w := rfl

/-- **The controlled operator** `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ M`. -/
noncomputable def cM (M : Matrix (St W) (St W) ℂ) : Matrix (ZMod 2 × St W) (ZMod 2 × St W) ℂ :=
  ctrl fun b => if b = 1 then M else 1

theorem cM_mul (M N : Matrix (St W) (St W) ℂ) : cM M * cM N = cM (M * N) := by
  rw [cM, cM, ctrl_mul_ctrl, cM]
  congr 1
  funext b
  split_ifs <;> simp

theorem cM_one : cM (1 : Matrix (St W) (St W) ℂ) = 1 := by
  rw [cM]
  rw [show (fun b : ZMod 2 => if b = 1 then (1 : Matrix (St W) (St W) ℂ) else 1) = fun _ => 1 by
    funext b; split_ifs <;> rfl, ctrl_one]

/-! ### The controlled gates -/

/-- `𝓗` on wire `t`, the first gate first. -/
def calHW {V : Type*} (t : V) : ECirc V := [.Tdg t, .Tdg t, .H t, .T t, .H t, .T t, .T t]

/-- `𝓗†` on wire `t`. -/
def calHdW {V : Type*} (t : V) : ECirc V := [.Tdg t, .Tdg t, .H t, .Tdg t, .H t, .T t, .T t]

theorem eval_calHW {V : Type*} [Fintype V] [DecidableEq V] (t : V) :
    (calHW t).eval = onWire t calH := by
  simp only [calHW, ECirc.eval_cons, ECirc.eval_nil, Matrix.one_mul, EG.mat, onWire_mul, calH,
    Matrix.mul_assoc]

theorem calH_conjTranspose :
    calHᴴ = matT * matT * matH * matTdg * matH * matTdg * matTdg := by
  have hT : matTᴴ = matTdg := matTdg_eq.symm
  have hTd : matTdgᴴ = matT := by
    rw [matTdg_eq, conjTranspose_conjTranspose]
  simp only [calH, conjTranspose_mul, hT, hTd, matH_conjTranspose, Matrix.mul_assoc]

theorem eval_calHdW {V : Type*} [Fintype V] [DecidableEq V] (t : V) :
    (calHdW t).eval = onWire t calHᴴ := by
  rw [calH_conjTranspose]
  simp only [calHdW, ECirc.eval_cons, ECirc.eval_nil, Matrix.one_mul, EG.mat, onWire_mul,
    Matrix.mul_assoc]

/-- **The controlled gates**: the controlled `H` by conjugating a controlled `σ_z`, the
controlled `T` and `T†` on a computed AND, the controlled CNOT as a Toffoli. -/
def ctrlG : EG W → ECirc (Wc W)
  | .H t => calHdW (.inl t) ++ czW cq (.inl t) ++ calHW (.inl t)
  | .T t => ccxW cq (.inl t) an ++ [.T an] ++ ccxW cq (.inl t) an
  | .Tdg t => ccxW cq (.inl t) an ++ [.Tdg an] ++ ccxW cq (.inl t) an
  | .CNOT a b => if a = b then [] else ccxW cq (.inl a) (.inl b)

theorem length_ctrlG_le (g : EG W) : (ctrlG g).length ≤ 39 := by
  cases g with
  | H t => simp [ctrlG, calHW, calHdW, czW]
  | T t => simp [ctrlG, length_ccxW]
  | Tdg t => simp [ctrlG, length_ccxW]
  | CNOT a b =>
    simp only [ctrlG]
    split_ifs
    · simp
    · rw [length_ccxW]; omega

/-- **A one-qubit gate on a circuit wire controlled by the control wire**, on the codes. -/
theorem ctrlW_inl_mul_cE (t : W) (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    ctrlW (Sum.inl t : Wc W) (fun ρ => if ρ ⟨cq, (inl_ne_cq t).symm⟩ = 1 then U else 1) *
      (cE W).emb = (cE W).emb * cM (onWire t U) := by
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  ext z ⟨b, x⟩
  rw [Enc.emb, mul_basisEmb_apply, basisEmb_mul_apply_of_leftInv (cE W).dec_enc, ctrlW_apply,
    cM, ctrl_apply]
  by_cases hz : ∀ w, w ≠ (Sum.inl t : Wc W) → z w = (cE W).enc (b, x) w
  · have hcode : z = (cE W).enc ((cE W).dec z) := by
      funext w
      rcases w with v | i
      · rfl
      · have hi := hz (.inr i) (by simp)
        rw [hi]
        show ctlSt b i = (cE W).enc (z cq, fun w => z (.inl w)) (.inr i)
        rw [show z cq = b from hz cq (inl_ne_cq t).symm]
        rfl
    have hb : ((cE W).dec z).1 = b := hz cq (inl_ne_cq t).symm
    have hb' : z cq = b := hb
    rw [ite_eq_left hz, ite_eq_left hcode, ite_eq_left hb, hb]
    show (if z cq = 1 then U else 1) (z (.inl t)) (x t) =
      (if b = 1 then onWire t U else 1) (fun w => z (.inl w)) x
    rw [hb']
    have hagree : ∀ w, w ≠ t → z (.inl w) = x w := fun w hw =>
      hz (.inl w) (fun e => hw (Sum.inl_injective e))
    rcases z2 b with rfl | rfl
    · simp only [h01, ↓reduceIte, one_apply]
      congr 1
      apply propext
      constructor
      · intro h; funext w; by_cases hw : w = t
        · subst hw; exact h
        · exact hagree w hw
      · intro h; exact congrFun h t
    · simp only [↓reduceIte]
      rw [onWire_apply, ite_eq_left hagree]
  · rw [ite_eq_right hz]
    by_cases hcode : z = (cE W).enc ((cE W).dec z)
    · rw [ite_eq_left hcode]
      by_cases hb : ((cE W).dec z).1 = b
      · rw [ite_eq_left hb, hb]
        have hne : ¬ ∀ w, w ≠ t → z (.inl w) = x w := by
          intro h
          apply hz
          intro w hw
          rcases w with v | i
          · exact h v (fun e => hw (by rw [e]))
          · rw [hcode]
            show ctlSt ((cE W).dec z).1 i = ctlSt b i
            rw [hb]
        show (0 : ℂ) = (if b = 1 then onWire t U else 1) (fun w => z (.inl w)) x
        rcases z2 b with rfl | rfl
        · simp only [h01, ↓reduceIte, one_apply]
          rw [ite_eq_right]
          intro h
          exact hne fun w _ => congrFun h w
        · simp only [↓reduceIte]
          rw [onWire_apply, ite_eq_right hne]
      · rw [ite_eq_right hb]
    · rw [ite_eq_right hcode]

/-- **The controlled Hadamard**: `𝓗` conjugating a controlled `σ_z`. -/
theorem eval_ctrlH (t : W) : (ctrlG (.H t)).eval =
    ctrlW (Sum.inl t : Wc W) (fun ρ => if ρ ⟨cq, (inl_ne_cq t).symm⟩ = 1 then matH else 1) := by
  have hne : (cq : Wc W) ≠ Sum.inl t := (inl_ne_cq t).symm
  rw [ctrlG, ECirc.eval_append, ECirc.eval_append, eval_calHW, eval_calHdW, eval_czW hne,
    diagonal_eq_ctrlW (Sum.inl t)]
  simp only [split_symm_apply_ne hne, split_symm_apply_self]
  simp only [onWire, ctrlW_mul]
  congr 1
  funext ρ
  rcases z2 (ρ ⟨cq, hne⟩) with h | h
  · rw [h]
    have e : (diagonal fun b : ZMod 2 => sgn (0 * b)) = 1 := by
      rw [← diagonal_one]; congr 1; funext b; simp [sgn]
    rw [e, Matrix.one_mul, calH_mul_conj, ite_eq_right (by decide)]
  · rw [h, ite_eq_left rfl]
    have e : (diagonal fun b : ZMod 2 => sgn (1 * b)) = diagonal sgn := by
      congr 1; funext b; rw [one_mul]
    rw [e, ← Matrix.mul_assoc, calH_Z]

theorem cM_diagonal (d : St W → ℂ) :
    cM (diagonal d) = diagonal fun q : ZMod 2 × St W => if q.1 = 1 then d q.2 else 1 := by
  ext ⟨b, x⟩ ⟨b', x'⟩
  simp only [cM, ctrl_apply, diagonal_apply, Prod.mk.injEq]
  by_cases hb : b = b'
  · subst hb
    by_cases h1 : b = 1 <;> by_cases hx : x = x' <;> simp [h1, hx, one_apply]
  · simp [hb]

/-- The controlled permutation of a permutation of the circuit's wires. -/
def ctrlPerm (π : Equiv.Perm (St W)) : Equiv.Perm (ZMod 2 × St W) where
  toFun q := (q.1, if q.1 = 1 then π q.2 else q.2)
  invFun q := (q.1, if q.1 = 1 then π.symm q.2 else q.2)
  left_inv q := by
    obtain ⟨c, x⟩ := q
    by_cases h : c = 1 <;> simp [h]
  right_inv q := by
    obtain ⟨c, x⟩ := q
    by_cases h : c = 1 <;> simp [h]

theorem cM_permMat (π : Equiv.Perm (St W)) : cM (permMat π) = permMat (ctrlPerm π) := by
  ext ⟨b, x⟩ ⟨b', x'⟩
  simp only [cM, ctrl_apply, permMat_apply, ctrlPerm, Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases hb : b = b'
  · subst hb
    by_cases h1 : b = 1
    · simp [h1, permMat_apply]
    · simp only [h1, ↓reduceIte, true_and, one_apply]
  · simp [hb]

theorem ccx_cE_T (t : W) (q : ZMod 2 × St W) :
    ccxPerm (cq : Wc W) (.inl t) an ((cE W).enc q) =
      Function.update ((cE W).enc q) an (q.1 * q.2 t) := by
  rw [ccxPerm_apply (inl_ne_cq t).symm cq_ne_an (inl_ne_an t), cE_enc_an, cE_enc_cq, cE_enc_inl,
    zero_add]

theorem ccx_update_T (t : W) (q : ZMod 2 × St W) :
    ccxPerm (cq : Wc W) (.inl t) an (Function.update ((cE W).enc q) an (q.1 * q.2 t)) =
      (cE W).enc q := by
  rw [ccxPerm_apply (inl_ne_cq t).symm cq_ne_an (inl_ne_an t), Function.update_self,
    Function.update_of_ne cq_ne_an, Function.update_of_ne (inl_ne_an t), Function.update_idem,
    cE_enc_cq, cE_enc_inl]
  have e : q.1 * q.2 t + q.1 * q.2 t = 0 := by
    generalize q.1 * q.2 t = c; revert c; decide
  rw [e]
  funext w
  by_cases hw : w = an
  · subst hw; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne hw]

/-- **A controlled phase on a computed AND**: the Toffoli into the ancilla, the phase on the
ancilla, the Toffoli again. -/
theorem ctrlPh_mul (t : W) (f : ZMod 2 → ℂ) (hf : f 0 = 1) (g : EG (Wc W))
    (hg : g.mat = onWire an (diagonal f)) :
    (ccxW (cq : Wc W) (.inl t) an ++ [g] ++ ccxW cq (.inl t) an).eval * (cE W).emb =
      (cE W).emb * cM (onWire t (diagonal f)) := by
  have hcx := eval_ccxW (W := Wc W) (inl_ne_cq t).symm cq_ne_an (inl_ne_an t)
  rw [ECirc.eval_append, ECirc.eval_append, hcx, ECirc.eval_singleton, hg, onWire_diagonal,
    onWire_diagonal, cM_diagonal, Matrix.mul_assoc, Matrix.mul_assoc, Enc.emb,
    permMat_mul_basisEmb, diagonal_mul_basisEmb, ← Matrix.mul_assoc, permMat_mul_basisEmb]
  simp only [ccx_cE_T, ccx_update_T, Function.update_self]
  have e : (fun x : ZMod 2 × St W => f (x.1 * x.2 t)) =
      fun q => if q.1 = 1 then f (q.2 t) else 1 := by
    funext q
    rcases z2 q.1 with h | h
    · rw [h, zero_mul, hf, ite_eq_right (by decide)]
    · rw [h, one_mul, ite_eq_left rfl]
  rw [e]

theorem ccx_cE_cnot {a b : W} (hab : a ≠ b) (q : ZMod 2 × St W) :
    ccxPerm (cq : Wc W) (.inl a) (.inl b) ((cE W).enc q) =
      (cE W).enc (ctrlPerm (cnotPerm a b) q) := by
  have hb' : (Sum.inl a : Wc W) ≠ Sum.inl b := fun e => hab (Sum.inl_injective e)
  rw [ccxPerm_apply (inl_ne_cq a).symm (inl_ne_cq b).symm hb']
  obtain ⟨c, x⟩ := q
  funext w
  rcases w with v | i
  · by_cases hv : v = b
    · subst hv
      rw [Function.update_self, cE_enc_cq, cE_enc_inl, cE_enc_inl]
      show x v + c * x a = (if c = 1 then cnotPerm a v x else x) v
      rcases z2 c with rfl | rfl
      · simp
      · simp [cnotPerm_apply hab]
    · rw [Function.update_of_ne (fun e => hv (Sum.inl_injective e)), cE_enc_inl, cE_enc_inl]
      show x v = (if c = 1 then cnotPerm a b x else x) v
      split_ifs
      · rw [cnotPerm_apply hab, Function.update_of_ne hv]
      · rfl
  · rw [Function.update_of_ne (by simp)]
    rfl

/-- **Each controlled gate is exact** on the codes: `cM` of the gate. -/
theorem ctrlG_mul (g : EG W) : (ctrlG g).eval * (cE W).emb = (cE W).emb * cM g.mat := by
  cases g with
  | H t =>
    rw [eval_ctrlH, ctrlW_inl_mul_cE]
    rfl
  | T t =>
    have := ctrlPh_mul t tph (by simp [tph]) (.T an) rfl
    simpa [ctrlG, EG.mat, matT] using this
  | Tdg t =>
    have := ctrlPh_mul t (fun a => star (tph a)) (by simp [tph]) (.Tdg an) rfl
    simpa [ctrlG, EG.mat, matTdg] using this
  | CNOT a b =>
    by_cases hab : a = b
    · subst hab
      simp only [ctrlG, ite_true, ECirc.eval_nil, Matrix.one_mul, EG.mat]
      rw [show cnotPerm a a = 1 by simp [cnotPerm], permMat_one, cM_one, Matrix.mul_one]
    · simp only [ctrlG, hab, ite_false, EG.mat]
      have hb' : (Sum.inl a : Wc W) ≠ Sum.inl b := fun e => hab (Sum.inl_injective e)
      rw [eval_ccxW (inl_ne_cq a).symm (inl_ne_cq b).symm hb', Enc.emb, permMat_mul_basisEmb,
        cM_permMat, basisEmb_mul_permMat]
      congr 1
      funext q
      exact ccx_cE_cnot hab q

/-- **The controlled circuit**: each gate controlled. -/
def ctrlC : ECirc W → ECirc (Wc W)
  | [] => []
  | g :: c => ctrlG g ++ ctrlC c

/-- **The controlled circuit is exact**: on the control bit and the circuit's wires with the
ancilla clean, it is `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ c`. -/
theorem ctrlC_mul : ∀ c : ECirc W, (ctrlC c).eval * (cE W).emb = (cE W).emb * cM c.eval
  | [] => by rw [ctrlC, ECirc.eval_nil, ECirc.eval_nil, cM_one, Matrix.one_mul, Matrix.mul_one]
  | g :: c => by
    rw [ctrlC, ECirc.eval_append, Matrix.mul_assoc, ctrlG_mul, ← Matrix.mul_assoc, ctrlC_mul c,
      Matrix.mul_assoc, cM_mul, ECirc.eval_cons]

/-- **The controls cost a constant factor**: at most `39` gates per gate. -/
theorem length_ctrlC_le : ∀ c : ECirc W, (ctrlC c).length ≤ 39 * c.length
  | [] => by simp [ctrlC]
  | g :: c => by
    have h1 := length_ctrlG_le g
    have h2 := length_ctrlC_le c
    rw [ctrlC, List.length_append, List.length_cons]
    omega

/-! ### Controlled implementations -/

/-- The control bit and an encoded register, the ancilla clean. -/
def ctlE {Y : Type*} (E : Enc Y W) : Enc (ZMod 2 × Y) (Wc W) where
  enc q := (cE W).enc (q.1, E.enc q.2)
  dec z := (((cE W).dec z).1, E.dec ((cE W).dec z).2)
  dec_enc q := by
    obtain ⟨b, y⟩ := q
    simp only [(cE W).dec_enc, E.dec_enc]

/-- **A controlled implementation**: a circuit implementing `G` to `ε` gives a controlled circuit
implementing `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ G` to `ε`. -/
theorem Impl.ctrlC {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Enc Y W} {c : ECirc W}
    {G : Matrix Y Y ℂ} {ε : ℝ} (h : Impl E c.eval G ε) :
    Impl (ctlE E) (CtrlG.ctrlC c).eval (ctrl fun b => if b = 1 then G else 1) ε := by
  have hB : (ctlE E).emb = (cE W).emb * ctrl (fun _ : ZMod 2 => E.emb) := by
    rw [Enc.emb, Enc.emb, Enc.emb, ctrl_basisEmb, basisEmb_mul_basisEmb]
    rfl
  unfold Impl at h ⊢
  have hsub : ∀ (F F' : ZMod 2 → Matrix (St W) Y ℂ), ctrl F - ctrl F' = ctrl fun b => F b - F' b := by
    intro F F'
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [Matrix.sub_apply, ctrl_apply]
    split_ifs <;> simp
  rw [hB, ← Matrix.mul_assoc, ctrlC_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub,
    norm_isometry_mul (cE W).emb_isometry, cM, ctrl_mul_ctrl, ctrl_mul_ctrl, hsub]
  refine Gadget.norm_ctrl_le_of_rect (h.trans' (norm_nonneg _)) fun b => ?_
  rcases z2 b with rfl | rfl
  · simp only [show ¬ ((0 : ZMod 2) = 1) from by decide, ↓reduceIte, Matrix.one_mul,
      Matrix.mul_one, sub_self, norm_zero]
    exact (norm_nonneg _).trans h
  · simpa only [↓reduceIte] using h

/-- **The coefficient rotation conditioned on a bit** (H.4): the controlled round implements
`|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ (⊕_ρ D_ρ)` on clean wires to `8·2^{-r}`. -/
theorem ctrlRound_impl {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} {cw : Fin (2 * r + 5) ↪ X}
    {R : Type*} [Fintype R] [DecidableEq R] (S : Sys r cw R) (k : PK) {c s : R → ℝ}
    (ha : ∀ ρ, (S.a ρ).natAbs ≤ 2 ^ r) (hb : ∀ ρ, (S.b ρ).natAbs ≤ 2 ^ r)
    (hcs : ∀ ρ, c ρ ^ 2 + s ρ ^ 2 = 1)
    (hc : ∀ ρ, |(S.a ρ : ℝ) / 2 ^ r - c ρ| ≤ 1 / 2 ^ r)
    (hs : ∀ ρ, |(S.b ρ : ℝ) / 2 ^ r - s ρ| ≤ 1 / 2 ^ r) :
    Impl (ctlE (cleanE S)) (CtrlG.ctrlC (roundW cw k)).eval
      (ctrl fun b : ZMod 2 => if b = 1 then ctrl (fun ρ => Gadget.rotD (c ρ) (s ρ) (PK.mat k))
        else 1) (8 * (1 / 2 ^ r)) :=
  Impl.ctrlC (roundW_impl S k ha hb hcs hc hs)

theorem length_ctrlRound_le {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (cw : Fin (2 * r + 5) ↪ X) (k : PK) :
    (CtrlG.ctrlC (roundW cw k)).length ≤ 39 * (2666 * r + 4396) :=
  (length_ctrlC_le _).trans (Nat.mul_le_mul_left _ (length_roundW_le cw k))


end CtrlG

end Refined

end LinearQuerySynthesis
