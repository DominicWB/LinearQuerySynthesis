import LinearQuerySynthesis.Elem.WordAct
import LinearQuerySynthesis.Elem.WireGates

/-! # Theorem J.1 in elementary gates: an elementary gate controlled by one wire, exactly -/

/-!
The word-controlled gates of `RecursiveBuffer.wrap` are built from single elementary gates
`H`, `T`, `T†`, CNOT controlled by one wire `c`, with one clean ancilla `a`:

* `cHW c i`: `V†`, `CNOT c i`, `V` on `i` (`V X V† = H`, `vWord_conj`); **`eval_cHW`**: it is the
  Hadamard on `i` controlled by `c`, exactly (no ancilla);
* `cTW c i a`, `cTdgW c i a`: Toffoli `(c, i) → a`, `T` (resp. `T†`) on `a`, Toffoli: the clean
  AND of `c` and `i` takes the phase (**`eval_cTW`**, **`eval_cTdgW`**);
* a controlled CNOT is the Toffoli gate (`eval_ccxW`).

`cEG c a g` is the controlled version of `g`; **`cEG_apply`**: on every basis state with the
ancilla clean, its column is the column of the identity when `c` is `0` and the column of `g`
when `c` is `1`. **`relabel_apply`**: a gate on wires `q: Fin m ↪ W` acts as the gate on `Fin m`
on the bits of `q` and as the identity elsewhere. **`Impl.of_ctrlGate`**: for an encoding whose
codes hold a control bit `ctl` on `c`, a clean ancilla `a`, and are closed under rewriting the
bits of `q` when the control is on, the controlled relabelled gate implements, exactly, the
register matrix `ctrlG E q ctl g.mat` (identity off the control, the gate on the bits of `q` on
the control).
-/

open scoped Matrix

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
open Matrix Elem

section Ctrl

variable {W : Type*} [DecidableEq W] [Fintype W]

/-! ### The controlled gates -/

/-- **Controlled Hadamard**: `V†` on `i`, CNOT `c → i`, `V` on `i`. -/
def cHW (c i : W) : ECirc W := onW i (owAdj vWord) ++ [EG.CNOT c i] ++ onW i vWord

theorem eval_cHW {c i : W} (h : c ≠ i) :
    (cHW c i).eval = ctrlW i fun r => if r ⟨c, h⟩ = 0 then 1 else matH := by
  rw [cHW, ECirc.eval_append, ECirc.eval_append, ECirc.eval_singleton, cnot_mat_eq h, eval_onW,
    eval_onW, owEval_adj, onWire, onWire, ctrlW_mul, ctrlW_mul]
  congr 1
  funext r
  split_ifs with hr
  · rw [Matrix.one_mul, ← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.1 (owEval_mem_unitaryGroup vWord)
  · rw [← Matrix.mul_assoc]; exact vWord_conj

/-- **Controlled `T`**: the clean AND of `c` and `i` on `a`, `T` on `a`, uncompute. -/
def cTW (c i a : W) : ECirc W := ccxW c i a ++ [EG.T a] ++ ccxW c i a

/-- **Controlled `T†`**. -/
def cTdgW (c i a : W) : ECirc W := ccxW c i a ++ [EG.Tdg a] ++ ccxW c i a

theorem ccxPerm_mul_self' (c i a : W) : ccxPerm c i a * ccxPerm c i a = 1 :=
  RCirc.RG.perm_mul_self (RG.CCX c i a)

theorem eval_cTW {c i a : W} (hci : c ≠ i) (hca : c ≠ a) (hia : i ≠ a) :
    (cTW c i a).eval = diagonal fun x => tph (x a + x c * x i) := by
  rw [cTW, ECirc.eval_append, ECirc.eval_append, ECirc.eval_singleton, eval_ccxW hci hca hia,
    EG.mat_T, permMat_diagonal_permMat' _ (ccxPerm_mul_self' c i a)]
  congr 1
  funext x
  rw [ccxPerm_apply hci hca hia, Function.update_self]

theorem eval_cTdgW {c i a : W} (hci : c ≠ i) (hca : c ≠ a) (hia : i ≠ a) :
    (cTdgW c i a).eval = diagonal fun x => star (tph (x a + x c * x i)) := by
  rw [cTdgW, ECirc.eval_append, ECirc.eval_append, ECirc.eval_singleton, eval_ccxW hci hca hia,
    EG.mat_Tdg, permMat_diagonal_permMat' _ (ccxPerm_mul_self' c i a)]
  congr 1
  funext x
  rw [ccxPerm_apply hci hca hia, Function.update_self]

/-- **The gate `g` controlled by the wire `c`**, with the clean ancilla `a` for `T` and `T†`. -/
def cEG (c a : W) : EG W → ECirc W
  | .H i => cHW c i
  | .T i => cTW c i a
  | .Tdg i => cTdgW c i a
  | .CNOT c' t => if c' = t then [] else ccxW c c' t

theorem length_cEG_le (c a : W) (g : EG W) : (cEG c a g).length ≤ 39 := by
  cases g with
  | H i => simp [cEG, cHW, vWord, owAdj]
  | T i => simp [cEG, cTW, length_ccxW]
  | Tdg i => simp [cEG, cTdgW, length_ccxW]
  | CNOT c' t =>
    simp only [cEG]
    split_ifs <;> simp [length_ccxW]

/-- The wires of a gate. -/
def EG.Wires : EG W → W → Prop
  | .H i, w => w = i
  | .T i, w => w = i
  | .Tdg i, w => w = i
  | .CNOT c t, w => w = c ∨ w = t

theorem tph_zero : tph 0 = 1 := by simp [tph]

omit [Fintype W] in
theorem cnotPerm_self' (c : W) : cnotPerm c c = 1 := by simp [cnotPerm]

/-- **The controlled gate, entrywise**: on a column with the ancilla clean, the identity when the
control is `0`, the gate when it is `1`. -/
theorem cEG_apply {c a : W} (hca : c ≠ a) (g : EG W) (hc : ¬ EG.Wires g c) (ha : ¬ EG.Wires g a)
    (x' x : St W) (hx : x a = 0) (hc01 : x c = 0 ∨ x c = 1) :
    (cEG c a g).eval x' x = if x c = 0 then (if x' = x then 1 else 0) else g.mat x' x := by
  cases g with
  | H i =>
    have hci : c ≠ i := hc
    rw [cEG, eval_cHW hci, ctrlW_apply, EG.mat, onWire_apply]
    simp only
    by_cases hoff : ∀ w, w ≠ i → x' w = x w
    · have hxc : x' c = x c := hoff c hci
      rw [ite_eq_left hoff, ite_eq_left hoff]
      simp only [hxc]
      have key : x' i = x i ↔ x' = x := by
        constructor
        · intro hi
          funext w
          by_cases hw : w = i
          · rw [hw, hi]
          · exact hoff w hw
        · intro e; rw [e]
      by_cases h0 : x c = 0
      · simp only [h0, ite_true, one_apply, key]
      · simp only [h0, ite_false]
    · have hne : x' ≠ x := fun e => hoff (fun w _ => congrFun e w)
      simp only [hoff, ite_false, hne]
      split_ifs <;> rfl
  | T i =>
    have hci : c ≠ i := hc
    have hia : i ≠ a := fun e => ha e.symm
    rw [cEG, eval_cTW hci hca hia, EG.mat_T, diagonal_apply, diagonal_apply]
    by_cases hxx : x' = x
    · subst hxx
      rcases hc01 with h0 | h1
      · simp [hx, h0, tph_zero]
      · simp [hx, h1]
    · simp [hxx]
  | Tdg i =>
    have hci : c ≠ i := hc
    have hia : i ≠ a := fun e => ha e.symm
    rw [cEG, eval_cTdgW hci hca hia, EG.mat_Tdg, diagonal_apply, diagonal_apply]
    by_cases hxx : x' = x
    · subst hxx
      rcases hc01 with h0 | h1
      · simp [hx, h0, tph_zero]
      · simp [hx, h1]
    · simp [hxx]
  | CNOT c' t =>
    simp only [cEG]
    by_cases hct : c' = t
    · subst hct
      rw [ite_eq_left rfl, ECirc.eval_nil, EG.mat, cnotPerm_self', permMat_one, one_apply]
      split_ifs <;> rfl
    · rw [ite_eq_right hct, eval_ccxW (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e)) hct, EG.mat,
        permMat_apply, permMat_apply,
        ccxPerm_apply (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e)) hct,
        cnotPerm_apply hct]
      rcases hc01 with h0 | h1
      · simp [h0]
      · simp [h1]

/-! ### Gates on some of the wires -/

/-- `x'` and `x` agree off the wires `q`. -/
def OffQ {m : ℕ} (q : Fin m ↪ W) (x' x : St W) : Prop := ∀ w, (∀ j, q j ≠ w) → x' w = x w

instance {m : ℕ} (q : Fin m ↪ W) (x' x : St W) : Decidable (OffQ q x' x) := by
  unfold OffQ; infer_instance

/-- The bits of `q`. -/
def bitsQ {m : ℕ} (q : Fin m ↪ W) (x : St W) : St (Fin m) := fun j => x (q j)

omit [Fintype W] in
theorem eq_iff_offQ {m : ℕ} (q : Fin m ↪ W) (x' x : St W) :
    x' = x ↔ OffQ q x' x ∧ bitsQ q x' = bitsQ q x := by
  constructor
  · rintro rfl; exact ⟨fun _ _ => rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext w
    by_cases h : ∃ j, q j = w
    · obtain ⟨j, rfl⟩ := h; exact congrFun h2 j
    · exact h1 w (not_exists.1 h)

omit [Fintype W] in
theorem forall_ne_iff {m : ℕ} (q : Fin m ↪ W) (i : Fin m) (P : W → Prop) :
    (∀ w, w ≠ q i → P w) ↔ (∀ w, (∀ j, q j ≠ w) → P w) ∧ ∀ j, j ≠ i → P (q j) := by
  constructor
  · intro h
    exact ⟨fun w hw => h w (fun e => hw i e.symm),
      fun j hj => h (q j) (fun e => hj (q.injective e))⟩
  · rintro ⟨h1, h2⟩ w hw
    by_cases h : ∃ j, q j = w
    · obtain ⟨j, rfl⟩ := h
      exact h2 j (fun e => hw (by rw [e]))
    · exact h1 w (not_exists.1 h)

theorem offQ_set {m : ℕ} (q : Fin m ↪ W) (x : St W) (s : St (Fin m)) :
    OffQ q ((wireLens q).set x s) x := fun _ hw => wireLens_set_of_not hw x s

theorem bitsQ_set {m : ℕ} (q : Fin m ↪ W) (x : St W) (s : St (Fin m)) :
    bitsQ q ((wireLens q).set x s) = s := funext fun j => wireLens_set_tgt q x s j

/-- A state agreeing with `x` off `q` is `x` with the bits of `q` rewritten. -/
theorem eq_set_of_offQ {m : ℕ} (q : Fin m ↪ W) {x' x : St W} (h : OffQ q x' x) :
    x' = (wireLens q).set x (bitsQ q x') := by
  rw [eq_iff_offQ q]
  exact ⟨fun w hw => (h w hw).trans (offQ_set q x _ w hw).symm, (bitsQ_set q x _).symm⟩

omit [Fintype W] in
theorem update_eq_iff_offQ {m : ℕ} (q : Fin m ↪ W) (x' x : St W) (t : Fin m) (v : ZMod 2) :
    x' = Function.update x (q t) v ↔
      OffQ q x' x ∧ bitsQ q x' = Function.update (bitsQ q x) t v := by
  rw [eq_iff_offQ q]
  have h1 : OffQ q x' (Function.update x (q t) v) ↔ OffQ q x' x := by
    refine forall_congr' fun w => imp_congr_right fun hw => ?_
    rw [Function.update_of_ne (fun e => hw t e.symm)]
  have h2 : bitsQ q (Function.update x (q t) v) = Function.update (bitsQ q x) t v :=
    Function.update_comp_eq_of_injective x q.injective t v
  rw [h1, h2]

omit [DecidableEq W] [Fintype W] in
theorem ite_and_eq {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : P ↔ Q ∧ R)
    (v : ℂ) : (if P then v else 0) = if Q then (if R then v else 0) else 0 := by
  by_cases hq : Q <;> by_cases hr : R <;> simp [hq, hr, h]

/-- **A relabelled gate, entrywise**: the gate on the bits of `q`, the identity elsewhere. -/
theorem relabel_apply {m : ℕ} (q : Fin m ↪ W) (g : EG (Fin m)) (x' x : St W) :
    (g.map q).mat x' x = if OffQ q x' x then g.mat (bitsQ q x') (bitsQ q x) else 0 := by
  cases g with
  | H i =>
    simp only [EG.map, EG.mat, onWire_apply]
    convert ite_and_eq (forall_ne_iff q i (fun w => x' w = x w)) (matH (x' (q i)) (x (q i))) <;>
      rfl
  | T i =>
    simp only [EG.map, EG.mat_T, diagonal_apply]
    exact ite_and_eq (eq_iff_offQ q x' x) _
  | Tdg i =>
    simp only [EG.map, EG.mat_Tdg, diagonal_apply]
    exact ite_and_eq (eq_iff_offQ q x' x) _
  | CNOT c t =>
    simp only [EG.map, EG.mat, permMat_apply]
    by_cases hct : c = t
    · subst hct
      rw [cnotPerm_self', cnotPerm_self', Equiv.Perm.one_apply, Equiv.Perm.one_apply]
      exact ite_and_eq (eq_iff_offQ q x' x) _
    · have hq : q c ≠ q t := fun e => hct (q.injective e)
      rw [cnotPerm_apply hq, cnotPerm_apply hct]
      exact ite_and_eq (update_eq_iff_offQ q x' x t _) _

omit [DecidableEq W] [Fintype W] in
theorem wires_map {m : ℕ} (q : Fin m ↪ W) (g : EG (Fin m)) {w : W} (hw : ∀ j, q j ≠ w) :
    ¬ EG.Wires (g.map q) w := by
  cases g with
  | H i => exact fun e => hw i e.symm
  | T i => exact fun e => hw i e.symm
  | Tdg i => exact fun e => hw i e.symm
  | CNOT c t =>
    rintro (e | e)
    · exact hw c e.symm
    · exact hw t e.symm

/-! ### The register matrix of a controlled gate -/

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- **The register matrix of a controlled gate on the bits of `q`**: the identity on the codes
with the control off; on a code with the control on, the gate on the bits of `q` (zero towards
codes that differ off `q`). -/
noncomputable def ctrlG {m : ℕ} (E : Enc Z W) (q : Fin m ↪ W) (ctl : Z → Prop)
    [DecidablePred ctl] (A : Matrix (St (Fin m)) (St (Fin m)) ℂ) : Matrix Z Z ℂ :=
  Matrix.of fun z' z => if ctl z then
    (if OffQ q (E.enc z') (E.enc z) then A (bitsQ q (E.enc z')) (bitsQ q (E.enc z)) else 0)
    else if z' = z then 1 else 0

omit [DecidableEq W] [DecidableEq Z] in
theorem basisEmb_mul_apply_dec (E : Enc Z W) (C : Matrix Z Z ℂ) (x : St W) (z : Z) :
    (E.emb * C) x z = if x = E.enc (E.dec x) then C (E.dec x) z else 0 := by
  rw [Matrix.mul_apply]
  by_cases hx : x = E.enc (E.dec x)
  · rw [ite_eq_left hx, Finset.sum_eq_single (E.dec x)]
    · simp only [Enc.emb, basisEmb, Matrix.of_apply, ite_eq_left hx, one_mul]
    · intro z' _ hz'
      have : x ≠ E.enc z' := fun h => hz' (by rw [h, E.dec_enc])
      simp [Enc.emb, basisEmb, this]
    · simp
  · rw [ite_eq_right hx, Finset.sum_eq_zero]
    intro z' _
    have : x ≠ E.enc z' := fun h => hx (by rw [h, E.dec_enc])
    simp [Enc.emb, basisEmb, this]

/-- **A controlled gate on the bits of `q` implements its register matrix exactly**, for an
encoding with the control bit `ctl` on `c`, the ancilla `a` clean and the codes with the control
on closed under rewriting the bits of `q`. -/
theorem Impl.of_ctrlGate {m : ℕ} {E : Enc Z W} (q : Fin m ↪ W) {c a : W} (hca : c ≠ a)
    (hqc : ∀ j, q j ≠ c) (hqa : ∀ j, q j ≠ a) (ctl : Z → Prop) [DecidablePred ctl]
    (hc : ∀ z, E.enc z c = if ctl z then 1 else 0) (ha : ∀ z, E.enc z a = 0)
    (hcl : ∀ z, ctl z → ∀ s, ∃ z', E.enc z' = (wireLens q).set (E.enc z) s) (g : EG (Fin m)) :
    Impl E (cEG c a (g.map q)).eval (ctrlG E q ctl g.mat) 0 := by
  refine Impl.of_eq ?_
  ext x z
  rw [Enc.emb, mul_basisEmb_apply, ← Enc.emb, basisEmb_mul_apply_dec,
    cEG_apply hca _ (wires_map q g hqc) (wires_map q g hqa) _ _ (ha z)
      (by rw [hc z]; split_ifs <;> simp)]
  by_cases hz : ctl z
  · have hc1 : ¬ E.enc z c = 0 := by rw [hc z, ite_eq_left hz]; exact one_ne_zero
    rw [ite_eq_right hc1, relabel_apply]
    by_cases hoff : OffQ q x (E.enc z)
    · obtain ⟨z', hz'⟩ := hcl z hz (bitsQ q x)
      have hx : x = E.enc z' := by rw [hz']; exact eq_set_of_offQ q hoff
      have hd : E.dec x = z' := by rw [hx, E.dec_enc]
      rw [ite_eq_left hoff, hd, ite_eq_left hx, ctrlG, Matrix.of_apply, ite_eq_left hz, ← hx, ite_eq_left hoff]
    · rw [ite_eq_right hoff]
      split_ifs with hx
      · rw [ctrlG, Matrix.of_apply, ite_eq_left hz, ← hx, ite_eq_right hoff]
      · rfl
  · have hc0 : E.enc z c = 0 := by rw [hc z, ite_eq_right hz]
    rw [ite_eq_left hc0]
    by_cases hx : x = E.enc z
    · rw [ite_eq_left hx, hx, E.dec_enc, ite_eq_left rfl, ctrlG, Matrix.of_apply, ite_eq_right hz, ite_eq_left rfl]
    · rw [ite_eq_right hx]
      split_ifs with hx'
      · rw [ctrlG, Matrix.of_apply, ite_eq_right hz, ite_eq_right]
        intro e
        exact hx (by rw [hx', e])
      · rfl

end Ctrl

end LinearQuerySynthesis.RandomSubcubic.ElemJ1
