/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.TrmEnc

/-!
# The terminal in elementary gates: the fixed gates

* `flipAt`, **`ctrlW_apply_eq`**, **`ctrlW_mul_emb`**: a one-wire gate controlled by the other
  wires has entries only between a state and its flip; when the flip of a code is a code wherever
  the gate is not the identity, it acts on the codes by its entries between codes.
* `attC`, **`trm_att_impl`**: the attenuation rotation `R_y(2 arccos a)` on the attenuation flag,
  within `2 η` (the words of `S H` and a twirl of the rotation word).
* `tswC`, **`trm_swap_impl`**: the exchange `tSwapF` of the output index into the index register, by
  the binary exchange, exactly.
* `trC`, **`trm_refl_impl`**: the reflections `± (1 - 2 P P†)` about the terminal data port, by the
  port test, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### One-wire gates controlled by the other wires -/

section Flip

variable {W : Type*} [DecidableEq W]

/-- The flip of wire `t`. -/
def flipAt (t : W) (x : St W) : St W := Function.update x t (x t + 1)

theorem flipAt_self (t : W) (x : St W) : flipAt t x t = x t + 1 := by simp [flipAt]

theorem flipAt_ne {t w : W} (h : w ≠ t) (x : St W) : flipAt t x w = x w := by
  simp [flipAt, Function.update_of_ne h]

theorem split_flipAt (t : W) (x : St W) : (split t (flipAt t x)).1 = (split t x).1 := by
  funext w; exact flipAt_ne w.2 x

theorem zmod_two_ne {a b : ZMod 2} (h : a ≠ b) : a = b + 1 := by
  revert a b; decide

variable [Fintype W]

/-- **The entries of a one-wire gate controlled by the other wires**: between a state and itself,
or its flip on the wire. -/
theorem ctrlW_apply_eq (t : W) (F : Rest t → Matrix (ZMod 2) (ZMod 2) ℂ) (x' x : St W) :
    ctrlW t F x' x = if x' = x then F (split t x).1 (x t) (x t)
      else if x' = flipAt t x then F (split t x).1 (x t + 1) (x t) else 0 := by
  rw [ctrlW, submatrix_apply, ctrl_apply]
  by_cases hr : (split t x').1 = (split t x).1
  · rw [ite_eq_left hr, hr]
    have hoff : ∀ w, w ≠ t → x' w = x w := fun w hw => congrFun hr ⟨w, hw⟩
    by_cases ht : x' t = x t
    · have hx : x' = x := by
        funext w; by_cases hw : w = t
        · rw [hw, ht]
        · exact hoff w hw
      rw [ite_eq_left hx, split_apply_snd, split_apply_snd, ht]
    · have ht' : x' t = x t + 1 := zmod_two_ne ht
      have hx : x' ≠ x := fun e => ht (by rw [e])
      have hf : x' = flipAt t x := by
        funext w; by_cases hw : w = t
        · rw [hw, flipAt_self, ht']
        · rw [flipAt_ne hw, hoff w hw]
      rw [ite_eq_right hx, ite_eq_left hf, split_apply_snd, split_apply_snd, ht']
  · rw [ite_eq_right hr]
    have h1 : x' ≠ x := fun e => hr (by rw [e])
    have h2 : x' ≠ flipAt t x := fun e => hr (by rw [e, split_flipAt])
    rw [ite_eq_right h1, ite_eq_right h2]

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A controlled one-wire gate that keeps the codes**: when the flip on `t` of a code is a code
wherever the gate on `t` is not the identity, the gate acts on the codes by its entries between
codes. -/
theorem ctrlW_mul_emb (E : Enc Y W) (t : W) (F : Rest t → Matrix (ZMod 2) (ZMod 2) ℂ)
    (hF : ∀ y, F (split t (E.enc y)).1 ≠ 1 → ∃ y', E.enc y' = flipAt t (E.enc y)) :
    ctrlW t F * E.emb = E.emb * Matrix.of fun y' y => ctrlW t F (E.enc y') (E.enc y) := by
  ext x y
  simp only [Matrix.mul_apply, Enc.emb, basisEmb, Matrix.of_apply]
  rw [Finset.sum_eq_single (E.enc y) (fun b _ hb => by simp [hb]) (by simp)]
  by_cases hx : ∃ y', E.enc y' = x
  · obtain ⟨y', rfl⟩ := hx
    rw [Finset.sum_eq_single y' (fun b _ hb => by
      rw [ite_eq_right (fun e => hb (E.enc_injective e).symm), zero_mul]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero (fun b _ => by
      rw [ite_eq_right (fun e => hx ⟨b, e.symm⟩), zero_mul])]
    rw [ctrlW_apply_eq]
    have h1 : x ≠ E.enc y := fun e => hx ⟨y, e.symm⟩
    rw [ite_eq_right h1]
    by_cases h2 : x = flipAt t (E.enc y)
    · rw [ite_eq_left h2]
      by_cases hF1 : F (split t (E.enc y)).1 = 1
      · rw [hF1, one_apply_ne (by simp)]; simp
      · obtain ⟨y', hy'⟩ := hF y hF1
        exact absurd ⟨y', hy'.trans h2.symm⟩ hx
    · rw [ite_eq_right h2]; simp

end Flip

/-! ### The attenuation rotation -/

section Att

variable {pp : PPar} {d L : ℕ} [NeZero d] (h : TOK pp d L) {PT : Type*} [Fintype PT]
  [DecidableEq PT]

theorem boolLeaf_enc_bz (f : Bool) (j : Fin 1) : boolLeaf.E.enc f j = bz f := by
  rw [Fin.fin_one_eq_zero j]
  apply ZMod.val_injective
  rw [boolLeaf_val]
  cases f <;> rfl

variable (pp PT) in
/-- The attenuation-flag wire. -/
def wAtt : TWp pp PT := Sum.inl (Sum.inr (Sum.inl (Sum.inr 0)))

/-- The register with the attenuation flag negated. -/
def attFlip (y : TRg pp d L) : TRg pp d L := (y.1, ((y.2.1.1, !y.2.1.2), y.2.2))

omit [DecidableEq PT] in
theorem tg_wAtt (y : TRg pp d L) : (tE h PT).enc y (wAtt pp PT) = bz y.2.1.2 := by
  rw [wAtt, tg_att, boolLeaf_enc_bz]

theorem enc_attFlip (y : TRg pp d L) :
    (tE h PT).enc (attFlip y) = flipAt (wAtt pp PT) ((tE h PT).enc y) := by
  funext w
  by_cases hw : w = wAtt pp PT
  · rw [hw, flipAt_self, tg_wAtt, tg_wAtt]
    show bz (!y.2.1.2) = bz y.2.1.2 + 1
    cases y.2.1.2 <;> decide
  · rw [flipAt_ne hw]
    rcases w with ((i | (((m | a) | s))) | p)
    · rfl
    · rfl
    · exact absurd (by rw [Fin.fin_one_eq_zero a]; rfl) hw
    · rfl
    · rfl

/-- The matrix of the attenuation rotation in the basis of the wire. -/
noncomputable def attG (a : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  owEval wWord * rz (2 * Real.arccos a) * (owEval wWord)ᴴ

theorem attGateE_eq (a : ℝ) : attGateE a = (attG a).submatrix bz bz := by
  rw [attGateE, ryM_eq, attG, owEval_wWord]

/-- The attenuation gate of the terminal. -/
theorem trm_att_entries (a : ℝ) (y' y : TRg pp d L) :
    ctrlW (wAtt pp PT) (fun _ => attG a) ((tE h PT).enc y') ((tE h PT).enc y) =
      ((ctrl fun _ : ExtAF d L pp.K₁ pp.KW pp.Qn => attGateE a).submatrix eAF eAF) y' y := by
  rw [ctrlW_apply_eq, submatrix_apply, ctrl_apply, attGateE_eq, submatrix_apply]
  simp only [tg_wAtt]
  obtain ⟨c, ⟨tg, f⟩, r⟩ := y
  obtain ⟨c', ⟨tg', f'⟩, r'⟩ := y'
  simp only [eAF, Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases hy : (c', ((tg', f'), r')) = (c, ((tg, f), r))
  · simp only [Prod.mk.injEq] at hy
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hy
    simp
  · rw [ite_eq_right (fun e => hy ((tE h PT).enc_injective e))]
    by_cases hf : (c', ((tg', f'), r')) = attFlip (c, ((tg, f), r))
    · rw [ite_eq_left (by rw [hf, enc_attFlip])]
      simp only [attFlip, Prod.mk.injEq] at hf
      obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hf
      simp only [true_and, ite_true]
      cases f <;> rfl
    · rw [ite_eq_right (fun e => hf ((tE h PT).enc_injective (e.trans (enc_attFlip h _).symm)))]
      symm
      rw [ite_eq_right]
      rintro ⟨rfl, rfl, rfl⟩
      apply hf
      simp only [attFlip, Prod.mk.injEq, true_and]
      by_cases hff : f' = f
      · exact absurd (by rw [hff]) hy
      · cases f <;> cases f' <;> simp_all

variable (pp PT) in
/-- **The attenuation rotation in elementary gates**: `S H`, the twirled rotation word, `(S H)†`
on the attenuation flag. -/
noncomputable def attC (wd : ℝ → List OG) (a : ℝ) : ECirc (TWp pp PT) :=
  onW (wAtt pp PT) (owAdj wWord) ++ twW (wAtt pp PT) (wd (Real.arccos a)) ++
    onW (wAtt pp PT) wWord

/-- **The attenuation rotation of the terminal**, within `2 η`. -/
theorem trm_att_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) (a : ℝ) :
    Impl (tE h PT) (attC pp PT wd a).eval
      ((ctrl fun _ : ExtAF d L pp.K₁ pp.KW pp.Qn => attGateE a).submatrix eAF eAF) (2 * η) := by
  have hW : owEval wWord ∈ unitaryGroup (ZMod 2) ℂ := owEval_mem_unitaryGroup _
  have hWs : (owEval wWord)ᴴ ∈ unitaryGroup (ZMod 2) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hW
  obtain ⟨γ, hγ⟩ := hwd (Real.arccos a)
  have htw := twW_err (wAtt pp PT) hγ
  refine Impl.of_near (M₀ := ctrlW (wAtt pp PT) fun _ => attG a) ?_ ?_
  · have h1 : (attC pp PT wd a).eval = onWire (wAtt pp PT) (owEval wWord) *
        ((twW (wAtt pp PT) (wd (Real.arccos a))).eval * onWire (wAtt pp PT) (owEval wWord)ᴴ) := by
      simp only [attC, ECirc.eval_append, eval_onW, owEval_adj]
    have h2 : ctrlW (wAtt pp PT) (fun _ => attG a) = onWire (wAtt pp PT) (owEval wWord) *
        (onWire (wAtt pp PT) (rz (2 * Real.arccos a)) * onWire (wAtt pp PT) (owEval wWord)ᴴ) := by
      show onWire (wAtt pp PT) (attG a) = _
      rw [onWire_mul, onWire_mul, attG, Matrix.mul_assoc]
    have e : (attC pp PT wd a).eval - ctrlW (wAtt pp PT) (fun _ => attG a) =
        onWire (wAtt pp PT) (owEval wWord) * ((twW (wAtt pp PT) (wd (Real.arccos a))).eval -
          onWire (wAtt pp PT) (rz (2 * Real.arccos a))) *
          onWire (wAtt pp PT) (owEval wWord)ᴴ := by
      rw [h1, h2, ← Matrix.mul_sub, ← Matrix.sub_mul, Matrix.mul_assoc]
    rw [e, norm_mul_unitary (onWire_mem_unitaryGroup hWs), norm_unitary_mul
      (onWire_mem_unitaryGroup hW)]
    exact htw
  · rw [ctrlW_mul_emb (tE h PT) (wAtt pp PT) _ (fun y _ => ⟨attFlip y, enc_attFlip h y⟩)]
    congr 1
    ext y' y
    exact trm_att_entries h a y' y

end Att

/-! ### The exchange of the output index -/

section Swap

variable {pp : PPar} {d L : ℕ} [NeZero d] (h : TOK pp d L) {PT : Type*} [Fintype PT]
  [DecidableEq PT]

variable (pp PT) in
/-- The output-index wires. -/
def ιOut : Fin pp.K₁ ↪ TWp pp PT :=
  ⟨fun j => Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))),
    fun a b e => by simpa using e⟩

variable (pp PT) in
/-- The index wires of the terminal. -/
def ιIdxT : Fin pp.K₁ ↪ TWp pp PT := ⟨fun j => Sum.inl (Sum.inl j), fun a b e => by simpa using e⟩

omit [Fintype PT] [DecidableEq PT] in
theorem ιOut_apply (j : Fin pp.K₁) :
    ιOut pp PT j = Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))) := rfl

omit [Fintype PT] [DecidableEq PT] in
theorem ιIdxT_apply (j : Fin pp.K₁) : ιIdxT pp PT j = Sum.inl (Sum.inl j) := rfl

omit [Fintype PT] [DecidableEq PT] in
theorem ιOut_ne_ιIdxT (i j : Fin pp.K₁) : ιOut pp PT i ≠ ιIdxT pp PT j := by
  rw [ιOut_apply, ιIdxT_apply]; simp

omit [NeZero d] in
theorem tSwapF_inl (t : Fin d) (z : TWF d pp.K₁ pp.KW pp.Qn) :
    tSwapF ((Sum.inl t, z) : TRg pp d L) = (Sum.inl z.1.1.1, (((t, z.1.1.2), z.1.2), z.2)) := by
  have e : decEquiv (⟨Sum.inl, Sum.inl_injective⟩ : Fin d ↪ Fin d ⊕ Fin L) (z.1.1.1, Sum.inl t) =
      (t, Sum.inl z.1.1.1) := decEquiv_code _ _ _
  show eTsF.symm ((((z.1.1.2, z.1.2), z.2),
    decEquiv (⟨Sum.inl, Sum.inl_injective⟩ : Fin d ↪ Fin d ⊕ Fin L) (z.1.1.1, Sum.inl t))) = _
  rw [e]
  rfl

omit [NeZero d] in
theorem tSwapF_inr (l : Fin L) (z : TWF d pp.K₁ pp.KW pp.Qn) :
    tSwapF ((Sum.inr l, z) : TRg pp d L) = (Sum.inr l, z) := by
  have e : decEquiv (⟨Sum.inl, Sum.inl_injective⟩ : Fin d ↪ Fin d ⊕ Fin L) (z.1.1.1, Sum.inr l) =
      (z.1.1.1, Sum.inr l) := by
    show decFun _ _ = _
    unfold decFun
    rw [dite_eq_right]
    rintro ⟨s, hs⟩
    exact Sum.inl_ne_inr hs
  show eTsF.symm ((((z.1.1.2, z.1.2), z.2),
    decEquiv (⟨Sum.inl, Sum.inl_injective⟩ : Fin d ↪ Fin d ⊕ Fin L) (z.1.1.1, Sum.inr l))) = _
  rw [e]
  rfl

omit [NeZero d] in
theorem tSwapF_invol (y : TRg pp d L) : tSwapF (tSwapF y) = y := by
  obtain ⟨c, z⟩ := y
  rcases c with t | l
  · rw [tSwapF_inl, tSwapF_inl]
  · rw [tSwapF_inr, tSwapF_inr]

variable (pp PT d) in
/-- **The exchange of the output index into the index register**, by the binary exchange. -/
def tswC (pa : BsA pp.K₁ ↪ PT) : ECirc (TWp pp PT) :=
  binSwapC d (ιOut pp PT) (ιIdxT pp PT) (ιOut_ne_ιIdxT (PT := PT))
    ⟨fun a => Sum.inr (pa a), fun a b e => by simpa using e⟩

/-- **The exchange of the output index into the index register, exactly.** -/
theorem trm_swap_impl (pa : BsA pp.K₁ ↪ PT) :
    Impl (tE h PT) (tswC pp d PT pa).eval (permMat (tSwapF (d := d) (L := L) (K₁ := pp.K₁)
      (KW := pp.KW) (Q := pp.Qn))) 0 := by
  have hX : d ≤ 2 ^ pp.K₁ := h.hX
  refine Impl.of_binSwap (fa := fun y => (y.2.1.1.1 : ℕ)) (fc := fun y => (Enum.equiv y.1 : ℕ))
    hX (fun y => y.2.1.1.1.2.trans_le hX) (fun y => (Enum.equiv y.1).2.trans_le h.hIdx)
    (fun y j => rfl) (fun y j => rfl) (fun y => ?_) (fun y => ?_)
    (fun a i => ⟨by rw [ιOut_apply]; simp, by rw [ιIdxT_apply]; simp⟩) (fun y a => rfl)
    (fun y w h1 h2 => ?_) tSwapF_invol
  · obtain ⟨c, z⟩ := y
    rcases c with t | l
    · have ht : (Enum.equiv (Sum.inl t : Fin d ⊕ Fin L) : ℕ) < d := (Enum.equiv t).2
      rw [tSwapF_inl]; simp only [ht, ite_true]; rfl
    · have hl : ¬ (Enum.equiv (Sum.inr l : Fin d ⊕ Fin L) : ℕ) < d := by
        show ¬ d + (l : ℕ) < d; omega
      rw [tSwapF_inr]; simp only [hl, ite_false]
  · obtain ⟨c, z⟩ := y
    rcases c with t | l
    · have ht : (Enum.equiv (Sum.inl t : Fin d ⊕ Fin L) : ℕ) < d := (Enum.equiv t).2
      rw [tSwapF_inl]; simp only [ht, ite_true]; rfl
    · have hl : ¬ (Enum.equiv (Sum.inr l : Fin d ⊕ Fin L) : ℕ) < d := by
        show ¬ d + (l : ℕ) < d; omega
      rw [tSwapF_inr]; simp only [hl, ite_false]
  · obtain ⟨c, z⟩ := y
    rcases c with t | l
    · rw [tSwapF_inl]
      rcases w with ((i | (((((j | j) | j) | a) | s))) | p)
      · exact absurd (ιIdxT_apply i) (h2 i)
      · exact absurd (ιOut_apply j) (h1 j)
      · exact Fin.elim0 j
      · rfl
      · rfl
      · rfl
      · rfl
    · rw [tSwapF_inr]

end Swap

/-! ### The reflections about the data port -/

section Refl

variable {pp : PPar} {d L : ℕ} [NeZero d] (h : TOK pp d L) {PT : Type*} [Fintype PT]
  [DecidableEq PT]

variable (pp) in
/-- The number of work wires of the terminal. -/
abbrev nWT : ℕ := Fintype.card (TWk pp)

variable (pp) in
/-- The word width of the terminal port test. -/
abbrev wdT : ℕ := Nat.clog 2 (nWT pp + 1) + pp.K₁ + 2

variable (pp PT) in
/-- The work wires of the terminal as one block. -/
noncomputable def ιWk : Fin (nWT pp) ↪ TWp pp PT :=
  ⟨fun i => Sum.inl (Sum.inr ((Fintype.equivFin (TWk pp)).symm i)), fun a b e => by
    simpa using e⟩

omit [Fintype PT] [DecidableEq PT] in
theorem ιWk_apply (i : Fin (nWT pp)) :
    ιWk pp PT i = Sum.inl (Sum.inr ((Fintype.equivFin (TWk pp)).symm i)) := rfl

omit [Fintype PT] [DecidableEq PT] in
theorem ιWk_ne_idx (i : Fin (nWT pp)) (j : Fin pp.K₁) : ιWk pp PT i ≠ ιIdxT pp PT j := by
  rw [ιWk_apply, ιIdxT_apply]; simp

variable (d) in
/-- The data-port predicate of the terminal: clean work, an index in `Fin d`. -/
abbrev tPortP (y : TRg pp d L) : Prop := y.2 = tw₀F ∧ (Enum.equiv y.1 : ℕ) < d

theorem tPortP_iff (y : TRg pp d L) : tPortP d y ↔ ∃ j, tPortF j = y := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := (enum_inl_iff (κ := Fin d) y.1).1 h2
    exact ⟨a, by rw [tPortF, ← h1, ← ha]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨rfl, (Enum.equiv j).2⟩

omit [DecidableEq PT] in
theorem trm_port_test (y : TRg pp d L) :
    tPortP d y ↔ (∀ i, (tE h PT).enc y (ιWk pp PT i) = 0) ∧ (Enum.equiv y.1 : ℕ) < d := by
  have e : (∀ i, (tE h PT).enc y (ιWk pp PT i) = 0) ↔ y.2 = tw₀F := by
    rw [← twNE_eq_zero_iff h]
    constructor
    · intro hz w
      have := hz (Fintype.equivFin _ w)
      rwa [ιWk_apply, Equiv.symm_apply_apply, tg_work] at this
    · intro hz i
      exact hz _
  rw [e]

variable (pp PT d) in
/-- **The reflection about the terminal data port** (`neg`: its negative), by the port test. -/
noncomputable def trC (pa : PtA (nWT pp) pp.K₁ (wdT pp) ↪ PT) (neg : Bool) : ECirc (TWp pp PT) :=
  portC (Nat.clog 2 (nWT pp + 1)) d (ιWk pp PT) (ιIdxT pp PT) (ιWk_ne_idx (PT := PT))
    ⟨fun a => Sum.inr (pa a), fun a b e => by simpa using e⟩
    (nWT pp + pp.K₁ + if neg then 5 else 4)

theorem trm_refl_diag (pa : PtA (nWT pp) pp.K₁ (wdT pp) ↪ PT) (neg : Bool) :
    Impl (tE h PT) (trC pp d PT pa neg).eval
      (diagonal fun y : TRg pp d L => sgn (if neg then (if tPortP d y then 0 else 1)
        else (if tPortP d y then 1 else 0))) 0 :=
  Impl.of_portTest (E := tE h PT) (m := Nat.clog 2 (nWT pp + 1)) (D := d) (ιz := ιWk pp PT)
    (ιb := ιIdxT pp PT) (hzb := ιWk_ne_idx (PT := PT)) (pa := ⟨fun a => Sum.inr (pa a), fun a b e => by
      simpa using e⟩) (fb := fun y : TRg pp d L => (Enum.equiv y.1 : ℕ)) (Classical.arbitrary _)
    (lt_pow_clog _) h.hX (by show _ + 2 ≤ Nat.clog 2 (nWT pp + 1) + pp.K₁ + 2; omega)
    (by show pp.K₁ + 2 ≤ Nat.clog 2 (nWT pp + 1) + pp.K₁ + 2; omega)
    (fun a => ⟨fun i e => by rw [ιWk_apply] at e; simp at e,
      fun j e => by rw [ιIdxT_apply] at e; simp at e⟩) (fun y a => rfl)
    (fun y => (Enum.equiv y.1).2.trans_le h.hIdx) (fun y j => rfl) (tPortP d)
    (trm_port_test h) neg

/-- **The reflection about the terminal data port, exactly.** -/
theorem trm_refl_impl (pa : PtA (nWT pp) pp.K₁ (wdT pp) ↪ PT) :
    Impl (tE h PT) (trC pp d PT pa false).eval
      (1 - (2 : ℂ) • (tPortMF (d := d) (L := L) (K₁ := pp.K₁) (KW := pp.KW) (Q := pp.Qn) *
        tPortMFᴴ)) 0 := by
  rw [tPortMF, refl_eq_diagonal tPortF_injective (tPortP d) tPortP_iff]
  exact trm_refl_diag h pa false

/-- **The negated reflection about the terminal data port, exactly.** -/
theorem trm_nrefl_impl (pa : PtA (nWT pp) pp.K₁ (wdT pp) ↪ PT) :
    Impl (tE h PT) (trC pp d PT pa true).eval
      (-(1 - (2 : ℂ) • (tPortMF (d := d) (L := L) (K₁ := pp.K₁) (KW := pp.KW) (Q := pp.Qn) *
        tPortMFᴴ))) 0 := by
  rw [tPortMF, neg_refl_eq_diagonal tPortF_injective (tPortP d) tPortP_iff]
  exact trm_refl_diag h pa true

end Refl

end Elem

end LinearQuerySynthesis
