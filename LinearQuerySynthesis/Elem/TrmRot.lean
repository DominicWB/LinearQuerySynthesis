/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.TrmGiv

/-!
# The terminal in elementary gates: the Givens rotations

* `lt_two_iff_bits`: a number is below `2` exactly when its bits from `1` on vanish.
* `ctC`, **`trm_rot0_impl`**: the rotation `twoLevel (labelK 0) (labelK 1) (R_y θ)` of the index:
  the bit `[index < 2]` computed by the port-test program onto a clean wire, the rotation of the
  lowest index bit controlled by it (`S H`, a controlled twirl, `(S H)†`), uncompute; within `2 η`.
* `rotC`, **`trm_rot_impl`**: the rotation on the labels `k, k + 1`, by the shifts by `-k` and `k`
  around it.
* `givC`, **`trm_giv_impl`**: the Givens product `givensU d L k` within `2 η k`; **`trm_urow_impl`**:
  `liftR (uRowGateE d L)†` by the adjoint circuit within `2 η (d - 1)`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### Bits of small numbers -/

section Bits

theorem natBits_zero_apply (K : ℕ) (j : Fin K) : natBits K 0 j = 0 := by
  rw [natBits_zero_word]; rfl

theorem natBits_one_apply {K : ℕ} (j : Fin K) : natBits K 1 j = if (j : ℕ) = 0 then 1 else 0 := by
  apply ZMod.val_injective
  rw [natBits_apply]
  have hK : 1 < 2 ^ K := Nat.one_lt_two_pow (by have := j.2; omega)
  rw [Nat.mod_eq_of_lt hK]
  split_ifs with hj
  · rw [hj]; rfl
  · rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow hj)]; rfl

/-- **A number is below `2` exactly when its bits from `1` on vanish.** -/
theorem lt_two_iff_bits {K x : ℕ} (hx : x < 2 ^ K) :
    (∀ i : Fin (K - 1), natBits K x ⟨i + 1, by omega⟩ = 0) ↔ x < 2 := by
  constructor
  · intro hb
    by_cases hK : K = 0
    · subst hK; simp at hx; omega
    have hK' : 2 ^ K = 2 * 2 ^ (K - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hv : x / 2 < 2 ^ (K - 1) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [hK'] at hx; linarith
    have e : natBits (K - 1) (x / 2) = natBits (K - 1) 0 := by
      funext i
      apply ZMod.val_injective
      have h1 := congrArg ZMod.val (hb i)
      rw [natBits_apply, Nat.mod_eq_of_lt hx] at h1
      rw [natBits_apply, natBits_apply, Nat.mod_eq_of_lt hv, Nat.zero_mod, Nat.zero_div,
        Nat.zero_mod, Nat.div_div_eq_div_mul, ← pow_succ']
      exact h1
    have := natBits_injOn hv (Nat.two_pow_pos _) e
    omega
  · intro hx2 i
    apply ZMod.val_injective
    rw [natBits_apply, Nat.mod_eq_of_lt hx]
    have : x < 2 ^ ((i : ℕ) + 1) := hx2.trans_le (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ((i : ℕ) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.div_eq_of_lt this]; rfl

end Bits

/-! ### The rotation of the labels `0` and `1` -/

section Rot0

variable (pp : PPar)

/-- The number of index bits above the lowest. -/
abbrev nCt : ℕ := pp.K₁ - 1

/-- The word width of the control program. -/
abbrev wdC : ℕ := Nat.clog 2 (nCt pp + 1) + 2

/-- The number of work wires of the control program. -/
def ctG : ℕ := 2 + 6 * wdC pp ^ 2 * (3 * nCt pp + 3 * 0 + 15)

theorem ctG_pos : 0 < ctG pp := by unfold ctG; omega

/-- The ancillas of a rotation: the control bit, padding, work. -/
abbrev RtA := Fin 1 ⊕ ((Fin (nCt pp + 0) × Fin (wdC pp - 1)) ⊕ Fin (ctG pp))

variable (PT : Type*) [Fintype PT] [DecidableEq PT]

/-- The index bits above the lowest. -/
theorem nCt_lt (i : Fin (nCt pp)) : (i : ℕ) + 1 < pp.K₁ := by
  have h := i.2; simp only [nCt] at h; omega

def ιHi : Fin (nCt pp) ↪ TWp pp PT :=
  ⟨fun i => Sum.inl (Sum.inl ⟨i + 1, nCt_lt pp i⟩), fun a b e => by
    simp only [Sum.inl.injEq, Fin.mk.injEq] at e; exact Fin.ext (by omega)⟩

omit [Fintype PT] [DecidableEq PT] in
theorem ιHi_apply (i : Fin (nCt pp)) : ιHi pp PT i = Sum.inl (Sum.inl ⟨i + 1, nCt_lt pp i⟩) :=
  rfl

/-- The input wires of the control program. -/
def ctIn : Fin (nCt pp + 0) ↪ TWp pp PT :=
  appEmb (ιHi pp PT) ιNone (fun _ j => Fin.elim0 j)

/-- The control wire. -/
def ctOut (pa : RtA pp ↪ PT) : Fin 1 ↪ TWp pp PT :=
  ⟨fun _ => Sum.inr (pa (Sum.inl 0)), fun a b _ => Subsingleton.elim a b⟩

omit [Fintype PT] [DecidableEq PT] in
theorem ctOut_apply (pa : RtA pp ↪ PT) (j : Fin 1) :
    ctOut pp PT pa j = Sum.inr (pa (Sum.inl 0)) := rfl

/-- The lowest index wire. -/
def wLo (hK : 0 < pp.K₁) : TWp pp PT := Sum.inl (Sum.inl ⟨0, hK⟩)

omit [Fintype PT] [DecidableEq PT] in
theorem wLo_ne (hK : 0 < pp.K₁) (pa : RtA pp ↪ PT) :
    Sum.inr (pa (Sum.inl 0)) ≠ wLo pp PT hK := by simp [wLo]

/-- **The controlled rotation of the lowest index bit**: `(S H)†`, a controlled twirl of the
rotation word, `S H`. -/
noncomputable def rotAct (wd : ℝ → List OG) (θ : ℝ) (hK : 0 < pp.K₁) (pa : RtA pp ↪ PT) : ECirc (TWp pp PT) :=
  onW (wLo pp PT hK) (owAdj wWord) ++
    ctwsC wd [(Sum.inr (pa (Sum.inl 0)), wLo pp PT hK, θ / 2)] ++ onW (wLo pp PT hK) wWord

/-- **The rotation of the index labels `0` and `1`**: compute the bit `[index < 2]`, the controlled
rotation, uncompute. -/
noncomputable def ctC (wd : ℝ → List OG) (θ : ℝ) (hK : 0 < pp.K₁) (pa : RtA pp ↪ PT) : ECirc (TWp pp PT) :=
  wordActC (wdC pp) (ctIn pp PT) (ctOut pp PT pa) (fun p => Sum.inr (pa (Sum.inr (Sum.inl p))))
    (fun g => Sum.inr (pa (Sum.inr (Sum.inr g)))) (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, ctG_pos pp⟩))))
    (portProg (nCt pp) 0 (Nat.clog 2 (nCt pp + 1)) 1) (fun _ => (nCt pp + 0 + 4, 0))
    (rotAct pp PT wd θ hK pa)

variable {pp PT} {d L : ℕ} [NeZero d] (h : TOK pp d L)

theorem labelK_zero : (Enum.equiv (labelK d L 0) : ℕ) = 0 := by
  show (Fin.ofNat d 0 : ℕ) = 0
  simp [Fin.ofNat]

theorem labelK_one (hd : 2 ≤ d) : (Enum.equiv (labelK d L 1) : ℕ) = 1 := by
  show (Fin.ofNat d 1 : ℕ) = 1
  simp only [Fin.ofNat, Fin.val_mk]
  exact Nat.mod_eq_of_lt hd

theorem lt_two_iff_label (hd : 2 ≤ d) (c : Fin d ⊕ Fin L) :
    (Enum.equiv c : ℕ) < 2 ↔ c = labelK d L 0 ∨ c = labelK d L 1 := by
  constructor
  · intro hc
    have h0 := labelK_zero (d := d) (L := L)
    have h1 := labelK_one (L := L) hd
    rcases (by omega : (Enum.equiv c : ℕ) = 0 ∨ (Enum.equiv c : ℕ) = 1) with e | e
    · left; exact Enum.equiv.injective (Fin.ext (e.trans h0.symm))
    · right; exact Enum.equiv.injective (Fin.ext (e.trans h1.symm))
  · rintro (rfl | rfl)
    · rw [labelK_zero]; omega
    · rw [labelK_one hd]; omega

theorem labelK01_ne (hd : 2 ≤ d) : labelK d L 0 ≠ labelK d L 1 := fun e => by
  have := congrArg (fun c => (Enum.equiv c : ℕ)) e
  simp only [labelK_zero, labelK_one hd] at this
  omega

/-- The index number of the exchanged labels. -/
theorem num_swap01 (hd : 2 ≤ d) (c : Fin d ⊕ Fin L) (hc : c = labelK d L 0 ∨ c = labelK d L 1) :
    (Enum.equiv (Equiv.swap (labelK d L 0) (labelK d L 1) c) : ℕ) = 1 - (Enum.equiv c : ℕ) := by
  rcases hc with rfl | rfl
  · rw [Equiv.swap_apply_left, labelK_zero, labelK_one hd]
  · rw [Equiv.swap_apply_right, labelK_zero, labelK_one hd]

/-- **The exchange of the labels `0` and `1` flips the lowest index bit.** -/
theorem enc_swap01 (hd : 2 ≤ d) (hK : 0 < pp.K₁) (y : TRg pp d L)
    (hy : y.1 = labelK d L 0 ∨ y.1 = labelK d L 1) :
    (tE h PT).enc (Equiv.swap (labelK d L 0) (labelK d L 1) y.1, y.2) =
      flipAt (wLo pp PT hK) ((tE h PT).enc y) := by
  have hn := num_swap01 hd y.1 hy
  have hlt : (Enum.equiv y.1 : ℕ) < 2 := (lt_two_iff_label hd y.1).2 hy
  funext w
  rcases w with ((i | w) | p)
  · by_cases hi : (i : ℕ) = 0
    · have e : (Sum.inl (Sum.inl i) : TWp pp PT) = wLo pp PT hK := by
        rw [wLo]; congr; exact Fin.ext hi
      rw [e, flipAt_self, ← e, tg_idx, tg_idx, hn]
      rcases (by omega : (Enum.equiv y.1 : ℕ) = 0 ∨ (Enum.equiv y.1 : ℕ) = 1) with e0 | e1
      · rw [e0, natBits_zero_apply, natBits_one_apply, ite_eq_left hi]; simp
      · rw [e1, natBits_zero_apply, natBits_one_apply, ite_eq_left hi]; decide
    · have hne : (Sum.inl (Sum.inl i) : TWp pp PT) ≠ wLo pp PT hK := by
        rw [wLo]; intro e; simp only [Sum.inl.injEq] at e; exact hi (congrArg Fin.val e)
      rw [flipAt_ne hne, tg_idx, tg_idx, hn]
      rcases (by omega : (Enum.equiv y.1 : ℕ) = 0 ∨ (Enum.equiv y.1 : ℕ) = 1) with e0 | e1
      · rw [e0, natBits_zero_apply, natBits_one_apply, ite_eq_right hi]
      · rw [e1, natBits_zero_apply, natBits_one_apply, ite_eq_right hi]
  · rw [flipAt_ne (by simp [wLo])]; rfl
  · rw [flipAt_ne (by simp [wLo])]; rfl

theorem wireLens_set_flipAt {K : ℕ} (tgt : Fin K ↪ TWp pp PT) {t : TWp pp PT}
    (ht : ∀ k, tgt k ≠ t) (x : St (TWp pp PT)) (v : Fin K → ZMod 2) :
    (wireLens tgt).set (flipAt t x) v = flipAt t ((wireLens tgt).set x v) := by
  funext w
  by_cases hw : ∃ k, tgt k = w
  · obtain ⟨k, rfl⟩ := hw
    rw [wireLens_set_tgt, flipAt_ne (ht k), wireLens_set_tgt]
  · simp only [not_exists] at hw
    rw [wireLens_set_of_not hw]
    by_cases hwt : w = t
    · rw [hwt, flipAt_self, flipAt_self, wireLens_set_of_not (by rw [← hwt]; exact hw)]
    · rw [flipAt_ne hwt, flipAt_ne hwt, wireLens_set_of_not hw]

omit [DecidableEq PT] in
/-- **The control program computes `[index < 2]`.** -/
theorem ctBits (y : TRg pp d L) :
    ProgBits (wdC pp) (portProg (nCt pp) 0 (Nat.clog 2 (nCt pp + 1)) 1)
      (fun _ : Fin 1 => (nCt pp + 0 + 4, 0)) (fun i => (tE h PT).enc y (ctIn pp PT i))
      (fun _ => if (Enum.equiv y.1 : ℕ) < 2 then 1 else 0) := by
  have := portBits (E := tE h PT) (ιz := ιHi pp PT) (ιb := ιNone) (hzb := fun _ j => Fin.elim0 j)
    (m := Nat.clog 2 (nCt pp + 1)) (D := 1) (Wd := wdC pp) (fb := fun _ => 0)
    (lt_pow_clog _) (by norm_num) le_rfl (by show 0 + 2 ≤ Nat.clog 2 (nCt pp + 1) + 2; omega)
    (fun _ => by norm_num) (fun _ j => Fin.elim0 j)
    (fun y : TRg pp d L => (Enum.equiv y.1 : ℕ) < 2) (fun y => ?_) y false
  · simpa [ctIn] using this
  · rw [← lt_two_iff_bits ((Enum.equiv y.1).2.trans_le h.hI)]
    simp only [ιHi_apply, tg_idx, Nat.lt_one_iff, and_true]

end Rot0

/-! ### The rotation of the labels `0` and `1`, implemented -/

section Rot0Impl

variable {pp : PPar} {PT : Type*} [Fintype PT] [DecidableEq PT] {d L : ℕ} [NeZero d]
  (h : TOK pp d L)

/-- The matrix of the rotation of the lowest index bit. -/
noncomputable def rotG (θ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  matT * matT * matH * rz θ * (matT * matT * matH)ᴴ

/-- The controlled rotation as a one-wire gate controlled by the control bit. -/
theorem rotAct_near (hK : 0 < pp.K₁) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) (θ : ℝ)
    (pa : RtA pp ↪ PT) :
    ‖(rotAct pp PT wd θ hK pa).eval - ctrlW (wLo pp PT hK)
      (fun r => if r ⟨_, wLo_ne pp PT hK pa⟩ = 0 then 1 else rotG θ)‖ ≤ 2 * η := by
  set t := wLo pp PT hK
  set c : TWp pp PT := Sum.inr (pa (Sum.inl 0))
  have hct : c ≠ t := wLo_ne pp PT hK pa
  set Wm := owEval wWord
  have hW : Wm ∈ unitaryGroup (ZMod 2) ℂ := owEval_mem_unitaryGroup _
  have hWs : Wmᴴ ∈ unitaryGroup (ZMod 2) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hW
  have hWW : Wm * Wmᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 hW
  set l : List (TWp pp PT × TWp pp PT × ℝ) := [(c, t, θ / 2)]
  have hl : ∀ p ∈ l, p.1 ≠ p.2.1 := by simp [l, hct]
  have herr := ctwsC_err hwd l hl
  have hlen : ((l.length : ℕ) : ℝ) = 1 := by simp [l]
  rw [hlen, mul_one] at herr
  have hD : diagonal (crzD l) = ctrlW t (fun r => if r ⟨c, hct⟩ = 0 then 1 else rz (2 * (θ / 2))) := by
    rw [ctrlW_rz_eq_diagonal hct]
    congr 1; funext x
    simp [crzD, l]
  have h1 : (rotAct pp PT wd θ hK pa).eval =
      onWire t Wm * ((ctwsC wd l).eval * onWire t Wmᴴ) := by
    simp only [rotAct, ECirc.eval_append, eval_onW, owEval_adj]; rfl
  have h2 : ctrlW t (fun r => if r ⟨c, hct⟩ = 0 then 1 else rotG θ) =
      onWire t Wm * (diagonal (crzD l) * onWire t Wmᴴ) := by
    rw [hD]
    show _ = ctrlW t (fun _ => Wm) * (_ * ctrlW t (fun _ => Wmᴴ))
    rw [ctrlW_mul, ctrlW_mul]
    congr 1; funext r
    split_ifs
    · rw [Matrix.one_mul, hWW]
    · rw [rotG, ← owEval_wWord, show 2 * (θ / 2) = θ by ring, Matrix.mul_assoc]
  have e : (rotAct pp PT wd θ hK pa).eval -
      ctrlW t (fun r => if r ⟨c, hct⟩ = 0 then 1 else rotG θ) =
        onWire t Wm * ((ctwsC wd l).eval - diagonal (crzD l)) * onWire t Wmᴴ := by
    rw [h1, h2, ← Matrix.mul_sub, ← Matrix.sub_mul, Matrix.mul_assoc]
  rw [e, norm_mul_unitary (onWire_mem_unitaryGroup hWs),
    norm_unitary_mul (onWire_mem_unitaryGroup hW)]
  exact herr

/-- **The rotation of the index labels `0` and `1` in elementary gates**, within `2 η`. -/
theorem trm_rot0_impl (hd : 2 ≤ d) (hK : 0 < pp.K₁) {wd : ℝ → List OG} {η : ℝ}
    (hwd : WordsOK wd η) (θ : ℝ) (pa : RtA pp ↪ PT) :
    Impl (tE h PT) (ctC pp PT wd θ hK pa).eval
      (liftR (twoLevel (labelK d L 0) (labelK d L 1) (ryM θ))) (2 * η) := by
  set pad : Fin (nCt pp + 0) × Fin (wdC pp - 1) → TWp pp PT :=
    fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))
  set work : Fin (ctG pp) → TWp pp PT := fun g => Sum.inr (pa (Sum.inr (Sum.inr g)))
  have hin : ∀ i, ∃ j, ctIn pp PT i = Sum.inl (Sum.inl j) := fun i => by
    have hi := i.2
    refine ⟨⟨i + 1, nCt_lt pp ⟨i, by omega⟩⟩, ?_⟩
    show appF _ _ i = _
    rw [appF_lo _ _ (show (i : ℕ) < nCt pp by omega), ιHi_apply]
  have hinj : Function.Injective (Sum.elim (ctIn pp PT) (Sum.elim pad work)) := by
    rintro (i | i | i) (i' | i' | i') e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · rw [(ctIn pp PT).injective e]
    · obtain ⟨j, hj⟩ := hin i; rw [hj] at e; simp [pad] at e
    · obtain ⟨j, hj⟩ := hin i; rw [hj] at e; simp [work] at e
    · obtain ⟨j, hj⟩ := hin i'; rw [hj] at e; simp [pad] at e
    · simp only [pad, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at e; rw [e]
    · simp [pad, work] at e
    · obtain ⟨j, hj⟩ := hin i'; rw [hj] at e; simp [work] at e
    · simp [pad, work] at e
    · simp only [work, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq] at e; rw [e]
  have hout : ∀ a j, Sum.elim (ctIn pp PT) (Sum.elim pad work) a ≠ ctOut pp PT pa j := by
    rintro (i | i | i) j e <;> simp only [Sum.elim_inl, Sum.elim_inr, ctOut_apply] at e
    · obtain ⟨k, hk⟩ := hin i; rw [hk] at e; simp at e
    · simp [pad] at e
    · simp [work] at e
  have hG : 2 + 6 * wdC pp ^ 2 * letsSize (portProg (nCt pp) 0 (Nat.clog 2 (nCt pp + 1)) 1) ≤
      ctG pp := by
    rw [letsSize_portProg]; rfl
  set cv : TRg pp d L → Fin 1 → ZMod 2 := fun y _ => if (Enum.equiv y.1 : ℕ) < 2 then 1 else 0
    with hcv
  obtain ⟨E', hE'⟩ : ∃ E' : Enc (TRg pp d L) (TWp pp PT), ∀ y,
      E'.enc y = (wireLens (ctOut pp PT pa)).set ((tE h PT).enc y) (cv y) :=
    ⟨(tE h PT).mapSt (RCirc.perm (wordBenRC (wdC pp) (ctIn pp PT) (ctOut pp PT pa) pad work
      (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, ctG_pos pp⟩))))
      (portProg (nCt pp) 0 (Nat.clog 2 (nCt pp + 1)) 1) (fun _ => (nCt pp + 0 + 4, 0)))),
      fun y => by
        show RCirc.perm _ _ = _
        rw [wordBenRC_spec (by show 2 ≤ Nat.clog 2 (nCt pp + 1) + 2; omega) hinj hout
          (portProg_ok _ _ _ _) hG (fun p => rfl)
          (fun g => rfl) (ctBits h y)]
        congr 1; funext j; rw [ctOut_apply, tg_pool, zero_add]⟩
  refine Impl.of_wordAct (by show 2 ≤ Nat.clog 2 (nCt pp + 1) + 2; omega) hinj hout
    (portProg_ok _ _ _ _) hG (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) cv (fun y => ctBits h y) hE' ?_
  have hct := wLo_ne pp PT hK pa
  refine Impl.of_near (rotAct_near hK hwd θ pa) ?_
  have hl01 := labelK01_ne (L := L) hd
  have hcE : ∀ y, E'.enc y (Sum.inr (pa (Sum.inl 0))) =
      if y.1 = labelK d L 0 ∨ y.1 = labelK d L 1 then 1 else 0 := by
    intro y
    rw [hE', ← ctOut_apply pp PT pa 0, wireLens_set_tgt]
    show (if (Enum.equiv y.1 : ℕ) < 2 then (1 : ZMod 2) else 0) = _
    by_cases hy : y.1 = labelK d L 0 ∨ y.1 = labelK d L 1
    · rw [ite_eq_left ((lt_two_iff_label hd y.1).2 hy), ite_eq_left hy]
    · rw [ite_eq_right (fun e => hy ((lt_two_iff_label hd y.1).1 e)), ite_eq_right hy]
  have hnot : ∀ k, ctOut pp PT pa k ≠ wLo pp PT hK := fun k => by
    rw [ctOut_apply]; exact hct
  rw [ryM_eq]
  refine ctrlW_twoLevel E' hct hl01 _ hcE (fun y hy => ?_) (fun y hy => ?_)
  · rw [hE', hE', enc_swap01 h hd hK y hy, wireLens_set_flipAt _ hnot]
    congr 2
    funext j
    show (if (Enum.equiv (Equiv.swap (labelK d L 0) (labelK d L 1) y.1) : ℕ) < 2 then (1 : ZMod 2)
      else 0) = if (Enum.equiv y.1 : ℕ) < 2 then 1 else 0
    rw [ite_eq_left ((lt_two_iff_label hd _).2 (by
        rcases hy with e | e <;> rw [e] <;> simp)),
      ite_eq_left ((lt_two_iff_label hd y.1).2 hy)]
  · rw [hE', wireLens_set_of_not hnot, wLo, tg_idx]
    rcases hy with e | e
    · rw [e, labelK_zero, natBits_zero_apply, decide_eq_false hl01]; rfl
    · rw [e, labelK_one hd, natBits_one_apply, ite_eq_left rfl, decide_eq_true rfl]; rfl

end Rot0Impl

/-! ### The rotations on consecutive labels and their product -/

section Rot

theorem permMat_conj {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : Equiv.Perm Y)
    (G : Matrix Y Y ℂ) : permMat σ.symm * (G * permMat σ) = G.submatrix σ σ := by
  ext y' y
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, submatrix_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ y')]
  · rw [ite_eq_left (σ.symm_apply_apply y').symm]
    rw [Finset.sum_eq_single (σ y) (fun b _ hb => ite_eq_right hb) (by simp)]
    simp
  · intro b _ hb
    rw [ite_eq_right]
    intro e
    exact hb (by rw [e, Equiv.apply_symm_apply])
  · simp

theorem twoLevel_perm {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) (i j : X)
    (A : Matrix Bool Bool ℂ) (a b : X) :
    twoLevel i j A (σ a) (σ b) = twoLevel (σ.symm i) (σ.symm j) A a b := by
  simp only [twoLevel, Matrix.of_apply, ← Equiv.eq_symm_apply, EmbeddingLike.apply_eq_iff_eq]

variable {pp : PPar} {PT : Type*} [Fintype PT] [DecidableEq PT] {d L : ℕ} [NeZero d]
  (h : TOK pp d L)

omit [NeZero d] in
theorem shT_symm (k : ℕ) (hk : k ≤ d + L) :
    shT (pp := pp) (d + L - k) (Nat.sub_le _ _) = (shT k hk).symm := by
  refine Equiv.ext fun y => ?_
  rw [Equiv.eq_symm_apply, shT_apply, shT_apply]
  refine Prod.ext ?_ rfl
  apply (Enum.equiv : Fin d ⊕ Fin L ≃ _).injective
  apply Fin.ext
  rw [num_shIdx, num_shIdx, show d + L - (d + L - k) = k by omega]
  have hx := (Enum.equiv y.1).2
  have := shift_inv (N := d + L) (c := d + L - k) (x := Enum.equiv y.1) (Nat.sub_le _ _) hx
  rwa [show d + L - (d + L - k) = k by omega] at this

theorem shIdx_label (k : ℕ) (hk : k + 1 < d) :
    (shIdx d L k (by omega)).symm (labelK d L 0) = labelK d L k ∧
      (shIdx d L k (by omega)).symm (labelK d L 1) = labelK d L (k + 1) := by
  have hd : 2 ≤ d := by omega
  have hk' : (Enum.equiv (labelK d L k) : ℕ) = k := by
    show (Fin.ofNat d k : ℕ) = k
    simp only [Fin.ofNat, Fin.val_mk]; exact Nat.mod_eq_of_lt (by omega)
  have hk1 : (Enum.equiv (labelK d L (k + 1)) : ℕ) = k + 1 := by
    show (Fin.ofNat d (k + 1) : ℕ) = k + 1
    simp only [Fin.ofNat, Fin.val_mk]; exact Nat.mod_eq_of_lt hk
  constructor
  · rw [Equiv.symm_apply_eq]
    apply (Enum.equiv : Fin d ⊕ Fin L ≃ _).injective
    apply Fin.ext
    rw [num_shIdx, hk', labelK_zero, show k + (d + L - k) = 0 + (d + L) by omega,
      Nat.add_mod_right, Nat.zero_mod]
  · rw [Equiv.symm_apply_eq]
    apply (Enum.equiv : Fin d ⊕ Fin L ≃ _).injective
    apply Fin.ext
    rw [num_shIdx, hk1, labelK_one hd, show k + 1 + (d + L - k) = 1 + (d + L) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

variable (pp PT d L) in
/-- **The rotation on the labels `k`, `k + 1`**: shift by `-k`, rotate the labels `0`, `1`, shift
back. -/
noncomputable def rotC (wd : ℝ → List OG) (k : ℕ) (hK : 0 < pp.K₁) (pa₁ : ShA pp ↪ PT)
    (pa₂ : RtA pp ↪ PT) : ECirc (TWp pp PT) :=
  shC pp PT (d + L) k pa₁ ++ ctC pp PT wd (givensAngle d k) hK pa₂ ++
    shC pp PT (d + L) (d + L - k) pa₁

/-- **The Givens rotation on the labels `k`, `k + 1` in elementary gates**, within `2 η`. -/
theorem trm_rot_impl {k : ℕ} (hk : k + 1 < d) (hK : 0 < pp.K₁) {wd : ℝ → List OG} {η : ℝ}
    (hwd : WordsOK wd η) (pa₁ : ShA pp ↪ PT) (pa₂ : RtA pp ↪ PT) :
    Impl (tE h PT) (rotC pp PT d L wd k hK pa₁ pa₂).eval
      (liftR (twoLevel (labelK d L k) (labelK d L (k + 1)) (ryM (givensAngle d k)))) (2 * η) := by
  have hd : 2 ≤ d := by omega
  have hkN : k ≤ d + L := by omega
  have h1 := trm_sh_impl h k hkN pa₁
  have h2 := trm_rot0_impl h hd hK hwd (givensAngle d k) pa₂
  have h3 := trm_sh_impl h (d + L - k) (Nat.sub_le _ _) pa₁
  have hG₀ : liftR (twoLevel (labelK d L 0) (labelK d L 1) (ryM (givensAngle d k))) ∈
      unitaryGroup (TRg pp d L) ℂ :=
    liftR_mem_unitaryGroup (twoLevel_mem _ _ (labelK01_ne hd) (ryM_mem _))
  have h12 := h1.append h2 (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _))
  have h123 := h12.append h3 (norm_le_one_of_mem_unitaryGroup
    (Submonoid.mul_mem _ hG₀ (permMat_mem_unitaryGroup _)))
  have e : permMat (shT (pp := pp) (d + L - k) (Nat.sub_le _ _)) *
      (liftR (twoLevel (labelK d L 0) (labelK d L 1) (ryM (givensAngle d k))) *
        permMat (shT k hkN)) =
      liftR (twoLevel (labelK d L k) (labelK d L (k + 1)) (ryM (givensAngle d k))) := by
    rw [shT_symm k hkN, permMat_conj]
    ext y' y
    simp only [submatrix_apply, shT_apply, liftR, Matrix.of_apply]
    rw [twoLevel_perm, (shIdx_label k hk).1, (shIdx_label k hk).2]
  rw [e] at h123
  exact h123.mono (by linarith)

variable (pp PT d L) in
/-- **The Givens product** `givensU d L k` in elementary gates: the rotations on the labels
`0, 1`, …, `k - 1, k`. -/
noncomputable def givC (wd : ℝ → List OG) (hK : 0 < pp.K₁) (pa₁ : ShA pp ↪ PT)
    (pa₂ : RtA pp ↪ PT) : ℕ → ECirc (TWp pp PT)
  | 0 => []
  | k + 1 => givC wd hK pa₁ pa₂ k ++ rotC pp PT d L wd k hK pa₁ pa₂

/-- **The Givens product in elementary gates**, within `2 η k`. -/
theorem trm_giv_impl (hK : 0 < pp.K₁) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η)
    (pa₁ : ShA pp ↪ PT) (pa₂ : RtA pp ↪ PT) :
    ∀ k, k < d → Impl (tE h PT) (givC pp PT d L wd hK pa₁ pa₂ k).eval
      (liftR (givensU d L k)) (k * (2 * η))
  | 0, _ => by
    show Impl _ (ECirc.eval []) (liftR (givensU d L 0)) (((0 : ℕ) : ℝ) * (2 * η))
    rw [ECirc.eval_nil, givensU, liftR_one, Nat.cast_zero, zero_mul]
    exact Impl.one
  | k + 1, hk => by
    have ih := trm_giv_impl hK hwd pa₁ pa₂ k (by omega)
    have hr := trm_rot_impl h hk hK hwd pa₁ pa₂
    have hU : ‖(liftR (givensU d L k) : Matrix (TRg pp d L) (TRg pp d L) ℂ)‖ ≤ 1 :=
      norm_le_one_of_mem_unitaryGroup (liftR_mem_unitaryGroup (givensU_mem d L k (by omega)))
    have := ih.append hr hU
    show Impl _ (givC pp PT d L wd hK pa₁ pa₂ k ++ rotC pp PT d L wd k hK pa₁ pa₂).eval
      (liftR (twoLevel (labelK d L k) (labelK d L (k + 1)) (ryM (givensAngle d k)) *
        givensU d L k)) _
    rw [← liftR_mul]
    exact this.mono (by push_cast; linarith)

/-- **The adjoint uniform-row unitary of the terminal in elementary gates**, within
`2 η (d - 1)`. -/
theorem trm_urow_impl (hK : 0 < pp.K₁) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η)
    (pa₁ : ShA pp ↪ PT) (pa₂ : RtA pp ↪ PT) :
    Impl (tE h PT) (givC pp PT d L wd hK pa₁ pa₂ (d - 1)).adj.eval
      (liftR (uRowGateE d L)ᴴ) ((d - 1 : ℕ) * (2 * η)) := by
  rw [← liftR_conjTranspose]
  exact (trm_giv_impl h hK hwd pa₁ pa₂ (d - 1) (by have := NeZero.pos d; omega)).adj_circ
    (liftR_mem_unitaryGroup (uRowGateE_mem d L))

end Rot

end Elem

end LinearQuerySynthesis
