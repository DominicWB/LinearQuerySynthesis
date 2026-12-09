/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.TrmW4

/-!
# The terminal of Appendix H.4 in elementary gates: the assembly and the terminal level

The terminal `termCX` with the preparation of `IvB.famXW` in elementary gates: the column
preparation (exact), the adjoint uniform row (`d - 1` gadget rotations), the attenuation (one
gadget rotation), the exchange and the reflections (exact). Each rotation is within `8·2^{-r}`, so
one unamplified terminal is within `d·8·2^{-r}` and the terminal with `26` rounds within
`53 d·8·2^{-r}`.

* `TPoolX`, `tpPrX`, …: the pool of the terminal.
* `tUnOpsX`, `trmOpsX`; `tUnErrX`, `tErrX`; **`xtrm_un_wimpl`**, **`xtrm_wimpl`**.
* `trmIdxX`, `trmLW`, **`trmLW_spec`**: the index and the local-field wires of the terminal.
* **`levelSpecXE_zero`**: the terminal level of `LevelSpecXE`, on the pool
  `(TPoolX ⊕ StPoolX) ⊕ QA` (the stage pool and the reference for the stages above, both clean);
  the terminal has no grid transform, so its circuit with the references removed is itself.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-! ### The pool -/

section Pool

variable (K₁ q Kh r β : ℕ)

/-- **The pool of the terminal**: the preparation, the tag exchange, the binary exchange, the port
test, the attenuation, the Givens rotations. -/
abbrev TPoolX := PrepA K₁ q Kh r β ⊕ (LX.LPMixA (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) ⊕ (LX.LBsA K₁ ⊕
  (LX.LPtA (nWTX K₁ q Kh r β) K₁ ⊕ (AtP r ⊕ GvP K₁ r))))

set_option synthInstance.maxSize 100000 in
noncomputable instance (priority := high) instFintypeTPoolX : Fintype (TPoolX K₁ q Kh r β) := by
  unfold TPoolX; infer_instance

set_option synthInstance.maxSize 100000 in
noncomputable instance (priority := high) instDecEqTPoolX : DecidableEq (TPoolX K₁ q Kh r β) := by
  unfold TPoolX; infer_instance

def tpPrX : PrepA K₁ q Kh r β ↪ TPoolX K₁ q Kh r β := ⟨fun a => .inl a, fun a b e => by simpa using e⟩
def tpMxX : LX.LPMixA (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) ↪ TPoolX K₁ q Kh r β :=
  ⟨fun a => .inr (.inl a), fun a b e => by simpa using e⟩
def tpBsX : LX.LBsA K₁ ↪ TPoolX K₁ q Kh r β := ⟨fun a => .inr (.inr (.inl a)), fun a b e => by simpa using e⟩
noncomputable def tpPtX : LX.LPtA (nWTX K₁ q Kh r β) K₁ ↪ TPoolX K₁ q Kh r β :=
  ⟨fun a => .inr (.inr (.inr (.inl a))), fun a b e => by simpa using e⟩
def tpAtX : AtP r ↪ TPoolX K₁ q Kh r β :=
  ⟨fun a => .inr (.inr (.inr (.inr (.inl a)))), fun a b e => by simpa using e⟩
def tpGvX : GvP K₁ r ↪ TPoolX K₁ q Kh r β :=
  ⟨fun a => .inr (.inr (.inr (.inr (.inr a)))), fun a b e => by simpa using e⟩

/-- The wires of the terminal with its pool. -/
abbrev TWqX := TWrX K₁ q Kh r β ⊕ TPoolX K₁ q Kh r β

end Pool

/-! ### The operations -/

section Ops

variable (K₁ q Kh r β d : ℕ) [NeZero d] {T : Type*}

/-- The column preparation of the terminal. -/
noncomputable def tPrepOpsX (t₁ t₂ : T) : List (EOp T (K₁ + CoefW.KW q Kh r β) (TWqX K₁ q Kh r β)) :=
  (pOpsW K₁ Kh β (MixW K₁ 0) (tpPrX K₁ q Kh r β)
    (LX.lpMixC (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) (Enum.card Unit)
      (Enum.card ((Fin d × Unit) × Bool)) (tpMxX K₁ q Kh r β)) t₁ t₂).map
        (EOp.map (ιTX K₁ q Kh r β (TPoolX K₁ q Kh r β)))

/-- **The unamplified terminal in elementary gates.** -/
noncomputable def tUnOpsX (t₁ t₂ : T) : List (EOp T (K₁ + CoefW.KW q Kh r β) (TWqX K₁ q Kh r β)) :=
  tPrepOpsX K₁ q Kh r β d t₁ t₂ ++
    (EOps.ofCirc (((gvPC d K₁ r (d - 1)).adj).map (ιGv K₁ q Kh β (tpGvX K₁ q Kh r β))) ++
      (EOps.ofCirc ((atC r (attA r (termAtt d)) (attB r (termAtt d))).map
          (ιAt K₁ q Kh β (tpAtX K₁ q Kh r β))) ++
        EOps.ofCirc (tswCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (tpBsX K₁ q Kh r β))))

/-- **The terminal in elementary gates**: `n` rounds of amplification. -/
noncomputable def trmOpsX (t₁ t₂ : T) : ℕ → List (EOp T (K₁ + CoefW.KW q Kh r β) (TWqX K₁ q Kh r β))
  | 0 => tUnOpsX K₁ q Kh r β d t₁ t₂
  | n + 1 => trmOpsX t₁ t₂ n ++
      (EOps.ofCirc (trCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (tpPtX K₁ q Kh r β) false) ++
        (EOps.adj (tUnOpsX K₁ q Kh r β d t₁ t₂) ++
          (EOps.ofCirc (trCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (tpPtX K₁ q Kh r β) true) ++
            tUnOpsX K₁ q Kh r β d t₁ t₂)))

end Ops

/-! ### The error -/

/-- The error of the unamplified terminal: the preparation, the Givens rotations, the attenuation,
the exchange. -/
noncomputable def tUnErrX (r d : ℕ) : ℝ :=
  (0 + (0 + (0 + (0 + (0 + (0 + 0)))))) +
    ((d - 1 : ℕ) * (8 * (1 / 2 ^ r)) + (8 * (1 / 2 ^ r) + 0))

/-- The error of the terminal with `n` rounds of amplification. -/
noncomputable def tErrX (εU : ℝ) : ℕ → ℝ
  | 0 => εU
  | n + 1 => tErrX εU n + (0 + (εU + (0 + εU)))

theorem tErrX_eq (εU : ℝ) (n : ℕ) : tErrX εU n = (2 * n + 1) * εU := by
  induction n with
  | zero => simp [tErrX]
  | succ n ih => rw [tErrX, ih]; push_cast; ring

theorem tUnErrX_eq (r d : ℕ) (hd : 1 ≤ d) : tUnErrX r d = d * (8 * (1 / 2 ^ r)) := by
  rw [tUnErrX, Nat.cast_sub hd]
  push_cast
  ring

/-! ### The gates -/

section Gates

variable {K₁ q Kh r β : ℕ}

/-- The gates of one Givens rotation: two exchanges and the selected round. -/
abbrev gvRB (K₁ r : ℕ) : ℕ :=
  2 * (19 * (8 * gGv K₁ r + 5 * (K₁ + 1))) + (2 * (19 * (4 * gGv K₁ r + (2 * r + 4))) + rndB r)

theorem length_gvTC_le (k : ℕ) :
    (gvTC (K₁ := K₁) (r := r) k).length ≤ 19 * (8 * gGv K₁ r + 5 * (K₁ + 1)) := by
  have hG := gvT_cost (K₁ := K₁) (r := r) k
  have h := LX.length_lowerLPerm_le (K₁ + 4) (K₁ + 1) (gvTin (K₁ := K₁) (r := r)) gvTout gvTpad
    gvTwork gvTgt (gvTProg K₁ k) (gvTProg K₁ k) (gvTO K₁) (gvTO K₁) hG hG
  unfold gvTC
  omega

theorem length_gvGC_le (k : ℕ) (A B : ℤ) :
    (gvGC (K₁ := K₁) (r := r) k A B).length ≤ 2 * (19 * (4 * gGv K₁ r + (2 * r + 4))) + rndB r := by
  have hG := gvG_cost (K₁ := K₁) (r := r) k A B
  have h1 := LX.length_lwordActC_le (K₁ + r + 4) K₁ (n := 1) gvSin gvSout gvSpad gvSwork gvTgt
    (gvSProg K₁ k r A B) (gvSO r)
    ((roundW (gcw gvGw gvSout gvTgt gv_hout gv_ht gv_hot) .y).map (gψ (gvGw (K₁ := K₁))))
  have h2 := length_roundW_le (gcw (gvGw (K₁ := K₁) (r := r)) gvSout gvTgt gv_hout gv_ht gv_hot) PK.y
  rw [ECirc.length_map] at h1
  unfold gvGC rndB
  omega

theorem length_gvC_le (k : ℕ) (A B : ℤ) : (gvC (K₁ := K₁) (r := r) k A B).length ≤ gvRB K₁ r := by
  have h1 := length_gvTC_le (K₁ := K₁) (r := r) k
  have h2 := length_gvGC_le (K₁ := K₁) (r := r) k A B
  unfold gvC
  simp only [List.length_append]
  unfold gvRB
  omega

theorem length_gvPC_le (d : ℕ) : ∀ n, (gvPC d K₁ r n).length ≤ n * gvRB K₁ r
  | 0 => by simp [gvPC]
  | n + 1 => by
    have h1 := length_gvPC_le d n
    have h2 := length_gvC_le (K₁ := K₁) (r := r) n (gvA d r n) (gvB d r n)
    rw [gvPC, List.length_append, Nat.succ_mul]
    omega

/-- The gates of the attenuation: two exchanges (three CNOTs each) and the constant round. -/
abbrev atB (r : ℕ) : ℕ := 2 * (19 * 3) + (2 * (19 * (4 * gAt r + (2 * r + 4))) + rndB r)

theorem length_atC_le (A B : ℤ) : (atC r A B).length ≤ atB r := by
  have h0 : (atSwC r).length ≤ 19 * 3 := by
    unfold atSwC
    have := RCirc.length_lower_le (swapRC (atFlag r) (atTgt r))
    simpa [swapRC] using this
  have hG : 2 + LX.lletsCost (r + 4) (lcstProg A B) ≤ gAt r := by
    rw [lletsCost_lcstProg]
  have h1 := LX.length_lwordActC_le (r + 4) 0 (atIn r) (atOut r) (atPad r) (atWork r) (atTgt r)
    (lcstProg A B) (cstO r)
    ((roundW (gcw (atGw r) (atOut r) (atTgt r) (at_hout r) (at_ht r) (at_hot r)) .y).map
      (gψ (atGw r)))
  have h2 := length_roundW_le (gcw (atGw r) (atOut r) (atTgt r) (at_hout r) (at_ht r) (at_hot r))
    PK.y
  rw [ECirc.length_map] at h1
  unfold atC atGC
  simp only [List.length_append]
  unfold atB rndB
  omega

/-- **The gates of the unamplified terminal.** -/
noncomputable abbrev tUnGX (K₁ q Kh r β d : ℕ) : ℕ :=
  prepGW K₁ q Kh r β + LX.lmixB (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) +
    ((d - 1) * gvRB K₁ r + (atB r + LX.lbsB K₁))

theorem gates_tUnOpsX_le (d : ℕ) [NeZero d] {T : Type*} (t₁ t₂ : T) :
    EOps.gates (tUnOpsX K₁ q Kh r β d t₁ t₂) ≤ tUnGX K₁ q Kh r β d := by
  unfold tUnOpsX tPrepOpsX
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_map, ECirc.length_map,
    ECirc.length_adj]
  have h1 := gates_pOpsW_le (tpPrX K₁ q Kh r β) (WT := MixW K₁ 0)
    (LX.lpMixC (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) (Enum.card Unit)
      (Enum.card ((Fin d × Unit) × Bool)) (tpMxX K₁ q Kh r β)) t₁ t₂
  have h2 := LX.length_lpMixC_le (ppW K₁ q Kh r β) K₁ 0 (tLX K₁) (Enum.card Unit)
    (Enum.card ((Fin d × Unit) × Bool)) (tpMxX K₁ q Kh r β)
  have h3 := length_gvPC_le (K₁ := K₁) (r := r) d (d - 1)
  have h4 := length_atC_le (r := r) (attA r (termAtt d)) (attB r (termAtt d))
  have h5 := LX.length_lbinSwapC_le (W := TWrX K₁ q Kh r β ⊕ TPoolX K₁ q Kh r β) d
    (ιOutX K₁ q Kh r β (TPoolX K₁ q Kh r β)) (ιIdxTX K₁ q Kh r β (TPoolX K₁ q Kh r β))
    ιOutX_ne_ιIdxTX ⟨fun a => .inr (tpBsX K₁ q Kh r β a), fun a b e => by simpa using e⟩
  unfold tswCX
  unfold tUnGX
  omega

/-- The gates of the two reflections of one round of amplification of the terminal. -/
noncomputable abbrev trPB (K₁ q Kh r β : ℕ) : ℕ :=
  2 * LX.lportB (nWTX K₁ q Kh r β) K₁

theorem gates_trmOpsX_le (d : ℕ) [NeZero d] {T : Type*} (t₁ t₂ : T) :
    ∀ n, EOps.gates (trmOpsX K₁ q Kh r β d t₁ t₂ n) ≤
      (2 * n + 1) * tUnGX K₁ q Kh r β d + n * trPB K₁ q Kh r β
  | 0 => by
    have h := gates_tUnOpsX_le (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) d t₁ t₂
    simpa [trmOpsX] using h
  | n + 1 => by
    have h0 := gates_trmOpsX_le d t₁ t₂ n
    have h1 := gates_tUnOpsX_le (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) d t₁ t₂
    have hr : ∀ b, (trCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (tpPtX K₁ q Kh r β) b).length ≤
        LX.lportB (nWTX K₁ q Kh r β) K₁ := fun b => by
      unfold trCX
      exact LX.length_lportC_le _ _ _ _ _ _
    have h2 := hr false
    have h3 := hr true
    rw [trmOpsX]
    simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_adj]
    unfold trPB
    nlinarith

end Gates

/-! ### The implementation -/

section Impl

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L)

/-- **The unamplified terminal in elementary gates**, within `d·8·2^{-r}`. -/
theorem xtrm_un_wimpl (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh) (hd8 : d ≤ 2 ^ tLX K₁)
    {T : Type*} (t₁ t₂ : T) :
    WImpl (encPool (tXE h) (TPoolX K₁ q Kh r β)) (tUnOpsX K₁ q Kh r β d t₁ t₂)
      (unampTX (d := d) (L := L) (K₁ := K₁) (IvB.famXW q Kh r β hKh) t₁ t₂) (tUnErrX r d) := by
  have hP := xtrm_prep_wimpl h hKh hq hd8 (tpPrX K₁ q Kh r β) (tpMxX K₁ q Kh r β) t₁ t₂
  rw [← codeT_eq d K₁] at hP
  exact WImpl.seq hP (WImpl.seq (WImpl.gate (xtrm_urow_impl h (tpGvX K₁ q Kh r β)))
    (WImpl.seq (WImpl.gate (xtrm_att_impl h (tpAtX K₁ q Kh r β) (termAtt d)))
      (WImpl.gate (xtrm_swap_impl h (tpBsX K₁ q Kh r β)))))

/-- **The terminal in elementary gates**: `trmOpsX n` implements `termCX … n` within
`(2n + 1)·d·8·2^{-r}`. -/
theorem xtrm_wimpl (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh) (hd8 : d ≤ 2 ^ tLX K₁)
    {T : Type*} (t₁ t₂ : T) :
    ∀ n, WImpl (encPool (tXE h) (TPoolX K₁ q Kh r β)) (trmOpsX K₁ q Kh r β d t₁ t₂ n)
      (termCX (d := d) (L := L) (K₁ := K₁) (IvB.famXW q Kh r β hKh) t₁ t₂ n)
      (tErrX (tUnErrX r d) n)
  | 0 => xtrm_un_wimpl h hKh hq hd8 t₁ t₂
  | n + 1 => by
    have hU := xtrm_un_wimpl h hKh hq hd8 t₁ t₂
    exact WImpl.seq (xtrm_wimpl hKh hq hd8 t₁ t₂ n)
      (WImpl.seq (WImpl.gate (xtrm_refl_impl h (tpPtX K₁ q Kh r β)))
        (WImpl.seq (hU.adj (isUnitary_unampTX _ t₁ t₂))
          (WImpl.seq (WImpl.gate (xtrm_nrefl_impl h (tpPtX K₁ q Kh r β))) hU)))

end Impl

/-! ### The index and the local fields -/

section Loc

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L)

/-- **The terminal's index on its first `K₁` wires.** -/
noncomputable def trmIdxX : ChildIdxE (tXE h) (Equiv.refl (TRX K₁ q Kh r β d L)) K₁ where
  ι := ⟨Sum.inl, Sum.inl_injective⟩
  idx _ _ := rfl
  rest c c' hc w hw := by
    rcases w with (i | w)
    · exact absurd rfl (hw i)
    · show (twXE h).enc c.2 w = (twXE h).enc c'.2 w
      rw [show c.2 = c'.2 from hc]

variable (K₁ q Kh r β) in
/-- The wires of the local field of a terminal lookup: the index number, no degree, no output
index, the offset and the label word of the scratch. -/
def trmLW (u : Fin (4 * K₁ + q)) : Option (TWrX K₁ q Kh r β) :=
  if h1 : (u : ℕ) < K₁ then some (.inl ⟨u, h1⟩)
  else if h3 : (u : ℕ) < 3 * K₁ then none
  else if h4 : (u : ℕ) < 3 * K₁ + q then some (.inr (.inr (.inr (.inl ⟨u - 3 * K₁, by omega⟩))))
  else some (.inr (.inr (.inl (.inl ⟨u - (3 * K₁ + q), by have := u.2; omega⟩))))

theorem nbit_zero (i : ℕ) : nbit 0 i = 0 := by simp [nbit]

/-- **The local field of a terminal lookup is on the local-field wires.** -/
theorem trmLW_spec (y : TRX K₁ q Kh r β d L) (u : Fin (4 * K₁ + q)) :
    locBit K₁ q ((Enum.equiv y.1 : ℕ), 0, 0, y.2.2.2.1, y.2.2.1.1) u =
      (trmLW K₁ q Kh r β u).elim 0 ((tXE h).enc y) := by
  have hx : (Enum.equiv y.1 : ℕ) < 2 ^ K₁ := (Enum.equiv y.1).2.trans_le h.hIdx
  unfold locBit trmLW
  by_cases h1 : (u : ℕ) < K₁
  · rw [ite_eq_left h1, dite_eq_left h1]
    show _ = natBits K₁ (Enum.equiv y.1) ⟨u, h1⟩
    rw [natBits_eq_nbit hx]
  by_cases h2 : (u : ℕ) < 2 * K₁
  · rw [ite_eq_right h1, ite_eq_left h2, dite_eq_right h1, dite_eq_left (by omega)]
    exact nbit_zero _
  by_cases h3 : (u : ℕ) < 3 * K₁
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, dite_eq_right h1, dite_eq_left h3]
    exact nbit_zero _
  by_cases h4 : (u : ℕ) < 3 * K₁ + q
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, dite_eq_left h4, dite_eq_right h1,
      dite_eq_right h3, dite_eq_left h4]
    show _ = natBits q (Enum.equiv y.2.2.2.1) ⟨u - 3 * K₁, by omega⟩
    rw [natBits_eq_nbit (by exact (Enum.equiv y.2.2.2.1).2)]
    rfl
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, dite_eq_right h4, dite_eq_right h1,
      dite_eq_right h3, dite_eq_right h4]
    show _ = (wordLeaf K₁).E.enc y.2.2.1.1 _
    rw [wordLeaf_enc]

end Loc


/-! ### The terminal level -/

section Zero

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **The terminal level in elementary gates**: `termCX` with `26` rounds and the words of the
terminal records, error `L_{26} (ν + ε_U + ε_Φ)` for records within `ν`, implemented within
`53 d₀·8·2^{-r}` by `trmOpsX`. -/
theorem levelSpecXE_zero (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (hcw : (IvB.famXW q Kh r β hKh).cw = F.cw) (hd1 : 1 ≤ d₀) (hd : d₀ < 256) {ν : ℝ}
    (hν : 0 ≤ ν) (hKT : 2 * d₀ ≤ 2 ^ K₁) (hdL : d₀ + L ≤ 2 ^ K₁) :
    LevelSpecXE J L nR K₁ q Kh r β F d₀ hd0 s RR 0 d₀
      (ampLip 26 * (ν + ((IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ)))
      (TermGood (L := L) (2 ^ q) (2 ^ β) ν d₀) (53 * (d₀ * (8 * (1 / 2 ^ r))))
      (Fintype.card (TWrX K₁ q Kh r β))
      (Fintype.card (TPoolX K₁ q Kh r β) + Fintype.card (StPoolX K₁ q Kh r β L nR K₁) +
        Fintype.card (QA r L))
      (53 * tUnGX K₁ q Kh r β d₀ + 26 * trPB K₁ q Kh r β)
      (53 * tUnGX K₁ q Kh r β d₀ + 26 * trPB K₁ q Kh r β) := by
  have : NeZero d₀ := ⟨by omega⟩
  have hT : TOK (ppW K₁ q Kh r β) d₀ L := ⟨hKT, hdL⟩
  set P := IvB.famXW q Kh r β hKh with hP
  have ht : ((0 : Fin (J + 1)), (0 : Fin 8)) ≠ ((0 : Fin (J + 1)), (1 : Fin 8)) := by
    simp [Prod.ext_iff]
  refine ⟨TRX K₁ q Kh r β d₀ L, TWX d₀ K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r),
    TWrX K₁ q Kh r β, TPoolX K₁ q Kh r β ⊕ StPoolX K₁ q Kh r β L nR K₁, inferInstance,
    inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Equiv.refl _, tw₀X (IvC.fw₀ r),
    termCX P ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)) 26,
    fun rt => termWordRX P rt ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8)),
    fun _ _ => 0, fun _ y => ((Enum.equiv y.1 : ℕ), 0, 0, y.2.2.2.1, y.2.2.1.1),
    tXE hT, trmIdxX hT, fun _ _ => .inr (.inl (.inr 0)), fun _ u => trmLW K₁ q Kh r β u,
    ((trmOpsX K₁ q Kh r β d₀ ((0 : Fin (J + 1)), (0 : Fin 8)) ((0 : Fin (J + 1)), (1 : Fin 8))
      26).map (EOp.map poolInl)).map (EOp.map poolInl), ⟨Sum.inr, Sum.inr_injective⟩,
    isUnitary_termCX P _ _ 26, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl,
    le_of_eq (by rw [Fintype.card_sum, Fintype.card_sum]), ?_,
    ⟨_, refRel_liftQ _ (fun w hw => wiresC_prefX hw) _, ?_⟩, ?_⟩
  · exact WCirc.tagsIn_mono (fun t ht => by rcases ht with rfl | rfl <;> simp)
      (termCX_tagsIn P _ _ 26)
  · rw [queries_termCX]
  · intro t y _
    beta_reduce
    have hx : (Enum.equiv y.1 : ℕ) < d₀ + L := (Enum.equiv y.1).2
    exact ⟨by omega, by positivity, by positivity⟩
  · intro rt t y ht0
    obtain ⟨j, k⟩ := t
    have hj : j = 0 := Fin.ext (by simpa using ht0)
    subst hj
    simp only [OW.wordW, Fin.val_zero, ite_true]
    exact termWordRX_site P F hcw hd0 rt k y
  · intro U hU rt hrt
    have h := termCX_boundR (L := L) P hd1 hd hU hKT (fun j => (hrt j).1) hν (fun j => (hrt j).2) ht
    rw [tPortMX, basisEmb_compress] at h
    exact h
  · intro y l g hl1 hl0
    omega
  · intro t y u _
    exact trmLW_spec hT y u
  · refine ⟨tErrX (tUnErrX r d₀) 26, le_of_eq ?_,
      WImpl.extPool ((Sum.inl 0, tw₀X (IvC.fw₀ r)) : TRX K₁ q Kh r β d₀ L)
        (WImpl.extPool ((Sum.inl 0, tw₀X (IvC.fw₀ r)) : TRX K₁ q Kh r β d₀ L)
          (xtrm_wimpl hT hKh hq (le_pow_tLX (by omega) (by omega)) _ _ 26))⟩
    rw [tErrX_eq, tUnErrX_eq r d₀ hd1]
    norm_num
  · rw [EOps.gates_map, EOps.gates_map]
    exact (gates_trmOpsX_le d₀ _ _ 26).trans (le_of_eq (by ring))
  · rw [EOps.gates_map, EOps.gates_map]
    exact (gates_trmOpsX_le d₀ _ _ 26).trans (le_of_eq (by ring))
  · -- the clean code of the data port `0` is zero
    intro a ha
    funext w
    rcases w with j | w
    · show natBits K₁ (Enum.equiv (Sum.inl a : Fin d₀ ⊕ Fin L)) j = 0
      rw [show (Enum.equiv (Sum.inl a : Fin d₀ ⊕ Fin L) : ℕ) = 0 from ha, natBits_zero_word]; rfl
    · show (twXE hT).enc (tw₀X (IvC.fw₀ r)) w = 0
      rw [twXE_zero]; rfl

end Zero

end RS

end Refined

end LinearQuerySynthesis
