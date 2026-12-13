/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.GatePrep

/-!
# The flagged interval preparation on complete records

The interval preparations of the stages and of the terminal (`stdPrep`, with the Householder
completions `uFam`) cannot be implemented gate by gate: only the first column of `uFam` is
determined. The gate-level interval unitaries of `GatePrep.lean` act on the offset and a flag,
read the gate fields of the complete record word, and have the exact first column `|u_d⟩|0⟩` at
the exact flag angle. This file gives the preparation that the elementary-gate version of
the equal-register construction uses in every stage and in the terminal.

* `PrepFam`: the record word `cw ρ` of a record and the fields decoded by the gates, a Hadamard-type
  gate `had` with `had|0, 0⟩` uniform on the offset (flag clean), and a
  family `fam w` of unitaries on the offset and the flag with **exact** first column `|u_d⟩|0⟩` at
  the complete word of every record with `1 ≤ d ≤ Q`.
* `stdPrepF`: Lemma D.1 with these gates (`prepCircG`), decoding `(l, d, k)` from the record part
  of the complete word; `stdPrepF_queries`, `stdPrepF_isUnitary`, `stdPrepF_tagsIn`, and
  **`stdPrepF_cleanR`**: with the complete words of valid records it maps the clean scratch to
  `∑_x recAmp x |lg x⟩` exactly, with every register clean, the gate fields and the flag included.
* `recUF`: the interval unitary with the stored width and flag residue (the gate that the
  elementary circuit implements); `famE`: the same unitary at the **exact** flag angle when the
  stored residue is within `(π + 1/8) 2^{-b}` of it, and `recUF` otherwise. **`famE_near`**:
  `‖famE w - recUF w‖ ≤ (3/2)(π + 1/8) 2^{-b}` for **every** word; `famE_col`: the exact first
  column at the complete words of records; `prepFamE`: the `PrepFam` of `famE` with the Hadamards
  on all offset bits (`hadF`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix

/-! ### The data of a flagged preparation -/

section Fam

variable (KW Q B : ℕ) [NeZero Q] [NeZero B]

/-- **The gates of a flagged interval preparation** on record words of `KW` bits: the record word
`cw ρ` of a record `ρ = (l, d, k)`, the fields `l` and `k` as decoded by the gates, the
uniform-offset gate and the interval unitaries read from the record word, with the exact first
column `|u_d⟩|0⟩` at the record word of every record with `1 ≤ d ≤ Q`. -/
structure PrepFam where
  /-- The record word of a record. -/
  cw : RecT Q B → Fin KW → ZMod 2
  /-- The left end, as decoded by the gates. -/
  lF : (Fin KW → ZMod 2) → ℕ
  /-- The phase residue, as decoded by the gates. -/
  kF : (Fin KW → ZMod 2) → ℤ
  lF_cw : ∀ ρ, lF (cw ρ) = (ρ.1 : ℕ)
  kF_cw : ∀ ρ, kF (cw ρ) = ((ρ.2.2 : ℕ) : ℤ)
  /-- The uniform-offset gate. -/
  had : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ
  /-- The interval unitaries, read from the record word. -/
  fam : (Fin KW → ZMod 2) → Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ
  had_mem : had ∈ unitaryGroup (Fin Q × Bool) ℂ
  had_ket : had * ket ((0 : Fin Q), false) =
    ((Real.sqrt Q : ℝ) : ℂ)⁻¹ • ∑ t : Fin Q, ket (t, false)
  fam_mem : ∀ w, fam w ∈ unitaryGroup (Fin Q × Bool) ℂ
  fam_col : ∀ ρ : RecT Q B, 0 < (ρ.2.1 : ℕ) → ∀ hdQ : (ρ.2.1 : ℕ) ≤ Q,
    fam (cw ρ) * ket ((0 : Fin Q), false) = uStateF Q ρ.2.1 hdQ

end Fam

/-! ### The words and the preparation -/

section Prep

variable {T : Type*} {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {K₁ KW Q B : ℕ} [NeZero Q]
  [NeZero B] {X : Type*} [Fintype X] [DecidableEq X]

/-- The first lookup's word at offset `t`: the label whose interval contains `t`, and its record
word. -/
def wordF₁ [Enum X] (F : PrepFam KW Q B) (code : Tg → Fin K₁ → ZMod 2) (r : Recs X)
    (lg : X → Tg) (t : Fin Q) : Fin (K₁ + KW) → ZMod 2 :=
  if h : ∑ x, r.len x = Q then
    Fin.append (code (lg (ivLabel Enum.equiv r.len h t)))
      (F.cw (recOfR Q B r (ivLabel Enum.equiv r.len h t)))
  else 0

/-- The second lookup's word at the label word `lb`: the record word of the label decoded from
`lb`. -/
def wordF₂ [Enum X] (F : PrepFam KW Q B) (dec : (Fin K₁ → ZMod 2) → X) (r : Recs X)
    (lb : Fin K₁ → ZMod 2) : Fin (K₁ + KW) → ZMod 2 :=
  Fin.append 0 (F.cw (recOfR Q B r (dec lb)))

/-- **Lemma D.1 with the flagged gates**: uniform offset, first lookup, subtraction of the left
end, `U†` read from the whole record word, phase, second lookup, exchange. -/
noncomputable def stdPrepF (F : PrepFam KW Q B) (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    WCirc T (K₁ + KW) (GReg Tg K₁ KW Q) :=
  prepCircG B F.had F.fam F.lF F.kF code t₁ t₂

omit [NeZero B] in
theorem stdPrepF_queries (F : PrepFam KW Q B) (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (stdPrepF F code t₁ t₂).queries = 2 :=
  prepCircG_queries _ _ _ _ _ _ _ _

omit [NeZero B] in
theorem stdPrepF_isUnitary (F : PrepFam KW Q B) (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (stdPrepF F code t₁ t₂).IsUnitary :=
  prepCircG_isUnitary B F.had_mem F.fam_mem _ _ _ _ _

omit [NeZero B] in
theorem stdPrepF_tagsIn (F : PrepFam KW Q B) (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (stdPrepF F code t₁ t₂).TagsIn fun t => t = t₁ ∨ t = t₂ :=
  ⟨trivial, Or.inl rfl, trivial, trivial, trivial, Or.inr rfl, trivial⟩

/-- **The flagged preparation from records**: with the words of valid records `r` at the two
lookups, the circuit maps the clean scratch to `∑_x e^{2πi k_x/B} √(d_x/Q) |lg x⟩` with every
register clean: the label, the padding, the record word, the offset and the flag. -/
theorem stdPrepF_cleanR [Enum X] (F : PrepFam KW Q B) (code : Tg → Fin K₁ → ZMod 2)
    (hinj : Function.Injective code) {tg₀ : Tg} (hc₀ : code tg₀ = 0) (t₁ t₂ : T) {r : Recs X}
    (hr : r.Valid Q B) {lg : X → Tg} (hlg : Function.Injective lg)
    {dec : (Fin K₁ → ZMod 2) → X} (hdec : ∀ x, dec (code (lg x)) = x)
    (G : T → GReg Tg K₁ KW Q → Fin (K₁ + KW) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((tg₀, (0, (0, 0))), (t, false)) = wordF₁ F code r lg t)
    (h₂ : ∀ x, G t₂ ((tg₀, (code (lg x), (0, 0))), (0, false)) = wordF₂ F dec r (code (lg x))) :
    (stdPrepF F code t₁ t₂).evalW G * ket (gClean tg₀) =
      ∑ x, recAmp Q B r x • ket (gClean (lg x)) := by
  have hd := hr.1
  have h := prepCircG_approx (T := T) (lF := F.lF) (kF := F.kF) Enum.equiv B F.had_ket
    F.fam_mem code hinj hc₀ t₁ t₂ hlg r.len hd (fun x => (r.ph x : ℤ))
    (fun x => F.cw (recOfR Q B r x)) ?_ ?_ le_rfl ?_ G ?_ ?_
  · have h0 := norm_le_zero_iff.1 h
    rw [sub_eq_zero] at h0
    rw [stdPrepF, h0]
    rfl
  · intro x
    rw [F.lF_cw]
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ivLeft_le _ _ hd _))
  · intro x
    rw [F.kF_cw]
    simp only [recOfR, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (hr.2 x)]
  · intro x hx
    have hlen : ((recOfR Q B r x).2.1 : ℕ) = r.len x := by
      simp only [recOfR, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (d_le_sum' _ hd x))
    have hc := F.fam_col (recOfR Q B r x) (by rw [hlen]; exact hx)
      (by rw [hlen]; exact d_le_sum' _ hd x)
    have hcongr : ∀ (d d' : ℕ), d = d' → ∀ (h1 : d ≤ Q) (h2 : d' ≤ Q),
        uStateF Q d h1 = uStateF Q d' h2 := by
      intro d d' h; subst h; intros; rfl
    rw [hc, hcongr _ _ hlen _ (d_le_sum' _ hd x), sub_self, norm_zero]
  · intro t
    rw [h₁, wordF₁, dite_eq_left hd]
  · intro x
    rw [h₂, wordF₂, hdec]

end Prep

/-! ### The exact-angle family -/

section FamE

variable (q K₂ Kh b B : ℕ) [NeZero B]

/-- **The uniform-offset gate**: Hadamards on all `q` offset bits, the flag untouched. -/
noncomputable def hadF : Matrix (Fin (2 ^ q) × Bool) (Fin (2 ^ q) × Bool) ℂ :=
  hadAt q q ⊗ₖ (1 : Matrix Bool Bool ℂ)

theorem hadF_mem : hadF q ∈ unitaryGroup (Fin (2 ^ q) × Bool) ℂ :=
  kronecker_mem_unitary (hadAt_mem q q) (Submonoid.one_mem _)

theorem hadF_ket :
    hadF q * ket ((0 : Fin (2 ^ q)), false) =
      ((Real.sqrt (2 ^ q : ℕ) : ℝ) : ℂ)⁻¹ • ∑ t : Fin (2 ^ q), ket (t, false) := by
  rw [hadF, kron_one_mul_ket, hadAt_ket_zero, min_self]
  ext ⟨t, f⟩ u
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, ket, Prod.mk.injEq,
    smul_eq_mul]
  rw [ite_eq_left t.2]
  have hQ : ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ q := by push_cast; rfl
  rw [hQ]
  cases f
  · simp
  · simp

/-- **The interval unitary with the stored gate fields**: width `h` and flag residue `m` from the
gate fields, length `d` from the record part; the angle is `2π m/2^b`. This is the gate that the
elementary circuit implements. -/
noncomputable def recUF (w : Fin (K₂ + (Kh + b)) → ZMod 2) :
    Matrix (Fin (2 ^ q) × Bool) (Fin (2 ^ q) × Bool) ℂ :=
  gateU q (hFldG (splitR w)) (dFld K₂ (2 ^ q) B (splitL w))
    (2 * Real.pi * (mFldG (splitR w) : ℝ) / 2 ^ b)

open Classical in
/-- **The exact-angle interval unitary**: the angle `θ_d` itself when the stored residue is within
`(π + 1/8) 2^{-b}` of it, the stored angle otherwise. -/
noncomputable def famE (w : Fin (K₂ + (Kh + b)) → ZMod 2) :
    Matrix (Fin (2 ^ q) × Bool) (Fin (2 ^ q) × Bool) ℂ :=
  if |2 * Real.pi * (mFldG (splitR w) : ℝ) / 2 ^ b - flagAngle (dFld K₂ (2 ^ q) B (splitL w))| ≤
      (Real.pi + 1 / 8) / 2 ^ b then
    gateU q (hFldG (splitR w)) (dFld K₂ (2 ^ q) B (splitL w)) (flagAngle (dFld K₂ (2 ^ q) B (splitL w)))
  else recUF q K₂ Kh b B w

theorem recUF_mem (w : Fin (K₂ + (Kh + b)) → ZMod 2) :
    recUF q K₂ Kh b B w ∈ unitaryGroup (Fin (2 ^ q) × Bool) ℂ :=
  gateU_mem _ _ _ _

theorem famE_mem (w : Fin (K₂ + (Kh + b)) → ZMod 2) :
    famE q K₂ Kh b B w ∈ unitaryGroup (Fin (2 ^ q) × Bool) ℂ := by
  classical
  unfold famE
  split_ifs
  · exact gateU_mem _ _ _ _
  · exact recUF_mem q K₂ Kh b B w

/-- **The exact-angle family is near the gate-level one for every word**. -/
theorem famE_near (w : Fin (K₂ + (Kh + b)) → ZMod 2) :
    ‖famE q K₂ Kh b B w - recUF q K₂ Kh b B w‖ ≤ 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ b) := by
  classical
  have hp : 0 ≤ 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ b) := by positivity
  unfold famE
  split_ifs with h
  · refine (norm_gateU_sub _ _ _ _ _).trans ?_
    rw [abs_sub_comm]
    gcongr
  · rw [sub_self, norm_zero]; exact hp

/-- **The exact first column at the complete word of a record** with `1 ≤ d ≤ 2^q`, when the gate
fields hold `h_d` (`flagH (2^q) < 2^{Kh}`) and `b ≥ 2`. -/
theorem famE_col (hrec : (2 ^ q + 1) * (2 ^ q + 1) * B ≤ 2 ^ K₂) (hKh : flagH (2 ^ q) < 2 ^ Kh)
    (hb : 2 ≤ b) (ρ : RecT (2 ^ q) B) (hd : 0 < (ρ.2.1 : ℕ)) (hdQ : (ρ.2.1 : ℕ) ≤ 2 ^ q) :
    famE q K₂ Kh b B (gRec K₂ (2 ^ q) B Kh b (recCode K₂ (2 ^ q) B ρ)) *
        ket ((0 : Fin (2 ^ q)), false) = uStateF (2 ^ q) ρ.2.1 hdQ := by
  classical
  have hdF : dFld K₂ (2 ^ q) B (splitL (gRec K₂ (2 ^ q) B Kh b (recCode K₂ (2 ^ q) B ρ))) =
      (ρ.2.1 : ℕ) := by
    rw [splitL_gRec, dFld, recDec_recCode hrec]
  have hR : splitR (gRec K₂ (2 ^ q) B Kh b (recCode K₂ (2 ^ q) B ρ)) =
      gateFields Kh b (ρ.2.1 : ℕ) := by
    rw [gRec_recCode hrec, splitR_append]
  have hh : hFldG (splitR (gRec K₂ (2 ^ q) B Kh b (recCode K₂ (2 ^ q) B ρ))) = flagH ρ.2.1 := by
    rw [hR]
    refine hFldG_gateFields (lt_of_le_of_lt ?_ hKh)
    rw [flagH_eq_clog, flagH_eq_clog]
    exact Nat.clog_mono_right 2 hdQ
  have hm : mFldG (splitR (gRec K₂ (2 ^ q) B Kh b (recCode K₂ (2 ^ q) B ρ))) =
      flagRes b ρ.2.1 := by
    rw [hR, mFldG_gateFields]
  have hc : |2 * Real.pi * (mFldG (splitR (gRec K₂ (2 ^ q) B Kh b (recCode K₂ (2 ^ q) B ρ))) : ℝ) /
      2 ^ b - flagAngle (dFld K₂ (2 ^ q) B (splitL (gRec K₂ (2 ^ q) B Kh b
        (recCode K₂ (2 ^ q) B ρ))))| ≤ (Real.pi + 1 / 8) / 2 ^ b := by
    rw [hm, hdF]; exact flagRes_err hb hd
  rw [famE, ite_eq_left hc, hh, hdF, gateU_clean hd hdQ, uStateF]

/-- **The `PrepFam` of the exact-angle family on complete record words**: the record word is the
complete record `gRec` (record code and gate fields), the fields are decoded from the record part,
and the uniform-offset gate is the Hadamards on all offset bits. -/
noncomputable def prepFamE (hrec : (2 ^ q + 1) * (2 ^ q + 1) * B ≤ 2 ^ K₂)
    (hKh : flagH (2 ^ q) < 2 ^ Kh) (hb : 2 ≤ b) : PrepFam (K₂ + (Kh + b)) (2 ^ q) B where
  cw ρ := gRec K₂ (2 ^ q) B Kh b (recCode K₂ (2 ^ q) B ρ)
  lF w := lFld K₂ (2 ^ q) B (splitL w)
  kF w := kFld K₂ (2 ^ q) B (splitL w)
  lF_cw ρ := by simp only [splitL_gRec]; rw [lFld, recDec_recCode hrec]
  kF_cw ρ := by simp only [splitL_gRec]; rw [kFld, recDec_recCode hrec]
  had := hadF q
  fam := famE q K₂ Kh b B
  had_mem := hadF_mem q
  had_ket := hadF_ket q
  fam_mem := famE_mem q K₂ Kh b B
  fam_col := famE_col q K₂ Kh b B hrec hKh hb

/-- The words of the exact-angle family are the complete words of the record words. -/
theorem wordF₁_prepFamE {Tg X : Type*} [Fintype X] [DecidableEq X] [Enum X] {K₁ : ℕ}
    (hrec : (2 ^ q + 1) * (2 ^ q + 1) * B ≤ 2 ^ K₂) (hKh : flagH (2 ^ q) < 2 ^ Kh) (hb : 2 ≤ b)
    (code : Tg → Fin K₁ → ZMod 2) (r : Recs X) (lg : X → Tg) (t : Fin (2 ^ q)) :
    wordF₁ (prepFamE q K₂ Kh b B hrec hKh hb) code r lg t =
      gWord K₁ K₂ (2 ^ q) B Kh b (wordR₁ K₁ K₂ (2 ^ q) B code r lg t) := by
  unfold wordF₁ wordR₁
  split_ifs
  · rw [gWord_append]; rfl
  · exact gWord_zero.symm

theorem wordF₂_prepFamE {X : Type*} [Fintype X] [DecidableEq X] [Enum X] {K₁ : ℕ}
    (hrec : (2 ^ q + 1) * (2 ^ q + 1) * B ≤ 2 ^ K₂) (hKh : flagH (2 ^ q) < 2 ^ Kh) (hb : 2 ≤ b)
    (dec : (Fin K₁ → ZMod 2) → X) (r : Recs X) (lb : Fin K₁ → ZMod 2) :
    wordF₂ (prepFamE q K₂ Kh b B hrec hKh hb) dec r lb =
      gWord K₁ K₂ (2 ^ q) B Kh b (wordR₂ K₁ K₂ (2 ^ q) B dec r lb) := by
  unfold wordF₂ wordR₂
  rw [gWord_append]; rfl

end FamE

end LinearQuerySynthesis
