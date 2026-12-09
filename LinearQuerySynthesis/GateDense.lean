/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.GateRecord
import LinearQuerySynthesis.DenseState

/-!
# Corollary D.2 with the complete gate-level record

The dense-state oracle of `DenseState.lean` with the **complete** records of the gate-level
Lemma D.1 (`GateRecord.lean`): every record word is followed by the gate fields of its length, the
interval width `h_d` in `⌈log₂(q+1)⌉` bits (`Q = 2^q`) and the flag residue in `b = e + 6` bits
(the manuscript's choice for `B = 2^{e+4}`).

* `Dense.wordsX`, `Dense.oracleX`: the complete words `gWord` of the words of `Dense.words` and
  their tagged Boolean oracle; `Dense.oracle_eq_oracleX`: the oracle of `DenseState.lean` is the
  complete oracle with the mask bits of the gate fields set to zero ("ignoring the extra fields
  recovers the original record"), at every address.
* `Dense.circX`: the two-query circuit with the complete record register (`stdPrepX`), whose lookups
  load and erase the gate fields as well; `Dense.prepX_exact`: it prepares the records with **every**
  register clean, the gate fields included; `Dense.prepX`: within `2^{-e}` of the target vector.
* `Dense.gate_fields`: between the two lookups, the record register of the branch `x` holds the
  gate fields of `d_x` (the interval width and the flag residue that the elementary circuit reads),
  with `flagRes_err` for their accuracy.
* `Dense.card_regX`: the register has at most `2^{9⌈log₂ D⌉ + 12e + 55 + 2(⌈log₂(q+1)⌉ + e + 6)}`
  states.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix Exec

/-! ### The dot product of concatenated words -/

theorem dot_zero_right' {k : ℕ} (y : Fin k → ZMod 2) : dot y 0 = 0 := by
  simp [dot]

theorem dot_append {k₁ k₂ : ℕ} (a c : Fin k₁ → ZMod 2) (b d : Fin k₂ → ZMod 2) :
    dot (Fin.append a b) (Fin.append c d) = dot a c + dot b d := by
  simp only [dot, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The mask that reads the record word and none of the gate fields. -/
def maskX {K₁ K₂ Kx : ℕ} (m : Fin (K₁ + K₂) → ZMod 2) : Fin (K₁ + (K₂ + Kx)) → ZMod 2 :=
  Fin.append (splitL m) (Fin.append (splitR m) 0)

theorem maskX_injective {K₁ K₂ Kx : ℕ} :
    Function.Injective (maskX (K₁ := K₁) (K₂ := K₂) (Kx := Kx)) := by
  intro m m' h
  have h1 := congrArg splitL h
  have h2 := congrArg (fun v => splitL (splitR v)) h
  simp only [maskX, splitL_append, splitR_append] at h1 h2
  rw [← append_split m, ← append_split m', h1, h2]

/-- **Ignoring the gate fields**: the parity of a complete word with a mask that does not read the
gate fields is the parity of the record word. -/
theorem dot_gWord_maskX {K₁ K₂ Q B Kh b : ℕ} [NeZero B] (w m : Fin (K₁ + K₂) → ZMod 2) :
    dot (gWord K₁ K₂ Q B Kh b w) (maskX m) = dot w m := by
  rw [gWord, maskX, dot_append, gRec, dot_append, dot_zero_right', add_zero, ← dot_append,
    append_split, append_split]

namespace Dense

variable (D e : ℕ) [NeZero D]

/-- The width `⌈log₂(q + 1)⌉` of the interval-width field (`h_d ≤ q` for `d ≤ Q = 2^q`). -/
def Kh : ℕ := Nat.clog 2 (q D e + 1)

/-- The flag precision `b = e + 6`. -/
def bF : ℕ := e + 6

/-- The width of the gate fields. -/
abbrev Kx : ℕ := Kh D e + bF e

/-- The registers of the preparation with the complete record register. -/
abbrev RegX : Type := PReg (Fin D) (K₁ D) (K₂ D e + Kx D e) (Qn D e)

omit [NeZero D] in
theorem flagH_lt_Kh {d : ℕ} (hd : d ≤ Qn D e) : flagH d < 2 ^ Kh D e := by
  have h1 : flagH d ≤ q D e := flagH_le hd
  have h2 := Nat.le_pow_clog (by norm_num : 1 < 2) (q D e + 1)
  unfold Kh; omega

/-- The register of the preparation without the gate fields (the words of the lookups read only
the label word and the offset). -/
def projReg (r : RegX D e) : Reg D e := ((r.1.1, (r.1.2.1, (splitL r.1.2.2.1, r.1.2.2.2))), r.2)

/-- **The complete words of the two lookups**. -/
noncomputable def wordsX (y : Fin D → QC) (t : Bool) (r : RegX D e) :
    Fin (K₁ D + (K₂ D e + Kx D e)) → ZMod 2 :=
  gWord (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e) (words D e y t (projReg D e r))

/-- **The oracle with the complete records**: `f(w, (t, r)) = G_t(r) · w` for the complete words. -/
noncomputable def oracleX (y : Fin D → QC) :
    CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e) → ZMod 2 :=
  tagOracle (wordsX D e y)

/-- The address embedding that sets the mask bits of the gate fields to zero. -/
def addrX (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e) :=
  (maskX a.1, (a.2.1, ((a.2.2.1.1, (a.2.2.1.2.1, (Fin.append a.2.2.1.2.2.1 0, a.2.2.1.2.2.2))),
    a.2.2.2)))

omit [NeZero D] in
theorem projReg_addrX (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    projReg D e (addrX D e a).2.2 = a.2.2 := by
  simp [projReg, addrX]

/-- **Ignoring the gate fields recovers the original oracle**: the oracle of `DenseState.lean` is
the complete oracle at the addresses whose mask does not read the gate fields. -/
theorem oracle_eq_oracleX (y : Fin D → QC) (a : CAddr Bool (K₁ D + K₂ D e) (Reg D e)) :
    oracle D e y a = oracleX D e y (addrX D e a) := by
  obtain ⟨m, ot, r⟩ := a
  cases ot with
  | none => simp [oracle, oracleX, tagOracle, wordFn, tagWord, addrX, dot_zero_left]
  | some t =>
    show dot (words D e y t r) m = dot (wordsX D e y t (addrX D e (m, (some t, r))).2.2) (maskX m)
    rw [wordsX, projReg_addrX D e (m, (some t, r)), dot_gWord_maskX]

/-- **The circuit with the complete record register**: the gates of Lemma D.1 and its two lookups,
which now load and erase the gate fields too. It does not depend on the vector. -/
noncomputable def circX : OCirc (CAddr Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) Unit :=
  compile (stdPrepX (K₁ D) (K₂ D e) (Kx D e) (Qn D e) (Bn e) (code D) false true)

theorem circX_queries : (circX D e).queries = 2 := by
  rw [circX, queries_compile, stdPrepX_queries]

theorem circX_isUnitary : (circX D e).IsUnitary := isUnitary_compile (stdPrepX_isUnitary _ _ _)

/-- The register with clean workspace (record register and gate fields included) and logical
target `x`. -/
abbrev clX (x : Fin D) : CReg Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e) := cleanPt (pClean x)

omit [NeZero D] in
theorem clX_injective : Function.Injective (clX D e) := fun x x' h => by
  have := cleanPt_injective h
  simpa [pClean] using this

omit [NeZero D] in
theorem cleanEmb_ketX (r : RegX D e) :
    cleanEmb (T := Bool) (K := K₁ D + (K₂ D e + Kx D e)) * ket r = ket (cleanPt r) := by
  ext p u
  simp only [cleanEmb, basisEmb, ket, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The complete records are prepared exactly and erased completely**: on the clean register
with label `0` the circuit gives `∑_x e^{2πi k_x/B} √(d_x/Q) |x⟩` with every register clean, the
record register with its gate fields included, for valid records. -/
theorem prepX_exact (y : Fin D → QC) (hr : (recs D e y).Valid (Qn D e) (Bn e)) :
    (circX D e).eval (oracleX D e y) * ket (clX D e 0) =
      ∑ x, recAmp (Qn D e) (Bn e) (recs D e y) x • ket (clX D e x) := by
  have h1 := compile_correct (wordsX D e y)
    (stdPrepX (K₁ D) (K₂ D e) (Kx D e) (Qn D e) (Bn e) (code D) false true)
  have h2 := stdPrepX_cleanR (Kh := Kh D e) (b := bF e) (code D) (code_injective D) (code_zero D)
    false true hr (lg := id) (rec_fits D e) (dec := dec D) (fun x => dec_code D x)
    (wordsX D e y) (fun _ => rfl) (fun _ => rfl)
  rw [clX, ← cleanEmb_ketX, ← Matrix.mul_assoc]
  rw [circX, oracleX, h1, Matrix.mul_assoc, h2, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, cleanEmb_ketX]
  rfl

/-- **Corollary D.2 with the complete records**: for every unit vector `v` and every
Gaussian-rational `y` within `2^{-e}/10` of it, the two-query circuit with the complete oracle of
`y` maps the clean register with label `0` to within `2^{-e}` of `∑_x v_x |x⟩` with clean
workspace, the gate fields of the record register included. -/
theorem prepX (v : Fin D → ℂ) (hv : ∑ x, ‖v x‖ ^ 2 = 1) (y : Fin D → QC)
    (hy : ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2) :
    ‖(circX D e).eval (oracleX D e y) * ket (clX D e 0) - ∑ x, v x • ket (clX D e x)‖ ≤
      (1 / 2 : ℝ) ^ e := by
  obtain ⟨hS, herr⟩ := prep_err D e v hv y hy
  rw [prepX_exact D e y (recs_valid D e y hS), ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  exact norm_sum_smul_ket (clX D e) (clX_injective D e) _ (by positivity) herr

/-- **The gate fields read between the lookups**: after the first lookup on the branch of the
offset `t`, the record register holds the complete record of the label `x` whose interval contains
`t`; its gate fields are the interval width `h_{d_x}` and the flag residue of `d_x`, which is within
`(π + 1/8) 2^{-b}` of the flag angle for a nonempty interval (`flagRes_err`). -/
theorem gate_fields (y : Fin D → QC) (hr : (recs D e y).Valid (Qn D e) (Bn e)) (t : Fin (Qn D e)) :
    hFldG (splitR (splitR (gWord (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
        (wordR₁ (K₁ D) (K₂ D e) (Qn D e) (Bn e) (code D) (recs D e y) id t)))) =
        flagH ((recs D e y).len (ivLabel Enum.equiv (recs D e y).len hr.1 t)) ∧
      mFldG (splitR (splitR (gWord (K₁ D) (K₂ D e) (Qn D e) (Bn e) (Kh D e) (bF e)
        (wordR₁ (K₁ D) (K₂ D e) (Qn D e) (Bn e) (code D) (recs D e y) id t)))) =
        flagRes (bF e) ((recs D e y).len (ivLabel Enum.equiv (recs D e y).len hr.1 t)) := by
  rw [wordR₁, dite_eq_left hr.1, gWord_append, splitR_append]
  exact gRec_fields (rec_fits D e) _ _ (d_le_sum' _ hr.1 _)
    (flagH_lt_Kh D e le_rfl)

omit [NeZero D] in
/-- **The width with the complete records**: the register has at most
`2^{9⌈log₂ D⌉ + 12e + 55 + 2(⌈log₂(q+1)⌉ + e + 6)}` states. -/
theorem card_regX :
    Fintype.card (CReg Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) ≤
      2 ^ (9 * Nat.clog 2 D + 12 * e + 55 + 2 * Kx D e) := by
  rw [show Fintype.card (CReg Bool (K₁ D + (K₂ D e + Kx D e)) (RegX D e)) =
      Fintype.card ((((Fin (K₁ D + (K₂ D e + Kx D e)) → ZMod 2) × (Option Bool × RegX D e)) ×
        ZMod 2) × Unit)
    from Fintype.card_congr (Equiv.refl _)]
  simp only [Fintype.card_prod, card_word, Fintype.card_option, Fintype.card_bool, ZMod.card,
    Fintype.card_fin, Fintype.card_unit, mul_one]
  have hD := card_le D
  calc 2 ^ (K₁ D + (K₂ D e + Kx D e)) * ((2 + 1) * (D * (2 ^ K₁ D *
        (2 ^ (K₂ D e + Kx D e) * 2 ^ K₁ D)) * Qn D e)) * 2 ≤
      2 ^ (K₁ D + (K₂ D e + Kx D e)) * (2 ^ 2 * (2 ^ K₁ D * (2 ^ K₁ D *
        (2 ^ (K₂ D e + Kx D e) * 2 ^ K₁ D)) * Qn D e)) * 2 := by gcongr; norm_num
    _ = 2 ^ (9 * Nat.clog 2 D + 12 * e + 55 + 2 * Kx D e) := by
      unfold Qn K₁ K₂ q bP; ring

end Dense

end LinearQuerySynthesis
