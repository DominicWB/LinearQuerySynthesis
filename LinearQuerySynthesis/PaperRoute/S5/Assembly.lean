/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_G_regime

/-!
# Appendix F, Theorem F.1: the assembly

`labelled_columns_of_specs` proves the exact statement of `labelled_columns` from the block interfaces `Spec_*` of `S5/Build.lean`. The template is
`colTmpl` with the kit chosen from the hypotheses: the multiply–accumulate circuit of
`MulAddCircuits` at word length `wl P`, the rotation circuit of `FlagRotCircuits` at tolerance
`ξ = ε/(2(2q+1))`, the compacted phase circuits, and the word of `γ√k'`; the precision is
`P = c₀(⌈L⌉ + 1)` with `c₀` from the error analysis (block C, depending on `r` only).

The error is telescoped on the small space ("An operator error `O(ε/(q+1))` per
preparation or reflection gives `O(ε)` total by telescoping"): the classical stage is exact
(block B), each preparation is within `ξ` of the block rotation of the computed amplitudes
(block E), so the `2q + 1` preparations cost `(2q + 1)ξ = ε/2`; the computed amplitudes are
within `η` of the ideal ones (block C), which moves the ideal rounds by at most
`(4q + 1) · 3η ≤ ε/2`; the ideal rounds prepare the target exactly (block E). This file does not
import the probability or Walsh files: their results enter as `Spec_D_spread` and `Spec_F_walsh`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Machine (LinProg LinOp)

/-- **The spreading event** of the proof of Theorem F.1: for every label `l`,
column `j` and padded row `a`, `√k' · |(H_{k'} S_σ F(Z_l))_{a j}| ≤ 4 √B_λ`, where
`F(Z_l) = feedback V (Matrix.diagonal (z l))`. It is the event of `Col.Spec_D_spread` for this family. -/
def spreadEvent (b : ℕ) {k s : ℕ} (δ : ℝ) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) (σ : (Fin (Nat.clog 2 k) → Bool) → Bool) : Prop :=
  ∀ (l : Fin b → Bool) (j : Fin k) (a : Fin (Nat.clog 2 k) → Bool),
    Real.sqrt (2 ^ Nat.clog 2 k) *
        ‖(walshSigned σ * padRows (Nat.clog 2 k) k * feedback V (Matrix.diagonal (z l))) a j‖ ≤
      4 * Real.sqrt (Blam b k δ)

namespace Col

open Matrix Gates

/-! ### Telescoping on a small space -/

section Telescoping

variable {X Y A B : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem unitary_conjTranspose_mem {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) :
    Uᴴ ∈ unitaryGroup X ℂ := by
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU

theorem unitary_neg_mem {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) :
    -U ∈ unitaryGroup X ℂ := by
  rw [mem_unitaryGroup_iff] at hU ⊢
  simpa [star_neg] using hU

theorem unitary_conjTranspose_mul_self {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) :
    Uᴴ * U = 1 := by
  simpa [star_eq_conjTranspose] using hU.1

/-- One step of the telescope: `AB J - J ab = A(BJ - Jb) + (AJ - Ja)b`. -/
theorem intw_mul {A₁ B₁ : Matrix X X ℂ} {J : Matrix X Y ℂ} {a b : Matrix Y Y ℂ} {α β : ℝ}
    (hA : ‖A₁ * J - J * a‖ ≤ α) (hB : ‖B₁ * J - J * b‖ ≤ β) (hAu : A₁ ∈ unitaryGroup X ℂ)
    (hbu : b ∈ unitaryGroup Y ℂ) : ‖A₁ * B₁ * J - J * (a * b)‖ ≤ α + β := by
  have e : A₁ * B₁ * J - J * (a * b) = A₁ * (B₁ * J - J * b) + (A₁ * J - J * a) * b := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [e]
  calc _ ≤ ‖A₁ * (B₁ * J - J * b)‖ + ‖(A₁ * J - J * a) * b‖ := norm_add_le _ _
    _ = ‖B₁ * J - J * b‖ + ‖A₁ * J - J * a‖ := by
        rw [norm_unitary_mul hAu, norm_mul_unitary hbu]
    _ ≤ β + α := add_le_add hB hA
    _ = α + β := add_comm _ _

omit [DecidableEq X] in
theorem intw_exact {A₁ : Matrix X X ℂ} {J : Matrix X Y ℂ} {a : Matrix Y Y ℂ}
    (h : A₁ * J = J * a) : ‖A₁ * J - J * a‖ ≤ 0 := by
  rw [h, sub_self, norm_zero]

theorem intw_pow {R : Matrix X X ℂ} {J : Matrix X Y ℂ} {G : Matrix Y Y ℂ} {ρ : ℝ}
    (hR : ‖R * J - J * G‖ ≤ ρ) (hRu : R ∈ unitaryGroup X ℂ) (hGu : G ∈ unitaryGroup Y ℂ) :
    ∀ q : ℕ, ‖R ^ q * J - J * G ^ q‖ ≤ q * ρ
  | 0 => by simp
  | q + 1 => by
    rw [pow_succ, pow_succ]
    calc _ ≤ q * ρ + ρ := intw_mul (intw_pow hR hRu hGu q) hR (pow_mem hRu q) hGu
      _ = ((q + 1 : ℕ) : ℝ) * ρ := by push_cast; ring

theorem intw_adj {A₁ : Matrix X X ℂ} {J : Matrix X Y ℂ} {a : Matrix Y Y ℂ} {α : ℝ}
    (h : ‖A₁ * J - J * a‖ ≤ α) (hA : A₁ ∈ unitaryGroup X ℂ) (ha : a ∈ unitaryGroup Y ℂ) :
    ‖A₁ᴴ * J - J * aᴴ‖ ≤ α := by
  have hAA : A₁ᴴ * A₁ = 1 := unitary_conjTranspose_mul_self hA
  have haa : a * aᴴ = 1 := by simpa [star_eq_conjTranspose] using ha.2
  have e : A₁ᴴ * J - J * aᴴ = A₁ᴴ * (J * a - A₁ * J) * aᴴ := by
    have h1 : A₁ᴴ * (J * a) * aᴴ = A₁ᴴ * J := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, haa, Matrix.mul_one]
    have h2 : A₁ᴴ * (A₁ * J) * aᴴ = J * aᴴ := by
      rw [← Matrix.mul_assoc A₁ᴴ, hAA, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  rw [e, norm_mul_unitary (unitary_conjTranspose_mem ha),
    norm_unitary_mul (unitary_conjTranspose_mem hA), norm_sub_rev]
  exact h

theorem norm_pow_sub_pow_le {G G' : Matrix Y Y ℂ} (hG : G ∈ unitaryGroup Y ℂ)
    (hG' : G' ∈ unitaryGroup Y ℂ) : ∀ q : ℕ, ‖G ^ q - G' ^ q‖ ≤ q * ‖G - G'‖
  | 0 => by simp
  | q + 1 => by
    have e : G ^ (q + 1) - G' ^ (q + 1) = G ^ q * (G - G') + (G ^ q - G' ^ q) * G' := by
      rw [pow_succ, pow_succ, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]
    calc _ ≤ ‖G ^ q * (G - G')‖ + ‖(G ^ q - G' ^ q) * G'‖ := norm_add_le _ _
      _ = ‖G - G'‖ + ‖G ^ q - G' ^ q‖ := by
          rw [norm_unitary_mul (pow_mem hG q), norm_mul_unitary hG']
      _ ≤ ‖G - G'‖ + q * ‖G - G'‖ := by gcongr; exact norm_pow_sub_pow_le hG hG' q
      _ = ((q + 1 : ℕ) : ℝ) * ‖G - G'‖ := by push_cast; ring

theorem groverIterate_mem {U : Matrix Y Y ℂ} (hU : U ∈ unitaryGroup Y ℂ) {ι : Matrix Y A ℂ}
    {υ : Matrix Y B ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) :
    groverIterate U ι υ ∈ unitaryGroup Y ℂ := by
  rw [groverIterate_eq hU]
  exact mul_mem (mul_mem (mul_mem hU (reflection_mem_unitaryGroup hι))
    (unitary_conjTranspose_mem hU)) (reflection_mem_unitaryGroup hυ)

/-- The Grover iterate is `4`-Lipschitz in the preparation. -/
theorem norm_groverIterate_sub_le {U U' : Matrix Y Y ℂ} (hU : U ∈ unitaryGroup Y ℂ)
    (hU' : U' ∈ unitaryGroup Y ℂ) {ι : Matrix Y A ℂ} {υ : Matrix Y B ℂ} (hι : ιᴴ * ι = 1)
    (hυ : υᴴ * υ = 1) : ‖groverIterate U ι υ - groverIterate U' ι υ‖ ≤ 4 * ‖U - U'‖ := by
  have hι1 : ‖ι‖ ≤ 1 := norm_le_one_of_isometry hι
  have hx : ‖U * ι‖ ≤ 1 := by rw [norm_unitary_mul hU]; exact hι1
  have hy : ‖U' * ι‖ ≤ 1 := by rw [norm_unitary_mul hU']; exact hι1
  have hd : ‖U' * ι - U * ι‖ ≤ ‖U - U'‖ := by
    rw [← Matrix.sub_mul]
    calc _ ≤ ‖U' - U‖ * ‖ι‖ := norm_mul_le' _ _
      _ ≤ ‖U' - U‖ * 1 := by gcongr
      _ = _ := by rw [mul_one, norm_sub_rev]
  have e : groverIterate U ι υ - groverIterate U' ι υ =
      (2 : ℂ) • ((U' * ι - U * ι) * (U' * ι)ᴴ + (U * ι) * (U' * ι - U * ι)ᴴ) *
        (1 - (2 : ℂ) • (υ * υᴴ)) := by
    unfold groverIterate
    rw [← Matrix.sub_mul]
    congr 1
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    module
  rw [e, norm_mul_unitary (reflection_mem_unitaryGroup hυ), norm_smul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have hn : ‖(U' * ι - U * ι) * (U' * ι)ᴴ + (U * ι) * (U' * ι - U * ι)ᴴ‖ ≤ 2 * ‖U - U'‖ := by
    calc _ ≤ ‖(U' * ι - U * ι) * (U' * ι)ᴴ‖ + ‖(U * ι) * (U' * ι - U * ι)ᴴ‖ := norm_add_le _ _
      _ ≤ ‖U' * ι - U * ι‖ * ‖(U' * ι)ᴴ‖ + ‖U * ι‖ * ‖(U' * ι - U * ι)ᴴ‖ :=
          add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _)
      _ = ‖U' * ι - U * ι‖ * ‖U' * ι‖ + ‖U * ι‖ * ‖U' * ι - U * ι‖ := by
          rw [norm_conjTranspose', norm_conjTranspose']
      _ ≤ ‖U - U'‖ * 1 + 1 * ‖U - U'‖ := by
          gcongr
      _ = 2 * ‖U - U'‖ := by ring
  linarith

/-- **The preparation**: `𝒫 = E† R E H`; with `H J = J hadS` and `E J = J'`
exactly, the rotation error on `J'` is the preparation error on `J`. -/
theorem prep_intw {Em Rt Hd : Matrix X X ℂ} {Jd Je : Matrix X Y ℂ} {hS Rb : Matrix Y Y ℂ} {ξ : ℝ}
    (hEm : Em ∈ unitaryGroup X ℂ) (hhS : hS ∈ unitaryGroup Y ℂ) (h1 : Hd * Jd = Jd * hS)
    (h2 : Em * Jd = Je) (h3 : ‖Rt * Je - Je * Rb‖ ≤ ξ) :
    ‖Emᴴ * (Rt * (Em * Hd)) * Jd - Jd * (Rb * hS)‖ ≤ ξ := by
  have hEE : Emᴴ * Em = 1 := unitary_conjTranspose_mul_self hEm
  have e1 : Emᴴ * (Rt * (Em * Hd)) * Jd = Emᴴ * (Rt * Je) * hS := by
    rw [← h2]; simp only [Matrix.mul_assoc, h1]
  have e2 : Jd * (Rb * hS) = Emᴴ * (Je * Rb) * hS := by
    rw [← h2]; simp only [← Matrix.mul_assoc, hEE, Matrix.one_mul]
  rw [e1, e2, ← Matrix.sub_mul, ← Matrix.mul_sub, norm_mul_unitary hhS,
    norm_unitary_mul (unitary_conjTranspose_mem hEm)]
  exact h3

/-- **The signed round**: `-𝒫 S₀ 𝒫† S_Π` intertwines with the signed Grover iterate of
the small-space preparation up to twice the preparation error. -/
theorem round_intw {Ng Pm Rf Pi : Matrix X X ℂ} {Jd : Matrix X Y ℂ} {Ph : Matrix Y Y ℂ}
    {ι : Matrix Y A ℂ} {υ : Matrix Y B ℂ} {ξ : ℝ} (hPm : Pm ∈ unitaryGroup X ℂ)
    (hRf : Rf ∈ unitaryGroup X ℂ) (hNg : Ng ∈ unitaryGroup X ℂ) (hPh : Ph ∈ unitaryGroup Y ℂ)
    (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) (hP : ‖Pm * Jd - Jd * Ph‖ ≤ ξ)
    (hPi : Pi * Jd = Jd * (1 - (2 : ℂ) • (υ * υᴴ)))
    (hRf' : Rf * Jd = Jd * (1 - (2 : ℂ) • (ι * ιᴴ))) (hNg' : Ng * Jd = -Jd) :
    ‖Ng * (Pm * (Rf * (Pmᴴ * Pi))) * Jd - Jd * -groverIterate Ph ι υ‖ ≤ 2 * ξ := by
  have uυ := reflection_mem_unitaryGroup hυ
  have uι := reflection_mem_unitaryGroup hι
  have uPhH := unitary_conjTranspose_mem hPh
  have s1 := intw_mul (intw_adj hP hPm hPh) (intw_exact hPi) (unitary_conjTranspose_mem hPm) uυ
  have s2 := intw_mul (intw_exact hRf') s1 hRf (mul_mem uPhH uυ)
  have s3 := intw_mul hP s2 hPm (mul_mem uι (mul_mem uPhH uυ))
  have hNg'' : Ng * Jd = Jd * (-1 : Matrix Y Y ℂ) := by rw [hNg', Matrix.mul_neg, Matrix.mul_one]
  have s4 := intw_mul (intw_exact hNg'') s3 hNg (mul_mem hPh (mul_mem uι (mul_mem uPhH uυ)))
  have e : -groverIterate Ph ι υ =
      -1 * (Ph * ((1 - (2 : ℂ) • (ι * ιᴴ)) * (Phᴴ * (1 - (2 : ℂ) • (υ * υᴴ))))) := by
    rw [groverIterate_eq hPh, neg_one_mul]; simp only [Matrix.mul_assoc]
  rw [e]
  linarith

/-- **The amplitude stage**: `𝒫`, `q` rounds, the flag flip, `H` and `S_σ`, up to
`(2q + 1) ξ`. -/
theorem amp_intw {Sg Hd Fl Rd Pm : Matrix X X ℂ} {Jd : Matrix X Y ℂ}
    {sS hS fS Gh Ph : Matrix Y Y ℂ} {ξ : ℝ} (q : ℕ) (uSg : Sg ∈ unitaryGroup X ℂ)
    (uHd : Hd ∈ unitaryGroup X ℂ) (uFl : Fl ∈ unitaryGroup X ℂ) (uRd : Rd ∈ unitaryGroup X ℂ)
    (uhS : hS ∈ unitaryGroup Y ℂ) (ufS : fS ∈ unitaryGroup Y ℂ) (uGh : Gh ∈ unitaryGroup Y ℂ)
    (uPh : Ph ∈ unitaryGroup Y ℂ) (hP : ‖Pm * Jd - Jd * Ph‖ ≤ ξ)
    (hR : ‖Rd * Jd - Jd * Gh‖ ≤ 2 * ξ) (hF : Fl * Jd = Jd * fS) (hH : Hd * Jd = Jd * hS)
    (hS' : Sg * Jd = Jd * sS) :
    ‖Sg * (Hd * (Fl * (Rd ^ q * Pm))) * Jd - Jd * (sS * (hS * (fS * (Gh ^ q * Ph))))‖ ≤
      (2 * q + 1) * ξ := by
  have t1 := intw_mul (intw_pow hR uRd uGh q) hP (pow_mem uRd q) uPh
  have t2 := intw_mul (intw_exact hF) t1 uFl (mul_mem (pow_mem uGh q) uPh)
  have t3 := intw_mul (intw_exact hH) t2 uHd (mul_mem ufS (mul_mem (pow_mem uGh q) uPh))
  have t4 := intw_mul (intw_exact hS') t3 uSg
    (mul_mem uhS (mul_mem ufS (mul_mem (pow_mem uGh q) uPh)))
  refine t4.trans (le_of_eq ?_)
  ring

/-- **The ideal rounds move by at most `(4q + 1)‖𝒫 - 𝒫*‖`** when the preparation moves. -/
theorem ideal_diff {sS hS fS Ph Ps : Matrix Y Y ℂ} {ι : Matrix Y A ℂ} {υ : Matrix Y B ℂ} (q : ℕ)
    (usS : sS ∈ unitaryGroup Y ℂ) (uhS : hS ∈ unitaryGroup Y ℂ) (ufS : fS ∈ unitaryGroup Y ℂ)
    (uPh : Ph ∈ unitaryGroup Y ℂ) (uPs : Ps ∈ unitaryGroup Y ℂ) (hι : ιᴴ * ι = 1)
    (hυ : υᴴ * υ = 1) :
    ‖sS * (hS * (fS * ((-groverIterate Ph ι υ) ^ q * Ph))) * ι -
        sS * hS * fS * (-groverIterate Ps ι υ) ^ q * (Ps * ι)‖ ≤ (4 * q + 1) * ‖Ph - Ps‖ := by
  have uGh := unitary_neg_mem (groverIterate_mem uPh hι hυ)
  have uGs := unitary_neg_mem (groverIterate_mem uPs hι hυ)
  have hG : ‖-groverIterate Ph ι υ - -groverIterate Ps ι υ‖ ≤ 4 * ‖Ph - Ps‖ := by
    rw [neg_sub_neg, norm_sub_rev]
    exact norm_groverIterate_sub_le uPh uPs hι hυ
  set Gh := -groverIterate Ph ι υ
  set Gs := -groverIterate Ps ι υ
  have e : sS * (hS * (fS * (Gh ^ q * Ph))) * ι - sS * hS * fS * Gs ^ q * (Ps * ι) =
      sS * (hS * (fS * ((Gh ^ q - Gs ^ q) * Ph + Gs ^ q * (Ph - Ps)))) * ι := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [e]
  calc _ ≤ ‖sS * (hS * (fS * ((Gh ^ q - Gs ^ q) * Ph + Gs ^ q * (Ph - Ps))))‖ * ‖ι‖ :=
        norm_mul_le' _ _
    _ ≤ ‖(Gh ^ q - Gs ^ q) * Ph + Gs ^ q * (Ph - Ps)‖ * 1 := by
        rw [norm_unitary_mul usS, norm_unitary_mul uhS, norm_unitary_mul ufS]
        gcongr
        exact norm_le_one_of_isometry hι
    _ ≤ ‖Gh ^ q - Gs ^ q‖ + ‖Ph - Ps‖ := by
        rw [mul_one]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul_unitary uPh, norm_unitary_mul (pow_mem uGs q)]
    _ ≤ q * ‖Gh - Gs‖ + ‖Ph - Ps‖ := by gcongr; exact norm_pow_sub_pow_le uGh uGs q
    _ ≤ q * (4 * ‖Ph - Ps‖) + ‖Ph - Ps‖ := by gcongr
    _ = (4 * q + 1) * ‖Ph - Ps‖ := by ring

/-- **The whole template** from the block facts (the composition). -/
theorem compose_all {Lm Am Pm Rd Em Rt Hd Rf Pi Ng Fl Sg : Matrix X X ℂ}
    {J0 Jd Je : Matrix X Y ℂ} {hS fS sS Rb Rs : Matrix Y Y ℂ} {ι : Matrix Y A ℂ}
    {υ : Matrix Y B ℂ} {tgt : Matrix Y A ℂ} (q : ℕ) {ξ η ε : ℝ}
    (eAm : Am = Sg * (Hd * (Fl * (Rd ^ q * Pm)))) (ePm : Pm = Emᴴ * (Rt * (Em * Hd)))
    (eRd : Rd = Ng * (Pm * (Rf * (Pmᴴ * Pi))))
    (uLm : Lm ∈ unitaryGroup X ℂ) (uEm : Em ∈ unitaryGroup X ℂ) (uRt : Rt ∈ unitaryGroup X ℂ)
    (uHd : Hd ∈ unitaryGroup X ℂ) (uRf : Rf ∈ unitaryGroup X ℂ) (uNg : Ng ∈ unitaryGroup X ℂ)
    (uFl : Fl ∈ unitaryGroup X ℂ) (uSg : Sg ∈ unitaryGroup X ℂ) (uPi : Pi ∈ unitaryGroup X ℂ)
    (uhS : hS ∈ unitaryGroup Y ℂ) (ufS : fS ∈ unitaryGroup Y ℂ) (usS : sS ∈ unitaryGroup Y ℂ)
    (uRb : Rb ∈ unitaryGroup Y ℂ) (uRs : Rs ∈ unitaryGroup Y ℂ)
    (iι : ιᴴ * ι = 1) (iυ : υᴴ * υ = 1) (iJd : Jdᴴ * Jd = 1)
    (hL : Lm * J0 = Jd) (hE : Em * Jd = Je) (hR : ‖Rt * Je - Je * Rb‖ ≤ ξ)
    (xH : Hd * Jd = Jd * hS) (xRf : Rf * Jd = Jd * (1 - (2 : ℂ) • (ι * ιᴴ)))
    (xPi : Pi * Jd = Jd * (1 - (2 : ℂ) • (υ * υᴴ))) (xNg : Ng * Jd = -Jd)
    (xFl : Fl * Jd = Jd * fS) (xSg : Sg * Jd = Jd * sS) (hRbs : ‖Rb - Rs‖ ≤ 3 * η)
    (hideal : sS * hS * fS * (-groverIterate (Rs * hS) ι υ) ^ q * (Rs * hS * ι) = tgt)
    (hbud : (2 * q + 1) * ξ + (4 * q + 1) * (3 * η) ≤ ε) :
    ‖Lmᴴ * (Am * Lm) * (J0 * ι) - J0 * tgt‖ ≤ ε := by
  have uPm : Pm ∈ unitaryGroup X ℂ := by
    rw [ePm]; exact mul_mem (unitary_conjTranspose_mem uEm) (mul_mem uRt (mul_mem uEm uHd))
  have uRd : Rd ∈ unitaryGroup X ℂ := by
    rw [eRd]
    exact mul_mem uNg (mul_mem uPm (mul_mem uRf (mul_mem (unitary_conjTranspose_mem uPm) uPi)))
  have uPh : Rb * hS ∈ unitaryGroup Y ℂ := mul_mem uRb uhS
  have uPs : Rs * hS ∈ unitaryGroup Y ℂ := mul_mem uRs uhS
  have hP : ‖Pm * Jd - Jd * (Rb * hS)‖ ≤ ξ := by rw [ePm]; exact prep_intw uEm uhS xH hE hR
  have hRd : ‖Rd * Jd - Jd * -groverIterate (Rb * hS) ι υ‖ ≤ 2 * ξ := by
    rw [eRd]; exact round_intw uPm uRf uNg uPh iι iυ hP xPi xRf xNg
  have hA := amp_intw q uSg uHd uFl uRd uhS ufS
    (unitary_neg_mem (groverIterate_mem uPh iι iυ)) uPh hP hRd xFl xH xSg
  rw [← eAm] at hA
  have hM := ideal_diff (ι := ι) (υ := υ) q usS uhS ufS uPh uPs iι iυ
  rw [hideal] at hM
  have hPs : ‖Rb * hS - Rs * hS‖ ≤ 3 * η := by
    rw [← Matrix.sub_mul, norm_mul_unitary uhS]; exact hRbs
  -- `J₀ = L† J` and the error is `L† ((A J - J M) ι + J (M ι - tgt))`.
  have hLL : Lmᴴ * Lm = 1 := unitary_conjTranspose_mul_self uLm
  have hJ0 : J0 = Lmᴴ * Jd := by rw [← hL, ← Matrix.mul_assoc, hLL, Matrix.one_mul]
  set M := sS * (hS * (fS * ((-groverIterate (Rb * hS) ι υ) ^ q * (Rb * hS)))) with hMdef
  have e : Lmᴴ * (Am * Lm) * (J0 * ι) - J0 * tgt =
      Lmᴴ * ((Am * Jd - Jd * M) * ι + Jd * (M * ι - tgt)) := by
    have e1 : Lmᴴ * (Am * Lm) * (J0 * ι) = Lmᴴ * (Am * Jd * ι) := by
      rw [← hL]; simp only [Matrix.mul_assoc]
    have e2 : J0 * tgt = Lmᴴ * (Jd * tgt) := by rw [hJ0, Matrix.mul_assoc]
    have e3 : Am * Jd * ι - Jd * tgt = (Am * Jd - Jd * M) * ι + Jd * (M * ι - tgt) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [e1, e2, ← Matrix.mul_sub, e3]
  rw [e, norm_unitary_mul (unitary_conjTranspose_mem uLm)]
  have hι1 : ‖ι‖ ≤ 1 := norm_le_one_of_isometry iι
  calc _ ≤ ‖(Am * Jd - Jd * M) * ι‖ + ‖Jd * (M * ι - tgt)‖ := norm_add_le _ _
    _ ≤ (2 * q + 1) * ξ * 1 + (4 * q + 1) * ‖Rb * hS - Rs * hS‖ := by
        rw [norm_isometry_mul iJd]
        refine add_le_add ((norm_mul_le' _ _).trans ?_) hM
        exact mul_le_mul hA hι1 (norm_nonneg _) ((norm_nonneg _).trans hA)
    _ ≤ (2 * q + 1) * ξ + (4 * q + 1) * (3 * η) := by
        rw [mul_one]; gcongr
    _ ≤ ε := hbud

end Telescoping

/-- Monotonicity of the uniform probability. -/
theorem unifProb_mono' {Ω : Type*} [Fintype Ω] {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) :
    unifProb Ω E ≤ unifProb Ω E' := by
  classical
  unfold unifProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun a _ => h a)


/-! ### The classical stage from its three parts -/

/-- `Spec_B_load` from the scan, the phases and the recurrence (`loadT = scanCol ++ phaseT ++ recT`,
first gate first). -/
theorem B_load_of_parts (hBs : Spec_B_scan) (hBp : Spec_B_phase) (hBr : Spec_B_rec) :
    Spec_B_load := by
  intro b k s h m P t wM wR wP mul phW phLe phC g yph mem hk hMS hPS
  rw [loadT, inst_append', inst_append', Circ.eval_append, Circ.eval_append, Matrix.mul_assoc,
    Matrix.mul_assoc, hBs b k s h m P t wM wR wP mem hk,
    hBp b k s h m P t wM wR wP phW phLe phC yph mem hPS, hBr b k s h m P t wM wR wP mul g yph mem hMS]

/-! ### The template on clean inputs -/

section Template

variable {b k s h m P t wM wR wP : ℕ}

/-- Well-formedness of the composite stages from that of the blocks (`Spec_WF`). -/
theorem WF_stages (hWF : Spec_WF) (q : ℕ) (mul : Circ (MW P wM)) (rot : Circ (RW P wR))
    (cst : CWord (wl P) → Bool) (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i)))
    (hmul : mul.WF) (hrot : rot.WF) (hph : ∀ i, (phC i).WF) :
    (loadT mul phW phLe phC : TM b k s h m P t wM wR wP).WF ∧
    (entryT mul cst : TM b k s h m P t wM wR wP).WF ∧
    (prepT mul rot cst : TM b k s h m P t wM wR wP).WF ∧
    (roundT mul rot cst : TM b k s h m P t wM wR wP).WF ∧
    (ampT q mul rot cst : TM b k s h m P t wM wR wP).WF ∧
    (tmplT q mul rot cst phW phLe phC : TM b k s h m P t wM wR wP).WF := by
  unfold Spec_WF at hWF
  obtain ⟨wLoad, wEntry, wHad, wRot, wRefl, wPi, wNeg, wFlip, wSign⟩ :=
    hWF b k s h m P t wM wR wP mul rot cst phW phLe phC hmul hrot hph
  have wPrep : (prepT mul rot cst : TM b k s h m P t wM wR wP).WF := by
    unfold prepT
    exact WF_append' (WF_append' (WF_append' (WF_lift wHad) wEntry) (WF_lift wRot))
      (MCirc.WF_adjoint wEntry)
  have wRound : (roundT mul rot cst : TM b k s h m P t wM wR wP).WF := by
    unfold roundT
    exact WF_append' (WF_append' (WF_append' (WF_append' (WF_lift wPi)
      (MCirc.WF_adjoint wPrep)) (WF_lift wRefl)) wPrep) (WF_lift wNeg)
  have wAmp : (ampT q mul rot cst : TM b k s h m P t wM wR wP).WF := by
    unfold ampT
    exact WF_append' (WF_append' (WF_append' (WF_append' wPrep (WF_flatten_replicate q wRound))
      (WF_lift wFlip)) (WF_lift wHad)) wSign
  refine ⟨wLoad, wEntry, wPrep, wRound, wAmp, ?_⟩
  unfold tmplT
  exact WF_append' (WF_append' wLoad wAmp) (MCirc.WF_adjoint wLoad)

/-- **The error of the template on the clean inputs**, from the blocks B and E, the computed
amplitudes within `η` of `amp`, and the ideal identity for `amp`. -/
theorem tmpl_error (hBl : Spec_B_load) (hBe : Spec_B_entry) (hBx : Spec_B_exact)
    (hEr : Spec_E_rot) (hEs : Spec_E_small) (hWF : Spec_WF) (q : ℕ)
    (mul : Circ (MW P wM)) (rot : Circ (RW P wR)) (cst : CWord (wl P) → Bool)
    (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i)))
    (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (mem : ColMem k s h m P → Bool)
    (σ : (Fin m → Bool) → Bool) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) (amp : Lab b k → (Fin m → Bool) → ℂ) (ξ η ε : ℝ)
    (hk : k ≤ 2 ^ m) (hmul : mul.WF) (hrot : rot.WF) (hph : ∀ i, (phC i).WF)
    (hMS : MulSem mul g) (hPS : PhSem phC yph) (hRS : RotSem rot ξ)
    (hsig : ∀ a, mem (Sum.inr a) = σ a) (hη : 0 ≤ η)
    (hamp : ∀ l a, ‖ampHat g mem yph cst t l.1 l.2 a - amp l a‖ ≤ η)
    (hideal : signS σ * hadS * flipS * (-groverIterate (rotBlock amp * hadS) iota0 ups) ^ q *
        (rotBlock amp * hadS * iota0) = tgtS V z)
    (hbud : (2 * q + 1) * ξ + (4 * q + 1) * (3 * η) ≤ ε) :
    ‖((tmplT q mul rot cst phW phLe phC : TM b k s h m P t wM wR wP).inst mem).eval *
        ((J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) * iota0 (b := b) (k := k) (m := m)) -
      (J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) * tgtS (m := m) V z‖ ≤ ε := by
  unfold Spec_B_load Spec_B_entry Spec_B_exact Spec_E_rot Spec_E_small at *
  obtain ⟨wLoad, wEntry, wPrep, wRound, -, -⟩ :=
    WF_stages (b := b) (k := k) (h := h) (m := m) (t := t) hWF q mul rot cst phW phLe phC hmul
      hrot hph
  obtain ⟨-, -, wHad, wRot, wRefl, wPi, wNeg, wFlip, wSign⟩ :=
    hWF b k s h m P t wM wR wP mul rot cst phW phLe phC hmul hrot hph
  obtain ⟨uHad, uRot, lipRot⟩ := hEs b k m
  have uFlip := flipS_mem_unitaryGroup (b := b) (k := k) (m := m)
  have uSign := signS_mem_unitaryGroup (b := b) (k := k) (m := m)
  have iIota := iota0_isometry (b := b) (k := k) (m := m)
  have iUps := ups_isometry (b := b) (k := k) (m := m)
  obtain ⟨xHad, xRefl, xPi, xNeg, xFlip, xSign⟩ :=
    hBx b k s h m P t wM wR wP (fun p => ldWords g mem yph t p.1 p.2) (fun p => yph p.1)
  have hrot0 := hEr b k s h m P t wM wR wP rot ξ
    (fun l a => entWords g mem yph cst t l.1 l.2 a) (fun l _ => yph l.1) hk hRS
  have hfun : (fun (l : Lab b k) (a : Fin m → Bool) =>
      cwVal (P + 2) P (lowBits (entWords g mem yph cst t l.1 l.2 a rYs))) =
      fun l a => ampHat g mem yph cst t l.1 l.2 a := by
    funext l a; simp [entWords, ampHat]
  rw [hfun] at hrot0
  have uC : ∀ {c : Circ (Wire b s h m P t wM wR wP)}, c.WF → c.eval ∈ unitaryGroup _ ℂ :=
    fun hc => Circ.eval_mem_unitaryGroup hc
  have uT : ∀ {T : TM b k s h m P t wM wR wP}, T.WF → (T.inst mem).eval ∈ unitaryGroup _ ℂ :=
    fun hT => Circ.eval_mem_unitaryGroup (MCirc.WF_inst hT mem)
  have eTm : ((tmplT q mul rot cst phW phLe phC : TM b k s h m P t wM wR wP).inst mem).eval =
      (((loadT mul phW phLe phC : TM b k s h m P t wM wR wP).inst mem).eval)ᴴ *
        (((ampT q mul rot cst : TM b k s h m P t wM wR wP).inst mem).eval *
          ((loadT mul phW phLe phC : TM b k s h m P t wM wR wP).inst mem).eval) := by
    rw [tmplT, inst_append', inst_append', Circ.eval_append, Circ.eval_append,
      MCirc.eval_inst_adjoint wLoad]
  rw [eTm]
  refine compose_all (Pm := ((prepT mul rot cst : TM b k s h m P t wM wR wP).inst mem).eval)
    (Rd := ((roundT mul rot cst : TM b k s h m P t wM wR wP).inst mem).eval)
    (Jd := (Jd g mem yph : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ))
    (Je := (Je g mem yph cst : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ))
    q ?_ ?_ ?_ (uT wLoad) (uT wEntry) (uC wRot) (uC wHad) (uC wRefl) (uC wNeg) (uC wFlip)
    (uT wSign) (uC wPi) uHad uFlip (uSign σ) (uRot _) (uRot amp) iIota iUps
    (JW_isometry hk _ _) (hBl b k s h m P t wM wR wP mul phW phLe phC g yph mem hk hMS hPS)
    (hBe b k s h m P t wM wR wP mul cst g yph mem hMS) hrot0 xHad xRefl xPi xNeg xFlip
    (xSign σ mem hsig) (lipRot _ amp η hη hamp) hideal hbud
  · simp only [ampT, inst_append', inst_flatten_replicate, inst_lift, Circ.eval_append,
      eval_flatten_replicate]
  · simp only [prepT, inst_append', inst_lift, Circ.eval_append, MCirc.eval_inst_adjoint wEntry]
  · simp only [roundT, inst_append', inst_lift, Circ.eval_append, MCirc.eval_inst_adjoint wPrep]

end Template

/-! ### The root -/

/-- The shared seed event and the linear working-precision estimate of Eq. (F.17). -/
theorem labelled_columns_one_event_of_specs_lin (hD : Spec_D_spread)
    (hA : Spec_A_transport) (hBs : Spec_B_scan) (hBp : Spec_B_phase) (hBr : Spec_B_rec)
    (hBe : Spec_B_entry) (hBx : Spec_B_exact) (hEr : Spec_E_rot) (hEs : Spec_E_small)
    (hEi : Spec_E_ideal) (hCr : Spec_C_rec) (hCe : Spec_C_entry) (hWF : Spec_WF)
    (hGb : Spec_G_bound) (hGr : Spec_G_regime) :
    ∀ (_ : MulAddCircuits) (_ : FlagRotCircuits) (r : ℝ), 0 ≤ r → r < 1 →
    ∃ (K : ℝ) (e : ℕ) (K₀ : ℕ) (Kreg : ℕ → ℕ → ℕ → ℝ) (ereg : ℕ → ℕ → ℕ → ℕ),
      ∀ (k s h b : ℕ), 1 ≤ k → h ≤ s → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        (∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ)
            (z : (Fin b → Bool) → Fin s → ℂ),
          V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
          ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r → (∀ l i, ‖z l i‖ = 1) →
          1 - δ ≤ unifProb ((Fin (Nat.clog 2 k) → Bool) → Bool) (spreadEvent b δ V z)) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ P : ℕ,
          (P : ℝ) ≤ K₀ * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
            Real.logb 2 (1 / ε) + 2) ∧
          (P : ℝ) ≤ K * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
            Real.logb 2 (1 / ε)) ^ e ∧
          (∀ (σ : (Fin (Nat.clog 2 k) → Bool) → Bool)
              (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ),
            V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
            ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r →
            ∃ mem : ColMem k s h (Nat.clog 2 k) P → Bool,
              MemWithin P (walshSigned σ * padRows (Nat.clog 2 k) k * blkA V)
                (walshSigned σ * padRows (Nat.clog 2 k) k * blkB V) (blkC V) X Yᴴ σ mem) ∧
          ∀ (KZ cZ : ℕ) (z : (Fin b → Bool) → Fin s → ℂ), (∀ l i, ‖z l i‖ = 1) →
          ∀ ph : PhaseCircuits KZ cZ b s (k + s) z,
            ∃ (w : ℕ) (T : MCirc (ColWire b (Nat.clog 2 k) w) (ColMem k s h (Nat.clog 2 k) P)),
              T.WF ∧
              (T.nonClifford : ℝ) ≤
                K * ((s : ℝ) * h + (s : ℝ) * (ph.cost P) + ((k + s : ℝ)) * Real.sqrt (Blam b k δ)) *
                  (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
                    Real.logb 2 (1 / ε)) ^ e ∧
              (∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ),
                V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
                ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r →
                ∀ σ : (Fin (Nat.clog 2 k) → Bool) → Bool, spreadEvent b δ V z σ →
                  ∀ mem : ColMem k s h (Nat.clog 2 k) P → Bool,
                    MemWithin P (walshSigned σ * padRows (Nat.clog 2 k) k * blkA V)
                        (walshSigned σ * padRows (Nat.clog 2 k) k * blkB V) (blkC V) X Yᴴ σ mem →
                      ‖(T.inst mem).eval * colIn b (Nat.clog 2 k) w k -
                          colTarget b (Nat.clog 2 k) w V z‖ ≤ ε) ∧
              ∀ c : ℕ,
                (h : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
                (b : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
                Real.logb 2 (1 / δ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
                (ph.cost P : ℝ) ≤
                  c * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ c →
                (T.nonClifford : ℝ) ≤ Kreg c KZ cZ * (k + s : ℝ) *
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ ∧
                  ((b + 2 * Nat.clog 2 k + w : ℕ) : ℝ) ≤ Kreg c KZ cZ * (k + s : ℝ) *
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ ∧
                  (Fintype.card (ColMem k s h (Nat.clog 2 k) P) : ℝ) ≤
                    Kreg c KZ cZ * (k + s : ℝ) ^ 2 *
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ := by
  unfold Spec_D_spread Spec_A_transport Spec_E_ideal Spec_C_rec Spec_C_entry
    Spec_G_bound Spec_G_regime at *
  have hBl := B_load_of_parts hBs hBp hBr
  rintro ⟨cM, eM, hmulK⟩ ⟨cR, eR, hrotK⟩ r hr0 hr1
  obtain ⟨c₁, Cw, hrec⟩ := hCr r hr0 hr1
  obtain ⟨c₂, hent⟩ := hCe Cw
  obtain ⟨K, e, hKb⟩ := hGb cM cR eM eR (max c₁ c₂)
  obtain ⟨Kreg, ereg, hKr⟩ := hGr cM cR eM eR (max c₁ c₂)
  -- the unitarity of every member of the family, used by the event and by the error bound
  have hFUof : ∀ {k s h b : ℕ} (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
      (X Y : Matrix (Fin s) (Fin h) ℂ) (z : (Fin b → Bool) → Fin s → ℂ),
      V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
      ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r → (∀ l i, ‖z l i‖ = 1) →
      ∀ l, feedback V (diagonal (z l)) ∈ unitaryGroup (Fin k) ℂ := by
    intro k s h b V X Y z hV hDXY hX hY hz l
    have hDr : ‖blkD V‖ ≤ r := hDXY ▸ norm_mul_conjTranspose_le hr0 hX hY
    exact feedback_mem_unitaryGroup hV (diagonal_mem_unitaryGroup fun i => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz l i]; simp) hDr hr1
  refine ⟨K, e, max c₁ c₂, Kreg, ereg, fun k s h b hk hhs δ hδ0 hδ1 => ⟨?_, fun ε hε0 hε1 => ?_⟩⟩
  · -- the probability of the event: `Spec_D_spread` for the family, before `ε` is chosen
    intro V X Y z hV hDXY hX hY hz
    exact hD b k hk δ hδ0 hδ1 _ (hFUof V X Y z hV hDXY hX hY hz)
  obtain ⟨hPb, hcnt⟩ := hKb k s h b hk hhs δ ε hδ0 hδ1 hε0 hε1
  have hk2 : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog one_lt_two k
  have hsr : Real.sqrt r ≤ 1 := (Real.sqrt_le_sqrt hr1.le).trans_eq Real.sqrt_one
  have hPlin : ((colP (max c₁ c₂) k s b δ ε : ℕ) : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) *
      (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) + Real.logb 2 (1 / ε) + 2) := by
    have h1 := GRegime.lg_nonneg k s
    have h2 : 0 ≤ Real.logb 2 (Blam b k δ + 1) :=
      Real.logb_nonneg one_lt_two (by linarith [one_le_Blam (k := k) b hδ0 (by linarith : δ ≤ 1)])
    have h3 := GRegime.logb_inv_nonneg hε0 hε1
    have hL : 0 ≤ colL k s b δ ε := by unfold colL; linarith
    have hc := Nat.ceil_lt_add_one hL
    unfold colL at hc
    unfold colP colL
    rw [Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    push_cast
    linarith
  refine ⟨colP (max c₁ c₂) k s b δ ε, hPlin, hPb, fun σ V X Y hV _ hX hY =>
    exists_memWithin _ hk2 σ hV (hX.trans hsr) (hY.trans hsr), ?_⟩
  intro KZ cZ z hz ph
  obtain ⟨ph', hw', hnc', -⟩ := ph.exists_compact
  set c₀ := max c₁ c₂ with hc₀
  set m := Nat.clog 2 k with hm
  set P := colP c₀ k s b δ ε with hP
  set t := colT c₀ P with ht
  set q := colQ b k δ with hq
  have hq0 : (0 : ℝ) < 2 * q + 1 := by positivity
  have hξ0 : 0 < colXi q ε := div_pos hε0 (by positivity)
  have hξ1 : colXi q ε ≤ 1 := by
    unfold colXi
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  have hbud : (2 * (q : ℝ) + 1) * colXi q ε + (4 * q + 1) * (3 * colEta q ε) ≤ ε := by
    have e1 : (2 * (q : ℝ) + 1) * colXi q ε = ε / 2 := by unfold colXi; field_simp
    have e2 : (4 * (q : ℝ) + 1) * (3 * colEta q ε) = ε / 2 * ((4 * q + 1) / (4 * q + 2)) := by
      unfold colEta; field_simp; ring
    have e3 : ((4 : ℝ) * q + 1) / (4 * q + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left e3 (by linarith : (0 : ℝ) ≤ ε / 2)]
  obtain ⟨wM, mul, g, hmulWF, hmulC, hwM, hgErr, hgSem⟩ := hmulK (wl P) P
  obtain ⟨wR, rot, hrotWF, hrotC, hwR, hrotSem⟩ := hrotK P (colXi q ε) hξ0 hξ1
  set wP := 3 * (KZ * (1 + b + Nat.clog 2 (k + s + 1) + P) ^ cZ) with hwP
  have phLe : ∀ i, ph'.work P i ≤ wP := fun i =>
    (hw' P i).trans (Nat.mul_le_mul_left 3 (ph.size P i))
  choose yph hyErr hySem using fun (l : Fin b → Bool) (i : Fin s) => ph'.spec P i l
  have hWFs := WF_stages (k := k) (h := h) (m := m) (t := t) hWF q mul rot
    (cstWord P (colCst q m)) (fun i => ph'.work P i) phLe (fun i => ph'.circ P i) hmulWF hrotWF
    (fun i => ph'.wf P i)
  have hcount : (colTmpl (k := k) q mul rot (cstWord P (colCst q m)) (fun i => ph'.work P i) phLe
      (fun i => ph'.circ P i) :
        MCirc (ColWire b m (Fintype.card (Work s h m P t wM wR wP))) (ColMem k s h m P)).nonClifford =
      tmplCount k s h m P t q mul.nonClifford rot.nonClifford
        (∑ i, (ph'.circ P i).nonClifford) := by
    rw [colTmpl, nonClifford_mrelabel]
    exact nonClifford_tmplT q mul rot (cstWord P (colCst q m)) (fun i => ph'.work P i)
      phLe (fun i => ph'.circ P i)
  have hph : ∑ i, (ph'.circ P i).nonClifford ≤ s * ph.cost P := by
    calc ∑ i, (ph'.circ P i).nonClifford ≤ ∑ _i : Fin s, ph.cost P := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hnc' P i]
          exact Finset.le_sup (f := fun i => (ph.circ P i).nonClifford) (Finset.mem_univ i)
      _ = s * ph.cost P := by simp
  refine ⟨Fintype.card (Work s h m P t wM wR wP),
    colTmpl (k := k) q mul rot (cstWord P (colCst q m)) (fun i => ph'.work P i) phLe
      (fun i => ph'.circ P i), ?_, ?_, ?_, ?_⟩
  · exact WF_mrelabel (colEquiv_injective _ _ _ _ _ _ _ _ _) hWFs.2.2.2.2.2
  · rw [hcount]
    exact hcnt _ _ _ _ hmulC hrotC hph
  · -- the error bound, pointwise on the event
    intro V X Y hV hDXY hX hY σ hσ mem hmem
    have hFU := hFUof V X Y z hV hDXY hX hY hz
    have hw := hrec c₀ (le_max_left _ _) k s h b hk hhs δ ε hδ0 hδ1 hε0 hε1 m P t rfl rfl rfl
      σ V X Y z g yph mem hV hDXY hX hY hz hmem hyErr hgErr
    have hamp := hent c₀ (le_max_right _ _) k s h b hk hhs δ ε hδ0 hδ1 hε0 hε1 m P t rfl rfl rfl
      σ V X Y z g yph mem hV hmem hgErr hσ hw
    have hid := hEi b k s δ σ V z hk hδ0 hδ1 hFU hσ
    rw [colTmpl, hA b k s h m P t wM wR wP (tmplT q mul rot (cstWord P (colCst q m))
      (fun i => ph'.work P i) phLe (fun i => ph'.circ P i)) mem V z]
    exact tmpl_error hBl hBe hBx hEr hEs hWF q mul rot (cstWord P (colCst q m)) _ phLe _ g yph
      mem σ V z (ampStar σ V z (colCst q m)) (colXi q ε) (colEta q ε) ε hk2 hmulWF hrotWF
      (fun i => ph'.wf P i) hgSem (fun i l => hySem l i) hrotSem hmem.2.2.2.2.2
      (div_nonneg hε0.le (by positivity)) (fun l a => hamp l.1 l.2 a) hid hbud
  · intro c hhc hbc hδc hCz
    have hreg := hKr c KZ cZ k s h b hk hhs δ ε hδ0 hδ1 hε0 hε1 hhc hbc hδc _ _ _ _ wM wR wP
      hmulC hwM hrotC hwR hph hCz le_rfl
    rw [hcount]
    exact hreg

/-- The one-event statement with the polynomial precision bound. -/
theorem labelled_columns_one_event_of_specs (hD : Spec_D_spread)
    (hA : Spec_A_transport) (hBs : Spec_B_scan) (hBp : Spec_B_phase) (hBr : Spec_B_rec)
    (hBe : Spec_B_entry) (hBx : Spec_B_exact) (hEr : Spec_E_rot) (hEs : Spec_E_small)
    (hEi : Spec_E_ideal) (hCr : Spec_C_rec) (hCe : Spec_C_entry) (hWF : Spec_WF)
    (hGb : Spec_G_bound) (hGr : Spec_G_regime) :
    ∀ (_ : MulAddCircuits) (_ : FlagRotCircuits) (r : ℝ), 0 ≤ r → r < 1 →
    ∃ (K : ℝ) (e : ℕ) (Kreg : ℕ → ℕ → ℕ → ℝ) (ereg : ℕ → ℕ → ℕ → ℕ),
      ∀ (k s h b : ℕ), 1 ≤ k → h ≤ s → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        (∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ)
            (z : (Fin b → Bool) → Fin s → ℂ),
          V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
          ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r → (∀ l i, ‖z l i‖ = 1) →
          1 - δ ≤ unifProb ((Fin (Nat.clog 2 k) → Bool) → Bool) (spreadEvent b δ V z)) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ P : ℕ,
          (P : ℝ) ≤ K * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
            Real.logb 2 (1 / ε)) ^ e ∧
          (∀ (σ : (Fin (Nat.clog 2 k) → Bool) → Bool)
              (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ),
            V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
            ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r →
            ∃ mem : ColMem k s h (Nat.clog 2 k) P → Bool,
              MemWithin P (walshSigned σ * padRows (Nat.clog 2 k) k * blkA V)
                (walshSigned σ * padRows (Nat.clog 2 k) k * blkB V) (blkC V) X Yᴴ σ mem) ∧
          ∀ (KZ cZ : ℕ) (z : (Fin b → Bool) → Fin s → ℂ), (∀ l i, ‖z l i‖ = 1) →
          ∀ ph : PhaseCircuits KZ cZ b s (k + s) z,
            ∃ (w : ℕ) (T : MCirc (ColWire b (Nat.clog 2 k) w) (ColMem k s h (Nat.clog 2 k) P)),
              T.WF ∧
              (T.nonClifford : ℝ) ≤
                K * ((s : ℝ) * h + (s : ℝ) * (ph.cost P) + ((k + s : ℝ)) * Real.sqrt (Blam b k δ)) *
                  (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
                    Real.logb 2 (1 / ε)) ^ e ∧
              (∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ),
                V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
                ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r →
                ∀ σ : (Fin (Nat.clog 2 k) → Bool) → Bool, spreadEvent b δ V z σ →
                  ∀ mem : ColMem k s h (Nat.clog 2 k) P → Bool,
                    MemWithin P (walshSigned σ * padRows (Nat.clog 2 k) k * blkA V)
                        (walshSigned σ * padRows (Nat.clog 2 k) k * blkB V) (blkC V) X Yᴴ σ mem →
                      ‖(T.inst mem).eval * colIn b (Nat.clog 2 k) w k -
                          colTarget b (Nat.clog 2 k) w V z‖ ≤ ε) ∧
              ∀ c : ℕ,
                (h : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
                (b : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
                Real.logb 2 (1 / δ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
                (ph.cost P : ℝ) ≤
                  c * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ c →
                (T.nonClifford : ℝ) ≤ Kreg c KZ cZ * (k + s : ℝ) *
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ ∧
                  ((b + 2 * Nat.clog 2 k + w : ℕ) : ℝ) ≤ Kreg c KZ cZ * (k + s : ℝ) *
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ ∧
                  (Fintype.card (ColMem k s h (Nat.clog 2 k) P) : ℝ) ≤
                    Kreg c KZ cZ * (k + s : ℝ) ^ 2 *
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ := by
  intro hM hR r hr0 hr1
  obtain ⟨K, e, K₀, Kreg, ereg, H⟩ := labelled_columns_one_event_of_specs_lin hD hA hBs hBp hBr hBe hBx hEr hEs
    hEi hCr hCe hWF hGb hGr hM hR r hr0 hr1
  refine ⟨K, e, Kreg, ereg, fun k s h b hk hhs δ hδ0 hδ1 => ?_⟩
  obtain ⟨hprob, hall⟩ := H k s h b hk hhs δ hδ0 hδ1
  refine ⟨hprob, fun ε hε0 hε1 => ?_⟩
  obtain ⟨P, -, hrest⟩ := hall ε hε0 hε1
  exact ⟨P, hrest⟩

/-- **Theorem F.1 from its block interfaces.** The statement is that of `labelled_columns`. -/
theorem labelled_columns_of_specs (hD : Spec_D_spread) (hF : Spec_F_walsh)
    (hA : Spec_A_transport) (hBs : Spec_B_scan) (hBp : Spec_B_phase) (hBr : Spec_B_rec)
    (hBe : Spec_B_entry) (hBx : Spec_B_exact) (hEr : Spec_E_rot) (hEs : Spec_E_small)
    (hEi : Spec_E_ideal) (hCr : Spec_C_rec) (hCe : Spec_C_entry) (hWF : Spec_WF)
    (hGb : Spec_G_bound) (hGr : Spec_G_regime) :
    ∃ Kpre : ℝ,
      (∀ (k s : ℕ), 1 ≤ k →
        (2 ^ Nat.clog 2 k ≤ 2 * k) ∧
        ∀ σ : (Fin (Nat.clog 2 k) → Bool) → Bool,
          ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s))
              (((Fin (Nat.clog 2 k) → Bool) × Fin k) ⊕ ((Fin (Nat.clog 2 k) → Bool) × Fin s)),
            p.WF ∧ (p.addCount : ℝ) ≤ Kpre * k * (k + s) * Real.logb 2 (k + 1) ∧
            ∀ x, p.eval x = walshOut σ x) ∧
      ∀ (_ : MulAddCircuits) (_ : FlagRotCircuits) (r : ℝ), 0 ≤ r → r < 1 →
      ∃ (K : ℝ) (e : ℕ) (Kreg : ℕ → ℕ → ℕ → ℝ) (ereg : ℕ → ℕ → ℕ → ℕ),
        ∀ (k s h b : ℕ), 1 ≤ k → h ≤ s →
        ∀ (δ ε : ℝ), 0 < δ → δ < 1 / 2 → 0 < ε → ε ≤ 1 →
        ∃ P : ℕ,
          (P : ℝ) ≤ K * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
            Real.logb 2 (1 / ε)) ^ e ∧
          (∀ (σ : (Fin (Nat.clog 2 k) → Bool) → Bool)
              (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ),
            V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
            ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r →
            ∃ mem : ColMem k s h (Nat.clog 2 k) P → Bool,
              MemWithin P (walshSigned σ * padRows (Nat.clog 2 k) k * blkA V)
                (walshSigned σ * padRows (Nat.clog 2 k) k * blkB V) (blkC V) X Yᴴ σ mem) ∧
          ∀ (KZ cZ : ℕ) (z : (Fin b → Bool) → Fin s → ℂ), (∀ l i, ‖z l i‖ = 1) →
          ∀ ph : PhaseCircuits KZ cZ b s (k + s) z,
            ∃ (w : ℕ) (T : MCirc (ColWire b (Nat.clog 2 k) w) (ColMem k s h (Nat.clog 2 k) P)),
              T.WF ∧
              (T.nonClifford : ℝ) ≤
                K * ((s : ℝ) * h + (s : ℝ) * (ph.cost P) + ((k + s : ℝ)) * Real.sqrt (Blam b k δ)) *
                  (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
                    Real.logb 2 (1 / ε)) ^ e ∧
              (∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ),
                V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
                ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r →
                1 - δ ≤ unifProb ((Fin (Nat.clog 2 k) → Bool) → Bool) fun σ =>
                  ∀ mem : ColMem k s h (Nat.clog 2 k) P → Bool,
                    MemWithin P (walshSigned σ * padRows (Nat.clog 2 k) k * blkA V)
                        (walshSigned σ * padRows (Nat.clog 2 k) k * blkB V) (blkC V) X Yᴴ σ mem →
                      ‖(T.inst mem).eval * colIn b (Nat.clog 2 k) w k -
                          colTarget b (Nat.clog 2 k) w V z‖ ≤ ε) ∧
              ∀ c : ℕ,
                (h : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
                (b : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
                Real.logb 2 (1 / δ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
                (ph.cost P : ℝ) ≤
                  c * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ c →
                (T.nonClifford : ℝ) ≤ Kreg c KZ cZ * (k + s : ℝ) *
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ ∧
                  ((b + 2 * Nat.clog 2 k + w : ℕ) : ℝ) ≤ Kreg c KZ cZ * (k + s : ℝ) *
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ ∧
                  (Fintype.card (ColMem k s h (Nat.clog 2 k) P) : ℝ) ≤
                    Kreg c KZ cZ * (k + s : ℝ) ^ 2 *
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ := by
  obtain ⟨Kpre, hpre⟩ := hF
  refine ⟨Kpre, hpre, ?_⟩
  intro hM hR r hr0 hr1
  obtain ⟨K, e, _, Kreg, ereg, H⟩ := labelled_columns_one_event_of_specs_lin hD hA hBs hBp hBr hBe hBx hEr hEs hEi hCr hCe hWF hGb hGr hM hR r hr0 hr1
  refine ⟨K, e, Kreg, ereg, fun k s h b hk hhs δ ε hδ0 hδ1 hε0 hε1 => ?_⟩
  obtain ⟨hprob, hall⟩ := H k s h b hk hhs δ hδ0 hδ1
  obtain ⟨P, _, hPb, hmem, hT⟩ := hall ε hε0 hε1
  refine ⟨P, hPb, hmem, fun KZ cZ z hz ph => ?_⟩
  obtain ⟨w, T, hWF, hcnt, hacc, hreg⟩ := hT KZ cZ z hz ph
  exact ⟨w, T, hWF, hcnt, fun V X Y hV hDXY hX hY =>
    (hprob V X Y z hV hDXY hX hY hz).trans
      (Col.unifProb_mono' fun σ hσ mem hm => hacc V X Y hV hDXY hX hY σ hσ mem hm), hreg⟩

end Col

end Sec6

end LinearQuerySynthesis
