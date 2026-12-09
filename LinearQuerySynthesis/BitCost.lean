/-
Copyright (c) 2026. All rights reserved.
-/
import LinearQuerySynthesis.Exec.ColWordBound
import LinearQuerySynthesis.OracleBit

/-!
# The counted computation of one full oracle bit

The oracle bit `Prm.oracleBit n p Uin a` reads one word of one lookup site: the address decodes
to a tag `t` (the level `ℓ` and the kind `k` of the lookup) and a register number `v`; the word
is computed along one path of the evaluator, from the top level `J` down to level `ℓ`. At each
level `i + 1` above `ℓ` the path computes the row selection of the current matrix, the row
permutation, decodes the register number, and computes the rounded child matrix at the decoded
grid point, which is the matrix of level `i`; at level `ℓ` it computes the word from the records
of the requested kind.

`Prm.pathC` counts the path arithmetic operations while defining the per-level public parameters `cR := cRB …` and `cE := Enum.card (EncReg …)` uncharged inside its recursive branch (`:433-436`, charging arithmetic on those values in `base`), `Enum.card (TReg …)` uncharged in its terminal branch (`:421-427`), and `Dτ n p + 5 * (i + 1)` uncharged as a supplied precision argument to `childQC` (`:446-448`, `Exec/ChildCost.lean:730-734`): its value is the word
`WB … (qTree …)` of the evaluator (`pathC_val`), and its cost is the sum of the costs of

* the numerical work, proved in `Exec.RowCost` (row selection), `Exec.ChildCost` (phase tables,
  Neumann iterations, feedback updates) and `Exec.RecCost` (path rows and outputs of the column
  records, phase-residue searches);
* the combinatorial glue: the permutation from the selected rows (`Exec.permC`), the decoding of
  the register numbers into their fields (`CEnum.dcost`), the comparisons of the tags, the record
  words from their masses (`Exec.colWord₁C`, `Exec.rowWord₁C`, `Exec.permWordC`, `Exec.termWordC`,
  with the frequency decoder `Exec.decodeQC` for the row records), and, in `oracleBitC`, the
  number of the address (divide and conquer, `Prm.addrNumC`), its division into the tag and the
  register number, and the parity of the word with the mask.

The cost bounds are in `BitCostBound.lean`.
-/

namespace LinearQuerySynthesis

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

open Matrix Exec

namespace Exec
/-! ### The numerical work of a column record -/

variable {k s : ℕ}

/-- **The counted numerical work of one column record** of the supplied matrix `Vq` at the index
`x` and the phase point `z`: for `x = inr i`, the phase table, the product `D Z̃`, and the path
rows and outputs; nothing for the other indices (their masses are constants). -/
def colNumC (bR bZ K P L : ℕ) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) : ℕ :=
  match x with
  | Sum.inl (Sum.inr i) =>
    (phaseQC (s := s) bZ K P z).cost + (mulRC Vq.toBlocks₂₂ (phaseQC (s := s) bZ K P z).val.get).cost +
      (colDataC bR L (phaseQC (s := s) bZ K P z).val
        (QArr.ofMat (mulRC Vq.toBlocks₂₂ (phaseQC (s := s) bZ K P z).val.get).val)
        (QArr.ofMat Vq.toBlocks₂₁) i).cost
  | _ => 0

/-- The counted numerical work of a column record computes the inputs of `colRecsQ`: the phase
table, the product `D Z̃` and the path outputs `colRow` of all orders `1, …, L`. -/
theorem colNumC_data (bR bZ K P L : ℕ) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (z : Grid (2 ^ K) L) (i : Fin s) :
    (phaseQC (s := s) bZ K P z).val = phaseQ bZ K P z ∧
    QArr.ofMat (mulRC Vq.toBlocks₂₂ (phaseQC (s := s) bZ K P z).val.get).val =
      QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get) ∧
    (colDataC bR L (phaseQC (s := s) bZ K P z).val
        (QArr.ofMat (mulRC Vq.toBlocks₂₂ (phaseQC (s := s) bZ K P z).val.get).val)
        (QArr.ofMat Vq.toBlocks₂₁) i).val =
      (List.range L).map fun h => colRow bR (phaseQ (s := s) bZ K P z)
        (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) (QArr.ofMat Vq.toBlocks₂₁) i
        (h + 1) := by
  refine ⟨phaseQC_val _ _ _ _, by rw [mulRC_val, phaseQC_val], ?_⟩
  rw [colDataC_val, mulRC_val, phaseQC_val]

end Exec


namespace Exec

/-! ### Monotonicity of the bounds -/

theorem cU_mono2 {Z Z' b b' : ℕ} (hZ : Z ≤ Z') (hb : b ≤ b') : cU Z b ≤ cU Z' b' := by
  unfold cU; gcongr

theorem cHA_mono {b b' : ℕ} (h : b ≤ b') : cHA b ≤ cHA b' := by unfold cHA; gcongr

theorem cIdx_mono {d d' : ℕ} (h : d ≤ d') : cIdx d ≤ cIdx d' := by
  unfold cIdx; have := Nat.size_le_size h; omega

theorem cPow_mono {b b' K : ℕ} (hb : b ≤ b') : cPow b K ≤ cPow b' K := by
  unfold cPow
  have h1 : Zof 3 (2 ^ (3 * b)) ≤ Zof 3 (2 ^ (3 * b')) :=
    Zof_mono le_rfl (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 := cU_mono2 h1 hb
  gcongr

theorem cGrid_mono {L K P s s' : ℕ} (hs : s ≤ s') : cGrid L K P s ≤ cGrid L K P s' := by
  unfold cGrid
  have := Nat.size_le_size hs
  gcongr

theorem childCost_mono {k k' s s' K L P t t' e e' : ℕ} (hk : k ≤ k') (hs : s ≤ s') (ht : t ≤ t')
    (he : e ≤ e') : childCost k s K L P t e ≤ childCost k' s' K L P t' e' := by
  unfold childCost
  have hpb : phaseBits s K t ≤ phaseBits s' K t' := by
    unfold phaseBits; have := Nat.clog_mono_right 2 hs; omega
  have hsb : stepBits k s t ≤ stepBits k' s' t' := by
    unfold stepBits; have := Nat.clog_mono_right 2 (show k + s ≤ k' + s' by omega); omega
  have hsi : stepIters t ≤ stepIters t' := by unfold stepIters; omega
  have h1 := cHA_mono hpb
  have h2 := cPow_mono (K := K) hpb
  have h3 := cGrid_mono (L := L) (K := K) (P := P) hs
  have h4 : Zof (16 * (k + s) ^ 2) (2 ^ e * 2 ^ phaseBits s K t * 2 ^ stepBits k s t) ≤
      Zof (16 * (k' + s') ^ 2) (2 ^ e' * 2 ^ phaseBits s' K t' * 2 ^ stepBits k' s' t') := by
    apply Zof_mono
    · gcongr
    · gcongr
  have h5 := cU_mono2 h4 hsb
  gcongr

theorem rowMag_mono2 {s s' MX MX' : ℕ} (hs : s ≤ s') (hM : MX ≤ MX') (L : ℕ) :
    rowMag s MX L ≤ rowMag s' MX' L := by
  unfold rowMag; gcongr

theorem colZ_mono {s s' b DZ DX DX' DC DC' MX MX' MC L : ℕ} (hs : s ≤ s') (hDX : DX ≤ DX')
    (hDC : DC ≤ DC') (hM : MX ≤ MX') :
    colZ s b DZ DX DC MX MC L ≤ colZ s' b DZ DX' DC' MX' MC L := by
  unfold colZ
  apply Zof_mono
  · have := rowMag_mono2 hs hM L
    gcongr
  · gcongr

/-- The bound of the counted numerical work of one column record. -/
def colNumB (k s bR bZ K P L E : ℕ) : ℕ :=
  K * cHA bZ + s * (cPow bZ K + cGrid L K P s) +
    2 * s * s * s * cU (Zof (2 * (s + 1)) (2 ^ E * 2 ^ bZ)) 0 +
    L * ((2 * s * s + s + 2 * s * k + k) *
      cU (colZ s bR (2 ^ bZ) (2 ^ E * 2 ^ bZ) (2 ^ E) (2 * s) 2 L) bR)

theorem colNumB_mono {k k' s s' bR bZ K P L E E' : ℕ} (hk : k ≤ k') (hs : s ≤ s') (hE : E ≤ E') :
    colNumB k s bR bZ K P L E ≤ colNumB k' s' bR bZ K P L E' := by
  unfold colNumB
  have h1 := cGrid_mono (L := L) (K := K) (P := P) hs
  have h2 : Zof (2 * (s + 1)) (2 ^ E * 2 ^ bZ) ≤ Zof (2 * (s' + 1)) (2 ^ E' * 2 ^ bZ) :=
    Zof_mono (by omega) (by gcongr)
  have h3 := cU_mono2 (b := 0) (b' := 0) h2 le_rfl
  have h4 : colZ s bR (2 ^ bZ) (2 ^ E * 2 ^ bZ) (2 ^ E) (2 * s) 2 L ≤
      colZ s' bR (2 ^ bZ) (2 ^ E' * 2 ^ bZ) (2 ^ E') (2 * s') 2 L :=
    colZ_mono hs (by gcongr) (Nat.pow_le_pow_right (by norm_num) hE) (by omega)
  have h5 := cU_mono2 (b := bR) (b' := bR) h4 le_rfl
  gcongr

/-- The entries of a supplied matrix within `1/16` of a unitary, with its rows permuted. -/
theorem permRows_entry_bd {k s : ℕ} (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s)) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hU : U ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16)
    {E : ℕ} (hV : ∀ x y, DenC (2 ^ E) (V' x y)) :
    ∀ x y, Bd (2 ^ E) (17 / 16) (permRowsQ π V' x y) := by
  have hWu : permMat π⁻¹ * U ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ :=
    Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hU
  have hWe : ‖cm (permRowsQ π V') - permMat π⁻¹ * U‖ ≤ e := by
    rw [cm_permRowsQ, ← Matrix.mul_sub]
    exact norm_mul_le_of_norm_le_one
      (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) hUe
  have hWn : ‖cm (permRowsQ π V')‖ ≤ 17 / 16 := by
    have := norm_sub_norm_le (cm (permRowsQ π V')) (permMat π⁻¹ * U)
    have := norm_le_one_of_mem_unitaryGroup hWu
    linarith
  exact fun x y => ⟨hV (π x) y, (norm_apply_le_norm (cm (permRowsQ π V')) x y).trans hWn⟩

/-- **The cost of the numerical work of one column record.** -/
theorem colNumC_cost {k s bR bZ K P L E : ℕ} (hbZ : 9 ≤ bZ)
    (hK : (4 : ℝ) ^ K * (30 * (1 / 2) ^ bZ) ≤ 1 / 8)
    {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} (hV : ∀ x y, Bd (2 ^ E) (17 / 16) (Vq x y))
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) :
    colNumC bR bZ K P L Vq x z ≤ colNumB k s bR bZ K P L E := by
  rcases x with (b | i) | l
  · exact Nat.zero_le _
  swap
  · exact Nat.zero_le _
  simp only [colNumC]
  have hP := phaseQC_cost (s := s) (L := L) hbZ hK P z
  have hZb := phaseQ_entry_bd (s := s) (L := L) hbZ hK P z
  rw [← phaseQC_val bZ K P z] at hZb
  set Zt := (phaseQC (s := s) bZ K P z).val with hZt
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h22 : ∀ a c, Bd (2 ^ E) (17 / 16) (Vq.toBlocks₂₂ a c) := fun a c => hV _ _
  have h21 : ∀ a c, Bd (2 ^ E) (17 / 16) ((QArr.ofMat Vq.toBlocks₂₁).get a c) := fun a c => by
    rw [QArr.get_ofMat]; exact hV _ _
  have hMm1 : (17 / 16 : ℝ) ≤ ((2 * (s + 1) : ℕ) : ℝ) := by push_cast; linarith
  have hMm2 : (9 / 8 : ℝ) ≤ ((2 * (s + 1) : ℕ) : ℝ) := by push_cast; linarith
  have hMm3 : (s : ℝ) * (17 / 16 * (9 / 8)) ≤ ((2 * (s + 1) : ℕ) : ℝ) := by push_cast; linarith
  have c1 := mulRC_cost (b := 0) (Dm := 2 ^ E * 2 ^ bZ) dvd_rfl (Dvd.intro _ rfl)
    (Dvd.intro_left _ rfl) (by positivity) (by norm_num) (by norm_num) hMm1 hMm2 hMm3 h22 hZb
  have hX : ∀ a c, Bd (2 ^ E * 2 ^ bZ) ((2 * s : ℕ) : ℝ)
      ((QArr.ofMat (mulRC Vq.toBlocks₂₂ Zt.get).val).get a c) := fun a c => by
    rw [QArr.get_ofMat, mulRC_val]
    refine (Bd.rectMul h22 hZb a c).mono dvd_rfl ?_
    push_cast; linarith
  have hZ2 : ∀ a c, Bd (2 ^ bZ) 2 (Zt.get a c) := fun a c => (hZb a c).mono dvd_rfl (by norm_num)
  have hC2 : ∀ a c, Bd (2 ^ E) ((2 : ℕ) : ℝ) ((QArr.ofMat Vq.toBlocks₂₁).get a c) := fun a c =>
    (h21 a c).mono dvd_rfl (by norm_num)
  have c2 := colDataC_cost (b := bR) (L := L) hZ2 hX hC2 (by positivity) (by positivity)
    (by positivity) i
  unfold colNumB
  omega

end Exec

/-! ### The counted path of one oracle bit -/

namespace Exec

/-- The enumeration steps of the stage registers, the tags and the labels. -/
theorem dsteps_EncReg (M L s k K₁ K₂ Q : ℕ) [NeZero M] :
    CEnum.dsteps (EncReg M L s (Fin k) (WcT K₁ K₂ Q) (Scr K₁ K₂ Q)) =
      2 * L + 8 * K₁ + 4 * K₂ + 34 := by
  simp only [CEnum.dsteps]; ring

theorem dsteps_TReg (d L K₁ K₂ Q : ℕ) : CEnum.dsteps (TReg d L K₁ K₂ Q) = 4 * K₁ + 2 * K₂ + 18 := by
  simp only [CEnum.dsteps]; ring

theorem dsteps_TgR (L s k : ℕ) : CEnum.dsteps (TgR L s (Fin k)) = 4 := rfl
theorem dsteps_TgC (L k : ℕ) : CEnum.dsteps (TgC L (Fin k)) = 5 := rfl
theorem dsteps_RecT (Q B : ℕ) [NeZero B] : CEnum.dsteps (RecT Q B) = 4 := rfl
theorem dsteps_colLab (L k : ℕ) : CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit) = 4 := rfl
theorem dsteps_termCode (d : ℕ) : CEnum.dsteps (Fin d × Bool) = 3 := rfl
theorem dsteps_termLab (d : ℕ) : CEnum.dsteps (Fin d ⊕ Unit) = 2 := rfl
theorem dsteps_tag (J : ℕ) : CEnum.dsteps (Fin (J + 1) × Fin 8) = 2 := rfl

/-! ### The number of a binary word, divide and conquer -/

/-- **The number of the bits `w lo, …, w (lo + m - 1)`** (little endian), divide and conquer: the
number of the low `a = ⌊m/2⌋` bits plus `2^a` times the number of the high bits. Each split costs
one product by the constant `2^a` and one sum, so a word of `m` bits costs `O(m²)` (`bitsNumC_cost`)
instead of the `O(m³)` of Horner's rule (`bitsNatCost`). -/
def bitsNumC (w : ℕ → ℕ) (lo m : ℕ) : Cnt ℕ :=
  if m ≤ 1 then ⟨if m = 0 then 0 else w lo, 0⟩
  else
    let r₁ := bitsNumC w lo (m / 2)
    let r₂ := bitsNumC w (lo + m / 2) (m - m / 2)
    ⟨r₁.val + 2 ^ (m / 2) * r₂.val,
      r₁.cost + r₂.cost + cN (2 ^ (m / 2)) r₂.val + cN r₁.val (2 ^ (m / 2) * r₂.val)⟩
termination_by m
decreasing_by all_goals omega

/-- The divide-and-conquer number is the number of the bits. -/
theorem bitsNumC_val (w : ℕ → ℕ) (m : ℕ) :
    ∀ lo, (bitsNumC w lo m).val = ∑ i ∈ Finset.range m, w (lo + i) * 2 ^ i := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro lo
    rw [bitsNumC]
    by_cases h : m ≤ 1
    · simp only [h, ↓reduceIte, Cnt.val_mk]
      by_cases h0 : m = 0
      · subst h0; simp
      · have h1 : m = 1 := by omega
        subst h1; simp
    · simp only [h, ↓reduceIte, Cnt.val_mk]
      rw [ih (m / 2) (by omega), ih (m - m / 2) (by omega)]
      have e : m = m / 2 + (m - m / 2) := by omega
      conv_rhs => rw [e, Finset.sum_range_add]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show lo + (m / 2 + i) = lo + m / 2 + i by omega, pow_add]
      ring

theorem sum_two_pow_lt (m : ℕ) : ∑ i ∈ Finset.range m, 2 ^ i < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- The number of `m` bits is below `2^m`. -/
theorem bitsNumC_lt (w : ℕ → ℕ) (hw : ∀ i, w i ≤ 1) (m lo : ℕ) : (bitsNumC w lo m).val < 2 ^ m := by
  rw [bitsNumC_val]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) (sum_two_pow_lt m)
  calc w (lo + i) * 2 ^ i ≤ 1 * 2 ^ i := Nat.mul_le_mul_right _ (hw _)
    _ = 2 ^ i := one_mul _

theorem bitsNum_key (m : ℕ) (hm : 2 ≤ m) :
    512 * (m / 2) ^ 2 + 512 * (m - m / 2) ^ 2 + 4 * (m + 2) ^ 2 + 4 * (m / 2 + m + 1) ^ 2 ≤
      512 * m ^ 2 := by
  obtain ⟨a, b, hab, hm', ha⟩ : ∃ a b, m / 2 = a ∧ m - m / 2 = b ∧ (b = a ∨ b = a + 1) :=
    ⟨_, _, rfl, rfl, by omega⟩
  have hm2 : m = a + b := by omega
  have ha1 : 1 ≤ a := by omega
  rw [hm', hab]
  subst hm2
  rcases ha with rfl | rfl <;> nlinarith

/-- **A word of `m` bits costs at most `512 m²`.** -/
theorem bitsNumC_cost (w : ℕ → ℕ) (hw : ∀ i, w i ≤ 1) (m : ℕ) :
    ∀ lo, (bitsNumC w lo m).cost ≤ 512 * m ^ 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro lo
    rw [bitsNumC]
    by_cases h : m ≤ 1
    · simp only [h, ↓reduceIte, Cnt.cost_mk]; exact Nat.zero_le _
    · simp only [h, ↓reduceIte, Cnt.cost_mk]
      have h1 := ih (m / 2) (by omega) lo
      have h2 := ih (m - m / 2) (by omega) (lo + m / 2)
      have v1 := bitsNumC_lt w hw (m / 2) lo
      have v2 := bitsNumC_lt w hw (m - m / 2) (lo + m / 2)
      have s1 : (bitsNumC w lo (m / 2)).val.size ≤ m / 2 := Nat.size_le.2 v1
      have s2 : (bitsNumC w (lo + m / 2) (m - m / 2)).val.size ≤ m - m / 2 := Nat.size_le.2 v2
      have s3 : (2 ^ (m / 2) * (bitsNumC w (lo + m / 2) (m - m / 2)).val).size ≤ m := by
        apply Nat.size_le.2
        calc 2 ^ (m / 2) * (bitsNumC w (lo + m / 2) (m - m / 2)).val <
            2 ^ (m / 2) * 2 ^ (m - m / 2) := Nat.mul_lt_mul_of_pos_left v2 (by positivity)
          _ = 2 ^ m := by rw [← pow_add]; congr 1; omega
      have s4 : (2 ^ (m / 2)).size = m / 2 + 1 := size_two_pow _
      have k1 : (2 ^ (m / 2)).size + (bitsNumC w (lo + m / 2) (m - m / 2)).val.size + 1 ≤ m + 2 := by
        omega
      have k2 : (bitsNumC w lo (m / 2)).val.size +
          (2 ^ (m / 2) * (bitsNumC w (lo + m / 2) (m - m / 2)).val).size + 1 ≤ m / 2 + m + 1 := by
        omega
      have k1' := Nat.pow_le_pow_left k1 2
      have k2' := Nat.pow_le_pow_left k2 2
      have key := bitsNum_key m (by omega)
      unfold cN
      omega

end Exec

namespace Prm

variable (n p : ℕ)

/-- The top size parameter of all den exponents along a path. -/
def Emax : ℕ := inExp n p + Dτ n p + 5 * J n + n + 10

/-- The default row of the row selection at level `i + 1`. -/
def dfltRow (i : ℕ) : Fin (dimR (d₀ n) (s n) i) ⊕ Fin (s n (i + 1)) :=
  Sum.inl ⟨0, dimR_pos (s n) (ok n p).hd0 i⟩

/-- The counted numerical work of a record word of kind `t.2` at the register `y`: the column
numerics for the column kinds (`V` for kinds `0, 1`, `V†` for kinds `4, 5`), nothing otherwise. -/
def recNum {k s' : ℕ} (W : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s')) (t : Fin (J n + 1) × Fin 8)
    (x : (Fin k ⊕ Fin s') ⊕ Fin (L n p)) (z : Grid (2 ^ KM n p) (L n p)) : ℕ :=
  if t.2 = 0 ∨ t.2 = 1 then colNumC (bR n p) (bZ n p) (KM n p) (P n p) (L n p) (permRowsQ π W) x z
  else if t.2 = 4 ∨ t.2 = 5 then
    colNumC (bR n p) (bZ n p) (KM n p) (P n p) (L n p) (permRowsQ π W)ᴴ x z
  else 0


/-- The cost of a test of the tag `t` against a fixed tag. -/
def tagCost (t : Fin (J n + 1) × Fin 8) : ℕ := cN t.1 (J n + 1) + cN t.2 8

/-- **The counted record word of level `i + 1`** for the kind `t.2`, selected by the value of the
kind: the column words of `V` (kinds `0, 1`) and of `V†` (kinds `4, 5`), the row words (kinds
`2, 3`) and the words of the permutation and its inverse (kinds `6, 7`). -/
def recWordC {k s' : ℕ} [NeZero k] (W : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s')) (t : Fin (J n + 1) × Fin 8)
    (y : EncReg (M n p) (L n p) s' (Fin k) (WcT (K₁ n p) (K₂ n p) (Q n p))
      (Scr (K₁ n p) (K₂ n p) (Q n p))) : Cnt (Fin (K₁ n p + K₂ n p) → ZMod 2) :=
  let w : Cnt (Fin (K₁ n p + K₂ n p) → ZMod 2) :=
    if t.2 = 0 then colWord₁C (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p)
      (K₁ n p) (K₂ n p) (B n p) (permRowsQ π W) y.1 y.2.1.1.1
      (codeColC (L := L n p) (K₁ := K₁ n p) (0 : Fin k)) (lgC 0) y.2.1.2.2.2
    else if t.2 = 1 then colWord₂C (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p)
      (K₁ n p) (K₂ n p) (B n p) (permRowsQ π W) y.1 y.2.1.1.1
      (decColC (L := L n p) (K₁ := K₁ n p) (0 : Fin k)) y.2.1.2.2.1.1
    else if t.2 = 2 then rowWord₁C (s := s') (P n p) (K₁ n p) (K₂ n p) (Q n p) (B n p) (0 : Fin k)
      y.2.1.1 y.2.2.1.2
    else if t.2 = 3 then rowWord₂C (s := s') (P n p) (K₁ n p) (K₂ n p) (Q n p) (B n p) (0 : Fin k)
      y.2.1.1 y.2.2.1.1.1
    else if t.2 = 4 then colWord₁C (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p)
      (K₁ n p) (K₂ n p) (B n p) (permRowsQ π W)ᴴ y.1 y.2.1.1.1
      (codeColC (L := L n p) (K₁ := K₁ n p) (0 : Fin k)) (lgC 0) y.2.1.2.2.2
    else if t.2 = 5 then colWord₂C (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p)
      (K₁ n p) (K₂ n p) (B n p) (permRowsQ π W)ᴴ y.1 y.2.1.1.1
      (decColC (L := L n p) (K₁ := K₁ n p) (0 : Fin k)) y.2.1.2.2.1.1
    else if t.2 = 6 then permWordC (L := L n p) (K₁ n p) (K₂ n p) π false y.1
    else permWordC (L := L n p) (K₁ n p) (K₂ n p) π true y.1
  ⟨w.val, cN t.2 8 + w.cost⟩

/-- **The counted record word is the stage word** at a tag of level `i + 1`. -/
theorem recWordC_val {i k s' : ℕ} [NeZero k] (W : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s')) (t : Fin (J n + 1) × Fin 8)
    (ht : t.1 = Fin.ofNat (J n + 1) (i + 1))
    (y : EncReg (M n p) (L n p) s' (Fin k) (WcT (K₁ n p) (K₂ n p) (Q n p))
      (Scr (K₁ n p) (K₂ n p) (Q n p)))
    (Gch : Grid (M n p) (L n p) → Fin (J n + 1) × Fin 8 → Unit → Fin (K₁ n p + K₂ n p) → ZMod 2) :
    (recWordC n p W π t y).val =
      stageWordR (CW := Unit) (Q := Q n p) (B n p) (tgAt (J n) i) (0 : Fin k)
        (fun x z => colRecsQ (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p)
          (permRowsQ π W) x z)
        (fun x z => colRecsQ (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p)
          (permRowsQ π W)ᴴ x z)
        (fun t => rowRecsQ (s := s') (P n p) (Q n p) t) π Gch t (y, ()) := by
  obtain ⟨t1, t2⟩ := t
  simp only at ht
  subst ht
  have key : ∀ j : Fin 8, ((Fin.ofNat (J n + 1) (i + 1), t2) = tgAt (J n) i j) ↔ t2 = j :=
    fun j => by simp [tgAt]
  simp only [recWordC, stageWordR, key, Cnt.val_mk]
  split_ifs
  · exact colWord₁C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _ _
  · exact colWord₂C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _
  · exact rowWord₁C_val _ _ _ _ _ _ _ _
  · exact rowWord₂C_val _ _ _ _ _ _ _ _
  · exact colWord₁C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _ _
  · exact colWord₂C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _
  · rfl
  · rfl
  · exfalso; fin_cases t2 <;> simp_all

/-- **The counted path of one word**: at level `0` the decoding of the terminal register and the
terminal word; at level `i + 1` the row selection, the permutation, the decoding of the register
number and the test of the level of the tag, then either the record word of this level or the
child matrix at the decoded grid point followed by the path of level `i` at the child's register
number. The value is the word of the evaluator (`pathC_val`). -/
def pathC : (i : ℕ) → Matrix (Fin (dimR (d₀ n) (s n) i)) (Fin (dimR (d₀ n) (s n) i)) QC →
    Fin (J n + 1) × Fin 8 → ℕ → Cnt (Fin (K₁ n p + K₂ n p) → ZMod 2)
  | 0, Uq, t, v =>
    haveI : NeZero (dimR (d₀ n) (s n) 0) := ⟨by have := dimR_pos (s n) (ok n p).hd0 0; omega⟩
    if h : v < Enum.card (TReg (d₀ n) (L n p) (K₁ n p) (K₂ n p) (Q n p)) then
      let w := termWordC (L := L n p) (K₁ n p) (K₂ n p) (Q n p) (B n p) (prec n p) (bB n p) Uq
        ((0 : Fin (J n + 1)), (0 : Fin 8)) ((0 : Fin (J n + 1)), (1 : Fin 8)) t
        (Enum.equiv.symm ⟨v, h⟩)
      ⟨w.val, cN v (Enum.card (TReg (d₀ n) (L n p) (K₁ n p) (K₂ n p) (Q n p))) +
        CEnum.dcost (TReg (d₀ n) (L n p) (K₁ n p) (K₂ n p) (Q n p)) v + 2 * tagCost n t + w.cost⟩
    else ⟨0, cN v (Enum.card (TReg (d₀ n) (L n p) (K₁ n p) (K₂ n p) (Q n p)))⟩
  | i + 1, Uq, t, v =>
    haveI : NeZero (dimR (d₀ n) (s n) i) := ⟨by have := dimR_pos (s n) (ok n p).hd0 i; omega⟩
    let W := Uq.submatrix finSumFinEquiv finSumFinEquiv
    let R := execRowsC W (dfltRow n p i)
    let π := Exec.permC R.val
    let cR := cRB (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (d₀ n) (s n) i
    let cE := Enum.card (EncReg (M n p) (L n p) (s n (i + 1)) (Fin (dimR (d₀ n) (s n) i))
        (WcT (K₁ n p) (K₂ n p) (Q n p)) (Scr (K₁ n p) (K₂ n p) (Q n p)))
    let base := R.cost + π.cost + cN v cR + cN (v / cR) cE
    if h : v / cR < cE then
      let y := Enum.equiv.symm ⟨v / cR, h⟩
      let dec := CEnum.dcost (EncReg (M n p) (L n p) (s n (i + 1)) (Fin (dimR (d₀ n) (s n) i))
        (WcT (K₁ n p) (K₂ n p) (Q n p)) (Scr (K₁ n p) (K₂ n p) (Q n p))) (v / cR) +
        cN (i + 1) (J n + 1) + cN t.1 (J n + 1)
      if t.1 = Fin.ofNat (J n + 1) (i + 1) then
        let w := recWordC n p W π.val t y
        ⟨w.val, base + dec + recNum n p W π.val t y.1 y.2.1.1.1 + w.cost⟩
      else
        let C := childQC W π.val (KM n p) (P n p) (Dτ n p + 5 * (i + 1)) y.2.1.1.1
        let r := pathC i C.val.get t (v % cR)
        ⟨r.val, base + dec + cN v cR + C.cost + r.cost⟩
    else ⟨0, base⟩

/-- **The counted path computes the word of the evaluator.** -/
theorem pathC_val : ∀ (i : ℕ) (Uq : Matrix (Fin (dimR (d₀ n) (s n) i)) (Fin (dimR (d₀ n) (s n) i)) QC)
    (t : Fin (J n + 1) × Fin 8) (v : ℕ),
    (pathC n p i Uq t v).val =
      WB (J n) (P n p) (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (B n p) (d₀ n) (ok n p).hd0 (s n) i
        (qTree (L := L n p) (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p) (Dτ n p)
          (d₀ n) (ok n p).hd0 (s n) i Uq) t v
  | 0, Uq, t, v => by
    have : NeZero (dimR (d₀ n) (s n) 0) := ⟨by have := dimR_pos (s n) (ok n p).hd0 0; omega⟩
    rw [pathC]
    simp only [WB, termWordN, qTree]
    split_ifs with h
    · exact termWordC_val _ _ _ _ _ _ _ _ _ _ _
    · rfl
  | i + 1, Uq, t, v => by
    have : NeZero (dimR (d₀ n) (s n) i) := ⟨by have := dimR_pos (s n) (ok n p).hd0 i; omega⟩
    have hπ : (Exec.permC (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (dfltRow n p i)).val).val = execPerm (Uq.submatrix finSumFinEquiv finSumFinEquiv)
          (Sum.inl ⟨0, dimR_pos (s n) (ok n p).hd0 i⟩) := by
      rw [Exec.permC, Cnt.val_mk, execRowsC_val]; rfl
    rw [pathC]
    dsimp only
    split_ifs with h ht
    · rw [Cnt.val_mk, hπ]
      simp only [WB, stageWordN, h, ↓reduceDIte, qTree, qOut]
      exact recWordC_val n p _ _ t ht _ _
    · rw [Cnt.val_mk, pathC_val i]
      simp only [hπ]
      have hne : ∀ k, t ≠ tgAt (J n) i k := fun k hk => ht (by rw [hk]; rfl)
      simp only [WB, stageWordN, h, ↓reduceDIte, stageWordR, hne, ite_false, qTree]
      exact congrArg (fun C : QArr (dimR (d₀ n) (s n) i) (dimR (d₀ n) (s n) i) =>
        WB (J n) (P n p) (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (B n p) (d₀ n) (ok n p).hd0 (s n) i
          (qTree (L := L n p) (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p) (Dτ n p)
            (d₀ n) (ok n p).hd0 (s n) i C.get) t
          (v % cRB (M n p) (L n p) (K₁ n p) (K₂ n p) (Q n p) (d₀ n) (s n) i))
        (childQC_val _ _ _ _ _ _)
    · simp only [WB, stageWordN, h, ↓reduceDIte]

/-- **The counted number of the address bits** of the tag and the register number, divide and
conquer (`Exec.bitsNumC`). -/
def addrNumC (a : Fin (width n p) → ZMod 2) : Cnt ℕ :=
  bitsNumC (fun i => if h : i < addrW (J n) (2 ^ n) (cRTop n p) then
    (a (Fin.natAdd (K₁ n p + K₂ n p) ⟨i, h⟩)).val else 0) 0 (addrW (J n) (2 ^ n) (cRTop n p))

theorem addrNumC_val (a : Fin (width n p) → ZMod 2) :
    (addrNumC n p a).val = bitsNat fun i : Fin (addrW (J n) (2 ^ n) (cRTop n p)) =>
      a (Fin.natAdd (K₁ n p + K₂ n p) i) := by
  rw [addrNumC, bitsNumC_val, bitsNat_eq_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Nat.zero_add, i.2, ↓reduceDIte, Fin.eta]

/-- The address of `A` bits costs at most `512 A²`. -/
theorem addrNumC_cost (a : Fin (width n p) → ZMod 2) :
    (addrNumC n p a).cost ≤ 512 * addrW (J n) (2 ^ n) (cRTop n p) ^ 2 := by
  refine bitsNumC_cost _ (fun i => ?_) _ _
  split_ifs
  · exact Nat.lt_succ_iff.1 (ZMod.val_lt _)
  · exact Nat.zero_le _

/-- **The counted oracle bit**: the number of the address bits (divide and conquer, `addrNumC`),
the product `2^n c_R`, the division into the tag and the register number, the decoding of the tag,
the counted path of the word at the top level, and the parity with the mask. -/
def oracleBitC (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (width n p) → ZMod 2) : Cnt (ZMod 2) :=
  let vC := addrNumC n p a
  let v := vC.val
  let top := vC.cost + cN (2 ^ n) (cRTop n p) +
    cN v (2 ^ n * cRTop n p) + cN (J n + 1) 8 + cN (v / (2 ^ n * cRTop n p)) ((J n + 1) * 8)
  if h : v / (2 ^ n * cRTop n p) < (J n + 1) * 8 then
    let r := pathC n p (J n) (toTopQ n (inQC n p Uin))
      (Enum.equiv.symm ⟨v / (2 ^ n * cRTop n p), h⟩) (v % cRTop n p)
    ⟨dot r.val fun i : Fin (K₁ n p + K₂ n p) => a (Fin.castAdd _ i),
      top + CEnum.dcost (Fin (J n + 1) × Fin 8) (v / (2 ^ n * cRTop n p)) + cN v (cRTop n p) +
        r.cost + 2 * (K₁ n p + K₂ n p) * cN 1 1⟩
  else ⟨0, top⟩

/-- **The counted oracle bit is the oracle bit.** -/
theorem oracleBitC_val (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (width n p) → ZMod 2) : (oracleBitC n p Uin a).val = oracleBit n p Uin a := by
  unfold oracleBitC oracleBit oracleOut oracleN WTop qEval
  dsimp only
  rw [addrNumC_val]
  split_ifs with h
  · rw [Cnt.val_mk, pathC_val]
  · exact Cnt.val_mk _ _

/-- The bound of one row selection on `d` rows with denominators `2^E` (`Exec.execRowsC_cost`). -/
def rowB (d E : ℕ) : ℕ := 2 ^ 29 * d ^ 4 * (Nat.clog 2 d + 1) * (Nat.clog 2 d + E + 6) ^ 2

theorem rowB_mono {d d' E E' : ℕ} (hd : d ≤ d') (hE : E ≤ E') : rowB d E ≤ rowB d' E' := by
  unfold rowB
  have := Nat.clog_mono_right 2 hd
  gcongr

theorem angCost_mono {prec b D M M' : ℕ} (hM : M ≤ M') : angCost prec b D M ≤ angCost prec b D M' := by
  unfold angCost cBis
  have h1 : Zof (M * 2 ^ b) (D * 2 ^ (prec * b)) ≤ Zof (M' * 2 ^ b) (D * 2 ^ (prec * b)) :=
    Zof_mono (by gcongr) le_rfl
  have h2 := cU_mono2 (b := 0) (b' := 0) h1 le_rfl
  gcongr

theorem childQ_den {k s' L : ℕ} (V' : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s')) (K P t : ℕ) (z : Grid (2 ^ K) L) (a b : Fin k) :
    DenC (2 ^ stepBits k s' t) ((childQ V' π K P t z).get a b) := by
  simp only [childQ, feedbackQ, QArr.get_ofMat, rndM]
  exact DenC.rnd _ _

/-- **One reduction step of the path**: the counted row permutation makes the exact block
contract, and the counted child at any phase point is within `16 τ + 2^{-t}` of a unitary, with
denominators `2^{stepBits}`. -/
theorem child_step {k s' L : ℕ} (W : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC)
    (dflt : Fin k ⊕ Fin s') (h256 : 256 ≤ k + s') (hs : s' = (k + s') / 128)
    {U' : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') ℂ} (hU' : U' ∈ unitaryGroup (Fin k ⊕ Fin s') ℂ)
    {τ : ℝ} (hUe : ‖cm W - U'‖ ≤ τ) (hτ1 : τ ≤ 1 / 16) (K P t : ℕ) (z : Grid (2 ^ K) L) :
    ‖blkD (permMat (permOfList (execRowsC W dflt).val)⁻¹ * U')‖ ≤ 1 / 2 ∧
    ∃ Uc ∈ unitaryGroup (Fin k) ℂ,
      ‖cm (childQC W (permOfList (execRowsC W dflt).val) K P t z).val.get - Uc‖ ≤
        16 * τ + (1 / 2) ^ t ∧
      ∀ a b, DenC (2 ^ stepBits k s' t)
        ((childQC W (permOfList (execRowsC W dflt).val) K P t z).val.get a b) := by
  have hπ : permOfList (execRowsC W dflt).val = execPerm W dflt := by rw [execRowsC_val]; rfl
  rw [hπ, childQC_val]
  have hD := execPerm_spec W dflt h256 hs (norm_le_one_of_mem_unitaryGroup hU') hUe hτ1
  refine ⟨hD, _, feedback_mem_unitaryGroup (Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hU')
    (gridPhase_mem_unitaryGroup P z) hD (by norm_num),
    (reduceStep_spec W dflt h256 hs hU' hUe hτ1 K P t z).2, childQ_den _ _ _ _ _ _⟩

/-- The counted numerical work of a record word is bounded by `colNumB`. -/
theorem recNum_le {k s' : ℕ} (W : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s')) {U' : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') ℂ}
    (hU' : U' ∈ unitaryGroup (Fin k ⊕ Fin s') ℂ) {τ : ℝ} (hUe : ‖cm W - U'‖ ≤ τ)
    (hτ1 : τ ≤ 1 / 16) {E : ℕ} (hV : ∀ x y, DenC (2 ^ E) (W x y)) (t : Fin (J n + 1) × Fin 8)
    (x : (Fin k ⊕ Fin s') ⊕ Fin (L n p)) (z : Grid (2 ^ KM n p) (L n p)) :
    recNum n p W π t x z ≤ colNumB k s' (bR n p) (bZ n p) (KM n p) (P n p) (L n p) E := by
  obtain ⟨hbZ9, hbZK⟩ := phase_bits (a := lam n p) (n := n) (K := KM n p) (D := D n p)
  have hb := permRows_entry_bd W π hU' hUe hτ1 hV
  unfold recNum
  split_ifs
  · exact colNumC_cost hbZ9 hbZK hb x z
  · exact colNumC_cost hbZ9 hbZK (fun a b => (hb b a).star) x z
  · exact Nat.zero_le _

end Prm

end LinearQuerySynthesis
