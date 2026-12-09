/-
Copyright (c) 2026. All rights reserved.
-/
import LinearQuerySynthesis.Exec.ChildCost
import LinearQuerySynthesis.Exec.ColRecs

/-!
# The bit cost of the numerical parts of the records

Counted versions of the phase-residue search (`bisect`, `angleFloor`, `angleIdx`) and of the path
rows and path outputs of the column records (`pathRow`, `pathOut`), with their values and their
bit costs in the cost model of `Exec.RowCost`.

* `angleIdxC_cost`: the residue at resolution `2^b` of an entry with denominator `D` and norm at
  most `M` costs `O(b² cHA(prec) + b cU(Z))` with `Z = Zof (M 2^b) (D 2^{prec b})`: each of the
  `b - 1` bisection steps recomputes one root of unity and multiplies by its conjugate without
  rounding (so the denominators grow by `2^prec` per step).
* `colDataC_cost`: the path rows `g_0, …, g_{L-1}` (computed once, as a chain) and the `L` path
  outputs of one column record cost `L (2 s² + s + 2 s k + k)` operations on numbers whose
  magnitudes are bounded crudely by `2 (s M_X + 1)^L (s M_C + 1)`.
-/

namespace LinearQuerySynthesis

namespace Exec

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

open Matrix

/-! ### The phase-residue search -/

section Angle

/-- The counted bisection steps (each recomputes its root of unity). -/
def bisectC (prec b : ℕ) : ℕ → QC → Cnt ℕ
  | 0, _ => ⟨0, 0⟩
  | j + 1, w =>
    let r := rootQC prec (b - j)
    let u := w * star r.val
    if 0 ≤ u.im then
      let q := bisectC prec b j u
      ⟨2 ^ j + q.val, r.cost + cMul w (star r.val) + cQ 0 u.im + cIdx (2 ^ b) + q.cost⟩
    else
      let q := bisectC prec b j w
      ⟨q.val, r.cost + cMul w (star r.val) + cQ 0 u.im + q.cost⟩

theorem bisectC_val (prec b : ℕ) : ∀ j w, (bisectC prec b j w).val = bisect prec b j w
  | 0, _ => rfl
  | j + 1, w => by
    simp only [bisectC, bisect, rootQC_val]
    split_ifs <;> simp [bisectC_val prec b j]

/-- The per-step charge bound of the bisection. -/
def cBis (prec b Z : ℕ) : ℕ := b * cHA prec + 2 * cU Z 0 + cIdx (2 ^ b)

theorem cQ_zero_le {x : ℚ} {Z : ℕ} (h : szQ x ≤ Z) : cQ 0 x ≤ cU Z 0 :=
  cQ_le (by rw [szQ_zero]; omega)

/-- **The cost of the bisection**: `j` steps of `cBis`, for an argument with denominator
`D 2^{prec i}` and norm at most `M 2^i` after `i` earlier steps (`i + j ≤ J`). -/
theorem bisectC_cost {prec b Dz Mz : ℕ} (hp : 7 ≤ prec) (hDz : 0 < Dz) (hMz : 2 ≤ Mz) (J : ℕ) :
    ∀ j i (w : QC), i + j ≤ J → Bd (Dz * 2 ^ (prec * i)) (Mz * 2 ^ i) w →
      (bisectC prec b j w).cost ≤
        j * cBis prec b (Zof (Mz * 2 ^ (J + 1)) (Dz * 2 ^ (prec * (J + 1)))) := by
  intro j
  induction j with
  | zero => intro i w _ _; simp [bisectC]
  | succ j ih =>
    intro i w hij hw
    have hDm0 : 0 < Dz * 2 ^ (prec * (J + 1)) := by positivity
    have hr := rootQ_bd hp (b - j)
    have hrs : Bd (2 ^ prec) 2 (star (rootQC prec (b - j)).val) := by
      rw [rootQC_val]; exact hr.star
    have hu : Bd (Dz * 2 ^ (prec * (i + 1))) (Mz * 2 ^ (i + 1))
        (w * star (rootQC prec (b - j)).val) := by
      have := hw.mul hrs
      refine this.mono ⟨1, by rw [mul_one, mul_add, mul_one, pow_add]; ring⟩ (le_of_eq ?_)
      ring
    have dvd1 : Dz * 2 ^ (prec * i) ∣ Dz * 2 ^ (prec * (J + 1)) :=
      Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left _ (by omega)))
    have dvd2 : 2 ^ prec ∣ Dz * 2 ^ (prec * (J + 1)) :=
      Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by nlinarith)) _
    have dvd3 : Dz * 2 ^ (prec * (i + 1)) ∣ Dz * 2 ^ (prec * (J + 1)) :=
      Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left _ (by omega)))
    have hM1 : ((Mz * 2 ^ i : ℕ) : ℝ) ≤ ((Mz * 2 ^ (J + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hM2 : (2 : ℝ) ≤ ((Mz * 2 ^ (J + 1) : ℕ) : ℝ) := by
      have : 2 ≤ Mz * 2 ^ (J + 1) := le_trans hMz (Nat.le_mul_of_pos_right _ (by positivity))
      exact_mod_cast this
    have hM3 : ((Mz * 2 ^ (i + 1) : ℕ) : ℝ) ≤ ((Mz * 2 ^ (J + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hw' : Bd (Dz * 2 ^ (prec * i)) ((Mz * 2 ^ i : ℕ) : ℝ) w := by
      refine hw.mono dvd_rfl (le_of_eq ?_); push_cast; ring
    have hu' : Bd (Dz * 2 ^ (prec * (i + 1))) ((Mz * 2 ^ (i + 1) : ℕ) : ℝ)
        (w * star (rootQC prec (b - j)).val) := by
      refine hu.mono dvd_rfl (le_of_eq ?_); push_cast; ring
    have z1 := hw'.sz dvd1 hDm0 hM1
    have z2 := hrs.sz dvd2 hDm0 hM2
    have z3 := hu'.sz dvd3 hDm0 hM3
    have k1 := cMul_le (b := 0) z1 z2
    have k2 : cQ 0 (w * star (rootQC prec (b - j)).val).im ≤
        cU (Zof (Mz * 2 ^ (J + 1)) (Dz * 2 ^ (prec * (J + 1)))) 0 := by
      refine cQ_zero_le ?_
      have : szQ (w * star (rootQC prec (b - j)).val).im ≤
          szC (w * star (rootQC prec (b - j)).val) := by unfold szC; omega
      omega
    have k3 := (rootQC_cost hp (b - j)).trans
      (Nat.mul_le_mul_right (cHA prec) (Nat.sub_le b j))
    have e : (j + 1) * cBis prec b (Zof (Mz * 2 ^ (J + 1)) (Dz * 2 ^ (prec * (J + 1)))) =
        j * cBis prec b (Zof (Mz * 2 ^ (J + 1)) (Dz * 2 ^ (prec * (J + 1)))) +
          cBis prec b (Zof (Mz * 2 ^ (J + 1)) (Dz * 2 ^ (prec * (J + 1)))) := Nat.add_one_mul _ _
    unfold cBis at e ⊢
    simp only [bisectC]
    split_ifs
    · have := ih (i + 1) _ (by omega) hu
      unfold cBis at this
      show (rootQC prec (b - j)).cost + cMul w (star (rootQC prec (b - j)).val) +
        cQ 0 (w * star (rootQC prec (b - j)).val).im + cIdx (2 ^ b) +
        (bisectC prec b j (w * star (rootQC prec (b - j)).val)).cost ≤ _
      rw [e]; omega
    · have := ih i w (by omega) hw
      unfold cBis at this
      show (rootQC prec (b - j)).cost + cMul w (star (rootQC prec (b - j)).val) +
        cQ 0 (w * star (rootQC prec (b - j)).val).im + (bisectC prec b j w).cost ≤ _
      rw [e]; omega

/-- The charge of the quadrant: six sign tests. -/
def cQuad (z : QC) : ℕ := 6 * cQ z.re z.im

/-- The counted floor residue. -/
def angleFloorC (prec b : ℕ) (z : QC) : Cnt ℕ :=
  let r := bisectC prec b (b - 2) (rotQuad (quadrant z) z)
  ⟨quadrant z * 2 ^ (b - 2) + r.val, cQuad z + r.cost + 2 * cIdx (2 ^ (b + 2))⟩

/-- The counted phase residue. -/
def angleIdxC (prec b : ℕ) (z : QC) : Cnt ℕ :=
  let f := angleFloorC prec (b + 1) z
  ⟨((f.val + 1) / 2) % 2 ^ b, f.cost + 3 * cIdx (2 ^ (b + 3))⟩

theorem angleIdxC_val (prec b : ℕ) (z : QC) : (angleIdxC prec b z).val = angleIdx prec b z := by
  simp only [angleIdxC, angleFloorC, angleIdx, angleFloor, bisectC_val]

theorem bd_rotNegI {D : ℕ} {M : ℝ} {z : QC} (h : Bd D M z) : Bd D M (rotNegI z) :=
  ⟨⟨h.1.2, by simpa [Exec.rotNegI] using h.1.1⟩, by
    rw [toC_rotNegI, norm_mul, norm_neg, Complex.norm_I, mul_one]; exact h.2⟩

theorem bd_rotQuad {D : ℕ} {M : ℝ} : ∀ (q : ℕ) {z : QC}, Bd D M z → Bd D M (rotQuad q z)
  | 0, _, h => h
  | q + 1, _, h => bd_rotQuad q (bd_rotNegI h)

/-- The cost bound of one phase residue at resolution `2^b`, for an entry with denominator `D`
and norm at most `M`. -/
def angCost (prec b D M : ℕ) : ℕ :=
  6 * cU (Zof (M * 2 ^ b) (D * 2 ^ (prec * b))) 0 +
    b * cBis prec (b + 1) (Zof (M * 2 ^ b) (D * 2 ^ (prec * b))) + 5 * cIdx (2 ^ (b + 3))

/-- **The cost of a phase residue.** -/
theorem angleIdxC_cost {prec b Dz Mz : ℕ} (hp : 7 ≤ prec) (hDz : 0 < Dz) (hMz : 2 ≤ Mz)
    {z : QC} (hz : Bd Dz Mz z) : (angleIdxC prec b z).cost ≤ angCost prec b Dz Mz := by
  have hb := bisectC_cost (b := b + 1) hp hDz hMz (b - 1) (b + 1 - 2) 0
    (rotQuad (quadrant z) z) (by omega) (by
      have := bd_rotQuad (quadrant z) hz
      refine this.mono (by simp) (le_of_eq ?_); simp)
  have hJ : b - 1 + 1 = b ∨ b = 0 := by omega
  set Z := Zof (Mz * 2 ^ b) (Dz * 2 ^ (prec * b)) with hZ
  have hDm : 0 < Dz * 2 ^ (prec * b) := by positivity
  have hzs : szC z ≤ Z := hz.sz (Dvd.intro _ rfl) hDm (by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity))
  have hq : cQuad z ≤ 6 * cU Z 0 := by
    unfold cQuad
    exact Nat.mul_le_mul_left _ (cQ_le (by unfold szC at hzs; omega))
  have hcb : (bisectC prec (b + 1) (b + 1 - 2) (rotQuad (quadrant z) z)).cost ≤
      b * cBis prec (b + 1) Z := by
    rcases hJ with hJ | hJ
    · rw [hJ] at hb
      exact hb.trans (Nat.mul_le_mul_right _ (by omega))
    · subst hJ; simp [bisectC]
  have hi : 2 * cIdx (2 ^ (b + 1 + 2)) ≤ 2 * cIdx (2 ^ (b + 3)) := le_of_eq (by ring_nf)
  simp only [angleIdxC, angleFloorC]
  unfold angCost
  rw [← hZ]
  omega

end Angle

/-! ### The path rows and outputs of the column records -/

section Path

variable {s k : ℕ}

/-- The counted path rows `g_0 = Z̃_{i,:}`, `g_{h+1} = rnd(g_h X)`. -/
def pathRowC (b : ℕ) (Zt X : QArr s s) (i : Fin s) : ℕ → Cnt (QArr 1 s)
  | 0 => ⟨QArr.ofMat (Matrix.of fun _ j => Zt.get i j), 0⟩
  | h + 1 =>
    let g := pathRowC b Zt X i h
    let P := mulRC g.val.get X.get
    let R := rndRC b P.val
    ⟨QArr.ofMat R.val, g.cost + P.cost + R.cost⟩

theorem pathRowC_val (b : ℕ) (Zt X : QArr s s) (i : Fin s) :
    ∀ h, (pathRowC b Zt X i h).val = pathRow b Zt X i h
  | 0 => rfl
  | h + 1 => by
    simp only [pathRowC, pathRow, pathRowC_val b Zt X i h, mulRC_val, rndRC]

/-- The counted path output `rnd(u C)`. -/
def pathOutC (b : ℕ) (u : QArr 1 s) (C : QArr s k) : Cnt (QArr 1 k) :=
  let P := mulRC u.get C.get
  let R := rndRC b P.val
  ⟨QArr.ofMat R.val, P.cost + R.cost⟩

theorem pathOutC_val (b : ℕ) (u : QArr 1 s) (C : QArr s k) :
    (pathOutC b u C).val = pathOut b u C := by
  simp only [pathOutC, pathOut, mulRC_val, rndRC]

/-- **The counted data of one column record**: the chain of path rows up to `g_{L-1}` (computed
once) and the `L` path outputs `rnd(g_{m-1} C)`, `m = 1, …, L`. Its value is the list of the
path outputs. -/
def colDataC (b L : ℕ) (Zt X : QArr s s) (Ct : QArr s k) (i : Fin s) : Cnt (List (QArr 1 k)) :=
  ⟨(List.range L).map fun h => (pathOutC b (pathRowC b Zt X i h).val Ct).val,
    (pathRowC b Zt X i (L - 1)).cost +
      ((List.range L).map fun h => (pathOutC b (pathRowC b Zt X i h).val Ct).cost).sum⟩

theorem colDataC_val (b L : ℕ) (Zt X : QArr s s) (Ct : QArr s k) (i : Fin s) :
    (colDataC b L Zt X Ct i).val = (List.range L).map fun h => colRow b Zt X Ct i (h + 1) := by
  simp only [colDataC, pathOutC_val, pathRowC_val, colRow, Nat.add_sub_cancel]

/-- The crude magnitude bound of the path rows. -/
def rowMag (s MX h : ℕ) : ℕ := 2 * (s * MX + 1) ^ h

theorem pathRow_bd {b DZ DX MX : ℕ} {Zt X : QArr s s} (hZ : ∀ a c, Bd DZ 2 (Zt.get a c))
    (hX : ∀ a c, Bd DX MX (X.get a c)) (i : Fin s) :
    ∀ h, ∀ c, Bd (DZ * 2 ^ b) (rowMag s MX h) ((pathRow b Zt X i h).get 0 c)
  | 0, c => by
    simp only [pathRow, QArr.get_ofMat, Matrix.of_apply]
    refine (hZ i c).mono (Dvd.intro _ rfl) (le_of_eq ?_)
    simp [rowMag]
  | h + 1, c => by
    simp only [pathRow, QArr.get_ofMat]
    have ih := pathRow_bd (b := b) hZ hX i h
    have hp : Bd (DZ * 2 ^ b * DX) (s * (rowMag s MX h * MX)) (((pathRow b Zt X i h).get * X.get) 0 c) := by
      have := Bd.rectMul (fun (a : Fin 1) d => (show a = 0 from Subsingleton.elim _ _) ▸ ih d)
        hX 0 c
      exact this.mono dvd_rfl (le_of_eq (by ring))
    have hr := hp.rnd b
    refine ⟨hr.1.mono (Dvd.intro_left _ rfl), hr.2.trans ?_⟩
    have h2 : 2 * (1 / 2 : ℝ) ^ b ≤ 2 := by
      have : (1 / 2 : ℝ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h1 : (1 : ℝ) ≤ (s * MX + 1 : ℕ) ^ h := one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 _)
    unfold rowMag
    push_cast
    push_cast at h1
    have hs0 : (0 : ℝ) ≤ s * MX := by positivity
    rw [pow_succ]
    nlinarith


/-- The size bound of the numbers of one column record's path computation. -/
def colZ (s b DZ DX DC MX MC L : ℕ) : ℕ :=
  Zof (rowMag s MX L * ((s + 1) * (MX + MC) + 1)) (DZ * 2 ^ b * DX * DC)

theorem rowMag_mono (s MX : ℕ) {h h' : ℕ} (hh : h ≤ h') : rowMag s MX h ≤ rowMag s MX h' :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hh)

theorem rowMag_pos (s MX h : ℕ) : 2 ≤ rowMag s MX h :=
  Nat.le_mul_of_pos_right _ (by positivity)

/-- **The cost of the path rows**: `h` steps of `2 s² + s` operations. -/
theorem pathRowC_cost {b DZ DX DC MX MC L : ℕ} {Zt X : QArr s s}
    (hZ : ∀ a c, Bd DZ 2 (Zt.get a c)) (hX : ∀ a c, Bd DX MX (X.get a c)) (hDZ : 0 < DZ)
    (hDX : 0 < DX) (hDC : 0 < DC) (i : Fin s) :
    ∀ h ≤ L, (pathRowC b Zt X i h).cost ≤
      h * ((2 * s * s + s) * cU (colZ s b DZ DX DC MX MC L) b)
  | 0, _ => by simp [pathRowC]
  | h + 1, hL => by
    have ih := pathRowC_cost (b := b) (L := L) (MC := MC) hZ hX hDZ hDX hDC i h (by omega)
    set Mm := rowMag s MX L * ((s + 1) * (MX + MC) + 1) with hMm
    set Dm := DZ * 2 ^ b * DX * DC with hDm
    have hDm0 : 0 < Dm := by positivity
    have hg : ∀ (a : Fin 1) c, Bd (DZ * 2 ^ b) (rowMag s MX h) ((pathRowC b Zt X i h).val.get a c) := by
      intro a c
      rw [pathRowC_val, show a = 0 from Subsingleton.elim _ _]
      exact pathRow_bd hZ hX i h c
    have hR : rowMag s MX h ≤ rowMag s MX L := rowMag_mono s MX (by omega)
    have hM1 : rowMag s MX h ≤ Mm := hR.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hM2 : MX ≤ Mm := by
      have h1 : MX ≤ (s + 1) * (MX + MC) + 1 := by nlinarith
      exact h1.trans (Nat.le_mul_of_pos_left _ (by have := rowMag_pos s MX L; omega))
    have hM3 : s * (rowMag s MX h * MX) ≤ Mm := by
      have h1 : s * (rowMag s MX h * MX) ≤ rowMag s MX L * ((s + 1) * (MX + MC) + 1) := by
        have : s * MX ≤ (s + 1) * (MX + MC) + 1 := by nlinarith
        calc s * (rowMag s MX h * MX) = rowMag s MX h * (s * MX) := by ring
          _ ≤ rowMag s MX L * ((s + 1) * (MX + MC) + 1) := Nat.mul_le_mul hR this
      exact h1
    have d1 : DZ * 2 ^ b * DX ∣ Dm := Dvd.intro _ rfl
    have d2 : DZ * 2 ^ b ∣ Dm := Dvd.intro (DX * DC) (by rw [hDm]; ring)
    have d3 : DX ∣ Dm := Dvd.intro (DZ * 2 ^ b * DC) (by rw [hDm]; ring)
    have c1 := mulRC_cost (b := b) d1 d2 d3 hDm0 (Mu := (rowMag s MX h : ℝ)) (Mv := (MX : ℝ))
      (by positivity) (by positivity) (by exact_mod_cast hM1) (by exact_mod_cast hM2)
      (by exact_mod_cast hM3) hg hX
    have hP : ∀ (a : Fin 1) c, Bd (DZ * 2 ^ b * DX) (s * (rowMag s MX h * MX))
        ((mulRC (pathRowC b Zt X i h).val.get X.get).val a c) := fun a c => by
      rw [mulRC_val]; exact Bd.rectMul hg hX a c
    have z1 : ∀ (a : Fin 1) c, szC ((mulRC (pathRowC b Zt X i h).val.get X.get).val a c) ≤
        Zof Mm Dm := fun a c => (hP a c).sz d1 hDm0 (by exact_mod_cast hM3)
    have c2 := rndRC_cost (b := b) z1
    simp only [pathRowC]
    have e : (h + 1) * ((2 * s * s + s) * cU (colZ s b DZ DX DC MX MC L) b) =
        h * ((2 * s * s + s) * cU (colZ s b DZ DX DC MX MC L) b) +
          (2 * 1 * s * s * cU (Zof Mm Dm) b + 1 * s * cU (Zof Mm Dm) b) := by
      simp only [colZ, hMm, hDm]; ring
    rw [e]
    omega

/-- **The cost of a path output**: `2 s k + k` operations. -/
theorem pathOutC_cost {b DZ DX DC MX MC L h : ℕ} (hhL : h ≤ L) {u : QArr 1 s} {Ct : QArr s k}
    (hu : ∀ (a : Fin 1) c, Bd (DZ * 2 ^ b) (rowMag s MX h) (u.get a c))
    (hC : ∀ a c, Bd DC MC (Ct.get a c)) (hDZ : 0 < DZ) (hDX : 0 < DX) (hDC : 0 < DC) :
    (pathOutC b u Ct).cost ≤ (2 * s * k + k) * cU (colZ s b DZ DX DC MX MC L) b := by
  set Mm := rowMag s MX L * ((s + 1) * (MX + MC) + 1) with hMm
  set Dm := DZ * 2 ^ b * DX * DC with hDm
  have hDm0 : 0 < Dm := by positivity
  have hR : rowMag s MX h ≤ rowMag s MX L := rowMag_mono s MX hhL
  have hM1 : rowMag s MX h ≤ Mm := hR.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hM2 : MC ≤ Mm := by
    have h1 : MC ≤ (s + 1) * (MX + MC) + 1 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by have := rowMag_pos s MX L; omega))
  have hM3 : s * (rowMag s MX h * MC) ≤ Mm := by
    have : s * MC ≤ (s + 1) * (MX + MC) + 1 := by nlinarith
    calc s * (rowMag s MX h * MC) = rowMag s MX h * (s * MC) := by ring
      _ ≤ Mm := Nat.mul_le_mul hR this
  have d1 : DZ * 2 ^ b * DC ∣ Dm := Dvd.intro DX (by rw [hDm]; ring)
  have d2 : DZ * 2 ^ b ∣ Dm := Dvd.intro (DX * DC) (by rw [hDm]; ring)
  have d3 : DC ∣ Dm := Dvd.intro (DZ * 2 ^ b * DX) (by rw [hDm]; ring)
  have c1 := mulRC_cost (b := b) d1 d2 d3 hDm0 (Mu := (rowMag s MX h : ℝ)) (Mv := (MC : ℝ))
    (by positivity) (by positivity) (by exact_mod_cast hM1) (by exact_mod_cast hM2)
    (by exact_mod_cast hM3) hu hC
  have hP : ∀ (a : Fin 1) c, Bd (DZ * 2 ^ b * DC) (s * (rowMag s MX h * MC))
      ((mulRC u.get Ct.get).val a c) := fun a c => by
    rw [mulRC_val]; exact Bd.rectMul hu hC a c
  have z1 : ∀ (a : Fin 1) c, szC ((mulRC u.get Ct.get).val a c) ≤ Zof Mm Dm := fun a c =>
    (hP a c).sz d1 hDm0 (by exact_mod_cast hM3)
  have c2 := rndRC_cost (b := b) z1
  simp only [pathOutC]
  have e : (2 * s * k + k) * cU (colZ s b DZ DX DC MX MC L) b =
      2 * 1 * k * s * cU (Zof Mm Dm) b + 1 * k * cU (Zof Mm Dm) b := by
    simp only [colZ, hMm, hDm]; ring
  rw [e]
  omega

/-- **The cost of the data of one column record**: `L (2 s² + s + 2 s k + k)` operations. -/
theorem colDataC_cost {b DZ DX DC MX MC L : ℕ} {Zt X : QArr s s} {Ct : QArr s k}
    (hZ : ∀ a c, Bd DZ 2 (Zt.get a c)) (hX : ∀ a c, Bd DX MX (X.get a c))
    (hC : ∀ a c, Bd DC MC (Ct.get a c)) (hDZ : 0 < DZ) (hDX : 0 < DX) (hDC : 0 < DC) (i : Fin s) :
    (colDataC b L Zt X Ct i).cost ≤
      L * ((2 * s * s + s + 2 * s * k + k) * cU (colZ s b DZ DX DC MX MC L) b) := by
  simp only [colDataC]
  have h1 := pathRowC_cost (b := b) (L := L) (MC := MC) hZ hX hDZ hDX hDC i (L - 1) (by omega)
  have h2 := list_sum_map_le (List.range L)
    (fun h => (pathOutC b (pathRowC b Zt X i h).val Ct).cost)
    ((2 * s * k + k) * cU (colZ s b DZ DX DC MX MC L) b) fun h hh => by
      have hh' : h < L := List.mem_range.1 hh
      refine pathOutC_cost (DX := DX) (MX := MX) (L := L) (h := h) hh'.le ?_ hC hDZ hDX hDC
      intro a c
      rw [pathRowC_val, show a = 0 from Subsingleton.elim _ _]
      exact pathRow_bd hZ hX i h c
  rw [List.length_range] at h2
  have h3 : (L - 1) * ((2 * s * s + s) * cU (colZ s b DZ DX DC MX MC L) b) ≤
      L * ((2 * s * s + s) * cU (colZ s b DZ DX DC MX MC L) b) :=
    Nat.mul_le_mul_right _ (Nat.sub_le L 1)
  have e : L * ((2 * s * s + s + 2 * s * k + k) * cU (colZ s b DZ DX DC MX MC L) b) =
      L * ((2 * s * s + s) * cU (colZ s b DZ DX DC MX MC L) b) +
        L * ((2 * s * k + k) * cU (colZ s b DZ DX DC MX MC L) b) := by ring
  rw [e]
  omega

/-- The entries of the path outputs: denominators `2^b`, magnitudes at most `s M_row M_C + 2`. -/
theorem pathOut_bd {b DZ DX DC MX MC h : ℕ} {Zt X : QArr s s} {Ct : QArr s k}
    (hZ : ∀ a c, Bd DZ 2 (Zt.get a c)) (hX : ∀ a c, Bd DX MX (X.get a c))
    (hC : ∀ a c, Bd DC MC (Ct.get a c)) (i : Fin s) (a : Fin k) :
    Bd (2 ^ b) (s * rowMag s MX h * MC + 2)
      ((pathOut b (pathRow b Zt X i h) Ct).get 0 a) := by
  simp only [pathOut, QArr.get_ofMat]
  have hg : ∀ (a : Fin 1) c, Bd (DZ * 2 ^ b) (rowMag s MX h) ((pathRow b Zt X i h).get a c) := by
    intro a' c; rw [show a' = 0 from Subsingleton.elim _ _]; exact pathRow_bd hZ hX i h c
  have hp := Bd.rectMul hg hC 0 a
  have hr := hp.rnd b
  refine ⟨hr.1, hr.2.trans ?_⟩
  have h2 : 2 * (1 / 2 : ℝ) ^ b ≤ 2 := by
    have : (1 / 2 : ℝ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  nlinarith

end Path

end Exec

end LinearQuerySynthesis
