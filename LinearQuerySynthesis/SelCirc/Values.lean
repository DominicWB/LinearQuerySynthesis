/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SelCirc.Cases
import LinearQuerySynthesis.SelCirc.BtPos
import LinearQuerySynthesis.Exec.RowCost

/-!
# The values of the stage program: the barrier matrices and the Neumann inverses

The final values `V` of the stage program (`Par.V`) are a fixed point of its expressions
(`V_at`). This file computes the values of the first blocks of a step, as scaled exact
numerators of the evaluator's Gaussian rationals (`Rep V ix L M`: variable `ix a c p` holds part
`p` of `M_{ac} L`):

* `rep_t`: the Gram matrix of the used rows (scale `D_X²`), from used bits `[row r ∈ 𝓘]` and the
  frame;
* `rep_e`: `E_z = 1 - Q_z` (scale `L = d D_X²`);
* `rep_n`: the `k`-th rounded Neumann doubling of `E_z`, both iterates (scale `2^b`), for
  `1 ≤ k ≤ K`, exactly as `neuDouble`: the first doubling rounds by the constant divisions (exact
  by `eval_divE` within the range of the offsets), the later ones by shifts (`sar_rnd`).

The arithmetic facts used: products of represented matrices (`rep_prod`), rounding of an integer
numerator by a shift (`sar_rnd`, `add_sar_rnd`) or by a constant (`div_rnd`).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace SelC

open SLC SLC.WExp Exec Matrix
open SelC.Par (cmulE prodE dlt gramTerm wTerm)

/-! ### Arithmetic facts -/

/-- The real part, as an additive homomorphism. -/
def reHom : QC →+ ℚ where
  toFun := QC.re
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The imaginary part, as an additive homomorphism. -/
def imHom : QC →+ ℚ where
  toFun := QC.im
  map_zero' := rfl
  map_add' _ _ := rfl

theorem re_finsum {ι : Type*} (t : Finset ι) (f : ι → QC) :
    (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := map_sum reHom f t

theorem im_finsum {ι : Type*} (t : Finset ι) (f : ι → QC) :
    (∑ i ∈ t, f i).im = ∑ i ∈ t, (f i).im := map_sum imHom f t

theorem re_listSum (l : List QC) : l.sum.re = (l.map QC.re).sum := map_list_sum reHom l

theorem im_listSum (l : List QC) : l.sum.im = (l.map QC.im).sum := map_list_sum imHom l

theorem listSum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, listSum_range f n,
      Finset.sum_range_succ]
    simp

theorem sum_getD {α M : Type*} [AddCommMonoid M] (d : α) (g : α → M) :
    ∀ l : List α, (l.map g).sum = ∑ r ∈ Finset.range l.length, g (l.getD r d)
  | [] => by simp
  | x :: xs => by
    rw [List.map_cons, List.sum_cons, sum_getD d g xs, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-- **A sum over the scan positions of the used rows** is the sum over the list of used rows. -/
theorem sum_ind {α M : Type*} [DecidableEq α] [AddCommMonoid M] (rows I : List α) (d : α)
    (hr : rows.Nodup) (hI : I.Nodup) (hsub : ∀ i ∈ I, i ∈ rows) (f : α → M) :
    ∑ r ∈ Finset.range rows.length, (if rows.getD r d ∈ I then f (rows.getD r d) else 0) =
      (I.map f).sum := by
  rw [← sum_getD d (fun i => if i ∈ I then f i else 0) rows, ← List.sum_toFinset _ hr,
    ← List.sum_toFinset _ hI, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨hsub i h, h⟩⟩

theorem rndQ_mul (b : ℕ) (q : ℚ) : rndQ b q * 2 ^ b = ⌊q * 2 ^ b⌋ := by
  unfold rndQ; field_simp

theorem floor_div_nat (y : ℤ) (m : ℕ) : ⌊(y : ℚ) / m⌋ = y / m :=
  Rat.floor_intCast_div_natCast y m

/-- Rounding a numerator of scale `2^{2b}` to scale `2^b` by a shift. -/
theorem sar_rnd {y : ℤ} {q : ℚ} {b : ℕ} (h : (y : ℚ) = q * (2 ^ b * 2 ^ b)) :
    ((y / 2 ^ b : ℤ) : ℚ) = rndQ b q * 2 ^ b := by
  rw [rndQ_mul]
  have h2 := floor_div_nat y (2 ^ b)
  push_cast at h2
  rw [← h2]
  congr 2
  rw [h]
  field_simp

/-- Rounding `t + q` with `t` of scale `2^b` and `q` of scale `2^{2b}`. -/
theorem add_sar_rnd {y z : ℤ} {q t : ℚ} {b : ℕ} (hz : (z : ℚ) = t * 2 ^ b)
    (hy : (y : ℚ) = q * (2 ^ b * 2 ^ b)) :
    ((z + y / 2 ^ b : ℤ) : ℚ) = rndQ b (t + q) * 2 ^ b := by
  have h1 := sar_rnd hy
  rw [rndQ_mul] at h1
  rw [rndQ_mul, show (t + q) * 2 ^ b = (z : ℚ) + q * 2 ^ b by rw [hz]; ring,
    Int.floor_intCast_add]
  push_cast
  rw [h1]

/-- Rounding a numerator of scale `2^b m` to scale `2^b` by a division by the constant `m`. -/
theorem div_rnd {y : ℤ} {q : ℚ} {b m : ℕ} (hm : 0 < m) (h : (y : ℚ) = q * 2 ^ b * m) :
    ((y / (m : ℤ) : ℤ) : ℚ) = rndQ b q * 2 ^ b := by
  rw [rndQ_mul, ← floor_div_nat]
  congr 2
  rw [h]
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

/-! ### Represented matrices -/

/-- **`V` represents `M` at the variables `ix` with scale `L`.** -/
def Rep (V : ℕ → ℤ) {s : ℕ} (ix : ℕ → ℕ → ℕ → ℕ) (L : ℚ) (M : Matrix (Fin s) (Fin s) QC) :
    Prop :=
  ∀ a c : Fin s, ((V (ix a c 0) : ℤ) : ℚ) = (M a c).re * L ∧ ((V (ix a c 1) : ℤ) : ℚ) = (M a c).im * L

theorem eval_cmulE (V : ℕ → ℤ) (p a b c d : ℕ) :
    (cmulE p (var a) (var b) (var c) (var d)).eval V =
      if p = 0 then V a * V c - V b * V d else V a * V d + V b * V c := by
  unfold cmulE; split_ifs <;> rfl

theorem eval_prodE (V : ℕ → ℤ) (s : ℕ) (A B : ℕ → ℕ → ℕ → ℕ) (a c p : ℕ) :
    (prodE s A B a c p).eval V = ∑ m : Fin s,
      (if p = 0 then V (A a m 0) * V (B m c 0) - V (A a m 1) * V (B m c 1)
        else V (A a m 0) * V (B m c 1) + V (A a m 1) * V (B m c 0)) := by
  simp only [prodE, eval_sumE, List.map_map]
  rw [listSum_range, Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp, eval_cmulE]

/-- **The product of represented matrices.** -/
theorem rep_prod {V : ℕ → ℤ} {s : ℕ} {A B : ℕ → ℕ → ℕ → ℕ} {LA LB : ℚ}
    {MA MB : Matrix (Fin s) (Fin s) QC} (hA : Rep V A LA MA) (hB : Rep V B LB MB) (a c : Fin s) :
    (((prodE s A B a c 0).eval V : ℤ) : ℚ) = ((MA * MB) a c).re * (LA * LB) ∧
      (((prodE s A B a c 1).eval V : ℤ) : ℚ) = ((MA * MB) a c).im * (LA * LB) := by
  rw [eval_prodE, eval_prodE, Matrix.mul_apply, re_finsum, im_finsum]
  simp only [ite_true, show (1 : ℕ) ≠ 0 by norm_num, ite_false]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  constructor
  · refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨h1, h2⟩ := hA a m
    obtain ⟨h3, h4⟩ := hB m c
    rw [h1, h2, h3, h4, QC.mul_re]; ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨h1, h2⟩ := hA a m
    obtain ⟨h3, h4⟩ := hB m c
    rw [h1, h2, h3, h4, QC.mul_im]; ring

/-! ### Norm bounds of the Neumann iterates -/

theorem neu_norm_le {s b : ℕ} {E : Matrix (Fin s) (Fin s) QC} (hE : ‖cm E‖ ≤ 1) {k : ℕ}
    (h6 : (6 : ℝ) ^ k * ((s + s) * (1 / 2) ^ b) ≤ 1) :
    ‖cm (neuDouble b E k).1.get‖ ≤ 2 ∧ ‖cm (neuDouble b E k).2.get‖ ≤ 2 ^ k + 1 := by
  set ρ : ℝ := (s + s) * (1 / 2) ^ b
  have hρ0 : 0 ≤ ρ := by positivity
  have h3 : (3 : ℝ) ^ k * ρ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) k) hρ0) h6
  obtain ⟨hP, hS⟩ := neuDouble_err b E hE k h3
  constructor
  · have hpow := normPow_le_one hE (2 ^ k)
    have := norm_le_insert' (cm (neuDouble b E k).1.get) (cm E ^ (2 ^ k))
    have h31 : ((3 : ℝ) ^ k - 1) * ρ ≤ 1 := by nlinarith
    linarith
  · have hgeom := norm_geom_le hE (2 ^ k)
    have := norm_le_insert' (cm (neuDouble b E k).2.get) (∑ a ∈ Finset.range (2 ^ k), cm E ^ a)
    have h61 : ((6 : ℝ) ^ k - 1) * ρ ≤ 1 := by nlinarith
    push_cast at hgeom
    linarith

theorem re_le_of_norm {s : ℕ} {A : Matrix (Fin s) (Fin s) QC} {c : ℝ} (h : ‖cm A‖ ≤ c)
    (i j : Fin s) : |((A i j).re : ℝ)| ≤ c ∧ |((A i j).im : ℝ)| ≤ c := by
  have h1 := entry_le_of_norm h i j
  exact ⟨(Complex.abs_re_le_norm _).trans h1, (Complex.abs_im_le_norm _).trans h1⟩

/-! ### The final values -/

namespace Par

variable (P : Par)

/-- **The final values of the stage program** on the inputs `x`. -/
def V (x : ℕ → ℤ) : ℕ → ℤ := letsEval P.prog x P.nIn

theorem V_in (x : ℕ → ℤ) {u : ℕ} (hu : u < P.nIn) : P.V x u = x u := letsEval_lt _ _ _ hu

theorem offs_facts :
    P.oB = P.oR2 + P.q2 ∧ P.oW1 = P.oB + 1 ∧ P.oQ1 = P.oW1 + P.nIn ∧ P.oW2 = P.oQ1 + P.n ∧
      P.oQ2 = P.oW2 + P.nIn ∧ P.oAcc = P.oQ2 + P.n ∧ P.oH = P.oAcc + P.n ∧
      P.oIdx = P.oH + P.n ∧ P.oU = P.oIdx + 1 ∧ P.SZ = P.oU + P.n ∧
      P.oR2 = 3 * P.q2 + 4 * (P.K * P.q2) ∧ P.oNA = 3 * P.q2 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold oB oR2; ring

theorem nPos_lt {z k w e : ℕ} (hz : z < 2) (hk1 : 1 ≤ k) (hk : k ≤ P.K) (hw : w < 2)
    (he : e < P.q2) :
    P.oNA + z * (2 * (P.K * P.q2)) + (k - 1) * (2 * P.q2) + w * P.q2 + e < P.oR2 := by
  have hw' : w * P.q2 + e < 2 * P.q2 := by
    have := Nat.mul_le_mul_right P.q2 (show w ≤ 1 by omega); simp at this; omega
  have hk' : (k - 1) * (2 * P.q2) + (w * P.q2 + e) < 2 * (P.K * P.q2) := by
    have := Nat.mul_le_mul_right (2 * P.q2) (show k - 1 + 1 ≤ P.K by omega)
    rw [Nat.succ_mul] at this
    have e2 : P.K * (2 * P.q2) = 2 * (P.K * P.q2) := by ring
    omega
  have := Nat.mul_le_mul_right (2 * (P.K * P.q2)) (show z ≤ 1 by omega)
  unfold oNA oR2; omega

section Pos

variable (x : ℕ → ℤ) (hK : 1 ≤ P.K)
include hK

theorem V_at {u : ℕ} (hu : u < P.total) : P.V x (P.nIn + u) = (P.exprAt u).eval (P.V x) := by
  have h := letsEval_fix P.prog x P.nIn (P.prog_ok hK) u (by rw [prog_length]; exact hu)
  rw [P.prog_get] at h
  exact h

theorem V_step {j o : ℕ} (hj : j < P.s) (ho : o < P.SZ) :
    P.V x (P.sb j + o) = (P.stepE j o).eval (P.V x) := by
  have hu : P.n + j * P.SZ + o < P.total := by
    have h1 : (j + 1) * P.SZ ≤ P.s * P.SZ := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at h1
    unfold total; omega
  have := P.V_at x hK hu
  rw [P.exprAt_step hj ho] at this
  rw [show P.sb j + o = P.nIn + (P.n + j * P.SZ + o) by unfold sb; omega]
  exact this

theorem V_u0 {r : ℕ} (hr : r < P.n) : P.V x (P.uIn 0 r) = 0 := by
  have := P.V_at x hK (u := r) (by unfold total; omega)
  rw [P.exprAt_zero hr] at this
  rw [show P.uIn 0 r = P.nIn + r by unfold uIn; simp, this]
  rfl

theorem V_t {j a c p : ℕ} (hj : j < P.s) (ha : a < P.s) (hc : c < P.s) (hp : p < 2) :
    P.V x (P.tI j a c p) = (P.tE j a c p).eval (P.V x) := by
  have hl : mI P.s a c p < P.SZ := by
    have := mI_lt ha hc hp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
    unfold q2 at *; omega
  rw [tI, P.V_step x hK hj hl, P.stepE_t hc hp ha]

theorem V_e {j z a c p : ℕ} (hj : j < P.s) (hz : z < 2) (ha : a < P.s) (hc : c < P.s)
    (hp : p < 2) : P.V x (P.eI j z a c p) = (P.eE j z a c p).eval (P.V x) := by
  have hl : (1 + z) * P.q2 + mI P.s a c p < P.SZ := by
    have := mI_lt (n := P.s) ha hc hp
    have hz' : (1 + z) * P.q2 ≤ 2 * P.q2 := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
    unfold q2 at *; omega
  rw [eI, add_assoc, P.V_step x hK hj hl, P.stepE_e hc hp ha hz]

theorem V_n {j z k w a c p : ℕ} (hj : j < P.s) (hz : z < 2) (hk1 : 1 ≤ k) (hk : k ≤ P.K)
    (hw : w < 2) (ha : a < P.s) (hc : c < P.s) (hp : p < 2) :
    P.V x (P.nI j z k w a c p) = (P.nE j z k w a c p).eval (P.V x) := by
  have hl := P.nPos_lt hz hk1 hk hw (mI_lt (n := P.s) ha hc hp)
  have hl' : P.oNA + z * (2 * (P.K * P.q2)) + (k - 1) * (2 * P.q2) + w * P.q2 + mI P.s a c p <
      P.SZ := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
    omega
  have e : P.nI j z k w a c p = P.sb j + (P.oNA + z * (2 * (P.K * P.q2)) + (k - 1) * (2 * P.q2) +
      w * P.q2 + mI P.s a c p) := by unfold nI; omega
  rw [e, P.V_step x hK hj hl', P.stepE_n hc hp ha hz hk1 hk hw]

theorem V_r2 {j a c p : ℕ} (hj : j < P.s) (ha : a < P.s) (hc : c < P.s) (hp : p < 2) :
    P.V x (P.r2I j a c p) = (P.r2E j a c p).eval (P.V x) := by
  have hl : P.oR2 + mI P.s a c p < P.SZ := by
    have := mI_lt (n := P.s) ha hc hp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
    unfold q2 at *; omega
  rw [r2I, add_assoc, P.V_step x hK hj hl, P.stepE_r2 hc hp ha]

theorem V_b {j : ℕ} (hj : j < P.s) : P.V x (P.bI j) = (P.bE j).eval (P.V x) := by
  have hl : P.oB < P.SZ := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
    omega
  rw [bI, P.V_step x hK hj hl, P.stepE_b]

theorem V_w {j z r a p : ℕ} (hj : j < P.s) (hz : z < 2) (hr : r < P.n) (ha : a < P.s)
    (hp : p < 2) : P.V x (P.wI j z r a p) = (P.wE j z r a p).eval (P.V x) := by
  have hl : (if z = 0 then P.oW1 else P.oW2) + mI P.s r a p < P.SZ := by
    have := mI_lt hr ha hp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
    split_ifs <;> unfold nIn at * <;> omega
  rw [wI, add_assoc, P.V_step x hK hj hl, P.stepE_w ha hp hr hz]

theorem V_q {j z r : ℕ} (hj : j < P.s) (hz : z < 2) (hr : r < P.n) :
    P.V x (P.qI j z r) = (P.qE j z r).eval (P.V x) := by
  have hl : (if z = 0 then P.oQ1 else P.oQ2) + r < P.SZ := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
    split_ifs <;> omega
  rw [qI, add_assoc, P.V_step x hK hj hl, P.stepE_q hr hz]

theorem V_acc {j r : ℕ} (hj : j < P.s) (hr : r < P.n) :
    P.V x (P.accI j r) = (P.accE j r).eval (P.V x) := by
  have hl : P.oAcc + r < P.SZ := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
    omega
  rw [accI, add_assoc, P.V_step x hK hj hl, P.stepE_acc hr]

theorem V_h {j r : ℕ} (hj : j < P.s) (hr : r < P.n) :
    P.V x (P.hI j r) = (P.hE j r).eval (P.V x) := by
  have hl : P.oH + r < P.SZ := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
    omega
  rw [hI, add_assoc, P.V_step x hK hj hl, P.stepE_h hr]

theorem V_idx {j : ℕ} (hj : j < P.s) : P.V x (P.idxI j) = (P.idxE j).eval (P.V x) := by
  have hl : P.oIdx < P.SZ := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
    omega
  rw [idxI, P.V_step x hK hj hl, P.stepE_idx]

theorem V_uSucc {j r : ℕ} (hj : j < P.s) (hr : r < P.n) :
    P.V x (P.uIn (j + 1) r) = P.V x (P.uIn j r) + P.V x (P.hI j r) := by
  have hl : P.oU + r < P.SZ := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
    omega
  have e : P.uIn (j + 1) r = P.sb j + (P.oU + r) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := P.offs_facts
    unfold uIn sb; rw [Nat.succ_mul]; omega
  rw [e, P.V_step x hK hj hl, P.stepE_u]
  rfl

theorem V_d {r : ℕ} (hr : r < P.n) : P.V x (P.dI r) = (P.dE r).eval (P.V x) := by
  have hu : P.n + P.s * P.SZ + r < P.total := by unfold total; omega
  have := P.V_at x hK hu
  rw [P.exprAt_dest] at this
  rw [show P.dI r = P.nIn + (P.n + P.s * P.SZ + r) by unfold dI; omega]
  exact this

end Pos

/-! ### The Gram matrix, the barrier matrices and the Neumann doublings -/

section Frame

variable {ρ : Type*} [DecidableEq ρ] (X : Matrix ρ (Fin P.s) QC) (rows : List ρ) (dflt : ρ)

/-- **The inputs hold the frame numerators**: part `p` of `X_{row r, a} D_X`. -/
def FrameIn (x : ℕ → ℤ) : Prop :=
  ∀ r < P.n, ∀ a : Fin P.s, ((x (P.xI r a 0) : ℤ) : ℚ) = (X (rows.getD r dflt) a).re * P.DX ∧
    ((x (P.xI r a 1) : ℤ) : ℚ) = (X (rows.getD r dflt) a).im * P.DX

theorem eval_tE (V : ℕ → ℤ) (j a c p : ℕ) :
    (P.tE j a c p).eval V = ∑ r ∈ Finset.range P.n, V (P.uIn j r) *
      (if p = 0 then V (P.xI r a 0) * V (P.xI r c 0) + V (P.xI r a 1) * V (P.xI r c 1)
        else V (P.xI r a 0) * V (P.xI r c 1) - V (P.xI r a 1) * V (P.xI r c 0)) := by
  simp only [tE, eval_sumE, List.map_map]
  rw [listSum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.comp, eval]
  unfold gramTerm; split_ifs <;> rfl

variable {X rows dflt}

/-- **The Gram block**: from used bits `[row r ∈ 𝓘]`, the Gram matrix `∑_{i ∈ 𝓘} X̄_{ia} X_{ic}`
of the evaluator, scaled by `D_X²`. -/
theorem rep_t (hK : 1 ≤ P.K) {x : ℕ → ℤ} (hx : P.FrameIn X rows dflt x)
    (hrl : rows.length = P.n) (hrows : rows.Nodup) {j : ℕ} (hj : j < P.s) {I : List ρ}
    (hI : I.Nodup) (hsub : ∀ i ∈ I, i ∈ rows)
    (hu : ∀ r < P.n, P.V x (P.uIn j r) = if rows.getD r dflt ∈ I then 1 else 0) :
    Rep (P.V x) (P.tI j) ((P.DX : ℚ) * P.DX) (gramQ X I).get := by
  intro a c
  have hg : (gramQ X I).get a c = (I.map fun i => star (X i a) * X i c).sum := by
    unfold gramQ; exact QArr.get_ofMat_apply _ a c
  rw [P.V_t x hK hj a.2 c.2 (by norm_num), P.V_t x hK hj a.2 c.2 (by norm_num), hg, re_listSum,
    im_listSum, List.map_map, List.map_map, eval_tE, eval_tE]
  simp only [ite_true, show (1 : ℕ) ≠ 0 by norm_num, ite_false]
  push_cast
  have hval : ∀ r < P.n, ∀ (a' : Fin P.s) (q : ℕ), q < 2 → P.V x (P.xI r a' q) = x (P.xI r a' q) :=
    fun r hr a' q hq => P.V_in x (P.xI_lt hr a'.2 hq)
  constructor
  · rw [← List.sum_map_mul_right]
    have key : ∀ r ∈ Finset.range P.n, ((P.V x (P.uIn j r) : ℤ) : ℚ) *
        (((P.V x (P.xI r a 0) : ℤ) : ℚ) * (P.V x (P.xI r c 0) : ℤ) +
          ((P.V x (P.xI r a 1) : ℤ) : ℚ) * (P.V x (P.xI r c 1) : ℤ)) =
        if rows.getD r dflt ∈ I then
          (star (X (rows.getD r dflt) a) * X (rows.getD r dflt) c).re * ((P.DX : ℚ) * P.DX)
        else 0 := by
      intro r hr
      have hr' := Finset.mem_range.1 hr
      obtain ⟨h1, h2⟩ := hx r hr' a
      obtain ⟨h3, h4⟩ := hx r hr' c
      rw [hu r hr', hval r hr' a 0 (by norm_num), hval r hr' a 1 (by norm_num),
        hval r hr' c 0 (by norm_num), hval r hr' c 1 (by norm_num), h1, h2, h3, h4]
      split_ifs
      · simp only [QC.mul_re, QC.star_re, QC.star_im]; push_cast; ring
      · simp
    rw [Finset.sum_congr rfl key, ← hrl]
    exact sum_ind rows I dflt hrows hI hsub
      (fun i => (star (X i a) * X i c).re * ((P.DX : ℚ) * P.DX))
  · rw [← List.sum_map_mul_right]
    have key : ∀ r ∈ Finset.range P.n, ((P.V x (P.uIn j r) : ℤ) : ℚ) *
        (((P.V x (P.xI r a 0) : ℤ) : ℚ) * (P.V x (P.xI r c 1) : ℤ) -
          ((P.V x (P.xI r a 1) : ℤ) : ℚ) * (P.V x (P.xI r c 0) : ℤ)) =
        if rows.getD r dflt ∈ I then
          (star (X (rows.getD r dflt) a) * X (rows.getD r dflt) c).im * ((P.DX : ℚ) * P.DX)
        else 0 := by
      intro r hr
      have hr' := Finset.mem_range.1 hr
      obtain ⟨h1, h2⟩ := hx r hr' a
      obtain ⟨h3, h4⟩ := hx r hr' c
      rw [hu r hr', hval r hr' a 0 (by norm_num), hval r hr' a 1 (by norm_num),
        hval r hr' c 0 (by norm_num), hval r hr' c 1 (by norm_num), h1, h2, h3, h4]
      split_ifs
      · simp only [QC.mul_im, QC.star_re, QC.star_im]; push_cast; ring
      · simp
    rw [Finset.sum_congr rfl key, ← hrl]
    exact sum_ind rows I dflt hrows hI hsub
      (fun i => (star (X i a) * X i c).im * ((P.DX : ℚ) * P.DX))

end Frame

/-- The barrier level of chain `z`: `u = (4s + 4j)/d`, and `u + 4/d`. -/
def uq (j z : ℕ) : ℚ :=
  if z = 0 then (4 * P.s + 4 * j) / P.n else (4 * P.s + 4 * j) / P.n + 4 / P.n

/-- **The barrier matrices**: `E_z = 1 - Q_z`, `Q_z = u_z I - T`, scaled by `L = d D_X²`. -/
theorem rep_e (hK : 1 ≤ P.K) (x : ℕ → ℤ) {j z : ℕ} (hj : j < P.s) (hz : z < 2) (hn : 0 < P.n)
    {T : Matrix (Fin P.s) (Fin P.s) QC} (hT : Rep (P.V x) (P.tI j) ((P.DX : ℚ) * P.DX) T) :
    Rep (P.V x) (P.eI j z) (P.L : ℚ) (1 - (scalarQ (P.uq j z) - T)) := by
  intro a c
  rw [P.V_e x hK hj hz a.2 c.2 (by norm_num), P.V_e x hK hj hz a.2 c.2 (by norm_num)]
  simp only [eE, eval, eC, dlt]
  obtain ⟨h1, h2⟩ := hT a c
  push_cast
  rw [h1, h2]
  have hn' : (P.n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases hac : a = c
  · subst hac
    simp only [and_true, ite_true, Matrix.sub_apply, Matrix.one_apply_eq, scalarQ,
      Matrix.diagonal_apply_eq, QC.sub_re, QC.sub_im, QC.one_re, QC.one_im, QC.ofQ,
      and_false, ite_false, L]
    push_cast
    unfold uq
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · simp only [ite_true]; constructor <;> field_simp <;> ring
    · simp only [show (1 : ℕ) ≠ 0 by norm_num, ite_false]; constructor <;> field_simp <;> ring
  · have hac' : (a : ℕ) ≠ c := fun h => hac (Fin.ext h)
    simp only [hac', false_and, ite_false, Matrix.sub_apply, Matrix.one_apply_ne hac, scalarQ,
      Matrix.diagonal_apply_ne _ hac, QC.sub_re, QC.sub_im, QC.zero_re, QC.zero_im, L]
    push_cast
    constructor <;> ring

theorem abs_le_of_rep {V : ℕ → ℤ} {s : ℕ} {ix : ℕ → ℕ → ℕ → ℕ} {L : ℚ} {M : Matrix (Fin s) (Fin s) QC}
    (h : Rep V ix L M) (hL : 0 ≤ L) {c : ℝ} (hM : ‖cm M‖ ≤ c) (a b : Fin s) :
    |((V (ix a b 0) : ℤ) : ℝ)| ≤ c * L ∧ |((V (ix a b 1) : ℤ) : ℝ)| ≤ c * L := by
  obtain ⟨h1, h2⟩ := h a b
  obtain ⟨g1, g2⟩ := re_le_of_norm hM a b
  have e1 : ((V (ix a b 0) : ℤ) : ℝ) = ((M a b).re : ℝ) * L := by exact_mod_cast h1
  have e2 : ((V (ix a b 1) : ℤ) : ℝ) = ((M a b).im : ℝ) * L := by exact_mod_cast h2
  have hL' : (0 : ℝ) ≤ L := by exact_mod_cast hL
  rw [e1, e2, abs_mul, abs_mul, abs_of_nonneg hL']
  exact ⟨mul_le_mul_of_nonneg_right g1 hL', mul_le_mul_of_nonneg_right g2 hL'⟩

/-- **The constant division within the range of its offset**: for `1 ≤ m ≤ 2^{E₁}` and
`|x| < 2^{E₁}`, `divE` with offset `2^{E₁}` and shift `3E₁ + 1` computes `⌊x / m⌋`. -/
theorem eval_divE_ok {v : ℕ → ℤ} (e : WExp) {m E1 : ℕ} (hm : 0 < m) (hmE : m ≤ 2 ^ E1)
    (he : |e.eval v| < 2 ^ E1) : (divE e m (2 ^ E1) (3 * E1 + 1)).eval v = e.eval v / m := by
  have hP : (1 : ℤ) ≤ 2 ^ E1 := one_le_pow₀ (by norm_num)
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hmE' : (m : ℤ) ≤ 2 ^ E1 := by exact_mod_cast hmE
  have h1 := abs_lt.1 he
  apply eval_divE v e hm (Q := 2 * E1 + 1)
  · push_cast
    nlinarith
  · push_cast
    have : (2 : ℤ) ^ (2 * E1 + 1) = 2 * (2 ^ E1 * 2 ^ E1) := by ring
    rw [this]
    nlinarith
  · have : 2 ^ (3 * E1 + 1) = 2 ^ E1 * 2 ^ (2 * E1 + 1) := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ hmE

theorem norm_cm_sq_le {s : ℕ} {E : Matrix (Fin s) (Fin s) QC} (h : ‖cm E‖ ≤ 1) :
    ‖cm (E * E)‖ ≤ 1 := by
  rw [cm_mul]
  calc ‖cm E * cm E‖ ≤ ‖cm E‖ * ‖cm E‖ := norm_mul_le' _ _
    _ ≤ 1 * 1 := by gcongr
    _ = 1 := by ring

theorem neuDouble_one {s b : ℕ} (E : Matrix (Fin s) (Fin s) QC) :
    (neuDouble b E 1).1.get = rndM b (E * E) ∧ (neuDouble b E 1).2.get = rndM b (1 + E) := by
  simp [neuDouble, QArr.get_ofMat]

theorem neuDouble_succ {s b : ℕ} (E : Matrix (Fin s) (Fin s) QC) (k : ℕ) :
    (neuDouble b E (k + 1)).1.get = rndM b ((neuDouble b E k).1.get * (neuDouble b E k).1.get) ∧
      (neuDouble b E (k + 1)).2.get = rndM b ((neuDouble b E k).2.get +
        (neuDouble b E k).1.get * (neuDouble b E k).2.get) := by
  simp [neuDouble, QArr.get_ofMat]

theorem abs_int_le_of_eq {y : ℤ} {q : ℚ} {L : ℕ} {c : ℕ} (h : (y : ℚ) = q * L) (hq : |q| ≤ c) :
    |y| ≤ c * L := by
  have h1 : |(y : ℚ)| ≤ (c * L : ℕ) := by
    rw [h, abs_mul, Nat.abs_cast]
    push_cast
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  exact_mod_cast h1

theorem divE_rnd {v : ℕ → ℤ} (e : WExp) {m E1 b : ℕ} {q : ℚ} (hm : 0 < m) (hmE : m ≤ 2 ^ E1)
    (he : |e.eval v| < 2 ^ E1) (hq : ((e.eval v : ℤ) : ℚ) = q * 2 ^ b * m) :
    (((divE e m (2 ^ E1) (3 * E1 + 1)).eval v : ℤ) : ℚ) = rndQ b q * 2 ^ b := by
  rw [eval_divE_ok e hm hmE he]
  exact div_rnd hm hq

theorem part_le {s : ℕ} {M : Matrix (Fin s) (Fin s) QC} {c : ℝ} (h : ‖cm M‖ ≤ c) (a b : Fin s)
    (p : ℕ) : |((if p = 0 then (M a b).re else (M a b).im : ℚ) : ℝ)| ≤ c := by
  obtain ⟨g1, g2⟩ := re_le_of_norm h a b
  split_ifs <;> assumption

/-- **The rounded Neumann doublings**: for `1 ≤ k ≤ K`, doubling `k` of chain `z` holds both
iterates of `neuDouble b E k`, scaled by `2^b`. -/
theorem rep_n (hK : 1 ≤ P.K) (x : ℕ → ℤ) {j z : ℕ} (hj : j < P.s) (hz : z < 2)
    {E : Matrix (Fin P.s) (Fin P.s) QC} (hE : Rep (P.V x) (P.eI j z) (P.L : ℚ) E)
    (hEn : ‖cm E‖ ≤ 1) (hL : 0 < P.L) (hE1 : 2 * (P.L * P.L) * 2 ^ P.b < 2 ^ P.E1) :
    ∀ k, 1 ≤ k → k ≤ P.K →
      Rep (P.V x) (P.nI j z k 0) (2 ^ P.b) (neuDouble P.b E k).1.get ∧
        Rep (P.V x) (P.nI j z k 1) (2 ^ P.b) (neuDouble P.b E k).2.get := by
  have hE1' : P.L * P.L * 2 ^ P.b < 2 ^ P.E1 := by
    have := hE1
    rw [show 2 * (P.L * P.L) * 2 ^ P.b = 2 * (P.L * P.L * 2 ^ P.b) by ring] at this
    omega
  have hLLb : P.L * P.L ≤ P.L * P.L * 2 ^ P.b := Nat.le_mul_of_pos_right _ (by positivity)
  have hLL : P.L ≤ P.L * P.L := Nat.le_mul_of_pos_right _ hL
  have hLE : P.L * P.L ≤ 2 ^ P.E1 := by omega
  intro k hk1 hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · -- the first doubling: the constant divisions
      obtain ⟨hN1, hN2⟩ := neuDouble_one (b := P.b) E
      simp only [zero_add] at *
      rw [hN1, hN2]
      have hEE := rep_prod hE hE
      have hEEn := norm_cm_sq_le hEn
      -- the part `P̃₁`
      have baseP : ∀ (a c : Fin P.s) (p : ℕ) (q : ℚ), p < 2 →
          (((prodE P.s (P.eI j z) (P.eI j z) a c p).eval (P.V x) : ℤ) : ℚ) = q * (P.L * P.L) →
          |q| ≤ 1 → ((P.V x (P.nI j z 1 0 a c p) : ℤ) : ℚ) = rndQ P.b q * 2 ^ P.b := by
        intro a c p q hp hpq hq1
        rw [P.V_n x hK hj hz le_rfl hK (by norm_num) a.2 c.2 hp]
        simp only [nE, le_refl, ite_true]
        have hy : (((mul (prodE P.s (P.eI j z) (P.eI j z) a c p) (cst ((2 ^ P.b : ℕ) : ℤ))).eval
            (P.V x) : ℤ) : ℚ) = q * 2 ^ P.b * ((P.L * P.L : ℕ) : ℚ) := by
          simp only [eval]; push_cast; rw [hpq]; ring
        have hy' : (((mul (prodE P.s (P.eI j z) (P.eI j z) a c p) (cst ((2 ^ P.b : ℕ) : ℤ))).eval
            (P.V x) : ℤ) : ℚ) = q * ((P.L * P.L * 2 ^ P.b : ℕ) : ℚ) := by
          rw [hy]; push_cast; ring
        have hbd := abs_int_le_of_eq (c := 1) hy' (by simpa using hq1)
        refine divE_rnd _ (by positivity) hLE ?_ hy
        push_cast at hbd ⊢
        have : ((P.L : ℤ) * P.L * 2 ^ P.b) < 2 ^ P.E1 := by exact_mod_cast hE1'
        linarith
      -- the part `S̃₁`
      have baseS : ∀ (a c : Fin P.s) (p : ℕ) (q : ℚ), p < 2 →
          ((dlt a c p : ℤ) : ℚ) * P.L + ((P.V x (P.eI j z a c p) : ℤ) : ℚ) = q * P.L →
          |q| ≤ 2 → ((P.V x (P.nI j z 1 1 a c p) : ℤ) : ℚ) = rndQ P.b q * 2 ^ P.b := by
        intro a c p q hp hpq hq1
        rw [P.V_n x hK hj hz le_rfl hK (by norm_num) a.2 c.2 hp]
        simp only [nE, le_refl, ite_true, show (1 : ℕ) ≠ 0 by norm_num, ite_false]
        have hy : (((mul (add (cst (dlt a c p * (P.L : ℤ))) (var (P.eI j z a c p)))
            (cst ((2 ^ P.b : ℕ) : ℤ))).eval (P.V x) : ℤ) : ℚ) = q * 2 ^ P.b * (P.L : ℚ) := by
          simp only [eval]; push_cast; rw [hpq]; ring
        have hy' : (((mul (add (cst (dlt a c p * (P.L : ℤ))) (var (P.eI j z a c p)))
            (cst ((2 ^ P.b : ℕ) : ℤ))).eval (P.V x) : ℤ) : ℚ) = q * ((P.L * 2 ^ P.b : ℕ) : ℚ) := by
          rw [hy]; push_cast; ring
        have hbd := abs_int_le_of_eq (c := 2) hy' (by exact_mod_cast hq1)
        refine divE_rnd _ hL (by omega) ?_ hy
        push_cast at hbd ⊢
        have h1 : ((P.L : ℤ) * P.L * 2 ^ P.b) < 2 ^ P.E1 := by exact_mod_cast hE1'
        have h2 : (P.L : ℤ) * 2 ^ P.b ≤ P.L * P.L * 2 ^ P.b := by
          have : (1 : ℤ) ≤ P.L := by exact_mod_cast hL
          have : (0 : ℤ) ≤ 2 ^ P.b := by positivity
          nlinarith
        have h3 : (2 : ℤ) * (P.L * 2 ^ P.b) < 2 ^ P.E1 := by
          have h4 : ((2 * (P.L * P.L) * 2 ^ P.b : ℕ) : ℤ) < 2 ^ P.E1 := by exact_mod_cast hE1
          push_cast at h4
          nlinarith
        linarith
      have h1E : ‖cm (1 + E)‖ ≤ 2 := by
        rw [cm_add, cm_one]
        calc ‖1 + cm E‖ ≤ ‖(1 : Matrix (Fin P.s) (Fin P.s) ℂ)‖ + ‖cm E‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add norm_one_le' hEn
          _ = 2 := by ring
      refine ⟨fun a c => ⟨?_, ?_⟩, fun a c => ⟨?_, ?_⟩⟩
      · exact baseP a c 0 _ (by norm_num) (hEE a c).1 (by
          have := part_le hEEn a c 0; simp only [ite_true] at this; exact_mod_cast this)
      · exact baseP a c 1 _ (by norm_num) (hEE a c).2 (by
          have := part_le hEEn a c 1
          simp only [show (1 : ℕ) ≠ 0 by norm_num, ite_false] at this; exact_mod_cast this)
      · refine baseS a c 0 _ (by norm_num) ?_ (by
          have := part_le h1E a c 0; simp only [ite_true] at this; exact_mod_cast this)
        rw [(hE a c).1]
        simp only [dlt, and_true, Matrix.add_apply, QC.add_re]
        by_cases hac : a = c
        · subst hac; simp; ring
        · have : (a : ℕ) ≠ c := fun h => hac (Fin.ext h)
          simp [this, Matrix.one_apply_ne hac]
      · refine baseS a c 1 _ (by norm_num) ?_ (by
          have := part_le h1E a c 1
          simp only [show (1 : ℕ) ≠ 0 by norm_num, ite_false] at this; exact_mod_cast this)
        rw [(hE a c).2]
        simp only [dlt, show (1 : ℕ) ≠ 0 by norm_num, and_false, ite_false, Matrix.add_apply,
          QC.add_im]
        by_cases hac : a = c
        · subst hac; simp
        · simp [Matrix.one_apply_ne hac]
    · -- a later doubling: the shifts
      obtain ⟨ihP, ihS⟩ := ih hkpos (by omega)
      obtain ⟨hN1, hN2⟩ := neuDouble_succ (b := P.b) E k
      rw [hN1, hN2]
      have hPP := rep_prod ihP ihP
      have hPS := rep_prod ihP ihS
      have hk2 : ¬ (k + 1 ≤ 1) := by omega
      refine ⟨fun a c => ⟨?_, ?_⟩, fun a c => ⟨?_, ?_⟩⟩
      · rw [P.V_n x hK hj hz hk1 hk (by norm_num) a.2 c.2 (by norm_num)]
        simp only [nE, hk2, ite_false, ite_true, Nat.add_sub_cancel, eval]
        exact sar_rnd (hPP a c).1
      · rw [P.V_n x hK hj hz hk1 hk (by norm_num) a.2 c.2 (by norm_num)]
        simp only [nE, hk2, ite_false, ite_true, Nat.add_sub_cancel, eval]
        exact sar_rnd (hPP a c).2
      · rw [P.V_n x hK hj hz hk1 hk (by norm_num) a.2 c.2 (by norm_num)]
        simp only [nE, hk2, ite_false, show (1 : ℕ) ≠ 0 by norm_num, Nat.add_sub_cancel, eval]
        exact add_sar_rnd (ihS a c).1 (hPS a c).1
      · rw [P.V_n x hK hj hz hk1 hk (by norm_num) a.2 c.2 (by norm_num)]
        simp only [nE, hk2, ite_false, show (1 : ℕ) ≠ 0 by norm_num, Nat.add_sub_cancel, eval]
        exact add_sar_rnd (ihS a c).2 (hPS a c).2

end Par

end SelC

end LinearQuerySynthesis
