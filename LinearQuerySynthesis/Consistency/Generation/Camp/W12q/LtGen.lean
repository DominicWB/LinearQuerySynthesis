import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12j.SrcJ
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.GenV2L

set_option autoImplicit false

/-!
# The index-width bound of number templates, generic part

* `NE.lt_mono`: `NE.Lt` is monotone in the width;
* `bd_pow_lt`: `C · (2^{aZ})^D < 2^{(C + aD) Z}` for `Z ≥ 1`;
* **`NE.lt_of_pow`**: a template over an environment whose natural numbers are at most `2^{aZ}` (loop
 variables bounded by `bcd` in the same scale) is below `2^{(C + aD) Z}`, `(C, D) = cdA bcd` of the template;
* **`numsL_of_lin`**, **`srcL_of_lin`** (stronger form, every width at least linear in `n + p + 1`, so `A1`'s
 `ZwA1 = Tb` among them): `NumsInB → NumsInL` with no further input, and `SrcInGB → SrcInL` given only that the
 input count is at most `2^{c(n+p+1)}`; the template and environment are those of the given input;
* `numsL_mk`, `srcL_mk`: assembling `NumsInL` / `SrcInL` from the parts.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12q

open Exec Gen SLC Refined Refined.GenS W12l

/-! ### `NE.Lt` -/

/-- **`NE.Lt` is monotone in the width.** -/
theorem NE.lt_mono {E : Env} {ctx : List ℕ} {Z Z' : ℕ} (hZ : Z ≤ Z') : ∀ {e : NE}, e.Lt E ctx Z → e.Lt E ctx Z'
  | .lit _, h => lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hZ)
  | .prm _, h => lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hZ)
  | .lv _, h => lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hZ)
  | .tab _ _, h => ⟨NE.lt_mono hZ h.1, lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by norm_num) hZ)⟩
  | .add _ _, h => ⟨NE.lt_mono hZ h.1, NE.lt_mono hZ h.2.1,
      lt_of_lt_of_le h.2.2 (Nat.pow_le_pow_right (by norm_num) hZ)⟩
  | .sub _ _, h => ⟨NE.lt_mono hZ h.1, NE.lt_mono hZ h.2.1,
      lt_of_lt_of_le h.2.2 (Nat.pow_le_pow_right (by norm_num) hZ)⟩
  | .mul _ _, h => ⟨NE.lt_mono hZ h.1, NE.lt_mono hZ h.2.1,
      lt_of_lt_of_le h.2.2 (Nat.pow_le_pow_right (by norm_num) hZ)⟩
  | .div _ _, h => ⟨NE.lt_mono hZ h.1, NE.lt_mono hZ h.2.1,
      lt_of_lt_of_le h.2.2 (Nat.pow_le_pow_right (by norm_num) hZ)⟩
  | .mod _ _, h => ⟨NE.lt_mono hZ h.1, NE.lt_mono hZ h.2.1,
      lt_of_lt_of_le h.2.2 (Nat.pow_le_pow_right (by norm_num) hZ)⟩
  | .min _ _, h => ⟨NE.lt_mono hZ h.1, NE.lt_mono hZ h.2.1,
      lt_of_lt_of_le h.2.2 (Nat.pow_le_pow_right (by norm_num) hZ)⟩
  | .ite _ _ _ _ _, h => ⟨NE.lt_mono hZ h.1, NE.lt_mono hZ h.2.1, NE.lt_mono hZ h.2.2.1, NE.lt_mono hZ h.2.2.2⟩

/-- `C · (2^{aZ})^D < 2^{(C + aD) Z}` for `Z ≥ 1`. -/
theorem bd_pow_lt (C D a Z : ℕ) (hZ : 1 ≤ Z) : bd (2 ^ (a * Z)) (C, D) < 2 ^ ((C + a * D) * Z) := by
  show C * (2 ^ (a * Z)) ^ D < _
  have h1 : C < 2 ^ (C * Z) := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hZ))
  have e : (2 ^ (a * Z)) ^ D = 2 ^ (a * D * Z) := by rw [← pow_mul]; ring_nf
  calc C * (2 ^ (a * Z)) ^ D < 2 ^ (C * Z) * (2 ^ (a * Z)) ^ D :=
        Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ = 2 ^ ((C + a * D) * Z) := by rw [e, ← pow_add]; ring_nf

/-- **A template over an environment bounded by `2^{aZ}`** is below `2^{(C + aD) Z}`, `(C, D)` its crude bound. -/
theorem NE.lt_of_pow {E : Env} {a Z : ℕ} (hZ : 1 ≤ Z)
    (hE : (∀ i, E.en i ≤ 2 ^ (a * Z)) ∧ ∀ t i, E.tn t i ≤ 2 ^ (a * Z)) {ctx : List ℕ} {bcd : List (ℕ × ℕ)}
    (hB : BndCD (2 ^ (a * Z)) ctx bcd) (e : NE) :
    e.Lt E ctx (((e.cdA bcd).1 + a * (e.cdA bcd).2) * Z) :=
  NE.lt_of_cdA Nat.one_le_two_pow hE hB e (bd_pow_lt _ _ a Z hZ)

/-- The context of one loop variable `q ≤ M`. -/
theorem bndCD_one {M q : ℕ} (hq : q ≤ M) : BndCD M [q] [(1, 1)] := by
  have := (BndCD.nil M).snoc (r := q) (x := (1, 1)) (by show q ≤ 1 * M ^ 1; rw [pow_one, one_mul]; exact hq)
  simpa using this


/-- A bound `2^{c X}` is a bound `2^{c' X}` for `c ≤ c'`. -/
theorem envB_pow_mono {E : Env} {c c' X : ℕ} (h : EnvB E (2 ^ (c * X))) (hc : c ≤ c') : EnvB E (2 ^ (c' * X)) :=
  _root_.LinearQuerySynthesis.IBC.W12j.envB_mono h (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hc))

/-! ### Assembly -/

theorem numsL_mk {Bd Zw : ℕ → ℕ → ℕ} {m : ℕ} {f : (n p : ℕ) → UM n p → ℕ → ℕ} {T : ℕ} (t : ℕ → NE)
    (E : (n p : ℕ) → UM n p → Env)
    (h1 : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ j < m, (t j).eval (E n p Uin) [] = f n p Uin j)
    (h2 : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) (h3 : W1jB.EnvOKA E T)
    (h4 : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → ∀ j < m, (t j).Lt (E n p Uin) [] (c * Zw n p)) :
    NumsInL Bd Zw m f T :=
  ⟨t, E, h1, h2, h3, h4⟩

theorem srcL_mk {Bd Zw : ℕ → ℕ → ℕ} {src : (n p : ℕ) → UM n p → ℕ → ℕ} {nIn₂ : (n p : ℕ) → UM n p → ℕ}
    {T : ℕ} (t : NE) (E : (n p : ℕ) → UM n p → Env)
    (h1 : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ q < nIn₂ n p Uin, t.eval (E n p Uin) [q] = src n p Uin q)
    (h2 : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) (h3 : W1jB.EnvOKA E T)
    (h4 : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → ∀ q < nIn₂ n p Uin, t.Lt (E n p Uin) [q] (c * Zw n p)) :
    SrcInL Bd Zw src nIn₂ T :=
  ⟨t, E, h1, h2, h3, h4⟩

/-! ### Widths at least linear in `n + p + 1` (`A1`: `Zw = Tb`) -/

/-- **Every number template is within a linear width** (stronger: every width `Zw` with
`n + p + 1 ≤ k · Zw`, no input beyond `NumsInB`; the template and environment are those of `h`). -/
theorem numsL_of_lin {Bd Zw : ℕ → ℕ → ℕ} {m : ℕ} {f : (n p : ℕ) → UM n p → ℕ → ℕ} {T : ℕ}
    (hZ : ∃ k : ℕ, ∀ n p, n + p + 1 ≤ k * Zw n p) (h : W1jB.NumsInB Bd m f T) : NumsInL Bd Zw m f T := by
  obtain ⟨k, hk⟩ := hZ
  obtain ⟨t, E, h1, h2, c, hc⟩ := h
  set K : ℕ := ∑ j ∈ Finset.range m, (((t j).cdA []).1 + c * ((t j).cdA []).2) with hK
  refine ⟨t, E, h1, h2, ⟨c, hc⟩, K * k, fun n p Uin hA j hj => ?_⟩
  have hL := NE.lt_of_pow (a := c) (Z := n + p + 1) (by omega) (hc n p Uin hA).1.1 (BndCD.nil _) (t j)
  refine NE.lt_mono ?_ hL
  have hj' : ((t j).cdA []).1 + c * ((t j).cdA []).2 ≤ K :=
    Finset.single_le_sum (f := fun j => ((t j).cdA []).1 + c * ((t j).cdA []).2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj)
  calc _ ≤ K * (n + p + 1) := Nat.mul_le_mul_right _ hj'
    _ ≤ K * (k * Zw n p) := Nat.mul_le_mul_left _ (hk n p)
    _ = K * k * Zw n p := by ring

/-- **Every source template is within a linear width** (stronger: every width `Zw` with `n + p + 1 ≤ k · Zw`),
given the input count at most `2^{c(n+p+1)}`. -/
theorem srcL_of_lin {Bd Zw : ℕ → ℕ → ℕ} {src : (n p : ℕ) → UM n p → ℕ → ℕ} {nIn₂ : (n p : ℕ) → UM n p → ℕ}
    {T : ℕ} (hZ : ∃ k : ℕ, ∀ n p, n + p + 1 ≤ k * Zw n p)
    (hq : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → nIn₂ n p Uin ≤ 2 ^ (c * (n + p + 1)))
    (h : W1jB.SrcInGB Bd src nIn₂ T) : SrcInL Bd Zw src nIn₂ T := by
  obtain ⟨k, hk⟩ := hZ
  obtain ⟨c₁, hc₁⟩ := hq
  obtain ⟨t, E, h1, h2, c, hc⟩ := h
  set a := max c c₁
  refine ⟨t, E, h1, h2, ⟨c, hc⟩, ((t.cdA [(1, 1)]).1 + a * (t.cdA [(1, 1)]).2) * k,
    fun n p Uin hA q hq => ?_⟩
  have hE := envB_pow_mono (hc n p Uin hA).1 (le_max_left c c₁)
  have hqM : q ≤ 2 ^ (a * (n + p + 1)) :=
    (le_of_lt hq).trans ((hc₁ n p Uin hA).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (le_max_right c c₁))))
  have hL := NE.lt_of_pow (a := a) (Z := n + p + 1) (by omega) hE.1 (bndCD_one hqM) t
  refine NE.lt_mono ?_ hL
  calc _ ≤ ((t.cdA [(1, 1)]).1 + a * (t.cdA [(1, 1)]).2) * (k * Zw n p) := Nat.mul_le_mul_left _ (hk n p)
    _ = _ := by ring

end W12q

end IBC

end LinearQuerySynthesis

