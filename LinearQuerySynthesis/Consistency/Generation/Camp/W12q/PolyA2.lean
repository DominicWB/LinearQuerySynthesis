import LinearQuerySynthesis.Consistency.Generation.CampW9a.ColSize
import LinearQuerySynthesis.Consistency.Generation.Camp.W12q.LtGen
import LinearQuerySynthesis.Consistency.Generation.Camp.W12j.NumsJ
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.FirstLt
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.WW

set_option autoImplicit false

/-!
# The numbers of the later stages' source and number environments at the index width `vA2`

Every natural number of the environments of the source templates (`envSrc1`, `envSrcR`, `envSrcC`,
`envSrcQ`, at `r = rCh n p`), every input word `q` of those templates, and the three numbers `W, nIn, uo` of
`STA`, `SCA`, `SRB` are at most `Mv n p = 2^{220 vA2}`. They are polynomials in `N = 2^n ≤ 2^{vA2}` and the
envelope `V ≤ 49250 (n+p+1) ≤ 2^{17 vA2}` (`V_le_v`, via `WireCA.V_ch_le` and `two_pow_v`), the address width `≤ 2^{71 vA2}`
(`width_v`), the numbers of a level `≤ 2^{196 vA2}` (`lvg_le`: the package's static bounds at
`T = vA2`) and the bases of the chain `bL ≤ 2^{214 vA2}`:

* `lv57_le` (new static bound, `decide`): the length of a level's program `lvLen ≤ 2^{196 vA2}`;
* **`bL_le_v`**: `bL ≤ Σ_{t<J} (inCh (t+1) + lvLen t) ≤ 2^{214 vA2}` (the package's `bL_le_sum`);
* `envSrc1_v`, `envSrcR_v`, `envSrcC_v`, `envSrcQ_v`: the numbers and natural tables `≤ Mv`;
* `nT_v`, `nInR_v`, `nC_v`, `nInq_v`: the input counts.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12q

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin Gen.PrmC

/-! ### Scales -/

theorem pw_mono {x a b v : ℕ} (h : x ≤ 2 ^ (a * v)) (hab : a ≤ b) : x ≤ 2 ^ (b * v) :=
  h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hab))

theorem pw_const {k c v : ℕ} (hv : 1 ≤ v) (hk : k ≤ 2 ^ c) : k ≤ 2 ^ (c * v) :=
  hk.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hv))

/-- A sum of two numbers below `2^{c v}` is below `2^{d v}` for `c < d`. -/
theorem pw_add {x y a b c d v : ℕ} (hv : 1 ≤ v) (hx : x ≤ 2 ^ (a * v)) (hy : y ≤ 2 ^ (b * v)) (ha : a ≤ c)
    (hb : b ≤ c) (hd : c + 1 ≤ d) : x + y ≤ 2 ^ (d * v) :=
  pw_mono (padd hv hx hy ha hb) hd

/-- A product. -/
theorem pw_mul {x y a b d v : ℕ} (hx : x ≤ 2 ^ (a * v)) (hy : y ≤ 2 ^ (b * v)) (hd : a + b ≤ d) :
    x * y ≤ 2 ^ (d * v) :=
  pmul hx hy hd

/-- The common bound `Mv = 2^{220 vA2}`. -/
def Mv (n p : ℕ) : ℕ := 2 ^ (220 * vA2 n p)

theorem le_Mv {x a n p : ℕ} (h : x ≤ 2 ^ (a * vA2 n p)) (ha : a ≤ 220) : x ≤ Mv n p := pw_mono h ha

section Basic

variable (n p : ℕ)


theorem N_le_v : 2 ^ n ≤ 2 ^ (1 * vA2 n p) := by
  rw [one_mul]; have := (W12f.two_pow_v n p).2; omega

theorem lin_le_v : n + p + 1 ≤ 2 ^ (1 * vA2 n p) := by
  rw [one_mul]; have := (W12f.two_pow_v n p).1; omega

/-- **The envelope**: `V ≤ 2^{17 vA2}`. -/
theorem V_le_v : WireM.V n p (RS.rCh n p) ≤ 2 ^ (17 * vA2 n p) := by
  have h1 := _root_.LinearQuerySynthesis.Refined.WireCA.V_ch_le n p
  have h2 := lin_le_v n p
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  exact W12f.le_pow_v (v := vA2 n p) (k := 49250) (a := 1) (c := 16) (by omega) (by norm_num) (by omega)

/-- **A polynomial in `V` and `N`** is below `2^{(30 + 17a + b) vA2}`. -/
theorem poly_v {a b c : ℕ} (hc : c ≤ 2 ^ 30) :
    c * (WireM.V n p (RS.rCh n p) ^ a * (2 ^ n) ^ b) ≤ 2 ^ ((30 + 17 * a + b) * vA2 n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have h1 : c ≤ 2 ^ (30 * vA2 n p) := pw_const hv hc
  have h2 : WireM.V n p (RS.rCh n p) ^ a ≤ 2 ^ ((17 * a) * vA2 n p) := by
    calc _ ≤ (2 ^ (17 * vA2 n p)) ^ a := Nat.pow_le_pow_left (V_le_v n p) a
      _ = _ := by rw [← pow_mul]; ring_nf
  have h3 : (2 ^ n) ^ b ≤ 2 ^ (b * vA2 n p) := by
    calc _ ≤ (2 ^ (1 * vA2 n p)) ^ b := Nat.pow_le_pow_left (N_le_v n p) b
      _ = _ := by rw [← pow_mul]; ring_nf
  exact pmul h1 (pmul h2 h3 le_rfl) (by omega)

/--  The envelope bounds the linear parameters (`envV`), and `r = rCh ≤ V`, `e_T ≤ V`. -/
theorem envV' : Prm.L n p ≤ WireM.V n p (RS.rCh n p) ∧ Prm.J n ≤ WireM.V n p (RS.rCh n p) ∧
    fieldDeg n ≤ WireM.V n p (RS.rCh n p) ∧ Prm.K₁ n p ≤ WireM.V n p (RS.rCh n p) ∧
    Prm.qQ n p ≤ WireM.V n p (RS.rCh n p) ∧ RS.rCh n p ≤ WireM.V n p (RS.rCh n p) ∧
    PrmB.eS n p 0 ≤ WireM.V n p (RS.rCh n p) ∧ n + p + 1 ≤ WireM.V n p (RS.rCh n p) ∧
    1 ≤ WireM.V n p (RS.rCh n p) := by
  obtain ⟨hL, hJ, hm, hK1, hq, -, -, -, hU, hX⟩ := W1k.envV n p (RS.rCh n p)
  have hV : WireM.V n p (RS.rCh n p) = GateX.U n p + RS.rCh n p := rfl
  have heS : PrmB.eS n p 0 ≤ GateX.U n p := (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0
  have hU' : GateX.U n p = 16384 * (n + p + 1) := rfl
  omega

theorem V_v' {x : ℕ} (h : x ≤ WireM.V n p (RS.rCh n p)) : x ≤ 2 ^ (17 * vA2 n p) := h.trans (V_le_v n p)

/-- `1 + L m ≤ 2 V³ ≤ 2^{81 vA2}`. -/
theorem Lm_v : 1 + Prm.L n p * fieldDeg n ≤ 2 ^ (81 * vA2 n p) := by
  obtain ⟨hL, -, hm, -, -, -, -, -, h1⟩ := envV' n p
  have h : 1 + Prm.L n p * fieldDeg n ≤ 2 * (WireM.V n p (RS.rCh n p) ^ 3 * (2 ^ n) ^ 0) := by
    have := Nat.mul_le_mul hL hm
    set V := WireM.V n p (RS.rCh n p)
    have h3 : V * V ≤ V ^ 3 := by
      calc V * V = V ^ 2 := by ring
        _ ≤ V ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h4 : 1 ≤ V ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [pow_zero, mul_one]; omega
  exact h.trans (poly_v n p (a := 3) (b := 0) (c := 2) (by norm_num))

/-- `J (1 + L m) ≤ 2^{81 vA2}`. -/
theorem JLm_v : Prm.J n * (1 + Prm.L n p * fieldDeg n) ≤ 2 ^ (81 * vA2 n p) := by
  obtain ⟨hL, hJ, hm, -, -, -, -, -, h1⟩ := envV' n p
  set V := WireM.V n p (RS.rCh n p)
  have hLm : Prm.L n p * fieldDeg n ≤ V * V := Nat.mul_le_mul hL hm
  have h3 : V ≤ V ^ 3 := Nat.le_self_pow (by norm_num) V
  have h : Prm.J n * (1 + Prm.L n p * fieldDeg n) ≤ 2 * (V ^ 3 * (2 ^ n) ^ 0) :=
    calc Prm.J n * (1 + Prm.L n p * fieldDeg n) ≤ V * (1 + V * V) := Nat.mul_le_mul hJ (by omega)
      _ = V + V ^ 3 := by ring
      _ ≤ 2 * (V ^ 3 * (2 ^ n) ^ 0) := by rw [pow_zero, mul_one]; omega
  exact h.trans (poly_v n p (a := 3) (b := 0) (c := 2) (by norm_num))

end Basic

/-! ### The numbers of a level and the bases of the chain -/

/-- The static bound of the length of a level's program at the atoms' bounds `caQF` (`T = vA2`). -/
theorem lvRE57_st_ok : ((lvRE.getD 57 (.lit 0)).st W12f.caQF).2.2.2 ≤ 1 ∧
    ((lvRE.getD 57 (.lit 0)).st W12f.caQF).2.2.1 ≤ 196 := by
  decide

section Chain

variable (n p : ℕ)

/--  **The length of the program of level `i + 1` is below `2^{196 vA2}`** (`lvg_le`, at entry `57`). -/
theorem lv57_le {i : ℕ} (hi : i < Prm.J n) : lvLen n p i ≤ 2 ^ (196 * vA2 n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hm := AE.sound hv (W12f.atomsQF n p hi) (lvRE.getD 57 (.lit 0))
  obtain ⟨hd, hc⟩ := lvRE57_st_ok
  have h2 := hm.2 (by unfold AE.dInf; omega)
  have h3 : ((lvRE.getD 57 (.lit 0)).st W12f.caQF).2.2.1 * vA2 n p ^ ((lvRE.getD 57 (.lit 0)).st W12f.caQF).2.2.2 ≤
      196 * vA2 n p := by
    refine Nat.mul_le_mul hc ?_
    calc vA2 n p ^ ((lvRE.getD 57 (.lit 0)).st W12f.caQF).2.2.2 ≤ vA2 n p ^ 1 := Nat.pow_le_pow_right hv hd
      _ = vA2 n p := pow_one _
  have e : (lvRE.map (AE.eval (aMr n p i))).getD 57 0 = lvLen n p i := by rw [lvRE_val]; rfl
  rw [← e, W12f.getD_map_lit]
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) h3)

/--  A level's number `j < 46` in closed form (`lvg_le`). -/
theorem lvj_le {i j : ℕ} (hi : i < Prm.J n) (hj : j < 46) {x : ℕ}
    (e : (lvRE.map (AE.eval (aMr n p i))).getD j 0 = x) : x ≤ 2 ^ (196 * vA2 n p) := by
  rw [← e]; exact W12f.lvg_le n p hi hj

/-- **The bases of the levels in the chain**: `bL ≤ 2^{214 vA2}`, at every level `l`. -/
theorem bL_le_v (l : ℕ) : AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) l ≤ 2 ^ (214 * vA2 n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  refine (bL_le_sum n p (Prm.J n) l).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ (197 * vA2 n p)) fun t ht => ?_).trans ?_
  · have ht' := Finset.mem_range.1 ht
    exact pw_add hv (lvj_le n p ht' (j := 45) (by norm_num) (by rw [lvRE_val]; rfl)) (lv57_le n p ht')
      (c := 196) (d := 197) (by norm_num) le_rfl (by norm_num)
  · rw [Finset.card_range, smul_eq_mul]
    exact pw_mul (V_v' n p (envV' n p).2.1) le_rfl (d := 214) (by norm_num)

end Chain

/-! ### The address width and the layout numbers -/

section Layout

variable (n p : ℕ)


theorem w5_le : OW.width n p (RS.rCh n p) + 5 ≤ 2 ^ (215 * vA2 n p) :=
  pw_add (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p) (_root_.LinearQuerySynthesis.IBC.W12f.width_v n p) (pw_const (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p) (show 5 ≤ 2 ^ 3 by norm_num))
    (c := 214) (d := 215) (by norm_num) (by norm_num) (by norm_num)

/-- `width + 5 + b₀ ≤ 2^{216 vA2}`. -/
theorem wb_le : OW.width n p (RS.rCh n p) + 5 + AddrT.b0 n p ≤ 2 ^ (216 * vA2 n p) :=
  pw_add (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p) (w5_le n p) (bL_le_v n p 0) (c := 215) (d := 216) le_rfl (by norm_num) (by norm_num)

theorem nT_le_w : WireT.nT n p (RS.rCh n p) ≤ OW.width n p (RS.rCh n p) + 5 + 2 * (255 * 255) := by
  have hK := W12j.KM_K1_le n p
  have hd : Prm.d₀ n < 256 := (Prm.ok n p).hd0'
  have hdd : Prm.d₀ n * Prm.d₀ n ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  show OW.KM n p (RS.rCh n p) + 5 + Prm.K₁ n p + 2 * (Prm.d₀ n * Prm.d₀ n) ≤ _
  omega

/-- **The input count of the terminal stage.** -/
theorem nT_v : WireT.nT n p (RS.rCh n p) ≤ 2 ^ (216 * vA2 n p) := by
  have hc : 2 * (255 * 255) ≤ 2 ^ (17 * vA2 n p) := pw_const (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p) (by norm_num)
  have := pw_add (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p) (w5_le n p) hc (c := 215) (d := 216) le_rfl (by norm_num) (by norm_num)
  have := nT_le_w n p
  omega

/-- **The input count of the row stage**: `KM + 4 + 3K₁ + J(1 + L m)`. -/
theorem nInR_v : WireR.nIn n p (RS.rCh n p) ≤ 2 ^ (217 * vA2 n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hK := W12j.KM_K1_le n p
  have hKV := V_v' n p (envV' n p).2.2.2.1
  have hnI : WireR.nIn n p (RS.rCh n p) =
      OW.KM n p (RS.rCh n p) + 4 + 3 * Prm.K₁ n p + Prm.J n * (1 + Prm.L n p * fieldDeg n) := rfl
  have h3 : 3 * Prm.K₁ n p ≤ 2 ^ (19 * vA2 n p) := pw_mul (pw_const hv (show 3 ≤ 2 ^ 2 by norm_num)) hKV (by norm_num)
  have h1 := pw_add hv h3 (JLm_v n p) (c := 214) (d := 215) (by norm_num) (by norm_num) (by norm_num)
  have := pw_add hv (w5_le n p) h1 (c := 215) (d := 217) le_rfl le_rfl (by norm_num)
  rw [hnI]; omega

/--  `iB i ≤ iB 0 + J · 3 V N² ≤ 2^{216 vA2}` for `i ≤ J` (`iB_le`). -/
theorem iB_v {i : ℕ} (hi : i ≤ Prm.J n) : WireC.iB n p (RS.rCh n p) i ≤ 2 ^ (216 * vA2 n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have h := W1k.iB_le n p (RS.rCh n p) i hi
  have hK := W12j.KM_K1_le n p
  have h0 : WireC.iB n p (RS.rCh n p) 0 = OW.KM n p (RS.rCh n p) + 5 + Prm.K₁ n p := rfl
  have hJ := (envV' n p).2.1
  set V := WireM.V n p (RS.rCh n p)
  have h2 : i * (3 * (V * (2 ^ n) ^ 2)) ≤ 3 * (V ^ 2 * (2 ^ n) ^ 2) := by
    calc i * (3 * (V * (2 ^ n) ^ 2)) ≤ V * (3 * (V * (2 ^ n) ^ 2)) := Nat.mul_le_mul_right _ (le_trans hi hJ)
      _ = 3 * (V ^ 2 * (2 ^ n) ^ 2) := by ring
  have h3 := h2.trans (poly_v n p (a := 2) (b := 2) (c := 3) (by norm_num))
  have := pw_add hv (w5_le n p) h3 (c := 215) (d := 216) le_rfl (by norm_num) (by norm_num)
  omega

/-- **The input count of the column stage.** -/
theorem nC_v : WireC.nC n p (RS.rCh n p) ≤ 2 ^ (216 * vA2 n p) := iB_v n p le_rfl

/-- **The input count of the permutation stage**: `K₁ + 4 + J N`. -/
theorem nInq_v : WireQ.nInq n p ≤ 2 ^ (50 * vA2 n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  obtain ⟨-, hJ, -, hK1, -, -, -, -, h1⟩ := envV' n p
  set V := WireM.V n p (RS.rCh n p)
  have hnI : WireQ.nInq n p = Prm.K₁ n p + 4 + Prm.J n * 2 ^ n := rfl
  have h2 : Prm.J n * 2 ^ n ≤ 1 * (V ^ 1 * (2 ^ n) ^ 1) := by
    rw [one_mul, pow_one, pow_one]; exact Nat.mul_le_mul_right _ hJ
  have h3 : Prm.K₁ n p + 4 ≤ 5 * (V ^ 1 * (2 ^ n) ^ 0) := by
    rw [pow_one, pow_zero, mul_one]; omega
  have h4 := h2.trans (poly_v n p (a := 1) (b := 1) (c := 1) (by norm_num))
  have h5 := h3.trans (poly_v n p (a := 1) (b := 0) (c := 5) (by norm_num))
  have := pw_add hv h5 h4 (c := 48) (d := 50) (by norm_num) (by norm_num) (by norm_num)
  rw [hnI]; omega

end Layout

/-! ### The source environments -/

section Src

variable (n p : ℕ)

/-- **The terminal source environment** (`K_M, n_in, m_B, p_Lb, o_A + b₀`) is bounded by `Mv`. -/
theorem envSrc1_v : W12f.NatB (W1kSrc.envSrc1 n p (RS.rCh n p)) (Mv n p) := by
  have hb := le_Mv (wb_le n p) (by norm_num)
  have hK := W12j.KM_K1_le n p
  have hO := W12j.pO_le' n p
  refine W12f.natB_envG ?_ (by simp)
  simp only [W1kSrc.prmSrc1, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl)
  · omega
  · show OW.width n p (RS.rCh n p) ≤ _; omega
  · show OW.KM n p (RS.rCh n p) + 5 + Prm.K₁ n p ≤ _; omega
  · show OW.pO n p (RS.rCh n p) + Prm.qQ n p ≤ _; omega
  · show OW.width n p (RS.rCh n p) + 5 + AddrT.b0 n p ≤ _; omega

/-- **The row source environment** (`K_M, n_in, K₁, p_Lb, p_M, p_A, o_A`) is bounded by `Mv`. -/
theorem envSrcR_v : W12f.NatB (W1kSrc.envSrcR n p (RS.rCh n p)) (Mv n p) := by
  have hb := le_Mv (w5_le n p) (by norm_num)
  have hK := W12j.KM_K1_le n p
  have hO := W12j.pO_le' n p
  refine W12f.natB_envG ?_ (by simp)
  simp only [W1kSrc.prmSrcR, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · omega
  · show OW.width n p (RS.rCh n p) ≤ _; omega
  · omega
  · show OW.pO n p (RS.rCh n p) + Prm.qQ n p ≤ _; omega
  · simp only [OW.pO, OW.pA, OW.pM] at hO ⊢; omega
  · simp only [OW.pO, OW.pA] at hO ⊢; omega
  · show OW.width n p (RS.rCh n p) + 5 ≤ _; omega

/-- The base of the stage block of level `i + 1` (`WireC.sB`): `o_A + (bL (i+1) + i n_Z) + o_B ≤ 2^{218 vA2}`. -/
theorem sB_v {i : ℕ} (hi : i < Prm.J n) : WireC.sB n p (RS.rCh n p) i ≤ 2 ^ (218 * vA2 n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have e : WireC.sB n p (RS.rCh n p) i = (OW.width n p (RS.rCh n p) + 5) + (AddrS.bL (Prm.L n p) (fieldDeg n)
      (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
      i * AddrC.nZL n p) + LevelC.oB (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) := rfl
  have hoB := lvj_le n p hi (j := 42) (by norm_num)
    (x := LevelC.oB (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p)) (by rw [lvRE_val]; rfl)
  have hiZ : i * AddrC.nZL n p ≤ 2 ^ (81 * vA2 n p) :=
    (Nat.mul_le_mul_right _ hi.le).trans (JLm_v n p)
  have h1 := pw_add hv (bL_le_v n p (i + 1)) hiZ (c := 214) (d := 215) le_rfl (by norm_num) (by norm_num)
  have h2 := pw_add hv (w5_le n p) h1 (c := 215) (d := 216) le_rfl le_rfl (by norm_num)
  have h3 := pw_add hv h2 hoB (c := 216) (d := 218) le_rfl (by norm_num) (by norm_num)
  rw [e]; exact h3

/-- `d_L i ≤ N` (the dimension of level `i + 1`). -/
theorem dL_le {i : ℕ} (hi : i < Prm.J n) : AddrC.dL n i ≤ 2 ^ n := AddrP.nl_le n hi

theorem NN_v : 2 ^ n * 2 ^ n ≤ 2 ^ (2 * vA2 n p) := pw_mul (N_le_v n p) (N_le_v n p) (by norm_num)

/-- **The column source environment** (numbers `K_M, n_in, iB 0, p_Lb`; tables: levels, `iB`, `sB`, `nWL`, `dL²`,
`phC`) is bounded by `Mv`. -/
theorem envSrcC_v : W12f.NatB (W1kSrcC.envSrcC n p (RS.rCh n p)) (Mv n p) := by
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hb := le_Mv (w5_le n p) (by norm_num)
  have hK := W12j.KM_K1_le n p
  have hO := W12j.pO_le' n p
  have hN2 := NN_v n p
  refine W12f.natB_envG ?_ ?_
  · simp only [W1kSrcC.prmSrcC, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl)
    · omega
    · show OW.width n p (RS.rCh n p) ≤ _; omega
    · show OW.KM n p (RS.rCh n p) + 5 + Prm.K₁ n p ≤ _; omega
    · show OW.pO n p (RS.rCh n p) + Prm.qQ n p ≤ _; omega
  · simp only [W1kSrcC.tabSrcC, List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl | rfl | rfl | rfl | rfl) x hx
    · have h1 := W12j.levL_lt n p (Prm.J n) x hx
      exact le_Mv (V_v' n p (h1.le.trans (envV' n p).2.1)) (by norm_num)
    all_goals
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
    · exact le_Mv (iB_v n p hi.le) (by norm_num)
    · exact le_Mv (sB_v n p hi) (by norm_num)
    · have hd := dL_le n hi
      have hdd : AddrC.dL n i * AddrC.dL n i ≤ 2 ^ (2 * vA2 n p) := (Nat.mul_le_mul hd hd).trans hN2
      have h3 : 2 * (AddrC.dL n i * AddrC.dL n i) ≤ 2 ^ (3 * vA2 n p) :=
        pw_mul (pw_const hv (show 2 ≤ 2 ^ 1 by norm_num)) hdd (by norm_num)
      exact le_Mv h3 (by norm_num)
    · have hd := dL_le n hi
      exact le_Mv ((Nat.mul_le_mul hd hd).trans hN2) (by norm_num)
    · have hd := dL_le n hi
      have hdd : AddrC.dL n i * AddrC.dL n i ≤ 2 ^ (2 * vA2 n p) := (Nat.mul_le_mul hd hd).trans hN2
      have hNW : StageC.nW (AddrC.kL n i) (AddrC.sL n i) ≤ 2 ^ (3 * vA2 n p) := by
        show 2 * ((AddrC.kL n i + AddrC.sL n i) * (AddrC.kL n i + AddrC.sL n i)) ≤ _
        exact pw_mul (pw_const hv (show 2 ≤ 2 ^ 1 by norm_num)) hdd (by norm_num)
      have hs : AddrC.sL n i ≤ 2 ^ (1 * vA2 n p) := by
        have h1 := N_le_v n p
        have h2 : AddrC.sL n i ≤ AddrC.dL n i := Nat.le_add_left _ _
        omega
      have h4 := pw_add hv hNW (Lm_v n p) (c := 81) (d := 82) (by norm_num) le_rfl (by norm_num)
      have h5 := pw_add hv h4 hs (c := 82) (d := 83) le_rfl (by norm_num) (by norm_num)
      show StageC.nW (AddrC.kL n i) (AddrC.sL n i) + AddrC.nZL n p + AddrC.sL n i ≤ _
      exact le_Mv h5 (by norm_num)

/-- **The permutation source environment** (`K₁, n_in, N_m, o_A, 1 + L m`; tables `n_l`, `bL (i+1)`, `o_C`) is
bounded by `Mv`. -/
theorem envSrcQ_v : W12f.NatB (PermQT.envSrcQ n p (RS.rCh n p)) (Mv n p) := by
  have hb := le_Mv (w5_le n p) (by norm_num)
  have hK := le_Mv (V_v' n p (envV' n p).2.2.2.1) (by norm_num)
  have hN := le_Mv (N_le_v n p) (by norm_num)
  have hLm := le_Mv (Lm_v n p) (by norm_num)
  refine W12f.natB_envG ?_ ?_
  · simp only [PermQT.prmSrcQ, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact hK
    · show OW.width n p (RS.rCh n p) ≤ _; omega
    · exact hN
    · show OW.width n p (RS.rCh n p) + 5 ≤ _; omega
    · exact hLm
  · simp only [PermQT.tabSrcQ, List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl | rfl) x hx <;> simp only [List.mem_map, List.mem_range] at hx <;>
      obtain ⟨i, hi, rfl⟩ := hx
    · have h1 := AddrP.nl_le n hi
      show dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) ≤ _
      exact le_trans h1 hN
    · exact le_Mv (bL_le_v n p (i + 1)) (by norm_num)
    · exact le_Mv (lvj_le n p hi (j := 10) (by norm_num) (by rw [lvRE_val]; rfl)) (by norm_num)

end Src

end W12q

end IBC

end LinearQuerySynthesis

