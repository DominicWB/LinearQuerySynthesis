import LinearQuerySynthesis.Consistency.Generation.Camp.W12q.PolyA2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Static

set_option autoImplicit false

/-!
With `v = vA2 n p = 1 + n + ⌈log₂(n + p + 3)⌉` (`two_pow_V`: `(n + p + 3) 2^{n+1} ≤ 2^v`, `V_ge`: `n + 3 ≤ v`):

* `nRd_le`: `nRd j ≤ 2^{16 v}`; `oRd_le`: `oRd j ≤ 2^{36 v}` for `j ≤ 2^{20 v}`; `nE_le`: `nE i ≤ 2^{204 v}`;
  `oc_le`: `oc i ≤ 2^{214 v}` (through `ocW_sum`: `oc i = oc 0 + Σ_{l<i} nE l`);
* **`atomsOK_blk`**: the 29 registers of the block meet `caS` at `T = v`; **`atomsOK_lv`**: the block of a level
  table meets `caB` at `T = Tb`; `atomsOK4`, `atomsOK4b`: `[n, p, J, d₀]`;
* **`ltS`**, **`ltB`**: a statically checked expression is below the small or the big width.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB

/-! ### The scale -/

theorem two_pow_V (n p : ℕ) : (n + p + 3) * 2 ^ (n + 1) ≤ 2 ^ vA2 n p := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (n + p + 3)
  have e : vA2 n p = (n + 1) + Nat.clog 2 (n + p + 3) := by unfold vA2; ring
  rw [e]
  calc (n + p + 3) * 2 ^ (n + 1) ≤ 2 ^ Nat.clog 2 (n + p + 3) * 2 ^ (n + 1) := Nat.mul_le_mul_right _ h
    _ = 2 ^ (n + 1 + Nat.clog 2 (n + p + 3)) := by rw [pow_add]; ring

theorem V_ge (n p : ℕ) : n + 3 ≤ vA2 n p := by
  have h : 2 ≤ Nat.clog 2 (n + p + 3) := by
    by_contra hc
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (n + p + 3)
    have h2 : 2 ^ Nat.clog 2 (n + p + 3) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold vA2; omega

theorem clog_le_self' (L : ℕ) : Nat.clog 2 (L + 1) ≤ L  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Elem.clog_two_le, *]


theorem p_le (n p : ℕ) : p ≤ 2 ^ (1 * vA2 n p) := by
  have h := two_pow_V n p
  have h1 := Nat.one_le_two_pow (n := n + 1)
  rw [one_mul]
  calc p ≤ (n + p + 3) * 1 := by omega
    _ ≤ (n + p + 3) * 2 ^ (n + 1) := Nat.mul_le_mul_left _ h1
    _ ≤ _ := h


theorem pow_mono_V {a b n p : ℕ} (h : a ≤ b) : 2 ^ (a * vA2 n p) ≤ 2 ^ (b * vA2 n p) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h)

theorem L2_le (n p : ℕ) : Prm.L n p + 2 ≤ 2 ^ (9 * vA2 n p) := by
  have hJ := Prm.J_le n
  have hc := clog_le_self' (Prm.J n)
  have hL : Prm.L n p + 2 ≤ p + 12 + 180 * n := by unfold Prm.L Prm.cJ; omega
  have hV := two_pow_V n p
  have hVg := V_ge n p
  have h1 : p + 12 + 180 * n ≤ 256 * ((n + p + 3) * 2 ^ (n + 1)) := by
    have := Nat.one_le_two_pow (n := n + 1)
    have : (n + p + 3) * 1 ≤ (n + p + 3) * 2 ^ (n + 1) := Nat.mul_le_mul_left _ this
    omega
  have h2 : 256 * 2 ^ vA2 n p ≤ 2 ^ (9 * vA2 n p) := by
    calc 256 * 2 ^ vA2 n p = 2 ^ (vA2 n p + 8) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 := Nat.mul_le_mul_left 256 hV
  omega

theorem L2_le20 (n p : ℕ) : Prm.L n p + 2 ≤ 2 ^ (20 * vA2 n p) :=
  (L2_le n p).trans (pow_mono_V (by norm_num))

theorem J_le_V (n p : ℕ) : Prm.J n ≤ 180 * vA2 n p := by
  have := Prm.J_le n; have := V_ge n p; omega

theorem dimL_le (n p k : ℕ) (hk : k ≤ Prm.J n + 1) : Prm.dimL n k ≤ 2 ^ (9 * vA2 n p) := by
  have h1 := PrmC.dimL_le' n k
  have hJ := Prm.J_le n
  have hVg := V_ge n p
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hk2 : k ≤ 256 * 2 ^ n := by omega
  have h3 : k * 2 ^ n ≤ 256 * 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ hk2
  have e : 256 * 2 ^ n * 2 ^ n = 2 ^ (2 * n + 8) := by rw [pow_add, two_mul, pow_add]; ring
  have h4 : 255 + 2 ^ (2 * n + 8) ≤ 2 ^ (2 * n + 9) := by
    have : 2 ^ (2 * n + 9) = 2 * 2 ^ (2 * n + 8) := by rw [pow_succ]; ring
    have : 256 ≤ 2 ^ (2 * n + 8) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega :
      8 ≤ 2 * n + 8))
    omega
  have h5 : 2 ^ (2 * n + 9) ≤ 2 ^ (9 * vA2 n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem s_le (n p k : ℕ) : Prm.s n k ≤ 2 ^ (1 * vA2 n p) := (AsmT.s_le_top n k).trans (_root_.LinearQuerySynthesis.IBC.W12q.N_le_v n p)

theorem itS_le' (n p u : ℕ) : itS n u ≤ 2 ^ (1 * vA2 n p) := (itS_le n u).trans (_root_.LinearQuerySynthesis.IBC.W12q.N_le_v n p)

theorem tt_le (n p i j : ℕ) : (PrmC.dP0 n p i).tt j ≤ 2 ^ (1 * vA2 n p) :=
  (Nat.min_le_left _ _).trans (s_le n p (i + 1))

/-! ### Meeting bounds -/

theorem mE {T v c : ℕ} (h : v ≤ 2 ^ (c * T)) : Meets T v (0, dInf, c, 1) := meets_exp (by rw [pow_one]; exact h)

theorem m0 {T : ℕ} : Meets T 0 (0, 0, 0, 0) := ⟨fun _ => by simp, fun _ => by simp⟩

theorem m1 : type_of% @_root_.LinearQuerySynthesis.Gen.PrmC.meets_T :=
  @_root_.LinearQuerySynthesis.Gen.PrmC.meets_T

theorem mJ {T v : ℕ} (hT : 3 ≤ T) (h : v ≤ 180 * T) : Meets T v (180, 1, 8, 1) := by
  refine ⟨fun _ => by show v ≤ 180 * T ^ 1; rw [pow_one]; exact h, fun _ => ?_⟩
  show v ≤ 2 ^ (8 * T ^ 1)
  rw [pow_one]
  have h1 : T < 2 ^ T := Nat.lt_two_pow_self
  have h2 : 2 ^ (8 * T) = 2 ^ T * 2 ^ (7 * T) := by rw [← pow_add]; ring_nf
  have h3 : 2 ^ 21 ≤ 2 ^ (7 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : T * 2 ^ 21 ≤ 2 ^ T * 2 ^ (7 * T) := Nat.mul_le_mul h1.le h3
  omega

theorem meets_mono {T T' v : ℕ} {x : SB} (h : Meets T v x) (hT : T ≤ T') : Meets T' v x :=
  ⟨fun hd => (h.1 hd).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT _)),
   fun hd => (h.2 hd).trans (Nat.pow_le_pow_right (by norm_num)
     (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT _)))⟩

theorem meets_zero {T : ℕ} (x : SB) : Meets T 0 x  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.PrmC.meets_zero, *]

/-- A prefix of a list meets the bounds of the list. -/
theorem atomsOK_prefix {T : ℕ} {L₁ L₂ : List ℕ} {ca : List SB} (h : AtomsOK T (L₁ ++ L₂) ca) :
    AtomsOK T L₁ ca := fun i => by
  by_cases hi : i < L₁.length
  · have := h i; rwa [List.getD_append _ _ _ _ hi] at this
  · rw [List.getD_eq_default L₁ 0 (by omega)]; exact meets_zero _

/-! ### `[n, p, J, d₀]` -/

theorem atomsOK4 (n p : ℕ) : AtomsOK (vA2 n p) [n, p, Prm.J n, Prm.d₀ n] ca4 := by
  have hV := V_ge n p
  exact atomsOK_cons (_root_.LinearQuerySynthesis.Gen.PrmC.meets_T (by omega)) (atomsOK_cons (mE (p_le n p)) (atomsOK_cons (mJ (by omega) (J_le_V n p))
    (atomsOK_cons (meets_255 (by have := PrmC.d0_lt n; omega)) atomsOK_nil)))

theorem atomsOK4b (n p : ℕ) : AtomsOK (Prm.Tb n p) [n, p, Prm.J n, Prm.d₀ n] ca4b := by
  obtain ⟨hn, hJ, -⟩ := Prm.Tb_facts n p
  have hp : p ≤ Prm.Tb n p := by unfold Prm.Tb; omega
  exact atomsOK_cons (_root_.LinearQuerySynthesis.Gen.PrmC.meets_T (by omega)) (atomsOK_cons (_root_.LinearQuerySynthesis.Gen.PrmC.meets_T hp) (atomsOK_cons (_root_.LinearQuerySynthesis.Gen.PrmC.meets_T (by omega))
    (atomsOK_cons (meets_255 (by have := PrmC.d0_lt n; omega)) atomsOK_nil)))

theorem oc0_le (n p : ℕ) : WireR.oc n p (RS.rCh n p) 0 ≤ 2 ^ (214 * vA2 n p) := by
  have h := (sound (by have := V_ge n p; omega) (atomsOK4 n p) oc0E).2
  rw [oc0E_st, oc0E_val] at h
  have h' := h (by decide)
  rw [pow_one] at h'
  exact h'.trans (pow_mono_V (by norm_num))

/-! ### The block, small -/

theorem atomsOK_blk {n p y i j oc r1 r2 a jj tt t : ℕ} (hi : i ≤ Prm.J n)
    (hy : y ≤ 2 ^ (20 * vA2 n p)) (hj : j ≤ 2 ^ (20 * vA2 n p)) (hoc : oc ≤ 2 ^ (214 * vA2 n p))
    (hr1 : r1 ≤ 2 ^ (36 * vA2 n p)) (hr2 : r2 ≤ 2 ^ (36 * vA2 n p)) (ha : a ≤ 2 ^ (36 * vA2 n p))
    (hjj : jj ≤ 2 ^ (20 * vA2 n p)) (htt : tt ≤ 2 ^ (1 * vA2 n p)) (ht : t ≤ 2 ^ (16 * vA2 n p)) :
    AtomsOK (vA2 n p) (b25 n p y i j oc r1 r2 ++ [a, jj, tt, t]) caS := by
  have hV := V_ge n p
  have hJ := J_le_V n p
  have hd := PrmC.d0_lt n
  show AtomsOK (vA2 n p) [WireR.oc n p (RS.rCh n p) 0, n, p, Prm.J n, Prm.d₀ n, y, i,
    itS n (Prm.J n - i), itS n (Prm.J n - i - 1), itS n (Prm.J n - i - 1 - 1), n, p, Prm.J n, 0, Prm.d₀ n, i,
    Prm.dimL n i, Prm.s n (i + 1), Prm.dimL n (i + 1), Prm.s n (i + 2), 0, j, oc, r1, r2, a, jj, tt, t]
    [(0, dInf, 214, 1), (1, 1, 1, 1), (0, dInf, 1, 1), (180, 1, 8, 1), (255, 0, 8, 0), (0, dInf, 20, 1),
     (180, 1, 8, 1), (0, dInf, 1, 1), (0, dInf, 1, 1), (0, dInf, 1, 1),
     (1, 1, 1, 1), (0, dInf, 1, 1), (180, 1, 8, 1), (0, 0, 0, 0), (255, 0, 8, 0), (180, 1, 8, 1),
     (0, dInf, 9, 1), (0, dInf, 1, 1), (0, dInf, 9, 1), (0, dInf, 1, 1), (0, 0, 0, 0),
     (0, dInf, 20, 1), (0, dInf, 214, 1), (0, dInf, 36, 1), (0, dInf, 36, 1), (0, dInf, 36, 1),
     (0, dInf, 20, 1), (0, dInf, 1, 1), (0, dInf, 16, 1)]
  refine atomsOK_cons (mE (oc0_le n p)) (atomsOK_cons (_root_.LinearQuerySynthesis.Gen.PrmC.meets_T (by omega)) (atomsOK_cons (mE (p_le n p))
    (atomsOK_cons (mJ (by omega) hJ) (atomsOK_cons (meets_255 (by omega)) (atomsOK_cons (mE hy)
    (atomsOK_cons (mJ (by omega) (by omega)) (atomsOK_cons (mE (itS_le' n p _)) (atomsOK_cons (mE (itS_le' n p _))
    (atomsOK_cons (mE (itS_le' n p _)) ?_)))))))))
  refine atomsOK_cons (_root_.LinearQuerySynthesis.Gen.PrmC.meets_T (by omega)) (atomsOK_cons (mE (p_le n p)) (atomsOK_cons (mJ (by omega) hJ)
    (atomsOK_cons m0 (atomsOK_cons (meets_255 (by omega)) (atomsOK_cons (mJ (by omega) (by omega))
    (atomsOK_cons (mE (dimL_le n p i (by omega))) (atomsOK_cons (mE (s_le n p _))
    (atomsOK_cons (mE (dimL_le n p (i + 1) (by omega))) (atomsOK_cons (mE (s_le n p _))
    (atomsOK_cons m0 ?_))))))))))
  exact atomsOK_cons (mE hj) (atomsOK_cons (mE hoc) (atomsOK_cons (mE hr1) (atomsOK_cons (mE hr2)
    (atomsOK_cons (mE ha) (atomsOK_cons (mE hjj) (atomsOK_cons (mE htt) (atomsOK_cons (mE ht) atomsOK_nil)))))))

theorem nRd_le {n p i jj : ℕ} (hi : i ≤ Prm.J n) (hjj : jj ≤ 2 ^ (20 * vA2 n p)) :
    (PrmC.dP0 n p i).nRd jj ≤ 2 ^ (16 * vA2 n p) := by
  have hA := atomsOK_blk (y := 0) (j := 0) (oc := 0) (r1 := 0) (r2 := 0) (a := 0) (jj := jj)
    (tt := (PrmC.dP0 n p i).tt jj) (t := 0) hi (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) hjj (tt_le n p i jj) (Nat.zero_le _)
  have hA' : AtomsOK (vA2 n p) (b25 n p 0 i 0 0 0 0 ++ [0, jj, (PrmC.dP0 n p i).tt jj]) caS :=
    atomsOK_prefix (L₂ := [0]) (by rw [List.append_assoc]; exact hA)
  have h := (sound (by have := V_ge n p; omega) hA' nrdE).2
  rw [nrdE_st, nrdE_val] at h
  have h' := h (by decide)
  dsimp only at h'
  rw [pow_one] at h'
  exact h'

theorem oRd_le {n p i j : ℕ} (hi : i ≤ Prm.J n) (hj : j ≤ 2 ^ (20 * vA2 n p)) :
    (PrmC.dP0 n p i).oRd j ≤ 2 ^ (36 * vA2 n p) := by
  have hT : 1 ≤ vA2 n p := by have := V_ge n p; omega
  have h := meets_sum hT (m := j) (f := fun t => (PrmC.dP0 n p i).nRd t) (mE hj)
    (fun t ht => mE (nRd_le hi (by omega)))
  rw [← PrmC.oRd_sum] at h
  have h' := h.2 (by decide)
  dsimp only [mulB] at h'
  rw [show (20 + 16) * vA2 n p ^ Max.max 1 1 = 36 * vA2 n p by norm_num] at h'
  exact h'

theorem oRdL_le {n p i : ℕ} (hi : i ≤ Prm.J n) : PrmC.oRdL n p i ≤ 2 ^ (36 * vA2 n p) :=
  oRd_le hi (by have := L2_le20 n p; show Prm.L n p + 1 ≤ _; omega)

theorem nE_le {n p i : ℕ} (hi : i ≤ Prm.J n) : WireR.nE n p (RS.rCh n p) i ≤ 2 ^ (204 * vA2 n p) := by
  have hA := atomsOK_blk (y := 0) (j := 0) (oc := 0) (r1 := PrmC.oRdL n p i) (r2 := 0) (a := 0) (jj := 0)
    (tt := 0) (t := 0) hi (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (oRdL_le hi) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have h := (sound (by have := V_ge n p; omega) (atomsOK_prefix hA) nEE).2
  rw [nEE_st, nEE_val] at h
  have h' := h (by decide)
  dsimp only at h'
  rw [pow_one] at h'
  exact h'

theorem ocW_sum (n p r : ℕ) : ∀ i, WireR.oc n p r i = WireR.oc n p r 0 + ∑ l ∈ Finset.range i, WireR.nE n p r l
  | 0 => by simp
  | i + 1 => by
    rw [show WireR.oc n p r (i + 1) = WireR.oc n p r i + WireR.nE n p r i from rfl, ocW_sum n p r i,
      Finset.sum_range_succ]; ring

theorem oc_le {n p i : ℕ} (hi : i ≤ Prm.J n) : WireR.oc n p (RS.rCh n p) i ≤ 2 ^ (214 * vA2 n p) := by
  have hT : 1 ≤ vA2 n p := by have := V_ge n p; omega
  have h0 := (sound hT (atomsOK4 n p) oc0E)
  rw [oc0E_st, oc0E_val, ← oc0_eq] at h0
  have h := meets_addB hT h0 (meets_sum hT (m := i) (f := fun l => WireR.nE n p (RS.rCh n p) l)
    (mJ (by have := V_ge n p; omega) (by have := J_le_V n p; omega))
    (fun l hl => (sound hT (atomsOK_prefix (atomsOK_blk (i := l) (y := 0) (j := 0) (oc := 0) (r1 := PrmC.oRdL n p l)
      (r2 := 0) (a := 0) (jj := 0) (tt := 0) (t := 0) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (oRdL_le (by omega)) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)))
      nEE |> fun m => by rw [nEE_st, nEE_val] at m; exact m)))
  rw [← ocW_sum] at h
  have h' := h.2 (by decide)
  dsimp only [addB, mulB] at h'
  rw [show (Max.max 199 (8 + 204) + 1) * vA2 n p ^ Max.max 1 (Max.max 1 1) = 213 * vA2 n p by norm_num] at h'
  exact h'.trans (pow_mono_V (by norm_num))

/-! ### The block of a level table, big -/

theorem atomsOK_lv {n p i : ℕ} (hi : i < Prm.J n) :
    AtomsOK (Prm.Tb n p) (b25 n p i i 0 (WireR.oc n p (RS.rCh n p) i) (PrmC.oRdL n p i) 0) caB := by
  have hV := V_ge n p
  have hVT := _root_.LinearQuerySynthesis.IBC.W12f.v_le_Tb n p
  obtain ⟨hn, hJ, -⟩ := Prm.Tb_facts n p
  have hp : p ≤ Prm.Tb n p := by unfold Prm.Tb; omega
  have hd := PrmC.d0_lt n
  have hJT : Prm.J n ≤ 180 * Prm.Tb n p := by omega
  have hT3 : 3 ≤ Prm.Tb n p := by omega
  have mm : ∀ {v c : ℕ}, v ≤ 2 ^ (c * vA2 n p) → Meets (Prm.Tb n p) v (0, dInf, c, 1) :=
    fun h => meets_mono (mE h) hVT
  show AtomsOK (Prm.Tb n p) [WireR.oc n p (RS.rCh n p) 0, n, p, Prm.J n, Prm.d₀ n, i, i,
    itS n (Prm.J n - i), itS n (Prm.J n - i - 1), itS n (Prm.J n - i - 1 - 1), n, p, Prm.J n, 0, Prm.d₀ n, i,
    Prm.dimL n i, Prm.s n (i + 1), Prm.dimL n (i + 1), Prm.s n (i + 2), 0, 0, WireR.oc n p (RS.rCh n p) i,
    PrmC.oRdL n p i, 0]
    [(0, dInf, 214, 1), (1, 1, 1, 1), (1, 1, 1, 1), (180, 1, 8, 1), (255, 0, 8, 0), (1, 1, 1, 1),
     (180, 1, 8, 1), (0, dInf, 1, 1), (0, dInf, 1, 1), (0, dInf, 1, 1),
     (1, 1, 1, 1), (1, 1, 1, 1), (180, 1, 8, 1), (0, 0, 0, 0), (255, 0, 8, 0), (180, 1, 8, 1),
     (0, dInf, 9, 1), (0, dInf, 1, 1), (0, dInf, 9, 1), (0, dInf, 1, 1), (0, 0, 0, 0),
     (0, 0, 0, 0), (0, dInf, 214, 1), (0, dInf, 36, 1), (0, 0, 0, 0)]
  refine atomsOK_cons (mm (oc0_le n p)) (atomsOK_cons (_root_.LinearQuerySynthesis.Gen.PrmC.meets_T (by omega)) (atomsOK_cons (_root_.LinearQuerySynthesis.Gen.PrmC.meets_T hp)
    (atomsOK_cons (mJ hT3 hJT) (atomsOK_cons (meets_255 (by omega)) (atomsOK_cons (_root_.LinearQuerySynthesis.Gen.PrmC.meets_T (by omega))
    (atomsOK_cons (mJ hT3 (by omega)) (atomsOK_cons (mm (itS_le' n p _)) (atomsOK_cons (mm (itS_le' n p _))
    (atomsOK_cons (mm (itS_le' n p _)) ?_)))))))))
  refine atomsOK_cons (_root_.LinearQuerySynthesis.Gen.PrmC.meets_T (by omega)) (atomsOK_cons (_root_.LinearQuerySynthesis.Gen.PrmC.meets_T hp) (atomsOK_cons (mJ hT3 hJT)
    (atomsOK_cons m0 (atomsOK_cons (meets_255 (by omega)) (atomsOK_cons (mJ hT3 (by omega))
    (atomsOK_cons (mm (dimL_le n p i (by omega))) (atomsOK_cons (mm (s_le n p _))
    (atomsOK_cons (mm (dimL_le n p (i + 1) (by omega))) (atomsOK_cons (mm (s_le n p _))
    (atomsOK_cons m0 ?_))))))))))
  exact atomsOK_cons m0 (atomsOK_cons (mm (oc_le hi.le)) (atomsOK_cons (mm (oRdL_le hi.le))
    (atomsOK_cons m0 atomsOK_nil)))

/-! ### The widths -/

/-- **Small width**: a statically checked expression over atoms meeting `caS` at `T = vA2`. -/
theorem ltS {n p : ℕ} {as : List ℕ} {ca : List SB} (hA : AtomsOK (vA2 n p) as ca) (e : AE)
    (hw : e.wf 1 ca = true) (hm : e.mx ca ≤ 256) : e.Lt as (Zs n p) := by
  have h := lt_of_static (by have := V_ge n p; omega) hA (by decide : (1 : ℕ) < dInf) e hw hm
  rw [pow_one] at h; exact h

/-- **Big width**: a statically checked expression over atoms meeting `caB` (or `ca4b`) at `T = Tb`. -/
theorem ltB {n p : ℕ} {as : List ℕ} {ca : List SB} (hA : AtomsOK (Prm.Tb n p) as ca) (e : AE)
    (hw : e.wf 1 ca = true) (hm : e.mx ca ≤ 1048576) : e.Lt as (Zb n p) := by
  have h := lt_of_static (by have := Prm.Tb_pos n p; omega) hA (by decide : (1 : ℕ) < dInf) e hw hm
  rw [pow_one] at h; exact h

end W1ge

end IBC

end LinearQuerySynthesis
