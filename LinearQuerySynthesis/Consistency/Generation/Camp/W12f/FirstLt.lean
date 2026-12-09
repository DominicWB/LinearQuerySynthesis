import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.CampW9a.ColSize
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.PermV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.ChainV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.PhCut
import LinearQuerySynthesis.Refined.GenCost1

set_option autoImplicit false

/-!
# The natural numbers of the first stage at index width `vA2`

**The O(log)-bit check.** Every natural-number template value of the first stage (the numbers `en` and the
natural tables `tn` of every step's environment, hence by the crude bounds `cdA ≤ (431, 3)` every intermediate
natural number of every template outside `.cst`) is below `2^(c vA2)`:

* the numbers of a level of the chain, `lvRE` entries `0 … 45` (all the numbers of the seven level environments
  and of the chain adapter): the package's static bounds (`AE.st`, `AE.sound`) at `T = vA2` with atom bounds
  `caQF` (`n ≤ T`, `p, dim, s ≤ 2^T`, `J, i ≤ 180 T`, `d₀ ≤ 255`) give `≤ 2^(196 vA2)` (`lvg_le`, by `decide`);
* the decoder (`envDecW`) and the inputs of the chain (`envAdW`): wire positions `≤ OW.width ≤ 19 V⁴`, `V ≤ 49250
  (n + p + 1)`, the chain's input count `n_Ch ≤ 2 U³ + 2 N²`, the grid widths, offsets `regOff ≤ g_W` and `eu ≤
  1 + L`: all `≤ 2^(200 vA2)` (`decW_nat`, `adW_nat`).

No natural-number template value is wide. The wide values (`2^b_s`, `2^K`, `2^q`, `2^f`, `2^b`, the phase roots,
the code coefficients, the matrix words, the decoder's `2^i`) are all integer constants (`.cst`, `ez`/`tz`).

**`first_ltv`**: `CoreInV.ltv` at `Zw = vA2` with `c = 6009`, for every step of `firstSteps`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12f

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 Gen.PrmC

theorem natB_envLZ {lp : List ℕ} {lz : List ℤ} {tz : ℕ → ℕ → ℤ} {M : ℕ} (h : ∀ x ∈ lp, x ≤ M) :
    NatB (envLZ lp lz tz) M :=
  ⟨fun i => getD_le_of h i, fun _ _ => Nat.zero_le _⟩

theorem natB_envG {lp : List ℕ} {lz : List ℤ} {tns : List (List ℕ)} {tzs : List (List ℤ)} {M : ℕ}
    (h1 : ∀ x ∈ lp, x ≤ M) (h3 : ∀ l ∈ tns, ∀ x ∈ l, x ≤ M) : NatB (envG lp lz tns tzs) M := by
  refine ⟨fun i => getD_le_of h1 i, fun t i => ?_⟩
  show (tns.getD t []).getD i 0 ≤ M
  rcases Nat.lt_or_ge t tns.length with ht | ht
  · rw [List.getD_eq_getElem _ _ ht]; exact getD_le_of (h3 _ (List.getElem_mem ht)) i
  · rw [List.getD_eq_default _ _ ht]; simp

theorem envB_cut1 {E : Env} {M : ℕ} (h : EnvB E M) : EnvB (cut1 E) M := by
  refine ⟨h.1, h.2.1, fun t i => ?_⟩
  show ((if t = 0 then E.tz 0 i else 0) : ℤ).natAbs ≤ M
  split_ifs
  · exact h.2.2 0 i
  · simp

/-! ### The numbers of a level: static bounds at `T = vA2` -/

/-- **The bounds of the atoms `aMr n p i`** at `T = vA2 n p`. -/
def caQF : List AE.SB := [(1, 1, 1, 1), (0, AE.dInf, 1, 1), (180, 1, 9, 1), (0, 0, 0, 0), (255, 0, 8, 0),
  (180, 1, 9, 1), (0, AE.dInf, 1, 1), (0, AE.dInf, 1, 1), (0, AE.dInf, 1, 1), (0, AE.dInf, 1, 1), (0, 0, 0, 0)]

theorem meets_lin {T v : ℕ} (hT : 1 ≤ T) (h : v ≤ 180 * T) : AE.Meets T v (180, 1, 9, 1) := by
  have h1 : T < 2 ^ T := Nat.lt_two_pow_self
  have h2 : 2 ^ (8 + T) ≤ 2 ^ (9 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (8 + T) = 256 * 2 ^ T := by rw [pow_add]; norm_num
  exact ⟨fun _ => by simpa using h, fun _ => by simp only [pow_one]; omega⟩

theorem atomsQF (n p : ℕ) {i : ℕ} (hi : i < Prm.J n) : AE.AtomsOK (vA2 n p) (aMr n p i) caQF := by
  have hv := v_pos n p
  have hnv := n_le_v n p
  obtain ⟨hb, hN⟩ := two_pow_v n p
  have hJ := Prm.J_le n
  have hN' : ∀ x, x ≤ 2 ^ n → x ≤ 2 ^ (1 * vA2 n p ^ 1) := fun x hx => by rw [one_mul, pow_one]; omega
  unfold aMr caQF
  exact atomsOK_cons (meets_T hnv) (atomsOK_cons (meets_exp (by rw [one_mul, pow_one]; omega)) (atomsOK_cons (meets_lin hv (by omega))
    (atomsOK_cons (meets_zero _ _) (atomsOK_cons (meets_255 (by have := d0_lt n; omega))
    (atomsOK_cons (meets_lin hv (by omega)) (atomsOK_cons (meets_exp (hN' _ (dimR_le_N n hi.le)))
    (atomsOK_cons (meets_exp (hN' _ (s_le_N n _))) (atomsOK_cons (meets_exp (hN' _ (dimR_le_N n hi)))
    (atomsOK_cons (meets_exp (hN' _ (s_le_N n _))) (atomsOK_cons (meets_zero _ _) atomsOK_nil))))))))))

/-- The static bounds of the numbers `0 … 45` of a level: exponential, degree `≤ 1`, coefficient `≤ 196`. -/
theorem lvRE_st_ok : ∀ j < 46, ((lvRE.getD j (.lit 0)).st caQF).2.2.2 ≤ 1 ∧
    ((lvRE.getD j (.lit 0)).st caQF).2.2.1 ≤ 196 := by
  decide

theorem getD_map_lit (as : List ℕ) : ∀ (l : List AE) (j : ℕ), (l.map (AE.eval as)).getD j 0 = (l.getD j (.lit 0)).eval as
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, j + 1 => getD_map_lit as l j

/-- **The numbers `0 … 45` of level `i` are below `2^(196 vA2)`.** -/
theorem lvg_le (n p : ℕ) {i : ℕ} (hi : i < Prm.J n) {j : ℕ} (hj : j < 46) :
    (lvRE.map (AE.eval (aMr n p i))).getD j 0 ≤ 2 ^ (196 * vA2 n p) := by
  have hv := v_pos n p
  have hm := AE.sound hv (atomsQF n p hi) (lvRE.getD j (.lit 0))
  obtain ⟨hd, hc⟩ := lvRE_st_ok j hj
  have h2 := hm.2 (by unfold AE.dInf; omega)
  have h3 : ((lvRE.getD j (.lit 0)).st caQF).2.2.1 * vA2 n p ^ ((lvRE.getD j (.lit 0)).st caQF).2.2.2 ≤
      196 * vA2 n p := by
    refine Nat.mul_le_mul hc ?_
    calc vA2 n p ^ ((lvRE.getD j (.lit 0)).st caQF).2.2.2 ≤ vA2 n p ^ 1 := Nat.pow_le_pow_right hv hd
      _ = vA2 n p := pow_one _
  rw [getD_map_lit]
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) h3)

/-! ### The environments of the chain (cut) -/

theorem natB_cut1 {E : Env} {M : ℕ} (h : NatB E M) : NatB (cut1 E) M := h

/-- **The natural numbers of every environment of level `l` of the cut chain are below `2^(200 vA2)`.** -/
theorem chCut_nat (n p : ℕ) {l : ℕ} (hl : l < Prm.J n) :
    LvNat ((chCut n p).lv l) (2 ^ (200 * vA2 n p)) ∧ NatB ((chCut n p).Ead l) (2 ^ (200 * vA2 n p)) := by
  have hg : ∀ j < 46, ((lvDs n p).getD l ([], (0, 0), [])).1.getD j 0 ≤ 2 ^ (200 * vA2 n p) := by
    intro j hj
    rw [lvDs_get n p hl]
    exact (lvg_le n p hl hj).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨⟨natB_envLZ ?_, natB_envLZ ?_, natB_cut1 (natB_envLZ ?_), natB_envLZ ?_, natB_envLZ ?_,
    natB_envLZ ?_⟩, natB_envLZ ?_⟩
  all_goals simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  all_goals (repeat' apply And.intro)
  all_goals exact hg _ (by norm_num)

theorem lvFit_cut {V : LvT.LvEnvs} {c M Z : ℕ} (h : LvT.LvFit V c M Z) :
    LvT.LvFit { V with st := { V.st with Eph := cut1 V.st.Eph } } c M Z :=
  ⟨h.bsel, h.bad, h.tsel, h.tad, h.hnZ, h.hoB, ⟨envB_cut1 h.st.bph, h.st.bad, h.st.bch, h.st.bcl, h.st.tph,
    h.st.tad, h.st.tch, h.st.tcl, h.st.hnW, h.st.hoG⟩⟩

/-- **The cut chain fits as the chain does.** -/
theorem chFit_cut (n p : ℕ) {M Z : ℕ} : ∀ i c, LvT.ChFit (chEnvsOf (lvDs n p)) M Z i c →
    LvT.ChFit (chCut n p) M Z i c
  | 0, _, _ => trivial
  | i + 1, c, h => by
    obtain ⟨hl, hb, ht, hsh, hc, hrest⟩ := h
    exact ⟨lvFit_cut hl, hb, ht, hsh, hc, chFit_cut n p i _ hrest⟩

/-! ### The decoder and the inputs of the chain -/

/-- The wire layout's width is below `2^(71 vA2)` at `r = rCh n p`. -/
theorem width_v (n p : ℕ) : OW.width n p (RS.rCh n p) ≤ 2 ^ (71 * vA2 n p) := by
  have h1 := WireM.widthW_le n p (RS.rCh n p)
  have h2 := _root_.LinearQuerySynthesis.Refined.WireCA.V_ch_le n p
  obtain ⟨hb, -⟩ := two_pow_v n p
  have hv := v_pos n p
  have h3 : WireM.V n p (RS.rCh n p) ≤ 49250 * 2 ^ vA2 n p := by omega
  have h4 : WireM.V n p (RS.rCh n p) ^ 4 ≤ (49250 * 2 ^ vA2 n p) ^ 4 := Nat.pow_le_pow_left h3 4
  have e : (49250 * 2 ^ vA2 n p) ^ 4 = 49250 ^ 4 * 2 ^ (4 * vA2 n p) := by rw [mul_pow, ← pow_mul]; ring_nf
  have hc : 19 * 49250 ^ 4 ≤ 2 ^ 67 := by norm_num
  calc OW.width n p (RS.rCh n p) ≤ 19 * WireM.V n p (RS.rCh n p) ^ 4 := h1
    _ ≤ 19 * (49250 ^ 4 * 2 ^ (4 * vA2 n p)) := by rw [← e]; exact Nat.mul_le_mul_left _ h4
    _ = (19 * 49250 ^ 4) * 2 ^ (4 * vA2 n p) := by ring
    _ ≤ 2 ^ (71 * vA2 n p) := le_pow_v le_rfl hc (by omega)

/-- **The numbers of the decoder are below `2^(200 vA2)`.** -/
theorem decW_nat (n p : ℕ) : NatB (FirstWT.envDecW n p (RS.rCh n p)) (2 ^ (200 * vA2 n p)) := by
  have hw := width_v n p
  have hO := W12fE.pO_le n p (RS.rCh n p)
  have hv := v_pos n p
  obtain ⟨hb, -⟩ := two_pow_v n p
  have hjW : OW.jW n ≤ Prm.J n := Nat.size_le.2 Nat.lt_two_pow_self
  have hJ := GateX.J_le n p
  have hW := GateX.Wh_le n p
  have hX : 2 ^ (71 * vA2 n p) ≤ 2 ^ (200 * vA2 n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hl : ∀ x, x ≤ 11182 * (n + p + 1) → x ≤ 2 ^ (200 * vA2 n p) := fun x hx =>
    le_pow_v (v := vA2 n p) (k := 11182) (a := 1) (c := 14) (by rw [one_mul]; omega) (by norm_num) (by omega)
  refine natB_envG ?_ (by simp)
  simp only [FirstWT.prmDecW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  simp only [OW.pO, OW.pA, OW.pM, OW.pX, OW.pC] at hO
  refine ⟨hl _ (by omega), ?_, hl _ (by omega), ?_, ?_, ?_, ?_, ?_, hl _ (by omega), ?_⟩
  all_goals first
    | (show OW.width n p (RS.rCh n p) ≤ _; omega)
    | (simp only [OW.pO, OW.pA, OW.pM, OW.pX, OW.pC]; omega)
    | omega

/-- **The numbers and natural tables of the inputs of the chain are below `2^(200 vA2)`.** -/
theorem adW_nat (n p : ℕ) (mw : List ℤ) : NatB (FirstWT.envAdW n p (RS.rCh n p) mw) (2 ^ (200 * vA2 n p)) := by
  have hw := width_v n p
  have hH := W12fE.pH_le n p (RS.rCh n p)
  have hv := v_pos n p
  obtain ⟨hb, hN⟩ := two_pow_v n p
  set v := vA2 n p
  have hX : 2 ^ (71 * v) ≤ 2 ^ (200 * v) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hJ := GateX.J_le n p
  have hL := GateX.L_le n p
  have hm := GateX.m_le n p
  have hes := GateX.es_le n p
  have hCh := GateX.nCh_le n p
  have hg := GateX.bgrid_le n p
  have hU : GateX.U n p ≤ 16384 * 2 ^ v := by unfold GateX.U; omega
  have e2 : 2 ^ (2 * v) = 2 ^ v * 2 ^ v := by rw [two_mul, pow_add]
  have e3 : 2 ^ (3 * v) = 2 ^ v * (2 ^ v * 2 ^ v) := by
    rw [show 3 * v = v + (v + v) by ring, pow_add, pow_add]
  have h1v : 1 ≤ 2 ^ v := Nat.one_le_two_pow
  have hv12 : 2 ^ v ≤ 2 ^ v * 2 ^ v := Nat.le_mul_of_pos_left _ h1v
  have hv23 : 2 ^ v * 2 ^ v ≤ 2 ^ v * (2 ^ v * 2 ^ v) := Nat.le_mul_of_pos_left _ h1v
  -- the grid width and the cubes of `U`
  have hU3 : GateX.U n p * (GateX.U n p * GateX.U n p) ≤ 2 ^ 42 * 2 ^ (3 * v) := by
    rw [e3]
    calc GateX.U n p * (GateX.U n p * GateX.U n p) ≤ (16384 * 2 ^ v) * ((16384 * 2 ^ v) * (16384 * 2 ^ v)) :=
          Nat.mul_le_mul hU (Nat.mul_le_mul hU hU)
      _ = 2 ^ 42 * (2 ^ v * (2 ^ v * 2 ^ v)) := by ring
  have hgW : OW.gW n p ≤ 2 ^ 43 * 2 ^ (3 * v) := by
    have : GateX.U n p ≤ 2 ^ 42 * 2 ^ (3 * v) := by
      rw [e3]; have : (16384 : ℕ) ≤ 2 ^ 42 := by norm_num
      calc GateX.U n p ≤ 16384 * 2 ^ v := hU
        _ ≤ 2 ^ 42 * (2 ^ v * (2 ^ v * 2 ^ v)) := Nat.mul_le_mul this (hv12.trans hv23)
    show bgridBits _ _ ≤ _; omega
  have hgM : OW.gW n p ≤ 2 ^ (200 * v) := le_pow_v (k := 2 ^ 43) (a := 3) (c := 43) hgW le_rfl (by omega)
  have hU2 : GateX.U n p ^ 3 ≤ 2 ^ 42 * 2 ^ (3 * v) := by
    have : GateX.U n p ^ 3 = GateX.U n p * (GateX.U n p * GateX.U n p) := by ring
    omega
  have hN2 : 2 ^ n * 2 ^ n ≤ 2 ^ (3 * v) := by
    rw [e3]; exact (Nat.mul_le_mul (by omega : 2 ^ n ≤ 2 ^ v) (by omega : 2 ^ n ≤ 2 ^ v)).trans hv23
  have hnZ : WireP.nZ n p ≤ 192 * (2 ^ v * 2 ^ v) := by
    have : Prm.L n p * fieldDeg n ≤ (191 * 2 ^ v) * 2 ^ v := Nat.mul_le_mul (by omega) (by omega)
    show 1 + Prm.L n p * fieldDeg n ≤ _
    have e : (191 * 2 ^ v) * 2 ^ v = 191 * (2 ^ v * 2 ^ v) := by ring
    omega
  have hJnZ : Prm.J n * WireP.nZ n p ≤ 2 ^ 16 * 2 ^ (3 * v) := by
    rw [e3]
    calc Prm.J n * WireP.nZ n p ≤ (180 * 2 ^ v) * (192 * (2 ^ v * 2 ^ v)) := Nat.mul_le_mul (by omega) hnZ
      _ ≤ 2 ^ 16 * (2 ^ v * (2 ^ v * 2 ^ v)) := by
        have e : (180 * 2 ^ v) * (192 * (2 ^ v * 2 ^ v)) = 34560 * (2 ^ v * (2 ^ v * 2 ^ v)) := by ring
        rw [e]; exact Nat.mul_le_mul_right _ (by norm_num)
  have hl : ∀ x, x ≤ 2 ^ 9 * 2 ^ (1 * v) → x ≤ 2 ^ (200 * v) := fun x hx =>
    le_pow_v (k := 2 ^ 9) (a := 1) (c := 9) hx le_rfl (by omega)
  have h1 : 2 ^ (1 * v) = 2 ^ v := by rw [one_mul]
  refine natB_envG ?_ ?_
  · simp only [FirstWT.prmAdW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, by omega, hl _ (by rw [h1]; omega), hgM, hl _ (by rw [h1]; omega), hl _ (by rw [h1]; omega)⟩
    · exact le_pow_v (v := v) (k := 2 ^ 44) (a := 3) (c := 44) (by omega) le_rfl (by omega)
    · exact le_pow_v (v := v) (k := 192) (a := 2) (c := 8) (by rw [e2]; omega) (by norm_num) (by omega)
    · exact le_pow_v (v := v) (k := 2 ^ 16) (a := 3) (c := 16) hJnZ le_rfl (by omega)
  · simp only [FirstWT.tabAdW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp only [List.mem_map, List.mem_range] at hx <;>
      obtain ⟨u, hu, rfl⟩ := hx
    · exact (W12fE.regOff_le n p hu).trans hgM
    · exact (W12fE.eu_le _ _).trans (hl _ (by rw [h1]; omega))

/-! ### The two-width bound of every step of the first stage -/

theorem bd431_lt {M Z : ℕ} (hZ : 1 ≤ Z) (hM : M ≤ 2 ^ (2000 * Z)) : bd M (431, 3) < 2 ^ (6009 * Z) := by
  have h1 : M ^ 3 ≤ 2 ^ (6000 * Z) := by
    calc M ^ 3 ≤ (2 ^ (2000 * Z)) ^ 3 := Nat.pow_le_pow_left hM 3
      _ = 2 ^ (6000 * Z) := by rw [← pow_mul]; ring_nf
  have h2 : 431 < 2 ^ (9 * Z) := lt_of_lt_of_le (show 431 < 2 ^ 9 by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  show 431 * M ^ 3 < _
  calc 431 * M ^ 3 ≤ 431 * 2 ^ (6000 * Z) := Nat.mul_le_mul_left _ h1
    _ < 2 ^ (9 * Z) * 2 ^ (6000 * Z) := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    _ = 2 ^ (6009 * Z) := by rw [← pow_add]; ring_nf

/-- A step with its numbers below `2^(200 vA2)`, everything below `Mg` and crude bound at most `(431, 3)`
has the two-width bound at `(6009 vA2, 6009 Tb)`. -/
theorem ltv_of {E : Env} {q : RT.XP} (n p : ℕ) (hs : NatB E (2 ^ (200 * vA2 n p))) (hb : EnvB E (Mg n p))
    (hq : (q.cdA []).1 ≤ 431 ∧ (q.cdA []).2 ≤ 3) : xpLtV E (6009 * vA2 n p) (6009 * Prm.Tb n p) [] q := by
  have hv := v_pos n p
  have hT : 1 ≤ Prm.Tb n p := by show 1 ≤ 2000 * (n + p + 1); omega
  refine xpLtV_of_cdA_nil Nat.one_le_two_pow (Mg_ge n p (by norm_num)) hs hb q ?_ ?_
  · exact lt_of_le_of_lt (bd_mono Nat.one_le_two_pow hq.1 hq.2)
      (bd431_lt hv (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · exact lt_of_le_of_lt (bd_mono Nat.one_le_two_pow hq.1 hq.2) (bd431_lt hT le_rfl)

theorem firstSteps_eq (n p : ℕ) (Uin : UM n p) : firstSteps n p Uin =
    (FirstWT.decWX, FirstWT.envDecW n p (RS.rCh n p), 0) ::
      (FirstWT.adWX, FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin), 0) ::
        chSteps (chCut n p) (Prm.J n) (WireP.oA n p (RS.rCh n p)) := rfl

/-- **`CoreInV.ltv` at `Zw = vA2`** (`c = 6009`): the two-width bound of every step of the first stage. -/
theorem first_ltv (n p : ℕ) (Uin : UM n p) (hA : AddrP.AdmW n p Uin) :
    ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 (6009 * vA2 n p) (6009 * Prm.Tb n p) [] st.1 := by
  intro st hst
  rw [firstSteps_eq] at hst
  rcases List.mem_cons.1 hst with rfl | hst
  · exact ltv_of n p (decW_nat n p) (W12fE.envDecW_ok n p _ (W12fE.rCh_le n p)).1
      (cdA_ok FirstWT.decWX_cdA (by norm_num) (by norm_num))
  rcases List.mem_cons.1 hst with rfl | hst
  · exact ltv_of n p (adW_nat n p _) (W12fE.envAdW_ok n p _ (W12fE.rCh_le n p) Uin hA).1
      (cdA_ok FirstWT.adWX_cdA (by norm_num) (by norm_num))
  have hok := chSteps_ok _ _ (chFit_cut n p _ _ (W12fE.chFit_wire_rCh n p)) st hst
  have hnat := chSteps_nat _ _ (fun l hl => chCut_nat n p hl) st hst
  exact ltv_of n p hnat hok.1 hok.2.2.2

/-- **`CoreInV.ltv` at `(BdA2, vA2)`**, the target field. -/
theorem coreInV_ltv : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 (c * vA2 n p) (c * Prm.Tb n p) [] st.1 :=
  ⟨6009, first_ltv⟩

end W12f

end IBC

end LinearQuerySynthesis

