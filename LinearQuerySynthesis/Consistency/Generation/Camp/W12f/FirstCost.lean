import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.FirstLt
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.PermC
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.GenV2

set_option autoImplicit false

/-!
# The cost of the first stage at index width `vA2` (`CoreInV.cost`)

`stepsCostV` of `firstSteps` (decoder, inputs of the chain, `J` levels of eight steps) from the stage's initial
state is at most

* the let-compile of all its entries at `254 vA2` (`stH ≤ Hw < 2^(254 vA2)`): `≤ 65025 · stH · cB vA2`;
* the template terms of its `8 J + 2` steps at the chain's word size `Zg = 12000 Tb + 16` (`stT_le`, the steps fit
 by `chFit_wire_rCh`): `≤ Ksf (Σ ob + (8 J + 2)(W_h + 1)) cB Zg`, with
 `Σ ob ≤ ob(decoder) + ob(inputs) + chOps ≤ 10¹² N² (N + p) vA2²` (`first_ops_le`): the decoder is linear, the
 inputs `n_Ch (8 + 8 e* + 20 max eu) ≤ C vA2² N (N + p)` (`e*, eu = O(vA2)`), a level `lvOps + 8 n_in ≤ C vA2 N²
 (N + p)` (package `lvOps_eq`), `J ≤ 180 vA2`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12f

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 Gen.PrmC

/-! ### The templates of the first stage -/

/-- The ten templates of the first stage. -/
def tmplF : List RT.XP := [FirstWT.decWX, FirstWT.adWX, SelT.selX, LvT.lvAdX, PhT.phX, LvT.stAdX, ChT.childAX,
  CholT.cholX, ChT.childBX, LvT.chAdX]

/-- The size constant of the first stage (opaque: the sizes are not evaluated). -/
irreducible_def Ksf : ℕ := (tmplF.map fun q => (szXP q + 1) ^ 2).sum

theorem le_sum_of_mem' {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem sz_le_Ksf {q : RT.XP} (h : q ∈ tmplF) : (szXP q + 1) ^ 2 ≤ Ksf := by
  rw [Ksf_def]; exact le_sum_of_mem' (List.mem_map_of_mem h)

theorem lvSteps_tmpl' (V : LvT.LvEnvs) (c : ℕ) : ∀ st ∈ lvSteps V c, st.1 ∈ tmplF := by
  intro st hst
  simp only [lvSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
  simp only [tmplF, List.mem_cons, List.not_mem_nil, or_false]
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem chSteps_tmpl (C : LvT.ChEnvs) : ∀ i c, ∀ st ∈ chSteps C i c, st.1 ∈ tmplF
  | 0, _ => by simp [chSteps]
  | i + 1, c => by
    intro st hst
    rw [chSteps, List.mem_append, List.mem_cons] at hst
    rcases hst with h | rfl | h
    · exact lvSteps_tmpl' _ _ st h
    · simp [tmplF]
    · exact chSteps_tmpl C i _ st h

/-- **Every step of the first stage fits** at `(Mg, Zg)` and has its size within `Ksf`. -/
theorem first_ok (n p : ℕ) (Uin : UM n p) (hA : AddrP.AdmW n p Uin) :
    ∀ st ∈ firstSteps n p Uin, StepOK (Mg n p) (Zg n p) st ∧ (szXP st.1 + 1) ^ 2 ≤ Ksf := by
  intro st hst
  rw [firstSteps_eq] at hst
  rcases List.mem_cons.1 hst with rfl | hst
  · have h := W12fE.envDecW_ok n p _ (W12fE.rCh_le n p)
    exact ⟨⟨h.1, h.2.1, Nat.two_pow_pos _, cdA_ok FirstWT.decWX_cdA (by norm_num) (by norm_num)⟩,
      sz_le_Ksf (by simp [tmplF])⟩
  rcases List.mem_cons.1 hst with rfl | hst
  · have h := W12fE.envAdW_ok n p _ (W12fE.rCh_le n p) Uin hA
    exact ⟨⟨h.1, h.2.1, Nat.two_pow_pos _, cdA_ok FirstWT.adWX_cdA (by norm_num) (by norm_num)⟩,
      sz_le_Ksf (by simp [tmplF])⟩
  exact ⟨chSteps_ok _ _ (chFit_cut n p _ _ (W12fE.chFit_wire_rCh n p)) st hst,
    sz_le_Ksf (chSteps_tmpl _ _ _ st hst)⟩

/-! ### The operations of the first stage -/

theorem chOps_cut (n p : ℕ) : ∀ i, LvT.chOps (chCut n p) i = LvT.chOps (chEnvsOf (lvDs n p)) i
  | 0 => rfl
  | i + 1 => by
    rw [LvT.chOps, LvT.chOps, chOps_cut n p i]
    rfl

theorem first_obS (n p : ℕ) (Uin : UM n p) :
    ((firstSteps n p Uin).map obS).sum ≤ FirstWT.decWX.ob (FirstWT.envDecW n p (RS.rCh n p)) [] +
      FirstWT.adWX.ob (FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) [] +
        LvT.chOps (chEnvsOf (lvDs n p)) (Prm.J n) := by
  rw [firstSteps_eq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← chOps_cut]
  have := chSteps_ob (chCut n p) (Prm.J n) (WireP.oA n p (RS.rCh n p))
  simp only [obS] at this ⊢
  omega

theorem first_length (n p : ℕ) (Uin : UM n p) : (firstSteps n p Uin).length = 8 * Prm.J n + 2 :=
  pwSteps_length (pWCut n p Uin)

/-! ### The arithmetic: everything within `QB = N² (N + p) vA2²` -/

section Ops

variable (n p : ℕ)

/-- `log₂ x ≤ k` for `x < 2^(k + 1)`. -/
theorem log2_le {x k : ℕ} (h : x < 2 ^ (k + 1)) : Nat.log 2 x ≤ k := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · by_contra hc
    have h1 : 2 ^ (k + 1) ≤ 2 ^ Nat.log 2 x := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 := Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
    omega

theorem L_lt_v : Prm.L n p < 2 ^ (8 + vA2 n p) := by
  have hL := GateX.L_le n p
  obtain ⟨hb, -⟩ := two_pow_v n p
  rw [pow_add]; omega

theorem es_le_v : estar (Prm.L n p) ≤ 9 + vA2 n p := by
  have := L_lt_v n p
  unfold estar
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_add] at this ⊢
  omega

theorem eu_le_v : lmax ((List.range (Prm.L n p)).map fun u => eu (Prm.L n p) (u + 1)) ≤ 9 + vA2 n p := by
  refine lmax_le fun x hx => ?_
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨u, -, rfl⟩ := hx
  have hL := L_lt_v n p
  have h1 : Prm.L n p / (u + 1) < 2 ^ (7 + vA2 n p + 1) := by
    have := Nat.div_le_self (Prm.L n p) (u + 1)
    rw [show 7 + vA2 n p + 1 = 8 + vA2 n p by ring]; omega
  have := log2_le h1
  unfold eu; omega

/-- The decoder's operations. -/
theorem decW_ob_le : FirstWT.decWX.ob (FirstWT.envDecW n p (RS.rCh n p)) [] ≤ 17000 * QB n p := by
  rw [FirstWT.decWX_ob]
  have hjW : OW.jW n ≤ Prm.J n := Nat.size_le.2 Nat.lt_two_pow_self
  have hJ := GateX.J_le n p
  have hK := GateX.K₁_le n p
  have hq := GateX.qQ_le n p
  have hb := b_le_B n p
  have hB : 2 ^ n + p ≤ QB n p := by
    have := N2B_le n p
    have : 2 ^ n + p ≤ (2 ^ n) ^ 2 * (2 ^ n + p) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have e2 : (FirstWT.envDecW n p (RS.rCh n p)).en 2 = OW.jW n := rfl
  have e5 : (FirstWT.envDecW n p (RS.rCh n p)).en 5 = Prm.K₁ n p := rfl
  have e7 : (FirstWT.envDecW n p (RS.rCh n p)).en 7 = Prm.qQ n p := rfl
  rw [e2, e5, e7]
  omega

/-- The chain's input count: `n_Ch ≤ 34562 vA2 N (N + p)`. -/
theorem nCh_le_v : AddrP.nCh n p ≤ 34562 * (vA2 n p * (2 ^ n * (2 ^ n + p))) := by
  have hJ := Prm.J_le n
  have hnv := n_le_v n p
  have hv := v_pos n p
  have hL := GateX.L_le n p
  have hb := b_le_B n p
  have hN := one_le_N n
  have hn1 := n1_le_N n
  have hd := dimR_le_N n (le_refl (Prm.J n))
  have hm : fieldDeg n ≤ 2 ^ n := by unfold fieldDeg; omega
  set N := 2 ^ n
  set B := N + p
  set v := vA2 n p
  have hLm : 1 + Prm.L n p * fieldDeg n ≤ 192 * (B * N) := by
    have : Prm.L n p * fieldDeg n ≤ (191 * B) * N := Nat.mul_le_mul (by omega) hm
    have h1 : 1 ≤ B * N := Nat.mul_pos (by omega) hN
    have e : (191 * B) * N = 191 * (B * N) := by ring
    omega
  have h1 : Prm.J n * (1 + Prm.L n p * fieldDeg n) ≤ (180 * v) * (192 * (B * N)) :=
    Nat.mul_le_mul (by omega) hLm
  have h2 : dimR (Prm.d₀ n) (Prm.s n) (Prm.J n) * dimR (Prm.d₀ n) (Prm.s n) (Prm.J n) ≤ v * (N * B) := by
    calc _ ≤ N * N := Nat.mul_le_mul hd hd
      _ ≤ N * B := Nat.mul_le_mul_left _ (by omega)
      _ ≤ v * (N * B) := Nat.le_mul_of_pos_left _ hv
  have e : (180 * v) * (192 * (B * N)) = 34560 * (v * (N * B)) := by ring
  show Prm.J n * (1 + Prm.L n p * fieldDeg n) + 2 * (dimR _ _ _ * dimR _ _ _) ≤ _
  omega

/-- The operations of the inputs of the chain. -/
theorem adW_ob_le (mw : List ℤ) :
    FirstWT.adWX.ob (FirstWT.envAdW n p (RS.rCh n p) mw) [] ≤ 10 ^ 7 * QB n p := by
  rw [FirstWT.adWX_ob]
  have h0 : (FirstWT.envAdW n p (RS.rCh n p) mw).en 0 = AddrP.nCh n p := rfl
  have h6 : (FirstWT.envAdW n p (RS.rCh n p) mw).en 6 = estar (Prm.L n p) := rfl
  have ht : (FirstWT.envAdW n p (RS.rCh n p) mw).tnB 1 =
      lmax ((List.range (Prm.L n p)).map fun u => eu (Prm.L n p) (u + 1)) := rfl
  rw [h0, h6, ht]
  have hCh := nCh_le_v n p
  have hes := es_le_v n p
  have heu := eu_le_v n p
  have hv := v_pos n p
  have hQ := v2NB_le n p
  set X := vA2 n p * (2 ^ n * (2 ^ n + p))
  set c := AddrP.nCh n p
  have k1 : 8 * c + 8 * (c * estar (Prm.L n p)) +
      20 * (c * lmax ((List.range (Prm.L n p)).map fun u => eu (Prm.L n p) (u + 1))) ≤ c * (288 * vA2 n p) := by
    have a1 : c * estar (Prm.L n p) ≤ c * (9 + vA2 n p) := Nat.mul_le_mul_left _ hes
    have a2 : c * lmax ((List.range (Prm.L n p)).map fun u => eu (Prm.L n p) (u + 1)) ≤ c * (9 + vA2 n p) :=
      Nat.mul_le_mul_left _ heu
    have a3 : 8 * c + 8 * (c * (9 + vA2 n p)) + 20 * (c * (9 + vA2 n p)) = c * (260 + 28 * vA2 n p) := by ring
    have a4 : c * (260 + 28 * vA2 n p) ≤ c * (288 * vA2 n p) := Nat.mul_le_mul_left _ (by omega)
    omega
  have k2 : c * (288 * vA2 n p) ≤ (34562 * X) * (288 * vA2 n p) := Nat.mul_le_mul_right _ hCh
  have k3 : (34562 * X) * (288 * vA2 n p) = 9953856 * (vA2 n p ^ 2 * (2 ^ n * (2 ^ n + p))) := by ring
  omega

/-- A level of the chain: `lvOps + 8 n_in(l) + 3 ≤ 2·10⁹ vA2 N² (N + p)`. -/
theorem level_le {l : ℕ} (hl : l < Prm.J n) :
    LvT.lvOps ((chEnvsOf (lvDs n p)).lv l) + 8 * ((chEnvsOf (lvDs n p)).Ead l).en 0 + 3 ≤
      2 * 10 ^ 9 * (vA2 n p * ((2 ^ n) ^ 2 * (2 ^ n + p))) := by
  rw [lvOps_eq n p hl]
  have hE : ((chEnvsOf (lvDs n p)).Ead l).en 0 = ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) l := by
    simp only [chEnvsOf, lvDs_get n p hl, envLZ]
    rw [lvRE_val]; rfl
  rw [hE]
  have hk := dimR_le_N n (i := l) hl.le
  have hs := s_le_N n (l + 1)
  have hd := dimR_le_N n (i := l) hl.le
  have hJ := Prm.J_le n
  have hnv := n_le_v n p
  have hv := v_pos n p
  have hL := GateX.L_le n p
  have hes := GateX.es_le n p
  have hb := b_le_B n p
  have hN := one_le_N n
  have hn1 := n1_le_N n
  have hm : fieldDeg n ≤ 2 ^ n := by unfold fieldDeg; omega
  set N := 2 ^ n
  set B := N + p
  set v := vA2 n p
  set k := Prm.dimL n l
  set s := Prm.s n (l + 1)
  have hk' : k ≤ N := hk
  have hNB : N ≤ B := by omega
  -- the monomials
  set P := v * (N ^ 2 * B)
  have mN3 : N ^ 3 ≤ P := by
    calc N ^ 3 = N ^ 2 * N := by ring
      _ ≤ N ^ 2 * B := Nat.mul_le_mul_left _ hNB
      _ ≤ P := Nat.le_mul_of_pos_left _ hv
  have mNB : N * B ≤ P := by
    calc N * B ≤ N ^ 2 * B := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ P := Nat.le_mul_of_pos_left _ hv
  have hD : k + s + 1 ≤ 3 * N := by omega
  have t1 : (k + s + 1) ^ 3 ≤ 27 * N ^ 3 := by
    calc (k + s + 1) ^ 3 ≤ (3 * N) ^ 3 := Nat.pow_le_pow_left hD 3
      _ = 27 * N ^ 3 := by ring
  have t2 : (k + s + 1) ^ 2 ≤ 9 * N ^ 3 := by
    calc (k + s + 1) ^ 2 ≤ (3 * N) ^ 2 := Nat.pow_le_pow_left hD 2
      _ = 9 * N ^ 2 := by ring
      _ ≤ 9 * N ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by norm_num))
  have t3 : StageC.nW k s ≤ 8 * N ^ 3 := by
    unfold StageC.nW
    calc 2 * ((k + s) * (k + s)) ≤ 2 * ((2 * N) * (2 * N)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = 8 * N ^ 2 := by ring
      _ ≤ 8 * N ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by norm_num))
  have hZ : 1 + Prm.L n p * fieldDeg n ≤ 192 * (N * B) := by
    have : Prm.L n p * fieldDeg n ≤ (191 * B) * N := Nat.mul_le_mul (by omega) hm
    have h1 : 1 ≤ N * B := Nat.mul_pos hN (by omega)
    have e : (191 * B) * N = 191 * (N * B) := by ring
    omega
  have hK : estar (Prm.L n p) ≤ 383 * (N * B) := by
    have : B ≤ N * B := Nat.le_mul_of_pos_left _ hN
    omega
  have t4 : (s + 1) * ((1 + Prm.L n p * fieldDeg n) + estar (Prm.L n p) + 1) ≤ 2 * N * (576 * (N * B)) := by
    have h1 : 1 ≤ N * B := Nat.mul_pos hN (by omega)
    exact Nat.mul_le_mul (by omega) (by omega)
  have t4' : 2 * N * (576 * (N * B)) = 1152 * (N ^ 2 * B) := by ring
  have t5 : (s + 1) ^ 2 * (CholC.bc s + k + 1) ≤ 56 * N ^ 3 := by
    unfold CholC.bc
    calc (s + 1) ^ 2 * (2 + 10 * s + k + 1) ≤ (2 * N) ^ 2 * (14 * N) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
      _ = 56 * N ^ 3 := by ring
  have t6 : ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) l ≤ 34562 * P := by
    unfold ChainC.inCh
    have a1 : l * (1 + Prm.L n p * fieldDeg n) ≤ (180 * v) * (192 * (N * B)) := Nat.mul_le_mul (by omega) hZ
    have a2 : dimR (Prm.d₀ n) (Prm.s n) l * dimR (Prm.d₀ n) (Prm.s n) l ≤ P := by
      calc _ ≤ N * N := Nat.mul_le_mul hd hd
        _ = N ^ 2 * 1 := by ring
        _ ≤ N ^ 2 * B := Nat.mul_le_mul_left _ (by omega)
        _ ≤ P := Nat.le_mul_of_pos_left _ hv
    have a3 : (180 * v) * (192 * (N * B)) = 34560 * (v * (N * B)) := by ring
    have a4 : v * (N * B) ≤ P := by
      calc v * (N * B) ≤ v * (N ^ 2 * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by nlinarith))
        _ = P := rfl
    omega
  have hNB2 : N ^ 2 * B ≤ P := Nat.le_mul_of_pos_left _ hv
  have h1P : 1 ≤ P := le_trans (Nat.one_le_pow _ _ hN) mN3
  omega

/-- The chain: `chOps ≤ i · 2·10⁹ vA2 N² (N + p)`. -/
theorem chOps_le_v : ∀ i ≤ Prm.J n, LvT.chOps (chEnvsOf (lvDs n p)) i ≤
    i * (2 * 10 ^ 9 * (vA2 n p * ((2 ^ n) ^ 2 * (2 ^ n + p))))
  | 0, _ => by simp [LvT.chOps]
  | i + 1, hi => by
    have ih := chOps_le_v i (by omega)
    have h := level_le n p (l := i) (by omega)
    rw [LvT.chOps, Nat.add_mul, one_mul]
    omega

/-- **The operations and the word terms of the first stage within `10¹⁴ QB`.** -/
theorem first_ops_le (Uin : UM n p) :
    ((firstSteps n p Uin).map obS).sum + (firstSteps n p Uin).length * (PrmB.Wh n p + 1) ≤
      10 ^ 14 * QB n p := by
  have h1 := first_obS n p Uin
  have h2 := first_length n p Uin
  have h3 := decW_ob_le n p
  have h4 := adW_ob_le n p (FirstWT.mwW n p Uin)
  have h5 := chOps_le_v n p (Prm.J n) le_rfl
  have hJ := Prm.J_le n
  have hnv := n_le_v n p
  have hv := v_pos n p
  have hW := GateX.Wh_le n p
  have hb := b_le_B n p
  have hQ := vN2B_le n p
  have hQ2 : vA2 n p * (vA2 n p * ((2 ^ n) ^ 2 * (2 ^ n + p))) = QB n p := by unfold QB; ring
  have k1 : Prm.J n * (2 * 10 ^ 9 * (vA2 n p * ((2 ^ n) ^ 2 * (2 ^ n + p)))) ≤ 36 * 10 ^ 10 * QB n p := by
    calc Prm.J n * (2 * 10 ^ 9 * (vA2 n p * ((2 ^ n) ^ 2 * (2 ^ n + p))))
        ≤ (180 * vA2 n p) * (2 * 10 ^ 9 * (vA2 n p * ((2 ^ n) ^ 2 * (2 ^ n + p)))) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 36 * 10 ^ 10 * (vA2 n p * (vA2 n p * ((2 ^ n) ^ 2 * (2 ^ n + p)))) := by ring
      _ = 36 * 10 ^ 10 * QB n p := by rw [hQ2]
  have k2 : (8 * Prm.J n + 2) * (PrmB.Wh n p + 1) ≤ 16136000 * QB n p := by
    have hB : 2 ^ n + p ≤ (2 ^ n) ^ 2 * (2 ^ n + p) := Nat.le_mul_of_pos_left _ (by positivity)
    have a1 : (8 * Prm.J n + 2) * (PrmB.Wh n p + 1) ≤ (1442 * vA2 n p) * (11183 * (2 ^ n + p)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have a2 : (1442 * vA2 n p) * (11183 * (2 ^ n + p)) = 16125886 * (vA2 n p * (2 ^ n + p)) := by ring
    have a3 : vA2 n p * (2 ^ n + p) ≤ vA2 n p * ((2 ^ n) ^ 2 * (2 ^ n + p)) := Nat.mul_le_mul_left _ hB
    omega
  rw [h2]
  omega

end Ops

/-! ### The cost -/

/-- The constant of the first stage's template terms (opaque). -/
irreducible_def Kfc (c : ℕ) : ℕ := Ksf * 10 ^ 14 * (4 * (4000 * (12016 + c) + 1) ^ 2)

/-- The constant of the first stage's cost at index width `c · vA2`. -/
irreducible_def Cfc (c : ℕ) : ℕ := 65025 + Kfc c

theorem stepOK_mono {M Z Z' : ℕ} (h : Z ≤ Z') {st : Step} (hs : StepOK M Z st) : StepOK M Z' st :=
  ⟨hs.1, hs.2.1, lt_of_lt_of_le hs.2.2.1 (Nat.pow_le_pow_right (by norm_num) h), hs.2.2.2⟩

theorem first_run (n p : ℕ) (Uin : UM n p) :
    runSteps (firstSteps n p Uin) = WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin) := by
  rw [firstSteps_run, pwSteps_at]

theorem stP_le_Hw (n p : ℕ) (Uin : UM n p) :
    stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) ≤
      Hw n p Uin := by
  unfold Hw; omega

/-- **The cost of the first stage, its stage cost at every index width `c · vA2`.** -/
theorem first_cost_c (c n p : ℕ) (Uin : UM n p) (hA : AddrP.AdmW n p Uin) :
    stepsCostV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (c * vA2 n p) (Prm.Tb n p) (firstSteps n p Uin)
        (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
      Cfc c * (((WireM.gates1 n p (RS.rCh n p) Uin).length +
        stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))) *
          cB (vA2 n p) + BdA2 n p) := by
  have hrun := first_run n p Uin
  have hst := stH_ge' (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))
  have hHw := stP_le_Hw n p Uin
  have hlt := Hw_lt_v n p Uin
  have hv := v_pos n p
  have hvT := v_le_Tb n p
  have hT1 : 1 ≤ Prm.Tb n p := by show 1 ≤ 2000 * (n + p + 1); omega
  -- the let-compile
  have h1 := stepsCostV_le (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
    (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (c * vA2 n p) (Prm.Tb n p) (254 * vA2 n p) (firstSteps n p Uin)
    (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))
    (by rw [hrun]; show WireP.nIn n p (RS.rCh n p) + _ < _; omega)
    (by rw [hrun]; show WireP.nIn n p (RS.rCh n p) + _ < _; omega)
  rw [hrun] at h1
  -- the template terms at `Z₁ = Zg + c Tb`
  have hZg : Zg n p = 12000 * Prm.Tb n p + 16 := rfl
  have hcv : c * vA2 n p ≤ c * Prm.Tb n p := Nat.mul_le_mul_left _ hvT
  have hbd : bd (Mg n p) (431, 3) < 2 ^ (Zg n p + c * Prm.Tb n p) := by
    have := bd431_lt hT1 (le_refl (Mg n p))
    have h2 : 2 ^ (6009 * Prm.Tb n p) ≤ 2 ^ (Zg n p + c * Prm.Tb n p) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hok : ∀ st ∈ firstSteps n p Uin, StepOK (Mg n p) (Zg n p + c * Prm.Tb n p) st ∧ (szXP st.1 + 1) ^ 2 ≤ Ksf :=
    fun st hs => ⟨stepOK_mono (by omega) (first_ok n p Uin hA st hs).1, (first_ok n p Uin hA st hs).2⟩
  have h2 := sum_stT_le (W := PrmB.Wh n p) (Zs := c * vA2 n p) (Zb := Prm.Tb n p) (K := Ksf) Nat.one_le_two_pow
    (by omega) (by omega) (by omega) hbd (firstSteps n p Uin) hok
  have h3 := first_ops_le n p Uin
  have hcB : cB (Zg n p + c * Prm.Tb n p) ≤ cB ((12016 + c) * Prm.Tb n p) := cB_mono (by nlinarith)
  have h4 := budget (c := 12016 + c) (K := Ksf * 10 ^ 14) n p
    (x := Ksf * (((firstSteps n p Uin).map obS).sum + (firstSteps n p Uin).length * (PrmB.Wh n p + 1)))
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h3)
  rw [← Kfc_def] at h4
  have h5 : Ksf * (((firstSteps n p Uin).map obS).sum + (firstSteps n p Uin).length * (PrmB.Wh n p + 1)) *
      cB (Zg n p + c * Prm.Tb n p) ≤
      Ksf * (((firstSteps n p Uin).map obS).sum + (firstSteps n p Uin).length * (PrmB.Wh n p + 1)) *
      cB ((12016 + c) * Prm.Tb n p) := Nat.mul_le_mul_left _ hcB
  -- the let-compile within `65025 stH cB vA2`
  have h6 : (xletsSize (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) +
      (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length) * cB (254 * vA2 n p) ≤
      65025 * (stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) *
        cB (vA2 n p)) := by
    have h := cB_mul_le' 254 (vA2 n p)
    calc _ ≤ stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) *
          ((254 + 1) ^ 2 * cB (vA2 n p)) := Nat.mul_le_mul (by omega) h
      _ = _ := by ring
  have hC : Cfc c = 65025 + Kfc c := Cfc_def c
  generalize stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) = S
    at h6 ⊢
  have hX : S * cB (vA2 n p) ≤ ((WireM.gates1 n p (RS.rCh n p) Uin).length + S) * cB (vA2 n p) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  generalize ((WireM.gates1 n p (RS.rCh n p) Uin).length + S) * cB (vA2 n p) = X at hX ⊢
  have f1 : 65025 * X ≤ Cfc c * X := Nat.mul_le_mul_right _ (by omega)
  have f2 : Kfc c * BdA2 n p ≤ Cfc c * BdA2 n p := Nat.mul_le_mul_right _ (by omega)
  have h7 : 65025 * (S * cB (vA2 n p)) ≤ 65025 * X := Nat.mul_le_mul_left _ hX
  rw [Nat.mul_add]
  exact le_trans h1 (by omega)

/--  **`CoreInV.cost` at `(BdA2, vA2)`**, the target field (`c = 1`). -/
theorem coreInV_cost : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    stepsCostV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (vA2 n p) (Prm.Tb n p) (firstSteps n p Uin)
        (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
      C * (((WireM.gates1 n p (RS.rCh n p) Uin).length +
        stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))) *
          cB (vA2 n p) + BdA2 n p) :=
  ⟨Cfc 1, fun n p Uin hA => by
    have h := first_cost_c 1 n p Uin hA.admW
    rw [one_mul] at h
    exact h⟩

/-- Auxiliary specification `coreInV2_cost`. -/
theorem coreInV2_cost : ∃ c C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    stepsCostV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (c * vA2 n p) (Prm.Tb n p) (firstSteps n p Uin)
        (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
      C * (((WireM.gates1 n p (RS.rCh n p) Uin).length +
        stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))) *
          cB (vA2 n p) + BdA2 n p) :=
  ⟨6009, Cfc 6009, fun n p Uin hA => first_cost_c 6009 n p Uin hA.admW⟩

end W12f


end IBC

end LinearQuerySynthesis

