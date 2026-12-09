import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter
import LinearQuerySynthesis.Consistency.Generation.Camp.W12e.ColV

set_option autoImplicit false

/-!
# The `TStageInV` facts of the column slot

From the read bounds of `ColV.lean` (every number the column template reads outside its constants is at most
`BC = 10⁹ N² R²`):

* **`progCAX_ltV`**: `xpLtV E Zs Zb [] progCAX` for every environment agreeing with `envCA n p r` on what the
 template reads outside its constants (`AgreeC`), from `37 BC³ < 2^Zs` and `EnvB E Mb`, `37 Mb³ < 2^Zb`;
* **`col_ltv`**: the `xpLtV` conjunct of `TStageInV.tmpl`, `∃ c, xpLtV E (c vA2) (c Tb) [] progCAX`;
* **`progCAX_ob_le'`**: from the exact count `progCAX_ob`, `ob ≤ 2·10¹⁰ N² R (n + 1)` (the level numbers:
 `k, s ≤ N`, `L, K, q, … ≤ 16384 R`; `J ≤ 180 n`);
* **`col_cost_bd`**, **`col_cost`**: the `stepsCostV` conjunct, `≤ C · BdA2` (stronger: no size term), from
 `EVC2`, `xpBg_le`, `progCA_size_ch`, `WWA_ch` and `oc_eq`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12e

open Exec Gen SLC Refined Refined.XC Refined.RT RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k
  Refined.WCA9

/-! ### Powers of `2^{vA2}` -/

theorem two_pow_le_vA2 (n p : ℕ) : 2 ^ n ≤ 2 ^ vA2 n p :=
  Nat.pow_le_pow_right (by norm_num) (by unfold vA2; omega)

theorem Np_le_vA2 (n p : ℕ) : 2 ^ n + p ≤ 2 ^ vA2 n p := by
  have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (n + p + 3)
  have h2 : 2 ^ vA2 n p = 2 * 2 ^ n * 2 ^ Nat.clog 2 (n + p + 3) := by
    unfold vA2; rw [pow_add, pow_add]; ring
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [h2]
  calc 2 ^ n + p ≤ 2 ^ n * (n + p + 3) := by nlinarith
    _ ≤ 2 * 2 ^ n * 2 ^ Nat.clog 2 (n + p + 3) := by nlinarith

theorem X_le_vA2 (n p : ℕ) : n + p + 1 ≤ 2 ^ vA2 n p := by have := npl_le_pow n p; omega

/-- `N² X² ≤ 2^{4 vA2}`. -/
theorem N2X2_le (n p : ℕ) : 2 ^ n * 2 ^ n * (n + p + 1) * (n + p + 1) ≤ 2 ^ (4 * vA2 n p) := by
  have h1 := two_pow_le_vA2 n p
  have h2 := X_le_vA2 n p
  calc 2 ^ n * 2 ^ n * (n + p + 1) * (n + p + 1) ≤ 2 ^ vA2 n p * 2 ^ vA2 n p * 2 ^ vA2 n p * 2 ^ vA2 n p := by
        gcongr
    _ = 2 ^ (4 * vA2 n p) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf

/-- `N² (N + p) X ≤ 2^{4 vA2}`. -/
theorem P_le (n p : ℕ) : 2 ^ n * 2 ^ n * (2 ^ n + p) * (n + p + 1) ≤ 2 ^ (4 * vA2 n p) := by
  have h1 := two_pow_le_vA2 n p
  have h2 := X_le_vA2 n p
  have h3 := Np_le_vA2 n p
  calc 2 ^ n * 2 ^ n * (2 ^ n + p) * (n + p + 1) ≤ 2 ^ vA2 n p * 2 ^ vA2 n p * 2 ^ vA2 n p * 2 ^ vA2 n p := by
        gcongr
    _ = 2 ^ (4 * vA2 n p) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf

theorem cube_lt_pow {K a x v : ℕ} (hK : 37 * K ^ 3 < 2 ^ a) (hx : x ≤ 2 ^ (4 * v)) (hv : 1 ≤ v) :
    37 * (K * x) ^ 3 < 2 ^ ((a + 12) * v) := by
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · subst h0; simp
  calc 37 * (K * x) ^ 3 = 37 * K ^ 3 * x ^ 3 := by ring
    _ < 2 ^ a * (2 ^ (4 * v)) ^ 3 := Nat.mul_lt_mul_of_lt_of_le hK (Nat.pow_le_pow_left hx 3) (by positivity)
    _ = 2 ^ (a + 12 * v) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2 ^ ((a + 12) * v) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem lin_lt_pow4 {K a x v : ℕ} (hK : K < 2 ^ a) (hx : x ≤ 2 ^ (4 * v)) (hv : 1 ≤ v) :
    K * x < 2 ^ ((a + 4) * v) := by
  calc K * x < 2 ^ a * 2 ^ (4 * v) := Nat.mul_lt_mul_of_lt_of_le hK hx (by positivity)
    _ = 2 ^ (a + 4 * v) := by rw [← pow_add]
    _ ≤ 2 ^ ((a + 4) * v) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem big_lt_pow3 (c n p : ℕ) : 37 * (2 ^ (c * (n + p + 1))) ^ 3 < 2 ^ ((c + 1) * Prm.Tb n p) := by
  calc 37 * (2 ^ (c * (n + p + 1))) ^ 3 < 2 ^ 6 * (2 ^ (c * (n + p + 1))) ^ 3 :=
        Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ (6 + 3 * (c * (n + p + 1))) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2 ^ ((c + 1) * Prm.Tb n p) := Nat.pow_le_pow_right (by norm_num) (by unfold Prm.Tb; nlinarith)

/-! ### The two-width bound of the column template -/

/-- An environment agrees with `E'` on everything the column template reads outside its constants (and on
the table bounds there). -/
def AgreeC (E E' : Env) : Prop :=
  (∀ i, bpC i = false → E.en i = E'.en i) ∧ ∀ t, btC t = false → E.tn t = E'.tn t ∧ E.tnB t = E'.tnB t

theorem agreeC_refl (E : Env) : AgreeC E E := ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem one_le_BC (n p r : ℕ) : 1 ≤ BC n p r := by
  have := (mono_NR n p r).1; unfold BC; omega

/-- **The two-width bound of the column template** in every environment agreeing with `envCA n p r` on its
reads outside the constants (every `r`). -/
theorem progCAX_ltV (n p r : ℕ) {E : Env} (hag : AgreeC E (envCA n p r)) {Mb Zs Zb : ℕ}
    (hs : 37 * BC n p r ^ 3 < 2 ^ Zs) (hMb : 1 ≤ Mb) (hEb : EnvB E Mb) (hb : 37 * Mb ^ 3 < 2 ^ Zb) :
    xpLtV E Zs Zb [] WCA9.progCAX :=
  xpLtV_of_cdA progCAX_ok (one_le_BC n p r)
    (fun i hi => (hag.1 i hi).trans_le (envCA_en_le n p r i hi))
    (fun t x ht => by rw [(hag.2 t ht).1]; exact envCA_tn_le n p r t x ht)
    (by rw [progCAX_cdA]; exact hs) hMb hEb (by rw [progCAX_cdA]; exact hb)

theorem BC_ch_le (n p : ℕ) :
    BC n p (RS.rCh n p) ≤ 16641000000000 * (2 ^ n * 2 ^ n * (n + p + 1) * (n + p + 1)) := by
  have hr := rCh_lin n p
  unfold BC
  calc 1000000000 * (2 ^ n * 2 ^ n * (n + p + RS.rCh n p + 1) * (n + p + RS.rCh n p + 1)) ≤
        1000000000 * (2 ^ n * 2 ^ n * (129 * (n + p + 1)) * (129 * (n + p + 1))) := by gcongr
    _ = 16641000000000 * (2 ^ n * 2 ^ n * (n + p + 1) * (n + p + 1)) := by ring

/-- **The `xpLtV` conjunct of `TStageInV.tmpl` for the column slot**, explicit: `c = c₀ + 151`, `c₀` the
exponent of `EnvOKA`. -/
theorem col_ltv_c {T : ℕ} (E : (n p : ℕ) → UM n p → Env)
    (hag : ∀ n p Uin, AddrP.AdmW n p Uin → AgreeC (E n p Uin) (envCA n p (RS.rCh n p)))
    (hok : W1jB.EnvOKA E T) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ n p Uin, AddrP.AdmW n p Uin →
      xpLtV (E n p Uin) (c * vA2 n p) (c * Prm.Tb n p) [] WCA9.progCAX := by
  obtain ⟨c₀, hc₀⟩ := hok
  refine ⟨c₀ + 151, by omega, fun n p Uin hA => ?_⟩
  refine progCAX_ltV n p (RS.rCh n p) (hag n p Uin hA) (Mb := 2 ^ (c₀ * (n + p + 1))) ?_ Nat.one_le_two_pow
    (hc₀ n p Uin hA).1 ?_
  · have h2 := cube_lt_pow (K := 16641000000000) (a := 138) (by norm_num) (N2X2_le n p) (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p)
    calc 37 * BC n p (RS.rCh n p) ^ 3 ≤
          37 * (16641000000000 * (2 ^ n * 2 ^ n * (n + p + 1) * (n + p + 1))) ^ 3 := by
          gcongr; exact BC_ch_le n p
      _ < 2 ^ ((138 + 12) * vA2 n p) := h2
      _ ≤ 2 ^ ((c₀ + 151) * vA2 n p) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  · exact (big_lt_pow3 c₀ n p).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

/-- **The `xpLtV` conjunct of `TStageInV.tmpl` for the column slot.** -/
theorem col_ltv {T : ℕ} (E : (n p : ℕ) → UM n p → Env)
    (hag : ∀ n p Uin, AddrP.AdmW n p Uin → AgreeC (E n p Uin) (envCA n p (RS.rCh n p)))
    (hok : W1jB.EnvOKA E T) :
    ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin →
      xpLtV (E n p Uin) (c * vA2 n p) (c * Prm.Tb n p) [] WCA9.progCAX := by
  obtain ⟨c, -, hc⟩ := col_ltv_c E hag hok
  exact ⟨c, hc⟩

/-! ### The operation count of the column template -/

theorem tnB_le {n p r t B : ℕ} (h : ∀ x < Prm.J n, tnCA n p r t x ≤ B) : (envCA n p r).tnB t ≤ B :=
  lmax_le fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h x (List.mem_range.1 hx)

/--  The table maxima entering the operation count. -/
theorem tnB_bounds (n p r : ℕ) :
    (envCA n p r).tnB 9 ≤ 2 ^ n ∧ (envCA n p r).tnB 5 ≤ 2 ^ n ∧
    (envCA n p r).tnB 13 ≤ 16384 * (n + p + r + 1) ∧ (envCA n p r).tnB 81 ≤ 98306 * (n + p + r + 1) ∧
    (envCA n p r).tnB 89 ≤ 10 + 2 ^ n ∧ (envCA n p r).tnB 73 ≤ 16385 * (2 ^ n * (n + p + r + 1)) ∧
    (envCA n p r).tnB 185 ≤ 16385 * (2 ^ n * (n + p + r + 1)) + 1 ∧
    (envCA n p r).tnB 181 ≤ 16384 * (2 ^ n * (n + p + r + 1)) ∧
    (envCA n p r).tnB 19 ≤ 16384 * (n + p + r + 1) ∧ (envCA n p r).tnB 27 ≤ 16384 * (n + p + r + 1) ∧
    (envCA n p r).tnB 23 ≤ n + p + r + 1 ∧ (envCA n p r).tnB 79 ≤ 16384 * (n + p + r + 1) := by
  obtain ⟨hL, hD, hlam, hJ, hfd, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    GateX.env n p
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have heK : AddrC.eK n p ≤ 16384 * (n + p + r + 1) := by simp only [AddrC.eK]; omega
  refine ⟨tnB_le fun x hx => ?_, tnB_le fun x hx => ?_, tnB_le fun x hx => ?_, tnB_le fun x hx => ?_,
    tnB_le fun x hx => ?_, tnB_le fun x hx => ?_, tnB_le fun x hx => ?_, tnB_le fun x hx => ?_,
    tnB_le fun x hx => ?_, tnB_le fun x hx => ?_, tnB_le fun x hx => ?_, tnB_le fun x hx => ?_⟩ <;>
  · have h := levB n p r hx
    have := h.Lk; have := h.L1k; have := h.ks
    simp [tnCA, hx, WCA9.prmCB, WCA9.prmXA, ColT.prms, WireC.cP, ClC.CPar.nZ, ClC.CPar.nA, ClC.CPar.d,
      ClC.CPar.D]
    omega

/--
 **The operation count of the column template** in `envCA`: at most `2·10¹⁰ N² R (n + 1)` (the exact
count `progCAX_ob` with the table maxima; `J ≤ 180 n`).
-/
theorem progCAX_ob_le' (n p r : ℕ) :
    WCA9.progCAX.ob (envCA n p r) [] ≤ 20000000000 * (2 ^ n * 2 ^ n * (n + p + r + 1) * (n + 1)) := by
  obtain ⟨b9, b5, b13, b81, b89, b73, b185, b181, b19, b27, b23, b79⟩ := tnB_bounds n p r
  have hK₁ := (GateX.env n p).2.2.2.2.2.1
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have hJ : Prm.J n ≤ 180 * n := Prm.J_le n
  rw [progCAX_ob]
  have e0 : (envCA n p r).en 0 = Prm.K₁ n p := rfl
  have e7 : (envCA n p r).en 7 = Prm.J n := rfl
  rw [e0, e7]
  generalize (envCA n p r).tnB 9 = s at *
  generalize (envCA n p r).tnB 5 = k at *
  generalize (envCA n p r).tnB 13 = L at *
  generalize (envCA n p r).tnB 81 = z at *
  generalize (envCA n p r).tnB 89 = a at *
  generalize (envCA n p r).tnB 73 = D at *
  generalize (envCA n p r).tnB 185 = t1 at *
  generalize (envCA n p r).tnB 181 = t2 at *
  generalize (envCA n p r).tnB 19 = t3 at *
  generalize (envCA n p r).tnB 27 = t4 at *
  generalize (envCA n p r).tnB 23 = t5 at *
  generalize (envCA n p r).tnB 79 = t6 at *
  set N := 2 ^ n with hN
  set R := n + p + r + 1 with hR
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hR1 : 1 ≤ R := by omega
  have p1 : s * k ≤ N * N := Nat.mul_le_mul b9 b5
  have p2 : s * k * L ≤ 16384 * (N * N * R) :=
    (Nat.mul_le_mul p1 b13).trans (by rw [show N * N * (16384 * R) = 16384 * (N * N * R) by ring])
  have p3 : s * z ≤ 98306 * (N * R) :=
    (Nat.mul_le_mul b9 b81).trans (by rw [show N * (98306 * R) = 98306 * (N * R) by ring])
  have p4 : s * L ≤ 16384 * (N * R) :=
    (Nat.mul_le_mul b9 b13).trans (by rw [show N * (16384 * R) = 16384 * (N * R) by ring])
  have p5 : s * s ≤ N * N := Nat.mul_le_mul b9 b9
  have p6 : s * s * L ≤ 16384 * (N * N * R) :=
    (Nat.mul_le_mul p5 b13).trans (by rw [show N * N * (16384 * R) = 16384 * (N * N * R) by ring])
  have p7 : k * L ≤ 16384 * (N * R) :=
    (Nat.mul_le_mul b5 b13).trans (by rw [show N * (16384 * R) = 16384 * (N * R) by ring])
  have q1 : N ≤ N * N * R := by
    calc N = N * 1 * 1 := by ring
      _ ≤ N * N * R := Nat.mul_le_mul (Nat.mul_le_mul_left _ hN1) hR1
  have q2 : N * R ≤ N * N * R := by
    calc N * R = 1 * (N * R) := by ring
      _ ≤ N * (N * R) := Nat.mul_le_mul_right _ hN1
      _ = N * N * R := by ring
  have q3 : N * N ≤ N * N * R := Nat.le_mul_of_pos_right _ hR1
  have q4 : R ≤ N * N * R := by
    calc R = 1 * 1 * R := by ring
      _ ≤ N * N * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul hN1 hN1)
  have hP : 1300 + 45 * a + 118 * (s * k) + 150 * (s * k * L) + 207 * (s * z) + 48 * (s * L) + 292 * (s * s) +
      158 * (s * s * L) + 8 * (k * L) + 54 * D + 545 * t1 + 858 * t2 + 44 * t3 + 20 * t4 + 176 * t5 + 6 * t6 ≤
      100000000 * (N * N * R) := by omega
  have hJP := Nat.mul_le_mul hJ hP
  have e : 180 * n * (100000000 * (N * N * R)) = 18000000000 * (N * N * R * n) := by ring
  have e2 : 20000000000 * (N * N * R * (n + 1)) = 20000000000 * (N * N * R * n) + 20000000000 * (N * N * R) := by
    ring
  omega

/--  the exact count is the same in every environment agreeing with `envCA` on the reads. -/
theorem progCAX_ob_agree {E E' : Env} (h : AgreeC E E') : WCA9.progCAX.ob E [] = WCA9.progCAX.ob E' [] := by
  rw [progCAX_ob, progCAX_ob, h.1 0 (by decide), h.1 7 (by decide), (h.2 89 (by decide)).2,
    (h.2 9 (by decide)).2, (h.2 5 (by decide)).2, (h.2 13 (by decide)).2, (h.2 81 (by decide)).2,
    (h.2 73 (by decide)).2, (h.2 185 (by decide)).2, (h.2 181 (by decide)).2, (h.2 19 (by decide)).2,
    (h.2 27 (by decide)).2, (h.2 23 (by decide)).2, (h.2 79 (by decide)).2]

/-! ### The cost of the column compile step -/

/-- **The arithmetic of the column stage cost**: with `Q = N² X v`, `P = N² (N + p) X` and `Y = S_{A.2} v²`,
the five terms of `stepsCostV_one_le` are at most a constant times `Y`. -/
theorem cost_arithC {s Q P Y X v ob bg1 bg2 xs W cb1 cb2 cb3 cb4 cb5 KO KS KW A B C D : ℕ}
    (hQ : 1 ≤ Q) (hXQ : X ≤ Q) (hob : ob ≤ KO * Q) (hbg1 : bg1 ≤ s * (ob + 1)) (hbg2 : bg2 ≤ s * (ob + 1))
    (hxs : xs ≤ KS * P) (hW : W ≤ KW * X) (h1 : cb1 ≤ A * v ^ 2) (h2 : cb2 ≤ B * X ^ 2)
    (h3 : cb3 ≤ C * v ^ 2) (h4 : cb4 ≤ 144 * v ^ 2) (h5 : cb5 ≤ D * X ^ 2)
    (a1 : Q * v ^ 2 ≤ 4 * Y) (a2 : Q * X ^ 2 ≤ Y) (a3 : P * v ^ 2 ≤ Y) :
    ob * cb1 + s * bg1 * cb2 + xs * cb3 + ((s * (ob + 1) + W + 1) * cb4 + s * bg2 * cb5) ≤
      (4 * (KO * A) + s * s * (KO + 1) * B + KS * C + 4 * ((s * (KO + 1) + KW + 1) * 144) +
        s * s * (KO + 1) * D) * Y := by
  have hb : ob + 1 ≤ (KO + 1) * Q := by nlinarith
  have e1 : ob * cb1 ≤ 4 * (KO * A) * Y :=
    calc ob * cb1 ≤ (KO * Q) * (A * v ^ 2) := Nat.mul_le_mul hob h1
      _ = KO * A * (Q * v ^ 2) := by ring
      _ ≤ KO * A * (4 * Y) := Nat.mul_le_mul_left _ a1
      _ = 4 * (KO * A) * Y := by ring
  have hbg (bg : ℕ) (h : bg ≤ s * (ob + 1)) (cb D' : ℕ) (hc : cb ≤ D' * X ^ 2) :
      s * bg * cb ≤ s * s * (KO + 1) * D' * Y :=
    calc s * bg * cb ≤ s * (s * ((KO + 1) * Q)) * (D' * X ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ hb))) hc
      _ = s * s * (KO + 1) * D' * (Q * X ^ 2) := by ring
      _ ≤ s * s * (KO + 1) * D' * Y := Nat.mul_le_mul_left _ a2
  have e2 := hbg bg1 hbg1 cb2 B h2
  have e5 := hbg bg2 hbg2 cb5 D h5
  have e3 : xs * cb3 ≤ KS * C * Y :=
    calc xs * cb3 ≤ (KS * P) * (C * v ^ 2) := Nat.mul_le_mul hxs h3
      _ = KS * C * (P * v ^ 2) := by ring
      _ ≤ KS * C * Y := Nat.mul_le_mul_left _ a3
  have e4 : (s * (ob + 1) + W + 1) * cb4 ≤ 4 * ((s * (KO + 1) + KW + 1) * 144) * Y := by
    have hWQ : W ≤ KW * Q := hW.trans (Nat.mul_le_mul_left _ hXQ)
    have h : s * (ob + 1) + W + 1 ≤ (s * (KO + 1) + KW + 1) * Q := by
      have := Nat.mul_le_mul_left s hb
      nlinarith
    calc (s * (ob + 1) + W + 1) * cb4 ≤ ((s * (KO + 1) + KW + 1) * Q) * (144 * v ^ 2) := Nat.mul_le_mul h h4
      _ = (s * (KO + 1) + KW + 1) * 144 * (Q * v ^ 2) := by ring
      _ ≤ (s * (KO + 1) + KW + 1) * 144 * (4 * Y) := Nat.mul_le_mul_left _ a1
      _ = 4 * ((s * (KO + 1) + KW + 1) * 144) * Y := by ring
  calc _ ≤ 4 * (KO * A) * Y + s * s * (KO + 1) * B * Y + KS * C * Y +
        (4 * ((s * (KO + 1) + KW + 1) * 144) * Y + s * s * (KO + 1) * D * Y) := by omega
    _ = _ := by ring

/-- The length of the column program: `|progCA| ≤ oc J + 1`. -/
theorem progCA_length_le (n p r : ℕ) : (WireCA.progCA n p r).length ≤ WireCA.oc n p r (Prm.J n) + 1 := by
  have h := oc_eq n p r (WireCA.WWA n p r) (Prm.J n)
  simp only [WireCA.progCA, List.length_append, List.length_cons, List.length_nil]
  omega

/-- **The `stepsCostV` conjunct of `TStageInV.tmpl` for the column slot**, in the stronger form
`≤ C · BdA2` (no size term), for every family agreeing with `envCA` on the template's reads, in which the
template has the column program, and every stage record with word length `WWA` and `n_C` inputs at `rCh`. -/
theorem col_cost_bd (hEV : EVC2) {T : ℕ} (E : (n p : ℕ) → UM n p → Env)
    (hag : ∀ n p Uin, AddrP.AdmW n p Uin → AgreeC (E n p Uin) (envCA n p (RS.rCh n p)))
    (hev : ∀ n p Uin, AddrP.AdmW n p Uin → WCA9.progCAX.eval (E n p Uin) [] = WireCA.progCA n p (RS.rCh n p))
    (hok : W1jB.EnvOKA E T)
    (S : TStage) (hW : ∀ n p Uin, S.W n p Uin = WireCA.WWA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireC.nC n p (RS.rCh n p)) :
    ∃ C : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin →
      stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (vA2 n p)
          (Prm.Tb n p) [(WCA9.progCAX, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        C * BdA2 n p := by
  obtain ⟨c, hc1, hc⟩ := col_ltv_c E hag hok
  obtain ⟨c₀, hc₀⟩ := hok
  refine ⟨4 * (2580000000000 * (36 * (c + 1) ^ 2)) +
    11307 * 11307 * (2580000000000 + 1) * (4 * (4000 * c + 1) ^ 2) + 1500000000000 * (36 * (45 + 1) ^ 2) +
    4 * ((11307 * (2580000000000 + 1) + 49250000 + 1) * 144) +
    11307 * 11307 * (2580000000000 + 1) * (4 * (4000 * 1 + 1) ^ 2), fun n p Uin hA => ?_⟩
  rw [hW, hn]
  have hTab := (hc₀ n p Uin hA).2.1
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hr := rCh_lin n p
  set X := n + p + 1 with hXd
  set v := vA2 n p with hvd
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hX1 : 1 ≤ X := by omega
  have hXN : X ≤ 2 ^ n + p := by have : n < 2 ^ n := Nat.lt_two_pow_self; omega
  have hvX : v ≤ 4 * X := vA2_le n p
  have hnv : n + 1 ≤ v := by rw [hvd]; unfold vA2; omega
  -- the monomials
  have hNNXX_P : 2 ^ n * 2 ^ n * X * X ≤ 2 ^ n * 2 ^ n * (2 ^ n + p) * X := by
    calc 2 ^ n * 2 ^ n * X * X = 2 ^ n * 2 ^ n * X * X := rfl
      _ ≤ 2 ^ n * 2 ^ n * (2 ^ n + p) * X := by gcongr
  have hP1 : 1 ≤ 2 ^ n * 2 ^ n * (2 ^ n + p) * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNNNp : 2 ^ n * 2 ^ n * (2 ^ n + p) ≤ 2 ^ n * 2 ^ n * (2 ^ n + p) * X := Nat.le_mul_of_pos_right _ hX1
  -- the operation count
  have hob : WCA9.progCAX.ob (E n p Uin) [] ≤ 2580000000000 * (2 ^ n * 2 ^ n * X * v) := by
    rw [progCAX_ob_agree (hag n p Uin hA)]
    have h1 := progCAX_ob_le' n p (RS.rCh n p)
    have h2 : 2 ^ n * 2 ^ n * (n + p + RS.rCh n p + 1) * (n + 1) ≤ 2 ^ n * 2 ^ n * (129 * X) * v := by gcongr
    have e : 2 ^ n * 2 ^ n * (129 * X) * v = 129 * (2 ^ n * 2 ^ n * X * v) := by ring
    omega
  -- the program
  have hxs0 := WireCA.progCA_size_ch n p
  have hlen := progCA_length_le n p (RS.rCh n p)
  have hoc := oc_le' n p (RS.rCh n p) (i := Prm.J n) le_rfl
  have hnC := nC_le n p (RS.rCh n p)
  have hRR : 2 ^ n * 2 ^ n * (n + p + RS.rCh n p + 1) * (n + p + RS.rCh n p + 1) ≤ 16641 * (2 ^ n * 2 ^ n * X * X) := by
    calc 2 ^ n * 2 ^ n * (n + p + RS.rCh n p + 1) * (n + p + RS.rCh n p + 1) ≤ 2 ^ n * 2 ^ n * (129 * X) * (129 * X) := by
          gcongr
      _ = 16641 * (2 ^ n * 2 ^ n * X * X) := by ring
  have hxs : xletsSize (WireCA.progCA n p (RS.rCh n p)) + (WireCA.progCA n p (RS.rCh n p)).length ≤
      1500000000000 * (2 ^ n * 2 ^ n * (2 ^ n + p) * X) := by
    omega
  have hnCP : WireC.nC n p (RS.rCh n p) ≤ 50000000000 * (2 ^ n * 2 ^ n * (2 ^ n + p) * X) := by omega
  have h45 : 1600000000000 * (2 ^ n * 2 ^ n * (2 ^ n + p) * X) < 2 ^ (45 * v) :=
    lin_lt_pow4 (by norm_num) (P_le n p) hv
  have hx1 : WireC.nC n p (RS.rCh n p) + xletsSize (WireCA.progCA n p (RS.rCh n p)) < 2 ^ (45 * v) := by
    omega
  have hx2 : WireC.nC n p (RS.rCh n p) + (WireCA.progCA n p (RS.rCh n p)).length < 2 ^ (45 * v) := by
    omega
  refine (stepsCostV_one_le hEV hTab hc1 hv (_root_.LinearQuerySynthesis.IBC.W12f.v_le_Tb n p) (hc n p Uin hA) (hev n p Uin hA) hx1 hx2).trans ?_
  rw [progCAX_szXP]
  have hbg (Z : ℕ) : xpBg (E n p Uin) Z [] WCA9.progCAX ≤ 11307 * (WCA9.progCAX.ob (E n p Uin) [] + 1) := by
    have := xpBg_le (E n p Uin) hTab Z WCA9.progCAX [] [] Bnd.nil
    rwa [progCAX_szXP] at this
  have hWl : WireCA.WWA n p (RS.rCh n p) ≤ 49250000 * X := WireCA.WWA_ch n p
  have h4 : cB v ≤ 144 * v ^ 2 := by
    have := cB_mul_le 1 v hv; rw [one_mul] at this; omega
  have h5 : cB (Prm.Tb n p) ≤ 4 * (4000 * 1 + 1) ^ 2 * X ^ 2 := by
    have := _root_.LinearQuerySynthesis.IBC.W1m.cB_Tb_le 1 n p; rwa [one_mul] at this
  have hQ1 : 1 ≤ 2 ^ n * 2 ^ n * X * v := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hXQ : X ≤ 2 ^ n * 2 ^ n * X * v := by
    calc X = 1 * 1 * X * 1 := by ring
      _ ≤ 2 ^ n * 2 ^ n * X * v := by gcongr
  have hSA : SA2 n p = 2 ^ n * 2 ^ n * (2 ^ n + p) * X ^ 2 := by unfold SA2; ring
  have a1 : 2 ^ n * 2 ^ n * X * v * v ^ 2 ≤ 4 * (SA2 n p * v ^ 2) := by
    rw [hSA]
    calc 2 ^ n * 2 ^ n * X * v * v ^ 2 ≤ 2 ^ n * 2 ^ n * X * (4 * X) * v ^ 2 := by gcongr
      _ = 4 * (2 ^ n * 2 ^ n * 1 * X ^ 2 * v ^ 2) := by ring
      _ ≤ 4 * (2 ^ n * 2 ^ n * (2 ^ n + p) * X ^ 2 * v ^ 2) := by gcongr; omega
  have a2 : 2 ^ n * 2 ^ n * X * v * X ^ 2 ≤ SA2 n p * v ^ 2 := by
    rw [hSA]
    have hvv : v ≤ v ^ 2 := Nat.le_self_pow (by norm_num) v
    calc 2 ^ n * 2 ^ n * X * v * X ^ 2 ≤ 2 ^ n * 2 ^ n * (2 ^ n + p) * v ^ 2 * X ^ 2 := by gcongr
      _ = 2 ^ n * 2 ^ n * (2 ^ n + p) * X ^ 2 * v ^ 2 := by ring
  have a3 : 2 ^ n * 2 ^ n * (2 ^ n + p) * X * v ^ 2 ≤ SA2 n p * v ^ 2 := by
    rw [hSA]
    have hXX : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
    gcongr
  refine (cost_arithC (s := 11307) hQ1 hXQ hob (hbg _) (hbg _) hxs hWl (cB_mul_le c v hv) (_root_.LinearQuerySynthesis.IBC.W1m.cB_Tb_le c n p)
    (cB_mul_le 45 v hv) h4 h5 a1 a2 a3).trans ?_
  unfold BdA2
  exact le_rfl

/-- **The `stepsCostV` conjunct of `TStageInV.tmpl` for the column slot**, in its target form. -/
theorem col_cost (hEV : EVC2) {T : ℕ} (E : (n p : ℕ) → UM n p → Env)
    (hag : ∀ n p Uin, AddrP.AdmW n p Uin → AgreeC (E n p Uin) (envCA n p (RS.rCh n p)))
    (hev : ∀ n p Uin, AddrP.AdmW n p Uin → WCA9.progCAX.eval (E n p Uin) [] = WireCA.progCA n p (RS.rCh n p))
    (hok : W1jB.EnvOKA E T)
    (S : TStage) (hW : ∀ n p Uin, S.W n p Uin = WireCA.WWA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireC.nC n p (RS.rCh n p)) :
    ∃ C : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin →
      stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (vA2 n p)
          (Prm.Tb n p) [(WCA9.progCAX, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (vA2 n p) + BdA2 n p) := by
  obtain ⟨C, hC⟩ := col_cost_bd hEV E hag hev hok S hW hn
  exact ⟨C, fun n p Uin hA => (hC n p Uin hA).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))⟩

/-- The column facts in the environment `envCA` itself. -/
theorem col_ltv_envCA {T : ℕ} (hok : W1jB.EnvOKA (fun n p _ => envCA n p (RS.rCh n p)) T) :
    ∃ c : ℕ, ∀ n p (Uin : UM n p), AddrP.AdmW n p Uin →
      xpLtV (envCA n p (RS.rCh n p)) (c * vA2 n p) (c * Prm.Tb n p) [] WCA9.progCAX :=
  col_ltv (fun n p _ => envCA n p (RS.rCh n p)) (fun _ _ _ _ => agreeC_refl _) hok

end W12e

end D12

end IBC

end LinearQuerySynthesis

