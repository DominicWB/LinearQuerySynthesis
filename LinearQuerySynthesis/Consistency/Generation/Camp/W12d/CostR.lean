import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.CntNP
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.Size
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.GenV2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.WW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EVC2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1t.ObSA2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.SzReal

set_option autoImplicit false

/-!
# The stage cost of the row stage at the index width `c · v_{A.2}` (GenV2 form)

`stepsCostV = stepV.cost + (szXP (ob + 1) + W + 1) cB(c v) + szXP · xpBg(c v) · cB(T_b)`, with

* `stepV.cost` = the counted evaluation (`evc2_strong` at `(c v, c T_b)`, through `progRBX_ltV`) and the
 let-compile (`GenX.xletsCompC_cost_le` at width `c v`, its size `≤ szXP (ob + 1)` by `xp_size_le`);
* `ob ≤ 9246469086026815186 · S_{A.2}` (`progRBX_ob_SA2`), `W ≤ 4438100 (n + p + 1)` (`WWrS_le_lin`);
* `xpBg(c v) ≤ xpC fR ≤ 11000000 · N² (N + p) v²` (`progRBX_xpBg_le`, `progRBX_cnt_np`: the flagged constants
 along the branch actually taken), and `cB(c T_b) = O((n + p + 1)²)`.

* **`SRB_stepsCostV_le`**: `stepsCostV … ≤ C · S_{A.2} v_{A.2}² = C · BdA2` (stronger: no gate or size term);
* **`SRB_costV2`**: the `TStageInV2.tmpl` cost field for `SRB` form.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Exec Gen SLC Refined Refined.XC Refined.Bin Refined.WRowBT F1bW1i W1k

/-- The width constant of the row stage. -/
abbrev cR : ℕ := 157286401


theorem S_pos (n p : ℕ) : 1 ≤ SA2 n p := by
  unfold SA2
  have h1 : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow _ _ (Nat.two_pow_pos n)
  have h2 : 1 ≤ 2 ^ n + p := by have := Nat.two_pow_pos n; omega
  have h3 : 1 ≤ (n + p + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc 1 = 1 * 1 * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

theorem P_le_S (n p : ℕ) : n + p + 1 ≤ SA2 n p := by
  have := P2_le_SA2 n p
  have : n + p + 1 ≤ (n + p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

/-- `S_{A.2} < 2^(5 v)`: every factor is below `2^v`. -/
theorem S_lt (n p : ℕ) : SA2 n p ≤ (2 ^ vA2 n p) ^ 5 := by
  have hc : n + p + 3 ≤ 2 ^ Nat.clog 2 (n + p + 3) := Nat.le_pow_clog (by norm_num) _
  have hv : vA2 n p = 1 + n + Nat.clog 2 (n + p + 3) := rfl
  have hV : 2 ^ vA2 n p = 2 * 2 ^ n * 2 ^ Nat.clog 2 (n + p + 3) := by
    rw [hv, pow_add, pow_add]; ring
  set V := 2 ^ vA2 n p
  set c := 2 ^ Nat.clog 2 (n + p + 3)
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h1 : 2 ^ n ≤ V := by rw [hV]; nlinarith
  have h2 : 2 ^ n + p ≤ V := by rw [hV]; nlinarith
  have h3 : n + p + 1 ≤ V := by rw [hV]; nlinarith
  unfold SA2
  calc (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 ≤ V ^ 2 * V * V ^ 2 := by gcongr
    _ = V ^ 5 := by ring

set_option maxHeartbeats 2000000 in
/-- **The stage cost of the row stage at the index width `cR · v_{A.2}`**: at most `C · S_{A.2} v_{A.2}²`. -/
theorem SRB_stepsCostV_le (n p : ℕ) (W : ℕ) (hW : W ≤ 4438100 * (n + p + 1)) :
    stepsCostV W (WireR.nIn n p (RS.rCh n p) * W) (WireR.nIn n p (RS.rCh n p) * W + 1) (cR * vA2 n p)
        (Prm.Tb n p) [(progRBX, envWRBb n p (RS.rCh n p), 0)] (initS W (WireR.nIn n p (RS.rCh n p))) ≤
      (9246469086026815186 * (36 * (cR + 1) ^ 2) + 28218 * (9246469086026815187) * (36 * (cR + 1) ^ 2) +
          (28218 * 9246469086026815187 + 4438101) * (36 * (cR + 1) ^ 2) +
          28218 * 11000000 * (4 * (4000 * cR + 1) ^ 2) + 28218 * 11000000 * (4 * (4000 * 1 + 1) ^ 2)) *
        (SA2 n p * vA2 n p ^ 2) := by
  set E := envWRBb n p (RS.rCh n p)
  set nI := WireR.nIn n p (RS.rCh n p)
  have hv1 : 1 ≤ vA2 n p := by unfold vA2; omega
  have hS1 := S_pos n p
  have hPS := P_le_S n p
  have hT : E.TabOK := envWRBb_tabOK n p (RS.rCh n p)
  have hsz : szXP progRBX = 28218 := IBC.W1m.progRBX_szXP_real
  have hob : progRBX.ob E [] ≤ 9246469086026815186 * SA2 n p := progRBX_ob_SA2 n p
  have hcB : cB (cR * vA2 n p) ≤ 36 * (cR + 1) ^ 2 * vA2 n p ^ 2 := cB_mul_le cR (vA2 n p) hv1
  have hcT : cB (cR * Prm.Tb n p) ≤ 4 * (4000 * cR + 1) ^ 2 * (n + p + 1) ^ 2 := IBC.W1m.cB_Tb_le cR n p
  have hcT1 : cB (1 * Prm.Tb n p) ≤ 4 * (4000 * 1 + 1) ^ 2 * (n + p + 1) ^ 2 := IBC.W1m.cB_Tb_le 1 n p
  rw [one_mul] at hcT1
  -- the wide constants
  have hbg : xpBg E (cR * vA2 n p) [] progRBX ≤ 11000000 * ((2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2) :=
    (progRBX_xpBg_le n p).trans (progRBX_cnt_np n p)
  have hSdef : SA2 n p = (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 := rfl
  -- the counted evaluation
  have hev := W12b.evc2_strong E (cR * vA2 n p) (cR * Prm.Tb n p) 0 progRBX [] [] hT (Nat.two_pow_pos _) Bnd.nil
    (progRBX_ltV n p)
  -- the let-compile
  have hval : (progRBX.evalC E 0 []).val = progRBX.eval E [] := by
    rw [RT.XP.evalC_val, _root_.LinearQuerySynthesis.Refined.GenS.map_xshift_zero]
  have hsize := xp_size_le hT progRBX [] [] Bnd.nil
  rw [hsz] at hsize
  have hnI0 := envWRBb_en_le (atoms_vA2 n p) 5 (by decide)
  have hX : (2 ^ (2000 * vA2 n p)) ^ 5000 = 2 ^ (10000000 * vA2 n p) := by rw [← pow_mul]; ring_nf
  have hnI : WireR.nIn n p (RS.rCh n p) ≤ 2 ^ (10000000 * vA2 n p) := by
    have := hnI0; rw [hX] at this; exact this
  have hS5 : SA2 n p ≤ 2 ^ (10000000 * vA2 n p) := by
    have h1 := S_lt n p
    have h2 : (2 ^ vA2 n p) ^ 5 = 2 ^ (5 * vA2 n p) := by rw [← pow_mul]; ring_nf
    rw [h2] at h1
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbig : WireR.nIn n p (RS.rCh n p) + 28218 * (9246469086026815186 * SA2 n p + 1) <
      2 ^ (cR * vA2 n p) := by
    have hX1 : 1 ≤ 2 ^ (10000000 * vA2 n p) := Nat.one_le_two_pow
    have h1 : 9246469086026815186 * SA2 n p ≤ 9246469086026815186 * 2 ^ (10000000 * vA2 n p) :=
      Nat.mul_le_mul_left _ hS5
    have h3 : 1208925819614629174706176 * 2 ^ (10000000 * vA2 n p) < 2 ^ (cR * vA2 n p) := by
      rw [show (1208925819614629174706176 : ℕ) = 2 ^ 80 by norm_num, ← pow_add]
      exact Nat.pow_lt_pow_right (by norm_num) (by simp only [cR]; omega)
    generalize 2 ^ (cR * vA2 n p) = Z at h3 ⊢
    generalize 2 ^ (10000000 * vA2 n p) = X at h3 h1 hX1 hnI hS5 ⊢
    omega
  have hlet := GenX.xletsCompC_cost_le (Z := cR * vA2 n p) (progRBX.evalC E 0 []).val id nI nI
    (by rw [hval]; omega) (by rw [hval]; omega)
  rw [hval] at hlet
  -- assemble
  simp only [stepsCostV, initS, stepV_cost, add_zero]
  rw [hsz]
  have t1 : progRBX.ob E [] * cB (cR * vA2 n p) ≤ 9246469086026815186 * (36 * (cR + 1) ^ 2) * (SA2 n p * vA2 n p ^ 2) := by
    calc progRBX.ob E [] * cB (cR * vA2 n p) ≤ (9246469086026815186 * SA2 n p) * (36 * (cR + 1) ^ 2 * vA2 n p ^ 2) :=
          Nat.mul_le_mul hob hcB
      _ = _ := by ring
  have t2 : (xletsSize (progRBX.eval E []) + (progRBX.eval E []).length) * cB (cR * vA2 n p) ≤
      28218 * 9246469086026815187 * (36 * (cR + 1) ^ 2) * (SA2 n p * vA2 n p ^ 2) := by
    have : xletsSize (progRBX.eval E []) + (progRBX.eval E []).length ≤ 28218 * 9246469086026815187 * SA2 n p := by
      have := Nat.mul_le_mul_left 28218 (Nat.add_le_add_right hob 1)
      nlinarith
    calc _ ≤ (28218 * 9246469086026815187 * SA2 n p) * (36 * (cR + 1) ^ 2 * vA2 n p ^ 2) := Nat.mul_le_mul this hcB
      _ = _ := by ring
  have t3 : (28218 * (progRBX.ob E [] + 1) + W + 1) * cB (cR * vA2 n p) ≤
      (28218 * 9246469086026815187 + 4438101) * (36 * (cR + 1) ^ 2) * (SA2 n p * vA2 n p ^ 2) := by
    have : 28218 * (progRBX.ob E [] + 1) + W + 1 ≤ (28218 * 9246469086026815187 + 4438101) * SA2 n p := by
      have := Nat.mul_le_mul_left 28218 (Nat.add_le_add_right hob 1)
      nlinarith
    calc _ ≤ ((28218 * 9246469086026815187 + 4438101) * SA2 n p) * (36 * (cR + 1) ^ 2 * vA2 n p ^ 2) :=
          Nat.mul_le_mul this hcB
      _ = _ := by ring
  have t4 : 28218 * xpBg E (cR * vA2 n p) [] progRBX * cB (cR * Prm.Tb n p) ≤
      28218 * 11000000 * (4 * (4000 * cR + 1) ^ 2) * (SA2 n p * vA2 n p ^ 2) := by
    calc _ ≤ 28218 * (11000000 * ((2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2)) *
          (4 * (4000 * cR + 1) ^ 2 * (n + p + 1) ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hbg) hcT
      _ = _ := by rw [hSdef]; ring
  have t5 : 28218 * xpBg E (cR * vA2 n p) [] progRBX * cB (Prm.Tb n p) ≤
      28218 * 11000000 * (4 * (4000 * 1 + 1) ^ 2) * (SA2 n p * vA2 n p ^ 2) := by
    calc _ ≤ 28218 * (11000000 * ((2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2)) *
          (4 * (4000 * 1 + 1) ^ 2 * (n + p + 1) ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hbg) hcT1
      _ = _ := by rw [hSdef]; ring
  rw [hsz] at hev
  have e : (9246469086026815186 * (36 * (cR + 1) ^ 2) + 28218 * 9246469086026815187 * (36 * (cR + 1) ^ 2) +
      (28218 * 9246469086026815187 + 4438101) * (36 * (cR + 1) ^ 2) +
      28218 * 11000000 * (4 * (4000 * cR + 1) ^ 2) + 28218 * 11000000 * (4 * (4000 * 1 + 1) ^ 2)) *
      (SA2 n p * vA2 n p ^ 2) = 9246469086026815186 * (36 * (cR + 1) ^ 2) * (SA2 n p * vA2 n p ^ 2) +
        28218 * 9246469086026815187 * (36 * (cR + 1) ^ 2) * (SA2 n p * vA2 n p ^ 2) +
        (28218 * 9246469086026815187 + 4438101) * (36 * (cR + 1) ^ 2) * (SA2 n p * vA2 n p ^ 2) +
        28218 * 11000000 * (4 * (4000 * cR + 1) ^ 2) * (SA2 n p * vA2 n p ^ 2) +
        28218 * 11000000 * (4 * (4000 * 1 + 1) ^ 2) * (SA2 n p * vA2 n p ^ 2) := by ring
  rw [e, hval]
  omega

/-- The constant of the row-stage cost. -/
abbrev CR : ℕ :=
  9246469086026815186 * (36 * (cR + 1) ^ 2) + 28218 * (9246469086026815187) * (36 * (cR + 1) ^ 2) +
    (28218 * 9246469086026815187 + 4438101) * (36 * (cR + 1) ^ 2) +
    28218 * 11000000 * (4 * (4000 * cR + 1) ^ 2) + 28218 * 11000000 * (4 * (4000 * 1 + 1) ^ 2)

/-- **The cost field of `TStageInV2.tmpl` for the row stage** (GenV2, `Zw = v_{A.2}`, `Bd = BdA2`), with the
template `progRBX` and the environment `envWRBb`: `c = cR`, and the bound is `C · BdA2` alone (stronger: no
gate or size term, no promise). -/
theorem SRB_costV2 : ∃ c C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    stepsCostV (W1m.SRB.W n p Uin) (W1m.SRB.nIn n p Uin * W1m.SRB.W n p Uin)
        (W1m.SRB.nIn n p Uin * W1m.SRB.W n p Uin + 1) (c * vA2 n p) (Prm.Tb n p)
        [(progRBX, (fun n p (_ : UM n p) => envWRBb n p (RS.rCh n p)) n p Uin, 0)]
        (initS (W1m.SRB.W n p Uin) (W1m.SRB.nIn n p Uin)) ≤
      C * (((W1m.SRB.circ n p Uin).length + W1m.SRB.sz n p Uin) * cB (vA2 n p) + BdA2 n p) := by
  refine ⟨cR, CR, fun n p Uin _ => ?_⟩
  have hW : W1m.SRB.W n p Uin ≤ 4438100 * (n + p + 1) := by
    have h1 := WWrS_le_lin n p (RS.rCh n p)
    have h2 : RS.rCh n p ≤ 2 * n + 3 * p + 127 := RS.rCh_le n p
    show WireRS.WWrS n p (RS.rCh n p) ≤ _
    omega
  have h := SRB_stepsCostV_le n p (W1m.SRB.W n p Uin) hW
  have e : BdA2 n p = SA2 n p * vA2 n p ^ 2 := rfl
  refine h.trans ?_
  rw [e]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

end W12d

end D12

end IBC

end LinearQuerySynthesis

