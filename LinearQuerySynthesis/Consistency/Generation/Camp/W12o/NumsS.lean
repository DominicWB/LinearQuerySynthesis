import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.NumsFirst

set_option autoImplicit false

/-!
# Widened numbers stage at the small budget `BdS`

Proves `nsQ_htS`, `nsP_htS`, `nsP_budgetS`, and `genNumsS` at the small budget `BdS`:

* number lists with up to `2000` operations (was `1000`), with the register room `b + 10100 < 2^Zj`
  (`pow_roomS`: it holds at `Zj = Zi + 12` from `8 ≤ b`, `b + a < 2^Zi`);
* the budget `BdS n p = (n+p+1)³ + (n+p+1) · vA2³` in place of `BdG`: the proofs use only
  `(n+p+1)³ ≤ BdG`, `(n+p+1) vA2³ ≤ BdG` and `(n+1)³ ≤ BdG` (`BdG_ge`), which hold for `BdS` (`BdS_ge`);
  `BdS ≤ 2 · BdG` (`BdS_le_BdG`).

**`genNumsS`**: an environment of numbers only, given by a checked list over `aG`, has a generator
`EnvGenZB BdS` (no input promise) at every block `g` and table count `T`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12o

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-- **The small generator budget**: `(n+p+1)³ + (n+p+1) · vA2³`. -/
def BdS (n p : ℕ) : ℕ := (n + p + 1) ^ 3 + (n + p + 1) * vA2 n p ^ 3

theorem BdS_ge (n p : ℕ) : (n + p + 1) ^ 3 ≤ BdS n p ∧ (n + p + 1) * vA2 n p ^ 3 ≤ BdS n p ∧
    (n + 1) ^ 3 ≤ BdS n p := by
  have h : (n + 1) ^ 3 ≤ (n + p + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  unfold BdS
  omega

/-- `BdS ≤ 2 · BdG`. -/
theorem BdS_le_BdG (n p : ℕ) : BdS n p ≤ 2 * BdG n p := by
  obtain ⟨h1, h2, -⟩ := BdG_ge n p
  unfold BdS
  omega

/-- The register room at `Zi + 12`. -/
theorem pow_roomS (b a Zi : ℕ) (hb : 8 ≤ b) (hZ : b + a < 2 ^ Zi) : b + 10100 < 2 ^ (Zi + 12) ∧
    2 ^ Zi ≤ 2 ^ (Zi + 12) := by
  have e : 2 ^ (Zi + 12) = 2 ^ Zi * 4096 := by rw [pow_add]; norm_num
  refine ⟨?_, by omega⟩
  rw [e]; omega

theorem nsQ_htS (b g Zj : ℕ) (hb : 2 ≤ b) (hbZ : b + 10100 < 2 ^ Zj) (hg : g < 2 ^ Zj) (es : List AE)
    (hw : wfL 1 caG es = true) (hm : mxL caG es ≤ 50000) (hops : opsL es ≤ 2000) (hlen : es.length ≤ 20)
    (n p : ℕ) (s0 : St) :
    W1gc.HT (AtOK b n p s0) (nsQ b g es) (NsOK b g n p es s0) (nsQCost n p Zj es) := by
  intro s ⟨⟨kr, ka, ko⟩, rb, rb1, rb2, rb3, rb4, rb5⟩
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have hlt := ltG hw hm n p
  obtain ⟨⟨q1, q2, q3, q4⟩, qc⟩ := evPL_spec b 4 (b + 4) (b + 64) (aG n p) (ZG n p) Zj rfl (by omega)
    (by omega) hZ2 es (b + 40) (by omega) (by omega) (by omega) hlt (by unfold scrL; omega) s
    ⟨fun i hi => by
      rcases i with _ | _ | _ | _ | i
      · simpa [aG] using rb
      · simpa [aG] using rb1
      · simpa [aG] using rb2
      · simpa [aG] using rb3
      · exact absurd hi (by simp [aG]), rb4⟩
  set s1 := ((evPL b 4 (b + 4) (b + 64) (b + 40) es).run s).val with hs1
  have kq (j : ℕ) (hj : j < b + 40) : s1.reg j = s.reg j := q2 j (Or.inl hj) (Or.inl (by omega))
  have hval (i : ℕ) (hi : i < es.length) : ((es.map (AE.eval (aG n p))).getD i 0) < 2 ^ ZG n p := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    exact lt_of_Lt (by omega) _ (hlt _ (List.getElem_mem _))
  have hZD : es.length ≤ 2 ^ ZG n p := by
    have := lt_pow_ZG (n := n) (p := p) (x := es.length) (by have := ZG_ge n p; omega); omega
  obtain ⟨w1, w2, w3, w4, w5, wc⟩ := W1gc.wrRegs_spec g (b + 30) (b + 40) Zj (ZG n p) hg (by omega) es.length s1
    (fun i _ => by omega) (by omega) hZD (by omega)
    (fun i hi => by rw [q1 i hi]; simpa using hval i hi)
  have hrun : ((nsQ b g es).run s).val = ((W1gc.wrRegs g (b + 30) (b + 40) es.length).run s1).val := rfl
  have hcost : ((nsQ b g es).run s).cost = ((evPL b 4 (b + 4) (b + 64) (b + 40) es).run s).cost +
      ((W1gc.wrRegs g (b + 30) (b + 40) es.length).run s1).cost := rfl
  have kw (j : ℕ) (hj : j < b + 30) : ((W1gc.wrRegs g (b + 30) (b + 40) es.length).run s1).val.reg j = s.reg j := by
    rw [w4 j (by omega), kq j (by omega)]
  refine ⟨?_, ?_⟩
  · rw [hrun]
    refine ⟨fun j hj => by rw [kw j (by omega), kr j hj], by rw [w5, q4, ko], by rw [kw _ (by omega), rb],
      by rw [kw _ (by omega), rb1], by rw [kw _ (by omega), rb2], by rw [kw _ (by omega), rb3],
      by rw [kw _ (by omega), rb4], by rw [kw _ (by omega), rb5], fun i hi => ?_, fun i hi => ?_,
      fun A hA => ?_⟩
    · rw [w1 i hi, q1 i hi]
    · rw [w2 i hi, q3, ka]
    · rw [w3 A hA, q3, ka]
  · rw [hcost]; unfold nsQCost; omega

theorem nsP_htS (b g Zj : ℕ) (hb : 2 ≤ b) (hbZ : b + 10100 < 2 ^ Zj) (hg : g < 2 ^ Zj) (es : List AE)
    (hw : wfL 1 caG es = true) (hm : mxL caG es ≤ 50000) (hops : opsL es ≤ 2000) (hlen : es.length ≤ 20)
    (n p : ℕ) (s0 : St) (h0 : s0.reg 0 = n) (h1 : s0.reg 1 = p) :
    W1gc.HT (fun s => s = s0) (nsP b g es) (NsOK b g n p es s0) (atCost n p Zj + nsQCost n p Zj es) :=
  (atP_ht b Zj hb (by omega) n p s0 h0 h1).seq (nsQ_htS b g Zj hb hbZ hg es hw hm hops hlen n p s0)

set_option maxHeartbeats 1600000 in
/-- **The widened numbers stage within the small budget `BdS`** (`nsP_budgetS`). -/
theorem nsP_budgetS (n p Zi : ℕ) (es : List AE) (hops : opsL es ≤ 2000) (hlen : es.length ≤ 20) :
    atCost n p (Zi + 12) + nsQCost n p (Zi + 12) es ≤ KN * BdS n p * cB Zi := by
  obtain ⟨B1, B2, B3⟩ := BdS_ge n p
  set X := cB Zi with hX
  set N := n + p + 1 with hN
  set V := vA2 n p with hVd
  set Bd := BdS n p with hBd
  have hX4 : 4 ≤ X := by rw [hX]; exact cB_ge Zi
  have hN1 : 1 ≤ N := by omega
  have hV1 : 1 ≤ V := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hZj : Zi + 12 ≤ 4 * X := by rw [hX]; unfold cB; nlinarith
  have hcBZj : cB (Zi + 12) ≤ 625 * X := by rw [hX]; unfold cB; nlinarith
  have hZG : ZG n p ≤ 100000002 * N := by rw [ZG_eq]; omega
  have hcBZG : cB (ZG n p) ≤ 4 * 300000000 ^ 2 * N ^ 2 := cB_le_sq _ (by omega)
  have hopZG : AE.opC (ZG n p) ≤ 16 * 300000000 ^ 3 * N ^ 3 := opC_le_cube _ (by omega)
  have hZsV := Zs_le n p
  have hopZs : AE.opC (Zs n p) ≤ 16 * 25 ^ 3 * V ^ 3 := opC_le_cube _ (by omega)
  have hcB2Zs : cB (2 * Zs n p) ≤ 4 * 45 ^ 2 * V ^ 2 := cB_le_sq _ (by omega)
  have hcBZs : cB (Zs n p) ≤ 4 * 25 ^ 2 * V ^ 2 := cB_le_sq _ (by omega)
  have hL := L_le_N n p
  have hcBn : cB (n + 10) ≤ 4 * 21 ^ 2 * (n + 1) ^ 2 := cB_le_sq _ (by omega)
  have hl3 : opsL [lE, AE.lit 0, eZs] + [lE, AE.lit 0, eZs].length ≤ 1000 := by
    have := lE_ops
    have : opsL [lE, AE.lit 0, eZs] = lE.ops + (lE.ops + 2) := by simp [opsL, eZs_ops, AE.ops]
    simp only [List.length_cons, List.length_nil]; omega
  -- the products
  have hNN : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num) _
  have hN2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hV2 : V ^ 2 ≤ V ^ 3 := Nat.pow_le_pow_right hV1 (by norm_num)
  have hn1 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hn2 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have P1 : N * X ≤ Bd * X := Nat.mul_le_mul_right _ (hNN.trans B1)
  have P2 : N ^ 2 * X ≤ Bd * X := Nat.mul_le_mul_right _ (hN2.trans B1)
  have P3 : N ^ 3 * X ≤ Bd * X := Nat.mul_le_mul_right _ B1
  have P4 : N * V ^ 3 * X ≤ Bd * X := Nat.mul_le_mul_right _ B2
  have P5 : (n + 1) ^ 3 * X ≤ Bd * X := Nat.mul_le_mul_right _ B3
  have P0 : X ≤ Bd * X := by
    have : 1 ≤ Bd := le_trans (Nat.one_le_pow _ _ (by omega)) B1
    nlinarith
  -- the pieces of atCost
  have a1 : Zi + 12 + ZG n p + 1 ≤ 100000007 * (N * X) := by nlinarith
  have a2 : (181 * n + 5) * (7 * cB (n + 10) + 16 * (Zi + 12 + n + 11)) ≤ 10 ^ 9 * ((n + 1) ^ 3 * X) := by
    have e1 : 7 * cB (n + 10) + 16 * (Zi + 12 + n + 11) ≤ 20000 * ((n + 1) ^ 2 * X) := by
      have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have : n + 11 ≤ 11 * (n + 1) ^ 2 := by nlinarith
      nlinarith
    calc (181 * n + 5) * (7 * cB (n + 10) + 16 * (Zi + 12 + n + 11)) ≤
          (181 * (n + 1)) * (20000 * ((n + 1) ^ 2 * X)) := Nat.mul_le_mul (by omega) e1
      _ = 3620000 * ((n + 1) ^ 3 * X) := by ring
      _ ≤ 10 ^ 9 * ((n + 1) ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have a3 : 3 * (Zi + 12 + ZG n p + 1) + cB (ZG n p) ≤ 10 ^ 18 * (N ^ 2 * X) := by
    have : N * X ≤ N ^ 2 * X := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
    have : cB (ZG n p) * 1 ≤ (4 * 300000000 ^ 2 * N ^ 2) * X := Nat.mul_le_mul hcBZG (by omega)
    nlinarith
  have a4 : 8 * (opsL [lE, AE.lit 0, eZs] + [lE, AE.lit 0, eZs].length) * AE.opC (ZG n p) * cB (Zi + 12) ≤
      10 ^ 36 * (N ^ 3 * X) := by
    calc 8 * (opsL [lE, AE.lit 0, eZs] + [lE, AE.lit 0, eZs].length) * AE.opC (ZG n p) * cB (Zi + 12) ≤
          8 * 1000 * (16 * 300000000 ^ 3 * N ^ 3) * (625 * X) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hl3) hopZG) hcBZj
      _ = 8 * 1000 * (16 * 300000000 ^ 3) * 625 * (N ^ 3 * X) := by ring
      _ ≤ 10 ^ 36 * (N ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have a5 : gStepCost n p (Zi + 12) ≤ 10 ^ 12 * (V ^ 3 * X) := by
    unfold gStepCost
    have g1 : 8 * (5 + 1) * AE.opC (Zs n p) * cB (Zi + 12) ≤ 48 * 250000 * 625 * (V ^ 3 * X) := by
      calc 8 * (5 + 1) * AE.opC (Zs n p) * cB (Zi + 12) ≤ 48 * (16 * 25 ^ 3 * V ^ 3) * (625 * X) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hopZs) hcBZj
        _ = 48 * 250000 * 625 * (V ^ 3 * X) := by ring
    have g2 : 3 * (Zi + 12 + 2 * Zs n p + 1) + cB (2 * Zs n p) ≤ 100000 * (V ^ 3 * X) := by
      have : V ^ 2 * 1 ≤ V ^ 3 * X := Nat.mul_le_mul hV2 (by omega)
      have : V ≤ V ^ 3 := Nat.le_self_pow (by norm_num) _
      have : V * 1 ≤ V ^ 3 * X := Nat.mul_le_mul this (by omega)
      have : 1 * X ≤ V ^ 3 * X := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
      nlinarith
    nlinarith
  have a6 : cB (Zi + 12 + Zs n p) ≤ 10 ^ 7 * (V ^ 3 * X) := by
    have h1 := cB_add_le (Zi + 12) (Zs n p)
    have h2 : cB (Zi + 12) * cB (Zs n p) ≤ (625 * X) * (4 * 25 ^ 2 * V ^ 2) := Nat.mul_le_mul hcBZj hcBZs
    have h3 : (625 * X) * (4 * 25 ^ 2 * V ^ 2) = 1562500 * (V ^ 2 * X) := by ring
    have h4 : V ^ 2 * X ≤ V ^ 3 * X := Nat.mul_le_mul_right _ hV2
    omega
  have a7 : Prm.L n p * (cB (Zi + 12 + Zs n p) + gStepCost n p (Zi + 12)) ≤ 10 ^ 15 * (N * V ^ 3 * X) := by
    calc Prm.L n p * (cB (Zi + 12 + Zs n p) + gStepCost n p (Zi + 12)) ≤
          (100 * N) * (10 ^ 7 * (V ^ 3 * X) + 10 ^ 12 * (V ^ 3 * X)) := Nat.mul_le_mul hL (by omega)
      _ = (100 * (10 ^ 7 + 10 ^ 12)) * (N * V ^ 3 * X) := by ring
      _ ≤ 10 ^ 15 * (N * V ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have a8 : 2 * (Zi + 12 + Zs n p) + 2 ≤ 1000 * (V ^ 3 * X) := by
    have : V ≤ V ^ 3 := Nat.le_self_pow (by norm_num) _
    have : V * 1 ≤ V ^ 3 * X := Nat.mul_le_mul this (by omega)
    have : 1 * X ≤ V ^ 3 * X := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
    nlinarith
  have a9 : V ^ 3 * X ≤ N * V ^ 3 * X := by
    calc V ^ 3 * X = 1 * V ^ 3 * X := by ring
      _ ≤ N * V ^ 3 * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN1)
  -- nsQCost
  have b1 : 8 * (opsL es + es.length) * AE.opC (ZG n p) * cB (Zi + 12) ≤ 10 ^ 37 * (N ^ 3 * X) := by
    calc 8 * (opsL es + es.length) * AE.opC (ZG n p) * cB (Zi + 12) ≤
          8 * 2020 * (16 * 300000000 ^ 3 * N ^ 3) * (625 * X) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hopZG) hcBZj
      _ = 8 * 2020 * (16 * 300000000 ^ 3) * 625 * (N ^ 3 * X) := by ring
      _ ≤ 10 ^ 37 * (N ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have b2 : es.length * (7 * (Zi + 12 + ZG n p + 1)) ≤ 140 * (100000007 * (N * X)) := by
    calc es.length * (7 * (Zi + 12 + ZG n p + 1)) ≤ 20 * (7 * (100000007 * (N * X))) :=
          Nat.mul_le_mul hlen (Nat.mul_le_mul_left _ a1)
      _ = 140 * (100000007 * (N * X)) := by ring
  unfold atCost nsQCost
  have e : KN * Bd * X = KN * (Bd * X) := by ring
  rw [e]
  unfold KN
  omega

/-- **Unconditional generator for a numbers-only environment at the small budget `BdS`** (`genNumsS`). -/
theorem genNumsS (es : List AE) (hw : wfL 1 caG es = true) (hm : mxL caG es ≤ 50000) (hops : opsL es ≤ 2000)
    (hlen : es.length ≤ 20) (f : ℕ → ℕ → List ℕ) (hf : ∀ n p, es.map (AE.eval (aG n p)) = f n p)
    (g T : ℕ) : EnvGenZB BdS (fun n p _ => envG (f n p) [] [] []) g T := by
  refine ⟨fun b _ => nsP b g es, KN, fun b a Zi hb ha hg hZ n p Uin s hs => ?_⟩
  obtain ⟨h0, h1, -, hz⟩ := hs
  obtain ⟨hbZ, hpw⟩ := pow_roomS b a Zi hb hZ
  obtain ⟨⟨k1, k2, -, -, -, -, -, -, c1, c2, c3⟩, hc⟩ :=
    nsP_htS b g (Zi + 12) (by omega) hbZ (by omega) es hw hm hops hlen n p s h0 h1 s rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, k1, fun A _ hA => c3 A (by omega), k2⟩, hc.trans (nsP_budgetS n p Zi es hops hlen)⟩
  · intro i
    by_cases hi : i < es.length
    · rw [c1 i hi, hf]; rfl
    · rw [c2 i (by omega), hz g le_rfl (by omega) i]
      show (0 : ℤ) = (((f n p).getD i 0 : ℕ) : ℤ)
      rw [List.getD_eq_default _ _ (by rw [← hf]; simpa using hi)]; rfl
  · intro i
    rw [c3 _ (by omega), hz _ (by omega) (by omega) i]; rfl
  · intro t ht i
    refine ⟨?_, ?_⟩
    · rw [c3 _ (by omega), hz _ (by omega) (by omega) i]; simp [envG]
    · rw [c3 _ (by omega), hz _ (by omega) (by omega) i]; simp [envG]
  · intro t _ i
    simp [envG]

end W12o

end IBC

end LinearQuerySynthesis

