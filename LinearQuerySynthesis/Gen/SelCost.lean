/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.SelT
import LinearQuerySynthesis.Gen.CompileCost
import LinearQuerySynthesis.Gen.Tactic

/-!
# Counted generation: the cost of a selection stage

* `SelT.progT_cdA`: every intermediate number of the template is at most `16 M³` when the
  parameters are at most `M` (computed by `decide`).
* `SelT.progT_ob`: the template performs `total · (390 + 92 n + 1888 s + 14 min(total, n))`
  operations.
* **`SelT.prog_counted`**: the counted program of a stage, shifted by `b`, is `P.prog` shifted by
  `b`, at a cost of at most `total · (390 + 106 n + 1888 s) · cB Z`.
* `SelT.prmsC`: the environment of a stage, counted; `prmsC_val`, `prmsC_cost_le`
  (`(40 + b + E1 + dT) · cB Z`).
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp SelC

namespace SelT

attribute [local irreducible] Exec.cN

theorem progT_cdA : progT.cdA [] = (16, 3) := by decide

theorem progT_ob (P : Par) : progT.ob (env P) [] = P.total * 390 + P.total * P.n * 92 +
    P.total * P.s * 1888 + P.total * min P.total P.n * 14 := by
  simp only [progT, PE.ob, TE.ob, NE.ob, NE.vb, exprAtT, stepET, dec3T, tET, eET, nET, r2ET, bET,
    wET, qET, accET, hET, idxET, uET, dET, prodT, cmulT, gramT, wTermT, eCZ, dltZ, divT, mOfT,
    testET, geZT, mIT, sbT, xIT, uInT, tIT, eIT, nIT, r2IT, bIT, wIT, qIT, accIT, hIT, ZE.ob,
    en0, en1, en22, List.getD_cons_zero, List.nil_append]
  ring

theorem progT_ob_le (P : Par) : progT.ob (env P) [] ≤ P.total * (390 + 106 * P.n + 1888 * P.s) := by
  rw [progT_ob]
  have : P.total * min P.total P.n ≤ P.total * P.n := Nat.mul_le_mul_left _ (min_le_right _ _)
  nlinarith

theorem envB (P : Par) {M : ℕ} (hP : ∀ i, (env P).en i ≤ M) : EnvB (env P) M :=
  ⟨⟨hP, fun _ _ => by simp [env]⟩, fun _ => by simp [env], fun _ _ => by simp [env]⟩

theorem tabOK (P : Par) : (env P).TabOK := fun _ _ => le_rfl

/-- **The counted program of a selection stage**: the program shifted by `b`, at a cost of at
most `total · (390 + 106 n + 1888 s) · cB Z`, when the parameters are at most `M` and
`16 M³ < 2^Z`. -/
theorem prog_counted (P : Par) {M Z b : ℕ} (hM : 1 ≤ M) (hP : ∀ i, (env P).en i ≤ M) (hZ : 1 ≤ Z)
    (hb : b < 2 ^ Z) (h : 16 * M ^ 3 < 2 ^ Z) :
    (progT.evalC (env P) b []).val = P.prog.map (shift b) ∧
      (progT.evalC (env P) b []).cost ≤ P.total * (390 + 106 * P.n + 1888 * P.s) * cB Z := by
  refine ⟨by rw [PE.evalC_val, progT_eval], ?_⟩
  have h1 := PE.cost_le_of_cdA (E := env P) (b := b) progT hM (envB P hP) (tabOK P) hZ hb
    (by rw [progT_cdA]; exact h)
  exact h1.trans (Nat.mul_le_mul_right _ (progT_ob_le P))

/-! ### The environment, counted -/

/-- **The environment of a stage, counted.** -/
def prmsC (P : Par) : Cnt (List ℕ) := do
  let ss ← mulN P.s P.s
  let q2 ← mulN 2 ss
  let ns ← mulN P.n P.s
  let nIn ← mulN 2 ns
  let dx2 ← mulN P.DX P.DX
  let L ← mulN P.n dx2
  let oNA ← mulN 3 q2
  let kq ← mulN P.K q2
  let kq4 ← mulN 4 kq
  let oR2 ← addN oNA kq4
  let q4 ← mulN 4 q2
  let oB ← addN q4 kq4
  let oW1 ← addN oB 1
  let oQ1 ← addN oW1 nIn
  let oW2 ← addN oQ1 P.n
  let oQ2 ← addN oW2 nIn
  let oAcc ← addN oQ2 P.n
  let oH ← addN oAcc P.n
  let oIdx ← addN oH P.n
  let oU ← addN oIdx 1
  let SZ ← addN oU P.n
  let sSZ ← mulN P.s SZ
  let t1 ← addN P.n sSZ
  let total ← addN t1 P.n
  let pb ← pow2C P.b
  let offs ← pow2C P.E1
  let e3 ← mulN 3 P.E1
  let dT ← addN e3 1
  let pdT ← pow2C dT
  let LL ← mulN L L
  let om1 ← mulN offs LL
  let a1 ← addN pdT LL
  let a2 ← subN a1 1
  let mg1 ← divN a2 LL
  let om2 ← mulN offs L
  let b1 ← addN pdT L
  let b2 ← subN b1 1
  let mg2 ← divN b2 L
  let c1 ← mulN 3 dx2
  let c3 ← mulN c1 pb
  let nms ← subN P.n P.s
  pure [P.n, P.s, P.K, P.b, P.DX, P.W, P.E1, q2, nIn, L, oNA, oR2, oB, oW1, oQ1, oW2, oQ2, oAcc,
    oH, oIdx, oU, SZ, total, pb, offs, dT, om1, mg1, om2, mg2, c3, dx2, nms]

theorem prmsC_val (P : Par) : (prmsC P).val = prms P := by
  simp only [prmsC, val_bind, val_pure, mulN_val, addN_val, subN_val, divN_val, pow2C_val]
  rfl

theorem two_pow_succ_le {x Z : ℕ} (h : 2 ^ x < 2 ^ Z) : x + 1 ≤ Z :=
  (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h

set_option maxHeartbeats 1000000 in
/-- **The cost of the environment of a stage.** -/
theorem prmsC_cost_le (P : Par) {Z : ℕ} (hZ : 3 ≤ Z) (hP : ∀ i, (env P).en i < 2 ^ Z)
    (hd : 2 ^ P.dT + P.L * P.L + P.L < 2 ^ Z) :
    (prmsC P).cost ≤ (40 + P.b + P.E1 + P.dT) * cB Z := by
  have h8 : 8 ≤ 2 ^ Z := calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  have hn : P.n < 2 ^ Z := hP 0
  have hs : P.s < 2 ^ Z := hP 1
  have hK : P.K < 2 ^ Z := hP 2
  have hb : P.b < 2 ^ Z := hP 3
  have hDX : P.DX < 2 ^ Z := hP 4
  have hE1 : P.E1 < 2 ^ Z := hP 6
  have hq2 : P.q2 < 2 ^ Z := hP 7
  have hnIn : P.nIn < 2 ^ Z := hP 8
  have hL : P.L < 2 ^ Z := hP 9
  have hoNA : P.oNA < 2 ^ Z := hP 10
  have hoR2 : P.oR2 < 2 ^ Z := hP 11
  have hoB : P.oB < 2 ^ Z := hP 12
  have hoW1 : P.oW1 < 2 ^ Z := hP 13
  have hoQ1 : P.oQ1 < 2 ^ Z := hP 14
  have hoW2 : P.oW2 < 2 ^ Z := hP 15
  have hoQ2 : P.oQ2 < 2 ^ Z := hP 16
  have hoAcc : P.oAcc < 2 ^ Z := hP 17
  have hoH : P.oH < 2 ^ Z := hP 18
  have hoIdx : P.oIdx < 2 ^ Z := hP 19
  have hoU : P.oU < 2 ^ Z := hP 20
  have hSZ : P.SZ < 2 ^ Z := hP 21
  have htot : P.total < 2 ^ Z := hP 22
  have hpb : 2 ^ P.b < 2 ^ Z := hP 23
  have hoffs : P.offs < 2 ^ Z := hP 24
  have hdT : P.dT < 2 ^ Z := hP 25
  have hom1 : P.offs * (P.L * P.L) < 2 ^ Z := hP 26
  have hom2 : P.offs * P.L < 2 ^ Z := hP 28
  have hc3 : 3 * (P.DX * P.DX) * 2 ^ P.b < 2 ^ Z := hP 30
  have hdx2 : P.DX * P.DX < 2 ^ Z := hP 31
  have hc1 : 3 * (P.DX * P.DX) ≤ 3 * (P.DX * P.DX) * 2 ^ P.b :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hLL : P.L * P.L ≤ P.offs * (P.L * P.L) :=
    Nat.le_mul_of_pos_left _ (by unfold Par.offs; positivity)
  have hpdT : 2 ^ P.dT < 2 ^ Z := by omega
  have p1 := pow2C_cost_le (Zc := Z) P.b (two_pow_succ_le hpb)
  have p2 := pow2C_cost_le (Zc := Z) P.E1 (two_pow_succ_le hoffs)
  have p3 := pow2C_cost_le (Zc := Z) P.dT (two_pow_succ_le hpdT)
  simp only [Par.q2, Par.nIn, Par.L, Par.oNA, Par.oR2, Par.oB, Par.oW1, Par.oQ1, Par.oW2, Par.oQ2,
    Par.oAcc, Par.oH, Par.oIdx, Par.oU, Par.SZ, Par.total, Par.offs, Par.dT] at *
  simp only [prmsC, cost_bind, mulN_cost, addN_cost, subN_cost, divN_cost, cost_pure, mulN_val,
    addN_val, subN_val, divN_val, pow2C_val]
  rw [add_mul, add_mul, add_mul]
  cost_close Z

end SelT

end Gen

end LinearQuerySynthesis
