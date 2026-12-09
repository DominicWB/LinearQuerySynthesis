import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WireFull
import LinearQuerySynthesis.Consistency.PromiseA2WireColO
import LinearQuerySynthesis.Consistency.PromiseA2WireColR
import LinearQuerySynthesis.Consistency.PromiseA2WireMainT
import LinearQuerySynthesis.Consistency.PromiseA2WirePermO
import LinearQuerySynthesis.Consistency.PromiseA2WirePermR
import LinearQuerySynthesis.Consistency.PromiseA2WireProg
import LinearQuerySynthesis.Consistency.PromiseA2WireRowO
import LinearQuerySynthesis.Consistency.PromiseA2WireRowR
import LinearQuerySynthesis.Consistency.PromiseA2WireTerm

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WireFull.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WireFull` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireR

open SLC SLC.WExp XC Exec Bin

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

end WireR

namespace WireM

open SLC SLC.WExp XC Exec Bin

section Compose

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The source wires of a stage lie in the first stage. -/
theorem srcW_lt_w (hA : AddrP.AdmW n p Uin) {W nIn₂ : ℕ} (srcV : ℕ → ℕ)
    (hsrcV : ∀ k < nIn₂, srcV k < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length)
    {t : ℕ} (ht : t < nIn₂ * W) : srcW n p r Uin srcV W t < base2 n p r Uin := by
  obtain ⟨a'⟩ : Nonempty (Fin (OW.width n p r) → ZMod 2) := ⟨fun _ => 0⟩
  have hW : 0 < W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · rw [h, Nat.mul_zero] at ht; omega
    · exact h
  have hk : t / W < nIn₂ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
  have hb : min (t % W) (PrmB.Wh n p - 1) < PrmB.Wh n p := by
    have := Wh_pos (n := n) (p := p); omega
  exact (c1_bit_w a' hA (hsrcV _ hk) hb).2

/-- **A stage read from the first stage, appended at a later position.** A word circuit on `nIn₂`
input words of `W` bits whose input word `k` is the value of variable `srcV k` of the first stage,
run from `B ≥ base2` on wires that agree with the first stage below `base2`, holds on wire
`relocS t` the value of wire `t` of its word circuit. -/
theorem compose_at_w (hA : AddrP.AdmW n p Uin) {W nIn₂ : ℕ} {gs : List Gt}
    (hwf : WF (nIn₂ * W) gs) (F : ℕ → ℤ) (srcV : ℕ → ℕ)
    (hsrcV : ∀ k < nIn₂, srcV k < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length)
    (hF : ∀ k < nIn₂, F k = WireP.G n p r Uin a (srcV k)) (w : ℕ → ZMod 2) (B : ℕ)
    (hB : base2 n p r Uin ≤ B) (hw : ∀ t < base2 n p r Uin, w t = w1run n p r Uin a t) :
    ∀ t < nIn₂ * W + gs.length,
      run w B (gs.map (Gt.reloc (relocS (srcW n p r Uin srcV W) (nIn₂ * W) B)))
          (relocS (srcW n p r Uin srcV W) (nIn₂ * W) B t) =
        run (inBits W nIn₂ F) (nIn₂ * W) gs t := by
  have hW1 := Wh_pos (n := n) (p := p)
  have hkey : ∀ t < nIn₂ * W, w (srcW n p r Uin srcV W t) = inBits W nIn₂ F t ∧
      srcW n p r Uin srcV W t < B := by
    intro t ht
    have hW : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h | h
      · rw [h, Nat.mul_zero] at ht; omega
      · exact h
    have hk : t / W < nIn₂ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have hb : min (t % W) (PrmB.Wh n p - 1) < PrmB.Wh n p := by omega
    obtain ⟨h1, h2⟩ := c1_bit_w a hA (hsrcV _ hk) hb
    refine ⟨?_, by unfold srcW; omega⟩
    rw [hw _ (by unfold srcW; exact h2)]
    unfold srcW
    have hbits : inBits W nIn₂ F t =
        (((F (t / W) % 2 ^ W).toNat / 2 ^ (t % W) % 2 : ℕ) : ZMod 2) := by
      unfold inBits; rw [ite_eq_left ht]
    rw [hbits, hF _ hk, bit_ext hW1 (G_range_w a hA (hsrcV _ hk)) (Nat.mod_lt _ hW), ← h1,
      ZMod.natCast_zmod_val]
  exact run_compose hwf w B (srcW n p r Uin srcV W) (fun t ht => (hkey t ht).2) F
    (fun t ht => (hkey t ht).1)

/-- **The output bit of an appended stage** is its output word mod `2`, and it lies below the end
of the stage. -/
theorem stage_val_w (hA : AddrP.AdmW n p Uin) {W nIn₂ : ℕ} {gs : List Gt}
    (hwf : WF (nIn₂ * W) gs) (F : ℕ → ℤ) (srcV : ℕ → ℕ)
    (hsrcV : ∀ k < nIn₂, srcV k < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length)
    (hF : ∀ k < nIn₂, F k = WireP.G n p r Uin a (srcV k)) (w : ℕ → ZMod 2) (B : ℕ)
    (hB : base2 n p r Uin ≤ B) (hw : ∀ t < base2 n p r Uin, w t = w1run n p r Uin a t)
    {ws : List ℕ} {v : ℤ} (hH : Holds (run (inBits W nIn₂ F) (nIn₂ * W) gs) ws W v)
    (hBw : Below (nIn₂ * W + gs.length) ws) (hW : 1 ≤ W) :
    run w B (gs.map (Gt.reloc (relocS (srcW n p r Uin srcV W) (nIn₂ * W) B)))
        (relocS (srcW n p r Uin srcV W) (nIn₂ * W) B (ws.headD 0)) = (v : ZMod 2) ∧
      relocS (srcW n p r Uin srcV W) (nIn₂ * W) B (ws.headD 0) < B + gs.length := by
  have hne : ws ≠ [] := by
    intro h; have := hH.1; rw [h] at this; simp at this; omega
  have hmem : ws.headD 0 ∈ ws := by
    cases ws with
    | nil => exact absurd rfl hne
    | cons x xs => simp
  have hlt := hBw _ hmem
  refine ⟨?_, ?_⟩
  · rw [compose_at_w a hA hwf F srcV hsrcV hF w B hB hw _ hlt]
    exact AddrP.bit_of_holds hH hW
  · unfold relocS
    split_ifs with h
    · have := srcW_lt_w hA srcV hsrcV h; omega
    · omega

end Compose

section Full

variable (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

end Full

section Correct

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The output of the circuit** is the sum mod `2` of the output words of the four stages. -/
theorem oracleCircW_eval_w (hA : AddrP.AdmW n p Uin) :
    (oracleCircW n p r Uin).eval a =
      ((WireT.GT n p r Uin a (WireT.outT n p r) : ℤ) : ZMod 2) +
        ((WireC.GC n p r Uin a (WireC.outC n p r) : ℤ) : ZMod 2) +
        ((WireR.GR n p r Uin a (WireR.outR n p r) : ℤ) : ZMod 2) +
        ((WireQ.GQ n p r Uin a (WireQ.outq n p) : ℤ) : ZMod 2) := by
  obtain ⟨t1, t2, t3, -⟩ := WireT.stage_circuit_w a hA
  obtain ⟨c1, c2, c3, -⟩ := WireC.stage_circuitC_w a hA
  obtain ⟨r1, r2, r3, -⟩ := WireR.stage_circuitR_w a hA
  obtain ⟨q1, q2, q3, -⟩ := WireQ.stage_circuitQ_w (r := r) a hA
  have hWT : 1 ≤ WireT.WT n p r := by have := WireT.WT_ge (n := n) (p := p) (r := r); omega
  have hWC : 1 ≤ WireC.WW n p r := by have := WireC.WW_ge (n := n) (p := p) (r := r); omega
  have hWR : 1 ≤ WireR.WWr n p r := by have := WireR.WWr_lin n p r; omega
  have hWQ : 1 ≤ WireQ.Wq n p := Wh_pos
  have oT_mem : WireT.outT n p r < WireT.nT n p r + (WireT.progT n p r).length :=
    WireT.outT_lt n p r
  have oC_mem : WireC.outC n p r < WireC.nC n p r + (WireC.progC n p r).length := by
    have := WireC.progC_length n p r; omega
  have oR_mem : WireR.outR n p r < WireR.nIn n p r + (WireR.progR n p r).length := by
    have := WireR.progR_length n p r; omega
  have oQ_mem : WireQ.outq n p < WireQ.nInq n p + (WireQ.progQ n p).length := by
    rw [WireQ.progQ_length]; unfold WireQ.outq; omega
  -- the runs
  set w1 := w1run n p r Uin a with hw1
  set wT := run w1 (base2 n p r Uin) (gT n p r Uin) with hwT
  set wC := run wT (bC n p r Uin) (gC n p r Uin) with hwC
  set wR := run wC (bR n p r Uin) (gR n p r Uin) with hwR
  set wQ := run wR (bQ n p r Uin) (gQ n p r Uin) with hwQ
  have hbC : base2 n p r Uin ≤ bC n p r Uin := by unfold bC; omega
  have hbR : bC n p r Uin ≤ bR n p r Uin := by unfold bR; omega
  have hbQ : bR n p r Uin ≤ bQ n p r Uin := by unfold bQ; omega
  have hbX : bQ n p r Uin ≤ bX n p r Uin := by unfold bX; omega
  -- the four stages
  obtain ⟨vT, lT⟩ := stage_val_w a hA t1 (WireT.GT n p r Uin a) (WireT.src1 n p r)
    (fun k hk => src1_lt hk) (fun k hk => WireT.GT_inp a hk) w1 (base2 n p r Uin) le_rfl
    (fun t _ => rfl) (t2 _ oT_mem) (t3 _ oT_mem) hWT
  obtain ⟨vC, lC⟩ := stage_val_w a hA c1 (WireC.GC n p r Uin a) (WireC.srcC n p r)
    (fun k hk => WireC.srcC_lt hk) (fun k hk => WireC.GC_inp a hk) wT (bC n p r Uin) hbC
    (fun t ht => run_lt _ _ _ ht) (c2 _ oC_mem) (c3 _ oC_mem) hWC
  obtain ⟨vR, lR⟩ := stage_val_w a hA r1 (WireR.GR n p r Uin a) (WireR.srcR n p r)
    (fun k hk => WireR.srcR_lt hk) (fun k hk => WireR.GR_inp a hk) wC (bR n p r Uin)
    (by omega) (fun t ht => by rw [hwC, run_lt _ _ _ (by omega), hwT, run_lt _ _ _ ht])
    (r2 _ oR_mem) (r3 _ oR_mem) hWR
  obtain ⟨vQ, lQ⟩ := stage_val_w a hA q1 (WireQ.GQ n p r Uin a) (WireQ.srcQ n p r)
    (fun k hk => WireQ.srcQ_lt hk) (fun k hk => WireQ.GQ_inp a hk) wR (bQ n p r Uin)
    (by omega) (fun t ht => by rw [hwR, run_lt _ _ _ (by omega), hwC, run_lt _ _ _ (by omega),
      hwT, run_lt _ _ _ ht]) (q2 _ oQ_mem) (q3 _ oQ_mem) hWQ
  have hlT : (gT n p r Uin).length = (WireT.circT n p r).length := by simp [gT]
  have hlC : (gC n p r Uin).length = (WireC.circC n p r).length := by simp [gC]
  have hlR : (gR n p r Uin).length = (WireR.circR n p r).length := by simp [gR]
  have hlQ : (gQ n p r Uin).length = (WireQ.circQ n p).length := by simp [gQ]
  have eC : bC n p r Uin = base2 n p r Uin + (gT n p r Uin).length := rfl
  have eR : bR n p r Uin = bC n p r Uin + (gC n p r Uin).length := rfl
  have eQ : bQ n p r Uin = bR n p r Uin + (gR n p r Uin).length := rfl
  have eX : bX n p r Uin = bQ n p r Uin + (gQ n p r Uin).length := rfl
  -- the output wires lie below the later stages
  have lT' : oT n p r Uin < bC n p r Uin := by unfold oT relAt; rw [eC, hlT]; exact lT
  have lC' : oC n p r Uin < bR n p r Uin := by unfold oC relAt; rw [eR, hlC]; exact lC
  have lR' : oR n p r Uin < bQ n p r Uin := by unfold oR relAt; rw [eQ, hlR]; exact lR
  have lQ' : oQ n p r Uin < bX n p r Uin := by unfold oQ relAt; rw [eX, hlQ]; exact lQ
  -- the values at the end of the four stages
  have fT : wQ (oT n p r Uin) = ((WireT.GT n p r Uin a (WireT.outT n p r) : ℤ) : ZMod 2) := by
    rw [hwQ, run_lt _ _ _ (by omega), hwR, run_lt _ _ _ (by omega), hwC,
      run_lt _ _ _ (by omega)]
    exact vT
  have fC : wQ (oC n p r Uin) = ((WireC.GC n p r Uin a (WireC.outC n p r) : ℤ) : ZMod 2) := by
    rw [hwQ, run_lt _ _ _ (by omega), hwR, run_lt _ _ _ (by omega)]
    exact vC
  have fR : wQ (oR n p r Uin) = ((WireR.GR n p r Uin a (WireR.outR n p r) : ℤ) : ZMod 2) := by
    rw [hwQ, run_lt _ _ _ (by omega)]
    exact vR
  have fQ : wQ (oQ n p r Uin) = ((WireQ.GQ n p r Uin a (WireQ.outq n p) : ℤ) : ZMod 2) := vQ
  -- the run of the circuit
  unfold BCirc.eval oracleCircW
  simp only []
  rw [run_append]
  show run (w1run n p r Uin a) (base2 n p r Uin) (gT n p r Uin ++ (gC n p r Uin ++
    (gR n p r Uin ++ (gQ n p r Uin ++ gX n p r Uin)))) (bX n p r Uin + 2) = _
  rw [run_append, ← hw1, ← hwT, ← eC, run_append, ← hwC, ← eR, run_append, ← hwR, ← eQ,
    run_append, ← hwQ, ← eX]
  unfold gX
  rw [xor3_val wQ (by omega) lQ', fT, fC, fR, fQ]

/-- **The classical circuit computes the wire oracle on every raw address**, for every mask: the
terminal sites at depth `0`, the column, row and permutation sites at depths `1, …, J` with the
column numbers and targets out of range, and the depths above `J`, where the oracle is `0`. -/
theorem oracleCircW_bit_w (hA : AddrP.AdmW n p Uin) :
    (oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a := by
  rw [oracleCircW_eval_w a hA]
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  by_cases h0 : OW.depthW a = 0
  · rw [← WireT.term_bit_w a hA h0,
      WireC.col_zero_w a hA (by omega), WireR.row_zero_w a hA (by omega),
      WireQ.perm_zero_w a hA (by omega)]
    simp
  · rw [WireT.term_zero_w a hA h0, Int.cast_zero, zero_add]
    by_cases hJ : OW.depthW a ≤ Prm.J n
    · obtain ⟨i, hi⟩ : ∃ i, OW.depthW a = i + 1 := ⟨OW.depthW a - 1, by omega⟩
      have hiJ : i < Prm.J n := by omega
      rcases (show ((OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨
          (OW.kindW a : ℕ) = 5) ∨ ((OW.kindW a : ℕ) = 2 ∨ (OW.kindW a : ℕ) = 3) ∨
          ((OW.kindW a : ℕ) = 6 ∨ (OW.kindW a : ℕ) = 7) by omega) with hc | hc | hc
      · rw [← WireC.col_bit_w a hA hiJ hi hc, WireR.row_zero_w a hA (by omega),
          WireQ.perm_zero_w a hA (by omega)]
        simp
      · rw [WireC.col_zero_w a hA (by omega), ← WireR.row_bit_w a hA hiJ hi hc,
          WireQ.perm_zero_w a hA (by omega)]
        simp
      · rw [WireC.col_zero_w a hA (by omega), WireR.row_zero_w a hA (by omega),
          ← WireQ.perm_bit_w a hA hiJ hi hc]
        simp
    · rw [WireC.col_zero_w a hA (by omega), WireR.row_zero_w a hA (by omega),
        WireQ.perm_zero_w a hA (by omega)]
      unfold OW.oracleBitWire
      rw [ite_eq_right hJ]
      simp

/-- **The number of gates of the circuit**: the first stage, the four stages and three gates. -/
theorem oracleCircW_gates_w (hA : AddrP.AdmW n p Uin) :
    (oracleCircW n p r Uin).gates.length ≤
      3 + (2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (WireP.prog n p r (AddrP.Mtop n p Uin))) +
        (2 + 32 * WireT.WT n p r ^ 2 * xletsSize (WireT.progT n p r)) +
        (2 + 32 * WireC.WW n p r ^ 2 * xletsSize (WireC.progC n p r)) +
        (2 + 32 * WireR.WWr n p r ^ 2 * xletsSize (WireR.progR n p r)) +
        (2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (WireQ.progQ n p)) := by
  obtain ⟨a'⟩ : Nonempty (Fin (OW.width n p r) → ZMod 2) := ⟨fun _ => 0⟩
  have h1 := (WireP.prog_circuit_w a' hA).2.2
  have h2 := (WireT.stage_circuit_w a' hA).2.2.2
  have h3 := (WireC.stage_circuitC_w a' hA).2.2.2
  have h4 := (WireR.stage_circuitR_w a' hA).2.2.2
  have h5 := (WireQ.stage_circuitQ_w (r := r) a' hA).2.2.2
  simp only [oracleCircW, gates1, gT, gC, gR, gQ, gX, List.length_append, List.length_map,
    List.length_cons, List.length_nil]
  unfold wordCirc
  have e : WireQ.Wq n p = PrmB.Wh n p := rfl
  rw [e] at h5
  omega

/-- **The gate count of the classical circuit in terms of the envelopes**: with `N = 2^n`,
`U = 16384 (n + p + 1)` and `V = U + r`, at most
`13297664 U² N³ + 4096 U⁶ N² + 2^28 V⁶ + 17181966336 V⁷ N² + 17181966336 V¹³ N² + 8224 V⁴ N² + 13`
gates. -/
theorem oracleCircW_gates_le_w (hA : AddrP.AdmW n p Uin) :
    (oracleCircW n p r Uin).gates.length ≤
      13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) + 4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) +
        268435456 * V n p r ^ 6 + 17181966336 * (V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
        17181966336 * (V n p r ^ 13 * (2 ^ n * 2 ^ n)) + 8224 * (V n p r ^ 4 * (2 ^ n * 2 ^ n)) +
        13 := by
  have h0 := oracleCircW_gates_w (r := r) hA
  have hS1 := S1W_le n p r (AddrP.Mtop n p Uin)
  have hST := STW_le n p r
  have hWT := WTW_le n p r
  have hSC := WireC.SCW_le n p r
  have hWC := WireC.WWW_le n p r
  have hSR := WireR.SRW_le n p r
  have hWR := WireR.WWr_le n p r
  have hSQ := WireQ.SQW_le n p r
  have hWh : PrmB.Wh n p ≤ GateX.U n p := (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hUV : GateX.U n p ≤ V n p r := by unfold V; omega
  have h1 : PrmB.Wh n p ^ 2 * xletsSize (WireP.prog n p r (AddrP.Mtop n p Uin)) ≤
      GateX.U n p ^ 2 * (415552 * (2 ^ n) ^ 3 + 128 * (GateX.U n p ^ 4 * (2 ^ n * 2 ^ n))) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hWh 2) hS1
  have h2 : WireT.WT n p r ^ 2 * xletsSize (WireT.progT n p r) ≤
      (256 * (V n p r * V n p r)) ^ 2 * (128 * (V n p r * V n p r)) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hWT 2) hST
  have h3 : WireC.WW n p r ^ 2 * xletsSize (WireC.progC n p r) ≤
      (256 * (V n p r * V n p r)) ^ 2 *
        (8193 * (V n p r * (V n p r * V n p r * (2 ^ n * 2 ^ n)))) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hWC 2) hSC
  have h4 : WireR.WWr n p r ^ 2 * xletsSize (WireR.progR n p r) ≤
      (256 * (V n p r * V n p r)) ^ 2 * (8193 * (V n p r * (V n p r ^ 8 * (2 ^ n * 2 ^ n)))) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hWR 2) hSR
  have h5 : PrmB.Wh n p ^ 2 * xletsSize (WireQ.progQ n p) ≤
      V n p r ^ 2 * (257 * (V n p r * (V n p r * (2 ^ n * 2 ^ n)))) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (hWh.trans hUV) 2) hSQ
  have e1 : GateX.U n p ^ 2 * (415552 * (2 ^ n) ^ 3 + 128 * (GateX.U n p ^ 4 * (2 ^ n * 2 ^ n))) =
      415552 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) + 128 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) := by
    ring
  have e2 : (256 * (V n p r * V n p r)) ^ 2 * (128 * (V n p r * V n p r)) =
      8388608 * V n p r ^ 6 := by ring
  have e3 : (256 * (V n p r * V n p r)) ^ 2 *
      (8193 * (V n p r * (V n p r * V n p r * (2 ^ n * 2 ^ n)))) =
      536936448 * (V n p r ^ 7 * (2 ^ n * 2 ^ n)) := by ring
  have e4 : (256 * (V n p r * V n p r)) ^ 2 * (8193 * (V n p r * (V n p r ^ 8 * (2 ^ n * 2 ^ n)))) =
      536936448 * (V n p r ^ 13 * (2 ^ n * 2 ^ n)) := by ring
  have e5 : V n p r ^ 2 * (257 * (V n p r * (V n p r * (2 ^ n * 2 ^ n)))) =
      257 * (V n p r ^ 4 * (2 ^ n * 2 ^ n)) := by ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h5
  have f1 : 32 * PrmB.Wh n p ^ 2 * xletsSize (WireP.prog n p r (AddrP.Mtop n p Uin)) =
      32 * (PrmB.Wh n p ^ 2 * xletsSize (WireP.prog n p r (AddrP.Mtop n p Uin))) := by ring
  have f2 : 32 * WireT.WT n p r ^ 2 * xletsSize (WireT.progT n p r) =
      32 * (WireT.WT n p r ^ 2 * xletsSize (WireT.progT n p r)) := by ring
  have f3 : 32 * WireC.WW n p r ^ 2 * xletsSize (WireC.progC n p r) =
      32 * (WireC.WW n p r ^ 2 * xletsSize (WireC.progC n p r)) := by ring
  have f4 : 32 * WireR.WWr n p r ^ 2 * xletsSize (WireR.progR n p r) =
      32 * (WireR.WWr n p r ^ 2 * xletsSize (WireR.progR n p r)) := by ring
  have f5 : 32 * PrmB.Wh n p ^ 2 * xletsSize (WireQ.progQ n p) =
      32 * (PrmB.Wh n p ^ 2 * xletsSize (WireQ.progQ n p)) := by ring
  rw [f1, f2, f3, f4, f5] at h0
  omega

end Correct

end WireM

end Refined

end LinearQuerySynthesis
