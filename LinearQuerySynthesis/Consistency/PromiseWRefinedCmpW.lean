import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.Refined.CmpW

/-! # Input promise: `Refined.CmpW` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section Mask

variable {n p r : ℕ}

end Mask

section SetRC

variable {W : Type*} [DecidableEq W] [Fintype W] {K : ℕ} {A : Type*} [DecidableEq A] [Fintype A]

end SetRC

section Addr

variable {n p r : ℕ}

variable {WR WP : Type} [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP]

end Addr

section Block

end Block



section RefOnce

variable {Y W A T : Type*} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype A]
  [DecidableEq A] {K : ℕ}

end RefOnce

section Compiled

variable (n p r : ℕ)

/--
 **The circuit of Appendix H.4 in elementary gates with queries of `OW.oracleBitWire`.** For all
`n`, `p` and `r` there are wires `W`, address wires `A`, an elementary circuit `os` on the
compiled wires `CW W K_M A` (the register, the `K_M`-bit word buffer, `A` and the response) with
`26 J + 106` queries, at most `gatesW n p r` elementary gates and at most `qubitsW n p r` wires,
an address map `sel` from the buffer, `A` and `W` to the wire addresses of `OW.oracleBitWire`, and
data inputs `inp: Fin (2^n) → St W` (injective) with `n` data wires `dW`: the clean code
`cleanSt (inp a)` holds the binary digits of `a` on the data wires (the low `n` index wires of the
top level) and `0` on every other wire; such that for every
unitary `U` and every input `U_in` satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p` (`DyC (Prm.inExp n p)`: fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`), when every query is
answered by `OW.oracleBitWire n p r U_in` at the address `sel`, the block of the circuit between
the clean data inputs is within
`2^{-(p+1)}/8 + (32 L_{26} + 4096 J) 2^{-r} + (53 d₀ + 48 e_* J)·8·2^{-r}` of `U`.
-/
theorem refined_wire_compiled_w :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, -, hcU, hcT, hcq, hrg, hW, hcb, hhw, hlw, ⟨ε', hε', hce⟩, hwR, hwP, hgC, -, hz⟩ :=
    levelSpecXE_top n p r
  have hl : ∀ (t : Fin (Prm.J n + 1) × Fin 8) (y : R), (loc t y).1 < 2 ^ Prm.K₁ n p ∧
      (loc t y).2.1 < 2 ^ Prm.K₁ n p ∧ (loc t y).2.2.1 < 2 ^ Prm.K₁ n p :=
    fun t y => hrg t y (Nat.lt_succ_iff.1 t.1.2)
  have hlw' : ∀ t y u, locBit (Prm.K₁ n p) (Prm.qQ n p) (loc t y) u = (lw t u).elim 0 (E.enc y) :=
    fun t y u => hlw t y u (Nat.lt_succ_iff.1 t.1.2)
  let eT := Prm.topEquiv n
  let idxEq' := idxEq.trans (Equiv.prodCongr (Equiv.sumCongr eT (Equiv.refl _)) (Equiv.refl _))
  let ι : Fin (2 ^ n) → R := fun a => idxEq'.symm (Sum.inl a, rw₀)
  have hι : Function.Injective ι := by
    intro a a' h
    have := congrArg (fun y => (idxEq' y).1) h
    simpa [ι] using this
  -- the data wires: the low `n` index wires of the top level
  have hok := Prm.ok n p
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) hok.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  set dW : Fin n ↪ CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p) :=
    ⟨fun j => Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))), fun j j' h => by
      have h1 : ci.ι (Fin.castLE hnK j) = ci.ι (Fin.castLE hnK j') := by simpa using h
      exact Fin.castLE_injective hnK (ci.ι.injective h1)⟩ with hdW
  have hdWa : ∀ j, dW j = Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))) := fun j => rfl
  -- the clean codes: the data on the data wires, every other wire `0`
  have hcode : ∀ (a : Fin (2 ^ n)) (x : CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p)),
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)) : St (CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p))) x =
        if h : ∃ j, dW j = x then natBits n a h.choose else 0 :=
    cleanSt_top_data n p r ci dW hdWa hz
  refine ⟨WR ⊕ (WP ⊕ QA r (Prm.L n p)), AW n p, inferInstance, inferInstance, inferInstance, inferInstance,
    ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw) e, selA r hw, fun a => (encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a), dW,
    ?_, ?_, ?_, fun a a' h => hι ((encPool E (WP ⊕ QA r (Prm.L n p))).enc_injective h), hcode, fun U Uin hU' => ?_⟩
  · rw [looks_ecompile, hce.looks_eq, hcq]
  · have h := gates_ecompile_le (c := OW.jW n + 3 + OW.locW n p)
      (fun t => length_convA_le (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t) e
    rw [hce.looks_eq, hcq] at h
    unfold gatesW
    omega
  · simp only [CW, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    simp only [Fintype.card_sum, Fintype.card_fin] at hwP
    unfold qubitsW
    omega
  -- the words read from the oracle
  have hg := PrmB.qEval_goodTop_w n p U (Prm.inQC n p Uin) hU'
  have hwd : wordsOf n p r Uin hist loc = wd (PrmB.qEval n p (Prm.inQC n p Uin)) := by
    funext t y
    rw [wordsOf_eq Uin hist loc t y (hl t y), hW _ t y (Nat.lt_succ_iff.1 t.1.2)]
    rfl
  -- the oracle words of the compiled sites
  set g : St (AW n p) × St (WR ⊕ (WP ⊕ QA r (Prm.L n p))) → Fin (OW.KM n p r) → ZMod 2 := fun z j =>
    OW.oracleBitWire n p r Uin (selA r hw (Pi.single j 1, z)) with hgdef
  have hG : ∀ t y, g (alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t ((encPool E (WP ⊕ QA r (Prm.L n p))).enc y), (encPool E (WP ⊕ QA r (Prm.L n p))).enc y) =
      wordsOf n p r Uin hist loc t y := by
    intro t y
    funext j
    show OW.oracleBitWire n p r Uin (selA r hw (Pi.single j 1, _)) = _
    rw [selA_eq hist loc hw lw hhw hlw' t y]
    rfl
  have hq : wordFn g = fun z => OW.oracleBitWire n p r Uin (selA r hw z) := by
    funext z
    obtain ⟨m, a, x⟩ := z
    show dot (g (a, x)) m = OW.oracleBitWire n p r Uin (Fin.append m (Fin.append a (histW hw x)))
    rw [oracleBitWire_append]
    rfl
  have hI := ecompile_impl (K := OW.KM n p r) (A := AW n p) hce hcU
    (fun t => convA_spec (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t) g (wordsOf n p r Uin hist loc) hG
  rw [hq] at hI
  have hblk := Impl.block_le hI ι hι
  -- the logical block
  have hU : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      unitaryGroup (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 eT
  have hb := hcb _ hU _ hg
  have hlog : ‖(Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a')) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
        (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) := by
    rw [hwd]
    refine le_trans (le_trans (le_of_eq ?_) ((norm_submatrix_le _ eT.symm.injective
      eT.symm.injective).trans hb)) (top_err_le n p r)
    congr 1
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (selA r hw z))
      (ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw) e) (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a'))))
    (Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a'))
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  have hblk' : ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin
      (selA r hw z)) (ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw) e) (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a')))) -
      Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a')‖ ≤ ε' := hblk
  linarith

/--
 **The circuit of Appendix H.4 in elementary gates with queries of `OW.oracleBitWire`, with
the reference of the grid transforms prepared once** (H.4, "Fourier phase from a reusable
register"): as `refined_wire_compiled`, with at most `gatesWR n p r` elementary gates.
-/
theorem refined_wire_compiled_ref_w :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesWR n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, -, hcU, hcT, hcq, hrg, hW, hcb, hhw, hlw, ⟨ε', hε', hce⟩, hwR, hwP, -,
    ⟨eo, hRO, hgO⟩, hz⟩ :=
    levelSpecXE_top n p r
  set Pc : ECirc (WR ⊕ (WP ⊕ QA r (Prm.L n p))) :=
    prefX r (Prm.L n p) (RefP.abR r (estar (Prm.L n p))) WR WP with hPc
  have hl : ∀ (t : Fin (Prm.J n + 1) × Fin 8) (y : R), (loc t y).1 < 2 ^ Prm.K₁ n p ∧
      (loc t y).2.1 < 2 ^ Prm.K₁ n p ∧ (loc t y).2.2.1 < 2 ^ Prm.K₁ n p :=
    fun t y => hrg t y (Nat.lt_succ_iff.1 t.1.2)
  have hlw' : ∀ t y u, locBit (Prm.K₁ n p) (Prm.qQ n p) (loc t y) u = (lw t u).elim 0 (E.enc y) :=
    fun t y u => hlw t y u (Nat.lt_succ_iff.1 t.1.2)
  let eT := Prm.topEquiv n
  let idxEq' := idxEq.trans (Equiv.prodCongr (Equiv.sumCongr eT (Equiv.refl _)) (Equiv.refl _))
  let ι : Fin (2 ^ n) → R := fun a => idxEq'.symm (Sum.inl a, rw₀)
  have hι : Function.Injective ι := by
    intro a a' h
    have := congrArg (fun y => (idxEq' y).1) h
    simpa [ι] using this
  -- the data wires: the low `n` index wires of the top level
  have hok := Prm.ok n p
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) hok.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  set dW : Fin n ↪ CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p) :=
    ⟨fun j => Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))), fun j j' h => by
      have h1 : ci.ι (Fin.castLE hnK j) = ci.ι (Fin.castLE hnK j') := by simpa using h
      exact Fin.castLE_injective hnK (ci.ι.injective h1)⟩ with hdW
  have hdWa : ∀ j, dW j = Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))) := fun j => rfl
  -- the clean codes: the data on the data wires, every other wire `0`
  have hcode : ∀ (a : Fin (2 ^ n)) (x : CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p)),
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)) : St (CW (WR ⊕ (WP ⊕ QA r (Prm.L n p))) (OW.KM n p r) (AW n p))) x =
        if h : ∃ j, dW j = x then natBits n a h.choose else 0 :=
    cleanSt_top_data n p r ci dW hdWa hz
  refine ⟨WR ⊕ (WP ⊕ QA r (Prm.L n p)), AW n p, inferInstance, inferInstance, inferInstance, inferInstance,
    ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
      (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc))), selA r hw, fun a => (encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a), dW,
    ?_, ?_, ?_, fun a a' h => hι ((encPool E (WP ⊕ QA r (Prm.L n p))).enc_injective h), hcode, fun U Uin hU' => ?_⟩
  · rw [looks_ecompile, EOps.looks_append, EOps.looks_append, EOps.looks_ofCirc,
      EOps.looks_ofCirc, ← hRO.looks_eq, hce.looks_eq, hcq]
    omega
  · have h := gates_ecompile_le (c := OW.jW n + 3 + OW.locW n p)
      (fun t => length_convA_le (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t)
      (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc)))
    rw [EOps.looks_append, EOps.looks_append, EOps.looks_ofCirc, EOps.looks_ofCirc,
      ← hRO.looks_eq, hce.looks_eq, hcq, EOps.gates_append, EOps.gates_append, EOps.gates_ofCirc,
      EOps.gates_ofCirc, ECirc.length_adj] at h
    have hP : Pc.length ≤ estar (Prm.L n p) * (2742 * r + 4587) :=
      length_prefX_le (r := r) (L := Prm.L n p) (RefP.abR r (estar (Prm.L n p))) WR WP
    simp only [Nat.zero_add, Nat.add_zero] at h
    unfold gatesWR
    omega
  · simp only [CW, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    simp only [Fintype.card_sum, Fintype.card_fin] at hwP
    unfold qubitsW
    omega
  -- the words read from the oracle
  have hg := PrmB.qEval_goodTop_w n p U (Prm.inQC n p Uin) hU'
  have hwd : wordsOf n p r Uin hist loc = wd (PrmB.qEval n p (Prm.inQC n p Uin)) := by
    funext t y
    rw [wordsOf_eq Uin hist loc t y (hl t y), hW _ t y (Nat.lt_succ_iff.1 t.1.2)]
    rfl
  -- the oracle words of the compiled sites
  set g : St (AW n p) × St (WR ⊕ (WP ⊕ QA r (Prm.L n p))) → Fin (OW.KM n p r) → ZMod 2 := fun z j =>
    OW.oracleBitWire n p r Uin (selA r hw (Pi.single j 1, z)) with hgdef
  have hG : ∀ t y, g (alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t ((encPool E (WP ⊕ QA r (Prm.L n p))).enc y), (encPool E (WP ⊕ QA r (Prm.L n p))).enc y) =
      wordsOf n p r Uin hist loc t y := by
    intro t y
    funext j
    show OW.oracleBitWire n p r Uin (selA r hw (Pi.single j 1, _)) = _
    rw [selA_eq hist loc hw lw hhw hlw' t y]
    rfl
  have hq : wordFn g = fun z => OW.oracleBitWire n p r Uin (selA r hw z) := by
    funext z
    obtain ⟨m, a, x⟩ := z
    show dot (g (a, x)) m = OW.oracleBitWire n p r Uin (Fin.append m (Fin.append a (histW hw x)))
    rw [oracleBitWire_append]
    rfl
  have hI := ecompile_impl_ref (K := OW.KM n p r) (A := AW n p) hce hcU hRO
    (fun t => convA_spec (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw t) g (wordsOf n p r Uin hist loc) hG
    (fun t x x' hxx => by
      have hreg : ∀ w : WR, x (.inl w) = x' (.inl w) := fun w => hxx _ fun hw => by
        obtain ⟨a, ha⟩ := wiresC_prefX hw
        exact Sum.inl_ne_inr ha
      have h1 : alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t x =
          alphaA (WP := WP ⊕ QA r (Prm.L n p)) lw t x' := by
        funext i
        unfold alphaA srcA
        split_ifs
        · rfl
        · rfl
        · rcases lw t _ with _ | w
          · rfl
          · exact hreg w
      have h2 : histW hw x = histW hw x' := by
        funext v
        exact hreg _
      simp only [hgdef, selA, h1, h2])
  rw [hq] at hI
  have hblk := Impl.block_le hI ι hι
  -- the logical block
  have hU : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      unitaryGroup (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 eT
  have hb := hcb _ hU _ hg
  have hlog : ‖(Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a')) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
        (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) := by
    rw [hwd]
    refine le_trans (le_trans (le_of_eq ?_) ((norm_submatrix_le _ eT.symm.injective
      eT.symm.injective).trans hb)) (top_err_le n p r)
    congr 1
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (selA r hw z))
      (ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
        (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc)))) (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a'))))
    (Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a'))
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  have hblk' : ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin
      (selA r hw z)) (ecompile (convA (r := r) (WP := WP ⊕ QA r (Prm.L n p)) lw)
        (EOps.ofCirc Pc ++ (eo ++ EOps.ofCirc (ECirc.adj Pc)))) (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a)))
      (cleanSt ((encPool E (WP ⊕ QA r (Prm.L n p))).enc (ι a')))) -
      Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc) (ι a) (ι a')‖ ≤ ε' := hblk
  linarith

end Compiled

end RS

end Refined

end LinearQuerySynthesis
