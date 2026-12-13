import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Elem.MainEG

/-! # Input promise: `Elem.MainEG` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section OWord

variable {J N cR K : ℕ}

end OWord

section Adapter

variable {W : Type*} [DecidableEq W] [Fintype W] {nW : ℕ}

end Adapter

section Split

variable {X : Type*} [DecidableEq X] {n : ℕ}

variable [Fintype X]

end Split

section Main

variable (n p : ℕ)

/--
 **Equal-register synthesis in elementary gates with the compiled Boolean oracle: the clean block.** For
every `n`, `p` and rotation words `wd` within `η` (of length at most `Lw`): the circuit, data wires
and adapter of `thm11_elementary_bit` (the adapter is `convGs` of explicit coefficients `cf`); for
every unitary `U` and every promised dyadic input `U_in`, with the queries answered by the adapter followed by `Prm.bitCirc U_in`, the isometry
`V = cleanV dW M` of the circuit `M` on the clean data (an isometry) has the clean block
`B = J† V` (`J = cleanJ dW`, the data on the data wires and every other wire `0`) within
`2^{-(p+1)}/8 + εE n p η` of `U` in operator norm.
-/
theorem thm11_elementary_bit_block_w {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ widthE n p ∧ EOps.gates ops ≤ gatesE n p Lw ∧
      nIn ≤ widthE n p ∧ Wd = awq n p + 1 ∧ WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      (∃ cf : Aq n ⊕ Wr → ℕ, 2 ≤ Wd ∧ (∀ v, (cf v : ℤ) < 2 ^ (Wd - 1)) ∧ adC = convGs Wd eIn cf 0 ∧
        adO = fun j : Fin (awq n p) => (convOut Wd eIn cf 0).getD j 0) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        (cleanV dW (EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops))ᴴ *
            cleanV dW (EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops) = 1 ∧
        ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops) -
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  obtain ⟨R, RW, WR, WP, iR, jR, nR, iRW, jRW, iWR, jWR, iWP, jWP, idxEq, rw₀, a₀, c, wdT, NE,
    ci, cX, e, hcU, -, hcq, hnum, hW, hcb, -, hz, hce, hnR, hnP, hg⟩ := levelSpecEG_top n p hwd hwL
  have hok := Prm.ok n p
  have hN0 : 0 < 2 ^ n := Nat.two_pow_pos n
  have hcR0 : 0 < Prm.cRTop n p := lt_of_le_of_lt (Nat.zero_le _) (hnum (Classical.arbitrary R))
  have hpow : ((Prm.J n + 1) * 8 + 1) * (2 ^ n * Prm.cRTop n p) ≤ 2 ^ awq n p := Nat.le_pow_clog (by norm_num) _
  have hcRaw : Prm.cRTop n p ≤ 2 ^ awq n p :=
    le_trans (Nat.le_mul_of_pos_left _ hN0) (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hpow)
  have haw1 : 1 ≤ awq n p := by
    rcases Nat.eq_zero_or_pos (awq n p) with h0 | h0
    · exfalso
      rw [h0, pow_zero] at hpow
      have h1 : 1 ≤ 2 ^ n * Prm.cRTop n p := Nat.mul_pos hN0 hcR0
      have h2 : 9 * 1 ≤ ((Prm.J n + 1) * 8 + 1) * (2 ^ n * Prm.cRTop n p) :=
        Nat.mul_le_mul (by omega) h1
      omega
    · exact h0
  -- the data wires
  have hnK : n ≤ (ppT n p).K₁ := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) hok.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  set dW : Fin n ↪ CW (WR ⊕ WP) (Kq n p) (Aq n) :=
    ⟨fun j => Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))), fun j j' h => by
      have h1 : ci.ι (Fin.castLE hnK j) = ci.ι (Fin.castLE hnK j') := by simpa using h
      exact Fin.castLE_injective hnK (ci.ι.injective h1)⟩ with hdW
  -- the adapter
  set cT : Aq n → ℕ := fun t => Prm.cRTop n p * (2 ^ n * tagIdx (Prm.J n) (some t)) with hcT
  set cX' : WR → ℕ := fun w => if cX w < 2 ^ awq n p then cX w else 0 with hcX'
  set cf : Aq n ⊕ (WR ⊕ WP) → ℕ := Sum.elim cT (Sum.elim cX' 0) with hcf
  set nIn : ℕ := Fintype.card (Aq n ⊕ (WR ⊕ WP)) with hnIn
  set eIn : Fin nIn ≃ Aq n ⊕ (WR ⊕ WP) := (Fintype.equivFin _).symm with heIn
  set Wd : ℕ := awq n p + 1 with hWd
  have hWd2 : 2 ≤ Wd := by omega
  have hcT_lt : ∀ t, cT t < 2 ^ awq n p := fun t => by
    have h := addrCode_lt_pow (J := Prm.J n) (K := 0) (N := 2 ^ n) (Equiv.refl (Fin (Prm.cRTop n p)))
      ((0 : Fin 0 → ZMod 2), (some t, ((⟨0, hN0⟩ : Fin (2 ^ n)), (⟨0, hcR0⟩ : Fin (Prm.cRTop n p)))))
    have e1 : addrCode (Equiv.refl (Fin (Prm.cRTop n p)))
        ((0 : Fin 0 → ZMod 2), (some t, ((⟨0, hN0⟩ : Fin (2 ^ n)), (⟨0, hcR0⟩ : Fin (Prm.cRTop n p))))) = cT t := by
      show 0 + Prm.cRTop n p * (0 + 2 ^ n * tagIdx (Prm.J n) (some t)) = _
      simp [hcT]
    rw [e1] at h
    exact h
  have hcfb : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1) := by
    intro v
    rw [show Wd - 1 = awq n p by omega]
    rcases v with t | w | q
    · exact_mod_cast hcT_lt t
    · show ((if cX w < 2 ^ awq n p then cX w else 0 : ℕ) : ℤ) < 2 ^ awq n p
      split_ifs with h
      · exact_mod_cast h
      · exact_mod_cast Nat.two_pow_pos (awq n p)
    · show ((0 : ℕ) : ℤ) < 2 ^ awq n p
      exact_mod_cast Nat.two_pow_pos (awq n p)
  have hC0 : ((0 : ℕ) : ℤ) < 2 ^ (Wd - 1) := by exact_mod_cast Nat.two_pow_pos _
  obtain ⟨hwfA, hlenA, -, -⟩ := convGs_facts eIn cf 0 hWd2 hcfb hC0
  refine ⟨WR ⊕ WP, inferInstance, inferInstance, ecompile convT e, dW, nIn, Wd, eIn,
    convGs Wd eIn cf 0, fun j => (convOut Wd eIn cf 0).getD j 0, ?_, hok.hJ, ?_, ?_, ?_, rfl,
    hwfA, hlenA, ⟨cf, hWd2, hcfb, rfl, rfl⟩, fun U Uin hU => ?_⟩
  · rw [looks_ecompile, hce.looks_eq, hcq]
  · simp only [CW, Kq, Aq, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit]
    unfold widthE
    omega
  · have h := gates_ecompile_le (conv := convT (W := WR ⊕ WP) (K := Kq n p) (T := Aq n)) (c := 1)
      (fun t => by simp [convT]) e
    rw [hce.looks_eq, hcq] at h
    simp only [Kq] at h
    unfold gatesE
    omega
  · simp only [hnIn, Aq, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    unfold widthE
    omega
  -- the oracle
  obtain ⟨hb1, hb2, -, hb4⟩ := Prm.bitCirc_spec_w n p Uin U hU
  refine ⟨⟨hb1, hb2, hb4⟩, ?_⟩
  have hgood := qEval_goodTop_w n p U (Prm.inQC n p Uin) hU
  set o := Prm.qEval n p (Prm.inQC n p Uin) with ho
  set g : St (Aq n) × St (WR ⊕ WP) → Fin (Kq n p) → ZMod 2 := fun ax =>
    oWord (Prm.J n) (2 ^ n) (Prm.cRTop n p) (Kq n p) (Prm.WTopX n p o) fun j =>
      run (inBits Wd nIn (convX eIn (Sum.elim ax.1 ax.2))) (nIn * Wd) (convGs Wd eIn cf 0)
        ((convOut Wd eIn cf 0).getD j 0) with hgdef
  have hF : qOracle n p Wd eIn (convGs Wd eIn cf 0) (fun j => (convOut Wd eIn cf 0).getD j 0) Uin =
      wordFn g := by
    funext q
    unfold qOracle
    rw [hb4]
    exact oracleN_append (Prm.WTopX n p o) q.1 _
  rw [hF]
  -- the oracle on the codes
  have hsum : ∀ (t : Aq n) (y : R), 0 + ∑ i : Fin nIn, cf (eIn i) *
      ((Sum.elim (oneHot t) ((NE.addClean WP).E.enc y) : St (Aq n ⊕ (WR ⊕ WP))) (eIn i)).val =
      wNum cX (NE.E.enc y) + Prm.cRTop n p * (0 + 2 ^ n * tagIdx (Prm.J n) (some t)) := by
    intro t y
    rw [zero_add, Equiv.sum_comp eIn (fun v => cf v *
      ((Sum.elim (oneHot t) ((NE.addClean WP).E.enc y) : St (Aq n ⊕ (WR ⊕ WP))) v).val)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [hcf, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, NumEnc.addClean_enc]
    have h1 : ∑ t' : Aq n, cT t' * (oneHot t t').val = cT t := by
      rw [Finset.sum_eq_single t]
      · simp only [oneHot]
        exact Nat.mul_one _
      · intro t' _ ht'
        simp [oneHot, ht']
      · simp
    have h2 : ∑ w : WR, cX' w * (NE.E.enc y w).val = wNum cX (NE.E.enc y) := by
      show wNum cX' (NE.E.enc y) = _
      refine wNum_le_of _ fun w hw => ?_
      have hb : (NE.E.enc y w).val = 1 := by
        have := ZMod.val_lt (NE.E.enc y w)
        omega
      have hle : cX w ≤ wNum cX (NE.E.enc y) := by
        have := Finset.single_le_sum (f := fun w' => cX w' * (NE.E.enc y w').val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
        simpa [wNum, hb] using this
      have hlt : cX w < 2 ^ awq n p := lt_of_le_of_lt hle ((hnum y).trans_le hcRaw)
      simp [hcX', hlt]
    rw [h1, h2, hcT]
    ring
  have hG : ∀ (t : Aq n) (y : R), g (oneHot t, (NE.addClean WP).E.enc y) = wdT o t y := by
    intro t y
    have hlt : wNum cX (NE.E.enc y) + Prm.cRTop n p * (0 + 2 ^ n * tagIdx (Prm.J n) (some t)) <
        2 ^ awq n p :=
      addrCode_lt_pow (J := Prm.J n) (K := 0) (N := 2 ^ n) (Equiv.refl (Fin (Prm.cRTop n p)))
        ((0 : Fin 0 → ZMod 2), (some t, ((⟨0, hN0⟩ : Fin (2 ^ n)), (⟨_, hnum y⟩ : Fin _))))
    have hbits : (fun j : Fin (awq n p) => run (inBits Wd nIn (convX eIn (Sum.elim (oneHot t)
        ((NE.addClean WP).E.enc y)))) (nIn * Wd) (convGs Wd eIn cf 0)
          ((convOut Wd eIn cf 0).getD j 0)) = natBits (awq n p) (wNum cX (NE.E.enc y) +
            Prm.cRTop n p * (0 + 2 ^ n * tagIdx (Prm.J n) (some t))) := by
      funext j
      have h := convGs_run (awq n p) eIn cf 0 hWd2 (by omega) hcfb
        (Sum.elim (oneHot t) ((NE.addClean WP).E.enc y)) (by rw [hsum]; exact hlt) j
      rw [hsum] at h
      exact h
    have hw := oWord_addr (J := Prm.J n) (N := 2 ^ n) (cR := Prm.cRTop n p) (K := Kq n p)
      (Prm.WTopX n p o) t hN0 (hnum y)
    show oWord (Prm.J n) (2 ^ n) (Prm.cRTop n p) (Kq n p) (Prm.WTopX n p o) _ = _
    rw [hbits, hw, hW]
    rfl
  have hI := ecompile_impl hce hcU (conv := convT (W := WR ⊕ WP) (K := Kq n p) (T := Aq n))
    (fun t => convT_spec t) g (wdT o) hG
  -- the data ports
  set te := Prm.topEquiv n with hte
  set port : Fin (2 ^ n) → R := fun u => idxEq.symm (Sum.inl (te.symm u), rw₀) with hport
  have hportI : Function.Injective port := fun u u' h => by
    have := idxEq.symm.injective h
    simp only [Prod.mk.injEq, Sum.inl.injEq, and_true] at this
    exact te.symm.injective this
  set E' := ((NE.addClean WP).E.clean : Enc R (CW (WR ⊕ WP) (Kq n p) (Aq n))) with hE'
  have hb1 := block_of_impl hI port hportI
  -- the accuracy at the top
  have hUt : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈ unitaryGroup _ ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  have hb2 := hcb _ hUt o hgood
  have hb3 : ‖(Matrix.of fun u' u => c.evalW (wdT o) (port u') (port u)) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ (p + 1) / 8 := by
    have e2 : (Matrix.of fun u' u => c.evalW (wdT o) (port u') (port u)) -
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
        ((Matrix.of fun a a' => c.evalW (wdT o) (idxEq.symm (Sum.inl a, rw₀))
          (idxEq.symm (Sum.inl a', rw₀))) - Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix
            te.symm te.symm := by
      ext u' u
      simp [port, Prm.toTop, hte]
    rw [e2]
    exact (norm_submatrix_le _ te.symm.injective te.symm.injective).trans hb2
  -- the code of a data value
  have hdWa : ∀ j, dW j = Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))) := fun j => rfl
  have hcode : ∀ u, (dataSplit dW).symm (u, 0) = E'.enc (port u) := by
    intro u
    have hu : (u : ℕ) < 2 ^ n := u.2
    have hidx : (idxEq (port u)).1 = Sum.inl (te.symm u) := by
      simp [hport]
    have hval : ((Enum.equiv (idxEq (port u)).1 :
        Fin (Enum.card (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n)) ⊕ Fin (Prm.L n p)))) : ℕ) =
        (u : ℕ) := by
      rw [hidx]
      rfl
    funext x
    rw [dataSplit_symm_zero]
    rcases x with (w | q) | r
    · show _ = NE.E.enc (port u) w
      by_cases hw : ∃ i, ci.ι i = w
      · obtain ⟨i, rfl⟩ := hw
        rw [ci.idx (port u) i, hval]
        by_cases hi : (i : ℕ) < n
        · have hex : ∃ j, dW j = Sum.inl (Sum.inl (ci.ι i)) :=
            ⟨⟨i, hi⟩, by rw [hdWa]; rfl⟩
          rw [dite_eq_left hex]
          have hch : hex.choose = ⟨i, hi⟩ := by
            have h1 := hex.choose_spec
            rw [hdWa] at h1
            have h2 := ci.ι.injective (Sum.inl_injective (Sum.inl_injective h1))
            exact Fin.ext (by simpa using congrArg Fin.val h2)
          rw [hch]
          apply ZMod.val_injective
          rw [natBits_apply, natBits_apply]
          have h2K : 2 ^ n ≤ 2 ^ (ppT n p).K₁ := Nat.pow_le_pow_right (by norm_num) hnK
          rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (lt_of_lt_of_le hu h2K)]
        · have hnex : ¬ ∃ j, dW j = Sum.inl (Sum.inl (ci.ι i)) := by
            rintro ⟨j, hj⟩
            rw [hdWa] at hj
            have h2 := congrArg Fin.val (ci.ι.injective (Sum.inl_injective (Sum.inl_injective hj)))
            simp at h2
            omega
          rw [dite_eq_right hnex]
          apply ZMod.val_injective
          rw [natBits_apply]
          have h2K : 2 ^ n ≤ 2 ^ (ppT n p).K₁ := Nat.pow_le_pow_right (by norm_num) hnK
          have h2i : 2 ^ n ≤ 2 ^ (i : ℕ) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hu h2K), Nat.div_eq_of_lt (lt_of_lt_of_le hu h2i)]
          rfl
      · have hnex : ¬ ∃ j, dW j = Sum.inl (Sum.inl w) := by
          rintro ⟨j, hj⟩
          rw [hdWa] at hj
          exact hw ⟨_, Sum.inl_injective (Sum.inl_injective hj)⟩
        rw [dite_eq_right hnex]
        have hrest := ci.rest (port u) (childPort idxEq rw₀ a₀)
          (by simp [hport, childPort]) w (fun j hj => hw ⟨j, hj⟩)
        rw [hrest, hz]
        rfl
    · have hnex : ¬ ∃ j, dW j = Sum.inl (Sum.inr q) := by
        rintro ⟨j, hj⟩
        rw [hdWa] at hj
        simp at hj
      rw [dite_eq_right hnex]
      rfl
    · have hnex : ¬ ∃ j, dW j = Sum.inr r := by
        rintro ⟨j, hj⟩
        rw [hdWa] at hj
        simp at hj
      rw [dite_eq_right hnex]
      rcases r with (k | a) | v <;> rfl
  -- the clean isometry and its block
  have hMU := EOps.eval_mem_unitaryGroup (qWord (wordFn g)) (ecompile convT e)
  refine ⟨cleanV_isometry dW hMU, ?_⟩
  have hK : (cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWord (wordFn g)) (ecompile convT e)) =
      Matrix.of fun u' u => EOps.eval (qWord (wordFn g)) (ecompile convT e)
        (E'.enc (port u')) (E'.enc (port u)) := by
    rw [cleanJ_mul_cleanV]
    ext u' u
    simp only [Matrix.of_apply]
    rw [hcode, hcode]
  rw [hK]
  calc ‖(Matrix.of fun u' u => EOps.eval (qWord (wordFn g)) (ecompile convT e)
        (E'.enc (port u')) (E'.enc (port u))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖
      ≤ ‖(Matrix.of fun u' u => EOps.eval (qWord (wordFn g)) (ecompile convT e)
          (E'.enc (port u')) (E'.enc (port u))) - Matrix.of fun u' u =>
            c.evalW (wdT o) (port u') (port u)‖ +
        ‖(Matrix.of fun u' u => c.evalW (wdT o) (port u') (port u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ εE n p η + (1 / 2 : ℝ) ^ (p + 1) / 8 := add_le_add hb1 hb3
    _ = (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := add_comm _ _

/--
 **Equal-register synthesis in elementary gates with the compiled Boolean oracle.** For every `n`, `p` and
rotation words `wd` within `η` (of length at most `Lw`) there are: one elementary circuit `ops`
(gates `H`, `T`, `T†`, `CNOT` and `26 J + 106 ≤ 4680 n + 106` Boolean queries) on at most
`widthE n p` wires with at most `gatesE n p Lw` elementary gates; `n` data wires `dW` (the data
register is the binary number on them, every other wire is workspace, starting at `0`); and an
address adapter `adC`, a well-formed Boolean circuit (`WF (nIn * Wd) adC`, `Wd = awq n p + 1`) on
`nIn * Wd` Boolean input wires encoding the `nIn ≤ widthE n p` logical tag and register sources,
with at most `convG nIn (awq n p + 1)` gates; such that for every unitary `U` on `n` qubits and every
dyadic input matrix `U_in: Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p U_in) - U‖ ≤ Prm.tolW n p`, with every query answered
by the adapter followed by the compiled circuit `Prm.bitCirc U_in` (well formed, at most
`2^{35} N⁴ T^{13}` gates, computing `Prm.oracleBitX U_in` on every address), the channel that
discards the workspace is within diamond norm `4 (2^{-(p+1)}/8 + εE n p η)` of `ρ ↦ U ρ U†`
(from the clean block of `thm11_elementary_bit_block`, `channel_error_le_four_mul`).
-/
theorem thm11_elementary_bit_w {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ widthE n p ∧ EOps.gates ops ≤ gatesE n p Lw ∧
      nIn ≤ widthE n p ∧ Wd = awq n p + 1 ∧ WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops).submatrix
              (dataSplit dW).symm (dataSplit dW).symm * basisEmb fun u : Fin (2 ^ n) =>
                (u, (0 : {x : CW Wr (Kq n p) (Aq n) // ∀ j, dW j ≠ x} → ZMod 2)))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (4 * ((1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η)) := by
  obtain ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8, -, hb⟩ :=
    thm11_elementary_bit_block_w n p hwd hwL
  refine ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8,
    fun U Uin hU => ?_⟩
  obtain ⟨hbit, hV, hB⟩ := hb U Uin hU
  refine ⟨hbit, ?_⟩
  exact channel_error_le_four_mul _ hV 0 U (by rw [workspaceKraus_cleanV]; exact hB)

/--
 **Equal-register synthesis in elementary gates with the compiled Boolean oracle and the rotation
synthesis.** Under `RzSynth` there are `c ≥ 0` and `k` such that for every `n` and `p`, with
rotation words of length at most `⌈c (4n + 5p + 65)^k⌉`: one elementary circuit with at most
`4680 n + 106` Boolean queries, at most `10^6 Z^6` wires and at most
`2·10^{10} Z^6 (⌈c (4n + 5p + 65)^k⌉ + 1)` elementary gates (`Z = 1300 (n + p + 1)`), `n` explicit
data wires and the workspace on all other wires (starting at `0`), and an address adapter with at
most `convG nIn (aw + 1) ≤ 2 + 6 W² (3·10^6 Z^6 + 1)` gates on `nIn ≤ 10^6 Z^6` wires
(`W = 464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)`, `ℓ = 1 + p + ⌈log₂(n + 1)⌉`, the address bound of
`oracle_synthesis_bit`), such that for every unitary `U` and every
promised dyadic input `U_in`, with every query answered by the adapter followed by
`Prm.bitCirc U_in`, the channel that discards the workspace is within diamond norm `2^{-p}` of
`ρ ↦ U ρ U†`.
-/
theorem thm11_elementary_bit_rz_w (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops ≤ 4680 * n + 106 ∧
      Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      nIn ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧ Wd = awq n p + 1 ∧ WF (nIn * Wd) adC ∧
      adC.length ≤ convG nIn Wd ∧
      adC.length ≤ 2 + 6 * (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ^ 2 *
        (3 * (1000000 * (1300 * (n + p + 1)) ^ 6) + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops).submatrix
              (dataSplit dW).symm (dataSplit dW).symm * basisEmb fun u : Fin (2 ^ n) =>
                (u, (0 : {x : CW Wr (Kq n p) (Aq n) // ∀ j, dW j ≠ x} → ZMod 2)))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨c, k, hw⟩ := hRz.words
  refine ⟨max c 0, k, le_max_right _ _, fun n p => ?_⟩
  obtain ⟨wd, hok, hlen⟩ := hw (ηE n p) (ηE_pos n p) (ηE_le_one n p)
  have hlen' : ∀ β, (wd β).length ≤ ⌈max c 0 * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ := by
    intro β
    refine (hlen β).trans (Nat.ceil_mono ?_)
    have h0 := logb_ηE_nonneg n p
    have h1 : Real.logb 2 (1 / ηE n p) + 1 ≤ ((4 * n + 5 * p + 65 : ℕ) : ℝ) := by
      have := logb_ηE_le n p
      push_cast
      linarith
    calc c * (Real.logb 2 (1 / ηE n p) + 1) ^ k
        ≤ max c 0 * (Real.logb 2 (1 / ηE n p) + 1) ^ k :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max c 0 * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k := by
          gcongr
  obtain ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, hlk, hJ, hwi, hg, hnIn, hWd, hwf, hlA,
    hb⟩ := thm11_elementary_bit_w n p hok hlen'
  have hW := (oracle_synthesis_bit n p).choose_spec.choose_spec.choose_spec.2.2.1
  have hWd' : Wd ≤ 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) := by
    have : awq n p ≤ Prm.width n p := by
      show awq n p ≤ Prm.K₁ n p + Prm.K₂ n p + awq n p
      omega
    omega
  have hA : adC.length ≤ 2 + 6 * (464500 * ((n + 1) * ellN n p *
      (n + Nat.clog 2 (ellN n p + 1)))) ^ 2 * (3 * (1000000 * (1300 * (n + p + 1)) ^ 6) + 1) := by
    refine hlA.trans ?_
    unfold convG
    have hn := hnIn.trans (widthE_le n p)
    gcongr
  refine ⟨wd, hlen', Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, by omega,
    hwi.trans (widthE_le n p), hg.trans (gatesE_le n p _), hnIn.trans (widthE_le n p), hWd, hwf,
    hlA, hA, fun U Uin hU => ?_⟩
  obtain ⟨h1, h2⟩ := hb U Uin hU
  refine ⟨h1, Channels.DiamondNormLE.mono h2 ?_⟩
  have h3 := εE_ηE n p
  have h4 : (1 / 2 : ℝ) ^ (p + 1) ≤ (1 / 2 : ℝ) ^ p :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ p)
  linarith

end Main

end Elem

end LinearQuerySynthesis
