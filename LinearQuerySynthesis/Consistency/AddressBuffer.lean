import LinearQuerySynthesis.Elem.UnifEG

/-!
# Equal-register elementary circuit: the query reads an address buffer written by elementary gates

* `Elem.thm11_elementary_addr_block`, `_bit`, `_block_rz`, `_bit_rz`, `_clean1`, `_amp`: the elementary
  endpoints of the equal-register construction (Appendix E.4) for a NEW circuit in which the reversible address
  circuit `Elem.convRC` writes the `awq`-bit address on clean wires before each query and erases it
  afterwards, and every query reads only the `Kq + awq = Prm.widthX` wires of the address buffer
  (`qWordA`, `qWordA_congr`) and is answered by the run of `Prm.bitCirc U_in` on the padded input that `Prm.bitIn` forms from them (`qOracleA`). This is the query
  model of the manuscript; the package endpoints `thm11_elementary_*` query a function of all wires. The circuit is given by an existence proof: the statements fix this query model, not the `convRC` structure of the gate list.
* `Elem.qOracleA_compileC`: the queried function `qOracleA n p U_in` is computed by the circuit that
  the counted compiler `Gen.compileC n p U_in` returns from `(n, p, U_in)` alone; no adapter
  coefficients are supplied.
* Limits: the package endpoints are not corollaries of these; the wire bound `30 B² · 10⁶ Z⁶` is above
  the manuscript's qubit count; the composition with `Prm.bitCircA_spec` is not stated.
* `Elem.gates_arith` is private here (`Consistency/ElementaryGateBound.lean` has a public lemma of that name).
-/

/-!
In `Elem/MainEG.lean` a query of the elementary circuit is a Boolean function of every wire but the
response (`qWord`, `qOracle`): the address arithmetic sits inside the queried function. Here the
address is computed **by elementary gates**: before each query the reversible address circuit
`convRC` of `Elem/Addr.lean` (Bennett's construction of the linear form `C_t + ∑_w c_w x_w`) writes
the `awq`-bit binary address on clean address wires and it is erased after the query. The query
reads **only** the `Kq + awq = Prm.widthX` wires of the address buffer (`addrBuf`: the `Kq` mask
wires and the `awq` address wires) and is answered by the run of `Prm.bitCirc U_in` on the padded input
that `Prm.bitIn` forms from them (`qOracleA`).

* `addrBuf`, `qWordA`, `qWordA_congr`: the word of a query that reads only the address buffer.
* `qOracleA`: the run of `Prm.bitCirc U_in` on the buffer bits.
* **`thm11_elementary_addr_block`**, `thm11_elementary_addr_bit`, `thm11_elementary_addr_block_rz`,
  `thm11_elementary_addr_bit_rz`, `thm11_elementary_addr_clean1`, `thm11_elementary_addr_amp`: the
  endpoints `thm11_elementary_bit_block`, `_bit`, `_bit_rz`, `_clean1`, `_amp` for this circuit.
* **`qOracleA_compileC`**: the queried function is computed by the circuit that
  the counted compiler `Gen.compileC n p U_in` returns from `(n, p, U_in)` alone; no adapter
  coefficients are supplied.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### A query that reads only the address buffer -/

section AddrBuf

variable {W : Type*} [DecidableEq W] [Fintype W] {K nW Wd G aw : ℕ}

/-- **The address buffer** of a basis state: the `K` mask wires, then the `aw` address wires. -/
def addrBuf (x : St (CW W K (AW nW Wd G aw))) : Fin (K + aw) → ZMod 2 :=
  Fin.append (fun k => x (bufW K _ k)) (fun j => x (auxW K (Sum.inr (Sum.inr j))))

/-- **The word of a query on the address buffer**: the bit `f` of the `K + aw` buffer wires. -/
def qWordA (f : (Fin (K + aw) → ZMod 2) → ZMod 2) :
    Unit → St (CW W K (AW nW Wd G aw)) → Fin 1 → ZMod 2 := fun _ x _ => f (addrBuf x)

omit [DecidableEq W] [Fintype W] in
/-- **The query reads only the address buffer**: its word is the same on two basis states that
agree on the `K` mask wires and the `aw` address wires. -/
theorem qWordA_congr (f : (Fin (K + aw) → ZMod 2) → ZMod 2) (x x' : St (CW W K (AW nW Wd G aw)))
    (hb : ∀ k : Fin K, x (bufW K _ k) = x' (bufW K _ k))
    (ha : ∀ j : Fin aw, x (auxW K (Sum.inr (Sum.inr j))) = x' (auxW K (Sum.inr (Sum.inr j)))) :
    qWordA f () x = qWordA f () x' := by
  unfold qWordA addrBuf
  rw [funext hb, funext ha]

omit [DecidableEq W] [Fintype W] in
theorem qWordA_eq_qWord (f : (Fin (K + aw) → ZMod 2) → ZMod 2) :
    (qWordA f : Unit → St (CW W K (AW nW Wd G aw)) → Fin 1 → ZMod 2) =
      qWord fun q => f (Fin.append q.1 fun j => q.2.1 (Sum.inr (Sum.inr j))) := rfl

theorem card_AW (nW Wd G aw : ℕ) : Fintype.card (AW nW Wd G aw) = nW * (Wd - 1) + (G + aw) := by
  show Fintype.card ((Fin nW × Fin (Wd - 1)) ⊕ (Fin G ⊕ Fin aw)) = _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem card_CW_AW (W : Type*) [Fintype W] (K nW Wd G aw : ℕ) :
    Fintype.card (CW W K (AW nW Wd G aw)) =
      Fintype.card W + ((K + (nW * (Wd - 1) + (G + aw))) + 1) := by
  show Fintype.card (W ⊕ ((Fin K ⊕ AW nW Wd G aw) ⊕ Unit)) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, card_AW, Fintype.card_fin,
    Fintype.card_unit]

private theorem gates_arith {a K c c' : ℕ} (h : c ≤ c') :
    a * (2 * (19 * (3 * K + c) + 7 + K)) ≤
      a * (2 * (19 * (3 * K + 1) + 7 + K)) + a * (38 * c') := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem convG_mono {m m' Wd Wd' : ℕ} (hm : m ≤ m') (hW : Wd ≤ Wd') : convG m Wd ≤ convG m' Wd' := by
  unfold convG
  gcongr

theorem length_convRC_le {Wd : ℕ} (eW : Fin nW ≃ W) (c : W → ℕ) (C : ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ w, (c w : ℤ) < 2 ^ (Wd - 1)) (hC : (C : ℤ) < 2 ^ (Wd - 1)) :
    (convRC K Wd aw eW c C).length ≤ 4 * convG nW Wd + aw := by
  obtain ⟨-, hl, -, -⟩ := convGs_facts eW c C hWd hcf hC
  have h := length_bennett_le (convPos K Wd aw eW) (nW * Wd) (convGs Wd eW c C)
    (convList K Wd aw eW c C)
  have hl2 : (convList K Wd aw eW c C).length = aw := by simp [convList]
  rw [hl2] at h
  show (bennett _ _ _ _).length ≤ _
  omega

end AddrBuf

/-! ### Counts -/

theorem widthA_arith {m k a M B : ℕ} (hmk : m + k + 1 ≤ M) (ha : a + 1 ≤ B) :
    m + k + m * a + convG m (a + 1) + a + 1 ≤ 30 * (B ^ 2 * M) := by
  have hBB : B ≤ B ^ 2 := by nlinarith
  have h0 : m * a ≤ M * B := Nat.mul_le_mul (by omega) (by omega)
  have hc : convG m (a + 1) ≤ 2 + 6 * B ^ 2 * (3 * M + 1) := by
    unfold convG
    gcongr
    omega
  have h1 : M ≤ B ^ 2 * M := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : M * B ≤ B ^ 2 * M := by rw [mul_comm M B]; exact Nat.mul_le_mul_right _ hBB
  have h3 : B ^ 2 ≤ B ^ 2 * M := Nat.le_mul_of_pos_right _ (by omega)
  have e : 6 * B ^ 2 * (3 * M + 1) = 18 * (B ^ 2 * M) + 6 * B ^ 2 := by ring
  rw [e] at hc
  omega

theorem gatesA_arith {q m a Z M B : ℕ} (hq : q ≤ 132 * Z) (hm : m + 1 ≤ M) (ha : a + 1 ≤ B) :
    q * (38 * (4 * convG m (a + 1) + a)) ≤ 530000 * Z * (B ^ 2 * M) := by
  have hBB : B ≤ B ^ 2 := by nlinarith
  have hc : convG m (a + 1) ≤ 2 + 6 * B ^ 2 * (3 * M + 1) := by
    unfold convG
    gcongr
    omega
  have h1 : M ≤ B ^ 2 * M := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : B ^ 2 ≤ B ^ 2 * M := Nat.le_mul_of_pos_right _ (by omega)
  have e : 6 * B ^ 2 * (3 * M + 1) = 18 * (B ^ 2 * M) + 6 * B ^ 2 := by ring
  rw [e] at hc
  have h4 : 38 * (4 * convG m (a + 1) + a) ≤ 3990 * (B ^ 2 * M) := by omega
  calc q * (38 * (4 * convG m (a + 1) + a)) ≤ 132 * Z * (3990 * (B ^ 2 * M)) := Nat.mul_le_mul hq h4
    _ = 526680 * (Z * (B ^ 2 * M)) := by ring
    _ ≤ 530000 * (Z * (B ^ 2 * M)) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 530000 * Z * (B ^ 2 * M) := by ring

section Main

variable (n p : ℕ)

/-- The wires of the elementary circuit with an address buffer: the register wires `Wr` (`nW` of
them), the `Kq` mask wires, the address wires `AW` (padding and Bennett work wires of the address
arithmetic, and the `awq` address bits) and the response. -/
abbrev XA (Wr : Type) (nW : ℕ) : Type :=
  CW Wr (Kq n p) (AW nW (awq n p + 1) (convG nW (awq n p + 1)) (awq n p))

/-- **The queried Boolean function on the address buffer**: the run of the compiled circuit
`Prm.bitCirc U_in` on the `Kq + awq = Prm.widthX` buffer bits. -/
def qOracleA (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (Kq n p + awq n p) → ZMod 2) : ZMod 2 :=
  run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)

/-- The register and pool wires of the equal-register construction. -/
noncomputable abbrev mE : ℕ := nRE n p + nPE n p

/-- **The wires with the address buffer**: register, mask, address arithmetic, address, response. -/
noncomputable abbrev widthA : ℕ :=
  mE n p + Kq n p + mE n p * awq n p + convG (mE n p) (awq n p + 1) + awq n p + 1

/-- **The elementary gates with the address buffer**: those of `gatesE` and, per query, the
address arithmetic and its inverse. -/
noncomputable abbrev gatesA (Lw : ℕ) : ℕ :=
  gatesE n p Lw + (26 * Prm.J n + 106) * (38 * (4 * convG (mE n p) (awq n p + 1) + awq n p))

/-- **Equal-register synthesis in elementary gates with the query on an address buffer: the clean block.** For
every `n`, `p` and rotation words `wd` within `η` (of length at most `Lw`): one elementary circuit
`ops` (gates `H`, `T`, `T†`, `CNOT` and `26 J + 106` Boolean queries) on at most `widthA n p` wires
with at most `gatesA n p Lw` elementary gates, and `n` data wires `dW`, such that for every unitary
`U` and every promised dyadic input `U_in`, with **every query reading only the `Kq + awq` wires of
the address buffer** (`qWordA`, `qWordA_congr`) and answered by the run of `Prm.bitCirc U_in` on
them (`qOracleA`), the isometry `V = cleanV dW M` of the circuit on the clean data has the clean
block `J† V` within `2^{-(p+1)}/8 + εE n p η` of `U` in operator norm. The address is written on
the clean address wires and erased by elementary gates counted in `gatesA`. -/
theorem thm11_elementary_addr_block {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ widthA n p ∧ EOps.gates ops ≤ gatesA n p Lw ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))ᴴ *
            cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) = 1 ∧
        ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) -
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  obtain ⟨R, RW, WR, WP, iR, jR, nR, iRW, jRW, iWR, jWR, iWP, jWP, idxEq, rw₀, a₀, c, wdT, NE,
    ci, cX, e, hcU, -, hcq, hnum, hW, hcb, -, hz, hce, hnR, hnP, hg⟩ := levelSpecEG_top n p hwd hwL
  have hok := Prm.ok n p
  have hN0 : 0 < 2 ^ n := Nat.two_pow_pos n
  have hcR0 : 0 < Prm.cRTop n p := lt_of_le_of_lt (Nat.zero_le _) (hnum (Classical.arbitrary R))
  have hpow : ((Prm.J n + 1) * 8 + 1) * (2 ^ n * Prm.cRTop n p) ≤ 2 ^ awq n p :=
    Nat.le_pow_clog (by norm_num) _
  have hcRaw : Prm.cRTop n p ≤ 2 ^ awq n p :=
    le_trans (Nat.le_mul_of_pos_left _ hN0) (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hpow)
  -- the data wires
  have hnK : n ≤ (ppT n p).K₁ := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) hok.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  set nW : ℕ := Fintype.card (WR ⊕ WP) with hnW
  set dW : Fin n ↪ XA n p (WR ⊕ WP) nW :=
    ⟨fun j => Sum.inl (Sum.inl (ci.ι (Fin.castLE hnK j))), fun j j' h => by
      have h1 : ci.ι (Fin.castLE hnK j) = ci.ι (Fin.castLE hnK j') := by simpa using h
      exact Fin.castLE_injective hnK (ci.ι.injective h1)⟩ with hdW
  -- the address computation
  set cT : Aq n → ℕ := fun t => Prm.cRTop n p * (0 + 2 ^ n * tagIdx (Prm.J n) (some t)) with hcT
  set cX' : WR → ℕ := fun w => if cX w < 2 ^ awq n p then cX w else 0 with hcX'
  set cf : WR ⊕ WP → ℕ := Sum.elim cX' 0 with hcf
  set eW : Fin nW ≃ WR ⊕ WP := (Fintype.equivFin _).symm with heW
  have hWd2 : 2 ≤ awq n p + 1 := by
    rcases Nat.eq_zero_or_pos (awq n p) with h0 | h0
    · exfalso
      rw [h0, pow_zero] at hpow
      have h1 : 1 ≤ 2 ^ n * Prm.cRTop n p := Nat.mul_pos hN0 hcR0
      have h2 : 9 * 1 ≤ ((Prm.J n + 1) * 8 + 1) * (2 ^ n * Prm.cRTop n p) :=
        Nat.mul_le_mul (by omega) h1
      omega
    · omega
  have hcT_lt : ∀ t, cT t < 2 ^ awq n p := fun t => by
    have h := addrCode_lt_pow (J := Prm.J n) (K := 0) (N := 2 ^ n) (Equiv.refl (Fin (Prm.cRTop n p)))
      ((0 : Fin 0 → ZMod 2), (some t, ((⟨0, hN0⟩ : Fin (2 ^ n)), (⟨0, hcR0⟩ : Fin (Prm.cRTop n p)))))
    have e1 : addrCode (Equiv.refl (Fin (Prm.cRTop n p)))
        ((0 : Fin 0 → ZMod 2), (some t, ((⟨0, hN0⟩ : Fin (2 ^ n)), (⟨0, hcR0⟩ : Fin (Prm.cRTop n p))))) = cT t := by
      show 0 + Prm.cRTop n p * (0 + 2 ^ n * tagIdx (Prm.J n) (some t)) = _
      rw [zero_add]
    rw [e1] at h
    exact h
  have hCb : ∀ t, (cT t : ℤ) < 2 ^ (awq n p + 1 - 1) := fun t => by
    rw [Nat.add_sub_cancel]
    exact_mod_cast hcT_lt t
  have hcfb : ∀ v, (cf v : ℤ) < 2 ^ (awq n p + 1 - 1) := by
    intro v
    rw [Nat.add_sub_cancel]
    rcases v with w | q
    · show ((if cX w < 2 ^ awq n p then cX w else 0 : ℕ) : ℤ) < 2 ^ awq n p
      split_ifs with h
      · exact_mod_cast h
      · exact_mod_cast Nat.two_pow_pos (awq n p)
    · show ((0 : ℕ) : ℤ) < 2 ^ awq n p
      exact_mod_cast Nat.two_pow_pos (awq n p)
  set conv : Aq n → RCirc (XA n p (WR ⊕ WP) nW) := fun t =>
    convRC (Kq n p) (awq n p + 1) (awq n p) eW cf (cT t) with hconvdef
  have hconv : ∀ t, ConvSpec (conv t) (convA (Kq n p) (awq n p + 1) (awq n p) eW cf (cT t)) :=
    fun t => convRC_spec (Kq n p) (awq n p) eW cf (cT t) hWd2 (by omega) hcfb (hCb t)
  have hclen : ∀ t, (conv t).length ≤ 4 * convG nW (awq n p + 1) + awq n p := fun t =>
    length_convRC_le eW cf (cT t) hWd2 hcfb (hCb t)
  have hnWm : nW ≤ mE n p := by
    rw [hnW, Fintype.card_sum]
    exact Nat.add_le_add hnR hnP
  have hGm : convG nW (awq n p + 1) ≤ convG (mE n p) (awq n p + 1) := convG_mono hnWm le_rfl
  refine ⟨WR ⊕ WP, inferInstance, inferInstance, nW, ecompile conv e, dW, ?_, hok.hJ, rfl, ?_, ?_,
    fun U Uin hU => ?_⟩
  · rw [looks_ecompile, hce.looks_eq, hcq]
  · have h1 : nW * awq n p ≤ mE n p * awq n p := Nat.mul_le_mul_right _ hnWm
    rw [card_CW_AW, Nat.add_sub_cancel, ← hnW]
    show _ ≤ mE n p + Kq n p + mE n p * awq n p + convG (mE n p) (awq n p + 1) + awq n p + 1
    omega
  · have h := gates_ecompile_le (conv := conv) hclen e
    rw [hce.looks_eq, hcq] at h
    have hc' : 4 * convG nW (awq n p + 1) + awq n p ≤
        4 * convG (mE n p) (awq n p + 1) + awq n p := by omega
    exact (h.trans (Nat.add_le_add hg (gates_arith hc'))).trans (Nat.add_assoc _ _ _).symm.le
  -- the oracle
  obtain ⟨hb1, hb2, -, hb4⟩ := Prm.bitCirc_spec n p Uin U hU
  refine ⟨⟨hb1, hb2, hb4⟩, ?_⟩
  have hgood := qEval_goodTop n p U (Prm.inQC n p Uin) hU
  set o := Prm.qEval n p (Prm.inQC n p Uin) with ho
  set g : St (AW nW (awq n p + 1) (convG nW (awq n p + 1)) (awq n p)) × St (WR ⊕ WP) →
      Fin (Kq n p) → ZMod 2 := fun ax =>
    oWord (Prm.J n) (2 ^ n) (Prm.cRTop n p) (Kq n p) (Prm.WTopX n p o) fun j =>
      ax.1 (Sum.inr (Sum.inr j)) with hgdef
  have hF : (fun q : (Fin (Kq n p) → ZMod 2) ×
      (St (AW nW (awq n p + 1) (convG nW (awq n p + 1)) (awq n p)) × St (WR ⊕ WP)) =>
      qOracleA n p Uin (Fin.append q.1 fun j => q.2.1 (Sum.inr (Sum.inr j)))) = wordFn g := by
    funext q
    exact (hb4 _).trans (oracleN_append (Prm.WTopX n p o) q.1 _)
  rw [qWordA_eq_qWord, hF]
  -- the oracle on the codes
  have hsum : ∀ (t : Aq n) (y : R), cT t + ∑ i : Fin nW, cf (eW i) *
      (((NE.addClean WP).E.enc y) (eW i)).val =
      wNum cX (NE.E.enc y) + Prm.cRTop n p * (0 + 2 ^ n * tagIdx (Prm.J n) (some t)) := by
    intro t y
    rw [Equiv.sum_comp eW (fun v => cf v * (((NE.addClean WP).E.enc y) v).val),
      Fintype.sum_sum_type]
    simp only [hcf, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, NumEnc.addClean_enc]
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
    rw [h2]
    exact add_comm _ _
  have hG : ∀ (t : Aq n) (y : R), g (convA (Kq n p) (awq n p + 1) (awq n p) eW cf (cT t)
      ((NE.addClean WP).E.enc y), (NE.addClean WP).E.enc y) = wdT o t y := by
    intro t y
    have hlt : wNum cX (NE.E.enc y) + Prm.cRTop n p * (0 + 2 ^ n * tagIdx (Prm.J n) (some t)) <
        2 ^ awq n p :=
      addrCode_lt_pow (J := Prm.J n) (K := 0) (N := 2 ^ n) (Equiv.refl (Fin (Prm.cRTop n p)))
        ((0 : Fin 0 → ZMod 2), (some t, ((⟨0, hN0⟩ : Fin (2 ^ n)), (⟨_, hnum y⟩ : Fin _))))
    have hbits : (fun j : Fin (awq n p) => convA (Kq n p) (awq n p + 1) (awq n p) eW cf (cT t)
        ((NE.addClean WP).E.enc y) (Sum.inr (Sum.inr j))) = natBits (awq n p) (wNum cX (NE.E.enc y) +
          Prm.cRTop n p * (0 + 2 ^ n * tagIdx (Prm.J n) (some t))) := by
      funext j
      have h := convA_addr (Kq n p) (awq n p) eW cf (cT t) hWd2 (by omega) hcfb
        ((NE.addClean WP).E.enc y) (by rw [hsum]; exact hlt) j
      rw [hsum] at h
      exact h
    have hw := oWord_addr (J := Prm.J n) (N := 2 ^ n) (cR := Prm.cRTop n p) (K := Kq n p)
      (Prm.WTopX n p o) t hN0 (hnum y)
    show oWord (Prm.J n) (2 ^ n) (Prm.cRTop n p) (Kq n p) (Prm.WTopX n p o) _ = _
    rw [hbits, hw, hW]
    rfl
  have hI := ecompile_impl hce hcU (conv := conv) hconv g (wdT o) hG
  -- the data ports
  set te := Prm.topEquiv n with hte
  set port : Fin (2 ^ n) → R := fun u => idxEq.symm (Sum.inl (te.symm u), rw₀) with hport
  have hportI : Function.Injective port := fun u u' h => by
    have := idxEq.symm.injective h
    simp only [Prod.mk.injEq, Sum.inl.injEq, and_true] at this
    exact te.symm.injective this
  set E' := ((NE.addClean WP).E.clean : Enc R (XA n p (WR ⊕ WP) nW)) with hE'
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
  have hMU := EOps.eval_mem_unitaryGroup (qWord (wordFn g)) (ecompile conv e)
  refine ⟨cleanV_isometry dW hMU, ?_⟩
  have hK : (cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWord (wordFn g)) (ecompile conv e)) =
      Matrix.of fun u' u => EOps.eval (qWord (wordFn g)) (ecompile conv e)
        (E'.enc (port u')) (E'.enc (port u)) := by
    rw [cleanJ_mul_cleanV]
    ext u' u
    simp only [Matrix.of_apply]
    rw [hcode, hcode]
  rw [hK]
  calc ‖(Matrix.of fun u' u => EOps.eval (qWord (wordFn g)) (ecompile conv e)
        (E'.enc (port u')) (E'.enc (port u))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖
      ≤ ‖(Matrix.of fun u' u => EOps.eval (qWord (wordFn g)) (ecompile conv e)
          (E'.enc (port u')) (E'.enc (port u))) - Matrix.of fun u' u =>
            c.evalW (wdT o) (port u') (port u)‖ +
        ‖(Matrix.of fun u' u => c.evalW (wdT o) (port u') (port u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ εE n p η + (1 / 2 : ℝ) ^ (p + 1) / 8 := add_le_add hb1 hb3
    _ = (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := add_comm _ _

end Main

/-! ### From the clean block to the clean isometry and the joint channel -/

section Clean

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (dW : Fin n ↪ X)
  {V : Matrix (Fin (2 ^ n) × ({x : X // ∀ j, dW j ≠ x} → ZMod 2)) (Fin (2 ^ n)) ℂ}

/-- A clean block within `2^{-2q}/8` of `U` gives a clean isometry within `2^{-q}/2` of `J U`. -/
theorem cleanV_of_block (hV : Vᴴ * V = 1) (U : unitaryGroup (Fin (2 ^ n)) ℂ) {q : ℕ}
    (hB : ‖(cleanJ dW)ᴴ * V - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      (1 / 2 : ℝ) ^ (2 * q) / 8) :
    ‖V - cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ q / 2 := by
  have hsq := norm_iso_sub_sq_le hV (cleanJ_isometry dW) U.2
  have e2 : ((1 / 2 : ℝ) ^ q / 2) ^ 2 = 2 * ((1 / 2 : ℝ) ^ (2 * q) / 8) := by
    rw [div_pow, ← pow_mul, mul_comm q 2]; ring
  have h4 : ‖V - cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ^ 2 ≤
      ((1 / 2 : ℝ) ^ q / 2) ^ 2 := by rw [e2]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h4

/-- A clean isometry within `α` of `J U` gives a joint channel within diamond norm `2α`. -/
theorem cleanV_joint (hV : Vᴴ * V = 1) (U : unitaryGroup (Fin (2 ^ n)) ℂ) {α : ℝ}
    (hcl : ‖V - cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ α) :
    Channels.DiamondNormLE (Channels.conjMap V -
      Channels.conjMap (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))) (2 * α) := by
  have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using U.2.1
  have hJU : (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
      (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ dW)ᴴ,
      cleanJ_isometry dW, Matrix.one_mul, hUU]
  exact isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl

/-- **Three calls**: a clean block of `ops` within `2^{-p}/8` of `U` gives the three-call circuit
a clean isometry within `2^{-p}/2` of `J U` and a joint channel within diamond norm `2^{-p}`. -/
theorem amp3_clean_joint {T : Type*} {K : ℕ} (G : T → St X → Fin K → ZMod 2)
    (ops : List (EOp T K X)) (U : unitaryGroup (Fin (2 ^ n)) ℂ) {p : ℕ}
    (hB : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G ops) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8) :
    ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW ops)) -
        cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
      Channels.DiamondNormLE
        (Channels.conjMap (cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl))
            (amp3Ops dW ops))) -
          Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
        ((1 / 2 : ℝ) ^ p) := by
  have hcl0 := amp3_clean dW G ops U.2 hB
  have hs2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  have hcl : ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW ops)) -
      cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl0.trans ?_
    have := mul_le_mul_of_nonneg_right hs2 hp0
    linarith
  have h := cleanV_joint (dWA dW) (cleanV_isometry (dWA dW) (EOps.eval_mem_unitaryGroup
    (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW ops))) U hcl
  rw [show 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p by ring] at h
  exact ⟨hcl, h⟩

end Clean

/-! ### The endpoints -/

section Endpoints

variable (n p : ℕ)

/-- **The input promise**: dyadic entries within `2^{-800(n+p+1)}` of those of `U`. -/
abbrev InOK (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : Prop :=
  ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
    (1 / 2 : ℝ) ^ (800 * (n + p + 1))

/-- **The compiled circuit** `Prm.bitCirc U_in`: well formed, at most `2^{35} N⁴ T^{13}` gates,
computing `Prm.oracleBitX U_in` on every address. -/
abbrev BitOK (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : Prop :=
  WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
    (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
    ∀ a : Fin (Prm.widthX n p) → ZMod 2,
      run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
        (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a

/-- The address bound of `oracle_synthesis_bit`. -/
abbrev BA : ℕ := 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))

/-- The polynomial of the counts: `B² · 10⁶ Z⁶`, `B = BA n p`, `Z = 1300 (n + p + 1)`. -/
abbrev PA : ℕ := BA n p ^ 2 * (1000000 * ZE n p ^ 6)

/-- **The queried function is generated by the counted compiler.** From `(n, p, U_in)`
alone (no adapter coefficients), `Gen.compileC n p U_in` returns, at a cost of at most
`2^101 N⁴ T²³` bit operations, a well-formed Boolean circuit with at most `2^35 N⁴ T^13` gates and
a wire which compute the function `qOracleA n p U_in` queried by the elementary circuits below on
every state of the address buffer. -/
theorem qOracleA_compileC (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ) (hU : InOK n p U Uin) :
    (Gen.compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) ∧
      WF (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1 ∧
      (Gen.compileC n p Uin).val.1.length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
      ∀ a : Fin (Kq n p + awq n p) → ZMod 2,
        run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1
          (Gen.compileC n p Uin).val.2 = qOracleA n p Uin a := by
  obtain ⟨h1, h2, h3, h4⟩ := Gen.compileC_spec n p Uin U hU
  obtain ⟨-, -, -, hb4⟩ := Prm.bitCirc_spec n p Uin U hU
  exact ⟨h1, h2, h3, fun a => (h4 a).trans (hb4 a).symm⟩

/-- **Equal-register synthesis in elementary gates with the query on an address buffer**: the circuit of
`thm11_elementary_addr_block`; the channel that discards the workspace is within diamond norm
`4 (2^{-(p+1)}/8 + εE n p η)` of `ρ ↦ U ρ U†`. -/
theorem thm11_elementary_addr_bit {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ widthA n p ∧ EOps.gates ops ≤ gatesA n p Lw ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOK n p Uin ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (4 * ((1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η)) := by
  obtain ⟨Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, h5, hb⟩ :=
    thm11_elementary_addr_block n p hwd hwL
  refine ⟨Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, h5, fun U Uin hU => ?_⟩
  obtain ⟨hbit, hV, hB⟩ := hb U Uin hU
  exact ⟨hbit, channel_error_le_four_mul _ hV 0 U (by rw [workspaceKraus_cleanV]; exact hB)⟩

end Endpoints

/-- **The clean block with the rotation synthesis and polynomial counts.** Under `RzSynth` there
are `c ≥ 0` and `k` such that for every `n` and `p`, with rotation words of length at most
`ℓ = ⌈c (4n + 5p + 65)^k⌉`: the circuit of `thm11_elementary_addr_block` at the rotation precision
`ηE n p`, with at most `4680 n + 106` queries, `30 B² · 10⁶ Z⁶` wires and
`2·10^{10} Z⁶ (ℓ + 1) + 530000 Z B² · 10⁶ Z⁶` elementary gates (`Z = 1300 (n + p + 1)`,
`B = BA n p`), whose clean block is within `2^{-p}/8` of `U`. -/
theorem thm11_elementary_addr_block_rz (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ 30 * PA n p ∧
      EOps.gates ops ≤ 20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOK n p Uin ∧
        (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))ᴴ *
            cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) = 1 ∧
        ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) -
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
  obtain ⟨c, k, hc0, hw⟩ := rz_words hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hok, hlen⟩ := hw n p
  obtain ⟨Wr, i1, i2, nW, ops, dW, hlk, hJ, hnW, hwi, hg, hb⟩ :=
    thm11_elementary_addr_block n p hok hlen
  have hW := (oracle_synthesis_bit n p).choose_spec.choose_spec.choose_spec.2.2.1
  have hB : awq n p + 1 ≤ BA n p := by
    have : awq n p ≤ Prm.width n p := by
      show awq n p ≤ Prm.K₁ n p + Prm.K₂ n p + awq n p
      omega
    show awq n p + 1 ≤ 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))
    omega
  have hME : mE n p + Kq n p + 1 ≤ 1000000 * ZE n p ^ 6 := by
    have h := widthE_le n p
    unfold widthE at h
    show nRE n p + nPE n p + ((ppT n p).K₁ + (ppT n p).KW) + 1 ≤ _
    omega
  have hq : 26 * Prm.J n + 106 ≤ 132 * ZE n p := by
    have h1 := J_le_ZE n p
    have h2 := one_le_ZE n p
    omega
  refine ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, by omega, hnW, hwi.trans (widthA_arith hME hB),
    hg.trans (Nat.add_le_add (gatesE_le n p _) (gatesA_arith hq (by omega) hB)),
    fun U Uin hU => ?_⟩
  obtain ⟨hbit, hV, hB'⟩ := hb U Uin hU
  refine ⟨hbit, hV, hB'.trans ?_⟩
  have h3 := εE_ηE n p
  have e1 : (1 / 2 : ℝ) ^ (p + 1) = (1 / 2 : ℝ) ^ p / 2 := by rw [pow_succ]; ring
  rw [e1] at h3 ⊢
  linarith

/-- **Equal-register synthesis in elementary gates with the query on an address buffer and the rotation
synthesis.** The circuit and counts of `thm11_elementary_addr_block_rz`; the channel that discards
the workspace is within diamond norm `2^{-p}` of `ρ ↦ U ρ U†`. -/
theorem thm11_elementary_addr_bit_rz (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ 30 * PA n p ∧
      EOps.gates ops ≤ 20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOK n p Uin ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨c, k, hc0, hw⟩ := thm11_elementary_addr_block_rz hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, hb⟩ := hw n p
  refine ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, fun U Uin hU => ?_⟩
  obtain ⟨hbit, hV, hB⟩ := hb U Uin hU
  have h := channel_error_le_four_mul _ hV 0 U (α := (1 / 2 : ℝ) ^ p / 8)
    (by rw [workspaceKraus_cleanV]; exact hB)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  exact ⟨hbit, Channels.DiamondNormLE.mono h (by linarith)⟩

/-- **Clean isometry and joint channel, one traversal, compiled at precision `2p`.** The circuit
and counts of `thm11_elementary_addr_block_rz` at the parameters `(n, 2p)`: the isometry `V` of
the circuit on the clean data satisfies `‖V - J U‖ ≤ 2^{-p}/2`, and the joint channel
`ρ ↦ V ρ V†` on data and workspace is within diamond norm `2^{-p}` of `ρ ↦ (J U) ρ (J U)†`. -/
theorem thm11_elementary_addr_clean1 (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * (2 * p) + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n (2 * p) Wr nW))) (dW : Fin n ↪ XA n (2 * p) Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n (2 * p) Wr nW) ≤ 30 * PA n (2 * p) ∧
      EOps.gates ops ≤ 20000000000 * ZE n (2 * p) ^ 6 *
        (⌈c * ((4 * n + 5 * (2 * p) + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) +
          530000 * ZE n (2 * p) * PA n (2 * p) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n (2 * p) U Uin → BitOK n (2 * p) Uin ∧
        ‖cleanV dW (EOps.eval (qWordA (qOracleA n (2 * p) Uin)) ops) -
            cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV dW (EOps.eval (qWordA (qOracleA n (2 * p) Uin)) ops)) -
            Channels.conjMap (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨c, k, hc0, hw⟩ := thm11_elementary_addr_block_rz hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, hb⟩ := hw n (2 * p)
  refine ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, fun U Uin hU => ?_⟩
  obtain ⟨hbit, hV, hB⟩ := hb U Uin hU
  have hcl := cleanV_of_block dW hV U hB
  have h := cleanV_joint dW hV U hcl
  rw [show 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p by ring] at h
  exact ⟨hbit, hcl, h⟩

/-- Auxiliary specification `thm11_elementary_addr_amp`. -/
theorem thm11_elementary_addr_amp (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      EOps.looks (amp3Ops dW ops) = 3 * EOps.looks ops ∧
      (∀ o ∈ amp3Ops dW ops, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      Fintype.card (XA n p Wr nW ⊕ Sc dW) ≤ 90 * PA n p + 9 ∧
      EOps.gates (amp3Ops dW ops) ≤ 3 * (20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p) +
          18240 * PA n p + 1762 ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOK n p Uin ∧
        ((Gen.compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) ∧
          ∀ a : Fin (Kq n p + awq n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1
              (Gen.compileC n p Uin).val.2 = qOracleA n p Uin a) ∧
        ‖cleanV (dWA dW) (EOps.eval (fun t y => qWordA (qOracleA n p Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWordA (qOracleA n p Uin) t (y ∘ Sum.inl)) (amp3Ops dW ops))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨c, k, hc0, hw⟩ := thm11_elementary_addr_block_rz hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, h3, h4, hb⟩ := hw n p
  have hc := (card_ampW dW).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h3) 9)
  have hga := (gates_amp3Ops dW ops).trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left 3 h4) (Nat.mul_le_mul_left 608 h3)) 1762)
  refine ⟨wd, hlen, Wr, i1, i2, nW, ops, dW, h1, h2, looks_amp3Ops dW ops, mem_amp3Ops dW ops,
    hc.trans (by omega), hga.trans (by omega), fun U Uin hU => ?_⟩
  obtain ⟨hbit, -, hB⟩ := hb U Uin hU
  obtain ⟨g1, -, -, g4⟩ := qOracleA_compileC n p Uin U hU
  obtain ⟨hcl, h⟩ := amp3_clean_joint dW (qWordA (qOracleA n p Uin)) ops U hB
  exact ⟨hbit, ⟨g1, g4⟩, hcl, h⟩

end Elem

end LinearQuerySynthesis
