import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.AddressWires
import LinearQuerySynthesis.Consistency.PromiseA2ChanW
import LinearQuerySynthesis.Consistency.PromiseA2WireFull

/-! # Theorem A.2 under the operator tolerance: the address-wire endpoints re-threaded -/

/-! ## `LinearQuerySynthesis.Consistency.AddressWires` re-threaded at `tolW` -/
/-
* `∀ x u, sel (addrOf x) u = x (aw u)`: bit `u` of the address of a query is the value of the wire
  `aw u`; `aw` is an embedding, so the `OW.width n p r` address wires are pairwise distinct wires of
  the circuit and are counted in `Fintype.card (CW W K A)`;
* `∀ u, aw u ≠ respW W K A`: no address wire is the response wire;
* every operation of `os` is an elementary gate or the lookup `EOp.look (respEmb W K A)`.

Endpoints: `refined_wire_compiled_addr`, `refined_wire_compiled_ref_addr`,
`refined_wire_channel_addr`, `refined_wire_sharp_addr`, `refined_wire_sharp_channel_addr`,
`refined_wire_final_addr`; each old statement is the corollary `<name>_of_addr`.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section AddrWires

variable {n p : ℕ} (r : ℕ)

variable {WR WP : Type} [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP]

end AddrWires

section Spec

variable (J L nR K₁ q Kh r β : ℕ) (F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)) (d₀ : ℕ)
  (hd0 : 1 ≤ d₀) (s : ℕ → ℕ)
  (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

end Spec

section Zero

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

end Zero

section Succ

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

end Succ

section Chain

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

end Chain

section Top

variable (n p r : ℕ)

end Top

section Compiled

variable (n p r : ℕ)

/-- **The circuit of Appendix H.4 with its address wires** (`refined_wire_compiled_ref` and: every
query is a lookup into the response wire, and bit `u` of its address `sel` is the value of the
wire `aw u`, for `OW.width n p r` pairwise distinct wires `aw` of the circuit, none the response).
**The circuit of Appendix H.4 in elementary gates with queries of `OW.oracleBitWire`, with
the reference of the grid transforms prepared once** (H.4, "Fourier phase from a reusable
register"): as `refined_wire_compiled`, with at most `gatesWR n p r` elementary gates. -/
theorem refined_wire_compiled_ref_addr_w :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesWR n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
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
    ⟨eo, hRO, hgO⟩, hz, hinj⟩ :=
    levelSpecXEI_top n p r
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
    ⟨awA (WP := WP ⊕ QA r (Prm.L n p)) r hw, awA_injective r hw hinj⟩,
    ?_, ?_, ?_, fun a a' h => hι ((encPool E (WP ⊕ QA r (Prm.L n p))).enc_injective h), hcode,
    fun x u => selA_wire r hw x u, fun u => awA_ne_resp r hw u,
    fun o ho => mem_ecompile_look _ _ o ho, fun U Uin hU' => ?_⟩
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

section Channel

variable (n p : ℕ)

theorem refined_wire_sharp_channel_addr_w :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 50 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        5484 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 52 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        16452 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 34 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
        o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
          OW.oracleBitWire n p (rCh n p) Uin a) ∧
        (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤
          Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
        (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
          (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, aw, hlk, hg, hq, -, hcode, hsel, hresp, hlook,
    hU⟩ := refined_wire_compiled_ref_addr_w n p (rCh n p)
  have hgW := gatesWR_lin n p (rCh n p)
  have hqW := qubitsW_lin n p (rCh n p)
  have hY := Y0_ch_le n p
  have hJ := Prm.J_le n
  have hlk3 := looks_amp3Ops dW os
  have hg3 := gates_amp3Ops dW os
  have hw3 := card_ampW dW
  obtain ⟨B, hB⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  have hYB : (Prm.J n + 1) * Y0 n p (rCh n p) ≤ 128 * B := by
    rw [← hB]
    calc (Prm.J n + 1) * Y0 n p (rCh n p) ≤
          (Prm.J n + 1) * (128 * ((n + 1) * Prm.L n p + (n + p + 1))) :=
          Nat.mul_le_mul_left _ hY
      _ = 128 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) := by ring
  rw [hR] at hgW
  have hg1 : EOps.gates os ≤ 2 ^ 50 * B + 5484 * R := by
    have e : 2 ^ 50 * B = 2 ^ 43 * (128 * B) := by ring
    rw [e]
    calc EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * Y0 n p (rCh n p)) + 5484 * R := hg.trans hgW
      _ ≤ 2 ^ 43 * (128 * B) + 5484 * R := by gcongr
  have hq1 : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 32 * B := by
    have e : 2 ^ 32 * B = 2 ^ 25 * (128 * B) := by ring
    rw [e]
    calc Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
          2 ^ 25 * ((Prm.J n + 1) * Y0 n p (rCh n p)) := hq.trans hqW
      _ ≤ 2 ^ 25 * (128 * B) := by gcongr
  have hg1' := hg1
  have hq1' := hq1
  rw [← hB, ← hR] at hg1'
  rw [← hB] at hq1'
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, hlk, by rw [hlk]; omega, hg1', hq1',
    by rw [hlk3, hlk]; ring, by rw [hlk3, hlk]; omega, ?_, ?_, mem_amp3Ops dW os, hsel, hresp, hlook,
    fun U Uin hU' => ?_⟩
  · rw [hB, hR]
    have hB1 : 1 ≤ B := by
      rw [← hB]
      exact Nat.mul_pos (Nat.succ_pos _) (by omega)
    have e1 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
    have e2 : (2 : ℕ) ^ 50 = 1125899906842624 := by norm_num
    have e3 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [e1]
    rw [e2] at hg1
    rw [e3] at hq1
    omega
  · rw [hB]
    have hB1 : 1 ≤ B := by
      rw [← hB]
      exact Nat.mul_pos (Nat.succ_pos _) (by omega)
    have e1 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
    have e3 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [e1]
    rw [e3] at hq1
    omega
  -- the classical circuit of the same oracle
  have hA : AddrP.AdmW n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
      OW.oracleBitWire n p (rCh n p) Uin a := fun a => WireM.oracleCircW_bit_w a hA
  have hF : (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
      (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) := funext fun z => hbit (sel z)
  refine ⟨hbit, oracleCircW_gates_ch_w hA, hF, ?_⟩
  -- the clean block in the basis of the data wires
  set G := qWord (W := W) (K := OW.KM n p (rCh n p)) (A := A)
    (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) with hG
  have hcs : ∀ a, (dataSplit dW).symm (a, 0) = (cleanSt (inp a) : St (CW W (OW.KM n p (rCh n p)) A)) :=
    fun a => funext fun x => by rw [dataSplit_symm_zero, hcode]
  have hblk : (cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) =
      Matrix.of fun a a' => EOps.eval G os (cleanSt (inp a)) (cleanSt (inp a')) := by
    rw [cleanJ_mul_cleanV]
    ext a a'
    simp only [Matrix.of_apply, hcs]
  have hB8 : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [hblk]
    exact (hU U Uin hU').trans (err_le_ch n p (rCh n p) le_rfl)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  -- one traversal: the channel that discards the workspace
  have hVi : (cleanV dW (EOps.eval G os))ᴴ * cleanV dW (EOps.eval G os) = 1 :=
    cleanV_isometry dW (EOps.eval_mem_unitaryGroup G os)
  have hD := channel_error_le_four_mul (cleanV dW (EOps.eval G os)) hVi 0 U
    (α := (1 / 2 : ℝ) ^ p / 4) (by rw [workspaceKraus_cleanV]; exact hB8.trans (by linarith))
  have e4 : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e4] at hD
  refine ⟨hD, ?_⟩
  -- three calls: the clean isometry
  have hcl0 := amp3_clean dW G os U.2 hB8
  have hs2 : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have hcl : ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os)) -
      cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl0.trans ?_
    calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ p / 8) ≤ 2 * 2 * ((1 / 2 : ℝ) ^ p / 8) := by gcongr
      _ = (1 / 2 : ℝ) ^ p / 2 := by ring
  refine ⟨hcl, ?_⟩
  -- three calls: the joint channel
  have hV := cleanV_isometry (dWA dW) (EOps.eval_mem_unitaryGroup
    (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os))
  have hJU : (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
      (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
    have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using U.2.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ (dWA dW))ᴴ,
      cleanJ_isometry (dWA dW), Matrix.one_mul, hUU]
  have h := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl
  have e3 : 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p := by ring
  rw [e3] at h
  exact h

/-- The statement of `refined_wire_sharp_channel` follows from `refined_wire_sharp_channel_addr`. -/
theorem refined_wire_sharp_channel_of_addr_w :

    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 50 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        5484 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 52 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        16452 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 34 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
          OW.oracleBitWire n p (rCh n p) Uin a) ∧
        (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤
          Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
        (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
          (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, hU⟩ :=
    refined_wire_sharp_channel_addr_w n p
  exact ⟨W, A, iW, jW, iA, jA, os, sel, dW, h1, h2, h3, h4, h5, h6, h7, h8, h9, hU⟩

end Channel

section CompiledAddr

variable (n p r : ℕ)

/-- `refined_wire_compiled` with the address wires. -/
theorem refined_wire_compiled_addr_w :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, -, hcU, hcT, hcq, hrg, hW, hcb, hhw, hlw, ⟨ε', hε', hce⟩, hwR, hwP, hgC, -, hz, hinj⟩ :=
    levelSpecXEI_top n p r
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
    ⟨awA (WP := WP ⊕ QA r (Prm.L n p)) r hw, awA_injective r hw hinj⟩,
    ?_, ?_, ?_, fun a a' h => hι ((encPool E (WP ⊕ QA r (Prm.L n p))).enc_injective h), hcode,
    fun x u => selA_wire r hw x u, fun u => awA_ne_resp r hw u,
    fun o ho => mem_ecompile_look _ _ o ho, fun U Uin hU' => ?_⟩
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

/-- The statement of `refined_wire_compiled` follows from `refined_wire_compiled_addr`. -/
theorem refined_wire_compiled_of_addr_w :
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
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, aw, h1, h2, h3, h4, h5, -, -, -, hU⟩ :=
    refined_wire_compiled_addr_w n p r
  exact ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, h1, h2, h3, h4, h5, hU⟩

/-- The statement of `refined_wire_compiled_ref` follows from `refined_wire_compiled_ref_addr`. -/
theorem refined_wire_compiled_ref_of_addr_w :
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
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, aw, h1, h2, h3, h4, h5, -, -, -, hU⟩ :=
    refined_wire_compiled_ref_addr_w n p r
  exact ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, h1, h2, h3, h4, h5, hU⟩

/-- `refined_wire_sharp` with the address wires. -/
theorem refined_wire_sharp_addr_w (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) +
        5484 * (r * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤
        2 ^ 25 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) ∧
      Function.Injective inp ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, -, aw, hlk, hg, hq, hinp, -, hsel, hresp, hlook,
    hU⟩ := refined_wire_compiled_ref_addr_w n p r
  have he := err_le_eps n p r hr
  have hJ := Prm.J_le n
  refine ⟨W, A, iW, jW, iA, jA, os, sel, inp, aw, hlk, by rw [hlk]; omega,
    hg.trans (gatesWR_lin n p r), hq.trans (qubitsW_lin n p r), hinp, hsel, hresp, hlook, fun U Uin hU' => ?_⟩
  have hA : AddrP.AdmW n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a :=
    fun a => WireM.oracleCircW_bit_w a hA
  have e : (fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) =
      fun z => OW.oracleBitWire n p r Uin (sel z) := funext fun z => hbit (sel z)
  refine ⟨hbit, WireM.oracleCircW_gates_le_w hA, (hU U Uin hU').trans he, ?_⟩
  rw [e]
  exact (hU U Uin hU').trans he

/-- The statement of `refined_wire_sharp` follows from `refined_wire_sharp_addr`. -/
theorem refined_wire_sharp_of_addr_w (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) +
        5484 * (r * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤
        2 ^ 25 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) ∧
      Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, aw, h1, h2, h3, h4, h5, -, -, -, hU⟩ :=
    refined_wire_sharp_addr_w n p r hr
  exact ⟨W, A, iW, jW, iA, jA, os, sel, inp, h1, h2, h3, h4, h5, hU⟩

end CompiledAddr

section ChannelAddr

variable (n p : ℕ)

/-- `refined_wire_channel` with the address wires. -/
theorem refined_wire_channel_addr_w :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 13 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 33 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 15 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
        o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
          OW.oracleBitWire n p (rCh n p) Uin a) ∧
        (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤
          Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
        (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
          (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, aw, hlk, hg, hq, -, hcode, hsel, hresp, hlook,
    hU⟩ := refined_wire_compiled_addr_w n p (rCh n p)
  have hgW := gatesW_le n p (rCh n p)
  have hqW := qubitsW_le n p (rCh n p)
  have hVe : WireM.V n p (rCh n p) = 16384 * (n + p + 1) + rCh n p := rfl
  rw [hVe] at hgW hqW
  have hJ := Prm.J_le n
  have hlk3 := looks_amp3Ops dW os
  have hg3 := gates_amp3Ops dW os
  have hw3 := card_ampW dW
  have hV51 : 1 ≤ (16384 * (n + p + 1) + rCh n p) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hg1 : EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + rCh n p) ^ 5 := hg.trans hgW
  have hq1 : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
      2 ^ 13 * (16384 * (n + p + 1) + rCh n p) ^ 5 := hq.trans hqW
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, hlk, by rw [hlk]; omega, hg1, hq1,
    by rw [hlk3, hlk]; ring, by rw [hlk3, hlk]; omega, ?_, ?_, mem_amp3Ops dW os, hsel, hresp, hlook,
    fun U Uin hU' => ?_⟩
  · generalize (16384 * (n + p + 1) + rCh n p) ^ 5 = P at hV51 hg1 hq1 ⊢
    omega
  · generalize (16384 * (n + p + 1) + rCh n p) ^ 5 = P at hV51 hq1 ⊢
    omega
  -- the classical circuit of the same oracle
  have hA : AddrP.AdmW n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
      OW.oracleBitWire n p (rCh n p) Uin a := fun a => WireM.oracleCircW_bit_w a hA
  have hF : (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
      (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) := funext fun z => hbit (sel z)
  refine ⟨hbit, oracleCircW_gates_ch_w hA, hF, ?_⟩
  -- the clean block in the basis of the data wires
  set G := qWord (W := W) (K := OW.KM n p (rCh n p)) (A := A)
    (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) with hG
  have hcs : ∀ a, (dataSplit dW).symm (a, 0) = (cleanSt (inp a) : St (CW W (OW.KM n p (rCh n p)) A)) :=
    fun a => funext fun x => by rw [dataSplit_symm_zero, hcode]
  have hblk : (cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) =
      Matrix.of fun a a' => EOps.eval G os (cleanSt (inp a)) (cleanSt (inp a')) := by
    rw [cleanJ_mul_cleanV]
    ext a a'
    simp only [Matrix.of_apply, hcs]
  have hB8 : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [hblk]
    exact (hU U Uin hU').trans (err_le_ch n p (rCh n p) le_rfl)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  -- one traversal: the channel that discards the workspace
  have hVi : (cleanV dW (EOps.eval G os))ᴴ * cleanV dW (EOps.eval G os) = 1 :=
    cleanV_isometry dW (EOps.eval_mem_unitaryGroup G os)
  have hD := channel_error_le_four_mul (cleanV dW (EOps.eval G os)) hVi 0 U
    (α := (1 / 2 : ℝ) ^ p / 4) (by rw [workspaceKraus_cleanV]; exact hB8.trans (by linarith))
  have e4 : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e4] at hD
  refine ⟨hD, ?_⟩
  -- three calls: the clean isometry
  have hcl0 := amp3_clean dW G os U.2 hB8
  have hs2 : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have hcl : ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os)) -
      cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl0.trans ?_
    calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ p / 8) ≤ 2 * 2 * ((1 / 2 : ℝ) ^ p / 8) := by gcongr
      _ = (1 / 2 : ℝ) ^ p / 2 := by ring
  refine ⟨hcl, ?_⟩
  -- three calls: the joint channel
  have hV := cleanV_isometry (dWA dW) (EOps.eval_mem_unitaryGroup
    (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os))
  have hJU : (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
      (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
    have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using U.2.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ (dWA dW))ᴴ,
      cleanJ_isometry (dWA dW), Matrix.one_mul, hUU]
  have h := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl
  have e3 : 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p := by ring
  rw [e3] at h
  exact h

/-- The statement of `refined_wire_channel` follows from `refined_wire_channel_addr`. -/
theorem refined_wire_channel_of_addr_w :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 13 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 33 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 15 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
          OW.oracleBitWire n p (rCh n p) Uin a) ∧
        (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤
          Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
        (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
          (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, hU⟩ :=
    refined_wire_channel_addr_w n p
  exact ⟨W, A, iW, jW, iA, jA, os, sel, dW, h1, h2, h3, h4, h5, h6, h7, h8, h9, hU⟩

end ChannelAddr

/-- `refined_wire_final` with the address wires. -/
theorem refined_wire_final_addr_w (n p r : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, -, aw, hlk, hg, hq, hinp, -, hsel, hresp, hlook,
    hU⟩ := refined_wire_compiled_addr_w n p r
  refine ⟨W, A, iW, jW, iA, jA, os, sel, inp, aw, hlk, hg, hq, hinp, hsel, hresp, hlook,
    fun U Uin hU' => ?_⟩
  have hA : AddrP.AdmW n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a :=
    fun a => WireM.oracleCircW_bit_w a hA
  have e : (fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) =
      fun z => OW.oracleBitWire n p r Uin (sel z) := funext fun z => hbit (sel z)
  refine ⟨hbit, WireM.oracleCircW_gates_le_w hA, hU U Uin hU', ?_⟩
  rw [e]
  exact hU U Uin hU'

/-- The statement of `refined_wire_final` follows from `refined_wire_final_addr`. -/
theorem refined_wire_final_of_addr_w (n p r : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, aw, h1, h2, h3, h4, -, -, -, hU⟩ :=
    refined_wire_final_addr_w n p r
  exact ⟨W, A, iW, jW, iA, jA, os, sel, inp, h1, h2, h3, h4, hU⟩

end RS

end Refined

end LinearQuerySynthesis
