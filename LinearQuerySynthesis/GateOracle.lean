/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.GateDense
import LinearQuerySynthesis.CleanBit

/-!
# Equal-register synthesis with the complete gate-level records

The executable oracle bit of `OracleBit.lean` with **complete** records (`GateRecord.lean`): every
word of the synthesis circuit is replaced by its complete word `gWord`, which appends to the record
part the gate fields of the length it encodes (the interval width `h_d` in `⌈log₂(q+1)⌉` bits for
`Q = 2^q`, and the flag residue in `b = D + 5` bits for `B = 2^{D+3}`, the manuscript's
`b = log₂ B + 2`). Words without a record (the permutation lookups, the idle tags, a failed interval
search) have a zero record part and get zero gate fields (`gRec_zero`).

* `Prm.oracleBitX`: the oracle bit with complete records, on `Prm.widthX = Prm.width + Kx`-bit
  addresses (the mask grows by the `Kx` gate-field bits).
* `Prm.oracleBit_eq_oracleBitX`: **ignoring the gate fields recovers the original oracle bit** at
  every address (`xAddr` sets the mask bits of the gate fields to zero).
* `oracle_synthesis_bitX`, `oracle_synthesis_bit_cleanX`: Equal-register synthesis (discarded workspace, and
  clean workspace with the joint channel) with the oracle `Prm.oracleBitX`: the same queries, the
  same accuracy `2^{-p}`, and `Kx` more qubits. The circuits are those of `oracle_synthesis_bit` and
  `oracle_synthesis_bit_clean` moved to the larger addresses.

The erasure of the complete record by the second lookup of every preparation is
`gWord_record_eq`/`gWord_erase` (both lookups of a preparation return complete words of the same
records), and the preparation with the complete record register is `stdPrepX_cleanR`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix

/-! ### Addresses whose mask does not read the gate fields -/

section XAddr

variable {J K₁ K₂ Kx Wa : ℕ}

/-- The binary address with the mask bits of the gate fields set to zero. -/
def xAddr (b : Fin (K₁ + K₂ + Wa) → ZMod 2) : Fin (K₁ + (K₂ + Kx) + Wa) → ZMod 2 :=
  Fin.append (maskX fun i : Fin (K₁ + K₂) => b (Fin.castAdd Wa i))
    fun i : Fin Wa => b (Fin.natAdd (K₁ + K₂) i)

theorem xAddr_injective :
    Function.Injective (xAddr (K₁ := K₁) (K₂ := K₂) (Kx := Kx) (Wa := Wa)) := by
  intro b b' h
  have h1 : (maskX fun i : Fin (K₁ + K₂) => b (Fin.castAdd Wa i) : Fin (K₁ + (K₂ + Kx)) → ZMod 2) =
      maskX fun i : Fin (K₁ + K₂) => b' (Fin.castAdd Wa i) := by
    have := congrArg (fun v : Fin (K₁ + (K₂ + Kx) + Wa) → ZMod 2 =>
      fun i : Fin (K₁ + (K₂ + Kx)) => v (Fin.castAdd Wa i)) h
    simpa [xAddr] using this
  have h2 : (fun i : Fin Wa => b (Fin.natAdd (K₁ + K₂) i)) =
      fun i : Fin Wa => b' (Fin.natAdd (K₁ + K₂) i) := by
    have := congrArg (fun v : Fin (K₁ + (K₂ + Kx) + Wa) → ZMod 2 =>
      fun i : Fin Wa => v (Fin.natAdd (K₁ + (K₂ + Kx)) i)) h
    simpa [xAddr] using this
  have h1' := maskX_injective h1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrFun h1' j
  · exact congrFun h2 j

/-- **The oracle with extended words at the addresses that ignore the gate fields** is the
original oracle, for any extension `ext` of the words that does not change the parity with a mask
not reading the extra bits. -/
theorem oracleN_xAddr {N cR : ℕ}
    {ext : (Fin (K₁ + K₂) → ZMod 2) → Fin (K₁ + (K₂ + Kx)) → ZMod 2}
    (hext : ∀ w m, dot (ext w) (maskX m) = dot w m)
    (Wd : Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2)
    (b : Fin (K₁ + K₂ + addrW J N cR) → ZMod 2) :
    oracleN J (K₁ + (K₂ + Kx)) N cR (fun t r => ext (Wd t r)) (xAddr b) =
      oracleN J (K₁ + K₂) N cR Wd b := by
  unfold oracleN
  have hv : (fun i : Fin (addrW J N cR) => xAddr (Kx := Kx) b (Fin.natAdd (K₁ + (K₂ + Kx)) i)) =
      fun i => b (Fin.natAdd (K₁ + K₂) i) := funext fun i => by simp [xAddr]
  have hm : (fun i : Fin (K₁ + (K₂ + Kx)) => xAddr (Kx := Kx) b (Fin.castAdd (addrW J N cR) i)) =
      maskX fun i => b (Fin.castAdd (addrW J N cR) i) := funext fun i => by simp [xAddr]
  simp only [hv, hm]
  split_ifs
  · exact hext _ _
  · rfl

end XAddr

/-! ### The oracle bit with complete records -/

namespace Prm

variable (n p : ℕ)

/-- The exponent of the interval resolution `Q = 2^{q}`, `q = K₁ + 2D + 3`. -/
def qQ : ℕ := K₁ n p + 2 * D n p + 3

/-- The width `⌈log₂(q + 1)⌉` of the interval-width field. -/
def Kh : ℕ := Nat.clog 2 (qQ n p + 1)

/-- The flag precision `b = log₂ B + 2 = D + 5`. -/
def bF : ℕ := D n p + 5

/-- The width of the gate fields. -/
abbrev Kx : ℕ := Kh n p + bF n p

theorem flagH_lt_Kh {d : ℕ} (hd : d ≤ Q n p) : flagH d < 2 ^ Kh n p := by
  have h1 : flagH d ≤ qQ n p := flagH_le (k := qQ n p) hd
  have h2 := Nat.le_pow_clog (by norm_num : 1 < 2) (qQ n p + 1)
  unfold Kh; omega

/-- The complete words of the level-`J` circuit. -/
noncomputable def WTopX (o : Tree n p) (t : Fin (J n + 1) × Fin 8) (r : ℕ) :
    Fin (K₁ n p + (K₂ n p + Kx n p)) → ZMod 2 :=
  gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p) (WTop n p o t r)

/-- The address width with complete records: `K₁ + K₂ + Kx + ⌈log₂((8(J+1)+1) 2^n c_R)⌉`. -/
abbrev widthX : ℕ := K₁ n p + (K₂ n p + Kx n p) + addrW (J n) (2 ^ n) (cRTop n p)

theorem widthX_eq : widthX n p = width n p + Kx n p := by
  show K₁ n p + (K₂ n p + Kx n p) + _ = K₁ n p + K₂ n p + _ + Kx n p
  omega

/-- The oracle bit of an evaluator output with complete records. -/
noncomputable def oracleOutX (o : Tree n p) (a : Fin (widthX n p) → ZMod 2) : ZMod 2 :=
  oracleN (J n) (K₁ n p + (K₂ n p + Kx n p)) (2 ^ n) (cRTop n p) (WTopX n p o) a

/-- **The oracle bit with complete records** of the input matrix `Uin`. -/
noncomputable def oracleBitX (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) : ZMod 2 :=
  oracleOutX n p (qEval n p (inQC n p Uin)) a

/-- The address of `oracleBit` as an address of `oracleBitX` (the mask does not read the gate
fields). -/
def addrXP (a : Fin (width n p) → ZMod 2) : Fin (widthX n p) → ZMod 2 := xAddr a

theorem addrXP_injective : Function.Injective (addrXP n p) := xAddr_injective

/-- **Ignoring the gate fields recovers the original oracle bit**, at every address. -/
theorem oracleBit_eq_oracleBitX (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (width n p) → ZMod 2) : oracleBit n p Uin a = oracleBitX n p Uin (addrXP n p a) :=
  (oracleN_xAddr (fun w m => dot_gWord_maskX w m) _ a).symm

end Prm

/-! ### Equal-register synthesis with the complete records -/

section Main

/-- **Equal-register synthesis with the oracle bit of the complete records.** The circuit of
`oracle_synthesis_bit` on `Prm.widthX n p = Prm.width n p + Kx`-bit addresses: at most
`4680 n + 106` queries to `Prm.oracleBitX n p Uin`, whose words carry the interval widths and flag
residues of all records, and diamond-norm error `2^{-p}` for every unitary `U` and every dyadic
input within `2^{-800(n+p+1)}` of it. -/
theorem oracle_synthesis_bitX (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bit n p
  have hι := Prm.addrXP_injective n p
  have hX := Prm.widthX_eq n p
  have hn : n ≤ Prm.width n p + 1 := by
    have e := Fintype.card_congr eR
    simp only [Fintype.card_prod, card_word, ZMod.card, Fintype.card_unit, Fintype.card_fin,
      mul_one] at e
    by_contra h
    push Not at h
    have h0 : Prm.width n p + 1 - n = 0 := by omega
    rw [h0, pow_zero, mul_one, ← pow_succ] at e
    have h2 : 2 ^ (Prm.width n p + 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) h
    omega
  have hcard : Fintype.card (((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit) =
      2 ^ n * Fintype.card (Fin (2 ^ (Prm.widthX n p + 1 - n))) := by
    simp only [Fintype.card_prod, card_word, ZMod.card, Fintype.card_unit, Fintype.card_fin,
      mul_one]
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  have hWk : Fintype.card (Fin (2 ^ (Prm.width n p + 1 - n))) ≤
      Fintype.card (Fin (2 ^ (Prm.widthX n p + 1 - n))) := by
    simp only [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨eR', w₀', hT⟩ := transport_channel hι C eR w₀ hcard hWk
  refine ⟨w₀', eR', C.transport (Prm.addrXP n p), transport_isUnitary hι hCU,
    by rw [transport_queries]; exact hCq, by omega, fun U Uin hU => hT _ _ _ ?_⟩
  have hf : (Prm.oracleBitX n p Uin ∘ Prm.addrXP n p) = Prm.oracleBit n p Uin :=
    funext fun a => (Prm.oracleBit_eq_oracleBitX n p Uin a).symm
  rw [hf]
  exact hC U Uin hU

end Main

/-! ### The clean top of the recursion with complete records -/

section TopBitCleanX

variable {J L K₁ K₂ Kx : ℕ}

/-- **The cleaned top of the recursion on addresses with extended words**: as
`topBitClean_of_levelSpecG`, for the binary oracle of the words `ext (W o t r)` on
`(K₁ + (K₂ + Kx) + addrW)`-bit addresses, for any extension `ext` that does not change the parity
with a mask not reading the extra bits. -/
theorem topBitCleanX_of_levelSpecG {m w : ℕ} {α : ℝ} {Tr : Type}
    {good : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ → Tr → Prop} {cR : ℕ}
    {W : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2}
    (h : LevelSpecG J L K₁ K₂ J (2 ^ m) α w Tr good cR W)
    {ext : (Fin (K₁ + K₂) → ZMod 2) → Fin (K₁ + (K₂ + Kx)) → ZMod 2}
    (hext : ∀ w m, dot (ext w) (maskX m) = dot w m)
    (hm : m ≤ K₁ + (K₂ + Kx) + addrW J (2 ^ m) cR + 3) :
    ∃ (w₀ : Fin (2 ^ (K₁ + (K₂ + Kx) + addrW J (2 ^ m) cR + 3 - m)))
      (eR : ((Fin (K₁ + (K₂ + Kx) + addrW J (2 ^ m) cR) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ m) × Fin (2 ^ (K₁ + (K₂ + Kx) + addrW J (2 ^ m) cR + 3 - m)))
      (C : OCirc (Fin (K₁ + (K₂ + Kx) + addrW J (2 ^ m) cR) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries = 3 * (26 * J + 106) ∧ cR ≤ 2 ^ w ∧
      ∀ U : unitaryGroup (Fin (2 ^ m)) ℂ, ∀ o : Tr, good U o →
        ‖(C.eval (oracleN J (K₁ + (K₂ + Kx)) (2 ^ m) cR fun t r => ext (W o t r))).submatrix
              eR.symm eR.symm * basisEmb (fun u => (u, w₀)) -
          basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)‖ ≤
          2 * Real.sqrt 2 * α := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  obtain ⟨R, iR, jR, encR, Wk, iW, jW, w₀, eR, C, hcR, hCU, hCq, hC⟩ :=
    topCleanG_of_levelSpecG h
  set Wa := addrW J (2 ^ m) cR with hWa
  set ι : CAddr (Fin (J + 1) × Fin 8) (K₁ + K₂) ((Fin (2 ^ m) × R) × (Bool × Bool)) →
      (Fin (K₁ + (K₂ + Kx) + Wa) → ZMod 2) × (Bool × Bool) :=
    fun a => (xAddr (addrMapC encR a).1, (addrMapC encR a).2) with hιdef
  have hι : Function.Injective ι := by
    intro a a' haa
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 haa
    exact addrMapC_injective encR (Prod.ext (xAddr_injective h1) h2)
  have hA : Fintype.card
      (CAddr (Fin (J + 1) × Fin 8) (K₁ + K₂) ((Fin (2 ^ m) × R) × (Bool × Bool))) ≤
      2 ^ (K₁ + (K₂ + Kx) + Wa) * 4 := by
    have e := Fintype.card_le_of_injective _ hι
    have e2 : Fintype.card ((Fin (K₁ + (K₂ + Kx) + Wa) → ZMod 2) × (Bool × Bool)) =
        2 ^ (K₁ + (K₂ + Kx) + Wa) * 4 := by
      rw [Fintype.card_prod, card_word, Fintype.card_prod, Fintype.card_bool]
    exact e.trans e2.le
  have hpow : 2 ^ (K₁ + (K₂ + Kx) + Wa + 3) = 2 ^ m * 2 ^ (K₁ + (K₂ + Kx) + Wa + 3 - m) := by
    rw [← pow_add]; congr 1; omega
  have hcard : Fintype.card (((Fin (K₁ + (K₂ + Kx) + Wa) → ZMod 2) × ZMod 2) × (Bool × Bool)) =
      2 ^ m * Fintype.card (Fin (2 ^ (K₁ + (K₂ + Kx) + Wa + 3 - m))) := by
    rw [Fintype.card_prod, Fintype.card_prod, card_word, ZMod.card, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, ← hpow, pow_add]
    ring
  have hWk : Fintype.card Wk ≤ Fintype.card (Fin (2 ^ (K₁ + (K₂ + Kx) + Wa + 3 - m))) := by
    have e := card_reg_eq eR
    rw [Fintype.card_fin]
    have hle : 2 ^ m * Fintype.card Wk ≤ 2 ^ m * 2 ^ (K₁ + (K₂ + Kx) + Wa + 3 - m) := by
      rw [← e, ← hpow]
      calc _ ≤ 2 ^ (K₁ + (K₂ + Kx) + Wa) * 4 * 2 := Nat.mul_le_mul_right _ hA
        _ = 2 ^ (K₁ + (K₂ + Kx) + Wa + 3) := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hle (by positivity)
  obtain ⟨eR', w₀', hT⟩ := transportW_clean hι C eR w₀ hcard hWk
  refine ⟨w₀', eR', C.transportW ι, transportW_isUnitary hι hCU,
    by rw [transportW_queries]; exact hCq, ?_, fun U o ho => hT _ _ _ ?_⟩
  · have e := Fintype.card_congr encR
    rw [Fintype.card_fin] at e
    omega
  · have hf : (fun a => oracleN J (K₁ + (K₂ + Kx)) (2 ^ m) cR (fun t r => ext (W o t r))
        (ι a).1) = tagOracle fun t y => W o t (encR y.1.2) := by
      funext a
      rw [hιdef]
      dsimp only
      rw [oracleN_xAddr hext, oracleN_addrMapC (W o) encR a]
    rw [hf]
    exact hC U o ho

end TopBitCleanX

section MainClean

/-- **Equal-register synthesis with the oracle bit of the complete records and clean workspace.** As
`oracle_synthesis_bit_clean`, with the oracle `Prm.oracleBitX n p Uin` on
`Prm.widthX n p = Prm.width n p + Kx`-bit addresses: the circuit maps `ψ ⊗ |w₀⟩` to
`(U ψ) ⊗ |w₀⟩` within `2^{-p}` in operator norm, and its joint channel is within diamond norm
`2^{-p}` of `ρ ↦ (U ρ U†) ⊗ |w₀⟩⟨w₀|`. -/
theorem oracle_synthesis_bit_cleanX (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hchain := levelSpecG_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (K₂ := Prm.K₂ n p) (d₀ := Prm.d₀ n) (s := Prm.s n) h.hd0 h.hd0' (Nmax := 2 ^ n) h.hDmax
    (P := Prm.P n p) (M := Prm.M n p) (Q := Prm.Q n p) (B := Prm.B n p) (KM := Prm.KM n p) h.hP
    h.hNP h.hLP h.hM h.hL1 h.hLM h.hη hν h.hK h.hK' h.hrec h.hMK h.hδ
    (by have := h.hδτ; have : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p :=
      mul_nonneg (by positivity) h.hτ₀; linarith) h.hQ h.hBB (Prm.J n) le_rfl
  have hJ' := (hchain.mono h.hacc le_rfl).reindex (Prm.topEquiv n).symm
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) h.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  have hm : n ≤ Prm.K₁ n p + (Prm.K₂ n p + Prm.Kx n p) +
      addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 3 := by
    omega
  obtain ⟨w₀, eR, C, hCU, hCq, hcR, hC⟩ := topBitCleanX_of_levelSpecG hJ'
    (ext := gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p))
    (fun w m => dot_gWord_maskX w m) hm
  have hW : addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) ≤
      Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n + Prm.w n p := by
    have e1 := addrW_le (J := Prm.J n) (m := n) hcR
    rw [Nat.mul_comm (Prm.J n + 1) 8] at e1
    exact e1
  have hwidth : Prm.widthX n p + 3 ≤
      464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p := by
    have e := h.hwidth
    show Prm.K₁ n p + (Prm.K₂ n p + Prm.Kx n p) + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 3 ≤ _
    omega
  refine ⟨w₀, eR, C, hCU, hCq.le.trans (by have := h.hJ; omega), hwidth, fun U Uin hU' => ?_⟩
  have hf : ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀)) -
      basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) :=
    hC U (Prm.qEval n p (Prm.inQC n p Uin)) (qEval_goodTop n p U (Prm.inQC n p Uin) hU')
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
  have hα : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [pow_succ]; nlinarith
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinj : Function.Injective fun u : Fin (2 ^ n) => (u, w₀) := fun u u' h => by
    simpa using h
  refine ⟨hf.trans ?_, ?_⟩
  · calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) = Real.sqrt 2 / 8 * (1 / 2) ^ p := by
          rw [pow_succ]; ring
      _ ≤ 1 * (1 / 2) ^ p := by gcongr; linarith
      _ = (1 / 2) ^ p := one_mul _
  · have hV1 : ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀))‖ ≤ 1 :=
      norm_le_one_of_isometry (isometry_mul_basisEmb (WCirc.submatrix_equiv_mem_unitaryGroup
        (OCirc.eval_mem_unitaryGroup _ hCU) eR.symm) hinj)
    have hV2 : ‖basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ 1 :=
      norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (basisEmb_isometry hinj))
        (norm_le_one_of_mem_unitaryGroup U.2)
    exact global_cleaning_channel hV1 hV2 hp0 hf hα

end MainClean

end LinearQuerySynthesis
