/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DenseSub
import LinearQuerySynthesis.Elem.WordAct

/-!
# The binary phase of Corollary D.2

The phase gate of `Dense.prepG` multiplies each basis state by `e^{2πik/B}`, `k` the phase residue
of the record word (`kFld`): `N mod B` for a code word with number `N`, a fixed default `k₀` for a
word that is no code. With `B = 2^b`, the residue of a code word is its low `b` bits.

* `phProg`, **`phProg_spec`**: the let-program of `N` for `N < M`, else `k₀`.
* **`binPhase_bits`**: `e^{2πik/2^b} = ∏_j (e^{2πi2^j/2^b})^{k_j}`.
* `ctrl_smul_one_eq_diagonal`: a controlled scalar is a diagonal.
* **`phG_impl`**: the phase gate of `prepG`, within `2bη` for rotation words within `η`: compute
  the residue bits, one phase gadget per bit (a controlled twirl onto a clean ancilla), uncompute.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The residue program -/

section PhProg

/-- **The residue program** on a `K`-bit word (variables `0, …, K - 1`): variable `K` is its
number `N`, `K + 1` is `[N < M]`, `K + 2` is `N` when `N < M` and `k₀` otherwise. -/
def phProg (K M k₀ : ℕ) : List WExp :=
  [binExp K 0, .sub (.cst 0) (.sar (.sub (.var K) (.cst M)) K),
    .add (.cst k₀) (.mul (.var (K + 1)) (.sub (.var K) (.cst k₀)))]

theorem phProg_ok (K M k₀ : ℕ) : LetsOK (phProg K M k₀) K := by
  refine letsOK_cons (binExp_varsLt (by omega)) (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_nil _)))
  all_goals simp only [WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem letsSize_phProg (K M k₀ : ℕ) : letsSize (phProg K M k₀) = 3 * K + 11 := by
  simp only [letsSize, phProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    WExp.size, binExp_size]
  ring

theorem inRange_ph_iff (K : ℕ) {x : ℤ} :
    InRange (K + 3) x ↔ -(4 * 2 ^ K) ≤ x ∧ x < 4 * 2 ^ K := by
  have : (2 : ℤ) ^ (K + 3 - 1) = 4 * 2 ^ K := by
    rw [show K + 3 - 1 = K + 2 by omega, pow_add]; ring
  rw [InRange, this]

/-- **The residue program is in range and computes `N` or `k₀`.** -/
theorem phProg_spec {K M k₀ : ℕ} (hM : M ≤ 2 ^ K) (hk₀ : k₀ < 2 ^ K) {v : ℕ → ℤ} {N : ℕ}
    (hN : N < 2 ^ K) (h01 : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (hNb : ∀ j : Fin K, v (0 + j) = ((natBits K N j).val : ℤ)) :
    LetsIn (K + 3) (phProg K M k₀) v K ∧
      letsEval (phProg K M k₀) v K (K + 2) = ((if N < M then N else k₀ : ℕ) : ℤ) := by
  set F := letsEval (phProg K M k₀) v K with hF
  have hok := phProg_ok K M k₀
  have hlen : (phProg K M k₀).length = 3 := rfl
  have hlt : ∀ u < K, F u = v u := fun u hu => letsEval_lt _ _ _ hu
  have hfix : ∀ j (hj : j < 3), F (K + j) =
      ((phProg K M k₀)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => letsEval_fix _ _ _ hok j _
  have hp : (0 : ℤ) < 2 ^ K := by positivity
  have hNz : (N : ℤ) < 2 ^ K := by exact_mod_cast hN
  have hMz : (M : ℤ) ≤ 2 ^ K := by exact_mod_cast hM
  have hkz : (k₀ : ℤ) < 2 ^ K := by exact_mod_cast hk₀
  have e0 : F K = N := by
    have h := hfix 0 (by omega)
    simp only [add_zero] at h
    rw [h]
    exact binExp_eval hN fun j => by rw [hlt (0 + j) (by have := j.2; omega)]; exact hNb j
  have hdc : ((N : ℤ) - M) / 2 ^ K = if N < M then -1 else 0 := by
    split_ifs with hNM
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have e1 : F (K + 1) = if N < M then 1 else 0 := by
    have h := hfix 1 (by omega)
    rw [h]
    show 0 - (F K - M) / 2 ^ K = _
    rw [e0, hdc]
    split_ifs <;> simp
  have e2 : F (K + 2) = k₀ + F (K + 1) * (F K - k₀) := hfix 2 (by omega)
  have a0 : ((phProg K M k₀)[0]'(by rw [hlen]; omega)).AllIn (K + 3) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : 0 + K ≤ K)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hN h01 hNb)
  have hcase : (N < M ∧ F (K + 1) = 1) ∨ (¬ N < M ∧ F (K + 1) = 0) := by
    rw [e1]; by_cases h : N < M
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right h⟩
  refine ⟨LetsIn_of_fix _ _ _ _ hok fun j hj => ?_, ?_⟩
  · rw [← hF]
    rw [hlen] at hj
    interval_cases j
    · exact a0
    all_goals rcases hcase with ⟨hNM, hc⟩ | ⟨hNM, hc⟩
    all_goals simp only [phProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn,
      WExp.eval, inRange_ph_iff, e0, hc, hdc, hNM, ite_true, ite_false]
    all_goals have h2c : ((2 : ℕ) : ℤ) ^ K = (2 : ℤ) ^ K := by norm_num
    all_goals omega
  · rw [e2, e0]
    rcases hcase with ⟨hNM, hc⟩ | ⟨hNM, hc⟩ <;> simp [hc, hNM]

end PhProg

/-! ### Binary phases from the bits -/

section Bits

/-- `natBits` reads the residue modulo `2^K`. -/
theorem natBits_mod (K k : ℕ) : natBits K (k % 2 ^ K) = natBits K k := by
  funext i
  apply ZMod.val_injective
  rw [natBits_apply, natBits_apply, Nat.mod_mod]

/-- **A binary phase is a product of fixed phases on the bits**:
`e^{2πik/2^b} = ∏_j (e^{2πi 2^j/2^b})^{k_j}`. -/
theorem binPhase_bits (b k : ℕ) :
    binPhase (2 ^ b) (k : ℤ) = ∏ j : Fin b, if natBits b k j = 0 then 1 else
      Complex.exp (((2 * Real.pi * 2 ^ (j : ℕ) / 2 ^ b : ℝ) : ℂ) * Complex.I) := by
  have hB : (0 : ℕ) < 2 ^ b := Nat.two_pow_pos b
  rw [← binPhase_emod hB, ← natBits_mod]
  have hk : (k : ℤ) % ((2 ^ b : ℕ) : ℤ) = ((k % 2 ^ b : ℕ) : ℤ) := by push_cast; rfl
  rw [hk]
  obtain ⟨k', hk'⟩ : ∃ k', k' = k % 2 ^ b := ⟨_, rfl⟩
  have hlt : k' < 2 ^ b := hk' ▸ Nat.mod_lt _ hB
  rw [← hk']
  conv_lhs => rw [← bitsNat_natBits hlt, bitsNat_eq_sum]
  rw [binPhase]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hv : (natBits b k' j) = 0 ∨ (natBits b k' j) = 1 := by
    generalize natBits b k' j = z; revert z; decide
  rcases hv with h | h
  · rw [h, ite_eq_left rfl]; simp
  · rw [h, ite_eq_right (by decide)]
    congr 1
    rw [ZMod.val_one]; push_cast; ring

/-- **A controlled scalar is a diagonal.** -/
theorem ctrl_smul_one_eq_diagonal {Γ κ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype κ]
    [DecidableEq κ] (s : Γ → ℂ) :
    ctrl (fun c => s c • (1 : Matrix κ κ ℂ)) = diagonal fun y : Γ × κ => s y.1 := by
  ext ⟨c, k⟩ ⟨c', k'⟩
  simp only [ctrl_apply, diagonal_apply, Matrix.smul_apply, one_apply, smul_eq_mul, Prod.ext_iff]
  by_cases h1 : c = c' <;> by_cases h2 : k = k' <;> simp [h1, h2]

end Bits

/-! ### The phase gate of Corollary D.2 -/

section PhGate

variable (D e : ℕ) [NeZero D]

open _root_.LinearQuerySynthesis.Dense

/-- The default phase residue of a word that is no code. -/
noncomputable abbrev dk₀ : ℕ :=
  ((recDec (K₂ D e) (Qn D e) (Bn e) (natBits (K₂ D e) (2 ^ K₂ D e - 1))).2.2 : ℕ)

/-- The width of the residue program. -/
abbrev phWd : ℕ := K₂ D e + 3

/-- The number of work wires of the residue program. -/
def phG : ℕ := 2 + 6 * phWd D e ^ 2 * (3 * K₂ D e + 11)

/-- The ancillas of the phase gate: the residue bits, padding, work, the gadget ancilla. -/
abbrev PhA := Fin (bP e) ⊕ ((Fin (K₂ D e) × Fin (phWd D e - 1)) ⊕ (Fin (phG D e) ⊕ Unit))

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The bits read: the record part of the record word. -/
def phIn : Fin (K₂ D e) ↪ DgW D e ⊕ P :=
  ⟨fun j => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (Kx D e) j))))),
    fun a b h => by simpa [Fin.ext_iff] using h⟩

variable (pa : PhA D e ↪ P)

/-- The residue bits. -/
def phOut : Fin (bP e) ↪ DgW D e ⊕ P :=
  ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩

omit [Fintype P] [DecidableEq P] [NeZero D] in
theorem phOut_apply (j : Fin (bP e)) : phOut D e pa j = Sum.inr (pa (Sum.inl j)) := rfl

/-- The padding wires. -/
def phPad (p : Fin (K₂ D e) × Fin (phWd D e - 1)) : DgW D e ⊕ P := Sum.inr (pa (Sum.inr (Sum.inl p)))

/-- The work wires. -/
def phWork (g : Fin (phG D e)) : DgW D e ⊕ P := Sum.inr (pa (Sum.inr (Sum.inr (Sum.inl g))))

/-- The gadget ancilla. -/
def phAnc : DgW D e ⊕ P := Sum.inr (pa (Sum.inr (Sum.inr (Sum.inr ()))))

/-- The outputs: the low `b` bits of variable `K₂ + 2`. -/
def phO (j : Fin (bP e)) : ℕ × ℕ := (K₂ D e + 2, (j : ℕ))

/-- The phase gadgets: on residue bit `j`, the phase `e^{2πi 2^j/B}`. -/
noncomputable def phList : List ((DgW D e ⊕ P) × (DgW D e ⊕ P) × ℝ) :=
  List.ofFn fun j : Fin (bP e) =>
    (phOut D e pa j, phAnc D e pa, -(2 * Real.pi * 2 ^ (j : ℕ) / 2 ^ bP e))

/-- **The phase gate in elementary gates**, with rotation words `wd`. -/
noncomputable def phC (wd : ℝ → List OG) : ECirc (DgW D e ⊕ P) :=
  wordActC (phWd D e) (phIn D e) (phOut D e pa) (phPad D e pa) (phWork D e pa) (phAnc D e pa)
    (phProg (K₂ D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e) (dk₀ D e)) (phO D e)
    (ctwsC wd (phList D e pa))

variable {D e}

omit [DecidableEq P] in
theorem ph_bits (y : RegG D e) (u : ℕ) (hu : u < K₂ D e) :
    bitsZ (fun i => (dgEnc D e P).enc y (phIn D e i)) u =
      ((natBits (K₂ D e) (bitsNat (splitL y.1.2.2.1)) ⟨u, hu⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  show (((dgEnc D e P).enc y (phIn D e ⟨u, hu⟩)).val : ℤ) = _
  show (((dgEnc D e P).enc y
    (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (Kx D e) ⟨u, hu⟩))))))).val : ℤ) = _
  rw [dg_rec, natBits_bitsNat]
  rfl

/-- The residue computed for the register: the number of the record word if it is a code, else
the default. -/
noncomputable def phK (y : RegG D e) : ℕ :=
  if bitsNat (splitL y.1.2.2.1) < (Qn D e + 1) * (Qn D e + 1) * Bn e then
    bitsNat (splitL y.1.2.2.1) else dk₀ D e

omit [DecidableEq P] in
/-- **The residue program computes the residue bits.** -/
theorem phBits (y : RegG D e) :
    ProgBits (phWd D e) (phProg (K₂ D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e) (dk₀ D e))
      (phO D e) (fun i => (dgEnc D e P).enc y (phIn D e i)) (natBits (bP e) (phK y)) := by
  set b := fun i => (dgEnc D e P).enc y (phIn D e i) with hb
  have hrec := rec_fits D e
  have hB : Bn e ≤ 2 ^ K₂ D e := (Nat.le_mul_of_pos_left _ (by positivity)).trans hrec
  have hk₀ : dk₀ D e < 2 ^ K₂ D e := lt_of_lt_of_le (recDec _ _ _ _).2.2.2 hB
  obtain ⟨hLets, h2⟩ := phProg_spec hrec hk₀ (bitsNat_lt (splitL y.1.2.2.1)) (bitsZ_bounds b)
    (fun j => by rw [zero_add, ph_bits y j j.2])
  have hlen : (phProg (K₂ D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e) (dk₀ D e)).length = 3 := rfl
  refine ⟨hLets, fun j => ?_⟩
  have hj := j.2
  have hbK : bP e ≤ K₂ D e := by unfold K₂; omega
  simp only [phO]
  rw [h2, hlen]
  refine ⟨by omega, by unfold phWd; omega, by positivity, ?_⟩
  rw [Int.toNat_natCast, natBits_apply, bit_mod_pow _ hj]
  rfl

omit [DecidableEq P] [NeZero D] in
/-- The phase residue of every record word: the residue of its number if it is a code, the
default otherwise; in both cases the residue of `phK`. -/
theorem kFld_eq_phK (y : RegG D e) :
    kFld (K₂ D e) (Qn D e) (Bn e) (splitL y.1.2.2.1) = ((phK y % Bn e : ℕ) : ℤ) := by
  have hrec := rec_fits D e
  unfold kFld phK
  split_ifs with h
  · rw [(recDec_code hrec _ h).2.2]
  · have hb : ¬ bitsNat (natBits (K₂ D e) (2 ^ K₂ D e - 1)) <
        (Qn D e + 1) * (Qn D e + 1) * Bn e := by
      rw [bitsNat_natBits (by have := Nat.one_le_two_pow (n := K₂ D e); omega)]
      have := bitsNat_lt (splitL y.1.2.2.1)
      omega
    rw [recDec_noncode h hb, Nat.mod_eq_of_lt (recDec _ _ _ _).2.2.2]

/-- **The phase gate of `prepG`**: for rotation words within `η`, within `2bη`, `b = e + 4`. -/
theorem phG_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (dgEnc D e P) (ECirc.eval (phC D e pa wd))
      (ctrl fun c : PCtl (Fin D) (K₁ D) (K₂ D e + Kx D e) =>
        binPhase (Bn e) (kFld (K₂ D e) (Qn D e) (Bn e) (splitL c.2.2.1)) •
          (1 : Matrix (Fin (Qn D e) × Bool) (Fin (Qn D e) × Bool) ℂ))
      (2 * η * bP e) := by
  have hinj : Function.Injective (Sum.elim (phIn D e (P := P))
      (Sum.elim (phPad D e pa) (phWork D e pa))) := by
    rintro (i | i | i) (i' | i' | i') h
    · rw [(phIn D e).injective h]
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, phPad, phWork, phIn] at h
    all_goals first | (simp at h; done) | (simp at h; rw [h])
  have hout : ∀ a j, Sum.elim (phIn D e (P := P)) (Sum.elim (phPad D e pa) (phWork D e pa)) a ≠
      phOut D e pa j := by
    rintro (i | i | i) j h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, phPad, phWork, phIn, phOut_apply] at h <;> simp at h
  have hG : 2 + 6 * phWd D e ^ 2 *
      letsSize (phProg (K₂ D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e) (dk₀ D e)) ≤ phG D e := by
    rw [letsSize_phProg]; rfl
  -- the encoding with the residue bits
  obtain ⟨E', hE'⟩ : ∃ E' : Enc (RegG D e) (DgW D e ⊕ P), ∀ y,
      E'.enc y = (wireLens (phOut D e pa)).set ((dgEnc D e P).enc y) (natBits (bP e) (phK y)) :=
    ⟨(dgEnc D e P).mapSt (RCirc.perm (wordBenRC (phWd D e) (phIn D e) (phOut D e pa)
      (phPad D e pa) (phWork D e pa) (phAnc D e pa)
      (phProg (K₂ D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e) (dk₀ D e)) (phO D e))),
      fun y => by
        show RCirc.perm _ _ = _
        rw [wordBenRC_spec (by unfold phWd; omega) hinj hout (phProg_ok _ _ _) hG
          (fun p => rfl) (fun g => rfl) (phBits y)]
        congr 1; funext j; rw [phOut_apply, dg_pool, zero_add]⟩
  have hl : ∀ p ∈ phList D e pa, p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    simp only [phOut_apply, phAnc, ne_eq, Sum.inr.injEq]
    intro h
    have := pa.injective h
    simp at this
  have hdiag := Impl.of_diag (E := E') (ctwsC_err hwd (phList D e pa) hl)
  rw [ctrl_smul_one_eq_diagonal]
  refine (Impl.of_wordAct (by unfold phWd; omega) hinj hout (phProg_ok _ _ _) hG
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun y => natBits (bP e) (phK y))
    (fun y => phBits y) hE' ?_)
  have hlen : ((phList D e pa).length : ℝ) = bP e := by simp [phList]
  rw [hlen] at hdiag
  convert hdiag using 2
  funext y
  rw [kFld_eq_phK, Bn, binPhase_bits, crzD, phList, List.map_ofFn, List.prod_ofFn,
    natBits_mod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  have hE'o : E'.enc y (phOut D e pa j) = natBits (bP e) (phK y) j := by
    rw [hE', wireLens_set_tgt]
  have hE'a : E'.enc y (phAnc D e pa) = 0 := by
    rw [hE', wireLens_set_of_not]
    · rfl
    · intro j' h
      simp only [phOut_apply, phAnc, Sum.inr.injEq] at h
      have := pa.injective h
      simp at this
  rw [hE'o, hE'a, rz_apply_diag]
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  simp only [h01, ite_false]
  split_ifs
  · rfl
  · congr 1
    push_cast; ring

end PhGate

end Elem

end LinearQuerySynthesis
