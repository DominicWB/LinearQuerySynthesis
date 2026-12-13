/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.ChainE

/-!
# Equal-register synthesis in elementary gates

* `ppT`, `ppT_ok`: the preparation parameters for the equal-register construction (`Prm`); `εE`: the elementary error
  for rotation words within `η`.
* **`levelSpecE_top`**: at the equal-register parameters, the level-`J` circuit with an elementary
  word circuit implementing it within `εE n p η`, with `nRE` register wires, `nPE` pool wires and
  `gE` gates for rotation words of length at most `Lw`; `widthE`, `gatesE`: the wires and the gates
  of the compiled circuit.
* `oneHot`, `convT`, `convT_spec`: the tag of a lookup written on one-hot address wires.
* `block_of_impl`: an implementation bounds the compressed block on the codes of a port.
* **`thm11_elementary`**: for rotation words within `η` of length at most `Lw`, one elementary
  circuit (gates `H`, `T`, `T†`, `CNOT` and `26 J + 106` Boolean queries, `J ≤ 180 n`) on at most
  `widthE n p` wires with at most `gatesE n p Lw` elementary gates, whose block on the clean data
  codes is within `2^{-(p+1)}/8 + εE n p η` of `U` with the Boolean oracle `F U'`, for every
  unitary `U` on `n` qubits and every `U'` with entries within `2^{-800(n+p+1)}`.
* `CηE`, `CbE`, `εE_le`: `εE n p η ≤ η CηE + CbE`; `CbE_le`: the stored flag angles contribute at
  most `2^{-(p+1)}/16`; `ηE`, **`εE_ηE`**: at the rotation precision `ηE n p`, `εE ≤ 2^{-(p+1)}/8`.
  The counts are bounded and the equal-register result is stated with the rotation synthesis in `Elem/CountE.lean`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The parameters -/

section Params

variable (n p : ℕ)

/-- **The preparation parameters for the equal-register construction**: the label width `K₁`, the offset bits `qQ`, the
record width `K₂`, the interval width `Kh`, the flag residue `bF` and the phase bits `D + 3`. -/
def ppT : PPar := ⟨Prm.K₁ n p, Prm.qQ n p, Prm.K₂ n p, Prm.Kh n p, Prm.bF n p, Prm.D n p + 3⟩

theorem ppT_ok : (ppT n p).OK := by
  have hrec : ((ppT n p).Qn + 1) * ((ppT n p).Qn + 1) * (ppT n p).Bn ≤ 2 ^ (ppT n p).K₂ :=
    (Prm.ok n p).hrec
  refine ⟨hrec, ?_, ?_⟩
  · have h1 : 2 ^ (ppT n p).q ≤ 2 ^ (ppT n p).K₂ := by
      refine le_trans ?_ hrec
      have hB : 1 ≤ (ppT n p).Bn := Nat.one_le_two_pow
      calc 2 ^ (ppT n p).q ≤ (2 ^ (ppT n p).q + 1) * (2 ^ (ppT n p).q + 1) * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ hB
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  · exact lt_pow_clog _

theorem ppT_hKh : flagH (ppT n p).Qn < 2 ^ (ppT n p).Kh := Prm.hKh n p

theorem ppT_hb : 2 ≤ (ppT n p).b := Prm.hbF n p

theorem ppT_hK : 0 < (ppT n p).K₁ := by
  have h := (Prm.ok n p).hK
  by_contra h0
  have e : (ppT n p).K₁ = 0 := by omega
  have : 2 ^ Prm.K₁ n p = 1 := by rw [show Prm.K₁ n p = (ppT n p).K₁ from rfl, e]; rfl
  rw [this] at h
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  nlinarith

/-- The degree bits of the stages of the equal-register construction. -/
def mbT : ℕ := Nat.clog 2 (Prm.L n p + 1)

/-- **The elementary error of the equal-register construction** for rotation words within `η`: the terminal and `J`
stages. -/
noncomputable def εE (η : ℝ) : ℝ :=
  tErr (tUnErr (ppT n p) (Prm.d₀ n) η) 26 +
    Prm.J n * (18 * ((Prm.L n p + 1) * qftErr η (Prm.KM n p)) + 12 * pErrS (ppT n p) η)

end Params

/-! ### The top level -/

section Counts

variable (n p : ℕ)

/-- The register wires of the equal-register construction: the terminal's and the `J` stages' encoder registers. -/
noncomputable abbrev nRE : ℕ := nRmax (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (Prm.J n)

/-- The pool wires of the equal-register construction: the terminal's and the `J` stages' pools. -/
noncomputable abbrev nPE : ℕ :=
  Fintype.card (TPool (ppT n p)) +
    Prm.J n * poolB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) (nRE n p)

/-- The gates of the elementary word circuit of the equal-register construction, for rotation words of length at most
`Lw`. -/
noncomputable abbrev gE (Lw : ℕ) : ℕ :=
  trmB (ppT n p) (Prm.d₀ n) Lw 26 +
    Prm.J n * stGB (ppT n p) (Prm.KM n p) (Prm.L n p) (mbT n p) Lw (nRE n p)

/-- **The wires of the equal-register construction in elementary gates**: the level wires, the buffer of the lookups and
the one-hot tag addresses, one ancilla. -/
noncomputable abbrev widthE : ℕ :=
  nRE n p + nPE n p + ((ppT n p).K₁ + (ppT n p).KW + (Prm.J n + 1) * 8) + 1

/-- **The elementary gates of the equal-register construction**: the word circuit and the compiled lookups. -/
noncomputable abbrev gatesE (Lw : ℕ) : ℕ :=
  gE n p Lw + (26 * Prm.J n + 106) * (2 * (19 * (3 * ((ppT n p).K₁ + (ppT n p).KW) + 1) + 7 +
    ((ppT n p).K₁ + (ppT n p).KW)))

end Counts

/-- **The top level of the equal-register construction in elementary gates**: the level-`J` circuit of
`levelSpecF_top` (error `2^{-(p+1)}/8` for inputs within `2^{-799(n+p+1)}`) with an elementary word
circuit implementing it within `εE n p η`, for rotation words within `η` of length at most `Lw`. -/
theorem levelSpecE_top (n p : ℕ) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    LevelSpecE (Prm.J n) (Prm.L n p) (ppT n p).K₁ (ppT n p).KW (Prm.J n) (2 ^ n)
      ((1 / 2 : ℝ) ^ (p + 1) / 8) (Prm.wF n p) ((1 / 2 : ℝ) ^ (799 * (n + p + 1))) (εE n p η)
      (nRE n p) (nPE n p) (gE n p Lw) := by
  have hok := Prm.ok n p
  have hmb : Prm.L n p + 1 ≤ 2 ^ mbT n p := Nat.le_pow_clog (by norm_num) _
  have hmbK : mbT n p ≤ (ppT n p).K₁ := by
    refine Nat.clog_le_of_le_pow ?_
    have := hok.hK'
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    show Prm.L n p + 1 ≤ 2 ^ Prm.K₁ n p
    omega
  have hchain := levelSpecE_chain (J := Prm.J n) (L := Prm.L n p) (ppT n p) (ppT_ok n p)
    (ppT_hKh n p) (ppT_hb n p) (ppT_hK n p) hwd hwL (k := Prm.KM n p) hmb hmbK
    (D := dimR (Prm.d₀ n) (Prm.s n)) (Nmax := 2 ^ n) hok.hd0 hok.hd0'
    (fun i hi => ⟨(hok.hstep i hi).1, by
      show dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) = _
      rw [← (hok.hstep i hi).2]⟩)
    hok.hDmax (P := Prm.P n p) hok.hP hok.hNP hok.hLP hok.hM hok.hL1 hok.hLM hok.hη
    hok.hδ hok.hτ₀ hok.hτ1 hok.hτ3 hok.hδτ hok.hK hok.hK' (Prm.two_Q_le n p) hok.hQ
    hok.hBB (Prm.J n) le_rfl
  rw [Prm.dimR_top] at hchain
  refine (hchain.mono ?_ hok.htol le_rfl le_rfl le_rfl)
  have e : Prm.ν n p = Prm.δ n p + Prm.τ₀ n p / 2 := rfl
  rw [← e]
  exact hok.hacc

/-! ### The tags on address wires -/

section Conv

variable {W : Type*} [DecidableEq W] [Fintype W] {K : ℕ} {T : Type*} [Fintype T] [DecidableEq T]

/-- The one-hot address of a tag. -/
def oneHot (t : T) : St T := fun a => if a = t then 1 else 0

omit [Fintype T] in
theorem oneHot_injective : Function.Injective (oneHot (T := T)) := by
  intro t t' h
  have := congrFun h t
  simp only [oneHot, ite_true] at this
  by_contra hne
  rw [ite_eq_right hne] at this
  exact one_ne_zero this

/-- **The address preparation of a tag**: an `X` on its address wire. -/
def convT (t : T) : RCirc (CW W K T) := [RG.X (auxW K t)]

theorem convT_spec (t : T) : ConvSpec (convT (W := W) (K := K) t) (fun _ => oneHot t) := by
  intro w x
  show RCirc.perm [RG.X (auxW K t)] _ = _
  rw [RCirc.perm_cons, RCirc.perm_nil, one_mul, RG.perm_X]
  funext v
  rcases v with v | (k | a) | u
  · rfl
  · rfl
  · by_cases h : a = t
    · subst h
      simp only [auxW, Function.update_self]
      show 0 + 1 = oneHot a a
      simp [oneHot]
    · rw [Function.update_of_ne (by simp [auxW, h])]
      show (0 : ZMod 2) = oneHot t a
      simp [oneHot, h]
  · rfl

variable [Inhabited T]

/-- The tag of a one-hot address. -/
noncomputable def tagOf (a : St T) : T :=
  if h : ∃ t, oneHot t = a then h.choose else default

theorem tagOf_oneHot (t : T) : tagOf (oneHot t) = t := by
  have h : ∃ t', oneHot t' = oneHot t := ⟨t, rfl⟩
  rw [tagOf, dite_eq_left h]
  exact oneHot_injective h.choose_spec

end Conv

/-! ### Blocks from implementations -/

theorem block_of_impl {Y W X : Type*} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    [Fintype X] [DecidableEq X] {E : Enc Y W} {M : Matrix (St W) (St W) ℂ} {G : Matrix Y Y ℂ}
    {ε : ℝ} (h : Impl E M G ε) (port : X → Y) (hport : Function.Injective port) :
    ‖(Matrix.of fun x' x => M (E.enc (port x')) (E.enc (port x))) -
      Matrix.of fun x' x => G (port x') (port x)‖ ≤ ε := by
  have hP : (basisEmb port : Matrix Y X ℂ)ᴴ * basisEmb port = 1 := basisEmb_isometry hport
  have e1 : (Matrix.of fun x' x => M (E.enc (port x')) (E.enc (port x))) =
      (basisEmb port)ᴴ * (E.embᴴ * M * E.emb) * basisEmb port := by
    rw [← basisEmb_compress (fun x => E.enc (port x)) (fun x => E.enc (port x)) M,
      ← basisEmb_mul_basisEmb E.enc port, Enc.emb, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have e2 : (Matrix.of fun x' x => G (port x') (port x)) = (basisEmb port)ᴴ * G * basisEmb port :=
    (basisEmb_compress port port G).symm
  have e3 : E.embᴴ * M * E.emb - G = E.embᴴ * (M * E.emb - E.emb * G) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, E.emb_isometry, Matrix.one_mul,
      Matrix.mul_assoc]
  rw [e1, e2, ← Matrix.sub_mul, ← Matrix.mul_sub, e3]
  have hn1 : ‖(basisEmb port : Matrix Y X ℂ)ᴴ‖ ≤ 1 := by
    rw [norm_conjTranspose']; exact norm_le_one_of_isometry hP
  have hn2 : ‖(basisEmb port : Matrix Y X ℂ)‖ ≤ 1 := norm_le_one_of_isometry hP
  have hn3 : ‖E.embᴴ‖ ≤ 1 := by rw [norm_conjTranspose']; exact norm_le_one_of_isometry E.emb_isometry
  have hI : ‖M * E.emb - E.emb * G‖ ≤ ε := h
  have h0 : 0 ≤ ε := (norm_nonneg _).trans hI
  calc ‖(basisEmb port)ᴴ * (E.embᴴ * (M * E.emb - E.emb * G)) * basisEmb port‖
      ≤ ‖(basisEmb port : Matrix Y X ℂ)ᴴ‖ * (‖E.embᴴ‖ * ‖M * E.emb - E.emb * G‖) *
          ‖(basisEmb port : Matrix Y X ℂ)‖ := by
        refine (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le' _ _)
          (norm_nonneg _))
    _ ≤ 1 * (1 * ε) * 1 := by
        refine mul_le_mul ?_ hn2 (norm_nonneg _) (by positivity)
        refine mul_le_mul hn1 ?_ (by positivity) zero_le_one
        exact mul_le_mul hn3 hI (norm_nonneg _) zero_le_one
    _ = ε := by ring

/-! ### Equal-register synthesis -/

/-- **Equal-register synthesis in elementary gates** (queries and accuracy). For every `n`, `p` and rotation
words `wd` within `η` there is one elementary circuit `ops` (gates `H`, `T`, `T†`, `CNOT` and
Boolean queries) on the wires `CW Wr K A`, an injection `cl` of the data into its clean basis
states, and a map `F` from supplied matrices to Boolean functions of the query address, such that
the circuit makes `26 J + 106 ≤ 4680 n + 106` queries and, for every unitary `U` on `n` qubits and
every `U'` with entries within `2^{-800(n+p+1)}` of those of `U`, its block on the data codes with
the oracle `F U'` is within `2^{-(p+1)}/8 + εE n p η` of `U`. The circuit does not depend on `U`. -/
theorem thm11_elementary (n p : ℕ) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr A : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (_ : Fintype A) (_ : DecidableEq A)
      (K : ℕ) (ops : List (EOp Unit 1 (CW Wr K A))) (cl : Fin (2 ^ n) → St (CW Wr K A))
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → (Fin K → ZMod 2) × (St A × St Wr) → ZMod 2),
      Function.Injective cl ∧ EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr K A) ≤ widthE n p ∧ EOps.gates ops ≤ gatesE n p Lw ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (∀ i j, ‖U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun u' u => EOps.eval (qWord (F U')) ops (cl u') (cl u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  obtain ⟨V, R, RW, WR, WP, iV, jV, nV, eV, iR, jR, nR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀,
    a₀, c, wdT, NE, ci, e, hcard, -, hcU, -, hcq, hcb, -, -, hce, hnR, hnP, hg⟩ :=
    levelSpecE_top n p hwd hwL
  have hcE : Enum.card V = 2 ^ n := by rw [enum_card_eq, hcard]
  set eqN : Fin (2 ^ n) ≃ V := (Enum.equiv.trans (finCongr hcE)).symm with heqN
  set port : Fin (2 ^ n) → R := fun u => idxEq.symm (Sum.inl (eqN u), rw₀) with hport
  have hportI : Function.Injective port := fun u u' h => by
    have := idxEq.symm.injective h
    simp only [Prod.mk.injEq, Sum.inl.injEq, and_true] at this
    exact eqN.injective this
  set E' := ((NE.addClean WP).E.clean : Enc R (CW (WR ⊕ WP) ((ppT n p).K₁ + (ppT n p).KW)
    (Fin (Prm.J n + 1) × Fin 8))) with hE'
  set g : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → St (Fin (Prm.J n + 1) × Fin 8) × St (WR ⊕ WP) →
      Fin ((ppT n p).K₁ + (ppT n p).KW) → ZMod 2 :=
    fun U' ax => wdT (U'.submatrix eqN.symm eqN.symm) (tagOf ax.1) ((NE.addClean WP).E.dec ax.2)
    with hg
  refine ⟨WR ⊕ WP, Fin (Prm.J n + 1) × Fin 8, inferInstance, inferInstance, inferInstance,
    inferInstance,
    (ppT n p).K₁ + (ppT n p).KW, ecompile convT e,
    fun u => E'.enc (port u), fun U' => wordFn (g U'),
    fun u u' h => hportI (E'.enc_injective h), ?_, (Prm.ok n p).hJ, ?_, ?_, fun U U' hU' => ?_⟩
  · rw [looks_ecompile, hce.looks_eq, hcq]
  · simp only [CW, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    unfold widthE
    omega
  · have h := gates_ecompile_le (conv := convT (W := WR ⊕ WP)
      (K := (ppT n p).K₁ + (ppT n p).KW) (T := Fin (Prm.J n + 1) × Fin 8)) (c := 1)
      (fun t => by simp [convT]) e
    rw [hce.looks_eq, hcq] at h
    unfold gatesE
    omega
  have hI := ecompile_impl hce hcU (conv := convT (W := WR ⊕ WP)
    (K := (ppT n p).K₁ + (ppT n p).KW)) (fun t => convT_spec t)
    (g U') (wdT (U'.submatrix eqN.symm eqN.symm)) (fun t y => by
      show wdT _ (tagOf (oneHot t)) ((NE.addClean WP).E.dec ((NE.addClean WP).E.enc y)) = _
      rw [tagOf_oneHot, (NE.addClean WP).E.dec_enc])
  have hb1 := block_of_impl hI port hportI
  set UV : Matrix V V ℂ := (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix eqN.symm eqN.symm
  have hUV : UV ∈ unitaryGroup V ℂ := WCirc.submatrix_equiv_mem_unitaryGroup U.2 eqN.symm
  have hUe : ‖U'.submatrix eqN.symm eqN.symm - UV‖ ≤ (1 / 2 : ℝ) ^ (799 * (n + p + 1)) := by
    have e1 : U'.submatrix eqN.symm eqN.symm - UV =
        (U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix eqN.symm eqN.symm := by
      ext a b; simp [UV]
    rw [e1]
    exact (norm_submatrix_le _ eqN.symm.injective eqN.symm.injective).trans
      (entry_tol fun i j => by rw [Matrix.sub_apply]; exact hU' i j)
  have hb2 := hcb UV hUV _ hUe
  have e2 : (Matrix.of fun u' u =>
      c.evalW (wdT (U'.submatrix eqN.symm eqN.symm)) (port u') (port u)) -
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      ((Matrix.of fun a a' => c.evalW (wdT (U'.submatrix eqN.symm eqN.symm))
        (idxEq.symm (Sum.inl a, rw₀)) (idxEq.symm (Sum.inl a', rw₀))) - UV).submatrix eqN eqN := by
    ext u' u; simp [UV, port]
  have hb3 : ‖(Matrix.of fun u' u =>
      c.evalW (wdT (U'.submatrix eqN.symm eqN.symm)) (port u') (port u)) -
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ (p + 1) / 8 := by
    rw [e2]; exact (norm_submatrix_le _ eqN.injective eqN.injective).trans hb2
  calc ‖(Matrix.of fun u' u => EOps.eval (qWord (wordFn (g U'))) (ecompile convT e)
        (E'.enc (port u')) (E'.enc (port u))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖
      ≤ ‖(Matrix.of fun u' u => EOps.eval (qWord (wordFn (g U'))) (ecompile convT e)
          (E'.enc (port u')) (E'.enc (port u))) - Matrix.of fun u' u =>
            c.evalW (wdT (U'.submatrix eqN.symm eqN.symm)) (port u') (port u)‖ +
        ‖(Matrix.of fun u' u => c.evalW (wdT (U'.submatrix eqN.symm eqN.symm)) (port u')
          (port u)) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ εE n p η + (1 / 2 : ℝ) ^ (p + 1) / 8 := add_le_add hb1 hb3
    _ = (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := add_comm _ _

/-! ### The elementary error -/

section ErrBound

variable (n p : ℕ)

/-- The coefficient of the rotation precision in the elementary error. -/
noncomputable def CηE : ℝ :=
  53 * (6 * ((ppT n p).b : ℝ) + 2 * (ppT n p).bB + 2 * ((Prm.d₀ n - 1 : ℕ) : ℝ) + 2) +
    Prm.J n * (36 * ((Prm.L n p : ℝ) + 1) * (Prm.KM n p : ℝ) ^ 2 +
      12 * (6 * ((ppT n p).b : ℝ) + 2 * (ppT n p).bB))

/-- The part of the elementary error from the stored flag angles. -/
noncomputable def CbE : ℝ :=
  (53 + 12 * (Prm.J n : ℝ)) * (3 / 2 * ((Real.pi + 1 / 8) / 2 ^ (ppT n p).b))

theorem CηE_nonneg : 0 ≤ CηE n p := by unfold CηE; positivity

theorem εE_le {η : ℝ} (hη : 0 ≤ η) : εE n p η ≤ η * CηE n p + CbE n p := by
  rw [εE, tErr_eq, tUnErr, pErrS, CηE, CbE]
  have hq := qftErr_le hη (Prm.KM n p)
  have h1 : (Prm.J n : ℝ) * (18 * (((Prm.L n p : ℕ) : ℝ) + 1) * qftErr η (Prm.KM n p)) ≤
      (Prm.J n : ℝ) * (18 * (((Prm.L n p : ℕ) : ℝ) + 1) * (2 * η * (Prm.KM n p : ℝ) ^ 2)) := by
    gcongr
  push_cast
  nlinarith [h1]

/-- **The stored-angle part of the elementary error is below `2^{-(p+1)}/16`.** -/
theorem CbE_le : CbE n p ≤ (1 / 2 : ℝ) ^ (p + 1) / 16 := by
  have hb : (ppT n p).b = (p + 1) + (Prm.cJ n + 98) := by
    show Prm.bF n p = _
    simp only [Prm.bF, Prm.D]; omega
  have hJ : ((Prm.J n : ℕ) : ℝ) + 1 ≤ 2 ^ Prm.cJ n := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (Prm.J n + 1)
    exact_mod_cast this
  have hπ : Real.pi + 1 / 8 ≤ 5 := by have := Real.pi_lt_four; linarith
  have hπ0 : 0 ≤ Real.pi + 1 / 8 := by have := Real.pi_pos; linarith
  set A : ℝ := 2 ^ (p + 1) with hA
  set B : ℝ := 2 ^ Prm.cJ n with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hJ0 : (0 : ℝ) ≤ Prm.J n := by positivity
  have h2b : (2 : ℝ) ^ (ppT n p).b = A * (B * 2 ^ 98) := by
    rw [hb, hA, hB, ← pow_add, ← pow_add]
  have hhalf : (1 / 2 : ℝ) ^ (p + 1) = 1 / A := by rw [hA, _root_.one_div_pow]
  rw [CbE, h2b, hhalf, div_div, le_div_iff₀ (by positivity)]
  have e : (53 + 12 * (Prm.J n : ℝ)) * (3 / 2 * ((Real.pi + 1 / 8) / (A * (B * 2 ^ 98)))) *
      (A * 16) = (53 + 12 * (Prm.J n : ℝ)) * (3 / 2 * (Real.pi + 1 / 8)) * 16 / (B * 2 ^ 98) := by
    field_simp
  rw [e, div_le_one (by positivity)]
  have h1 : 53 + 12 * (Prm.J n : ℝ) ≤ 65 * B := by linarith
  have h2 : 3 / 2 * (Real.pi + 1 / 8) ≤ 15 / 2 := by linarith
  calc (53 + 12 * (Prm.J n : ℝ)) * (3 / 2 * (Real.pi + 1 / 8)) * 16
      ≤ 65 * B * (15 / 2) * 16 := by
        gcongr
    _ ≤ B * 2 ^ 98 := by nlinarith

/-- The rotation precision of the equal-register construction. -/
noncomputable def ηE : ℝ := (1 / 2 : ℝ) ^ (p + 1) / (16 * (CηE n p + 1))

theorem ηE_pos : 0 < ηE n p := by
  have := CηE_nonneg n p; unfold ηE; positivity

theorem ηE_le_one : ηE n p ≤ 1 := by
  have h0 := CηE_nonneg n p
  unfold ηE
  rw [div_le_one (by positivity)]
  have : (1 / 2 : ℝ) ^ (p + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

/-- **At the rotation precision `ηE`, the elementary error is at most `2^{-(p+1)}/8`.** -/
theorem εE_ηE : εE n p (ηE n p) ≤ (1 / 2 : ℝ) ^ (p + 1) / 8 := by
  have h0 := CηE_nonneg n p
  refine (εE_le n p (ηE_pos n p).le).trans ?_
  have h1 : ηE n p * CηE n p ≤ (1 / 2 : ℝ) ^ (p + 1) / 16 := by
    unfold ηE
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (p + 1) := by positivity
    nlinarith
  have h2 := CbE_le n p
  linarith

end ErrBound

end Elem

end LinearQuerySynthesis
