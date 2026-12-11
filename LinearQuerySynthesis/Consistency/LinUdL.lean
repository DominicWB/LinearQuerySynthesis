import LinearQuerySynthesis.Consistency.LinDgL
import LinearQuerySynthesis.Refined.PrepGW4

/-! # Corollary D.2: the gate ctrl U-dagger of Lemma D.1 with a linear number of wires -/

/-!
`Elem.udG_impl` (`Elem/DenseU3.lean`) implements `ctrl U†` by the circuit
`(A, R₁, A†, -R₀, A, X_f)†` with `A = (Hadamards on the low bits) · (flag rotation)`. Its
Hadamards use the mask flip `xorC` (`48 · 2^{Kh}`-free but `6 (Kh + 3)² q (6 Kh + 17)` work
wires), its reflection `nC` a Bennett circuit with `6 (q + 4)² (3q + 7)` work wires and its flag
rotation `dgC` `6 (3 K₂ + 4)² (…)` work wires. Here every gadget has `O(K₂)` wires:

`crLG_impl_of`, `aLG_impl`, `uLG_impl`, `udLG_impl` are the proofs of `Elem.crG_impl`, `aG_impl`,
`uG_impl`, `udG_impl` with the three gadgets as parameters. All gadgets share ONE pool
`Fin (320 K₂)` (each embedded into it; they run one after the other and leave it clean).

Manuscript: proof of Lemma D.1 in Appendix D.3 ("Erasing the interval offset")
and its workspace estimate ("The comparison, subtraction, variable Hadamards and reflections about all-zero
register states require at most a number of temporary work qubits linear in their register
lengths").
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC Refined LX

open _root_.LinearQuerySynthesis.Dense Exec

/-! ### Two parameter bounds -/

section Params

variable {D e : ℕ}

/-- `2^{Kh} ≤ 2q`, `Kh = ⌈log₂(q + 1)⌉`. -/
theorem two_pow_Kh_le_two_q : 2 ^ Kh D e ≤ 2 * q D e := by
  have h1 := two_pow_Kh_pred_le (D := D) (e := e)
  have hpos : 0 < Kh D e := by
    show 0 < Nat.clog 2 (q D e + 1)
    exact Nat.clog_pos (by norm_num) (by unfold q; omega)
  obtain ⟨k, hk⟩ : ∃ k, Kh D e = k + 1 := ⟨Kh D e - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel] at h1
  rw [hk, pow_succ]
  omega

theorem two_q_le_K₂ : 2 * q D e + 2 ≤ K₂ D e := by unfold K₂; omega

end Params

/-! ### Embedding an ancilla type into a pool of at least its size -/

/-- An embedding of a finite type into `Fin n`, `n` at least its cardinality. -/
noncomputable def embFin {A : Type*} [Fintype A] {n : ℕ} (h : Fintype.card A ≤ n) : A ↪ Fin n :=
  (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb h)

/-! ### `-R₀` with a linear number of wires: the zero test of one word -/

section NL

variable (D e : ℕ) [NeZero D]

/-- The work wires of the linear reflection. -/
def nLG : ℕ := 2 + 13 * (q D e + 1 + 2)

/-- **The ancillas of the linear reflection**: two padding wires, the work wires, the phase
target. -/
abbrev NLA := (Fin 1 × Fin (q D e + 1 + 2 - (q D e + 1))) ⊕ (Fin (nLG D e) ⊕ Unit)

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The offset bits, then the flag, as the `q + 1` data bits of one word. -/
def nLIn1 : Fin (1 * (q D e + 1)) ↪ DgW D e ⊕ P :=
  ⟨fun d => n0In D e ⟨d, by have := d.2; omega⟩, fun a b h => by
    have := (n0In D e).injective h
    ext; simpa using congrArg Fin.val this⟩

variable (pa : NLA D e ↪ P)

/-- **The negated reflection `-R₀` with a linear number of wires**: the phase of
`[V + 2^q f ≠ 0]`. -/
noncomputable def nLC : ECirc (DgW D e ⊕ P) :=
  lwordPhaseC (q D e + 1 + 2) (q D e + 1) (n := 1) (nLIn1 D e)
    (fun p => Sum.inr (pa (Sum.inl p))) (fun g => Sum.inr (pa (Sum.inr (Sum.inl g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ())))) (Sum.inr (pa (Sum.inr (Sum.inr ()))))
    (PrepGW.nzProg (q D e + 1)) (1, 0)

variable {D e}

omit [NeZero D] in
/-- **`13 q + 44` ancillas.** -/
theorem card_NLA : Fintype.card (NLA D e) = 13 * q D e + 44 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  unfold nLG
  omega

omit [NeZero D] in
/-- **At most `1976 q + 6274` gates.** -/
theorem length_nLC_le : (nLC D e pa).length ≤ 1976 * q D e + 6274 := by
  have h := length_lwordPhaseC_le (q D e + 1 + 2) (q D e + 1) (n := 1) (nLIn1 D e (P := P))
    (fun p => Sum.inr (pa (Sum.inl p))) (fun g => Sum.inr (pa (Sum.inr (Sum.inl g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ())))) (Sum.inr (pa (Sum.inr (Sum.inr ()))))
    (PrepGW.nzProg (q D e + 1)) (1, 0)
  rw [PrepGW.lletsCost_nzProg] at h
  refine h.trans ?_
  omega

omit [DecidableEq P] in
theorem nL_val (y : RegG D e) (i : Fin (q D e + 1)) :
    (dgEnc D e P).enc y (n0In D e i) =
      if h : (i : ℕ) < q D e then natBits (q D e) y.2.1.val ⟨i, h⟩ else bz y.2.2 := by
  show (dgEnc D e P).enc y (n0InF D e i) = _
  unfold n0InF
  by_cases h : (i : ℕ) < q D e
  · rw [dite_eq_left h, dite_eq_left h]; rfl
  · rw [dite_eq_right h, dite_eq_right h]
    exact dg_flag_bz y 0

variable (D e) in
/-- The value of `-R₀`: `0` on the clean offset and flag. -/
noncomputable def fN (y : RegG D e) : ZMod 2 := if y.2 = ((0 : Fin (Qn D e)), false) then 0 else 1

omit [DecidableEq P] in
/-- **The zero test computes the bit of `-R₀`.** -/
theorem nL_progBits (y : RegG D e) :
    LProgBits (q D e + 1 + 2) (PrepGW.nzProg (q D e + 1)) (fun _ : Fin 1 => (1, 0))
      (fun i => (dgEnc D e P).enc y (nLIn1 D e i)) (fun _ => fN D e y) := by
  obtain ⟨b, hb⟩ : ∃ b, (fun i => (dgEnc D e P).enc y (n0In D e i)) = b := ⟨_, rfl⟩
  have hv' : ∀ j : Fin (q D e + 1), b j =
      if h : (j : ℕ) < q D e then natBits (q D e) y.2.1.val ⟨j, h⟩ else bz y.2.2 :=
    fun j => by rw [← hb]; exact nL_val y j
  have hb1 : (fun i => (dgEnc D e P).enc y (nLIn1 D e i)) =
      fun d : Fin (1 * (q D e + 1)) => b ⟨d, by have := d.2; omega⟩ := by rw [← hb]; rfl
  rw [hb1]
  have key : (∀ j : Fin (1 * (q D e + 1)), b ⟨j, by have := j.2; omega⟩ = 0) ↔
      y.2 = ((0 : Fin (Qn D e)), false) := by
    constructor
    · intro h0
      have hoff : y.2.1 = 0 := by
        have : ∀ j : Fin (q D e), natBits (q D e) y.2.1.val j = 0 := fun j => by
          have := h0 ⟨j, by have := j.2; omega⟩
          rwa [hv', dite_eq_left (by simp)] at this
        exact Fin.ext ((PrepGW.natBits_eq_zero_iff y.2.1.2).1 this)
      have ht : y.2.2 = false := by
        have := h0 ⟨q D e, by omega⟩
        rw [hv', dite_eq_right (by simp)] at this
        exact (PrepGW.bz_eq_zero_iff _).1 this
      exact Prod.ext hoff ht
    · intro h j
      have hoff : y.2.1 = 0 := congrArg Prod.fst h
      have ht : y.2.2 = false := congrArg Prod.snd h
      rw [hv']
      split_ifs with h1
      · rw [hoff]; apply ZMod.val_injective; rw [natBits_apply]; simp
      · rw [ht]; rfl
  refine PrepGW.LProgBits_of_eq (PrepGW.nzProg_bits _) (funext fun _ => ?_)
  rw [fN]
  by_cases hc : y.2 = ((0 : Fin (Qn D e)), false)
  · rw [ite_eq_left ((PrepGW.wordsZ_one_eq_zero_iff _).2 (key.2 hc)), ite_eq_left hc]
  · rw [ite_eq_right (fun h' => hc (key.1 ((PrepGW.wordsZ_one_eq_zero_iff _).1 h'))),
      ite_eq_right hc]

/-- **`-R₀` about the clean offset and flag, exactly, with `13 q + 44` ancillas.** -/
theorem nLG_impl : Impl (dgEnc D e P) (ECirc.eval (nLC D e pa)) (GN D e) 0 := by
  have hGN : GN D e = diagonal fun y : RegG D e => sgn (fN D e y) := rfl
  rw [hGN]
  have hl : ∀ i : Fin (1 * (q D e + 1)), ∃ g, nLIn1 D e (P := P) i = Sum.inl g := fun i => by
    show ∃ g, n0InF D e _ = _
    unfold n0InF
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  refine Impl.of_lwordPhase ((0, (0, (0, 0))), (0, false)) (by omega) ?_ ?_
    (PrepGW.nzProg_ok _) ?_ (fun y p => dg_pool y _) (fun y g => dg_pool y _)
    (fun y => dg_pool y _) (fN D e) (fun y => nL_progBits y)
  · rintro (i | p | g) (i' | p' | g') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    all_goals first
      | rw [(nLIn1 D e).injective h]
      | (obtain ⟨w, hw⟩ := hl i; rw [hw] at h; exact absurd h (by simp))
      | (obtain ⟨w, hw⟩ := hl i'; rw [hw] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  · rintro (i | p | g) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · obtain ⟨w, hw⟩ := hl i; rw [hw] at h; exact absurd h (by simp)
    · have := pa.injective (Sum.inr_injective h); simp at this
    · have := pa.injective (Sum.inr_injective h); simp at this
  · rw [PrepGW.lletsCost_nzProg]; unfold nLG; omega

end NL

/-! ### The interval unitary from three gadgets (the proofs of `crG_impl` … `udG_impl`) -/

section Comp

variable {D e : ℕ} [NeZero D] {P : Type*} [Fintype P] [DecidableEq P]

/-- The controlled flag rotation from a circuit `cD` of the diagonal: `(S H)†` on the flag, `cD`,
`S H` on the flag (`Elem.crC` with `dgC` replaced by `cD`). -/
noncomputable def crLCOf (cD : ECirc (DgW D e ⊕ P)) : ECirc (DgW D e ⊕ P) :=
  (onWs (fun _ : Fin 1 => owAdj wWord)).map (flagW D e) ++ cD ++
    (onWs (fun _ : Fin 1 => wWord)).map (flagW D e)

/-- The attenuated preparation: the Hadamards `cH`, then a circuit `cC` of the controlled flag
rotation (`Elem.aC`). -/
noncomputable def aLC (cH cC : ECirc (DgW D e ⊕ P)) : ECirc (DgW D e ⊕ P) := cH ++ cC

/-- **The interval unitary `U`** from the gadgets: `A`, `R₁`, `A†`, `-R₀` (`cN`), `A`, the flag
flip (`Elem.uC`). -/
noncomputable def uLC (cH cC cN : ECirc (DgW D e ⊕ P)) : ECirc (DgW D e ⊕ P) :=
  aLC cH cC ++ zW (flagW D e (P := P) 0) ++ (aLC cH cC).adj ++ cN ++ aLC cH cC ++
    xW (flagW D e (P := P) 0)

variable {cH cC cD cN : ECirc (DgW D e ⊕ P)} {ε : ℝ}

/-- `Elem.crG_impl` for any circuit of the diagonal. -/
theorem crLG_impl_of (hD : Impl (dgEnc D e P) cD.eval (GDg D e) ε) :
    Impl (dgEnc D e P) (crLCOf cD).eval (GCr D e) ε := by
  have h1 := flagC_impl (D := D) (e := e) (P := P) (owAdj wWord)
  have h3 := flagC_impl (D := D) (e := e) (P := P) wWord
  have h12 := Impl.append h1 hD (norm_le_one_of_mem_unitaryGroup (kron_flag_mem (tpow_word_mem _)))
  have h123 := Impl.append h12 h3 (norm_le_one_of_mem_unitaryGroup (Submonoid.mul_mem _ GDg_mem
    (kron_flag_mem (tpow_word_mem _))))
  unfold crLCOf
  rw [GCr_eq, Matrix.mul_assoc]
  exact h123.mono (le_of_eq (by ring))

/-- `Elem.aG_impl` for any circuits of the Hadamards and of the controlled flag rotation. -/
theorem aLG_impl (hH : Impl (dgEnc D e P) cH.eval (GHh D e) 0)
    (hC : Impl (dgEnc D e P) cC.eval (GCr D e) ε) :
    Impl (dgEnc D e P) (aLC cH cC).eval (GA D e) ε := by
  have h := Impl.append hH hC (norm_le_one_of_mem_unitaryGroup GHh_mem)
  unfold aLC
  rw [GA_eq]
  exact h.mono (le_of_eq (by ring))

/-- `Elem.uG_impl` for any circuits of the three gadgets: `ctrl U` within `3ε`. -/
theorem uLG_impl (hH : Impl (dgEnc D e P) cH.eval (GHh D e) 0)
    (hC : Impl (dgEnc D e P) cC.eval (GCr D e) ε) (hN : Impl (dgEnc D e P) cN.eval (GN D e) 0) :
    Impl (dgEnc D e P) (uLC cH cC cN).eval (ctrl fun c : DCtl D e => recU D e c.2.2.1)
      (3 * ε) := by
  have hA := aLG_impl hH hC
  have hAd := Impl.adj_circ hA GA_mem
  have hAm := norm_le_one_of_mem_unitaryGroup (GA_mem (D := D) (e := e))
  have hm1 : GR₁ D e * GA D e ∈ unitaryGroup _ ℂ := Submonoid.mul_mem _ GR₁_mem GA_mem
  have hAs : (GA D e)ᴴ ∈ unitaryGroup _ ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem GA_mem
  have hm2 : (GA D e)ᴴ * (GR₁ D e * GA D e) ∈ unitaryGroup _ ℂ := Submonoid.mul_mem _ hAs hm1
  have hm3 : GN D e * ((GA D e)ᴴ * (GR₁ D e * GA D e)) ∈ unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ GN_mem hm2
  have hm4 : GA D e * (GN D e * ((GA D e)ᴴ * (GR₁ D e * GA D e))) ∈ unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ GA_mem hm3
  have h1 := Impl.append hA (r1G_impl (D := D) (e := e) (P := P)) hAm
  have h2 := Impl.append h1 hAd (norm_le_one_of_mem_unitaryGroup hm1)
  have h3 := Impl.append h2 hN (norm_le_one_of_mem_unitaryGroup hm2)
  have h4 := Impl.append h3 hA (norm_le_one_of_mem_unitaryGroup hm3)
  have h5 := Impl.append h4 (xfG_impl (D := D) (e := e) (P := P))
    (norm_le_one_of_mem_unitaryGroup hm4)
  have hU : ctrl (fun c : DCtl D e => recU D e c.2.2.1) =
      permMat (flipY D e) * (GA D e * (GN D e * ((GA D e)ᴴ * (GR₁ D e * GA D e)))) := by
    rw [ctrl_recU_eq]
    simp only [Matrix.mul_assoc]
  unfold uLC
  rw [hU]
  exact h5.mono (le_of_eq (by ring))

/-- `Elem.udG_impl` for any circuits of the three gadgets: `ctrl U†` within `3ε`. -/
theorem udLG_impl (hH : Impl (dgEnc D e P) cH.eval (GHh D e) 0)
    (hC : Impl (dgEnc D e P) cC.eval (GCr D e) ε) (hN : Impl (dgEnc D e P) cN.eval (GN D e) 0) :
    Impl (dgEnc D e P) (uLC cH cC cN).adj.eval
      (ctrl fun c : DCtl D e => (recU D e c.2.2.1)ᴴ) (3 * ε) := by
  rw [← ctrl_conjTranspose]
  exact Impl.adj_circ (uLG_impl hH hC hN) (ctrl_mem_unitaryGroup fun _ => gateU_mem _ _ _ _)

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem length_crLC : (crLCOf cD).length = cD.length + 6 := by
  unfold crLCOf
  simp only [List.length_append, length_flagWs, length_owAdj]
  have hw : wWord.length = 3 := rfl
  rw [hw]
  ring

omit [NeZero D] in
theorem length_uLC :
    (uLC cH cC cN).length = 3 * (cH.length + cC.length) + 10 + cN.length := by
  unfold uLC aLC
  simp only [List.length_append, ECirc.length_adj, length_zW, length_xW]
  ring

end Comp

/-! ### The gate `ctrl U†` of `prepG` with `320 K₂` ancillas -/

section Assembly

variable {D e : ℕ} [NeZero D]

omit [NeZero D] in
/-- **The ancillas of the linear Hadamards at `ppD`: at most `91 K₂`.** -/
theorem card_LXorA_le : Fintype.card (LHh.LXorA (ppD D e)) ≤ 91 * K₂ D e := by
  have ht := two_pow_Kh_le_two_q (D := D) (e := e)
  have hKh := Kh_le_q (D := D) (e := e)
  have hK := two_q_le_K₂ (D := D) (e := e)
  have h22 := (K₂_ge D e).1
  have e2 : LHh.lXG (ppD D e) = 5 + 48 * 2 ^ Kh D e + 78 * q D e := rfl
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [e2]
  generalize 2 ^ Kh D e = t at ht ⊢
  omega

omit [NeZero D] in
/-- **The gates of the linear Hadamards at `ppD`.** -/
theorem length_hhL_le {P : Type} [Fintype P] [DecidableEq P] (pa : LHh.LXorA (ppD D e) ↪ P) :
    (LHh.lpHhC (ppD D e) (Fin (K₁ D)) pa).length ≤ 26646 * q D e + 760 := by
  have h := LHh.length_lpHhC_le (ppD D e) (Fin (K₁ D)) pa
  have ht := two_pow_Kh_le_two_q (D := D) (e := e)
  have hKh := Kh_le_q (D := D) (e := e)
  have e1 : 8 * (ppD D e).q + 19 * (8 * LHh.lXG (ppD D e) + 5 * (((ppD D e).Kh + (ppD D e).q) * 1)) =
      8 * q D e + 19 * (8 * (5 + 48 * 2 ^ Kh D e + 78 * q D e) + 5 * ((Kh D e + q D e) * 1)) := rfl
  rw [e1] at h
  generalize 2 ^ Kh D e = t at ht h
  omega

/-- **A linear diagonal gives a linear controlled flag rotation** (`Elem.crG_impl`): six more
gates, the same ancillas. -/
theorem crLG_lin_of {ε : ℝ} {lenD Cd : ℕ} (hdg : LinGate D e (GDg D e) ε lenD Cd) :
    LinGate D e (GCr D e) ε (lenD + 6) Cd := by
  obtain ⟨A, iA, hA, h⟩ := hdg
  refine ⟨A, iA, hA, fun P _ _ pa => ?_⟩
  obtain ⟨c, hc, hi⟩ := h P pa
  exact ⟨crLCOf c, by rw [length_crLC]; omega, crLG_impl_of hi⟩

/-- **`ctrl U†` with a linear number of wires, from ANY linear controlled flag rotation**: a `LinGate` of `GCr` with `Cd ≤ 320` and `3 lenC + 41000 K₂ ≤ 10⁶ K₂ (L + 1)` gives
the gate `ctrl U†` of `prepG` (the matrix and error of `Elem.udG_impl`) with `320 K₂` ancillas
and `10⁶ K₂ (L + 1)` gates. -/
theorem udLG_lin_of_cr {η : ℝ} {L lenC Cd : ℕ} (hCd : Cd ≤ 320)
    (hlen : 3 * lenC + 41000 * K₂ D e ≤ 1000000 * K₂ D e * (L + 1))
    (hcr : LinGate D e (GCr D e) (2 * η * bF e) lenC Cd) :
    LinGate D e (ctrl fun c : DCtl D e => (recU D e c.2.2.1)ᴴ) (6 * η * bF e)
      (1000000 * K₂ D e * (L + 1)) 320 := by
  obtain ⟨Ad, iAd, hAd, hD⟩ := hcr
  have hX := card_LXorA_le (D := D) (e := e)
  have hN := card_NLA (D := D) (e := e)
  have hK := two_q_le_K₂ (D := D) (e := e)
  have h22 := (K₂_ge D e).1
  refine ⟨Fin (320 * K₂ D e), inferInstance, by simp, fun P _ _ pa => ?_⟩
  have eD : Ad ↪ Fin (320 * K₂ D e) :=
    embFin (hAd.trans (Nat.mul_le_mul_right _ hCd))
  have eX : LHh.LXorA (ppD D e) ↪ Fin (320 * K₂ D e) := embFin (by omega)
  have eN : NLA D e ↪ Fin (320 * K₂ D e) := embFin (by omega)
  obtain ⟨cD, hcD, hiD⟩ := hD P (eD.trans pa)
  have hH : Impl (dgEnc D e P) (ECirc.eval (LHh.lpHhC (ppD D e) (Fin (K₁ D)) (eX.trans pa)))
      (GHh D e) 0 :=
    LHh.lpHh_impl (NT := NumEnc.leaf (Fin D) (K₁ D) (card_le D) (NeZero.pos D)) _ (ppD_ok D e)
  refine ⟨(uLC (LHh.lpHhC (ppD D e) (Fin (K₁ D)) (eX.trans pa)) cD (nLC D e (eN.trans pa))).adj,
    ?_, ?_⟩
  · rw [ECirc.length_adj, length_uLC]
    have h1 := length_hhL_le (D := D) (e := e) (eX.trans pa)
    have h2 := length_nLC_le (D := D) (e := e) (eN.trans pa)
    generalize 1000000 * K₂ D e * (L + 1) = M at hlen ⊢
    omega
  · have h := udLG_impl hH hiD (nLG_impl (eN.trans pa))
    exact h.mono (le_of_eq (by ring))

/-- **`ctrl U†` with a linear number of wires, from ANY linear diagonal of the flag rotation**: a `LinGate` of `GDg` with `Cd ≤ 320` and `3 lenD + 42000 K₂ ≤ 10⁶ K₂ (L + 1)`. -/
theorem udLG_lin_of {η : ℝ} {L lenD Cd : ℕ} (hCd : Cd ≤ 320)
    (hlen : 3 * lenD + 42000 * K₂ D e ≤ 1000000 * K₂ D e * (L + 1))
    (hdg : LinGate D e (GDg D e) (2 * η * bF e) lenD Cd) :
    LinGate D e (ctrl fun c : DCtl D e => (recU D e c.2.2.1)ᴴ) (6 * η * bF e)
      (1000000 * K₂ D e * (L + 1)) 320 := by
  refine udLG_lin_of_cr hCd ?_ (crLG_lin_of hdg)
  have h22 := (K₂_ge D e).1
  generalize 1000000 * K₂ D e * (L + 1) = M at hlen ⊢
  omega

/--
 **The gate `ctrl U†` of `prepG`** (the matrix and error of
`Elem.udG_impl`: flag rotation, Hadamards on the low offset bits with the mask flip, reflection
about zero), with at most `320 K₂` ancillas and `10⁶ K₂ (L + 1)` gates. Manuscript: Lemma D.1,
"Erasing the interval offset" and the workspace estimate in the proof of Lemma D.1 (Appendix D.3). Stated for the dense register
only: for general `PPar` the mask flip needs `48 · 2^{Kh}` wires, linear only when
`2^{Kh} ≤ 2 (q + 1)` (true at `ppD`, `Kh = ⌈log₂(q + 1)⌉`).
-/
theorem udLG_lin {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {L : ℕ}
    (hL : ∀ β, (wd β).length ≤ L) : LinGate D e
    (ctrl fun c : DCtl D e => (recU D e c.2.2.1)ᴴ) (6 * η * bF e)
    (1000000 * K₂ D e * (L + 1)) 320 := by
  refine udLG_lin_of (by norm_num) ?_ (dgLG_lin hwd hL)
  have h1 : K₂ D e ≤ K₂ D e * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
  have e1 : 3 * (300000 * K₂ D e * (L + 1)) = 900000 * (K₂ D e * (L + 1)) := by ring
  have e2 : 1000000 * K₂ D e * (L + 1) = 1000000 * (K₂ D e * (L + 1)) := by ring
  rw [e1, e2]
  generalize K₂ D e * (L + 1) = X at h1 ⊢
  omega

end Assembly

end Elem

end LinearQuerySynthesis
