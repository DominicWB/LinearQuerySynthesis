import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9h.WordA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9g.PrepA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9g.StageA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9g.TermA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA

/-!
* `stdPrepS_congrG`, `termCX_congrG`, `tPortMX_congrG`, `stageCL_congrG`: the circuits of two
 `PrepFamX` with the same gates agree;
* `termCX_boundRA_W`, `stageCL_boundRA_W`: the bounds at the circuits of `IvB.famXW`, with the
 words `termWordRXA`, `stageWordRXA` of `CoefA.cwA`; errors `L₂₆ (ν + ε_U + ε_Φ + θ)` and
 `α' + 16 (4^{-L} + η + 8 (ε_U + ε_Φ + θ))`, the hypotheses of the forms.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix PrepX Exec CoefA

section Congr

variable {T : Type*} {KW Q B : ℕ} [NeZero Q] [NeZero B] {F : Type*} [Fintype F] [DecidableEq F]
  {P P' : PrepFamX KW Q B F}

/-- **The preparation reads only the gates of the family.** -/
theorem stdPrepS_congrG {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {K₁ : ℕ} (h1 : P.had = P'.had)
    (h2 : P.famU = P'.famU) (h3 : P.famΦ = P'.famΦ) (h4 : P.lF = P'.lF)
    (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    stdPrepS P code t₁ t₂ = stdPrepS P' code t₁ t₂ := by
  simp only [stdPrepS, h1, h2, h3, h4]

/-- **The terminal data port reads only the clean flag value.** -/
theorem tPortMX_congrG {d L K₁ : ℕ} [NeZero d] (h5 : P.f₀ = P'.f₀) :
    tPortMX (d := d) (L := L) (K₁ := K₁) P = tPortMX P' := by
  simp only [tPortMX, h5]

/-- **The terminal circuit reads only the gates of the family.** -/
theorem termCX_congrG {d L K₁ : ℕ} [NeZero d] (h1 : P.had = P'.had) (h2 : P.famU = P'.famU)
    (h3 : P.famΦ = P'.famΦ) (h4 : P.lF = P'.lF) (h5 : P.f₀ = P'.f₀) (t₁ t₂ : T) (k : ℕ) :
    termCX (d := d) (L := L) (K₁ := K₁) P t₁ t₂ k = termCX P' t₁ t₂ k := by
  have hu : unampTX (d := d) (L := L) (K₁ := K₁) P t₁ t₂ = unampTX P' t₁ t₂ := by
    simp only [unampTX, stdPrepS_congrG h1 h2 h3 h4]
  have hp := tPortMX_congrG (d := d) (L := L) (K₁ := K₁) h5
  induction k with
  | zero => exact hu
  | succ k ih => simp only [termCX, ih, hu, hp]

/-- **The stage with local reflections reads only the gates of the family.** -/
theorem stageCL_congrG {L nR s K₁ : ℕ} {κ CW CWr : Type*} [Fintype κ] [DecidableEq κ] [Fintype CW]
    [DecidableEq CW] (h1 : P.had = P'.had) (h2 : P.famU = P'.famU) (h3 : P.famΦ = P'.famΦ)
    (h4 : P.lF = P'.lF) (h5 : P.f₀ = P'.f₀) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) (tg : Fin 8 → T) (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (child : WCirc T (K₁ + KW) CW) :
    stageCL (nR := nR) (s := s) P codeC codeR codeP tg a₀ idxEq child =
      stageCL P' codeC codeR codeP tg a₀ idxEq child := by
  simp only [stageCL, unampInCX, unampOutCX, colPrepCX, rowPrepCX, stdPrepS_congrG h1 h2 h3 h4, h5]

end Congr

/-- Auxiliary specification `termCX_boundRA_W`. -/
theorem termCX_boundRA_W {q Kh r β : ℕ} (hKh : flagH (2 ^ q) < 2 ^ Kh) {T : Type*} [DecidableEq T]
    {d L K₁ : ℕ} [NeZero d] (hd1 : 1 ≤ d) (hd : d < 256) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)} {ta : Fin d ⊕ Fin L → Fin d ⊕ Unit → QC}
    (hv : ∀ j, (rt (Sum.inl j)).Valid (2 ^ q) (2 ^ β)) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp (2 ^ q) (2 ^ β) (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤
      ν ^ 2)
    {θ : ℝ} (hp : ∀ j, AmpOK (2 ^ β) (rt (Sum.inl j)) (ta (Sum.inl j)) θ)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMX (d := d) (L := L) (K₁ := K₁) (IvB.famXW q Kh r β hKh))ᴴ *
        (termCX (IvB.famXW q Kh r β hKh) t₁ t₂ 26).evalW
          (termWordRXA (CoefA.cwA q Kh r β) rt ta t₁ t₂) *
        tPortMX (d := d) (L := L) (K₁ := K₁) (IvB.famXW q Kh r β hKh) - U‖ ≤
      ampLip 26 * (ν + ((IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ + θ)) := by
  have h := termCX_boundRA (CoefA.famXA q Kh r β hKh) (T := T) (L := L) (K₁ := K₁) hd1 hd hU hKT
    hv hν hacc hp ht
  rw [termCX_congrG (P := (CoefA.famXA q Kh r β hKh).toX) (P' := IvB.famXW q Kh r β hKh)
      rfl rfl rfl rfl rfl,
    tPortMX_congrG (P := (CoefA.famXA q Kh r β hKh).toX) (P' := IvB.famXW q Kh r β hKh) rfl] at h
  exact h

/-- Auxiliary specification `stageCL_boundRA_W`. -/
theorem stageCL_boundRA_W {q Kh r β : ℕ} (hKh : flagH (2 ^ q) < 2 ^ Kh)
    {T : Type*} [DecidableEq T] {L nR s K₁ : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2]
    {K : Code 𝔽 s nR} {κ CW CWr : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ]
    [Fintype CW] [DecidableEq CW] (hK : K.Valid)
    (hL1 : 1 ≤ L) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    {rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    {amIn amOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → (Fin (L + 1) × κ) ⊕ Unit → QC}
    {rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)}
    (hvIn : ∀ x z, (rcIn (Sum.inl x) z).Valid (2 ^ q) (2 ^ β))
    (hvOut : ∀ x z, (rcOut (Sum.inl x) z).Valid (2 ^ q) (2 ^ β))
    (hvR : ∀ t, (rr t).Valid (2 ^ q) (2 ^ β))
    (haIn : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp (2 ^ q) (2 ^ β) (rcIn (Sum.inl x) z) (Sum.inl ma) - colVec K V x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haOut : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp (2 ^ q) (2 ^ β) (rcOut (Sum.inl x) z) (Sum.inl ma) - colVec K Vᴴ x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haR : ∀ t, ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (rr t) y - rowState (s := s) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    {θ : ℝ}
    (hpIn : ∀ x z, AmpOK (2 ^ β) (rcIn (Sum.inl x) z) (amIn (Sum.inl x) z) θ)
    (hpOut : ∀ x z, AmpOK (2 ^ β) (rcOut (Sum.inl x) z) (amOut (Sum.inl x) z) θ)
    (hpR : ∀ t, AmpOK (2 ^ β) (rr t) (fun _ => 0) θ)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + CoefW.KW q Kh r β) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + CoefW.KW q Kh r β) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (binPhase K.coord K.α z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := CoefW.KW q Kh r β) (Q := 2 ^ q)
        (IvB.famXW q Kh r β hKh).f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCL (nR := nR) (s := s) (IvB.famXW q Kh r β hKh) (codeCol a₀) (codeRow a₀) codePerm
          tg a₀ idxEq child).evalW
          (stageWordRXA (CoefA.cwA q Kh r β) tg a₀ rcIn rcOut amIn amOut rr π Gch) *
        portInX (IvB.famXW q Kh r β hKh).f₀ a₀ idxEq cwr₀ -
        permMat π * V‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * ((IvB.famXW q Kh r β hKh).εU +
        (IvB.famXW q Kh r β hKh).εΦ + θ))) := by
  have h := stageCL_boundRA (CoefA.famXA q Kh r β hKh) hK hL1 hV hD hη hKC hKR hvIn hvOut hvR
    haIn haOut haR hpIn hpOut hpR htg a₀ idxEq cwr₀ hchU hchT Gch hα' hch π
  rw [stageCL_congrG (P := (CoefA.famXA q Kh r β hKh).toX) (P' := IvB.famXW q Kh r β hKh)
    rfl rfl rfl rfl rfl] at h
  exact h

end Bin

end Refined

end LinearQuerySynthesis
