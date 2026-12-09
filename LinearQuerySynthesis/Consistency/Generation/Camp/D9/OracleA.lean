import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA

/-!
# The amplitude companion of the evaluator and the new wire oracle

The words of the new oracle are `CoefA.cwA ρ z` for the evaluator's record `ρ` of a label and that
label's amplitude `z`: the evaluator keeps its records (`Bin.qTreeB`, unchanged, residues included
as a proof-only index), and a companion tree `qAmpB`, built by the same recursion, keeps the
amplitudes whose phases the manuscript encodes (H.4, `oracle_synthesis_10-12-26.tex:2588`, l.2675):
the terminal entries `Uq i j` (`Exec.termRecsQ`: residue `angleIdx (Uq i j)`) and the conjugated
column entries `star g̃` (`Exec.colPhQ`: residue `angleIdx (star g̃)`); `0` (unit phase `1`) on the
kept-mass, failure and row records (residue `0`).

* `StageAmp`, `AmpTree`, `termAmpQ`, `colAmpsQB`, `qAmpOutB`, `qAmpB`: the companion (definitions);
* `wordA₁`, `wordA₂`, `termWordRA`, `stageWordRA`: `wordF₁`, `wordF₂`, `termWordRF`, `stageWordRF`
  with the word of a label read from its record AND its amplitude (definitions);
* `OWA.termWA`, `stageWA`, `wordWA`, `wordAtA`, **`oracleBitWireA`**: the new oracle, the same
  recursion and address layout as `OW.oracleBitWire` (definitions; same address width
  `OW.width`, same mask width `OW.KM`);
* Definitions module: defines `StageAmp`, `AmpTree`, `qAmpB`, `wordA₁`, `wordA₂`, `oracleBitWireA`, and
  `AmpGoodT`; the proof of `qAmpB_ok` is in `DeterministicQuantum.Camp.D9.OracleA`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix Exec CoefA

/-! ### The amplitude companion of the evaluator -/

section Amp

variable (L nR : ℕ)

/-- The amplitudes of the column records of one stage (for `V` and `V†`). -/
structure StageAmp (k s : ℕ) where
  colIn : (Fin k ⊕ Fin s) ⊕ Fin L → BGrid L nR → (Fin (L + 1) × Fin k) ⊕ Unit → QC
  colOut : (Fin k ⊕ Fin s) ⊕ Fin L → BGrid L nR → (Fin (L + 1) × Fin k) ⊕ Unit → QC

/-- **The amplitude companion of `EvalTree`**: the terminal amplitudes at level `0`; at level `i + 1`
the stage amplitudes and, for every point of the binary grid, the companion of level `i`. -/
def AmpTree (d₀ : ℕ) (s : ℕ → ℕ) : ℕ → Type
  | 0 => Fin d₀ ⊕ Fin L → Fin d₀ ⊕ Unit → QC
  | i + 1 => StageAmp L nR (dimR d₀ s i) (s (i + 1)) × (BGrid L nR → AmpTree d₀ s i)

end Amp

section AmpDefs

variable {L nR : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

/-- The terminal amplitudes: the entry `Uq i j` of column `j` at label `i`; `0` at the failure
label and on the columns `Fin L` (residue `0` there). -/
def termAmpQ {d : ℕ} (Uq : Matrix (Fin d) (Fin d) QC) : Fin d ⊕ Fin L → Fin d ⊕ Unit → QC :=
  Sum.elim (fun j => Sum.elim (fun i => Uq i j) (fun _ => 0)) (fun _ _ => 0)

/-- The column amplitudes of the index `x` at the phase point `z` (the entry whose residue
`Exec.colPhQ` takes: `star g̃_{m-1,a}`, and `0` at `m = 0`); `0` on the kept-mass, failure and
`Fin L` records (residue `0` there). -/
def colAmpsQB {k s : ℕ} (bR bZ : ℕ) (Kc : Code 𝔽 s nR) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : BGrid L nR) : (Fin (L + 1) × Fin k) ⊕ Unit → QC :=
  match x with
  | Sum.inl (Sum.inl _) => fun _ => 0
  | Sum.inl (Sum.inr i) =>
    Sum.elim (fun ma => if (ma.1 : ℕ) = 0 then 0 else
      star ((colRow bR (phaseQB bZ Kc z) (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get))
        (QArr.ofMat Vq.toBlocks₂₁) i ma.1).get 0 ma.2)) (fun _ => 0)
  | Sum.inr _ => fun _ => 0

/-- The stage amplitudes, as `qOutB`. -/
def qAmpOutB (bR bZ : ℕ) {k s : ℕ} (Kc : Code 𝔽 s nR)
    (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (π : Equiv.Perm (Fin k ⊕ Fin s)) :
    StageAmp L nR k s where
  colIn i z := colAmpsQB bR bZ Kc (permRowsQ π W) i z
  colOut i z := colAmpsQB bR bZ Kc (permRowsQ π W)ᴴ i z

/-- **The amplitude companion of `qTreeB`**: the same recursion (selector, children). -/
noncomputable def qAmpB (sel : RowSelector) (bR bZ Dτ : ℕ) (Kf : (s : ℕ) → Code 𝔽 s nR) (d₀ : ℕ)
    (hd0 : 1 ≤ d₀) (s : ℕ → ℕ) :
    (i : ℕ) → Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC → AmpTree L nR d₀ s i
  | 0, Uq => termAmpQ Uq
  | i + 1, Uq =>
    (qAmpOutB bR bZ (Kf (s (i + 1))) (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (sel.perm (Uq.submatrix finSumFinEquiv finSumFinEquiv) (Sum.inl ⟨0, dimR_pos s hd0 i⟩)),
      fun z => qAmpB sel bR bZ Dτ Kf d₀ hd0 s i
        (childQB (Uq.submatrix finSumFinEquiv finSumFinEquiv)
          (sel.perm (Uq.submatrix finSumFinEquiv finSumFinEquiv) (Sum.inl ⟨0, dimR_pos s hd0 i⟩))
          (Kf (s (i + 1))) (Dτ + 5 * (i + 1)) z).get)

/-- **The records are within `θ` of the amplitudes along the whole tree** (`CoefA.AmpOK` at every
record family of every node). -/
def AmpGoodT (B : ℕ) (θ : ℝ) {d₀ : ℕ} {s : ℕ → ℕ} :
    (i : ℕ) → EvalTree L nR d₀ s i → AmpTree L nR d₀ s i → Prop
  | 0, rt, am => ∀ c, AmpOK B (rt c) (am c) θ
  | i + 1, o, a => (∀ x z, AmpOK B (o.1.colIn x z) (a.1.colIn x z) θ ∧
      AmpOK B (o.1.colOut x z) (a.1.colOut x z) θ) ∧ ∀ z, AmpGoodT B θ i (o.2 z) (a.2 z)

end AmpDefs

namespace PrmB

variable (n p : ℕ)

/-- The amplitude companion at the parameters of Theorem A.2. -/
abbrev ATree : Type := AmpTree (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n)

/-- The companion of `PrmB.qEval`. -/
noncomputable def qAmp (Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC) : ATree n p :=
  qAmpB (L := Prm.L n p) RowSelector.onePass (Prm.bR n p) (bZ n p) (Prm.Dτ n p) (Kf n) (Prm.d₀ n)
    (Prm.ok n p).hd0 (Prm.s n) (Prm.J n) (Prm.toTopQ n Uq)

/-- The residue accuracy of `angleIdx` at the parameters (`Exec.angleIdx_err`). -/
noncomputable def thetaB : ℝ :=
  Real.pi / 2 ^ Prm.bB n p + 2 * (Prm.bB n p - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ Prm.prec n p))



end PrmB

/-! ### The words with amplitudes -/

section WordsA

variable {T : Type*} {Tg : Type*} {K₁ KW Q B : ℕ} [NeZero Q] [NeZero B] {X : Type*} [Fintype X]
  [DecidableEq X]

/-- `wordF₁` with the word of a label read from its record and its amplitude. -/
def wordA₁ [Enum X] (cw : RecT Q B → QC → Fin KW → ZMod 2) (code : Tg → Fin K₁ → ZMod 2)
    (r : Recs X) (am : X → QC) (lg : X → Tg) (t : Fin Q) : Fin (K₁ + KW) → ZMod 2 :=
  if h : ∑ x, r.len x = Q then
    Fin.append (code (lg (ivLabel Enum.equiv r.len h t)))
      (cw (recOfR Q B r (ivLabel Enum.equiv r.len h t)) (am (ivLabel Enum.equiv r.len h t)))
  else 0

/-- `wordF₂` with the word of a label read from its record and its amplitude. -/
def wordA₂ [Enum X] (cw : RecT Q B → QC → Fin KW → ZMod 2) (dec : (Fin K₁ → ZMod 2) → X)
    (r : Recs X) (am : X → QC) (lb : Fin K₁ → ZMod 2) : Fin (K₁ + KW) → ZMod 2 :=
  Fin.append 0 (cw (recOfR Q B r (dec lb)) (am (dec lb)))

end WordsA

section TermA

variable {T : Type*} [DecidableEq T] {d L K₁ KW Q B : ℕ} [NeZero d] [NeZero Q] [NeZero B]
  (cw : RecT Q B → QC → Fin KW → ZMod 2)

/-- `termWordRF` with amplitudes: the column records `rt` and amplitudes `at` at the tags `t₁, t₂`. -/
def termWordRA (rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)) (ta : Fin d ⊕ Fin L → Fin d ⊕ Unit → QC)
    (t₁ t₂ : T) (t : T) (y : TRegF d L K₁ KW Q) : Fin (K₁ + KW) → ZMod 2 :=
  if t = t₁ then wordA₁ cw codeT (rt y.1) (ta y.1) lgT y.2.2.2.1
  else if t = t₂ then wordA₂ cw decT (rt y.1) (ta y.1) y.2.2.1.1
  else 0

end TermA

section StageA

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q B : ℕ} [NeZero Q] [NeZero B] {κ CW : Type*}
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ] (cw : RecT Q B → QC → Fin KW → ZMod 2)

/-- `stageWordRF` with amplitudes: the column records `rcIn`, `rcOut` with their amplitudes
`amIn`, `amOut`; the row records with the amplitude `0` (residue `0`). -/
def stageWordRA (tg : Fin 8 → T) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (amIn amOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → (Fin (L + 1) × κ) ⊕ Unit → QC)
    (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ))
    (π : Equiv.Perm (κ ⊕ Fin s)) (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) (t : T)
    (y : SRegF L nR s K₁ KW Q κ CW) : Fin (K₁ + KW) → ZMod 2 :=
  if t = tg 0 then wordA₁ cw (codeCol a₀) (rcIn y.1.1 y.1.2.1.1.1) (amIn y.1.1 y.1.2.1.1.1) (lgC a₀)
    y.1.2.1.2.2.2.1
  else if t = tg 1 then wordA₂ cw (decCol a₀) (rcIn y.1.1 y.1.2.1.1.1) (amIn y.1.1 y.1.2.1.1.1)
    y.1.2.1.2.2.1.1
  else if t = tg 2 then wordA₁ cw (codeRow a₀) (rr y.1.2.1.1) (fun _ => 0) id y.1.2.2.1.2.1
  else if t = tg 3 then wordA₂ cw (decRow a₀) (rr y.1.2.1.1) (fun _ => 0) y.1.2.2.1.1.1
  else if t = tg 4 then wordA₁ cw (codeCol a₀) (rcOut y.1.1 y.1.2.1.1.1) (amOut y.1.1 y.1.2.1.1.1)
    (lgC a₀) y.1.2.1.2.2.2.1
  else if t = tg 5 then wordA₂ cw (decCol a₀) (rcOut y.1.1 y.1.2.1.1.1) (amOut y.1.1 y.1.2.1.1.1)
    y.1.2.1.2.2.1.1
  else if t = tg 6 then Fin.append (codePerm (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0
  else if t = tg 7 then
    Fin.append (codePerm ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0
  else Gch y.1.2.1.1.1 t y.2

end StageA

/-! ### The new wire oracle -/

namespace OWA

open OW

section Word

variable {KW Q B : ℕ} [NeZero Q] [NeZero B] (cw : RecT Q B → QC → Fin KW → ZMod 2)
  (L m K₁ d₀ : ℕ) (hd0 : 1 ≤ d₀)
  (s : ℕ → ℕ) (RR : (s k : ℕ) → BGrid L m × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- `OW.termW` with amplitudes. -/
def termWA (rt : TermOut L d₀) (ta : Fin d₀ ⊕ Fin L → Fin d₀ ⊕ Unit → QC) (x : ℕ) (off : Fin Q)
    (lab : Fin K₁ → ZMod 2) (c : Fin 8) : Fin (K₁ + KW) → ZMod 2 :=
  haveI : NeZero d₀ := ⟨by omega⟩
  if h : x < d₀ + L then
    termWordRA (d := d₀) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) cw rt ta (0 : Fin 8) (1 : Fin 8) c
      (colOf d₀ L x h, (((0, false), false), scrOf (KW := KW) K₁ lab off))
  else 0

/-- `OW.stageW` with amplitudes. -/
def stageWA {d s' : ℕ} [NeZero d] (o : StageOut L m d s') (a : StageAmp L m d s')
    (rr : BGrid L m × (Fin (L + 1) × Fin d) → Recs (TgR L s' (Fin d))) (z : BGrid L m)
    (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2) (c : Fin 8) : Fin (K₁ + KW) → ZMod 2 :=
  let scr : ScrF K₁ KW Q := scrOf (KW := KW) K₁ lab off
  let y : (Fin d ⊕ Fin s') ⊕ Fin L → EncReg L m s' (Fin d) (WcTF K₁ KW Q) (ScrF K₁ KW Q) :=
    fun i => (i, (((z, (if hm : mm < L + 1 then ⟨mm, hm⟩ else 0,
      if ha : aa < d then ⟨aa, ha⟩ else 0)), (false, scr)), (scr, false)))
  if c = 2 ∨ c = 3 then
    (if mm < L + 1 ∧ aa < d then
      stageWordRA (CW := Unit) cw (id : Fin 8 → Fin 8) (0 : Fin d) o.colIn o.colOut a.colIn
        a.colOut rr o.perm (fun _ _ _ => 0) c (y (.inl (.inl 0)), ())
    else 0)
  else if h : x < d + s' + L then
    stageWordRA (CW := Unit) cw (id : Fin 8 → Fin 8) (0 : Fin d) o.colIn o.colOut a.colIn a.colOut
      rr o.perm (fun _ _ _ => 0) c (y (idxOf d s' L x h), ())
  else 0

/-- `OW.wordW` with amplitudes: descent along the history in both trees. -/
def wordWA (zs : ℕ → BGrid L m) (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2) (c : Fin 8)
    (j : ℕ) : (i : ℕ) → EvalTree L m d₀ s i → AmpTree L m d₀ s i → Fin (K₁ + KW) → ZMod 2
  | 0, rt, ta => if j = 0 then termWA cw L K₁ d₀ hd0 rt ta x off lab c else 0
  | i + 1, o, a =>
    haveI : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
    if j = i + 1 then
      stageWA cw L m K₁ o.1 a.1 (RR (s (i + 1)) (dimR d₀ s i)) (zs (i + 1)) x mm aa off lab c
    else wordWA zs x mm aa off lab c j i (o.2 (zs (i + 1))) (a.2 (zs (i + 1)))

end Word

variable (n p r : ℕ)

/-- The amplitude-coefficient words at the parameters of Theorem A.2. -/
abbrev cwP : RecT (Prm.Q n p) (Prm.B n p) → QC → Fin (OW.KWW n p r) → ZMod 2 :=
  CoefA.cwA (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)

/-- **The word of an address** for the evaluator's tree `o` and its companion `a` at the top. -/
noncomputable def wordAtA (o : PrmB.Tree n p) (am : PrmB.ATree n p)
    (a : Fin (OW.width n p r) → ZMod 2) : Fin (OW.KM n p r) → ZMod 2 :=
  wordWA (cwP n p r) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n)
    (PrmB.RR n p) (zAt a) (fieldV a (pX n p r) (Prm.K₁ n p)) (fieldV a (pM n p r) (Prm.K₁ n p))
    (fieldV a (pA n p r) (Prm.K₁ n p)) (offW a) (labW a) (kindW a) (depthW a) (Prm.J n) o am

/--
 **The Boolean oracle of (amplitude-coefficient words)**: `OW.oracleBitWire` with the words
`CoefA.cwA` of the evaluator's records and the companion's amplitudes (the manuscript's H.4 words:
no residue, phase coefficients from the amplitude). Same address layout and widths.
-/
noncomputable def oracleBitWireA (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (OW.width n p r) → ZMod 2) : ZMod 2 :=
  if depthW a ≤ Prm.J n then
    dot (wordAtA n p r (PrmB.qEval n p (Prm.inQC n p Uin)) (PrmB.qAmp n p (Prm.inQC n p Uin)) a)
      (maskW a)
  else 0


end OWA

end Bin

end Refined

end LinearQuerySynthesis
