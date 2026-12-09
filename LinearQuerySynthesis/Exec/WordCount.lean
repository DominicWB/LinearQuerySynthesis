/-
Copyright (c) 2026. All rights reserved.
-/
import LinearQuerySynthesis.Exec.GlueCost
import LinearQuerySynthesis.Exec.QEval

/-!
# The counted record words

The record words of the evaluator, counted: the masses of the labels, their lengths in one pass
(`lensC`), and the word assembly of `GlueCost` (`wordR₁C`, `wordR₂C`), for

* the records `ampRecs` (masses of the labels and the mass `1 - ∑` of the unit label):
  `ampWord₁C`, `ampWord₂C`;
* the column records `colRecsQ` (masses from the path outputs, phase residues by the counted
  search at the label of the word): `colWord₁C`, `colWord₂C`;
* the terminal records `termRecsQ` (masses `|U_ij|²/4`): `termWordC`, equal to `termWordR`.

Each counted word computes the word of the evaluator (`*_val`).
-/

namespace LinearQuerySynthesis

namespace Exec

/-! ### Words of the records `ampRecs` -/

section Amp

variable {ι Tg : Type*} [Fintype ι] [DecidableEq ι] [Enum ι] [CEnum ι]

/-- The counted masses of the records `ampRecs`: the masses of the labels, their sum and the mass
`1 - ∑` of the unit label, in the enumeration order. -/
def ampMassC (massC : ι → Cnt ℚ) : Cnt (List ℚ) :=
  let ms := (Enum.labels ι).map fun i => (massC i).val
  let sm := sumQC ms 0
  ⟨ms ++ [1 - sm.val], ((Enum.labels ι).map fun i => (massC i).cost).sum + sm.cost + cQ 1 sm.val⟩

theorem ampMassC_val {mass : ι → ℚ} {massC : ι → Cnt ℚ} (hm : ∀ i, (massC i).val = mass i) :
    (ampMassC massC).val =
      (Enum.labels (ι ⊕ Unit)).map (Sum.elim mass fun _ => 1 - ∑ i, mass i) := by
  simp only [ampMassC, labels_sum_unit, List.map_append, List.map_map, List.map_cons,
    List.map_nil, hm, sumQC_val, zero_add, sum_eq_labels (f := mass)]
  rfl

theorem ampRecs_lens (Q : ℕ) (mass : ι → ℚ) (ph : ι → ℕ) :
    (lensC Q ((Enum.labels (ι ⊕ Unit)).map (Sum.elim mass fun _ => 1 - ∑ i, mass i)) 0).val =
      (Enum.labels (ι ⊕ Unit)).map (ampRecs Q (Enum.labels (ι ⊕ Unit)) mass ph).len := by
  rw [lensC_val Q _ _ 0 Enum.labels_nodup]; rfl

theorem ampRecs_ph {ph : ι → ℕ} {phC : ι → Cnt ℕ} (hph : ∀ i, (phC i).val = ph i) (Q : ℕ)
    (xs : List (ι ⊕ Unit)) (mass : ι → ℚ) :
    ∀ x, (Sum.elim phC (fun _ => (⟨0, 0⟩ : Cnt ℕ)) x).val = (ampRecs Q xs mass ph).ph x
  | Sum.inl i => by simp [ampRecs, hph]
  | Sum.inr _ => by simp [ampRecs]

/-- **The counted first word of the records `ampRecs`.** -/
def ampWord₁C (K₁ K₂ Q B : ℕ) [NeZero B] (massC : ι → Cnt ℚ) (phC : ι → Cnt ℕ)
    (codeC : Tg → Cnt (Fin K₁ → ZMod 2)) (lg : ι ⊕ Unit → Tg) (t : Fin Q) :
    Cnt (Fin (K₁ + K₂) → ZMod 2) :=
  let ms := ampMassC massC
  let ls := lensC Q ms.val 0
  let w := wordR₁C K₁ K₂ Q B codeC ls.val (Sum.elim phC fun _ => ⟨0, 0⟩) lg t
  ⟨w.val, ms.cost + ls.cost + w.cost⟩

/-- **The counted second word of the records `ampRecs`.** -/
def ampWord₂C (K₁ K₂ Q B : ℕ) [NeZero B] (massC : ι → Cnt ℚ) (phC : ι → Cnt ℕ)
    (decC : (Fin K₁ → ZMod 2) → Cnt (ι ⊕ Unit)) (lb : Fin K₁ → ZMod 2) :
    Cnt (Fin (K₁ + K₂) → ZMod 2) :=
  let ms := ampMassC massC
  let ls := lensC Q ms.val 0
  let w := wordR₂C K₁ K₂ Q B decC ls.val (Sum.elim phC fun _ => ⟨0, 0⟩) lb
  ⟨w.val, ms.cost + ls.cost + w.cost⟩

theorem ampWord₁C_val (K₁ K₂ Q B : ℕ) [NeZero B] {mass : ι → ℚ} {massC : ι → Cnt ℚ}
    (hm : ∀ i, (massC i).val = mass i) {ph : ι → ℕ} {phC : ι → Cnt ℕ}
    (hph : ∀ i, (phC i).val = ph i) {code : Tg → Fin K₁ → ZMod 2}
    {codeC : Tg → Cnt (Fin K₁ → ZMod 2)} (hcode : ∀ g, (codeC g).val = code g)
    (lg : ι ⊕ Unit → Tg) (t : Fin Q) :
    (ampWord₁C K₁ K₂ Q B massC phC codeC lg t).val =
      wordR₁ K₁ K₂ Q B code (ampRecs Q (Enum.labels (ι ⊕ Unit)) mass ph) lg t := by
  simp only [ampWord₁C]
  rw [ampMassC_val hm, ampRecs_lens Q mass ph]
  exact wordR₁C_val K₁ K₂ Q B hcode _ (ampRecs_ph hph Q _ mass) lg t

theorem ampWord₂C_val (K₁ K₂ Q B : ℕ) [NeZero B] {mass : ι → ℚ} {massC : ι → Cnt ℚ}
    (hm : ∀ i, (massC i).val = mass i) {ph : ι → ℕ} {phC : ι → Cnt ℕ}
    (hph : ∀ i, (phC i).val = ph i) {dec : (Fin K₁ → ZMod 2) → ι ⊕ Unit}
    {decC : (Fin K₁ → ZMod 2) → Cnt (ι ⊕ Unit)} (hdec : ∀ w, (decC w).val = dec w)
    (lb : Fin K₁ → ZMod 2) :
    (ampWord₂C K₁ K₂ Q B massC phC decC lb).val =
      wordR₂ K₁ K₂ Q B dec (ampRecs Q (Enum.labels (ι ⊕ Unit)) mass ph) lb := by
  simp only [ampWord₂C]
  rw [ampMassC_val hm, ampRecs_lens Q mass ph]
  exact wordR₂C_val K₁ K₂ Q B hdec _ (ampRecs_ph hph Q _ mass) lb

end Amp

/-! ### Words of records with masses on all labels -/

section Full

variable {X Tg : Type*} [Fintype X] [DecidableEq X] [Enum X] [CEnum X]

/-- **The counted first word of records `⟨lensQ Q mass (labels X), ph⟩`.** -/
def recWord₁C (K₁ K₂ Q B : ℕ) [NeZero B] (massC : X → Cnt ℚ) (phC : X → Cnt ℕ)
    (codeC : Tg → Cnt (Fin K₁ → ZMod 2)) (lg : X → Tg) (t : Fin Q) :
    Cnt (Fin (K₁ + K₂) → ZMod 2) :=
  let ls := lensC Q ((Enum.labels X).map fun x => (massC x).val) 0
  let w := wordR₁C K₁ K₂ Q B codeC ls.val phC lg t
  ⟨w.val, ((Enum.labels X).map fun x => (massC x).cost).sum + ls.cost + w.cost⟩

/-- **The counted second word of records `⟨lensQ Q mass (labels X), ph⟩`.** -/
def recWord₂C (K₁ K₂ Q B : ℕ) [NeZero B] (massC : X → Cnt ℚ) (phC : X → Cnt ℕ)
    (decC : (Fin K₁ → ZMod 2) → Cnt X) (lb : Fin K₁ → ZMod 2) : Cnt (Fin (K₁ + K₂) → ZMod 2) :=
  let ls := lensC Q ((Enum.labels X).map fun x => (massC x).val) 0
  let w := wordR₂C K₁ K₂ Q B decC ls.val phC lb
  ⟨w.val, ((Enum.labels X).map fun x => (massC x).cost).sum + ls.cost + w.cost⟩

theorem recWord₁C_val (K₁ K₂ Q B : ℕ) [NeZero B] {mass : X → ℚ} {massC : X → Cnt ℚ}
    (hm : ∀ x, (massC x).val = mass x) {ph : X → ℕ} {phC : X → Cnt ℕ}
    (hph : ∀ x, (phC x).val = ph x) {code : Tg → Fin K₁ → ZMod 2}
    {codeC : Tg → Cnt (Fin K₁ → ZMod 2)} (hcode : ∀ g, (codeC g).val = code g)
    (lg : X → Tg) (t : Fin Q) :
    (recWord₁C K₁ K₂ Q B massC phC codeC lg t).val =
      wordR₁ K₁ K₂ Q B code ⟨lensQ Q mass (Enum.labels X), ph⟩ lg t := by
  simp only [recWord₁C, hm]
  rw [show (Enum.labels X).map (fun x => mass x) = (Enum.labels X).map mass from rfl,
    lensC_val Q mass _ 0 Enum.labels_nodup]
  exact wordR₁C_val K₁ K₂ Q B hcode ⟨lensQ Q mass (Enum.labels X), ph⟩ hph lg t

theorem recWord₂C_val (K₁ K₂ Q B : ℕ) [NeZero B] {mass : X → ℚ} {massC : X → Cnt ℚ}
    (hm : ∀ x, (massC x).val = mass x) {ph : X → ℕ} {phC : X → Cnt ℕ}
    (hph : ∀ x, (phC x).val = ph x) {dec : (Fin K₁ → ZMod 2) → X}
    {decC : (Fin K₁ → ZMod 2) → Cnt X} (hdec : ∀ w, (decC w).val = dec w)
    (lb : Fin K₁ → ZMod 2) :
    (recWord₂C K₁ K₂ Q B massC phC decC lb).val =
      wordR₂ K₁ K₂ Q B dec ⟨lensQ Q mass (Enum.labels X), ph⟩ lb := by
  simp only [recWord₂C, hm]
  rw [show (Enum.labels X).map (fun x => mass x) = (Enum.labels X).map mass from rfl,
    lensC_val Q mass _ 0 Enum.labels_nodup]
  exact wordR₂C_val K₁ K₂ Q B hdec ⟨lensQ Q mass (Enum.labels X), ph⟩ hph lb

end Full

/-! ### The column records -/

section Col

variable {k s L : ℕ}

theorem colLabels_eq : colLabels L k = Enum.labels ((Fin (L + 1) × Fin k) ⊕ Unit) := by
  rw [labels_sum_unit, labels_prod, labels_fin, labels_fin]; rfl

/-- The cost of the mass of the label `(m, a)` of a column record from the stored path output
`e`: a test of `m`, the squared modulus and the factor `m/4`. -/
def colMassCost (L m : ℕ) (e : QC) : ℕ :=
  cIdx (L + 1) + if m = 0 then 0 else
    cQ e.re e.re + cQ e.im e.im + cQ (e.re * e.re) (e.im * e.im) + cQ (m : ℚ) 4 +
      cQ ((m : ℚ) / 4) (QC.normSq e)

/-- The counted mass of a label of the column record of `inr i`. -/
def colMassC (bR : ℕ) (Zt X : QArr s s) (Ct : QArr s k) (i : Fin s)
    (ma : Fin (L + 1) × Fin k) : Cnt ℚ :=
  ⟨colMassQ bR Zt X Ct i ma, colMassCost L ma.1 ((colRow bR Zt X Ct i ma.1).get 0 ma.2)⟩

/-- The counted phase residue of a label of the column record of `inr i`: the counted search
on the conjugate of the stored path output. -/
def colPhC (prec bB bR : ℕ) (Zt X : QArr s s) (Ct : QArr s k) (i : Fin s)
    (ma : Fin (L + 1) × Fin k) : Cnt ℕ :=
  if (ma.1 : ℕ) = 0 then ⟨0, cIdx (L + 1)⟩
  else
    let a := angleIdxC prec bB (star ((colRow bR Zt X Ct i ma.1).get 0 ma.2))
    ⟨a.val, a.cost + cIdx (L + 1)⟩

theorem colPhC_val (prec bB bR : ℕ) (Zt X : QArr s s) (Ct : QArr s k) (i : Fin s)
    (ma : Fin (L + 1) × Fin k) :
    (colPhC prec bB bR Zt X Ct i ma).val = colPhQ prec bB bR Zt X Ct i ma := by
  unfold colPhC colPhQ
  split_ifs <;> simp [angleIdxC_val]

/-- The counted masses of the kept index `b`. -/
def keptMassC (b : Fin k) (ma : Fin (L + 1) × Fin k) : Cnt ℚ :=
  ⟨keptMass b ma, cIdx (L + 1) + cIdx k⟩

/-- The masses and phase residues of the column record of the index `x` at the phase point `z`,
counted. -/
def colMassPh (prec bB bR bZ K P : ℕ) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) :
    ((Fin (L + 1) × Fin k) → Cnt ℚ) × ((Fin (L + 1) × Fin k) → Cnt ℕ) :=
  match x with
  | Sum.inl (Sum.inl b) => (keptMassC b, fun _ => ⟨0, 0⟩)
  | Sum.inl (Sum.inr i) =>
    (colMassC bR (phaseQ (s := s) bZ K P z)
        (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) (QArr.ofMat Vq.toBlocks₂₁) i,
      colPhC prec bB bR (phaseQ (s := s) bZ K P z)
        (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) (QArr.ofMat Vq.toBlocks₂₁) i)
  | Sum.inr _ => (fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩)

/-- The counted column records are `colRecsQ`. -/
theorem colRecsQ_eq (Q prec bB bR bZ K P : ℕ) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) :
    ∃ (mass : Fin (L + 1) × Fin k → ℚ) (ph : Fin (L + 1) × Fin k → ℕ),
      (∀ ma, ((colMassPh prec bB bR bZ K P Vq x z).1 ma).val = mass ma) ∧
      (∀ ma, ((colMassPh prec bB bR bZ K P Vq x z).2 ma).val = ph ma) ∧
      colRecsQ Q prec bB bR bZ K P Vq x z =
        ampRecs Q (Enum.labels ((Fin (L + 1) × Fin k) ⊕ Unit)) mass ph := by
  rcases x with (b | i) | l
  · exact ⟨keptMass b, fun _ => 0, fun _ => rfl, fun _ => rfl, by rw [← colLabels_eq]; rfl⟩
  · exact ⟨_, _, fun _ => rfl, fun ma => colPhC_val _ _ _ _ _ _ _ ma,
      by rw [← colLabels_eq]; rfl⟩
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => rfl, fun _ => rfl, by rw [← colLabels_eq]; rfl⟩

/-- **The counted first word of a column record.** -/
def colWord₁C {Tg : Type*} (Q prec bB bR bZ K P K₁ K₂ B : ℕ) [NeZero B]
    (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (x : (Fin k ⊕ Fin s) ⊕ Fin L)
    (z : Grid (2 ^ K) L) (codeC : Tg → Cnt (Fin K₁ → ZMod 2))
    (lg : (Fin (L + 1) × Fin k) ⊕ Unit → Tg) (t : Fin Q) : Cnt (Fin (K₁ + K₂) → ZMod 2) :=
  ampWord₁C K₁ K₂ Q B (colMassPh prec bB bR bZ K P Vq x z).1 (colMassPh prec bB bR bZ K P Vq x z).2
    codeC lg t

/-- **The counted second word of a column record.** -/
def colWord₂C (Q prec bB bR bZ K P K₁ K₂ B : ℕ) [NeZero B]
    (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (x : (Fin k ⊕ Fin s) ⊕ Fin L)
    (z : Grid (2 ^ K) L) (decC : (Fin K₁ → ZMod 2) → Cnt ((Fin (L + 1) × Fin k) ⊕ Unit))
    (lb : Fin K₁ → ZMod 2) : Cnt (Fin (K₁ + K₂) → ZMod 2) :=
  ampWord₂C K₁ K₂ Q B (colMassPh prec bB bR bZ K P Vq x z).1 (colMassPh prec bB bR bZ K P Vq x z).2
    decC lb

theorem colWord₁C_val {Tg : Type*} (Q prec bB bR bZ K P K₁ K₂ B : ℕ) [NeZero B]
    (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (x : (Fin k ⊕ Fin s) ⊕ Fin L)
    (z : Grid (2 ^ K) L) {code : Tg → Fin K₁ → ZMod 2} {codeC : Tg → Cnt (Fin K₁ → ZMod 2)}
    (hcode : ∀ g, (codeC g).val = code g) (lg : (Fin (L + 1) × Fin k) ⊕ Unit → Tg) (t : Fin Q) :
    (colWord₁C Q prec bB bR bZ K P K₁ K₂ B Vq x z codeC lg t).val =
      wordR₁ K₁ K₂ Q B code (colRecsQ Q prec bB bR bZ K P Vq x z) lg t := by
  obtain ⟨mass, ph, hm, hph, he⟩ := colRecsQ_eq Q prec bB bR bZ K P Vq x z
  rw [he]
  exact ampWord₁C_val K₁ K₂ Q B hm hph hcode lg t

theorem colWord₂C_val (Q prec bB bR bZ K P K₁ K₂ B : ℕ) [NeZero B]
    (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (x : (Fin k ⊕ Fin s) ⊕ Fin L)
    (z : Grid (2 ^ K) L) {dec : (Fin K₁ → ZMod 2) → (Fin (L + 1) × Fin k) ⊕ Unit}
    {decC : (Fin K₁ → ZMod 2) → Cnt ((Fin (L + 1) × Fin k) ⊕ Unit)}
    (hdec : ∀ w, (decC w).val = dec w) (lb : Fin K₁ → ZMod 2) :
    (colWord₂C Q prec bB bR bZ K P K₁ K₂ B Vq x z decC lb).val =
      wordR₂ K₁ K₂ Q B dec (colRecsQ Q prec bB bR bZ K P Vq x z) lb := by
  obtain ⟨mass, ph, hm, hph, he⟩ := colRecsQ_eq Q prec bB bR bZ K P Vq x z
  rw [he]
  exact ampWord₂C_val K₁ K₂ Q B hm hph hdec lb

end Col

/-! ### The terminal records -/

section Term

variable {d L : ℕ}

theorem termLabels_eq : labelsOf (List.finRange d) = Enum.labels (Fin d ⊕ Unit) := by
  rw [labels_sum_unit, labels_fin]; rfl

/-- The cost of the mass `|U_ij|²/4` of a terminal label. -/
def termMassCost (e : QC) : ℕ :=
  cQ e.re e.re + cQ e.im e.im + cQ (e.re * e.re) (e.im * e.im) + cQ (QC.normSq e) 4

/-- The counted masses and phase residues of the terminal record of the column `c`. -/
def termMassPh (prec bB : ℕ) (Uq : Matrix (Fin d) (Fin d) QC) (c : Fin d ⊕ Fin L) :
    (Fin d → Cnt ℚ) × (Fin d → Cnt ℕ) :=
  match c with
  | Sum.inl j => (fun i => ⟨QC.normSq (Uq i j) / 4, termMassCost (Uq i j)⟩,
      fun i => angleIdxC prec bB (Uq i j))
  | Sum.inr _ => (fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩)

theorem termRecsQ_eq (Q prec bB : ℕ) (Uq : Matrix (Fin d) (Fin d) QC) (c : Fin d ⊕ Fin L) :
    ∃ (mass : Fin d → ℚ) (ph : Fin d → ℕ),
      (∀ i, ((termMassPh prec bB Uq c).1 i).val = mass i) ∧
      (∀ i, ((termMassPh prec bB Uq c).2 i).val = ph i) ∧
      termRecsQ (L := L) Q prec bB Uq c = ampRecs Q (Enum.labels (Fin d ⊕ Unit)) mass ph := by
  rcases c with j | l
  · exact ⟨_, _, fun _ => rfl, fun i => angleIdxC_val _ _ _, by rw [← termLabels_eq]; rfl⟩
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => rfl, fun _ => rfl, by rw [← termLabels_eq]; rfl⟩

variable [NeZero d]

/-- The counted code of the terminal labels. -/
def codeTC {K₁ : ℕ} (g : Fin d × Bool) : Cnt (Fin K₁ → ZMod 2) :=
  ⟨codeT g, zcodeCost (Fin d × Bool) K₁ (0, false) g⟩

/-- The counted decoder of the terminal label words. -/
def decTC {K₁ : ℕ} (w : Fin K₁ → ZMod 2) : Cnt (Fin d ⊕ Unit) :=
  ⟨decT w, zdecCost (Fin d × Bool) K₁ (0, false) w⟩

/-- **The counted terminal words** (the tag tests are counted by the caller). -/
def termWordC {T : Type*} [DecidableEq T] (K₁ K₂ Q B : ℕ) [NeZero Q] [NeZero B] (prec bB : ℕ)
    (Uq : Matrix (Fin d) (Fin d) QC) (t₁ t₂ t : T) (y : TReg d L K₁ K₂ Q) :
    Cnt (Fin (K₁ + K₂) → ZMod 2) :=
  if t = t₁ then
    ampWord₁C K₁ K₂ Q B (termMassPh prec bB Uq y.1).1 (termMassPh prec bB Uq y.1).2 codeTC lgT
      y.2.2.2
  else if t = t₂ then
    ampWord₂C K₁ K₂ Q B (termMassPh prec bB Uq y.1).1 (termMassPh prec bB Uq y.1).2 decTC
      y.2.2.1.1
  else ⟨0, 0⟩

theorem termWordC_val {T : Type*} [DecidableEq T] (K₁ K₂ Q B : ℕ) [NeZero Q] [NeZero B]
    (prec bB : ℕ) (Uq : Matrix (Fin d) (Fin d) QC) (t₁ t₂ t : T) (y : TReg d L K₁ K₂ Q) :
    (termWordC K₁ K₂ Q B prec bB Uq t₁ t₂ t y).val =
      termWordR (L := L) B (termRecsQ (L := L) Q prec bB Uq) t₁ t₂ t y := by
  obtain ⟨mass, ph, hm, hph, he⟩ := termRecsQ_eq (L := L) Q prec bB Uq y.1
  unfold termWordC termWordR
  split_ifs
  · rw [he]
    exact ampWord₁C_val K₁ K₂ Q B hm hph (code := codeT) (codeC := codeTC) (fun _ => rfl) lgT _
  · rw [he]
    exact ampWord₂C_val K₁ K₂ Q B hm hph (dec := decT) (decC := decTC) (fun _ => rfl) _
  · rfl

end Term

end Exec

end LinearQuerySynthesis
