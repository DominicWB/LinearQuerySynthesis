/-
Copyright (c) 2026. All rights reserved.
-/
import LinearQuerySynthesis.Exec.GlueBound

/-!
# The counted frequency decoder, row words and permutation words

* the counted decoder of the phase grid: Newton's identities (`esymQC`), the evaluation of the
  polynomial of a frequency (`rootTestC`, which evaluates `charEval` and assigns a cost expression containing `charCost`), the search for a root (`findC`), the peeling of the
  labels (`peelC`), the re-encoding check (`freqListC`) and `decodeQC`, equal to `decodeQ`;
* the counted row masses (the history decoded once, `rowMassC`) and the row words `rowWord₁C`,
  `rowWord₂C`, equal to the words of `rowRecsQ`;
* the counted row permutation (`permC`: the list of the rows, its checks and the tables of the
  permutation and its inverse) and its words `permWordC`.

Operations in `𝔽_P` are products or sums of residues followed by a remainder (`cF`); an inverse is
a power `a^{P-2}` by square and multiply (`cInv`).
-/

namespace LinearQuerySynthesis

namespace Exec

/-! ### The counted decoder -/

section Decoder

variable (P : ℕ)

/-- The cost of an operation in `𝔽_P`: a product (or sum) of residues and its remainder. -/
def cF : ℕ := cN P P + cN (P * P) P

/-- The cost of an inverse in `𝔽_P`: `a^{P-2}` by square and multiply. -/
def cInv : ℕ := 2 * (P.size + 1) * cF P

/-- **Newton's identities, counted**: the function `e_{k+1}` takes `k + 1` terms (a sign, a product
and a sum each), the residue of `k + 1`, its inverse and two products. -/
def esymQC (p : ℕ → ZMod P) : (k : ℕ) → Cnt (Fin (k + 1) → ZMod P)
  | 0 => ⟨fun _ => 1, 0⟩
  | k + 1 =>
    let t := esymQC p k
    ⟨Fin.snoc t.val (((k + 1 : ℕ) : ZMod P)⁻¹ *
      ((-1) ^ (k + 2) * ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * t.val i * p (k + 1 - i))),
      t.cost + 3 * (k + 1) * cF P + cN (k + 1) P + cInv P + 2 * cF P⟩

theorem esymQC_val (p : ℕ → ZMod P) : ∀ k, (esymQC P p k).val = esymQ P p k
  | 0 => rfl
  | k + 1 => by simp only [esymQC, esymQ, esymQC_val p k]

/-- The cost of the polynomial `∑_j (-1)^j e_j x^{m-j}` as written: the power of the term `j` by
`m - j` products, then the sign, the product with `e_j` and the sum. -/
def charCost (m : ℕ) : ℕ := ∑ j : Fin (m + 1), ((m - j) + 3) * cF P

/-- The counted test of the label `a` as a root of the polynomial of a frequency: the residue of
`a + 1`, the polynomial and the comparison with `0`. -/
def rootTestC {s : ℕ} (m : ℕ) (e : Fin (m + 1) → ZMod P) (a : Fin s) : Cnt Bool :=
  ⟨decide (charEval P m e (((a : ℕ) + 1 : ℕ) : ZMod P) = 0),
    cN (a : ℕ) 1 + cN ((a : ℕ) + 1) P + charCost P m + cN P 1⟩

variable {M L s : ℕ} [NeZero M]

/-- The cost of the frequency vector `v_a` (the powers `(a + 1)^{l+1}`, their residues modulo `P`
and modulo `M`) and of a sum or difference with a frequency (`L + 1` operations modulo `M`). -/
def freqCost (L M P a : ℕ) : ℕ :=
  (∑ l : Fin L, (cN ((a + 1) ^ (l : ℕ)) (a + 1) + cN ((a + 1) ^ ((l : ℕ) + 1)) P +
    cN ((a + 1) ^ ((l : ℕ) + 1) % P) M)) + (L + 1) * (2 * cN M M)

/-- The cost of the table of the power sums `p_1, …, p_L` of a frequency (a test and a residue
modulo `P` of a coordinate each). -/
def psumCost (L M P : ℕ) : ℕ := L * (cN L L + cN M P)

/-- **The counted peeling of the labels**: per round, the power sums, Newton's identities, the
search for a root among the labels and the subtraction of its frequency vector. -/
def peelC : ℕ → Grid M L → List (Fin s) → Cnt (List (Fin s))
  | 0, _, acc => ⟨acc, 0⟩
  | m + 1, w, acc =>
    let e := esymQC P (psumQ P w) (m + 1)
    let f := findC (rootTestC P (m + 1) e.val) (List.finRange s)
    match f.val with
    | some a =>
      let r := peelC m (w - freqVec P a) (a :: acc)
      ⟨r.val, psumCost L M P + e.cost + f.cost + freqCost L M P a + r.cost⟩
    | none => ⟨acc, psumCost L M P + e.cost + f.cost⟩

theorem peelC_val : ∀ (m : ℕ) (w : Grid M L) (acc : List (Fin s)),
    (peelC P m w acc).val = peel P m w acc
  | 0, _, _ => rfl
  | m + 1, w, acc => by
    have hf : (findC (rootTestC P (m + 1) (esymQC P (psumQ P w) (m + 1)).val)
        (List.finRange s)).val = (List.finRange s).find? (fun a : Fin s =>
          charEval P (m + 1) (esymQ P (psumQ P w) (m + 1)) (((a : ℕ) + 1 : ℕ) : ZMod P) = 0) := by
      rw [findC_val]; simp only [rootTestC, esymQC_val]
    simp only [peelC, peel]
    rw [hf]
    split
    · next a ha => rw [peelC_val m, ha]
    · next ha => rw [ha]

/-- The counted frequency of a list of labels. -/
def freqListC : List (Fin s) → Cnt (Grid M L)
  | [] => ⟨0, 0⟩
  | a :: l => let r := freqListC l; ⟨freqVec P a + r.val, freqCost L M P a + r.cost⟩

theorem freqListC_val : ∀ l : List (Fin s),
    (freqListC (M := M) (L := L) P l).val = multisetFreq P (l : Multiset (Fin s))
  | [] => by simp [freqListC, multisetFreq]
  | a :: l => by
    rw [freqListC, Cnt.val_mk, freqListC_val l, ← Multiset.cons_coe, multisetFreq_cons]

/-- **The counted decoder**: the test of the degree, the peeling, the re-encoding and its check. -/
def decodeQC (w : Grid M L) : Cnt (Option (Multiset (Fin s))) :=
  if w.1.val ≤ L then
    let r := peelC (s := s) P w.1.val w []
    let f := freqListC (M := M) (L := L) P r.val
    ⟨if f.val = w then some (r.val : Multiset (Fin s)) else none,
      cN w.1.val L + r.cost + f.cost + (L + 1) * cN M M⟩
  else ⟨none, cN w.1.val L⟩

theorem decodeQC_val (w : Grid M L) : (decodeQC (s := s) P w).val = decodeQ (s := s) P w := by
  unfold decodeQC decodeQ
  split_ifs with h1 h2 <;> simp_all [peelC_val, freqListC_val]

end Decoder

/-! ### The counted row words -/

section Rows

variable (P : ℕ) {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [CEnum κ]

/-- The masses of the row state of `t` from a decoded history `o`. -/
def rowMassOf (o : Option (Multiset (Fin s))) (t : Grid M L × (Fin (L + 1) × κ))
    (y : TgR L s κ) : ℚ :=
  match o with
  | some μ =>
      if (t.2.1 : ℕ) ≠ 0 ∧ Multiset.card μ = t.2.1 then
        match y with
        | Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inr i) => if i ∈ μ then 1 / ((t.2.1 : ℕ) : ℚ) else 0
        | Sum.inr k => if (k : ℕ) < (t.2.1 : ℕ) - μ.toFinset.card then 1 / ((t.2.1 : ℕ) : ℚ) else 0
      else if y = Sum.inl (Sum.inl t.2.2) then 1 else 0
  | none => if y = Sum.inl (Sum.inl t.2.2) then 1 else 0

theorem rowMassQ_eq_of (t : Grid M L × (Fin (L + 1) × κ)) (y : TgR L s κ) :
    rowMassQ (s := s) P t y = rowMassOf (decodeQ (s := s) P (-t.1)) t y := rfl

/-- The cost of the mass of the label `y` from the decoded history: a membership test in the
history (at most `L` comparisons) or a comparison with `m - c`, and the quotient `1/m`; for the
basis vector of `a`, a comparison of labels. -/
def rowLabelCost (o : Option (Multiset (Fin s))) (t : Grid M L × (Fin (L + 1) × κ))
    (y : TgR L s κ) : ℕ :=
  match o with
  | some μ =>
      if (t.2.1 : ℕ) ≠ 0 ∧ Multiset.card μ = t.2.1 then
        match y with
        | Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inr _) => Multiset.card μ * cIdx s + cQ 1 ((t.2.1 : ℕ) : ℚ)
        | Sum.inr k => cN k ((t.2.1 : ℕ) - μ.toFinset.card) + cQ 1 ((t.2.1 : ℕ) : ℚ)
      else cIdx (Enum.card κ)
  | none => cIdx (Enum.card κ)

/-- The cost shared by the masses of a row record: the frequency `-w`, the decoder, the test of
the degree and the number `c` of distinct labels of the history (`|μ|²` comparisons) and `m - c`. -/
def rowShared (D : Cnt (Option (Multiset (Fin s)))) (t : Grid M L × (Fin (L + 1) × κ)) : ℕ :=
  (L + 1) * cN M M + D.cost +
    match D.val with
    | some μ => 2 * cN (L + 1) (L + 1) + Multiset.card μ ^ 2 * cIdx s +
        cN (t.2.1 : ℕ) μ.toFinset.card
    | none => 0

/-- The counted mass of a label of a row record, from the counted decoder. -/
def rowMassC (D : Cnt (Option (Multiset (Fin s)))) (t : Grid M L × (Fin (L + 1) × κ))
    (y : TgR L s κ) : Cnt ℚ :=
  ⟨rowMassOf D.val t y, rowLabelCost D.val t y⟩

theorem rowMassC_val (t : Grid M L × (Fin (L + 1) × κ)) (y : TgR L s κ) :
    (rowMassC (decodeQC (s := s) P (-t.1)) t y).val = rowMassQ (s := s) P t y := by
  rw [rowMassQ_eq_of, rowMassC, Cnt.val_mk, decodeQC_val]

/-- The counted code of the row labels. -/
def codeRowC (a₀ : κ) {K₁ : ℕ} (x : TgR L s κ) : Cnt (Fin K₁ → ZMod 2) :=
  ⟨codeRow (L := L) (s := s) a₀ x, zcodeCost (TgR L s κ) K₁ (ix₀ a₀) x⟩

/-- The counted decoder of the row label words. -/
def decRowC (a₀ : κ) {K₁ : ℕ} (w : Fin K₁ → ZMod 2) : Cnt (TgR L s κ) :=
  ⟨decRow (L := L) (s := s) (K₁ := K₁) a₀ w, zdecCost (TgR L s κ) K₁ (ix₀ a₀) w⟩

/-- **The counted first row word** at the row register `t` and the offset `off`. -/
def rowWord₁C (K₁ K₂ Q B : ℕ) [NeZero B] (a₀ : κ) (t : Grid M L × (Fin (L + 1) × κ))
    (off : Fin Q) : Cnt (Fin (K₁ + K₂) → ZMod 2) :=
  let D := decodeQC (s := s) P (-t.1)
  let w := recWord₁C K₁ K₂ Q B (rowMassC D t) (fun _ => ⟨0, 0⟩)
    (codeRowC (L := L) (s := s) (K₁ := K₁) a₀) id off
  ⟨w.val, rowShared D t + w.cost⟩

/-- **The counted second row word** for the label word `lb`. -/
def rowWord₂C (K₁ K₂ Q B : ℕ) [NeZero B] (a₀ : κ) (t : Grid M L × (Fin (L + 1) × κ))
    (lb : Fin K₁ → ZMod 2) : Cnt (Fin (K₁ + K₂) → ZMod 2) :=
  let D := decodeQC (s := s) P (-t.1)
  let w := recWord₂C K₁ K₂ Q B (rowMassC D t) (fun _ => ⟨0, 0⟩)
    (decRowC (L := L) (s := s) (K₁ := K₁) a₀) lb
  ⟨w.val, rowShared D t + w.cost⟩

theorem rowWord₁C_val (K₁ K₂ Q B : ℕ) [NeZero B] (a₀ : κ) (t : Grid M L × (Fin (L + 1) × κ))
    (off : Fin Q) :
    (rowWord₁C (s := s) P K₁ K₂ Q B a₀ t off).val =
      wordR₁ K₁ K₂ Q B (codeRow a₀) (rowRecsQ (s := s) P Q t) id off := by
  simp only [rowWord₁C]
  rw [recWord₁C_val K₁ K₂ Q B (mass := rowMassQ (s := s) P t) (rowMassC_val P t)
    (ph := fun _ => 0) (fun _ => rfl) (code := codeRow a₀) (fun _ => rfl) id off]
  rfl

theorem rowWord₂C_val (K₁ K₂ Q B : ℕ) [NeZero B] (a₀ : κ) (t : Grid M L × (Fin (L + 1) × κ))
    (lb : Fin K₁ → ZMod 2) :
    (rowWord₂C (s := s) P K₁ K₂ Q B a₀ t lb).val =
      wordR₂ K₁ K₂ Q B (decRow a₀) (rowRecsQ (s := s) P Q t) lb := by
  simp only [rowWord₂C]
  rw [recWord₂C_val K₁ K₂ Q B (mass := rowMassQ (s := s) P t) (rowMassC_val P t)
    (ph := fun _ => 0) (fun _ => rfl) (dec := decRow a₀) (fun _ => rfl) lb]
  rfl

end Rows

/-! ### The counted permutation and its words -/

section Perm

variable {k s : ℕ}

/-- The cost of the row permutation from the selected rows `I` on `d = k + s` rows: the list of
the unselected rows (a membership test in `I` for each row), the three checks of the list (no
repeated row, every row, the length) and the tables of the permutation and of its inverse. -/
def permCost (k s : ℕ) (I : List (Fin k ⊕ Fin s)) : ℕ :=
  (k + s) * (I.length * cIdx (k + s)) + 2 * (k + s) ^ 2 * cIdx (k + s) + cN (k + s) (k + s) +
    2 * (k + s) * cIdx (k + s)

/-- **The counted row permutation**; its evaluations are reads of its tables. -/
def permC (I : List (Fin k ⊕ Fin s)) : Cnt (Equiv.Perm (Fin k ⊕ Fin s)) :=
  ⟨permOfList I, permCost k s I⟩

variable {L : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ] [CEnum κ]

/-- **The counted words of the permutation** (`inv = false`) and of its inverse (`inv = true`) at
the index `x`: a read of the table, the code of the image and the padding. -/
def permWordC (K₁ K₂ : ℕ) (π : Equiv.Perm (κ ⊕ Fin s)) (inv : Bool) (x : TgR L s κ) :
    Cnt (Fin (K₁ + K₂) → ZMod 2) :=
  let y := if inv then (Equiv.sumCongr π (Equiv.refl (Fin L))).symm x
    else Equiv.sumCongr π (Equiv.refl (Fin L)) x
  ⟨Fin.append (codePerm (L := L) (s := s) (κ := κ) (K₁ := K₁) y) 0,
    enumCodeCost (TgR L s κ) K₁ y + K₂ * cN 1 1⟩

theorem permWordC_false (K₁ K₂ : ℕ) (π : Equiv.Perm (κ ⊕ Fin s)) (x : TgR L s κ) :
    (permWordC K₁ K₂ π false x).val =
      Fin.append (codePerm (K₁ := K₁) (Equiv.sumCongr π (Equiv.refl (Fin L)) x)) 0 := rfl

theorem permWordC_true (K₁ K₂ : ℕ) (π : Equiv.Perm (κ ⊕ Fin s)) (x : TgR L s κ) :
    (permWordC K₁ K₂ π true x).val =
      Fin.append (codePerm (K₁ := K₁) ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm x)) 0 := rfl

end Perm

end Exec

end LinearQuerySynthesis

namespace LinearQuerySynthesis

namespace Exec

/-! ### Bounds of the counted decoder -/

section DecoderBound

variable (P : ℕ) {M L s : ℕ} [NeZero M]

theorem cF_le {X0 Z : ℕ} (hX : X0.size ≤ Z) (hPP : P * P ≤ X0) (hP1 : P ≤ X0) :
    cF P ≤ 2 * uN Z := by
  unfold cF
  have h1 := cN_le_of hP1 hP1 hX
  have h2 := cN_le_of hPP hP1 hX
  omega

theorem cInv_le {X0 Z : ℕ} (hX : X0.size ≤ Z) (hPP : P * P ≤ X0) (hP1 : P ≤ X0) :
    cInv P ≤ 4 * (P.size + 1) * uN Z := by
  unfold cInv
  have h1 := cF_le P hX hPP hP1
  calc 2 * (P.size + 1) * cF P ≤ 2 * (P.size + 1) * (2 * uN Z) := by gcongr
    _ = 4 * (P.size + 1) * uN Z := by ring

theorem esymQC_cost (p : ℕ → ZMod P) (K : ℕ) : ∀ k ≤ K,
    (esymQC P p k).cost ≤ k * (3 * K * cF P + cN K P + cInv P + 2 * cF P)
  | 0, _ => by simp [esymQC]
  | k + 1, hk => by
    have ih := esymQC_cost p K k (by omega)
    have h1 : 3 * (k + 1) * cF P ≤ 3 * K * cF P := Nat.mul_le_mul_right _ (by omega)
    have h2 : cN (k + 1) P ≤ cN K P := cN_mono hk le_rfl
    have e := Nat.add_one_mul k (3 * K * cF P + cN K P + cInv P + 2 * cF P)
    simp only [esymQC]
    omega

theorem charCost_le (m : ℕ) : charCost P m ≤ (m + 1) * ((m + 3) * cF P) := by
  unfold charCost
  have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (m + 1)))
    (fun j => ((m - (j : ℕ)) + 3) * cF P) ((m + 3) * cF P)
    (fun j _ => Nat.mul_le_mul_right _ (by omega))
  simpa using this

theorem rootTestC_cost {s : ℕ} (m : ℕ) (e : Fin (m + 1) → ZMod P) (a : Fin s) {X0 Z : ℕ}
    (hX : X0.size ≤ Z) (hs : s ≤ X0) (hP1 : P ≤ X0) (h1 : 1 ≤ X0) :
    (rootTestC P m e a).cost ≤ 3 * uN Z + charCost P m := by
  have ha := a.2
  have c1 := cN_le_of (X := X0) (a := (a : ℕ)) (b := 1) (by omega) h1 hX
  have c2 := cN_le_of (X := X0) (a := (a : ℕ) + 1) (b := P) (by omega) hP1 hX
  have c3 := cN_le_of (X := X0) (a := P) (b := 1) hP1 h1 hX
  simp only [rootTestC, Cnt.cost_mk]
  omega

theorem freqCost_le {a : ℕ} (ha : a < s) {X0 Z : ℕ} (hX : X0.size ≤ Z)
    (hpow : (s + 1) ^ (L + 1) ≤ X0) (hP1 : P ≤ X0) (hM : M ≤ X0) :
    freqCost L M P a ≤ (5 * L + 2) * uN Z := by
  unfold freqCost
  have hb : ∀ l : Fin L, (a + 1) ^ ((l : ℕ) + 1) ≤ X0 := fun l =>
    (Nat.pow_le_pow_left (by omega : a + 1 ≤ s + 1) _).trans
      ((Nat.pow_le_pow_right (by omega) (by omega : (l : ℕ) + 1 ≤ L + 1)).trans hpow)
  have hb0 : ∀ l : Fin L, (a + 1) ^ (l : ℕ) ≤ X0 := fun l =>
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans (hb l)
  have ha1 : a + 1 ≤ X0 :=
    ((by omega : a + 1 ≤ s + 1).trans (Nat.le_self_pow (by omega) _)).trans hpow
  have hsum : (∑ l : Fin L, (cN ((a + 1) ^ (l : ℕ)) (a + 1) + cN ((a + 1) ^ ((l : ℕ) + 1)) P +
      cN ((a + 1) ^ ((l : ℕ) + 1) % P) M)) ≤ L * (3 * uN Z) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin L)) _ (3 * uN Z) (fun l _ => by
      have c1 := cN_le_of (hb0 l) ha1 hX
      have c2 := cN_le_of (hb l) hP1 hX
      have c3 : cN ((a + 1) ^ ((l : ℕ) + 1) % P) M ≤ uN Z :=
        cN_le_of (X := X0) ((Nat.mod_le _ P).trans (hb l)) hM hX
      show cN ((a + 1) ^ (l : ℕ)) (a + 1) + cN ((a + 1) ^ ((l : ℕ) + 1)) P +
        cN ((a + 1) ^ ((l : ℕ) + 1) % P) M ≤ 3 * uN Z
      omega)
    simpa using this
  have c5 : (L + 1) * (2 * cN M M) ≤ (L + 1) * (2 * uN Z) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cN_le_of hM hM hX))
  have e : (5 * L + 2) * uN Z = L * (3 * uN Z) + (L + 1) * (2 * uN Z) := by ring
  omega

/-- The number of operations of one round of the peeling (`L` power sums, Newton's identities,
`s` root tests and a frequency vector), for a modulus `P` of `Pz` bits. -/
def roundOps (L s Pz : ℕ) : ℕ :=
  2 * L + L * (6 * L + 4 * (Pz + 1) + 5) + s * (2 * (L + 1) * (L + 3) + 3) + (5 * L + 2)

theorem peelC_cost {X0 Z : ℕ} (hX : X0.size ≤ Z) (hpow : (s + 1) ^ (L + 1) ≤ X0)
    (hPP : P * P ≤ X0) (hP1 : P ≤ X0) (hM : M ≤ X0) (hL : L + 1 ≤ X0) :
    ∀ (m : ℕ) (w : Grid M L) (acc : List (Fin s)), m ≤ L →
      (peelC P m w acc).cost ≤ m * (roundOps L s P.size * uN Z)
  | 0, _, _, _ => by simp [peelC]
  | m + 1, w, acc, hm => by
    have hs1 : s + 1 ≤ X0 := (Nat.le_self_pow (by omega) _).trans hpow
    have c1 : psumCost L M P ≤ 2 * L * uN Z := by
      unfold psumCost
      have h1 := cN_le_of (X := X0) (a := L) (b := L) (by omega) (by omega) hX
      have h2 := cN_le_of hM hP1 hX
      have : cN L L + cN M P ≤ 2 * uN Z := by omega
      calc L * (cN L L + cN M P) ≤ L * (2 * uN Z) := Nat.mul_le_mul_left _ this
        _ = 2 * L * uN Z := by ring
    have hcF := cF_le P hX hPP hP1
    have hcI := cInv_le P hX hPP hP1
    have hcNL : cN L P ≤ uN Z := cN_le_of (X := X0) (by omega) hP1 hX
    have c2 : (esymQC P (psumQ P w) (m + 1)).cost ≤
        L * ((6 * L + 4 * (P.size + 1) + 5) * uN Z) := by
      calc _ ≤ (m + 1) * (3 * L * cF P + cN L P + cInv P + 2 * cF P) :=
            esymQC_cost P (psumQ P w) L (m + 1) hm
        _ ≤ L * ((6 * L + 4 * (P.size + 1) + 5) * uN Z) := by
          apply Nat.mul_le_mul hm
          have : 3 * L * cF P ≤ 3 * L * (2 * uN Z) := Nat.mul_le_mul_left _ hcF
          have e : (6 * L + 4 * (P.size + 1) + 5) * uN Z =
              3 * L * (2 * uN Z) + uN Z + 4 * (P.size + 1) * uN Z + 2 * (2 * uN Z) := by ring
          omega
    have c3 := findC_cost (rootTestC P (m + 1) (esymQC P (psumQ P w) (m + 1)).val)
      (3 * uN Z + (L + 1) * ((L + 3) * (2 * uN Z))) (List.finRange s) (fun a _ => by
        have h1 := rootTestC_cost P (m + 1) (esymQC P (psumQ P w) (m + 1)).val a hX (by omega) hP1
          (by omega)
        have h2 := charCost_le P (m + 1)
        have h3 : (m + 1 + 1) * ((m + 1 + 3) * cF P) ≤ (L + 1) * ((L + 3) * (2 * uN Z)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hcF)
        omega)
    rw [List.length_finRange] at c3
    have e : (m + 1) * (roundOps L s P.size * uN Z) =
        m * (roundOps L s P.size * uN Z) + roundOps L s P.size * uN Z := Nat.add_one_mul _ _
    have e2 : roundOps L s P.size * uN Z =
        2 * L * uN Z + L * ((6 * L + 4 * (P.size + 1) + 5) * uN Z) +
        s * (3 * uN Z + (L + 1) * ((L + 3) * (2 * uN Z))) + (5 * L + 2) * uN Z := by
      unfold roundOps; ring
    simp only [peelC]
    split
    · next a ha =>
      have c4 := freqCost_le P (L := L) (M := M) a.2 hX hpow hP1 hM
      have ih := peelC_cost hX hpow hPP hP1 hM hL m (w - freqVec P a) (a :: acc) (by omega)
      rw [Cnt.cost_mk]
      omega
    · rw [Cnt.cost_mk]
      omega

theorem peel_length : ∀ (m : ℕ) (w : Grid M L) (acc : List (Fin s)),
    (peel P m w acc).length ≤ m + acc.length
  | 0, _, _ => by simp [peel]
  | m + 1, w, acc => by
    simp only [peel]
    split
    · next a _ =>
      have := peel_length m (w - freqVec P a) (a :: acc)
      simp only [List.length_cons] at this
      omega
    · omega

theorem freqListC_cost {X0 Z : ℕ} (hX : X0.size ≤ Z) (hpow : (s + 1) ^ (L + 1) ≤ X0)
    (hP1 : P ≤ X0) (hM : M ≤ X0) :
    ∀ l : List (Fin s), (freqListC (M := M) (L := L) P l).cost ≤ l.length * ((5 * L + 2) * uN Z)
  | [] => by simp [freqListC]
  | a :: l => by
    have c := freqCost_le P (L := L) (M := M) a.2 hX hpow hP1 hM
    have ih := freqListC_cost hX hpow hP1 hM l
    simp only [freqListC, Cnt.cost_mk, List.length_cons]
    rw [Nat.add_one_mul l.length]
    omega

/-- The number of operations of the decoder. -/
def decOps (L s Pz : ℕ) : ℕ := L * roundOps L s Pz + L * (5 * L + 2) + L + 2

theorem decodeQC_cost {X0 Z : ℕ} (hX : X0.size ≤ Z) (hpow : (s + 1) ^ (L + 1) ≤ X0)
    (hPP : P * P ≤ X0) (hP1 : P ≤ X0) (hM : M ≤ X0) (hL : L + 1 ≤ X0) (w : Grid M L) :
    (decodeQC (s := s) P w).cost ≤ decOps L s P.size * uN Z := by
  have c0 : cN w.1.val L ≤ uN Z :=
    cN_le_of (X := X0) ((ZMod.val_lt w.1).le.trans hM) (by omega) hX
  unfold decodeQC
  split_ifs with h
  · simp only
    have c1 := peelC_cost P hX hpow hPP hP1 hM hL w.1.val w [] h
    have c1' : w.1.val * (roundOps L s P.size * uN Z) ≤ L * (roundOps L s P.size * uN Z) :=
      Nat.mul_le_mul_right _ h
    have hl := peel_length (s := s) P w.1.val w []
    have c2 := freqListC_cost P (L := L) (M := M) hX hpow hP1 hM (peelC (s := s) P w.1.val w []).val
    rw [peelC_val] at c2
    have c2' : (peel (s := s) P w.1.val w []).length * ((5 * L + 2) * uN Z) ≤
        L * ((5 * L + 2) * uN Z) := Nat.mul_le_mul_right _ (by simp only [List.length_nil] at hl; omega)
    have c3 : (L + 1) * cN M M ≤ (L + 1) * uN Z := Nat.mul_le_mul_left _ (cN_le_of hM hM hX)
    have e : decOps L s P.size * uN Z = L * (roundOps L s P.size * uN Z) + L * ((5 * L + 2) * uN Z) +
        (L + 1) * uN Z + uN Z := by unfold decOps; ring
    rw [peelC_val]
    omega
  · simp only
    have : uN Z ≤ decOps L s P.size * uN Z := Nat.le_mul_of_pos_left _ (by unfold decOps; omega)
    omega

theorem decodeQC_card {w : Grid M L} {μ : Multiset (Fin s)}
    (h : (decodeQC (s := s) P w).val = some μ) : Multiset.card μ ≤ L := by
  rw [decodeQC_val] at h
  unfold decodeQ at h
  split_ifs at h with h1 h2
  simp only [Option.some.injEq] at h
  subst h
  have := peel_length (s := s) P w.1.val w []
  simp only [List.length_nil, add_zero] at this
  rw [Multiset.coe_card]
  omega

end DecoderBound

/-! ### Bounds of the row words -/

section RowBound

variable (P : ℕ) {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [CEnum κ]

theorem one_div_den_dvd {m L : ℕ} (hm : m ≤ L + 1) : (1 / (m : ℚ)).den ∣ Nat.factorial (L + 1) := by
  rw [one_div, Rat.inv_natCast_den]
  split_ifs with h
  · exact one_dvd _
  · exact Nat.dvd_factorial (Nat.pos_of_ne_zero h) hm

theorem abs_one_div_le (m : ℕ) : |1 / (m : ℚ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have : (1 : ℚ) ≤ m := by exact_mod_cast h
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 this

theorem rowMassOf_den (o : Option (Multiset (Fin s))) (t : Grid M L × (Fin (L + 1) × κ))
    (y : TgR L s κ) : (rowMassOf o t y).den ∣ Nat.factorial (L + 1) := by
  have hm : ((t.2.1 : ℕ)) ≤ L + 1 := t.2.1.2.le
  rcases o with _ | μ
  · simp only [rowMassOf]; split_ifs <;> simp
  · rcases y with (b | i) | k <;> simp only [rowMassOf] <;> split_ifs <;>
      first
        | (simp; done)
        | (rw [one_div, Rat.inv_natCast_den]; split_ifs
           exacts [one_dvd _, Nat.dvd_factorial (by omega) hm])

theorem rowMassOf_abs (o : Option (Multiset (Fin s))) (t : Grid M L × (Fin (L + 1) × κ))
    (y : TgR L s κ) : |rowMassOf o t y| ≤ 1 := by
  rcases o with _ | μ
  · simp only [rowMassOf]; split_ifs <;> simp
  · rcases y with (b | i) | k <;> simp only [rowMassOf] <;> split_ifs <;>
      first
        | (simp; done)
        | exact abs_one_div_le _

theorem rowLabelCost_le (D : Cnt (Option (Multiset (Fin s)))) (hD : ∀ μ, D.val = some μ →
    Multiset.card μ ≤ L) (t : Grid M L × (Fin (L + 1) × κ)) (y : TgR L s κ) {X0 Z : ℕ}
    (hX : X0.size ≤ Z) (hs : s ≤ X0) (hL : L + 1 ≤ X0) (hk : Enum.card κ ≤ X0) (hZ : 2 ≤ Z)
    (hLZ : L.size + 1 ≤ Z) :
    rowLabelCost D.val t y ≤ (L + 2) * uN Z := by
  have hcs : cIdx s ≤ uN Z := cIdx_le_uN ((Nat.size_le_size hs).trans hX)
  have hck : cIdx (Enum.card κ) ≤ uN Z := cIdx_le_uN ((Nat.size_le_size hk).trans hX)
  have hm : ((t.2.1 : ℕ)) ≤ L := Nat.lt_succ_iff.1 t.2.1.2
  have hq : cQ 1 (((t.2.1 : ℕ) : ℕ) : ℚ) ≤ uN Z := by
    apply cQ_le_uN (by rw [szQ_one]; omega)
    unfold szQ
    simp only [Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    have := Nat.size_le_size hm
    rw [show (1 : ℕ).size = 1 from rfl]
    omega
  rcases hDv : D.val with _ | μ
  · simp only [rowLabelCost]; exact hck.trans (Nat.le_mul_of_pos_left _ (by omega))
  · have hμ := hD μ hDv
    simp only [rowLabelCost]
    split_ifs with hc
    · rcases y with (b | i) | k
      · exact Nat.zero_le _
      · dsimp only
        have : Multiset.card μ * cIdx s ≤ L * uN Z := Nat.mul_le_mul hμ hcs
        have e : (L + 2) * uN Z = L * uN Z + uN Z + uN Z := by ring
        omega
      · dsimp only
        have hk' := k.2
        have : cN (k : ℕ) ((t.2.1 : ℕ) - μ.toFinset.card) ≤ uN Z :=
          cN_le_of (X := X0) (by omega) (by omega) hX
        have e : (L + 2) * uN Z = L * uN Z + uN Z + uN Z := by ring
        omega
    · exact hck.trans (Nat.le_mul_of_pos_left _ (by omega))

end RowBound

end Exec

end LinearQuerySynthesis

namespace LinearQuerySynthesis

namespace Exec

/-! ### Bounds of the row words, the permutation and the codes -/

section WordBound

variable (P : ℕ) {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [CEnum κ]

theorem rowShared_le (t : Grid M L × (Fin (L + 1) × κ)) {X0 Z : ℕ} (hX : X0.size ≤ Z)
    (hpow : (s + 1) ^ (L + 1) ≤ X0) (hPP : P * P ≤ X0) (hP1 : P ≤ X0) (hM : M ≤ X0)
    (hL : L + 1 ≤ X0) (hs : s ≤ X0) :
    rowShared (decodeQC (s := s) P (-t.1)) t ≤ (L + 1 + decOps L s P.size + L ^ 2 + 3) * uN Z := by
  have c0 : (L + 1) * cN M M ≤ (L + 1) * uN Z := Nat.mul_le_mul_left _ (cN_le_of hM hM hX)
  have c1 := decodeQC_cost (s := s) P hX hpow hPP hP1 hM hL (-t.1)
  have e : (L + 1 + decOps L s P.size + L ^ 2 + 3) * uN Z =
      (L + 1) * uN Z + decOps L s P.size * uN Z + (2 * uN Z + L ^ 2 * uN Z + uN Z) := by ring
  unfold rowShared
  rcases hD : (decodeQC (s := s) P (-t.1)).val with _ | μ
  · simp only; omega
  · have hμ := decodeQC_card P hD
    have hc := Multiset.toFinset_card_le μ
    have hm : ((t.2.1 : ℕ)) ≤ L := Nat.lt_succ_iff.1 t.2.1.2
    have c2 : cN (L + 1) (L + 1) ≤ uN Z := cN_le_of hL hL hX
    have c3 : Multiset.card μ ^ 2 * cIdx s ≤ L ^ 2 * uN Z :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hμ 2) (cIdx_le_uN ((Nat.size_le_size hs).trans hX))
    have c4 : cN (t.2.1 : ℕ) μ.toFinset.card ≤ uN Z := cN_le_of (X := X0) (by omega) (by omega) hX
    simp only
    omega

/-- The number of operations of a row word (either kind). -/
def rowWordOps (L s Pz nX dX dR K₁ K₂ : ℕ) : ℕ :=
  L + 1 + decOps L s Pz + L ^ 2 + 3 + nX * (L + 2) + 8 * nX + 4 + dX + dR + 2 * K₂ +
    (2 * dX + 5 * K₁ + 1)

theorem rowMass_facts (t : Grid M L × (Fin (L + 1) × κ)) {X0 Z : ℕ} (hX : X0.size ≤ Z)
    (hs : s ≤ X0) (hL : L + 1 ≤ X0) (hk : Enum.card κ ≤ X0) (hZ : 2 ≤ Z) (hLZ : L.size + 1 ≤ Z) :
    (∀ y, ((rowMassC (decodeQC (s := s) P (-t.1)) t y).val).den ∣ Nat.factorial (L + 1)) ∧
    (∀ y, |(rowMassC (decodeQC (s := s) P (-t.1)) t y).val| ≤ ((1 : ℕ) : ℚ)) ∧
    (∀ y, (rowMassC (decodeQC (s := s) P (-t.1)) t y).cost ≤ (L + 2) * uN Z) :=
  ⟨fun y => rowMassOf_den _ t y, fun y => by rw [Nat.cast_one]; exact rowMassOf_abs _ t y,
    fun y => rowLabelCost_le (decodeQC (s := s) P (-t.1)) (fun μ h => decodeQC_card P h) t y hX hs
      hL hk hZ hLZ⟩

theorem rowWord₁C_cost_le (K₁ K₂ Q B : ℕ) [NeZero B] (a₀ : κ) (t : Grid M L × (Fin (L + 1) × κ))
    (off : Fin Q) {X0 Z : ℕ} (hX : X0.size ≤ Z) (hpow : (s + 1) ^ (L + 1) ≤ X0)
    (hPP : P * P ≤ X0) (hP1 : P ≤ X0) (hM : M ≤ X0) (hL : L + 1 ≤ X0) (hs : s ≤ X0)
    (hk : Enum.card κ ≤ X0) (hZ : 2 ≤ Z) (hLZ : L.size + 1 ≤ Z)
    (hZ1 : Zof ((Q + 1) * (Enum.card (TgR L s κ) * 1 + 1)) (Nat.factorial (L + 1)) ≤ Z)
    (hZ2 : (Enum.card (TgR L s κ) * (Q * (Enum.card (TgR L s κ) * 1 + 1)) + Q + B +
      Enum.card (TgR L s κ) + 2).size ≤ Z)
    (hcX : (Enum.card (TgR L s κ)).size ≤ Z) (hcR : (Enum.card (RecT Q B)).size ≤ Z) :
    (rowWord₁C (s := s) P K₁ K₂ Q B a₀ t off).cost ≤
      rowWordOps L s P.size (Enum.card (TgR L s κ)) (CEnum.dsteps (TgR L s κ))
        (CEnum.dsteps (RecT Q B)) K₁ K₂ * uN Z := by
  obtain ⟨hmd, hma, hmc⟩ := rowMass_facts P t hX hs hL hk hZ hLZ
  have c0 := rowShared_le P t hX hpow hPP hP1 hM hL hs
  have c1 := recWord₁C_cost_le K₁ K₂ Q B (massC := rowMassC (decodeQC (s := s) P (-t.1)) t)
    (phC := fun _ => ⟨0, 0⟩) (codeC := codeRowC (L := L) (s := s) (K₁ := K₁) a₀) id off
    (Dm := Nat.factorial (L + 1)) (A := 1) (Am := (L + 2) * uN Z) (Aph := 0)
    (Acd := (2 * CEnum.dsteps (TgR L s κ) + 5 * K₁) * uN Z) (Nat.factorial_pos _) hmd hma hmc
    (fun _ => le_rfl) (fun _ => NeZero.pos B)
    (fun g => zcodeCost_le (TgR L s κ) K₁ (ix₀ a₀) g hcX hZ) hZ1 hZ2 hcX hcR hZ
  simp only [rowWord₁C, Cnt.cost_mk]
  have e : rowWordOps L s P.size (Enum.card (TgR L s κ)) (CEnum.dsteps (TgR L s κ))
      (CEnum.dsteps (RecT Q B)) K₁ K₂ * uN Z =
      (L + 1 + decOps L s P.size + L ^ 2 + 3) * uN Z + Enum.card (TgR L s κ) * ((L + 2) * uN Z) +
        (8 * Enum.card (TgR L s κ) + 4 + CEnum.dsteps (TgR L s κ) + CEnum.dsteps (RecT Q B) +
          2 * K₂) * uN Z + (2 * CEnum.dsteps (TgR L s κ) + 5 * K₁) * uN Z + uN Z := by
    unfold rowWordOps; ring
  omega

theorem rowWord₂C_cost_le (K₁ K₂ Q B : ℕ) [NeZero B] (a₀ : κ) (t : Grid M L × (Fin (L + 1) × κ))
    (lb : Fin K₁ → ZMod 2) {X0 Z : ℕ} (hX : X0.size ≤ Z) (hpow : (s + 1) ^ (L + 1) ≤ X0)
    (hPP : P * P ≤ X0) (hP1 : P ≤ X0) (hM : M ≤ X0) (hL : L + 1 ≤ X0) (hs : s ≤ X0)
    (hk : Enum.card κ ≤ X0) (hZ : 2 ≤ Z) (hLZ : L.size + 1 ≤ Z) (hKZ : K₁ + 1 ≤ Z)
    (hZ1 : Zof ((Q + 1) * (Enum.card (TgR L s κ) * 1 + 1)) (Nat.factorial (L + 1)) ≤ Z)
    (hZ2 : (Enum.card (TgR L s κ) * (Q * (Enum.card (TgR L s κ) * 1 + 1)) + Q + B +
      Enum.card (TgR L s κ) + 2).size ≤ Z)
    (hcX : (Enum.card (TgR L s κ)).size ≤ Z) (hcR : (Enum.card (RecT Q B)).size ≤ Z) :
    (rowWord₂C (s := s) P K₁ K₂ Q B a₀ t lb).cost ≤
      rowWordOps L s P.size (Enum.card (TgR L s κ)) (CEnum.dsteps (TgR L s κ))
        (CEnum.dsteps (RecT Q B)) K₁ K₂ * uN Z := by
  obtain ⟨hmd, hma, hmc⟩ := rowMass_facts P t hX hs hL hk hZ hLZ
  have c0 := rowShared_le P t hX hpow hPP hP1 hM hL hs
  have c1 := recWord₂C_cost_le K₁ K₂ Q B (massC := rowMassC (decodeQC (s := s) P (-t.1)) t)
    (phC := fun _ => ⟨0, 0⟩) (decC := decRowC (L := L) (s := s) (K₁ := K₁) a₀) lb
    (Dm := Nat.factorial (L + 1)) (A := 1) (Am := (L + 2) * uN Z) (Aph := 0)
    (Adec := (2 * CEnum.dsteps (TgR L s κ) + 5 * K₁ + 1) * uN Z) (Nat.factorial_pos _) hmd hma
    hmc (fun _ => le_rfl) (fun _ => NeZero.pos B)
    (fun w => zdecCost_le (TgR L s κ) K₁ (ix₀ a₀) w hcX hKZ hZ) hZ1 hZ2 hcX hcR hZ
  simp only [rowWord₂C, Cnt.cost_mk]
  have e : rowWordOps L s P.size (Enum.card (TgR L s κ)) (CEnum.dsteps (TgR L s κ))
      (CEnum.dsteps (RecT Q B)) K₁ K₂ * uN Z =
      (L + 1 + decOps L s P.size + L ^ 2 + 3) * uN Z + Enum.card (TgR L s κ) * ((L + 2) * uN Z) +
        (8 * Enum.card (TgR L s κ) + 4 + CEnum.dsteps (TgR L s κ) + CEnum.dsteps (RecT Q B) +
          2 * K₂) * uN Z + (2 * CEnum.dsteps (TgR L s κ) + 5 * K₁ + 1) * uN Z := by
    unfold rowWordOps; ring
  omega

theorem permWordC_cost_le (K₁ K₂ : ℕ) (π : Equiv.Perm (κ ⊕ Fin s)) (inv : Bool)
    (x : TgR L s κ) {Z : ℕ} (hc : (Enum.card (TgR L s κ)).size ≤ Z) (hZ : 2 ≤ Z) :
    (permWordC K₁ K₂ π inv x).cost ≤ (CEnum.dsteps (TgR L s κ) + 2 * K₁ + K₂) * uN Z := by
  simp only [permWordC, Cnt.cost_mk]
  have h1 := enumCodeCost_le (TgR L s κ) K₁ (if inv = true then
    (Equiv.sumCongr π (Equiv.refl (Fin L))).symm x else Equiv.sumCongr π (Equiv.refl (Fin L)) x)
    hc hZ
  have h2 := Nat.mul_le_mul_left K₂ (cN_one_le hZ)
  have e : (CEnum.dsteps (TgR L s κ) + 2 * K₁ + K₂) * uN Z =
      (CEnum.dsteps (TgR L s κ) + 2 * K₁) * uN Z + K₂ * uN Z := by ring
  omega

end WordBound

section PermBound

variable {k s : ℕ}

theorem selRows_length' {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (X : Matrix ρ (Fin s) QC)
    (rows : List ρ) (dflt : ρ) (d : ℕ) : ∀ j, (selRows X rows dflt d j).length = j
  | 0 => rfl
  | j + 1 => by simp [selRows, selRows_length' X rows dflt d j]

theorem permC_cost_le (I : List (Fin k ⊕ Fin s)) (hI : I.length = s) {Z : ℕ}
    (hd : (k + s).size ≤ Z) :
    (permC I).cost ≤ ((k + s) * s + 2 * (k + s) ^ 2 + 2 * (k + s) + 1) * uN Z := by
  simp only [permC, permCost, Cnt.cost_mk, hI]
  have h1 := cIdx_le_uN hd
  have h2 : cN (k + s) (k + s) ≤ uN Z := cN_le_uN hd hd
  have e : ((k + s) * s + 2 * (k + s) ^ 2 + 2 * (k + s) + 1) * uN Z =
      (k + s) * (s * uN Z) + 2 * (k + s) ^ 2 * uN Z + uN Z + 2 * (k + s) * uN Z := by ring
  have c1 : (k + s) * (s * cIdx (k + s)) ≤ (k + s) * (s * uN Z) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
  have c2 : 2 * (k + s) ^ 2 * cIdx (k + s) ≤ 2 * (k + s) ^ 2 * uN Z := Nat.mul_le_mul_left _ h1
  have c3 : 2 * (k + s) * cIdx (k + s) ≤ 2 * (k + s) * uN Z := Nat.mul_le_mul_left _ h1
  omega

end PermBound

/-! ### The counted codes of the column labels -/

section ColCodes

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ] [CEnum κ]

/-- The counted code of the column labels. -/
def codeColC (a₀ : κ) {L K₁ : ℕ} (g : TgC L κ) : Cnt (Fin K₁ → ZMod 2) :=
  ⟨codeCol (L := L) (K₁ := K₁) a₀ g, zcodeCost (TgC L κ) K₁ ((0, a₀), false) g⟩

/-- The counted decoder of the column label words. -/
def decColC (a₀ : κ) {L K₁ : ℕ} (w : Fin K₁ → ZMod 2) : Cnt ((Fin (L + 1) × κ) ⊕ Unit) :=
  ⟨decCol (L := L) (K₁ := K₁) a₀ w, zdecCost (TgC L κ) K₁ ((0, a₀), false) w⟩

theorem codeColC_cost_le (a₀ : κ) {L K₁ Z : ℕ} (g : TgC L κ)
    (hc : (Enum.card (TgC L κ)).size ≤ Z) (hZ : 2 ≤ Z) :
    (codeColC (K₁ := K₁) a₀ g).cost ≤ (2 * CEnum.dsteps (TgC L κ) + 5 * K₁) * uN Z :=
  zcodeCost_le (TgC L κ) K₁ ((0, a₀), false) g hc hZ

theorem decColC_cost_le (a₀ : κ) {L K₁ Z : ℕ} (w : Fin K₁ → ZMod 2)
    (hc : (Enum.card (TgC L κ)).size ≤ Z) (hK : K₁ + 1 ≤ Z) (hZ : 2 ≤ Z) :
    (decColC (L := L) a₀ w).cost ≤ (2 * CEnum.dsteps (TgC L κ) + 5 * K₁ + 1) * uN Z :=
  zdecCost_le (TgC L κ) K₁ ((0, a₀), false) w hc hK hZ

end ColCodes

end Exec

end LinearQuerySynthesis
