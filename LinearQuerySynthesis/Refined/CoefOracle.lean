/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.StageX
import LinearQuerySynthesis.Refined.IvCoef
import LinearQuerySynthesis.Refined.AddrSem
import LinearQuerySynthesis.Refined.BinOracle

/-!
# The Boolean oracle with coefficient records (Appendix H.4)

The coefficient rotations of `IvCoef.lean` read signed coefficients from the record words, while
the oracle of `BinOracle.lean` (and its certified generator) supplies binary-angle records. This
file defines the Boolean oracle whose record words are the coefficient records `CoefR.cwC`, and
states which word it returns at an interval-flag site for every label.

* **The words of the physical family are the coefficient record words**: `stageWordRX_famX`: at
  every lookup site, the stage with coefficient rotations (`IvC.famX`) reads the word of the
  `PrepFam` `CoefR.famCE` at the register with the rotation workspace forgotten (`projS`). The
  workspace is therefore never part of an address.
* **The words at an interval-flag site**: `wordF₁_famCE`: the first lookup of a preparation, at
  every offset `t`, returns the code of the label `x` owning `t` followed by the coefficient record
  word of `x` (`cwC_eq`: the record code of `(l_x, d_x, k_x)`, the width `h_{d_x}`, the flag
  coefficients `flagCN`, `flagSN` and the phase coefficients `phCN`, `phSN`); the owning label is
  never empty (`ivLabel_len_pos`), so its flag coefficients are within `2^{-r}` of the cosine and
  sine of `θ_{d_x}/2` (`flagCN_err`, `flagSN_err`). `wordF₂_famCE`: the second lookup, at every label
  word, returns `0` followed by the coefficient record word of the decoded label; for an empty label
  the flag fields are `(h, a, b) = (0, 2^r, 0)` (`coefFields_empty`), the identity, and the
  rotation is disabled anyway (no offset lies below `0`).
* **The oracle**: `PrmC.oracleBitC n p r U_in`: the refined Boolean oracle with the coefficient
  records of precision `r` (`PrmC.famC`), on `PrmC.widthC` address bits; `oracleBitC_apply`: at the
  address of mask `m`, site `t`, data index `u` and register number `v` the bit is the parity of `m`
  with the word `WTopC t v`; **`oracleC_site`**: at an address with the tag of a site of level `j`
  the bit is the parity of the mask with the level-`j` word of the matrix reached along the
  address's history; **`oracleC_flagSite`**: at the first lookup site of the input column
  preparation of level `i + 1`, that word is the coefficient word of `wordF₁_famCE`.
* **Queries**: each lookup is one parity query (`oracleN`), whatever the word length, so the
  coefficient records use exactly the lookups of the binary-angle records: `26` per stage, in
  either direction (`Bin.queries_stageCX`, `Bin.queries_stageCX_adj`).

**The change to the classical generator.** The record part `recCode (l, d, k)` and the width field
`h_d` are unchanged. The `b`-bit flag residue `m_d` (`flagRes`, computed by an angle search) is
replaced by four signed fields of `r + 2` bits: `flagCN r d = ⌊2^r √((4d - 2^h)/(4d))⌋`,
`flagSN r d = ⌊2^r √(2^h/(4d))⌋` (one quotient and one integer square root each,
`Coeffs.sqrtRatio`; `CoefR.flagCN`, `CoefR.flagSN`), and `phCN r β k`,
`phSN r β k` (the evaluator's root `rootQ` raised to `k` by `qpow` at `r + 2β + 10` bits, rounded
and clamped, `CoefR.phCN`, `CoefR.phSN`). `CoefGen.lean` gives these computations as counted
programs.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

namespace CoefO

open Matrix PrepX

/-! ### The owning label of an offset is nonempty -/

theorem ivLabel_len_pos {X : Type*} [Fintype X] [DecidableEq X] {n Q : ℕ} (e : X ≃ Fin n)
    (d : X → ℕ) (hd : ∑ x, d x = Q) (t : Fin Q) : 0 < d (ivLabel e d hd t) :=
  ((ivEquiv e d hd).symm t).2.pos

/-! ### The coefficient record words -/

section Words

variable {q K₂ Kh r β B : ℕ} [NeZero B]

/-- **The coefficient record word**: the record code, the width, the flag coefficients and the
phase coefficients. -/
theorem cwC_eq (ρ : RecT (2 ^ q) B) :
    CoefR.cwC K₂ (2 ^ q) B Kh r β ρ = Fin.append (recCode K₂ (2 ^ q) B ρ)
      (CoefR.coefW Kh r (flagH ρ.2.1) (CoefR.flagCN r ρ.2.1) (CoefR.flagSN r ρ.2.1)
        (CoefR.phCN r β ρ.2.2) (CoefR.phSN r β ρ.2.2)) := rfl

/-- **The gate fields of an empty interval**: width `0`, flag coefficients `(2^r, 0)` (the
identity); the phase fields are those of the record's residue. -/
theorem coefFields_empty (k : ℕ) :
    CoefR.coefFields Kh r β 0 k =
      CoefR.coefW Kh r 0 (2 ^ r) 0 (CoefR.phCN r β k) (CoefR.phSN r β k) := by
  simp [CoefR.coefFields, CoefR.flagCN_zero, CoefR.flagSN_zero]

variable {X : Type*} [Fintype X] [DecidableEq X] [Enum X] {Tg : Type*} {K₁ : ℕ}

theorem recOfR_len (rc : Recs X) (hr : rc.Valid (2 ^ q) B) (x : X) :
    ((recOfR (2 ^ q) B rc x).2.1 : ℕ) = rc.len x := by
  simp only [recOfR, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (d_le_sum' _ hr.1 x))

theorem recOfR_ph (rc : Recs X) (hr : rc.Valid (2 ^ q) B) (x : X) :
    ((recOfR (2 ^ q) B rc x).2.2 : ℕ) = rc.ph x := by
  simp only [recOfR, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (hr.2 x)

variable (hrec : (2 ^ q + 1) * (2 ^ q + 1) * B ≤ 2 ^ K₂)

/-- **The word of the first lookup at an interval-flag site**: for valid records and every offset
`t`, the code of the label `x` owning `t`, then the coefficient record word of `x`, whose length is
positive. -/
theorem wordF₁_famCE (code : Tg → Fin K₁ → ZMod 2) (rc : Recs X) (hr : rc.Valid (2 ^ q) B)
    (lg : X → Tg) (t : Fin (2 ^ q)) :
    wordF₁ (CoefR.famCE q K₂ Kh r β B hrec) code rc lg t =
      Fin.append (code (lg (ivLabel Enum.equiv rc.len hr.1 t)))
        (Fin.append (recCode K₂ (2 ^ q) B (recOfR (2 ^ q) B rc (ivLabel Enum.equiv rc.len hr.1 t)))
          (CoefR.coefFields Kh r β (rc.len (ivLabel Enum.equiv rc.len hr.1 t))
            (rc.ph (ivLabel Enum.equiv rc.len hr.1 t)))) ∧
      0 < rc.len (ivLabel Enum.equiv rc.len hr.1 t) := by
  refine ⟨?_, ivLabel_len_pos _ _ _ _⟩
  rw [wordF₁, dite_eq_left hr.1]
  congr 1
  show CoefR.cwC K₂ (2 ^ q) B Kh r β _ = _
  rw [CoefR.cwC, CoefR.coefFields, CoefR.coefFields, recOfR_len rc hr, recOfR_ph rc hr]

/-- **The word of the second lookup at an interval-flag site**: at every label word `lb`, `0`
followed by the coefficient record word of the decoded label (for an empty label, the gate fields
of `coefFields_empty`). -/
theorem wordF₂_famCE (dec : (Fin K₁ → ZMod 2) → X) (rc : Recs X) (hr : rc.Valid (2 ^ q) B)
    (lb : Fin K₁ → ZMod 2) :
    wordF₂ (CoefR.famCE q K₂ Kh r β B hrec) dec rc lb =
      Fin.append 0 (Fin.append (recCode K₂ (2 ^ q) B (recOfR (2 ^ q) B rc (dec lb)))
        (CoefR.coefFields Kh r β (rc.len (dec lb)) (rc.ph (dec lb)))) := by
  rw [wordF₂]
  congr 1
  show CoefR.cwC K₂ (2 ^ q) B Kh r β _ = _
  rw [CoefR.cwC, CoefR.coefFields, CoefR.coefFields, recOfR_len rc hr, recOfR_ph rc hr]

end Words

/-! ### The stage with coefficient rotations reads these words -/

section Proj

variable {L nR s K₁ KW Q : ℕ} {κ CW : Type*} (r : ℕ)

/-- The scratch with the rotation workspace forgotten. -/
def projScr (x : ScrX K₁ KW Q (IvC.FW r)) : ScrF K₁ KW Q := (x.1, (x.2.1, x.2.2.2.2))

/-- **The stage register with the rotation workspace forgotten.** -/
def projS (y : SRegX L nR s K₁ KW Q (IvC.FW r) κ CW) : SRegF L nR s K₁ KW Q κ CW :=
  ((y.1.1, ((y.1.2.1.1, (y.1.2.1.2.1, projScr r y.1.2.1.2.2)),
    (projScr r y.1.2.2.1, y.1.2.2.2))), y.2)

variable {T : Type*} [DecidableEq T] {q K₂ Kh β : ℕ} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Enum κ] (hrec : (2 ^ q + 1) * (2 ^ q + 1) * 2 ^ β ≤ 2 ^ K₂) (hKh : flagH (2 ^ q) < 2 ^ Kh)

/-- **The physical stage reads the coefficient record words**: at every site and every register,
the word of the stage with coefficient rotations is the word of `CoefR.famCE` at the register with
the rotation workspace forgotten. -/
theorem stageWordRX_famX (tg : Fin 8 → T) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)) (π : Equiv.Perm (κ ⊕ Fin s))
    (Gch : BGrid L nR → T → CW → Fin (K₁ + (K₂ + CoefR.KC Kh r)) → ZMod 2) (t : T)
    (y : SRegX L nR s K₁ (K₂ + CoefR.KC Kh r) (2 ^ q) (IvC.FW r) κ CW) :
    stageWordRX (IvC.famX q K₂ Kh r β hrec hKh) tg a₀ rcIn rcOut rr π Gch t y =
      stageWordRF (CoefR.famCE q K₂ Kh r β (2 ^ β) hrec) tg a₀ rcIn rcOut rr π Gch t (projS r y) :=
  rfl

end Proj

/-! ### The words of the refined levels at a stage site -/

section Site

variable {J L nR K₁ KW Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) {d₀ : ℕ}
  (hd0 : 1 ≤ d₀) {s : ℕ → ℕ}
  (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- **The word of level `i + 1` at the first lookup of the input column preparation**: for a register
number `v` whose encoder part is in range, the word is the first-lookup word of `F` for the column
records of the decoded index and phase, at the decoded column offset. -/
theorem WB_colIn_site (i : ℕ) (o : EvalTree L nR d₀ s (i + 1)) (v : ℕ)
    (hv : v / cRB L nR K₁ KW Q d₀ s i <
      Enum.card (EncReg L nR (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q) (ScrF K₁ KW Q))) :
    haveI : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
    WB J F L nR K₁ d₀ hd0 s RR (i + 1) o (tgAt J i 0) v =
      wordF₁ F (codeCol (0 : Fin (dimR d₀ s i)))
        (o.1.colIn (Enum.equiv.symm ⟨v / cRB L nR K₁ KW Q d₀ s i, hv⟩ :
          EncReg L nR (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q) (ScrF K₁ KW Q)).1
          (Enum.equiv.symm ⟨v / cRB L nR K₁ KW Q d₀ s i, hv⟩ :
            EncReg L nR (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q) (ScrF K₁ KW Q)).2.1.1.1)
        (lgC (0 : Fin (dimR d₀ s i)))
        (Enum.equiv.symm ⟨v / cRB L nR K₁ KW Q d₀ s i, hv⟩ :
          EncReg L nR (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q) (ScrF K₁ KW Q)).2.1.2.2.2.1 := by
  have : NeZero (dimR d₀ s i) := ⟨by have := dimR_pos s hd0 i; omega⟩
  simp only [WB, stageWordNF, hv, ↓reduceDIte]
  rw [stageWordRF_tg F (tgAt_injective J i)]
  rfl

end Site

/-! ### The oracle at the parameters of the refined construction -/

namespace PrmC

variable (n p r : ℕ)

/-- The width of the coefficient record words: the record part and the gate fields. -/
abbrev KWC : ℕ := Prm.K₂ n p + CoefR.KC (Prm.Kh n p) r

/-- **The `PrepFam` of the coefficient records at the parameters of Theorem A.2** (`B = 2^{D+3}`). -/
noncomputable def famC : PrepFam (KWC n p r) (Prm.Q n p) (Prm.B n p) :=
  CoefR.famCE (Prm.qQ n p) (Prm.K₂ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.B n p) (Prm.ok n p).hrec

/-- The number of register values of the level-`J` circuit with coefficient records. -/
def cRTopC : ℕ :=
  cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (KWC n p r) (Prm.Q n p) (Prm.d₀ n) (Prm.s n) (Prm.J n)

/-- The word function of the level-`J` circuit with coefficient records. -/
noncomputable def WTopC :
    PrmB.Tree n p → Fin (Prm.J n + 1) × Fin 8 → ℕ → Fin (Prm.K₁ n p + KWC n p r) → ZMod 2 :=
  WB (Prm.J n) (famC n p r) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n) (Prm.ok n p).hd0
    (Prm.s n) (PrmB.RR n p) (Prm.J n)

/-- The address width of the oracle with coefficient records. -/
abbrev widthC : ℕ := Prm.K₁ n p + KWC n p r + addrW (Prm.J n) (2 ^ n) (cRTopC n p r)

/-- **The Boolean oracle with coefficient records**: the refined oracle of `BinOracle.lean` with the
record words `CoefR.cwC` of precision `r`. The evaluator is the same (`PrmB.qEval`); only the record
words, and hence the register numbering and the address width, change. -/
noncomputable def oracleBitC (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (widthC n p r) → ZMod 2) : ZMod 2 :=
  oracleN (Prm.J n) (Prm.K₁ n p + KWC n p r) (2 ^ n) (cRTopC n p r)
    (WTopC n p r (PrmB.qEval n p (Prm.inQC n p Uin))) a

/-- The binary address with mask `mask` and number `v`. -/
def addrOfC (mask v : ℕ) : Fin (widthC n p r) → ZMod 2 :=
  Fin.append (natBits (Prm.K₁ n p + KWC n p r) mask)
    (natBits (addrW (Prm.J n) (2 ^ n) (cRTopC n p r)) v)

/-- **What the oracle bit is**: at the address with mask `mask`, lookup site `t`, data index
`u < 2^n` and register number `v < c_R`, the parity of the mask with the word `WTopC t v`. One query
per lookup, whatever the length of the word. -/
theorem oracleBitC_apply (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (mask : ℕ) (t : Fin (Prm.J n + 1) × Fin 8) {u v : ℕ} (hu : u < 2 ^ n) (hv : v < cRTopC n p r) :
    oracleBitC n p r Uin (addrOfC n p r mask (v + cRTopC n p r * (u + 2 ^ n * tagIdx (Prm.J n) (some t)))) =
      dot (WTopC n p r (PrmB.qEval n p (Prm.inQC n p Uin)) t v) (natBits _ mask) :=
  oracleN_apply _ _ t hu hv

/-- The number of an address. -/
def numOfC (a : Fin (widthC n p r) → ZMod 2) : ℕ :=
  bitsNat fun i : Fin (addrW (Prm.J n) (2 ^ n) (cRTopC n p r)) => a (Fin.natAdd _ i)

/-- The mask of an address. -/
def maskOfC (a : Fin (widthC n p r) → ZMod 2) : Fin (Prm.K₁ n p + KWC n p r) → ZMod 2 :=
  fun i => a (Fin.castAdd _ i)

/-- The matrix of level `l` along the history of the register number `v`. -/
noncomputable def matAtC (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (v : ℕ)
    (l : ℕ) : ChainC.Mat (Prm.d₀ n) (Prm.s n) l :=
  AddrS.histM (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
    (AddrS.zOf (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (KWC n p r) (Prm.Q n p) (Prm.d₀ n) (Prm.s n) v)
    (Prm.J n) (Prm.toTopQ n (Prm.inQC n p Uin)) l

theorem cRB_posC (i : ℕ) :
    0 < cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (KWC n p r) (Prm.Q n p) (Prm.d₀ n) (Prm.s n) i :=
  AddrS.cRB_pos (Prm.ok n p).hd0 (Nat.pos_of_ne_zero (NeZero.ne _)) i

/-- **The oracle bit at a lookup site**: at an address whose number has the tag `8 j + c`, the bit
is the parity of the mask with the word of the level-`j` tree of the matrix reached along the
address's history. -/
theorem oracleC_site (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (widthC n p r) → ZMod 2) {j : ℕ} {c : Fin 8} (hj : j ≤ Prm.J n)
    (htag : numOfC n p r a / (2 ^ n * cRTopC n p r) = 8 * j + c) :
    oracleBitC n p r Uin a =
      dot (WB (Prm.J n) (famC n p r) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n)
        (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p) j
        (qTreeB (L := Prm.L n p) Exec.RowSelector.onePass (Prm.Q n p) (Prm.prec n p) (Prm.bB n p)
          (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0
          (Prm.s n) j (matAtC n p r Uin (numOfC n p r a) j))
        ((⟨j, by omega⟩ : Fin (Prm.J n + 1)), c)
        (numOfC n p r a % cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (KWC n p r) (Prm.Q n p)
          (Prm.d₀ n) (Prm.s n) j)) (maskOfC n p r a) := by
  have hlt : numOfC n p r a / (2 ^ n * cRTopC n p r) < (Prm.J n + 1) * 8 := by
    rw [htag]; have := c.2; omega
  have ht : (Enum.equiv.symm ⟨_, hlt⟩ : Fin (Prm.J n + 1) × Fin 8) =
      ((⟨j, by omega⟩ : Fin (Prm.J n + 1)), c) := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext ((AddrS.equiv_site hj c).trans htag.symm).symm
  show (if h : numOfC n p r a / (2 ^ n * cRTopC n p r) < (Prm.J n + 1) * 8 then
      dot (WTopC n p r (PrmB.qEval n p (Prm.inQC n p Uin)) (Enum.equiv.symm ⟨_, h⟩)
        (numOfC n p r a % cRTopC n p r)) (maskOfC n p r a) else 0) = _
  simp only [hlt, ↓reduceDIte, ht]
  have hd := AddrS.WB_desc (famC n p r) (Prm.ok n p).hd0 (PrmB.RR n p) (PrmB.Kf n) (Prm.Q n p)
    (Prm.prec n p) (Prm.bB n p) (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (numOfC n p r a)
    (fun i _ => cRB_posC n p r i) ((⟨j, by omega⟩ : Fin (Prm.J n + 1)), c) rfl (Prm.J n) hj le_rfl
    (Prm.toTopQ n (Prm.inQC n p Uin))
  exact congrArg (fun w => dot w (maskOfC n p r a)) hd

/-- **The oracle bit at the interval-flag site of the input column preparation of level `i + 1`**:
the parity of the mask with the first-lookup word of the coefficient records (`wordF₁_famCE`) for
the column records of the decoded index and phase, at the decoded column offset. -/
theorem oracleC_flagSite (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (widthC n p r) → ZMod 2) {i : ℕ} (hi : i + 1 ≤ Prm.J n)
    (htag : numOfC n p r a / (2 ^ n * cRTopC n p r) = 8 * (i + 1) + (0 : Fin 8))
    (hv : numOfC n p r a % cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (KWC n p r) (Prm.Q n p)
        (Prm.d₀ n) (Prm.s n) (i + 1) /
          cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (KWC n p r) (Prm.Q n p) (Prm.d₀ n) (Prm.s n) i <
      Enum.card (EncReg (Prm.L n p) (fieldDeg n) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i))
        (WcTF (Prm.K₁ n p) (KWC n p r) (Prm.Q n p)) (ScrF (Prm.K₁ n p) (KWC n p r) (Prm.Q n p)))) :
    haveI : NeZero (dimR (Prm.d₀ n) (Prm.s n) i) :=
      ⟨by have := dimR_pos (Prm.s n) (Prm.ok n p).hd0 i; omega⟩
    oracleBitC n p r Uin a =
      dot (wordF₁ (famC n p r) (codeCol (0 : Fin (dimR (Prm.d₀ n) (Prm.s n) i)))
        ((qTreeB (L := Prm.L n p) Exec.RowSelector.onePass (Prm.Q n p) (Prm.prec n p) (Prm.bB n p)
          (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0
          (Prm.s n) (i + 1) (matAtC n p r Uin (numOfC n p r a) (i + 1))).1.colIn
            (Enum.equiv.symm ⟨_, hv⟩ : EncReg (Prm.L n p) (fieldDeg n) (Prm.s n (i + 1))
              (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WcTF (Prm.K₁ n p) (KWC n p r) (Prm.Q n p))
              (ScrF (Prm.K₁ n p) (KWC n p r) (Prm.Q n p))).1
            (Enum.equiv.symm ⟨_, hv⟩ : EncReg (Prm.L n p) (fieldDeg n) (Prm.s n (i + 1))
              (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WcTF (Prm.K₁ n p) (KWC n p r) (Prm.Q n p))
              (ScrF (Prm.K₁ n p) (KWC n p r) (Prm.Q n p))).2.1.1.1)
        (lgC (0 : Fin (dimR (Prm.d₀ n) (Prm.s n) i)))
        (Enum.equiv.symm ⟨_, hv⟩ : EncReg (Prm.L n p) (fieldDeg n) (Prm.s n (i + 1))
          (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WcTF (Prm.K₁ n p) (KWC n p r) (Prm.Q n p))
          (ScrF (Prm.K₁ n p) (KWC n p r) (Prm.Q n p))).2.1.2.2.2.1) (maskOfC n p r a) := by
  have : NeZero (dimR (Prm.d₀ n) (Prm.s n) i) :=
    ⟨by have := dimR_pos (Prm.s n) (Prm.ok n p).hd0 i; omega⟩
  rw [oracleC_site n p r Uin a hi htag]
  congr 1
  have ht : (((⟨i + 1, by omega⟩ : Fin (Prm.J n + 1)), (0 : Fin 8)) : Fin (Prm.J n + 1) × Fin 8) =
      tgAt (Prm.J n) i 0 := by
    ext
    · rw [tgAt_fst hi]
    · rfl
  rw [ht]
  exact WB_colIn_site (famC n p r) (Prm.ok n p).hd0 (PrmB.RR n p) i _ _ hv

end PrmC

end CoefO

end Bin

end Refined

end LinearQuerySynthesis
