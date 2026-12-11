import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.WordA
import LinearQuerySynthesis.Consistency.Generation.CampW9i.TermGlueA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9d.OracleARead
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefBlkA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA
import LinearQuerySynthesis.Consistency.Generation.CampW9e.TermValA
import LinearQuerySynthesis.Consistency.PromiseA2WireTerm
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW


/-!
# The new terminal stage computes the new oracle at depth `0`

`Bin.OWA.oracleBitWireA` at a terminal address (unfolded via `word0A`, `word1A`, `par0A`, and `par1A` in this file) is
the parity of the mask with `wordA₁`/`wordA₂` of the level-`0` records and amplitudes of the column of
the address; the record words are `CoefA.cwA ρ z` (label code, `l`, `d`, a zero residue field, the
phase coefficients `CoefA.phA r z` of the amplitude `z`, see Appendix H.4 and
Appendix H.5, “Roots of unity and state preparation data”). The block's parities are those parities, because the block's selected entry and the numerators of `z` are positive
multiples of each other (`num_link`, `amp_sel`; the entry `U₀ i c` at scale `2^{e_T}`, `0` with
amplitude `0` at the failure label and on the columns `Fin L`).
-/

open scoped Matrix Matrix.Norms.L2Operator


namespace LinearQuerySynthesis

namespace Refined

namespace WireTAv

open SLC SLC.WExp XC Exec Bin ChainC WireT

/- The old and the new word lengths are opaque here: the terminal parameters `WireT.T` and `WireTA.T`
differ only in the field `W`, and unifying them field by field must not unfold `WT`, `WTA`. -/
attribute [local irreducible] WireT.WT WireTA.WTA

section Bridge

export _root_.LinearQuerySynthesis.Refined.WireCA (dot_cwA)

export _root_.LinearQuerySynthesis.Refined.WireCA (dot_cwA')

/-- The first lookup's word (`wordA₁`) at an offset in the interval of the label `x`. -/
theorem wordA₁_term {d K₁ KW Q B : ℕ} [NeZero d] [NeZero Q] [NeZero B]
    (cw : RecT Q B → QC → Fin KW → ZMod 2) (am : Fin d ⊕ Unit → QC)
    {ms : Fin d → ℚ} (hm : ∀ i, 0 ≤ ms i) (ph : Fin d → ℕ) (hS : TermS.cumF Q ms d ≤ Q)
    (t : Fin Q) (x : Fin d ⊕ Unit) (hx1 : TermS.leftOf Q ms x ≤ t)
    (hx2 : (t : ℕ) < TermS.leftOf Q ms x + TermS.lenOf Q ms x) :
    wordA₁ cw (codeT (d := d) (K₁ := K₁)) (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph) am lgT t =
      Fin.append (natBits K₁ (TermS.codeOf x))
        (cw (recOfR Q B (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph) x) (am x)) := by
  unfold wordA₁
  rw [dite_eq_left (TermS.ampRecs_sum Q hm ph hS)]
  have hl : ivLabel Enum.equiv (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph).len
      (TermS.ampRecs_sum Q hm ph hS) t = x :=
    TermS.ivLabel_eq _ _ _ t x (by rw [TermS.ampRecs_left Q hm]; exact hx1)
      (by rw [TermS.ampRecs_left Q hm, TermS.ampRecs_len]; exact hx2)
  rw [hl, TermS.codeT_lgT]

/-- **The block's numerators and those of `CoefA.numXY` are positive multiples of each other**: for
an entry `z` whose numerators at scale `2^e` are `X`, `Y`, `(den re · den im) X = 2^e (numXY z).1` and
the same for `Y` (`Rat.mul_den_eq_num`). -/
theorem num_link (z : QC) {X Y : ℤ} {e : ℕ} (hX : (X : ℚ) = z.re * 2 ^ e)
    (hY : (Y : ℚ) = z.im * 2 ^ e) :
    ((z.re.den : ℤ) * z.im.den) * X = 2 ^ e * (CoefA.numXY z).1 ∧
      ((z.re.den : ℤ) * z.im.den) * Y = 2 ^ e * (CoefA.numXY z).2 := by
  have h1 := Rat.mul_den_eq_num z.re
  have h2 := Rat.mul_den_eq_num z.im
  constructor
  · have : ((((z.re.den : ℤ) * z.im.den) * X : ℤ) : ℚ) = ((2 ^ e * (CoefA.numXY z).1 : ℤ) : ℚ) := by
      simp only [CoefA.numXY]
      push_cast
      rw [hX, ← h1]
      ring
    exact_mod_cast this
  · have : ((((z.re.den : ℤ) * z.im.den) * Y : ℤ) : ℚ) = ((2 ^ e * (CoefA.numXY z).2 : ℤ) : ℚ) := by
      simp only [CoefA.numXY]
      push_cast
      rw [hY, ← h2]
      ring
    exact_mod_cast this

end Bridge

section Output

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The mask read by the new block is the mask of the address. -/
theorem mask_hGA : ∀ (m : ℕ)
    (hm : m < Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)),
    WireTA.GTA n p r Uin a m = ((OW.maskW a ⟨m, hm⟩).val : ℤ) := fun m hm => by
  rw [GTA_inp a (show m < nT n p r by have : m < KMt n p r := hm; unfold nT; omega)]
  exact mask_hG a m hm

/-- **The selected entry of a word of the block and the numerators of the label's amplitude are
positive multiples of each other**: the entry `U₀ i c` of the column of the address at the label
`k < d` (its numerators at scale `2^{e_T}`, `WireT.repT_w`), and `0` with amplitude `0` at the
failure label and at the columns `Fin L`. -/
theorem amp_sel (hA : AddrP.AdmW n p Uin) (hx : Xv a < dT n + Prm.L n p) (k : ℕ) :
    ∃ c c' : ℤ, 0 < c ∧ 0 < c' ∧
      c * (if k < (WireTA.T n p r).d then (WireTA.T n p r).xsel (XnT (Uin := Uin) a) (rW a) k
        else 0) =
        c' * (CoefA.numXY (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx) ((WireTA.T n p r).lab k))).1 ∧
      c * (if k < (WireTA.T n p r).d then (WireTA.T n p r).xsel (YnT (Uin := Uin) a) (rW a) k
        else 0) =
        c' * (CoefA.numXY (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx) ((WireTA.T n p r).lab k))).2 := by
  have hd := d_pos (n := n)
  have hcO : (WireTA.T n p r).cOf (rW a) = Xv a := by
    have h : (WireT.T n p r).cOf (rW a) = Xc a := (rW_fields a).1
    have e : Xc a = Xv a := by unfold Xc; rw [ite_eq_left (by omega)]
    exact h.trans e
  have hzero : ∀ {X Y : ℤ}, X = 0 → Y = 0 → ∀ z : QC, z = 0 →
      ∃ c c' : ℤ, 0 < c ∧ 0 < c' ∧ c * X = c' * (CoefA.numXY z).1 ∧
        c * Y = c' * (CoefA.numXY z).2 := by
    rintro X Y rfl rfl z rfl
    exact ⟨1, 1, one_pos, one_pos, by simp [CoefA.numXY_zero], by simp [CoefA.numXY_zero]⟩
  by_cases hk : k < dT n
  · have hk' : k < (WireTA.T n p r).d := hk
    have hlab : (WireTA.T n p r).lab k = Sum.inl ⟨k, hk'⟩ := dite_eq_left hk'
    rw [hlab, ite_eq_left hk', ite_eq_left hk']
    unfold TmC.TPar.xsel
    rw [hcO]
    by_cases hX : Xv a < dT n
    · have hX' : Xv a < (WireTA.T n p r).d := hX
      have hcol : OW.colOf (dT n) (Prm.L n p) (Xv a) hx = Sum.inl ⟨Xv a, hX⟩ := dite_eq_left hX
      rw [hcol, ite_eq_left hX', ite_eq_left hX']
      obtain ⟨e1, e2⟩ := repT_w a hA ⟨k, hk⟩ ⟨Xv a, hX⟩
      obtain ⟨h1, h2⟩ := num_link _ e1 e2
      exact ⟨_, _, by positivity, by positivity, h1, h2⟩
    · have hX' : ¬ Xv a < (WireTA.T n p r).d := hX
      have hcol : OW.colOf (dT n) (Prm.L n p) (Xv a) hx = Sum.inr ⟨Xv a - dT n, by omega⟩ :=
        dite_eq_right hX
      rw [hcol, ite_eq_right hX', ite_eq_right hX']
      exact hzero rfl rfl _ rfl
  · have hk' : ¬ k < (WireTA.T n p r).d := hk
    have hlab : (WireTA.T n p r).lab k = Sum.inr () := dite_eq_right hk'
    rw [hlab, ite_eq_right hk', ite_eq_right hk']
    exact hzero rfl rfl _ (by
      generalize OW.colOf (dT n) (Prm.L n p) (Xv a) hx = col
      rcases col with j | l <;> rfl)

/-- The new oracle at a terminal address of kind `0` and column number `X < d₀ + L`. -/
theorem oracle_k0A (h0 : OW.depthW a = 0) (hx : Xv a < dT n + Prm.L n p)
    (hk : OW.kindW a = 0) :
    Bin.OWA.oracleBitWireA n p r Uin a =
      dot (wordA₁ (Bin.OWA.cwP n p r) (codeT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx))
        (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a) (OW.colOf (dT n) (Prm.L n p) (Xv a) hx))
        lgT (OW.offW a)) (OW.maskW a) := by
  rw [Bin.OWA.oracleBitWireA_term Uin a h0, hk]
  unfold Bin.OWA.termWA
  rw [dite_eq_left hx]
  unfold termWordRA
  rw [ite_eq_left rfl]
  rfl

/-- The new oracle at a terminal address of kind `1` and column number `X < d₀ + L`. -/
theorem oracle_k1A (h0 : OW.depthW a = 0) (hx : Xv a < dT n + Prm.L n p)
    (hk : OW.kindW a = 1) :
    Bin.OWA.oracleBitWireA n p r Uin a =
      dot (wordA₂ (Bin.OWA.cwP n p r) (decT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx))
        (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a) (OW.colOf (dT n) (Prm.L n p) (Xv a) hx))
        (OW.labW a)) (OW.maskW a) := by
  rw [Bin.OWA.oracleBitWireA_term Uin a h0, hk]
  unfold Bin.OWA.termWA
  rw [dite_eq_left hx]
  unfold termWordRA
  rw [ite_eq_right (by decide), ite_eq_left rfl]
  rfl

/-- The new oracle at a terminal address of a kind other than the two lookups is `0`. -/
theorem oracle_k2A (h0 : OW.depthW a = 0) (hk : 2 ≤ (OW.kindW a : ℕ)) :
    Bin.OWA.oracleBitWireA n p r Uin a = 0 := by
  rw [Bin.OWA.oracleBitWireA_term Uin a h0]
  unfold Bin.OWA.termWA
  split_ifs with hx
  · unfold termWordRA
    have h0' : OW.kindW a ≠ 0 := fun h => by rw [h] at hk; exact absurd hk (by decide)
    have h1' : OW.kindW a ≠ 1 := fun h => by rw [h] at hk; exact absurd hk (by decide)
    rw [ite_eq_right h0', ite_eq_right h1', dot_zero_left]
  · exact dot_zero_left _

/-- The new oracle at a terminal address of column number `X ≥ d₀ + L` is `0`. -/
theorem oracle_XA (h0 : OW.depthW a = 0) (hx : ¬ Xv a < dT n + Prm.L n p) :
    Bin.OWA.oracleBitWireA n p r Uin a = 0 := by
  rw [Bin.OWA.oracleBitWireA_term Uin a h0]
  unfold Bin.OWA.termWA
  rw [dite_eq_right hx]
  exact dot_zero_left _

/-- **The first lookup's word of the new oracle** at the terminal register of the address: the
label code, then `CoefA.cwA` of the label's record and amplitude. -/
theorem word0A (hA : AddrP.AdmW n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    wordA₁ (Bin.OWA.cwP n p r) (codeT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx))
        (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a) (OW.colOf (dT n) (Prm.L n p) (Xv a) hx))
        lgT (OW.offW a) =
      Fin.append (natBits (Prm.K₁ n p) (TermS.codeOf ((T n p r).lab
          ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)))))
        (Bin.OWA.cwP n p r
          (recOfR (Prm.Q n p) (Prm.B n p) (ampRecs (Prm.Q n p) (Enum.labels (Fin (dT n) ⊕ Unit))
            (msT (Uin := Uin) a) (phT (Uin := Uin) a))
            ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))))
          (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a) (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)
            ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))))) := by
  obtain ⟨-, e2, -⟩ := rW_fields a
  rw [recs_col_w a hA hx]
  have hm := msT_nonneg (Uin := Uin) a
  have hS' := hS_T_w a hA
  obtain ⟨hk, hk1, hk2⟩ := (T n p r).k1_spec (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)
    (by rw [e2]; exact (OW.offW a).2)
  have hl := (T n p r).leftOf_lab (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a) hk
  have hn := (T n p r).lenOf_lab (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a) hk
  have hx1 : TermS.leftOf (Prm.Q n p) (msT (Uin := Uin) a)
      ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) ≤
        ((OW.offW a : Fin _) : ℕ) :=
    le_of_le_of_eq (hl.trans_le hk1) e2
  have hx2 : ((OW.offW a : Fin _) : ℕ) <
      TermS.leftOf (Prm.Q n p) (msT (Uin := Uin) a)
        ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) +
      TermS.lenOf (Prm.Q n p) (msT (Uin := Uin) a)
        ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) := by
    have h1 : TermS.leftOf (2 ^ (T n p r).qQ)
          ((T n p r).msG (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))
          ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) +
        TermS.lenOf (2 ^ (T n p r).qQ)
          ((T n p r).msG (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))
          ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) =
        (T n p r).FN (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)
          ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)) := by
      rw [hl, hn]; omega
    exact (lt_of_eq_of_lt e2.symm hk2).trans_eq h1.symm
  exact wordA₁_term (Bin.OWA.cwP n p r)
    (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a) (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)) hm
    (phT (Uin := Uin) a) hS' (OW.offW a) _ hx1 hx2

/-- **The second lookup's word of the new oracle** at the terminal register of the address. -/
theorem word1A (hA : AddrP.AdmW n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    wordA₂ (Bin.OWA.cwP n p r) (decT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx))
        (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a) (OW.colOf (dT n) (Prm.L n p) (Xv a) hx))
        (OW.labW a) =
      Fin.append (natBits (Prm.K₁ n p) 0)
        (Bin.OWA.cwP n p r
          (recOfR (Prm.Q n p) (Prm.B n p) (ampRecs (Prm.Q n p) (Enum.labels (Fin (dT n) ⊕ Unit))
            (msT (Uin := Uin) a) (phT (Uin := Uin) a)) ((T n p r).lab ((T n p r).k2 (rW a))))
          (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a) (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)
            ((T n p r).lab ((T n p r).k2 (rW a))))) := by
  obtain ⟨-, -, e3⟩ := rW_fields a
  have hdec : decT (d := dT n) (K₁ := Prm.K₁ n p) (OW.labW a) =
      (T n p r).lab ((T n p r).k2 (rW a)) :=
    @AddrT.decT_labG (T n p r) (Prm.K₁ n p) instNeZero_dT (rW a) _ e3.symm
  rw [recs_col_w a hA hx, wordA₂, natBits_zero_word, hdec]

/-- **The parity of the first lookup's word with the mask is the first parity of the new block.** -/
theorem par0A (hA : AddrP.AdmW n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    ((dot (wordA₁ (Bin.OWA.cwP n p r) (codeT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx))
        (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a) (OW.colOf (dT n) (Prm.L n p) (Xv a) hx))
        lgT (OW.offW a)) (OW.maskW a)).val : ℤ) =
      WireTA.GTA n p r Uin a (TmA.oPW (WireTA.T n p r) (Prm.qQ n p) (oTm n p r)) % 2 := by
  rw [word0A a hA hx]
  obtain ⟨h1, h2, -⟩ := recOfR_amp (msT_nonneg (Uin := Uin) a) (phT_lt_w a hA) (hS_T_w a hA)
    ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)))
  obtain ⟨c, c', hc, hc', hX, hY⟩ :=
    amp_sel a hA hx ((WireTA.T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))
  refine (dot_cwA' (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r)
    (β := Prm.D n p + 3) _ _
    (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a) (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)
      ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))))
    h1 h2 (OW.maskW a) (WireTA.GTA n p r Uin a) (mask_hGA a)).trans ?_
  rw [(twAInA a hA).P1W_valA _ hc hc' hX hY]
  rfl

/-- **The parity of the second lookup's word with the mask is the second parity of the new
block.** -/
theorem par1A (hA : AddrP.AdmW n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    ((dot (wordA₂ (Bin.OWA.cwP n p r) (decT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx))
        (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a) (OW.colOf (dT n) (Prm.L n p) (Xv a) hx))
        (OW.labW a)) (OW.maskW a)).val : ℤ) =
      WireTA.GTA n p r Uin a (TmA.oPW (WireTA.T n p r) (Prm.qQ n p) (oTm n p r) + 1) % 2 := by
  rw [word1A a hA hx]
  obtain ⟨h1, h2, -⟩ := recOfR_amp (msT_nonneg (Uin := Uin) a) (phT_lt_w a hA) (hS_T_w a hA)
    ((T n p r).lab ((T n p r).k2 (rW a)))
  obtain ⟨c, c', hc, hc', hX, hY⟩ := amp_sel a hA hx ((WireTA.T n p r).k2 (rW a))
  refine (dot_cwA' (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r)
    (β := Prm.D n p + 3) _ _
    (termAmpQ (L := Prm.L n p) (U0 (Uin := Uin) a) (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)
      ((T n p r).lab ((T n p r).k2 (rW a))))
    h1 h2 (OW.maskW a) (WireTA.GTA n p r Uin a) (mask_hGA a)).trans ?_
  rw [(twAInA a hA).P2W_valA _ hc hc' hX hY, Prm.bsum_zero, zero_add]
  rfl

/-- **The output word of the stage**: validity, `v_X` and the tag selection of the block. -/
theorem GTA_out_val_w (hA : AddrP.AdmW n p Uin) :
    WireTA.GTA n p r Uin a (WireTA.outTA n p r) =
      (if OW.depthW a ≤ Prm.J n then 1 else 0) * (if Xv a ≤ dT n + Prm.L n p - 1 then 1 else 0) *
        ((if (OW.depthW a : ℤ) = 0 then 1 else 0) *
          ((if ((OW.kindW a : ℕ) : ℤ) = 0 then 1 else 0) *
              WireTA.GTA n p r Uin a (TmA.oPW (WireTA.T n p r) (Prm.qQ n p) (oTm n p r)) +
            (if ((OW.kindW a : ℕ) : ℤ) = 1 then 1 else 0) *
              WireTA.GTA n p r Uin a (TmA.oPW (WireTA.T n p r) (Prm.qQ n p) (oTm n p r) + 1))) := by
  rw [GTA_fin a, WireTA.finWA]
  simp only [WExp.eval]
  rw [GTA_valid_w a hA, GTA_vX_w a hA, (twAInA a hA).sel_val, GTA_depth_w a hA, GTA_kind_w a hA]

/-- **At every terminal address the stage outputs the bit of the wire oracle**, for every mask:
the two lookups at the columns `X < d₀ + L`, and `0` at the empty column numbers `X ≥ d₀ + L` and
at the kinds other than the two lookups. -/
theorem term_bitA' (hA : AddrP.AdmW n p Uin) (h0 : OW.depthW a = 0) :
    Bin.OWA.oracleBitWireA n p r Uin a = ((WireTA.GTA n p r Uin a (WireTA.outTA n p r) : ℤ) : ZMod 2) := by
  rw [GTA_out_val_w a hA, h0, ite_eq_left (Nat.zero_le _), Nat.cast_zero, ite_eq_left rfl, one_mul,
    one_mul]
  by_cases hx : Xv a < dT n + Prm.L n p
  · rw [ite_eq_left (show Xv a ≤ dT n + Prm.L n p - 1 by omega), one_mul]
    rcases (show (OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ 2 ≤ (OW.kindW a : ℕ) by omega)
      with hk | hk | hk
    · rw [hk, Nat.cast_zero, ite_eq_left rfl, ite_eq_right (by norm_num), one_mul, zero_mul,
        add_zero, oracle_k0A a h0 hx (Fin.ext hk), ← cast_mod2, ← par0A a hA hx, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    · rw [hk, Nat.cast_one, ite_eq_right (by norm_num), ite_eq_left rfl, zero_mul, one_mul,
        zero_add, oracle_k1A a h0 hx (Fin.ext hk), ← cast_mod2, ← par1A a hA hx, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    · rw [ite_eq_right (show ¬ ((OW.kindW a : ℕ) : ℤ) = 0 by omega),
        ite_eq_right (show ¬ ((OW.kindW a : ℕ) : ℤ) = 1 by omega), oracle_k2A a h0 hk]
      simp
  · have hd := d_pos (n := n)
    rw [ite_eq_right (show ¬ Xv a ≤ dT n + Prm.L n p - 1 by omega), zero_mul, oracle_XA a h0 hx]
    simp

/-- **Away from the terminal addresses** the stage outputs `0`. -/
theorem term_zeroA (hA : AddrP.AdmW n p Uin) (h0 : OW.depthW a ≠ 0) :
    WireTA.GTA n p r Uin a (WireTA.outTA n p r) = 0 := by
  rw [GTA_out_val_w a hA, ite_eq_right (show ¬ ((OW.depthW a : ℕ) : ℤ) = 0 by exact_mod_cast h0)]
  ring

end Output

end WireTAv

end Refined

end LinearQuerySynthesis
