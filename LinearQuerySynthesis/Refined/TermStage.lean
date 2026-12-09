/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrMain
import LinearQuerySynthesis.Refined.Compose
import LinearQuerySynthesis.FbCirc.TermOracle
import LinearQuerySynthesis.FbCirc.TermBit

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The terminal stage of the raw-address circuit

A word program read from the values of the first stage (`AddrP.prog`): the mask bits, the validity
bit, the level and kind digits of the tag, three digits of the terminal register (offset, label
word, column) and the words of the matrix of level `0` along the history of the address. It
rebuilds the register number expected by the terminal block of `TmC` (column, offset and the
little-endian value of the label word), runs that block, and outputs the validity bit times its
tag-selected parity.

* `AddrT.tP`, `AddrT.WT`: the parameters and the word length of the stage;
* `AddrT.progT`: the program on `nT` input words; `progT_ok`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrT

open SLC SLC.WExp XC Exec FbC Bin

section Params

variable (n p : ℕ)

/-- The mask width `K₁ + K_W`. -/
abbrev KMt : ℕ := Prm.K₁ n p + Prm.KW n p
/-- The terminal dimension. -/
abbrev dT : ℕ := Prm.d₀ n
/-- `log₂` of the number of scratch values read by the block: offset and label word. -/
abbrev eSc : ℕ := Prm.qQ n p + Prm.K₁ n p
/-- The bits of the register numbers of the block. -/
abbrev aT : ℕ := eSc n p + Prm.K₁ n p
/-- The scale of the matrix of level `0`. -/
abbrev eT : ℕ := PrmB.eS n p 0

/-- **The parameters of the terminal block** at word length `W`. -/
def tP (W : ℕ) : TmC.TPar where
  W := W
  A := aT n p
  d := dT n
  cR0 := (dT n + Prm.L n p) * 2 ^ eSc n p
  cTW := 2 ^ eSc n p
  eSc := eSc n p
  qQ := Prm.qQ n p
  eLb := Prm.qQ n p
  E := eT n p
  prec := Prm.prec n p
  bB := Prm.bB n p
  K₁ := Prm.K₁ n p
  K₂ := Prm.K₂ n p
  Kh := Prm.Kh n p
  bF := Prm.bF n p

/-- **The word length of the terminal stage**: the sum of the conditions of the block. -/
def WT : ℕ :=
  41 * (tP n p 0).V0 + dT n + Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p + 12 +
    (2 * (eT n p + 1) + (Prm.prec n p + 3) * (Prm.bB n p + 1) + 8) +
    (3 * GtC.Ks (Prm.qQ n p) (Prm.bF n p) + (GtC.pF (Prm.bF n p) + 3) * (Prm.bF n p + 1) + 8) +
    (aT n p + Prm.qQ n p + 4)

/-- The terminal block of the stage. -/
abbrev T : TmC.TPar := tP n p (WT n p)

theorem V0_eq : (T n p).V0 = (tP n p 0).V0 := rfl

/-! ### The inputs and the program -/

/-- The number of input words: the mask, six words, the matrix words. -/
abbrev nT : ℕ := KMt n p + 6 + 2 * (dT n * dT n)

/-- The matrix sources of the block: entry `(i, c)`, part `q` read from the matrix words (real
parts first, then imaginary parts). -/
def msrc (u : ℕ) : WExp :=
  if u < 2 * (dT n * dT n) then
    var (KMt n p + 6 + (if u % 2 = 0 then u / 2 else dT n * dT n + u / 2))
  else cst 0

/-- The words before the block: the bits of the label digit (big-endian), their little-endian
value `N`, and the register number `col 2^{e_Sc} + t + 2^q N`. -/
def preW (u : ℕ) : WExp :=
  if u < Prm.K₁ n p then XC.bitE (var (KMt n p + 4)) (Prm.K₁ n p - 1 - u)
  else if u = Prm.K₁ n p then sumF (Prm.K₁ n p) (fun i => mul (cst (2 ^ i)) (var (nT n p + i)))
  else add (mul (var (KMt n p + 5)) (cst (2 ^ eSc n p)))
    (add (var (KMt n p + 3)) (mul (cst (2 ^ Prm.qQ n p)) (var (nT n p + Prm.K₁ n p))))

/-- The position of the register number. -/
abbrev pr : ℕ := nT n p + Prm.K₁ n p + 1
/-- The position of the block. -/
abbrev oTm : ℕ := nT n p + Prm.K₁ n p + 2
/-- The position of the output. -/
abbrev outT : ℕ := oTm n p + (T n p).nTerm

/-- The output: the validity bit times the tag-selected parity of the block. -/
def finW : WExp := mul (var (KMt n p)) (var ((T n p).oT (oTm n p) + 2))

/-- **The program of the terminal stage.** -/
def progW : List WExp :=
  List.ofFn (fun u : Fin (Prm.K₁ n p + 2) => preW n p u) ++
    ((T n p).Term (pr n p) (KMt n p + 1) (KMt n p + 2) (msrc n p) (oTm n p) ++ [finW n p])

/-- The program as an extended let-program. -/
def progT : List XE := (progW n p).map XE.e

theorem progW_length : (progW n p).length = Prm.K₁ n p + 2 + (T n p).nTerm + 1 := by
  simp only [progW, List.length_append, List.length_ofFn, TmC.TPar.Term_length, List.length_singleton]
  omega

theorem progT_length : (progT n p).length = Prm.K₁ n p + 2 + (T n p).nTerm + 1 := by
  rw [progT, List.length_map, progW_length]

theorem outT_lt : outT n p < nT n p + (progT n p).length := by
  rw [progT_length]; unfold outT oTm; omega

/-! ### Well-formedness -/

theorem msrc_vars (u : ℕ) : (msrc n p u).VarsLt (oTm n p) := by
  unfold msrc
  split_ifs with h h2
  · show _ < _
    have : u / 2 < dT n * dT n := by omega
    unfold oTm nT; omega
  · show _ < _
    have : u / 2 < dT n * dT n := by omega
    unfold oTm nT; omega
  · trivial

theorem preW_vars (u : ℕ) (hu : u < Prm.K₁ n p + 2) : (preW n p u).VarsLt (nT n p + u) := by
  unfold preW
  split_ifs with h1 h2
  · exact XC.bitE_varsLt (show (var (KMt n p + 4)).VarsLt (nT n p + u) by
      show _ < _; unfold nT; omega) _
  · subst h2
    exact sumF_varsLt _ _ fun i hi => ⟨trivial, show nT n p + i < nT n p + Prm.K₁ n p by omega⟩
  · refine ⟨⟨show _ < _ by unfold nT; omega, trivial⟩, show _ < _ by unfold nT; omega,
      trivial, show _ < _ by omega⟩

theorem T_bB : 1 ≤ (T n p).bB := by show 1 ≤ Prm.bB n p; unfold Prm.bB; omega
theorem T_bF : 1 ≤ (T n p).bF := by show 1 ≤ Prm.bF n p; unfold Prm.bF; omega

theorem progW_ok : LetsOK (progW n p) (nT n p) := by
  unfold progW
  refine LetsOK_append (letsOK_ofFn fun u => preW_vars n p u u.2) (LetsOK_append ?_ ?_)
  · rw [List.length_ofFn]
    refine FPar.letsOK_eq ((T n p).Term_ok (by unfold pr oTm; omega) (by unfold oTm nT; omega)
      (by unfold oTm nT; omega) (msrc_vars n p) ?_ (T_bB n p) (T_bF n p)) (by unfold oTm; omega)
    show Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p ≤ oTm n p
    unfold oTm nT KMt Prm.KW; omega
  · rw [List.length_ofFn, TmC.TPar.Term_length]
    intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    show (finW n p).VarsLt _
    refine ⟨show _ < _ by unfold nT; omega, show _ < _ by
      simp only [TmC.TPar.oT, TmC.TPar.nTerm, oTm]; omega⟩

theorem progT_ok : XLetsOK (progT n p) (nT n p) := by
  intro j hj
  have hj' : j < (progW n p).length := by rwa [progT, List.length_map] at hj
  simp only [progT, List.getElem_map]
  exact progW_ok n p j hj'

theorem xIsFix_map_e {es : List WExp} {F : ℕ → ℤ} {t : ℕ} :
    XIsFix (es.map XE.e) F t ↔ IsFix es F t := by
  constructor
  · intro h j hj
    have := h j (by rw [List.length_map]; exact hj)
    simpa only [List.getElem_map, XE.eval] using this
  · intro h j hj
    have hj' : j < es.length := by rwa [List.length_map] at hj
    simp only [List.getElem_map, XE.eval]
    exact h j hj'

end Params

/-! ### Generic facts about the terminal block -/

section Generic

variable (T : TmC.TPar)

/-- **The masses of the column records** are those read by the terminal block. -/
theorem colMs_eqG {L : ℕ} {Xn Yn : ℕ → ℕ → ℤ} {r : ℕ} {Uq : Matrix (Fin T.d) (Fin T.d) QC}
    (hrep : ∀ i c : Fin T.d, ((Xn i c : ℤ) : ℚ) = (Uq i c).re * 2 ^ T.E ∧
      ((Yn i c : ℤ) : ℚ) = (Uq i c).im * 2 ^ T.E)
    (c : Fin T.d ⊕ Fin L) (hc : ((Enum.equiv c : Fin _) : ℕ) = T.cOf r) :
    TermS.colMs Uq c = T.msG Xn Yn r := by
  rcases c with j | l
  · have hj : T.cOf r = j := hc.symm
    have hcl : T.cOf r < T.d := by rw [hj]; exact j.2
    funext i
    show QC.normSq (Uq i j) / 4 = _
    unfold TmC.TPar.msG TmC.TPar.xsel
    rw [ite_eq_left hcl, ite_eq_left hcl, hj]
    obtain ⟨h1, h2⟩ := hrep i j
    rw [h1, h2]
    unfold QC.normSq
    have h4 : (4 : ℚ) ^ (T.E + 1) = (2 ^ T.E) ^ 2 * 4 := by
      rw [pow_succ, ← pow_mul, mul_comm T.E 2, pow_mul]; norm_num
    rw [h4]
    field_simp
  · have hcl : ¬ T.cOf r < T.d := by
      have e : ((Enum.equiv (Sum.inr l : Fin T.d ⊕ Fin L) : Fin _) : ℕ) = T.d + l := rfl
      omega
    funext i
    show (0 : ℚ) = _
    unfold TmC.TPar.msG TmC.TPar.xsel
    rw [ite_eq_right hcl, ite_eq_right hcl]; simp

/-- **The phase residues of the column records** are those read by the terminal block. -/
theorem colPh_eqG {L : ℕ} {Xn Yn : ℕ → ℕ → ℤ} {r : ℕ} {Uq : Matrix (Fin T.d) (Fin T.d) QC}
    (hrep : ∀ i c : Fin T.d, ((Xn i c : ℤ) : ℚ) = (Uq i c).re * 2 ^ T.E ∧
      ((Yn i c : ℤ) : ℚ) = (Uq i c).im * 2 ^ T.E)
    (c : Fin T.d ⊕ Fin L) (hc : ((Enum.equiv c : Fin _) : ℕ) = T.cOf r) :
    TermS.colPh T.prec T.bB Uq c = T.phG Xn Yn r := by
  rcases c with j | l
  · have hj : T.cOf r = j := hc.symm
    have hcl : T.cOf r < T.d := by rw [hj]; exact j.2
    funext i
    show angleIdx T.prec T.bB (Uq i j) = _
    unfold TmC.TPar.phG TmC.TPar.xsel
    rw [ite_eq_left hcl, ite_eq_left hcl, ite_eq_left hcl, hj]
    obtain ⟨h1, h2⟩ := hrep i j
    have hE : (0 : ℚ) < 2 ^ T.E := by positivity
    have e : Uq i j = ⟨((Xn i j : ℤ) : ℚ) / 2 ^ T.E, ((Yn i j : ℤ) : ℚ) / 2 ^ T.E⟩ := by
      ext
      · show (Uq i j).re = ((Xn i j : ℤ) : ℚ) / 2 ^ T.E
        rw [h1]; field_simp
      · show (Uq i j).im = ((Yn i j : ℤ) : ℚ) / 2 ^ T.E
        rw [h2]; field_simp
    rw [e]
  · have hcl : ¬ T.cOf r < T.d := by
      have e : ((Enum.equiv (Sum.inr l : Fin T.d ⊕ Fin L) : Fin _) : ℕ) = T.d + l := rfl
      omega
    funext i
    show (0 : ℕ) = _
    unfold TmC.TPar.phG
    rw [ite_eq_right hcl]

theorem msG_sum_leG {Xn Yn : ℕ → ℕ → ℤ} {r : ℕ} {Uq : Matrix (Fin T.d) (Fin T.d) QC}
    (hn : ‖cm Uq‖ ≤ 17 / 16)
    (hrep : ∀ i c : Fin T.d, ((Xn i c : ℤ) : ℚ) = (Uq i c).re * 2 ^ T.E ∧
      ((Yn i c : ℤ) : ℚ) = (Uq i c).im * 2 ^ T.E) :
    ∑ i, T.msG Xn Yn r i ≤ 1 := by
  by_cases hc : T.cOf r < T.d
  · have e : ∀ i : Fin T.d, T.msG Xn Yn r i = QC.normSq (Uq i ⟨T.cOf r, hc⟩) / 4 := fun i => by
      unfold TmC.TPar.msG TmC.TPar.xsel
      rw [ite_eq_left hc, ite_eq_left hc]
      obtain ⟨h1, h2⟩ := hrep i ⟨T.cOf r, hc⟩
      simp only at h1 h2
      rw [h1, h2]
      unfold QC.normSq
      have h4 : (4 : ℚ) ^ (T.E + 1) = (2 ^ T.E) ^ 2 * 4 := by
        rw [pow_succ, ← pow_mul, mul_comm T.E 2, pow_mul]; norm_num
      rw [h4]
      field_simp
    simp only [e]
    exact Prm.col_mass_le hn _
  · have e : ∀ i : Fin T.d, T.msG Xn Yn r i = 0 := fun i => by
      unfold TmC.TPar.msG TmC.TPar.xsel
      rw [ite_eq_right hc, ite_eq_right hc]; simp
    simp only [e, Finset.sum_const_zero]
    norm_num

theorem FF_leG {Xn Yn : ℕ → ℕ → ℤ} {r : ℕ} (h : ∑ i, T.msG Xn Yn r i ≤ 1) :
    T.FF Xn Yn r T.d ≤ 2 ^ T.qQ := by
  unfold TmC.TPar.FF TermS.cumF
  rw [TermS.cumM_d]
  have h0 : (0 : ℚ) ≤ ((2 ^ T.qQ : ℕ) : ℚ) := by positivity
  calc ⌊((2 ^ T.qQ : ℕ) : ℚ) * ∑ i, T.msG Xn Yn r i⌋₊
      ≤ ⌊((2 ^ T.qQ : ℕ) : ℚ)⌋₊ := by
        apply Nat.floor_le_floor
        calc ((2 ^ T.qQ : ℕ) : ℚ) * ∑ i, T.msG Xn Yn r i
            ≤ ((2 ^ T.qQ : ℕ) : ℚ) * 1 := mul_le_mul_of_nonneg_left h h0
          _ = _ := mul_one _
    _ = 2 ^ T.qQ := Nat.floor_natCast _

end Generic

/-! ### The inputs along an address -/

section Values

variable (n p : ℕ)

/-- The base of the frame of level `0` in the values of the chain. -/
abbrev b0 : ℕ :=
  AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
    (PrmB.eS n p) (Prm.J n) 0

/-- **The variable of the first stage read by input word `q`**: the mask bits, the validity bit,
the level and kind digits, the digits `1, 4, 8` of the terminal register (offset, label word,
column), the words of the matrix of level `0`. -/
def src1 (q : ℕ) : ℕ :=
  if q < KMt n p then q
  else if q = KMt n p then AddrP.oV n p + AddrP.AN n p
  else if q = KMt n p + 1 then AddrP.dg n p (AddrP.fU n p + 2)
  else if q = KMt n p + 2 then AddrP.dg n p (AddrP.fU n p + 1)
  else if q = KMt n p + 3 then AddrP.dg n p 1
  else if q = KMt n p + 4 then AddrP.dg n p 4
  else if q = KMt n p + 5 then AddrP.dg n p 8
  else AddrP.oA n p + (b0 n p + (q - (KMt n p + 6)))

variable (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The input words of the stage. -/
noncomputable def xT (q : ℕ) : ℤ := if q < nT n p then AddrP.G n p Uin a (src1 n p q) else 0

/-- **The values of the terminal stage.** -/
noncomputable def GT : ℕ → ℤ := xletsEval (progT n p) (xT n p Uin a) (nT n p)

/-- The terminal register of the address. -/
noncomputable abbrev yT : TRegF (Prm.d₀ n) (Prm.L n p) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) :=
  Enum.equiv.symm ⟨AddrP.Nv n p a % Bin.cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p)
    (Prm.Q n p) (Prm.d₀ n) (Prm.s n) 0, Nat.mod_lt _ (AddrS.cRB_pos' n p 0)⟩

variable {n p Uin}

theorem GT_fix : XIsFix (progT n p) (GT n p Uin a) (nT n p) :=
  fix_xletsEval _ _ _ (progT_ok n p)

theorem GT_inp {q : ℕ} (hq : q < nT n p) : GT n p Uin a q = AddrP.G n p Uin a (src1 n p q) := by
  rw [GT, xletsEval_lt _ _ _ hq, xT, ite_eq_left hq]

theorem GT_mask {b : ℕ} (hb : b < KMt n p) :
    GT n p Uin a b = ((a ⟨b, by
      have e : KMt n p = AddrP.KM n p := rfl
      show b < AddrP.KM n p + AddrP.AN n p; omega⟩).val : ℤ) := by
  have e : KMt n p = AddrP.KM n p := rfl
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_left hb]
  exact AddrP.G_mask a (by omega)

theorem GT_valid (hA : AddrP.Adm n p Uin) :
    GT n p Uin a (KMt n p) = if AddrP.τv n p a < (Prm.J n + 1) * 8 then 1 else 0 := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  exact AddrP.valid_eq a hA

theorem GT_level (hA : AddrP.Adm n p Uin) : GT n p Uin a (KMt n p + 1) = AddrP.jdv n p a := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl, AddrP.G_dg a hA (AddrP.radOK n p) (by rw [AddrP.FD_eq]; omega),
    AddrP.digits_tag]
  rfl

theorem GT_kind (hA : AddrP.Adm n p Uin) : GT n p Uin a (KMt n p + 2) = AddrP.kdv n p a := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl,
    AddrP.G_dg a hA (AddrP.radOK n p) (by rw [AddrP.FD_eq]; omega), AddrP.digits_tag]
  rfl

theorem fU_ge : 9 ≤ AddrP.fU n p := by
  unfold AddrP.fU AddrP.regR
  rw [Dig.regRads_length]; omega

theorem FD_gt {f : ℕ} (hf : f < 9) : f < AddrP.FD n p := by
  rw [AddrP.FD_eq]; have := fU_ge (n := n) (p := p); omega

/-- The digits of the terminal register of the address. -/
theorem term_digit {f : ℕ} (hf : f < 9) :
    (Dig.digitsOf (AddrP.rads n p) (AddrP.Nv n p a)).getD f 0 =
      ((Dig.termD (L := Prm.L n p) (K₁ := Prm.K₁ n p) (KW := Prm.KW n p) (Q := Prm.Q n p)
        (Prm.d₀ n)).digs (yT n p a)).getD f 0 := by
  have hfU := fU_ge (n := n) (p := p)
  rw [AddrP.digits_reg n p _ (by omega)]
  unfold AddrP.regR
  rw [Dig.digits_prefix (Nat.zero_le (Prm.J n)) _ (by rw [Dig.regRads_length]; omega),
    Dig.digits_term _ (Nat.mod_lt _ (AddrS.cRB_pos' n p 0))]

theorem GT_off (hA : AddrP.Adm n p Uin) :
    GT n p Uin a (KMt n p + 3) = (((yT n p a).2.2.2.1 : ℕ) : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
    AddrP.G_dg a hA (AddrP.radOK n p) (FD_gt (by norm_num)), term_digit a (by norm_num),
    Dig.termD_digs]
  rfl

theorem GT_lab (hA : AddrP.Adm n p Uin) :
    GT n p Uin a (KMt n p + 4) = (((Enum.equiv (yT n p a).2.2.1.1 : Fin _) : ℕ) : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
    AddrP.G_dg a hA (AddrP.radOK n p) (FD_gt (by norm_num)), term_digit a (by norm_num),
    Dig.termD_digs]
  rfl

theorem GT_col (hA : AddrP.Adm n p Uin) :
    GT n p Uin a (KMt n p + 5) = (((Enum.equiv (yT n p a).1 : Fin _) : ℕ) : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl,
    AddrP.G_dg a hA (AddrP.radOK n p) (FD_gt (by norm_num)), term_digit a (by norm_num),
    Dig.termD_digs]
  rfl

/-- **The matrix words** are the numerators of the matrix of level `0` along the history. -/
theorem GT_mat (hA : AddrP.Adm n p Uin) {q : ℕ} (hq : q < 2 * (dT n * dT n)) :
    GT n p Uin a (KMt n p + 6 + q) =
      ChainC.matIn (Prm.d₀ n) (PrmB.eS n p 0) (AddrP.Mh n p Uin a 0) q := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), show KMt n p + 6 + q - (KMt n p + 6) = q by omega]
  have hfr := AddrP.bL_frame (L := Prm.L n p) (m := fieldDeg n) (d₀ := Prm.d₀ n) (W := PrmB.Wh n p)
    (Dτ := Prm.Dτ n p) (s := Prm.s n) (Kf := PrmB.Kf n) (eS := PrmB.eS n p) (Prm.J n) 0
    (Nat.zero_le _)
  have hin0 : ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) 0 =
      2 * (Prm.d₀ n * Prm.d₀ n) := by simp [ChainC.inCh, dimR]
  have hnil : (ChainC.chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
      (PrmB.Kf n) (PrmB.eS n p) 0).length = 0 := rfl
  have hq' : q < 2 * (Prm.d₀ n * Prm.d₀ n) := hq
  rw [AddrP.G_chain a hA (AddrP.radOK n p) _ (by unfold AddrP.nCh AddrP.chainP b0; omega)]
  show ChainC.chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (AddrP.Mtop n p Uin) (AddrP.zsv n p a) (b0 n p + q) = _
  rw [AddrS.chV_desc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) (AddrP.zsv n p a) (Prm.J n) (AddrP.Mtop n p Uin) 0 (Nat.zero_le _) q]
  simp only [ChainC.chV, ChainC.chIn, Nat.zero_mul, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  rfl

end Values

/-! ### The bits of a binary word in the refined enumeration -/

section WordBits

/-- **The index of a binary word** in the enumeration of the refined registers (`enumPiEquiv`,
first coordinate most significant). -/
theorem word_val : ∀ (K : ℕ) (w : Fin K → ZMod 2),
    ((Enum.equiv w : Fin (Enum.card (Fin K → ZMod 2))) : ℕ) =
      ∑ i : Fin K, (w i).val * 2 ^ (K - 1 - (i : ℕ))
  | 0, w => by
    have h1 := (Enum.equiv w).2
    have h2 : Enum.card (Fin 0 → ZMod 2) = 1 := by
      show ∏ u : Fin 0, Enum.card (ZMod 2) = 1
      simp
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | K + 1, w => by
    rw [Dig.DigE.equiv_piDep, word_val K, Dig.DigE.equiv_zmod, Fin.sum_univ_succ]
    have hc : Enum.card ((u : Fin K) → ZMod 2) = 2 ^ K := by
      show ∏ u : Fin K, Enum.card (ZMod 2) = 2 ^ K
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hc, add_comm]
    congr 1
    · simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      simp only [Fin.val_succ]; omega

/-- **The bits of the index of a binary word** are its coordinates, the first one at the top. -/
theorem word_bit (K : ℕ) (w : Fin K → ZMod 2) (u : Fin K) :
    ((Enum.equiv w : Fin (Enum.card (Fin K → ZMod 2))) : ℕ) / 2 ^ (K - 1 - (u : ℕ)) % 2 = (w u).val := by
  set w' : Fin K → ZMod 2 := fun m => w (Fin.rev m) with hw'
  have hidx : ((Enum.equiv w : Fin (Enum.card (Fin K → ZMod 2))) : ℕ) = bitsNat w' := by
    rw [word_val, bitsNat_eq_sum]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw', Fin.revPerm_apply, Fin.val_rev]
    congr 2
    omega
  have hlt : bitsNat w' < 2 ^ K := bitsNat_lt w'
  have h := natBits_apply K (bitsNat w') (Fin.rev u)
  rw [natBits_bitsNat, Nat.mod_eq_of_lt hlt] at h
  rw [Fin.val_rev, show K - ((u : ℕ) + 1) = K - 1 - (u : ℕ) by omega] at h
  rw [hidx, ← h]
  simp [hw']

/-- **The little-endian value of a binary word** from the bits of its index. -/
theorem bitsNat_of_index (K : ℕ) (w : Fin K → ZMod 2) :
    (bitsNat w : ℤ) = ∑ i ∈ Finset.range K, 2 ^ i *
      ((((Enum.equiv w : Fin (Enum.card (Fin K → ZMod 2))) : ℕ) : ℤ) / 2 ^ (K - 1 - i) % 2) := by
  rw [bitsNat_eq_sum, ← Fin.sum_univ_eq_sum_range (fun i => (2 : ℤ) ^ i *
    ((((Enum.equiv w : Fin (Enum.card (Fin K → ZMod 2))) : ℕ) : ℤ) / 2 ^ (K - 1 - i) % 2))]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := word_bit K w i
  have h' : ((((Enum.equiv w : Fin (Enum.card (Fin K → ZMod 2))) : ℕ) : ℤ) / 2 ^ (K - 1 - (i : ℕ)) % 2) =
      ((w i).val : ℤ) := by
    rw [← h]; push_cast; rfl
  rw [h']; ring

end WordBits

/-! ### The block along an address -/

section Block

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem bitE_eval (x : WExp) (v : ℕ → ℤ) (b : ℕ) : (XC.bitE x b).eval v = x.eval v / 2 ^ b % 2 := by
  simp only [XC.bitE, WExp.eval]
  rw [pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity)]
  have := Int.emod_add_mul_ediv (x.eval v / 2 ^ b) 2
  omega

theorem matIn_re {d e : ℕ} (M : Matrix (Fin d) (Fin d) QC) (i c : Fin d) :
    ChainC.matIn d e M ((i : ℕ) * d + c) = numQ e (M i c).re := by
  have hlt : (i : ℕ) * d + c < d * d := by
    have : ((i : ℕ) + 1) * d ≤ d * d := Nat.mul_le_mul_right _ i.2
    nlinarith [c.2]
  have hd : 0 < d := Fin.pos i
  unfold ChainC.matIn
  rw [dite_eq_left hlt]
  congr 3
  · ext; simp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt c.2, zero_add]
  · ext; simp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.2]

theorem matIn_im {d e : ℕ} (M : Matrix (Fin d) (Fin d) QC) (i c : Fin d) :
    ChainC.matIn d e M (d * d + ((i : ℕ) * d + c)) = numQ e (M i c).im := by
  have hlt : (i : ℕ) * d + c < d * d := by
    have : ((i : ℕ) + 1) * d ≤ d * d := Nat.mul_le_mul_right _ i.2
    nlinarith [c.2]
  have hd : 0 < d := Fin.pos i
  unfold ChainC.matIn
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  have e1 : d * d + ((i : ℕ) * d + c) - d * d = (i : ℕ) * d + c := by omega
  simp only [e1]
  congr 3
  · ext; simp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt c.2, zero_add]
  · ext; simp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.2]

/-- The register number read by the block: column, offset, little-endian label word. -/
noncomputable def rT : ℕ :=
  ((Enum.equiv (yT n p a).1 : Fin _) : ℕ) * 2 ^ eSc n p + ((yT n p a).2.2.2.1 : ℕ) +
    2 ^ Prm.qQ n p * bitsNat (yT n p a).2.2.1.1

/-- The real parts of the matrix of level `0` read by the block. -/
noncomputable def XnT (i c : ℕ) : ℤ := GT n p Uin a (KMt n p + 6 + (i * dT n + c))
/-- The imaginary parts. -/
noncomputable def YnT (i c : ℕ) : ℤ := GT n p Uin a (KMt n p + 6 + (dT n * dT n + (i * dT n + c)))

theorem GT_isFix : IsFix (progW n p) (GT n p Uin a) (nT n p) := xIsFix_map_e.1 (GT_fix a)

theorem GT_pre {u : ℕ} (hu : u < Prm.K₁ n p + 2) :
    GT n p Uin a (nT n p + u) = (preW n p u).eval (GT n p Uin a) :=
  (GT_isFix a).left.ofFn ⟨u, hu⟩

theorem GT_bits (hA : AddrP.Adm n p Uin) {u : ℕ} (hu : u < Prm.K₁ n p) :
    GT n p Uin a (nT n p + u) =
      (((Enum.equiv (yT n p a).2.2.1.1 : Fin _) : ℕ) : ℤ) / 2 ^ (Prm.K₁ n p - 1 - u) % 2 := by
  rw [GT_pre a (by omega), preW, ite_eq_left hu, bitE_eval]
  simp only [WExp.eval]
  rw [GT_lab a hA]

theorem GT_NN (hA : AddrP.Adm n p Uin) :
    GT n p Uin a (nT n p + Prm.K₁ n p) = (bitsNat (yT n p a).2.2.1.1 : ℤ) := by
  rw [GT_pre a (by omega), preW, ite_eq_right (lt_irrefl _), ite_eq_left rfl, sumF_eval,
    bitsNat_of_index]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [WExp.eval]
  rw [GT_bits a hA (Finset.mem_range.1 hi)]

theorem GT_r (hA : AddrP.Adm n p Uin) : GT n p Uin a (pr n p) = (rT a : ℤ) := by
  show GT n p Uin a (nT n p + (Prm.K₁ n p + 1)) = _
  rw [GT_pre a (by omega), preW, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [WExp.eval]
  rw [GT_col a hA, GT_off a hA, show nT n p + Prm.K₁ n p = nT n p + Prm.K₁ n p from rfl,
    GT_NN a hA, rT]
  push_cast; ring

theorem GT_termFix :
    IsFix ((T n p).Term (pr n p) (KMt n p + 1) (KMt n p + 2) (msrc n p) (oTm n p))
      (GT n p Uin a) (oTm n p) := by
  have h := (GT_isFix (Uin := Uin) a).right
  rw [List.length_ofFn] at h
  exact h.left

theorem GT_out : GT n p Uin a (outT n p) =
    GT n p Uin a (KMt n p) * GT n p Uin a ((T n p).oT (oTm n p) + 2) := by
  have h := (GT_isFix (Uin := Uin) a).right.right
  rw [List.length_ofFn, TmC.TPar.Term_length] at h
  have := h 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at this
  rw [show outT n p = nT n p + (Prm.K₁ n p + 2) + (T n p).nTerm by unfold outT oTm; omega, this]
  rfl

end Block

/-! ### The inputs of the terminal block -/

section TIn

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem dL_le : dT n + Prm.L n p ≤ 2 ^ Prm.K₁ n p := by
  have h := Prm.ok n p
  have hd := h.hDmax 0 (Nat.zero_le _)
  have := h.hK'
  have e : dimR (Prm.d₀ n) (Prm.s n) 0 = Prm.d₀ n := rfl
  show Prm.d₀ n + Prm.L n p ≤ _
  omega

theorem d_pos : 1 ≤ dT n := (Prm.ok n 0).hd0

theorem col_lt : ((Enum.equiv (yT n p a).1 : Fin _) : ℕ) < dT n + Prm.L n p :=
  (Enum.equiv (yT n p a).1).2

theorem off_lt : ((yT n p a).2.2.2.1 : ℕ) < 2 ^ Prm.qQ n p := (yT n p a).2.2.2.1.2

/-- The scratch part of the register number: offset and label word. -/
theorem scr_lt : ((yT n p a).2.2.2.1 : ℕ) + 2 ^ Prm.qQ n p * bitsNat (yT n p a).2.2.1.1 <
    2 ^ eSc n p := by
  have h1 := off_lt a
  have h2 := bitsNat_lt (yT n p a).2.2.1.1
  have e : 2 ^ eSc n p = 2 ^ Prm.qQ n p * 2 ^ Prm.K₁ n p := by rw [eSc, pow_add]
  rw [e]
  have : 2 ^ Prm.qQ n p * bitsNat (yT n p a).2.2.1.1 + 2 ^ Prm.qQ n p ≤
      2 ^ Prm.qQ n p * 2 ^ Prm.K₁ n p := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
  omega

theorem rT_lt_cR : rT a < (dT n + Prm.L n p) * 2 ^ eSc n p := by
  have h1 := col_lt a
  have h2 := scr_lt a
  unfold rT
  have : (((Enum.equiv (yT n p a).1 : Fin _) : ℕ) + 1) * 2 ^ eSc n p ≤
      (dT n + Prm.L n p) * 2 ^ eSc n p := Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at this
  omega

theorem cR_le : (dT n + Prm.L n p) * 2 ^ eSc n p ≤ 2 ^ aT n p :=
  calc (dT n + Prm.L n p) * 2 ^ eSc n p ≤ 2 ^ Prm.K₁ n p * 2 ^ eSc n p :=
        Nat.mul_le_mul_right _ (dL_le (n := n) (p := p))
    _ = 2 ^ aT n p := by rw [aT, pow_add (2 : ℕ) (eSc n p), Nat.mul_comm]

theorem rT_lt : rT a < 2 ^ aT n p := lt_of_lt_of_le (rT_lt_cR a) cR_le

/-- **The fields of the register number** read by the block. -/
theorem rT_fields :
    (T n p).cOf (rT a) = ((Enum.equiv (yT n p a).1 : Fin _) : ℕ) ∧
    (T n p).tOf (rT a) = ((yT n p a).2.2.2.1 : ℕ) ∧
    (T n p).lbOf (rT a) = bitsNat (yT n p a).2.2.1.1 := by
  have hv : (T n p).vOf (rT a) = rT a := Nat.mod_eq_of_lt (rT_lt_cR a)
  have hs := scr_lt a
  have hpos : 0 < 2 ^ eSc n p := Nat.two_pow_pos _
  have hsc : (T n p).scOf (rT a) = ((yT n p a).2.2.2.1 : ℕ) +
      2 ^ Prm.qQ n p * bitsNat (yT n p a).2.2.1.1 := by
    show (T n p).vOf (rT a) % 2 ^ eSc n p = _
    rw [hv, rT, Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  refine ⟨?_, ?_, ?_⟩
  · show (T n p).vOf (rT a) / 2 ^ eSc n p = _
    rw [hv, rT, Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hs,
      zero_add]
  · show (T n p).scOf (rT a) % 2 ^ Prm.qQ n p = _
    rw [hsc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (off_lt a)]
  · show (T n p).scOf (rT a) / 2 ^ Prm.qQ n p = _
    rw [hsc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (off_lt a), zero_add]

theorem Mh0_facts (hA : AddrP.Adm n p Uin) :
    (∀ x y, DenC (2 ^ eT n p) (AddrP.Mh n p Uin a 0 x y)) ∧ ‖cm (AddrP.Mh n p Uin a 0)‖ ≤ 17 / 16 := by
  obtain ⟨hden, Uc, hUc, hUe⟩ := AddrP.Mh_inv a hA (l := 0) (Nat.zero_le _)
  refine ⟨hden, ?_⟩
  have h1 : ‖Uc‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hUc
  have hτ := (Prm.ok n p).hτ1
  have h2 : ‖cm (AddrP.Mh n p Uin a 0)‖ ≤ ‖cm (AddrP.Mh n p Uin a 0) - Uc‖ + ‖Uc‖ := by
    have := norm_add_le (cm (AddrP.Mh n p Uin a 0) - Uc) Uc
    rwa [sub_add_cancel] at this
  simp only [pow_zero, mul_one] at hUe
  linarith

theorem XnT_eq (hA : AddrP.Adm n p Uin) (i c : Fin (dT n)) :
    XnT (Uin := Uin) a i c = numQ (eT n p) (AddrP.Mh n p Uin a 0 i c).re := by
  have hq : (i : ℕ) * dT n + c < 2 * (dT n * dT n) := by
    have : ((i : ℕ) + 1) * dT n ≤ dT n * dT n := Nat.mul_le_mul_right _ i.2
    nlinarith [c.2]
  unfold XnT
  rw [GT_mat a hA hq]
  exact matIn_re (d := Prm.d₀ n) _ i c

theorem YnT_eq (hA : AddrP.Adm n p Uin) (i c : Fin (dT n)) :
    YnT (Uin := Uin) a i c = numQ (eT n p) (AddrP.Mh n p Uin a 0 i c).im := by
  have hq : dT n * dT n + ((i : ℕ) * dT n + c) < 2 * (dT n * dT n) := by
    have : ((i : ℕ) + 1) * dT n ≤ dT n * dT n := Nat.mul_le_mul_right _ i.2
    nlinarith [c.2]
  unfold YnT
  rw [GT_mat a hA hq]
  exact matIn_im (d := Prm.d₀ n) _ i c

/-- **The numerators read by the block** are those of the matrix of level `0`. -/
theorem repT (hA : AddrP.Adm n p Uin) (i c : Fin (dT n)) :
    ((XnT (Uin := Uin) a i c : ℤ) : ℚ) = (AddrP.Mh n p Uin a 0 i c).re * 2 ^ eT n p ∧
      ((YnT (Uin := Uin) a i c : ℤ) : ℚ) = (AddrP.Mh n p Uin a 0 i c).im * 2 ^ eT n p := by
  obtain ⟨hden, -⟩ := Mh0_facts a hA
  rw [XnT_eq a hA, YnT_eq a hA]
  exact ⟨numQ_eq (hden i c).1, numQ_eq (hden i c).2⟩

theorem XnT_bd (hA : AddrP.Adm n p Uin) (i c : Fin (dT n)) :
    (XnT (Uin := Uin) a i c).natAbs ≤ 2 ^ (eT n p + 1) ∧
      (YnT (Uin := Uin) a i c).natAbs ≤ 2 ^ (eT n p + 1) := by
  obtain ⟨-, hn⟩ := Mh0_facts a hA
  obtain ⟨h1, h2⟩ := repT a hA i c
  exact ⟨Prm.num_bd hn i c (q := 0) (by norm_num) (by rw [h1]; rfl),
    Prm.num_bd hn i c (q := 1) (by norm_num) (by rw [h2]; rfl)⟩

theorem msrc_even {i c : ℕ} (hi : i < dT n) (hc : c < dT n) :
    msrc n p (2 * (i * dT n + c)) = var (KMt n p + 6 + (i * dT n + c)) := by
  have hq : i * dT n + c < dT n * dT n := by
    have : (i + 1) * dT n ≤ dT n * dT n := Nat.mul_le_mul_right _ hi
    nlinarith
  unfold msrc
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  congr 2
  omega

theorem msrc_odd {i c : ℕ} (hi : i < dT n) (hc : c < dT n) :
    msrc n p (2 * (i * dT n + c) + 1) = var (KMt n p + 6 + (dT n * dT n + (i * dT n + c))) := by
  have hq : i * dT n + c < dT n * dT n := by
    have : (i + 1) * dT n ≤ dT n * dT n := Nat.mul_le_mul_right _ hi
    nlinarith
  unfold msrc
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  congr 2
  omega

theorem WT_facts : aT n p + Prm.qQ n p + 4 < WT n p - 1 ∧
    2 * (eT n p + 1) + (Prm.prec n p + 3) * (Prm.bB n p + 1) + 8 < WT n p - 1 ∧
    3 * GtC.Ks (Prm.qQ n p) (Prm.bF n p) + (GtC.pF (Prm.bF n p) + 3) * (Prm.bF n p + 1) + 8 <
      WT n p - 1 ∧
    41 * (tP n p 0).V0 + dT n + Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p + 10 <
      WT n p - 1 := by
  unfold WT; omega

theorem aT_ge : 8 ≤ 2 ^ aT n p ∧ Prm.J n ≤ 2 ^ aT n p := by
  have hJ := (Prm.ok n p).hJ
  have hD : 94 ≤ Prm.D n p := by unfold Prm.D; omega
  have hq : 2 * Prm.D n p ≤ Prm.qQ n p := by unfold Prm.qQ; omega
  have hK := Bin.n_le_K₁ n p
  have hle : n + 8 ≤ aT n p := by unfold aT eSc; omega
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have h8 : 2 ^ (n + 8) ≤ 2 ^ aT n p := Nat.pow_le_pow_right (by norm_num) hle
  have e : 2 ^ (n + 8) = 256 * 2 ^ n := by rw [pow_add]; ring
  refine ⟨?_, ?_⟩
  · have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  · omega

theorem GT_matB (hA : AddrP.Adm n p Uin) {q : ℕ} (hq : q < dT n * dT n) :
    (GT n p Uin a (KMt n p + 6 + q)).natAbs ≤ 2 ^ (eT n p + 1) ∧
      (GT n p Uin a (KMt n p + 6 + (dT n * dT n + q))).natAbs ≤ 2 ^ (eT n p + 1) := by
  have hd : 0 < dT n := d_pos
  have hi : q / dT n < dT n := Nat.div_lt_of_lt_mul hq
  have hc : q % dT n < dT n := Nat.mod_lt _ hd
  have e : q = q / dT n * dT n + q % dT n := (Nat.div_add_mod' q (dT n)).symm
  have h := XnT_bd (Uin := Uin) a hA ⟨q / dT n, hi⟩ ⟨q % dT n, hc⟩
  unfold XnT YnT at h
  simp only at h
  rw [← e] at h
  exact h

/-- **The inputs of the terminal block along an address.** -/
theorem tInT (hA : AddrP.Adm n p Uin) :
    (T n p).TIn (pr n p) (KMt n p + 1) (KMt n p + 2) (msrc n p) (oTm n p) (GT n p Uin a) (rT a)
      (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) := by
  have hd := d_pos (n := n)
  have hK1 : Prm.K₁ n p ≤ aT n p := by unfold aT; omega
  have hdK : dT n ≤ 2 ^ Prm.K₁ n p := by have := dL_le (n := n) (p := p); omega
  have hKA : 2 ^ Prm.K₁ n p ≤ 2 ^ aT n p := Nat.pow_le_pow_right (by norm_num) hK1
  obtain ⟨-, hn⟩ := Mh0_facts a hA
  obtain ⟨hA8, hAJ⟩ := aT_ge (n := n) (p := p)
  obtain ⟨w1, w2, w3, w4⟩ := WT_facts (n := n) (p := p)
  refine
    { fix := GT_termFix a
      hr := GT_r a hA
      hrA := rT_lt a
      hcR := by show 0 < (dT n + Prm.L n p) * 2 ^ eSc n p; positivity
      hcRA := cR_le
      hcT := Nat.two_pow_pos _
      hcTA := Nat.pow_le_pow_right (by norm_num) (show eSc n p ≤ aT n p by unfold aT; omega)
      hdA := le_trans hdK hKA
      hd := hd
      hX := fun i c hi hc => by
        show (msrc n p (2 * (i * dT n + c))).eval _ = _
        rw [msrc_even hi hc]; rfl
      hY := fun i c hi hc => by
        show (msrc n p (2 * (i * dT n + c) + 1)).eval _ = _
        rw [msrc_odd hi hc]; rfl
      hXb := fun i c hi hc => (XnT_bd a hA ⟨i, hi⟩ ⟨c, hc⟩).1
      hYb := fun i c hi hc => (XnT_bd a hA ⟨i, hi⟩ ⟨c, hc⟩).2
      hS := FF_leG (T n p) (msG_sum_leG (T n p) (Uq := AddrP.Mh n p Uin a 0) hn
        (fun i c => repT a hA i c))
      hWa := w1
      hprec := by show 7 ≤ Prm.prec n p; unfold Prm.prec; omega
      hbB := T_bB n p
      hWang := w2
      hbF := T_bF n p
      hWgate := w3
      hp1 := by
        rw [GT_level a hA]
        have : AddrP.jdv n p a ≤ Prm.J n := Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos _))
        exact ⟨by positivity, by exact_mod_cast this.trans hAJ⟩
      hp2 := by
        rw [GT_kind a hA]
        have : AddrP.kdv n p a < 8 := Nat.mod_lt _ (by norm_num)
        exact ⟨by positivity, by exact_mod_cast (show AddrP.kdv n p a ≤ 2 ^ aT n p by omega)⟩
      hmask := fun m hm => by
        have hm' : m < KMt n p := by
          show m < Prm.K₁ n p + (Prm.K₂ n p + (Prm.Kh n p + Prm.bF n p))
          have : m < Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p := hm
          omega
        rw [GT_mask a hm']
        have := ZMod.val_lt (a ⟨m, by
          have e : KMt n p = AddrP.KM n p := rfl
          show m < AddrP.KM n p + AddrP.AN n p; omega⟩)
        omega
      hmC := fun j hj => by
        have hj' : j < 2 * (dT n * dT n) := hj
        unfold msrc
        rw [ite_eq_left hj']
        have hj2 : j / 2 < dT n * dT n := by omega
        split_ifs with h2
        · exact (GT_matB a hA hj2).1
        · exact (GT_matB a hA hj2).2
      hmS := fun j => by unfold msrc; split_ifs <;> simp [WExp.size]
      hWc := w4 }

end TIn

/-! ### The terminal words -/

section Bridge

theorem decT_labG (T : TmC.TPar) {K₁ : ℕ} [NeZero T.d] {r : ℕ} (w : Fin K₁ → ZMod 2)
    (hw : bitsNat w = T.lbOf r) : decT (d := T.d) w = T.lab (T.k2 r) := by
  rw [TermS.decT_eq]
  by_cases h : T.lbOf r < 2 * T.d ∧ T.lbOf r % 2 = 0
  · have h' : bitsNat w < 2 * T.d ∧ bitsNat w % 2 = 0 := by rw [hw]; exact h
    have h2 : T.lbOf r / 2 < T.d := by omega
    have hk : T.k2 r = T.lbOf r / 2 := by unfold TmC.TPar.k2; rw [ite_eq_left h]
    rw [hk, T.lab_lt h2, dite_eq_left h']
    congr 1
    exact Fin.ext (by simp only; rw [hw])
  · have h' : ¬ (bitsNat w < 2 * T.d ∧ bitsNat w % 2 = 0) := by rw [hw]; exact h
    have hk : T.k2 r = T.d := by unfold TmC.TPar.k2; rw [ite_eq_right h]
    rw [hk, T.lab_d, dite_eq_right h']

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

instance instNeZero_dT : NeZero (dT n) := ⟨by have := d_pos (n := n); omega⟩

/-- The matrix of level `0` along the history of the address. -/
noncomputable abbrev U0 : Matrix (Fin (dT n)) (Fin (dT n)) QC := AddrP.Mh n p Uin a 0

/-- The masses of the block's selected column. -/
noncomputable abbrev msT : Fin (dT n) → ℚ := (T n p).msG (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rT a)
/-- The phase residues of the block's selected column. -/
noncomputable abbrev phT : Fin (dT n) → ℕ := (T n p).phG (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rT a)

theorem msT_nonneg (i : Fin (dT n)) : 0 ≤ msT (Uin := Uin) a i := by
  unfold msT TmC.TPar.msG; positivity

theorem recs_col (hA : AddrP.Adm n p Uin) :
    termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a) (yT n p a).1 =
      ampRecs (Prm.Q n p) (Enum.labels (Fin (dT n) ⊕ Unit)) (msT (Uin := Uin) a) (phT (Uin := Uin) a) := by
  obtain ⟨e1, -, -⟩ := rT_fields a
  rw [TermS.termRecsQ_col]
  exact congrArg₂ _ (colMs_eqG (T n p) (Uq := U0 (Uin := Uin) a) (repT a hA) _ e1.symm)
    (colPh_eqG (T n p) (Uq := U0 (Uin := Uin) a) (repT a hA) _ e1.symm)

theorem phT_lt (hA : AddrP.Adm n p Uin) (i : Fin (dT n)) : phT (Uin := Uin) a i < Prm.B n p := by
  obtain ⟨e1, -, -⟩ := rT_fields a
  have e := colPh_eqG (T n p) (Uq := U0 (Uin := Uin) a) (repT a hA) (yT n p a).1 e1.symm
  have := TermS.colPh_lt (L := Prm.L n p) (T n p).prec (T n p).bB (U0 (Uin := Uin) a) (yT n p a).1 i
  exact (congrFun e i).symm.trans_lt this

theorem hS_T (hA : AddrP.Adm n p Uin) :
    TermS.cumF (Prm.Q n p) (msT (Uin := Uin) a) (dT n) ≤ Prm.Q n p :=
  (tInT a hA).hS

/-- **The first terminal word**, complete, at the terminal register of the address. -/
theorem word00 (hA : AddrP.Adm n p Uin) :
    gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p)
        (wordR₁ (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) codeT
          (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
            (yT n p a).1) lgT (yT n p a).2.2.2.1) =
      Fin.append (natBits (Prm.K₁ n p) (TermS.codeOf ((T n p).lab ((T n p).k1 (XnT (Uin := Uin) a)
          (YnT (Uin := Uin) a) (rT a)))))
        (Fin.append (natBits (Prm.K₂ n p) (TermS.recIdx (Prm.Q n p) (Prm.B n p)
            (TermS.leftOf (Prm.Q n p) (msT (Uin := Uin) a) ((T n p).lab ((T n p).k1 (XnT (Uin := Uin) a)
              (YnT (Uin := Uin) a) (rT a))))
            (TermS.lenOf (Prm.Q n p) (msT (Uin := Uin) a) ((T n p).lab ((T n p).k1 (XnT (Uin := Uin) a)
              (YnT (Uin := Uin) a) (rT a))))
            (TermS.phOf (phT (Uin := Uin) a) ((T n p).lab ((T n p).k1 (XnT (Uin := Uin) a)
              (YnT (Uin := Uin) a) (rT a))))))
          (Fin.append (natBits (Prm.Kh n p) (flagH (TermS.lenOf (Prm.Q n p) (msT (Uin := Uin) a)
              ((T n p).lab ((T n p).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rT a))))))
            (natBits (Prm.bF n p) (flagRes (Prm.bF n p) (TermS.lenOf (Prm.Q n p) (msT (Uin := Uin) a)
              ((T n p).lab ((T n p).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rT a)))))))) := by
  obtain ⟨-, e2, -⟩ := rT_fields a
  set Xn := XnT (Uin := Uin) a
  set Yn := YnT (Uin := Uin) a
  rw [recs_col a hA]
  have hm := msT_nonneg (Uin := Uin) a
  have hph := phT_lt a hA
  have hS' := hS_T a hA
  obtain ⟨hk, hk1, hk2⟩ := (T n p).k1_spec Xn Yn (rT a) (by rw [e2]; exact off_lt a)
  have hl := (T n p).leftOf_lab Xn Yn (rT a) hk
  have hn := (T n p).lenOf_lab Xn Yn (rT a) hk
  have hpx : ∀ z : Fin (dT n) ⊕ Unit, TermS.phOf (phT (Uin := Uin) a) z < Prm.B n p := fun z => by
    rcases z with i | u
    · exact hph i
    · exact NeZero.pos _
  have hx1 : TermS.leftOf (Prm.Q n p) (msT (Uin := Uin) a) ((T n p).lab ((T n p).k1 Xn Yn (rT a))) ≤
      ((yT n p a).2.2.2.1 : ℕ) := le_of_le_of_eq (hl.trans_le hk1) e2
  have hx2 : ((yT n p a).2.2.2.1 : ℕ) <
      TermS.leftOf (Prm.Q n p) (msT (Uin := Uin) a) ((T n p).lab ((T n p).k1 Xn Yn (rT a))) +
      TermS.lenOf (Prm.Q n p) (msT (Uin := Uin) a) ((T n p).lab ((T n p).k1 Xn Yn (rT a))) := by
    have h1 : TermS.leftOf (2 ^ (T n p).qQ) ((T n p).msG Xn Yn (rT a)) ((T n p).lab ((T n p).k1 Xn Yn (rT a))) +
        TermS.lenOf (2 ^ (T n p).qQ) ((T n p).msG Xn Yn (rT a)) ((T n p).lab ((T n p).k1 Xn Yn (rT a))) =
        (T n p).FN Xn Yn (rT a) ((T n p).k1 Xn Yn (rT a)) := by
      rw [hl, hn]; omega
    exact (lt_of_eq_of_lt e2.symm hk2).trans_eq h1.symm
  rw [TermS.wordR₁_term (d := dT n) (K₁ := Prm.K₁ n p) (K₂ := Prm.K₂ n p) (Q := Prm.Q n p)
      (B := Prm.B n p) hm hph hS' _ _ hx1 hx2]
  exact TermS.gWord_rec _ (TermS.leftOf_le _ hm hS' _) (TermS.lenOf_le _ hm hS' _) (hpx _)
    (Prm.ok n p).hrec

/-- **The second terminal word**, complete, at the terminal register of the address. -/
theorem word01 (hA : AddrP.Adm n p Uin) :
    gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p)
        (wordR₂ (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) decT
          (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
            (yT n p a).1) (yT n p a).2.2.1.1) =
      Fin.append (natBits (Prm.K₁ n p) 0)
        (Fin.append (natBits (Prm.K₂ n p) (TermS.recIdx (Prm.Q n p) (Prm.B n p)
            (TermS.leftOf (Prm.Q n p) (msT (Uin := Uin) a) ((T n p).lab ((T n p).k2 (rT a))))
            (TermS.lenOf (Prm.Q n p) (msT (Uin := Uin) a) ((T n p).lab ((T n p).k2 (rT a))))
            (TermS.phOf (phT (Uin := Uin) a) ((T n p).lab ((T n p).k2 (rT a))))))
          (Fin.append (natBits (Prm.Kh n p) (flagH (TermS.lenOf (Prm.Q n p) (msT (Uin := Uin) a)
              ((T n p).lab ((T n p).k2 (rT a))))))
            (natBits (Prm.bF n p) (flagRes (Prm.bF n p) (TermS.lenOf (Prm.Q n p) (msT (Uin := Uin) a)
              ((T n p).lab ((T n p).k2 (rT a)))))))) := by
  obtain ⟨-, -, e3⟩ := rT_fields a
  rw [recs_col a hA]
  have hm := msT_nonneg (Uin := Uin) a
  have hph := phT_lt a hA
  have hS' := hS_T a hA
  have hpx : ∀ z : Fin (dT n) ⊕ Unit, TermS.phOf (phT (Uin := Uin) a) z < Prm.B n p := fun z => by
    rcases z with i | u
    · exact hph i
    · exact NeZero.pos _
  have hdec : decT (d := dT n) (K₁ := Prm.K₁ n p) (yT n p a).2.2.1.1 =
      (T n p).lab ((T n p).k2 (rT a)) :=
    @decT_labG (T n p) (Prm.K₁ n p) (instNeZero_dT (n := n)) (rT a) _ e3.symm
  rw [TermS.wordR₂_term (d := dT n) (K₁ := Prm.K₁ n p) (K₂ := Prm.K₂ n p) (Q := Prm.Q n p)
      (B := Prm.B n p) hm hph hS', hdec, natBits_zero_word (Prm.K₁ n p)]
  exact TermS.gWord_rec _ (TermS.leftOf_le _ hm hS' _) (TermS.lenOf_le _ hm hS' _) (hpx _)
    (Prm.ok n p).hrec

end Bridge

/-! ### The oracle at the terminal sites -/

section Oracle

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The words of the oracle at the tags of level `0`, numbered registers. -/
theorem WB_zero (t : Fin (Prm.J n + 1) × Fin 8) :
    Bin.WB (Prm.J n) (Prm.famF n p) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n)
        (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p) 0
        (Bin.qTreeB (L := Prm.L n p) RowSelector.onePass (Prm.Q n p) (Prm.prec n p) (Prm.bB n p)
          (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0
          (Prm.s n) 0 (AddrS.matAt n p Uin (AddrS.numOf n p a) 0)) t
        (AddrS.numOf n p a % Bin.cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p)
          (Prm.d₀ n) (Prm.s n) 0) =
      termWordRF (d := dT n) (L := Prm.L n p) (K₁ := Prm.K₁ n p) (KW := Prm.KW n p)
        (Q := Prm.Q n p) (Prm.famF n p)
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a))
        ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) t
        (yT n p a) := by
  show termWordNF (Prm.famF n p) (Prm.d₀ n) (Prm.L n p) (Prm.K₁ n p) _ _ _ t _ = _
  unfold termWordNF
  have h : AddrS.numOf n p a % Bin.cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p)
      (Prm.Q n p) (Prm.d₀ n) (Prm.s n) 0 <
      Enum.card (TRegF (Prm.d₀ n) (Prm.L n p) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p)) :=
    Nat.mod_lt _ (AddrS.cRB_pos' n p 0)
  rw [dite_eq_left h]
  rfl

theorem oracle_t0 (htag : AddrP.τv n p a = 0) :
    PrmB.oracleBit n p Uin a =
      dot (gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p)
        (wordR₁ (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) codeT
          (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
            (yT n p a).1) lgT (yT n p a).2.2.2.1)) (AddrS.maskOf n p a) := by
  rw [AddrS.oracle_site n p Uin a (j := 0) (c := 0) (Nat.zero_le _) (by
    show AddrP.τv n p a = _; rw [htag]; rfl)]
  have ht : ((⟨0, by omega⟩ : Fin (Prm.J n + 1)), (0 : Fin 8)) =
      ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) := rfl
  rw [ht, WB_zero a]
  unfold termWordRF
  rw [ite_eq_left rfl]
  congr 1
  exact wordF₁_prepFamE (Prm.qQ n p) (Prm.K₂ n p) (Prm.Kh n p) (Prm.bF n p) (Prm.B n p)
    (Prm.ok n p).hrec (Prm.hKh n p) (Prm.hbF n p) codeT _ lgT _

theorem oracle_t1 (htag : AddrP.τv n p a = 1) :
    PrmB.oracleBit n p Uin a =
      dot (gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p)
        (wordR₂ (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) decT
          (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
            (yT n p a).1) (yT n p a).2.2.1.1)) (AddrS.maskOf n p a) := by
  rw [AddrS.oracle_site n p Uin a (j := 0) (c := 1) (Nat.zero_le _) (by
    show AddrP.τv n p a = _; rw [htag]; rfl)]
  have ht : ((⟨0, by omega⟩ : Fin (Prm.J n + 1)), (1 : Fin 8)) =
      ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) := rfl
  rw [ht, WB_zero a]
  unfold termWordRF
  have hne : ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) ≠ ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) :=
    fun h => absurd (congrArg Prod.snd h) (show (1 : Fin 8) ≠ 0 by decide)
  rw [ite_eq_right hne, ite_eq_left rfl]
  exact congrArg (fun w => dot w (AddrS.maskOf n p a))
    (wordF₂_prepFamE (Prm.qQ n p) (Prm.K₂ n p) (Prm.Kh n p) (Prm.bF n p) (Prm.B n p)
      (Prm.ok n p).hrec (Prm.hKh n p) (Prm.hbF n p) decT _ _)

end Oracle

/-! ### The output of the stage -/

section Output

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- **The output word of the stage**: validity times the parity selected by the tag. -/
theorem GT_out_val (hA : AddrP.Adm n p Uin) :
    GT n p Uin a (outT n p) =
      (if AddrP.τv n p a < (Prm.J n + 1) * 8 then 1 else 0) *
        ((if (AddrP.jdv n p a : ℤ) = 0 then 1 else 0) *
          ((if (AddrP.kdv n p a : ℤ) = 0 then 1 else 0) * GT n p Uin a ((T n p).oT (oTm n p)) +
            (if (AddrP.kdv n p a : ℤ) = 1 then 1 else 0) * GT n p Uin a ((T n p).oT (oTm n p) + 1))) := by
  rw [GT_out a, GT_valid a hA, (tInT a hA).tw_val, GT_level a hA, GT_kind a hA]

/-- The mask read by the block is the mask of the address. -/
theorem mask_hG : ∀ (m : ℕ) (hm : m < Prm.K₁ n p + (Prm.K₂ n p + (Prm.Kh n p + Prm.bF n p))),
    GT n p Uin a m = ((AddrS.maskOf n p a ⟨m, hm⟩).val : ℤ) := fun m hm => by
  rw [GT_mask a (show m < KMt n p by show m < Prm.K₁ n p + Prm.KW n p; exact hm)]
  rfl

theorem par00 (hA : AddrP.Adm n p Uin) :
    ((dot (gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p)
        (wordR₁ (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) codeT
          (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
            (yT n p a).1) lgT (yT n p a).2.2.2.1)) (AddrS.maskOf n p a)).val : ℤ) =
      GT n p Uin a ((T n p).oT (oTm n p)) % 2 := by
  rw [word00 a hA]
  exact (Prm.dot_four _ _ _ _ _ (GT n p Uin a) (mask_hG a)).trans
    (congrArg (· % 2) ((tInT a hA).P1_val).symm)

theorem par01 (hA : AddrP.Adm n p Uin) :
    ((dot (gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p)
        (wordR₂ (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) decT
          (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
            (yT n p a).1) (yT n p a).2.2.1.1)) (AddrS.maskOf n p a)).val : ℤ) =
      GT n p Uin a ((T n p).oT (oTm n p) + 1) % 2 := by
  rw [word01 a hA, Prm.dot_four _ _ _ _ _ (GT n p Uin a) (mask_hG a), Prm.bsum_zero, zero_add]
  exact congrArg (· % 2) ((tInT a hA).P2_val).symm

theorem cast_mod2 (x : ℤ) : ((x % 2 : ℤ) : ZMod 2) = (x : ZMod 2) := by
  exact_mod_cast ZMod.intCast_mod x 2

/-- **At the terminal sites `(0, 0)` and `(0, 1)`** the stage outputs the oracle bit. -/
theorem term_bit (hA : AddrP.Adm n p Uin) (h : AddrP.τv n p a < 2) :
    PrmB.oracleBit n p Uin a = ((GT n p Uin a (outT n p) : ℤ) : ZMod 2) := by
  have hlt : AddrP.τv n p a < (Prm.J n + 1) * 8 := by omega
  obtain ⟨hj, hk⟩ := AddrP.digits_of_tag a hlt
  rw [GT_out_val a hA, ite_eq_left hlt, one_mul,
    show AddrP.jdv n p a = 0 by rw [hj]; omega, Nat.cast_zero, ite_eq_left rfl, one_mul]
  rcases (show AddrP.τv n p a = 0 ∨ AddrP.τv n p a = 1 by omega) with h0 | h1
  · rw [show AddrP.kdv n p a = 0 by rw [hk, h0], Nat.cast_zero, ite_eq_left rfl,
      ite_eq_right (by norm_num), one_mul, zero_mul, add_zero, oracle_t0 a h0, ← cast_mod2,
      ← par00 a hA, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [show AddrP.kdv n p a = 1 by rw [hk, h1], Nat.cast_one, ite_eq_right (by norm_num),
      ite_eq_left rfl, one_mul, zero_mul, zero_add, oracle_t1 a h1, ← cast_mod2,
      ← par01 a hA, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **Away from the terminal sites** the stage outputs `0`. -/
theorem term_zero (hA : AddrP.Adm n p Uin) (h : 2 ≤ AddrP.τv n p a) :
    GT n p Uin a (outT n p) = 0 := by
  rw [GT_out_val a hA]
  by_cases hlt : AddrP.τv n p a < (Prm.J n + 1) * 8
  · obtain ⟨hj, hk⟩ := AddrP.digits_of_tag a hlt
    rw [ite_eq_left hlt, one_mul]
    by_cases hj0 : AddrP.jdv n p a = 0
    · have hk2 : 2 ≤ AddrP.kdv n p a := by rw [hk]; rw [hj] at hj0; omega
      rw [ite_eq_right (show ¬ ((AddrP.kdv n p a : ℤ) = 0) by omega),
        ite_eq_right (show ¬ ((AddrP.kdv n p a : ℤ) = 1) by omega)]
      ring
    · rw [ite_eq_right (show ¬ ((AddrP.jdv n p a : ℤ) = 0) by exact_mod_cast hj0)]
      ring
  · rw [ite_eq_right hlt]; ring

end Output

/-! ### The circuit of the stage -/

section Circuit

variable (n p : ℕ)

/-- **The circuit of the terminal stage** (independent of the input matrix). -/
def circT : List Gt := xwcirc (WT n p) (nT n p) (xletsProg (nT n p) (progT n p))

/-- The word of a variable of the stage. -/
def outW (u : ℕ) : List ℕ :=
  xwout (WT n p) (nT n p) (xletsProg (nT n p) (progT n p)) (xletsReg (nT n p) (progT n p) u)

theorem V0_ge : 2 * aT n p + 2 * eT n p + 10 ≤ (tP n p 0).V0 := by
  show 2 * aT n p + 2 * eT n p + 10 ≤
    2 * aT n p + 2 * eT n p + 2 * Prm.qQ n p + eSc n p + Prm.bB n p + Prm.bF n p + Prm.K₁ n p +
      Prm.K₂ n p + Prm.Kh n p + 10
  omega

theorem WT_big : aT n p + eT n p + 8 ≤ WT n p - 1 ∧ 2 ≤ WT n p - 1 := by
  have := V0_ge n p
  have := (WT_facts (n := n) (p := p)).2.2.2
  omega

variable {n p} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem pow_lt_W {k : ℕ} (hk : k ≤ aT n p + eT n p + 2) : (2 : ℤ) ^ k < 2 ^ (WT n p - 1) := by
  have := (WT_big n p).1
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

theorem inR_nat {x : ℤ} {k : ℕ} (h0 : 0 ≤ x) (h1 : x < 2 ^ k) (hk : k ≤ aT n p + eT n p + 2) :
    InRange (WT n p) x :=
  AddrP.inRange_of h0 h1.le (pow_lt_W hk)

theorem GT_lab_lt (hA : AddrP.Adm n p Uin) :
    0 ≤ GT n p Uin a (KMt n p + 4) ∧ GT n p Uin a (KMt n p + 4) < 2 ^ Prm.K₁ n p := by
  rw [GT_lab a hA]
  have h := (Enum.equiv (yT n p a).2.2.1.1).2
  have hc : Enum.card (Fin (Prm.K₁ n p) → ZMod 2) = 2 ^ Prm.K₁ n p := by
    show ∏ u : Fin (Prm.K₁ n p), Enum.card (ZMod 2) = 2 ^ Prm.K₁ n p
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  have h' := lt_of_lt_of_eq h hc
  exact ⟨by positivity, by exact_mod_cast h'⟩

theorem K1_le : Prm.K₁ n p ≤ aT n p := by unfold aT; omega
theorem qQ_le : Prm.qQ n p ≤ aT n p := by unfold aT eSc; omega
theorem eSc_le : eSc n p ≤ aT n p := by unfold aT; omega

theorem GT_bit01 (hA : AddrP.Adm n p Uin) {u : ℕ} (hu : u < Prm.K₁ n p) :
    0 ≤ GT n p Uin a (nT n p + u) ∧ GT n p Uin a (nT n p + u) ≤ 1 := by
  rw [GT_bits a hA hu]
  constructor
  · exact Int.emod_nonneg _ (by norm_num)
  · have := Int.emod_lt_of_pos ((((Enum.equiv (yT n p a).2.2.1.1 : Fin _) : ℕ) : ℤ) /
      2 ^ (Prm.K₁ n p - 1 - u)) (by norm_num : (0 : ℤ) < 2)
    omega

theorem pre_allIn (hA : AddrP.Adm n p Uin) {u : ℕ} (hu : u < Prm.K₁ n p + 2) :
    (preW n p u).AllIn (WT n p) (GT n p Uin a) := by
  have hK := K1_le (n := n) (p := p)
  have hWb := WT_big n p
  have h2 : (2 : ℤ) < 2 ^ (WT n p - 1) := by
    calc (2 : ℤ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (WT n p - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hl0, hl1⟩ := GT_lab_lt a hA
  unfold preW
  split_ifs with h1 h3
  · exact (XC.bitE_spec (x := var (KMt n p + 4)) (inR_nat hl0 hl1 (by omega)) hl0
      (lt_of_lt_of_le hl1 (by exact_mod_cast (pow_lt_W (n := n) (p := p) (k := Prm.K₁ n p)
        (by omega)).le)) h2 _).2
  · subst h3
    refine sumF_allIn _ _ (fun i hi => ?_) (fun j hj => ?_)
    · obtain ⟨b0, b1⟩ := GT_bit01 a hA hi
      have hpi : (2 : ℤ) ^ i < 2 ^ (i + 1) := pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self i)
      have hik : i + 1 ≤ aT n p + eT n p + 2 := by omega
      have hb1 : GT n p Uin a (nT n p + i) < 2 ^ 1 := by norm_num; omega
      refine ⟨inR_nat (by positivity) hpi hik, inR_nat b0 hb1 (by omega), ?_⟩
      show InRange _ (2 ^ i * GT n p Uin a (nT n p + i))
      exact inR_nat (by positivity) (by
        calc (2 : ℤ) ^ i * GT n p Uin a (nT n p + i) ≤ 2 ^ i * 1 :=
              mul_le_mul_of_nonneg_left b1 (by positivity)
          _ < 2 ^ (i + 1) := by rw [pow_succ]; linarith [(by positivity : (0 : ℤ) < 2 ^ i)])
        (show i + 1 ≤ _ by omega)
    · have hb : ∀ i ∈ Finset.range j, 0 ≤ (mul (cst (2 ^ i)) (var (nT n p + i))).eval (GT n p Uin a) ∧
          (mul (cst (2 ^ i)) (var (nT n p + i))).eval (GT n p Uin a) ≤ 2 ^ i := fun i hi => by
        have hi' := Finset.mem_range.1 hi
        obtain ⟨b0, b1⟩ := GT_bit01 a hA (show i < Prm.K₁ n p by omega)
        simp only [WExp.eval]
        exact ⟨by positivity, by nlinarith [(by positivity : (0 : ℤ) < 2 ^ i)]⟩
      have hs0 : 0 ≤ ∑ i ∈ Finset.range j, (mul (cst (2 ^ i)) (var (nT n p + i))).eval (GT n p Uin a) :=
        Finset.sum_nonneg fun i hi => (hb i hi).1
      have hs1 : ∑ i ∈ Finset.range j, (mul (cst (2 ^ i)) (var (nT n p + i))).eval (GT n p Uin a) <
          2 ^ j := by
        calc _ ≤ ∑ i ∈ Finset.range j, (2 : ℤ) ^ i := Finset.sum_le_sum fun i hi => (hb i hi).2
          _ < 2 ^ j := by
            have := geom_sum_mul_of_one_le (x := (2 : ℤ)) (by norm_num) j
            norm_num at this
            linarith
      exact inR_nat hs0 hs1 (by omega)
  · -- the register number
    have hcol := col_lt (n := n) (p := p) a
    have hoff := off_lt (n := n) (p := p) a
    have hNN := bitsNat_lt (yT n p a).2.2.1.1
    have hdL := dL_le (n := n) (p := p)
    have hscr := scr_lt (n := n) (p := p) a
    have hrT := rT_lt a
    have e1 : nT n p + (Prm.K₁ n p + 1) = nT n p + (Prm.K₁ n p + 1) := rfl
    have hu' : u = Prm.K₁ n p + 1 := by omega
    subst hu'
    have hc := GT_col a hA
    have ho := GT_off a hA
    have hn := GT_NN a hA
    have hE : (2 : ℤ) ^ eSc n p = ((2 ^ eSc n p : ℕ) : ℤ) := by push_cast; rfl
    have hQ : (2 : ℤ) ^ Prm.qQ n p = ((2 ^ Prm.qQ n p : ℕ) : ℤ) := by push_cast; rfl
    have hA' : (2 : ℤ) ^ aT n p = ((2 ^ aT n p : ℕ) : ℤ) := by push_cast; rfl
    have hcolE : ((Enum.equiv (yT n p a).1 : Fin _) : ℕ) * 2 ^ eSc n p < 2 ^ aT n p := by
      unfold rT at hrT; omega
    have hsc2 : 2 ^ Prm.qQ n p * bitsNat (yT n p a).2.2.1.1 < 2 ^ aT n p := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (eSc_le (n := n) (p := p)); omega
    have hoff2 : ((yT n p a).2.2.2.1 : ℕ) < 2 ^ aT n p := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (eSc_le (n := n) (p := p)); omega
    have hesc : 2 ^ eSc n p ≤ 2 ^ aT n p := Nat.pow_le_pow_right (by norm_num) (eSc_le (n := n) (p := p))
    have hqa : 2 ^ Prm.qQ n p ≤ 2 ^ aT n p := Nat.pow_le_pow_right (by norm_num) (qQ_le (n := n) (p := p))
    have hca : ((Enum.equiv (yT n p a).1 : Fin _) : ℕ) < 2 ^ aT n p := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (K1_le (n := n) (p := p)); omega
    have hNa : bitsNat (yT n p a).2.2.1.1 < 2 ^ aT n p := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (K1_le (n := n) (p := p)); omega
    have hlast : ((yT n p a).2.2.2.1 : ℕ) + 2 ^ Prm.qQ n p * bitsNat (yT n p a).2.2.1.1 <
        2 ^ aT n p := lt_of_lt_of_le hscr hesc
    have hr' : rT a < 2 ^ aT n p := hrT
    unfold rT at hr'
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · show InRange _ (GT n p Uin a (KMt n p + 5))
      rw [hc]; exact inR_nat (by positivity) (by exact_mod_cast hca) (by omega)
    · show InRange _ ((2 : ℤ) ^ eSc n p)
      have := eSc_le (n := n) (p := p)
      exact inR_nat (by positivity) (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)) (by omega)
    · show InRange _ (GT n p Uin a (KMt n p + 5) * 2 ^ eSc n p)
      rw [hc, hE]; exact inR_nat (by positivity) (by exact_mod_cast hcolE) (by omega)
    · show InRange _ (GT n p Uin a (KMt n p + 3))
      rw [ho]; exact inR_nat (by positivity) (by exact_mod_cast hoff2) (by omega)
    · show InRange _ ((2 : ℤ) ^ Prm.qQ n p)
      have := qQ_le (n := n) (p := p)
      exact inR_nat (by positivity) (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)) (by omega)
    · show InRange _ (GT n p Uin a (nT n p + Prm.K₁ n p))
      rw [hn]; exact inR_nat (by positivity) (by exact_mod_cast hNa) (by omega)
    · show InRange _ (2 ^ Prm.qQ n p * GT n p Uin a (nT n p + Prm.K₁ n p))
      rw [hn, hQ]; exact inR_nat (by positivity) (by exact_mod_cast hsc2) (by omega)
    · show InRange _ (GT n p Uin a (KMt n p + 3) + 2 ^ Prm.qQ n p * GT n p Uin a (nT n p + Prm.K₁ n p))
      rw [ho, hn, hQ]; exact inR_nat (by positivity) (by exact_mod_cast hlast) (by omega)
    · show InRange _ (GT n p Uin a (KMt n p + 5) * 2 ^ eSc n p +
        (GT n p Uin a (KMt n p + 3) + 2 ^ Prm.qQ n p * GT n p Uin a (nT n p + Prm.K₁ n p)))
      rw [hc, ho, hn, hQ, hE]
      have hr'' : ((Enum.equiv (yT n p a).1 : Fin _) : ℕ) * 2 ^ eSc n p +
          (((yT n p a).2.2.2.1 : ℕ) + 2 ^ Prm.qQ n p * bitsNat (yT n p a).2.2.1.1) < 2 ^ aT n p := by
        omega
      exact inR_nat (k := aT n p) (by positivity) (by exact_mod_cast hr'') (by omega)

theorem inR_abs {x : ℤ} {k : ℕ} (h : x.natAbs ≤ 2 ^ k) (hk : k ≤ aT n p + eT n p + 1) :
    InRange (WT n p) x := by
  apply CholC.inRange_of_abs
  have h1 : |x| ≤ 2 ^ k := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h
  exact lt_of_le_of_lt h1 (pow_lt_W (by omega))

/-- **The inputs of the stage are in range.** -/
theorem inp_range (hA : AddrP.Adm n p Uin) {q : ℕ} (hq : q < nT n p) :
    InRange (WT n p) (GT n p Uin a q) := by
  have hK := K1_le (n := n) (p := p)
  have hqa := qQ_le (n := n) (p := p)
  obtain ⟨hA8, hAJ⟩ := aT_ge (n := n) (p := p)
  by_cases h1 : q < KMt n p
  · rw [GT_mask a h1]
    have hv2 := ZMod.val_lt (a ⟨q, by
      have e : KMt n p = AddrP.KM n p := rfl
      show q < AddrP.KM n p + AddrP.AN n p; omega⟩)
    exact inR_nat (k := 1) (by positivity) (by exact_mod_cast hv2) (by omega)
  by_cases h2 : q = KMt n p
  · subst h2; rw [GT_valid a hA]
    exact inR_nat (k := 1) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) (by omega)
  by_cases h3 : q = KMt n p + 1
  · subst h3; rw [GT_level a hA]
    have : AddrP.jdv n p a ≤ Prm.J n := Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos _))
    exact inR_nat (k := aT n p + 1) (by positivity) (by
      have h' : AddrP.jdv n p a < 2 ^ (aT n p + 1) := by rw [pow_succ]; omega
      exact_mod_cast h') (by omega)
  by_cases h4 : q = KMt n p + 2
  · subst h4; rw [GT_kind a hA]
    have : AddrP.kdv n p a < 8 := Nat.mod_lt _ (by norm_num)
    exact inR_nat (k := aT n p) (by positivity) (by exact_mod_cast (show AddrP.kdv n p a < 2 ^ aT n p by omega)) (by omega)
  by_cases h5 : q = KMt n p + 3
  · subst h5; rw [GT_off a hA]
    exact inR_nat (k := Prm.qQ n p) (by positivity) (by exact_mod_cast off_lt a) (by omega)
  by_cases h6 : q = KMt n p + 4
  · subst h6
    obtain ⟨l0, l1⟩ := GT_lab_lt a hA
    exact inR_nat l0 l1 (by omega)
  by_cases h7 : q = KMt n p + 5
  · subst h7; rw [GT_col a hA]
    have := col_lt (n := n) (p := p) a
    have := dL_le (n := n) (p := p)
    exact inR_nat (k := Prm.K₁ n p) (by positivity) (by exact_mod_cast (show ((Enum.equiv (yT n p a).1 : Fin _) : ℕ) < 2 ^ Prm.K₁ n p by omega)) (by omega)
  · obtain ⟨q', rfl⟩ : ∃ q', q = KMt n p + 6 + q' := ⟨q - (KMt n p + 6), by omega⟩
    have hq' : q' < 2 * (dT n * dT n) := by unfold nT at hq; omega
    by_cases hre : q' < dT n * dT n
    · exact inR_abs (GT_matB a hA hre).1 (by omega)
    · obtain ⟨q'', rfl⟩ : ∃ q'', q' = dT n * dT n + q'' := ⟨q' - dT n * dT n, by omega⟩
      exact inR_abs (GT_matB a hA (show q'' < dT n * dT n by omega)).2 (by omega)

theorem inR_absW {x : ℤ} {k : ℕ} (h : x.natAbs ≤ 2 ^ k) (hk : k + 1 ≤ WT n p - 1) :
    InRange (WT n p) x := by
  apply CholC.inRange_of_abs
  have h1 : |x| ≤ 2 ^ k := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h
  exact lt_of_le_of_lt h1 (pow_lt_pow_right₀ (by norm_num) (by omega))

theorem fin_allIn (hA : AddrP.Adm n p Uin) : (finW n p).AllIn (WT n p) (GT n p Uin a) := by
  have hv := inp_range a hA (q := KMt n p) (by unfold nT; omega)
  have htw := (tInT a hA).tw_bd
  set S := (T n p).K₁ + (T n p).K₂ + (T n p).Kh + (T n p).bF with hS
  have hb : 2 * S ≤ 2 ^ (S + 1) := by
    have : S < 2 ^ S := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  have hSW : S + 1 + 1 ≤ WT n p - 1 := by
    have := (WT_facts (n := n) (p := p)).2.2.2
    have e : S = Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p := rfl
    omega
  have hval : GT n p Uin a (KMt n p) = 0 ∨ GT n p Uin a (KMt n p) = 1 := by
    rw [GT_valid a hA]; split_ifs <;> simp
  refine ⟨hv, inR_absW (htw.trans hb) hSW, ?_⟩
  show InRange _ (GT n p Uin a (KMt n p) * GT n p Uin a ((T n p).oT (oTm n p) + 2))
  rcases hval with h0 | h1
  · rw [h0, zero_mul]; exact XC.inRange_zero
  · rw [h1, one_mul]; exact inR_absW (htw.trans hb) hSW

/-- **Every entry of the stage is in range.** -/
theorem allIn_T (hA : AddrP.Adm n p Uin) :
    ∀ y ∈ progT n p, y.AllIn (WT n p) (GT n p Uin a) ∧ y.Pre (GT n p Uin a) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  refine ⟨?_, trivial⟩
  show x.AllIn (WT n p) (GT n p Uin a)
  simp only [progW, List.mem_append, List.mem_ofFn, List.mem_singleton] at hx
  rcases hx with ⟨u, rfl⟩ | hx | rfl
  · exact pre_allIn a hA u.2
  · exact (tInT a hA).allIn x hx
  · exact fin_allIn a hA

/-- **The circuit of the terminal stage computes its values.** -/
theorem stage_circuit (hA : AddrP.Adm n p Uin) :
    WF (nT n p * WT n p) (circT n p) ∧
      (∀ u < nT n p + (progT n p).length,
        Holds (run (inBits (WT n p) (nT n p) (GT n p Uin a)) (nT n p * WT n p) (circT n p))
          (outW n p u) (WT n p) (GT n p Uin a u)) ∧
      (∀ u < nT n p + (progT n p).length, Below (nT n p * WT n p + (circT n p).length) (outW n p u)) ∧
      (circT n p).length ≤ 2 + 32 * WT n p ^ 2 * xletsSize (progT n p) := by
  have hW : 1 ≤ WT n p := by have := (WT_big n p).2; omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW (progT_ok n p) (x := GT n p Uin a) (fun _ _ => rfl)
    (fun u hu => inp_range a hA hu) (GT_fix a) (allIn_T a hA)
  exact ⟨c1, c2, xletCirc_below hW (progT_ok n p) (fun u hu => inp_range a hA hu) (GT_fix a)
    (allIn_T a hA), c3⟩

end Circuit

end AddrT

end Refined

end LinearQuerySynthesis
