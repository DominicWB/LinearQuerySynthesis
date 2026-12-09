import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.U1Defs
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.P_TW11Lab
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
A numbering `ν` of the preparation's wires `XWg K₁ q Kh r β WT (PrepA …)` has **layout `(B, A)`**
(`Lay ν B A`) when its scratch is numbered consecutively from `B` in the order of the scratch registers
`SWX` (label, record and padding words, offset, branch bit, integer, failure bit, flag) and its pool from
`A` in the enumeration of `PrepA` (`ν (pool a) = A + num a`). The tag wires `WT` are free.

For such a `ν` every table `pt*` of TwinNum `Iface4` is a short list of runs (`pt*_lay`, e.g. `ptOff_lay`), whatever `WT`.
This covers the terminal (`νTP`, layout `(2 K₁ + 2, |TWrX|)`, `νTP_lay` in `LayT`) and
TwinNum's stage numberings (`νc`, `νr`: layouts `(oCS, oPrep)`, `(oRS, oPrep)` by `νc_*`, `νr_*`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW12

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW PrepG TwinRC TwinLX LX CopyW TW11

/-! ### Runs read pointwise -/

theorem runsN_getD_cons (a l : ℕ) (rs : List (ℕ × ℕ)) (j : ℕ) :
    (runsN ((a, l) :: rs)).getD j 0 = if j < l then a + j else (runsN rs).getD (j - l) 0 := by
  rw [runsN_cons]
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_range' h]
    simp
  · rw [List.getElem?_append_right (by simp; omega)]
    simp

theorem runsN_getD_nil (j : ℕ) : (runsN []).getD j 0 = 0 := by simp [runsN]

/-- **A table over `Fin N` is a list of runs** when it agrees with them pointwise. -/
theorem ofFn_eq_runs {N : ℕ} (f : Fin N → ℕ) (rs : List (ℕ × ℕ)) (hN : (rs.map Prod.snd).sum = N)
    (h : ∀ j : Fin N, f j = (runsN rs).getD j 0) : List.ofFn f = runsN rs := by
  apply List.ext_getElem
  · simp [length_runsN, hN]
  · intro i h1 h2
    rw [List.getElem_ofFn, h ⟨i, by simpa using h1⟩, List.getD_eq_getElem _ _ h2]

theorem finRange_eq_runs {N : ℕ} (f : Fin N → ℕ) (rs : List (ℕ × ℕ)) (hN : (rs.map Prod.snd).sum = N)
    (h : ∀ j : Fin N, f j = (runsN rs).getD j 0) : (List.finRange N).map f = runsN rs := by
  rw [← List.ofFn_eq_map]; exact ofFn_eq_runs f rs hN h

theorem finRange_one : List.finRange 1 = [0] := rfl

theorem finRange_two : List.finRange 2 = [0, 1] := rfl

theorem runsN_two_one (a b c d e f : ℕ) :
    runsN [(a, b), (c, d), (e, f)] = runsN [(a, b), (c, d)] ++ List.range' e f := by
  simp only [runsN_cons, runsN_nil, List.append_nil, List.append_assoc]

theorem num_unit (u : Unit) : num u = 0 := by
  have := (Enum.equiv u : Fin (Enum.card Unit)).isLt
  simp only [Enum.card_unit] at this
  show ((Enum.equiv u : Fin (Enum.card Unit)) : ℕ) = 0
  omega

/-! ### The ancillas through the identity embedding -/

section Refl

variable {K₁ q Kh r β : ℕ}


theorem paG_refl (x : GPA q r) :
    paG (Function.Embedding.refl (PrepA K₁ q Kh r β)) x = Sum.inl x := rfl

theorem paR_refl (x : RPA q r) :
    paR (Function.Embedding.refl (PrepA K₁ q Kh r β)) x = Sum.inr (Sum.inl x) := rfl

theorem paX_refl (x : LHh.LXorA (ppW K₁ q Kh r β)) :
    paX (Function.Embedding.refl (PrepA K₁ q Kh r β)) x = Sum.inr (Sum.inr (Sum.inl x)) := rfl

theorem paS_refl (x : PSubWA q) :
    paS (Function.Embedding.refl (PrepA K₁ q Kh r β)) x = Sum.inr (Sum.inr (Sum.inr x)) := rfl

theorem gpg_refl (i : Fin (9 * r + 11)) :
    gpg (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))) i = Sum.inl (Sum.inl i) := rfl

end Refl

/-! ### The layout -/

section Lay

variable {K₁ q Kh r β : ℕ} {WT : Type} [Fintype WT] [DecidableEq WT]

/-- **Layout `(B, A)`**: the scratch from `B`, the pool from `A`. -/
structure Lay (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ) (B A : ℕ) : Prop where
  lab : ∀ j : Fin K₁, ν (.inl (.inl (.inl (.inr (.inl j))))) = B + j
  rcw : ∀ j : Fin (CoefW.KW q Kh r β), ν (.inl (.inl (.inl (.inr (.inr (.inl j)))))) = B + K₁ + j
  pad : ∀ j : Fin K₁, ν (.inl (.inl (.inl (.inr (.inr (.inr j)))))) = B + K₁ + CoefW.KW q Kh r β + j
  off : ∀ j : Fin q, ν (.inl (.inl (.inr (.inl j)))) = B + K₁ + CoefW.KW q Kh r β + K₁ + j
  flg : ∀ u : Fin 1, ν (.inl (.inl (.inr (.inr u)))) = B + K₁ + CoefW.KW q Kh r β + K₁ + q + 1 + r + 1
  pool : ∀ a : PrepA K₁ q Kh r β, ν (.inl (.inr a)) = A + num a
  br : ∀ u : Fin 1, ν (.inr (.inl (.inl u))) = B + K₁ + CoefW.KW q Kh r β + K₁ + q
  int : ∀ j : Fin r, ν (.inr (.inl (.inr j))) = B + K₁ + CoefW.KW q Kh r β + K₁ + q + 1 + j
  fail : ∀ u : Fin 1, ν (.inr (.inr u)) = B + K₁ + CoefW.KW q Kh r β + K₁ + q + 1 + r

variable {ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ} {B A : ℕ}

omit [Fintype WT] [DecidableEq WT] in
theorem Lay.recW (h : Lay ν B A) (i : Fin (CoefW.KW q Kh r β)) :
    ν (recW K₁ q Kh r β WT i) = B + K₁ + i := h.rcw i

omit [Fintype WT] [DecidableEq WT] in
theorem Lay.offW (h : Lay ν B A) (j : Fin q) :
    ν (offW K₁ q Kh r β WT j) = B + K₁ + CoefW.KW q Kh r β + K₁ + j := h.off j

omit [Fintype WT] [DecidableEq WT] in
theorem Lay.flagW (h : Lay ν B A) :
    ν (flagW K₁ q Kh r β WT) = B + K₁ + CoefW.KW q Kh r β + K₁ + q + 1 + r + 1 := h.flg 0

omit [Fintype WT] [DecidableEq WT] in
theorem Lay.poolW (h : Lay ν B A) (a : PrepA K₁ q Kh r β) :
    ν (poolW K₁ q Kh r β WT a) = A + num a := h.pool a

/-- The gadget's workspace: the branch bit, the integer and the failure bit, then its pool wires. -/
theorem Lay.gwA (h : Lay ν B A) (j : Fin (CoefG.nW r)) :
    ν (gwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))) j) =
      if (j : ℕ) < r + 2 then B + K₁ + CoefW.KW q Kh r β + K₁ + q + j else A + ((j : ℕ) - (r + 2)) := by
  have hj := j.isLt
  simp only [gw, Function.Embedding.coeFn_mk, gwF]
  split_ifs <;>
    (try simp only [h.br, h.int, h.fail, h.pool, gpg_refl, num_inl, num_fin, Fin.val_mk, Fin.val_zero]) <;>
    omega

/-! ### The tables -/

variable (K₁ q Kh r β B A)

def rsOff : List (ℕ × ℕ) := [(B + K₁ + CoefW.KW q Kh r β + K₁, q)]
def rsTgL : List (ℕ × ℕ) := [(B, K₁ + CoefW.KW q Kh r β)]
def rsTgP : List (ℕ × ℕ) := [(B + K₁ + CoefW.KW q Kh r β, K₁), (B + K₁, CoefW.KW q Kh r β)]
def rsSub : List (ℕ × ℕ) :=
  [(B + K₁, q), (B + K₁ + CoefW.KW q Kh r β + K₁, q),
    (A + (Enum.card (GPA q r) + (Enum.card (RPA q r) + Enum.card (LHh.LXorA (ppW K₁ q Kh r β)))),
      Enum.card (PSubWA q))]
def rsXor : List (ℕ × ℕ) :=
  [(B + K₁ + CoefW.KR q β, Kh), (B + K₁ + CoefW.KW q Kh r β + K₁, q),
    (A + (Enum.card (GPA q r) + Enum.card (RPA q r)), Enum.card (LHh.LXorA (ppW K₁ q Kh r β)))]
def rsCrD : List (ℕ × ℕ) :=
  [(B + K₁ + (q + 1), q + 1), (B + K₁ + CoefW.KW q Kh r β + K₁, q), (B + K₁ + cOff q Kh β, 2 * r + 4)]
def rsCrP : List (ℕ × ℕ) :=
  [(A + (9 * r + 11 + (2 * r + 4 + (2 * (r + 4 - (r + 2)) + gPh r))), crWd q r - (2 * q + 2 * r + 5))]
def rsCrW : List (ℕ × ℕ) :=
  [(A + (9 * r + 11 + (2 * r + 4 + (2 * (r + 4 - (r + 2)) + (gPh r + (crWd q r - (2 * q + 2 * r + 5)))))),
    gCr q r)]
def rsPo : List (ℕ × ℕ) := [(A + (9 * r + 11), 2 * r + 4)]
def rsPhD : List (ℕ × ℕ) := [(B + K₁ + (cOff q Kh β + 2 * (r + 2)), 2 * r + 4)]
def rsPhP : List (ℕ × ℕ) := [(A + (9 * r + 11 + (2 * r + 4)), 2 * (r + 4 - (r + 2)))]
def rsPhW : List (ℕ × ℕ) := [(A + (9 * r + 11 + (2 * r + 4 + 2 * (r + 4 - (r + 2)))), gPh r)]
def rsRwC : List (ℕ × ℕ) :=
  [(A + (9 * r + 11), 2 * r + 4), (B + K₁ + CoefW.KW q Kh r β + K₁ + q + 1 + r + 1, 1)]
def rsRwG : List (ℕ × ℕ) := [(B + K₁ + CoefW.KW q Kh r β + K₁ + q, r + 2), (A, 9 * r + 11)]
def rsNiD : List (ℕ × ℕ) := [(B + K₁ + CoefW.KW q Kh r β + K₁, 1 * (q + (r + 2) + 1))]
def rsNiP : List (ℕ × ℕ) := [(A + Enum.card (GPA q r), (q + (r + 2) + 1) + 2 - (q + (r + 2) + 1))]
def rsNiW : List (ℕ × ℕ) :=
  [(A + (Enum.card (GPA q r) + 1 * ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1))), gNι q r)]
def rsRuD : List (ℕ × ℕ) := [(B + K₁ + CoefW.KW q Kh r β + K₁ + q, 1 * ((r + 2) + 1))]
def rsRuP : List (ℕ × ℕ) :=
  [(A + (Enum.card (GPA q r) + (1 * ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1)) + gNι q r)),
    ((r + 2) + 1) + 2 - ((r + 2) + 1))]
def rsRuW : List (ℕ × ℕ) :=
  [(A + (Enum.card (GPA q r) + (1 * ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1)) + gNι q r +
    1 * (((r + 2) + 1) + 2 - ((r + 2) + 1)))), gNυ r)]
def rsScal : List (ℕ × ℕ) :=
  [(B + K₁ + CoefW.KW q Kh r β + K₁ + q + 1 + r + 1, 1), (A + (Enum.card (GPA q r) + (Enum.card (RPA q r) - 1)), 1),
    (B + K₁ + CoefW.KW q Kh r β + K₁ + q + 1 + r + 1, 1)]

variable {K₁ q Kh r β B A}

/-- Close a branch of a layout table: every numbered wire by the layout, then arithmetic. -/
macro "lay_tac " h:ident : tactic => `(tactic| (
  (try simp only [Lay.lab $h, Lay.rcw $h, Lay.pad $h, Lay.off $h, Lay.flg $h, Lay.pool $h, Lay.br $h,
    Lay.int $h, Lay.fail $h, Lay.recW $h, Lay.offW $h, Lay.flagW $h, Lay.poolW $h, Lay.gwA $h,
    Function.Embedding.coeFn_mk, paG_refl, paR_refl, paX_refl, paS_refl, num_inl, num_inr, num_pair,
    num_fin, num_unit, Enum.card_fin, Enum.card_prod, Enum.card_sum, Enum.card_unit, Fin.val_mk,
    Fin.val_zero, Fin.val_one, Fin.val_natAdd, Fin.val_castAdd, mul_zero, add_zero, mul_one]) <;>
  (try simp only [CoefW.KW, CoefR.KC] at *) <;>
  (try split_ifs) <;> omega))

theorem ptOff_lay (h : Lay ν B A) : ptOff K₁ q Kh r β WT ν = encL (runsN (rsOff K₁ q Kh r β B)) := by
  unfold ptOff
  refine congrArg encL (ofFn_eq_runs _ _ (by simp [rsOff]) fun j => ?_)
  have hj := j.isLt
  simp only [rsOff, runsN_getD_cons, runsN_getD_nil]
  show ν (Sum.inl (pOffW WT _ j)) = _
  rw [pOffW_apply]
  dsimp only [ppW] at hj ⊢
  lay_tac h

theorem ptTgL_lay (h : Lay ν B A) : ptTgL K₁ q Kh r β WT ν = encL (runsN (rsTgL K₁ q Kh r β B)) := by
  unfold ptTgL
  refine congrArg encL (ofFn_eq_runs _ _ (by simp [rsTgL]) fun j => ?_)
  have hj := j.isLt
  simp only [rsTgL, runsN_getD_cons, runsN_getD_nil]
  show ν (Sum.inl (pTgtLF WT _ j)) = _
  unfold pTgtLF
  dsimp only [ppW, PPar.KW] at hj ⊢
  split_ifs <;> lay_tac h

theorem ptTgP_lay (h : Lay ν B A) : ptTgP K₁ q Kh r β WT ν = encL (runsN (rsTgP K₁ q Kh r β B)) := by
  unfold ptTgP
  refine congrArg encL (ofFn_eq_runs _ _ (by simp [rsTgP]) fun j => ?_)
  have hj := j.isLt
  simp only [rsTgP, runsN_getD_cons, runsN_getD_nil]
  show ν (Sum.inl (pTgtPF WT _ j)) = _
  unfold pTgtPF
  dsimp only [ppW, PPar.KW] at hj ⊢
  split_ifs <;> lay_tac h

theorem ptSub_lay (h : Lay ν B A) : ptSub K₁ q Kh r β WT ν = encL (runsN (rsSub K₁ q Kh r β B A)) := by
  unfold ptSub
  refine congrArg encL ?_
  rw [labels_sum, List.map_append, List.map_map, List.map_map, labels_fin, rsSub, runsN_two_one]
  have hN : (([(B + K₁, q), (B + K₁ + CoefW.KW q Kh r β + K₁, q)] : List (ℕ × ℕ)).map Prod.snd).sum =
      2 * q := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  refine congrArg₂ (· ++ ·) (finRange_eq_runs _ _ hN fun j => ?_) (tab_num_of _ _ fun a => ?_)
  · have hj := j.isLt
    simp only [runsN_getD_cons, runsN_getD_nil, Function.comp_apply, Sum.elim_inl]
    show ν (Sum.inl (sInF K₁ q Kh r β WT j)) = _
    unfold sInF
    split_ifs <;> lay_tac h
  · simp only [Function.comp_apply, Sum.elim_inr]
    lay_tac h

theorem ptXor_lay (h : Lay ν B A) : ptXor K₁ q Kh r β WT ν = encL (runsN (rsXor K₁ q Kh r β B A)) := by
  unfold ptXor
  refine congrArg encL ?_
  rw [labels_sum, List.map_append, List.map_map, List.map_map, labels_fin, rsXor, runsN_two_one]
  have hN : (([(B + K₁ + CoefW.KR q β, Kh), (B + K₁ + CoefW.KW q Kh r β + K₁, q)] : List (ℕ × ℕ)).map
      Prod.snd).sum = ((ppW K₁ q Kh r β).Kh + (ppW K₁ q Kh r β).q) * 1 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  refine congrArg₂ (· ++ ·) (finRange_eq_runs _ _ hN fun j => ?_) (tab_num_of _ _ fun a => ?_)
  · have hj := j.isLt
    simp only [runsN_getD_cons, runsN_getD_nil, Function.comp_apply, Sum.elim_inl]
    show ν (Sum.inl (pXInF (ppW K₁ q Kh r β) WT ⟨j, _⟩)) = _
    unfold pXInF
    dsimp only [ppW] at hj ⊢
    split_ifs <;> lay_tac h
  · simp only [Function.comp_apply, Sum.elim_inr]
    lay_tac h

theorem ptCrD_lay (h : Lay ν B A) : ptCrD K₁ q Kh r β WT ν = encL (runsN (rsCrD K₁ q Kh r β B)) := by
  unfold ptCrD
  refine congrArg encL (ofFn_eq_runs _ _ (by simp [rsCrD]; omega) fun j => ?_)
  have hj := j.isLt
  simp only [rsCrD, runsN_getD_cons, runsN_getD_nil]
  simp only [crIn1, Function.Embedding.coeFn_mk, crInF]
  split_ifs <;> lay_tac h

theorem ptCrP_lay (h : Lay ν B A) : ptCrP K₁ q Kh r β WT ν = encL (runsN (rsCrP q r A)) := by
  unfold ptCrP
  refine congrArg encL ?_
  rw [finRange_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, rsCrP, runsN_cons, runsN_nil,
    List.append_nil]
  refine tab_fin_of _ _ fun j => ?_
  simp only [padCr]
  lay_tac h

theorem ptCrW_lay (h : Lay ν B A) : ptCrW K₁ q Kh r β WT ν = encL (runsN (rsCrW q r A)) := by
  unfold ptCrW
  refine congrArg encL ?_
  rw [rsCrW, runsN_cons, runsN_nil, List.append_nil]
  refine ofFn_run _ _ fun j => ?_
  simp only [workCr]
  lay_tac h

theorem ptPo_lay (h : Lay ν B A) : ptPo K₁ q Kh r β WT ν = encL (runsN (rsPo r A)) := by
  unfold ptPo
  refine congrArg encL ?_
  rw [rsPo, runsN_cons, runsN_nil, List.append_nil]
  refine ofFn_run _ _ fun j => ?_
  simp only [poW, Function.Embedding.coeFn_mk]
  lay_tac h

theorem ptPhD_lay (h : Lay ν B A) : ptPhD K₁ q Kh r β WT ν = encL (runsN (rsPhD K₁ q Kh r β B)) := by
  unfold ptPhD
  refine congrArg encL ?_
  rw [rsPhD, runsN_cons, runsN_nil, List.append_nil]
  refine ofFn_run _ _ fun j => ?_
  exact (h.recW _).trans (by simp only [Fin.val_mk]; omega)

theorem ptPhP_lay (h : Lay ν B A) : ptPhP K₁ q Kh r β WT ν = encL (runsN (rsPhP r A)) := by
  unfold ptPhP
  refine congrArg encL ?_
  rw [finRange_two, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, rsPhP,
    runsN_cons, runsN_nil, List.append_nil,
    show 2 * (r + 4 - (r + 2)) = (r + 4 - (r + 2)) + (r + 4 - (r + 2)) by omega, ← List.range'_append]
  refine congrArg₂ (· ++ ·) (tab_fin_of _ _ fun j => ?_) (tab_fin_of _ _ fun j => ?_)
  · simp only [padPh]
    lay_tac h
  · simp only [padPh]
    lay_tac h

theorem ptPhW_lay (h : Lay ν B A) : ptPhW K₁ q Kh r β WT ν = encL (runsN (rsPhW r A)) := by
  unfold ptPhW
  refine congrArg encL ?_
  rw [rsPhW, runsN_cons, runsN_nil, List.append_nil]
  refine ofFn_run _ _ fun j => ?_
  simp only [workPh]
  lay_tac h

theorem gcwA_val (j : Fin (2 * r + 5)) :
    ((gcwA K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))) j :
      XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β))) =
      if hj : (j : ℕ) < 2 * r + 4 then poW K₁ Kh β WT (paG (Function.Embedding.refl (PrepA K₁ q Kh r β))) ⟨j, hj⟩
      else flagW K₁ q Kh r β WT := by
  unfold gcwA gcw
  simp only [Function.Embedding.coeFn_mk, gcwF]
  split_ifs <;> rfl

theorem ptRwC_lay (h : Lay ν B A) : ptRwC K₁ q Kh r β WT ν = encL (runsN (rsRwC K₁ q Kh r β B A)) := by
  unfold ptRwC tblC
  refine congrArg encL (ofFn_eq_runs _ _ (by simp [rsRwC]) fun j => ?_)
  have hj := j.isLt
  simp only [rsRwC, runsN_getD_cons, runsN_getD_nil, Function.comp_apply, gψF, Sum.elim_inl]
  rw [gcwA_val]
  split_ifs <;> (try simp only [poW, Function.Embedding.coeFn_mk]) <;> lay_tac h

theorem ptRwG_lay (h : Lay ν B A) : ptRwG K₁ q Kh r β WT ν = encL (runsN (rsRwG K₁ q Kh r β B A)) := by
  unfold ptRwG tblG
  refine congrArg encL (ofFn_eq_runs _ _ (by simp [rsRwG, CoefG.nW]; omega) fun j => ?_)
  have hj := j.isLt
  simp only [CoefG.nW] at hj
  simp only [rsRwG, runsN_getD_cons, runsN_getD_nil, Function.comp_apply, gψF, Sum.elim_inr]
  lay_tac h

theorem ptNiD_lay (h : Lay ν B A) : ptNiD K₁ q Kh r β WT ν = encL (runsN (rsNiD K₁ q Kh r β B)) := by
  unfold ptNiD
  refine congrArg encL ?_
  rw [rsNiD, runsN_cons, runsN_nil, List.append_nil]
  refine ofFn_run _ _ fun j => ?_
  have hj := j.isLt
  simp only [rιIn1, rιIn, Function.Embedding.coeFn_mk, rιInF]
  split_ifs <;> lay_tac h

theorem ptNiP_lay (h : Lay ν B A) : ptNiP K₁ q Kh r β WT ν = encL (runsN (rsNiP q r A)) := by
  unfold ptNiP
  refine congrArg encL ?_
  rw [finRange_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, rsNiP, runsN_cons, runsN_nil,
    List.append_nil]
  refine tab_fin_of _ _ fun j => ?_
  lay_tac h

theorem ptNiW_lay (h : Lay ν B A) : ptNiW K₁ q Kh r β WT ν = encL (runsN (rsNiW q r A)) := by
  unfold ptNiW
  refine congrArg encL ?_
  rw [rsNiW, runsN_cons, runsN_nil, List.append_nil]
  refine ofFn_run _ _ fun j => ?_
  lay_tac h

theorem ptRuD_lay (h : Lay ν B A) : ptRuD K₁ q Kh r β WT ν = encL (runsN (rsRuD K₁ q Kh r β B)) := by
  unfold ptRuD
  refine congrArg encL ?_
  rw [rsRuD, runsN_cons, runsN_nil, List.append_nil]
  refine ofFn_run _ _ fun j => ?_
  have hj := j.isLt
  simp only [rυIn1, rυIn, Function.Embedding.coeFn_mk, rυInF]
  split_ifs <;> lay_tac h

theorem ptRuP_lay (h : Lay ν B A) : ptRuP K₁ q Kh r β WT ν = encL (runsN (rsRuP q r A)) := by
  unfold ptRuP
  refine congrArg encL ?_
  rw [finRange_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, rsRuP, runsN_cons, runsN_nil,
    List.append_nil]
  refine tab_fin_of _ _ fun j => ?_
  lay_tac h

theorem ptRuW_lay (h : Lay ν B A) : ptRuW K₁ q Kh r β WT ν = encL (runsN (rsRuW q r A)) := by
  unfold ptRuW
  refine congrArg encL ?_
  rw [rsRuW, runsN_cons, runsN_nil, List.append_nil]
  refine ofFn_run _ _ fun j => ?_
  lay_tac h

theorem ptScal_lay (h : Lay ν B A) : ptScal K₁ q Kh r β WT ν = encL (runsN (rsScal K₁ q Kh r β B A)) := by
  unfold ptScal
  have e1 : ν dfltW = B + K₁ + CoefW.KW q Kh r β + K₁ + q + 1 + r + 1 := h.flagW
  have e2 : ν (rTgt K₁ Kh β WT (paR (Function.Embedding.refl (PrepA K₁ q Kh r β)))) =
      A + (Enum.card (GPA q r) + (Enum.card (RPA q r) - 1)) := by
    simp only [PrepGW.rTgt]
    lay_tac h
  have e3 : ν (Sum.inl (pFlagW WT (ppW K₁ q Kh r β) (P := PrepA K₁ q Kh r β) 0)) =
      B + K₁ + CoefW.KW q Kh r β + K₁ + q + 1 + r + 1 := h.flg 0
  rw [e1, e2, e3]
  rfl

end Lay

end TW12

end GenA2

end RS

end Refined

end LinearQuerySynthesis
