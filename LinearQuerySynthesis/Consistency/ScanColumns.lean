import LinearQuerySynthesis.Consistency.ScanGates
import LinearQuerySynthesis.Consistency.StreamColumns

/-! # Lemma H.1: the gate count of the scan under the lemma's own (column-only) hypothesis -/

/-!
Manuscript, `oracle_synthesis_10-12-26.tex` l.2451 (Lemma `lem:stream-rows`): "Suppose
`1 ≤ s ≤ d/64`, and the computed last `s` columns `Y'` approximate a `d × s` contraction `Y` […]
with `‖Y' - Y‖ ≤ 1/16`. A deterministic scan selects `s` distinct rows `I` with `‖Y_I‖ < 1/2`.
Given the selection copy of the columns specified below, the scan uses `O(d s² (1 + log d)²)`
Boolean gates."

`Refined.SelC.onePass_scan_gates` (`Consistency/ScanGates.lean`) proves the gate count under the
package's whole-matrix hypothesis (`‖U‖ ≤ 1`, `‖cm V' - U‖ ≤ ε ≤ 1/16`) and for dyadic entries of
`V'`. Neither is in the lemma. Here:

* **the hypothesis is the lemma's**: a contraction `Y` with `‖Y' - Y‖ ≤ 1/16` for the last `s`
  columns `Y'` of the supplied matrix; nothing is assumed on the other columns;
* **dyadic entries are not assumed**: that hypothesis only served the `2 d²` matrix words of the
  layout (their values and their range), which the scan does not read; the selection copy is
  dyadic by construction (`copyMat_den`);
* `ε` is removed: the bound is `1/16` as in the lemma (the form with `ε ≤ 1/16` is equivalent);
* **the output does not depend on the `2 d²` matrix input words**: the circuit marks the selected
  rows for every integer value of those words (`onePass_scan_cols`, `onePass_scan_of_copy`).

Declarations:

* `SLC.WExp.VarsGe`, `Refined.XC.XE.VarsGe`, `Refined.XC.xletCirc_of_fix_free`: a let-program none
  of whose entries reads a variable below `t` computes the same words whatever the input words
  below `t` are.
* `Refined.SelC.scanProg_varsGe`: no entry of the scan program reads a matrix word.
* `Refined.SelC.scan_circuit_free`: `scan_circuit` with arbitrary matrix input words.
* `Refined.SelC.copy_norm_cols`, `selBounds_of_copy`, `selBounds_copyMat_cols`: the size hypotheses
  of the scan from the column hypothesis alone.
* **`Refined.SelC.onePass_scan_cols`**: the gate count and the output of the scan under the column
  hypothesis, for arbitrary matrix input words.
* **`Refined.SelC.onePass_scan_of_copy`**: the same with the input stated as in the lemma: the
  copy words are the numerators of the selection copy `onePassCopy V'`.
* **`Refined.SelC.onePass_lemma_H1`**: Lemma H.1 in one statement (selection and gate count).
* `Refined.SelC.onePass_scan_gates_cols`, `onePass_scan_gates_of_cols`: the form of
  `onePass_scan_gates` under the column hypothesis, and the statement of `onePass_scan_gates`
  itself derived from it.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

/-! ### Entries that read no variable below `t` -/

namespace SLC

namespace WExp

/-- The variables used are at or above `t`. -/
def VarsGe (t : ℕ) : WExp → Prop
  | var u => t ≤ u
  | cst _ => True
  | add a b => a.VarsGe t ∧ b.VarsGe t
  | sub a b => a.VarsGe t ∧ b.VarsGe t
  | mul a b => a.VarsGe t ∧ b.VarsGe t
  | sar a _ => a.VarsGe t

theorem eval_congr_ge {t : ℕ} : ∀ {x : WExp}, x.VarsGe t → ∀ {v v' : ℕ → ℤ},
    (∀ u, t ≤ u → v u = v' u) → x.eval v = x.eval v'
  | var u, h, _, _, hv => hv u h
  | cst _, _, _, _, _ => rfl
  | add a b, h, v, v', hv => by
    simp only [eval]; rw [eval_congr_ge h.1 hv, eval_congr_ge h.2 hv]
  | sub a b, h, v, v', hv => by
    simp only [eval]; rw [eval_congr_ge h.1 hv, eval_congr_ge h.2 hv]
  | mul a b, h, v, v', hv => by
    simp only [eval]; rw [eval_congr_ge h.1 hv, eval_congr_ge h.2 hv]
  | sar a c, h, v, v', hv => by
    simp only [eval]; rw [eval_congr_ge (x := a) h hv]

theorem allIn_congr_ge {t W : ℕ} : ∀ {x : WExp}, x.VarsGe t → ∀ {v v' : ℕ → ℤ},
    (∀ u, t ≤ u → v u = v' u) → x.AllIn W v → x.AllIn W v'
  | var u, h, v, v', hv, ha => by
    show InRange W (v' u); rw [← hv u h]; exact ha
  | cst _, _, _, _, _, ha => ha
  | add a b, h, v, v', hv, ha =>
    ⟨allIn_congr_ge h.1 hv ha.1, allIn_congr_ge h.2 hv ha.2.1, by
      rw [← eval_congr_ge h.1 hv, ← eval_congr_ge h.2 hv]; exact ha.2.2⟩
  | sub a b, h, v, v', hv, ha =>
    ⟨allIn_congr_ge h.1 hv ha.1, allIn_congr_ge h.2 hv ha.2.1, by
      rw [← eval_congr_ge h.1 hv, ← eval_congr_ge h.2 hv]; exact ha.2.2⟩
  | mul a b, h, v, v', hv, ha =>
    ⟨allIn_congr_ge h.1 hv ha.1, allIn_congr_ge h.2 hv ha.2.1, by
      rw [← eval_congr_ge h.1 hv, ← eval_congr_ge h.2 hv]; exact ha.2.2⟩
  | sar a c, h, v, v', hv, ha =>
    ⟨allIn_congr_ge (x := a) h hv ha.1, by
      rw [← eval_congr_ge (x := a) h hv]; exact ha.2⟩

end WExp

end SLC

namespace Refined

namespace XC

open SLC

namespace XE

/-- The variables used by an entry are at or above `t`. -/
def VarsGe (t : ℕ) : XE → Prop
  | e x => x.VarsGe t
  | div a b => t ≤ a ∧ t ≤ b
  | sqrt a => t ≤ a

theorem eval_congr_ge {t : ℕ} {x : XE} (h : x.VarsGe t) {v v' : ℕ → ℤ}
    (hv : ∀ u, t ≤ u → v u = v' u) : x.eval v = x.eval v' := by
  cases x with
  | e x => exact WExp.eval_congr_ge h hv
  | div a b => simp only [eval]; rw [hv a h.1, hv b h.2]
  | sqrt a => simp only [eval]; rw [hv a h]

theorem allIn_congr_ge {t W : ℕ} {x : XE} (h : x.VarsGe t) {v v' : ℕ → ℤ}
    (hv : ∀ u, t ≤ u → v u = v' u) (ha : x.AllIn W v) : x.AllIn W v' := by
  cases x with
  | e x => exact WExp.allIn_congr_ge h hv ha
  | div a b =>
    show InRange W (v' a / v' b)
    rw [← hv a h.1, ← hv b h.2]; exact ha
  | sqrt a =>
    show InRange W (Nat.sqrt (v' a).toNat : ℤ)
    rw [← hv a h]; exact ha

theorem pre_congr_ge {t : ℕ} {x : XE} (h : x.VarsGe t) {v v' : ℕ → ℤ}
    (hv : ∀ u, t ≤ u → v u = v' u) (ha : x.Pre v) : x.Pre v' := by
  cases x with
  | e x => trivial
  | div a b =>
    show 0 ≤ v' a ∧ 1 ≤ v' b
    rw [← hv a h.1, ← hv b h.2]; exact ha
  | sqrt a =>
    show 0 ≤ v' a
    rw [← hv a h]; exact ha

end XE

/-- The representative of `z` modulo `2^W` in the range of `W`-bit two's complement. -/
def tcRep (W : ℕ) (z : ℤ) : ℤ := (z + 2 ^ (W - 1)) % 2 ^ W - 2 ^ (W - 1)

theorem tcRep_inRange {W : ℕ} (hW : 1 ≤ W) (z : ℤ) : InRange W (tcRep W z) := by
  have e : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ', Nat.sub_add_cancel hW]
  have hpos : (0 : ℤ) < 2 ^ W := by positivity
  have h0 := Int.emod_nonneg (z + 2 ^ (W - 1)) hpos.ne'
  have h1 := Int.emod_lt_of_pos (z + 2 ^ (W - 1)) hpos
  unfold tcRep InRange
  constructor <;> linarith

theorem tcRep_emod (W : ℕ) (z : ℤ) : tcRep W z % 2 ^ W = z % 2 ^ W := by
  have h : (z + 2 ^ (W - 1)) % 2 ^ W - 2 ^ (W - 1) ≡ z + 2 ^ (W - 1) - 2 ^ (W - 1)
      [ZMOD 2 ^ W] := (Int.mod_modEq _ _).sub_right _
  rw [add_sub_cancel_right] at h
  exact h

/-- **The circuit of a let-program does not depend on input words that no entry reads.** For a
let-program none of whose entries reads a variable below `t ≤ nIn`, a fixed point `F` (in range on
the input words from `t` on, with its entries in range and their preconditions met) and input
words `x` that agree with `F` on the input words from `t` on **and are arbitrary integers below
`t`**: every variable from `t` on has its word holding its value after running the circuit on
`x`. -/
theorem xletCirc_of_fix_free {W nIn t : ℕ} (hW : 1 ≤ W) {xs : List XE} (hok : XLetsOK xs nIn)
    (hge : ∀ y ∈ xs, y.VarsGe t) (htn : t ≤ nIn) {F x : ℕ → ℤ}
    (hx : ∀ u, t ≤ u → u < nIn → x u = F u) (hin : ∀ u, t ≤ u → u < nIn → InRange W (F u))
    (hfix : XIsFix xs F nIn) (hall : ∀ y ∈ xs, y.AllIn W F ∧ y.Pre F) :
    WF (nIn * W) (xwcirc W nIn (xletsProg nIn xs)) ∧
      (∀ u, t ≤ u → u < nIn + xs.length →
        Holds (run (inBits W nIn x) (nIn * W) (xwcirc W nIn (xletsProg nIn xs)))
          (xwout W nIn (xletsProg nIn xs) (xletsReg nIn xs u)) W (F u)) ∧
      (xwcirc W nIn (xletsProg nIn xs)).length ≤ 2 + 32 * W ^ 2 * xletsSize xs := by
  obtain ⟨F', hlo, hFF⟩ : ∃ F' : ℕ → ℤ, (∀ u, u < t → F' u = tcRep W (x u)) ∧
      ∀ u, t ≤ u → F u = F' u :=
    ⟨fun u => if u < t then tcRep W (x u) else F u, fun u h => ite_eq_left h,
      fun u hu => (ite_eq_right (Nat.not_lt.2 hu)).symm⟩
  have hfix' : XIsFix xs F' nIn := fun j hj => by
    rw [← hFF (nIn + j) (by omega), hfix j hj]
    exact XE.eval_congr_ge (hge _ (List.getElem_mem hj)) hFF
  have hall' : ∀ y ∈ xs, y.AllIn W F' ∧ y.Pre F' := fun y hy =>
    ⟨XE.allIn_congr_ge (hge y hy) hFF (hall y hy).1, XE.pre_congr_ge (hge y hy) hFF (hall y hy).2⟩
  have hin' : ∀ u < nIn, InRange W (F' u) := fun u hu => by
    by_cases h : u < t
    · rw [hlo u h]; exact tcRep_inRange hW _
    · rw [← hFF u (by omega)]; exact hin u (by omega) hu
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW hok (x := F') (fun _ _ => rfl) hin' hfix' hall'
  have hbits : inBits W nIn F' = inBits W nIn x := by
    funext i
    unfold inBits
    split_ifs with hi
    · have hu : i / W < nIn := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hi)
      have e : F' (i / W) % 2 ^ W = x (i / W) % 2 ^ W := by
        by_cases h : i / W < t
        · rw [hlo _ h]; exact tcRep_emod W _
        · rw [← hFF _ (by omega), hx _ (by omega) hu]
      rw [e]
    · rfl
  refine ⟨c1, fun u hu1 hu2 => ?_, c3⟩
  have := c2 u hu2
  rwa [hbits, ← hFF u hu1] at this

end XC

namespace ChildC

open SLC

theorem sumE_varsGe {t : ℕ → WExp} {N : ℕ} (h : ∀ j, (t j).VarsGe N) :
    ∀ n, (sumE t n).VarsGe N
  | 0 => trivial
  | n + 1 => ⟨sumE_varsGe h n, h n⟩

end ChildC

namespace SelC

open SLC XC Exec Exec.OnePass Matrix

/-! ### The scan program reads no matrix word -/

section NoMatrix

variable (k s : ℕ)

theorem nW_le_yrI (u j : ℕ) : StageC.nW k s ≤ yrI k s u j := by unfold yrI oY; omega
theorem nW_le_yiI (u j : ℕ) : StageC.nW k s ≤ yiI k s u j := by unfold yiI oY; omega
theorem nW_le_r0rI (a j : ℕ) : StageC.nW k s ≤ r0rI k s a j := by unfold r0rI oR0 oY; omega
theorem nW_le_r0iI (a j : ℕ) : StageC.nW k s ≤ r0iI k s a j := by unfold r0iI oR0 oY; omega
theorem nW_le_stB (u : ℕ) : StageC.nW k s ≤ stB k s u := by unfold stB oS oR0 oY; omega
theorem nW_le_vI (u a : ℕ) : StageC.nW k s ≤ vI k s u a := by
  have := nW_le_stB k s u; unfold vI; omega
theorem nW_le_wI (u a : ℕ) : StageC.nW k s ≤ wI k s u a := by
  have := nW_le_stB k s u; unfold wI; omega
theorem nW_le_prI (u a : ℕ) : StageC.nW k s ≤ prI k s u a := by
  have := nW_le_stB k s u; unfold prI; omega
theorem nW_le_piI (u a : ℕ) : StageC.nW k s ≤ piI k s u a := by
  have := nW_le_stB k s u; unfold piI; omega
theorem nW_le_lI (u : ℕ) : StageC.nW k s ≤ lI k s u := by
  have := nW_le_stB k s u; unfold lI; omega
theorem nW_le_qI (u : ℕ) : StageC.nW k s ≤ qI k s u := by
  have := nW_le_stB k s u; unfold qI; omega
theorem nW_le_xaI (u : ℕ) : StageC.nW k s ≤ xaI k s u := by
  have := nW_le_stB k s u; unfold xaI; omega
theorem nW_le_accI (u : ℕ) : StageC.nW k s ≤ accI k s u := by
  have := nW_le_stB k s u; unfold accI; omega
theorem nW_le_sgI (u : ℕ) : StageC.nW k s ≤ sgI k s u := by
  have := nW_le_stB k s u; unfold sgI; omega
theorem nW_le_dI (u : ℕ) : StageC.nW k s ≤ dI k s u := by
  have := nW_le_stB k s u; unfold dI; omega
theorem nW_le_pairI (u a j t : ℕ) : StageC.nW k s ≤ pairI k s u a j t := by
  have := nW_le_stB k s u; unfold pairI; omega
theorem nW_le_rrI (u a j : ℕ) : StageC.nW k s ≤ rrI k s u a j := by
  unfold rrI; split_ifs
  · exact nW_le_r0rI k s a j
  · exact nW_le_pairI k s _ a j 6
theorem nW_le_riI (u a j : ℕ) : StageC.nW k s ≤ riI k s u a j := by
  unfold riI; split_ifs
  · exact nW_le_r0iI k s a j
  · exact nW_le_pairI k s _ a j 7
theorem nW_le_cI (u : ℕ) : StageC.nW k s ≤ cI k s u := by unfold cI oC oS oR0 oY; omega
theorem nW_le_ltI (u : ℕ) : StageC.nW k s ≤ ltI k s u := by unfold ltI oC oS oR0 oY; omega
theorem nW_le_selI (u : ℕ) : StageC.nW k s ≤ selI k s u := by unfold selI oC oS oR0 oY; omega
theorem nW_le_sI (u : ℕ) : StageC.nW k s ≤ sI k s u := by unfold sI oC oS oR0 oY; omega

theorem r0Ent_varsGe (b p N : ℕ) : (r0Ent s b p).VarsGe N := by
  unfold r0Ent
  split_ifs <;> exact trivial

theorem pairE_varsGe (B u a j t : ℕ) : (pairE k s B u a j t).VarsGe (StageC.nW k s) := by
  unfold pairE
  split_ifs <;>
    simp [XE.VarsGe, WExp.VarsGe, nW_le_vI, nW_le_wI, nW_le_dI, nW_le_sgI, nW_le_pairI,
      nW_le_rrI, nW_le_riI]

theorem slotE_varsGe (bs b W B u q : ℕ) :
    (slotE k s bs b W B u q).VarsGe (StageC.nW k s) := by
  unfold slotE
  split_ifs
  all_goals first
    | exact pairE_varsGe k s B _ _ _ _
    | exact ChildC.sumE_varsGe (fun j => by
        simp [WExp.VarsGe, nW_le_rrI, nW_le_riI, nW_le_yrI, nW_le_yiI, nW_le_prI, nW_le_piI,
          nW_le_vI, nW_le_wI]) s
    | simp [XE.VarsGe, WExp.VarsGe, nW_le_lI, nW_le_qI, nW_le_xaI, nW_le_accI, nW_le_sgI]

theorem cntE_varsGe (W u t : ℕ) : (cntE k s W u t).VarsGe (StageC.nW k s) := by
  unfold cntE
  split_ifs <;>
    simp [XE.VarsGe, WExp.VarsGe, nW_le_cI, nW_le_accI, nW_le_ltI, nW_le_selI, nW_le_sI]

/-- **No entry of the scan program reads a matrix word**: every variable it uses is at or above
`StageC.nW k s = 2 d²`, the start of the selection copy. -/
theorem scanProg_varsGe (bs b W B : ℕ) :
    ∀ y ∈ scanProg k s bs b W B, y.VarsGe (StageC.nW k s) := by
  intro y hy
  simp only [scanProg, List.mem_append, List.mem_ofFn] at hy
  rcases hy with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact r0Ent_varsGe s b p _
  · exact slotE_varsGe k s bs b W B _ _
  · exact cntE_varsGe k s W _ _

end NoMatrix

section CircuitFree

variable {k s e bs b W B : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {vr vi : ℕ → ℕ → ℤ}

/-- **The Boolean circuit of the scan alone, for arbitrary matrix input words.** `scan_circuit`
with input words `x` that agree with the values of the layout on the selection copy only
(`StageC.nW k s ≤ u < oR0 k s`); the `2 d²` matrix words `x u`, `u < StageC.nW k s`, are arbitrary
integers. -/
theorem scan_circuit_free (hV : ChildC.VNum (k := k) e V' vr vi) (H : SelBounds k s e bs b V' vr vi)
    (hBP : 15 * Pb k s bs b ≤ B * (8 * 2 ^ (b + 2 * (bs + 3))))
    (hWM : Tb k s (Mv k s e bs b B) < 2 ^ (W - 1)) {x : ℕ → ℤ}
    (hx : ∀ u, StageC.nW k s ≤ u → u < oR0 k s → x u = selV k s e bs b B V' vr vi u) :
    WF (oR0 k s * W) (scanCirc k s bs b W B) ∧
      (scanCirc k s bs b W B).length ≤ 2 + 32 * W ^ 2 * xletsSize (scanProg k s bs b W B) ∧
      ∀ u < k + s,
        Holds (run (inBits W (oR0 k s) x) (oR0 k s * W) (scanCirc k s bs b W B))
          (scanOut k s bs b W B (accI k s u)) W (accT k s e bs b V' vr vi u) ∧
        Holds (run (inBits W (oR0 k s) x) (oR0 k s * W) (scanCirc k s bs b W B))
          (scanOut k s bs b W B (selI k s u)) W (selT k s e bs b V' vr vi u) := by
  obtain ⟨hfix, hall, hrng⟩ := sel_parts (W := W) (B := B) hV H hBP hWM
  have hok := selProg_ok (k := k) (s := s) (e := e) (bs := bs) (b := b) (W := W) (B := B)
  unfold selProg at hfix hok hall
  -- split off the selection copy, and the indicators and the permuted matrix
  obtain ⟨-, hfix1⟩ := xIsFix_append.1 hfix
  obtain ⟨fR, hfix2⟩ := xIsFix_append.1 hfix1
  obtain ⟨fS, hfix3⟩ := xIsFix_append.1 hfix2
  obtain ⟨fC, -⟩ := xIsFix_append.1 hfix3
  obtain ⟨-, hok1⟩ := xLetsOK_append.1 hok
  obtain ⟨oR, hok2⟩ := xLetsOK_append.1 hok1
  obtain ⟨oS', hok3⟩ := xLetsOK_append.1 hok2
  obtain ⟨oC', -⟩ := xLetsOK_append.1 hok3
  have e0 : StageC.nW k s + (List.ofFn fun p : Fin (2 * ((k + s) * s)) => yEnt k s e bs p).length =
      oR0 k s := by simp [oR0, oY]
  rw [e0] at fR fS fC oR oS' oC'
  have hfixS : XIsFix (scanProg k s bs b W B) (selV k s e bs b B V' vr vi) (oR0 k s) :=
    xIsFix_append.2 ⟨fR, xIsFix_append.2 ⟨fS, fC⟩⟩
  have hokS : XLetsOK (scanProg k s bs b W B) (oR0 k s) :=
    xLetsOK_append.2 ⟨oR, xLetsOK_append.2 ⟨oS', oC'⟩⟩
  have hallS : ∀ y ∈ scanProg k s bs b W B, y.AllIn W (selV k s e bs b B V' vr vi) ∧
      y.Pre (selV k s e bs b B V' vr vi) := by
    intro y hy
    refine hall y ?_
    simp only [scanProg, List.mem_append] at hy ⊢
    tauto
  have hle : oR0 k s ≤ oO k s + 2 * ((k + s) * (k + s)) := by unfold oO oI oC oS; omega
  have hin : ∀ u, StageC.nW k s ≤ u → u < oR0 k s →
      InRange W (selV k s e bs b B V' vr vi u) := fun u _ hu => hrng u (by omega)
  have hW1 : 1 ≤ W := by
    have hM : 1 ≤ Mv k s e bs b B := one_le_Mv
    have hMT : Mv k s e bs b B < 2 ^ (W - 1) :=
      lt_of_le_of_lt (le_Tb_of (k := k) (s := s) hM (by nlinarith)) hWM
    by_contra h
    have h0 : W - 1 = 0 := by omega
    rw [h0] at hMT; norm_num at hMT; linarith
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix_free hW1 hokS (scanProg_varsGe k s bs b W B)
    (by unfold oR0 oY; omega) hx hin hfixS hallS
  refine ⟨c1, c3, fun u hu => ⟨?_, ?_⟩⟩
  · have hlt : accI k s u < oR0 k s + (scanProg k s bs b W B).length := by
      have h1 : u * SS s + SS s ≤ (k + s) * SS s := by
        have := Nat.mul_le_mul_right (SS s) (show u + 1 ≤ k + s by omega)
        rwa [Nat.add_one_mul] at this
      have hSS : 4 * s + 3 < SS s := by unfold SS; omega
      rw [scanProg_length]; unfold accI stB oS; omega
    have := c2 _ (nW_le_accI k s u) hlt
    rwa [selV_acc hu] at this
  · have hlt : selI k s u < oR0 k s + (scanProg k s bs b W B).length := by
      rw [scanProg_length]; unfold selI oC oS; omega
    have := c2 _ (nW_le_selI k s u) hlt
    rwa [selV_selI hu] at this

end CircuitFree

/-! ### The size hypotheses from the column hypothesis -/

section Cols

variable {k s : ℕ}

/-- `ChildC.num_abs_le` for entries of norm at most `2`. -/
theorem num_abs_le2 {n : ℤ} {z : QC} {a : ℕ} (hz : z.re = (n : ℚ) / 2 ^ a ∨ z.im = (n : ℚ) / 2 ^ a)
    (hn : ‖QC.toC z‖ ≤ 2) : |n| ≤ 2 ^ (a + 1) := by
  have hpos : (0 : ℝ) < 2 ^ a := by positivity
  have h1 : |(n : ℝ)| / 2 ^ a ≤ 2 := by
    rcases hz with h | h
    · have e : ((z.re : ℚ) : ℝ) = (n : ℝ) / 2 ^ a := by rw [h]; push_cast; rfl
      have := Complex.abs_re_le_norm (QC.toC z)
      rw [QC.toC_re, e, abs_div, abs_of_pos hpos] at this
      linarith
    · have e : ((z.im : ℚ) : ℝ) = (n : ℝ) / 2 ^ a := by rw [h]; push_cast; rfl
      have := Complex.abs_im_le_norm (QC.toC z)
      rw [QC.toC_im, e, abs_div, abs_of_pos hpos] at this
      linarith
  have h2 : |(n : ℝ)| ≤ 2 * 2 ^ a := by rwa [div_le_iff₀ hpos] at h1
  have h3 : |(n : ℝ)| ≤ 2 ^ (a + 1) := by rw [pow_succ]; nlinarith
  exact_mod_cast h3

/-- An entry of the selection copy before its factor `7/8` has norm at most `2`. -/
theorem copyMat_entry_le (bs : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (hX : ‖cm (selCopy k s bs V')‖ ≤ 1) (x y : Fin k ⊕ Fin s) :
    ‖QC.toC (copyMat bs V' x y)‖ ≤ 2 := by
  cases y with
  | inl i =>
    have h0 : copyMat bs V' x (Sum.inl i) = 0 := rfl
    rw [h0, QC.toC_zero, norm_zero]
    norm_num
  | inr j =>
    have h1 := norm_apply_le_norm (cm (selCopy k s bs V')) x j
    have h2 : cm (selCopy k s bs V') x j =
        ((7 / 8 : ℚ) : ℂ) * QC.toC (rndC bs (V' x (Sum.inr j))) := by
      rw [selCopy, cm_smul_QC, QC.toC_ofQ]; rfl
    show ‖QC.toC (rndC bs (V' x (Sum.inr j)))‖ ≤ 2
    rw [h2, norm_mul, norm_ratC] at h1
    have h3 : |((7 / 8 : ℚ) : ℝ)| = 7 / 8 := by norm_num
    rw [h3] at h1
    linarith [norm_nonneg (QC.toC (rndC bs (V' x (Sum.inr j))))]

/-- **The size hypotheses hold for the selection copy as the data, under the lemma's own
hypothesis**: a contraction `Y` within `ε ≤ 1/16` of the last `s` columns of the supplied matrix
`V'`. Nothing is assumed on the other columns of `V'`, nor on the denominators of its entries. -/
theorem selBounds_copyMat_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hY : ‖Y‖ ≤ 1)
    {ε : ℝ} (hYe : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ ε) (he1 : ε ≤ 1 / 16) :
    SelBounds k s (onePassSelBits (k + s)) (onePassSelBits (k + s)) (onePassMeshBits (k + s) s)
      (copyMat (onePassSelBits (k + s)) V')
      (StageC.vrOf (onePassSelBits (k + s)) (copyMat (onePassSelBits (k + s)) V'))
      (StageC.viOf (onePassSelBits (k + s)) (copyMat (onePassSelBits (k + s)) V')) := by
  have hX := copy_norm_cols V' hs1 hY hYe he1
  have hV := StageC.vnum_of_den (copyMat_den (onePassSelBits (k + s)) V')
  refine selBounds_of_copy (copyMat (onePassSelBits (k + s)) V')
    (copyMat_den (onePassSelBits (k + s)) V') hs1 (by rw [selCopy_copyMat]; exact hX) ?_
  intro x y hx hy
  have hz := hV (ChildC.toIx x hx) (ChildC.toIx y hy)
  rw [ChildC.ix_toIx, ChildC.ix_toIx] at hz
  have hn := copyMat_entry_le (onePassSelBits (k + s)) V' hX (ChildC.toIx x hx) (ChildC.toIx y hy)
  exact ⟨num_abs_le2 (Or.inl (by rw [hz])) hn, num_abs_le2 (Or.inr (by rw [hz])) hn⟩

end Cols

/-! ### The gate count of the scan under the hypothesis of Lemma H.1 -/

section MainCols

variable {k s : ℕ}

/-- **Lemma H.1, the gate count of the scan, under the lemma's own hypothesis and for arbitrary
matrix input words.** Let `d = k + s`, `s ≥ 1`, and let the last `s` columns `Y'` of the supplied
matrix `V'` be within `1/16` of a contraction `Y`. Let the input words `x` hold the numerators of
the selection copy on the copy words (`StageC.nW k s ≤ u < oR0 k s`; see `scanIn_copy`), **the
`2 d²` matrix words `x u`, `u < StageC.nW k s`, being arbitrary integers**. Then the Boolean circuit
`scanCirc` over `const`, `not`, `and`, `xor` with words of `scanW d = 27 ⌈log₂ d⌉ + 215` bits is
well formed, has at most `2^28 · d · s² · (1 + ⌈log₂ d⌉)²` gates, and for every row `u` its output
word `selI u` holds `1` if `u` is one of the rows `onePassRows V'` chosen by the one-pass scan, and
`0` otherwise. In particular the output does not depend on the matrix input words. -/
theorem onePass_scan_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hY : ‖Y‖ ≤ 1)
    (hYe : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ 1 / 16) {x : ℕ → ℤ}
    (hx : ∀ u, StageC.nW k s ≤ u → u < oR0 k s →
      x u = scanIn k s (onePassSelBits (k + s)) V' u) :
    WF (oR0 k s * scanW (k + s))
        (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
          (selB k s)) ∧
      (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
          (selB k s)).length ≤ 2 ^ 28 * (k + s) * s ^ 2 * (1 + Nat.clog 2 (k + s)) ^ 2 ∧
      ∀ (u : ℕ) (hu : u < k + s),
        Holds (run (inBits (scanW (k + s)) (oR0 k s) x)
            (oR0 k s * scanW (k + s))
            (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
              (selB k s)))
          (scanOut k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
            (selB k s) (selI k s u)) (scanW (k + s))
          (if ChildC.toIx u hu ∈ onePassRows V' then 1 else 0) := by
  have hV := StageC.vnum_of_den (copyMat_den (onePassSelBits (k + s)) V')
  obtain ⟨c1, c2, c3⟩ := scan_circuit_free (W := scanW (k + s)) (B := selB k s) hV
    (selBounds_copyMat_cols V' hs1 hY hYe le_rfl) (offset_ok _ _) (scanW_ok k s hs1)
    (x := x) (fun u h1 h2 => (hx u h1 h2).trans (scanIn_eq _ _ _ V' h2))
  refine ⟨c1, ?_, fun u hu => ?_⟩
  · have hsz := scanProg_size k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s)
      (scanW (k + s)) (selB k s)
    set L := Nat.clog 2 (k + s) with hL
    set d := k + s with hd
    have hq1 : 1 ≤ s * s := Nat.mul_pos hs1 hs1
    have hsq : s ≤ s * s := Nat.le_mul_self s
    have hd1 : 1 ≤ d := by omega
    have e3 : (4 * s + 2) * (4 * s + 1) + (8 * (s * s) + 4) * 5 = 56 * (s * s) + 12 * s + 22 := by
      ring
    have h90 : d * (56 * (s * s) + 12 * s + 22) ≤ d * (90 * (s * s)) :=
      Nat.mul_le_mul_left _ (by omega)
    have e90 : d * (90 * (s * s)) = 90 * (d * (s * s)) := by ring
    have hdq : d ≤ d * (s * s) := Nat.le_mul_of_pos_right _ hq1
    have hqd : s * s ≤ d * (s * s) := Nat.le_mul_of_pos_left _ hd1
    rw [e3] at hsz
    have hS : xletsSize (scanProg k s (onePassSelBits d) (onePassMeshBits d s) (scanW d)
        (selB k s)) ≤ 137 * (d * (s * s)) := by omega
    have hW : scanW d ^ 2 ≤ 46225 * (1 + L) ^ 2 := by
      have h1 : scanW d ≤ 215 * (1 + L) := by unfold scanW; omega
      calc scanW d ^ 2 ≤ (215 * (1 + L)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 46225 * (1 + L) ^ 2 := by ring
    have hZ : 1 ≤ d * (s * s) * (1 + L) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos hd1 hq1) (Nat.pow_pos (by omega))
    calc _ ≤ 2 + 32 * scanW d ^ 2 * xletsSize (scanProg k s (onePassSelBits d)
          (onePassMeshBits d s) (scanW d) (selB k s)) := c2
      _ ≤ 2 + 32 * (46225 * (1 + L) ^ 2) * (137 * (d * (s * s))) := by gcongr
      _ = 2 + 202650400 * (d * (s * s) * (1 + L) ^ 2) := by ring
      _ ≤ 268435456 * (d * (s * s) * (1 + L) ^ 2) := by omega
      _ = 2 ^ 28 * d * s ^ 2 * (1 + L) ^ 2 := by ring
  · have h := (c3 u hu).2
    rwa [selT_copyMat V' hu] at h

/-- Every copy word of the layout is the real or the imaginary numerator of an entry of the
selection copy. -/
theorem copy_index {u : ℕ} (h1 : StageC.nW k s ≤ u) (h2 : u < oR0 k s) :
    ∃ (r : ℕ) (_ : r < k + s) (j : Fin s), u = yrI k s r j ∨ u = yiI k s r j := by
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; unfold oR0 oY at h2; omega
    · exact h
  have hlt : u - StageC.nW k s < 2 * ((k + s) * s) := by unfold oR0 oY at h2; omega
  by_cases hp : u - StageC.nW k s < (k + s) * s
  · refine ⟨(u - StageC.nW k s) / s, (Nat.div_lt_iff_lt_mul hs0).2 hp,
      ⟨(u - StageC.nW k s) % s, Nat.mod_lt _ hs0⟩, Or.inl ?_⟩
    have := Nat.div_add_mod' (u - StageC.nW k s) s
    unfold yrI oY
    show u = StageC.nW k s + ((u - StageC.nW k s) / s * s + (u - StageC.nW k s) % s)
    omega
  · have hp' : u - StageC.nW k s - (k + s) * s < (k + s) * s := by omega
    refine ⟨(u - StageC.nW k s - (k + s) * s) / s,
      (Nat.div_lt_iff_lt_mul hs0).2 hp',
      ⟨(u - StageC.nW k s - (k + s) * s) % s, Nat.mod_lt _ hs0⟩, Or.inr ?_⟩
    have := Nat.div_add_mod' (u - StageC.nW k s - (k + s) * s) s
    unfold yiI oY
    show u = StageC.nW k s + (k + s) * s + ((u - StageC.nW k s - (k + s) * s) / s * s +
      (u - StageC.nW k s - (k + s) * s) % s)
    omega

/-- **Lemma H.1, the gate count of the scan, given the selection copy.** The statement of
`onePass_scan_cols` with the input as in the lemma: the input words of the copy block hold the
numerators of the selection copy `onePassCopy V'` at scale `2^{bs+3}`, `bs = ⌈log₂ d⌉ + 10` (word
`yrI u j` the real part and word `yiI u j` the imaginary part of entry `(u, j)`); the `2 d²` matrix
words are arbitrary. The supplied matrix enters only through its selection copy and the hypothesis
on its last `s` columns. -/
theorem onePass_scan_of_copy (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hY : ‖Y‖ ≤ 1)
    (hYe : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ 1 / 16) {x : ℕ → ℤ}
    (hx : ∀ (u : ℕ) (hu : u < k + s) (j : Fin s),
      onePassCopy V' (ChildC.toIx u hu) j =
        ⟨(x (yrI k s u j) : ℚ) / 2 ^ (onePassSelBits (k + s) + 3),
          (x (yiI k s u j) : ℚ) / 2 ^ (onePassSelBits (k + s) + 3)⟩) :
    WF (oR0 k s * scanW (k + s))
        (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
          (selB k s)) ∧
      (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
          (selB k s)).length ≤ 2 ^ 28 * (k + s) * s ^ 2 * (1 + Nat.clog 2 (k + s)) ^ 2 ∧
      ∀ (u : ℕ) (hu : u < k + s),
        Holds (run (inBits (scanW (k + s)) (oR0 k s) x)
            (oR0 k s * scanW (k + s))
            (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
              (selB k s)))
          (scanOut k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
            (selB k s) (selI k s u)) (scanW (k + s))
          (if ChildC.toIx u hu ∈ onePassRows V' then 1 else 0) := by
  refine onePass_scan_cols V' hs1 hY hYe fun u h1 h2 => ?_
  obtain ⟨r, hr, j, hu⟩ := copy_index h1 h2
  have hc := (hx r hr j).symm.trans (scanIn_copy V' hr j)
  have hp : (2 : ℚ) ^ (onePassSelBits (k + s) + 3) ≠ 0 := by positivity
  have hre := congrArg QC.re hc
  have him := congrArg QC.im hc
  simp only at hre him
  rcases hu with rfl | rfl
  · exact_mod_cast (div_left_inj' hp).1 hre
  · exact_mod_cast (div_left_inj' hp).1 him

/-- **Lemma H.1 (`lem:stream-rows`) in one statement.** Suppose `1 ≤ s ≤ d/64`, `d = k + s`, and
the computed last `s` columns `Y'` of `V'` are within `1/16` of a `d × s` contraction `Y`. Then the
one-pass scan selects `s` distinct rows `I = onePassRows V'` with `‖Y_I‖ < 1/2`; and, given the
selection copy (input words `x` holding its numerators; the matrix words arbitrary), the Boolean
circuit `scanCirc` of the scan is well formed, has at most `2^28 d s² (1 + ⌈log₂ d⌉)²` gates and
marks exactly the rows of `I`. -/
theorem onePass_lemma_H1 (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    (h64 : 64 * s ≤ k + s) {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hY : ‖Y‖ ≤ 1)
    (hYe : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ 1 / 16) :
    ((onePassRows V').Nodup ∧ (onePassRows V').length = s ∧
      ‖restrictRows Y (onePassRows V').toFinset‖ < 1 / 2) ∧
    ∀ x : ℕ → ℤ,
      (∀ (u : ℕ) (hu : u < k + s) (j : Fin s),
        onePassCopy V' (ChildC.toIx u hu) j =
          ⟨(x (yrI k s u j) : ℚ) / 2 ^ (onePassSelBits (k + s) + 3),
            (x (yiI k s u j) : ℚ) / 2 ^ (onePassSelBits (k + s) + 3)⟩) →
      WF (oR0 k s * scanW (k + s))
          (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
            (selB k s)) ∧
        (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
            (selB k s)).length ≤ 2 ^ 28 * (k + s) * s ^ 2 * (1 + Nat.clog 2 (k + s)) ^ 2 ∧
        ∀ (u : ℕ) (hu : u < k + s),
          Holds (run (inBits (scanW (k + s)) (oR0 k s) x)
              (oR0 k s * scanW (k + s))
              (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
                (selB k s)))
            (scanOut k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
              (selB k s) (selI k s u)) (scanW (k + s))
            (if ChildC.toIx u hu ∈ onePassRows V' then 1 else 0) :=
  ⟨onePassRows_spec_cols V' hs1 h64 hY hYe le_rfl,
    fun _ hx => onePass_scan_of_copy V' hs1 hY hYe hx⟩

/-- **The form of `onePass_scan_gates` under the column hypothesis**: the input words are
`scanIn` (the matrix words of the layout, then the numerators of the selection copy). -/
theorem onePass_scan_gates_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hY : ‖Y‖ ≤ 1)
    (hYe : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ 1 / 16) :
    WF (oR0 k s * scanW (k + s))
        (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
          (selB k s)) ∧
      (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
          (selB k s)).length ≤ 2 ^ 28 * (k + s) * s ^ 2 * (1 + Nat.clog 2 (k + s)) ^ 2 ∧
      ∀ (u : ℕ) (hu : u < k + s),
        Holds (run (inBits (scanW (k + s)) (oR0 k s) (scanIn k s (onePassSelBits (k + s)) V'))
            (oR0 k s * scanW (k + s))
            (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
              (selB k s)))
          (scanOut k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
            (selB k s) (selI k s u)) (scanW (k + s))
          (if ChildC.toIx u hu ∈ onePassRows V' then 1 else 0) :=
  onePass_scan_cols V' hs1 hY hYe fun _ _ _ => rfl

/-- **The statement of `onePass_scan_gates` follows** (its hypothesis on the denominators of `V'`
is not used). -/
theorem onePass_scan_gates_of_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {e : ℕ}
    (_hden : ∀ x y, DenC (2 ^ e) (V' x y)) (hs1 : 1 ≤ s)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε) (he1 : ε ≤ 1 / 16) :
    WF (oR0 k s * scanW (k + s))
        (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
          (selB k s)) ∧
      (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
          (selB k s)).length ≤ 2 ^ 28 * (k + s) * s ^ 2 * (1 + Nat.clog 2 (k + s)) ^ 2 ∧
      ∀ (u : ℕ) (hu : u < k + s),
        Holds (run (inBits (scanW (k + s)) (oR0 k s) (scanIn k s (onePassSelBits (k + s)) V'))
            (oR0 k s * scanW (k + s))
            (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
              (selB k s)))
          (scanOut k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
            (selB k s) (selI k s u)) (scanW (k + s))
          (if ChildC.toIx u hu ∈ onePassRows V' then 1 else 0) := by
  refine onePass_scan_gates_cols V' hs1
    ((norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU) ?_
  have e1 : (cm V').submatrix id Sum.inr - U.submatrix id Sum.inr =
      (cm V' - U).submatrix id Sum.inr := by
    ext a c; simp
  rw [e1]
  exact ((norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe).trans he1

end MainCols

end SelC

end Refined

end LinearQuerySynthesis
