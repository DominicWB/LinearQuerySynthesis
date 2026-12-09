import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.CapGates

set_option autoImplicit false

/-! Supporting definitions and lemmas (`CompLetsOut`, `wordE`, `vRE`, `WT2`, `WA`, `LF1`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PK

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC
open RowsTwin (zeroCst patch)

/-- The `compLetsOut_twin` statement of G0, for one program `T₂` and constant `C₂`. -/
def CompLetsOut (T₂ : LProg) (C₂ : ℕ) : Prop :=
  ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ) (es : List WExp) (us : List ℕ) (aE aR aU : ℕ),
    IsTwin T₂ 10 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (GateTwin.srcTab n R z0 z1)) ∧
        HeapAt m aU (encL us) ∧ LetsOK es n ∧ 1 ≤ W ∧ (∀ i < n, (R i).length = W) ∧
        ∀ u ∈ us, u < n + es.length)
      (fun _ _ => encL (us.flatMap fun u => (SLC.comp W z0 z1 k R n (letsProg n es)).2 (letsReg n es u)))
      (fun _ => C₂ * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) * (W + 1) ^ 3)
      (fun _ => (k + C₂ * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) *
        (W + 1) ^ 3).size + C₂)

/-- The result word of the zeroed program at the canonical layout. -/
abbrev wordE (W e n : ℕ) : List ℕ :=
  [n].flatMap fun u => (SLC.comp W (n * W) (n * W + 1) (n * W + 2) (inWords W) n (letsProg n (zsE W e n))).2
    (letsReg n (zsE W e n) u)

/-- The source table as written. -/
abbrev vRE (W n : ℕ) : List ℤ := encL (List.range (n * W + 2))

/-- The work of the call of `compLetsOut_twin`. -/
abbrev WT2 (C₂ W e n : ℕ) : ℕ := C₂ * (n + (v1E W e n).length + [n].length + 1) * (W + 1) ^ 3

/-- That work with the call's fit width paid. -/
abbrev WA (C₂ W e n : ℕ) : ℕ := WT2 C₂ W e n + 2 ^ (C₂ + 1) * (2 * (n * W + 2 + WT2 C₂ W e n) + 1)

/-- The argument lists of the flag program. -/
abbrev LF1 (W e n aE : ℕ) : List ℤ :=
  [(W : ℤ), (e : ℤ), (n : ℤ)] ++ [((v1E W e n).length : ℤ), ((aE + (v1E W e n).length : ℕ) : ℤ), (aE : ℤ)]

abbrev LF2 (W e n aE aR : ℕ) : List ℤ :=
  LF1 W e n aE ++ [((n * W : ℕ) : ℤ)] ++ [((n * W + 2 : ℕ) : ℤ)] ++ [((n * W + 1 : ℕ) : ℤ)] ++
    [((vRE W n).length : ℤ), ((aR + (vRE W n).length : ℕ) : ℤ), (aR : ℤ)]

abbrev LF3 (W e n aE aR aU : ℕ) : List ℤ :=
  LF2 W e n aE aR ++ [(([(n : ℤ)]).length : ℤ), ((aU + ([(n : ℤ)]).length : ℕ) : ℤ), (aU : ℤ)]

abbrev LF4 (W e n aE aR aU aO : ℕ) : List ℤ :=
  LF3 W e n aE aR aU ++ [((encL (wordE W e n)).length : ℤ), ((aO + (encL (wordE W e n)).length : ℕ) : ℤ),
    (aO : ℤ)]

/-- The memory facts of the flag program. -/
abbrev QF1 (W e n aE : ℕ) : Mem → Prop := fun m => True ∧ HeapAt m aE (v1E W e n)

abbrev QF2 (W e n aE aR : ℕ) : Mem → Prop := fun m => QF1 W e n aE m ∧ HeapAt m aR (vRE W n)

abbrev QF3 (W e n aE aR aU : ℕ) : Mem → Prop := fun m => QF2 W e n aE aR m ∧ HeapAt m aU [(n : ℤ)]

abbrev QF4 (W e n aE aR aU aO : ℕ) : Mem → Prop :=
  fun m => QF3 W e n aE aR aU m ∧ HeapAt m aO (encL (wordE W e n))

/-- The last step: the first cell of the word, or `0`. -/
def bodyF4 : LProg := .ite (.var 15) (.hget (.var 17) (TW5.outs [.var 18])) (TW5.outs [.lit 0])

/-- The call of `compLetsOut_twin`, then `bodyF4`. -/
def bodyF3 (T₂ : LProg) : LProg :=
  matP 15 (shiftP (T₂.call 10 15 [.var 0, .var 2, .var 7, .var 6, .var 8, .var 5, .var 3,
    .var 11, .var 14, .lit 1]) 15 1) bodyF4

/-- The variable list `[n]`, then `bodyF3`. -/
def bodyF2 (T₂ : LProg) : LProg := matP 12 (shiftP (TW5.outs [.var 2]) 12 1) (bodyF3 T₂)

/-- `nW`, `nW + 2`, `nW + 1`, the source table, then `bodyF2`. -/
def bodyF1 (T₂ : LProg) : LProg :=
  .bind .mul (.var 2) (.var 0) (.bind .add (.var 6) (.lit 2) (.bind .add (.var 6) (.lit 1)
    (matP 9 (shiftP (rangeP.call 1 9 [.var 7]) 9 1) (bodyF2 T₂))))

/-- The main branch of `flagP` (`W ≥ 1`). -/
def mainF (T₂ : LProg) : LProg := matP 3 (shiftP exprP 3 1) (bodyF1 T₂)

theorem flagP_eq (T₂ : LProg) : flagP T₂ = .ite (.var 0) (mainF T₂) (TW5.outs [.lit 0]) := rfl

section Flag

variable {T₂ : LProg} {C₂ : ℕ} (W e n : ℕ)

theorem bodyF4_pt (aE aR aU aO : ℕ) :
    PT bodyF4 (LF4 W e n aE aR aU aO) (QF4 W e n aE aR aU aO) [(((wordE W e n).getD 0 0 : ℕ) : ℤ)] (1 + (2 + 2)) 0 := by
  unfold bodyF4
  have hlen : (LF3 W e n aE aR aU).length = 15 := by simp
  have e15 : (Atom.var 15).ev (LF4 W e n aE aR aU aO) = ((encL (wordE W e n)).length : ℤ) := by
    simp only [Atom.ev, LF4]
    rw [← hlen, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
  have e17 : (Atom.var 17).ev (LF4 W e n aE aR aU aO) = (aO : ℤ) := by
    simp only [Atom.ev, LF4]
    rw [show 17 = (LF3 W e n aE aR aU).length + 2 by rw [hlen], List.getD_append_right _ _ _ _ (by omega),
      Nat.add_sub_cancel_left]; rfl
  have hl : (encL (wordE W e n)).length = (wordE W e n).length := by simp [encL]
  by_cases h0 : (wordE W e n).length = 0
  · have hw : wordE W e n = [] := List.eq_nil_of_length_eq_zero h0
    refine pt_mono (pt_iteF (.var 15) (by simp [Atom.WS]) (by rw [e15, hl, h0]; rfl)
      (pt_eq (pt_outs [.lit 0] (by simp [Atom.WS])) ?_) (by simp [TW5.outs, LProg.WS, Atom.WS]))
      (by simp) le_rfl
    rw [hw]; simp [Atom.ev]
  · have hpos : 0 < (wordE W e n).length := Nat.pos_of_ne_zero h0
    refine pt_iteT (.var 15) (by simp [Atom.WS]) (by rw [e15, hl]; exact_mod_cast h0) ?_
      (by simp [TW5.outs, LProg.WS, Atom.WS])
    refine pt_hget (.var 17) (by simp [Atom.WS]) (x := (((wordE W e n).getD 0 0 : ℕ) : ℤ))
      (fun m hm => ?_) (fun m hm => ?_) ?_
    · rw [e17]; simpa using heapAt_encL hm.2 hpos
    · rw [e17]; simpa using heapAt_encL_lt hm.2 hpos
    · have h18 : (Atom.var 18).ev (LF4 W e n aE aR aU aO ++ [(((wordE W e n).getD 0 0 : ℕ) : ℤ)]) =
          (((wordE W e n).getD 0 0 : ℕ) : ℤ) := by
        rw [show 18 = (LF4 W e n aE aR aU aO).length by simp]; exact ev_last _ _
      exact pt_mono (pt_eq (pt_outs [.var 18] (by simp [Atom.WS])) (by simp only [List.map_cons,
        List.map_nil, h18])) (by simp) le_rfl

theorem pow_max_le (s C₂ X : ℕ) (hs : 2 ^ s ≤ 2 * X + 1) :
    2 ^ (max (s + C₂) 1) ≤ 2 ^ (C₂ + 1) * (2 * X + 1) := by
  calc 2 ^ (max (s + C₂) 1) ≤ 2 ^ (s + (C₂ + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ s * 2 ^ (C₂ + 1) := pow_add 2 s (C₂ + 1)
    _ ≤ (2 * X + 1) * 2 ^ (C₂ + 1) := Nat.mul_le_mul_right _ hs
    _ = 2 ^ (C₂ + 1) * (2 * X + 1) := Nat.mul_comm _ _

theorem bodyF3_pt (hT₂ : CompLetsOut T₂ C₂) (aE aR aU : ℕ) (hW : 1 ≤ W) :
    PT (bodyF3 T₂) (LF3 W e n aE aR aU) (QF3 W e n aE aR aU) [(((wordE W e n).getD 0 0 : ℕ) : ℤ)]
      (WA C₂ W e n + 7 * (encL (wordE W e n)).length + (1 + (2 + 2)) + 10) 0 := by
  have hc := pcallK (L := LF3 W e n aE aR aU) (Q := QF3 W e n aE aR aU) 15 (by simp)
    (hT₂ W n (n * W + 2) (n * W) (n * W + 1) (inWords W) (zsE W e n) [n] aE aR aU)
    [.var 0, .var 2, .var 7, .var 6, .var 8, .var 5, .var 3, .var 11, .var 14, .lit 1] rfl
    (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev, v1E, zsE], hm.1.1.2,
      by rw [srcTab_inWords]; exact hm.1.2, hm.2, letsOK_zs W _ n, hW, fun i _ => by simp [inWords],
      fun u hu => by simp at hu; subst hu; simp⟩) (fun _ _ => rfl)
  have hl : argsLmax [.var 0, .var 2, .var 7, .var 6, .var 8, .var 5, .var 3, .var 11, .var 14, .lit 1] = 1 := by
    simp [argsLmax, Atom.lmax]
  rw [hl] at hc
  have ha := pabsorb hc (WA C₂ W e n) 0 (Nat.le_add_right _ _)
    ((pow_max_le _ C₂ _ (two_pow_size_le _)).trans (Nat.le_add_left _ _))
  have hm : HM (QF3 W e n aE aR aU) :=
    hm_and (hm_and (hm_and hm_true (hm_heapAt _ _)) (hm_heapAt _ _)) (hm_heapAt _ _)
  exact pt_mono (pmatK 15 (by simp) hm ha (fun aO => bodyF4_pt W e n aE aR aU aO)) le_rfl (by simp)

theorem bodyF2_pt (hT₂ : CompLetsOut T₂ C₂) (aE aR : ℕ) (hW : 1 ≤ W) :
    PT (bodyF2 T₂) (LF2 W e n aE aR) (QF2 W e n aE aR) [(((wordE W e n).getD 0 0 : ℕ) : ℤ)]
      (2 + 7 * 1 + (WA C₂ W e n + 7 * (encL (wordE W e n)).length + (1 + (2 + 2)) + 10) + 10) 0 := by
  have hm : HM (QF2 W e n aE aR) := hm_and (hm_and hm_true (hm_heapAt _ _)) (hm_heapAt _ _)
  have ho : PT (TW5.outs [.var 2]) (LF2 W e n aE aR) (QF2 W e n aE aR) [(n : ℤ)] 2 0 :=
    pt_mono (pt_eq (pt_outs [.var 2] (by simp [Atom.WS])) (by simp [Atom.ev])) (by simp)
      (by simp [argsLmax, Atom.lmax])
  exact pt_mono (pmatK 12 (by simp) hm ho (fun aU => bodyF3_pt W e n hT₂ aE aR aU hW)) le_rfl (by simp)

theorem bodyF1_pt (hT₂ : CompLetsOut T₂ C₂) (aE : ℕ) (hW : 1 ≤ W) :
    PT (bodyF1 T₂) (LF1 W e n aE) (QF1 W e n aE) [(((wordE W e n).getD 0 0 : ℕ) : ℤ)]
      (1 + (1 + (1 + ((2 + (n * W + 2) * 4) + 7 * (vRE W n).length +
        (2 + 7 * 1 + (WA C₂ W e n + 7 * (encL (wordE W e n)).length + (1 + (2 + 2)) + 10) + 10) + 10)))) 0 := by
  have hm : HM (QF1 W e n aE) := hm_and hm_true (hm_heapAt _ _)
  unfold bodyF1
  refine pt_bind .mul (.var 2) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((n * W : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ _ h => by simp only [Int.natAbs_natCast]; generalize n * W = P at h ⊢; omega)
  refine pt_bind .add (.var 6) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((n * W + 2 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ _ h => by simp only [Int.natAbs_natCast]; generalize n * W = P at h ⊢; omega)
  refine pt_bind .add (.var 6) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((n * W + 1 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ _ h => by simp only [Int.natAbs_natCast]; generalize n * W = P at h ⊢; omega)
  have hr := pcallK (L := LF1 W e n aE ++ [((n * W : ℕ) : ℤ)] ++ [((n * W + 2 : ℕ) : ℤ)] ++
    [((n * W + 1 : ℕ) : ℤ)]) (Q := QF1 W e n aE) 9 (by simp) (rangeP_pt (n * W + 2)) [.var 7] rfl
    (by simp [Atom.WS]) (fun m _ => ⟨by simp [argVals, Atom.ev], trivial⟩) (fun _ _ => rfl)
  exact pt_mono (pmatK 9 (by simp) hm hr (fun aR => bodyF2_pt W e n hT₂ aE aR hW)) le_rfl
    (by simp [argsLmax, Atom.lmax])

theorem mainF_pt (hT₂ : CompLetsOut T₂ C₂) (hW : 1 ≤ W) :
    PT (mainF T₂) [(W : ℤ), (e : ℤ), (n : ℤ)] (fun _ => True) [(((wordE W e n).getD 0 0 : ℕ) : ℤ)]
      ((99 * n + 18) + 7 * (v1E W e n).length +
        (1 + (1 + (1 + ((2 + (n * W + 2) * 4) + 7 * (vRE W n).length +
        (2 + 7 * 1 + (WA C₂ W e n + 7 * (encL (wordE W e n)).length + (1 + (2 + 2)) + 10) + 10) + 10)))) + 10) 12 :=
  pt_mono (pmatK 3 rfl hm_true (exprP_pt W e n) (fun aE => bodyF1_pt W e n hT₂ aE hW)) le_rfl (by simp)

end Flag

end PK

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
