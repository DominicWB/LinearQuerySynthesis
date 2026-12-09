import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Basic
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Out
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Pure
import LinearQuerySynthesis.SLLen
import LinearQuerySynthesis.Consistency.TerminalRows.W5bf.RowGsSplit
import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib
set_option autoImplicit false

/-!
# Row-prefix input-pin twin definitions and value identities (`pins_eq`, `pins_lpo`)

The input pins of the row prefix, `S.pins = flat W D.o S.words`, are word `0` (`inWords W 0 = range W`)
followed by the decoder's register words `S.F.loc (vF o oFin s u)`, `u < D.o - 1`
(`pins_eq`). The twin writes `range W`, then TwinLX's output wires `lpo` at the pairs
`prs o oFin s (D.o - 1) W` (`pins_lpo`).

* `vF`: the decoder variable of input word `u + 1`, by `monus`/`sub` only (no `ite`).
* `prsP`: the pairs, two nested loops; `pinsP TL`: the whole twin (TL = TwinLX's `TwinLX.TW9.lprogOut_twin_of`).
* Helper lemmas imported from `TerminalRows/W5j/{G0Basic,G0Out,G0Pure}.lean` and `W5ag/Lib.lean`,
  together with local range-program definitions `rangeP` and `prsB`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5bm

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC

/-!  ## Bridges (copies of `G0Pure`) -/

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (lletsComp_map_e)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (lletsProg_map_e)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (lletsReg_map_e)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (lletsOK_map_e)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (lcomp_map_w_aux)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (lwout_map_w)

/-!  ## List facts (copies of `G0Out`, `G0Basic`) -/

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (flatMap_single)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (map_range_getD)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (flatMap_range_mul)

theorem encPr_length (o : List (ℕ × ℕ)) : (encPr o).length = 2 * o.length := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinRC.length_encPr, *]

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (comp_len)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (wout_len)

/-! ## The value -/

/-- **The decoder variable of input word `u + 1`** of the prefix: `o` at `u = 0`,
`o + oF + (u - 1)` for `1 ≤ u ≤ s`, `o + oF + s` beyond (`monus` and `sub` only). -/
def vF (o oF s u : ℕ) : ℕ := o + (u - (u - 1)) * oF + ((u - 1) - ((u - 1) - s))

/-- **The pairs** (decoder variable, bit) of the input words `1, …, Dm` of the prefix. -/
def prs (o oF s Dm W : ℕ) : List (ℕ × ℕ) :=
  (List.range Dm).flatMap fun u => (List.range W).map fun t => (vF o oF s u, t)

theorem prs_length (o oF s Dm W : ℕ) : (prs o oF s Dm W).length = Dm * W := by
  induction Dm with
  | zero => simp [prs]
  | succ d ih =>
    simp only [prs, List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      List.length_map, List.length_range] at ih ⊢
    rw [ih]; ring

theorem vF_le (o oF s u : ℕ) : vF o oF s u ≤ o + oF + s := by
  unfold vF
  have h1 : u - (u - 1) ≤ 1 := by omega
  have h2 : (u - (u - 1)) * oF ≤ oF := by
    calc (u - (u - 1)) * oF ≤ 1 * oF := Nat.mul_le_mul_right _ h1
      _ = oF := one_mul _
  omega

/-- The word `u + 1` of the joined layout is the decoder word at `vF`. -/
theorem words_succ (S : RecordWordRowJoined.Layout) (u : ℕ) :
    S.words (u + 1) = S.F.loc (vF S.F.o S.F.R.oFin S.R.s u) := by
  unfold RecordWordRowJoined.Layout.words RecordWordRowJoined.Layout.select vF
  rcases Nat.eq_zero_or_pos u with h | h
  · subst h; simp
  · have e1 : u - (u - 1) = 1 := by omega
    rw [e1, one_mul]
    have n0 : (u + 1 = 0) = False := by simp
    have n1 : (u + 1 = 1) = False := by simp; omega
    simp only [n0, n1, ↓reduceIte]
    by_cases hu : u + 1 < 2 + S.R.s
    · simp only [hu, ↓reduceIte]
      congr 1; omega
    · simp only [hu, ↓reduceIte]
      congr 1; omega

theorem DO_eq (S : RecordWordRowJoined.Layout) :
    S.D.o = 3 + S.R.s + (S.R.K₁ + S.R.K₂ + S.R.Kh + S.R.bF) := rfl

/-- **The input pins of the prefix**: `range W`, then the decoder words `vF u`, `u < D.o - 1`. -/
theorem pins_eq (S : RecordWordRowJoined.Layout) (hW : 1 ≤ S.R.W) :
    S.pins = List.range S.R.W ++
      (List.range (S.D.o - 1)).flatMap fun u => S.F.loc (vF S.F.o S.F.R.oFin S.R.s u) := by
  have hlen : ∀ x ∈ List.range S.D.o, (S.words x).length = S.R.W := by
    intro x _
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h
      simp [RecordWordRowJoined.Layout.words, RecordWordRowJoined.Layout.select, inWords]
    · obtain ⟨u, rfl⟩ : ∃ u, x = u + 1 := ⟨x - 1, by omega⟩
      rw [words_succ]
      exact wout_len _ _ _ _
  have hf := flatMap_range_mul 0 S.words (by omega) (List.range S.D.o) hlen
  rw [List.length_range] at hf
  have e1 : S.pins = (List.range (S.D.o * S.R.W)).map
      (fun j => (S.words ((List.range S.D.o).getD (j / S.R.W) 0)).getD (j % S.R.W) 0) := by
    unfold RecordWordRowJoined.Layout.pins RecordTerminalBatch.flat
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      have hj : j < S.D.o * S.R.W := by simpa using h1
      have hq : j / S.R.W < S.D.o := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
      have hr : (List.range S.D.o).getD (j / S.R.W) 0 = j / S.R.W := by
        rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_range]
      rw [hr]
  rw [e1, hf]
  obtain ⟨d, hd⟩ : ∃ d, S.D.o = d + 1 := ⟨S.D.o - 1, by rw [DO_eq]; omega⟩
  rw [hd, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.add_sub_cancel]
  congr 1
  · simp [RecordWordRowJoined.Layout.words, RecordWordRowJoined.Layout.select, inWords,
      List.range_eq_range']
  · exact List.flatMap_congr (fun u _ => words_succ S u)

/-- The output wires `lpo` of the decoder's let-program are the decoder's register words. -/
theorem lpo_eq (S : RecordWordRowJoined.Layout) (q : ℕ × ℕ) :
    TwinLX.lpo S.R.W S.F.o ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e) q =
      (S.F.loc q.1).getD q.2 0 := by
  simp only [TwinLX.lpo, lletsProg_map_e, lwout_map_w, lletsReg_map_e]
  rfl

/-- **The pins from the pairs**: `range W ++ lpo` at the pairs. -/
theorem pins_lpo (S : RecordWordRowJoined.Layout) (hW : 1 ≤ S.R.W) :
    S.pins = List.range S.R.W ++ (prs S.F.o S.F.R.oFin S.R.s (S.D.o - 1) S.R.W).map
      (TwinLX.lpo S.R.W S.F.o ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)) := by
  rw [pins_eq S hW]
  congr 1
  simp only [prs, List.map_flatMap, List.map_map]
  refine List.flatMap_congr (fun u _ => ?_)
  have hl : (S.F.loc (vF S.F.o S.F.R.oFin S.R.s u)).length = S.R.W := wout_len _ _ _ _
  conv_lhs => rw [← map_range_getD (S.F.loc (vF S.F.o S.F.R.oFin S.R.s u)), hl]
  refine List.map_congr_left (fun t _ => ?_)
  simp only [Function.comp_apply, lpo_eq]

/-! ## The programs -/

/--  `[V]`: write `0, …, V - 1` (`rangeP`). -/
def rangeP : LProg := .loop (av 0) (outs [av 1])

/-- **The pairs** at depth 17: for `u < Dm` (level 16, the loop variable at 17), the variable `vF`
(levels 18-24, from `o` at 6, `oFin` at 15, `s` at 1), then `[v, t]` for `t < W` (level 0). -/
def prsB : LProg :=
  .bind .monus (av 17) (al 1) <| .bind .sub (av 17) (av 18) <| .bind .monus (av 18) (av 1) <|
    .bind .sub (av 18) (av 20) <| .bind .mul (av 19) (av 15) <| .bind .add (av 6) (av 22) <|
      .bind .add (av 23) (av 21) <| .loop (av 0) (outs [av 24, av 25])

def prsP : LProg := .loop (av 16) prsB

/-- At depth 21: `range W`, then TwinLX's output wires at `W, o, aE, |enc|`, the pairs' address and
number. -/
def tailP (TL : LProg) : LProg :=
  .seq (rangeP.call 1 21 [av 0]) (TL.call 6 21 [av 0, av 6, av 4, av 5, av 19, av 20])

/-- At depth 20: the number of pairs (level 20), then `tailP`. -/
def bodyP (TL : LProg) : LProg := .bind .div (av 17) (al 2) (tailP TL)

/-- **The twin of the input pins**: parameters `0 W, 1 s, 2 L, 3 D.o, 4 aE, 5 |enc|`. Levels
`6 o = L + 2`, `7 L + 4`, `8 L s`, `9 L s (L + 4)`, `10 L²`, `11 7 L²`, `12 7 L² + L s (L + 4)`, `13 3 L`,
`14 L nR`, `15 oFin`, `16 D.o - 1` (every value at most `o + nQ`); the pairs to the heap (`17` their
encoded length, `19` their address); `20` their number; then `range W` and TwinLX's output wires
(`TL`). -/
def pinsP (TL : LProg) : LProg :=
  .bind .add (av 2) (al 2) <| .bind .add (av 2) (al 4) <| .bind .mul (av 2) (av 1) <|
    .bind .mul (av 8) (av 7) <| .bind .mul (av 2) (av 2) <| .bind .mul (al 7) (av 10) <|
      .bind .add (av 11) (av 9) <| .bind .mul (al 3) (av 2) <| .bind .add (av 12) (av 13) <|
        .bind .add (av 6) (av 14) <| .bind .monus (av 3) (al 1) <|
          matP 17 (shiftP prsP 17 1) (bodyP TL)

theorem rangeP_pt (V : ℕ) (Q : IBC.LP.Mem → Prop) (hS : StableM Q) :
    PT rangeP [(V : ℤ)] Q (encL (List.range V)) (2 + 4 * V) 0 := by
  have := pt_loop (L := [(V : ℤ)]) (Q := Q) (av 0) (by simp [Atom.WS]) (by simp [Atom.lmax]) (C := V)
    (by simp [Atom.ev]) hS (body := outs [av 1]) (by simp [LProg.WS, Atom.WS, outs])
    (fun t => [(t : ℤ)]) (fun _ => 2) 0 (fun t _ => by
      have h := pt_outs (L := [(V : ℤ)] ++ [(t : ℤ)]) (Q := Q) [av 1] (by simp [Atom.WS])
      exact pt_mono (pt_eq h (by simp [Atom.ev])) (by simp) (by simp [argsLmax, Atom.lmax]))
  refine pt_eq (pt_mono this (by simp; omega) le_rfl) ?_
  rw [flatMap_single]; simp [encL]

end W5bm

end RandomSubcubic

end LinearQuerySynthesis
