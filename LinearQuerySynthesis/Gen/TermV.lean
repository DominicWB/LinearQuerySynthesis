/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.TermT

/-!
# Counted generation: the template of the terminal records interprets to the block

* **`TermT.termT_eval`**: `(termT ms).eval (env …) [] = T.Term pr p1 p2 msrc o`, when `ms` interprets to `msrc`
  and the tables hold the powers and the numerators of the roots.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC TmC HelpT

namespace TermT

variable (T : TPar) (pr p1 p2 o jz dd2 mb : ℕ) (tabs : ℕ → ℕ → ℤ)

local notation "𝔼" => env T pr p1 p2 o jz dd2 mb tabs

theorem segAT_eval (ctx : List ℕ) (u : NE) :
    (segAT u).eval 𝔼 ctx = T.segA pr o (u.eval 𝔼 ctx) := by
  simp only [segAT, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, TPar.segA, FPT.geZG_eval]
  by_cases h0 : u.eval 𝔼 ctx = 0
  · simp only [h0, ↓reduceIte]
    rw [SelT.divT_eval _ _ _ T.cR0 (by simp [NE.eval]) (by simp [NE.eval])]
    simp [TE.eval, NE.eval]
  simp only [h0, ↓reduceIte]
  by_cases h1 : u.eval 𝔼 ctx = 1
  · simp [h1]
  simp only [h1, ↓reduceIte]
  by_cases h2 : u.eval 𝔼 ctx = 2
  · simp only [h2, ↓reduceIte]
    rw [SelT.divT_eval _ _ _ T.cTW (by simp [NE.eval]) (by simp [NE.eval])]
    simp [TE.eval, NE.eval]
  simp only [h2, ↓reduceIte]
  by_cases h3 : u.eval 𝔼 ctx = 3
  · simp [h3]
  simp only [h3, ↓reduceIte]
  by_cases h4 : u.eval 𝔼 ctx = 4
  · simp [h4]
  simp only [h4, ↓reduceIte]
  by_cases h5 : u.eval 𝔼 ctx = 5
  · simp [h5]
  simp only [h5, ↓reduceIte]
  simp

theorem eET_eval (ctx : List ℕ) (k : NE) : (eET k).eval 𝔼 ctx = T.eE o (k.eval 𝔼 ctx) := by
  simp only [eET, oP, TE.eval, NE.eval, ZE.eval, Cmp.sel_lt, FPT.geZG_eval, TPar.eE, en0, en2, en33,
    en50]
  split_ifs <;> simp

theorem fNextT_eval (ctx : List ℕ) (k : NE) : (fNextT k).eval 𝔼 ctx = T.fNext o (k.eval 𝔼 ctx) := by
  simp only [fNextT, oP, TE.eval, NE.eval, ZE.eval, Cmp.sel_lt, TPar.fNext, en2, en19, en33, en50]

theorem codeNZ_eval (ctx : List ℕ) (k : NE) : (codeNZ k).eval 𝔼 ctx = T.codeN (k.eval 𝔼 ctx) := by
  simp only [codeNZ, ZE.eval, NE.eval, Cmp.sel_lt, TPar.codeN, en2]
  split_ifs <;> simp

theorem segS1_eval (ctx : List ℕ) {j : NE} (hj : j.LvLt ctx.length) :
    (segST ctx.length (.prm 51) j true).eval 𝔼 ctx = T.segS1 o (j.eval 𝔼 ctx) := by
  have _ := hj  -- not needed by this proof; kept in the statement
  simp only [segST, ↓reduceIte, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, oP, TPar.segS1,
    SelT.getD_snoc_self, fNextT_eval, codeNZ_eval, en2, en33, en47, en50, en51]
  split_ifs <;> simp

theorem segS2_eval (ctx : List ℕ) {j : NE} (hj : j.LvLt ctx.length) :
    (segST ctx.length (.prm 54) j false).eval 𝔼 ctx = T.segS2 o (j.eval 𝔼 ctx) := by
  have _ := hj  -- not needed by this proof; kept in the statement
  simp only [segST, Bool.false_eq_true, ↓reduceIte, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, oP,
    TPar.segS2, SelT.getD_snoc_self, fNextT_eval, en2, en33, en47, en50, en54]
  split_ifs <;> simp

theorem segLT_eval (ctx : List ℕ) (j : NE) : (segLT j).eval 𝔼 ctx = T.segL o (j.eval 𝔼 ctx) := by
  simp only [segLT, oP, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, FPT.geZG_eval, TPar.segL]
  split_ifs <;> simp

theorem eqWT_eval (ctx : List ℕ) (x y : TE) :
    (eqWT x y).eval 𝔼 ctx = Prm.eqW T.W (x.eval 𝔼 ctx) (y.eval 𝔼 ctx) := by
  simp [eqWT, TE.eval, NE.eval, Prm.eqW]

theorem fET_eval (ctx : List ℕ) (k : NE) : (fET k).eval 𝔼 ctx = T.fE o (k.eval 𝔼 ctx) := by
  simp only [fET, oP, TE.eval, NE.eval, ZE.eval, Cmp.sel_lt, eqWT_eval, TPar.fE, en2, en33, en53]
  split_ifs <;> simp

theorem xsET_eval (ms : NE → TE) (msrc : ℕ → WExp)
    (hms : ∀ (ctx' : List ℕ) (u : NE), (ms u).eval 𝔼 ctx' = msrc (u.eval 𝔼 ctx'))
    (ctx : List ℕ) {j : NE} (hj : j.LvLt ctx.length) :
    (xsET ms ctx.length j).eval 𝔼 ctx = T.xsE msrc o (j.eval 𝔼 ctx) := by
  simp only [xsET, TE.eval, NE.eval, hms, TPar.xsE, en2, en33, SelT.getD_snoc_self, NE.eval_snoc _ hj]

theorem nET_eval (ctx : List ℕ) (i : NE) : (nET i).eval 𝔼 ctx = T.nE o (i.eval 𝔼 ctx) := by
  simp [nET, oP, TE.eval, NE.eval, TPar.nE]

theorem shET_eval (ctx : List ℕ) (e : TE) : (shET e).eval 𝔼 ctx = T.shE (e.eval 𝔼 ctx) := by
  simp only [shET, TE.eval, NE.eval, ZE.eval, Cmp.sel_le, TPar.shE, en6, en8, en20]
  split_ifs <;> simp

theorem preET_eval (ms : NE → TE) (msrc : ℕ → WExp)
    (hms : ∀ (ctx' : List ℕ) (u : NE), (ms u).eval 𝔼 ctx' = msrc (u.eval 𝔼 ctx'))
    (ctx : List ℕ) {u : NE} (hu : u.LvLt ctx.length) :
    (preET ms ctx.length u).eval 𝔼 ctx = T.preE pr msrc o (u.eval 𝔼 ctx) := by
  simp only [preET, TE.eval, NE.eval, Cmp.sel_lt, TPar.preE, en47, en48, en49, en50, en51,
    en52, en53, en54, en55]
  by_cases h0 : u.eval 𝔼 ctx < 7
  · simp only [h0, ↓reduceIte, segAT_eval]
  simp only [h0, ↓reduceIte]
  by_cases h1 : u.eval 𝔼 ctx < T.oC
  · simp [h1, eqWT_eval, TE.eval, NE.eval, ZE.eval]
  simp only [h1, ↓reduceIte]
  by_cases h2 : u.eval 𝔼 ctx < T.oD
  · simp only [h2, ↓reduceIte]
    rw [xsET_eval T pr p1 p2 o jz dd2 mb tabs ms msrc hms ctx (by simp [NE.LvLt, hu])]
    simp [NE.eval]
  simp only [h2, ↓reduceIte]
  by_cases h3 : u.eval 𝔼 ctx < T.oP
  · simp [h3, nET_eval, NE.eval]
  simp only [h3, ↓reduceIte]
  by_cases h4 : u.eval 𝔼 ctx < T.oF
  · simp [h4, NE.eval, oP]
  simp only [h4, ↓reduceIte]
  by_cases h5 : u.eval 𝔼 ctx < T.oE
  · simp [h5, shET_eval, TE.eval, NE.eval, oP]
  simp only [h5, ↓reduceIte]
  by_cases h6 : u.eval 𝔼 ctx < T.oS1
  · simp [h6, eET_eval, NE.eval]
  simp only [h6, ↓reduceIte]
  by_cases h7 : u.eval 𝔼 ctx < T.oL
  · simp only [h7, ↓reduceIte]
    rw [segS1_eval T pr p1 p2 o jz dd2 mb tabs ctx (by simp [NE.LvLt, hu])]
    simp [NE.eval]
  simp only [h7, ↓reduceIte]
  by_cases h8 : u.eval 𝔼 ctx < T.oE2
  · simp [h8, segLT_eval, NE.eval]
  simp only [h8, ↓reduceIte]
  by_cases h9 : u.eval 𝔼 ctx < T.oS2
  · simp [h9, fET_eval, NE.eval]
  simp only [h9, ↓reduceIte]
  rw [segS2_eval T pr p1 p2 o jz dd2 mb tabs ctx (by simp [NE.LvLt, hu])]
  simp [NE.eval]

theorem rET_eval (ctx : List ℕ) (u : NE) : (rET u).eval 𝔼 ctx = T.rE o (u.eval 𝔼 ctx) := by
  simp only [rET, recET, oP, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, TPar.rE, TPar.recE]
  split_ifs <;> simp

theorem bitET_eval (ctx : List ℕ) (pv m : NE) :
    (bitET pv m).eval 𝔼 ctx = TPar.bitE (pv.eval 𝔼 ctx) (m.eval 𝔼 ctx) := by
  simp [bitET, TE.eval, NE.eval, ZE.eval, TPar.bitE]

theorem bitDotT_eval (ctx : List ℕ) {pv q K : NE} (hpv : pv.LvLt ctx.length)
    (hq : q.LvLt ctx.length) :
    (bitDotT ctx.length pv q K).eval 𝔼 ctx =
      TPar.bitDot (pv.eval 𝔼 ctx) (q.eval 𝔼 ctx) (K.eval 𝔼 ctx) := by
  simp only [bitDotT, TE.eval, bitET_eval, NE.eval, SelT.getD_snoc_self, NE.eval_snoc _ hpv,
    NE.eval_snoc _ hq, TPar.bitDot]

theorem tET_eval (ctx : List ℕ) {u : NE} (hu : u.LvLt ctx.length) :
    (tET ctx.length u).eval 𝔼 ctx = T.tE p1 p2 o (u.eval 𝔼 ctx) := by
  have _ := hu  -- not needed by this proof; kept in the statement
  simp only [tET, TE.eval, NE.eval, Cmp.sel_eq, TPar.tE]
  split_ifs
  · rw [bitDotT_eval _ _ _ _ _ _ _ _ _ _ (by simp [NE.LvLt, oP]) (by simp [NE.LvLt]),
      bitDotT_eval _ _ _ _ _ _ _ _ _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
      bitDotT_eval _ _ _ _ _ _ _ _ _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
      bitDotT_eval _ _ _ _ _ _ _ _ _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt])]
    simp [NE.eval, oP]
  · rw [bitDotT_eval _ _ _ _ _ _ _ _ _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
      bitDotT_eval _ _ _ _ _ _ _ _ _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
      bitDotT_eval _ _ _ _ _ _ _ _ _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt])]
    simp [NE.eval]
  · simp [eqWT_eval, TE.eval, NE.eval, ZE.eval]

theorem preP_eval (ms : NE → TE) (msrc : ℕ → WExp)
    (hms : ∀ (ctx' : List ℕ) (u : NE), (ms u).eval 𝔼 ctx' = msrc (u.eval 𝔼 ctx')) :
    (preP ms).eval 𝔼 [] = List.ofFn (fun u : Fin T.nPre => T.preE pr msrc o u) := by
  rw [ofFn_eq_range (f := T.preE pr msrc o)]
  simp only [preP, PE.eval, NE.eval, en34]
  refine List.map_congr_left fun u _ => ?_
  have := preET_eval T pr p1 p2 o jz dd2 mb tabs ms msrc hms [u] (u := .lv 0) (by simp [NE.LvLt])
  simpa [NE.eval] using this

theorem ang1P_eval (hT : Tabs T tabs) : ang1P.eval 𝔼 [] =
    AngC.Ang T.W T.prec T.bB (o + T.oS1 + 3) (o + T.oS1 + 4) (T.oA1 o) := by
  rw [ang1P]
  erw [angT_eval 𝔼 [] (prec := T.prec) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt, oP]) (by simp [NE.LvLt, oP]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.eval]) (by simp [NE.eval])
    (by simp [NE.eval]) (by simpa [NE.eval] using hT.ang pr p1 p2 o jz dd2 mb)]
  simp [NE.eval, oP]

theorem ang2P_eval (hT : Tabs T tabs) : ang2P.eval 𝔼 [] =
    AngC.Ang T.W T.prec T.bB (o + T.oS2 + 2) (o + T.oS2 + 3) (T.oA2 o) := by
  rw [ang2P]
  erw [angT_eval 𝔼 [] (prec := T.prec) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt, oP]) (by simp [NE.LvLt, oP]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.eval]) (by simp [NE.eval])
    (by simp [NE.eval]) (by simpa [NE.eval] using hT.ang pr p1 p2 o jz dd2 mb)]
  simp [NE.eval, oP]

theorem recP_eval : recP.eval 𝔼 [] = List.ofFn (fun u : Fin 2 => T.rE o u) := by
  rw [ofFn_eq_range (f := T.rE o)]
  simp only [recP, PE.eval, NE.eval]
  refine List.map_congr_left fun u _ => ?_
  simp [rET_eval, NE.eval]

theorem gate1P_eval (hT : Tabs T tabs) : gate1P.eval 𝔼 [] =
    GtC.Gate T.W T.qQ T.bF (o + T.oS1 + 1) (T.oG1 o) := by
  rw [gate1P]
  erw [gateT_eval 𝔼 [] (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt, oP]) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.eval])
    (by simp [NE.eval]) (by simp [NE.eval]) (by simp [NE.eval]) (by simp [NE.eval])
    (by simpa [NE.eval] using hT.gate pr p1 p2 o jz dd2 mb)]
  simp [NE.eval, oP]

theorem gate2P_eval (hT : Tabs T tabs) : gate2P.eval 𝔼 [] =
    GtC.Gate T.W T.qQ T.bF (o + T.oS2 + 1) (T.oG2 o) := by
  rw [gate2P]
  erw [gateT_eval 𝔼 [] (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt, oP]) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.eval])
    (by simp [NE.eval]) (by simp [NE.eval]) (by simp [NE.eval]) (by simp [NE.eval])
    (by simpa [NE.eval] using hT.gate pr p1 p2 o jz dd2 mb)]
  simp [NE.eval, oP]

theorem outP_eval : outP.eval 𝔼 [] = List.ofFn (fun u : Fin 3 => T.tE p1 p2 o u) := by
  rw [ofFn_eq_range (f := T.tE p1 p2 o)]
  simp only [outP, PE.eval, NE.eval]
  refine List.map_congr_left fun u _ => ?_
  have := tET_eval T pr p1 p2 o jz dd2 mb tabs [u] (u := .lv 0) (by simp [NE.LvLt])
  simpa [NE.eval] using this

/-- **The template of the terminal block interprets to the block.** -/
theorem termT_eval (ms : NE → TE) (msrc : ℕ → WExp)
    (hms : ∀ (ctx' : List ℕ) (u : NE), (ms u).eval 𝔼 ctx' = msrc (u.eval 𝔼 ctx'))
    (hT : Tabs T tabs) : (termT ms).eval 𝔼 [] = T.Term pr p1 p2 msrc o := by
  simp only [termT, PE.eval, TPar.Term, preP_eval T pr p1 p2 o jz dd2 mb tabs ms msrc hms,
    ang1P_eval T pr p1 p2 o jz dd2 mb tabs hT, ang2P_eval T pr p1 p2 o jz dd2 mb tabs hT,
    recP_eval, gate1P_eval T pr p1 p2 o jz dd2 mb tabs hT, gate2P_eval T pr p1 p2 o jz dd2 mb tabs hT,
    outP_eval]

end TermT

end Gen

end LinearQuerySynthesis
