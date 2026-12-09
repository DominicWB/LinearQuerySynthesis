/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenParD

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the first stage from the input

* `globE`: the numbers of the first stage as one list of expressions over the atoms `aG n p` (`n`, `p`, `J`, `d₀`,
  the top dimension, the bits `A_N` of the address number, the length of the chain, the number `F_D` of digits and
  the digit `f_U` of the data index);
* `chLenC`, `bLC`: the length of the chain and the bases of its levels, counted from the data of the levels;
* `anC`: the bits `A_N` of the address number from the number of register values;
* `mwsC`: the words of the top matrix, read from the input (the entries are read, the index arithmetic is charged);
* **`prog1R`**, **`prog1R_val`**: the counted program of the first stage from the shared data (the schedule, the
  radices, the number of register values and the data of the levels) and the input matrix; its value is the
  program `AddrP.prog n p (AddrP.Mtop n p U_in)`.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

/-! ### The numbers -/

/-- **The atoms of the numbers of the first stage.** -/
def aG : List ℕ :=
  [n, p, J n, d₀ n, dimR (d₀ n) (s n) (J n), AddrP.AN n p, (AddrP.chainP n p).length, AddrP.FD n p,
    AddrP.fU n p]

/-- **The numbers of the first stage.** -/
aeL_def globE (n p : ℕ) : (aG n p) ↦
  [Bin.PrmB.Wh n p - 1, AddrP.AN n p, AddrP.nIn n p, AddrP.KM n p, AddrP.FD n p, AddrP.FD n p - 1,
    AddrP.oV n p, 1 + L n p * fieldDeg n, J n * (1 + L n p * fieldDeg n), L n p, fieldDeg n, AddrP.nCh n p,
    AddrP.oP n p, AddrP.Bsz n, AddrP.Nm n, K₁ n p, AddrP.oA n p, J n * AddrP.Bsz n,
    AddrP.dg n p (AddrP.fU n p + 2), AddrP.dg n p (AddrP.fU n p + 1), AddrP.oV n p + AddrP.AN n p,
    AddrP.oR n p, J n, AddrP.dg n p 1, AddrP.dg n p 4, AddrP.dg n p 8, AddrP.outPos n p,
    L n p * fieldDeg n + 16, L n p * fieldDeg n + 24, 3 * AddrP.AN n p, 3 * (AddrP.AN n p - 1) + 2]

/-- The bounds of the atoms. -/
def caG : List SB :=
  [(1, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1), (255, 0, 8, 0), (0, dInf, 3, 1), (19683, 4, 5, 1),
    (28, 3001, 37, 1), (1458, 3, 5, 1), (1458, 3, 5, 1)]

theorem globE_ops : opsL globE = 1747 := by decide
theorem globE_wf : wfL 1 caG globE = true := by decide
theorem globE_mx : mxL caG globE ≤ 600 := by decide

/-! ### The length of the chain and the bases of its levels -/

/-- The default data of a level. -/
abbrev dflt : LvData := ([], (0, 0), [])

/-- **The length of the chain of `i` levels**, counted from the data of the levels: the length of the program and the
number of inputs of every level (numbers `57` and `43`). -/
def chLenC (ds : List LvData) : ℕ → Cnt ℕ
  | 0 => pure 0
  | i + 1 => do
    let r ← chLenC ds i
    let a ← addN ((ds.getD i dflt).1.getD 43 0) r
    addN ((ds.getD i dflt).1.getD 57 0) a

theorem lvDs_num {l : ℕ} (hl : l < J n) (j : ℕ) :
    ((lvDs n p).getD l dflt).1.getD j 0 = (lvRE.map (AE.eval (aMr n p l))).getD j 0 := by
  rw [lvDs_get n p hl]

theorem chLenC_val : ∀ i ≤ J n, (chLenC (lvDs n p) i).val =
    (ChainC.chP (L n p) (fieldDeg n) (d₀ n) (Bin.PrmB.Wh n p) (Prm.Dτ n p) (s n) (Bin.PrmB.Kf n)
      (Bin.PrmB.eS n p) i).length
  | 0, _ => rfl
  | i + 1, hi => by
    simp only [chLenC, val_bind, addN_val, chLenC_val i (by omega), lvDs_num n p (by omega : i < J n)]
    rw [AddrP.chP_succ_length, PL_length, lvRE_val]
    rfl

/-- **The base of level `l` in the chain of `i` levels**, counted from the data of the levels: the inputs of the
level above and the length of the program of every level (numbers `45` and `57`). -/
def bLC (ds : List LvData) : ℕ → ℕ → Cnt ℕ
  | 0, _ => pure 0
  | i + 1, l => do
    let c ← eqN (i + 1) l
    if c then pure 0 else do
      let r ← bLC ds i l
      let a ← addN ((ds.getD i dflt).1.getD 45 0) ((ds.getD i dflt).1.getD 57 0)
      addN a r

theorem bLC_val : ∀ i ≤ J n, ∀ l, (bLC (lvDs n p) i l).val =
    AddrS.bL (L n p) (fieldDeg n) (d₀ n) (Bin.PrmB.Wh n p) (Prm.Dτ n p) (s n) (Bin.PrmB.Kf n)
      (Bin.PrmB.eS n p) i l
  | 0, _, _ => rfl
  | i + 1, hi, l => by
    simp only [bLC, val_bind, eqN_val]
    rw [AddrS.bL]
    by_cases h : i + 1 = l
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, val_bind, addN_val,
        bLC_val i (by omega) l, lvDs_num n p (by omega : i < J n)]
      rw [PL_length, lvRE_val]
      rfl

/-! ### The bits of the address number -/

/-- **`A_N = ⌈log₂((8(J + 1) + 1) N c_R)⌉`**, counted. -/
def anC (J N cR : ℕ) : Cnt ℕ := do
  let J1 ← addN J 1
  let a ← mulN J1 8
  let a1 ← addN a 1
  let b ← mulN N cR
  let c ← mulN a1 b
  clogC c

theorem anC_val (J N cR : ℕ) : (anC J N cR).val = addrW J N cR := by
  simp only [anC, val_bind, addN_val, mulN_val, clogC_val, addrW]

/-! ### The words of the top matrix -/

/-- Entry `(a, b)` of the input, `0` outside. -/
def inEnt {E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) (a b : ℕ) : DyC E :=
  if h : a < 2 ^ n ∧ b < 2 ^ n then Uin ⟨a, h.1⟩ ⟨b, h.2⟩ else ⟨0, 0⟩

/-- **Word `q` of the top matrix**, `d` its dimension and `d2 = d²`: the real part of entry `(q / d, q mod d)` for
`q < d²`, then the imaginary parts. The entry is read; the comparison and the index arithmetic are charged. -/
def mwC {E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) (d d2 q : ℕ) : Cnt ℤ := do
  let c ← ltN q d2
  if c then do
    let a ← divN q d
    let b ← modN q d
    pure (inEnt n Uin a b).re
  else do
    let q' ← subN q d2
    let a ← divN q' d
    let b ← modN q' d
    pure (inEnt n Uin a b).im

/-- **The words of the top matrix**, counted. -/
def mwsC {E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) (d : ℕ) : Cnt (List ℤ) := do
  let d2 ← mulN d d
  let k ← addN d2 d2
  mapC (mwC n Uin d d2) 0 k

theorem numQ_dy (E : ℕ) (r : ℤ) : Exec.numQ E ((r : ℚ) / 2 ^ E) = r := by
  unfold Exec.numQ
  rw [div_mul_cancel₀ _ (by positivity)]
  exact Int.floor_intCast r

variable {n p}

theorem mwC_val (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) {q : ℕ}
    (hq : q < 2 * (dimR (d₀ n) (s n) (J n) * dimR (d₀ n) (s n) (J n))) :
    (mwC n Uin (dimR (d₀ n) (s n) (J n)) (dimR (d₀ n) (s n) (J n) * dimR (d₀ n) (s n) (J n)) q).val =
      ChainC.matIn (dimR (d₀ n) (s n) (J n)) (Bin.PrmB.eS n p (J n)) (AddrP.Mtop n p Uin) q := by
  have heS : Bin.PrmB.eS n p (J n) = Prm.inExp n p := by unfold Bin.PrmB.eS; simp
  have hD := dimR_top n
  have hDp : 0 < dimR (d₀ n) (s n) (J n) := by rw [hD]; positivity
  unfold ChainC.matIn
  simp only [mwC, val_bind, ltN_val, heS]
  by_cases h1 : q < dimR (d₀ n) (s n) (J n) * dimR (d₀ n) (s n) (J n)
  · have ha : q / dimR (d₀ n) (s n) (J n) < 2 ^ n := by rw [← hD]; exact Nat.div_lt_of_lt_mul h1
    have hb : q % dimR (d₀ n) (s n) (J n) < 2 ^ n := by rw [← hD]; exact Nat.mod_lt _ hDp
    simp only [h1, decide_true, ↓reduceIte, ↓reduceDIte, val_bind, divN_val, modN_val, val_pure, inEnt, ha, hb,
      and_self]
    simp only [AddrP.Mtop, Prm.toTopQ, Prm.inQC, Matrix.submatrix_apply, DyC.toQC, numQ_dy]
    rfl
  · have h2 : q - dimR (d₀ n) (s n) (J n) * dimR (d₀ n) (s n) (J n) <
        dimR (d₀ n) (s n) (J n) * dimR (d₀ n) (s n) (J n) := by omega
    have ha : (q - dimR (d₀ n) (s n) (J n) * dimR (d₀ n) (s n) (J n)) / dimR (d₀ n) (s n) (J n) < 2 ^ n := by
      rw [← hD]; exact Nat.div_lt_of_lt_mul h2
    have hb : (q - dimR (d₀ n) (s n) (J n) * dimR (d₀ n) (s n) (J n)) % dimR (d₀ n) (s n) (J n) < 2 ^ n := by
      rw [← hD]; exact Nat.mod_lt _ hDp
    simp only [h1, hq, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, val_bind, subN_val,
      divN_val, modN_val, val_pure, inEnt, ha, hb, and_self]
    simp only [AddrP.Mtop, Prm.toTopQ, Prm.inQC, Matrix.submatrix_apply, DyC.toQC, numQ_dy]
    rfl

theorem mwsC_get (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (q : ℕ) :
    (mwsC n Uin (dimR (d₀ n) (s n) (J n))).val.getD q 0 =
      ChainC.matIn (dimR (d₀ n) (s n) (J n)) (Bin.PrmB.eS n p (J n)) (AddrP.Mtop n p Uin) q := by
  simp only [mwsC, val_bind, mulN_val, addN_val, mapC_val0]
  by_cases hq : q < 2 * (dimR (d₀ n) (s n) (J n) * dimR (d₀ n) (s n) (J n))
  · rw [getD_map_range _ _ (by omega), mwC_val Uin hq]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    unfold ChainC.matIn
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-! ### The tables of the permutation blocks -/

/-- **The position `pρ (i + 1)` of the label of level `i + 1`**, counted from the numbers `g = globE`. -/
def prC (g : List ℕ) (i : ℕ) : Cnt ℕ := do
  let x1 ← mulN i (g.getD 27 0)
  let x2 ← addN x1 (g.getD 28 0)
  let x3 ← mulN (g.getD 29 0) x2
  let x4 ← addN (g.getD 2 0) x3
  addN x4 (g.getD 30 0)

variable (n p)

/-- The numbers of the first stage. -/
abbrev gls : List ℕ := globE.map (AE.eval (aG n p))

theorem prC_val (i : ℕ) : (prC (gls n p) i).val = AddrP.pρ n p (i + 1) := by
  simp only [prC, val_bind, mulN_val, addN_val, gls, globE_val, List.getD_cons_zero, List.getD_cons_succ]
  unfold AddrP.pρ AddrP.dg AddrP.lbase
  rw [Nat.add_sub_cancel]
  ring

/-! ### The environments -/

/-- **The environments of the first stage** from its numbers `g`, the radices, the tables of the permutation blocks,
the words of the top matrix and the data of the levels. -/
def p1EnvsOf (g rads tn1 tn2 tn3 tn4 : List ℕ) (mw : List ℤ) (ds : List LvData) : GenS.FirstT.P1Envs where
  Edec := GenS.envG [g.getD 0 0, g.getD 1 0, g.getD 2 0, g.getD 3 0, g.getD 4 0] [] [rads] []
  Eval := GenS.envG [g.getD 1 0, g.getD 2 0, g.getD 5 0, g.getD 6 0] [] [] []
  Ead := GenS.envG [g.getD 1 0, g.getD 2 0, g.getD 7 0, g.getD 8 0, g.getD 9 0, g.getD 10 0, g.getD 11 0] [] []
    [mw]
  Eperm := GenS.envG [g.getD 0 0, g.getD 12 0, g.getD 13 0, g.getD 14 0, g.getD 15 0, g.getD 16 0, g.getD 7 0,
    g.getD 17 0] [] [[], tn1, tn2, tn3, tn4] []
  Efin := GenS.envG [g.getD 0 0, g.getD 22 0, g.getD 18 0, g.getD 19 0, g.getD 20 0, g.getD 21 0, g.getD 12 0,
    g.getD 13 0, g.getD 14 0] [] [] []
  ch := chEnvsOf ds
  oA := g.getD 16 0
  J := g.getD 22 0

/-- **The counted first stage** from the shared data: the schedule (`J`, `d₀`, the sizes `sL`, the dimensions `dL`),
the radices, the number of register values `cR` and the data of the levels `ds`; with its numbers. -/
def prog1R {E : ℕ} (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC E)) (J d0 : ℕ) (sL dL rads : List ℕ) (cR : ℕ)
    (ds : List LvData) : Cnt (List XC.XE × List ℕ) := do
  let cl ← chLenC ds J
  let FD ← lenC rads
  let fU ← subN FD 3
  let N ← pw2C n
  let AN ← anC J N cR
  let g ← evalLC [n, p, J, d0, dL.getD J 0, AN, cl, FD, fU] globE
  let tn1 ← mapC (fun i => addN (dL.getD i 0) (sL.getD (i + 1) 0)) 0 J
  let tn2 ← mapC (prC g) 0 J
  let tn3 ← mapC (fun i => do
    let i1 ← addN i 1
    bLC ds J i1) 0 J
  let tn4 ← mapC (fun i => pure ((ds.getD i dflt).1.getD 10 0)) 0 J
  let mw ← mwsC n Uin (dL.getD J 0)
  let P ← GenS.FirstT.prog1C (p1EnvsOf g rads tn1 tn2 tn3 tn4 mw ds)
  pure (P, g)

theorem gls_eq : (gls n p) = [Bin.PrmB.Wh n p - 1, AddrP.AN n p, AddrP.nIn n p, AddrP.KM n p, AddrP.FD n p,
    AddrP.FD n p - 1, AddrP.oV n p, 1 + L n p * fieldDeg n, J n * (1 + L n p * fieldDeg n), L n p, fieldDeg n,
    AddrP.nCh n p, AddrP.oP n p, AddrP.Bsz n, AddrP.Nm n, K₁ n p, AddrP.oA n p, J n * AddrP.Bsz n,
    AddrP.dg n p (AddrP.fU n p + 2), AddrP.dg n p (AddrP.fU n p + 1), AddrP.oV n p + AddrP.AN n p,
    AddrP.oR n p, J n, AddrP.dg n p 1, AddrP.dg n p 4, AddrP.dg n p 8, AddrP.outPos n p,
    L n p * fieldDeg n + 16, L n p * fieldDeg n + 24, 3 * AddrP.AN n p, 3 * (AddrP.AN n p - 1) + 2] :=
  globE_val n p

theorem getD_eq_radF {rs : List ℕ} {f : ℕ} (hf : f < rs.length) : rs.getD f 0 = Dig.radF rs f := by
  unfold Dig.radF
  rw [List.getD_eq_getElem _ _ hf, List.getD_eq_getElem _ _ hf]

/-- **The counted first stage emits the program of the first stage.** -/
theorem prog1R_val (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (prog1R n p Uin (J n) (d₀ n) (sLs n) (dLs n) (AddrP.rads n p) (Bin.PrmB.cRTop n p) (lvDs n p)).val =
      (AddrP.prog n p (AddrP.Mtop n p Uin), gls n p) := by
  have hdJ : (dLs n).getD (J n) 0 = dimR (d₀ n) (s n) (J n) := by rw [dLs, getD_map_range _ _ (by omega)]
  have hcl := chLenC_val n p (J n) le_rfl
  have hat : [n, p, J n, d₀ n, dimR (d₀ n) (s n) (J n), addrW (J n) (2 ^ n) (Bin.PrmB.cRTop n p),
      (ChainC.chP (L n p) (fieldDeg n) (d₀ n) (Bin.PrmB.Wh n p) (Prm.Dτ n p) (s n) (Bin.PrmB.Kf n)
        (Bin.PrmB.eS n p) (J n)).length, (AddrP.rads n p).length, (AddrP.rads n p).length - 3] = aG n p := by
    simp only [aG, AddrP.FD_eq n p, Nat.add_sub_cancel]
  have htn1 : (mapC (fun i => addN ((dLs n).getD i 0) ((sLs n).getD (i + 1) 0)) 0 (J n)).val =
      (List.range (J n)).map fun i => dimR (d₀ n) (s n) i + s n (i + 1) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [addN_val, dLs, sLs, getD_map_range _ _ (by omega : i < J n + 2),
      getD_map_range _ _ (by omega : i + 1 < J n + 3)]
  have htn2 : (mapC (prC (globE.map (AE.eval (aG n p)))) 0 (J n)).val =
      (List.range (J n)).map fun i => AddrP.pρ n p (i + 1) := by
    rw [mapC_val0]
    exact List.map_congr_left fun i _ => prC_val n p i
  have htn3 : (mapC (fun i => do
      let i1 ← addN i 1
      bLC (lvDs n p) (J n) i1) 0 (J n)).val =
      (List.range (J n)).map fun i => AddrS.bL (L n p) (fieldDeg n) (d₀ n) (Bin.PrmB.Wh n p) (Prm.Dτ n p) (s n)
        (Bin.PrmB.Kf n) (Bin.PrmB.eS n p) (J n) (i + 1) := by
    rw [mapC_val0]
    exact List.map_congr_left fun i _ => by simp only [val_bind, addN_val, bLC_val n p (J n) le_rfl]
  have htn4 : (mapC (fun i => (pure (((lvDs n p).getD i dflt).1.getD 10 0) : Cnt ℕ)) 0 (J n)).val =
      (List.range (J n)).map fun i => SelC.oC (dimR (d₀ n) (s n) i) (s n (i + 1)) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [val_pure]
    rw [lvDs_num n p hi, lvRE_val]
    rfl
  simp only [prog1R, val_bind, val_pure, hcl, lenC_val, subN_val, pw2C_val, anC_val, evalLC_val, hdJ, hat, htn1,
    htn2, htn3, htn4]
  rw [globE_val n p, Prod.mk.injEq]
  refine ⟨?_, (gls_eq n p).symm⟩
  have hFD : AddrP.FD n p ≠ 0 := by rw [AddrP.FD_eq n p]; omega
  have hR : ∀ f < AddrP.FD n p, (AddrP.rads n p).getD f 0 = Dig.radF (AddrP.rads n p) f :=
    fun f hf => getD_eq_radF hf
  apply GenS.FirstT.prog1C_val (M := AddrP.Mtop n p Uin)
  · simp only [p1EnvsOf, GenS.envG, List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨rfl, rfl, rfl, rfl, rfl, hR⟩
  · simp only [p1EnvsOf, GenS.envG, List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact hFD
  · simp only [p1EnvsOf, GenS.envG, List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, mwsC_get Uin⟩
  · simp only [p1EnvsOf, GenS.envG, List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => getD_map_range _ _ hi,
      fun i hi => getD_map_range _ _ hi, fun i hi => getD_map_range _ _ hi, fun i hi => getD_map_range _ _ hi⟩
  · simp only [p1EnvsOf, GenS.envG, List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rfl
  · rfl
  · exact fun l hl c => chEnvsOf_lv n p hl c
  · exact fun l hl => chEnvsOf_ad n p hl
  · exact fun l hl => chEnvsOf_sh n p hl
  · exact fun l hl => chEnvsOf_inC n p hl
  · exact fun l hl => chEnvsOf_len n p hl

end PrmC

end Gen

end LinearQuerySynthesis
