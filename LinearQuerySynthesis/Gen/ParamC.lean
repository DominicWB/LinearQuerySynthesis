/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.ParamSt

/-!
# Counted generation: the computation of the data

**`pdC n p`**: the counted computation of the data `pd n p` of the program of one oracle bit, in stages:

1. `st1C`: the schedule from `2^n` (the number of stages `J`, the terminal dimension `d₀`, the `s`-values and the
   dimensions of the levels);
2. `st2C`: the prime `P` (the least prime above `2^n + L`);
3. `st3C`: the numbers of register values of the levels, with the last entry equal to `cRTop` (`cRs_top`);
4. `st4C`: the word sizes `W₄`, `E₁` (the sum of the static bounds over the levels, `eSum₄`, its bit length);
5. `st5C`: the lengths of the blocks of the levels and their positions;
6. `shC`: the tables shared by the levels (the powers of two, the roots of unity of the angle searches and of the
   gate-field blocks, the division constants);
7. `lvdC`: the data of a level (its numbers, its frequency tables, its integer constants);
8. the numbers of the program and the tables over the levels.

* **`pdC_val`**: `(pdC n p).val = pd n p`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm HelpT GenD AE AsmT

namespace PrmC

variable (n p : ℕ)

/-! ### Stage 1: the schedule -/

/-- The `s`-values `s k`, `k < J + 3`. -/
def sLs : List ℕ := (List.range (J n + 3)).map (s n)

/-- The dimensions `dimL k`, `k < J + 2`. -/
def dLs : List ℕ := (List.range (J n + 2)).map (dimL n)

/-- **Stage 1: the schedule**: `J`, `d₀`, the `s`-values and the dimensions. -/
def st1C : Cnt (ℕ × ℕ × List ℕ × List ℕ) := do
  let N ← pw2C n
  let xs ← schedC (180 * n + 1) N
  let l ← lenC xs
  let J ← subN l 1
  let J3 ← addN J 3
  let sL ← mapC (fun k => do
    let j ← subN J k
    divN (xs.getD j 0) 128) 0 J3
  let J1 ← addN J 1
  let dL ← recC (fun k x => addN x (sL.getD (k + 1) 0)) 0 (xs.getD J 0) J1
  pure (J, xs.getD J 0, sL, dL)

theorem sched_eq :
    schedL (180 * n + 1) (2 ^ n) = (List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n) :=
  schedL_eq _ _ _ (fun j hj => by
      have := Nat.find_min (schedule_exists n) (show j < Nat.find (schedule_exists n) from hj); omega)
    (Nat.find_spec (schedule_exists n)) (by have := J_le n; omega)

theorem st1C_val : (st1C n).val = (J n, d₀ n, sLs n, dLs n) := by
  have hx : (schedC (180 * n + 1) (2 ^ n)).val = (List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n) := by
    rw [schedC_val, sched_eq]
  set xs := (List.range (J n + 1)).map fun j => scheduleNext^[j] (2 ^ n) with hxs
  have hl : xs.length - 1 = J n := by simp [hxs]
  have hd0 : xs.getD (J n) 0 = d₀ n := by rw [hxs, getD_map_range _ _ (by omega)]; rfl
  have hs : (mapC (fun k => do
      let j ← subN (J n) k
      divN (xs.getD j 0) 128) 0 (J n + 3)).val = sLs n := by
    rw [mapC_val0]; unfold sLs; refine List.map_congr_left fun k _ => ?_
    simp only [val_bind, subN_val, divN_val]
    rw [hxs, getD_map_range _ _ (by omega)]; rfl
  have hd : (recC (fun k x => addN x ((sLs n).getD (k + 1) 0)) 0 (d₀ n) (J n + 1)).val = dLs n :=
    recC_val0 _ (dimL n) (J n + 1) (fun j hj => by
      simp only [addN_val]; rw [sLs, getD_map_range _ _ (by omega)]; rfl)
  simp only [st1C, val_bind, val_pure, pw2C_val, hx, lenC_val, subN_val, addN_val, hl, hs, hd0, hd]

/-! ### Stage 2: the prime -/

/-- **Stage 2: the prime**, the least prime above `2^n + L`. -/
def st2C (J : ℕ) : Cnt ℕ := do
  let m ← mE.evalC [n, p, J]
  let m1 ← addN m 1
  nextPrimeC m m1

theorem P_eq : nextPrimeL (2 ^ n + L n p) (2 ^ n + L n p + 1) = P n p := by
  have hP : 2 ^ n + L n p < P n p ∧ P n p ≤ 2 * (2 ^ n + L n p) ∧ (P n p).Prime :=
    Nat.find_spec (prime_exists n p)
  obtain ⟨h1, h2, h3⟩ := hP
  obtain ⟨a, -, -⟩ := nextPrimeL_spec (2 ^ n + L n p) (2 ^ n + L n p + 1) (P n p) h3 (by omega) (by omega)
  have hle := nextPrimeL_le (2 ^ n + L n p) (2 ^ n + L n p + 1) (P n p) h3 (by omega) (by omega)
  obtain ⟨-, b, -⟩ := nextPrimeL_spec (2 ^ n + L n p) (2 ^ n + L n p + 1) (P n p) h3 (by omega) (by omega)
  apply le_antisymm hle
  exact Nat.find_min' (prime_exists n p) ⟨by omega, by omega, a⟩

theorem st2C_val : (st2C n p (J n)).val = P n p := by
  simp only [st2C, val_bind, addN_val, nextPrimeC_val, evalC_val]
  rw [show [n, p, J n] = a0 n p from rfl, mE_val]
  exact P_eq n p

/-! ### Stage 3: the numbers of register values -/

/-- The atoms of the numbers of register values, from the values of stages 1 and 2. -/
def aRo (J P d0 : ℕ) (sL dL : List ℕ) (i : ℕ) : List ℕ := [n, p, J, P, d0, i, dL.getD i 0, sL.getD (i + 1) 0]

theorem aRo_eq {i : ℕ} (hi : i ≤ J n) : aRo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) i = aR n p i := by
  simp only [aRo, aR, sLs, dLs, getD_map_range _ _ (show i < J n + 2 by omega),
    getD_map_range _ _ (show i + 1 < J n + 3 by omega)]

/-- **Stage 3: the numbers of register values** `cR k`, `k ≤ J`. -/
def st3C (J P d0 : ℕ) (sL dL : List ℕ) : Cnt (List ℕ) := do
  let c0 ← c0E.evalC (aRo n p J P d0 sL dL 0)
  let fs ← mapC (fun i => fE.evalC (aRo n p J P d0 sL dL i)) 0 J
  recC (fun i x => mulN (fs.getD i 0) x) 0 c0 J

/-- The numbers of register values. -/
def cRs : List ℕ := (List.range (J n + 1)).map (cR n p)

theorem st3C_val : (st3C n p (J n) (P n p) (d₀ n) (sLs n) (dLs n)).val = cRs n p := by
  simp only [st3C, val_bind]
  rw [evalC_val, aRo_eq n p (Nat.zero_le _), c0E_val]
  have hfs : (mapC (fun i => fE.evalC (aRo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) i)) 0 (J n)).val =
      (List.range (J n)).map (fun i => fE.eval (aR n p i)) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [evalC_val, aRo_eq n p (by have := List.mem_range.1 hi; omega)]
  rw [hfs]
  exact recC_val0 _ (cR n p) (J n) (fun j hj => by simp only [mulN_val]; rw [getD_map_range _ _ hj, cR_succ_eq])

/-! ### Stage 4: the word sizes -/

/-- The atoms of the static bounds. -/
def aMo (J P d0 : ℕ) (sL dL cR : List ℕ) (i : ℕ) : List ℕ :=
  [n, p, J, P, d0, i, dL.getD i 0, sL.getD (i + 1) 0, dL.getD (i + 1) 0, sL.getD (i + 2) 0, cR.getD J 0]

theorem cRs_top : (cRs n p).getD (J n) 0 = cRTop n p := by rw [cRs, getD_map_range _ _ (by omega)]; rfl

theorem aMo_eq {i : ℕ} (hi : i ≤ J n) :
    aMo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) (cRs n p) i = aM n p i := by
  simp only [aMo, aM, sLs, dLs, cRs_top, getD_map_range _ _ (show i < J n + 2 by omega),
    getD_map_range _ _ (show i + 1 < J n + 3 by omega), getD_map_range _ _ (show i + 1 < J n + 2 by omega),
    getD_map_range _ _ (show i + 2 < J n + 3 by omega)]

/-- The atoms of the word-size parameter. -/
def aEo (J P d0 : ℕ) (sL dL cR : List ℕ) (mb : ℕ) : List ℕ :=
  [n, p, J, P, d0, sL.getD 1 0, dL.getD 1 0, sL.getD 2 0, cR.getD J 0, mb]

theorem aEo_eq : aEo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) (cRs n p) (mbS n p) = aE n p := by
  simp only [aEo, aE, sLs, dLs, cRs_top, getD_map_range _ _ (show 1 < J n + 3 by omega),
    getD_map_range _ _ (show 1 < J n + 2 by omega), getD_map_range _ _ (show 2 < J n + 3 by omega)]

/-- **Stage 4: the word sizes** `(W₄, E₁)`. -/
def st4C (J P d0 : ℕ) (sL dL cR : List ℕ) : Cnt (ℕ × ℕ) := do
  let ms ← mapC (fun i => mbE.evalC (aMo n p J P d0 sL dL cR i)) 0 J
  let mb ← sumC ms
  let e ← e4E.evalC (aEo n p J P d0 sL dL cR mb)
  let E1 ← sizeC e
  let w ← mulN 5 E1
  let W ← addN w 4
  pure (W, E1)

theorem st4C_val : (st4C n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) (cRs n p)).val = (wJ4 n p, eJ4 n p) := by
  have hms : (mapC (fun i => mbE.evalC (aMo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) (cRs n p) i)) 0 (J n)).val =
      (List.range (J n)).map (fun i => (trF n p 0 0 i).P1.Mb + (trF n p 0 0 i).QB) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [evalC_val, aMo_eq n p (by have := List.mem_range.1 hi; omega), mbE_val]
  have hmb : ((List.range (J n)).map (fun i => (trF n p 0 0 i).P1.Mb + (trF n p 0 0 i).QB)).sum = mbS n p := by
    rw [mbS, sum_range_eq]
  simp only [st4C, val_bind, val_pure, hms, sumC_val, hmb, evalC_val, aEo_eq, e4E_val, sizeC_val, mulN_val,
    addN_val]
  rw [← eJ4_eq]; rfl

/-! ### Stage 5: the lengths and the positions of the blocks -/

/-- The atoms of the lengths of the blocks. -/
def aNo (J P d0 W E1 : ℕ) (sL dL cR : List ℕ) (i : ℕ) : List ℕ :=
  [n, p, J, P, d0, i, dL.getD i 0, sL.getD (i + 1) 0, dL.getD (i + 1) 0, sL.getD (i + 2) 0, cR.getD J 0, W, E1]

theorem aNo_eq (W E1 : ℕ) {i : ℕ} (hi : i ≤ J n) :
    aNo n p (J n) (P n p) (d₀ n) W E1 (sLs n) (dLs n) (cRs n p) i = aN n p W E1 i := by
  simp only [aNo, aN, sLs, dLs, cRs_top, getD_map_range _ _ (show i < J n + 2 by omega),
    getD_map_range _ _ (show i + 1 < J n + 3 by omega), getD_map_range _ _ (show i + 1 < J n + 2 by omega),
    getD_map_range _ _ (show i + 2 < J n + 3 by omega)]

/-- **Stage 5: the lengths and the positions of the blocks**: the starts of the level blocks and of the column blocks
(`k ≤ J`), the positions of the transition blocks (`i < J`), the length of the chain, the start of the blocks. -/
def st5C (J P d0 W E1 : ℕ) (sL dL cR : List ℕ) : Cnt (List ℕ × List ℕ × List ℕ × ℕ × ℕ) := do
  let ls ← mapC (fun i => evalLC (aNo n p J P d0 W E1 sL dL cR i) lenE) 0 J
  let oLs ← recC (fun i x => addN x ((ls.getD i []).getD 0 0)) 0 0 J
  let oCs ← recC (fun i x => addN x ((ls.getD i []).getD 1 0)) 0 0 J
  let bL ← sumC (ls.map fun l => l.getD 2 0)
  let bS ← bSE.evalC (aMo n p J P d0 sL dL cR 0)
  let bps ← bposC (ls.map fun l => l.getD 2 0) J bS
  pure (oLs, oCs, bps, bL, bS)

/-- The starts of the level blocks. -/
def oLs : List ℕ := (List.range (J n + 1)).map (oLv n p)

/-- The starts of the column blocks. -/
def oCs : List ℕ := (List.range (J n + 1)).map (oCl n p)

/-- The positions of the transition blocks. -/
def bps (W E1 : ℕ) : List ℕ := (List.range (J n)).map (bposF n p W E1)

theorem st5C_val (W E1 : ℕ) :
    (st5C n p (J n) (P n p) (d₀ n) W E1 (sLs n) (dLs n) (cRs n p)).val =
      (oLs n p, oCs n p, bps n p W E1, bLen n p W E1 (J n), bStart n p) := by
  have hls : (mapC (fun i => evalLC (aNo n p (J n) (P n p) (d₀ n) W E1 (sLs n) (dLs n) (cRs n p) i) lenE) 0
      (J n)).val = (List.range (J n)).map (fun i => [nLv n p i, nCB n p i, (trF n p W E1 i).o2]) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [evalLC_val, aNo_eq n p W E1 (by have := List.mem_range.1 hi; omega), lenE_val]
  have h2 : ((List.range (J n)).map (fun i => [nLv n p i, nCB n p i, (trF n p W E1 i).o2])).map
      (fun l => l.getD 2 0) = (List.range (J n)).map (fun i => (trF n p W E1 i).o2) := by
    rw [List.map_map]; rfl
  have hoL : (recC (fun i x => addN x ((((List.range (J n)).map (fun i =>
      [nLv n p i, nCB n p i, (trF n p W E1 i).o2])).getD i []).getD 0 0)) 0 0 (J n)).val = oLs n p :=
    recC_val0 _ (oLv n p) (J n) (fun j hj => by simp only [addN_val]; rw [getD_map_range _ _ hj]; rfl)
  have hoC : (recC (fun i x => addN x ((((List.range (J n)).map (fun i =>
      [nLv n p i, nCB n p i, (trF n p W E1 i).o2])).getD i []).getD 1 0)) 0 0 (J n)).val = oCs n p :=
    recC_val0 _ (oCl n p) (J n) (fun j hj => by simp only [addN_val]; rw [getD_map_range _ _ hj]; rfl)
  have hbL : ((List.range (J n)).map (fun i => (trF n p W E1 i).o2)).sum = bLen n p W E1 (J n) := by
    rw [bLen, sum_range_eq]
  have hbS : bSE.eval (aMo n p (J n) (P n p) (d₀ n) (sLs n) (dLs n) (cRs n p) 0) = bStart n p := by
    rw [aMo_eq n p (Nat.zero_le _), bSE_val]
  have hbp : (bposC ((List.range (J n)).map (fun i => (trF n p W E1 i).o2)) (J n) (bStart n p)).val =
      bps n p W E1 := by
    rw [bposC_val n p W E1 _ (J n) _ (fun k hk => getD_map_range _ _ hk)]; rfl
  simp only [st5C, val_bind, val_pure, hls, hoL, hoC, h2, sumC_val, hbL, evalC_val, hbS, hbp]

/-! ### The atoms of the data -/

/-- The atoms of the data of level `i`, from the values of stages 1 to 5. -/
def aVo (J P d0 W E1 : ℕ) (sL dL cR oL oC bp : List ℕ) (bL bS i : ℕ) : List ℕ :=
  [n, p, J, P, d0, i, dL.getD i 0, sL.getD (i + 1) 0, dL.getD (i + 1) 0, sL.getD (i + 2) 0, cR.getD J 0, W, E1,
    cR.getD i 0, oL.getD i 0, oC.getD i 0, bp.getD i bS, bL, oL.getD J 0, oC.getD J 0]

theorem bpos_get (W E1 : ℕ) {i : ℕ} (hi : i < J n ∨ i = 0) :
    (bps n p W E1).getD i (bStart n p) = bposF n p W E1 i := by
  rcases Nat.lt_or_ge i (J n) with h | h
  · exact getD_map_range _ _ h
  · have hi0 : i = 0 := by omega
    have hJ : J n = 0 := by omega
    subst hi0
    rw [List.getD_eq_default _ _ (by simp [bps, hJ])]
    simp [bposF, hJ, bAt]

theorem aVo_eq (W E1 : ℕ) {i : ℕ} (hi : i < J n ∨ i = 0) :
    aVo n p (J n) (P n p) (d₀ n) W E1 (sLs n) (dLs n) (cRs n p) (oLs n p) (oCs n p) (bps n p W E1)
      (bLen n p W E1 (J n)) (bStart n p) i = aV n p W E1 i := by
  have hi' : i ≤ J n := by omega
  simp only [aVo, aV, sLs, dLs, cRs, oLs, oCs, getD_map_range _ _ (show i < J n + 2 by omega),
    getD_map_range _ _ (show i + 1 < J n + 3 by omega), getD_map_range _ _ (show i + 1 < J n + 2 by omega),
    getD_map_range _ _ (show i + 2 < J n + 3 by omega), getD_map_range _ _ (show i < J n + 1 by omega),
    getD_map_range _ _ (show J n < J n + 1 by omega)]
  rw [bpos_get n p W E1 hi]
  rfl

/-! ### Stage 6: the shared tables -/

/-- The tables shared by the levels: the powers of two of the row-word blocks, of the column-word and terminal
blocks and of the decoder, the roots of the gate-field blocks and of the angle searches, the division constants of
the row-word blocks. -/
structure Sh where
  pR : List ℤ
  pC : List ℤ
  pD : List ℤ
  gr : List ℤ
  gi : List ℤ
  ar : List ℤ
  ai : List ℤ
  mg : List ℕ

/-- The powers `2^i`, `i < m`, counted. -/
def powLC (m : ℕ) : Cnt (List ℤ) := do
  let l ← powsC m
  pure ((l.take m).map fun x : ℕ => (x : ℤ))

theorem powLC_val (m : ℕ) : (powLC m).val = AsmT.powL m := by
  simp only [powLC, val_bind, val_pure, powsC_val, AsmT.powL]
  rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega), List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp

/-- The division constants `⌈2^t/(j + 1)⌉`, `j < L`, counted. -/
def mgLC (t L : ℕ) : Cnt (List ℕ) := do
  let pw ← pw2C t
  mapC (fun j => do
    let x ← addN pw j
    let y ← addN j 1
    divN x y) 0 L

theorem mgLC_val (t L : ℕ) : (mgLC t L).val = (List.range L).map fun j => RowT.mg t (j + 1) := by
  simp only [mgLC, val_bind, pw2C_val, mapC_val0]
  refine List.map_congr_left fun j _ => ?_
  show (2 ^ t + j) / (j + 1) = (2 ^ t + (j + 1) - 1) / (j + 1)
  congr 1

/-- **Stage 6: the shared tables**, from the global numbers `g`. -/
def shC (g : List ℕ) : Cnt Sh := do
  let pR ← powLC (g.getD 4 0)
  let pC ← powLC (g.getD 5 0)
  let pD ← powLC (g.getD 3 0)
  let gR ← rootsC (g.getD 6 0) (g.getD 7 0)
  let aR ← rootsC (g.getD 8 0) (g.getD 9 0)
  let mg ← mgLC (g.getD 10 0) (g.getD 11 0)
  pure ⟨pR, pC, pD, gR.map Prod.fst, gR.map Prod.snd, aR.map Prod.fst, aR.map Prod.snd, mg⟩

/-- The shared tables. -/
def shV (W : ℕ) : Sh :=
  ⟨AsmT.powL (GtC.Ks (qQ n p) (bF n p)), AsmT.powL (max (GtC.Ks (qQ n p) (bF n p)) (AngC.nS (bB n p))),
    AsmT.powL (Aw n p), AsmT.rreL (GtC.pF (bF n p)) (bF n p), AsmT.rimL (GtC.pF (bF n p)) (bF n p),
    AsmT.rreL (prec n p) (bB n p), AsmT.rimL (prec n p) (bB n p), RowT.mgL (rP n p W 0)⟩

theorem shC_val (W E1 : ℕ) : (shC (gL n p W E1)).val = shV n p W := by
  simp only [shC, val_bind, val_pure, powLC_val, rootsC_val, mgLC_val, List.map_map]
  rfl

/-! ### Stage 7: the data of a level -/

/-- **Stage 7: the data of a level**, from its atoms and the shared tables. -/
def lvdC (as : List ℕ) (sh : Sh) : Cnt LvD := do
  let fq ← evalLC as fqE
  let row ← evalLC as rowE
  let sel ← evalLC as selE
  let col ← evalLC as colE
  let selC ← evalLC as selCE
  let ch ← evalLC as chE
  let fp ← evalLC as fpE
  let sl ← evalLC as slE
  let zF ← evalLC as zFE
  let zC ← evalLC as zCE
  let xa ← mapC (fun a => do
    let x ← addN a 1
    modN x (zF.getD 6 0)) 0 (zF.getD 4 0)
  let sL ← mulN (zF.getD 4 0) (zF.getD 5 0)
  let ca ← mapC (fun j => do
    let q ← divN j (zF.getD 5 0)
    let r ← modN j (zF.getD 5 0)
    let a ← addN q 1
    let e ← addN r 1
    mpowC a (zF.getD 6 0) e) 0 sL
  let L1 ← addN (zF.getD 5 0) 1
  let P2 ← subN (zF.getD 6 0) 2
  let inv ← mapC (fun j => mpowC j (zF.getD 6 0) P2) 0 L1
  let qF ← rootQC (zF.getD 0 0) (zF.getD 1 0)
  let fre ← numQC (zF.getD 0 0) qF.re
  let fim ← numQC (zF.getD 0 0) qF.im
  let fd ← subI fre (zF.getD 2 0 : ℤ)
  let qC ← rootQC (zC.getD 6 0) (zC.getD 7 0)
  let cre ← numQC (zC.getD 6 0) qC.re
  let cim ← numQC (zC.getD 6 0) qC.im
  let k1 ← subI (zC.getD 2 0 : ℤ) 1
  let d1 ← subI (zC.getD 3 0 : ℤ) 1
  let D2 ← mulI 2 (zC.getD 4 0 : ℤ)
  let D1 ← subI D2 1
  let cd ← subI cre (zC.getD 5 0 : ℤ)
  let xaZ := xa.map fun x : ℕ => (x : ℤ)
  let caZ := ca.map fun x : ℕ => (x : ℤ)
  let invZ := inv.map fun x : ℕ => (x : ℤ)
  pure ⟨fq, [xaZ, caZ, invZ], row, [sh.pR, sh.gr, sh.gi], sh.mg, sel, col,
    [(zC.getD 0 0 : ℤ), (zC.getD 1 0 : ℤ), k1, d1, D1, (zC.getD 5 0 : ℤ), cd, cim, (zC.getD 8 0 : ℤ),
      (zC.getD 9 0 : ℤ)],
    [sh.pC, sh.ar, sh.ai, sh.gr, sh.gi], selC, ch, fp, [(zF.getD 2 0 : ℤ), fre, fim, (zF.getD 3 0 : ℤ), fd], caZ,
    sl⟩

theorem P_prime : (P n p).Prime := (Nat.find_spec (prime_exists n p)).2.2

theorem three_le_P : 3 ≤ P n p := by
  have h1 : 2 ^ n + L n p < P n p := (Nat.find_spec (prime_exists n p)).1
  have h2 : 2 ≤ L n p := by unfold L; omega
  have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

theorem lvdC_val (W E1 i : ℕ) : (lvdC (aV n p W E1 i) (shV n p W)).val = lvd n p W E1 i := by
  simp only [lvdC, val_bind, val_pure, evalLC_val, fqE_val, rowE_val, selE_val, colE_val, selCE_val, chE_val,
    fpE_val, slE_val, zFE_val, zCE_val, mapC_val0, mulN_val, addN_val, subN_val, modN_val, divN_val, mpowC_val,
    rootQC_val, subI_val, mulI_val, List.map_map, Function.comp_def, zFL, zCL, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [numQC_val (rootQ_den _ _).1, numQC_val (rootQ_den _ _).2, numQC_val (rootQ_den _ _).1,
    numQC_val (rootQ_den _ _).2]
  have hinv : (List.range (L n p + 1)).map (fun j => ((j ^ (P n p - 2) % P n p : ℕ) : ℤ)) =
      (List.range ((qP n p W i).L + 1)).map fun j => ((qP n p W i).invP j : ℤ) := by
    refine List.map_congr_left fun j _ => ?_
    show ((j ^ (P n p - 2) % P n p : ℕ) : ℤ) = ((((j : ZMod (P n p))⁻¹).val : ℕ) : ℤ)
    rw [inv_val_eq (P_prime n p) (three_le_P n p)]
  rw [hinv]
  unfold lvd
  congr 1

/-! ### The data of the program -/

/-- Entry `k` of the table entries of every level. -/
def tcol (tb : List (List ℕ)) (k : ℕ) : List ℕ := tb.map fun l => l.getD k 0

/-- **The counted computation of the data of the program of one oracle bit.** -/
def pdC : Cnt PD := do
  let r1 ← st1C n
  let P ← st2C n p r1.1
  let cR ← st3C n p r1.1 P r1.2.1 r1.2.2.1 r1.2.2.2
  let r4 ← st4C n p r1.1 P r1.2.1 r1.2.2.1 r1.2.2.2 cR
  let r5 ← st5C n p r1.1 P r1.2.1 r4.1 r4.2 r1.2.2.1 r1.2.2.2 cR
  let av := aVo n p r1.1 P r1.2.1 r4.1 r4.2 r1.2.2.1 r1.2.2.2 cR r5.1 r5.2.1 r5.2.2.1 r5.2.2.2.1 r5.2.2.2.2
  let g ← evalLC (av 0) gE
  let sh ← shC g
  let lv ← mapC (fun i => lvdC (av i) sh) 0 r1.1
  let tb ← mapC (fun i => evalLC (av i) tbE) 0 r1.1
  let dec ← evalLC (av 0) decE
  let out ← evalLC (av 0) outE
  let term ← evalLC (av 0) termE
  let fin ← evalLC (av 0) finE
  pure ⟨g.getD 0 0, r4.1, r1.1, dec, sh.pD, [tcol tb 0, tcol tb 1, tcol tb 2, tcol tb 3], g.getD 1 0, out,
    [tcol tb 4, tcol tb 5, tcol tb 6, tcol tb 7], term, [sh.pC, sh.ar, sh.ai, sh.gr, sh.gi],
    [fin.getD 0 0, fin.getD 1 0, fin.getD 2 0], lv, [fin.getD 3 0, fin.getD 4 0], tcol tb 8,
    [fin.getD 5 0, fin.getD 6 0], tcol tb 9, g.getD 2 0⟩

/-- **The counted computation computes the data**: `(pdC n p).val = pd n p`. -/
theorem pdC_val : (pdC n p).val = pd n p := by
  have h5 := st5C_val n p (wJ4 n p) (eJ4 n p)
  simp only [pdC, val_bind, val_pure, st1C_val, st2C_val, st3C_val, st4C_val, h5]
  have hav := fun i (hi : i < J n ∨ i = 0) => aVo_eq n p (wJ4 n p) (eJ4 n p) hi
  rw [hav 0 (Or.inr rfl)]
  simp only [evalLC_val, gE_val, shC_val, mapC_val0, decE_val, outE_val, termE_val, finE_val]
  have hlv : (List.range (J n)).map (fun i => (lvdC (aVo n p (J n) (P n p) (d₀ n) (wJ4 n p) (eJ4 n p) (sLs n)
      (dLs n) (cRs n p) (oLs n p) (oCs n p) (bps n p (wJ4 n p) (eJ4 n p)) (bLen n p (wJ4 n p) (eJ4 n p) (J n))
      (bStart n p) i) (shV n p (wJ4 n p))).val) = (List.range (J n)).map (lvd n p (wJ4 n p) (eJ4 n p)) := by
    refine List.map_congr_left fun i hi => ?_
    rw [hav i (Or.inl (List.mem_range.1 hi)), lvdC_val]
  have htb : (List.range (J n)).map (fun i => tbE.map (AE.eval (aVo n p (J n) (P n p) (d₀ n) (wJ4 n p) (eJ4 n p)
      (sLs n) (dLs n) (cRs n p) (oLs n p) (oCs n p) (bps n p (wJ4 n p) (eJ4 n p)) (bLen n p (wJ4 n p) (eJ4 n p) (J n))
      (bStart n p) i))) = (List.range (J n)).map (tbL n p (wJ4 n p) (eJ4 n p)) := by
    refine List.map_congr_left fun i hi => ?_
    rw [hav i (Or.inl (List.mem_range.1 hi)), tbE_val]
  rw [hlv, htb]
  simp only [tcol, List.map_map, Function.comp_def]
  rfl

end PrmC

end Gen

end LinearQuerySynthesis
