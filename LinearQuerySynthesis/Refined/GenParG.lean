/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenParF

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the column stage

* `colNE`: the numbers of input words and of entries of level `i + 1` over the atoms `aMr n p i`; their prefix sums
  (`recC`) are the first input words `iB` and the first entries `oc` of the levels;
* `colPE`, `colBE`, `colZE`: the numbers of the words, of the column-word block and the integer constants of level
  `i + 1` over the atoms `aC n p i` (`aMr n p i`, `iB i`, `oc i`, `W_C`);
* `prmCLC`: the numbers of the source map of level `i + 1`, counted from the numbers of the first stage;
* **`stageCR`**, **`stageCR_val`**: the counted program of the column stage, its numbers and the numbers of its
  source map.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p i : ℕ)

/-! ### The numbers of the levels -/

/-- **The numbers of input words and of entries of level `i + 1`.** -/
aeL_def colNE (n p i : ℕ) : (aMr n p i) ↦ [AddrC.nB n p i, AddrC.nE n p i]

/-- The atoms of the numbers of level `i + 1` of the column stage. -/
def aC : List ℕ := aMr n p i ++ [AddrC.iB n p i, AddrC.oc n p i, AddrC.WC n p]

/-- **The numbers of the words of level `i + 1`.** -/
aeL_def colPE (n p i : ℕ) : (aC n p i) ↦ GenS.prmCP n p (AddrC.WC n p) i

/-- **The numbers of the column-word block of level `i + 1`.** -/
aeL_def colBE (n p i : ℕ) : (aC n p i) ↦ GenS.prmCB n p (AddrC.WC n p) i

/-- **The natural numbers of the integer constants of the block of level `i + 1`**, and the position of its
selection word. -/
aeL_def colZE (n p i : ℕ) : (aC n p i) ↦
  [2 ^ (AddrC.cP n p (AddrC.WC n p) i).eSc, 2 ^ (AddrC.cP n p (AddrC.WC n p) i).qQ,
    (AddrC.cP n p (AddrC.WC n p) i).k, (AddrC.cP n p (AddrC.WC n p) i).d, 2 * (AddrC.cP n p (AddrC.WC n p) i).D,
    2 ^ (AddrC.cP n p (AddrC.WC n p) i).bZ, 2 ^ (2 * (AddrC.cP n p (AddrC.WC n p) i).bR),
    2 ^ ((AddrC.cP n p (AddrC.WC n p) i).qQ - (AddrC.cP n p (AddrC.WC n p) i).eM), AddrC.pSel n p i]

/-- **The word lengths of the column and the erasure stages**, the bits `b_Z` of the phases, `e_*`. -/
aeL_def wcE (n p : ℕ) : ([n, p, J n]) ↦ [AddrC.WC n p, AddrR.WR n p, Bin.PrmB.bZ n p, estar (L n p)]

/-! ### The integer constants and the source map -/

/-- The integer constants of the block from their natural numbers `z` and the roots `wz`. -/
def zprmC (z : List ℕ) (wz : ℤ × ℤ) : Cnt (List ℤ) := do
  let a2 ← subI (z.getD 2 0) 1
  let a3 ← subI (z.getD 3 0) 1
  let a4 ← subI (z.getD 4 0) 1
  let a6 ← subI wz.1 (z.getD 5 0)
  pure [(z.getD 0 0 : ℤ), (z.getD 1 0 : ℤ), a2, a3, a4, (z.getD 5 0 : ℤ), a6, wz.2, (z.getD 6 0 : ℤ),
    (z.getD 7 0 : ℤ)]

/-- **The numbers of the source map of level `i + 1`**, counted from the numbers `g` of the first stage, `e_*`, the
dimensions, the sizes, the data of the levels and the bases `tn3` of the levels in the chain. -/
def prmCLC (g : List ℕ) (eK : ℕ) (dL sL : List ℕ) (ds : List LvData) (tn3 : List ℕ) (i : ℕ) : Cnt (List ℕ) := do
  let a0 ← prC g i
  let x1 ← mulN i (g.getD 27 0)
  let x2 ← addN x1 16
  let x3 ← mulN (g.getD 29 0) x2
  let x4 ← addN (g.getD 2 0) x3
  let a1 ← addN x4 (g.getD 30 0)
  let y2 ← addN x1 19
  let y3 ← mulN (g.getD 29 0) y2
  let y4 ← addN (g.getD 2 0) y3
  let a2 ← addN y4 (g.getD 30 0)
  let d ← addN (dL.getD i 0) (sL.getD (i + 1) 0)
  let d2 ← mulN d d
  let a3 ← addN d2 d2
  let z1 ← mulN i (g.getD 7 0)
  let z2 ← addN (tn3.getD i 0) z1
  let z3 ← addN (g.getD 16 0) z2
  let a4 ← addN z3 ((ds.getD i dflt).1.getD 42 0)
  pure [a0, a1, a2, a3, a4, d, (ds.getD i dflt).1.getD 12 0, g.getD 7 0, sL.getD (i + 1) 0, eK]

/-- The bases of the levels `i + 1` in the chain. -/
abbrev tn3V : List ℕ :=
  (List.range (J n)).map fun i => AddrS.bL (L n p) (fieldDeg n) (d₀ n) (Bin.PrmB.Wh n p) (Prm.Dτ n p) (s n)
    (Bin.PrmB.Kf n) (Bin.PrmB.eS n p) (J n) (i + 1)

variable {n p i}

theorem prmCLC_val (hi : i < J n) :
    (prmCLC (gls n p) (estar (L n p)) (dLs n) (sLs n) (lvDs n p) (tn3V n p) i).val = GenS.prmCL n p i := by
  simp only [prmCLC, val_bind, val_pure, prC_val]
  simp only [mulN_val, addN_val, lvDs_num n p hi, dLs, sLs,
    getD_map_range _ _ (by omega : i < J n + 2), getD_map_range _ _ (by omega : i + 1 < J n + 3),
    getD_map_range _ _ hi, gls_eq, List.getD_cons_zero, List.getD_cons_succ]
  rw [lvRE_val]
  unfold GenS.prmCL AddrP.dg AddrP.lbase
  simp only [Nat.add_sub_cancel, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq]
  refine ⟨trivial, by ring, by ring, ?_, trivial⟩
  show _ = 2 * ((dimL n i + s n (i + 1)) * (dimL n i + s n (i + 1)))
  ring

theorem zprmC_val (W : ℕ) :
    (zprmC ([2 ^ (AddrC.cP n p W i).eSc, 2 ^ (AddrC.cP n p W i).qQ, (AddrC.cP n p W i).k, (AddrC.cP n p W i).d,
        2 * (AddrC.cP n p W i).D, 2 ^ (AddrC.cP n p W i).bZ, 2 ^ (2 * (AddrC.cP n p W i).bR),
        2 ^ ((AddrC.cP n p W i).qQ - (AddrC.cP n p W i).eM), AddrC.pSel n p i])
      (PhaseC.rootRe (Bin.PrmB.bZ n p) (estar (L n p)), PhaseC.rootIm (Bin.PrmB.bZ n p) (estar (L n p)))).val =
      GenS.zprmCB n p W i := by
  simp only [zprmC, val_bind, val_pure, subI_val, List.getD_cons_zero, List.getD_cons_succ, GenS.zprmCB,
    ColT.zprms]
  push_cast
  rfl

/-! ### The stage -/

/-- **The counted column stage**: its program, its numbers (`W_C`, `n_C`, the output) and the numbers of its source
map (the head, the first input words and the numbers of the levels), from the schedule, the numbers `g` of the first
stage, `e_*`, `W_C`, the data of the levels, the bases `tn3` of the levels in the chain, the roots `wz` of the phases
and the shared tables. -/
def stageCR (n p J d0 : ℕ) (sL dL g : List ℕ) (eK WC : ℕ) (ds : List LvData) (tn3 : List ℕ) (wz : ℤ × ℤ)
    (S : ShR) : Cnt (List XC.XE × List ℕ × (List ℕ × List ℕ × List (List ℕ))) := do
  let nbe ← mapC (fun i => evalLC (aMro n p J d0 sL dL i) colNE) 0 J
  let b0 ← addN (g.getD 3 0) 3
  let iBs ← recC (fun i x => addN x ((nbe.getD i []).getD 0 0)) 0 b0 J
  let ocs ← recC (fun i x => addN x ((nbe.getD i []).getD 1 0)) 0 (iBs.getD J 0) J
  let lps ← mapC (fun i => evalLC (aMro n p J d0 sL dL i ++ [iBs.getD i 0, ocs.getD i 0, WC]) colPE) 0 J
  let lcs ← mapC (fun i => evalLC (aMro n p J d0 sL dL i ++ [iBs.getD i 0, ocs.getD i 0, WC]) colBE) 0 J
  let zs ← mapC (fun i => evalLC (aMro n p J d0 sL dL i ++ [iBs.getD i 0, ocs.getD i 0, WC]) colZE) 0 J
  let lzs ← mapC (fun i => zprmC (zs.getD i []) wz) 0 J
  let tl ← mapC (fun i => (pure ((zs.getD i []).getD 8 0) : Cnt ℕ)) 0 J
  let P ← GenS.progCC J lps lcs lzs [g.getD 3 0, J] tl (fun _ i => S.pw.getD i 0) (tabTC S)
  let ll ← mapC (prmCLC g eK dL sL ds tn3) 0 J
  pure (P, [WC, iBs.getD J 0, ocs.getD J 0], ([g.getD 3 0, g.getD 20 0, g.getD 18 0, g.getD 19 0], iBs.take J, ll))

variable (n p)

theorem nbe_val : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) colNE) 0 (J n)).val =
    (List.range (J n)).map fun i => [AddrC.nB n p i, AddrC.nE n p i] := by
  rw [mapC_val0]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [evalLC_val, aMro_eq n p (by omega), colNE_val]

theorem iBs_val : (recC (fun i x => addN x ((((List.range (J n)).map fun i =>
      [AddrC.nB n p i, AddrC.nE n p i]).getD i []).getD 0 0)) 0 ((gls n p).getD 3 0 + 3) (J n)).val =
    (List.range (J n + 1)).map (AddrC.iB n p) := by
  have h0 : (gls n p).getD 3 0 + 3 = AddrC.iB n p 0 := by
    rw [gls_eq]; rfl
  rw [h0]
  exact recC_val0 _ _ _ fun j hj => by
    simp only [addN_val, getD_map_range _ _ hj, List.getD_cons_zero]
    rfl

theorem ocs_val : (recC (fun i x => addN x ((((List.range (J n)).map fun i =>
      [AddrC.nB n p i, AddrC.nE n p i]).getD i []).getD 1 0)) 0
      (((List.range (J n + 1)).map (AddrC.iB n p)).getD (J n) 0) (J n)).val =
    (List.range (J n + 1)).map (AddrC.oc n p) := by
  have h0 : ((List.range (J n + 1)).map (AddrC.iB n p)).getD (J n) 0 = AddrC.oc n p 0 := by
    rw [getD_map_range _ _ (by omega)]; rfl
  rw [h0]
  exact recC_val0 _ _ _ fun j hj => by
    simp only [addN_val, getD_map_range _ _ hj, List.getD_cons_zero, List.getD_cons_succ]
    rfl

theorem aC_eq {i : ℕ} (hi : i < J n) :
    aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++ [((List.range (J n + 1)).map (AddrC.iB n p)).getD i 0,
      ((List.range (J n + 1)).map (AddrC.oc n p)).getD i 0, AddrC.WC n p] = aC n p i := by
  rw [aMro_eq n p (by omega), getD_map_range _ _ (by omega), getD_map_range _ _ (by omega)]
  rfl

/-- **The counted column stage emits the program of the column stage.** -/
theorem stageCR_val :
    (stageCR n p (J n) (d₀ n) (sLs n) (dLs n) (gls n p) (estar (L n p)) (AddrC.WC n p) (lvDs n p) (tn3V n p)
      (PhaseC.rootRe (Bin.PrmB.bZ n p) (estar (L n p)), PhaseC.rootIm (Bin.PrmB.bZ n p) (estar (L n p)))
      (shVR n p)).val =
    (AddrC.progC n p, [AddrC.WC n p, AddrC.nC n p, AddrC.outC n p],
      (GenS.prmCH n p, GenS.tabCB n p, GenS.tabCL n p)) := by
  have hb0 : ((gls n p).getD 3 0) = AddrC.KMc n p := by rw [gls_eq]; rfl
  have hlp : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++
      [((List.range (J n + 1)).map (AddrC.iB n p)).getD i 0, ((List.range (J n + 1)).map (AddrC.oc n p)).getD i 0,
        AddrC.WC n p]) colPE) 0 (J n)).val = (List.range (J n)).map (GenS.prmCP n p (AddrC.WC n p)) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [evalLC_val, aC_eq n p hi, colPE_val]
  have hlc : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++
      [((List.range (J n + 1)).map (AddrC.iB n p)).getD i 0, ((List.range (J n + 1)).map (AddrC.oc n p)).getD i 0,
        AddrC.WC n p]) colBE) 0 (J n)).val = (List.range (J n)).map (GenS.prmCB n p (AddrC.WC n p)) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [evalLC_val, aC_eq n p hi, colBE_val]
  have hz : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++
      [((List.range (J n + 1)).map (AddrC.iB n p)).getD i 0, ((List.range (J n + 1)).map (AddrC.oc n p)).getD i 0,
        AddrC.WC n p]) colZE) 0 (J n)).val = (List.range (J n)).map fun i => colZE.map (AE.eval (aC n p i)) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [evalLC_val, aC_eq n p hi]
  have hlz : (mapC (fun i => zprmC (((List.range (J n)).map fun i => colZE.map (AE.eval (aC n p i))).getD i [])
      (PhaseC.rootRe (Bin.PrmB.bZ n p) (estar (L n p)), PhaseC.rootIm (Bin.PrmB.bZ n p) (estar (L n p)))) 0
      (J n)).val = (List.range (J n)).map (GenS.zprmCB n p (AddrC.WC n p)) := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [getD_map_range _ _ hi, colZE_val]
    exact zprmC_val _
  have htl : (mapC (fun i => (pure ((((List.range (J n)).map fun i => colZE.map (AE.eval (aC n p i))).getD i
      []).getD 8 0) : Cnt ℕ)) 0 (J n)).val = GenS.tabCF n p := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [val_pure, getD_map_range _ _ hi, colZE_val]
    rfl
  have hll : (mapC (prmCLC (gls n p) (estar (L n p)) (dLs n) (sLs n) (lvDs n p) (tn3V n p)) 0 (J n)).val =
      GenS.tabCL n p := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact prmCLC_val hi
  simp only [stageCR, val_bind, val_pure, nbe_val, addN_val, iBs_val, ocs_val, hlp, hlc, hz, hlz, htl, hll]
  have hprog := GenS.progCC_val (n := n) (p := p) (tzP := fun _ i => (shVR n p).pw.getD i 0)
    (tabs := tabTC (shVR n p)) (fun j hj => pw_get n p (by unfold PW AddrC.eScC at *; omega))
    (fun i => colTabs_ok n p _ i)
  have hf : [(gls n p).getD 3 0, J n] = GenS.prmCF n p := by rw [hb0]; rfl
  rw [hf, hprog, getD_map_range _ _ (by omega), getD_map_range _ _ (by omega), ← List.map_take, List.take_range,
    Nat.min_eq_left (by omega), gls_eq]
  rfl

end PrmC

end Gen

end LinearQuerySynthesis
