/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenParG

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the erasure stage

* `rdE`: the rows `tt j`, the words `nRd j` and the offset `oD j 0` of round `j` of the decoder of level `i + 1`;
  their prefix sums are the bases `oRd j` of the rounds;
* `rowNE`: the number of entries of level `i + 1` (with the base of the final block of its decoder as an atom);
  their prefix sums are the first entries `oc i`;
* `rowPE`, `rowBE`, `rowDE`: the numbers of the words, of the row-word block and of the decoder of level `i + 1`;
* the tables of the decoders: the exponents `eu`, their powers, the bits `bn`, `rt`, `ca`, `cm` of the field
  elements (counted in `𝔽_{2^m}` from the modulus);
* **`stageRR`**, **`stageRR_val`**: the counted program of the erasure stage, its numbers and the numbers of its
  source map.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p i : ℕ)

/-! ### The numbers -/

/-- The decoder of level `i + 1` at word size `0`. -/
abbrev dP0 : DecC.DPar := AddrR.dP n p 0 i

/-- The base of the final block of the decoder of level `i + 1`, relative to the first round. -/
abbrev oRdL : ℕ := (dP0 n p i).oRd ((dP0 n p i).L + 1)

/-- The same at the word size of the stage. -/
abbrev oRdLW : ℕ := (AddrR.dP n p (AddrR.WR n p) i).oRd ((AddrR.dP n p (AddrR.WR n p) i).L + 1)

/-- **The rows, the words and the offset of the multiplicities of round `j`.** -/
aeL_def rdE (n p i j : ℕ) : (aMr n p i ++ [j]) ↦
  [(dP0 n p i).tt j, (dP0 n p i).nRd j, (dP0 n p i).oD j 0]

/-- **The number of entries of level `i + 1`.** -/
aeL_def rowNE (n p i : ℕ) : (aMr n p i ++ [oRdL n p i]) ↦ [AddrR.nE n p i]

/-- The atoms of the numbers of level `i + 1` of the erasure stage. -/
def aRw : List ℕ := aMr n p i ++ [AddrR.oc n p i, AddrR.WR n p, oRdL n p i, oRdLW n p i]

/-- **The numbers of the words of level `i + 1`.** -/
aeL_def rowPE (n p i : ℕ) : (aRw n p i) ↦ GenS.prmRP n p (AddrR.WR n p) i

/-- **The numbers of the row-word block of level `i + 1`.** -/
aeL_def rowBE (n p i : ℕ) : (aRw n p i) ↦ GenS.prmRB n p (AddrR.WR n p) i

/-- **The numbers of the decoder of level `i + 1`**, and the position of its selection word. -/
aeL_def rowDE (n p i : ℕ) : (aRw n p i) ↦
  [AddrR.WR n p - 1, s n (i + 1), L n p, fieldDeg n, estar (L n p), AddrR.iB n p i + 4, AddrR.oDe n p i,
    L n p * fieldDeg n, (AddrR.dP n p (AddrR.WR n p) i).oR0 (AddrR.oDe n p i),
    (AddrR.dP n p (AddrR.WR n p) i).oFi (AddrR.oDe n p i), AddrR.pSel n p i]

/-- **The global numbers of the erasure stage.** -/
aeL_def rgE (n p : ℕ) : ([n, p, J n]) ↦
  [AddrR.WR n p, AddrR.tD n p, AddrR.nIn n p, AddrR.nB n p, AddrR.KMr n p]

/-! ### The decoders -/

theorem oRd_W (W W' : ℕ) : ∀ j, (AddrR.dP n p W i).oRd j = (AddrR.dP n p W' i).oRd j
  | 0 => rfl
  | j + 1 => by rw [DecC.DPar.oRd, DecC.DPar.oRd, oRd_W W W' j]; rfl

theorem oD_eq (D : DecC.DPar) (j b : ℕ) : D.oD j b = b + D.oD j 0 := by
  simp only [DecC.DPar.oD, DecC.DPar.oH, DecC.DPar.oZ, DecC.DPar.oE2, DecC.DPar.oFn, DecC.DPar.oT, DecC.DPar.oCl]
  omega

/-- The exponents `eu L (u + 1)`, `u < L`, counted. -/
def euLC (L : ℕ) : Cnt (List ℕ) := mapC (fun u => do
    let u1 ← addN u 1
    let q ← divN L u1
    let e ← sizeC q
    let e1 ← subN e 1
    addN e1 1) 0 L

theorem euLC_val (L : ℕ) : (euLC L).val = (List.range L).map fun u => eu L (u + 1) := by
  rw [euLC, mapC_val0]
  refine List.map_congr_left fun u _ => ?_
  simp only [val_bind, addN_val, divN_val, sizeC_val, subN_val, eu, GenS.FieldC.log2_eq_size_sub_one,
    Nat.add_comm _ 1]

/-- A table of counted natural numbers, as integers. -/
def tabC (f : ℕ → Cnt ℕ) (k : ℕ) : Cnt (List ℤ) := mapC (fun x => do
    let y ← f x
    pure (y : ℤ)) 0 k

theorem tabC_get {f : ℕ → Cnt ℕ} {k x : ℕ} (hx : x < k) : (tabC f k).val.getD x 0 = ((f x).val : ℤ) := by
  rw [tabC, mapC_val0, getD_map_range _ _ hx]
  simp only [val_bind, val_pure]

/-- The numbers of the rounds of a decoder: the rows, the words and the offsets, then the bases of the rounds. -/
def rdsC (a : List ℕ) (L : ℕ) : Cnt (List (List ℕ) × List ℕ) := do
  let rd ← mapC (fun j => evalLC (a ++ [j]) rdE) 0 (L + 1)
  let oR ← recC (fun j x => addN x ((rd.getD j []).getD 1 0)) 0 0 (L + 1)
  pure (rd, oR)

variable {n p i}

theorem rdsC_val (hi : i ≤ J n) : (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).val =
    ((List.range (L n p + 1)).map fun j => [(dP0 n p i).tt j, (dP0 n p i).nRd j, (dP0 n p i).oD j 0],
      (List.range (L n p + 2)).map (dP0 n p i).oRd) := by
  have hrd : (mapC (fun j => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++ [j]) rdE) 0 (L n p + 1)).val =
      (List.range (L n p + 1)).map fun j => [(dP0 n p i).tt j, (dP0 n p i).nRd j, (dP0 n p i).oD j 0] := by
    rw [mapC_val0]
    refine List.map_congr_left fun j _ => ?_
    rw [evalLC_val, aMro_eq n p hi, rdE_val]
  simp only [rdsC, val_bind, val_pure, hrd]
  congr 1
  have h0 : (0 : ℕ) = (dP0 n p i).oRd 0 := rfl
  rw [h0]
  exact recC_val0 _ _ _ fun j hj => by
    simp only [addN_val, getD_map_range _ _ hj, List.getD_cons_zero, List.getD_cons_succ]
    rfl

theorem idx2 {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  calc a * B + b < a * B + B := by omega
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right _ ha

/-- The data of a level of the erasure stage: the numbers of the words, of the row-word block and of the decoder,
the tables of the decoder and the position of the selection word. -/
structure RowLv where
  lp : List ℕ
  lr : List ℕ
  ld : List ℕ
  tz : List (List ℤ)
  tn : List (List ℕ)
  sel : ℕ

/-- **The data of a level of the erasure stage**, counted from its atoms `a`, its first entry `oc`, the word size
`W`, its rounds (`rd`, `oR`), `L`, `m`, the field (`fM`, `fS`, `fP`) and the shared tables. -/
def rowLvC (a : List ℕ) (oc W : ℕ) (rd : List (List ℕ)) (oR : List ℕ) (L m fM fS fP : ℕ) (pw peu rt : List ℤ)
    (eus : List ℕ) : Cnt RowLv := do
  let ax := a ++ [oc, W, oR.getD (L + 1) 0, oR.getD (L + 1) 0]
  let lp ← evalLC ax rowPE
  let lr ← evalLC ax rowBE
  let dd ← evalLC ax rowDE
  let k1 ← mulN L m
  let k2 ← mulN k1 (dd.getD 1 0)
  let bn ← tabC (GenS.FieldC.bnC fM fS fP (dd.getD 1 0) m) k2
  let s1 ← addN (dd.getD 1 0) 1
  let k3 ← mulN (dd.getD 1 0) s1
  let k4 ← mulN k3 m
  let ca ← tabC (GenS.FieldC.caC fM fS fP (dd.getD 1 0) m) k4
  let k5 ← mulN k4 m
  let cm ← tabC (GenS.FieldC.cmC fM fS fP (dd.getD 1 0) m) k5
  let p0 ← addN (dd.getD 6 0) (dd.getD 7 0)
  let pds ← mapC (fun j => do
    let x ← addN (dd.getD 8 0) (oR.getD j 0)
    addN x ((rd.getD j []).getD 2 0)) 0 (L + 1)
  let tts ← mapC (fun j => (pure ((rd.getD j []).getD 0 0) : Cnt ℕ)) 0 (L + 1)
  pure ⟨lp, lr, dd.take 10, [pw, peu, bn, rt, ca, cm], [eus, oR, tts, p0 :: pds], dd.getD 10 0⟩

variable (n p)

/-- The powers of the exponents. -/
abbrev peuV : List ℤ := (List.range (L n p)).map fun u => ((2 ^ eu (L n p) (u + 1) : ℕ) : ℤ)

/-- The table `rt` of the field. -/
abbrev rtV : List ℤ := (tabC (GenS.FieldC.rtC (GenS.FieldC.fM n) (GenS.FieldC.fS n) (GenS.FieldC.fP n) (fieldDeg n))
  (fieldDeg n * fieldDeg n * fieldDeg n)).val

/-- The exponents. -/
abbrev eusV : List ℕ := (List.range (L n p)).map fun u => eu (L n p) (u + 1)

variable {n p}

theorem rowLvC_val (hi : i < J n) :
    let r := (rowLvC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (AddrR.oc n p i) (AddrR.WR n p)
      (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).val.1
      (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).val.2 (L n p) (fieldDeg n) (GenS.FieldC.fM n)
      (GenS.FieldC.fS n) (GenS.FieldC.fP n) (shVR n p).pw (peuV n p) (rtV n) (eusV n p)).val
    r.lp = GenS.prmRP n p (AddrR.WR n p) i ∧ r.lr = GenS.prmRB n p (AddrR.WR n p) i ∧
      r.sel = AddrR.pSel n p i ∧
      GenS.DecT.DecOK (AddrR.dP n p (AddrR.WR n p) i) (AddrR.iB n p i + 4) (AddrR.oDe n p i)
        (GenS.envDL r.ld r.tz r.tn) := by
  intro r
  have hax : aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++ [AddrR.oc n p i, AddrR.WR n p,
      ((List.range (L n p + 2)).map (dP0 n p i).oRd).getD (L n p + 1) 0,
      ((List.range (L n p + 2)).map (dP0 n p i).oRd).getD (L n p + 1) 0] = aRw n p i := by
    rw [aMro_eq n p (by omega), getD_map_range _ _ (by omega), aRw, oRdLW, oRd_W n p i (AddrR.WR n p) 0]
    rfl
  simp only [r, rowLvC, rdsC_val (le_of_lt hi), val_bind, val_pure, evalLC_val, hax, rowPE_val, rowBE_val,
    rowDE_val, mulN_val, addN_val, List.getD_cons_zero, List.getD_cons_succ]
  refine ⟨by trivial, by trivial, by trivial, ?_⟩
  have hs1 : ∀ {x : ℕ}, x < s n (i + 1) → 0 < s n (i + 1) := fun h => by omega
  exact
    { w1 := rfl, s := rfl, L := rfl, m := rfl, es := rfl, epg := rfl, eo := rfl, nW := rfl, oR0 := rfl,
      oFi := rfl
      pw := fun j (hj : j ≤ L n p + estar (L n p) + 1) => by
        show (shVR n p).pw.getD j 0 = 2 ^ j
        exact pw_get n p (by unfold PW; omega)
      peu := fun u (hu : u < L n p) => by
        show (peuV n p).getD u 0 = 2 ^ eu (L n p) (u + 1)
        rw [peuV, getD_map_range _ _ hu]
        push_cast; rfl
      bn := fun u (hu : u < L n p) h (hh : h < fieldDeg n) j (hj : j < s n (i + 1)) => by
        show (tabC (GenS.FieldC.bnC (GenS.FieldC.fM n) (GenS.FieldC.fS n) (GenS.FieldC.fP n) (s n (i + 1))
          (fieldDeg n)) (L n p * fieldDeg n * s n (i + 1))).val.getD
            ((u * fieldDeg n + h) * s n (i + 1) + j) 0 = _
        rw [tabC_get (idx2 (idx2 hu hh) hj)]
        exact GenS.FieldC.bnC_val (hs1 hj) (by omega) hh hj
      rt := fun u (hu : u < fieldDeg n) v (hv : v < fieldDeg n) h (hh : h < fieldDeg n) => by
        show (rtV n).getD ((u * fieldDeg n + v) * fieldDeg n + h) 0 = _
        rw [rtV, tabC_get (idx2 (idx2 hu hv) hh)]
        exact GenS.FieldC.rtC_val (by omega) hh hv
      ca := fun j (hj : j < s n (i + 1)) k (hk : k < s n (i + 1) + 1) h (hh : h < fieldDeg n) => by
        show (tabC (GenS.FieldC.caC (GenS.FieldC.fM n) (GenS.FieldC.fS n) (GenS.FieldC.fP n) (s n (i + 1))
          (fieldDeg n)) (s n (i + 1) * (s n (i + 1) + 1) * fieldDeg n)).val.getD
            ((j * (s n (i + 1) + 1) + k) * fieldDeg n + h) 0 = _
        rw [tabC_get (idx2 (idx2 hj hk) hh)]
        exact GenS.FieldC.caC_val (by omega) hh hk
      cm := fun j (hj : j < s n (i + 1)) b (hb : b < s n (i + 1) + 1) v (hv : v < fieldDeg n) h
          (hh : h < fieldDeg n) => by
        show (tabC (GenS.FieldC.cmC (GenS.FieldC.fM n) (GenS.FieldC.fS n) (GenS.FieldC.fP n) (s n (i + 1))
          (fieldDeg n)) (s n (i + 1) * (s n (i + 1) + 1) * fieldDeg n * fieldDeg n)).val.getD
            (((j * (s n (i + 1) + 1) + b) * fieldDeg n + v) * fieldDeg n + h) 0 = _
        rw [tabC_get (idx2 (idx2 (idx2 hj hb) hv) hh)]
        exact GenS.FieldC.cmC_val (by omega) hh hv hb
      eu := fun u (hu : u < L n p) => by
        show (eusV n p).getD u 0 = _
        rw [eusV, getD_map_range _ _ hu]
        rfl
      oRd := fun j (hj : j ≤ L n p + 1) => by
        show ((List.range (L n p + 2)).map (dP0 n p i).oRd).getD j 0 = _
        rw [getD_map_range _ _ (by omega), oRd_W n p i 0 (AddrR.WR n p)]
      tt := fun j (hj : j ≤ L n p) => by
        show (mapC (fun j => (pure (((List.map (fun j => [(dP0 n p i).tt j, (dP0 n p i).nRd j,
          (dP0 n p i).oD j 0]) (List.range (L n p + 1))).getD j []).getD 0 0) : Cnt ℕ)) 0 (L n p + 1)).val.getD
            j 0 = _
        rw [mapC_val0, getD_map_range _ _ (by omega), val_pure, getD_map_range _ _ (by omega)]
        rfl
      pdR := fun j (hj : j ≤ L n p + 1) => by
        show List.getD (_ :: (mapC _ 0 (L n p + 1)).val) j 0 = _
        rcases j with _ | j
        · rfl
        · have hj' : j < L n p + 1 := by omega
          rw [List.getD_cons_succ, mapC_val0, getD_map_range _ _ hj']
          simp only [val_bind, addN_val, getD_map_range _ _ hj', getD_map_range _ _ (by omega : j < L n p + 2),
            List.getD_cons_zero, List.getD_cons_succ]
          rw [DecC.DPar.pdR, oD_eq _ j (_ + _), oRd_W n p i 0 (AddrR.WR n p)]
          rfl }

/-! ### The stage -/

/-- **The counted erasure stage**: its program, its numbers (`W_R`, `n_R`, the output) and the numbers of its source
map, from the schedule, the numbers `g` of the first stage, the global numbers `rg` of the stage, `L`, `m`, the field
(`fM`, `fS`, `fP`) and the shared tables. -/
def stageRR (n p J d0 : ℕ) (sL dL g rg : List ℕ) (L m fM fS fP : ℕ) (S : ShR) :
    Cnt (List XC.XE × List ℕ × List ℕ) := do
  let eus ← euLC L
  let peu ← mapC (fun u => do
    let x ← pw2C (eus.getD u 0)
    pure (x : ℤ)) 0 L
  let m2 ← mulN m m
  let m3 ← mulN m2 m
  let rt ← tabC (GenS.FieldC.rtC fM fS fP m) m3
  let mg ← mgLC (rg.getD 1 0) L
  let tb ← pw2C (rg.getD 1 0)
  let rds ← mapC (fun i => rdsC (aMro n p J d0 sL dL i) L) 0 J
  let nes ← mapC (fun i => evalLC (aMro n p J d0 sL dL i ++ [((rds.getD i ([], [])).2).getD (L + 1) 0])
    rowNE) 0 J
  let ocs ← recC (fun i x => addN x ((nes.getD i []).getD 0 0)) 0 (rg.getD 2 0) J
  let lvs ← mapC (fun i => rowLvC (aMro n p J d0 sL dL i) (ocs.getD i 0) (rg.getD 0 0) (rds.getD i ([], [])).1
    (rds.getD i ([], [])).2 L m fM fS fP S.pw peu rt eus) 0 J
  let mgs ← repC J mg
  let tbs ← repC J tb
  let P ← GenS.progRC J (lvs.map RowLv.lp) (lvs.map RowLv.ld) (lvs.map RowLv.tz) (lvs.map RowLv.tn)
    (lvs.map RowLv.lr) mgs tbs [g.getD 3 0, J] (lvs.map RowLv.sel) (fun _ i => S.pw.getD i 0) (tabRC S)
  let Lm ← mulN L m
  pure (P, [rg.getD 0 0, rg.getD 2 0, ocs.getD J 0],
    [g.getD 3 0, g.getD 20 0, g.getD 18 0, g.getD 19 0, rg.getD 3 0, g.getD 2 0, g.getD 1 0, Lm, L, m])

variable (n p)

/-- The global numbers of the erasure stage. -/
abbrev rgs : List ℕ := rgE.map (AE.eval [n, p, J n])

theorem ocsR_val : (recC (fun i x => addN x ((((List.range (J n)).map fun i => [AddrR.nE n p i]).getD i
      []).getD 0 0)) 0 (AddrR.nIn n p) (J n)).val = (List.range (J n + 1)).map (AddrR.oc n p) := by
  have h0 : AddrR.nIn n p = AddrR.oc n p 0 := rfl
  rw [h0]
  exact recC_val0 _ _ _ fun j hj => by
    simp only [addN_val, getD_map_range _ _ hj, List.getD_cons_zero]
    rfl

/-- **The counted erasure stage emits the program of the erasure stage.** -/
theorem stageRR_val :
    (stageRR n p (J n) (d₀ n) (sLs n) (dLs n) (gls n p) (rgs n p) (L n p) (fieldDeg n) (GenS.FieldC.fM n)
      (GenS.FieldC.fS n) (GenS.FieldC.fP n) (shVR n p)).val =
    (AddrR.progR n p, [AddrR.WR n p, AddrR.nIn n p, AddrR.outR n p], GenS.prmRS n p) := by
  have hrg : rgs n p = [AddrR.WR n p, AddrR.tD n p, AddrR.nIn n p, AddrR.nB n p, AddrR.KMr n p] := rgE_val n p
  have hpeu : (mapC (fun u => do
      let x ← pw2C ((eusV n p).getD u 0)
      pure (x : ℤ)) 0 (L n p)).val = peuV n p := by
    rw [mapC_val0]
    refine List.map_congr_left fun u hu => ?_
    rw [List.mem_range] at hu
    simp only [val_bind, val_pure, pw2C_val, eusV, getD_map_range _ _ hu]
  have hnes : (mapC (fun i => evalLC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i ++
      [(((mapC (fun i => rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)) 0 (J n)).val.getD i
        ([], [])).2).getD (L n p + 1) 0]) rowNE) 0 (J n)).val = (List.range (J n)).map fun i => [AddrR.nE n p i] := by
    rw [mapC_val0]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [mapC_val0, getD_map_range _ _ hi, rdsC_val (le_of_lt hi), evalLC_val, aMro_eq n p (by omega),
      getD_map_range _ _ (by omega)]
    exact rowNE_val n p i
  set lvsV := (List.range (J n)).map fun i => (rowLvC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (AddrR.oc n p i)
    (AddrR.WR n p) (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).val.1
    (rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)).val.2 (L n p) (fieldDeg n) (GenS.FieldC.fM n)
    (GenS.FieldC.fS n) (GenS.FieldC.fP n) (shVR n p).pw (peuV n p) (rtV n) (eusV n p)).val with hlvsV
  have hlvs : (mapC (fun i => rowLvC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i)
      (((List.range (J n + 1)).map (AddrR.oc n p)).getD i 0) (AddrR.WR n p)
      ((mapC (fun i => rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)) 0 (J n)).val.getD i ([], [])).1
      ((mapC (fun i => rdsC (aMro n p (J n) (d₀ n) (sLs n) (dLs n) i) (L n p)) 0 (J n)).val.getD i ([], [])).2
      (L n p) (fieldDeg n) (GenS.FieldC.fM n) (GenS.FieldC.fS n) (GenS.FieldC.fP n) (shVR n p).pw (peuV n p)
      (rtV n) (eusV n p)) 0 (J n)).val = lvsV := by
    rw [mapC_val0, hlvsV]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [getD_map_range _ _ (by omega), mapC_val0, getD_map_range _ _ hi]
  have hlp : lvsV.map RowLv.lp = (List.range (J n)).map (GenS.prmRP n p (AddrR.WR n p)) := by
    rw [hlvsV, List.map_map]
    exact List.map_congr_left fun i hi => (rowLvC_val (List.mem_range.1 hi)).1
  have hlr : lvsV.map RowLv.lr = (List.range (J n)).map (GenS.prmRB n p (AddrR.WR n p)) := by
    rw [hlvsV, List.map_map]
    exact List.map_congr_left fun i hi => (rowLvC_val (List.mem_range.1 hi)).2.1
  have hsel : lvsV.map RowLv.sel = GenS.tabRF n p := by
    rw [hlvsV, List.map_map]
    exact List.map_congr_left fun i hi => (rowLvC_val (List.mem_range.1 hi)).2.2.1
  have hD : ∀ i < J n, GenS.DecT.DecOK (AddrR.dP n p (AddrR.WR n p) i) (AddrR.iB n p i + 4) (AddrR.oDe n p i)
      (GenS.envDL ((lvsV.map RowLv.ld).getD i []) ((lvsV.map RowLv.tz).getD i [])
        ((lvsV.map RowLv.tn).getD i [])) := by
    intro i hi
    rw [hlvsV, List.map_map, List.map_map, List.map_map, getD_map_range _ _ hi, getD_map_range _ _ hi,
      getD_map_range _ _ hi]
    exact (rowLvC_val hi).2.2.2
  have hmg : List.replicate (J n) ((List.range (L n p)).map fun j => RowT.mg (AddrR.tD n p) (j + 1)) =
      (List.range (J n)).map fun i => RowT.mgL (AddrR.rP n p (AddrR.WR n p) i) := by
    rw [show (fun i => RowT.mgL (AddrR.rP n p (AddrR.WR n p) i)) =
      fun _ => (List.range (L n p)).map fun j => RowT.mg (AddrR.tD n p) (j + 1) from rfl, List.map_const',
      List.length_range]
  have htb : List.replicate (J n) (2 ^ AddrR.tD n p) =
      (List.range (J n)).map fun i => 2 ^ (AddrR.rP n p (AddrR.WR n p) i).tD := by
    rw [show (fun i => 2 ^ (AddrR.rP n p (AddrR.WR n p) i).tD) = fun _ => 2 ^ AddrR.tD n p from rfl,
      List.map_const', List.length_range]
  have hf : [(gls n p).getD 3 0, J n] = GenS.prmRF n p := by rw [gls_eq]; rfl
  have hprog := GenS.progRC_val (n := n) (p := p) (tzP := fun _ i => (shVR n p).pw.getD i 0)
    (tabs := tabRC (shVR n p)) (fun j hj => pw_get n p (by unfold PW; omega)) hD (fun i => rowTabs_ok n p _ i)
  simp only [stageRR, val_bind, val_pure, euLC_val, hpeu, mulN_val, hnes, ocsR_val, hlvs, repC_val, mgLC_val,
    pw2C_val, hrg, List.getD_cons_zero, List.getD_cons_succ]
  rw [hlp, hlr, hsel, hmg, htb, hf, hprog, getD_map_range _ _ (by omega), gls_eq]
  rfl

end PrmC

end Gen

end LinearQuerySynthesis
