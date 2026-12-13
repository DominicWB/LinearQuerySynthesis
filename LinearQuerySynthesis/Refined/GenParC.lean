/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenParB
import LinearQuerySynthesis.Gen.ParamCost

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the numbers of a level of the chain

The numbers of level `i + 1` of the chain of the first stage (the selection, the adapters, the phases,
the feedback update, the Cholesky solve, the offsets and the adapter below the level) as one list of
expressions `lvRE` over the atoms `aM n p i` of the equal-register generator, so that their counted
evaluation is charged by the static bounds of that generator.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined Refined.CholE

variable (n p i : ℕ)

/-- **The atoms of the numbers of a level**: `aM n p i` with the prime and the number of register values
of the equal-register construction replaced by `0` (the numbers of the refined construction do not use them). -/
def aMr : List ℕ := [n, p, J n, 0, d₀ n, i, dimL n i, s n (i + 1), dimL n (i + 1), s n (i + 2), 0]

/-- The length of the program of level `i + 1`. -/
def lvLen : ℕ :=
  let k := dimL n i
  let s' := s n (i + 1)
  let K := estar (L n p)
  let nZ := 1 + L n p * fieldDeg n
  (SelC.oO k s' + 2 * ((k + s') * (k + s')) - StageC.nW k s') + StageC.nIn0 k s' nZ +
    (PhaseC.nPh s' K + ChildC.nI k s' + (ChildC.oF k s' + 2 * (k * k) - ChildC.nI k s'))

/-- **The numbers of level `i + 1`.** -/
aeL_def lvRE (n p i : ℕ) : (aMr n p i) ↦
  (let k := dimL n i
   let s' := s n (i + 1)
   let t := Prm.Dτ n p + 5 * (i + 1)
   let K := estar (L n p)
   let q := Exec.phaseBits s' K t
   let f := cholBits k s' t
   let b := Exec.stepBits k s' t
   let W := Bin.PrmB.Wh n p
   let e := Bin.PrmB.eS n p (i + 1)
   let bs := Exec.onePassSelBits (k + s')
   let bm := Exec.onePassMeshBits (k + s') s'
   let nZ := 1 + L n p * fieldDeg n
   [k, s', e, bs, W - 1, SelC.selB k s', SelC.oY k s', SelC.oR0 k s', SelC.oS k s', SelC.SS s',
    SelC.oC k s', SelC.oI k s',
    StageC.nW k s', nZ, SelC.oO k s',
    nZ, s', K, 2 * q,
    k, s', nZ, K, StageC.nW k s',
    k, s', e + q, e, e + q + f, ChildC.oP k s', ChildC.oC k s', ChildC.oG k s', ChildC.oZ k s',
    ChildC.oF k s', CholC.nIn s' k, CholC.bc s',
    s', k, W - 1, CholC.nIn s' k, CholC.bc s',
    StageC.oA k s' nZ K, LevelC.oB k s' nZ,
    ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) i, i * nZ, ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) (i + 1),
    2 ^ bs, 16 * 2 ^ bm, 2 ^ (2 * bm + 2 * (bs + 3) + 7), 2 ^ (bm + 8), 16 * 2 ^ (bm + 2 * (bs + 3)),
    2 ^ K, 2 ^ q, 2 ^ f, 2 ^ (q + f), 2 ^ b, q, lvLen n p i])

theorem lvRE_ops : opsL lvRE ≤ 1100 := by decide
theorem lvRE_wf : wfL 1 caM lvRE = true := by decide
theorem lvRE_mx : mxL caM lvRE ≤ 400 := by decide

theorem meets_zero (T : ℕ) (x : SB) : Meets T 0 x := ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩

theorem atomsMr {i : ℕ} (hi : i ≤ J n) : AtomsOK (Tb n p) (aMr n p i) caM := by
  obtain ⟨hn, hJ, -⟩ := Tb_facts n p
  have hp : p ≤ Tb n p := by unfold Tb; omega
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (meets_T hp) (atomsOK_cons (meets_T (by omega)) ?_))
  refine atomsOK_cons (meets_zero _ _) (atomsOK_cons (meets_255 (by have := d0_lt n; omega)) ?_)
  refine atomsOK_cons (meets_T (by omega)) (atomsOK_cons (dimL_meets n p (by omega)) ?_)
  refine atomsOK_cons (s_meets n p _) (atomsOK_cons (dimL_meets n p (by omega)) ?_)
  exact atomsOK_cons (s_meets n p _) (atomsOK_cons (meets_zero _ _) atomsOK_nil)

/-- The atoms of level `i` from the schedule. -/
def aMro (J d0 : ℕ) (sL dL : List ℕ) (i : ℕ) : List ℕ :=
  [n, p, J, 0, d0, i, dL.getD i 0, sL.getD (i + 1) 0, dL.getD (i + 1) 0, sL.getD (i + 2) 0, 0]

theorem aMro_eq {i : ℕ} (hi : i ≤ J n) : aMro n p (J n) (d₀ n) (sLs n) (dLs n) i = aMr n p i := by
  simp only [aMro, aMr, sLs, dLs, getD_map_range _ _ (show i < J n + 2 by omega),
    getD_map_range _ _ (show i + 1 < J n + 3 by omega), getD_map_range _ _ (show i + 1 < J n + 2 by omega),
    getD_map_range _ _ (show i + 2 < J n + 3 by omega)]

/-- **The counted numbers of level `i + 1`.** -/
def lvNumsC (J d0 : ℕ) (sL dL : List ℕ) (i : ℕ) : Cnt (List ℕ) := evalLC (aMro n p J d0 sL dL i) lvRE

theorem lvNumsC_val {i : ℕ} (hi : i ≤ J n) :
    (lvNumsC n p (J n) (d₀ n) (sLs n) (dLs n) i).val = lvRE.map (AE.eval (aMr n p i)) := by
  rw [lvNumsC, evalLC_val, aMro_eq n p hi]

theorem lvNumsC_cost_le {i : ℕ} (hi : i ≤ J n) :
    (lvNumsC n p (J n) (d₀ n) (sLs n) (dLs n) i).cost ≤ 1100 * opC (400 * Tb n p + 2) := by
  rw [lvNumsC, aMro_eq n p hi]
  have h := evalLC_cost_le (by have := Tb_ge n p; omega) (atomsMr n p hi) (D := 1) (K := 400) (by decide)
    lvRE lvRE_wf lvRE_mx
  rw [pow_one] at h
  exact h.trans (Nat.mul_le_mul_right _ lvRE_ops)

/-! ### The phase roots of a level -/

/-- **The numerators of the half-angle root** at `b` bits. -/
def rootNumC (b K : ℕ) : Cnt (ℤ × ℤ) := do
  let r ← Exec.rootQC b K
  let x ← numQC b r.re
  let y ← numQC b r.im
  pure (x, y)

theorem rootNumC_val (b K : ℕ) : (rootNumC b K).val = (PhaseC.rootRe b K, PhaseC.rootIm b K) := by
  simp only [rootNumC, val_bind, val_pure, Exec.rootQC_val]
  rw [numQC_val (Exec.rootQ_den b K).1, numQC_val (Exec.rootQ_den b K).2]
  rfl

/-! ### The environments of a level -/

/-- **The environments of level `i + 1`**, from its numbers `l`, its roots `wr, wi` and its code
coefficients `cf`. -/
def lvEnvsOf (l : List ℕ) (wr wi : ℤ) (cf : List ℕ) : GenS.LvT.LvEnvs :=
  let g : ℕ → ℕ := fun j => l.getD j 0
  let z : ℕ → ℤ := fun j => (l.getD j 0 : ℤ)
  { Esel := GenS.envLZ [g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10, g 11]
      [z 46, z 47, z 48, z 49, z 50] fun _ _ => 0
    Elad := GenS.envLZ [g 12, g 13, g 14] [] fun _ _ => 0
    st :=
      { Eph := GenS.envLZ [g 15, g 16, g 17, g 18] [z 51, z 52, wr - z 52, wi]
          fun _ j => ((cf.getD j 0 : ℕ) : ℤ)
        Ead := GenS.envLZ [g 19, g 20, g 21, g 22, g 23] [] fun _ _ => 0
        Ech := GenS.envLZ [g 24, g 25, g 26, g 27, g 28, g 29, g 30, g 31, g 32, g 33, g 34, g 35]
          [z 53, z 54, z 55] fun _ _ => 0
        Ecl := GenS.envLZ [g 36, g 37, g 38, g 39, g 40] [z 53] fun _ _ => 0
        nW := g 12
        oA := g 41
        oG := g 31 }
    nZ := g 13
    oB := g 42 }

/-- **The environments of level `i + 1` hold its numbers.** -/
theorem lvEnvsOf_ok {i : ℕ} {cf : List ℕ}
    (hcf : ∀ j < s n (i + 1), ∀ t < 1 + L n p * fieldDeg n,
      cf.getD (j * (1 + L n p * fieldDeg n) + t) 0 =
        PhaseC.codeCoef (L := L n p) (Bin.PrmB.Kf n (s n (i + 1))) j t) :
    let k := dimL n i
    let s' := s n (i + 1)
    let t := Prm.Dτ n p + 5 * (i + 1)
    let K := estar (L n p)
    let q := Exec.phaseBits s' K t
    GenS.LvT.LvOK k s' (1 + L n p * fieldDeg n) (Bin.PrmB.eS n p (i + 1)) (Exec.onePassSelBits (k + s'))
      (Exec.onePassMeshBits (k + s') s') (Bin.PrmB.Wh n p) (SelC.selB k s') K q
      (PhaseC.codeCoef (L := L n p) (Bin.PrmB.Kf n s')) (PhaseC.rootRe q K) (PhaseC.rootIm q K)
      (cholBits k s' t) (Exec.stepBits k s' t) (Bin.PrmB.Wh n p)
      (lvEnvsOf (lvRE.map (AE.eval (aMr n p i))) (PhaseC.rootRe q K) (PhaseC.rootIm q K) cf) := by
  intro k s' t K q
  rw [lvRE_val]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩,
      rfl, rfl, rfl⟩, rfl, rfl⟩
  all_goals first
    | (intro j hj t' ht; show ((cf.getD (j * (1 + L n p * fieldDeg n) + t') 0 : ℕ) : ℤ) = _; rw [hcf j hj t' ht])
    | rfl

/-- **The counted level is the program of level `i + 1`.** -/
theorem lvC_PL {i : ℕ} {cf : List ℕ}
    (hcf : ∀ j < s n (i + 1), ∀ t < 1 + L n p * fieldDeg n,
      cf.getD (j * (1 + L n p * fieldDeg n) + t) 0 =
        PhaseC.codeCoef (L := L n p) (Bin.PrmB.Kf n (s n (i + 1))) j t) (c : ℕ) :
    (GenS.LvT.lvC (lvEnvsOf (lvRE.map (AE.eval (aMr n p i)))
        (PhaseC.rootRe (Exec.phaseBits (s n (i + 1)) (estar (L n p)) (Prm.Dτ n p + 5 * (i + 1))) (estar (L n p)))
        (PhaseC.rootIm (Exec.phaseBits (s n (i + 1)) (estar (L n p)) (Prm.Dτ n p + 5 * (i + 1))) (estar (L n p)))
        cf) c).val =
      (ChainC.PL (L n p) (fieldDeg n) (d₀ n) (Bin.PrmB.Wh n p) (Prm.Dτ n p) (s n) (Bin.PrmB.Kf n)
        (Bin.PrmB.eS n p) i).map (XC.XE.shift c) := by
  rw [GenS.LvT.lvC_val (lvEnvsOf_ok n p hcf)]
  rfl

/-- **The length of the program of level `i + 1`.** -/
theorem PL_length :
    (ChainC.PL (L n p) (fieldDeg n) (d₀ n) (Bin.PrmB.Wh n p) (Prm.Dτ n p) (s n) (Bin.PrmB.Kf n)
      (Bin.PrmB.eS n p) i).length = lvLen n p i := by
  simp only [ChainC.PL, LevelC.lvP, LevelC.lvProg, LevelC.selPL, LevelC.stPL, List.length_append,
    List.length_map, List.length_ofFn, SelC.selProg_length, StageC.stProg_length, ChildC.childProg_length,
    lvLen, dimL]
  omega

/-! ### The data of the levels -/

/-- The data of a level: its numbers, its roots and its code coefficients. -/
abbrev LvData : Type := List ℕ × (ℤ × ℤ) × List ℕ

/-- **The counted data of level `i + 1`**, the field `fM` (with `fS = fM.size`, `fP = 2^{fS - 1}`) and `L`, `m`
given. -/
def lvDataC (J d0 : ℕ) (sL dL : List ℕ) (Lv m fM fS fP : ℕ) (i : ℕ) : Cnt LvData := do
  let l ← lvNumsC n p J d0 sL dL i
  let r ← rootNumC (l.getD 56 0) (l.getD 17 0)
  let cf ← GenS.FieldC.coefTabC fM fS fP Lv m (l.getD 17 0) (l.getD 1 0) (l.getD 13 0)
  pure (l, r, cf)

theorem lvDataC_val {i : ℕ} (hi : i ≤ J n) :
    let l := lvRE.map (AE.eval (aMr n p i))
    let q := Exec.phaseBits (s n (i + 1)) (estar (L n p)) (Prm.Dτ n p + 5 * (i + 1))
    (lvDataC n p (J n) (d₀ n) (sLs n) (dLs n) (L n p) (fieldDeg n) (modulus n) (modulus n).size
      (2 ^ ((modulus n).size - 1)) i).val =
      (l, (PhaseC.rootRe q (estar (L n p)), PhaseC.rootIm q (estar (L n p))),
        (GenS.FieldC.coefTabC (modulus n) (modulus n).size (2 ^ ((modulus n).size - 1)) (L n p) (fieldDeg n)
          (estar (L n p)) (s n (i + 1)) (1 + L n p * fieldDeg n)).val) := by
  intro l q
  simp only [lvDataC, val_bind, val_pure, lvNumsC_val n p hi, rootNumC_val]
  rw [lvRE_val]
  rfl

/-- **The environments of the chain** from the data of its levels. -/
def chEnvsOf (ds : List LvData) : GenS.LvT.ChEnvs where
  lv := fun l => let d := ds.getD l ([], (0, 0), []); lvEnvsOf d.1 d.2.1.1 d.2.1.2 d.2.2
  Ead := fun l => let d := (ds.getD l ([], (0, 0), [])).1
    GenS.envLZ [d.getD 43 0, d.getD 44 0, d.getD 42 0, d.getD 41 0, d.getD 33 0] [] fun _ _ => 0
  sh := fun l => (ds.getD l ([], (0, 0), [])).1.getD 44 0
  inC := fun j => (ds.getD (j - 1) ([], (0, 0), [])).1.getD 45 0
  len := fun l => (ds.getD l ([], (0, 0), [])).1.getD 57 0

theorem one_le_L : 1 ≤ L n p := by unfold L; omega

/-- The data of the levels `0, …, J - 1`. -/
def lvDs : List LvData :=
  (List.range (J n)).map fun i => (lvDataC n p (J n) (d₀ n) (sLs n) (dLs n) (L n p) (fieldDeg n) (modulus n)
    (modulus n).size (2 ^ ((modulus n).size - 1)) i).val

theorem lvDs_get {l : ℕ} (hl : l < J n) :
    (lvDs n p).getD l ([], (0, 0), []) =
      (lvRE.map (AE.eval (aMr n p l)),
        (PhaseC.rootRe (Exec.phaseBits (s n (l + 1)) (estar (L n p)) (Prm.Dτ n p + 5 * (l + 1))) (estar (L n p)),
          PhaseC.rootIm (Exec.phaseBits (s n (l + 1)) (estar (L n p)) (Prm.Dτ n p + 5 * (l + 1))) (estar (L n p))),
        (GenS.FieldC.coefTabC (modulus n) (modulus n).size (2 ^ ((modulus n).size - 1)) (L n p) (fieldDeg n)
          (estar (L n p)) (s n (l + 1)) (1 + L n p * fieldDeg n)).val) := by
  rw [lvDs, getD_map_range _ _ hl, lvDataC_val n p (by omega)]

/-- **The environments of the chain hold the chain of levels.** -/
theorem chEnvsOf_lv {l : ℕ} (hl : l < J n) (c : ℕ) :
    (GenS.LvT.lvC ((chEnvsOf (lvDs n p)).lv l) c).val =
      (ChainC.PL (L n p) (fieldDeg n) (d₀ n) (Bin.PrmB.Wh n p) (Prm.Dτ n p) (s n) (Bin.PrmB.Kf n)
        (Bin.PrmB.eS n p) l).map (XC.XE.shift c) := by
  simp only [chEnvsOf, lvDs_get n p hl]
  exact lvC_PL n p (fun j hj t ht => GenS.FieldC.coefTabC_get (one_le_L n p) hj ht) c

theorem chEnvsOf_ad {l : ℕ} (hl : l < J n) :
    GenS.LvT.ChAdOK (L n p) (fieldDeg n) (d₀ n) (s n) l ((chEnvsOf (lvDs n p)).Ead l) := by
  simp only [chEnvsOf, lvDs_get n p hl]
  rw [lvRE_val]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem chEnvsOf_sh {l : ℕ} (hl : l < J n) : (chEnvsOf (lvDs n p)).sh l = l * (1 + L n p * fieldDeg n) := by
  simp only [chEnvsOf, lvDs_get n p hl]
  rw [lvRE_val]
  rfl

theorem chEnvsOf_inC {l : ℕ} (hl : l < J n) :
    (chEnvsOf (lvDs n p)).inC (l + 1) = ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) (l + 1) := by
  simp only [chEnvsOf, Nat.add_sub_cancel, lvDs_get n p hl]
  rw [lvRE_val]
  rfl

theorem chEnvsOf_len {l : ℕ} (hl : l < J n) :
    (chEnvsOf (lvDs n p)).len l = (ChainC.PL (L n p) (fieldDeg n) (d₀ n) (Bin.PrmB.Wh n p) (Prm.Dτ n p) (s n)
      (Bin.PrmB.Kf n) (Bin.PrmB.eS n p) l).length := by
  simp only [chEnvsOf, lvDs_get n p hl]
  rw [lvRE_val, PL_length]
  rfl

end PrmC

end Gen

end LinearQuerySynthesis
