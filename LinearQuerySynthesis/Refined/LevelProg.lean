/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.SelEval

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# One level of the refined evaluator as one circuit

The program `lvProg` reads the words of a grid point (`nZ` words) followed by the numerators of the
supplied matrix `V'` of a stage. It runs the selection program on the numerators (shifted past the
grid words), lays out the permuted matrix and the grid words in the input layout of the stage
program in an adapter block, and runs the stage program on the adapter.

* `lvProg`, `lv_ok`, `lv_fix`, `lv_allIn`: the composition of two programs whose fixed points are
  linked through the adapter, for any two programs (`selP` with outputs at `oO`, `stP` reading
  the adapter).
* **`level_circuit`**: on the words of `z` and the numerators of `V'`, the circuit of one level
  holds the numerators of the evaluator's child matrix `childQB V' (onePassPerm V') Kc t z`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace LevelC

open SLC XC Exec CholE

section Layout

variable (k s nZ : ℕ)

/-- The end of the selection block (and start of the adapter). -/
def oB : ℕ := nZ + (SelC.oO k s + 2 * ((k + s) * (k + s)))

/-- The adapter entry `p`: the permuted matrix words, then the grid words. -/
def adEnt (p : ℕ) : XE :=
  if p < StageC.nW k s then .e (.var (nZ + SelC.oO k s + p)) else .e (.var (p - StageC.nW k s))

/-- **The program of one level**, from a selection program and a stage program. -/
def lvProg (selP stP : List XE) : List XE :=
  selP.map (XE.shift nZ) ++
    (List.ofFn (fun p : Fin (StageC.nIn0 k s nZ) => adEnt k s nZ p) ++ stP.map (XE.shift (oB k s nZ)))

/-- The values: the grid words, then the selection values, then the stage values. -/
def lvV (zv Fs Ft : ℕ → ℤ) (u : ℕ) : ℤ :=
  if u < nZ then zv u else if u < oB k s nZ then Fs (u - nZ) else Ft (u - oB k s nZ)

/-- The input words: the grid words, then the numerators of the supplied matrix. -/
def lvIn (zv vin : ℕ → ℤ) (u : ℕ) : ℤ := if u < nZ then zv u else vin (u - nZ)

end Layout

section Generic

variable {k s nZ : ℕ} {selP stP : List XE}

theorem nW_le_oO : StageC.nW k s ≤ SelC.oO k s := by
  unfold SelC.oO SelC.oI SelC.oC SelC.oS SelC.oR0 SelC.oY; omega

theorem lv_ok (hsl : selP.length = SelC.oO k s + 2 * ((k + s) * (k + s)) - StageC.nW k s)
    (hsok : XLetsOK selP (StageC.nW k s)) (htok : XLetsOK stP (StageC.nIn0 k s nZ)) :
    XLetsOK (lvProg k s nZ selP stP) (nZ + StageC.nW k s) := by
  have h0 := nW_le_oO (k := k) (s := s)
  have hnW : StageC.nW k s = 2 * ((k + s) * (k + s)) := rfl
  unfold lvProg
  refine xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩
  · have := xLetsOK_map_shift (b := nZ) hsok
    rwa [show StageC.nW k s + nZ = nZ + StageC.nW k s by omega] at this
  · refine xLetsOK_ofFn_of_lt fun p => ?_
    rw [List.length_map, hsl]
    have hp := p.2
    unfold adEnt
    split_ifs with h
    · show nZ + SelC.oO k s + (p : ℕ) < _
      unfold StageC.nIn0 at hp; omega
    · show (p : ℕ) - StageC.nW k s < _
      unfold StageC.nIn0 at hp; omega
  · have := xLetsOK_map_shift (b := oB k s nZ) htok
    rw [List.length_map, hsl, List.length_ofFn]
    rwa [show StageC.nIn0 k s nZ + oB k s nZ = nZ + StageC.nW k s +
      (SelC.oO k s + 2 * ((k + s) * (k + s)) - StageC.nW k s) + StageC.nIn0 k s nZ by
        unfold oB; omega] at this

/-- **The composition of the fixed points**, given that the stage reads the permuted words and the
grid words from the adapter. -/
theorem lv_fix (hsl : selP.length = SelC.oO k s + 2 * ((k + s) * (k + s)) - StageC.nW k s)
    (hsok : XLetsOK selP (StageC.nW k s)) (htok : XLetsOK stP (StageC.nIn0 k s nZ))
    {zv Fs Ft : ℕ → ℤ} (hsfix : XIsFix selP Fs (StageC.nW k s))
    (htfix : XIsFix stP Ft (StageC.nIn0 k s nZ))
    (hl1 : ∀ p < StageC.nW k s, Ft p = Fs (SelC.oO k s + p))
    (hl2 : ∀ p < nZ, Ft (StageC.nW k s + p) = zv p) :
    XIsFix (lvProg k s nZ selP stP) (lvV k s nZ zv Fs Ft) (nZ + StageC.nW k s) := by
  have h0 := nW_le_oO (k := k) (s := s)
  have hnW : StageC.nW k s = 2 * ((k + s) * (k + s)) := rfl
  unfold lvProg
  refine xIsFix_append.2 ⟨?_, xIsFix_append.2 ⟨?_, ?_⟩⟩
  · have h1 : XIsFix selP (fun u => lvV k s nZ zv Fs Ft (u + nZ)) (StageC.nW k s) := by
      refine xIsFix_congr hsok (fun u hu => ?_) hsfix
      rw [hsl] at hu
      rw [lvV, ite_eq_right (by omega), ite_eq_left (by unfold oB; omega), Nat.add_sub_cancel]
    have := xIsFix_map_shift h1
    rwa [show StageC.nW k s + nZ = nZ + StageC.nW k s by omega] at this
  · rw [List.length_map, hsl]
    refine xIsFix_ofFn.2 fun p => ?_
    have hp := p.2
    unfold StageC.nIn0 at hp
    rw [show nZ + StageC.nW k s + (SelC.oO k s + 2 * ((k + s) * (k + s)) - StageC.nW k s) + (p : ℕ) =
      oB k s nZ + p by unfold oB; omega]
    rw [lvV, ite_eq_right (by unfold oB; omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    unfold adEnt
    split_ifs with h
    · show _ = lvV k s nZ zv Fs Ft (nZ + SelC.oO k s + p)
      rw [lvV, ite_eq_right (by omega), ite_eq_left (by unfold oB; omega),
        show nZ + SelC.oO k s + (p : ℕ) - nZ = SelC.oO k s + p by omega]
      exact hl1 p h
    · show _ = lvV k s nZ zv Fs Ft ((p : ℕ) - StageC.nW k s)
      rw [lvV, ite_eq_left (by omega)]
      have := hl2 ((p : ℕ) - StageC.nW k s) (by omega)
      rwa [show StageC.nW k s + ((p : ℕ) - StageC.nW k s) = p by omega] at this
  · rw [List.length_map, hsl, List.length_ofFn]
    have h1 : XIsFix stP (fun u => lvV k s nZ zv Fs Ft (u + oB k s nZ)) (StageC.nIn0 k s nZ) := by
      refine xIsFix_congr htok (fun u _ => ?_) htfix
      rw [lvV, ite_eq_right (by unfold oB; omega), ite_eq_right (by omega), Nat.add_sub_cancel]
    have := xIsFix_map_shift h1
    rwa [show StageC.nIn0 k s nZ + oB k s nZ = nZ + StageC.nW k s +
      (SelC.oO k s + 2 * ((k + s) * (k + s)) - StageC.nW k s) + StageC.nIn0 k s nZ by
        unfold oB; omega] at this

/-- **The composition of the ranges.** -/
theorem lv_allIn {W : ℕ} (hsl : selP.length = SelC.oO k s + 2 * ((k + s) * (k + s)) - StageC.nW k s)
    (hsok : XLetsOK selP (StageC.nW k s)) (htok : XLetsOK stP (StageC.nIn0 k s nZ))
    {zv Fs Ft : ℕ → ℤ}
    (hsall : ∀ y ∈ selP, y.AllIn W Fs ∧ y.Pre Fs) (htall : ∀ y ∈ stP, y.AllIn W Ft ∧ y.Pre Ft)
    (hFs : ∀ p < StageC.nW k s, InRange W (Fs (SelC.oO k s + p)))
    (hzv : ∀ p < nZ, InRange W (zv p)) :
    ∀ y ∈ lvProg k s nZ selP stP, y.AllIn W (lvV k s nZ zv Fs Ft) ∧
      y.Pre (lvV k s nZ zv Fs Ft) := by
  have h0 := nW_le_oO (k := k) (s := s)
  have hnW : StageC.nW k s = 2 * ((k + s) * (k + s)) := rfl
  intro y hy
  simp only [lvProg, List.mem_append] at hy
  rcases hy with hy | hy | hy
  · refine StageC.allIn_pre_shift hsok (fun u hu => ?_) hsall y hy
    rw [hsl] at hu
    rw [lvV, ite_eq_right (by omega), ite_eq_left (by unfold oB; omega), Nat.add_sub_cancel]
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    have hp := p.2
    unfold StageC.nIn0 at hp
    refine ⟨?_, ?_⟩
    · unfold adEnt
      split_ifs with h
      · show InRange W (lvV k s nZ zv Fs Ft (nZ + SelC.oO k s + p))
        rw [lvV, ite_eq_right (by omega), ite_eq_left (by unfold oB; omega),
          show nZ + SelC.oO k s + (p : ℕ) - nZ = SelC.oO k s + p by omega]
        exact hFs p h
      · show InRange W (lvV k s nZ zv Fs Ft ((p : ℕ) - StageC.nW k s))
        rw [lvV, ite_eq_left (by omega)]
        exact hzv _ (by omega)
    · unfold adEnt; split_ifs <;> trivial
  · refine StageC.allIn_pre_shift htok (fun u _ => ?_) htall y hy
    rw [lvV, ite_eq_right (by unfold oB; omega), ite_eq_right (by omega), Nat.add_sub_cancel]

end Generic

/-! ### One level of the evaluator -/

section Level

variable {k s L m : ℕ} {𝔽 : Type*} [Field 𝔽]

/-- The selection program at the bits of Lemma H.1. -/
def selPL (k s e W : ℕ) : List XE :=
  SelC.selProg k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) W (SelC.selB k s)

/-- The stage program at the bit parameters of the evaluator for accuracy `2^{-t}`. -/
def stPL (k s L m t e W : ℕ) (Kc : Bin.Code 𝔽 s m) : List XE :=
  StageC.stProg k s (1 + L * m) (estar L) (phaseBits s (estar L) t) (PhaseC.codeCoef (L := L) Kc)
    (PhaseC.rootRe (phaseBits s (estar L) t) (estar L))
    (PhaseC.rootIm (phaseBits s (estar L) t) (estar L)) e (cholBits k s t) (stepBits k s t) W

/-- **The circuit of one level.** -/
def lvCirc (k s L m t e W : ℕ) (Kc : Bin.Code 𝔽 s m) : List Gt :=
  xwcirc W (1 + L * m + StageC.nW k s) (xletsProg (1 + L * m + StageC.nW k s)
    (lvProg k s (1 + L * m) (selPL k s e W) (stPL k s L m t e W Kc)))

/-- The output word of variable `u`. -/
def lvOut (k s L m t e W : ℕ) (Kc : Bin.Code 𝔽 s m) (u : ℕ) : List ℕ :=
  xwout W (1 + L * m + StageC.nW k s) (xletsProg (1 + L * m + StageC.nW k s)
      (lvProg k s (1 + L * m) (selPL k s e W) (stPL k s L m t e W Kc)))
    (xletsReg (1 + L * m + StageC.nW k s)
      (lvProg k s (1 + L * m) (selPL k s e W) (stPL k s L m t e W Kc)) u)

/-- The input words of one level: the words of the grid point, then the numerators of `V'`. -/
def lvInW (e : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (z : BGrid L m) : ℕ → ℤ :=
  lvIn (1 + L * m) (PhaseC.gridWord z) (SelC.selIn k s (StageC.vrOf e V') (StageC.viOf e V'))

/-- The values of the program of one level: the grid words, the values of the selection program
on the numerators of `V'`, and the values of the stage program on the permuted matrix. -/
noncomputable def lvVal (k s L m t e W : ℕ) (Kc : Bin.Code 𝔽 s m) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (z : BGrid L m) : ℕ → ℤ :=
  lvV k s (1 + L * m) (PhaseC.gridWord z)
    (SelC.selV k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (SelC.selB k s) V'
      (StageC.vrOf e V') (StageC.viOf e V'))
    (StageC.stV k s (1 + L * m) (estar L) (phaseBits s (estar L) t) e (cholBits k s t)
      (stepBits k s t) W (PhaseC.codeCoef (L := L) Kc) (rootQ (phaseBits s (estar L) t) (estar L))
      (PhaseC.gridWord z) (StageC.vrOf e (permRowsQ (onePassPerm V') V'))
      (StageC.viOf e (permRowsQ (onePassPerm V') V')))

/-- The program of one level. -/
def lvP (k s L m t e W : ℕ) (Kc : Bin.Code 𝔽 s m) : List XE :=
  lvProg k s (1 + L * m) (selPL k s e W) (stPL k s L m t e W Kc)

/-- **One level as a program.** Under the hypotheses of `level_circuit`, the program of one level
is well formed on `1 + L m + 2(k+s)²` inputs, its values `lvVal` are a fixed point whose entries
are in range and meet their preconditions, they agree with the input words on the inputs, and the
words of the child matrix sit at `oB + oA + fRI` and `oB + oA + fII`. -/
theorem level_parts (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {e W : ℕ}
    (hden : ∀ x y, DenC (2 ^ e) (V' x y)) (h256 : 256 ≤ k + s) (hsdef : s = (k + s) / 128)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin k ⊕ Fin s) ℂ) {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε)
    (he1 : ε ≤ 1 / 16) (Kc : Bin.Code 𝔽 s m) (t : ℕ) (z : BGrid L m)
    (hWM : SelC.Tb k s (SelC.Mv k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s)
      (SelC.selB k s)) < 2 ^ (W - 1))
    (hB : ChildC.Bd k s e (phaseBits s (estar L) t) (cholBits k s t) (stepBits k s t) <
      2 ^ (W - 1))
    (hTW : PhaseC.Tph (1 + L * m) (estar L) (phaseBits s (estar L) t) < 2 ^ (W - 1)) :
    XLetsOK (lvP k s L m t e W Kc) (1 + L * m + StageC.nW k s) ∧
      XIsFix (lvP k s L m t e W Kc) (lvVal k s L m t e W Kc V' z) (1 + L * m + StageC.nW k s) ∧
      (∀ y ∈ lvP k s L m t e W Kc, y.AllIn W (lvVal k s L m t e W Kc V' z) ∧
        y.Pre (lvVal k s L m t e W Kc V' z)) ∧
      (∀ u < 1 + L * m + StageC.nW k s, lvInW e V' z u = lvVal k s L m t e W Kc V' z u ∧
        InRange W (lvVal k s L m t e W Kc V' z u)) ∧
      ∀ i c : Fin k,
        lvVal k s L m t e W Kc V' z
            (oB k s (1 + L * m) + (StageC.oA k s (1 + L * m) (estar L) + ChildC.fRI k s i c)) =
          numQ (stepBits k s t) ((Bin.childQB V' (onePassPerm V') Kc t z).get i c).re ∧
        lvVal k s L m t e W Kc V' z
            (oB k s (1 + L * m) + (StageC.oA k s (1 + L * m) (estar L) + ChildC.fII k s i c)) =
          numQ (stepBits k s t) ((Bin.childQB V' (onePassPerm V') Kc t z).get i c).im := by
  have hs1 : 1 ≤ s := by omega
  have h64 : 64 * s ≤ k + s := by omega
  have hU1 : ‖U‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hU
  set π := onePassPerm V' with hπ
  have hD : ‖blkD (permMat π⁻¹ * U)‖ ≤ 1 / 2 :=
    (onePassPerm_spec V' h256 hsdef hU1 hUe he1).le
  -- the selection
  have hV := StageC.vnum_of_den hden
  obtain ⟨sfix, sall, srange⟩ := SelC.sel_parts (W := W) (B := SelC.selB k s) hV
    (SelC.selBounds V' hden hs1 hU1 hUe he1) (SelC.offset_ok _ _) hWM
  -- the stage
  obtain ⟨hpb, hph1, -, -, -⟩ := CholE.stepC_params k s (estar L) t
  have hden' : ∀ x y, DenC (2 ^ e) (permRowsQ π V' x y) := fun x y => hden (π x) y
  have N := StageC.norms_of_step V' π hU hUe he1 hD hs1 Kc t z
  rw [← StageC.phMat_grid (phaseBits s (estar L) t) Kc z] at N
  obtain ⟨tfix, tall, trange, tout⟩ := StageC.stage_parts (w := W) (PhaseC.rootOK hpb hph1)
    (PhaseC.rootQ_num (phaseBits s (estar L) t) (estar L)) (by omega)
    (fun _ _ => PhaseC.gridWord_bound z) (StageC.codeCoef_lt Kc) N (StageC.vnum_of_den hden') hB hTW
  -- the links through the adapter
  have hnW : StageC.nW k s = 2 * ((k + s) * (k + s)) := rfl
  have hd0 : 0 < k + s := by omega
  have hl1 : ∀ p < StageC.nW k s,
      StageC.stV k s (1 + L * m) (estar L) (phaseBits s (estar L) t) e (cholBits k s t)
        (stepBits k s t) W (PhaseC.codeCoef (L := L) Kc) (rootQ (phaseBits s (estar L) t) (estar L))
        (PhaseC.gridWord z) (StageC.vrOf e (permRowsQ π V')) (StageC.viOf e (permRowsQ π V')) p =
      SelC.selV k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (SelC.selB k s) V'
        (StageC.vrOf e V') (StageC.viOf e V') (SelC.oO k s + p) := by
    intro p hp
    rw [StageC.stV_lt_nW hp, SelC.selV_out, ChildC.inpC]
    by_cases h1 : p < (k + s) * (k + s)
    · rw [ite_eq_left h1]
      have hq := Nat.div_lt_of_lt_mul h1
      have hr := Nat.mod_lt p hd0
      have := (SelC.outV_perm V' hden hs1 h64 hU1 hUe he1 hq hr).1
      rw [Nat.div_add_mod' p (k + s)] at this
      exact this.symm
    · rw [ite_eq_right h1, ite_eq_left (by omega)]
      have hq : (p - (k + s) * (k + s)) / (k + s) < k + s := Nat.div_lt_of_lt_mul (by omega)
      have hr := Nat.mod_lt (p - (k + s) * (k + s)) hd0
      have := (SelC.outV_perm V' hden hs1 h64 hU1 hUe he1 hq hr).2
      rw [Nat.div_add_mod' (p - (k + s) * (k + s)) (k + s),
        show (k + s) * (k + s) + (p - (k + s) * (k + s)) = p by omega] at this
      exact this.symm
  have hl2 : ∀ p < 1 + L * m,
      StageC.stV k s (1 + L * m) (estar L) (phaseBits s (estar L) t) e (cholBits k s t)
        (stepBits k s t) W (PhaseC.codeCoef (L := L) Kc) (rootQ (phaseBits s (estar L) t) (estar L))
        (PhaseC.gridWord z) (StageC.vrOf e (permRowsQ π V')) (StageC.viOf e (permRowsQ π V'))
        (StageC.nW k s + p) = PhaseC.gridWord z p := by
    intro p hp
    rw [show StageC.nW k s + p = p + StageC.nW k s from Nat.add_comm _ _,
      StageC.stV_ph (by omega), PhaseC.phV_z hp]
  -- the composition
  have hsl : (selPL k s e W).length = SelC.oO k s + 2 * ((k + s) * (k + s)) - StageC.nW k s :=
    SelC.selProg_length _ _ _ _ _ _ _
  have hsok : XLetsOK (selPL k s e W) (StageC.nW k s) := SelC.selProg_ok
  have htok : XLetsOK (stPL k s L m t e W Kc) (StageC.nIn0 k s (1 + L * m)) := StageC.stProg_ok
  have hfix := lv_fix hsl hsok htok sfix tfix hl1 hl2
  have hzv : ∀ p < 1 + L * m, InRange W (PhaseC.gridWord z p) := fun p hp => by
    rw [← hl2 p hp]; exact trange _ (by unfold StageC.nIn0; omega)
  have h0 := nW_le_oO (k := k) (s := s)
  have hall := lv_allIn hsl hsok htok sall tall (fun p hp => srange _ (by omega)) hzv
  have hchild : Bin.childQB V' π Kc t z = feedbackC (stepBits k s t) (cholBits k s t)
      (permRowsQ π V') (Bin.phaseQB (phaseBits s (estar L) t) Kc z) := by
    simp only [Bin.childQB, sumView_sumArr]
  refine ⟨lv_ok hsl hsok htok, hfix, hall, fun u hu => ⟨?_, ?_⟩, fun i c => ⟨?_, ?_⟩⟩
  · unfold lvInW lvIn lvVal lvV
    by_cases h : u < 1 + L * m
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by unfold oB; omega), SelC.selV,
        ite_eq_left (by omega)]
      rfl
  · unfold lvVal lvV
    by_cases h : u < 1 + L * m
    · rw [ite_eq_left h]; exact hzv u h
    · rw [ite_eq_right h, ite_eq_left (by unfold oB; omega)]
      exact srange _ (by omega)
  · have hf := StageC.fRI_lt (s := s) (e := e) (q := phaseBits s (estar L) t) (f := cholBits k s t)
      (b := stepBits k s t) (w := W) i.2 c.2
    unfold lvVal
    rw [lvV, ite_eq_right (by unfold oB; omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
      (tout i c).1, hchild, StageC.phMat_grid]
  · have hf := StageC.fII_lt (s := s) (e := e) (q := phaseBits s (estar L) t) (f := cholBits k s t)
      (b := stepBits k s t) (w := W) i.2 c.2
    unfold lvVal
    rw [lvV, ite_eq_right (by unfold oB; omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
      (tout i c).2, hchild, StageC.phMat_grid]

/-- The child words lie inside the program of one level. -/
theorem child_lt_lvP (k s L m t e W : ℕ) (Kc : Bin.Code 𝔽 s m) {q : ℕ} (hq : q < 2 * (k * k)) :
    oB k s (1 + L * m) + (StageC.oA k s (1 + L * m) (estar L) + (ChildC.oF k s + q)) <
      1 + L * m + StageC.nW k s + (lvP k s L m t e W Kc).length := by
  have h2 : ChildC.nI k s ≤ ChildC.oF k s := le_trans ChildC.nI_le_oC (le_trans ChildC.oC_le_oG
    (le_trans ChildC.oG_le_oZ (ChildC.oZ_le_oF (k := k) (s := s))))
  simp only [lvP, lvProg, List.length_append, List.length_map, List.length_ofFn, selPL, stPL,
    StageC.stProg_length, ChildC.childProg_length, SelC.selProg_length]
  unfold oB StageC.oA StageC.nIn0 StageC.nW
  omega

/-- **The Boolean circuit of one level of the refined evaluator.** For the supplied matrix `V'` of
a stage (entries at scale `2^e`) within `ε ≤ 1/16` of a unitary, on a schedule with `d ≥ 256` and
`s = ⌊d/128⌋`, a point `z` of the binary grid and a word length meeting the conditions of the
selection (`Tb … Mv < 2^{W-1}`) and of the stage (`Bd`, `Tph`), the circuit of one level is well
formed and, on the words of `z` followed by the numerators of `V'`, holds the numerators of the
evaluator's child matrix `childQB V' (onePassPerm V') Kc t z` at scale `2^{stepBits}`. -/
theorem level_circuit (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {e W : ℕ}
    (hden : ∀ x y, DenC (2 ^ e) (V' x y)) (h256 : 256 ≤ k + s) (hsdef : s = (k + s) / 128)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin k ⊕ Fin s) ℂ) {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε)
    (he1 : ε ≤ 1 / 16) (Kc : Bin.Code 𝔽 s m) (t : ℕ) (z : BGrid L m)
    (hWM : SelC.Tb k s (SelC.Mv k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s)
      (SelC.selB k s)) < 2 ^ (W - 1))
    (hB : ChildC.Bd k s e (phaseBits s (estar L) t) (cholBits k s t) (stepBits k s t) <
      2 ^ (W - 1))
    (hTW : PhaseC.Tph (1 + L * m) (estar L) (phaseBits s (estar L) t) < 2 ^ (W - 1)) :
    WF ((1 + L * m + StageC.nW k s) * W) (lvCirc k s L m t e W Kc) ∧
      (lvCirc k s L m t e W Kc).length ≤ 2 + 32 * W ^ 2 *
        xletsSize (lvProg k s (1 + L * m) (selPL k s e W) (stPL k s L m t e W Kc)) ∧
      ∀ i c : Fin k,
        Holds (run (inBits W (1 + L * m + StageC.nW k s) (lvInW e V' z))
            ((1 + L * m + StageC.nW k s) * W) (lvCirc k s L m t e W Kc))
          (lvOut k s L m t e W Kc
            (oB k s (1 + L * m) + (StageC.oA k s (1 + L * m) (estar L) + ChildC.fRI k s i c))) W
          (numQ (stepBits k s t) ((Bin.childQB V' (onePassPerm V') Kc t z).get i c).re) ∧
        Holds (run (inBits W (1 + L * m + StageC.nW k s) (lvInW e V' z))
            ((1 + L * m + StageC.nW k s) * W) (lvCirc k s L m t e W Kc))
          (lvOut k s L m t e W Kc
            (oB k s (1 + L * m) + (StageC.oA k s (1 + L * m) (estar L) + ChildC.fII k s i c))) W
          (numQ (stepBits k s t) ((Bin.childQB V' (onePassPerm V') Kc t z).get i c).im) := by
  obtain ⟨hok, hfix, hall, hin, hout⟩ :=
    level_parts V' hden h256 hsdef hU hUe he1 Kc t z hWM hB hTW
  have hW1 : 1 ≤ W := by have := ChildC.w_three hB; omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW1 hok (fun u hu => (hin u hu).1)
    (fun u hu => (hin u hu).2) hfix hall
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso; omega
    · exact h
  refine ⟨c1, c3, fun i c => ⟨?_, ?_⟩⟩
  · have hq : (i : ℕ) * k + c < 2 * (k * k) := by have := i.2; have := c.2; nlinarith
    have := c2 _ (child_lt_lvP k s L m t e W Kc hq)
    have hv : lvVal k s L m t e W Kc V' z
        (oB k s (1 + L * m) + (StageC.oA k s (1 + L * m) (estar L) +
          (ChildC.oF k s + ((i : ℕ) * k + c)))) =
        numQ (stepBits k s t) ((Bin.childQB V' (onePassPerm V') Kc t z).get i c).re :=
      (hout i c).1
    rw [hv] at this
    exact this
  · have hq : k * k + ((i : ℕ) * k + c) < 2 * (k * k) := by have := i.2; have := c.2; nlinarith
    have := c2 _ (child_lt_lvP k s L m t e W Kc hq)
    have e1 : ChildC.fII k s i c = ChildC.oF k s + (k * k + ((i : ℕ) * k + c)) := by
      unfold ChildC.fII; omega
    have hv : lvVal k s L m t e W Kc V' z
        (oB k s (1 + L * m) + (StageC.oA k s (1 + L * m) (estar L) +
          (ChildC.oF k s + (k * k + ((i : ℕ) * k + c))))) =
        numQ (stepBits k s t) ((Bin.childQB V' (onePassPerm V') Kc t z).get i c).im := by
      rw [← e1]; exact (hout i c).2
    rw [hv] at this
    rw [e1]
    exact this

end Level

end LevelC

end Refined

end LinearQuerySynthesis
