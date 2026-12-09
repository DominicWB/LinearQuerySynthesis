import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.Gd
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun

/-!
# `LevD` has the layout of `Lev` and is a let-program

* `DecC.DPar.LevD_length`: `(D.LevD pg o).length = D.nLev`;
* `DecC.DPar.LevD_okW` (stronger, no `0 < D.m`) and `DecC.DPar.LevD_ok`: every block reads
  earlier words, its gates read earlier virtual wires and its outputs are among its wires.

The structure parallels `OkB.lean` and `Refined/DecOK.lean`: the
same pieces at the same offsets, with the word gadgets replaced by the Boolean-block lemmas of
`CampW11z.Gd` (`bc1_varsLt`, `bcE_varsLt`, `bcH_varsLt` and the `Gd` lemmas of the gadgets). The variable
bounds reuse the package's `DecC.idx2`, `prev_lt`, `half_prev_lt`, `DPar.pMc_lt`, `prc_lt`, `pdR_lt`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC FbC YC

/-- `w < (args).length` and similar goals: lengths of `bitsA`, `varsA`, appends and ranges, then `omega`. -/
macro "lenlt" : tactic => `(tactic| ((try simp only [List.length_append, List.length_cons,
  List.length_nil, LinearQuerySynthesis.Refined.YC.bitsA_length,
  LinearQuerySynthesis.Refined.YC.varsA_length, List.mem_range, List.mem_range'_1, id_eq] at *); omega))

theorem posR {k a m : ℕ} (h : k < a * m) : 0 < m :=
  Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at h; exact Nat.not_lt_zero _ h

namespace DPar

variable (D : DPar)

/-! ### Lengths of the blocks -/

section LengthsD

variable (t : ℕ) (pM : ℕ → ℕ → ℕ → ℕ) (pr c o : ℕ)

@[simp] theorem isrBD_length : (isrBD t pr).length = t := by simp [isrBD]
@[simp] theorem geBD_length : (geBD t o).length = t := by simp [geBD]
@[simp] theorem candBD_length : (D.candBD t pM c o).length = t := by simp [candBD]
@[simp] theorem npBD_length : (npBD t o).length = t + 1 := by simp [npBD]
@[simp] theorem fsBD_length : (fsBD t o).length = t := by simp [fsBD]
@[simp] theorem prBD_length : (D.prBD t pM o).length = D.nM t := by simp [prBD]
@[simp] theorem rrBD_length : (D.rrBD t pM o).length = D.nM t := by simp [rrBD]
@[simp] theorem ivBD_length : (D.ivBD t c o).length = 2 * (D.m * D.m) := by simp [ivBD]
@[simp] theorem nrBD_length : (D.nrBD t o).length = D.nM t := by simp [nrBD]
@[simp] theorem srBD_length : (D.srBD t pM o).length = D.nX t := by simp [srBD]
@[simp] theorem elBD_length : (D.elBD t c o).length = D.nX t := by simp [elBD]
@[simp] theorem nwBD_length : (D.nwBD t pM o).length = D.nX t := by simp [nwBD]

theorem colBD_length : (D.colBD t pM pr c o).length = D.nCol t := by
  simp [colBD, isrBD, geBD, candBD, npBD, fsBD, prBD, rrBD, ivBD, nrBD, srBD, elBD, nwBD]
  ring

end LengthsD

section RoundLengthsD

variable (j : ℕ)

@[simp] theorem sBD_length (pw pd o : ℕ) : (D.sBD j pw pd o).length = D.nS j := by simp [sBD]
@[simp] theorem apBD_length (o : ℕ) : (D.apBD j o).length = D.tt j + 2 := by simp [apBD]
@[simp] theorem fnBD_length (o : ℕ) : (D.fnBD j o).length = D.tt j + 1 := by simp [fnBD]
@[simp] theorem e2BD_length (o : ℕ) : (D.e2BD j o).length = D.s * D.nM (D.tt j) := by simp [e2BD]
@[simp] theorem zBD_length (o : ℕ) : (D.zBD j o).length = D.s * (D.tt j + 1) := by simp [zBD]
@[simp] theorem hBD_length (o : ℕ) : (D.hBD j o).length = D.s := by simp [hBD]

theorem colsBD_length (o : ℕ) : ∀ c, (D.colsBD j o c).length = c * D.nCol (D.tt j)
  | 0 => by simp [colsBD]
  | c + 1 => by rw [colsBD, List.length_append, colsBD_length o c, colBD_length]; ring

theorem rdBD_length (pw pd o : ℕ) : (D.rdBD j pw pd o).length = D.nRd j := by
  simp only [rdBD, List.length_append, colsBD_length, List.length_singleton]
  simp [sBD, apBD, fnBD, e2BD, zBD, hBD, dBD]
  ring

end RoundLengthsD

theorem rdsBD_length (o : ℕ) : ∀ j, (D.rdsBD o j).length = D.oRd j
  | 0 => by simp [rdsBD, oRd]
  | j + 1 => by rw [rdsBD, List.length_append, rdsBD_length o j, rdBD_length, oRd]

@[simp] theorem wvBD_length (pg : ℕ) : (D.wvBD pg).length = D.nW := by simp [wvBD]
@[simp] theorem d0BD_length : D.d0BD.length = D.s := by simp [d0BD]
@[simp] theorem cuBD_length (pg o : ℕ) : (D.cuBD pg o).length = D.nW := by simp [cuBD]

/-! ### Two block shapes with a variable number of operands (`sBD`, `cuBD`) -/

omit D in
/-- The block of `sBD` (even index): the low-bit subtraction modulo `2^{j+1}`. -/
theorem gd_subsBlk {j X pd : ℕ} {F : List ℕ} :
    Gd (do
        let r ← subsL (List.range (j + 1))
          ((List.range F.length).map fun l => List.range' ((j + 1) * (l + 1)) (j + 1))
        pure (r.getD j 0))
      (bitsA X (j + 1) ++ F.flatMap fun i => bitsA (pd + i) (j + 1)).length Lt1 := by
  have hl : (bitsA X (j + 1) ++ F.flatMap fun i => bitsA (pd + i) (j + 1)).length =
      (j + 1) * (F.length + 1) := by
    rw [List.length_append, bitsA_length, length_flatMap_const _ (j + 1) F fun i _ => bitsA_length _ _]
    ring
  have h1 := Nat.mul_le_mul_left (j + 1) (show 1 ≤ F.length + 1 by omega)
  rw [Nat.mul_one] at h1
  rw [hl]
  refine gd_bind (gd_subsL (fun w hw => ?_) fun y hy w hw => ?_) fun k1 r hk hr =>
    gd_pure (getD_lt hr ?_)
  · have := List.mem_range.1 hw; omega
  · obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hy
    have hl'' := List.mem_range.1 hl'
    rw [List.mem_range'_1] at hw
    have : (j + 1) * (l + 1) + (j + 1) ≤ (j + 1) * (F.length + 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · omega

omit D in
/-- The block of `cuBD`: the low-bit sum modulo `2^e`, then its zero test. -/
theorem gd_cuBlk {e X pd : ℕ} {F : List ℕ} :
    Gd (do
        let r ← addsL (List.range e) ((List.range F.length).map fun l => List.range' (e * (l + 1)) e)
        norL r)
      (bitsA X e ++ F.flatMap fun i => bitsA (pd + i) e).length Lt1 := by
  have hl : (bitsA X e ++ F.flatMap fun i => bitsA (pd + i) e).length = e * (F.length + 1) := by
    rw [List.length_append, bitsA_length, length_flatMap_const _ e F fun i _ => bitsA_length _ _]
    ring
  have h1 := Nat.mul_le_mul_left e (show 1 ≤ F.length + 1 by omega)
  rw [Nat.mul_one] at h1
  rw [hl]
  refine gd_bind (gd_addsL (fun w hw => ?_) fun y hy w hw => ?_) fun k1 r hk hr => gd_norL hr
  · have := List.mem_range.1 hw; omega
  · obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hy
    have hl'' := List.mem_range.1 hl'
    rw [List.mem_range'_1] at hw
    have : e * (l + 1) + e ≤ e * (F.length + 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega

/-! ### The column block -/

section Col

variable {D} {t : ℕ} {pM : ℕ → ℕ → ℕ → ℕ} {pr c o : ℕ}

/--  **The column block is a let-program** (every `D.m`, as `colBB_ok`). -/
theorem colBD_ok (hc : c < t + 1) (hpM : ∀ x y h, x < t → y < t + 1 → h < D.m → pM x y h < o)
    (hpr : pr < o) : YLetsOK (D.colBD t pM pr c o) o := by
  have hnM : D.nM t = (t + 1) * D.m := rfl
  have hnX : D.nX t = t * ((t + 1) * D.m) := rfl
  have p1 : YLetsOK (isrBD t pr) o := yLetsOK_ofFn fun x =>
    bc1_varsLt (argLt_bitsA (by omega)) (gd_eqConstL fun w hw => by lenlt)
  have p2 : YLetsOK (geBD t o) (o + t) := yLetsOK_ofFn fun x =>
    bc1_varsLt (argLt_varsA fun i hi => by have := x.2; omega) (gd_xorL fun w hw => by lenlt)
  have p3 : YLetsOK (D.candBD t pM c o) (o + 2 * t) := yLetsOK_ofFn fun x =>
    bc1_varsLt (argLt_append (argLt_varsA fun h hh => by have := hpM x c h x.2 hc hh; omega)
        (argLt_cons (by simp only [oGe]; omega) (argLt_nil _)))
      (gd_bind (gd_orL fun w hw => by lenlt) fun k1 r h1 (hr : r < k1) => gd_andG hr (by lenlt))
  have p4 : YLetsOK (npBD t o) (o + 3 * t) := yLetsOK_ofFn fun x => by
    split_ifs with h0
    · exact bc1_varsLt (argLt_nil _) (gd_cst1 _)
    · exact bc1_varsLt (argLt_cons (by simp only [oNp]; omega)
        (argLt_cons (by simp only [oCa]; omega) (argLt_nil _)))
        (gd_bind (gd_notG (by simp)) fun k1 nc h1 (hnc : nc < k1) => gd_andG (by lenlt) hnc)
  have p5 : YLetsOK (fsBD t o) (o + 4 * t + 1) := yLetsOK_ofFn fun x =>
    bc1_varsLt (argLt_cons (by simp only [oCa]; omega) (argLt_cons (by simp only [oNp]; omega)
      (argLt_nil _))) (gd_andG (by simp) (by simp))
  have p6 : YLetsOK [fdED t o] (o + 5 * t + 1) := yLetsOK_single
    (bc1_varsLt (argLt_cons (by simp only [oNp]; omega) (argLt_nil _)) (gd_notG (by simp)))
  have p7 : YLetsOK (D.prBD t pM o) (o + 5 * t + 2) := yLetsOK_ofFn fun w => by
    have hw : (w : ℕ) < (t + 1) * D.m := w.2
    have hm : 0 < D.m := posR hw
    have h1 : (w : ℕ) / D.m < t + 1 := Nat.div_lt_of_lt_mul (by linarith)
    have h2 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    exact bc1_varsLt (argLt_append (argLt_varsA fun x hx => by simp only [oFs]; omega)
        (argLt_varsA fun x hx => by have := hpM x _ _ hx h1 h2; omega))
      (gd_selSum (fun q hq => by lenlt) (fun q hq => by lenlt))
  have p8 : YLetsOK (D.rrBD t pM o) (o + 5 * t + 2 + D.nM t) := yLetsOK_ofFn fun w => by
    have hw : (w : ℕ) < (t + 1) * D.m := w.2
    have hm : 0 < D.m := posR hw
    have h1 : (w : ℕ) / D.m < t + 1 := Nat.div_lt_of_lt_mul (by linarith)
    have h2 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    exact bc1_varsLt (argLt_append (argLt_varsA fun x hx => by omega)
        (argLt_varsA fun x hx => by have := hpM x _ _ hx h1 h2; omega))
      (gd_selSum (fun q hq => by lenlt) (fun q hq => by lenlt))
  have p9 : YLetsOK (D.ivBD t c o) (o + 5 * t + 2 + D.nM t + D.nM t) := yLetsOK_ofFn fun w => by
    have hw : (w : ℕ) < 2 * (D.m * D.m) := w.2
    have hm : 0 < D.m := posR (show (w : ℕ) < 2 * D.m * D.m by rw [Nat.mul_assoc]; exact hw)
    by_cases h0 : (w : ℕ) / D.m = 0
    · rw [ite_eq_left h0]
      refine bc1_varsLt (argLt_nil _) ?_
      split_ifs
      · exact gd_cst1 _
      · exact gd_cst0 _
    · rw [ite_eq_right h0]
      have hk : 1 ≤ (w : ℕ) / D.m := Nat.pos_of_ne_zero h0
      by_cases h1 : (w : ℕ) / D.m % 2 = 1
      · rw [ite_eq_left h1]
        exact bc1_varsLt (argLt_varsA fun v hv => by
            have := prev_lt hk hv; simp only [oIv, oRR, oPR]; omega)
          (gd_fsqL fun u hu => by lenlt)
      · rw [ite_eq_right h1]
        exact bcH_varsLt (argLt_append (argLt_varsA fun v hv => by
              have := prev_lt hk hv; simp only [oIv, oRR, oPR]; omega)
            (argLt_varsA fun v hv => by have := idx2 hc hv; simp only [oPR]; omega))
          (gd_fmulL (fun u hu => by lenlt) (fun v hv => by lenlt) (by lenlt)) (by lenlt)
  have p10 : YLetsOK (D.nrBD t o) (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m)) :=
      yLetsOK_ofFn fun w => by
    have hw : (w : ℕ) < (t + 1) * D.m := w.2
    have hm : 0 < D.m := posR hw
    have h1 : (w : ℕ) / D.m < t + 1 := Nat.div_lt_of_lt_mul (by linarith)
    refine bcH_varsLt (argLt_append (argLt_varsA fun v hv => ?_) (argLt_varsA fun v hv => ?_))
      (gd_fmulL (fun u hu => by lenlt) (fun v hv => by lenlt) (by lenlt)) (by lenlt)
    · have := idx2 h1 hv; simp only [oPR]; omega
    · have : (2 * D.m - 1) * D.m + v < 2 * D.m * D.m := idx2 (show 2 * D.m - 1 < 2 * D.m by omega) hv
      have e : 2 * D.m * D.m = 2 * (D.m * D.m) := by ring
      simp only [oIv, oRR, oPR]
      omega
  have p11 : YLetsOK (D.srBD t pM o)
      (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m) + D.nM t) := yLetsOK_ofFn fun w => by
    have hw : (w : ℕ) < t * ((t + 1) * D.m) := w.2
    have hm : 0 < D.m := posR (show (w : ℕ) < t * (t + 1) * D.m by rw [Nat.mul_assoc]; exact hw)
    have h1 : (w : ℕ) / D.nM t < t := Nat.div_lt_of_lt_mul (by rw [hnM]; linarith)
    have h2 : (w : ℕ) / D.m % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
    have h3 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    have h4 : (w : ℕ) % D.nM t < D.nM t := Nat.mod_lt _ (by rw [hnM]; positivity)
    exact bc1_varsLt (argLt_cons (by simp only [oFs]; omega) (argLt_cons
        (by simp only [oRR, oPR]; omega) (argLt_cons (by have := hpM _ _ _ h1 h2 h3; omega)
        (argLt_nil _)))) (gd_muxG (by simp) (by simp) (by simp))
  have p12 : YLetsOK (D.elBD t c o)
      (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m) + D.nM t + D.nX t) :=
      yLetsOK_ofFn fun w => by
    have hw : (w : ℕ) < t * ((t + 1) * D.m) := w.2
    have hm : 0 < D.m := posR (show (w : ℕ) < t * (t + 1) * D.m by rw [Nat.mul_assoc]; exact hw)
    have h1 : (w : ℕ) / D.nM t < t := Nat.div_lt_of_lt_mul (by rw [hnM]; linarith)
    have h2 : (w : ℕ) / D.m % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
    have e3 : t * D.nM t = D.nX t := rfl
    refine bcH_varsLt (argLt_append (argLt_append (argLt_varsA fun v hv => ?_)
        (argLt_varsA fun u hu => ?_)) (argLt_varsA fun v hv => ?_))
      (gd_faddMulL (fun v hv => by lenlt) (fun u hu => by lenlt) (fun v hv => by lenlt) (by lenlt))
      (by lenlt)
    · have e1 : (w : ℕ) / D.m % (t + 1) * D.m + v < D.nM t := idx2 h2 hv
      have e2 := idx2 h1 e1
      simp only [oSr, oNR, oIv, oRR, oPR]
      omega
    · have e1 : c * D.m + u < D.nM t := idx2 hc hu
      have e2 := idx2 h1 e1
      simp only [oSr, oNR, oIv, oRR, oPR]
      omega
    · have := idx2 h2 hv
      simp only [oNR, oIv, oRR, oPR]
      omega
  have p13 : YLetsOK (D.nwBD t pM o)
      (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m) + D.nM t + D.nX t + D.nX t) :=
      yLetsOK_ofFn fun w => by
    have hw : (w : ℕ) < t * ((t + 1) * D.m) := w.2
    have hm : 0 < D.m := posR (show (w : ℕ) < t * (t + 1) * D.m by rw [Nat.mul_assoc]; exact hw)
    have h1 : (w : ℕ) / D.nM t < t := Nat.div_lt_of_lt_mul (by rw [hnM]; linarith)
    have h2 : (w : ℕ) / D.m % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
    have h3 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    have h4 : (w : ℕ) % D.nM t < D.nM t := Nat.mod_lt _ (by rw [hnM]; positivity)
    exact bc1_varsLt (argLt_cons (by simp only [oFd]; omega) (argLt_cons (by omega)
        (argLt_cons (by simp only [oNR, oIv, oRR, oPR]; omega)
        (argLt_cons (by simp only [oEl, oSr, oNR, oIv, oRR, oPR]; omega)
        (argLt_cons (by have := hpM _ _ _ h1 h2 h3; omega) (argLt_nil _))))))
      (gd_bind (gd_muxG (by simp) (by simp) (by simp)) fun k1 i h1 (hi : i < k1) =>
        gd_muxG (by lenlt) hi (by lenlt))
  have p14 : YLetsOK [pcED t pr o]
      (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m) + D.nM t + D.nX t + D.nX t + D.nX t) :=
    yLetsOK_single (bcE_varsLt (argLt_append (argLt_bitsA (by omega))
      (argLt_cons (by simp only [oFd]; omega) (argLt_nil _)))
      (gd_incL (fun w hw => by lenlt) (by lenlt)))
  unfold colBD
  refine yLetsOK_append (yLetsOK_append (yLetsOK_append (yLetsOK_append (yLetsOK_append
    (yLetsOK_append (yLetsOK_append (yLetsOK_append (yLetsOK_append (yLetsOK_append
    (yLetsOK_append (yLetsOK_append (yLetsOK_append p1 (yOkBase p2 (by simp)))
    (yOkBase p3 (by simp; ring))) (yOkBase p4 (by simp; ring))) (yOkBase p5 (by simp; ring)))
    (yOkBase p6 (by simp; ring))) (yOkBase p7 (by simp; ring))) (yOkBase p8 (by simp; ring)))
    (yOkBase p9 (by simp; ring))) (yOkBase p10 (by simp; ring))) (yOkBase p11 (by simp; ring)))
    (yOkBase p12 (by simp; ring))) (yOkBase p13 (by simp; ring))) (yOkBase p14 (by simp; ring))

end Col

/-! ### A round -/

section Round

variable {D} (j : ℕ)

theorem colsBD_ok (o : ℕ) : ∀ c, c ≤ D.tt j + 1 → YLetsOK (D.colsBD j o c) (o + D.nS j + 1)
  | 0, _ => fun k hk => by simp [colsBD] at hk
  | c + 1, hc => by
    rw [colsBD]
    refine yLetsOK_append (colsBD_ok o c (by omega)) (yOkBase (colBD_ok (by omega)
      (fun x y h hx hy hh => pMc_lt j hx hy hh) (prc_lt j)) ?_)
    rw [colsBD_length]

/-- **A round is a let-program** (every `D.m`). -/
theorem rdBD_ok {pw pd o : ℕ}
    (hpw : ∀ u h, u < D.L → h < D.m → pw + u * D.m + h < o) (hpd : ∀ i < D.s, pd + i < o) :
    YLetsOK (D.rdBD j pw pd o) o := by
  have htL : D.tt j ≤ D.L := (min_le_right _ _).trans (Nat.div_le_self _ _)
  have p1 : YLetsOK (D.sBD j pw pd o) o := yLetsOK_ofFn fun w => by
    have hw : (w : ℕ) < 2 * D.tt j * D.m := w.2
    have hm : 0 < D.m := posR hw
    have h1 : (w : ℕ) / D.m < 2 * D.tt j := Nat.div_lt_of_lt_mul (by linarith)
    have h3 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    by_cases h0 : (w : ℕ) / D.m % 2 = 0
    · rw [ite_eq_left h0]
      refine bc1_varsLt (argLt_append (argLt_bitsA ?_) (argLt_flatMap fun i hi => argLt_bitsA ?_))
        gd_subsBlk
      · have hu : (w : ℕ) / D.m / 2 < D.tt j := Nat.div_lt_of_lt_mul (by linarith)
        have := hpw ((w : ℕ) / D.m / 2) ((w : ℕ) % D.m) (lt_of_lt_of_le hu htL) h3
        exact lt_of_lt_of_le this (Nat.le_add_right _ _)
      · have := hpd i (List.mem_range.1 (List.mem_filter.1 hi).1); omega
    · rw [ite_eq_right h0]
      have hk : 1 ≤ (w : ℕ) / D.m := Nat.pos_of_ne_zero (fun h => h0 (by rw [h]))
      exact bc1_varsLt (argLt_varsA fun v hv => by have := half_prev_lt hk hv; omega)
        (gd_fsqL fun u hu => by lenlt)
  have p2 : YLetsOK [bcE [] (pure [])] (o + D.nS j) :=
    yLetsOK_single (bcE_varsLt (argLt_nil _) (gd_pure fun _ h => absurd h List.not_mem_nil))
  have p3 := colsBD_ok j o (D.tt j + 1) le_rfl
  have hcl : ∀ k ≤ D.tt j, oFd (D.tt j) (D.oCl j o k) < D.oT j o := fun k hk => by
    have : k * D.nCol (D.tt j) + D.nCol (D.tt j) ≤ (D.tt j + 1) * D.nCol (D.tt j) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    simp only [oFd, oT, oCl] at this ⊢
    simp only [nCol] at this ⊢
    omega
  have p4 : YLetsOK (D.apBD j o) (D.oT j o) := yLetsOK_ofFn fun k => by
    split_ifs with h0
    · exact bc1_varsLt (argLt_nil _) (gd_cst1 _)
    · exact bc1_varsLt (argLt_cons (by omega) (argLt_cons
        (by have := hcl ((k : ℕ) - 1) (by have := k.2; omega); omega) (argLt_nil _)))
        (gd_andG (by simp) (by simp))
  have p5 : YLetsOK (D.fnBD j o) (D.oFn j o) := yLetsOK_ofFn fun k =>
    bc1_varsLt (argLt_cons (by simp only [oFn]; omega) (argLt_cons
      (by have := hcl k (by have := k.2; omega); simp only [oFn]; omega) (argLt_nil _)))
      (gd_bind (gd_notG (by simp)) fun k1 nf h1 (hnf : nf < k1) => gd_andG (by lenlt) hnf)
  have hfin : ∀ b k v, b < D.tt j → k < D.tt j + 1 → v < D.m →
      D.pMc j o (D.tt j + 1) b k v < D.oT j o := fun b k v hb hk hv => by
    have := pMc_lt (D := D) j (o := o) (c := D.tt j + 1) hb hk hv
    simp only [oT]; omega
  have p6 : YLetsOK (D.e2BD j o) (D.oE2 j o) := yLetsOK_ofFn fun w => by
    have hw : (w : ℕ) < D.s * ((D.tt j + 1) * D.m) := w.2
    have h2 : (w : ℕ) / D.m % (D.tt j + 1) < D.tt j + 1 := Nat.mod_lt _ (by omega)
    refine bc1_varsLt (argLt_flatMap fun b hb => argLt_varsA fun v hv => ?_) (gd_linL _ fun q hq => ?_)
    · have := hfin b _ v (by have := List.mem_range.1 hb; omega) h2 hv
      simp only [oE2, oFn]; omega
    · rw [length_flatMap_const _ D.m _ fun b _ => varsA_length _ _, List.length_range]
      exact List.mem_range.1 (List.mem_filter.1 hq).1
  have p7 : YLetsOK (D.zBD j o) (D.oZ j o) := yLetsOK_ofFn fun w => by
    have hw : (w : ℕ) < D.s * (D.tt j + 1) := w.2
    refine bc1_varsLt (argLt_varsA fun h hh => ?_) (gd_norL fun q hq => by lenlt)
    have e1 := idx2 hw hh
    have e2 : D.s * (D.tt j + 1) * D.m = D.s * D.nM (D.tt j) := by simp only [nM]; ring
    simp only [oZ]; omega
  have p8 : YLetsOK (D.hBD j o) (D.oH j o) := yLetsOK_ofFn fun i =>
    bc1_varsLt (argLt_append (argLt_varsA fun k hk => by simp only [oH, oZ, oE2]; omega)
        (argLt_varsA fun k hk => by have := idx2 i.2 hk; simp only [oH]; omega))
      (gd_selSum (fun q hq => by lenlt) (fun q hq => by lenlt))
  have p9 : YLetsOK (D.dBD j pd o) (D.oD j o) := yLetsOK_ofFn fun i =>
    ⟨argLt_append (argLt_bitsA (by have := hpd i i.2; simp only [oD, oH, oZ, oE2, oFn, oT, oCl]; omega))
        (argLt_cons (by simp only [oD]; omega) (argLt_nil _)),
      fun k hk => absurd hk (Nat.not_lt_zero _),
      fun q hq => by lenlt⟩
  unfold rdBD
  refine yLetsOK_append (yLetsOK_append (yLetsOK_append (yLetsOK_append (yLetsOK_append
    (yLetsOK_append (yLetsOK_append (yLetsOK_append p1 (yOkBase p2 (by simp)))
    (yOkBase p3 (by simp; ring))) (yOkBase p4 (by simp [colsBD_length]; ring)))
    (yOkBase p5 (by simp [colsBD_length]; ring)))
    (yOkBase p6 (by simp [colsBD_length]; ring)))
    (yOkBase p7 (by simp [colsBD_length]; ring)))
    (yOkBase p8 (by simp [colsBD_length]; ring)))
    (yOkBase p9 (by simp [colsBD_length]; ring))

end Round

/-! ### The decoder of a grid point -/

section LevD

variable {D}

theorem rdsBD_ok (o : ℕ) : ∀ j, YLetsOK (D.rdsBD o j) (D.oR0 o)
  | 0 => fun k hk => by simp [rdsBD] at hk
  | j + 1 => by
    rw [rdsBD]
    refine yLetsOK_append (rdsBD_ok o j)
      (yOkBase (rdBD_ok j (fun u h hu hh => ?_) (fun i hi => ?_)) ?_)
    · have := idx2 hu hh; simp only [oR0, nW]; omega
    · have := pdR_lt o j i hi; omega
    · rw [rdsBD_length]

/-- The bit-level decoder is a let-program (implicit `D`; every `D.m`). -/
theorem LevD_okI {pg o : ℕ} (hpg : pg + 1 + D.nW ≤ o) : YLetsOK (D.LevD pg o) o := by
  have hd : ∀ i < D.s, D.pdR o (D.L + 1) + i < D.oFi o := fun i hi => pdR_lt o (D.L + 1) i hi
  have hoF : o + D.nW + D.s ≤ D.oFi o := by simp only [oFi, oR0]; omega
  have p1 : YLetsOK (D.wvBD pg) o := yLetsOK_ofFn fun w =>
    bcE_varsLt (argLt_bitsA (by have := w.2; omega)) (gd_negL fun q hq => by lenlt)
  have p2 : YLetsOK D.d0BD (o + D.nW) := yLetsOK_ofFn fun _ =>
    bcE_varsLt (argLt_nil _) (gd_pure fun _ h => absurd h List.not_mem_nil)
  have p3 := rdsBD_ok (D := D) o (D.L + 1)
  have q1 : YLetsOK [bcE ((List.range D.s).flatMap fun i => bitsA (D.pdR o (D.L + 1) + i) (D.L + 1))
        (sumExtL D.bS ((List.range D.s).map fun i => List.range' ((D.L + 1) * i) (D.L + 1))),
      bc1 (bitsA (D.pSd o) D.bS) (leConstL (List.range D.bS) D.L),
      bc1 (bitsA pg D.es ++ bitsA (D.pSd o) D.es)
        (do let r ← addL (List.range D.es) (List.range' D.es D.es); norL r)] (D.oFi o) := by
    intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · refine bcE_varsLt (argLt_flatMap fun i hi => argLt_bitsA ?_) (gd_sumExtL fun op hop w hw => ?_)
      · have := hd i (List.mem_range.1 hi); omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hop
        have hi' := List.mem_range.1 hi
        rw [List.mem_range'_1] at hw
        rw [length_flatMap_const _ (D.L + 1) _ fun i _ => bitsA_length _ _, List.length_range]
        have : (D.L + 1) * i + (D.L + 1) ≤ D.s * (D.L + 1) := by
          rw [← Nat.mul_succ, Nat.mul_comm D.s]; exact Nat.mul_le_mul_left _ (by omega)
        omega
    · exact bc1_varsLt (argLt_bitsA (by simp only [pSd]; omega)) (gd_leConstL fun w hw => by lenlt)
    · exact bc1_varsLt (argLt_append (argLt_bitsA (by omega)) (argLt_bitsA (by simp only [pSd]; omega)))
        (gd_bind (gd_addL (fun w hw => by lenlt) (fun w hw => by lenlt)) fun k1 r _ hr => gd_norL hr)
  have q2 : YLetsOK (D.cuBD pg o) (D.oCu o) := yLetsOK_ofFn fun w =>
    bc1_varsLt (argLt_append (argLt_bitsA (by have := w.2; simp only [oCu]; omega))
      (argLt_flatMap fun i hi => argLt_bitsA (by
        have := hd i (List.mem_range.1 (List.mem_filter.1 hi).1); simp only [oCu]; omega)))
      gd_cuBlk
  have q3 : YLetsOK [bc1 ([(D.pLe o, 0), (D.pC0 o, 0)] ++ varsA D.nW (D.oCu o + ·))
      (andL (List.range (D.nW + 2)))] (D.pOk o) :=
    yLetsOK_single (bc1_varsLt (argLt_append (argLt_cons (by simp only [pLe, pOk, oCu]; omega)
        (argLt_cons (by simp only [pC0, pOk, oCu]; omega) (argLt_nil _)))
        (argLt_varsA fun w hw => by simp only [pOk]; omega))
      (gd_andL fun w hw => by lenlt))
  have q4 : YLetsOK (List.ofFn fun i : Fin D.s => bc1 (bitsA (D.pdR o (D.L + 1) + i) (D.L + 1))
      (orL (List.range (D.L + 1)))) (D.oU o) := yLetsOK_ofFn fun i =>
    bc1_varsLt (argLt_bitsA (by have := hd i i.2; simp only [oU, pOk, oCu]; omega))
      (gd_orL fun w hw => by lenlt)
  have p4 : YLetsOK (D.finBD pg o) (D.oFi o) := by
    unfold finBD
    exact yLetsOK_append (yLetsOK_append (yLetsOK_append q1 (yOkBase q2 (by simp)))
      (yOkBase q3 (by simp; ring))) (yOkBase q4 (by simp; ring))
  unfold LevD
  exact yLetsOK_append (yLetsOK_append (yLetsOK_append p1 (yOkBase p2 (by simp)))
    (yOkBase p3 (by simp; ring))) (yOkBase p4 (by simp [rdsBD_length]; ring))

end LevD

/-! ## Section definitions (`LevD_length`, `LevD_okW`, `LevD_ok`) -/

section Frozen

variable (D : DPar)

section Lev

variable (pg o : ℕ)

/--
 **The layout of `Lev`**: the same number of words (so every offset of `Lev`, and
the row stage's offsets `WireR.nE`, `oc`, `oDe`, `oRw`, `pSel`, `outR`, are those of `LevD`).
-/
theorem LevD_length : (D.LevD pg o).length = D.nLev := by
  simp only [LevD, finBD, List.length_append, rdsBD_length, List.length_cons]
  simp [wvBD, d0BD, cuBD]
  ring

end Lev

/--
 **Stronger form of `LevD_ok`, without the hypothesis `0 < D.m`**: every block that needs `0 < D.m`
derives it from its word index `w < a m` (as `LevB_okW`).
-/
theorem LevD_okW {pg o : ℕ} (hpg : pg + 1 + D.nW ≤ o) : YLetsOK (D.LevD pg o) o := LevD_okI hpg

/--
 Every block reads earlier words and is well formed on its virtual wires (the
hypotheses of `LevB_ok`).
-/
theorem LevD_ok {pg o : ℕ} (hm : 0 < D.m) (hpg : pg + 1 + D.nW ≤ o) : YLetsOK (D.LevD pg o) o := by
  have _ := hm  -- not needed (`LevD_okW`); kept in the interface statement
  exact D.LevD_okW hpg

end Frozen

end DPar

end DecC

end Refined

end LinearQuerySynthesis
