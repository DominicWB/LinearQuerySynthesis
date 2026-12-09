import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowSX
import LinearQuerySynthesis.Consistency.Generation.AFExtra.OkB
set_option autoImplicit false
namespace LinearQuerySynthesis

namespace RwC

open SLC SLC.WExp Exec FbC

namespace RPar

variable (R : RPar)

/-- The words `0, …, 14` of `aES` are those of `aE`. -/
theorem aES_lt {pq pm pu pok o u : ℕ} (hu : u < 15) :
    R.aES pq pm pu pok o u = R.aE pq pm pu pok o u  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.RowT.aES_of_lt, *]

/-- The words `16, …` of `aES` are `0`. -/
theorem aES_ge {pq pm pu pok o u : ℕ} (hu : 16 ≤ u) : R.aES pq pm pu pok o u = cst 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, u = j + 16 := ⟨u - 16, by omega⟩
  rfl

/-- The magic multiplier `⌈2^t / m⌉` is at most `2^t`. -/
theorem ceil_le (t m : ℕ) (hm : 0 < m) : (2 ^ t + m - 1) / m ≤ 2 ^ t := by
  apply Nat.div_le_of_le_mul
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  rw [show 2 ^ t + (k + 1) - 1 = 2 ^ t + k by omega]
  nlinarith

theorem RowS_length (pq pm pu pok o : ℕ) : (R.RowS pq pm pu pok o).length = R.nRow := by
  simp only [RowS, List.length_append, List.length_ofFn, GtC.Gate_length]
  romega

/-! ### Well-formedness of RowS -/

section Vars

variable {pq pm pu pok o : ℕ} (hpq : pq < o) (hpm : pm < o) (hpu : pu + R.s ≤ o) (hpok : pok < o)
include hpq hpm hpu hpok

theorem aES_vars {u : ℕ} (hu : u < R.nA) : (R.aES pq pm pu pok o u).VarsLt (o + u) := by
  by_cases h15 : u < 15
  · rw [R.aES_lt h15]; exact R.aE_vars hpq hpm hpu hpok hu
  by_cases h : u = 15
  · subst h
    show (sumE ((List.range R.L).map fun j => mul (Prm.eqW R.W (var (o + 5)) (cst ((j + 1 : ℕ) : ℤ)))
      (cst (((2 ^ R.tD + (j + 1) - 1) / (j + 1) : ℕ) : ℤ)))).VarsLt (o + 15)
    refine varsLt_sumE _ fun e he => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    exact ⟨R.eqW_vars (vv (by omega)) trivial, trivial⟩
  · rw [R.aES_ge (by omega)]; trivial

omit hpq hpm hpok in
theorem bES_vars {v : ℕ} (hv : v < 2 * (R.X + 1)) :
    (R.bES pu o v).VarsLt (o + R.oB + v) := by
  have _ := hv  -- not needed by this proof; kept in the statement
  unfold bES
  split_ifs with h1 h2
  · trivial
  · exact ⟨vv (by romega), R.selE_vars hpu (by romega)⟩
  · have hFg : (R.FgES o (v / 2)).VarsLt (o + R.oB + v) :=
      ⟨⟨trivial, vv (by romega)⟩, vv (by romega)⟩
    have hFb : (R.FbE o (v / 2)).VarsLt (o + R.oB + v) :=
      ⟨trivial, trivial, trivial, vv (by romega), trivial⟩
    exact ⟨⟨vv (by romega), hFg⟩, ⟨trivial, vv (by romega)⟩, hFb⟩

theorem preES_vars {u : ℕ} (hu : u < R.nPre) : (R.preES pq pm pu pok o u).VarsLt (o + u) := by
  unfold preES
  split_ifs with h1 h2 h3
  · exact R.aES_vars hpq hpm hpu hpok h1
  · exact VarsLt.mono (by romega) (R.bES_vars hpu (v := u - R.oB) (by romega))
  · exact VarsLt.mono (by romega) (R.cE_vars (o := o) (v := u - R.oC) (by romega))
  · exact VarsLt.mono (by romega) (R.dE_vars (o := o) (j := u - R.oD) (by romega))

/-- **The row-word block is a let-program.** -/
theorem RowS_ok (hmask : R.K₁ + R.K₂ + R.Kh + R.bF ≤ o) (hbF : 1 ≤ R.bF) :
    LetsOK (R.RowS pq pm pu pok o) o := by
  unfold RowS
  refine LetsOK_append (LetsOK_append (LetsOK_append
    (letsOK_ofFn fun u => R.preES_vars hpq hpm hpu hpok u.2) ?_) ?_) ?_
  · rw [List.length_ofFn]
    exact FPar.letsOK_eq (GtC.Gate_ok _ _ _ (by romega) hbF) (by romega)
  · simp only [List.length_append, List.length_ofFn, GtC.Gate_length]
    exact FPar.letsOK_eq (GtC.Gate_ok _ _ _ (by romega) hbF) (by romega)
  · simp only [List.length_append, List.length_ofFn, GtC.Gate_length]
    exact FPar.letsOK_eq (letsOK_ofFn fun u => R.parE_vars hmask u.2) (by romega)


end Vars
end RPar
end RwC
end LinearQuerySynthesis
namespace LinearQuerySynthesis

namespace RwW

open SLC SLC.WExp Exec FbC RwC Refined Refined.XC

variable (R : RPar) (q r β Kh : ℕ) (wr wi : ℤ)

/-- **`RowWS` in the layout of `RowW`**: `RowS`, the zero word, the two coefficient blocks and the
parities (the tail of `RowW` after its `nRow` words). -/
theorem RowWS_eq (pq pm pu pok o : ℕ) :
    RowWS R q r β Kh wr wi pq pm pu pok o =
      (R.RowS pq pm pu pok o).map XE.e ++ [XE.e (cst 0)] ++
        CfB.Coef R.W q r β Kh wr wi (o + R.oD + 3) (oK R o) (R.K₁ + KR q β) (oC1 R o) ++
        CfB.Coef R.W q r β Kh wr wi (o + R.oD + 6) (oK R o) (R.K₁ + KR q β) (oC2 R q β o) ++
        List.ofFn (fun u : Fin 2 => XE.e (parE R q β o u)) := by
  simp only [RowWS, RowW, List.append_assoc]
  rw [List.drop_left' (by rw [List.length_map, RPar.Row_length])]

theorem RowWS_length (pq pm pu pok o : ℕ) :
    (RowWS R q r β Kh wr wi pq pm pu pok o).length = nRW R q β := by
  rw [RowWS_eq]
  simp only [List.length_append, List.length_map, List.length_ofFn, RPar.RowS_length,
    CfB.Coef_length, List.length_singleton]
  show _ = R.nRow + 1 + 2 * CfB.nB q β + 2
  omega

/-! ### Well-formedness of RowWS -/

section Wf

/-- **The row-word block with binary coefficient records reads earlier words only.** -/
theorem RowWS_ok {pq pm pu pok o : ℕ} (hpq : pq < o) (hpm : pm < o) (hpu : pu + R.s ≤ o)
    (hpok : pok < o) (hmask : R.K₁ + R.K₂ + R.Kh + R.bF ≤ o) (hbF : 1 ≤ R.bF)
    (hK : R.K₁ + KR q β + (Kh + CoefR.KF r) ≤ o) :
    XLetsOK (RowWS R q r β Kh wr wi pq pm pu pok o) o := by
  have hD := oD_le R
  rw [RowWS_eq]
  refine xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨?_, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩
  · intro j hj
    have hj' : j < (R.RowS pq pm pu pok o).length := by rwa [List.length_map] at hj
    simp only [List.getElem_map]
    exact R.RowS_ok hpq hpm hpu hpok hmask hbF j hj'
  · rw [List.length_map, RPar.RowS_length]
    intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    trivial
  · simp only [List.length_append, List.length_map, List.length_singleton, RPar.RowS_length]
    have e : o + (R.nRow + 1) = oC1 R o := by simp only [oC1, oK]; ring
    rw [e]
    exact CfB.Coef_ok R.W q r β Kh wr wi (by simp only [oC1, oK]; omega)
      (by simp only [oC1, oK]; omega) (by simp only [oC1, oK]; omega)
  · simp only [List.length_append, List.length_map, List.length_singleton, RPar.RowS_length,
      CfB.Coef_length]
    have e : o + (R.nRow + 1 + CfB.nB q β) = oC2 R q β o := by simp only [oC2, oC1, oK]; ring
    rw [e]
    exact CfB.Coef_ok R.W q r β Kh wr wi (by simp only [oC2, oC1, oK]; omega)
      (by simp only [oC2, oC1, oK]; omega) (by simp only [oC2, oC1, oK]; omega)
  · simp only [List.length_append, List.length_map, List.length_singleton, RPar.RowS_length,
      CfB.Coef_length]
    have e : o + (R.nRow + 1 + CfB.nB q β + CfB.nB q β) = oPW R q β o := by
      simp only [oPW, oC2, oC1, oK]; ring
    rw [e]
    exact xLetsOK_ofFn.2 fun u => parE_vars R q β (by omega) u.2


end Wf
end RwW
end LinearQuerySynthesis
namespace LinearQuerySynthesis

namespace Refined

namespace WireRS

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC Decoder WireR

/-! ### The word length -/

section ParamFacts

variable (n p r : ℕ)

theorem WWrS_ge : tDw n p r * 32 + 2 * Prm.J n + 4 * OW.jW n + 64 ≤ WWrS n p r := by
  unfold WWrS WWr; omega

/-- The word length bounds `2 A_q + 13`. -/
theorem WWrS_big : 2 * Aqw n p r + 13 < WWrS n p r - 1 := by
  have h1 := WWrS_ge n p r
  have h3 : tDw n p r = 2 * Aqw n p r + 2 := rfl
  omega

/-- A linear form of the bound on the word length. -/
theorem WWrS_lin : 32 * tDw n p r + 2 * Prm.J n + 4 * OW.jW n + 64 ≤ WWrS n p r := by
  have := WWrS_ge n p r; omega

end ParamFacts

/-! ### Lengths and well-formedness of the program -/

section Params

variable (n p r : ℕ)

theorem blkWS_length (W i : ℕ) : (blkWS n p r W i).length = nE n p r i := by
  simp only [blkWS, rowBS, List.length_append, List.length_cons, List.length_nil, List.length_map,
    DecC.DPar.Lev_length, RwW.RowWS_length, nRW_eq, AddrR.nLev_eq]
  unfold nE; omega

theorem blksWS_length (W : ℕ) : ∀ i, nIn n p r + 3 + (blksWS n p r W i).length = oc n p r i
  | 0 => by simp [blksWS, oc]
  | i + 1 => by
    simp only [blksWS, List.length_append, blkWS_length, oc]
    have := blksWS_length W i
    omega

theorem progRS_out_len : nIn n p r + (progRS n p r).length = outR n p r + 1 := by
  simp only [progRS, List.length_append, List.length_cons, List.length_nil]
  have := blksWS_length n p r (WWrS n p r) (Prm.J n)
  unfold outR; omega

theorem rowBS_ok (W : ℕ) (i : ℕ) :
    XLetsOK (rowBS n p r W i) (oRw n p r i) := by
  have h2 := oc_ge n p r i
  have hKM := nIn_ge n p r
  have hmk := mask_eq n p r
  have hK2 := WireC.K2w_eq n p r
  obtain ⟨d1, d2, d3⟩ := AddrR.dec_pos n p W i (oDe n p r i)
  have hs : AddrR.sL n i = AddrC.sL n i := rfl
  refine RwW.RowWS_ok (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
    (WireT.wiR n p r) (by unfold pq oRw oDe; omega) (by unfold oRw; exact d1)
    (by show _ + AddrC.sL n i ≤ _; unfold oRw; omega) (by unfold oRw; exact d2) ?_
    (show 1 ≤ (rP n p r W i).bF from le_rfl) ?_
  · show Prm.K₁ n p + K2r n p r + Prm.Kh n p + 1 ≤ oRw n p r i
    unfold oRw oDe; omega
  · show Prm.K₁ n p + RwW.KR (Prm.qQ n p) (Prm.bB n p) + (Prm.Kh n p + CoefR.KF r) ≤ oRw n p r i
    have hc := WireC.mask_eq n p r
    have e3 : (WireC.cP n p r 0 0).K₁ = Prm.K₁ n p := rfl
    have e4 : RwW.KR (Prm.qQ n p) (Prm.bB n p) = TmW.KR (Prm.qQ n p) (Prm.bB n p) := rfl
    have e5 : KMr n p r = WireC.KMc n p r := rfl
    unfold oRw oDe; omega

theorem blkWS_ok (W : ℕ) {i : ℕ} (hi : i < Prm.J n) : XLetsOK (blkWS n p r W i) (oc n p r i) := by
  have h1 := gB_le n p r hi
  have h2 := oc_ge n p r i
  have hKM := nIn_ge n p r
  have hm := one_le_fieldDeg n
  have hrow := rowBS_ok n p r W i
  have hlen := RwW.RowWS_length (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
    ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i)) (oRw n p r i)
  have hsel := selE_vars n p r W i
  have hdec : LetsOK ((AddrR.dP n p W i).Lev (gB n p r i) (oDe n p r i)) (oDe n p r i) := by
    refine DecC.DPar.Lev_ok (one_le_fieldDeg n) ?_
    show gB n p r i + 1 + Prm.L n p * fieldDeg n ≤ oDe n p r i
    unfold nZ WireP.nZ at h1; unfold oDe; omega
  have hdl := DecC.DPar.Lev_length (AddrR.dP n p W i) (gB n p r i) (oDe n p r i)
  rw [nRW_eq] at hlen
  unfold blkWS
  rw [show rowBS n p r W i = RwW.RowWS (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
      (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
      ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i))
      (oRw n p r i) from rfl] at hrow ⊢
  generalize RwW.RowWS (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
    ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i))
    (oRw n p r i) = B at hrow hlen ⊢
  generalize (AddrR.dP n p W i).Lev (gB n p r i) (oDe n p r i) = Dl at hdec hdl ⊢
  refine xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩⟩
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · show (vrE n p r W i).VarsLt (oc n p r i + 0)
      exact ⟨⟨trivial, ⟨trivial, show pmV n p r < oc n p r i + 0 by unfold pmV; omega⟩⟩,
        ⟨trivial, ⟨trivial, show paV n p r < oc n p r i + 0 by unfold paV; omega⟩⟩⟩
    · show (mrE n p r i).VarsLt (oc n p r i + 1)
      exact ⟨show pv n p r i < oc n p r i + 1 by unfold pv; omega,
        show pmV n p r < oc n p r i + 1 by unfold pmV; omega⟩
    · show (arE n p r i).VarsLt (oc n p r i + 2)
      exact ⟨show pv n p r i < oc n p r i + 2 by unfold pv; omega,
        show paV n p r < oc n p r i + 2 by unfold paV; omega⟩
    · show (qrE n p r i).VarsLt (oc n p r i + 3)
      exact ⟨⟨trivial, ⟨⟨show pmR n p r i < oc n p r i + 3 by unfold pmR; omega, trivial⟩,
        show paR n p r i < oc n p r i + 3 by unfold paR; omega⟩⟩,
        ⟨trivial, ⟨show KMr n p r + 3 < oc n p r i + 3 by omega,
          ⟨trivial, show pN n p r < oc n p r i + 3 by unfold pN; omega⟩⟩⟩⟩
  · have e : oc n p r i + [XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
        XE.e (qrE n p r i)].length = oDe n p r i := rfl
    rw [e]
    intro j hj
    have hj' : j < Dl.length := by rwa [List.length_map] at hj
    simp only [List.getElem_map]
    exact hdec j hj'
  · have e : oc n p r i + [XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
        XE.e (qrE n p r i)].length + (Dl.map XE.e).length = oRw n p r i := by
      rw [List.length_map, hdl, AddrR.nLev_eq]; rfl
    rw [e]; exact hrow
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    have e : oc n p r i + [XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
        XE.e (qrE n p r i)].length + (Dl.map XE.e).length + B.length + 0 = pSel n p r i := by
      rw [List.length_map, hdl, AddrR.nLev_eq, hlen]; rfl
    rw [e]
    exact hsel

theorem blksWS_ok (W : ℕ) : ∀ i ≤ Prm.J n, XLetsOK (blksWS n p r W i) (nIn n p r + 3)
  | 0, _ => fun j hj => absurd hj (by simp [blksWS])
  | i + 1, hi => by
    simp only [blksWS]
    refine xLetsOK_append.2 ⟨blksWS_ok W i (by omega), ?_⟩
    rw [blksWS_length]
    exact blkWS_ok n p r W (by omega)

theorem progRS_ok : XLetsOK (progRS n p r) (nIn n p r) := by
  have hb := blksWS_ok n p r (WWrS n p r) (Prm.J n) le_rfl
  have hlen := blksWS_length n p r (WWrS n p r) (Prm.J n)
  have hf := finE_vars n p r
  unfold progRS
  generalize blksWS n p r (WWrS n p r) (Prm.J n) = B at hb hlen ⊢
  refine xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact preN_vars n p r
    · exact preM_vars n p r
    · exact preA_vars n p r
  · have e : nIn n p r + [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length =
        nIn n p r + 3 := rfl
    rw [e]; exact hb
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    have e : nIn n p r + [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length +
        B.length + 0 = outR n p r := by
      have e2 : [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length = 3 := rfl
      rw [e2, Nat.add_zero, hlen]
    rw [e]
    exact hf

end Params

/--  **The corrected row stage has the length of the existing one.** -/
theorem progRS_length (n p r : ℕ) : (progRS n p r).length = (WireR.progR n p r).length := by
  have h1 := progRS_out_len n p r
  have h2 := WireR.progR_length n p r
  omega


end WireRS
end Refined
end LinearQuerySynthesis
namespace LinearQuerySynthesis

namespace Refined

namespace WireRB

open SLC SLC.WExp XC Exec Bin

/-!  ### Lengths and well-formedness of the program (`blkWS_length`... `progRS_ok`, `Lev → LevB`) -/

section Params

open FbC CholE Matrix ChainC Decoder WireR WireRS

variable (n p r : ℕ)

theorem blkWB_length (W i : ℕ) : (blkWB n p r W i).length = nE n p r i := by
  simp only [blkWB, rowBS, List.length_append, List.length_cons, List.length_nil, List.length_map,
    DecC.DPar.LevB_length, RwW.RowWS_length, nRW_eq, AddrR.nLev_eq]
  unfold nE; omega

theorem blksWB_length (W : ℕ) : ∀ i, nIn n p r + 3 + (blksWB n p r W i).length = oc n p r i
  | 0 => by simp [blksWB, oc]
  | i + 1 => by
    simp only [blksWB, List.length_append, blkWB_length, oc]
    have := blksWB_length W i
    omega

theorem progRB_out_len : nIn n p r + (progRB n p r).length = outR n p r + 1 := by
  simp only [progRB, List.length_append, List.length_cons, List.length_nil]
  have := blksWB_length n p r (WWrS n p r) (Prm.J n)
  unfold outR; omega

theorem blkWB_ok (W : ℕ) {i : ℕ} (hi : i < Prm.J n) : XLetsOK (blkWB n p r W i) (oc n p r i) := by
  have h1 := gB_le n p r hi
  have h2 := oc_ge n p r i
  have hKM := nIn_ge n p r
  have hm := one_le_fieldDeg n
  have hrow := rowBS_ok n p r W i
  have hlen := RwW.RowWS_length (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
    ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i)) (oRw n p r i)
  have hsel := selE_vars n p r W i
  have hdec : LetsOK ((AddrR.dP n p W i).LevB (gB n p r i) (oDe n p r i)) (oDe n p r i) := by
    refine DecC.DPar.LevB_ok _ (one_le_fieldDeg n) ?_
    show gB n p r i + 1 + Prm.L n p * fieldDeg n ≤ oDe n p r i
    unfold nZ WireP.nZ at h1; unfold oDe; omega
  have hdl := DecC.DPar.LevB_length (AddrR.dP n p W i) (gB n p r i) (oDe n p r i)
  rw [nRW_eq] at hlen
  unfold blkWB
  rw [show rowBS n p r W i = RwW.RowWS (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
      (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
      ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i))
      (oRw n p r i) from rfl] at hrow ⊢
  generalize RwW.RowWS (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
    ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i))
    (oRw n p r i) = B at hrow hlen ⊢
  generalize (AddrR.dP n p W i).LevB (gB n p r i) (oDe n p r i) = Dl at hdec hdl ⊢
  refine xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩⟩
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · show (vrE n p r W i).VarsLt (oc n p r i + 0)
      exact ⟨⟨trivial, ⟨trivial, show pmV n p r < oc n p r i + 0 by unfold pmV; omega⟩⟩,
        ⟨trivial, ⟨trivial, show paV n p r < oc n p r i + 0 by unfold paV; omega⟩⟩⟩
    · show (mrE n p r i).VarsLt (oc n p r i + 1)
      exact ⟨show pv n p r i < oc n p r i + 1 by unfold pv; omega,
        show pmV n p r < oc n p r i + 1 by unfold pmV; omega⟩
    · show (arE n p r i).VarsLt (oc n p r i + 2)
      exact ⟨show pv n p r i < oc n p r i + 2 by unfold pv; omega,
        show paV n p r < oc n p r i + 2 by unfold paV; omega⟩
    · show (qrE n p r i).VarsLt (oc n p r i + 3)
      exact ⟨⟨trivial, ⟨⟨show pmR n p r i < oc n p r i + 3 by unfold pmR; omega, trivial⟩,
        show paR n p r i < oc n p r i + 3 by unfold paR; omega⟩⟩,
        ⟨trivial, ⟨show KMr n p r + 3 < oc n p r i + 3 by omega,
          ⟨trivial, show pN n p r < oc n p r i + 3 by unfold pN; omega⟩⟩⟩⟩
  · have e : oc n p r i + [XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
        XE.e (qrE n p r i)].length = oDe n p r i := rfl
    rw [e]
    intro j hj
    have hj' : j < Dl.length := by rwa [List.length_map] at hj
    simp only [List.getElem_map]
    exact hdec j hj'
  · have e : oc n p r i + [XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
        XE.e (qrE n p r i)].length + (Dl.map XE.e).length = oRw n p r i := by
      rw [List.length_map, hdl, AddrR.nLev_eq]; rfl
    rw [e]; exact hrow
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    have e : oc n p r i + [XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
        XE.e (qrE n p r i)].length + (Dl.map XE.e).length + B.length + 0 = pSel n p r i := by
      rw [List.length_map, hdl, AddrR.nLev_eq, hlen]; rfl
    rw [e]
    exact hsel

theorem blksWB_ok (W : ℕ) : ∀ i ≤ Prm.J n, XLetsOK (blksWB n p r W i) (nIn n p r + 3)
  | 0, _ => fun j hj => absurd hj (by simp [blksWB])
  | i + 1, hi => by
    simp only [blksWB]
    refine xLetsOK_append.2 ⟨blksWB_ok W i (by omega), ?_⟩
    rw [blksWB_length]
    exact blkWB_ok n p r W (by omega)

theorem progRB_ok_aux : XLetsOK (progRB n p r) (nIn n p r) := by
  have hb := blksWB_ok n p r (WWrS n p r) (Prm.J n) le_rfl
  have hlen := blksWB_length n p r (WWrS n p r) (Prm.J n)
  have hf := finE_vars n p r
  unfold progRB
  generalize blksWB n p r (WWrS n p r) (Prm.J n) = B at hb hlen ⊢
  refine xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact preN_vars n p r
    · exact preM_vars n p r
    · exact preA_vars n p r
  · have e : nIn n p r + [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length =
        nIn n p r + 3 := rfl
    rw [e]; exact hb
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    have e : nIn n p r + [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length +
        B.length + 0 = outR n p r := by
      have e2 : [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length = 3 := rfl
      rw [e2, Nat.add_zero, hlen]
    rw [e]
    exact hf

end Params

theorem progRB_length (n p r : ℕ) : (progRB n p r).length = (WireRS.progRS n p r).length := by
  have h1 := progRB_out_len n p r
  have h2 := WireRS.progRS_out_len n p r
  omega

/--  INTERFACE: every entry reads earlier words only. -/
theorem progRB_ok : type_of% @_root_.LinearQuerySynthesis.Refined.WireRB.progRB_ok_aux :=
  @_root_.LinearQuerySynthesis.Refined.WireRB.progRB_ok_aux


end WireRB
end Refined
end LinearQuerySynthesis
