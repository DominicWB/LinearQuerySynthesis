import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.RowW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.DefsW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11a.Y
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11c.AllInD
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11i.Fix
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.Defs
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.RowWS
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.WireRS1
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.WireRS2
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11c.OkD
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/- Supporting definitions and lemmas (`yIsFix_app`, `yLetsOK_app`, `yLetsOK_mapx`, `yIsFix_mapx`, `blkWD_length`, `blksWD_length`, ...). -/


/-!
## RD: the row stage with the Boolean-block decoder

* **`WireRD.progRD_length`**: the length of `WireRS.progRS` (`LevD_length`: the decoder keeps `Lev`'s length);
* **`WireRD.progRD_ok`**: every entry reads earlier words only (`progRB_ok` with `LevD_ok`);
* **`WireRD.GRS_fixD`**: the values `WireRS.GRS` of the row stage are a fixed point of `progRD`, at the operator
 tolerance `AddrP.AdmW`: block by block, the word entries are those of `progRS` (`GRS_blk`), and the
 decoder entries have the values of `Lev`'s words (`LIn.LevD_fix` with `WireRS.dec_LInS_w`);
* **`WireRD.stage_circuitRD`**: the compiled program computes these values with at most `2 + ylcost` gates
 (`YC.yletCirc_of_fix` with `progRD_ok`, `GRS_fixD`, the input ranges `WireRS.inp_rangeRS_w` and the ranges
 `allIn_RD_w`: `allIn_RB_w` with `LIn.LevD_allIn` for the decoder entries).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireRD

open SLC SLC.WExp XC Exec Bin YC

/-! ### Let-programs with Boolean blocks: concatenation and embedded word entries -/

theorem yIsFix_app {xs ys : List YE} {F : ℕ → ℤ} {t : ℕ} :
    YIsFix (xs ++ ys) F t ↔ YIsFix xs F t ∧ YIsFix ys F (t + xs.length) := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega)
      rwa [List.getElem_append_left hj] at this
    · have := h (xs.length + j) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : j < xs.length
    · rw [List.getElem_append_left hj']; exact h1 j hj'
    · rw [List.getElem_append_right (by omega)]
      have := h2 (j - xs.length) (by simp at hj; omega)
      rwa [show t + xs.length + (j - xs.length) = t + j by omega] at this

theorem yLetsOK_app {xs ys : List YE} {t : ℕ} :
    YLetsOK (xs ++ ys) t ↔ YLetsOK xs t ∧ YLetsOK ys (t + xs.length) := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega)
      rwa [List.getElem_append_left hj] at this
    · have := h (xs.length + j) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : j < xs.length
    · rw [List.getElem_append_left hj']; exact h1 j hj'
    · rw [List.getElem_append_right (by omega)]
      have := h2 (j - xs.length) (by simp at hj; omega)
      rwa [show t + xs.length + (j - xs.length) = t + j by omega] at this

theorem yLetsOK_mapx {xs : List XE} {t : ℕ} : YLetsOK (xs.map YE.x) t ↔ XLetsOK xs t := by
  constructor
  · intro h j hj
    have := h j (by simpa using hj)
    simpa only [List.getElem_map, YE.VarsLt] using this
  · intro h j hj
    simp only [List.getElem_map, YE.VarsLt]
    exact h j (by simpa using hj)

theorem yIsFix_mapx {xs : List XE} {F : ℕ → ℤ} {t : ℕ} :
    YIsFix (xs.map YE.x) F t ↔ XIsFix xs F t := by
  constructor
  · intro h j hj
    have := h j (by simpa using hj)
    simpa only [List.getElem_map, YE.eval] using this
  · intro h j hj
    simp only [List.getElem_map, YE.eval]
    exact h j (by simpa using hj)

/-!  ### Lengths and well-formedness of the program (`blkWB_length`... `progRB_ok`, `LevB -> LevD`) -/

section Params

open FbC CholE Matrix ChainC Decoder WireR WireRS

variable (n p r : ℕ)

theorem blkWD_length (W i : ℕ) : (blkWD n p r W i).length = nE n p r i := by
  simp only [blkWD, rowBS, List.length_append, List.length_cons, List.length_nil, List.length_map,
    DecC.DPar.LevD_length, RwW.RowWS_length, nRW_eq, AddrR.nLev_eq]
  unfold nE; omega

theorem blksWD_length (W : ℕ) : ∀ i, nIn n p r + 3 + (blksWD n p r W i).length = oc n p r i
  | 0 => by simp [blksWD, oc]
  | i + 1 => by
    simp only [blksWD, List.length_append, blkWD_length, oc]
    have := blksWD_length W i
    omega

theorem progRD_out_len : nIn n p r + (progRD n p r).length = outR n p r + 1 := by
  simp only [progRD, List.length_append, List.length_cons, List.length_nil, List.length_map]
  have := blksWD_length n p r (WWrS n p r) (Prm.J n)
  unfold outR; omega

theorem blkWD_ok (W : ℕ) {i : ℕ} (hi : i < Prm.J n) : YLetsOK (blkWD n p r W i) (oc n p r i) := by
  have h1 := gB_le n p r hi
  have h2 := oc_ge n p r i
  have hKM := nIn_ge n p r
  have hm := one_le_fieldDeg n
  have hrow := rowBS_ok n p r W i
  have hlen := RwW.RowWS_length (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
    ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i)) (oRw n p r i)
  have hsel := selE_vars n p r W i
  have hdec : YLetsOK ((AddrR.dP n p W i).LevD (gB n p r i) (oDe n p r i)) (oDe n p r i) := by
    refine DecC.DPar.LevD_ok _ (one_le_fieldDeg n) ?_
    show gB n p r i + 1 + Prm.L n p * fieldDeg n ≤ oDe n p r i
    unfold nZ WireP.nZ at h1; unfold oDe; omega
  have hdl := DecC.DPar.LevD_length (AddrR.dP n p W i) (gB n p r i) (oDe n p r i)
  rw [nRW_eq] at hlen
  unfold blkWD
  rw [show rowBS n p r W i = RwW.RowWS (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
      (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
      ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i))
      (oRw n p r i) from rfl] at hrow ⊢
  generalize RwW.RowWS (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
    ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i))
    (oRw n p r i) = B at hrow hlen ⊢
  generalize (AddrR.dP n p W i).LevD (gB n p r i) (oDe n p r i) = Dl at hdec hdl ⊢
  refine yLetsOK_app.2 ⟨yLetsOK_mapx.2 ?_,
    yLetsOK_app.2 ⟨?_, yLetsOK_mapx.2 (xLetsOK_append.2 ⟨?_, ?_⟩)⟩⟩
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
  · have e : oc n p r i + ([XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
        XE.e (qrE n p r i)].map YE.x).length = oDe n p r i := rfl
    rw [e]
    exact hdec
  · have e : oc n p r i + ([XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
        XE.e (qrE n p r i)].map YE.x).length + Dl.length = oRw n p r i := by
      rw [hdl, AddrR.nLev_eq]; rfl
    rw [e]; exact hrow
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    have e : oc n p r i + ([XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
        XE.e (qrE n p r i)].map YE.x).length + Dl.length + B.length + 0 = pSel n p r i := by
      rw [hdl, AddrR.nLev_eq, hlen]; rfl
    rw [e]
    exact hsel

theorem blksWD_ok (W : ℕ) : ∀ i ≤ Prm.J n, YLetsOK (blksWD n p r W i) (nIn n p r + 3)
  | 0, _ => fun j hj => absurd hj (by simp [blksWD])
  | i + 1, hi => by
    simp only [blksWD]
    refine yLetsOK_app.2 ⟨blksWD_ok W i (by omega), ?_⟩
    rw [blksWD_length]
    exact blkWD_ok n p r W (by omega)

theorem progRD_ok_aux : YLetsOK (progRD n p r) (nIn n p r) := by
  have hb := blksWD_ok n p r (WWrS n p r) (Prm.J n) le_rfl
  have hlen := blksWD_length n p r (WWrS n p r) (Prm.J n)
  have hf := finE_vars n p r
  unfold progRD
  generalize blksWD n p r (WWrS n p r) (Prm.J n) = B at hb hlen ⊢
  refine yLetsOK_app.2 ⟨yLetsOK_mapx.2 ?_, yLetsOK_app.2 ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact preN_vars n p r
    · exact preM_vars n p r
    · exact preA_vars n p r
  · have e : nIn n p r + ([XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].map YE.x).length =
        nIn n p r + 3 := rfl
    rw [e]; exact hb
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    have e : nIn n p r + ([XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].map YE.x).length +
        B.length + 0 = outR n p r := by
      have e2 : ([XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].map YE.x).length = 3 := rfl
      rw [e2, Nat.add_zero, hlen]
    rw [e]
    exact hf
end Params

/-!  ### The values of the row stage are a fixed point of the new program -/

section Fix

open FbC CholE Matrix ChainC Decoder WireR WireRS

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/--
 A fixed point of every block below `j` is a fixed point of their concatenation (the converse of
`blksWS_fix`).
-/
theorem blksWD_fix_of {W : ℕ} {G : ℕ → ℤ} :
    ∀ j, (∀ i < j, YIsFix (blkWD n p r W i) G (oc n p r i)) →
      YIsFix (blksWD n p r W j) G (nIn n p r + 3)
  | 0, _ => fun j hj => absurd hj (by simp [blksWD])
  | j + 1, h => by
    simp only [blksWD]
    refine yIsFix_app.2 ⟨blksWD_fix_of j fun i hi => h i (by omega), ?_⟩
    rw [blksWD_length]
    exact h j (by omega)

/-- **A block of the new program from the old block and the Boolean-block decoder**: the block of level
`i + 1` of `progRD` differs from that of `progRS` only in its decoder words, which sit at the same
positions (`Lev_length`, `LevD_length`). -/
theorem blkWD_fix_of {W i : ℕ} {G : ℕ → ℤ} (h : XIsFix (blkWS n p r W i) G (oc n p r i))
    (hd : YIsFix ((AddrR.dP n p W i).LevD (gB n p r i) (oDe n p r i)) G (oDe n p r i)) :
    YIsFix (blkWD n p r W i) G (oc n p r i) := by
  have hdl := DecC.DPar.Lev_length (AddrR.dP n p W i) (gB n p r i) (oDe n p r i)
  have hdlB := DecC.DPar.LevD_length (AddrR.dP n p W i) (gB n p r i) (oDe n p r i)
  have e1 : oc n p r i + ([XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
      XE.e (qrE n p r i)].map YE.x).length = oDe n p r i := rfl
  unfold blkWS at h
  unfold blkWD
  obtain ⟨h1, h2⟩ := xIsFix_append.1 h
  obtain ⟨-, h4⟩ := xIsFix_append.1 h2
  rw [List.length_map, hdl] at h4
  refine yIsFix_app.2 ⟨yIsFix_mapx.2 h1, yIsFix_app.2 ⟨?_, yIsFix_mapx.2 ?_⟩⟩
  · rw [e1]
    exact hd
  · rw [hdlB]
    exact h4

/-- Auxiliary specification `GRS_fixD_w`. -/
theorem GRS_fixD_w (hA : AddrP.AdmW n p Uin) :
    YIsFix (progRD n p r) (GRS n p r Uin a) (nIn n p r) := by
  obtain ⟨h1, -, h3⟩ := GRS_parts (Uin := Uin) a
  have hlen := blksWD_length n p r (WWrS n p r) (Prm.J n)
  have hB : YIsFix (blksWD n p r (WWrS n p r) (Prm.J n)) (GRS n p r Uin a) (nIn n p r + 3) :=
    blksWD_fix_of (Prm.J n) fun i hi =>
      blkWD_fix_of (GRS_blk (Uin := Uin) a hi) (dec_LInS_w a hA hi).LevD_fix
  unfold progRD
  refine yIsFix_app.2 ⟨yIsFix_mapx.2 h1, yIsFix_app.2 ⟨hB, ?_⟩⟩
  intro j hj
  simp only [List.length_singleton] at hj
  obtain rfl : j = 0 := by omega
  have e : nIn n p r + ([XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].map YE.x).length +
      (blksWD n p r (WWrS n p r) (Prm.J n)).length + 0 = outR n p r := by
    rw [show ([XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].map YE.x).length = 3 from rfl,
      Nat.add_zero, hlen]
  rw [e]
  exact h3
end Fix

/-!  ### The ranges of the entries (`allIn_RB_w`, with `LIn.LevD_allIn` for the decoders) -/

section Ranges

open FbC CholE Matrix ChainC WireR WireRS

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem mem_blksWD {W : ℕ} {e : YE} : ∀ j, e ∈ blksWD n p r W j → ∃ i < j, e ∈ blkWD n p r W i
  | 0, h => by simp [blksWD] at h
  | j + 1, h => by
    simp only [blksWD, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, hi, hm⟩ := mem_blksWD j h
      exact ⟨i, by omega, hm⟩
    · exact ⟨j, by omega, h⟩

/-- **Every entry of the row stage is in range**, and the preconditions hold. -/
theorem allIn_RD_w (hA : AddrP.AdmW n p Uin) :
    ∀ y ∈ progRD n p r, y.AllIn (WWrS n p r) (GRS n p r Uin a) ∧ y.Pre (GRS n p r Uin a) := by
  intro y hy
  unfold progRD at hy
  simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hy
  rcases hy with (rfl | rfl | rfl) | hy | rfl
  · exact ⟨preN_allInS a, trivial⟩
  · exact ⟨preM_allInS a, trivial⟩
  · exact ⟨preA_allInS a, trivial⟩
  · obtain ⟨i, hi, hm⟩ := mem_blksWD (n := n) (p := p) (r := r) _ hy
    have hi' : i < Prm.J n := hi
    unfold blkWD at hm
    simp only [List.map_cons, List.map_nil, List.map_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at hm
    rcases hm with (rfl | rfl | rfl | rfl) | hm | ⟨x, hx, rfl⟩ | rfl
    · exact ⟨vr_allInS a hi', trivial⟩
    · exact ⟨mr_allInS a hi', trivial⟩
    · exact ⟨ar_allInS a hi', trivial⟩
    · exact ⟨qr_allInS_w a hA hi', trivial⟩
    · exact (dec_LInS_w a hA hi').LevD_allIn y hm
    · obtain ⟨x₁, V⟩ := row_valid a i (WWrS n p r)
      exact (row_setupS_w a hA hi').allIn_pre V (htARS (n := n) (p := p) (r := r)) (hWrRS i)
        (Kt_le n p r) (by show 1 ≤ tDw n p r; unfold tDw; omega) (hmaskRS a i) x hx
    · exact ⟨sel_allInRS_w a hA hi', trivial⟩
  · exact ⟨fin_allInRS_w a hA, trivial⟩
end Ranges

/-!  ### The targets -/

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/--  The same length as the shared row stage (`LevD_length`). -/
theorem progRD_length (n p r : ℕ) : (progRD n p r).length = (WireRS.progRS n p r).length := by
  have h1 := progRD_out_len n p r
  have h2 := WireRS.progRS_out_len n p r
  omega

/--  Every entry reads earlier words (`LevD_ok`, `progRB_ok` for the rest). -/
theorem progRD_ok (n p r : ℕ) : YLetsOK (progRD n p r) (WireR.nIn n p r) := by
  exact progRD_ok_aux n p r

/-- Auxiliary specification `GRS_fixD`. -/
theorem GRS_fixD (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    YIsFix (progRD n p r) (WireRS.GRS n p r Uin a) (WireR.nIn n p r) := by
  exact GRS_fixD_w a hA

/--
 **The circuit of the new row stage computes the values `WireRS.GRS`**, with at most
`2 + ylcost` gates (`yletCirc_of_fix`; ranges by `allIn_RD_w`, built from `allIn_RB_w` and `LIn.LevD_allIn` under `AdmW`).
-/
theorem stage_circuitRD (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    WF (WireR.nIn n p r * WireRS.WWrS n p r) (circRD n p r) ∧
      (∀ u < WireR.nIn n p r + (progRD n p r).length,
        Holds (run (inBits (WireRS.WWrS n p r) (WireR.nIn n p r) (WireRS.GRS n p r Uin a))
          (WireR.nIn n p r * WireRS.WWrS n p r) (circRD n p r)) (outWRD n p r u) (WireRS.WWrS n p r)
          (WireRS.GRS n p r Uin a u)) ∧
      (∀ u < WireR.nIn n p r + (progRD n p r).length,
        Below (WireR.nIn n p r * WireRS.WWrS n p r + (circRD n p r).length) (outWRD n p r u)) ∧
      (circRD n p r).length ≤ 2 + ylcost (WireRS.WWrS n p r) (progRD n p r) := by
  have hW : 1 ≤ WireRS.WWrS n p r := by have := WireRS.WWrS_lin n p r; omega
  have hin : ∀ u < WireR.nIn n p r, InRange (WireRS.WWrS n p r) (WireRS.GRS n p r Uin a u) :=
    fun u hu => WireRS.inp_rangeRS_w a hA hu
  obtain ⟨c1, c2, c3⟩ := yletCirc_of_fix hW (progRD_ok n p r) (x := WireRS.GRS n p r Uin a)
    (fun _ _ => rfl) hin (GRS_fixD hA a) (allIn_RD_w a hA)
  exact ⟨c1, fun u hu => (c2 u hu).1, fun u hu => (c2 u hu).2, c3⟩

end WireRD

end Refined

end LinearQuerySynthesis
