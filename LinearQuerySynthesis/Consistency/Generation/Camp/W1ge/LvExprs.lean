import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Exprs

set_option autoImplicit false

/-!
`envWRb`'s natural tables `10 … 97` hold, at entry `i < J`, the numbers `decNums`, `rowNums`, `c1Nums`, `c2Nums`,
`blkNums` of level `i + 1` (`WRowT.tnN`). Their decoder `Dl i` has the word size `WWr`; its final block `oFi`
does not depend on the word size (`oFi_W`), so they are read with the decoder at word size `0` (`dec0`, `row0`,
`dec_eq`, `row_eq`), whose base of the final block is the block's register `r₁ = oRdL n p i`.

* `lv88 n p i`: the 88 numbers of level `i + 1` (`lv_tn`: entry `t - 10` is `tnN … t i`);
* **`lvE`**: the 88 expressions over the block `b25 n p i i 0 (oc i) (oRdL n p i) 0`, values by `rfl`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB

theorem oFi_W (n p i W o : ℕ) : (AddrR.dP n p W i).oFi o = (AddrR.dP n p 0 i).oFi o := by
  show (AddrR.dP n p W i).oR0 o + (AddrR.dP n p W i).oRd ((AddrR.dP n p W i).L + 1) =
    (AddrR.dP n p 0 i).oR0 o + (AddrR.dP n p 0 i).oRd ((AddrR.dP n p 0 i).L + 1)
  rw [PrmC.oRd_W n p i W 0]; rfl

/-- The numbers of the decoder of level `i + 1`, its final block at word size `0`. -/
def dec0 (n p i : ℕ) : List ℕ :=
  [WireR.WWr n p (RS.rCh n p) - 1, (WRowT.Dl n p (RS.rCh n p) i).s, (WRowT.Dl n p (RS.rCh n p) i).L,
    (WRowT.Dl n p (RS.rCh n p) i).m, (WRowT.Dl n p (RS.rCh n p) i).es, WireR.gB n p (RS.rCh n p) i,
    WireR.oDe n p (RS.rCh n p) i, (WRowT.Dl n p (RS.rCh n p) i).nW,
    (WRowT.Dl n p (RS.rCh n p) i).oR0 (WireR.oDe n p (RS.rCh n p) i),
    (PrmC.dP0 n p i).oFi (WireR.oDe n p (RS.rCh n p) i)]

/-- The numbers of the row-word block of level `i + 1`, the decoder's final block at word size `0`. -/
def row0 (n p i : ℕ) : List ℕ :=
  RowT.prms (WRowT.Rl n p (RS.rCh n p) i) (WireR.pq n p (RS.rCh n p) i)
    ((PrmC.dP0 n p i).pSd (WireR.oDe n p (RS.rCh n p) i)) ((PrmC.dP0 n p i).oU (WireR.oDe n p (RS.rCh n p) i))
    ((PrmC.dP0 n p i).pOk (WireR.oDe n p (RS.rCh n p) i)) (WireR.oRw n p (RS.rCh n p) i)

/-- **The 88 numbers of level `i + 1`.** -/
def lv88 (n p i : ℕ) : List ℕ :=
  dec0 n p i ++ row0 n p i ++ [0, 0, 0] ++ WRowT.c1Nums n p (RS.rCh n p) i ++
    WRowT.c2Nums n p (RS.rCh n p) i ++ WRowT.blkNums n p (RS.rCh n p) i

theorem dec_eq (n p i : ℕ) : WRowT.decNums n p (RS.rCh n p) i = dec0 n p i := by
  unfold WRowT.decNums dec0
  rw [oFi_W]

theorem row_eq (n p i : ℕ) : WRowT.rowNums n p (RS.rCh n p) i = row0 n p i := by
  have h := oFi_W n p i (WireR.WWr n p (RS.rCh n p)) (WireR.oDe n p (RS.rCh n p) i)
  show RowT.prms _ _ ((WRowT.Dl n p (RS.rCh n p) i).oFi (WireR.oDe n p (RS.rCh n p) i))
    ((WRowT.Dl n p (RS.rCh n p) i).oFi (WireR.oDe n p (RS.rCh n p) i) + 3 +
      (WRowT.Dl n p (RS.rCh n p) i).nW + 1)
    ((WRowT.Dl n p (RS.rCh n p) i).oFi (WireR.oDe n p (RS.rCh n p) i) + 3 + (WRowT.Dl n p (RS.rCh n p) i).nW) _ =
    RowT.prms _ _ ((PrmC.dP0 n p i).oFi (WireR.oDe n p (RS.rCh n p) i))
    ((PrmC.dP0 n p i).oFi (WireR.oDe n p (RS.rCh n p) i) + 3 + (PrmC.dP0 n p i).nW + 1)
    ((PrmC.dP0 n p i).oFi (WireR.oDe n p (RS.rCh n p) i) + 3 + (PrmC.dP0 n p i).nW) _
  rw [h]; rfl

theorem dec0_length (n p i : ℕ) : (dec0 n p i).length = 10 := rfl
theorem row0_length (n p i : ℕ) : (row0 n p i).length = 47 := rfl
theorem c1_length (n p i : ℕ) : (WRowT.c1Nums n p (RS.rCh n p) i).length = 10 := rfl
theorem c2_length (n p i : ℕ) : (WRowT.c2Nums n p (RS.rCh n p) i).length = 10 := rfl
theorem blk_length (n p i : ℕ) : (WRowT.blkNums n p (RS.rCh n p) i).length = 8 := rfl

theorem getD_out {l : List ℕ} {k : ℕ} (h : l.length ≤ k) : l.getD k 0 = 0 := List.getD_eq_default _ _ h

/-- **Entry `t - 10` of the 88 numbers is the level table `t`.** -/
theorem lv_tn (n p i t : ℕ) (h1 : 10 ≤ t) (h2 : t < 98) :
    WRowT.tnN n p (RS.rCh n p) t i = (lv88 n p i).getD (t - 10) 0 := by
  have l1 := dec0_length n p i
  have l2 := row0_length n p i
  have l3 := c1_length n p i
  have l4 := c2_length n p i
  unfold WRowT.tnN lv88
  simp only [List.append_assoc]
  by_cases a1 : t < 20
  · rw [ite_eq_left a1, dec_eq, List.getD_append _ _ _ _ (by omega)]
  rw [ite_eq_right a1, List.getD_append_right _ _ _ _ (by omega), l1]
  by_cases a2 : t < 70
  · rw [ite_eq_left a2, row_eq]
    by_cases a3 : t - 20 < 47
    · rw [List.getD_append _ _ _ _ (by omega), show t - 10 - 10 = t - 20 by omega]
    · rw [getD_out (by omega), List.getD_append_right _ _ _ _ (by omega), l2,
        List.getD_append _ _ _ _ (by simp; omega)]
      have : t - 10 - 10 - 47 < 3 := by omega
      rcases (show t - 10 - 10 - 47 = 0 ∨ t - 10 - 10 - 47 = 1 ∨ t - 10 - 10 - 47 = 2 by omega) with h | h | h <;>
        rw [h] <;> rfl
  rw [ite_eq_right a2, List.getD_append_right _ _ _ _ (by omega), l2,
    List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_cons, List.length_nil]
  by_cases a4 : t < 80
  · rw [ite_eq_left a4, List.getD_append _ _ _ _ (by omega)]; congr 1
  rw [ite_eq_right a4, List.getD_append_right _ _ _ _ (by omega), l3]
  by_cases a5 : t < 90
  · rw [ite_eq_left a5, List.getD_append _ _ _ _ (by omega)]; congr 1
  rw [ite_eq_right a5, List.getD_append_right _ _ _ _ (by omega), l4]
  congr 1

/-- **The 88 numbers of level `i + 1`, as expressions over the block.** -/
aeL_def lvE (n p i : ℕ) : (b25 n p i i 0 (WireR.oc n p (RS.rCh n p) i) (PrmC.oRdL n p i) 0) ↦ (lv88 n p i)

end W1ge

end IBC

end LinearQuerySynthesis
